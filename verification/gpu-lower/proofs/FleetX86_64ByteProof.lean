import X86_64MemSem
import FleetStoreWorldRefineProof

/-!
# FleetX86_64ByteProof — End-to-End x86-64 Machine-Byte Refinement Proofs for All 5 Fleet Security TCB Kernels

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving exact x86-64 machine-byte
decoding, CFG integrity, and universal semantic refinement directly over the verbatim x86-64
machine-code bytes emitted by `noble-lower compile-store-world-superopt` for ALL FIVE Fleet
Security TCB kernels:

1. **`onix_mesh_drop_fsm`** (`meshX86Bytes`, `488 B`, `137` insns, `16 B` stack):
   - Proved directly over BOTH `X86_64MemSem.execX86MemAbiWithStack` (unmodified!) AND
     `execUnifiedMemAbi`, refining `FleetOnixMeshFsmProof.dropTransition` and composing with
     `FleetStoreWorldRefineProof.onix_mesh_drop_nssa_refines_model`, DAG acyclicity, and terminal
     absorption across all arbitrary 64-bit `(fromS, toS)` and arbitrary `(stackMem0 : Mem)`.
2. **`rising_tide_promotion_gate`** (`risingTideX86Bytes`, `246 B`, `63` insns, `64 B` stack):
   - Universal refinement of `FleetRisingTideProof.evalPromotionGate` across all 6 SysV ABI
     64-bit arguments `(req, ver, sub, stale, nc, ov)` and arbitrary `(mem0, stackMem0)`, plus
     anti-substitution & empty-non-claims denial laws directly on the machine bytes.
3. **`onixos_rescue_guard`** (`rescueGuardX86Bytes`, `363 B`, `104` insns, `96 B` stack):
   - Universal refinement of `FleetAntiLockoutProof.evalRescueGuard` over arbitrary byte-addressed
     64-byte request buffer `[req, req+64)` and 32-byte audit buffer `[audit, audit+32)`, proving
     exact audit word 0 = decision, strict caller-memory frame preservation outside `[audit, audit+32)`,
     and read-only request preservation when disjoint from `[audit, audit+32)`.
4. **`aspen_quorum_auth`** (`quorumAuthX86Bytes`, `807 B`, `233` insns, `128 B` stack, 2 bounded loops):
   - Universal refinement of `FleetQuorumAuthProof.evalQuorumAuth` over arbitrary 128-byte request
     buffer `[req, req+128)` (including both bounded signature-slot and unused-slot loops!), exact
     audit word 0 = decision, frame preservation, and composition with
     `FleetStoreWorldRefineProof.quorum_auth_composed_with_verified_sig_producer`.
5. **`mantle_seal_verify`** (`mantleSealX86Bytes`, `1,523 B`, `383` insns, `208 B` stack, 1 bounded loop):
   - Universal refinement of `FleetMantleSealProof.evalMantleSeal` over arbitrary 512-byte request
     buffer `[req, req+512)` (including constant-time 256-bit NAR digest diff, bounded symlink
     byte-scanner loop, `/dev/null` 9-byte CT check, and `/nix/store/<entry>` 12-byte check!),
     exact audit word 0 = decision, frame preservation, and composition with
     `FleetStoreWorldRefineProof.mantle_seal_composed_with_crypto_producers`.
6. **Fail-Closed 1-Byte Tamper Negative Controls:**
   - Proves 1-byte opcode tamper rejects `decodeProgram` on ALL 5 Fleet binaries, and proves
     valid-decoding 1-byte immediate tampers on `meshX86Bytes` and `risingTideX86Bytes` break
     behavioral refinement!

Triple-kernel verified: Lean 4.35 + `nanoda_bin` (strict 8 MiB stack) +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FleetX86_64ByteProof

open NobleMemSem (Mem memFramePreserved writeU8 MemRange readU64 readU32 readU8Bv writeU64
  inRangeSpanB inAnyRangeSpanB noWrapB rangesDisjointB inRange)
open X86_64MemSem (
  Reg Reg8 OpSize AluOp ShiftSize ShiftOp ShiftCount CondCode MemAddr
  X86MemInstr DecodedMemInstr Flags MemAbiInitState MemAbiPostState MemState
  getReg64 setReg64 setReg32 getReg32 getReg8 setReg8
  localStackRange canReadCaller
  readMem8Checked readMem32Checked readMem64Checked writeMem64Checked
  evalCond evalMemAddr aluEval execShift64 execMemInstr
  decodeProgram findInstr initMemStateFromAbiWithStack
  execMemLoop execX86MemAbiWithStack execMemInstr_frame_preserved)
open FleetOnixMeshFsmProof (dropTransition drop_transition_range_binary
  drop_transition_strictly_increasing drop_transition_terminal_states_absorbing)
open FleetRisingTideProof (PromotionGateInput evalPromotionGate
  promotion_gate_substitution_always_denied promotion_gate_empty_non_claims_always_denied)
open FleetAntiLockoutProof (RescueGuardInput evalRescueGuard
  rescue_guard_admitted_preserves_allowlist rescue_guard_admitted_preserves_two_channels)
open FleetQuorumAuthProof (SigSlot QuorumInput evalSlotStep evalSigSlots distinctShardMask
  popcount4 slotIsZero unusedSlotsZero evalQuorumAuth)
open FleetMantleSealProof (NarDigest MantleSealInput devNullBytes nixStorePrefixBytes
  storeEntryStartOk ctDigestDiff ctBytesDiff scanSymlinkLoop scanSymlink evalMantleSeal)
open FleetStoreWorldRefineProof (
  onixMeshDropMemProg onix_mesh_drop_nssa_refines_model
  risingTideGateMemProg rising_tide_gate_nssa_refines_model
  rescueGuardInputOfMem onixosRescueGuardMemProg onixos_rescue_guard_nssa_refines_model
  quorumInputOfMem aspenQuorumAuthMemProg aspen_quorum_auth_nssa_refines_model
  quorum_auth_composed_with_verified_sig_producer
  readMemBytesFrom readMemBytes mantleSealInputOfMem mantleSealVerifyMemProg
  mantle_seal_verify_nssa_refines_model mantle_seal_composed_with_crypto_producers)

/-! ============================================================================
    SECTION 1: Unified-Stack Execution Over Trusted `X86_64MemSem.execMemInstr`
    ============================================================================ -/

/-- Execute one `X86_64MemSem.X86MemInstr` using a unified contiguous local stack frame
    `[rsp0 - stackAlloc, rsp0)` for both `push`/`pop` and `sub rsp`/`add rsp` spill slots.
    EVERY non-`push`/`pop` instruction delegates directly to `X86_64MemSem.execMemInstr`! -/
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

/-- Fuel-bounded execution loop over `X86_64MemSem.decodeProgram` output using `execUnifiedInstr`. -/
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

/-- Top-level System V AMD64 machine-byte entry point over `X86_64MemSem.decodeProgram`. -/
def execUnifiedMemAbi (bs : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) (stackMem0 : Mem) : Option MemAbiPostState :=
  match decodeProgram bs with
  | none      => none
  | some prog =>
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack writable stackMem0 init)

private theorem execUnifiedInstr_mem_frame (st st' : MemState) (ins : X86MemInstr)
    (h : execUnifiedInstr st ins = some st') :
    memFramePreserved st.mem st'.mem st.writable ∧ st'.writable = st.writable := by
  unfold execUnifiedInstr at h
  split at h
  · split at h
    · cases h; exact ⟨fun _ _ => rfl, rfl⟩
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
  | succ fuel ih =>
      intro pc st post h
      unfold execUnifiedLoop at h
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some di =>
          rw [hfind] at h; dsimp only at h
          split at h
          · split at h
            · cases h; exact fun _ _ => rfl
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
                exact fun addr hno => (hfr2 addr hno).trans (hfr1 addr hno)

/-- **Universal Caller-Memory Frame Preservation (`execUnifiedMemAbi_frame_preserved`)**:
    For ANY byte image `bs`, ANY `writable` list, ANY fuel, ANY `init`, and ANY `stackMem0`,
    every address outside `writable` is preserved identically! -/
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

/-! ### Basic-Block Checkers & Loop Stepping Combinators -/

private def isControlMemInstr : X86MemInstr → Bool
  | .ret     => true
  | .jmp _   => true
  | .jcc _ _ => true
  | _        => false

private def execStraight : List X86MemInstr → MemState → Option MemState
  | [], st => some st
  | ins :: rest, st =>
      match execUnifiedInstr st ins with
      | none     => none
      | some st' => execStraight rest st'

private theorem execStraight_cons (x : X86MemInstr) (xs : List X86MemInstr) (st : MemState) :
    execStraight (x :: xs) st =
      match execUnifiedInstr st x with
      | none     => none
      | some st1 => execStraight xs st1 := rfl

private theorem execStraight_append (xs ys : List X86MemInstr) (st : MemState) :
    execStraight (xs ++ ys) st =
      match execStraight xs st with
      | none     => none
      | some st1 => execStraight ys st1 := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execStraight]
      cases execUnifiedInstr st x with
      | none     => rfl
      | some st1 => exact ih st1

private def checkStraightBlock (prog : List DecodedMemInstr) :
    Nat → Nat → List X86MemInstr → Bool
  | pc, pcEnd, [] => pc == pcEnd
  | pc, pcEnd, ins :: rest =>
      match findInstr prog pc with
      | none => false
      | some di =>
          !isControlMemInstr di.instr &&
          di.instr == ins &&
          checkStraightBlock prog di.nextPc pcEnd rest

private def checkCtrlAt (prog : List DecodedMemInstr) (pc nextPc : Nat) (ins : X86MemInstr) : Bool :=
  findInstr prog pc == some { offset := pc, nextPc := nextPc, instr := ins }

private theorem checkCtrlAt_sound {prog pc nextPc ins}
    (h : checkCtrlAt prog pc nextPc ins = true) :
    findInstr prog pc = some { offset := pc, nextPc := nextPc, instr := ins } := by
  unfold checkCtrlAt at h; exact eq_of_beq h

private theorem execUnifiedLoop_step_nonctrl (fuel : Nat) (prog : List DecodedMemInstr)
    (pc : Nat) (retAddr : BitVec 64) (st st1 : MemState) (di : DecodedMemInstr)
    (hfind : findInstr prog pc = some di)
    (hNotCtrl : isControlMemInstr di.instr = false)
    (hstep : execUnifiedInstr st di.instr = some st1) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      execUnifiedLoop fuel prog di.nextPc retAddr st1 := by
  cases di with
  | mk off next ins =>
      simp only at hNotCtrl hstep
      generalize hR : execUnifiedLoop fuel prog next retAddr st1 = rhs
      unfold execUnifiedLoop
      rw [hfind]; dsimp only
      split
      · cases hNotCtrl
      · cases hNotCtrl
      · cases hNotCtrl
      · rw [hstep]; dsimp only; exact hR

private theorem execUnifiedLoop_of_straight_block (prog : List DecodedMemInstr)
    (retAddr : BitVec 64) :
    ∀ (instrs : List X86MemInstr) (pc pcEnd fuel : Nat) (st st' : MemState),
      checkStraightBlock prog pc pcEnd instrs = true →
      execStraight instrs st = some st' →
      execUnifiedLoop (instrs.length + fuel) prog pc retAddr st =
        execUnifiedLoop fuel prog pcEnd retAddr st' := by
  intro instrs
  induction instrs with
  | nil =>
      intro pc pcEnd fuel st st' hchk hst
      simp only [checkStraightBlock, beq_iff_eq] at hchk
      simp only [execStraight, Option.some.injEq] at hst
      subst hchk hst; simp
  | cons ins rest ih =>
      intro pc pcEnd fuel st st' hchk hst
      unfold checkStraightBlock at hchk
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at hchk; cases hchk
      | some di =>
          rw [hfind] at hchk
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨hNotCtrl, hInsEq⟩, hRestChk⟩
          unfold execStraight at hst
          cases hstep : execUnifiedInstr st ins with
          | none => rw [hstep] at hst; cases hst
          | some st1 =>
              rw [hstep] at hst
              have hlen : (ins :: rest).length + fuel = (rest.length + fuel) + 1 := by
                simp only [List.length_cons]; omega
              rw [hlen, execUnifiedLoop_step_nonctrl (rest.length + fuel) prog pc retAddr st st1 di
                    hfind hNotCtrl (hInsEq.symm ▸ hstep)]
              exact ih di.nextPc pcEnd fuel st1 st' hRestChk hst

private theorem execUnifiedLoop_fuel_mono (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (f1 f2 pc : Nat) (st : MemState) (post : MemAbiPostState),
      f1 ≤ f2 →
      execUnifiedLoop f1 prog pc retAddr st = some post →
      execUnifiedLoop f2 prog pc retAddr st = some post := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f1 ih =>
      intro f2 pc st post hle h
      cases f2 with
      | zero => omega
      | succ f2 =>
          unfold execUnifiedLoop at h ⊢
          cases hfind : findInstr prog pc with
          | none => rw [hfind] at h; cases h
          | some di =>
              rw [hfind] at h; dsimp only at h ⊢
              revert h; split
              · intro h; exact h
              · intro h; exact ih f2 _ st post (by omega) h
              · intro h
                split at h
                · exact ih f2 _ st post (by omega) h
                · exact ih f2 _ st post (by omega) h
                · cases h
              · intro h
                cases hstep : execUnifiedInstr st _ with
                | none => rw [hstep] at h; cases h
                | some st' =>
                    rw [hstep] at h; exact ih f2 di.nextPc st' post (by omega) h

private theorem execUnifiedLoop_jcc_true {prog retAddr fuel pc nextPc cc tgt st}
    (hfind : checkCtrlAt prog pc nextPc (.jcc cc tgt) = true)
    (hcc : evalCond cc st.flags = some true) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      execUnifiedLoop fuel prog tgt retAddr st := by
  conv => lhs; unfold execUnifiedLoop
  rw [checkCtrlAt_sound hfind]; dsimp only; rw [hcc]

private theorem execUnifiedLoop_jcc_false {prog retAddr fuel pc nextPc cc tgt st}
    (hfind : checkCtrlAt prog pc nextPc (.jcc cc tgt) = true)
    (hcc : evalCond cc st.flags = some false) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      execUnifiedLoop fuel prog nextPc retAddr st := by
  conv => lhs; unfold execUnifiedLoop
  rw [checkCtrlAt_sound hfind]; dsimp only; rw [hcc]

private theorem execUnifiedLoop_jmp {prog retAddr fuel pc nextPc tgt st}
    (hfind : checkCtrlAt prog pc nextPc (.jmp tgt) = true) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      execUnifiedLoop fuel prog tgt retAddr st := by
  conv => lhs; unfold execUnifiedLoop
  rw [checkCtrlAt_sound hfind]

private theorem execUnifiedLoop_ret {prog retAddr fuel pc nextPc st}
    (hfind : checkCtrlAt prog pc nextPc .ret = true)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc = 0) (hf : st.fault = false) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      some { rax := st.rax, rbx := st.rbx, rbp := st.rbp,
             r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
             rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem } := by
  unfold execUnifiedLoop; rw [checkCtrlAt_sound hfind]
  simp [hd, hs, ha, hf]

/-- Helper for advancing a `∃ post, execUnifiedLoop fuel ... = some post ∧ P post` goal
    through a straight-line basic block with explicit fuel budget. -/
private theorem execUnifiedLoop_via_block {prog retAddr pc pcEnd fuel st instrs}
    {P : MemAbiPostState → Prop}
    (hchk : checkStraightBlock prog pc pcEnd instrs = true)
    {st' : MemState} (hst : execStraight instrs st = some st')
    (hf : instrs.length ≤ fuel)
    (hnext : ∃ post, execUnifiedLoop (fuel - instrs.length) prog pcEnd retAddr st' = some post ∧ P post) :
    ∃ post, execUnifiedLoop fuel prog pc retAddr st = some post ∧ P post := by
  have heq : fuel = instrs.length + (fuel - instrs.length) := by omega
  rw [heq, execUnifiedLoop_of_straight_block prog retAddr instrs pc pcEnd (fuel - instrs.length) st st' hchk hst]
  exact hnext

/-! ### BitVec, Memory & Stack-Slot Non-Interference Algebra -/

private theorem bv64_toNat_of_lt (n p : Nat) (h1 : n < 2 ^ p) (h2 : p ≤ 64) :
    (BitVec.ofNat 64 n).toNat = n :=
  Eq.trans (BitVec.toNat_ofNat n 64)
    (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)))

private theorem bv64_15180_toNat : (0x0000000000015180#64 : BitVec 64).toNat = 86400 :=
  bv64_toNat_of_lt 86400 17 (by omega) (by decide)

private theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hlt : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_sub]; omega

private theorem bv64_add_nat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem bv64_sub_nat_toNat {a : BitVec 64} {k : Nat} (h : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub_sub_nat (x : BitVec 64) (a b : Nat) (hab : a + b < 2 ^ 64) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have ha : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have hab' : (a + b) % 2 ^ 64 = a + b := Nat.mod_eq_of_lt hab
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ha, hb, hab']

private theorem bv64_add_neg_disp (x : BitVec 64) (d : Nat) (hd : d < 2 ^ 64) :
    x + BitVec.ofNat 64 (2 ^ 64 - d) = x - BitVec.ofNat 64 d := by
  have h1 : BitVec.ofNat 64 (2 ^ 64 - d) = -BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    by_cases h0 : d = 0
    · subst h0; simp
    · have hd1 : d % 2 ^ 64 = d := Nat.mod_eq_of_lt hd
      have hd2 : (2 ^ 64 - d) % 2 ^ 64 = 2 ^ 64 - d := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_neg, BitVec.toNat_ofNat, hd1, hd2]
  rw [h1, ← BitVec.sub_eq_add_neg]

private theorem readU64_writeU64_same (m : Mem) (a v : BitVec 64) (hnw : a.toNat + 8 ≤ 2 ^ 64) :
    readU64 (writeU64 m a v) a = v := by
  have hne : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have ht := congrArg BitVec.toNat heq
    rw [bv64_add_nat_toNat (by omega), bv64_add_nat_toNat (by omega)] at ht; omega
  have hget : ∀ k : Nat, k < 8 →
      writeU64 m a v (a + BitVec.ofNat 64 k) = UInt8.ofBitVec (BitVec.extractLsb' (8 * k) 8 v) := by
    intro k hk
    unfold writeU64 NobleMemSem.writeU8Bv NobleMemSem.writeU8
    have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [BitVec.add_zero]
      simp [beq_false_of_ne (hne 0 7 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 6 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 5 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 4 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 3 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 2 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 1 (by decide) (by decide) (by decide)).symm]
    · simp [beq_false_of_ne (hne 1 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 4 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 3 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 2 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 2 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 4 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 3 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 3 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 4 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 4 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 4 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 4 5 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 5 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 5 6 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 6 7 (by decide) (by decide) (by decide))]
    · simp
  unfold readU64
  have h0 := hget 0 (by decide); rw [BitVec.add_zero] at h0
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hsh : ∀ (b : BitVec 8) (k : Nat), k < 64 →
      (BitVec.zeroExtend 64 b <<< BitVec.ofNat 64 k).getLsbD i =
        if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
    intro b k hk
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show (BitVec.zeroExtend 64 b <<< BitVec.ofNat 64 k).getLsbD i =
             (BitVec.zeroExtend 64 b <<< k).getLsbD i by simp [BitVec.getLsbD_shiftLeft, hkNat]]
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < k
    · simp [hi, hlt, show ¬(k ≤ i ∧ i < k + 8) by omega]
    · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
        BitVec.getLsbD_setWidth, show i - k < 64 by omega]
      by_cases h8 : i < k + 8
      · simp [show k ≤ i ∧ i < k + 8 by omega]
      · simp [show ¬(k ≤ i ∧ i < k + 8) by omega, BitVec.getLsbD_of_ge b (i - k) (by omega)]
  have hex : ∀ (k : Nat) (j : Nat), j < 8 →
      (BitVec.extractLsb' (8 * k) 8 v).getLsbD j = v.getLsbD (8 * k + j) := by
    intro k j hj; simp [BitVec.getLsbD_extractLsb', hj]
  simp only [BitVec.getLsbD_or, UInt8.toBitVec_ofBitVec,
    hsh _ 8 (by decide), hsh _ 16 (by decide), hsh _ 24 (by decide),
    hsh _ 32 (by decide), hsh _ 40 (by decide), hsh _ 48 (by decide), hsh _ 56 (by decide),
    Nat.reduceAdd]
  by_cases h1 : i < 8
  · simp [BitVec.zeroExtend, hi, h1,
      show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
      show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
      show ¬(56 ≤ i) by omega]
  · have hz0 : (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)).getLsbD i = false := by
      simp [BitVec.zeroExtend, hi, BitVec.getLsbD_of_ge (BitVec.extractLsb' 0 8 v) i (by omega)]
    rw [hz0]
    by_cases h2 : i < 16
    · simp [show 8 ≤ i ∧ i < 16 by omega, hex 1 (i - 8) (by omega), show 8 * 1 + (i - 8) = i by omega,
        show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · by_cases h3 : i < 24
      · simp [show 16 ≤ i ∧ i < 24 by omega, hex 2 (i - 16) (by omega), show 8 * 2 + (i - 16) = i by omega,
          show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
          show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
          show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
      · by_cases h4 : i < 32
        · simp [show 24 ≤ i ∧ i < 32 by omega, hex 3 (i - 24) (by omega), show 8 * 3 + (i - 24) = i by omega,
            show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
            show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
            show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
        · by_cases h5 : i < 40
          · simp [show 32 ≤ i ∧ i < 40 by omega, hex 4 (i - 32) (by omega), show 8 * 4 + (i - 32) = i by omega,
              show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
              show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
              show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
          · by_cases h6 : i < 48
            · simp [show 40 ≤ i ∧ i < 48 by omega, hex 5 (i - 40) (by omega), show 8 * 5 + (i - 40) = i by omega,
                show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
            · by_cases h7 : i < 56
              · simp [show 48 ≤ i ∧ i < 56 by omega, hex 6 (i - 48) (by omega), show 8 * 6 + (i - 48) = i by omega,
                  show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                  show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                  show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
              · simp [show 56 ≤ i ∧ i < 64 by omega, hex 7 (i - 56) (by omega), show 8 * 7 + (i - 56) = i by omega,
                  show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                  show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                  show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega]

private theorem writeU64_outside_nat (m : Mem) (base v a : BitVec 64)
    (hnw : base.toNat + 8 ≤ 2 ^ 64)
    (hout : a.toNat < base.toNat ∨ base.toNat + 8 ≤ a.toNat) :
    writeU64 m base v a = m a := by
  have hne : ∀ k : Nat, k < 8 → a ≠ base + BitVec.ofNat 64 k := by
    intro k hk heq
    have ht := congrArg BitVec.toNat heq
    rw [bv64_add_nat_toNat (by omega)] at ht; omega
  unfold writeU64 NobleMemSem.writeU8Bv NobleMemSem.writeU8
  have h0 : a ≠ base := by simpa using hne 0 (by decide)
  simp [beq_false_of_ne h0,
        beq_false_of_ne (hne 1 (by decide)), beq_false_of_ne (hne 2 (by decide)),
        beq_false_of_ne (hne 3 (by decide)), beq_false_of_ne (hne 4 (by decide)),
        beq_false_of_ne (hne 5 (by decide)), beq_false_of_ne (hne 6 (by decide)),
        beq_false_of_ne (hne 7 (by decide))]

private theorem readU64_writeU64_disj_nat (m : Mem) (a1 a2 v : BitVec 64)
    (hnw1 : a1.toNat + 8 ≤ 2 ^ 64) (hnw2 : a2.toNat + 8 ≤ 2 ^ 64)
    (hdisj : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    readU64 (writeU64 m a2 v) a1 = readU64 m a1 := by
  have hbyte : ∀ k : Nat, k < 8 → writeU64 m a2 v (a1 + BitVec.ofNat 64 k) = m (a1 + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeU64_outside_nat m a2 v _ hnw2
    rw [bv64_add_nat_toNat (by omega)]; omega
  have h0 := hbyte 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU64
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem readU64_writeU64_stack_ne (m : Mem) (rsp0 v : BitVec 64) {k1 k2 : Nat}
    (hk1 : 8 ≤ k1) (hk2 : 8 ≤ k2) (h1 : k1 ≤ rsp0.toNat) (h2 : k2 ≤ rsp0.toNat)
    (hm1 : k1 % 8 = 0) (hm2 : k2 % 8 = 0) (hne : k1 ≠ k2) :
    readU64 (writeU64 m (rsp0 - BitVec.ofNat 64 k2) v) (rsp0 - BitVec.ofNat 64 k1) =
      readU64 m (rsp0 - BitVec.ofNat 64 k1) := by
  have hr := rsp0.isLt
  apply readU64_writeU64_disj_nat
  · rw [bv64_sub_nat_toNat h1]; omega
  · rw [bv64_sub_nat_toNat h2]; omega
  · rw [bv64_sub_nat_toNat h1, bv64_sub_nat_toNat h2]; omega

private theorem inRangeSpanB_of_nat {a base : BitVec 64} {span len : Nat}
    (_hSpanPos : 0 < span) (hSpanLe : span ≤ len) (hLenLt : len < 2 ^ 64)
    (hlo : base.toNat ≤ a.toNat) (hhi : a.toNat + span ≤ base.toNat + len) :
    inRangeSpanB a span (base, BitVec.ofNat 64 len) = true := by
  unfold inRangeSpanB
  have ha := a.isLt
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt]
  have hspanNat : (BitVec.ofNat 64 span).toNat = span := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub1 : (a - base).toNat = a.toNat - base.toNat := bv64_sub_toNat hlo
  have hsub2 : (BitVec.ofNat 64 len - BitVec.ofNat 64 span).toNat = len - span := by
    rw [bv64_sub_toNat (by rw [hlenNat, hspanNat]; exact hSpanLe), hlenNat, hspanNat]
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, hlenNat, hspanNat, hsub1, hsub2]
  omega

/-- Caller stack-frame disjointness predicate: local stack `[rsp0 - stackBytes, rsp0)` does not
    overlap any caller-readable or caller-writable range (so every `[rbp - d]` spill hits
    `st.stackMem` with zero caller interference). -/
def StackDisjointFromRanges (rsp0 : BitVec 64) (stackBytes : Nat) (rs : List MemRange) : Prop :=
  stackBytes ≤ rsp0.toNat ∧
  ∀ r ∈ rs, r.1.toNat + r.2.toNat ≤ 2 ^ 64 ∧
    (r.1.toNat + r.2.toNat ≤ rsp0.toNat - stackBytes ∨ rsp0.toNat ≤ r.1.toNat)

private theorem inRangeSpanB_false_of_disj {a : BitVec 64} {span : Nat} {r : MemRange}
    (_hSpanPos : 0 < span) (hSpanLt : span < 2 ^ 64) (_haNW : a.toNat + span ≤ 2 ^ 64) (hrNW : r.1.toNat + r.2.toNat ≤ 2 ^ 64)
    (hDisj : r.1.toNat + r.2.toNat ≤ a.toNat ∨ a.toNat + span ≤ r.1.toNat) :
    inRangeSpanB a span r = false := by
  cases h : inRangeSpanB a span r with
  | false => rfl
  | true =>
      exfalso
      unfold inRangeSpanB at h
      simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩
      have ha := a.isLt
      have hspanNat : (BitVec.ofNat 64 span).toNat = span := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSpanLt]
      rw [hspanNat] at h1
      have hsub2 : (r.2 - BitVec.ofNat 64 span).toNat = r.2.toNat - span := by
        rw [bv64_sub_toNat (by rw [hspanNat]; exact h1), hspanNat]
      rw [hsub2] at h2
      by_cases hle : r.1.toNat ≤ a.toNat
      · rw [bv64_sub_toNat hle] at h2; omega
      · have hwrap : (a - r.1).toNat = 2 ^ 64 - r.1.toNat + a.toNat := by
          have ha := a.isLt; rw [BitVec.toNat_sub]; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hwrap] at h2; omega

private theorem inAnyRangeSpanB_false_of_stackDisj {rsp0 a : BitVec 64} {stackBytes span : Nat}
    {rs : List MemRange} (hDisj : StackDisjointFromRanges rsp0 stackBytes rs)
    (hSpanPos : 0 < span)
    (hlo : rsp0.toNat - stackBytes ≤ a.toNat) (hhi : a.toNat + span ≤ rsp0.toNat) :
    inAnyRangeSpanB a span rs = false := by
  have hrsp := rsp0.isLt
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      have hR := hDisj.2 r (by simp)
      have hRest : StackDisjointFromRanges rsp0 stackBytes rest := ⟨hDisj.1, fun x hx => hDisj.2 x (by simp [hx])⟩
      have hf : inRangeSpanB a span r = false :=
        inRangeSpanB_false_of_disj hSpanPos (by omega) (by omega) hR.1 (by omega)
      unfold inAnyRangeSpanB
      simp only [List.any_cons, hf, Bool.false_or]
      exact ih hRest

private theorem inAnyRangeSpanB_of_mem {a : BitVec 64} {span : Nat} {r : MemRange} {rs : List MemRange}
    (hmem : r ∈ rs) (hin : inRangeSpanB a span r = true) :
    inAnyRangeSpanB a span rs = true := by
  induction rs with
  | nil => cases hmem
  | cons x xs ih =>
      unfold inAnyRangeSpanB
      rcases List.mem_cons.mp hmem with rfl | htl
      · rw [hin]; rfl
      · rw [ih htl]; simp

private theorem canReadCaller_false_of_stack {st : MemState} {stackBytes : Nat} {a : BitVec 64}
    (hRd : StackDisjointFromRanges st.rsp0 stackBytes st.readable)
    (hWr : StackDisjointFromRanges st.rsp0 stackBytes st.writable)
    (hlo : st.rsp0.toNat - stackBytes ≤ a.toNat) (hhi : a.toNat + 8 ≤ st.rsp0.toNat) :
    canReadCaller st a 8 = false := by
  unfold canReadCaller
  rw [inAnyRangeSpanB_false_of_stackDisj hRd (by decide) hlo hhi,
      inAnyRangeSpanB_false_of_stackDisj hWr (by decide) hlo hhi]; rfl

private theorem writeU64Cond_false (m : Mem) (a v : BitVec 64) :
    NobleMemSem.writeU64Cond false m a v = m := rfl

private theorem writeU64Cond_true (m : Mem) (a v : BitVec 64) :
    NobleMemSem.writeU64Cond true m a v = writeU64 m a v := rfl

private theorem readMem64Checked_stack {st : MemState} {stackBytes : Nat} {k : Nat}
    (_hPos : 0 < stackBytes) (hLt : stackBytes < 2 ^ 64)
    (hRsp : st.rsp = st.rsp0 - BitVec.ofNat 64 stackBytes) (hAlloc : st.stackAlloc = stackBytes)
    (hRd : StackDisjointFromRanges st.rsp0 stackBytes st.readable)
    (hWr : StackDisjointFromRanges st.rsp0 stackBytes st.writable)
    (hkLo : 8 ≤ k) (hkHi : k ≤ stackBytes) :
    readMem64Checked st (st.rsp0 - BitVec.ofNat 64 k) =
      (readU64 st.stackMem (st.rsp0 - BitVec.ofNat 64 k), st) := by
  have hrGe : stackBytes ≤ st.rsp0.toNat := hRd.1
  have hANat : (st.rsp0 - BitVec.ofNat 64 k).toNat = st.rsp0.toNat - k := bv64_sub_nat_toNat (by omega)
  have hRNat : st.rsp.toNat = st.rsp0.toNat - stackBytes := by rw [hRsp]; exact bv64_sub_nat_toNat hrGe
  have hNC : canReadCaller st (st.rsp0 - BitVec.ofNat 64 k) 8 = false :=
    canReadCaller_false_of_stack hRd hWr (by rw [hANat]; omega) (by rw [hANat]; omega)
  have hInS : inRangeSpanB (st.rsp0 - BitVec.ofNat 64 k) 8 (localStackRange st) = true := by
    unfold localStackRange; rw [hAlloc]
    exact inRangeSpanB_of_nat (by decide) (by omega) hLt (by rw [hANat, hRNat]; omega) (by rw [hANat, hRNat]; omega)
  unfold readMem64Checked
  rw [hNC]
  split
  · rename_i h0; omega
  · simp only [hInS, Bool.false_or, Bool.not_true, Bool.or_false, Bool.cond_false]

private theorem writeMem64Checked_stack {st : MemState} {stackBytes : Nat} {k : Nat} (v : BitVec 64)
    (_hPos : 0 < stackBytes) (hLt : stackBytes < 2 ^ 64)
    (hRsp : st.rsp = st.rsp0 - BitVec.ofNat 64 stackBytes) (hAlloc : st.stackAlloc = stackBytes)
    (hWr : StackDisjointFromRanges st.rsp0 stackBytes st.writable)
    (hkLo : 8 ≤ k) (hkHi : k ≤ stackBytes) :
    writeMem64Checked st (st.rsp0 - BitVec.ofNat 64 k) v =
      { st with stackMem := writeU64 st.stackMem (st.rsp0 - BitVec.ofNat 64 k) v } := by
  have hrGe : stackBytes ≤ st.rsp0.toNat := hWr.1
  have hANat : (st.rsp0 - BitVec.ofNat 64 k).toNat = st.rsp0.toNat - k := bv64_sub_nat_toNat (by omega)
  have hRNat : st.rsp.toNat = st.rsp0.toNat - stackBytes := by rw [hRsp]; exact bv64_sub_nat_toNat hrGe
  have hNW : inAnyRangeSpanB (st.rsp0 - BitVec.ofNat 64 k) 8 st.writable = false :=
    inAnyRangeSpanB_false_of_stackDisj hWr (by decide) (by rw [hANat]; omega) (by rw [hANat]; omega)
  have hInS : inRangeSpanB (st.rsp0 - BitVec.ofNat 64 k) 8 (localStackRange st) = true := by
    unfold localStackRange; rw [hAlloc]
    exact inRangeSpanB_of_nat (by decide) (by omega) hLt (by rw [hANat, hRNat]; omega) (by rw [hANat, hRNat]; omega)
  unfold writeMem64Checked
  rw [hNW]
  split
  · rename_i h0; omega
  · simp only [hInS, Bool.not_false, Bool.true_and, Bool.false_or, Bool.not_true, Bool.or_false,
      writeU64Cond_false, writeU64Cond_true]

private theorem readMem64Checked_caller {st : MemState} {a : BitVec 64}
    (hCan : canReadCaller st a 8 = true) :
    readMem64Checked st a = (readU64 st.mem a, st) := by
  unfold readMem64Checked
  rw [hCan]
  split <;> simp only [Bool.true_or, Bool.not_true, Bool.or_false, Bool.cond_true]

private theorem readMem32Checked_caller {st : MemState} {a : BitVec 64}
    (hCan : canReadCaller st a 4 = true) :
    readMem32Checked st a = (readU32 st.mem a, st) := by
  unfold readMem32Checked
  rw [hCan]
  split <;> simp only [Bool.true_or, Bool.not_true, Bool.or_false, Bool.cond_true]

private theorem readMem8Checked_caller {st : MemState} {a : BitVec 64}
    (hCan : canReadCaller st a 1 = true) :
    readMem8Checked st a = (readU8Bv st.mem a, st) := by
  unfold readMem8Checked
  rw [hCan]
  split <;> simp only [Bool.true_or, Bool.not_true, Bool.or_false, Bool.cond_true]

private theorem writeMem64Checked_caller {st : MemState} {a v : BitVec 64}
    (hWr : inAnyRangeSpanB a 8 st.writable = true) :
    writeMem64Checked st a v = { st with mem := writeU64 st.mem a v } := by
  unfold writeMem64Checked
  rw [hWr]
  split <;> simp only [Bool.not_true, Bool.false_and, Bool.true_or, Bool.or_false,
    writeU64Cond_false, writeU64Cond_true]

private theorem readMem64Checked_of_readable {readable : List MemRange} {a : BitVec 64}
    (hIn : inAnyRangeSpanB a 8 readable = true) {st : MemState} (hRd : st.readable = readable) :
    readMem64Checked st a = (readU64 st.mem a, st) :=
  readMem64Checked_caller (by unfold canReadCaller; rw [hRd, hIn]; rfl)

private theorem readMem32Checked_of_readable {readable : List MemRange} {a : BitVec 64}
    (hIn : inAnyRangeSpanB a 4 readable = true) {st : MemState} (hRd : st.readable = readable) :
    readMem32Checked st a = (readU32 st.mem a, st) :=
  readMem32Checked_caller (by unfold canReadCaller; rw [hRd, hIn]; rfl)

private theorem readMem8Checked_of_readable {readable : List MemRange} {a : BitVec 64}
    (hIn : inAnyRangeSpanB a 1 readable = true) {st : MemState} (hRd : st.readable = readable) :
    readMem8Checked st a = (readU8Bv st.mem a, st) :=
  readMem8Checked_caller (by unfold canReadCaller; rw [hRd, hIn]; rfl)

private theorem writeMem64Checked_of_writable {writable : List MemRange} {a : BitVec 64}
    (hIn : inAnyRangeSpanB a 8 writable = true) {st : MemState} {v : BitVec 64} (hWr : st.writable = writable) :
    writeMem64Checked st a v = { st with mem := writeU64 st.mem a v } :=
  writeMem64Checked_caller (by rw [hWr]; exact hIn)

private theorem readMem64Checked_stack_of {rsp0 : BitVec 64} {stackBytes k : Nat}
    {readable writable : List MemRange}
    (hPos : 0 < stackBytes) (hLt : stackBytes < 2 ^ 64)
    (hRdDisj : StackDisjointFromRanges rsp0 stackBytes readable)
    (hWrDisj : StackDisjointFromRanges rsp0 stackBytes writable)
    (hkLo : 8 ≤ k) (hkHi : k ≤ stackBytes)
    {st : MemState}
    (hRsp : st.rsp = rsp0 - BitVec.ofNat 64 stackBytes)
    (hRsp0 : st.rsp0 = rsp0)
    (hAlloc : st.stackAlloc = stackBytes)
    (hRd : st.readable = readable)
    (hWr : st.writable = writable) :
    readMem64Checked st (rsp0 - BitVec.ofNat 64 k) =
      (readU64 st.stackMem (rsp0 - BitVec.ofNat 64 k), st) := by
  rw [← hRsp0]
  exact readMem64Checked_stack hPos hLt (by rw [hRsp0]; exact hRsp) hAlloc
    (by rw [hRsp0, hRd]; exact hRdDisj) (by rw [hRsp0, hWr]; exact hWrDisj) hkLo hkHi

private theorem writeMem64Checked_stack_of {rsp0 : BitVec 64} {stackBytes k : Nat}
    {writable : List MemRange}
    (hPos : 0 < stackBytes) (hLt : stackBytes < 2 ^ 64)
    (hWrDisj : StackDisjointFromRanges rsp0 stackBytes writable)
    (hkLo : 8 ≤ k) (hkHi : k ≤ stackBytes)
    {st : MemState} {v : BitVec 64}
    (hRsp : st.rsp = rsp0 - BitVec.ofNat 64 stackBytes)
    (hRsp0 : st.rsp0 = rsp0)
    (hAlloc : st.stackAlloc = stackBytes)
    (hWr : st.writable = writable) :
    writeMem64Checked st (rsp0 - BitVec.ofNat 64 k) v =
      { st with stackMem := writeU64 st.stackMem (rsp0 - BitVec.ofNat 64 k) v } := by
  rw [← hRsp0]
  exact writeMem64Checked_stack v hPos hLt (by rw [hRsp0]; exact hRsp) hAlloc
    (by rw [hRsp0, hWr]; exact hWrDisj) hkLo hkHi

/-! ### Linear-Time `execStraight` Step Lemmas (Zero Exponential `simp` Blowup) -/

private theorem execStraight_nil (st : MemState) : execStraight [] st = some st := rfl

private theorem execStraight_load64_caller {dst : Reg} {ma : MemAddr} {rest : List X86MemInstr}
    {st : MemState} {a : BitVec 64} {readable : List MemRange}
    (hAddr : evalMemAddr st ma = a)
    (hRd : st.readable = readable)
    (hIn : inAnyRangeSpanB a 8 readable = true) :
    execStraight (.load .w64 dst ma :: rest) st =
      execStraight rest (setReg64 st dst (readU64 st.mem a)) := by
  change (match execUnifiedInstr st (.load .w64 dst ma) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr; dsimp only
  rw [hAddr, readMem64Checked_of_readable hIn hRd]

private theorem execStraight_load32_caller {dst : Reg} {ma : MemAddr} {rest : List X86MemInstr}
    {st : MemState} {a : BitVec 64} {readable : List MemRange}
    (hAddr : evalMemAddr st ma = a)
    (hRd : st.readable = readable)
    (hIn : inAnyRangeSpanB a 4 readable = true) :
    execStraight (.load .w32 dst ma :: rest) st =
      execStraight rest (setReg32 st dst (readU32 st.mem a)) := by
  change (match execUnifiedInstr st (.load .w32 dst ma) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr; dsimp only
  rw [hAddr, readMem32Checked_of_readable hIn hRd]

private theorem execStraight_load8_caller {dst : Reg} {ma : MemAddr} {rest : List X86MemInstr}
    {st : MemState} {a : BitVec 64} {readable : List MemRange}
    (hAddr : evalMemAddr st ma = a)
    (hRd : st.readable = readable)
    (hIn : inAnyRangeSpanB a 1 readable = true) :
    execStraight (.loadZx8 dst ma :: rest) st =
      execStraight rest (setReg64 st dst (BitVec.zeroExtend 64 (readU8Bv st.mem a))) := by
  change (match execUnifiedInstr st (.loadZx8 dst ma) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr; dsimp only
  rw [hAddr, readMem8Checked_of_readable hIn hRd]

private theorem execStraight_load64_stack {dst : Reg} {ma : MemAddr} {rest : List X86MemInstr}
    {st : MemState} {rsp0 : BitVec 64} {stackBytes k : Nat} {readable writable : List MemRange}
    (hAddr : evalMemAddr st ma = rsp0 - BitVec.ofNat 64 k)
    (hPos : 0 < stackBytes) (hLt : stackBytes < 2 ^ 64)
    (hRdDisj : StackDisjointFromRanges rsp0 stackBytes readable)
    (hWrDisj : StackDisjointFromRanges rsp0 stackBytes writable)
    (hkLo : 8 ≤ k) (hkHi : k ≤ stackBytes)
    (hRsp : st.rsp = rsp0 - BitVec.ofNat 64 stackBytes)
    (hRsp0 : st.rsp0 = rsp0) (hAlloc : st.stackAlloc = stackBytes)
    (hRd : st.readable = readable) (hWr : st.writable = writable) :
    execStraight (.load .w64 dst ma :: rest) st =
      execStraight rest (setReg64 st dst (readU64 st.stackMem (rsp0 - BitVec.ofNat 64 k))) := by
  change (match execUnifiedInstr st (.load .w64 dst ma) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr; dsimp only
  rw [hAddr, readMem64Checked_stack_of hPos hLt hRdDisj hWrDisj hkLo hkHi hRsp hRsp0 hAlloc hRd hWr]

private theorem execStraight_store64_stack {src : Reg} {ma : MemAddr} {rest : List X86MemInstr}
    {st : MemState} {rsp0 : BitVec 64} {stackBytes k : Nat} {writable : List MemRange}
    (hAddr : evalMemAddr st ma = rsp0 - BitVec.ofNat 64 k)
    (hPos : 0 < stackBytes) (hLt : stackBytes < 2 ^ 64)
    (hWrDisj : StackDisjointFromRanges rsp0 stackBytes writable)
    (hkLo : 8 ≤ k) (hkHi : k ≤ stackBytes)
    (hRsp : st.rsp = rsp0 - BitVec.ofNat 64 stackBytes)
    (hRsp0 : st.rsp0 = rsp0) (hAlloc : st.stackAlloc = stackBytes)
    (hWr : st.writable = writable) :
    execStraight (.store .w64 ma src :: rest) st =
      execStraight rest { st with stackMem := writeU64 st.stackMem (rsp0 - BitVec.ofNat 64 k) (getReg64 st src) } := by
  change (match execUnifiedInstr st (.store .w64 ma src) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr; dsimp only
  rw [hAddr, writeMem64Checked_stack_of hPos hLt hWrDisj hkLo hkHi hRsp hRsp0 hAlloc hWr]

private theorem execStraight_store64_caller {src : Reg} {ma : MemAddr} {rest : List X86MemInstr}
    {st : MemState} {a : BitVec 64} {writable : List MemRange}
    (hAddr : evalMemAddr st ma = a)
    (hWr : st.writable = writable)
    (hIn : inAnyRangeSpanB a 8 writable = true) :
    execStraight (.store .w64 ma src :: rest) st =
      execStraight rest { st with mem := writeU64 st.mem a (getReg64 st src) } := by
  change (match execUnifiedInstr st (.store .w64 ma src) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr; dsimp only
  rw [hAddr, writeMem64Checked_of_writable hIn hWr]

/-! ### Common Condition-Flag & BitVec Helpers -/

private theorem bv64_subFlags_eq_e (a b : BitVec 64) :
    evalCond .e (X86_64MemSem.subFlags a b) = some (a == b) := by
  simp only [evalCond, X86_64MemSem.subFlags, Option.some.injEq]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a - b == 0#64) = false := by
      cases hq : (a - b == 0#64) with
      | false => rfl
      | true =>
          have h0 : a - b = 0#64 := eq_of_beq hq
          have h1 := congrArg (· + b) h0
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
          exact absurd h1 h
    rw [hne, beq_false_of_ne h]

private theorem bv64_subFlags_eq_ne (a b : BitVec 64) :
    evalCond .ne (X86_64MemSem.subFlags a b) = some (!(a == b)) := by
  have h := bv64_subFlags_eq_e a b
  simp only [evalCond, X86_64MemSem.subFlags, Option.some.injEq] at h ⊢
  rw [h]

private theorem bv64_subFlags_eq_b (a b : BitVec 64) :
    evalCond .b (X86_64MemSem.subFlags a b) = some (BitVec.ult a b) := rfl

private theorem bv64_subFlags_eq_ae (a b : BitVec 64) :
    evalCond .ae (X86_64MemSem.subFlags a b) = some (!BitVec.ult a b) := rfl

private theorem bv64_subFlags_eq_be (a b : BitVec 64) :
    evalCond .be (X86_64MemSem.subFlags a b) = some (BitVec.ule a b) := by
  simp only [evalCond, X86_64MemSem.subFlags, Option.some.injEq]
  have he : (a - b == 0#64) = (a == b) := by
    have h := bv64_subFlags_eq_e a b
    simp only [evalCond, X86_64MemSem.subFlags, Option.some.injEq] at h; exact h
  rw [he]
  by_cases hle : a.toNat ≤ b.toNat
  · have hule : BitVec.ule a b = true := by simp [BitVec.ule, hle]
    rw [hule]
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a.toNat < b.toNat := by
        have hne : a.toNat ≠ b.toNat := fun hn => heq (BitVec.eq_of_toNat_eq hn)
        omega
      simp [BitVec.ult, hlt]
  · have hule : BitVec.ule a b = false := by simp [BitVec.ule, hle]
    have hne : a ≠ b := fun heq => hle (by subst heq; exact Nat.le_refl _)
    have hult : BitVec.ult a b = false := by simp [BitVec.ult]; omega
    rw [hule, hult, beq_false_of_ne hne]; rfl

private theorem bv64_subFlags_eq_a (a b : BitVec 64) :
    evalCond .a (X86_64MemSem.subFlags a b) = some (!BitVec.ule a b) := by
  have h := bv64_subFlags_eq_be a b
  simp only [evalCond, X86_64MemSem.subFlags, Option.some.injEq] at h ⊢
  rw [← Bool.not_or, h]

private theorem bv64_testSelf_e (a : BitVec 64) :
    evalCond .e (X86_64MemSem.logicFlags (a &&& a)) = some (a == 0#64) := by
  simp [evalCond, X86_64MemSem.logicFlags]

private theorem bv64_testSelf_ne (a : BitVec 64) :
    evalCond .ne (X86_64MemSem.logicFlags (a &&& a)) = some (!(a == 0#64)) := by
  simp [evalCond, X86_64MemSem.logicFlags]

private theorem bv64_setcc_movzx_lo (x : BitVec 64) (b : Bool) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 8 ((x &&& 0xFFFFFFFFFFFFFF00#64) ||| BitVec.zeroExtend 64 (cond b 1#8 0#8))) =
      cond b 1#64 0#64 := by
  cases b
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true, Bool.true_and, Nat.zero_add,
      Bool.cond_false, BitVec.getLsbD_zero, Bool.or_false]
    by_cases h8 : i < 8
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true, Bool.true_and, Nat.zero_add,
      Bool.cond_true]
    by_cases h8 : i < 8
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · cases i with
      | zero => omega
      | succ n => simp [h8, BitVec.getLsbD, Nat.testBit_succ]

private theorem bv64_cond_and (a b : Bool) :
    (cond a 1#64 0#64 &&& cond b 1#64 0#64) = cond (a && b) 1#64 0#64 := by
  cases a <;> cases b <;> rfl

private theorem bv64_cond_or (a b : Bool) :
    (cond a 1#64 0#64 ||| cond b 1#64 0#64) = cond (a || b) 1#64 0#64 := by
  cases a <;> cases b <;> rfl

private theorem bv64_cond_eq_zero (b : Bool) :
    (cond b 1#64 0#64 == 0#64) = !b := by
  cases b <;> rfl

private theorem bv64_extract32_and_cond (a b : Bool) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (cond a 1#64 0#64) &&& BitVec.extractLsb' 0 32 (cond b 1#64 0#64)) =
      cond (a && b) 1#64 0#64 := by
  cases a <;> cases b <;> rfl

private theorem bv64_extract32_or_cond (a b : Bool) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (cond a 1#64 0#64) ||| BitVec.extractLsb' 0 32 (cond b 1#64 0#64)) =
      cond (a || b) 1#64 0#64 := by
  cases a <;> cases b <;> rfl

/-! ### Generic 6-Push SysV Prologue & 6-Pop SysV Epilogue Lemmas -/

private structure SavedRegs6 (rsp0 : BitVec 64) (sm : Mem) (init : MemAbiInitState) : Prop where
  rbx : readU64 sm (rsp0 - 8#64)  = init.rbx0
  r12 : readU64 sm (rsp0 - 16#64) = init.r12_0
  r13 : readU64 sm (rsp0 - 24#64) = init.r13_0
  r14 : readU64 sm (rsp0 - 32#64) = init.r14_0
  r15 : readU64 sm (rsp0 - 40#64) = init.r15_0
  rbp : readU64 sm (rsp0 - 48#64) = init.rbp0

private theorem SavedRegs6.writeSpill {rsp0 sm init v} {k : Nat}
    (h : SavedRegs6 rsp0 sm init) (hkLo : 56 ≤ k) (hkHi : k ≤ rsp0.toNat) (hkMod : k % 8 = 0) :
    SavedRegs6 rsp0 (writeU64 sm (rsp0 - BitVec.ofNat 64 k) v) init :=
  { rbx := (readU64_writeU64_stack_ne sm rsp0 v (by decide) (by omega) (by omega) hkHi (by decide) hkMod (by omega)).trans h.rbx
    r12 := (readU64_writeU64_stack_ne sm rsp0 v (by decide) (by omega) (by omega) hkHi (by decide) hkMod (by omega)).trans h.r12
    r13 := (readU64_writeU64_stack_ne sm rsp0 v (by decide) (by omega) (by omega) hkHi (by decide) hkMod (by omega)).trans h.r13
    r14 := (readU64_writeU64_stack_ne sm rsp0 v (by decide) (by omega) (by omega) hkHi (by decide) hkMod (by omega)).trans h.r14
    r15 := (readU64_writeU64_stack_ne sm rsp0 v (by decide) (by omega) (by omega) hkHi (by decide) hkMod (by omega)).trans h.r15
    rbp := (readU64_writeU64_stack_ne sm rsp0 v (by decide) (by omega) (by omega) hkHi (by decide) hkMod (by omega)).trans h.rbp }

private def prologue6 (frame : BitVec 64) : List X86MemInstr :=
  [.push .rbx, .push .r12, .push .r13, .push .r14, .push .r15, .push .rbp,
   .movRR .w64 .rbp .rsp, .aluRI .w64 .sub .rsp frame]

private def epilogue6 (frame : BitVec 64) : List X86MemInstr :=
  [.aluRI .w64 .add .rsp frame, .pop .rbp, .pop .r15, .pop .r14, .pop .r13, .pop .r12, .pop .rbx]

private theorem execPrologue6_ok (writable : List MemRange) (stackMem0 : Mem) (init : MemAbiInitState)
    (frame : Nat) (hFrLe : 48 + frame ≤ 4096) (hRsp : 48 + frame ≤ init.rsp0.toNat) :
    ∃ st1 : MemState,
      execStraight (prologue6 (BitVec.ofNat 64 frame))
        (initMemStateFromAbiWithStack writable stackMem0 init) = some st1 ∧
      st1.rdi = init.rdi ∧ st1.rsi = init.rsi ∧ st1.rdx = init.rdx ∧
      st1.rcx = init.rcx ∧ st1.r8 = init.r8_0 ∧ st1.r9 = init.r9_0 ∧
      st1.rsp0 = init.rsp0 ∧ st1.rbp = init.rsp0 - 48#64 ∧
      st1.rsp = init.rsp0 - BitVec.ofNat 64 (48 + frame) ∧
      st1.stackAlloc = 48 + frame ∧ st1.stack = [] ∧ st1.rspDirty = false ∧ st1.fault = false ∧
      st1.mem = init.mem0 ∧ st1.readable = init.readable ∧ st1.writable = writable ∧
      SavedRegs6 init.rsp0 st1.stackMem init := by
  have hr := init.rsp0.isLt
  have hFrNat : (BitVec.ofNat 64 frame).toNat = frame := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs1 : init.rsp0 - 8#64 - 8#64 = init.rsp0 - 16#64 := bv64_sub_sub_nat init.rsp0 8 8 (by decide)
  have hs2 : init.rsp0 - 16#64 - 8#64 = init.rsp0 - 24#64 := bv64_sub_sub_nat init.rsp0 16 8 (by decide)
  have hs3 : init.rsp0 - 24#64 - 8#64 = init.rsp0 - 32#64 := bv64_sub_sub_nat init.rsp0 24 8 (by decide)
  have hs4 : init.rsp0 - 32#64 - 8#64 = init.rsp0 - 40#64 := bv64_sub_sub_nat init.rsp0 32 8 (by decide)
  have hs5 : init.rsp0 - 40#64 - 8#64 = init.rsp0 - 48#64 := bv64_sub_sub_nat init.rsp0 40 8 (by decide)
  have hs6 : init.rsp0 - 48#64 - BitVec.ofNat 64 frame = init.rsp0 - BitVec.ofNat 64 (48 + frame) :=
    bv64_sub_sub_nat init.rsp0 48 frame (by omega)
  unfold prologue6
  simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb,
    initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
    getReg64, setReg64, aluEval, Bool.not_false, List.isEmpty_nil, Bool.and_self,
    show Nat.ble (0 + 8) 4096 = true by decide,
    show Nat.ble (0 + 8 + 8) 4096 = true by decide,
    show Nat.ble (0 + 8 + 8 + 8) 4096 = true by decide,
    show Nat.ble (0 + 8 + 8 + 8 + 8) 4096 = true by decide,
    show Nat.ble (0 + 8 + 8 + 8 + 8 + 8) 4096 = true by decide,
    show Nat.ble (0 + 8 + 8 + 8 + 8 + 8 + 8) 4096 = true by decide,
    hFrNat, show Nat.ble (0 + 8 + 8 + 8 + 8 + 8 + 8 + frame) 4096 = true by
      simp [Nat.ble_eq]; omega,
    ↓reduceIte, hs1, hs2, hs3, hs4, hs5, hs6]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine
    { rbx := by
        rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      r12 := by
        rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      r13 := by
        rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      r14 := by
        rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      r15 := by
        rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      rbp := readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega) }

private theorem execEpilogue6_ok {st : MemState} {init : MemAbiInitState} {frame : Nat}
    (hFrLe : 48 + frame ≤ 4096)
    (hRsp : st.rsp = init.rsp0 - BitVec.ofNat 64 (48 + frame))
    (hAlloc : st.stackAlloc = 48 + frame) (hStk : st.stack = [])
    (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    ∃ st' : MemState,
      execStraight (epilogue6 (BitVec.ofNat 64 frame)) st = some st' ∧
      st'.rax = st.rax ∧ st'.rbx = init.rbx0 ∧ st'.rbp = init.rbp0 ∧
      st'.r12 = init.r12_0 ∧ st'.r13 = init.r13_0 ∧ st'.r14 = init.r14_0 ∧ st'.r15 = init.r15_0 ∧
      st'.rsp = init.rsp0 ∧ st'.stackAlloc = 0 ∧ st'.stack = [] ∧
      st'.rspDirty = false ∧ st'.fault = false ∧ st'.mem = st.mem := by
  have hFrNat : (BitVec.ofNat 64 frame).toNat = frame := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha0 : (init.rsp0 - BitVec.ofNat 64 (48 + frame)) + BitVec.ofNat 64 frame = init.rsp0 - 48#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 48 frame (by omega), BitVec.sub_add_cancel]
  have ha1 : (init.rsp0 - 48#64) + 8#64 = init.rsp0 - 40#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 40 8 (by decide), BitVec.sub_add_cancel]
  have ha2 : (init.rsp0 - 40#64) + 8#64 = init.rsp0 - 32#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 32 8 (by decide), BitVec.sub_add_cancel]
  have ha3 : (init.rsp0 - 32#64) + 8#64 = init.rsp0 - 24#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 24 8 (by decide), BitVec.sub_add_cancel]
  have ha4 : (init.rsp0 - 24#64) + 8#64 = init.rsp0 - 16#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 16 8 (by decide), BitVec.sub_add_cancel]
  have ha5 : (init.rsp0 - 16#64) + 8#64 = init.rsp0 - 8#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 8 8 (by decide), BitVec.sub_add_cancel]
  have ha6 : (init.rsp0 - 8#64) + 8#64 = init.rsp0 := BitVec.sub_add_cancel init.rsp0 8#64
  unfold epilogue6
  simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, getReg64, setReg64, aluEval,
    hDirty, hStk, hAlloc, hRsp, hFrNat, Bool.not_false, List.isEmpty_nil, Bool.and_self,
    show Nat.ble frame (48 + frame) = true by simp [Nat.ble_eq],
    show 48 + frame - frame = 48 by omega,
    show Nat.ble 8 48 = true by decide,
    show Nat.ble 8 40 = true by decide,
    show Nat.ble 8 32 = true by decide,
    show Nat.ble 8 24 = true by decide,
    show Nat.ble 8 16 = true by decide,
    show Nat.ble 8 8 = true by decide,
    ↓reduceIte, ha0, ha1, ha2, ha3, ha4, ha5, ha6]
  exact ⟨_, rfl, rfl, hSaved.rbx, hSaved.rbp, hSaved.r12, hSaved.r13, hSaved.r14, hSaved.r15,
    rfl, rfl, rfl, rfl, hFault, rfl⟩
-- meshX86Bytes: 488 bytes (8 chunks of <=64B)
private def meshX86Bytes_c0 : List UInt8 := [0x53, 0x41, 0x54, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x48, 0x83, 0xff, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x83, 0xfa, 0x00, 0x0f, 0x84, 0x8d, 0x00, 0x00, 0x00, 0x41, 0xbb, 0x01, 0x00, 0x00, 0x00, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xfe, 0x01, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xd8, 0x48, 0x83, 0xfb, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xe0, 0x49]
private def meshX86Bytes_c1 : List UInt8 := [0x83, 0xfc, 0x00, 0x75, 0x20, 0x48, 0x83, 0xfe, 0x04, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xd8, 0x48, 0x83, 0xfb, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xe0, 0x49, 0x83, 0xfc, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x83, 0xfa, 0x00, 0x75, 0x20, 0x48, 0x83, 0xfe, 0x05, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x83, 0xfa, 0x00, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xd8]
private def meshX86Bytes_c2 : List UInt8 := [0x48, 0x83, 0xfb, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xd8, 0x4d, 0x85, 0xdb, 0x74, 0x0c, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9, 0x00, 0x75, 0x09, 0x45, 0x31, 0xc0, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x31, 0xdb, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x17, 0x01, 0x00]
private def meshX86Bytes_c3 : List UInt8 := [0x00, 0x48, 0x83, 0xff, 0x01, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x83, 0xfa, 0x00, 0x74, 0x63, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xfe, 0x02, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd8, 0x49, 0x83, 0xfb, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xe0, 0x49, 0x83, 0xfc, 0x00, 0x75, 0x21, 0x48, 0x83, 0xfe, 0x05, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd8, 0x49]
private def meshX86Bytes_c4 : List UInt8 := [0x83, 0xfb, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xe0, 0x49, 0x83, 0xfc, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x4d, 0x85, 0xd2, 0x74, 0x0c, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9, 0x00, 0x75, 0x09, 0x45, 0x31, 0xc0, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd0]
private def meshX86Bytes_c5 : List UInt8 := [0x45, 0x31, 0xdb, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x89, 0x00, 0x00, 0x00, 0x48, 0x83, 0xff, 0x02, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x83, 0xfa, 0x00, 0x74, 0x60, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xfe, 0x03, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xf8, 0x48, 0x83, 0xff, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xe0, 0x49, 0x83, 0xfc, 0x00, 0x75, 0x1f, 0x48, 0x83]
private def meshX86Bytes_c6 : List UInt8 := [0xfe, 0x05, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xf8, 0x48, 0x83, 0xff, 0x00, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xf0, 0x48, 0x83, 0xfe, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x4d, 0x85, 0xd2, 0x74, 0x0c, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9, 0x00, 0x75, 0x09, 0x45, 0x31, 0xc0, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9]
private def meshX86Bytes_c7 : List UInt8 := [0x00, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xf8, 0x45, 0x31, 0xd2, 0x48, 0x85, 0xff, 0x74, 0x03, 0x45, 0x31, 0xd2, 0x4d, 0x89, 0xd3, 0x4c, 0x89, 0xdb, 0x49, 0x83, 0xf9, 0x00, 0x75, 0x03, 0x49, 0x89, 0xd8, 0x4c, 0x89, 0xc0, 0x41, 0x5c, 0x5b, 0xc3]
def meshX86Bytes : List UInt8 :=
  meshX86Bytes_c0 ++ meshX86Bytes_c1 ++ meshX86Bytes_c2 ++ meshX86Bytes_c3 ++ meshX86Bytes_c4 ++ meshX86Bytes_c5 ++ meshX86Bytes_c6 ++ meshX86Bytes_c7

-- risingTideX86Bytes: 246 bytes (4 chunks of <=64B)
private def risingTideX86Bytes_c0 : List UInt8 := [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x4d, 0xf8, 0x49, 0x89, 0xf6, 0x49, 0x89, 0xd7, 0x4d, 0x89, 0xc2, 0x4d, 0x89, 0xcb, 0x49, 0x89, 0xf9, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x49, 0x83, 0xfa, 0x01, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xd8, 0x49, 0x83, 0xfb, 0x01, 0x0f, 0x96, 0xc0, 0x44, 0x0f, 0xb6, 0xe0]
private def risingTideX86Bytes_c1 : List UInt8 := [0x49, 0x89, 0xdd, 0x4d, 0x21, 0xe5, 0x4d, 0x85, 0xed, 0x0f, 0x84, 0x8e, 0x00, 0x00, 0x00, 0x49, 0x83, 0xfa, 0x00, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xfc, 0xff, 0xff, 0xff, 0xe9, 0x73, 0x00, 0x00, 0x00, 0x49, 0x83, 0xff, 0x00, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0xe9, 0x5d, 0x00, 0x00, 0x00, 0x49, 0x83, 0xfb, 0x01, 0x0f]
private def risingTideX86Bytes_c2 : List UInt8 := [0x85, 0x08, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0xe9, 0x4b, 0x00, 0x00, 0x00, 0x48, 0x83, 0x7d, 0xf8, 0x00, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0xe9, 0x34, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf9, 0x00, 0x0f, 0x85, 0x0c, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0xe9, 0x1e, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xf2, 0x4d, 0x21, 0xca]
private def risingTideX86Bytes_c3 : List UInt8 := [0x4d, 0x39, 0xca, 0x0f, 0x85, 0x08, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0xe9, 0x07, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x07, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xfa, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xc4, 0x10, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
def risingTideX86Bytes : List UInt8 :=
  risingTideX86Bytes_c0 ++ risingTideX86Bytes_c1 ++ risingTideX86Bytes_c2 ++ risingTideX86Bytes_c3

-- rescueGuardX86Bytes: 363 bytes (6 chunks of <=64B)
private def rescueGuardX86Bytes_c0 : List UInt8 := [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x30, 0x48, 0x89, 0x4d, 0xd8, 0x49, 0x89, 0xd2, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x83, 0xfa, 0x40, 0x0f, 0x85, 0x0a, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x17, 0x4c, 0x8b, 0x67, 0x08, 0x4c, 0x8b, 0x7f, 0x10, 0x4c, 0x8b, 0x6f, 0x18]
private def rescueGuardX86Bytes_c1 : List UInt8 := [0x48, 0x8b, 0x47, 0x20, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x47, 0x28, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x47, 0x30, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x47, 0x38, 0x48, 0x89, 0x45, 0xe0, 0x4d, 0x89, 0xeb, 0x4c, 0x89, 0xd3, 0x49, 0x83, 0xfa, 0x01, 0x0f, 0x82, 0xbf, 0x00, 0x00, 0x00, 0x49, 0x83, 0xfa, 0x04, 0x0f, 0x87, 0xb5, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xe6, 0x49, 0x83, 0xe6]
private def rescueGuardX86Bytes_c2 : List UInt8 := [0x3f, 0x49, 0x83, 0xfe, 0x3f, 0x0f, 0x85, 0x91, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xff, 0x4c, 0x21, 0xe7, 0x48, 0x83, 0xff, 0x00, 0x75, 0x79, 0x49, 0x83, 0xfd, 0x02, 0x72, 0x67, 0x48, 0x83, 0x7d, 0xf8, 0x00, 0x75, 0x54, 0x49, 0x83, 0xfa, 0x03, 0x74, 0x07, 0x48, 0x83, 0x7d, 0xf0, 0x01, 0x75, 0x3b, 0x48, 0x83, 0x7d, 0xe8, 0x01, 0x75, 0x28, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x8b, 0x4d, 0xd8]
private def rescueGuardX86Bytes_c3 : List UInt8 := [0x48, 0x09, 0xc8, 0x49, 0x89, 0xc2, 0x48, 0x83, 0xf8, 0x00, 0x75, 0x08, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xf8, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xf9, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xfa, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0x45]
private def rescueGuardX86Bytes_c4 : List UInt8 := [0x31, 0xc9, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xfc, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0x49, 0x89, 0xf9, 0xeb, 0x11, 0x49, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0x4d, 0x89, 0xf2, 0x49, 0x83, 0xf2, 0x3f, 0x4d, 0x89, 0xd1, 0xeb, 0x0a, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0xeb, 0x0f, 0x49, 0xc7, 0xc0, 0xff, 0xff]
private def rescueGuardX86Bytes_c5 : List UInt8 := [0xff, 0xff, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x4c, 0x89, 0x06, 0x4c, 0x89, 0x4e, 0x08, 0x4c, 0x89, 0x5e, 0x10, 0x48, 0x89, 0x5e, 0x18, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xc4, 0x30, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
def rescueGuardX86Bytes : List UInt8 :=
  rescueGuardX86Bytes_c0 ++ rescueGuardX86Bytes_c1 ++ rescueGuardX86Bytes_c2 ++ rescueGuardX86Bytes_c3 ++ rescueGuardX86Bytes_c4 ++ rescueGuardX86Bytes_c5

-- quorumAuthX86Bytes: 807 bytes (13 chunks of <=64B)
private def quorumAuthX86Bytes_c0 : List UInt8 := [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x50, 0x49, 0x89, 0xf6, 0x49, 0x89, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x89, 0x45, 0xe0, 0x45, 0x31, 0xdb, 0x48, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00, 0x0f, 0x85, 0xc0, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x3f, 0x48, 0x8b, 0x5f, 0x08, 0x48, 0x8b]
private def quorumAuthX86Bytes_c1 : List UInt8 := [0x77, 0x10, 0x48, 0x8b, 0x47, 0x18, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x8b, 0x6f, 0x20, 0x4c, 0x8b, 0x57, 0x28, 0x48, 0x8b, 0x47, 0x30, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x47, 0x38, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x47, 0x40, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x47, 0x48, 0x48, 0x89, 0x45, 0xb8, 0x4c, 0x8b, 0x67, 0x50, 0x48, 0x8b, 0x47, 0x78, 0x48, 0x89, 0x45, 0xb0, 0x49, 0x83]
private def quorumAuthX86Bytes_c2 : List UInt8 := [0xff, 0x02, 0x76, 0x07, 0x49, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x27, 0x48, 0x39, 0xf3, 0x73, 0x1b, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xd8, 0x48, 0x89, 0x45, 0xd8, 0x49, 0x89, 0xc3, 0x4c, 0x39, 0xd0, 0x76, 0x07, 0x49, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0xeb, 0x07, 0x49, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x73, 0x49, 0x83]
private def quorumAuthX86Bytes_c3 : List UInt8 := [0xfd, 0x01, 0x0f, 0x93, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0xf0, 0x49, 0x39, 0xcd, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xf0, 0x4d, 0x39, 0xdd, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xd8, 0x48, 0x89, 0xc8, 0x4c, 0x39, 0xd1, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x49, 0x81, 0xfa, 0x80, 0x51, 0x01, 0x00, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48]
private def quorumAuthX86Bytes_c4 : List UInt8 := [0x89, 0x45, 0xf0, 0x4c, 0x8b, 0x55, 0xd0, 0x41, 0x21, 0xf2, 0x4d, 0x89, 0xd3, 0x41, 0x21, 0xdb, 0x4c, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xd8, 0x21, 0xc8, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x4d, 0xf0, 0x21, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0x85, 0xc0, 0x75, 0x07, 0x49, 0xc7, 0xc0, 0xfc, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x14, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x8b, 0x4d, 0xc0, 0x48]
private def quorumAuthX86Bytes_c5 : List UInt8 := [0x39, 0xc8, 0x72, 0x07, 0x49, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x1b, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x8b, 0x4d, 0xe8, 0x48, 0x39, 0xc8, 0x75, 0x07, 0x48, 0x83, 0x7d, 0xe8, 0x00, 0x75, 0x07, 0x49, 0xc7, 0xc0, 0xfa, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x13, 0x49, 0x83, 0xfc, 0x01, 0x72, 0x06, 0x49, 0x83, 0xfc, 0x04, 0x76, 0x07, 0x49, 0xc7]
private def quorumAuthX86Bytes_c6 : List UInt8 := [0xc0, 0xf9, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x0f, 0x85, 0xd1, 0x00, 0x00, 0x00, 0x31, 0xdb, 0x4c, 0x39, 0xe3, 0x73, 0x78, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x6d, 0x49, 0x89, 0xda, 0x49, 0xc1, 0xe2, 0x03, 0x4d, 0x8d, 0x5a, 0x58, 0x4d, 0x89, 0xda, 0x49, 0x83, 0xe2, 0x7f, 0x4d, 0x8d, 0x5a, 0x04, 0x4c, 0x89, 0xde, 0x48, 0x83, 0xe6, 0x7f, 0x46, 0x8b, 0x1c, 0x17, 0x44, 0x8b, 0x14]
private def quorumAuthX86Bytes_c7 : List UInt8 := [0x37, 0x49, 0x83, 0xfa, 0x01, 0x75, 0x3b, 0x49, 0x83, 0xfb, 0x03, 0x77, 0x2c, 0x4c, 0x89, 0xd9, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x49, 0xd3, 0xe2, 0x4d, 0x89, 0xcb, 0x4d, 0x21, 0xd3, 0x49, 0x83, 0xfb, 0x00, 0x75, 0x0b, 0x4d, 0x89, 0xcb, 0x4d, 0x09, 0xd3, 0x4d, 0x89, 0xd9, 0xeb, 0x07, 0x49, 0xc7, 0xc0, 0xf6, 0xff, 0xff, 0xff, 0xeb, 0x07, 0x49, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff]
private def quorumAuthX86Bytes_c8 : List UInt8 := [0xeb, 0x07, 0x49, 0xc7, 0xc0, 0xf8, 0xff, 0xff, 0xff, 0x48, 0xff, 0xc3, 0xeb, 0x83, 0x4c, 0x89, 0xc8, 0x48, 0x83, 0xe0, 0x01, 0x48, 0x89, 0x45, 0xe8, 0x4d, 0x89, 0xca, 0x49, 0xd1, 0xea, 0x4c, 0x89, 0xd0, 0x48, 0x83, 0xe0, 0x01, 0x48, 0x89, 0x45, 0xf0, 0x4d, 0x89, 0xca, 0x49, 0xc1, 0xea, 0x02, 0x4c, 0x89, 0xd3, 0x48, 0x83, 0xe3, 0x01, 0x4d, 0x89, 0xca, 0x49, 0xc1, 0xea, 0x03, 0x4d]
private def quorumAuthX86Bytes_c9 : List UInt8 := [0x89, 0xd3, 0x49, 0x83, 0xe3, 0x01, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0xc6, 0x4e, 0x8d, 0x14, 0x1b, 0x4e, 0x8d, 0x1c, 0x10, 0x4c, 0x89, 0x5d, 0xf8, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x46, 0x49, 0x83, 0xff, 0x00, 0x75, 0x16, 0x4d, 0x89, 0xca, 0x49, 0x83, 0xe2, 0x01, 0x49, 0x83, 0xfa, 0x00, 0x75, 0x07, 0x49, 0xc7, 0xc0, 0xf5, 0xff, 0xff, 0xff]
private def quorumAuthX86Bytes_c10 : List UInt8 := [0xeb, 0x2a, 0x49, 0x83, 0xff, 0x01, 0x75, 0x16, 0x4d, 0x89, 0xca, 0x49, 0x83, 0xe2, 0x05, 0x49, 0x83, 0xfa, 0x00, 0x75, 0x07, 0x49, 0xc7, 0xc0, 0xf4, 0xff, 0xff, 0xff, 0xeb, 0x0e, 0x48, 0x83, 0x7d, 0xf8, 0x02, 0x73, 0x07, 0x49, 0xc7, 0xc0, 0xf3, 0xff, 0xff, 0xff, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x43, 0x4c, 0x8b, 0x5d, 0xb0, 0x45, 0x31, 0xd2, 0x49, 0x83, 0xfa, 0x04, 0x73, 0x23, 0x4d]
private def quorumAuthX86Bytes_c11 : List UInt8 := [0x39, 0xd4, 0x77, 0x19, 0x4c, 0x89, 0xd6, 0x48, 0xc1, 0xe6, 0x03, 0x48, 0x8d, 0x5e, 0x58, 0x48, 0x89, 0xde, 0x48, 0x83, 0xe6, 0x7f, 0x48, 0x8b, 0x1c, 0x37, 0x49, 0x09, 0xdb, 0x49, 0xff, 0xc2, 0xeb, 0xd7, 0x49, 0x83, 0xfb, 0x00, 0x75, 0x06, 0x4c, 0x89, 0x6d, 0xe0, 0xeb, 0x07, 0x49, 0xc7, 0xc0, 0xf2, 0xff, 0xff, 0xff, 0xeb, 0x07, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x4d, 0x89]
private def quorumAuthX86Bytes_c12 : List UInt8 := [0x06, 0x4d, 0x89, 0x4e, 0x08, 0x48, 0x8b, 0x45, 0xf8, 0x49, 0x89, 0x46, 0x10, 0x48, 0x8b, 0x45, 0xe0, 0x49, 0x89, 0x46, 0x18, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xc4, 0x50, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
def quorumAuthX86Bytes : List UInt8 :=
  quorumAuthX86Bytes_c0 ++ quorumAuthX86Bytes_c1 ++ quorumAuthX86Bytes_c2 ++ quorumAuthX86Bytes_c3 ++ quorumAuthX86Bytes_c4 ++ quorumAuthX86Bytes_c5 ++ quorumAuthX86Bytes_c6 ++ quorumAuthX86Bytes_c7 ++ quorumAuthX86Bytes_c8 ++ quorumAuthX86Bytes_c9 ++ quorumAuthX86Bytes_c10 ++ quorumAuthX86Bytes_c11 ++ quorumAuthX86Bytes_c12

-- mantleSealX86Bytes: 1523 bytes (24 chunks of <=64B)
private def mantleSealX86Bytes_c0 : List UInt8 := [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x75, 0xf0, 0x48, 0x89, 0x55, 0xc0, 0x48, 0x89, 0x4d, 0xf8, 0x48, 0x83, 0x7d, 0xf8, 0x03, 0x0f, 0x96, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x89, 0xc8, 0x49, 0x83, 0xe0, 0x01, 0x49, 0x89, 0xc9, 0x49, 0x83, 0xe1, 0x02, 0x49, 0x83, 0xf8, 0x00, 0x0f, 0x94]
private def mantleSealX86Bytes_c1 : List UInt8 := [0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x80, 0x49, 0x83, 0xf9, 0x00, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x88, 0x49, 0x89, 0xc8, 0x49, 0x83, 0xe0, 0x03, 0x4d, 0x89, 0xc1, 0x49, 0x83, 0xf1, 0x03, 0x4c, 0x89, 0x4d, 0xc8, 0x49, 0xc7, 0xc3, 0xff, 0xff, 0xff, 0xff, 0x31, 0xdb, 0x45, 0x31, 0xf6, 0x48, 0x81, 0x7d, 0xc0, 0x00, 0x02, 0x00, 0x00, 0x0f, 0x85, 0x3a, 0x05]
private def mantleSealX86Bytes_c2 : List UInt8 := [0x00, 0x00, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x1e, 0x05, 0x00, 0x00, 0x4c, 0x8b, 0x0f, 0x4c, 0x8b, 0x47, 0x08, 0x4c, 0x8b, 0x6f, 0x10, 0x48, 0x8b, 0x47, 0x18, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x47, 0x20, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x47, 0x28, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x8b, 0x57, 0x30, 0x48, 0x8b, 0x77, 0x38, 0x4c, 0x8b, 0x67, 0x40, 0x48, 0x8b, 0x47, 0x48, 0x48, 0x89]
private def mantleSealX86Bytes_c3 : List UInt8 := [0x45, 0xe0, 0x48, 0x8b, 0x47, 0x50, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x47, 0x58, 0x48, 0x89, 0x45, 0xd8, 0x4c, 0x8b, 0x7f, 0x60, 0x48, 0x8b, 0x47, 0x68, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x47, 0x70, 0x48, 0x89, 0x45, 0x90, 0x48, 0x8b, 0x47, 0x78, 0x48, 0x89, 0x45, 0x98, 0x4c, 0x89, 0xe8, 0x4c, 0x31, 0xd0, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x8b, 0x55, 0xb8, 0x49, 0x31, 0xf2, 0x4c]
private def mantleSealX86Bytes_c4 : List UInt8 := [0x8b, 0x6d, 0xb0, 0x4d, 0x31, 0xe5, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x31, 0xc8, 0x4c, 0x8b, 0x65, 0xe8, 0x4d, 0x09, 0xd4, 0x4d, 0x89, 0xea, 0x49, 0x09, 0xc2, 0x4c, 0x89, 0xe0, 0x4c, 0x09, 0xd0, 0x48, 0x89, 0x45, 0xe0, 0x49, 0x83, 0xf9, 0x00, 0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xe8, 0x49, 0x83, 0xf8, 0x00, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xf0, 0x4d, 0x39, 0xc1]
private def mantleSealX86Bytes_c5 : List UInt8 := [0x0f, 0x95, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x89, 0xf4, 0x45, 0x21, 0xd4, 0x48, 0x83, 0x7d, 0x88, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xc0, 0x4d, 0x89, 0xc1, 0x45, 0x09, 0xe1, 0x4d, 0x89, 0xea, 0x45, 0x21, 0xca, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x30, 0x04, 0x00, 0x00, 0x48, 0x83, 0x7d, 0xe0, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x4d, 0x89, 0xc2, 0x45, 0x09, 0xca]
private def mantleSealX86Bytes_c6 : List UInt8 := [0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x08, 0x04, 0x00, 0x00, 0x48, 0x83, 0x7d, 0xd0, 0x01, 0x0f, 0x85, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x83, 0x7d, 0x80, 0x00, 0x74, 0x0b, 0x48, 0x83, 0x7d, 0xd8, 0x00, 0x0f, 0x85, 0xd1, 0x03, 0x00, 0x00, 0x49, 0x81, 0xff, 0x80, 0x01, 0x00, 0x00, 0x0f, 0x87, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x83, 0x7d, 0xa0, 0x01, 0x0f, 0x85, 0xa2, 0x03, 0x00, 0x00, 0x48, 0x8b]
private def mantleSealX86Bytes_c7 : List UInt8 := [0x45, 0x90, 0x48, 0x8b, 0x4d, 0x98, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x83, 0x7d, 0xe8, 0x00, 0x0f, 0x85, 0x7b, 0x03, 0x00, 0x00, 0x49, 0x83, 0xff, 0x00, 0x0f, 0x84, 0x67, 0x03, 0x00, 0x00, 0x45, 0x31, 0xd2, 0x31, 0xf6, 0x45, 0x31, 0xe4, 0x45, 0x31, 0xc9, 0x4d, 0x39, 0xf9, 0x73, 0x59, 0x49, 0x83, 0xfa, 0x00, 0x75, 0x4e, 0x4d, 0x8d, 0x81, 0x80, 0x00, 0x00, 0x00, 0x4d]
private def mantleSealX86Bytes_c8 : List UInt8 := [0x89, 0xc5, 0x49, 0x81, 0xe5, 0xff, 0x01, 0x00, 0x00, 0x46, 0x0f, 0xb6, 0x04, 0x2f, 0x49, 0x83, 0xf8, 0x20, 0x72, 0x06, 0x49, 0x83, 0xf8, 0x7f, 0x75, 0x0c, 0x49, 0xc7, 0xc2, 0xf7, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xce, 0xeb, 0x1d, 0x49, 0x83, 0xfc, 0x2e, 0x75, 0x17, 0x49, 0x83, 0xf8, 0x2e, 0x75, 0x11, 0x49, 0xc7, 0xc2, 0xf6, 0xff, 0xff, 0xff, 0x4d, 0x89, 0xcd, 0x49, 0x83, 0xed, 0x01]
private def mantleSealX86Bytes_c9 : List UInt8 := [0x4c, 0x89, 0xee, 0x4d, 0x89, 0xc4, 0x49, 0xff, 0xc1, 0xeb, 0xa2, 0x49, 0x83, 0xfa, 0x00, 0x0f, 0x85, 0xe9, 0x02, 0x00, 0x00, 0x49, 0x83, 0xff, 0x09, 0x0f, 0x85, 0x1b, 0x01, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0x87, 0x80, 0x00, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0x8f, 0x81, 0x00, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0xa7, 0x82, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0x87, 0x83, 0x00, 0x00, 0x00, 0x48, 0x89]
private def mantleSealX86Bytes_c10 : List UInt8 := [0x45, 0xb8, 0x0f, 0xb6, 0x87, 0x84, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xb0, 0x0f, 0xb6, 0x87, 0x85, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x98, 0x0f, 0xb6, 0x87, 0x86, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x90, 0x0f, 0xb6, 0x87, 0x87, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x88, 0x0f, 0xb6, 0x87, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x80, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xf0, 0x2f]
private def mantleSealX86Bytes_c11 : List UInt8 := [0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4d, 0x89, 0xc8, 0x49, 0x83, 0xf0, 0x64, 0x4c, 0x89, 0xe0, 0x48, 0x83, 0xf0, 0x65, 0x48, 0x89, 0x45, 0xa0, 0x4c, 0x8b, 0x6d, 0xb8, 0x49, 0x83, 0xf5, 0x76, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0x83, 0xf0, 0x2f, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x8b, 0x4d, 0x98, 0x49, 0x83, 0xf1, 0x6e, 0x48, 0x8b, 0x45, 0x90, 0x48, 0x83, 0xf0, 0x75, 0x48, 0x89, 0x45]
private def mantleSealX86Bytes_c12 : List UInt8 := [0xb0, 0x4c, 0x8b, 0x65, 0x88, 0x49, 0x83, 0xf4, 0x6c, 0x48, 0x8b, 0x45, 0x80, 0x48, 0x83, 0xf0, 0x6c, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x44, 0x09, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x4c, 0x8b, 0x45, 0xa0, 0x45, 0x09, 0xe8, 0x4c, 0x8b, 0x6d, 0xa8, 0x45, 0x09, 0xcd, 0x4c, 0x8b, 0x4d, 0xb0, 0x45, 0x09, 0xe1, 0x49, 0x89, 0xc4, 0x45, 0x09, 0xc4, 0x4d, 0x89]
private def mantleSealX86Bytes_c13 : List UInt8 := [0xe8, 0x45, 0x09, 0xc8, 0x4d, 0x89, 0xe1, 0x45, 0x09, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x4d, 0x98, 0x09, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x83, 0xf8, 0x00, 0x75, 0x0d, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0xeb, 0x0c, 0x49, 0xc7, 0xc3, 0xf5, 0xff, 0xff, 0xff, 0x31, 0xdb, 0x45, 0x31, 0xf6, 0xe9, 0xc2, 0x01, 0x00, 0x00, 0x49, 0x83, 0xff, 0x0c, 0x0f, 0x82]
private def mantleSealX86Bytes_c14 : List UInt8 := [0xac, 0x01, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0x87, 0x80, 0x00, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0xa7, 0x81, 0x00, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0xaf, 0x82, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0x87, 0x83, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xb8, 0x0f, 0xb6, 0x87, 0x84, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xb0, 0x0f, 0xb6, 0x87, 0x85, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xa8, 0x0f, 0xb6, 0x87]
private def mantleSealX86Bytes_c15 : List UInt8 := [0x86, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x98, 0x0f, 0xb6, 0x87, 0x87, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x80, 0x0f, 0xb6, 0x87, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x0f, 0xb6, 0x87, 0x89, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x0f, 0xb6, 0x87, 0x8a, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x68, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc0]
private def mantleSealX86Bytes_c16 : List UInt8 := [0x48, 0x83, 0xf0, 0x2f, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0x4d, 0x89, 0xe1, 0x49, 0x83, 0xf1, 0x6e, 0x4c, 0x89, 0xe8, 0x48, 0x83, 0xf0, 0x69, 0x48, 0x89, 0x45, 0x88, 0x4c, 0x8b, 0x65, 0xb8, 0x49, 0x83, 0xf4, 0x78, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0x83, 0xf0, 0x2f, 0x48, 0x89, 0x45, 0x90, 0x4c, 0x8b, 0x45, 0xa8, 0x49, 0x83, 0xf0, 0x73, 0x48, 0x8b, 0x45, 0x98, 0x48, 0x83, 0xf0]
private def mantleSealX86Bytes_c17 : List UInt8 := [0x74, 0x48, 0x89, 0x45, 0xa0, 0x4c, 0x8b, 0x6d, 0x80, 0x49, 0x83, 0xf5, 0x6f, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x83, 0xf0, 0x72, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x83, 0xf0, 0x65, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x83, 0xf0, 0x2f, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff]
private def mantleSealX86Bytes_c18 : List UInt8 := [0xff, 0x44, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb0, 0x4c, 0x8b, 0x4d, 0x88, 0x45, 0x09, 0xe1, 0x4c, 0x8b, 0x65, 0x90, 0x45, 0x09, 0xc4, 0x4c, 0x8b, 0x45, 0xa0, 0x45, 0x09, 0xe8, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0x8b, 0x4d, 0xb8, 0x09, 0xc8, 0x49, 0x89, 0xc5, 0x48, 0x8b, 0x45, 0xb0, 0x44, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x4d, 0x89, 0xe1, 0x45, 0x09, 0xc1, 0x4c, 0x89, 0xe8, 0x48, 0x8b]
private def mantleSealX86Bytes_c19 : List UInt8 := [0x4d, 0x98, 0x09, 0xc8, 0x4c, 0x8b, 0x45, 0xb8, 0x45, 0x09, 0xc8, 0x4d, 0x89, 0xc1, 0x41, 0x09, 0xc1, 0x49, 0x83, 0xf9, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xe0, 0x44, 0x0f, 0xb6, 0x87, 0x8b, 0x00, 0x00, 0x00, 0x49, 0x83, 0xf8, 0x2f, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xf8, 0x49, 0x83, 0xf8, 0x2e, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x49, 0x89, 0xf8, 0x45, 0x09, 0xc8, 0x49]
private def mantleSealX86Bytes_c20 : List UInt8 := [0x83, 0xf8, 0x00, 0x0f, 0x94, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x4d, 0x89, 0xe0, 0x45, 0x21, 0xc8, 0x4d, 0x85, 0xc0, 0x74, 0x0d, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x41, 0xbe, 0x02, 0x00, 0x00, 0x00, 0xeb, 0x0c, 0x49, 0xc7, 0xc3, 0xf5, 0xff, 0xff, 0xff, 0x31, 0xdb, 0x45, 0x31, 0xf6, 0xeb, 0x0c, 0x49, 0xc7, 0xc3, 0xf5, 0xff, 0xff, 0xff, 0x31, 0xdb, 0x45, 0x31, 0xf6, 0xeb, 0x09, 0x4d, 0x89]
private def mantleSealX86Bytes_c21 : List UInt8 := [0xd3, 0x48, 0x89, 0xf3, 0x45, 0x31, 0xf6, 0xeb, 0x08, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x45, 0x31, 0xf6, 0xeb, 0x0b, 0x49, 0xc7, 0xc3, 0xf8, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x5d, 0xe8, 0xeb, 0x09, 0x49, 0xc7, 0xc3, 0xf9, 0xff, 0xff, 0xff, 0x31, 0xdb, 0xeb, 0x0a, 0x49, 0xc7, 0xc3, 0xfa, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xfb, 0xeb, 0x0b, 0x49, 0xc7, 0xc3, 0xfb, 0xff, 0xff, 0xff, 0x48, 0x8b]
private def mantleSealX86Bytes_c22 : List UInt8 := [0x5d, 0xd8, 0xeb, 0x0b, 0x49, 0xc7, 0xc3, 0xfc, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x5d, 0xd0, 0xeb, 0x0b, 0x49, 0xc7, 0xc3, 0xfd, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x5d, 0xe0, 0xeb, 0x09, 0x49, 0xc7, 0xc3, 0xfe, 0xff, 0xff, 0xff, 0x31, 0xdb, 0xeb, 0x11, 0x49, 0xc7, 0xc3, 0xf4, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x5d, 0xf8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0xeb, 0x0b, 0x49, 0xc7, 0xc3, 0xff]
private def mantleSealX86Bytes_c23 : List UInt8 := [0xff, 0xff, 0xff, 0x48, 0x8b, 0x5d, 0xc0, 0x48, 0x8b, 0x55, 0xf0, 0x4c, 0x89, 0x1a, 0x48, 0x89, 0x5a, 0x08, 0x4c, 0x89, 0x72, 0x10, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x89, 0x42, 0x18, 0x4c, 0x89, 0xd8, 0x48, 0x81, 0xc4, 0xa0, 0x00, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
def mantleSealX86Bytes : List UInt8 :=
  mantleSealX86Bytes_c0 ++ mantleSealX86Bytes_c1 ++ mantleSealX86Bytes_c2 ++ mantleSealX86Bytes_c3 ++ mantleSealX86Bytes_c4 ++ mantleSealX86Bytes_c5 ++ mantleSealX86Bytes_c6 ++ mantleSealX86Bytes_c7 ++ mantleSealX86Bytes_c8 ++ mantleSealX86Bytes_c9 ++ mantleSealX86Bytes_c10 ++ mantleSealX86Bytes_c11 ++ mantleSealX86Bytes_c12 ++ mantleSealX86Bytes_c13 ++ mantleSealX86Bytes_c14 ++ mantleSealX86Bytes_c15 ++ mantleSealX86Bytes_c16 ++ mantleSealX86Bytes_c17 ++ mantleSealX86Bytes_c18 ++ mantleSealX86Bytes_c19 ++ mantleSealX86Bytes_c20 ++ mantleSealX86Bytes_c21 ++ mantleSealX86Bytes_c22 ++ mantleSealX86Bytes_c23

-- === mesh (137 insns, 32 BBs) ===
private def mesh_bb_0 : List X86MemInstr := [
  .push (.rbx),
  .push (.r12),
  .aluRR (.w32) (.xor) (.r9) (.r9),
  .aluRR (.w32) (.xor) (.r8) (.r8),
  .aluRI (.w64) (.cmp) (.rdi) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def mesh_bb_30 : List X86MemInstr := [
  .movImm (.w32) (.r11) 0x0000000000000001#64,
  .movImm (.w32) (.r10) 0x0000000000000001#64,
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000001#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rbx) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.rbx) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000000#64
]
private def mesh_bb_69 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000004#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rbx) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.rbx) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax))
]
private def mesh_bb_101 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def mesh_bb_107 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000005#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.rbx) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.rbx) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r11) (.lo (.rax))
]
private def mesh_bb_139 : List X86MemInstr := [
  .testRR (.w64) (.r11) (.r11)
]
private def mesh_bb_144 : List X86MemInstr := [
  .movImm (.w32) (.r8) 0x0000000000000001#64,
  .movImm (.w32) (.r9) 0x0000000000000001#64
]
private def mesh_bb_156 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64
]
private def mesh_bb_162 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r8) (.r8),
  .movImm (.w32) (.r9) 0x0000000000000001#64
]
private def mesh_bb_171 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .testRR (.w64) (.r10) (.r10)
]
private def mesh_bb_193 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.rdi) 0x0000000000000001#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def mesh_bb_210 : List X86MemInstr := [
  .movImm (.w32) (.r10) 0x0000000000000001#64,
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000002#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r11) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000000#64
]
private def mesh_bb_244 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000005#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r11) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax))
]
private def mesh_bb_277 : List X86MemInstr := [
  .testRR (.w64) (.r10) (.r10)
]
private def mesh_bb_282 : List X86MemInstr := [
  .movImm (.w32) (.r8) 0x0000000000000001#64,
  .movImm (.w32) (.r9) 0x0000000000000001#64
]
private def mesh_bb_294 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64
]
private def mesh_bb_300 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r8) (.r8),
  .movImm (.w32) (.r9) 0x0000000000000001#64
]
private def mesh_bb_309 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .testRR (.w64) (.r10) (.r10)
]
private def mesh_bb_332 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.rdi) 0x0000000000000002#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def mesh_bb_349 : List X86MemInstr := [
  .movImm (.w32) (.r10) 0x0000000000000001#64,
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000003#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rdi) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.rdi) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000000#64
]
private def mesh_bb_382 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000005#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rdi) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.rdi) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.rsi) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.rsi) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax))
]
private def mesh_bb_413 : List X86MemInstr := [
  .testRR (.w64) (.r10) (.r10)
]
private def mesh_bb_418 : List X86MemInstr := [
  .movImm (.w32) (.r8) 0x0000000000000001#64,
  .movImm (.w32) (.r9) 0x0000000000000001#64
]
private def mesh_bb_430 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64
]
private def mesh_bb_436 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r8) (.r8),
  .movImm (.w32) (.r9) 0x0000000000000001#64
]
private def mesh_bb_445 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rdi) (.lo (.rax)),
  .aluRR (.w32) (.xor) (.r10) (.r10),
  .testRR (.w64) (.rdi) (.rdi)
]
private def mesh_bb_463 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r10) (.r10)
]
private def mesh_bb_466 : List X86MemInstr := [
  .movRR (.w64) (.r11) (.r10)
]
private def mesh_bb_469 : List X86MemInstr := [
  .movRR (.w64) (.rbx) (.r11)
]
private def mesh_bb_472 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64
]
private def mesh_bb_478 : List X86MemInstr := [
  .movRR (.w64) (.r8) (.rbx)
]
private def mesh_bb_481 : List X86MemInstr := [
  .movRR (.w64) (.rax) (.r8),
  .pop (.r12),
  .pop (.rbx)
]
private def meshCfgCheck (prog : List DecodedMemInstr) : Bool :=
  checkStraightBlock prog 0 24 mesh_bb_0 &&
  checkCtrlAt prog 24 30 (.jcc (.e) 171) &&
  checkStraightBlock prog 30 67 mesh_bb_30 &&
  checkCtrlAt prog 67 69 (.jcc (.ne) 101) &&
  checkStraightBlock prog 69 101 mesh_bb_69 &&
  checkStraightBlock prog 101 105 mesh_bb_101 &&
  checkCtrlAt prog 105 107 (.jcc (.ne) 139) &&
  checkStraightBlock prog 107 139 mesh_bb_107 &&
  checkStraightBlock prog 139 142 mesh_bb_139 &&
  checkCtrlAt prog 142 144 (.jcc (.e) 156) &&
  checkStraightBlock prog 144 156 mesh_bb_144 &&
  checkStraightBlock prog 156 160 mesh_bb_156 &&
  checkCtrlAt prog 160 162 (.jcc (.ne) 171) &&
  checkStraightBlock prog 162 171 mesh_bb_162 &&
  checkStraightBlock prog 171 187 mesh_bb_171 &&
  checkCtrlAt prog 187 193 (.jcc (.e) 472) &&
  checkStraightBlock prog 193 208 mesh_bb_193 &&
  checkCtrlAt prog 208 210 (.jcc (.e) 309) &&
  checkStraightBlock prog 210 242 mesh_bb_210 &&
  checkCtrlAt prog 242 244 (.jcc (.ne) 277) &&
  checkStraightBlock prog 244 277 mesh_bb_244 &&
  checkStraightBlock prog 277 280 mesh_bb_277 &&
  checkCtrlAt prog 280 282 (.jcc (.e) 294) &&
  checkStraightBlock prog 282 294 mesh_bb_282 &&
  checkStraightBlock prog 294 298 mesh_bb_294 &&
  checkCtrlAt prog 298 300 (.jcc (.ne) 309) &&
  checkStraightBlock prog 300 309 mesh_bb_300 &&
  checkStraightBlock prog 309 326 mesh_bb_309 &&
  checkCtrlAt prog 326 332 (.jcc (.e) 469) &&
  checkStraightBlock prog 332 347 mesh_bb_332 &&
  checkCtrlAt prog 347 349 (.jcc (.e) 445) &&
  checkStraightBlock prog 349 380 mesh_bb_349 &&
  checkCtrlAt prog 380 382 (.jcc (.ne) 413) &&
  checkStraightBlock prog 382 413 mesh_bb_382 &&
  checkStraightBlock prog 413 416 mesh_bb_413 &&
  checkCtrlAt prog 416 418 (.jcc (.e) 430) &&
  checkStraightBlock prog 418 430 mesh_bb_418 &&
  checkStraightBlock prog 430 434 mesh_bb_430 &&
  checkCtrlAt prog 434 436 (.jcc (.ne) 445) &&
  checkStraightBlock prog 436 445 mesh_bb_436 &&
  checkStraightBlock prog 445 461 mesh_bb_445 &&
  checkCtrlAt prog 461 463 (.jcc (.e) 466) &&
  checkStraightBlock prog 463 466 mesh_bb_463 &&
  checkStraightBlock prog 466 469 mesh_bb_466 &&
  checkStraightBlock prog 469 472 mesh_bb_469 &&
  checkStraightBlock prog 472 476 mesh_bb_472 &&
  checkCtrlAt prog 476 478 (.jcc (.ne) 481) &&
  checkStraightBlock prog 478 481 mesh_bb_478 &&
  checkStraightBlock prog 481 487 mesh_bb_481 &&
  checkCtrlAt prog 487 488 (.ret)

-- === rt (63 insns, 17 BBs) ===
private def rt_bb_0 : List X86MemInstr := [
  .push (.rbx),
  .push (.r12),
  .push (.r13),
  .push (.r14),
  .push (.r15),
  .push (.rbp),
  .movRR (.w64) (.rbp) (.rsp),
  .aluRI (.w64) (.sub) (.rsp) 0x0000000000000010#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } (.rcx),
  .movRR (.w64) (.r14) (.rsi),
  .movRR (.w64) (.r15) (.rdx),
  .movRR (.w64) (.r10) (.r8),
  .movRR (.w64) (.r11) (.r9),
  .movRR (.w64) (.r9) (.rdi),
  .movImm (.w64) (.r8) 0xffffffffffffffff#64,
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000001#64,
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.rbx) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000001#64,
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .movRR (.w64) (.r13) (.rbx),
  .aluRR (.w64) (.and) (.r13) (.r12),
  .testRR (.w64) (.r13) (.r13)
]
private def rt_bb_79 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def rt_bb_89 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffc#64
]
private def rt_bb_101 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000000#64
]
private def rt_bb_111 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffe#64
]
private def rt_bb_123 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000001#64
]
private def rt_bb_133 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r8) (.r8)
]
private def rt_bb_141 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } 0x0000000000000000#64
]
private def rt_bb_152 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffd#64
]
private def rt_bb_164 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64
]
private def rt_bb_174 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffb#64
]
private def rt_bb_186 : List X86MemInstr := [
  .movRR (.w64) (.r10) (.r14),
  .aluRR (.w64) (.and) (.r10) (.r9),
  .aluRR (.w64) (.cmp) (.r10) (.r9)
]
private def rt_bb_201 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r8) (.r8)
]
private def rt_bb_209 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xffffffffffffffff#64
]
private def rt_bb_221 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffa#64
]
private def rt_bb_228 : List X86MemInstr := [
  .movRR (.w64) (.rax) (.r8),
  .aluRI (.w64) (.add) (.rsp) 0x0000000000000010#64,
  .pop (.rbp),
  .pop (.r15),
  .pop (.r14),
  .pop (.r13),
  .pop (.r12),
  .pop (.rbx)
]
private def rtCfgCheck (prog : List DecodedMemInstr) : Bool :=
  checkStraightBlock prog 0 73 rt_bb_0 &&
  checkCtrlAt prog 73 79 (.jcc (.e) 221) &&
  checkStraightBlock prog 79 83 rt_bb_79 &&
  checkCtrlAt prog 83 89 (.jcc (.e) 101) &&
  checkStraightBlock prog 89 96 rt_bb_89 &&
  checkCtrlAt prog 96 101 (.jmp 216) &&
  checkStraightBlock prog 101 105 rt_bb_101 &&
  checkCtrlAt prog 105 111 (.jcc (.e) 123) &&
  checkStraightBlock prog 111 118 rt_bb_111 &&
  checkCtrlAt prog 118 123 (.jmp 216) &&
  checkStraightBlock prog 123 127 rt_bb_123 &&
  checkCtrlAt prog 127 133 (.jcc (.ne) 141) &&
  checkStraightBlock prog 133 136 rt_bb_133 &&
  checkCtrlAt prog 136 141 (.jmp 216) &&
  checkStraightBlock prog 141 146 rt_bb_141 &&
  checkCtrlAt prog 146 152 (.jcc (.e) 164) &&
  checkStraightBlock prog 152 159 rt_bb_152 &&
  checkCtrlAt prog 159 164 (.jmp 216) &&
  checkStraightBlock prog 164 168 rt_bb_164 &&
  checkCtrlAt prog 168 174 (.jcc (.ne) 186) &&
  checkStraightBlock prog 174 181 rt_bb_174 &&
  checkCtrlAt prog 181 186 (.jmp 216) &&
  checkStraightBlock prog 186 195 rt_bb_186 &&
  checkCtrlAt prog 195 201 (.jcc (.ne) 209) &&
  checkStraightBlock prog 201 204 rt_bb_201 &&
  checkCtrlAt prog 204 209 (.jmp 216) &&
  checkStraightBlock prog 209 216 rt_bb_209 &&
  checkCtrlAt prog 216 221 (.jmp 228) &&
  checkStraightBlock prog 221 228 rt_bb_221 &&
  checkStraightBlock prog 228 245 rt_bb_228 &&
  checkCtrlAt prog 245 246 (.ret)

-- === rg (104 insns, 30 BBs) ===
private def rg_bb_0 : List X86MemInstr := [
  .push (.rbx),
  .push (.r12),
  .push (.r13),
  .push (.r14),
  .push (.r15),
  .push (.rbp),
  .movRR (.w64) (.rbp) (.rsp),
  .aluRI (.w64) (.sub) (.rsp) 0x0000000000000030#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 } (.rcx),
  .movRR (.w64) (.r10) (.rdx),
  .movImm (.w64) (.r8) 0xffffffffffffffff#64,
  .aluRR (.w32) (.xor) (.r9) (.r9),
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .aluRI (.w64) (.cmp) (.rdx) 0x0000000000000040#64
]
private def rg_bb_49 : List X86MemInstr := [
  .load (.w64) (.r10) { base := some (.rdi), index := none, disp := none },
  .load (.w64) (.r12) { base := some (.rdi), index := none, disp := some 0x0000000000000008#64 },
  .load (.w64) (.r15) { base := some (.rdi), index := none, disp := some 0x0000000000000010#64 },
  .load (.w64) (.r13) { base := some (.rdi), index := none, disp := some 0x0000000000000018#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000020#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000028#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000030#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000038#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 } (.rax),
  .movRR (.w64) (.r11) (.r13),
  .movRR (.w64) (.rbx) (.r10),
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000001#64
]
private def rg_bb_112 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000004#64
]
private def rg_bb_122 : List X86MemInstr := [
  .movRR (.w64) (.r14) (.r12),
  .aluRI (.w64) (.and) (.r14) 0x000000000000003f#64,
  .aluRI (.w64) (.cmp) (.r14) 0x000000000000003f#64
]
private def rg_bb_139 : List X86MemInstr := [
  .movRR (.w64) (.rdi) (.r15),
  .aluRR (.w64) (.and) (.rdi) (.r12),
  .aluRI (.w64) (.cmp) (.rdi) 0x0000000000000000#64
]
private def rg_bb_151 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r13) 0x0000000000000002#64
]
private def rg_bb_157 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } 0x0000000000000000#64
]
private def rg_bb_164 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000003#64
]
private def rg_bb_170 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } 0x0000000000000001#64
]
private def rg_bb_177 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } 0x0000000000000001#64
]
private def rg_bb_184 : List X86MemInstr := [
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 },
  .aluRR (.w64) (.or) (.rax) (.rcx),
  .movRR (.w64) (.r10) (.rax),
  .aluRI (.w64) (.cmp) (.rax) 0x0000000000000000#64
]
private def rg_bb_204 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r8) (.r8),
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_212 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff8#64,
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_224 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff9#64,
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_236 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffa#64,
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_248 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffb#64,
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_260 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffc#64,
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_272 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffd#64,
  .movRR (.w64) (.r9) (.rdi)
]
private def rg_bb_284 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffe#64,
  .movRR (.w64) (.r10) (.r14),
  .aluRI (.w64) (.xor) (.r10) 0x000000000000003f#64,
  .movRR (.w64) (.r9) (.r10)
]
private def rg_bb_303 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xffffffffffffffff#64,
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def rg_bb_315 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xffffffffffffffff#64,
  .aluRR (.w32) (.xor) (.r9) (.r9),
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .aluRR (.w32) (.xor) (.rbx) (.rbx)
]
private def rg_bb_330 : List X86MemInstr := [
  .store (.w64) { base := some (.rsi), index := none, disp := none } (.r8),
  .store (.w64) { base := some (.rsi), index := none, disp := some 0x0000000000000008#64 } (.r9),
  .store (.w64) { base := some (.rsi), index := none, disp := some 0x0000000000000010#64 } (.r11),
  .store (.w64) { base := some (.rsi), index := none, disp := some 0x0000000000000018#64 } (.rbx),
  .movRR (.w64) (.rax) (.r8),
  .aluRI (.w64) (.add) (.rsp) 0x0000000000000030#64,
  .pop (.rbp),
  .pop (.r15),
  .pop (.r14),
  .pop (.r13),
  .pop (.r12),
  .pop (.rbx)
]
private def rgCfgCheck (prog : List DecodedMemInstr) : Bool :=
  checkStraightBlock prog 0 43 rg_bb_0 &&
  checkCtrlAt prog 43 49 (.jcc (.ne) 315) &&
  checkStraightBlock prog 49 106 rg_bb_49 &&
  checkCtrlAt prog 106 112 (.jcc (.b) 303) &&
  checkStraightBlock prog 112 116 rg_bb_112 &&
  checkCtrlAt prog 116 122 (.jcc (.a) 303) &&
  checkStraightBlock prog 122 133 rg_bb_122 &&
  checkCtrlAt prog 133 139 (.jcc (.ne) 284) &&
  checkStraightBlock prog 139 149 rg_bb_139 &&
  checkCtrlAt prog 149 151 (.jcc (.ne) 272) &&
  checkStraightBlock prog 151 155 rg_bb_151 &&
  checkCtrlAt prog 155 157 (.jcc (.b) 260) &&
  checkStraightBlock prog 157 162 rg_bb_157 &&
  checkCtrlAt prog 162 164 (.jcc (.ne) 248) &&
  checkStraightBlock prog 164 168 rg_bb_164 &&
  checkCtrlAt prog 168 170 (.jcc (.e) 177) &&
  checkStraightBlock prog 170 175 rg_bb_170 &&
  checkCtrlAt prog 175 177 (.jcc (.ne) 236) &&
  checkStraightBlock prog 177 182 rg_bb_177 &&
  checkCtrlAt prog 182 184 (.jcc (.ne) 224) &&
  checkStraightBlock prog 184 202 rg_bb_184 &&
  checkCtrlAt prog 202 204 (.jcc (.ne) 212) &&
  checkStraightBlock prog 204 210 rg_bb_204 &&
  checkCtrlAt prog 210 212 (.jmp 222) &&
  checkStraightBlock prog 212 222 rg_bb_212 &&
  checkCtrlAt prog 222 224 (.jmp 234) &&
  checkStraightBlock prog 224 234 rg_bb_224 &&
  checkCtrlAt prog 234 236 (.jmp 246) &&
  checkStraightBlock prog 236 246 rg_bb_236 &&
  checkCtrlAt prog 246 248 (.jmp 258) &&
  checkStraightBlock prog 248 258 rg_bb_248 &&
  checkCtrlAt prog 258 260 (.jmp 270) &&
  checkStraightBlock prog 260 270 rg_bb_260 &&
  checkCtrlAt prog 270 272 (.jmp 282) &&
  checkStraightBlock prog 272 282 rg_bb_272 &&
  checkCtrlAt prog 282 284 (.jmp 301) &&
  checkStraightBlock prog 284 301 rg_bb_284 &&
  checkCtrlAt prog 301 303 (.jmp 313) &&
  checkStraightBlock prog 303 313 rg_bb_303 &&
  checkCtrlAt prog 313 315 (.jmp 330) &&
  checkStraightBlock prog 315 330 rg_bb_315 &&
  checkStraightBlock prog 330 362 rg_bb_330 &&
  checkCtrlAt prog 362 363 (.ret)

-- === qa (233 insns, 61 BBs) ===
private def qa_bb_0 : List X86MemInstr := [
  .push (.rbx),
  .push (.r12),
  .push (.r13),
  .push (.r14),
  .push (.r15),
  .push (.rbp),
  .movRR (.w64) (.rbp) (.rsp),
  .aluRI (.w64) (.sub) (.rsp) 0x0000000000000050#64,
  .movRR (.w64) (.r14) (.rsi),
  .movRR (.w64) (.r10) (.rdx),
  .aluRR (.w32) (.xor) (.r8) (.r8),
  .aluRR (.w32) (.xor) (.r9) (.r9),
  .aluRR (.w32) (.xor) (.rax) (.rax),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } (.rax),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 } (.rax),
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .aluRI (.w64) (.cmp) (.rdx) 0x0000000000000080#64
]
private def qa_bb_55 : List X86MemInstr := [
  .load (.w64) (.r15) { base := some (.rdi), index := none, disp := none },
  .load (.w64) (.rbx) { base := some (.rdi), index := none, disp := some 0x0000000000000008#64 },
  .load (.w64) (.rsi) { base := some (.rdi), index := none, disp := some 0x0000000000000010#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000018#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rax),
  .load (.w64) (.r13) { base := some (.rdi), index := none, disp := some 0x0000000000000020#64 },
  .load (.w64) (.r10) { base := some (.rdi), index := none, disp := some 0x0000000000000028#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000030#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc0#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000038#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000040#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000048#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .load (.w64) (.r12) { base := some (.rdi), index := none, disp := some 0x0000000000000050#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000078#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 } (.rax),
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000002#64
]
private def qa_bb_132 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffe#64
]
private def qa_bb_139 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_145 : List X86MemInstr := [
  .aluRR (.w64) (.cmp) (.rbx) (.rsi)
]
private def qa_bb_150 : List X86MemInstr := [
  .movRR (.w64) (.rax) (.rsi),
  .aluRR (.w64) (.sub) (.rax) (.rbx),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 } (.rax),
  .movRR (.w64) (.r11) (.rax),
  .aluRR (.w64) (.cmp) (.rax) (.r10)
]
private def qa_bb_168 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffd#64
]
private def qa_bb_177 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffd#64
]
private def qa_bb_184 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_190 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r13) 0x0000000000000001#64,
  .setcc (.ae) (.lo (.rax)),
  .movzx8 (.rax) (.lo (.rax)),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 } (.rax),
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 },
  .aluRR (.w64) (.cmp) (.r13) (.rcx),
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.rsi) (.lo (.rax)),
  .aluRR (.w64) (.cmp) (.r13) (.r11),
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.rbx) (.lo (.rax)),
  .movRR (.w64) (.rax) (.rcx),
  .aluRR (.w64) (.cmp) (.rcx) (.r10),
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.rax) (.lo (.rax)),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 } (.rax),
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000015180#64,
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.rax) (.lo (.rax)),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rax),
  .load (.w64) (.r10) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 },
  .aluRR (.w32) (.and) (.r10) (.rsi),
  .movRR (.w64) (.r11) (.r10),
  .aluRR (.w32) (.and) (.r11) (.rbx)
]
private def qa_bb_272 : List X86MemInstr := [
  .movRR (.w64) (.rax) (.r11),
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 },
  .aluRR (.w32) (.and) (.rax) (.rcx),
  .movRR (.w64) (.r10) (.rax),
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 },
  .aluRR (.w32) (.and) (.rax) (.rcx),
  .movRR (.w64) (.r11) (.rax),
  .testRR (.w64) (.rax) (.rax)
]
private def qa_bb_298 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffc#64
]
private def qa_bb_305 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_311 : List X86MemInstr := [
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc8#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc0#64 },
  .aluRR (.w64) (.cmp) (.rax) (.rcx)
]
private def qa_bb_324 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffb#64
]
private def qa_bb_331 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_337 : List X86MemInstr := [
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 },
  .aluRR (.w64) (.cmp) (.rax) (.rcx)
]
private def qa_bb_350 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } 0x0000000000000000#64
]
private def qa_bb_357 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffffa#64
]
private def qa_bb_364 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_370 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000001#64
]
private def qa_bb_376 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r12) 0x0000000000000004#64
]
private def qa_bb_382 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff9#64
]
private def qa_bb_389 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_399 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.rbx) (.rbx)
]
private def qa_bb_401 : List X86MemInstr := [
  .aluRR (.w64) (.cmp) (.rbx) (.r12)
]
private def qa_bb_406 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_412 : List X86MemInstr := [
  .movRR (.w64) (.r10) (.rbx),
  .shift (.w64) (.shl) (.r10) (.imm 3),
  .lea (.w64) (.r11) { base := some (.r10), index := none, disp := some 0x0000000000000058#64 },
  .movRR (.w64) (.r10) (.r11),
  .aluRI (.w64) (.and) (.r10) 0x000000000000007f#64,
  .lea (.w64) (.r11) { base := some (.r10), index := none, disp := some 0x0000000000000004#64 },
  .movRR (.w64) (.rsi) (.r11),
  .aluRI (.w64) (.and) (.rsi) 0x000000000000007f#64,
  .load (.w32) (.r11) { base := some (.rdi), index := some (.r10, 0), disp := none },
  .load (.w32) (.r10) { base := some (.rdi), index := some (.rsi, 0), disp := none },
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000001#64
]
private def qa_bb_455 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000003#64
]
private def qa_bb_461 : List X86MemInstr := [
  .movRR (.w64) (.rcx) (.r11),
  .movImm (.w32) (.r10) 0x0000000000000001#64,
  .shift (.w64) (.shl) (.r10) (.cl),
  .movRR (.w64) (.r11) (.r9),
  .aluRR (.w64) (.and) (.r11) (.r10),
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000000#64
]
private def qa_bb_485 : List X86MemInstr := [
  .movRR (.w64) (.r11) (.r9),
  .aluRR (.w64) (.or) (.r11) (.r10),
  .movRR (.w64) (.r9) (.r11)
]
private def qa_bb_496 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff6#64
]
private def qa_bb_505 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff7#64
]
private def qa_bb_514 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff8#64
]
private def qa_bb_521 : List X86MemInstr := [
  .inc (.w64) (.rbx)
]
private def qa_bb_526 : List X86MemInstr := [
  .movRR (.w64) (.rax) (.r9),
  .aluRI (.w64) (.and) (.rax) 0x0000000000000001#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } (.rax),
  .movRR (.w64) (.r10) (.r9),
  .shift (.w64) (.shr) (.r10) (.imm 1),
  .movRR (.w64) (.rax) (.r10),
  .aluRI (.w64) (.and) (.rax) 0x0000000000000001#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rax),
  .movRR (.w64) (.r10) (.r9),
  .shift (.w64) (.shr) (.r10) (.imm 2),
  .movRR (.w64) (.rbx) (.r10),
  .aluRI (.w64) (.and) (.rbx) 0x0000000000000001#64,
  .movRR (.w64) (.r10) (.r9),
  .shift (.w64) (.shr) (.r10) (.imm 3),
  .movRR (.w64) (.r11) (.r10),
  .aluRI (.w64) (.and) (.r11) 0x0000000000000001#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 },
  .aluRR (.w64) (.add) (.rax) (.rcx),
  .movRR (.w64) (.rsi) (.rax),
  .lea (.w64) (.r10) { base := some (.rbx), index := some (.r11, 0), disp := none },
  .lea (.w64) (.r11) { base := some (.rax), index := some (.r10, 0), disp := none },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } (.r11)
]
private def qa_bb_608 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_614 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000000#64
]
private def qa_bb_620 : List X86MemInstr := [
  .movRR (.w64) (.r10) (.r9),
  .aluRI (.w64) (.and) (.r10) 0x0000000000000001#64,
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def qa_bb_633 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff5#64
]
private def qa_bb_642 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000001#64
]
private def qa_bb_648 : List X86MemInstr := [
  .movRR (.w64) (.r10) (.r9),
  .aluRI (.w64) (.and) (.r10) 0x0000000000000005#64,
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def qa_bb_661 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff4#64
]
private def qa_bb_670 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } 0x0000000000000002#64
]
private def qa_bb_677 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff3#64
]
private def qa_bb_684 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64
]
private def qa_bb_690 : List X86MemInstr := [
  .load (.w64) (.r11) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 },
  .aluRR (.w32) (.xor) (.r10) (.r10)
]
private def qa_bb_697 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000004#64
]
private def qa_bb_703 : List X86MemInstr := [
  .aluRR (.w64) (.cmp) (.r12) (.r10)
]
private def qa_bb_708 : List X86MemInstr := [
  .movRR (.w64) (.rsi) (.r10),
  .shift (.w64) (.shl) (.rsi) (.imm 3),
  .lea (.w64) (.rbx) { base := some (.rsi), index := none, disp := some 0x0000000000000058#64 },
  .movRR (.w64) (.rsi) (.rbx),
  .aluRI (.w64) (.and) (.rsi) 0x000000000000007f#64,
  .load (.w64) (.rbx) { base := some (.rdi), index := some (.rsi, 0), disp := none },
  .aluRR (.w64) (.or) (.r11) (.rbx)
]
private def qa_bb_733 : List X86MemInstr := [
  .inc (.w64) (.r10)
]
private def qa_bb_738 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r11) 0x0000000000000000#64
]
private def qa_bb_744 : List X86MemInstr := [
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 } (.r13)
]
private def qa_bb_750 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xfffffffffffffff2#64
]
private def qa_bb_759 : List X86MemInstr := [
  .movImm (.w64) (.r8) 0xffffffffffffffff#64
]
private def qa_bb_766 : List X86MemInstr := [
  .store (.w64) { base := some (.r14), index := none, disp := none } (.r8),
  .store (.w64) { base := some (.r14), index := none, disp := some 0x0000000000000008#64 } (.r9),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 },
  .store (.w64) { base := some (.r14), index := none, disp := some 0x0000000000000010#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 },
  .store (.w64) { base := some (.r14), index := none, disp := some 0x0000000000000018#64 } (.rax),
  .movRR (.w64) (.rax) (.r8),
  .aluRI (.w64) (.add) (.rsp) 0x0000000000000050#64,
  .pop (.rbp),
  .pop (.r15),
  .pop (.r14),
  .pop (.r13),
  .pop (.r12),
  .pop (.rbx)
]
private def qaCfgCheck (prog : List DecodedMemInstr) : Bool :=
  checkStraightBlock prog 0 49 qa_bb_0 &&
  checkCtrlAt prog 49 55 (.jcc (.ne) 759) &&
  checkStraightBlock prog 55 130 qa_bb_55 &&
  checkCtrlAt prog 130 132 (.jcc (.be) 139) &&
  checkStraightBlock prog 132 139 qa_bb_132 &&
  checkStraightBlock prog 139 143 qa_bb_139 &&
  checkCtrlAt prog 143 145 (.jcc (.ne) 184) &&
  checkStraightBlock prog 145 148 qa_bb_145 &&
  checkCtrlAt prog 148 150 (.jcc (.ae) 177) &&
  checkStraightBlock prog 150 166 qa_bb_150 &&
  checkCtrlAt prog 166 168 (.jcc (.be) 175) &&
  checkStraightBlock prog 168 175 qa_bb_168 &&
  checkCtrlAt prog 175 177 (.jmp 184) &&
  checkStraightBlock prog 177 184 qa_bb_177 &&
  checkStraightBlock prog 184 188 qa_bb_184 &&
  checkCtrlAt prog 188 190 (.jcc (.ne) 305) &&
  checkStraightBlock prog 190 272 qa_bb_190 &&
  checkStraightBlock prog 272 296 qa_bb_272 &&
  checkCtrlAt prog 296 298 (.jcc (.ne) 305) &&
  checkStraightBlock prog 298 305 qa_bb_298 &&
  checkStraightBlock prog 305 309 qa_bb_305 &&
  checkCtrlAt prog 309 311 (.jcc (.ne) 331) &&
  checkStraightBlock prog 311 322 qa_bb_311 &&
  checkCtrlAt prog 322 324 (.jcc (.b) 331) &&
  checkStraightBlock prog 324 331 qa_bb_324 &&
  checkStraightBlock prog 331 335 qa_bb_331 &&
  checkCtrlAt prog 335 337 (.jcc (.ne) 364) &&
  checkStraightBlock prog 337 348 qa_bb_337 &&
  checkCtrlAt prog 348 350 (.jcc (.ne) 357) &&
  checkStraightBlock prog 350 355 qa_bb_350 &&
  checkCtrlAt prog 355 357 (.jcc (.ne) 364) &&
  checkStraightBlock prog 357 364 qa_bb_357 &&
  checkStraightBlock prog 364 368 qa_bb_364 &&
  checkCtrlAt prog 368 370 (.jcc (.ne) 389) &&
  checkStraightBlock prog 370 374 qa_bb_370 &&
  checkCtrlAt prog 374 376 (.jcc (.b) 382) &&
  checkStraightBlock prog 376 380 qa_bb_376 &&
  checkCtrlAt prog 380 382 (.jcc (.be) 389) &&
  checkStraightBlock prog 382 389 qa_bb_382 &&
  checkStraightBlock prog 389 393 qa_bb_389 &&
  checkCtrlAt prog 393 399 (.jcc (.ne) 608) &&
  checkStraightBlock prog 399 401 qa_bb_399 &&
  checkStraightBlock prog 401 404 qa_bb_401 &&
  checkCtrlAt prog 404 406 (.jcc (.ae) 526) &&
  checkStraightBlock prog 406 410 qa_bb_406 &&
  checkCtrlAt prog 410 412 (.jcc (.ne) 521) &&
  checkStraightBlock prog 412 453 qa_bb_412 &&
  checkCtrlAt prog 453 455 (.jcc (.ne) 514) &&
  checkStraightBlock prog 455 459 qa_bb_455 &&
  checkCtrlAt prog 459 461 (.jcc (.a) 505) &&
  checkStraightBlock prog 461 483 qa_bb_461 &&
  checkCtrlAt prog 483 485 (.jcc (.ne) 496) &&
  checkStraightBlock prog 485 494 qa_bb_485 &&
  checkCtrlAt prog 494 496 (.jmp 503) &&
  checkStraightBlock prog 496 503 qa_bb_496 &&
  checkCtrlAt prog 503 505 (.jmp 512) &&
  checkStraightBlock prog 505 512 qa_bb_505 &&
  checkCtrlAt prog 512 514 (.jmp 521) &&
  checkStraightBlock prog 514 521 qa_bb_514 &&
  checkStraightBlock prog 521 524 qa_bb_521 &&
  checkCtrlAt prog 524 526 (.jmp 401) &&
  checkStraightBlock prog 526 608 qa_bb_526 &&
  checkStraightBlock prog 608 612 qa_bb_608 &&
  checkCtrlAt prog 612 614 (.jcc (.ne) 684) &&
  checkStraightBlock prog 614 618 qa_bb_614 &&
  checkCtrlAt prog 618 620 (.jcc (.ne) 642) &&
  checkStraightBlock prog 620 631 qa_bb_620 &&
  checkCtrlAt prog 631 633 (.jcc (.ne) 640) &&
  checkStraightBlock prog 633 640 qa_bb_633 &&
  checkCtrlAt prog 640 642 (.jmp 684) &&
  checkStraightBlock prog 642 646 qa_bb_642 &&
  checkCtrlAt prog 646 648 (.jcc (.ne) 670) &&
  checkStraightBlock prog 648 659 qa_bb_648 &&
  checkCtrlAt prog 659 661 (.jcc (.ne) 668) &&
  checkStraightBlock prog 661 668 qa_bb_661 &&
  checkCtrlAt prog 668 670 (.jmp 684) &&
  checkStraightBlock prog 670 675 qa_bb_670 &&
  checkCtrlAt prog 675 677 (.jcc (.ae) 684) &&
  checkStraightBlock prog 677 684 qa_bb_677 &&
  checkStraightBlock prog 684 688 qa_bb_684 &&
  checkCtrlAt prog 688 690 (.jcc (.ne) 757) &&
  checkStraightBlock prog 690 697 qa_bb_690 &&
  checkStraightBlock prog 697 701 qa_bb_697 &&
  checkCtrlAt prog 701 703 (.jcc (.ae) 738) &&
  checkStraightBlock prog 703 706 qa_bb_703 &&
  checkCtrlAt prog 706 708 (.jcc (.a) 733) &&
  checkStraightBlock prog 708 733 qa_bb_708 &&
  checkStraightBlock prog 733 736 qa_bb_733 &&
  checkCtrlAt prog 736 738 (.jmp 697) &&
  checkStraightBlock prog 738 742 qa_bb_738 &&
  checkCtrlAt prog 742 744 (.jcc (.ne) 750) &&
  checkStraightBlock prog 744 748 qa_bb_744 &&
  checkCtrlAt prog 748 750 (.jmp 757) &&
  checkStraightBlock prog 750 757 qa_bb_750 &&
  checkCtrlAt prog 757 759 (.jmp 766) &&
  checkStraightBlock prog 759 766 qa_bb_759 &&
  checkStraightBlock prog 766 806 qa_bb_766 &&
  checkCtrlAt prog 806 807 (.ret)

-- === ms (383 insns, 57 BBs) ===
private def ms_bb_0 : List X86MemInstr := [
  .push (.rbx),
  .push (.r12),
  .push (.r13),
  .push (.r14),
  .push (.r15),
  .push (.rbp),
  .movRR (.w64) (.rbp) (.rsp),
  .aluRI (.w64) (.sub) (.rsp) 0x00000000000000a0#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rsi),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc0#64 } (.rdx),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } (.rcx),
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } 0x0000000000000003#64,
  .setcc (.be) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .movRR (.w64) (.r8) (.rcx),
  .aluRI (.w64) (.and) (.r8) 0x0000000000000001#64,
  .movRR (.w64) (.r9) (.rcx),
  .aluRI (.w64) (.and) (.r9) 0x0000000000000002#64,
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rax) (.lo (.rax)),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff80#64 } (.rax),
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax))
]
private def ms_bb_79 : List X86MemInstr := [
  .movzx8 (.rax) (.lo (.rax)),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff88#64 } (.rax),
  .movRR (.w64) (.r8) (.rcx),
  .aluRI (.w64) (.and) (.r8) 0x0000000000000003#64,
  .movRR (.w64) (.r9) (.r8),
  .aluRI (.w64) (.xor) (.r9) 0x0000000000000003#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc8#64 } (.r9),
  .movImm (.w64) (.r11) 0xffffffffffffffff#64,
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .aluRR (.w32) (.xor) (.r14) (.r14),
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc0#64 } 0x0000000000000200#64
]
private def ms_bb_130 : List X86MemInstr := [
  .testRR (.w64) (.r10) (.r10)
]
private def ms_bb_139 : List X86MemInstr := [
  .load (.w64) (.r9) { base := some (.rdi), index := none, disp := none },
  .load (.w64) (.r8) { base := some (.rdi), index := none, disp := some 0x0000000000000008#64 },
  .load (.w64) (.r13) { base := some (.rdi), index := none, disp := some 0x0000000000000010#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000018#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000020#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000028#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 } (.rax),
  .load (.w64) (.r10) { base := some (.rdi), index := none, disp := some 0x0000000000000030#64 },
  .load (.w64) (.rsi) { base := some (.rdi), index := none, disp := some 0x0000000000000038#64 },
  .load (.w64) (.r12) { base := some (.rdi), index := none, disp := some 0x0000000000000040#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000048#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000050#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000058#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 } (.rax),
  .load (.w64) (.r15) { base := some (.rdi), index := none, disp := some 0x0000000000000060#64 },
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000068#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa0#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000070#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff90#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000078#64 }
]
private def ms_bb_234 : List X86MemInstr := [
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 } (.rax),
  .movRR (.w64) (.rax) (.r13),
  .aluRR (.w64) (.xor) (.rax) (.r10),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } (.rax),
  .load (.w64) (.r10) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 },
  .aluRR (.w64) (.xor) (.r10) (.rsi),
  .load (.w64) (.r13) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 },
  .aluRR (.w64) (.xor) (.r13) (.r12),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 },
  .aluRR (.w64) (.xor) (.rax) (.rcx),
  .load (.w64) (.r12) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 },
  .aluRR (.w64) (.or) (.r12) (.r10),
  .movRR (.w64) (.r10) (.r13),
  .aluRR (.w64) (.or) (.r10) (.rax),
  .movRR (.w64) (.rax) (.r12),
  .aluRR (.w64) (.or) (.rax) (.r10),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 } (.rax),
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r13) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64,
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.rsi) (.lo (.rax))
]
private def ms_bb_317 : List X86MemInstr := [
  .aluRR (.w64) (.cmp) (.r9) (.r8),
  .setcc (.ne) (.lo (.rax)),
  .movzx8 (.r10) (.lo (.rax)),
  .movRR (.w64) (.r12) (.rsi),
  .aluRR (.w32) (.and) (.r12) (.r10),
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffff88#64 } 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r8) (.lo (.rax)),
  .movRR (.w64) (.r9) (.r8),
  .aluRR (.w32) (.or) (.r9) (.r12),
  .movRR (.w64) (.r10) (.r13),
  .aluRR (.w32) (.and) (.r10) (.r9),
  .testRR (.w64) (.r10) (.r10)
]
private def ms_bb_366 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 } 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r9) (.lo (.rax)),
  .movRR (.w64) (.r10) (.r8),
  .aluRR (.w32) (.or) (.r10) (.r9),
  .testRR (.w64) (.r10) (.r10)
]
private def ms_bb_393 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 } 0x0000000000000001#64
]
private def ms_bb_404 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffff80#64 } 0x0000000000000000#64
]
private def ms_bb_411 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 } 0x0000000000000000#64
]
private def ms_bb_422 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000180#64
]
private def ms_bb_435 : List X86MemInstr := [
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa0#64 } 0x0000000000000001#64
]
private def ms_bb_446 : List X86MemInstr := [
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff90#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 },
  .aluRR (.w64) (.or) (.rax) (.rcx),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } (.rax),
  .aluMI (.w64) (.cmp) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } 0x0000000000000000#64
]
private def ms_bb_472 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000000#64
]
private def ms_bb_482 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r10) (.r10),
  .aluRR (.w32) (.xor) (.rsi) (.rsi),
  .aluRR (.w32) (.xor) (.r12) (.r12),
  .aluRR (.w32) (.xor) (.r9) (.r9)
]
private def ms_bb_493 : List X86MemInstr := [
  .aluRR (.w64) (.cmp) (.r9) (.r15)
]
private def ms_bb_498 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def ms_bb_504 : List X86MemInstr := [
  .lea (.w64) (.r8) { base := some (.r9), index := none, disp := some 0x0000000000000080#64 },
  .movRR (.w64) (.r13) (.r8),
  .aluRI (.w64) (.and) (.r13) 0x00000000000001ff#64,
  .loadZx8 (.r8) { base := some (.rdi), index := some (.r13, 0), disp := none },
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000020#64
]
private def ms_bb_532 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x000000000000007f#64
]
private def ms_bb_538 : List X86MemInstr := [
  .movImm (.w64) (.r10) 0xfffffffffffffff7#64,
  .movRR (.w64) (.rsi) (.r9)
]
private def ms_bb_550 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r12) 0x000000000000002e#64
]
private def ms_bb_556 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r8) 0x000000000000002e#64
]
private def ms_bb_562 : List X86MemInstr := [
  .movImm (.w64) (.r10) 0xfffffffffffffff6#64,
  .movRR (.w64) (.r13) (.r9),
  .aluRI (.w64) (.sub) (.r13) 0x0000000000000001#64,
  .movRR (.w64) (.rsi) (.r13)
]
private def ms_bb_579 : List X86MemInstr := [
  .movRR (.w64) (.r12) (.r8)
]
private def ms_bb_582 : List X86MemInstr := [
  .inc (.w64) (.r9)
]
private def ms_bb_587 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r10) 0x0000000000000000#64
]
private def ms_bb_597 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x0000000000000009#64
]
private def ms_bb_607 : List X86MemInstr := [
  .loadZx8 (.r8) { base := some (.rdi), index := none, disp := some 0x0000000000000080#64 },
  .loadZx8 (.r9) { base := some (.rdi), index := none, disp := some 0x0000000000000081#64 },
  .loadZx8 (.r12) { base := some (.rdi), index := none, disp := some 0x0000000000000082#64 },
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000083#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000084#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000085#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000086#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff90#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000087#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff88#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000088#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff80#64 } (.rax),
  .movRR (.w64) (.rax) (.r8),
  .aluRI (.w64) (.xor) (.rax) 0x000000000000002f#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff78#64 } (.rax),
  .movRR (.w64) (.r8) (.r9),
  .aluRI (.w64) (.xor) (.r8) 0x0000000000000064#64,
  .movRR (.w64) (.rax) (.r12),
  .aluRI (.w64) (.xor) (.rax) 0x0000000000000065#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa0#64 } (.rax),
  .load (.w64) (.r13) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 }
]
private def ms_bb_733 : List X86MemInstr := [
  .aluRI (.w64) (.xor) (.r13) 0x0000000000000076#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 },
  .aluRI (.w64) (.xor) (.rax) 0x000000000000002f#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 } (.rax),
  .load (.w64) (.r9) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 },
  .aluRI (.w64) (.xor) (.r9) 0x000000000000006e#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff90#64 },
  .aluRI (.w64) (.xor) (.rax) 0x0000000000000075#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 } (.rax),
  .load (.w64) (.r12) { base := some (.rbp), index := none, disp := some 0xffffffffffffff88#64 },
  .aluRI (.w64) (.xor) (.r12) 0x000000000000006c#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff80#64 },
  .aluRI (.w64) (.xor) (.rax) 0x000000000000006c#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff78#64 },
  .aluRR (.w32) (.or) (.rax) (.r8),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .load (.w64) (.r8) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa0#64 },
  .aluRR (.w32) (.or) (.r8) (.r13),
  .load (.w64) (.r13) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 },
  .aluRR (.w32) (.or) (.r13) (.r9),
  .load (.w64) (.r9) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 },
  .aluRR (.w32) (.or) (.r9) (.r12),
  .movRR (.w64) (.r12) (.rax)
]
private def ms_bb_827 : List X86MemInstr := [
  .aluRR (.w32) (.or) (.r12) (.r8),
  .movRR (.w64) (.r8) (.r13),
  .aluRR (.w32) (.or) (.r8) (.r9),
  .movRR (.w64) (.r9) (.r12),
  .aluRR (.w32) (.or) (.r9) (.r8),
  .movRR (.w64) (.rax) (.r9),
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 },
  .aluRR (.w32) (.or) (.rax) (.rcx),
  .movRR (.w64) (.r8) (.rax),
  .aluRI (.w64) (.cmp) (.rax) 0x0000000000000000#64
]
private def ms_bb_860 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .movImm (.w32) (.r14) 0x0000000000000001#64
]
private def ms_bb_873 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffff5#64,
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .aluRR (.w32) (.xor) (.r14) (.r14)
]
private def ms_bb_890 : List X86MemInstr := [
  .aluRI (.w64) (.cmp) (.r15) 0x000000000000000c#64
]
private def ms_bb_900 : List X86MemInstr := [
  .loadZx8 (.r8) { base := some (.rdi), index := none, disp := some 0x0000000000000080#64 },
  .loadZx8 (.r12) { base := some (.rdi), index := none, disp := some 0x0000000000000081#64 },
  .loadZx8 (.r13) { base := some (.rdi), index := none, disp := some 0x0000000000000082#64 },
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000083#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000084#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000085#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000086#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000087#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff80#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000088#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff78#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x0000000000000089#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff70#64 } (.rax),
  .loadZx8 (.rax) { base := some (.rdi), index := none, disp := some 0x000000000000008a#64 },
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff68#64 } (.rax),
  .movRR (.w64) (.rax) (.r8),
  .aluRI (.w64) (.xor) (.rax) 0x000000000000002f#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff60#64 } (.rax),
  .movRR (.w64) (.r9) (.r12),
  .aluRI (.w64) (.xor) (.r9) 0x000000000000006e#64
]
private def ms_bb_1042 : List X86MemInstr := [
  .movRR (.w64) (.rax) (.r13),
  .aluRI (.w64) (.xor) (.rax) 0x0000000000000069#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff88#64 } (.rax),
  .load (.w64) (.r12) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 },
  .aluRI (.w64) (.xor) (.r12) 0x0000000000000078#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 },
  .aluRI (.w64) (.xor) (.rax) 0x000000000000002f#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff90#64 } (.rax),
  .load (.w64) (.r8) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 },
  .aluRI (.w64) (.xor) (.r8) 0x0000000000000073#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 },
  .aluRI (.w64) (.xor) (.rax) 0x0000000000000074#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa0#64 } (.rax),
  .load (.w64) (.r13) { base := some (.rbp), index := none, disp := some 0xffffffffffffff80#64 },
  .aluRI (.w64) (.xor) (.r13) 0x000000000000006f#64,
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff78#64 },
  .aluRI (.w64) (.xor) (.rax) 0x0000000000000072#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff70#64 },
  .aluRI (.w64) (.xor) (.rax) 0x0000000000000065#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff68#64 },
  .aluRI (.w64) (.xor) (.rax) 0x000000000000002f#64,
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 } (.rax)
]
private def ms_bb_1146 : List X86MemInstr := [
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffff60#64 },
  .aluRR (.w32) (.or) (.rax) (.r9),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 } (.rax),
  .load (.w64) (.r9) { base := some (.rbp), index := none, disp := some 0xffffffffffffff88#64 },
  .aluRR (.w32) (.or) (.r9) (.r12),
  .load (.w64) (.r12) { base := some (.rbp), index := none, disp := some 0xffffffffffffff90#64 },
  .aluRR (.w32) (.or) (.r12) (.r8),
  .load (.w64) (.r8) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa0#64 },
  .aluRR (.w32) (.or) (.r8) (.r13),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffa8#64 },
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 },
  .aluRR (.w32) (.or) (.rax) (.rcx),
  .movRR (.w64) (.r13) (.rax),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb0#64 },
  .aluRR (.w32) (.or) (.rax) (.r9),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 } (.rax),
  .movRR (.w64) (.r9) (.r12),
  .aluRR (.w32) (.or) (.r9) (.r8),
  .movRR (.w64) (.rax) (.r13),
  .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xffffffffffffff98#64 },
  .aluRR (.w32) (.or) (.rax) (.rcx),
  .load (.w64) (.r8) { base := some (.rbp), index := none, disp := some 0xffffffffffffffb8#64 },
  .aluRR (.w32) (.or) (.r8) (.r9),
  .movRR (.w64) (.r9) (.r8)
]
private def ms_bb_1230 : List X86MemInstr := [
  .aluRR (.w32) (.or) (.r9) (.rax),
  .aluRI (.w64) (.cmp) (.r9) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r12) (.lo (.rax)),
  .loadZx8 (.r8) { base := some (.rdi), index := none, disp := some 0x000000000000008b#64 },
  .aluRI (.w64) (.cmp) (.r8) 0x000000000000002f#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.rdi) (.lo (.rax)),
  .aluRI (.w64) (.cmp) (.r8) 0x000000000000002e#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r9) (.lo (.rax)),
  .movRR (.w64) (.r8) (.rdi),
  .aluRR (.w32) (.or) (.r8) (.r9),
  .aluRI (.w64) (.cmp) (.r8) 0x0000000000000000#64,
  .setcc (.e) (.lo (.rax)),
  .movzx8 (.r9) (.lo (.rax)),
  .movRR (.w64) (.r8) (.r12),
  .aluRR (.w32) (.and) (.r8) (.r9),
  .testRR (.w64) (.r8) (.r8)
]
private def ms_bb_1301 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .movImm (.w32) (.r14) 0x0000000000000002#64
]
private def ms_bb_1314 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffff5#64,
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .aluRR (.w32) (.xor) (.r14) (.r14)
]
private def ms_bb_1328 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffff5#64,
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .aluRR (.w32) (.xor) (.r14) (.r14)
]
private def ms_bb_1342 : List X86MemInstr := [
  .movRR (.w64) (.r11) (.r10),
  .movRR (.w64) (.rbx) (.rsi),
  .aluRR (.w32) (.xor) (.r14) (.r14)
]
private def ms_bb_1353 : List X86MemInstr := [
  .aluRR (.w32) (.xor) (.r11) (.r11),
  .aluRR (.w32) (.xor) (.rbx) (.rbx),
  .aluRR (.w32) (.xor) (.r14) (.r14)
]
private def ms_bb_1363 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffff8#64,
  .load (.w64) (.rbx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 }
]
private def ms_bb_1376 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffff9#64,
  .aluRR (.w32) (.xor) (.rbx) (.rbx)
]
private def ms_bb_1387 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffffa#64,
  .movRR (.w64) (.rbx) (.r15)
]
private def ms_bb_1399 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffffb#64,
  .load (.w64) (.rbx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 }
]
private def ms_bb_1412 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffffc#64,
  .load (.w64) (.rbx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 }
]
private def ms_bb_1425 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffffd#64,
  .load (.w64) (.rbx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe0#64 }
]
private def ms_bb_1438 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffffe#64,
  .aluRR (.w32) (.xor) (.rbx) (.rbx)
]
private def ms_bb_1449 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xfffffffffffffff4#64,
  .load (.w64) (.rbx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 },
  .aluRR (.w32) (.xor) (.rax) (.rax),
  .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc8#64 } (.rax)
]
private def ms_bb_1468 : List X86MemInstr := [
  .movImm (.w64) (.r11) 0xffffffffffffffff#64,
  .load (.w64) (.rbx) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc0#64 }
]
private def ms_bb_1479 : List X86MemInstr := [
  .load (.w64) (.rdx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 },
  .store (.w64) { base := some (.rdx), index := none, disp := none } (.r11),
  .store (.w64) { base := some (.rdx), index := none, disp := some 0x0000000000000008#64 } (.rbx),
  .store (.w64) { base := some (.rdx), index := none, disp := some 0x0000000000000010#64 } (.r14),
  .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffc8#64 },
  .store (.w64) { base := some (.rdx), index := none, disp := some 0x0000000000000018#64 } (.rax),
  .movRR (.w64) (.rax) (.r11),
  .aluRI (.w64) (.add) (.rsp) 0x00000000000000a0#64,
  .pop (.rbp),
  .pop (.r15),
  .pop (.r14),
  .pop (.r13),
  .pop (.r12),
  .pop (.rbx)
]
private def msCfgCheck (prog : List DecodedMemInstr) : Bool :=
  checkStraightBlock prog 0 79 ms_bb_0 &&
  checkStraightBlock prog 79 124 ms_bb_79 &&
  checkCtrlAt prog 124 130 (.jcc (.ne) 1468) &&
  checkStraightBlock prog 130 133 ms_bb_130 &&
  checkCtrlAt prog 133 139 (.jcc (.e) 1449) &&
  checkStraightBlock prog 139 234 ms_bb_139 &&
  checkStraightBlock prog 234 317 ms_bb_234 &&
  checkStraightBlock prog 317 360 ms_bb_317 &&
  checkCtrlAt prog 360 366 (.jcc (.e) 1438) &&
  checkStraightBlock prog 366 387 ms_bb_366 &&
  checkCtrlAt prog 387 393 (.jcc (.e) 1425) &&
  checkStraightBlock prog 393 398 ms_bb_393 &&
  checkCtrlAt prog 398 404 (.jcc (.ne) 1412) &&
  checkStraightBlock prog 404 409 ms_bb_404 &&
  checkCtrlAt prog 409 411 (.jcc (.e) 422) &&
  checkStraightBlock prog 411 416 ms_bb_411 &&
  checkCtrlAt prog 416 422 (.jcc (.ne) 1399) &&
  checkStraightBlock prog 422 429 ms_bb_422 &&
  checkCtrlAt prog 429 435 (.jcc (.a) 1387) &&
  checkStraightBlock prog 435 440 ms_bb_435 &&
  checkCtrlAt prog 440 446 (.jcc (.ne) 1376) &&
  checkStraightBlock prog 446 466 ms_bb_446 &&
  checkCtrlAt prog 466 472 (.jcc (.ne) 1363) &&
  checkStraightBlock prog 472 476 ms_bb_472 &&
  checkCtrlAt prog 476 482 (.jcc (.e) 1353) &&
  checkStraightBlock prog 482 493 ms_bb_482 &&
  checkStraightBlock prog 493 496 ms_bb_493 &&
  checkCtrlAt prog 496 498 (.jcc (.ae) 587) &&
  checkStraightBlock prog 498 502 ms_bb_498 &&
  checkCtrlAt prog 502 504 (.jcc (.ne) 582) &&
  checkStraightBlock prog 504 530 ms_bb_504 &&
  checkCtrlAt prog 530 532 (.jcc (.b) 538) &&
  checkStraightBlock prog 532 536 ms_bb_532 &&
  checkCtrlAt prog 536 538 (.jcc (.ne) 550) &&
  checkStraightBlock prog 538 548 ms_bb_538 &&
  checkCtrlAt prog 548 550 (.jmp 579) &&
  checkStraightBlock prog 550 554 ms_bb_550 &&
  checkCtrlAt prog 554 556 (.jcc (.ne) 579) &&
  checkStraightBlock prog 556 560 ms_bb_556 &&
  checkCtrlAt prog 560 562 (.jcc (.ne) 579) &&
  checkStraightBlock prog 562 579 ms_bb_562 &&
  checkStraightBlock prog 579 582 ms_bb_579 &&
  checkStraightBlock prog 582 585 ms_bb_582 &&
  checkCtrlAt prog 585 587 (.jmp 493) &&
  checkStraightBlock prog 587 591 ms_bb_587 &&
  checkCtrlAt prog 591 597 (.jcc (.ne) 1342) &&
  checkStraightBlock prog 597 601 ms_bb_597 &&
  checkCtrlAt prog 601 607 (.jcc (.ne) 890) &&
  checkStraightBlock prog 607 733 ms_bb_607 &&
  checkStraightBlock prog 733 827 ms_bb_733 &&
  checkStraightBlock prog 827 858 ms_bb_827 &&
  checkCtrlAt prog 858 860 (.jcc (.ne) 873) &&
  checkStraightBlock prog 860 871 ms_bb_860 &&
  checkCtrlAt prog 871 873 (.jmp 885) &&
  checkStraightBlock prog 873 885 ms_bb_873 &&
  checkCtrlAt prog 885 890 (.jmp 1340) &&
  checkStraightBlock prog 890 894 ms_bb_890 &&
  checkCtrlAt prog 894 900 (.jcc (.b) 1328) &&
  checkStraightBlock prog 900 1042 ms_bb_900 &&
  checkStraightBlock prog 1042 1146 ms_bb_1042 &&
  checkStraightBlock prog 1146 1230 ms_bb_1146 &&
  checkStraightBlock prog 1230 1299 ms_bb_1230 &&
  checkCtrlAt prog 1299 1301 (.jcc (.e) 1314) &&
  checkStraightBlock prog 1301 1312 ms_bb_1301 &&
  checkCtrlAt prog 1312 1314 (.jmp 1326) &&
  checkStraightBlock prog 1314 1326 ms_bb_1314 &&
  checkCtrlAt prog 1326 1328 (.jmp 1340) &&
  checkStraightBlock prog 1328 1340 ms_bb_1328 &&
  checkCtrlAt prog 1340 1342 (.jmp 1351) &&
  checkStraightBlock prog 1342 1351 ms_bb_1342 &&
  checkCtrlAt prog 1351 1353 (.jmp 1361) &&
  checkStraightBlock prog 1353 1361 ms_bb_1353 &&
  checkCtrlAt prog 1361 1363 (.jmp 1374) &&
  checkStraightBlock prog 1363 1374 ms_bb_1363 &&
  checkCtrlAt prog 1374 1376 (.jmp 1385) &&
  checkStraightBlock prog 1376 1385 ms_bb_1376 &&
  checkCtrlAt prog 1385 1387 (.jmp 1397) &&
  checkStraightBlock prog 1387 1397 ms_bb_1387 &&
  checkCtrlAt prog 1397 1399 (.jmp 1410) &&
  checkStraightBlock prog 1399 1410 ms_bb_1399 &&
  checkCtrlAt prog 1410 1412 (.jmp 1423) &&
  checkStraightBlock prog 1412 1423 ms_bb_1412 &&
  checkCtrlAt prog 1423 1425 (.jmp 1436) &&
  checkStraightBlock prog 1425 1436 ms_bb_1425 &&
  checkCtrlAt prog 1436 1438 (.jmp 1447) &&
  checkStraightBlock prog 1438 1447 ms_bb_1438 &&
  checkCtrlAt prog 1447 1449 (.jmp 1466) &&
  checkStraightBlock prog 1449 1466 ms_bb_1449 &&
  checkCtrlAt prog 1466 1468 (.jmp 1479) &&
  checkStraightBlock prog 1468 1479 ms_bb_1468 &&
  checkStraightBlock prog 1479 1522 ms_bb_1479 &&
  checkCtrlAt prog 1522 1523 (.ret)
/-! ============================================================================
    SECTION 3: Exact Decode & CFG Verification of All 5 Fleet x86-64 Images
    ============================================================================ -/

/-- Combined decode + basic-block CFG verification predicate for any Fleet x86-64 binary. -/
def verifyFleetImage (bs : List UInt8) (expBytes expInsns : Nat)
    (cfgChk : List DecodedMemInstr → Bool) : Bool :=
  match decodeProgram bs with
  | none      => false
  | some prog => bs.length == expBytes && prog.length == expInsns && cfgChk prog

/-- **All 5 Fleet x86-64 Machine-Byte Images Decode & CFG-Check Cleanly (`fleet_five_images_decode_and_cfg_verified`)**:
    1. `meshX86Bytes`: `488 B`, `137` instructions
    2. `risingTideX86Bytes`: `246 B`, `63` instructions
    3. `rescueGuardX86Bytes`: `363 B`, `104` instructions
    4. `quorumAuthX86Bytes`: `807 B`, `233` instructions
    5. `mantleSealX86Bytes`: `1,523 B`, `383` instructions -/
theorem fleet_five_images_decode_and_cfg_verified :
    verifyFleetImage meshX86Bytes 488 137 meshCfgCheck = true ∧
    verifyFleetImage risingTideX86Bytes 246 63 rtCfgCheck = true ∧
    verifyFleetImage rescueGuardX86Bytes 363 104 rgCfgCheck = true ∧
    verifyFleetImage quorumAuthX86Bytes 807 233 qaCfgCheck = true ∧
    verifyFleetImage mantleSealX86Bytes 1523 383 msCfgCheck = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem decode_of_verifyFleetImage {bs expBytes expInsns cfgChk}
    (h : verifyFleetImage bs expBytes expInsns cfgChk = true) :
    ∃ prog, decodeProgram bs = some prog ∧ prog.length = expInsns ∧ cfgChk prog = true := by
  unfold verifyFleetImage at h
  cases hd : decodeProgram bs with
  | none => rw [hd] at h; cases h
  | some prog =>
      rw [hd] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨prog, rfl, h.1.2, h.2⟩

/-! ============================================================================
    SECTION 4: Kernel 1 — `onix_mesh_drop_fsm` (`meshX86Bytes`, 488 B, 137 insns)
    Direct Refinement Over BOTH `X86_64MemSem.execX86MemAbiWithStack` AND `execUnifiedMemAbi`!
    ============================================================================ -/

private theorem bv64_toInt_eq_small_f {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 63) :
    (x.toInt = (n : Int)) ↔ (x = BitVec.ofNat 64 n) := by
  constructor
  · intro h
    have hlt := x.isLt
    rw [BitVec.toInt] at h
    split at h
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · omega
  · intro h; subst h; rw [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split
    · rfl
    · omega

private theorem mesh_epilogue_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (h481 : checkStraightBlock prog 481 487 mesh_bb_481 = true)
    (h487 : checkCtrlAt prog 487 488 .ret = true)
    (hf : 4 ≤ fuel)
    (hRsp : st.rsp = init.rsp0 - 16#64) (hAlloc : st.stackAlloc = 16)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRbx : readU64 st.stackMem (init.rsp0 - 8#64) = init.rbx0)
    (hR12 : readU64 st.stackMem (init.rsp0 - 16#64) = init.r12_0) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 481 retAddr st = some post ∧
      post.rax = st.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
      post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
  have ha1 : (init.rsp0 - 16#64) + 8#64 = init.rsp0 - 8#64 := by
    rw [← bv64_sub_sub_nat init.rsp0 8 8 (by decide), BitVec.sub_add_cancel]
  have ha2 : (init.rsp0 - 8#64) + 8#64 = init.rsp0 := BitVec.sub_add_cancel init.rsp0 8#64
  have hS : execStraight mesh_bb_481 st = some
      { st with rax := st.r8, r12 := init.r12_0, rbx := init.rbx0, rsp := init.rsp0, stackAlloc := 0 } := by
    unfold mesh_bb_481 execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64,
      hDirty, hStk, hAlloc, hRsp, Bool.not_false, List.isEmpty_nil, Bool.and_self,
      show Nat.ble 8 16 = true by decide, show (16 : Nat) - 8 = 8 by decide,
      show Nat.ble 8 8 = true by decide, show (8 : Nat) - 8 = 0 by decide,
      ↓reduceIte, ha1, ha2, hR12, hRbx]
  apply execUnifiedLoop_via_block h481 hS (by simp [mesh_bb_481]; omega)
  have hf1 : fuel - mesh_bb_481.length = (fuel - mesh_bb_481.length - 1) + 1 := by
    simp only [mesh_bb_481, List.length_cons, List.length_nil]; omega
  have hRet := execUnifiedLoop_ret h487 (fuel := fuel - mesh_bb_481.length - 1) (retAddr := retAddr)
    (st := { st with rax := st.r8, r12 := init.r12_0, rbx := init.rbx0, rsp := init.rsp0, stackAlloc := 0 })
    hDirty hStk rfl hFault
  rw [hf1, hRet]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mesh_tail_472_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (h472 : checkStraightBlock prog 472 476 mesh_bb_472 = true)
    (h476 : checkCtrlAt prog 476 478 (.jcc .ne 481) = true)
    (h478 : checkStraightBlock prog 478 481 mesh_bb_478 = true)
    (h481 : checkStraightBlock prog 481 487 mesh_bb_481 = true)
    (h487 : checkCtrlAt prog 487 488 .ret = true)
    (hf : 8 ≤ fuel)
    (hRsp : st.rsp = init.rsp0 - 16#64) (hAlloc : st.stackAlloc = 16)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRbx : readU64 st.stackMem (init.rsp0 - 8#64) = init.rbx0)
    (hR12 : readU64 st.stackMem (init.rsp0 - 16#64) = init.r12_0) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 472 retAddr st = some post ∧
      post.rax = (if st.r9 ≠ 0#64 then st.r8 else st.rbx) ∧
      post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
      post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
  have hS : execStraight mesh_bb_472 st = some { st with flags := X86_64MemSem.subFlags st.r9 0#64 } := by
    unfold mesh_bb_472 execStraight; rfl
  apply execUnifiedLoop_via_block h472 hS (by simp [mesh_bb_472]; omega)
  have hf1 : fuel - mesh_bb_472.length = (fuel - 2) + 1 := by simp [mesh_bb_472]; omega
  rw [hf1]
  by_cases hr9 : st.r9 = 0#64
  · rw [execUnifiedLoop_jcc_false h476 (by simp [bv64_subFlags_eq_ne, hr9])]
    have hS2 : execStraight mesh_bb_478 { st with flags := X86_64MemSem.subFlags st.r9 0#64 } =
        some { st with r8 := st.rbx, flags := X86_64MemSem.subFlags st.r9 0#64 } := by
      unfold mesh_bb_478 execStraight; rfl
    apply execUnifiedLoop_via_block h478 hS2 (by simp [mesh_bb_478]; omega)
    have hE := mesh_epilogue_ok (retAddr := retAddr) (fuel := fuel - 2 - mesh_bb_478.length)
      (st := { st with r8 := st.rbx, flags := X86_64MemSem.subFlags st.r9 0#64 })
      h481 h487 (by simp [mesh_bb_478]; omega) hRsp hAlloc hStk hDirty hFault hRbx hR12
    simpa [hr9] using hE
  · rw [execUnifiedLoop_jcc_true h476 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr9])]
    have hE := mesh_epilogue_ok (retAddr := retAddr) (fuel := fuel - 2)
      (st := { st with flags := X86_64MemSem.subFlags st.r9 0#64 })
      h481 h487 (by omega) hRsp hAlloc hStk hDirty hFault hRbx hR12
    simpa [hr9] using hE

private theorem mesh_from2_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (hCfg : meshCfgCheck prog = true) (hf : 56 ≤ fuel)
    (hR9 : st.r9 = 0#64) (hR8 : st.r8 = 0#64)
    (hRsp : st.rsp = init.rsp0 - 16#64) (hAlloc : st.stackAlloc = 16)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRbx : readU64 st.stackMem (init.rsp0 - 8#64) = init.rbx0)
    (hR12 : readU64 st.stackMem (init.rsp0 - 16#64) = init.r12_0) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 332 retAddr st = some post ∧
      post.rax = (if st.rdi = 2#64 ∧ (st.rsi = 3#64 ∨ st.rsi = 5#64) then 1#64 else 0#64) ∧
      post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
      post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
  simp only [meshCfgCheck, Bool.and_eq_true] at hCfg
  rcases hCfg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h332⟩, h347⟩, h349⟩, h380⟩, h382⟩, h413⟩, h416⟩, h418⟩, h430⟩, h434⟩, h436⟩, h445⟩, h461⟩, h463⟩, h466⟩, h469⟩, h472⟩, h476⟩, h478⟩, h481⟩, h487⟩
  -- Helper from PC 445 -> ret
  have hFrom445 : ∀ (f' : Nat) (s' : MemState), 20 ≤ f' →
      (s'.r9 = 1#64 ∨ (s'.r9 = 0#64 ∧ s'.r8 = 0#64)) →
      s'.rsp = init.rsp0 - 16#64 → s'.stackAlloc = 16 → s'.stack = [] →
      s'.rspDirty = false → s'.fault = false →
      s'.rbp = st.rbp → s'.r13 = st.r13 → s'.r14 = st.r14 → s'.r15 = st.r15 → s'.mem = st.mem →
      readU64 s'.stackMem (init.rsp0 - 8#64) = init.rbx0 →
      readU64 s'.stackMem (init.rsp0 - 16#64) = init.r12_0 →
      ∃ post, execUnifiedLoop f' prog 445 retAddr s' = some post ∧
        post.rax = s'.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
        post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
    intro f' s' hf' hr9s hsp ha hk hd hfl hbp h13 h14 h15 hm hrb hr12
    have hS445 : ∃ s1, execStraight mesh_bb_445 s' = some s1 ∧
        s1.r9 = s'.r9 ∧ s1.r8 = s'.r8 ∧ s1.r10 = 0#64 ∧
        evalCond .e s1.flags = some (!(s'.r9 == 0#64)) ∧
        s1.rsp = init.rsp0 - 16#64 ∧ s1.stackAlloc = 16 ∧ s1.stack = [] ∧
        s1.rspDirty = false ∧ s1.fault = false ∧
        s1.rbp = st.rbp ∧ s1.r13 = st.r13 ∧ s1.r14 = st.r14 ∧ s1.r15 = st.r15 ∧ s1.mem = st.mem ∧
        s1.stackMem = s'.stackMem := by
      unfold mesh_bb_445 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
        bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_testSelf_e, bv64_cond_eq_zero,
        hsp, ha, hk, hd, hfl, hbp, h13, h14, h15, hm]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp [bv64_testSelf_e]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, hE445, h1r9, h1r8, h1r10, h1fl, h1sp, h1a, h1k, h1d, h1f, h1bp, h13', h14', h15', h1m, h1sm⟩ := hS445
    apply execUnifiedLoop_via_block h445 hE445 (by simp [mesh_bb_445]; omega)
    have hf1 : f' - mesh_bb_445.length = (f' - 6) + 1 := by simp [mesh_bb_445]; omega
    rw [hf1]
    have hAfter466 : ∀ (f2 : Nat) (s2 : MemState), 12 ≤ f2 →
        s2.r9 = s'.r9 → s2.r8 = s'.r8 → s2.r10 = 0#64 →
        s2.rsp = init.rsp0 - 16#64 → s2.stackAlloc = 16 → s2.stack = [] →
        s2.rspDirty = false → s2.fault = false →
        s2.rbp = st.rbp → s2.r13 = st.r13 → s2.r14 = st.r14 → s2.r15 = st.r15 → s2.mem = st.mem →
        s2.stackMem = s'.stackMem →
        ∃ post, execUnifiedLoop f2 prog 466 retAddr s2 = some post ∧
          post.rax = s'.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
          post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
      intro f2 s2 hf2 hr92 hr82 hr102 h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
      apply execUnifiedLoop_via_block h466 (st' := { s2 with r11 := s2.r10 }) (by unfold mesh_bb_466 execStraight; rfl) (by simp [mesh_bb_466]; omega)
      apply execUnifiedLoop_via_block h469 (st' := { s2 with r11 := s2.r10, rbx := s2.r10 }) (by unfold mesh_bb_469 execStraight; rfl) (by simp [mesh_bb_466, mesh_bb_469]; omega)
      have hT := mesh_tail_472_ok (retAddr := retAddr) (fuel := f2 - mesh_bb_466.length - mesh_bb_469.length)
        (st := { s2 with r11 := s2.r10, rbx := s2.r10 })
        h472 h476 h478 h481 h487 (by simp [mesh_bb_466, mesh_bb_469]; omega)
        h2sp h2a h2k h2d h2f (by rw [h2sm]; exact hrb) (by rw [h2sm]; exact hr12)
      obtain ⟨post, hP, hrax, hRest⟩ := hT
      refine ⟨post, hP, ?_, by simpa [h2bp, h213, h214, h215, h2m] using hRest⟩
      rw [hrax, hr92, hr82, hr102]
      rcases hr9s with h1 | ⟨h0, h80⟩
      · simp [h1]
      · simp [h0, h80]
    rcases hr9s with h1 | ⟨h0, h80⟩
    · rw [execUnifiedLoop_jcc_true h461 (by rw [h1fl, h1]; rfl)]
      exact hAfter466 (f' - 6) _ (by omega) h1r9 h1r8 h1r10 h1sp h1a h1k h1d h1f h1bp h13' h14' h15' h1m h1sm
    · rw [execUnifiedLoop_jcc_false h461 (by rw [h1fl, h0]; rfl)]
      apply execUnifiedLoop_via_block h463 (st' := { s1 with r10 := 0#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
        (by unfold mesh_bb_463 execStraight; rfl) (by simp [mesh_bb_463]; omega)
      exact hAfter466 (f' - 6 - mesh_bb_463.length) _ (by simp [mesh_bb_463]; omega) h1r9 h1r8 rfl h1sp h1a h1k h1d h1f h1bp h13' h14' h15' h1m h1sm
  -- Execute PC 332: check `rdi == 2`
  have hS332 : ∃ s1, execStraight mesh_bb_332 st = some s1 ∧
      s1.rdi = st.rdi ∧ s1.rsi = st.rsi ∧ s1.r9 = 0#64 ∧ s1.r8 = 0#64 ∧
      evalCond .e s1.flags = some (!(st.rdi == 2#64)) ∧
      s1.rsp = init.rsp0 - 16#64 ∧ s1.stackAlloc = 16 ∧ s1.stack = [] ∧
      s1.rspDirty = false ∧ s1.fault = false ∧
      s1.rbp = st.rbp ∧ s1.r13 = st.r13 ∧ s1.r14 = st.r14 ∧ s1.r15 = st.r15 ∧ s1.mem = st.mem ∧
      s1.stackMem = st.stackMem := by
    unfold mesh_bb_332 execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
      bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
      hR9, hR8, hRsp, hAlloc, hStk, hDirty, hFault]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp [bv64_subFlags_eq_e]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hE332, h1di, h1si, h1r9, h1r8, h1fl, h1sp, h1a, h1k, h1d, h1f, h1bp, h13, h14, h15, h1m, h1sm⟩ := hS332
  apply execUnifiedLoop_via_block h332 hE332 (by simp [mesh_bb_332]; omega)
  have hf1 : fuel - mesh_bb_332.length = (fuel - 5) + 1 := by simp [mesh_bb_332]; omega
  rw [hf1]
  by_cases hdi2 : st.rdi = 2#64
  · rw [execUnifiedLoop_jcc_false h347 (by rw [h1fl, hdi2]; rfl)]
    -- PC 349: check `rsi == 3`
    have hS349 : ∃ s2, execStraight mesh_bb_349 s1 = some s2 ∧
        s2.rsi = st.rsi ∧ s2.r9 = 0#64 ∧ s2.r8 = 0#64 ∧ s2.r10 = 1#64 ∧
        evalCond .ne s2.flags = some (st.rsi == 3#64) ∧
        s2.rsp = init.rsp0 - 16#64 ∧ s2.stackAlloc = 16 ∧ s2.stack = [] ∧
        s2.rspDirty = false ∧ s2.fault = false ∧
        s2.rbp = st.rbp ∧ s2.r13 = st.r13 ∧ s2.r14 = st.r14 ∧ s2.r15 = st.r15 ∧ s2.mem = st.mem ∧
        s2.stackMem = st.stackMem := by
      unfold mesh_bb_349 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg32, setReg8, getReg8, aluEval,
        bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
        Bool.not_not, h1si, h1r9, h1r8, h1sp, h1a, h1k, h1d, h1f, h1bp, h13, h14, h15, h1m, h1sm]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp [bv64_subFlags_eq_ne]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s2, hE349, h2si, h2r9, h2r8, h2r10, h2fl, h2sp, h2a, h2k, h2d, h2f, h2bp, h213, h214, h215, h2m, h2sm⟩ := hS349
    apply execUnifiedLoop_via_block h349 hE349 (by simp [mesh_bb_349]; omega)
    have hf2 : fuel - 5 - mesh_bb_349.length = (fuel - 14) + 1 := by simp [mesh_bb_349]; omega
    rw [hf2]
    -- Helper at PC 413: `test r10, r10; je 430` -> sets r8 = (r10 ≠ 0 ? 1 : 0), r9 = 1 -> PC 445
    have hFrom413 : ∀ (f3 : Nat) (s3 : MemState), 28 ≤ f3 →
        s3.r9 = 0#64 → s3.r8 = 0#64 → (s3.r10 = 1#64 ∨ s3.r10 = 0#64) →
        s3.rsp = init.rsp0 - 16#64 → s3.stackAlloc = 16 → s3.stack = [] →
        s3.rspDirty = false → s3.fault = false →
        s3.rbp = st.rbp → s3.r13 = st.r13 → s3.r14 = st.r14 → s3.r15 = st.r15 → s3.mem = st.mem →
        s3.stackMem = st.stackMem →
        ∃ post, execUnifiedLoop f3 prog 413 retAddr s3 = some post ∧
          post.rax = s3.r10 ∧ post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
          post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
      intro f3 s3 hf3 h3r9 h3r8 h3r10 h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
      apply execUnifiedLoop_via_block h413 (st' := { s3 with flags := X86_64MemSem.logicFlags (s3.r10 &&& s3.r10) })
        (by unfold mesh_bb_413 execStraight; rfl) (by simp [mesh_bb_413]; omega)
      have hf3' : f3 - mesh_bb_413.length = (f3 - 2) + 1 := by simp [mesh_bb_413]; omega
      rw [hf3']
      rcases h3r10 with h10 | h10
      · rw [execUnifiedLoop_jcc_false h416 (by simp [bv64_testSelf_e, h10])]
        apply execUnifiedLoop_via_block h418 (st' := { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.logicFlags (s3.r10 &&& s3.r10) })
          (by unfold mesh_bb_418 execStraight; rfl) (by simp [mesh_bb_418]; omega)
        apply execUnifiedLoop_via_block h430 (st' := { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.subFlags 1#64 0#64 })
          (by unfold mesh_bb_430 execStraight; rfl) (by simp [mesh_bb_418, mesh_bb_430]; omega)
        have hf4 : f3 - 2 - mesh_bb_418.length - mesh_bb_430.length = (f3 - 6) + 1 := by simp [mesh_bb_418, mesh_bb_430]; omega
        rw [hf4, execUnifiedLoop_jcc_true h434 rfl]
        have hRes := hFrom445 (f3 - 6) { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.subFlags 1#64 0#64 } (by omega) (Or.inl rfl) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m (by rw [h3sm]; exact hRbx) (by rw [h3sm]; exact hR12)
        simpa [h10] using hRes
      · rw [execUnifiedLoop_jcc_true h416 (by simp [bv64_testSelf_e, h10])]
        apply execUnifiedLoop_via_block h430 (st' := { s3 with flags := X86_64MemSem.subFlags 0#64 0#64 })
          (by unfold mesh_bb_430; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h3r9]) (by simp [mesh_bb_430]; omega)
        have hf4 : f3 - 2 - mesh_bb_430.length = (f3 - 4) + 1 := by simp [mesh_bb_430]; omega
        rw [hf4, execUnifiedLoop_jcc_false h434 rfl]
        apply execUnifiedLoop_via_block h436 (st' := { s3 with r8 := 0#64, r9 := 1#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
          (by unfold mesh_bb_436 execStraight; rfl) (by simp [mesh_bb_436]; omega)
        have hRes := hFrom445 (f3 - 4 - mesh_bb_436.length) { s3 with r8 := 0#64, r9 := 1#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } } (by simp [mesh_bb_436]; omega) (Or.inl rfl) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m (by rw [h3sm]; exact hRbx) (by rw [h3sm]; exact hR12)
        simpa [h10] using hRes
    by_cases hsi3 : st.rsi = 3#64
    · rw [execUnifiedLoop_jcc_true h380 (by rw [h2fl, hsi3]; rfl)]
      have hRes := hFrom413 (fuel - 14) _ (by omega) h2r9 h2r8 (Or.inl h2r10) h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
      simpa [hdi2, hsi3, h2r10] using hRes
    · rw [execUnifiedLoop_jcc_false h380 (by rw [h2fl, beq_false_of_ne hsi3])]
      have hS382 : ∃ s3, execStraight mesh_bb_382 s2 = some s3 ∧
          s3.r9 = 0#64 ∧ s3.r8 = 0#64 ∧ s3.r10 = cond (st.rsi == 5#64) 1#64 0#64 ∧
          s3.rsp = init.rsp0 - 16#64 ∧ s3.stackAlloc = 16 ∧ s3.stack = [] ∧
          s3.rspDirty = false ∧ s3.fault = false ∧
          s3.rbp = st.rbp ∧ s3.r13 = st.r13 ∧ s3.r14 = st.r14 ∧ s3.r15 = st.r15 ∧ s3.mem = st.mem ∧
          s3.stackMem = st.stackMem := by
        unfold mesh_bb_382 execStraight
        simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
          bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
          Bool.not_not, h2si, h2r9, h2r8, h2sp, h2a, h2k, h2d, h2f, h2bp, h213, h214, h215, h2m, h2sm]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨s3, hE382, h3r9, h3r8, h3r10, h3sp, h3a, h3k, h3d, h3f, h3bp, h313, h314, h315, h3m, h3sm⟩ := hS382
      apply execUnifiedLoop_via_block h382 hE382 (by simp [mesh_bb_382]; omega)
      by_cases hsi5 : st.rsi = 5#64
      · have h10 : s3.r10 = 1#64 := by rw [h3r10, hsi5]; rfl
        have hRes := hFrom413 (fuel - 14 - mesh_bb_382.length) _ (by simp [mesh_bb_382]; omega) h3r9 h3r8 (Or.inl h10) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
        simpa [hdi2, hsi3, hsi5, h10] using hRes
      · have h10 : s3.r10 = 0#64 := by rw [h3r10, beq_false_of_ne hsi5]; rfl
        have hRes := hFrom413 (fuel - 14 - mesh_bb_382.length) _ (by simp [mesh_bb_382]; omega) h3r9 h3r8 (Or.inr h10) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
        simpa [hdi2, hsi3, hsi5, h10] using hRes
  · rw [execUnifiedLoop_jcc_true h347 (by rw [h1fl, beq_false_of_ne hdi2]; rfl)]
    have hRes := hFrom445 (fuel - 5) _ (by omega) (Or.inr ⟨h1r9, h1r8⟩) h1sp h1a h1k h1d h1f h1bp h13 h14 h15 h1m (by rw [h1sm]; exact hRbx) (by rw [h1sm]; exact hR12)
    simpa [hdi2, h1r8] using hRes

private theorem mesh_from1_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (hCfg : meshCfgCheck prog = true) (hf : 96 ≤ fuel)
    (hR9 : st.r9 = 0#64) (hR8 : st.r8 = 0#64)
    (hRsp : st.rsp = init.rsp0 - 16#64) (hAlloc : st.stackAlloc = 16)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRbx : readU64 st.stackMem (init.rsp0 - 8#64) = init.rbx0)
    (hR12 : readU64 st.stackMem (init.rsp0 - 16#64) = init.r12_0) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 193 retAddr st = some post ∧
      post.rax = (if st.rdi = 1#64 then (if st.rsi = 2#64 ∨ st.rsi = 5#64 then 1#64 else 0#64)
                  else if st.rdi = 2#64 ∧ (st.rsi = 3#64 ∨ st.rsi = 5#64) then 1#64 else 0#64) ∧
      post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
      post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
  have hCfg0 := hCfg
  simp only [meshCfgCheck, Bool.and_eq_true] at hCfg
  rcases hCfg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h193⟩, h208⟩, h210⟩, h242⟩, h244⟩, h277⟩, h280⟩, h282⟩, h294⟩, h298⟩, h300⟩, h309⟩, h326⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h469⟩, h472⟩, h476⟩, h478⟩, h481⟩, h487⟩
  -- Helper from PC 309 -> ret
  have hFrom309 : ∀ (f' : Nat) (s' : MemState), 62 ≤ f' →
      s'.rdi = st.rdi → s'.rsi = st.rsi →
      (s'.r9 = 1#64 ∨ (s'.r9 = 0#64 ∧ s'.r8 = 0#64)) →
      s'.rsp = init.rsp0 - 16#64 → s'.stackAlloc = 16 → s'.stack = [] →
      s'.rspDirty = false → s'.fault = false →
      s'.rbp = st.rbp → s'.r13 = st.r13 → s'.r14 = st.r14 → s'.r15 = st.r15 → s'.mem = st.mem →
      s'.stackMem = st.stackMem →
      ∃ post, execUnifiedLoop f' prog 309 retAddr s' = some post ∧
        post.rax = (if s'.r9 = 1#64 then s'.r8
                    else if st.rdi = 2#64 ∧ (st.rsi = 3#64 ∨ st.rsi = 5#64) then 1#64 else 0#64) ∧
        post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
        post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
    intro f' s' hf' hdi' hsi' hr9s hsp ha hk hd hfl hbp h13 h14 h15 hm hsm
    have hS309 : ∃ s1, execStraight mesh_bb_309 s' = some s1 ∧
        s1.rdi = st.rdi ∧ s1.rsi = st.rsi ∧ s1.r9 = s'.r9 ∧ s1.r8 = s'.r8 ∧
        evalCond .e s1.flags = some (!(s'.r9 == 0#64)) ∧
        s1.rsp = init.rsp0 - 16#64 ∧ s1.stackAlloc = 16 ∧ s1.stack = [] ∧
        s1.rspDirty = false ∧ s1.fault = false ∧
        s1.rbp = st.rbp ∧ s1.r13 = st.r13 ∧ s1.r14 = st.r14 ∧ s1.r15 = st.r15 ∧ s1.mem = st.mem ∧
        s1.stackMem = st.stackMem := by
      unfold mesh_bb_309 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
        bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_testSelf_e, bv64_cond_eq_zero,
        hdi', hsi', hsp, ha, hk, hd, hfl, hbp, h13, h14, h15, hm, hsm]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp [bv64_testSelf_e]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, hE309, h1di, h1si, h1r9, h1r8, h1fl, h1sp, h1a, h1k, h1d, h1f, h1bp, h13', h14', h15', h1m, h1sm⟩ := hS309
    apply execUnifiedLoop_via_block h309 hE309 (by simp [mesh_bb_309]; omega)
    have hf1 : f' - mesh_bb_309.length = (f' - 6) + 1 := by simp [mesh_bb_309]; omega
    rw [hf1]
    rcases hr9s with h1 | ⟨h0, h80⟩
    · rw [execUnifiedLoop_jcc_true h326 (by rw [h1fl, h1]; rfl)]
      apply execUnifiedLoop_via_block h469 (st' := { s1 with rbx := s1.r11 }) (by unfold mesh_bb_469 execStraight; rfl) (by simp [mesh_bb_469]; omega)
      have hT := mesh_tail_472_ok (retAddr := retAddr) (fuel := f' - 6 - mesh_bb_469.length)
        (st := { s1 with rbx := s1.r11 })
        h472 h476 h478 h481 h487 (by simp [mesh_bb_469]; omega)
        h1sp h1a h1k h1d h1f (by rw [h1sm]; exact hRbx) (by rw [h1sm]; exact hR12)
      obtain ⟨post, hP, hrax, hRest⟩ := hT
      refine ⟨post, hP, ?_, by simpa [h1bp, h13', h14', h15', h1m] using hRest⟩
      rw [hrax, h1r9, h1r8, h1]; simp
    · rw [execUnifiedLoop_jcc_false h326 (by rw [h1fl, h0]; rfl)]
      have h2 := mesh_from2_ok (retAddr := retAddr) (fuel := f' - 6) hCfg0 (by omega) (by rw [h1r9, h0]) (by rw [h1r8, h80])
        h1sp h1a h1k h1d h1f (by rw [h1sm]; exact hRbx) (by rw [h1sm]; exact hR12)
      simpa [h1di, h1si, h0, h1bp, h13', h14', h15', h1m] using h2
  -- Execute PC 193: check `rdi == 1`
  have hS193 : ∃ s1, execStraight mesh_bb_193 st = some s1 ∧
      s1.rdi = st.rdi ∧ s1.rsi = st.rsi ∧ s1.r9 = 0#64 ∧ s1.r8 = 0#64 ∧
      evalCond .e s1.flags = some (!(st.rdi == 1#64)) ∧
      s1.rsp = init.rsp0 - 16#64 ∧ s1.stackAlloc = 16 ∧ s1.stack = [] ∧
      s1.rspDirty = false ∧ s1.fault = false ∧
      s1.rbp = st.rbp ∧ s1.r13 = st.r13 ∧ s1.r14 = st.r14 ∧ s1.r15 = st.r15 ∧ s1.mem = st.mem ∧
      s1.stackMem = st.stackMem := by
    unfold mesh_bb_193 execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
      bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
      hR9, hR8, hRsp, hAlloc, hStk, hDirty, hFault]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp [bv64_subFlags_eq_e]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hE193, h1di, h1si, h1r9, h1r8, h1fl, h1sp, h1a, h1k, h1d, h1f, h1bp, h13, h14, h15, h1m, h1sm⟩ := hS193
  apply execUnifiedLoop_via_block h193 hE193 (by simp [mesh_bb_193]; omega)
  have hf1 : fuel - mesh_bb_193.length = (fuel - 5) + 1 := by simp [mesh_bb_193]; omega
  rw [hf1]
  by_cases hdi1 : st.rdi = 1#64
  · rw [execUnifiedLoop_jcc_false h208 (by rw [h1fl, hdi1]; rfl)]
    have hS210 : ∃ s2, execStraight mesh_bb_210 s1 = some s2 ∧
        s2.rdi = st.rdi ∧ s2.rsi = st.rsi ∧ s2.r9 = 0#64 ∧ s2.r8 = 0#64 ∧ s2.r10 = 1#64 ∧
        evalCond .ne s2.flags = some (st.rsi == 2#64) ∧
        s2.rsp = init.rsp0 - 16#64 ∧ s2.stackAlloc = 16 ∧ s2.stack = [] ∧
        s2.rspDirty = false ∧ s2.fault = false ∧
        s2.rbp = st.rbp ∧ s2.r13 = st.r13 ∧ s2.r14 = st.r14 ∧ s2.r15 = st.r15 ∧ s2.mem = st.mem ∧
        s2.stackMem = st.stackMem := by
      unfold mesh_bb_210 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg32, setReg8, getReg8, aluEval,
        bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
        Bool.not_not, h1di, h1si, h1r9, h1r8, h1sp, h1a, h1k, h1d, h1f, h1bp, h13, h14, h15, h1m, h1sm]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by simp [bv64_subFlags_eq_ne]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s2, hE210, h2di, h2si, h2r9, h2r8, h2r10, h2fl, h2sp, h2a, h2k, h2d, h2f, h2bp, h213, h214, h215, h2m, h2sm⟩ := hS210
    apply execUnifiedLoop_via_block h210 hE210 (by simp [mesh_bb_210]; omega)
    have hf2 : fuel - 5 - mesh_bb_210.length = (fuel - 14) + 1 := by simp [mesh_bb_210]; omega
    rw [hf2]
    have hFrom277 : ∀ (f3 : Nat) (s3 : MemState), 70 ≤ f3 →
        s3.rdi = st.rdi → s3.rsi = st.rsi →
        s3.r9 = 0#64 → s3.r8 = 0#64 → (s3.r10 = 1#64 ∨ s3.r10 = 0#64) →
        s3.rsp = init.rsp0 - 16#64 → s3.stackAlloc = 16 → s3.stack = [] →
        s3.rspDirty = false → s3.fault = false →
        s3.rbp = st.rbp → s3.r13 = st.r13 → s3.r14 = st.r14 → s3.r15 = st.r15 → s3.mem = st.mem →
        s3.stackMem = st.stackMem →
        ∃ post, execUnifiedLoop f3 prog 277 retAddr s3 = some post ∧
          post.rax = s3.r10 ∧ post.rbx = init.rbx0 ∧ post.rbp = st.rbp ∧
          post.r12 = init.r12_0 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
      intro f3 s3 hf3 h3di h3si h3r9 h3r8 h3r10 h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
      apply execUnifiedLoop_via_block h277 (st' := { s3 with flags := X86_64MemSem.logicFlags (s3.r10 &&& s3.r10) })
        (by unfold mesh_bb_277 execStraight; rfl) (by simp [mesh_bb_277]; omega)
      have hf3' : f3 - mesh_bb_277.length = (f3 - 2) + 1 := by simp [mesh_bb_277]; omega
      rw [hf3']
      rcases h3r10 with h10 | h10
      · rw [execUnifiedLoop_jcc_false h280 (by simp [bv64_testSelf_e, h10])]
        apply execUnifiedLoop_via_block h282 (st' := { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.logicFlags (s3.r10 &&& s3.r10) })
          (by unfold mesh_bb_282 execStraight; rfl) (by simp [mesh_bb_282]; omega)
        apply execUnifiedLoop_via_block h294 (st' := { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.subFlags 1#64 0#64 })
          (by unfold mesh_bb_294 execStraight; rfl) (by simp [mesh_bb_282, mesh_bb_294]; omega)
        have hf4 : f3 - 2 - mesh_bb_282.length - mesh_bb_294.length = (f3 - 6) + 1 := by simp [mesh_bb_282, mesh_bb_294]; omega
        rw [hf4, execUnifiedLoop_jcc_true h298 rfl]
        have hRes := hFrom309 (f3 - 6) { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.subFlags 1#64 0#64 } (by omega) h3di h3si (Or.inl rfl) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
        simpa [h10] using hRes
      · rw [execUnifiedLoop_jcc_true h280 (by simp [bv64_testSelf_e, h10])]
        apply execUnifiedLoop_via_block h294 (st' := { s3 with flags := X86_64MemSem.subFlags 0#64 0#64 })
          (by unfold mesh_bb_294; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h3r9]) (by simp [mesh_bb_294]; omega)
        have hf4 : f3 - 2 - mesh_bb_294.length = (f3 - 4) + 1 := by simp [mesh_bb_294]; omega
        rw [hf4, execUnifiedLoop_jcc_false h298 rfl]
        apply execUnifiedLoop_via_block h300 (st' := { s3 with r8 := 0#64, r9 := 1#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
          (by unfold mesh_bb_300 execStraight; rfl) (by simp [mesh_bb_300]; omega)
        have hRes := hFrom309 (f3 - 4 - mesh_bb_300.length) { s3 with r8 := 0#64, r9 := 1#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } } (by simp [mesh_bb_300]; omega) h3di h3si (Or.inl rfl) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
        simpa [h10] using hRes
    by_cases hsi2 : st.rsi = 2#64
    · rw [execUnifiedLoop_jcc_true h242 (by rw [h2fl, hsi2]; rfl)]
      have hRes := hFrom277 (fuel - 14) _ (by omega) h2di h2si h2r9 h2r8 (Or.inl h2r10) h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
      simpa [hdi1, hsi2, h2r10] using hRes
    · rw [execUnifiedLoop_jcc_false h242 (by rw [h2fl, beq_false_of_ne hsi2])]
      have hS244 : ∃ s3, execStraight mesh_bb_244 s2 = some s3 ∧
          s3.rdi = st.rdi ∧ s3.rsi = st.rsi ∧ s3.r9 = 0#64 ∧ s3.r8 = 0#64 ∧ s3.r10 = cond (st.rsi == 5#64) 1#64 0#64 ∧
          s3.rsp = init.rsp0 - 16#64 ∧ s3.stackAlloc = 16 ∧ s3.stack = [] ∧
          s3.rspDirty = false ∧ s3.fault = false ∧
          s3.rbp = st.rbp ∧ s3.r13 = st.r13 ∧ s3.r14 = st.r14 ∧ s3.r15 = st.r15 ∧ s3.mem = st.mem ∧
          s3.stackMem = st.stackMem := by
        unfold mesh_bb_244 execStraight
        simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
          bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
          Bool.not_not, h2di, h2si, h2r9, h2r8, h2sp, h2a, h2k, h2d, h2f, h2bp, h213, h214, h215, h2m, h2sm]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨s3, hE244, h3di, h3si, h3r9, h3r8, h3r10, h3sp, h3a, h3k, h3d, h3f, h3bp, h313, h314, h315, h3m, h3sm⟩ := hS244
      apply execUnifiedLoop_via_block h244 hE244 (by simp [mesh_bb_244]; omega)
      by_cases hsi5 : st.rsi = 5#64
      · have h10 : s3.r10 = 1#64 := by rw [h3r10, hsi5]; rfl
        have hRes := hFrom277 (fuel - 14 - mesh_bb_244.length) _ (by simp [mesh_bb_244]; omega) h3di h3si h3r9 h3r8 (Or.inl h10) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
        simpa [hdi1, hsi2, hsi5, h10] using hRes
      · have h10 : s3.r10 = 0#64 := by rw [h3r10, beq_false_of_ne hsi5]; rfl
        have hRes := hFrom277 (fuel - 14 - mesh_bb_244.length) _ (by simp [mesh_bb_244]; omega) h3di h3si h3r9 h3r8 (Or.inr h10) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
        simpa [hdi1, hsi2, hsi5, h10] using hRes
  · rw [execUnifiedLoop_jcc_true h208 (by rw [h1fl, beq_false_of_ne hdi1]; rfl)]
    have hRes := hFrom309 (fuel - 5) s1 (by omega) h1di h1si (Or.inr ⟨h1r9, h1r8⟩) h1sp h1a h1k h1d h1f h1bp h13 h14 h15 h1m h1sm
    simpa [hdi1, h1r9] using hRes

/-- **Universal x86-64 Machine-Byte Refinement for `onix_mesh_drop_fsm` (`onix_mesh_drop_x86_refines_model`)**:
    For EVERY arbitrary 64-bit `(fromS, toS)`, ALL initial callee-saved GPRs, ALL `rsp0` (`16 ≤ rsp0.toNat`),
    ALL `retAddr`, ALL caller memory `mem0`, and ALL `stackMem0`:
    executing the verbatim `488 B` (`137`-instruction) `meshX86Bytes` halts cleanly within `160` steps
    with `post.rax = BitVec.ofInt 64 (dropTransition fromS.toInt toS.toInt)` (`= (evalMemProgram onixMeshDropMemProg [fromS, toS] mem0).retVal`),
    preserves ALL 6 System V callee-saved GPRs, restores `rsp = rsp0 + 8#64`, and leaves `mem0` untouched! -/
theorem onix_mesh_drop_x86_refines_model
    (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
    (fuel : Nat) (hFuel : 160 ≤ fuel) (hRsp : 16 ≤ init.rsp0.toNat) :
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi meshX86Bytes writable fuel init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (dropTransition init.rdi.toInt init.rsi.toInt) ∧
      post.rax = (NobleMemSem.evalMemProgram onixMeshDropMemProg [init.rdi, init.rsi] init.mem0).retVal ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.mem = init.mem0 := by
  obtain ⟨prog, hDec, _, hCfg⟩ := decode_of_verifyFleetImage fleet_five_images_decode_and_cfg_verified.1
  have hCfg0 := hCfg
  simp only [meshCfgCheck, Bool.and_eq_true] at hCfg
  rcases hCfg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h24⟩, h30⟩, h67⟩, h69⟩, h101⟩, h105⟩, h107⟩, h139⟩, h142⟩, h144⟩, h156⟩, h160⟩, h162⟩, h171⟩, h187⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h472⟩, h476⟩, h478⟩, h481⟩, h487⟩
  unfold execUnifiedMemAbi; rw [hDec]
  have hr := init.rsp0.isLt
  have hs1 : init.rsp0 - 8#64 - 8#64 = init.rsp0 - 16#64 := bv64_sub_sub_nat init.rsp0 8 8 (by decide)
  have hS0 : ∃ s0, execStraight mesh_bb_0 (initMemStateFromAbiWithStack writable stackMem0 init) = some s0 ∧
      s0.rdi = init.rdi ∧ s0.rsi = init.rsi ∧ s0.r9 = 0#64 ∧ s0.r8 = 0#64 ∧
      evalCond .e s0.flags = some (!(init.rdi == 0#64)) ∧
      s0.rsp = init.rsp0 - 16#64 ∧ s0.stackAlloc = 16 ∧ s0.stack = [] ∧
      s0.rspDirty = false ∧ s0.fault = false ∧
      s0.rbp = init.rbp0 ∧ s0.r13 = init.r13_0 ∧ s0.r14 = init.r14_0 ∧ s0.r15 = init.r15_0 ∧
      s0.mem = init.mem0 ∧
      readU64 s0.stackMem (init.rsp0 - 8#64) = init.rbx0 ∧
      readU64 s0.stackMem (init.rsp0 - 16#64) = init.r12_0 := by
    unfold mesh_bb_0 execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, initMemStateFromAbiWithStack,
      getReg64, setReg64, setReg8, getReg8, aluEval, Bool.not_false, List.isEmpty_nil, Bool.and_self,
      show Nat.ble (0 + 8) 4096 = true by decide, show Nat.ble (0 + 8 + 8) 4096 = true by decide,
      ↓reduceIte, hs1, bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_cond_eq_zero]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, by simp [bv64_subFlags_eq_e]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
          readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
    · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s0, hE0, h0di, h0si, h0r9, h0r8, h0fl, h0sp, h0a, h0k, h0d, h0f, h0bp, h013, h014, h015, h0m, h0rbx, h0r12⟩ := hS0
  -- Helper from PC 171 -> ret
  have hFrom171 : ∀ (f' : Nat) (s' : MemState), 108 ≤ f' →
      s'.rdi = init.rdi → s'.rsi = init.rsi →
      (s'.r9 = 1#64 ∨ (s'.r9 = 0#64 ∧ s'.r8 = 0#64)) →
      s'.rsp = init.rsp0 - 16#64 → s'.stackAlloc = 16 → s'.stack = [] →
      s'.rspDirty = false → s'.fault = false →
      s'.rbp = init.rbp0 → s'.r13 = init.r13_0 → s'.r14 = init.r14_0 → s'.r15 = init.r15_0 →
      s'.mem = init.mem0 →
      readU64 s'.stackMem (init.rsp0 - 8#64) = init.rbx0 →
      readU64 s'.stackMem (init.rsp0 - 16#64) = init.r12_0 →
      ∃ post, execUnifiedLoop f' prog 171 init.retAddr s' = some post ∧
        post.rax = (if s'.r9 = 1#64 then s'.r8
                    else if init.rdi = 1#64 then (if init.rsi = 2#64 ∨ init.rsi = 5#64 then 1#64 else 0#64)
                    else if init.rdi = 2#64 ∧ (init.rsi = 3#64 ∨ init.rsi = 5#64) then 1#64 else 0#64) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧ post.mem = init.mem0 := by
    intro f' s' hf' hdi' hsi' hr9s hsp ha hk hd hfl hbp h13 h14 h15 hm hrb hr12
    have hS171 : ∃ s1, execStraight mesh_bb_171 s' = some s1 ∧
        s1.rdi = init.rdi ∧ s1.rsi = init.rsi ∧ s1.r9 = s'.r9 ∧ s1.r8 = s'.r8 ∧
        evalCond .e s1.flags = some (!(s'.r9 == 0#64)) ∧
        s1.rsp = init.rsp0 - 16#64 ∧ s1.stackAlloc = 16 ∧ s1.stack = [] ∧
        s1.rspDirty = false ∧ s1.fault = false ∧
        s1.rbp = init.rbp0 ∧ s1.r13 = init.r13_0 ∧ s1.r14 = init.r14_0 ∧ s1.r15 = init.r15_0 ∧
        s1.mem = init.mem0 ∧ s1.stackMem = s'.stackMem := by
      unfold mesh_bb_171 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
        bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_testSelf_e, bv64_cond_eq_zero,
        hdi', hsi', hsp, ha, hk, hd, hfl, hbp, h13, h14, h15, hm]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp [bv64_testSelf_e]; split <;> simp_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, hE171, h1di, h1si, h1r9, h1r8, h1fl, h1sp, h1a, h1k, h1d, h1f, h1bp, h13', h14', h15', h1m, h1sm⟩ := hS171
    apply execUnifiedLoop_via_block h171 hE171 (by simp [mesh_bb_171]; omega)
    have hf1 : f' - mesh_bb_171.length = (f' - 6) + 1 := by simp [mesh_bb_171]; omega
    rw [hf1]
    rcases hr9s with h1 | ⟨h0, h80⟩
    · rw [execUnifiedLoop_jcc_true h187 (by rw [h1fl, h1]; rfl)]
      have hT := mesh_tail_472_ok (retAddr := init.retAddr) (fuel := f' - 6) h472 h476 h478 h481 h487 (by omega)
        h1sp h1a h1k h1d h1f (by rw [h1sm]; exact hrb) (by rw [h1sm]; exact hr12)
      obtain ⟨post, hP, hrax, hRest⟩ := hT
      refine ⟨post, hP, ?_, by simpa [h1bp, h13', h14', h15', h1m] using hRest⟩
      rw [hrax, h1r9, h1r8, h1]; simp
    · rw [execUnifiedLoop_jcc_false h187 (by rw [h1fl, h0]; rfl)]
      have h1 := mesh_from1_ok (retAddr := init.retAddr) (fuel := f' - 6) hCfg0 (by omega) (by rw [h1r9, h0]) (by rw [h1r8, h80])
        h1sp h1a h1k h1d h1f (by rw [h1sm]; exact hrb) (by rw [h1sm]; exact hr12)
      simpa [h1di, h1si, h0, h1bp, h13', h14', h15', h1m] using h1
  -- Helper matching our explicit BitVec formula with `dropTransition` + `evalMemProgram`
  have hFormulaEq :
      (if init.rdi = 0#64 then (if init.rsi = 1#64 ∨ init.rsi = 4#64 ∨ init.rsi = 5#64 then 1#64 else 0#64)
       else if init.rdi = 1#64 then (if init.rsi = 2#64 ∨ init.rsi = 5#64 then 1#64 else 0#64)
       else if init.rdi = 2#64 ∧ (init.rsi = 3#64 ∨ init.rsi = 5#64) then 1#64 else 0#64) =
      BitVec.ofInt 64 (dropTransition init.rdi.toInt init.rsi.toInt) := by
    unfold dropTransition
    have hf0 : (init.rdi.toInt = 0) ↔ (init.rdi = 0#64) := by simpa using bv64_toInt_eq_small_f (x := init.rdi) (n := 0) (by decide)
    have hf1 : (init.rdi.toInt = 1) ↔ (init.rdi = 1#64) := by simpa using bv64_toInt_eq_small_f (x := init.rdi) (n := 1) (by decide)
    have hf2 : (init.rdi.toInt = 2) ↔ (init.rdi = 2#64) := by simpa using bv64_toInt_eq_small_f (x := init.rdi) (n := 2) (by decide)
    have ht1 : (init.rsi.toInt = 1) ↔ (init.rsi = 1#64) := by simpa using bv64_toInt_eq_small_f (x := init.rsi) (n := 1) (by decide)
    have ht2 : (init.rsi.toInt = 2) ↔ (init.rsi = 2#64) := by simpa using bv64_toInt_eq_small_f (x := init.rsi) (n := 2) (by decide)
    have ht3 : (init.rsi.toInt = 3) ↔ (init.rsi = 3#64) := by simpa using bv64_toInt_eq_small_f (x := init.rsi) (n := 3) (by decide)
    have ht4 : (init.rsi.toInt = 4) ↔ (init.rsi = 4#64) := by simpa using bv64_toInt_eq_small_f (x := init.rsi) (n := 4) (by decide)
    have ht5 : (init.rsi.toInt = 5) ↔ (init.rsi = 5#64) := by simpa using bv64_toInt_eq_small_f (x := init.rsi) (n := 5) (by decide)
    simp only [hf0, hf1, hf2, ht1, ht2, ht3, ht4, ht5]
    by_cases h0 : init.rdi = 0#64
    · simp only [h0, ↓reduceIte]
      by_cases ht : init.rsi = 1#64 ∨ init.rsi = 4#64 ∨ init.rsi = 5#64
      · simp [ht]
      · simp [ht]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : init.rdi = 1#64
      · simp only [h1, ↓reduceIte]
        by_cases ht : init.rsi = 2#64 ∨ init.rsi = 5#64
        · simp [ht]
        · simp [ht]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : init.rdi = 2#64
        · simp only [h2, ↓reduceIte, true_and]
          by_cases ht : init.rsi = 3#64 ∨ init.rsi = 5#64
          · simp [ht]
          · simp [ht]
        · simp [h2]
  have hAst := (onix_mesh_drop_nssa_refines_model init.rdi init.rsi init.mem0).1
  suffices hGoal : ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack writable stackMem0 init) = some post ∧
      post.rax = (if init.rdi = 0#64 then (if init.rsi = 1#64 ∨ init.rsi = 4#64 ∨ init.rsi = 5#64 then 1#64 else 0#64)
                  else if init.rdi = 1#64 then (if init.rsi = 2#64 ∨ init.rsi = 5#64 then 1#64 else 0#64)
                  else if init.rdi = 2#64 ∧ (init.rsi = 3#64 ∨ init.rsi = 5#64) then 1#64 else 0#64) ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧ post.mem = init.mem0 by
    obtain ⟨post, hEx, hrax, hRest⟩ := hGoal
    exact ⟨post, hEx, hrax.trans hFormulaEq, (hrax.trans hFormulaEq).trans hAst.symm, hRest⟩
  apply execUnifiedLoop_via_block h0 hE0 (by simp [mesh_bb_0]; omega)
  have hf0 : fuel - mesh_bb_0.length = (fuel - 9) + 1 := by simp [mesh_bb_0]; omega
  rw [hf0]
  by_cases hdi0 : init.rdi = 0#64
  · rw [execUnifiedLoop_jcc_false h24 (by rw [h0fl, hdi0]; rfl)]
    -- Helper at PC 139: `test r11, r11; je 156` -> sets r8 = r11, r9 = 1 -> PC 171
    have hFrom139 : ∀ (f3 : Nat) (s3 : MemState), 116 ≤ f3 →
        s3.rdi = init.rdi → s3.rsi = init.rsi →
        s3.r9 = 0#64 → s3.r8 = 0#64 → (s3.r11 = 1#64 ∨ s3.r11 = 0#64) →
        s3.rsp = init.rsp0 - 16#64 → s3.stackAlloc = 16 → s3.stack = [] →
        s3.rspDirty = false → s3.fault = false →
        s3.rbp = init.rbp0 → s3.r13 = init.r13_0 → s3.r14 = init.r14_0 → s3.r15 = init.r15_0 →
        s3.mem = init.mem0 → s3.stackMem = s0.stackMem →
        ∃ post, execUnifiedLoop f3 prog 139 init.retAddr s3 = some post ∧
          post.rax = s3.r11 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧ post.mem = init.mem0 := by
      intro f3 s3 hf3 h3di h3si h3r9 h3r8 h3r11 h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
      apply execUnifiedLoop_via_block h139 (st' := { s3 with flags := X86_64MemSem.logicFlags (s3.r11 &&& s3.r11) })
        (by unfold mesh_bb_139 execStraight; rfl) (by simp [mesh_bb_139]; omega)
      have hf3' : f3 - mesh_bb_139.length = (f3 - 2) + 1 := by simp [mesh_bb_139]; omega
      rw [hf3']
      rcases h3r11 with h11 | h11
      · rw [execUnifiedLoop_jcc_false h142 (by simp [bv64_testSelf_e, h11])]
        apply execUnifiedLoop_via_block h144 (st' := { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.logicFlags (s3.r11 &&& s3.r11) })
          (by unfold mesh_bb_144 execStraight; rfl) (by simp [mesh_bb_144]; omega)
        apply execUnifiedLoop_via_block h156 (st' := { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.subFlags 1#64 0#64 })
          (by unfold mesh_bb_156 execStraight; rfl) (by simp [mesh_bb_144, mesh_bb_156]; omega)
        have hf4 : f3 - 2 - mesh_bb_144.length - mesh_bb_156.length = (f3 - 6) + 1 := by simp [mesh_bb_144, mesh_bb_156]; omega
        rw [hf4, execUnifiedLoop_jcc_true h160 rfl]
        have hRes := hFrom171 (f3 - 6) { s3 with r8 := 1#64, r9 := 1#64, flags := X86_64MemSem.subFlags 1#64 0#64 } (by omega) h3di h3si (Or.inl rfl) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m (by rw [h3sm]; exact h0rbx) (by rw [h3sm]; exact h0r12)
        simpa [h11] using hRes
      · rw [execUnifiedLoop_jcc_true h142 (by simp [bv64_testSelf_e, h11])]
        apply execUnifiedLoop_via_block h156 (st' := { s3 with flags := X86_64MemSem.subFlags 0#64 0#64 })
          (by unfold mesh_bb_156; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h3r9]) (by simp [mesh_bb_156]; omega)
        have hf4 : f3 - 2 - mesh_bb_156.length = (f3 - 4) + 1 := by simp [mesh_bb_156]; omega
        rw [hf4, execUnifiedLoop_jcc_false h160 rfl]
        apply execUnifiedLoop_via_block h162 (st' := { s3 with r8 := 0#64, r9 := 1#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
          (by unfold mesh_bb_162 execStraight; rfl) (by simp [mesh_bb_162]; omega)
        have hRes := hFrom171 (f3 - 4 - mesh_bb_162.length) { s3 with r8 := 0#64, r9 := 1#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } } (by simp [mesh_bb_162]; omega) h3di h3si (Or.inl rfl) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m (by rw [h3sm]; exact h0rbx) (by rw [h3sm]; exact h0r12)
        simpa [h11] using hRes
    -- Helper at PC 101: `cmp r10, 0; jne 139` -> else checks `rsi == 5` -> PC 139
    have hFrom101 : ∀ (f2 : Nat) (s2 : MemState), 128 ≤ f2 →
        s2.rdi = init.rdi → s2.rsi = init.rsi →
        s2.r9 = 0#64 → s2.r8 = 0#64 → s2.r11 = 1#64 → (s2.r10 = 1#64 ∨ s2.r10 = 0#64) →
        s2.rsp = init.rsp0 - 16#64 → s2.stackAlloc = 16 → s2.stack = [] →
        s2.rspDirty = false → s2.fault = false →
        s2.rbp = init.rbp0 → s2.r13 = init.r13_0 → s2.r14 = init.r14_0 → s2.r15 = init.r15_0 →
        s2.mem = init.mem0 → s2.stackMem = s0.stackMem →
        ∃ post, execUnifiedLoop f2 prog 101 init.retAddr s2 = some post ∧
          post.rax = (if s2.r10 = 1#64 ∨ init.rsi = 5#64 then 1#64 else 0#64) ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧ post.mem = init.mem0 := by
      intro f2 s2 hf2 h2di h2si h2r9 h2r8 h2r11 h2r10 h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
      apply execUnifiedLoop_via_block h101 (st' := { s2 with flags := X86_64MemSem.subFlags s2.r10 0#64 })
        (by unfold mesh_bb_101 execStraight; rfl) (by simp [mesh_bb_101]; omega)
      have hf2' : f2 - mesh_bb_101.length = (f2 - 2) + 1 := by simp [mesh_bb_101]; omega
      rw [hf2']
      rcases h2r10 with h10 | h10
      · rw [execUnifiedLoop_jcc_true h105 (by simp [bv64_subFlags_eq_ne, h10])]
        have hRes := hFrom139 (f2 - 2) { s2 with flags := X86_64MemSem.subFlags s2.r10 0#64 } (by omega) h2di h2si h2r9 h2r8 (Or.inl h2r11) h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
        simpa [h10, h2r11] using hRes
      · rw [execUnifiedLoop_jcc_false h105 (by simp [bv64_subFlags_eq_ne, h10])]
        have hS107 : ∃ s3, execStraight mesh_bb_107 { s2 with flags := X86_64MemSem.subFlags s2.r10 0#64 } = some s3 ∧
            s3.rdi = init.rdi ∧ s3.rsi = init.rsi ∧ s3.r9 = 0#64 ∧ s3.r8 = 0#64 ∧
            s3.r11 = cond (init.rsi == 5#64) 1#64 0#64 ∧
            s3.rsp = init.rsp0 - 16#64 ∧ s3.stackAlloc = 16 ∧ s3.stack = [] ∧
            s3.rspDirty = false ∧ s3.fault = false ∧
            s3.rbp = init.rbp0 ∧ s3.r13 = init.r13_0 ∧ s3.r14 = init.r14_0 ∧ s3.r15 = init.r15_0 ∧
            s3.mem = init.mem0 ∧ s3.stackMem = s0.stackMem := by
          unfold mesh_bb_107 execStraight
          simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
            bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
            Bool.not_not, h2di, h2si, h2r9, h2r8, h2sp, h2a, h2k, h2d, h2f, h2bp, h213, h214, h215, h2m, h2sm]
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨s3, hE107, h3di, h3si, h3r9, h3r8, h3r11, h3sp, h3a, h3k, h3d, h3f, h3bp, h313, h314, h315, h3m, h3sm⟩ := hS107
        apply execUnifiedLoop_via_block h107 hE107 (by simp [mesh_bb_107]; omega)
        by_cases hsi5 : init.rsi = 5#64
        · have h11 : s3.r11 = 1#64 := by rw [h3r11, hsi5]; rfl
          have hRes := hFrom139 (f2 - 2 - mesh_bb_107.length) _ (by simp [mesh_bb_107]; omega) h3di h3si h3r9 h3r8 (Or.inl h11) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
          simpa [h10, hsi5, h11] using hRes
        · have h11 : s3.r11 = 0#64 := by rw [h3r11, beq_false_of_ne hsi5]; rfl
          have hRes := hFrom139 (f2 - 2 - mesh_bb_107.length) _ (by simp [mesh_bb_107]; omega) h3di h3si h3r9 h3r8 (Or.inr h11) h3sp h3a h3k h3d h3f h3bp h313 h314 h315 h3m h3sm
          simpa [h10, hsi5, h11] using hRes
    -- Execute PC 30: check `rsi == 1`
    have hS30 : ∃ s1, execStraight mesh_bb_30 s0 = some s1 ∧
        s1.rdi = init.rdi ∧ s1.rsi = init.rsi ∧ s1.r9 = 0#64 ∧ s1.r8 = 0#64 ∧
        s1.r11 = 1#64 ∧ s1.r10 = 1#64 ∧ evalCond .ne s1.flags = some (init.rsi == 1#64) ∧
        s1.rsp = init.rsp0 - 16#64 ∧ s1.stackAlloc = 16 ∧ s1.stack = [] ∧
        s1.rspDirty = false ∧ s1.fault = false ∧
        s1.rbp = init.rbp0 ∧ s1.r13 = init.r13_0 ∧ s1.r14 = init.r14_0 ∧ s1.r15 = init.r15_0 ∧
        s1.mem = init.mem0 ∧ s1.stackMem = s0.stackMem := by
      unfold mesh_bb_30 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg32, setReg8, getReg8, aluEval,
        bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
        Bool.not_not, h0di, h0si, h0r9, h0r8, h0sp, h0a, h0k, h0d, h0f, h0bp, h013, h014, h015, h0m]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [bv64_subFlags_eq_ne]; cases h : (init.rsi == 1#64) <;> simp [beq_iff_eq] at h <;> simp [h], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, hE30, h1di, h1si, h1r9, h1r8, h1r11, h1r10, h1fl, h1sp, h1a, h1k, h1d, h1f, h1bp, h13, h14, h15, h1m, h1sm⟩ := hS30
    apply execUnifiedLoop_via_block h30 hE30 (by simp [mesh_bb_30]; omega)
    have hf1 : fuel - 9 - mesh_bb_30.length = (fuel - 19) + 1 := by simp [mesh_bb_30]; omega
    rw [hf1]
    by_cases hsi1 : init.rsi = 1#64
    · rw [execUnifiedLoop_jcc_true h67 (by rw [h1fl, hsi1]; rfl)]
      have hRes := hFrom101 (fuel - 19) _ (by omega) h1di h1si h1r9 h1r8 h1r11 (Or.inl h1r10) h1sp h1a h1k h1d h1f h1bp h13 h14 h15 h1m h1sm
      simpa [hdi0, hsi1, h1r10] using hRes
    · rw [execUnifiedLoop_jcc_false h67 (by rw [h1fl, beq_false_of_ne hsi1])]
      have hS69 : ∃ s2, execStraight mesh_bb_69 s1 = some s2 ∧
          s2.rdi = init.rdi ∧ s2.rsi = init.rsi ∧ s2.r9 = 0#64 ∧ s2.r8 = 0#64 ∧
          s2.r11 = 1#64 ∧ s2.r10 = cond (init.rsi == 4#64) 1#64 0#64 ∧
          s2.rsp = init.rsp0 - 16#64 ∧ s2.stackAlloc = 16 ∧ s2.stack = [] ∧
          s2.rspDirty = false ∧ s2.fault = false ∧
          s2.rbp = init.rbp0 ∧ s2.r13 = init.r13_0 ∧ s2.r14 = init.r14_0 ∧ s2.r15 = init.r15_0 ∧
          s2.mem = init.mem0 ∧ s2.stackMem = s0.stackMem := by
        unfold mesh_bb_69 execStraight
        simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg8, getReg8, aluEval,
          bv64_subFlags_eq_e, bv64_subFlags_eq_ne, bv64_setcc_movzx_lo, bv64_cond_eq_zero,
          Bool.not_not, h1di, h1si, h1r9, h1r8, h1r11, h1sp, h1a, h1k, h1d, h1f, h1bp, h13, h14, h15, h1m, h1sm]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨s2, hE69, h2di, h2si, h2r9, h2r8, h2r11, h2r10, h2sp, h2a, h2k, h2d, h2f, h2bp, h213, h214, h215, h2m, h2sm⟩ := hS69
      apply execUnifiedLoop_via_block h69 hE69 (by simp [mesh_bb_69]; omega)
      by_cases hsi4 : init.rsi = 4#64
      · have h10 : s2.r10 = 1#64 := by rw [h2r10, hsi4]; rfl
        have hRes := hFrom101 (fuel - 19 - mesh_bb_69.length) _ (by simp [mesh_bb_69]; omega) h2di h2si h2r9 h2r8 h2r11 (Or.inl h10) h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
        simpa [hdi0, hsi1, hsi4, h10] using hRes
      · have h10 : s2.r10 = 0#64 := by rw [h2r10, beq_false_of_ne hsi4]; rfl
        have hRes := hFrom101 (fuel - 19 - mesh_bb_69.length) _ (by simp [mesh_bb_69]; omega) h2di h2si h2r9 h2r8 h2r11 (Or.inr h10) h2sp h2a h2k h2d h2f h2bp h213 h214 h215 h2m h2sm
        simpa [hdi0, hsi1, hsi4, h10] using hRes
  · rw [execUnifiedLoop_jcc_true h24 (by rw [h0fl, beq_false_of_ne hdi0]; rfl)]
    have hRes := hFrom171 (fuel - 9) s0 (by omega) h0di h0si (Or.inr ⟨h0r9, h0r8⟩) h0sp h0a h0k h0d h0f h0bp h013 h014 h015 h0m h0rbx h0r12
    simpa [hdi0, h0r9] using hRes

/-- Pure-register non-`rsp`-writing instruction predicate for PC ≥ 3:
    after the 2 prologue pushes (`push rbx; push r12` at PC `0..3`), `meshX86Bytes` has
    ZERO memory ops, ZERO `push`, ZERO `sub/add rsp`, ZERO jumps below PC `3`, and
    ZERO writes to `rsp` outside balanced `pop`. -/
private def isPurePopOnlyInstr : X86MemInstr → Bool
  | .movRR _ dst _ => dst != .rsp
  | .movImm _ dst _ => dst != .rsp
  | .movzx8 dst _ => dst != .rsp
  | .setcc _ (.lo dst) => dst != .rsp
  | .setcc _ (.hi dst) => dst != .rsp
  | .testRR _ _ _ => true
  | .pop dst => dst != .rsp
  | .ret => true
  | .jmp tgt => decide (3 ≤ tgt)
  | .jcc _ tgt => decide (3 ≤ tgt)
  | .aluRR _ op dst _ => op == .cmp || dst != .rsp
  | .aluRI _ op dst _ => op == .cmp || dst != .rsp
  | _ => false

private def checkMeshNoPushAfter3 (prog : List DecodedMemInstr) : Bool :=
  (match findInstr prog 0 with
   | some di => di.nextPc == 1 && di.instr == .push .rbx
   | none => false) &&
  (match findInstr prog 1 with
   | some di => di.nextPc == 3 && di.instr == .push .r12
   | none => false) &&
  prog.all (fun di => decide (di.offset < 3) || (decide (3 ≤ di.nextPc) && isPurePopOnlyInstr di.instr))

private theorem mesh_no_push_after_3 :
    (match decodeProgram meshX86Bytes with
     | some prog => checkMeshNoPushAfter3 prog
     | none => false) = true := by
  decide +kernel

private theorem setReg64_preserves_meta (st : MemState) (r : Reg) (v : BitVec 64) (hne : r ≠ .rsp) :
    (setReg64 st r v).rsp = st.rsp ∧ (setReg64 st r v).rspDirty = st.rspDirty ∧
    (setReg64 st r v).fault = st.fault ∧ (setReg64 st r v).stack = st.stack ∧
    (setReg64 st r v).stackAlloc = st.stackAlloc ∧ (setReg64 st r v).flags = st.flags ∧
    (setReg64 st r v).mem = st.mem ∧ (setReg64 st r v).stackMem = st.stackMem := by
  cases r <;> first | exact absurd rfl hne | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Relation equating two `MemState`s on all GPRs, flags, `mem`, `stackMem`, while tracking
    `stM.stack.length` (`execMemLoop`) vs `stU.stackAlloc = 8 * stM.stack.length` (`execUnifiedLoop`). -/
private structure PurePushPopRel (stM stU : MemState) : Prop where
  reg : ∀ r : Reg, getReg64 stM r = getReg64 stU r
  flags : stM.flags = stU.flags
  mem : stM.mem = stU.mem
  stackMem : stM.stackMem = stU.stackMem
  dirtyM : stM.rspDirty = false
  dirtyU : stU.rspDirty = false
  faultM : stM.fault = false
  faultU : stU.fault = false
  allocM : stM.stackAlloc = 0
  stkU : stU.stack = []
  allocEq : stU.stackAlloc = 8 * stM.stack.length

private theorem getReg64_setReg64_self (st : MemState) (r : Reg) (v : BitVec 64) :
    getReg64 (setReg64 st r v) r = v := by
  cases r <;> rfl

private theorem getReg64_setReg64_ne (st : MemState) (r q : Reg) (v : BitVec 64) (hne : q ≠ r) :
    getReg64 (setReg64 st r v) q = getReg64 st q := by
  cases r <;> cases q <;> first | exact absurd rfl hne | rfl

private theorem PurePushPopRel.setReg64_both {stM stU : MemState} (h : PurePushPopRel stM stU)
    (r : Reg) (v : BitVec 64) (hne : r ≠ .rsp) :
    PurePushPopRel (setReg64 stM r v) (setReg64 stU r v) := by
  have hM := setReg64_preserves_meta stM r v hne
  have hU := setReg64_preserves_meta stU r v hne
  refine ⟨fun q => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hqr : q = r
    · subst hqr; rw [getReg64_setReg64_self, getReg64_setReg64_self]
    · rw [getReg64_setReg64_ne _ _ _ _ hqr, getReg64_setReg64_ne _ _ _ _ hqr, h.reg q]
  · rw [hM.2.2.2.2.2.1, hU.2.2.2.2.2.1, h.flags]
  · rw [hM.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.1, h.mem]
  · rw [hM.2.2.2.2.2.2.2, hU.2.2.2.2.2.2.2, h.stackMem]
  · rw [hM.2.1, h.dirtyM]
  · rw [hU.2.1, h.dirtyU]
  · rw [hM.2.2.1, h.faultM]
  · rw [hU.2.2.1, h.faultU]
  · rw [hM.2.2.2.2.1, h.allocM]
  · rw [hU.2.2.2.1, h.stkU]
  · rw [hU.2.2.2.2.1, hM.2.2.2.1, h.allocEq]

private theorem PurePushPopRel.withFlags {stM stU : MemState} (h : PurePushPopRel stM stU) (fl : Flags) :
    PurePushPopRel { stM with flags := fl } { stU with flags := fl } :=
  ⟨fun r => by have hr := h.reg r; cases r <;> exact hr, rfl, h.mem, h.stackMem, h.dirtyM, h.dirtyU,
    h.faultM, h.faultU, h.allocM, h.stkU, h.allocEq⟩

/-- Exact bisimulation for `pc ≥ 3`: once past the prologue pushes, unmodified
    `X86_64MemSem.execMemLoop` and `execUnifiedLoop` return the EXACT same result! -/
private theorem execMemLoop_eq_execUnifiedLoop_after3 (prog : List DecodedMemInstr)
    (hPure : prog.all (fun di => decide (di.offset < 3) || (decide (3 ≤ di.nextPc) && isPurePopOnlyInstr di.instr)) = true)
    (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (stM stU : MemState),
      3 ≤ pc → PurePushPopRel stM stU →
      execMemLoop fuel prog pc retAddr stM = execUnifiedLoop fuel prog pc retAddr stU := by
  have hFindAll : ∀ (pc : Nat) (di : DecodedMemInstr), 3 ≤ pc → findInstr prog pc = some di →
      3 ≤ di.nextPc ∧ isPurePopOnlyInstr di.instr = true := by
    intro pc di hpc hfind
    induction prog with
    | nil => cases hfind
    | cons x xs ihp =>
        simp only [List.all_cons, Bool.and_eq_true] at hPure
        unfold findInstr at hfind
        cases hbeq : x.offset.beq pc with
        | true =>
            rw [hbeq] at hfind; cases hfind
            have heq : di.offset = pc := Nat.eq_of_beq_eq_true hbeq
            have hx := hPure.1
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
            rcases hx with hlt | hok
            · omega
            · exact hok
        | false =>
            rw [hbeq] at hfind
            exact ihp hPure.2 hfind
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
      intro pc stM stU hpc h
      have hGet32 : ∀ r, getReg32 stM r = getReg32 stU r := fun r => by
        unfold getReg32; rw [h.reg r]
      have hGet8 : ∀ r, getReg8 stM r = getReg8 stU r := fun r => by
        cases r with
        | lo q => exact congrArg (BitVec.extractLsb' 0 8) (h.reg q)
        | hi q => exact congrArg (BitVec.extractLsb' 8 8) (h.reg q)
      unfold execMemLoop execUnifiedLoop
      cases hfind : findInstr prog pc with
      | none => rfl
      | some di =>
          obtain ⟨hNext3, hp⟩ := hFindAll pc di hpc hfind
          dsimp only
          cases hins : di.instr with
          | ret =>
              dsimp only
              cases hst : stM.stack with
              | nil =>
                  have ha0 : stU.stackAlloc = 0 := by rw [h.allocEq, hst]; rfl
                  simp [h.dirtyM, h.dirtyU, h.faultM, h.faultU, h.allocM, h.stkU, ha0,
                    show stM.rax = stU.rax from h.reg .rax, show stM.rbx = stU.rbx from h.reg .rbx,
                    show stM.rbp = stU.rbp from h.reg .rbp, show stM.r12 = stU.r12 from h.reg .r12,
                    show stM.r13 = stU.r13 from h.reg .r13, show stM.r14 = stU.r14 from h.reg .r14,
                    show stM.r15 = stU.r15 from h.reg .r15, show stM.rsp = stU.rsp from h.reg .rsp,
                    h.flags, h.mem]
              | cons _ _ =>
                  have haNe : (stU.stackAlloc == 0) = false := by
                    rw [h.allocEq, hst]; simp only [List.length_cons]; exact beq_false_of_ne (by omega)
                  simp [h.dirtyM, h.dirtyU, h.allocM, h.stkU, haNe]
          | jmp tgt =>
              dsimp only
              have ht3 : 3 ≤ tgt := by rw [hins] at hp; simpa [isPurePopOnlyInstr] using hp
              exact ih tgt stM stU ht3 h
          | jcc cc tgt =>
              dsimp only
              have ht3 : 3 ≤ tgt := by rw [hins] at hp; simpa [isPurePopOnlyInstr] using hp
              rw [h.flags]
              cases evalCond cc stU.flags with
              | none => rfl
              | some b => cases b
                          · exact ih di.nextPc stM stU hNext3 h
                          · exact ih tgt stM stU ht3 h
          | pop dst =>
              dsimp only
              have hne : dst ≠ .rsp := by rw [hins] at hp; simp [isPurePopOnlyInstr] at hp; exact hp
              cases hst : stM.stack with
              | nil =>
                  have ha0 : stU.stackAlloc = 0 := by rw [h.allocEq, hst]; rfl
                  simp [execMemInstr, execUnifiedInstr, h.dirtyM, h.dirtyU, h.allocM, h.stkU, ha0, hst]
              | cons _ rest =>
                  have haGe : Nat.ble 8 stU.stackAlloc = true := by rw [h.allocEq, hst]; simp [Nat.ble_eq]; omega
                  have hrspEq : stM.rsp = stU.rsp := h.reg .rsp
                  simp only [execMemInstr, execUnifiedInstr, h.dirtyM, h.dirtyU, h.allocM, h.stkU, haGe,
                    Bool.not_false, List.isEmpty_nil, Bool.and_self, ↓reduceIte, hrspEq, h.stackMem, hst]
                  apply ih di.nextPc _ _ hNext3
                  have hbase : PurePushPopRel
                      { stM with rsp := stU.rsp + 8#64, stackMem := stU.stackMem, stackAlloc := 0, stack := rest, rspDirty := false }
                      { stU with rsp := stU.rsp + 8#64, stackAlloc := stU.stackAlloc - 8, stack := [], rspDirty := false } :=
                    ⟨fun r => by have hr := h.reg r; cases r <;> first | rfl | exact hr, h.flags, h.mem, rfl,
                      rfl, rfl, h.faultM, h.faultU, rfl, rfl,
                      by rw [h.allocEq, hst]; simp; omega⟩
                  exact hbase.setReg64_both dst (readU64 stU.stackMem stU.rsp) hne
          | movRR sz dst src =>
              dsimp only
              have hne : dst ≠ .rsp := by rw [hins] at hp; simp [isPurePopOnlyInstr] at hp; exact hp
              cases sz with
              | w64 =>
                  simp only [execMemInstr, execUnifiedInstr, h.reg src]
                  exact ih di.nextPc _ _ hNext3 (h.setReg64_both dst (getReg64 stU src) hne)
              | w32 =>
                  simp only [execMemInstr, execUnifiedInstr, setReg32, hGet32 src]
                  exact ih di.nextPc _ _ hNext3 (h.setReg64_both dst (BitVec.zeroExtend 64 (getReg32 stU src)) hne)
          | movImm sz dst imm =>
              dsimp only
              have hne : dst ≠ .rsp := by rw [hins] at hp; simp [isPurePopOnlyInstr] at hp; exact hp
              cases sz with
              | w64 =>
                  simp only [execMemInstr, execUnifiedInstr]
                  exact ih di.nextPc _ _ hNext3 (h.setReg64_both dst imm hne)
              | w32 =>
                  simp only [execMemInstr, execUnifiedInstr, setReg32]
                  exact ih di.nextPc _ _ hNext3 (h.setReg64_both dst (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 imm)) hne)
          | movzx8 dst src =>
              dsimp only
              have hne : dst ≠ .rsp := by rw [hins] at hp; simp [isPurePopOnlyInstr] at hp; exact hp
              simp only [execMemInstr, execUnifiedInstr, hGet8 src]
              exact ih di.nextPc _ _ hNext3 (h.setReg64_both dst (BitVec.zeroExtend 64 (getReg8 stU src)) hne)
          | setcc cc dst =>
              dsimp only
              rw [hins] at hp; simp only [isPurePopOnlyInstr] at hp
              simp only [execMemInstr, execUnifiedInstr, h.flags]
              cases evalCond cc stU.flags with
              | none => rfl
              | some b =>
                  cases dst with
                  | lo r =>
                      have hne : r ≠ .rsp := by simpa using hp
                      simp only [setReg8, h.reg r]
                      exact ih di.nextPc _ _ hNext3 (h.setReg64_both r _ hne)
                  | hi r =>
                      have hne : r ≠ .rsp := by simpa using hp
                      simp only [setReg8, h.reg r]
                      exact ih di.nextPc _ _ hNext3 (h.setReg64_both r _ hne)
          | testRR sz lhs rhs =>
              dsimp only
              cases sz with
              | w64 =>
                  simp only [execMemInstr, execUnifiedInstr, h.reg lhs, h.reg rhs]
                  exact ih di.nextPc _ _ hNext3 (h.withFlags _)
              | w32 =>
                  simp only [execMemInstr, execUnifiedInstr, hGet32 lhs, hGet32 rhs]
                  exact ih di.nextPc _ _ hNext3 (h.withFlags _)
          | aluRR sz op dst src =>
              dsimp only
              rw [hins] at hp; simp only [isPurePopOnlyInstr, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
              cases sz <;> cases op
              all_goals (
                first
                | (simp only [execMemInstr, execUnifiedInstr, h.reg dst, h.reg src, hGet32 dst, hGet32 src]
                   exact ih di.nextPc _ _ hNext3 (h.withFlags _))
                | (have hne : dst ≠ .rsp := by simp at hp; exact hp
                   have hEqRsp : X86_64MemSem.regEqb dst .rsp = false := by cases dst <;> first | exact absurd rfl hne | rfl
                   cases hEqDS : X86_64MemSem.regEqb dst src <;>
                   simp only [execMemInstr, execUnifiedInstr, setReg32, h.reg dst, h.reg src, hGet32 dst, hGet32 src,
                     hEqRsp, hEqDS, Bool.false_or, ↓reduceIte] <;>
                   exact ih di.nextPc _ _ hNext3 ((h.setReg64_both dst _ hne).withFlags _)))
          | aluRI sz op dst imm =>
              dsimp only
              rw [hins] at hp; simp only [isPurePopOnlyInstr, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
              cases sz <;> cases op
              all_goals (
                first
                | (cases dst <;> (simp only [execMemInstr, execUnifiedInstr, h.reg, hGet32]; exact ih di.nextPc _ _ hNext3 (h.withFlags _)))
                | (have hne : dst ≠ .rsp := by simp at hp; exact hp
                   cases dst <;> first | exact absurd rfl hne | (simp only [execMemInstr, execUnifiedInstr, setReg32, h.reg, hGet32]; exact ih di.nextPc _ _ hNext3 ((h.setReg64_both _ _ hne).withFlags _))))
          | _ => rw [hins] at hp; cases hp

/-- **Direct Unmodified `X86_64MemSem.execX86MemAbiWithStack` Refinement for `onix_mesh_drop_fsm`**:
    For `meshX86Bytes` (zero `sub rsp` frame), unmodified `X86_64MemSem.execX86MemAbiWithStack`
    returns the EXACT same post-state as `execUnifiedMemAbi`, refining `dropTransition` and
    `onixMeshDropMemProg` directly on the upstream `X86_64MemSem` evaluator! -/
theorem onix_mesh_drop_x86_execMemAbi_refines_model
    (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
    (fuel : Nat) (hFuel : 160 ≤ fuel) (hRsp : 16 ≤ init.rsp0.toNat) :
    ∃ (post : MemAbiPostState) (peakStack : Nat),
      execX86MemAbiWithStack meshX86Bytes writable fuel stackMem0 init = some (post, peakStack) ∧
      post.rax = BitVec.ofInt 64 (dropTransition init.rdi.toInt init.rsi.toInt) ∧
      post.rax = (NobleMemSem.evalMemProgram onixMeshDropMemProg [init.rdi, init.rsi] init.mem0).retVal ∧
      post.mem = init.mem0 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  obtain ⟨post, hU, hDrop, hAst, hRbx, hRbp, hR12, hR13, hR14, hR15, hRspOut, hRet, hMem⟩ :=
    onix_mesh_drop_x86_refines_model init stackMem0 writable fuel hFuel hRsp
  obtain ⟨prog, hDec, _, _⟩ := decode_of_verifyFleetImage fleet_five_images_decode_and_cfg_verified.1
  have hLoopEq :
      execMemLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack writable stackMem0 init) =
        some post := by
    unfold execUnifiedMemAbi at hU
    rw [hDec] at hU
    rw [← hU]
    have hNP := mesh_no_push_after_3
    rw [hDec] at hNP
    unfold checkMeshNoPushAfter3 at hNP
    simp only [Bool.and_eq_true] at hNP
    rcases hNP with ⟨⟨h0, h1⟩, hAll⟩
    cases hf0 : findInstr prog 0 with
    | none => rw [hf0] at h0; cases h0
    | some di0 =>
        rw [hf0] at h0; simp only [Bool.and_eq_true, beq_iff_eq] at h0
        cases hf1 : findInstr prog 1 with
        | none => rw [hf1] at h1; cases h1
        | some di1 =>
            rw [hf1] at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
            have hFuel2 : fuel = (fuel - 2) + 1 + 1 := by omega
            rw [hFuel2]
            let st0 := initMemStateFromAbiWithStack writable stackMem0 init
            let stM1 : MemState :=
              { st0 with rsp := init.rsp0 - 8#64,
                         stackMem := writeU64 stackMem0 (init.rsp0 - 8#64) init.rbx0, stack := [0#64] }
            let stM2 : MemState :=
              { stM1 with rsp := init.rsp0 - 8#64 - 8#64,
                          stackMem := writeU64 stM1.stackMem (init.rsp0 - 8#64 - 8#64) init.r12_0, stack := [0#64, 0#64] }
            let stU1 : MemState :=
              { st0 with rsp := init.rsp0 - 8#64,
                         stackMem := writeU64 stackMem0 (init.rsp0 - 8#64) init.rbx0, stackAlloc := 8 }
            let stU2 : MemState :=
              { stU1 with rsp := init.rsp0 - 8#64 - 8#64,
                          stackMem := writeU64 stU1.stackMem (init.rsp0 - 8#64 - 8#64) init.r12_0, stackAlloc := 16 }
            have hM : execMemLoop ((fuel - 2) + 1 + 1) prog 0 init.retAddr st0 =
                execMemLoop (fuel - 2) prog 3 init.retAddr stM2 := by
              conv => lhs; unfold execMemLoop
              rw [hf0]; dsimp only; rw [h0.2, h0.1]
              simp only [execMemInstr, st0, initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
                getReg64, List.length_nil, show Nat.ble 64 0 = false by decide]
              conv => lhs; unfold execMemLoop
              rw [hf1]; dsimp only; rw [h1.2, h1.1]
              simp only [execMemInstr, stM1, stM2, getReg64, List.length_cons, List.length_nil,
                show Nat.ble 64 (0 + 1) = false by decide]
              rfl
            have hU' : execUnifiedLoop ((fuel - 2) + 1 + 1) prog 0 init.retAddr st0 =
                execUnifiedLoop (fuel - 2) prog 3 init.retAddr stU2 := by
              conv => lhs; unfold execUnifiedLoop
              rw [hf0]; dsimp only; rw [h0.2, h0.1]
              simp only [execUnifiedInstr, st0, initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
                getReg64, List.isEmpty_nil, Bool.not_false, Bool.and_self,
                show Nat.ble (0 + 8) 4096 = true by decide, ↓reduceIte]
              conv => lhs; unfold execUnifiedLoop
              rw [hf1]; dsimp only; rw [h1.2, h1.1]
              simp only [execUnifiedInstr, stU1, stU2, getReg64, List.isEmpty_nil, Bool.not_false, Bool.and_self,
                show Nat.ble (8 + 8) 4096 = true by decide, ↓reduceIte]
              rfl
            change execMemLoop ((fuel - 2) + 1 + 1) prog 0 init.retAddr st0 =
              execUnifiedLoop ((fuel - 2) + 1 + 1) prog 0 init.retAddr st0
            rw [hM, hU']
            exact execMemLoop_eq_execUnifiedLoop_after3 prog hAll init.retAddr (fuel - 2) 3 stM2 stU2 (by decide)
              ⟨fun r => by cases r <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMap :
      (execX86MemAbiWithStack meshX86Bytes writable fuel stackMem0 init).map Prod.fst = some post := by
    rw [X86_64MemSem.execX86MemAbiWithStack_eq_loop meshX86Bytes prog writable fuel stackMem0 init _ hDec rfl,
        X86_64MemSem.execMemLoopWithPeakAux_fst_eq_execMemLoop, hLoopEq]
  cases hEx : execX86MemAbiWithStack meshX86Bytes writable fuel stackMem0 init with
  | none => rw [hEx] at hMap; cases hMap
  | some pk =>
      rw [hEx] at hMap
      injection hMap with hFst
      subst hFst
      exact ⟨pk.1, pk.2, rfl, hDrop, hAst, hMem, hRbx, hRbp, hR12, hR13, hR14, hR15, hRspOut, hRet⟩

/-- **End-to-End Composed FSM DAG Acyclicity Directly on `meshX86Bytes`**! -/
theorem onix_mesh_drop_x86_strictly_increasing
    (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
    (fuel : Nat) (hFuel : 160 ≤ fuel) (hRsp : 16 ≤ init.rsp0.toNat)
    {post : MemAbiPostState}
    (hExec : execUnifiedMemAbi meshX86Bytes writable fuel init stackMem0 = some post)
    (hAllow : post.rax = 1#64) :
    init.rdi.toInt < init.rsi.toInt := by
  obtain ⟨post', hEx', hDrop, _⟩ := onix_mesh_drop_x86_refines_model init stackMem0 writable fuel hFuel hRsp
  rw [hEx'] at hExec; cases hExec
  rw [hAllow] at hDrop
  have h1 : dropTransition init.rdi.toInt init.rsi.toInt = 1 := by
    rcases drop_transition_range_binary init.rdi.toInt init.rsi.toInt with h0 | h1
    · rw [h0] at hDrop; exact absurd hDrop (by decide)
    · exact h1
  exact drop_transition_strictly_increasing _ _ h1

/-- **End-to-End Composed Terminal-State Absorption Directly on `meshX86Bytes`**! -/
theorem onix_mesh_drop_x86_terminal_absorbing
    (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
    (fuel : Nat) (hFuel : 160 ≤ fuel) (hRsp : 16 ≤ init.rsp0.toNat)
    (hTerm : init.rdi.toInt = 3 ∨ init.rdi.toInt = 4 ∨ init.rdi.toInt = 5) :
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi meshX86Bytes writable fuel init stackMem0 = some post ∧
      post.rax = 0#64 := by
  obtain ⟨post, hEx, hDrop, _⟩ := onix_mesh_drop_x86_refines_model init stackMem0 writable fuel hFuel hRsp
  rw [drop_transition_terminal_states_absorbing _ _ hTerm] at hDrop
  exact ⟨post, hEx, hDrop⟩
/-! ============================================================================
    SECTION 5: Kernel 2 — `rising_tide_promotion_gate` (`risingTideX86Bytes`, 246 B, 63 insns)
    ============================================================================ -/

private theorem rt_epilogue_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (h228 : checkStraightBlock prog 228 245 rt_bb_228 = true)
    (h245 : checkCtrlAt prog 245 246 .ret = true)
    (hf : 10 ≤ fuel)
    (hRsp : st.rsp = init.rsp0 - 64#64) (hAlloc : st.stackAlloc = 64)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 228 retAddr st = some post ∧
      post.rax = st.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ post.mem = st.mem := by
  have hSplit : rt_bb_228 = [.movRR .w64 .rax .r8] ++ epilogue6 (BitVec.ofNat 64 16) := rfl
  obtain ⟨st', hEp, hax, hbx, hbp, h12, h13, h14, h15, hsp, hal, hsk, hdi, hfl, hm⟩ :=
    execEpilogue6_ok (st := { st with rax := st.r8 }) (init := init) (frame := 16)
      (by decide) hRsp hAlloc hStk hDirty hFault hSaved
  have hS : execStraight rt_bb_228 st = some st' := by
    rw [hSplit, execStraight_append]; exact hEp
  apply execUnifiedLoop_via_block h228 hS (by simp [rt_bb_228]; omega)
  have hf1 : fuel - rt_bb_228.length = (fuel - 9) + 1 := by simp [rt_bb_228]; omega
  rw [hf1, execUnifiedLoop_ret h245 hdi hsk hal hfl]
  exact ⟨_, rfl, hax, hbx, hbp, h12, h13, h14, h15, by rw [hsp], rfl, hm⟩

/-- **Universal x86-64 Machine-Byte Refinement for `rising_tide_promotion_gate` (`rising_tide_gate_x86_refines_model`)**:
    For ALL 6 arbitrary 64-bit System V arguments `(req, ver, sub, stale, nc, ov)`, ALL initial
    callee-saved GPRs, ALL `mem0`, ALL `stackMem0`, and ANY `rsp0` disjoint from `readable`/`writable`:
    executing the verbatim `246 B` (`63`-instruction) `risingTideX86Bytes` halts cleanly within
    `64` steps with `post.rax = BitVec.ofInt 64 (evalPromotionGate ⟨req, ver, sub, stale, nc, ov⟩)`
    (`= (evalMemProgram risingTideGateMemProg ... mem0).retVal`), preserves all 6 callee-saved GPRs,
    restores `rsp = rsp0 + 8#64`, and leaves `mem0` untouched! -/
theorem rising_tide_gate_x86_refines_model
    (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
    (fuel : Nat) (hFuel : 64 ≤ fuel)
    (hRdDisj : StackDisjointFromRanges init.rsp0 64 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 64 writable) :
    let inp : PromotionGateInput :=
      ⟨UInt64.ofBitVec init.rdi, UInt64.ofBitVec init.rsi, UInt64.ofBitVec init.rdx,
       UInt64.ofBitVec init.rcx, UInt64.ofBitVec init.r8_0,  UInt64.ofBitVec init.r9_0⟩
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi risingTideX86Bytes writable fuel init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (evalPromotionGate inp) ∧
      post.rax = (NobleMemSem.evalMemProgram risingTideGateMemProg
        [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.mem = init.mem0 := by
  intro inp
  obtain ⟨prog, hDec, _, hCfg⟩ := decode_of_verifyFleetImage fleet_five_images_decode_and_cfg_verified.2.1
  simp only [rtCfgCheck, Bool.and_eq_true] at hCfg
  rcases hCfg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h73⟩, h79⟩, h83⟩, h89⟩, h96⟩, h101⟩, h105⟩, h111⟩, h118⟩, h123⟩, h127⟩, h133⟩, h136⟩, h141⟩, h146⟩, h152⟩, h159⟩, h164⟩, h168⟩, h174⟩, h181⟩, h186⟩, h195⟩, h201⟩, h204⟩, h209⟩, h216⟩, h221⟩, h228⟩, h245⟩
  unfold execUnifiedMemAbi; rw [hDec]
  have hRsp : 64 ≤ init.rsp0.toNat := hRdDisj.1
  have hr := init.rsp0.isLt
  -- Split `rt_bb_0` = `prologue6 16 ++ rest`
  have hSplit0 : rt_bb_0 = prologue6 (BitVec.ofNat 64 16) ++ [
      .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rcx,
      .movRR .w64 .r14 .rsi, .movRR .w64 .r15 .rdx, .movRR .w64 .r10 .r8,
      .movRR .w64 .r11 .r9, .movRR .w64 .r9 .rdi, .movImm .w64 .r8 0xffffffffffffffff#64,
      .aluRI .w64 .cmp .r10 1#64, .setcc .be (.lo .rax), .movzx8 .rbx (.lo .rax),
      .aluRI .w64 .cmp .r11 1#64, .setcc .be (.lo .rax), .movzx8 .r12 (.lo .rax),
      .movRR .w64 .r13 .rbx, .aluRR .w64 .and .r13 .r12, .testRR .w64 .r13 .r13 ] := rfl
  obtain ⟨sP, hEP, hpdi, hpsi, hpdx, hpcx, hpr8, hpr9, hprsp0, hprbp, hprsp, hpalloc, hpstk, hpdirty, hpfault, hpmem, hprd, hpwr, hpSaved⟩ :=
    execPrologue6_ok writable stackMem0 init 16 (by decide) hRsp
  have hSpillAddr : sP.rbp + 0xfffffffffffffff8#64 = init.rsp0 - 56#64 := by
    rw [hprbp]
    have h1 : (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) := rfl
    rw [h1, bv64_add_neg_disp _ 8 (by decide), bv64_sub_sub_nat init.rsp0 48 8 (by decide)]
  have hWrStale : writeMem64Checked sP (sP.rbp + 0xfffffffffffffff8#64) init.rcx =
      { sP with stackMem := writeU64 sP.stackMem (init.rsp0 - 56#64) init.rcx } := by
    rw [hSpillAddr, ← hprsp0]
    exact writeMem64Checked_stack init.rcx (stackBytes := 64) (k := 56) (by decide) (by decide)
      (by rw [hprsp, hprsp0]) hpalloc (by rw [hprsp0, hpwr]; exact hWrDisj) (by decide) (by decide)
  have hS0 : ∃ s0, execStraight rt_bb_0 (initMemStateFromAbiWithStack writable stackMem0 init) = some s0 ∧
      s0.r9 = init.rdi ∧ s0.r14 = init.rsi ∧ s0.r15 = init.rdx ∧ s0.r10 = init.r8_0 ∧ s0.r11 = init.r9_0 ∧
      s0.rbp = init.rsp0 - 48#64 ∧ s0.rsp = init.rsp0 - 64#64 ∧ s0.rsp0 = init.rsp0 ∧
      s0.stackAlloc = 64 ∧ s0.stack = [] ∧ s0.rspDirty = false ∧ s0.fault = false ∧
      s0.mem = init.mem0 ∧ s0.readable = init.readable ∧ s0.writable = writable ∧
      evalCond .e s0.flags = some (!(BitVec.ule init.r8_0 1#64 && BitVec.ule init.r9_0 1#64)) ∧
      SavedRegs6 init.rsp0 s0.stackMem init ∧
      readU64 s0.stackMem (init.rsp0 - 56#64) = init.rcx := by
    rw [hSplit0, execStraight_append, hEP]
    unfold execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, setReg64, setReg8, getReg8, aluEval,
      hpcx, hWrStale]
    simp only [hpdi, hpsi, hpdx, hpr8, hpr9, hprsp0, hprbp, hprsp, hpalloc, hpstk, hpdirty, hpfault,
      hpmem, hprd, hpwr, bv64_subFlags_eq_be, bv64_setcc_movzx_lo, bv64_cond_and, bv64_testSelf_e,
      bv64_cond_eq_zero]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [bv64_testSelf_e]; cases BitVec.ule init.r8_0 1#64 <;> cases BitVec.ule init.r9_0 1#64 <;> rfl, ?_, ?_⟩
    · exact hpSaved.writeSpill (by decide) (by omega) (by decide)
    · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s0, hE0, h0r9, h0r14, h0r15, h0r10, h0r11, h0rbp, h0rsp, h0rsp0, h0alloc, h0stk, h0dirty, h0fault,
          h0mem, h0rd, h0wr, h0fl, h0Saved, h0Stale⟩ := hS0
  -- Helper from PC 216 (`jmp 228` -> epilogue -> ret)
  have hFrom216 : ∀ (f' : Nat) (s' : MemState), 12 ≤ f' →
      s'.rsp = init.rsp0 - 64#64 → s'.stackAlloc = 64 → s'.stack = [] →
      s'.rspDirty = false → s'.fault = false → s'.mem = init.mem0 →
      SavedRegs6 init.rsp0 s'.stackMem init →
      ∃ post, execUnifiedLoop f' prog 216 init.retAddr s' = some post ∧
        post.rax = s'.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧ post.mem = init.mem0 := by
    intro f' s' hf' hsp hal hsk hdi hfl hm hSv
    have hf1 : f' = (f' - 1) + 1 := by omega
    rw [hf1, execUnifiedLoop_jmp h216]
    have hE := rt_epilogue_ok (retAddr := init.retAddr) (fuel := f' - 1) h228 h245 (by omega) hsp hal hsk hdi hfl hSv
    simpa [hm] using hE
  -- AST equality from `FleetStoreWorldRefineProof`
  have hAst := (rising_tide_gate_nssa_refines_model
    (UInt64.ofBitVec init.rdi) (UInt64.ofBitVec init.rsi) (UInt64.ofBitVec init.rdx)
    (UInt64.ofBitVec init.rcx) (UInt64.ofBitVec init.r8_0) (UInt64.ofBitVec init.r9_0) init.mem0).1
  have hUle1 : ∀ x : BitVec 64, BitVec.ule x 1#64 = decide (UInt64.ofBitVec x ≤ 1) := fun x => by
    simp [BitVec.ule, UInt64.le_iff_toBitVec_le, BitVec.le_def]
  have hEqBv : ∀ (x y : BitVec 64), (x = y) ↔ (UInt64.ofBitVec x = UInt64.ofBitVec y) := fun x y => by
    constructor
    · intro h; subst h; rfl
    · intro h; exact congrArg UInt64.toBitVec h
  -- Step through `rt_bb_0`
  suffices hGoal : ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack writable stackMem0 init) = some post ∧
      post.rax = BitVec.ofInt 64 (evalPromotionGate inp) ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧ post.mem = init.mem0 by
    obtain ⟨post, hEx, hEval, hRest⟩ := hGoal
    exact ⟨post, hEx, hEval, hEval.trans hAst.symm, hRest⟩
  apply execUnifiedLoop_via_block h0 hE0 (by simp [rt_bb_0]; omega)
  have hf0 : fuel - rt_bb_0.length = (fuel - 25) + 1 := by simp [rt_bb_0]; omega
  rw [hf0]
  unfold evalPromotionGate
  dsimp only [inp]
  by_cases hBool : UInt64.ofBitVec init.r8_0 ≤ 1 ∧ UInt64.ofBitVec init.r9_0 ≤ 1
  · have hF0 : evalCond .e s0.flags = some false := by
      rw [h0fl, hUle1, hUle1, decide_eq_true hBool.1, decide_eq_true hBool.2]; rfl
    rw [execUnifiedLoop_jcc_false h73 hF0]
    simp only [show ¬(¬(UInt64.ofBitVec init.r8_0 ≤ 1 ∧ UInt64.ofBitVec init.r9_0 ≤ 1)) by simp [hBool], ↓reduceIte]
    -- PC 79: `cmp r10, 0; je 101` (empty_non_claims)
    apply execUnifiedLoop_via_block h79 (st' := { s0 with flags := X86_64MemSem.subFlags init.r8_0 0#64 })
      (by unfold rt_bb_79; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h0r10]) (by simp [rt_bb_79]; omega)
    have hf1 : fuel - 25 - rt_bb_79.length = (fuel - 27) + 1 := by simp [rt_bb_79]; omega
    rw [hf1]
    by_cases hnc : init.r8_0 = 0#64
    · rw [execUnifiedLoop_jcc_true h83 (by simp [bv64_subFlags_eq_e, hnc])]
      simp only [show ¬(UInt64.ofBitVec init.r8_0 ≠ 0) by rw [hnc]; decide, ↓reduceIte]
      -- PC 101: `cmp r15, 0; je 123` (substituted_mask)
      apply execUnifiedLoop_via_block h101 (st' := { s0 with flags := X86_64MemSem.subFlags init.rdx 0#64 })
        (by unfold rt_bb_101; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h0r15]) (by simp [rt_bb_101]; omega)
      have hf2 : fuel - 27 - rt_bb_101.length = (fuel - 29) + 1 := by simp [rt_bb_101]; omega
      rw [hf2]
      by_cases hsub : init.rdx = 0#64
      · rw [execUnifiedLoop_jcc_true h105 (by simp [bv64_subFlags_eq_e, hsub])]
        simp only [show ¬(UInt64.ofBitVec init.rdx ≠ 0) by rw [hsub]; decide, ↓reduceIte]
        -- PC 123: `cmp r11, 1; jne 141` (hardware_override)
        apply execUnifiedLoop_via_block h123 (st' := { s0 with flags := X86_64MemSem.subFlags init.r9_0 1#64 })
          (by unfold rt_bb_123; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h0r11]) (by simp [rt_bb_123]; omega)
        have hf3 : fuel - 29 - rt_bb_123.length = (fuel - 31) + 1 := by simp [rt_bb_123]; omega
        rw [hf3]
        by_cases hov : init.r9_0 = 1#64
        · rw [execUnifiedLoop_jcc_false h127 (by rw [bv64_subFlags_eq_ne, hov]; rfl)]
          simp only [show UInt64.ofBitVec init.r9_0 = 1 by rw [hov]; rfl, ↓reduceIte]
          apply execUnifiedLoop_via_block h133 (st' := { s0 with r8 := 0#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
            (by unfold rt_bb_133 execStraight; rfl) (by simp [rt_bb_133]; omega)
          have hf4 : fuel - 31 - rt_bb_133.length = (fuel - 33) + 1 := by simp [rt_bb_133]; omega
          rw [hf4, execUnifiedLoop_jmp h136]
          exact hFrom216 (fuel - 33) { s0 with r8 := 0#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } } (by omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
        · rw [execUnifiedLoop_jcc_true h127 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hov]; rfl)]
          simp only [show ¬(UInt64.ofBitVec init.r9_0 = 1) by intro h; exact hov ((hEqBv _ 1#64).mpr h), ↓reduceIte]
          -- PC 141: `cmp [rbp-8], 0; je 164` (stale_mask)
          have hRdStale : readMem64Checked { s0 with flags := X86_64MemSem.subFlags init.r9_0 1#64 }
              (s0.rbp + 0xfffffffffffffff8#64) = (init.rcx, { s0 with flags := X86_64MemSem.subFlags init.r9_0 1#64 }) := by
            have hA : s0.rbp + 0xfffffffffffffff8#64 = s0.rsp0 - BitVec.ofNat 64 56 := by
              rw [h0rbp, h0rsp0]; exact hprbp ▸ hSpillAddr
            rw [hA]
            have hR := readMem64Checked_stack (st := { s0 with flags := X86_64MemSem.subFlags init.r9_0 1#64 })
              (stackBytes := 64) (k := 56) (by decide) (by decide)
              (by dsimp only; rw [h0rsp, h0rsp0]) h0alloc
              (by dsimp only; rw [h0rsp0, h0rd]; exact hRdDisj)
              (by dsimp only; rw [h0rsp0, h0wr]; exact hWrDisj) (by decide) (by decide)
            rw [hR]
            dsimp only
            rw [h0rsp0, h0Stale]
          apply execUnifiedLoop_via_block h141 (st' := { s0 with flags := X86_64MemSem.subFlags init.rcx 0#64 })
            (by unfold rt_bb_141; simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, aluEval, hRdStale]) (by simp [rt_bb_141]; omega)
          have hf4 : fuel - 31 - rt_bb_141.length = (fuel - 33) + 1 := by simp [rt_bb_141]; omega
          rw [hf4]
          by_cases hst : init.rcx = 0#64
          · rw [execUnifiedLoop_jcc_true h146 (by simp [bv64_subFlags_eq_e, hst])]
            simp only [show ¬(UInt64.ofBitVec init.rcx ≠ 0) by rw [hst]; decide, ↓reduceIte]
            -- PC 164: `cmp r9, 0; jne 186` (required_mask)
            apply execUnifiedLoop_via_block h164 (st' := { s0 with flags := X86_64MemSem.subFlags init.rdi 0#64 })
              (by unfold rt_bb_164; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h0r9]) (by simp [rt_bb_164]; omega)
            have hf5 : fuel - 33 - rt_bb_164.length = (fuel - 35) + 1 := by simp [rt_bb_164]; omega
            rw [hf5]
            by_cases hreq : init.rdi = 0#64
            · rw [execUnifiedLoop_jcc_false h168 (by simp [bv64_subFlags_eq_ne, hreq])]
              simp only [show UInt64.ofBitVec init.rdi = 0 by rw [hreq]; rfl, ↓reduceIte]
              apply execUnifiedLoop_via_block h174 (st' := { s0 with r8 := 0xfffffffffffffffb#64, flags := X86_64MemSem.subFlags init.rdi 0#64 })
                (by unfold rt_bb_174 execStraight; rfl) (by simp [rt_bb_174]; omega)
              have hf6 : fuel - 35 - rt_bb_174.length = (fuel - 37) + 1 := by simp [rt_bb_174]; omega
              rw [hf6, execUnifiedLoop_jmp h181]
              exact hFrom216 (fuel - 37) { s0 with r8 := 0xfffffffffffffffb#64, flags := X86_64MemSem.subFlags init.rdi 0#64 } (by omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
            · rw [execUnifiedLoop_jcc_true h168 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hreq])]
              simp only [show ¬(UInt64.ofBitVec init.rdi = 0) by intro h; exact hreq ((hEqBv _ 0#64).mpr h), ↓reduceIte]
              -- PC 186: `(ver &&& req) == req`
              apply execUnifiedLoop_via_block h186
                (st' := { s0 with r10 := init.rsi &&& init.rdi, flags := X86_64MemSem.subFlags (init.rsi &&& init.rdi) init.rdi })
                (by unfold rt_bb_186; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, h0r14, h0r9]) (by simp [rt_bb_186]; omega)
              have hf6 : fuel - 35 - rt_bb_186.length = (fuel - 39) + 1 := by simp [rt_bb_186]; omega
              rw [hf6]
              by_cases hcov : (init.rsi &&& init.rdi) = init.rdi
              · rw [execUnifiedLoop_jcc_false h195 (by rw [bv64_subFlags_eq_ne, hcov]; simp)]
                have hcovU : (UInt64.ofBitVec init.rsi &&& UInt64.ofBitVec init.rdi) = UInt64.ofBitVec init.rdi :=
                  (hEqBv (init.rsi &&& init.rdi) init.rdi).mp hcov
                simp only [hcovU, ne_eq, not_true_eq_false, ↓reduceIte]
                apply execUnifiedLoop_via_block h201 (st' := { s0 with r10 := init.rsi &&& init.rdi, r8 := 0#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
                  (by unfold rt_bb_201 execStraight; rfl) (by simp [rt_bb_201]; omega)
                have hf7 : fuel - 39 - rt_bb_201.length = (fuel - 41) + 1 := by simp [rt_bb_201]; omega
                rw [hf7, execUnifiedLoop_jmp h204]
                exact hFrom216 (fuel - 41) { s0 with r10 := init.rsi &&& init.rdi, r8 := 0#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } } (by omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
              · rw [execUnifiedLoop_jcc_true h195 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hcov]; rfl)]
                have hcovU : ¬((UInt64.ofBitVec init.rsi &&& UInt64.ofBitVec init.rdi) = UInt64.ofBitVec init.rdi) :=
                  fun h => hcov ((hEqBv (init.rsi &&& init.rdi) init.rdi).mpr h)
                simp only [ne_eq, hcovU, not_false_eq_true, ↓reduceIte]
                apply execUnifiedLoop_via_block h209 (st' := { s0 with r10 := init.rsi &&& init.rdi, r8 := 0xffffffffffffffff#64, flags := X86_64MemSem.subFlags (init.rsi &&& init.rdi) init.rdi })
                  (by unfold rt_bb_209 execStraight; rfl) (by simp [rt_bb_209]; omega)
                exact hFrom216 (fuel - 39 - rt_bb_209.length) { s0 with r10 := init.rsi &&& init.rdi, r8 := 0xffffffffffffffff#64, flags := X86_64MemSem.subFlags (init.rsi &&& init.rdi) init.rdi } (by simp [rt_bb_209]; omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
          · rw [execUnifiedLoop_jcc_false h146 (by simp [bv64_subFlags_eq_e, beq_false_of_ne hst])]
            have hstU : UInt64.ofBitVec init.rcx ≠ 0 := fun h => hst ((hEqBv _ 0#64).mpr h)
            rw [if_pos hstU]
            apply execUnifiedLoop_via_block h152 (st' := { s0 with r8 := 0xfffffffffffffffd#64, flags := X86_64MemSem.subFlags init.rcx 0#64 })
              (by unfold rt_bb_152 execStraight; rfl) (by simp [rt_bb_152]; omega)
            have hf5 : fuel - 33 - rt_bb_152.length = (fuel - 35) + 1 := by simp [rt_bb_152]; omega
            rw [hf5, execUnifiedLoop_jmp h159]
            exact hFrom216 (fuel - 35) { s0 with r8 := 0xfffffffffffffffd#64, flags := X86_64MemSem.subFlags init.rcx 0#64 } (by omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
      · rw [execUnifiedLoop_jcc_false h105 (by simp [bv64_subFlags_eq_e, beq_false_of_ne hsub])]
        have hsubU : UInt64.ofBitVec init.rdx ≠ 0 := fun h => hsub ((hEqBv _ 0#64).mpr h)
        rw [if_pos hsubU]
        apply execUnifiedLoop_via_block h111 (st' := { s0 with r8 := 0xfffffffffffffffe#64, flags := X86_64MemSem.subFlags init.rdx 0#64 })
          (by unfold rt_bb_111 execStraight; rfl) (by simp [rt_bb_111]; omega)
        have hf3 : fuel - 29 - rt_bb_111.length = (fuel - 31) + 1 := by simp [rt_bb_111]; omega
        rw [hf3, execUnifiedLoop_jmp h118]
        exact hFrom216 (fuel - 31) { s0 with r8 := 0xfffffffffffffffe#64, flags := X86_64MemSem.subFlags init.rdx 0#64 } (by omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
    · rw [execUnifiedLoop_jcc_false h83 (by simp [bv64_subFlags_eq_e, beq_false_of_ne hnc])]
      have hncU : UInt64.ofBitVec init.r8_0 ≠ 0 := fun h => hnc ((hEqBv _ 0#64).mpr h)
      rw [if_pos hncU]
      apply execUnifiedLoop_via_block h89 (st' := { s0 with r8 := 0xfffffffffffffffc#64, flags := X86_64MemSem.subFlags init.r8_0 0#64 })
        (by unfold rt_bb_89 execStraight; rfl) (by simp [rt_bb_89]; omega)
      have hf2 : fuel - 27 - rt_bb_89.length = (fuel - 29) + 1 := by simp [rt_bb_89]; omega
      rw [hf2, execUnifiedLoop_jmp h96]
      exact hFrom216 (fuel - 29) { s0 with r8 := 0xfffffffffffffffc#64, flags := X86_64MemSem.subFlags init.r8_0 0#64 } (by omega) h0rsp h0alloc h0stk h0dirty h0fault h0mem h0Saved
  · have hF0 : evalCond .e s0.flags = some true := by
      rw [h0fl, hUle1, hUle1]
      by_cases h1 : UInt64.ofBitVec init.r8_0 ≤ 1
      · have h2 : ¬(UInt64.ofBitVec init.r9_0 ≤ 1) := fun h2 => hBool ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    rw [execUnifiedLoop_jcc_true h73 hF0]
    simp only [hBool, not_false_eq_true, ↓reduceIte]
    apply execUnifiedLoop_via_block h221 (st' := { s0 with r8 := 0xfffffffffffffffa#64 })
      (by unfold rt_bb_221 execStraight; rfl) (by simp [rt_bb_221]; omega)
    have hE := rt_epilogue_ok (retAddr := init.retAddr) (fuel := fuel - 25 - rt_bb_221.length)
      (st := { s0 with r8 := 0xfffffffffffffffa#64 }) h228 h245 (by simp [rt_bb_221]; omega) h0rsp h0alloc h0stk h0dirty h0fault h0Saved
    simpa [h0mem] using hE

/-- **Anti-Substitution Law Directly on `risingTideX86Bytes`**:
    Any nonzero `substituted_mask` (`init.rdx ≠ 0#64`) is ALWAYS denied (`post.rax ≠ 0#64`). -/
theorem rising_tide_gate_x86_substitution_always_denied
    (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
    (fuel : Nat) (hFuel : 64 ≤ fuel)
    (hRdDisj : StackDisjointFromRanges init.rsp0 64 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 64 writable)
    (hSub : init.rdx ≠ 0#64) :
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi risingTideX86Bytes writable fuel init stackMem0 = some post ∧
      post.rax ≠ 0#64 := by
  obtain ⟨post, hEx, hEval, _⟩ := rising_tide_gate_x86_refines_model init stackMem0 writable fuel hFuel hRdDisj hWrDisj
  refine ⟨post, hEx, ?_⟩
  rw [hEval]
  have hSubU : UInt64.ofBitVec init.rdx ≠ 0 := fun h => hSub (congrArg UInt64.toBitVec h)
  have hNeg : evalPromotionGate ⟨UInt64.ofBitVec init.rdi, UInt64.ofBitVec init.rsi, UInt64.ofBitVec init.rdx,
     UInt64.ofBitVec init.rcx, UInt64.ofBitVec init.r8_0, UInt64.ofBitVec init.r9_0⟩ ≠ 0 := by
    unfold evalPromotionGate
    simp only [hSubU, ↓reduceIte]
    split
    · omega
    · split <;> omega
  intro h0
  have hInt := congrArg BitVec.toInt h0
  rw [BitVec.toInt_ofInt] at hInt
  have hLo : -10 ≤ evalPromotionGate ⟨UInt64.ofBitVec init.rdi, UInt64.ofBitVec init.rsi, UInt64.ofBitVec init.rdx,
     UInt64.ofBitVec init.rcx, UInt64.ofBitVec init.r8_0, UInt64.ofBitVec init.r9_0⟩ := by
    unfold evalPromotionGate; repeat (first | split | omega)
  have hHi : evalPromotionGate ⟨UInt64.ofBitVec init.rdi, UInt64.ofBitVec init.rsi, UInt64.ofBitVec init.rdx,
     UInt64.ofBitVec init.rcx, UInt64.ofBitVec init.r8_0, UInt64.ofBitVec init.r9_0⟩ ≤ 0 := by
    unfold evalPromotionGate; repeat (first | split | omega)
  have hbm : Int.bmod (evalPromotionGate ⟨UInt64.ofBitVec init.rdi, UInt64.ofBitVec init.rsi, UInt64.ofBitVec init.rdx,
     UInt64.ofBitVec init.rcx, UInt64.ofBitVec init.r8_0, UInt64.ofBitVec init.r9_0⟩) (2 ^ 64) =
      evalPromotionGate ⟨UInt64.ofBitVec init.rdi, UInt64.ofBitVec init.rsi, UInt64.ofBitVec init.rdx,
     UInt64.ofBitVec init.rcx, UInt64.ofBitVec init.r8_0, UInt64.ofBitVec init.r9_0⟩ := by
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hbm] at hInt; exact hNeg hInt

/-! ============================================================================
    SECTION 6: Kernel 3 — `onixos_rescue_guard` (`rescueGuardX86Bytes`, 363 B, 104 insns)
    ============================================================================ -/

private theorem rg_epilogue_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (h330 : checkStraightBlock prog 330 362 rg_bb_330 = true)
    (h362 : checkCtrlAt prog 362 363 .ret = true)
    (hf : 16 ≤ fuel)
    (hRsp : st.rsp = init.rsp0 - 96#64) (hAlloc : st.stackAlloc = 96)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hAudNW : st.rsi.toNat + 32 ≤ 2 ^ 64)
    (hAudWr : ∀ d : Nat, d ≤ 24 → inAnyRangeSpanB (st.rsi + BitVec.ofNat 64 d) 8 st.writable = true)
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 330 retAddr st = some post ∧
      post.rax = st.r8 ∧
      readU64 post.mem st.rsi = st.r8 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  have hSplit : rg_bb_330 = [
      .store .w64 { base := some .rsi, index := none, disp := none } .r8,
      .store .w64 { base := some .rsi, index := none, disp := some 8#64 } .r9,
      .store .w64 { base := some .rsi, index := none, disp := some 16#64 } .r11,
      .store .w64 { base := some .rsi, index := none, disp := some 24#64 } .rbx,
      .movRR .w64 .rax .r8 ] ++ epilogue6 (BitVec.ofNat 64 48) := rfl
  have hW0 : inAnyRangeSpanB st.rsi 8 st.writable = true := by
    have := hAudWr 0 (by decide); rwa [BitVec.add_zero] at this
  have hW1 := hAudWr 8 (by decide)
  have hW2 := hAudWr 16 (by decide)
  have hW3 := hAudWr 24 (by decide)
  let m1 := writeU64 st.mem st.rsi st.r8
  let m2 := writeU64 m1 (st.rsi + 8#64) st.r9
  let m3 := writeU64 m2 (st.rsi + 16#64) st.r11
  let m4 := writeU64 m3 (st.rsi + 24#64) st.rbx
  have hStPre : execStraight [
      .store .w64 { base := some .rsi, index := none, disp := none } .r8,
      .store .w64 { base := some .rsi, index := none, disp := some 8#64 } .r9,
      .store .w64 { base := some .rsi, index := none, disp := some 16#64 } .r11,
      .store .w64 { base := some .rsi, index := none, disp := some 24#64 } .rbx,
      .movRR .w64 .rax .r8 ] st = some { st with mem := m4, rax := st.r8 } := by
    unfold execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64]
    rw [writeMem64Checked_caller (st := st) hW0]
    dsimp only
    rw [writeMem64Checked_caller (st := { st with mem := m1 }) hW1]
    dsimp only
    rw [writeMem64Checked_caller (st := { st with mem := m2 }) hW2]
    dsimp only
    rw [writeMem64Checked_caller (st := { st with mem := m3 }) hW3]
  obtain ⟨st', hEp, hax, hbx, hbp, h12, h13, h14, h15, hsp, hal, hsk, hdi, hfl, hm⟩ :=
    execEpilogue6_ok (st := { st with mem := m4, rax := st.r8 }) (init := init) (frame := 48)
      (by decide) hRsp hAlloc hStk hDirty hFault hSaved
  have hS : execStraight rg_bb_330 st = some st' := by
    rw [hSplit, execStraight_append, hStPre]; exact hEp
  apply execUnifiedLoop_via_block h330 hS (by simp [rg_bb_330]; omega)
  have hf1 : fuel - rg_bb_330.length = (fuel - 13) + 1 := by simp [rg_bb_330]; omega
  rw [hf1, execUnifiedLoop_ret h362 hdi hsk hal hfl]
  have hAud0 : readU64 m4 st.rsi = st.r8 := by
    dsimp only [m4, m3, m2, m1]
    rw [readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_same _ _ _ (by omega)]
  exact ⟨_, rfl, hax, by rw [hm, hAud0], hbx, hbp, h12, h13, h14, h15, by rw [hsp], rfl⟩

/-- **Universal x86-64 Machine-Byte Refinement for `onixos_rescue_guard` (`onixos_rescue_guard_x86_refines_model`)**:
    For ALL arbitrary 4-tuples `(req, audit, reqLen, flags)`, ALL initial memories `mem0`, ALL
    `stackMem0`, ALL 6 callee-saved GPRs, and ANY non-wrapping `audit[0..32)` & `req[0..64)`
    disjoint from the `96 B` local stack frame:
    executing the verbatim `363 B` (`104`-instruction) `rescueGuardX86Bytes` halts cleanly within
    `96` steps with:
    - `post.rax = BitVec.ofInt 64 (evalRescueGuard (rescueGuardInputOfMem init.mem0 init.rdi init.rdx init.rcx))`,
    - `readU64 post.mem init.rsi = post.rax` (exact audit word 0),
    - strict caller-memory frame preservation outside `[(init.rsi, 32#64)]`,
    - all 6 SysV callee-saved GPRs preserved and balanced `post.rsp = init.rsp0 + 8#64`! -/
theorem onixos_rescue_guard_x86_refines_model
    (init : MemAbiInitState) (stackMem0 : Mem)
    (fuel : Nat) (hFuel : 96 ≤ fuel)
    (hReqNW : init.rdi.toNat + 64 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 64#64) ∈ init.readable)
    (hRdDisj : StackDisjointFromRanges init.rsp0 96 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 96 [(init.rsi, 32#64)]) :
    let inp := rescueGuardInputOfMem init.mem0 init.rdi init.rdx init.rcx
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi rescueGuardX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (evalRescueGuard inp) ∧
      post.rax = (NobleMemSem.evalMemProgram onixosRescueGuardMemProg
        [init.rdi, init.rsi, init.rdx, init.rcx] init.mem0).retVal ∧
      readU64 post.mem init.rsi = post.rax ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, 32#64)] ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  intro inp
  obtain ⟨prog, hDec, _, hCfg⟩ := decode_of_verifyFleetImage fleet_five_images_decode_and_cfg_verified.2.2.1
  simp only [rgCfgCheck, Bool.and_eq_true] at hCfg
  rcases hCfg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h43⟩, h49⟩, h106⟩, h112⟩, h116⟩, h122⟩, h133⟩, h139⟩, h149⟩, h151⟩, h155⟩, h157⟩, h162⟩, h164⟩, h168⟩, h170⟩, h175⟩, h177⟩, h182⟩, h184⟩, h202⟩, h204⟩, h210⟩, h212⟩, h222⟩, h224⟩, h234⟩, h236⟩, h246⟩, h248⟩, h258⟩, h260⟩, h270⟩, h272⟩, h282⟩, h284⟩, h301⟩, h303⟩, h313⟩, h315⟩, h330⟩, h362⟩
  have hRsp : 96 ≤ init.rsp0.toNat := hRdDisj.1
  have hr := init.rsp0.isLt
  have hAst := (onixos_rescue_guard_nssa_refines_model init.rdi init.rsi init.rdx init.rcx init.mem0).1
  have hAudWr : ∀ d : Nat, d ≤ 24 → inAnyRangeSpanB (init.rsi + BitVec.ofNat 64 d) 8 [(init.rsi, 32#64)] = true := by
    intro d hd
    have h1 : inRangeSpanB (init.rsi + BitVec.ofNat 64 d) 8 (init.rsi, 32#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide)
        (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    change inRangeSpanB _ _ _ || false = true; rw [h1]; rfl
  have hReqCan : ∀ (st : MemState) (d : Nat), st.readable = init.readable → d ≤ 56 →
      canReadCaller st (init.rdi + BitVec.ofNat 64 d) 8 = true := by
    intro st d hrd hd
    have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 (init.rdi, 64#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide)
        (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    have h2 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 st.readable = true := by
      rw [hrd]; exact inAnyRangeSpanB_of_mem hReqRd h1
    unfold canReadCaller; rw [h2]; rfl
  have hNegDisp : ∀ (d : Nat), 48 + d < 2 ^ 64 →
      (init.rsp0 - 48#64) + BitVec.ofNat 64 (2 ^ 64 - d) = init.rsp0 - BitVec.ofNat 64 (48 + d) := fun d hd => by
    rw [bv64_add_neg_disp _ d (by omega), bv64_sub_sub_nat init.rsp0 48 d hd]
  have hDisp8  : (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8)  := rfl
  have hDisp16 : (0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) := rfl
  have hDisp24 : (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 24) := rfl
  have hDisp32 : (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 32) := rfl
  have hDisp40 : (0xffffffffffffffd8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 40) := rfl
  -- Exit-ladder chain helpers: PC 222 -> 234 -> 246 -> 258 -> 270 -> 282 -> 301 -> 313 -> 330 -> ret
  have hJmpChain : ∀ (pc : Nat),
      (pc = 330 ∨ pc = 313 ∨ pc = 301 ∨ pc = 282 ∨ pc = 270 ∨ pc = 258 ∨ pc = 246 ∨ pc = 234 ∨ pc = 222) →
      ∀ (f' : Nat) (s' : MemState), 28 ≤ f' →
        s'.rsi = init.rsi → s'.rsp = init.rsp0 - 96#64 → s'.stackAlloc = 96 → s'.stack = [] →
        s'.rspDirty = false → s'.fault = false → s'.writable = [(init.rsi, 32#64)] →
        SavedRegs6 init.rsp0 s'.stackMem init →
        ∃ post, execUnifiedLoop f' prog pc init.retAddr s' = some post ∧
          post.rax = s'.r8 ∧ readU64 post.mem init.rsi = s'.r8 ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
    intro pc hpc f' s' hf' hsi hsp hal hsk hdi hfl hwr hSv
    have hAt330 : ∀ g, 16 ≤ g →
        ∃ post, execUnifiedLoop g prog 330 init.retAddr s' = some post ∧
          post.rax = s'.r8 ∧ readU64 post.mem init.rsi = s'.r8 ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := fun g hg => by
      have hE := rg_epilogue_ok (retAddr := init.retAddr) h330 h362 hg hsp hal hsk hdi hfl (by rw [hsi]; exact hAudNW)
        (by intro d hd; rw [hsi, hwr]; exact hAudWr d hd) hSv
      simpa [hsi] using hE
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAt330 f' (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 1) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 2) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h282,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 2 = (f' - 3) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 3) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h270,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h282,
          show f' - 2 = (f' - 3) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 3 = (f' - 4) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 4) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h258,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h270,
          show f' - 2 = (f' - 3) + 1 by omega, execUnifiedLoop_jmp h282,
          show f' - 3 = (f' - 4) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 4 = (f' - 5) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 5) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h246,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h258,
          show f' - 2 = (f' - 3) + 1 by omega, execUnifiedLoop_jmp h270,
          show f' - 3 = (f' - 4) + 1 by omega, execUnifiedLoop_jmp h282,
          show f' - 4 = (f' - 5) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 5 = (f' - 6) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 6) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h234,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h246,
          show f' - 2 = (f' - 3) + 1 by omega, execUnifiedLoop_jmp h258,
          show f' - 3 = (f' - 4) + 1 by omega, execUnifiedLoop_jmp h270,
          show f' - 4 = (f' - 5) + 1 by omega, execUnifiedLoop_jmp h282,
          show f' - 5 = (f' - 6) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 6 = (f' - 7) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 7) (by omega)
    · rw [show f' = (f' - 1) + 1 by omega, execUnifiedLoop_jmp h222,
          show f' - 1 = (f' - 2) + 1 by omega, execUnifiedLoop_jmp h234,
          show f' - 2 = (f' - 3) + 1 by omega, execUnifiedLoop_jmp h246,
          show f' - 3 = (f' - 4) + 1 by omega, execUnifiedLoop_jmp h258,
          show f' - 4 = (f' - 5) + 1 by omega, execUnifiedLoop_jmp h270,
          show f' - 5 = (f' - 6) + 1 by omega, execUnifiedLoop_jmp h282,
          show f' - 6 = (f' - 7) + 1 by omega, execUnifiedLoop_jmp h301,
          show f' - 7 = (f' - 8) + 1 by omega, execUnifiedLoop_jmp h313]; exact hAt330 (f' - 8) (by omega)
  suffices hCore : ∃ post : MemAbiPostState,
      execUnifiedMemAbi rescueGuardX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (evalRescueGuard inp) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr by
    obtain ⟨post, hEx, hEval, hAud, hRest⟩ := hCore
    exact ⟨post, hEx, hEval, hEval.trans hAst.symm, hAud,
      execUnifiedMemAbi_frame_preserved _ _ _ _ _ _ hEx, hRest⟩
  unfold execUnifiedMemAbi; rw [hDec]
  -- Step `rg_bb_0`
  have hSplit0 : rg_bb_0 = prologue6 (BitVec.ofNat 64 48) ++ [
      .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffd8#64 } .rcx,
      .movRR .w64 .r10 .rdx, .movImm .w64 .r8 0xffffffffffffffff#64,
      .aluRR .w32 .xor .r9 .r9, .aluRR .w32 .xor .r11 .r11, .aluRR .w32 .xor .rbx .rbx,
      .aluRI .w64 .cmp .rdx 0x40#64 ] := rfl
  obtain ⟨sP, hEP, hpdi, hpsi, hpdx, hpcx, _, _, hprsp0, hprbp, hprsp, hpalloc, hpstk, hpdirty, hpfault, hpmem, hprd, hpwr, hpSaved⟩ :=
    execPrologue6_ok [(init.rsi, 32#64)] stackMem0 init 48 (by decide) hRsp
  have hWrFlags : writeMem64Checked sP (sP.rbp + 0xffffffffffffffd8#64) init.rcx =
      { sP with stackMem := writeU64 sP.stackMem (init.rsp0 - 88#64) init.rcx } := by
    have hA : sP.rbp + 0xffffffffffffffd8#64 = sP.rsp0 - BitVec.ofNat 64 88 := by
      rw [hprbp, hDisp40, hNegDisp 40 (by decide), hprsp0]
    rw [hA]
    have hW := writeMem64Checked_stack init.rcx (stackBytes := 96) (k := 88) (by decide) (by decide)
      (by rw [hprsp, hprsp0]) hpalloc (by rw [hprsp0, hpwr]; exact hWrDisj) (by decide) (by decide)
    rw [hW, show sP.rsp0 - BitVec.ofNat 64 88 = init.rsp0 - 88#64 by rw [hprsp0]]
  have hS0 : ∃ s0, execStraight rg_bb_0 (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some s0 ∧
      s0.rdi = init.rdi ∧ s0.rsi = init.rsi ∧ s0.rbp = init.rsp0 - 48#64 ∧
      s0.rsp = init.rsp0 - 96#64 ∧ s0.rsp0 = init.rsp0 ∧ s0.stackAlloc = 96 ∧
      s0.stack = [] ∧ s0.rspDirty = false ∧ s0.fault = false ∧
      s0.mem = init.mem0 ∧ s0.readable = init.readable ∧ s0.writable = [(init.rsi, 32#64)] ∧
      s0.flags = X86_64MemSem.subFlags init.rdx 64#64 ∧
      SavedRegs6 init.rsp0 s0.stackMem init ∧
      readU64 s0.stackMem (init.rsp0 - 88#64) = init.rcx := by
    rw [hSplit0, execStraight_append, hEP]
    unfold execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, setReg64, aluEval,
      hpcx, hWrFlags]
    simp only [hpdi, hpsi, hpdx, hprsp0, hprbp, hprsp, hpalloc, hpstk, hpdirty, hpfault,
      hpmem, hprd, hpwr]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact hpSaved.writeSpill (by decide) (by omega) (by decide)
    · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s0, hE0, h0di, h0si, h0rbp, h0rsp, h0rsp0, h0alloc, h0stk, h0dirty, h0fault,
          h0mem, h0rd, h0wr, h0fl, h0Saved, h0Flags⟩ := hS0
  apply execUnifiedLoop_via_block h0 hE0 (by simp [rg_bb_0]; omega)
  have hf0 : fuel - rg_bb_0.length = (fuel - 16) + 1 := by simp [rg_bb_0]; omega
  rw [hf0]
  have hEqBv : ∀ (x y : BitVec 64), (x = y) ↔ (UInt64.ofBitVec x = UInt64.ofBitVec y) := fun x y =>
    ⟨fun h => by subst h; rfl, fun h => congrArg UInt64.toBitVec h⟩
  have hLen64Iff : (init.rdx.toInt = 64) ↔ (init.rdx = 64#64) := by
    simpa using bv64_toInt_eq_small_f (x := init.rdx) (n := 64) (by decide)
  dsimp only [inp]
  unfold evalRescueGuard rescueGuardInputOfMem
  by_cases h64 : init.rdx = 64#64
  · rw [execUnifiedLoop_jcc_false h43 (by rw [h0fl, bv64_subFlags_eq_ne, h64]; rfl)]
    simp only [hLen64Iff.mpr h64, ne_eq, not_true_eq_false, ↓reduceIte]
    -- Execute `rg_bb_49`: loads 8 words from `req[0..64)` and spills words 4..7 to `[rbp-8..-32]`
    let w0 := readU64 init.mem0 init.rdi
    let w1 := readU64 init.mem0 (init.rdi + 8#64)
    let w2 := readU64 init.mem0 (init.rdi + 16#64)
    let w3 := readU64 init.mem0 (init.rdi + 24#64)
    let w4 := readU64 init.mem0 (init.rdi + 32#64)
    let w5 := readU64 init.mem0 (init.rdi + 40#64)
    let w6 := readU64 init.mem0 (init.rdi + 48#64)
    let w7 := readU64 init.mem0 (init.rdi + 56#64)
    have hW0Eq : readU64 init.mem0 (init.rdi + 0#64) = w0 := by rw [BitVec.add_zero]
    have hReqIn : ∀ d : Nat, d ≤ 56 → inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 init.readable = true := by
      intro d hd
      have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 (init.rdi, 64#64) = true :=
        inRangeSpanB_of_nat (by decide) (by decide) (by decide)
          (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
      exact inAnyRangeSpanB_of_mem hReqRd h1
    have hReqIn0 : inAnyRangeSpanB init.rdi 8 init.readable = true := by
      have := hReqIn 0 (by decide); rwa [BitVec.add_zero] at this
    have hS49 : ∃ s1, execStraight rg_bb_49 s0 = some s1 ∧
        s1.r10 = w0 ∧ s1.r12 = w1 ∧ s1.r15 = w2 ∧ s1.r13 = w3 ∧
        s1.rsi = init.rsi ∧ s1.rbp = init.rsp0 - 48#64 ∧
        s1.rsp = init.rsp0 - 96#64 ∧ s1.rsp0 = init.rsp0 ∧ s1.stackAlloc = 96 ∧
        s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
        s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
        s1.flags = X86_64MemSem.subFlags w0 1#64 ∧
        SavedRegs6 init.rsp0 s1.stackMem init ∧
        readU64 s1.stackMem (init.rsp0 - 56#64) = w4 ∧
        readU64 s1.stackMem (init.rsp0 - 64#64) = w5 ∧
        readU64 s1.stackMem (init.rsp0 - 72#64) = w6 ∧
        readU64 s1.stackMem (init.rsp0 - 80#64) = w7 ∧
        readU64 s1.stackMem (init.rsp0 - 88#64) = init.rcx := by
      unfold rg_bb_49
      rw [execStraight_load64_caller (a := init.rdi) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) hReqIn0]; dsimp only [setReg64]
      rw [execStraight_load64_caller (a := init.rdi + 8#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 8 (by decide))]; dsimp only [setReg64]
      rw [execStraight_load64_caller (a := init.rdi + 16#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 16 (by decide))]; dsimp only [setReg64]
      rw [execStraight_load64_caller (a := init.rdi + 24#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 24 (by decide))]; dsimp only [setReg64]
      rw [execStraight_load64_caller (a := init.rdi + 32#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 32 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 96) (k := 56)
        (by simp [evalMemAddr, getReg64, h0rbp, hDisp8, hNegDisp 8 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0rsp) (by exact h0rsp0) (by exact h0alloc) (by exact h0wr)]; dsimp only [getReg64]
      rw [execStraight_load64_caller (a := init.rdi + 40#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 40 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 96) (k := 64)
        (by simp [evalMemAddr, getReg64, h0rbp, hDisp16, hNegDisp 16 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0rsp) (by exact h0rsp0) (by exact h0alloc) (by exact h0wr)]; dsimp only [getReg64]
      rw [execStraight_load64_caller (a := init.rdi + 48#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 48 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 96) (k := 72)
        (by simp [evalMemAddr, getReg64, h0rbp, hDisp24, hNegDisp 24 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0rsp) (by exact h0rsp0) (by exact h0alloc) (by exact h0wr)]; dsimp only [getReg64]
      rw [execStraight_load64_caller (a := init.rdi + 56#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 56 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 96) (k := 80)
        (by simp [evalMemAddr, getReg64, h0rbp, hDisp32, hNegDisp 32 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0rsp) (by exact h0rsp0) (by exact h0alloc) (by exact h0wr)]; dsimp only [getReg64]
      simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval,
        h0si, h0rbp, h0rsp, h0rsp0, h0alloc, h0stk, h0dirty, h0fault, h0mem, h0rd, h0wr]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (((h0Saved.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
      · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
      · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            h0Flags]
    obtain ⟨s1, hE49, h1r10, h1r12, h1r15, h1r13, h1si, h1rbp, h1rsp, h1rsp0, h1alloc, h1stk, h1dirty, h1fault,
            h1mem, h1rd, h1wr, h1fl, h1Saved, h1w4, h1w5, h1w6, h1w7, h1flgs⟩ := hS49
    -- Step through the 8 decision checks matching `evalRescueGuard` 1-to-1!
    apply execUnifiedLoop_via_block h49 hE49 (by simp [rg_bb_49]; omega)
    have hf1 : fuel - 16 - rg_bb_49.length = (fuel - 32) + 1 := by simp [rg_bb_49]; omega
    rw [hf1]
    -- Helper for reading a stack slot `[rbp - d]` (d ∈ {8, 16, 24, 32, 40}) on any state sharing `s1`'s stack
    have hRdSlot : ∀ (s : MemState) (d : Nat), s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 96#64 →
        s.rsp0 = init.rsp0 → s.stackAlloc = 96 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
        8 ≤ d → d ≤ 40 →
        readMem64Checked s (s.rbp + BitVec.ofNat 64 (2 ^ 64 - d)) =
          (readU64 s.stackMem (init.rsp0 - BitVec.ofNat 64 (48 + d)), s) := fun s d hbp hsp hsp0 hal hrd hwr hd1 hd2 => by
      have hA : s.rbp + BitVec.ofNat 64 (2 ^ 64 - d) = s.rsp0 - BitVec.ofNat 64 (48 + d) := by
        rw [hbp, hNegDisp d (by omega), hsp0]
      rw [hA]
      have hR := readMem64Checked_stack (st := s) (stackBytes := 96) (k := 48 + d) (by decide) (by decide)
        (by rw [hsp, hsp0]) hal (by rw [hsp0, hrd]; exact hRdDisj) (by rw [hsp0, hwr]; exact hWrDisj) (by omega) (by omega)
      rw [hR, hsp0]
    have hW0U : UInt64.ofBitVec (readU64 init.mem0 (init.rdi + 0#64)) = UInt64.ofBitVec w0 := by rw [hW0Eq]
    rw [hW0U]
    have hUleNat : ∀ (a b : BitVec 64), (UInt64.ofBitVec a ≤ UInt64.ofBitVec b) ↔ a.toNat ≤ b.toNat := fun a b => by
      simp [UInt64.le_iff_toBitVec_le, BitVec.le_def]
    have hFinish : ∀ {pc : Nat} {f' : Nat} {s' : MemState} {v : Int},
        s'.r8 = BitVec.ofInt 64 v →
        (∃ post, execUnifiedLoop f' prog pc init.retAddr s' = some post ∧
          post.rax = s'.r8 ∧ readU64 post.mem init.rsi = s'.r8 ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) →
        ∃ post, execUnifiedLoop f' prog pc init.retAddr s' = some post ∧
          post.rax = BitVec.ofInt 64 v ∧ readU64 post.mem init.rsi = post.rax ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
      intro pc f' s' v hr8 hJ
      obtain ⟨post, hEx, hax, haud, hRest⟩ := hJ
      exact ⟨post, hEx, hax.trans hr8, by rw [hax]; exact haud, hRest⟩
    by_cases hkLo : 1 ≤ w0.toNat
    · rw [execUnifiedLoop_jcc_false h106 (by rw [h1fl, bv64_subFlags_eq_b]; simp [BitVec.ult]; omega)]
      apply execUnifiedLoop_via_block h112 (st' := { s1 with flags := X86_64MemSem.subFlags w0 4#64 })
        (by unfold rg_bb_112; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h1r10]) (by simp [rg_bb_112]; omega)
      have hf2 : fuel - 32 - rg_bb_112.length = (fuel - 34) + 1 := by simp [rg_bb_112]; omega
      rw [hf2]
      by_cases hkHi : w0.toNat ≤ 4
      · rw [execUnifiedLoop_jcc_false h116 (by rw [bv64_subFlags_eq_a]; simp [BitVec.ule]; omega)]
        simp only [show ¬(¬(1 ≤ UInt64.ofBitVec w0 ∧ UInt64.ofBitVec w0 ≤ 4)) from
          fun hn => hn ⟨(hUleNat 1#64 w0).mpr hkLo, (hUleNat w0 4#64).mpr hkHi⟩, ↓reduceIte]
        -- PC 122: `(w1 &&& 0x3f) == 0x3f`
        apply execUnifiedLoop_via_block h122
          (st' := { s1 with r14 := w1 &&& 0x3f#64, flags := X86_64MemSem.subFlags (w1 &&& 0x3f#64) 0x3f#64 })
          (by unfold rg_bb_122; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, h1r12]) (by simp [rg_bb_122]; omega)
        have hf3 : fuel - 34 - rg_bb_122.length = (fuel - 38) + 1 := by simp [rg_bb_122]; omega
        rw [hf3]
        by_cases hAllow : (w1 &&& 0x3f#64) = 0x3f#64
        · rw [execUnifiedLoop_jcc_false h133 (by rw [bv64_subFlags_eq_ne, hAllow]; rfl)]
          rw [if_neg (fun hn => hn ((hEqBv (w1 &&& 0x3f#64) 0x3f#64).mp hAllow))]
          -- PC 139: `(w2 &&& w1) == 0`
          apply execUnifiedLoop_via_block h139
            (st' := { s1 with r14 := w1 &&& 0x3f#64, rdi := w2 &&& w1, flags := X86_64MemSem.subFlags (w2 &&& w1) 0#64 })
            (by unfold rg_bb_139; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, h1r15, h1r12]) (by simp [rg_bb_139]; omega)
          have hf4 : fuel - 38 - rg_bb_139.length = (fuel - 42) + 1 := by simp [rg_bb_139]; omega
          rw [hf4]
          by_cases hDis : (w2 &&& w1) = 0#64
          · rw [execUnifiedLoop_jcc_false h149 (by rw [bv64_subFlags_eq_ne, hDis]; rfl)]
            rw [if_neg (fun hn => hn ((hEqBv (w2 &&& w1) 0#64).mp hDis))]
            -- PC 151: `2 ≤ w3`
            apply execUnifiedLoop_via_block h151
              (st' := { s1 with r14 := w1 &&& 0x3f#64, rdi := w2 &&& w1, flags := X86_64MemSem.subFlags w3 2#64 })
              (by unfold rg_bb_151; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, h1r13]) (by simp [rg_bb_151]; omega)
            have hf5 : fuel - 42 - rg_bb_151.length = (fuel - 44) + 1 := by simp [rg_bb_151]; omega
            rw [hf5]
            by_cases hCh : 2 ≤ w3.toNat
            · rw [execUnifiedLoop_jcc_false h155 (by rw [bv64_subFlags_eq_b]; simp [BitVec.ult]; omega)]
              rw [if_neg (fun hn => hn ((hUleNat 2#64 w3).mpr hCh))]
              -- PC 157: `w4 == 0` (`[rbp-8]`)
              let sA := { s1 with r14 := w1 &&& 0x3f#64, rdi := w2 &&& w1, flags := X86_64MemSem.subFlags w3 2#64 }
              have hRd4 : readMem64Checked sA (sA.rbp + 0xfffffffffffffff8#64) = (w4, sA) := by
                rw [hDisp8]; have := hRdSlot sA 8 h1rbp h1rsp h1rsp0 h1alloc h1rd h1wr (by decide) (by decide)
                rw [this]; dsimp only [sA]; rw [h1w4]
              apply execUnifiedLoop_via_block h157 (st' := { sA with flags := X86_64MemSem.subFlags w4 0#64 })
                (by unfold rg_bb_157 execStraight execUnifiedInstr execMemInstr; dsimp only [evalMemAddr, getReg64]; rw [hRd4]; rfl) (by simp [rg_bb_157]; omega)
              have hf6 : fuel - 44 - rg_bb_157.length = (fuel - 46) + 1 := by simp [rg_bb_157]; omega
              rw [hf6]
              by_cases hGc : w4 = 0#64
              · rw [execUnifiedLoop_jcc_false h162 (by rw [bv64_subFlags_eq_ne, hGc]; rfl)]
                rw [if_neg (fun hn => hn (by change UInt64.ofBitVec w4 = 0; rw [hGc]; rfl))]
                -- PC 164: `w0 == 3` or `w5 == 1`
                let sB := { sA with flags := X86_64MemSem.subFlags w0 3#64 }
                apply execUnifiedLoop_via_block h164 (st' := sB)
                  (by unfold rg_bb_164; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval, sA, sB, h1r10]) (by simp [rg_bb_164]; omega)
                have hf7 : fuel - 46 - rg_bb_164.length = (fuel - 48) + 1 := by simp [rg_bb_164]; omega
                rw [hf7]
                -- Common continuation from PC 177 (`w6 == 1` then `(w7 ||| flags) == 0`)
                have hFrom177 : ∀ (f7 : Nat) (sC : MemState), 42 ≤ f7 →
                    sC.rsi = init.rsi → sC.rbp = init.rsp0 - 48#64 → sC.rsp = init.rsp0 - 96#64 →
                    sC.rsp0 = init.rsp0 → sC.stackAlloc = 96 → sC.stack = [] →
                    sC.rspDirty = false → sC.fault = false →
                    sC.readable = init.readable → sC.writable = [(init.rsi, 32#64)] →
                    sC.stackMem = s1.stackMem →
                    ∃ post, execUnifiedLoop f7 prog 177 init.retAddr sC = some post ∧
                      post.rax = BitVec.ofInt 64 (if UInt64.ofBitVec w6 ≠ 1 then -7
                        else if (UInt64.ofBitVec w7 ||| UInt64.ofBitVec init.rcx) ≠ 0 then -8 else 0) ∧
                      readU64 post.mem init.rsi = post.rax ∧
                      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
                      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
                      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
                      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
                  intro f7 sC hf7' hCsi hCbp hCsp hCsp0 hCal hCsk hCdi hCfl hCrd hCwr hCsm
                  have hRd6 : readMem64Checked sC (sC.rbp + 0xffffffffffffffe8#64) = (w6, sC) := by
                    rw [hDisp24]; have := hRdSlot sC 24 hCbp hCsp hCsp0 hCal hCrd hCwr (by decide) (by decide)
                    rw [this, hCsm, h1w6]
                  apply execUnifiedLoop_via_block h177 (st' := { sC with flags := X86_64MemSem.subFlags w6 1#64 })
                    (by unfold rg_bb_177; simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, aluEval, hRd6]) (by simp [rg_bb_177]; omega)
                  have hf8 : f7 - rg_bb_177.length = (f7 - 2) + 1 := by simp [rg_bb_177]; omega
                  rw [hf8]
                  by_cases hQ : w6 = 1#64
                  · rw [execUnifiedLoop_jcc_false h182 (by rw [bv64_subFlags_eq_ne, hQ]; rfl)]
                    simp only [show ¬(UInt64.ofBitVec w6 ≠ 1) by rw [hQ]; decide, ↓reduceIte]
                    let sD := { sC with flags := X86_64MemSem.subFlags w6 1#64 }
                    have hRd7 : readMem64Checked sD (sD.rbp + 0xffffffffffffffe0#64) = (w7, sD) := by
                      rw [hDisp32]; have := hRdSlot sD 32 hCbp hCsp hCsp0 hCal hCrd hCwr (by decide) (by decide)
                      rw [this]; dsimp only [sD]; rw [hCsm, h1w7]
                    have hRdF : readMem64Checked { sD with rax := w7 } (sD.rbp + 0xffffffffffffffd8#64) = (init.rcx, { sD with rax := w7 }) := by
                      rw [hDisp40]; have := hRdSlot { sD with rax := w7 } 40 hCbp hCsp hCsp0 hCal hCrd hCwr (by decide) (by decide)
                      rw [this]; dsimp only [sD]; rw [hCsm, h1flgs]
                    apply execUnifiedLoop_via_block h184
                      (st' := { sD with rax := w7 ||| init.rcx, rcx := init.rcx, r10 := w7 ||| init.rcx,
                                        flags := X86_64MemSem.subFlags (w7 ||| init.rcx) 0#64 })
                      (by
                        unfold rg_bb_184
                        rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 96) (k := 80)
                          (by simp [evalMemAddr, getReg64, sD, hCbp, hDisp32, hNegDisp 32 (by decide)])
                          (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                          (by exact hCsp) (by exact hCsp0) (by exact hCal) (by exact hCrd) (by exact hCwr)]; dsimp only [setReg64]
                        rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 96) (k := 88)
                          (by simp [evalMemAddr, getReg64, sD, hCbp, hDisp40, hNegDisp 40 (by decide)])
                          (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                          (by exact hCsp) (by exact hCsp0) (by exact hCal) (by exact hCrd) (by exact hCwr)]; dsimp only [setReg64]
                        simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, sD, hCsm, h1w7, h1flgs]) (by simp [rg_bb_184]; omega)
                    have hf9 : f7 - 2 - rg_bb_184.length = (f7 - 8) + 1 := by simp [rg_bb_184]; omega
                    rw [hf9]
                    by_cases hRes : (w7 ||| init.rcx) = 0#64
                    · rw [execUnifiedLoop_jcc_false h202 (by rw [bv64_subFlags_eq_ne, hRes]; rfl)]
                      rw [if_neg (fun hn => hn ((hEqBv (w7 ||| init.rcx) 0#64).mp hRes))]
                      let sE := { sD with rax := w7 ||| init.rcx, rcx := init.rcx, r10 := w7 ||| init.rcx,
                                          r8 := 0#64, r9 := 0#64,
                                          flags := { zf := some true, sf := some false, of := some false, cf := some false } }
                      apply execUnifiedLoop_via_block h204 (st' := sE)
                        (by unfold rg_bb_204 execStraight; rfl) (by simp [rg_bb_204]; omega)
                      have hf10 : f7 - 8 - rg_bb_204.length = (f7 - 11) + 1 := by simp [rg_bb_204]; omega
                      rw [hf10, execUnifiedLoop_jmp h210]
                      exact hFinish rfl (hJmpChain 222 (by simp) (f7 - 11) sE (by omega) hCsi hCsp hCal hCsk hCdi hCfl hCwr (by dsimp only [sE, sD]; rw [hCsm]; exact h1Saved))
                    · rw [execUnifiedLoop_jcc_true h202 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hRes]; rfl)]
                      rw [if_pos (show (UInt64.ofBitVec w7 ||| UInt64.ofBitVec init.rcx) ≠ 0 from fun h => hRes ((hEqBv (w7 ||| init.rcx) 0#64).mpr h))]
                      let sE := { sD with rax := w7 ||| init.rcx, rcx := init.rcx, r10 := w7 ||| init.rcx,
                                          r8 := 0xfffffffffffffff8#64, r9 := 0#64,
                                          flags := { zf := some true, sf := some false, of := some false, cf := some false } }
                      apply execUnifiedLoop_via_block h212 (st' := sE)
                        (by unfold rg_bb_212 execStraight; rfl) (by simp [rg_bb_212]; omega)
                      exact hFinish rfl (hJmpChain 222 (by simp) (f7 - 8 - rg_bb_212.length) sE (by simp [rg_bb_212]; omega) hCsi hCsp hCal hCsk hCdi hCfl hCwr (by dsimp only [sE, sD]; rw [hCsm]; exact h1Saved))
                  · rw [execUnifiedLoop_jcc_true h182 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hQ]; rfl)]
                    have hNeQ : UInt64.ofBitVec w6 ≠ 1 := fun h => hQ ((hEqBv _ 1#64).mpr h)
                    rw [if_pos hNeQ]
                    let sE := { sC with r8 := 0xfffffffffffffff9#64, r9 := 0#64,
                                        flags := { zf := some true, sf := some false, of := some false, cf := some false } }
                    apply execUnifiedLoop_via_block h224 (st' := sE)
                      (by unfold rg_bb_224 execStraight; rfl) (by simp [rg_bb_224]; omega)
                    exact hFinish rfl (hJmpChain 234 (by simp) (f7 - 2 - rg_bb_224.length) sE (by simp [rg_bb_224]; omega) hCsi hCsp hCal hCsk hCdi hCfl hCwr (by dsimp only [sE]; rw [hCsm]; exact h1Saved))
                by_cases hk3 : w0 = 3#64
                · rw [execUnifiedLoop_jcc_true h168 (by dsimp only [sB]; rw [bv64_subFlags_eq_e, hk3]; rfl)]
                  rw [if_neg (fun ⟨h, _⟩ => h (by rw [hk3]; rfl))]
                  exact hFrom177 (fuel - 48) sB (by omega) h1si h1rbp h1rsp h1rsp0 h1alloc h1stk h1dirty h1fault h1rd h1wr rfl
                · rw [execUnifiedLoop_jcc_false h168 (by dsimp only [sB]; rw [bv64_subFlags_eq_e, beq_false_of_ne hk3])]
                  have hRd5 : readMem64Checked sB (sB.rbp + 0xfffffffffffffff0#64) = (w5, sB) := by
                    rw [hDisp16]; have := hRdSlot sB 16 h1rbp h1rsp h1rsp0 h1alloc h1rd h1wr (by decide) (by decide)
                    rw [this]; dsimp only [sB, sA]; rw [h1w5]
                  apply execUnifiedLoop_via_block h170 (st' := { sB with flags := X86_64MemSem.subFlags w5 1#64 })
                    (by unfold rg_bb_170 execStraight execUnifiedInstr execMemInstr; dsimp only [evalMemAddr, getReg64]; rw [hRd5]; rfl) (by simp [rg_bb_170]; omega)
                  have hf8 : fuel - 48 - rg_bb_170.length = (fuel - 50) + 1 := by simp [rg_bb_170]; omega
                  rw [hf8]
                  by_cases hWd : w5 = 1#64
                  · rw [execUnifiedLoop_jcc_false h175 (by rw [bv64_subFlags_eq_ne, hWd]; rfl)]
                    rw [if_neg (fun ⟨_, h⟩ => h (by change UInt64.ofBitVec w5 = 1; rw [hWd]; rfl))]
                    exact hFrom177 (fuel - 50) { sB with flags := X86_64MemSem.subFlags w5 1#64 } (by omega) h1si h1rbp h1rsp h1rsp0 h1alloc h1stk h1dirty h1fault h1rd h1wr rfl
                  · rw [execUnifiedLoop_jcc_true h175 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hWd]; rfl)]
                    have hNeW : UInt64.ofBitVec w0 ≠ 3 ∧ UInt64.ofBitVec w5 ≠ 1 :=
                      ⟨fun h => hk3 ((hEqBv _ 3#64).mpr h), fun h => hWd ((hEqBv _ 1#64).mpr h)⟩
                    rw [if_pos hNeW]
                    let sE := { sB with r8 := 0xfffffffffffffffa#64, r9 := 0#64,
                                        flags := { zf := some true, sf := some false, of := some false, cf := some false } }
                    apply execUnifiedLoop_via_block h236 (st' := sE)
                      (by unfold rg_bb_236 execStraight; rfl) (by simp [rg_bb_236]; omega)
                    exact hFinish rfl (hJmpChain 246 (by simp) (fuel - 50 - rg_bb_236.length) sE (by simp [rg_bb_236]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
              · rw [execUnifiedLoop_jcc_true h162 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hGc]; rfl)]
                have hNeGc : UInt64.ofBitVec w4 ≠ 0 := fun h => hGc ((hEqBv _ 0#64).mpr h)
                rw [if_pos hNeGc]
                let sE := { sA with r8 := 0xfffffffffffffffb#64, r9 := 0#64,
                                    flags := { zf := some true, sf := some false, of := some false, cf := some false } }
                apply execUnifiedLoop_via_block h248 (st' := sE)
                  (by unfold rg_bb_248 execStraight; rfl) (by simp [rg_bb_248]; omega)
                exact hFinish rfl (hJmpChain 258 (by simp) (fuel - 46 - rg_bb_248.length) sE (by simp [rg_bb_248]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
            · rw [execUnifiedLoop_jcc_true h155 (by rw [bv64_subFlags_eq_b]; simp [BitVec.ult]; omega)]
              have hNeCh : ¬(2 ≤ UInt64.ofBitVec w3) := fun h => hCh ((hUleNat 2#64 w3).mp h)
              rw [if_pos hNeCh]
              let sE := { s1 with r14 := w1 &&& 0x3f#64, rdi := w2 &&& w1, r8 := 0xfffffffffffffffc#64, r9 := 0#64,
                                  flags := { zf := some true, sf := some false, of := some false, cf := some false } }
              apply execUnifiedLoop_via_block h260 (st' := sE)
                (by unfold rg_bb_260 execStraight; rfl) (by simp [rg_bb_260]; omega)
              exact hFinish rfl (hJmpChain 270 (by simp) (fuel - 44 - rg_bb_260.length) sE (by simp [rg_bb_260]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
          · rw [execUnifiedLoop_jcc_true h149 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hDis]; rfl)]
            have hNeDis : (UInt64.ofBitVec w2 &&& UInt64.ofBitVec w1) ≠ 0 :=
              fun h => hDis ((hEqBv (w2 &&& w1) 0#64).mpr h)
            rw [if_pos hNeDis]
            let sE := { s1 with r14 := w1 &&& 0x3f#64, rdi := w2 &&& w1, r8 := 0xfffffffffffffffd#64, r9 := w2 &&& w1,
                                flags := X86_64MemSem.subFlags (w2 &&& w1) 0#64 }
            apply execUnifiedLoop_via_block h272 (st' := sE)
              (by unfold rg_bb_272 execStraight; rfl) (by simp [rg_bb_272]; omega)
            exact hFinish rfl (hJmpChain 282 (by simp) (fuel - 42 - rg_bb_272.length) sE (by simp [rg_bb_272]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
        · rw [execUnifiedLoop_jcc_true h133 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne hAllow]; rfl)]
          have hNeAl : (UInt64.ofBitVec w1 &&& 0x3f) ≠ 0x3f :=
            fun h => hAllow ((hEqBv (w1 &&& 0x3f#64) 0x3f#64).mpr h)
          rw [if_pos hNeAl]
          let sE := { s1 with r14 := w1 &&& 0x3f#64, r8 := 0xfffffffffffffffe#64,
                              r10 := (w1 &&& 0x3f#64) ^^^ 0x3f#64, r9 := (w1 &&& 0x3f#64) ^^^ 0x3f#64,
                              flags := X86_64MemSem.logicFlags ((w1 &&& 0x3f#64) ^^^ 0x3f#64) }
          apply execUnifiedLoop_via_block h284 (st' := sE)
            (by unfold rg_bb_284 execStraight; rfl) (by simp [rg_bb_284]; omega)
          exact hFinish rfl (hJmpChain 301 (by simp) (fuel - 38 - rg_bb_284.length) sE (by simp [rg_bb_284]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
      · rw [execUnifiedLoop_jcc_true h116 (by rw [bv64_subFlags_eq_a]; simp [BitVec.ule]; omega)]
        have hNeHi : ¬(1 ≤ UInt64.ofBitVec w0 ∧ UInt64.ofBitVec w0 ≤ 4) := fun ⟨_, h⟩ => hkHi ((hUleNat w0 4#64).mp h)
        rw [if_pos hNeHi]
        let sE := { s1 with r8 := 0xffffffffffffffff#64, r9 := 0#64,
                            flags := { zf := some true, sf := some false, of := some false, cf := some false } }
        apply execUnifiedLoop_via_block h303 (st' := sE)
          (by unfold rg_bb_303 execStraight; rfl) (by simp [rg_bb_303]; omega)
        exact hFinish rfl (hJmpChain 313 (by simp) (fuel - 34 - rg_bb_303.length) sE (by simp [rg_bb_303]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
    · rw [execUnifiedLoop_jcc_true h106 (by rw [h1fl, bv64_subFlags_eq_b]; simp [BitVec.ult]; omega)]
      have hNeLo : ¬(1 ≤ UInt64.ofBitVec w0 ∧ UInt64.ofBitVec w0 ≤ 4) := fun ⟨h, _⟩ => hkLo ((hUleNat 1#64 w0).mp h)
      rw [if_pos hNeLo]
      let sE := { s1 with r8 := 0xffffffffffffffff#64, r9 := 0#64,
                          flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      apply execUnifiedLoop_via_block h303 (st' := sE)
        (by unfold rg_bb_303 execStraight; rfl) (by simp [rg_bb_303]; omega)
      exact hFinish rfl (hJmpChain 313 (by simp) (fuel - 32 - rg_bb_303.length) sE (by simp [rg_bb_303]; omega) h1si h1rsp h1alloc h1stk h1dirty h1fault h1wr h1Saved)
  · rw [execUnifiedLoop_jcc_true h43 (by rw [h0fl, bv64_subFlags_eq_ne, beq_false_of_ne h64]; rfl)]
    have hNe64 : init.rdx.toInt ≠ 64 := fun h => h64 (hLen64Iff.mp h)
    simp only [ne_eq, show ¬(init.rdx.toInt = 64) from hNe64, not_false_eq_true, ↓reduceIte]
    let sE := { s0 with r8 := 0xffffffffffffffff#64, r9 := 0#64, r11 := 0#64, rbx := 0#64,
                        flags := { zf := some true, sf := some false, of := some false, cf := some false } }
    apply execUnifiedLoop_via_block h315 (st' := sE)
      (by unfold rg_bb_315 execStraight; rfl) (by simp [rg_bb_315]; omega)
    obtain ⟨post, hEx, hax, haud, hRest⟩ := hJmpChain 330 (by simp) (fuel - 16 - rg_bb_315.length) sE
      (by simp [rg_bb_315]; omega) h0si h0rsp h0alloc h0stk h0dirty h0fault h0wr h0Saved
    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩


/-! ============================================================================
    SECTION 7: Kernel 4 — `aspen_quorum_auth` (`quorumAuthX86Bytes`, 807 B, 233 insns)
    Two Bounded Loops (`evalSigSlots` + `unusedSlotsZero`), Exact 4-Bit Popcount &
    Cryptographic Sig-Producer Composition!
    ============================================================================ -/

private structure QaCfg (prog : List DecodedMemInstr) : Prop where
  h0   : checkStraightBlock prog 0 49 qa_bb_0 = true
  h49  : checkCtrlAt prog 49 55 (.jcc .ne 759) = true
  h55  : checkStraightBlock prog 55 130 qa_bb_55 = true
  h130 : checkCtrlAt prog 130 132 (.jcc .be 139) = true
  h132 : checkStraightBlock prog 132 139 qa_bb_132 = true
  h139 : checkStraightBlock prog 139 143 qa_bb_139 = true
  h143 : checkCtrlAt prog 143 145 (.jcc .ne 184) = true
  h145 : checkStraightBlock prog 145 148 qa_bb_145 = true
  h148 : checkCtrlAt prog 148 150 (.jcc .ae 177) = true
  h150 : checkStraightBlock prog 150 166 qa_bb_150 = true
  h166 : checkCtrlAt prog 166 168 (.jcc .be 175) = true
  h168 : checkStraightBlock prog 168 175 qa_bb_168 = true
  h175 : checkCtrlAt prog 175 177 (.jmp 184) = true
  h177 : checkStraightBlock prog 177 184 qa_bb_177 = true
  h184 : checkStraightBlock prog 184 188 qa_bb_184 = true
  h188 : checkCtrlAt prog 188 190 (.jcc .ne 305) = true
  h190 : checkStraightBlock prog 190 272 qa_bb_190 = true
  h272 : checkStraightBlock prog 272 296 qa_bb_272 = true
  h296 : checkCtrlAt prog 296 298 (.jcc .ne 305) = true
  h298 : checkStraightBlock prog 298 305 qa_bb_298 = true
  h305 : checkStraightBlock prog 305 309 qa_bb_305 = true
  h309 : checkCtrlAt prog 309 311 (.jcc .ne 331) = true
  h311 : checkStraightBlock prog 311 322 qa_bb_311 = true
  h322 : checkCtrlAt prog 322 324 (.jcc .b 331) = true
  h324 : checkStraightBlock prog 324 331 qa_bb_324 = true
  h331 : checkStraightBlock prog 331 335 qa_bb_331 = true
  h335 : checkCtrlAt prog 335 337 (.jcc .ne 364) = true
  h337 : checkStraightBlock prog 337 348 qa_bb_337 = true
  h348 : checkCtrlAt prog 348 350 (.jcc .ne 357) = true
  h350 : checkStraightBlock prog 350 355 qa_bb_350 = true
  h355 : checkCtrlAt prog 355 357 (.jcc .ne 364) = true
  h357 : checkStraightBlock prog 357 364 qa_bb_357 = true
  h364 : checkStraightBlock prog 364 368 qa_bb_364 = true
  h368 : checkCtrlAt prog 368 370 (.jcc .ne 389) = true
  h370 : checkStraightBlock prog 370 374 qa_bb_370 = true
  h374 : checkCtrlAt prog 374 376 (.jcc .b 382) = true
  h376 : checkStraightBlock prog 376 380 qa_bb_376 = true
  h380 : checkCtrlAt prog 380 382 (.jcc .be 389) = true
  h382 : checkStraightBlock prog 382 389 qa_bb_382 = true
  h389 : checkStraightBlock prog 389 393 qa_bb_389 = true
  h393 : checkCtrlAt prog 393 399 (.jcc .ne 608) = true
  h399 : checkStraightBlock prog 399 401 qa_bb_399 = true
  h401 : checkStraightBlock prog 401 404 qa_bb_401 = true
  h404 : checkCtrlAt prog 404 406 (.jcc .ae 526) = true
  h406 : checkStraightBlock prog 406 410 qa_bb_406 = true
  h410 : checkCtrlAt prog 410 412 (.jcc .ne 521) = true
  h412 : checkStraightBlock prog 412 453 qa_bb_412 = true
  h453 : checkCtrlAt prog 453 455 (.jcc .ne 514) = true
  h455 : checkStraightBlock prog 455 459 qa_bb_455 = true
  h459 : checkCtrlAt prog 459 461 (.jcc .a 505) = true
  h461 : checkStraightBlock prog 461 483 qa_bb_461 = true
  h483 : checkCtrlAt prog 483 485 (.jcc .ne 496) = true
  h485 : checkStraightBlock prog 485 494 qa_bb_485 = true
  h494 : checkCtrlAt prog 494 496 (.jmp 503) = true
  h496 : checkStraightBlock prog 496 503 qa_bb_496 = true
  h503 : checkCtrlAt prog 503 505 (.jmp 512) = true
  h505 : checkStraightBlock prog 505 512 qa_bb_505 = true
  h512 : checkCtrlAt prog 512 514 (.jmp 521) = true
  h514 : checkStraightBlock prog 514 521 qa_bb_514 = true
  h521 : checkStraightBlock prog 521 524 qa_bb_521 = true
  h524 : checkCtrlAt prog 524 526 (.jmp 401) = true
  h526 : checkStraightBlock prog 526 608 qa_bb_526 = true
  h608 : checkStraightBlock prog 608 612 qa_bb_608 = true
  h612 : checkCtrlAt prog 612 614 (.jcc .ne 684) = true
  h614 : checkStraightBlock prog 614 618 qa_bb_614 = true
  h618 : checkCtrlAt prog 618 620 (.jcc .ne 642) = true
  h620 : checkStraightBlock prog 620 631 qa_bb_620 = true
  h631 : checkCtrlAt prog 631 633 (.jcc .ne 640) = true
  h633 : checkStraightBlock prog 633 640 qa_bb_633 = true
  h640 : checkCtrlAt prog 640 642 (.jmp 684) = true
  h642 : checkStraightBlock prog 642 646 qa_bb_642 = true
  h646 : checkCtrlAt prog 646 648 (.jcc .ne 670) = true
  h648 : checkStraightBlock prog 648 659 qa_bb_648 = true
  h659 : checkCtrlAt prog 659 661 (.jcc .ne 668) = true
  h661 : checkStraightBlock prog 661 668 qa_bb_661 = true
  h668 : checkCtrlAt prog 668 670 (.jmp 684) = true
  h670 : checkStraightBlock prog 670 675 qa_bb_670 = true
  h675 : checkCtrlAt prog 675 677 (.jcc .ae 684) = true
  h677 : checkStraightBlock prog 677 684 qa_bb_677 = true
  h684 : checkStraightBlock prog 684 688 qa_bb_684 = true
  h688 : checkCtrlAt prog 688 690 (.jcc .ne 757) = true
  h690 : checkStraightBlock prog 690 697 qa_bb_690 = true
  h697 : checkStraightBlock prog 697 701 qa_bb_697 = true
  h701 : checkCtrlAt prog 701 703 (.jcc .ae 738) = true
  h703 : checkStraightBlock prog 703 706 qa_bb_703 = true
  h706 : checkCtrlAt prog 706 708 (.jcc .a 733) = true
  h708 : checkStraightBlock prog 708 733 qa_bb_708 = true
  h733 : checkStraightBlock prog 733 736 qa_bb_733 = true
  h736 : checkCtrlAt prog 736 738 (.jmp 697) = true
  h738 : checkStraightBlock prog 738 742 qa_bb_738 = true
  h742 : checkCtrlAt prog 742 744 (.jcc .ne 750) = true
  h744 : checkStraightBlock prog 744 748 qa_bb_744 = true
  h748 : checkCtrlAt prog 748 750 (.jmp 757) = true
  h750 : checkStraightBlock prog 750 757 qa_bb_750 = true
  h757 : checkCtrlAt prog 757 759 (.jmp 766) = true
  h759 : checkStraightBlock prog 759 766 qa_bb_759 = true
  h766 : checkStraightBlock prog 766 806 qa_bb_766 = true
  h806 : checkCtrlAt prog 806 807 .ret = true

private theorem qaCfg_of_check {prog} (h : qaCfgCheck prog = true) : QaCfg prog := by
  simp only [qaCfgCheck, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h49⟩, h55⟩, h130⟩, h132⟩, h139⟩, h143⟩, h145⟩, h148⟩, h150⟩, h166⟩, h168⟩, h175⟩, h177⟩, h184⟩, h188⟩, h190⟩, h272⟩, h296⟩, h298⟩, h305⟩, h309⟩, h311⟩, h322⟩, h324⟩, h331⟩, h335⟩, h337⟩, h348⟩, h350⟩, h355⟩, h357⟩, h364⟩, h368⟩, h370⟩, h374⟩, h376⟩, h380⟩, h382⟩, h389⟩, h393⟩, h399⟩, h401⟩, h404⟩, h406⟩, h410⟩, h412⟩, h453⟩, h455⟩, h459⟩, h461⟩, h483⟩, h485⟩, h494⟩, h496⟩, h503⟩, h505⟩, h512⟩, h514⟩, h521⟩, h524⟩, h526⟩, h608⟩, h612⟩, h614⟩, h618⟩, h620⟩, h631⟩, h633⟩, h640⟩, h642⟩, h646⟩, h648⟩, h659⟩, h661⟩, h668⟩, h670⟩, h675⟩, h677⟩, h684⟩, h688⟩, h690⟩, h697⟩, h701⟩, h703⟩, h706⟩, h708⟩, h733⟩, h736⟩, h738⟩, h742⟩, h744⟩, h748⟩, h750⟩, h757⟩, h759⟩, h766⟩, h806⟩
  exact ⟨h0, h49, h55, h130, h132, h139, h143, h145, h148, h150, h166, h168, h175, h177, h184, h188,
    h190, h272, h296, h298, h305, h309, h311, h322, h324, h331, h335, h337, h348, h350, h355, h357,
    h364, h368, h370, h374, h376, h380, h382, h389, h393, h399, h401, h404, h406, h410, h412, h453,
    h455, h459, h461, h483, h485, h494, h496, h503, h505, h512, h514, h521, h524, h526, h608, h612,
    h614, h618, h620, h631, h633, h640, h642, h646, h648, h659, h661, h668, h670, h675, h677, h684,
    h688, h690, h697, h701, h703, h706, h708, h733, h736, h738, h742, h744, h748, h750, h757, h759,
    h766, h806⟩

private theorem readU64_eq_zero_iff_readU32 (m : Mem) (a : BitVec 64) :
    readU64 m a = 0#64 ↔ readU32 m a = 0#32 ∧ readU32 m (a + 4#64) = 0#32 := by
  have ha0 : (a + 4#64) + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha1 : (a + 4#64) + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (a + 4#64) + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  have hsh : ∀ (b : BitVec 8) (k w i : Nat), k + 8 ≤ w → i < w →
      (BitVec.zeroExtend w b <<< BitVec.ofNat w k).getLsbD i =
        if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
    intro b k w i hkw hi
    have hk : (BitVec.ofNat w k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      exact Nat.lt_trans (by omega : k < w) Nat.lt_two_pow_self
    rw [show (BitVec.zeroExtend w b <<< BitVec.ofNat w k).getLsbD i = (BitVec.zeroExtend w b <<< k).getLsbD i by
      simp [BitVec.getLsbD_shiftLeft, hk], BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < k
    · simp [hi, hlt, show ¬(k ≤ i ∧ i < k + 8) by omega]
    · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
        BitVec.getLsbD_setWidth, show i - k < w by omega]
      by_cases h8 : i < k + 8
      · simp [show k ≤ i ∧ i < k + 8 by omega]
      · simp [show ¬(k ≤ i ∧ i < k + 8) by omega, BitVec.getLsbD_of_ge b (i - k) (by omega)]
  have h8z : ∀ (b : UInt8), b.toBitVec = 0#8 ↔ ∀ j, j < 8 → b.toBitVec.getLsbD j = false := fun b => by
    constructor
    · intro h j hj; rw [h]; simp
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [h j hj]; simp
  have hU64 : readU64 m a = 0#64 ↔
      (m a).toBitVec = 0#8 ∧ (m (a + 1#64)).toBitVec = 0#8 ∧ (m (a + 2#64)).toBitVec = 0#8 ∧
      (m (a + 3#64)).toBitVec = 0#8 ∧ (m (a + 4#64)).toBitVec = 0#8 ∧ (m (a + 5#64)).toBitVec = 0#8 ∧
      (m (a + 6#64)).toBitVec = 0#8 ∧ (m (a + 7#64)).toBitVec = 0#8 := by
    constructor
    · intro h
      have hg : ∀ i, i < 64 → (readU64 m a).getLsbD i = false := fun i hi => by rw [h]; simp
      refine ⟨(h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_,
              (h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_,
              (h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_⟩
      · have h0 := hg j (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, show j < 64 by omega, decide_true, Bool.true_and,
          hsh _ 8 64 j (by decide) (by omega), hsh _ 16 64 j (by decide) (by omega),
          hsh _ 24 64 j (by decide) (by omega), hsh _ 32 64 j (by decide) (by omega),
          hsh _ 40 64 j (by decide) (by omega), hsh _ 48 64 j (by decide) (by omega),
          hsh _ 56 64 j (by decide) (by omega), Bool.or_eq_false_iff] at h0
        exact h0.1.1.1.1.1.1.1
      · have h0 := hg (8 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 8 64 (8 + j) (by decide) (by omega),
          show 8 ≤ 8 + j ∧ 8 + j < 16 by omega, show 8 + j - 8 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.1.1.1.1.1.2
      · have h0 := hg (16 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 16 64 (16 + j) (by decide) (by omega),
          show 16 ≤ 16 + j ∧ 16 + j < 24 by omega, show 16 + j - 16 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.1.1.1.1.2
      · have h0 := hg (24 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 24 64 (24 + j) (by decide) (by omega),
          show 24 ≤ 24 + j ∧ 24 + j < 32 by omega, show 24 + j - 24 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.1.1.1.2
      · have h0 := hg (32 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 32 64 (32 + j) (by decide) (by omega),
          show 32 ≤ 32 + j ∧ 32 + j < 40 by omega, show 32 + j - 32 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.1.1.2
      · have h0 := hg (40 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 40 64 (40 + j) (by decide) (by omega),
          show 40 ≤ 40 + j ∧ 40 + j < 48 by omega, show 40 + j - 40 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.1.2
      · have h0 := hg (48 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 48 64 (48 + j) (by decide) (by omega),
          show 48 ≤ 48 + j ∧ 48 + j < 56 by omega, show 48 + j - 48 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.2
      · have h0 := hg (56 + j) (by omega); unfold readU64 at h0
        simp only [BitVec.getLsbD_or, hsh _ 56 64 (56 + j) (by decide) (by omega),
          show 56 ≤ 56 + j ∧ 56 + j < 64 by omega, show 56 + j - 56 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.2
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      unfold readU64; rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
  have hU32 : ∀ p, readU32 m p = 0#32 ↔
      (m p).toBitVec = 0#8 ∧ (m (p + 1#64)).toBitVec = 0#8 ∧
      (m (p + 2#64)).toBitVec = 0#8 ∧ (m (p + 3#64)).toBitVec = 0#8 := fun p => by
    constructor
    · intro h
      have hg : ∀ i, i < 32 → (readU32 m p).getLsbD i = false := fun i hi => by rw [h]; simp
      refine ⟨(h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_,
              (h8z _).mpr fun j hj => ?_, (h8z _).mpr fun j hj => ?_⟩
      · have h0 := hg j (by omega); unfold readU32 at h0
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, show j < 32 by omega, decide_true, Bool.true_and,
          hsh _ 8 32 j (by decide) (by omega), hsh _ 16 32 j (by decide) (by omega),
          hsh _ 24 32 j (by decide) (by omega), Bool.or_eq_false_iff] at h0
        exact h0.1.1.1
      · have h0 := hg (8 + j) (by omega); unfold readU32 at h0
        simp only [BitVec.getLsbD_or, hsh _ 8 32 (8 + j) (by decide) (by omega),
          show 8 ≤ 8 + j ∧ 8 + j < 16 by omega, show 8 + j - 8 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.1.2
      · have h0 := hg (16 + j) (by omega); unfold readU32 at h0
        simp only [BitVec.getLsbD_or, hsh _ 16 32 (16 + j) (by decide) (by omega),
          show 16 ≤ 16 + j ∧ 16 + j < 24 by omega, show 16 + j - 16 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.1.2
      · have h0 := hg (24 + j) (by omega); unfold readU32 at h0
        simp only [BitVec.getLsbD_or, hsh _ 24 32 (24 + j) (by decide) (by omega),
          show 24 ≤ 24 + j ∧ 24 + j < 32 by omega, show 24 + j - 24 = j by omega, ↓reduceIte,
          Bool.or_eq_false_iff] at h0
        exact h0.2
    · rintro ⟨h0, h1, h2, h3⟩
      unfold readU32; rw [h0, h1, h2, h3]; rfl
  rw [hU64, hU32 a, hU32 (a + 4#64), ha0, ha1, ha2]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨⟨h0, h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩⟩; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 := congrArg (fun v => v.getLsbD i) h; simp [BitVec.getLsbD_or] at h0 ⊢; first | exact h0.1 | exact h0.2)
  · rintro ⟨rfl, rfl⟩; rfl

private theorem qa_epilogue_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : QaCfg prog) (hf : 20 ≤ fuel)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hR14 : st.r14 = init.rsi) (hRbp : st.rbp = init.rsp0 - 48#64)
    (hRsp : st.rsp = init.rsp0 - 128#64) (hRsp0 : st.rsp0 = init.rsp0)
    (hAlloc : st.stackAlloc = 128) (hStk : st.stack = [])
    (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 766 retAddr st = some post ∧
      post.rax = st.r8 ∧ readU64 post.mem init.rsi = st.r8 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  have hSplit : qa_bb_766 = [
      .store .w64 { base := some .r14, index := none, disp := none } .r8,
      .store .w64 { base := some .r14, index := none, disp := some 8#64 } .r9,
      .load .w64 .rax { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 },
      .store .w64 { base := some .r14, index := none, disp := some 16#64 } .rax,
      .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 },
      .store .w64 { base := some .r14, index := none, disp := some 24#64 } .rax,
      .movRR .w64 .rax .r8 ] ++ epilogue6 (BitVec.ofNat 64 80) := rfl
  have hAudWr : ∀ d : Nat, d ≤ 24 → inAnyRangeSpanB (init.rsi + BitVec.ofNat 64 d) 8 [(init.rsi, 32#64)] = true := fun d hd => by
    have h1 : inRangeSpanB (init.rsi + BitVec.ofNat 64 d) 8 (init.rsi, 32#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide)
        (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    change inRangeSpanB _ _ _ || false = true; rw [h1]; rfl
  have hW0 : inAnyRangeSpanB init.rsi 8 [(init.rsi, 32#64)] = true := by
    have := hAudWr 0 (by decide); rwa [BitVec.add_zero] at this
  have hW1 := hAudWr 8 (by decide)
  have hW2 := hAudWr 16 (by decide)
  have hW3 := hAudWr 24 (by decide)
  have hD8 : (init.rsp0 - 48#64) + 0xfffffffffffffff8#64 = init.rsp0 - 56#64 := by
    rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
        bv64_add_neg_disp _ 8 (by decide), bv64_sub_sub_nat init.rsp0 48 8 (by decide)]
  have hD32 : (init.rsp0 - 48#64) + 0xffffffffffffffe0#64 = init.rsp0 - 80#64 := by
    rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl,
        bv64_add_neg_disp _ 32 (by decide), bv64_sub_sub_nat init.rsp0 48 32 (by decide)]
  let m1 := writeU64 st.mem init.rsi st.r8
  let m2 := writeU64 m1 (init.rsi + 8#64) st.r9
  let vPop := readU64 st.stackMem (init.rsp0 - 56#64)
  let m3 := writeU64 m2 (init.rsi + 16#64) vPop
  let vGr := readU64 st.stackMem (init.rsp0 - 80#64)
  let m4 := writeU64 m3 (init.rsi + 24#64) vGr
  have hRdPop : readMem64Checked { st with mem := m2 } (init.rsp0 - 56#64) = (vPop, { st with mem := m2 }) := by
    have hA : init.rsp0 - 56#64 = ({ st with mem := m2 }).rsp0 - BitVec.ofNat 64 56 := by dsimp only; rw [hRsp0]
    rw [hA]
    have hR := readMem64Checked_stack (st := { st with mem := m2 }) (stackBytes := 128) (k := 56)
      (by decide) (by decide) (by dsimp only; rw [hRsp, hRsp0]) hAlloc
      (by dsimp only; rw [hRsp0, hRd]; exact hRdDisj) (by dsimp only; rw [hRsp0, hWr]; exact hWrDisj) (by decide) (by decide)
    rw [hR]; dsimp only; rw [hRsp0]
  have hRdGr : readMem64Checked { st with mem := m3, rax := vPop } (init.rsp0 - 80#64) =
      (vGr, { st with mem := m3, rax := vPop }) := by
    have hA : init.rsp0 - 80#64 = ({ st with mem := m3, rax := vPop }).rsp0 - BitVec.ofNat 64 80 := by dsimp only; rw [hRsp0]
    rw [hA]
    have hR := readMem64Checked_stack (st := { st with mem := m3, rax := vPop }) (stackBytes := 128) (k := 80)
      (by decide) (by decide) (by dsimp only; rw [hRsp, hRsp0]) hAlloc
      (by dsimp only; rw [hRsp0, hRd]; exact hRdDisj) (by dsimp only; rw [hRsp0, hWr]; exact hWrDisj) (by decide) (by decide)
    rw [hR]; dsimp only; rw [hRsp0]
  have hPre : execStraight [
      .store .w64 { base := some .r14, index := none, disp := none } .r8,
      .store .w64 { base := some .r14, index := none, disp := some 8#64 } .r9,
      .load .w64 .rax { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 },
      .store .w64 { base := some .r14, index := none, disp := some 16#64 } .rax,
      .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 },
      .store .w64 { base := some .r14, index := none, disp := some 24#64 } .rax,
      .movRR .w64 .rax .r8 ] st = some { st with mem := m4, rax := st.r8 } := by
    rw [execStraight_store64_caller (a := init.rsi) (by simp [evalMemAddr, getReg64, hR14]) (by exact hWr) hW0]; dsimp only [getReg64]
    rw [execStraight_store64_caller (a := init.rsi + 8#64) (by simp [evalMemAddr, getReg64, hR14]) (by exact hWr) hW1]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 56)
      (by simp [evalMemAddr, getReg64, hRbp, hD8]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
      (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hRd) (by exact hWr)]; dsimp only [setReg64]
    rw [execStraight_store64_caller (a := init.rsi + 16#64) (by simp [evalMemAddr, getReg64, hR14]) (by exact hWr) hW2]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 80)
      (by simp [evalMemAddr, getReg64, hRbp, hD32]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
      (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hRd) (by exact hWr)]; dsimp only [setReg64]
    rw [execStraight_store64_caller (a := init.rsi + 24#64) (by simp [evalMemAddr, getReg64, hR14]) (by exact hWr) hW3]; dsimp only [getReg64]
    rfl
  obtain ⟨st', hEp, hax, hbx, hbp, h12, h13, h14, h15, hsp, hal, hsk, hdi, hfl, hm⟩ :=
    execEpilogue6_ok (st := { st with mem := m4, rax := st.r8 }) (init := init) (frame := 80)
      (by decide) hRsp hAlloc hStk hDirty hFault hSaved
  have hS : execStraight qa_bb_766 st = some st' := by
    rw [hSplit, execStraight_append, hPre]; exact hEp
  apply execUnifiedLoop_via_block c.h766 hS (by simp [qa_bb_766]; omega)
  have hf1 : fuel - qa_bb_766.length = (fuel - 15) + 1 := by simp [qa_bb_766]; omega
  rw [hf1, execUnifiedLoop_ret c.h806 hdi hsk hal hfl]
  have hAud0 : readU64 m4 init.rsi = st.r8 := by
    dsimp only [m4, m3, m2, m1]
    rw [readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_same _ _ _ (by omega)]
  exact ⟨_, rfl, hax, by rw [hm, hAud0], hbx, hbp, h12, h13, h14, h15, by rw [hsp], rfl⟩

/-- Fast exit from PC `684` (post-tier check): if `r8 ≠ 0` jumps directly to epilogue;
    if `r8 = 0` runs Loop 2 (`PC 697..736`, 4 iterations checking trailing unused slots + `reserved_zero`)
    and returns `0` iff `reserved_zero = 0 ∧ unusedSlotsZero inp`, else `-14`. -/
private theorem qa_post_tier_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : QaCfg prog) (hf : 98 ≤ fuel)
    (hReqNW : init.rdi.toNat + 128 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 128#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi) (hR14 : st.r14 = init.rsi)
    (hR12 : st.r12 = readU64 init.mem0 (init.rdi + 80#64))
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 128#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 128)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init)
    (hResv : readU64 st.stackMem (init.rsp0 - 128#64) = readU64 init.mem0 (init.rdi + 120#64)) :
    let inp := quorumInputOfMem init.mem0 init.rdi init.rdx
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 684 retAddr st = some post ∧
      post.rax = (if st.r8 = 0#64 then
                    if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                  else st.r8) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro inp
  have hRspGe : 128 ≤ init.rsp0.toNat := hRdDisj.1
  apply execUnifiedLoop_via_block c.h684 (st' := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
    (by unfold qa_bb_684 execStraight; rfl) (by simp [qa_bb_684]; omega)
  have hf1 : fuel - qa_bb_684.length = (fuel - 2) + 1 := by simp [qa_bb_684]; omega
  rw [hf1]
  by_cases hr8 : st.r8 = 0#64
  · rw [execUnifiedLoop_jcc_false c.h688 (by simp [bv64_subFlags_eq_ne, hr8])]
    -- PC 690: `r11 := [rbp-80] (= reserved_zero); r10 := 0`
    have hD80 : (init.rsp0 - 48#64) + 0xffffffffffffffb0#64 = init.rsp0 - 128#64 := by
      rw [show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
          bv64_add_neg_disp _ 80 (by decide), bv64_sub_sub_nat init.rsp0 48 80 (by decide)]
    have hRdResv : readMem64Checked { st with flags := X86_64MemSem.subFlags st.r8 0#64 } (init.rsp0 - 128#64) =
        (readU64 init.mem0 (init.rdi + 120#64), { st with flags := X86_64MemSem.subFlags st.r8 0#64 }) := by
      have hA : init.rsp0 - 128#64 = ({ st with flags := X86_64MemSem.subFlags st.r8 0#64 }).rsp0 - BitVec.ofNat 64 128 := by dsimp only; rw [hRsp0]
      rw [hA]
      have hR := readMem64Checked_stack (st := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
        (stackBytes := 128) (k := 128) (by decide) (by decide) (by dsimp only; rw [hRsp, hRsp0]) hAlloc
        (by dsimp only; rw [hRsp0, hRd]; exact hRdDisj) (by dsimp only; rw [hRsp0, hWr]; exact hWrDisj) (by decide) (by decide)
      rw [hR]; dsimp only; rw [hRsp0, hResv]
    have hS690 : ∃ s0, execStraight qa_bb_690 { st with flags := X86_64MemSem.subFlags st.r8 0#64 } = some s0 ∧
        s0.rdi = init.rdi ∧ s0.r14 = init.rsi ∧ s0.r12 = readU64 init.mem0 (init.rdi + 80#64) ∧
        s0.r8 = 0#64 ∧ s0.r11 = readU64 init.mem0 (init.rdi + 120#64) ∧ s0.r10 = 0#64 ∧
        s0.rbp = init.rsp0 - 48#64 ∧ s0.rsp = init.rsp0 - 128#64 ∧ s0.rsp0 = init.rsp0 ∧
        s0.stackAlloc = 128 ∧ s0.stack = [] ∧ s0.rspDirty = false ∧ s0.fault = false ∧
        s0.mem = init.mem0 ∧ s0.readable = init.readable ∧ s0.writable = [(init.rsi, 32#64)] ∧
        s0.stackMem = st.stackMem := by
      unfold qa_bb_690
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 128)
        (by simp [evalMemAddr, getReg64, hRbp, hD80]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
        (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hRd) (by exact hWr)]; dsimp only [setReg64]
      simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, getReg64, setReg64, aluEval,
        hRdi, hR14, hR12, hRbp, hRsp, hRsp0, hAlloc, hStk, hDirty, hFault, hMem, hRd, hWr, hr8, hResv]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s0, hE690, h0di, h014, h012, h0r8, h0r11, h0r10, h0bp, h0sp, h0sp0, h0al, h0sk, h0d, h0f, h0m, h0rd, h0wr, h0sm⟩ := hS690
    apply execUnifiedLoop_via_block c.h690 hE690 (by simp [qa_bb_690]; omega)
    -- Loop 2 (`PC 697..736`, 4 iterations checking trailing unused slots + `reserved_zero`)
    -- Proved for arbitrary `k ≤ 4` by downward induction on `rem = 4 - k`!
    have hFrom697 : ∀ (rem : Nat) (f' : Nat) (s : MemState), rem ≤ 4 → 30 + 16 * rem ≤ f' →
        s.rdi = init.rdi → s.r14 = init.rsi → s.r12 = readU64 init.mem0 (init.rdi + 80#64) →
        s.r8 = 0#64 → s.r10 = BitVec.ofNat 64 (4 - rem) →
        s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 → s.rsp0 = init.rsp0 →
        s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
        s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
        s.stackMem = st.stackMem →
        (s.r11 = 0#64 ↔
          inp.reserved_zero = 0 ∧
          (0 < 4 - rem → inp.sig_count ≤ 0 → slotIsZero inp.slot0) ∧
          (1 < 4 - rem → inp.sig_count ≤ 1 → slotIsZero inp.slot1) ∧
          (2 < 4 - rem → inp.sig_count ≤ 2 → slotIsZero inp.slot2) ∧
          (3 < 4 - rem → inp.sig_count ≤ 3 → slotIsZero inp.slot3)) →
        ∃ post : MemAbiPostState,
          execUnifiedLoop f' prog 697 retAddr s = some post ∧
          post.rax = (if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)) ∧
          readU64 post.mem init.rsi = post.rax ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
      intro rem
      induction rem with
      | zero =>
          intro f' s _ hf' hdi h14 h12 hr8' hr10 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm hInv
          apply execUnifiedLoop_via_block c.h697 (st' := { s with flags := X86_64MemSem.subFlags s.r10 4#64 })
            (by unfold qa_bb_697 execStraight; rfl) (by simp [qa_bb_697]; omega)
          have hf0 : f' - qa_bb_697.length = (f' - 2) + 1 := by simp [qa_bb_697]; omega
          rw [hf0, execUnifiedLoop_jcc_true c.h701 (by dsimp only; rw [hr10]; rfl)]
          apply execUnifiedLoop_via_block c.h738 (st' := { s with flags := X86_64MemSem.subFlags s.r11 0#64 })
            (by unfold qa_bb_738 execStraight; rfl) (by simp [qa_bb_738]; omega)
          have hf2 : f' - 2 - qa_bb_738.length = (f' - 4) + 1 := by simp [qa_bb_738]; omega
          rw [hf2]
          have hAllEq : s.r11 = 0#64 ↔ inp.reserved_zero = 0 ∧ unusedSlotsZero inp := by
            rw [hInv]; unfold unusedSlotsZero; simp
          by_cases h11 : s.r11 = 0#64
          · rw [execUnifiedLoop_jcc_false c.h742 (by simp [bv64_subFlags_eq_ne, h11])]
            have hD32 : (init.rsp0 - 48#64) + 0xffffffffffffffe0#64 = init.rsp0 - 80#64 := by
              rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl,
                  bv64_add_neg_disp _ 32 (by decide), bv64_sub_sub_nat init.rsp0 48 32 (by decide)]
            have hWrGr : writeMem64Checked { s with flags := X86_64MemSem.subFlags s.r11 0#64 } (init.rsp0 - 80#64) s.r13 =
                { s with flags := X86_64MemSem.subFlags s.r11 0#64,
                         stackMem := writeU64 st.stackMem (init.rsp0 - 80#64) s.r13 } := by
              have hA : init.rsp0 - 80#64 = ({ s with flags := X86_64MemSem.subFlags s.r11 0#64 }).rsp0 - BitVec.ofNat 64 80 := by dsimp only; rw [hsp0]
              rw [hA]
              have hW := writeMem64Checked_stack (st := { s with flags := X86_64MemSem.subFlags s.r11 0#64 })
                (stackBytes := 128) (k := 80) s.r13 (by decide) (by decide) (by dsimp only; rw [hsp, hsp0]) hal
                (by dsimp only; rw [hsp0, hwr]; exact hWrDisj) (by decide) (by decide)
              rw [hW]; dsimp only; rw [hsp0, hsm]
            apply execUnifiedLoop_via_block c.h744
              (st' := { s with flags := X86_64MemSem.subFlags s.r11 0#64,
                               stackMem := writeU64 st.stackMem (init.rsp0 - 80#64) s.r13 })
              (by
                unfold qa_bb_744
                rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 80)
                  (by simp [evalMemAddr, getReg64, hbp, hD32]) (by decide) (by decide) hWrDisj (by decide) (by decide)
                  (by exact hsp) (by exact hsp0) (by exact hal) (by exact hwr)]
                dsimp only [execStraight, getReg64]; rw [hsm])
              (by simp [qa_bb_744]; omega)
            have hf3 : f' - 4 - qa_bb_744.length = (f' - 6) + 1 := by simp [qa_bb_744]; omega
            rw [hf3, execUnifiedLoop_jmp c.h748]
            have hf4 : f' - 6 = (f' - 7) + 1 := by omega
            rw [hf4, execUnifiedLoop_jmp c.h757]
            have hEp := qa_epilogue_ok c (retAddr := retAddr) (fuel := f' - 7)
              (st := { s with flags := X86_64MemSem.subFlags s.r11 0#64,
                              stackMem := writeU64 st.stackMem (init.rsp0 - 80#64) s.r13 })
              (by omega) hAudNW h14 hbp hsp hsp0 hal hsk hd hfl hrd hwr
              hRdDisj hWrDisj (hSaved.writeSpill (by decide) (by omega) (by decide))
            rw [if_pos (hAllEq.mp h11)]
            obtain ⟨post, hEx, hax, haud, hRest⟩ := hEp
            dsimp only at hax haud; rw [hr8'] at hax haud
            exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

          · rw [execUnifiedLoop_jcc_true c.h742 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne h11])]
            apply execUnifiedLoop_via_block c.h750
              (st' := { s with r8 := 0xfffffffffffffff2#64, flags := X86_64MemSem.subFlags s.r11 0#64 })
              (by unfold qa_bb_750 execStraight; rfl) (by simp [qa_bb_750]; omega)
            have hf3 : f' - 4 - qa_bb_750.length = (f' - 6) + 1 := by simp [qa_bb_750]; omega
            rw [hf3, execUnifiedLoop_jmp c.h757]
            have hEp := qa_epilogue_ok c (retAddr := retAddr) (fuel := f' - 6)
              (st := { s with r8 := 0xfffffffffffffff2#64, flags := X86_64MemSem.subFlags s.r11 0#64 })
              (by omega) hAudNW h14 hbp hsp hsp0 hal hsk hd hfl hrd hwr
              hRdDisj hWrDisj (by dsimp only; rw [hsm]; exact hSaved)
            have hNotAll : ¬(inp.reserved_zero = 0 ∧ unusedSlotsZero inp) := fun ha => h11 (hAllEq.mpr ha)
            have hNeg14 : (0xfffffffffffffff2#64 : BitVec 64) = BitVec.ofInt 64 (-14) := rfl
            rw [if_neg hNotAll]; dsimp only at hEp; rw [hNeg14] at hEp
            obtain ⟨post, hEx, hax, haud, hRest⟩ := hEp
            exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

      | succ rem ih =>
          intro f' s hrem hf' hdi h14 h12 hr8' hr10 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm hInv
          let k := 4 - (rem + 1)
          have hkLt : k < 4 := by omega
          have hkSucc : 4 - rem = k + 1 := by omega
          have hKlt4 : BitVec.ult (BitVec.ofNat 64 k) 4#64 = true := by
            simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
          have hInc : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (4 - rem) := by
            rw [hkSucc]; apply BitVec.eq_of_toNat_eq
            rw [bv64_add_nat_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          apply execUnifiedLoop_via_block c.h697 (st' := { s with flags := X86_64MemSem.subFlags s.r10 4#64 })
            (by unfold qa_bb_697 execStraight; rfl) (by simp [qa_bb_697]; omega)
          have hf0 : f' - qa_bb_697.length = (f' - 2) + 1 := by simp [qa_bb_697]; omega
          rw [hf0, execUnifiedLoop_jcc_false c.h701 (by dsimp only; rw [hr10, bv64_subFlags_eq_ae, hKlt4]; rfl)]
          apply execUnifiedLoop_via_block c.h703 (st' := { s with flags := X86_64MemSem.subFlags s.r12 s.r10 })
            (by unfold qa_bb_703 execStraight; rfl) (by simp [qa_bb_703]; omega)
          have hf2 : f' - 2 - qa_bb_703.length = (f' - 4) + 1 := by simp [qa_bb_703]; omega
          rw [hf2]
          have hUleK : BitVec.ule s.r12 s.r10 = decide (inp.sig_count ≤ UInt64.ofNat k) := by
            apply Bool.eq_iff_iff.mpr
            rw [h12, hr10]; simp only [BitVec.ule, decide_eq_true_eq, inp, quorumInputOfMem,
              UInt64.le_iff_toBitVec_le, BitVec.le_def, UInt64.toBitVec_ofBitVec,
              show (UInt64.ofNat k).toBitVec = BitVec.ofNat 64 k from rfl,
              BitVec.toNat_ofNat]
            dsimp only [k]; rfl
          by_cases hLe : inp.sig_count ≤ UInt64.ofNat k
          · rw [execUnifiedLoop_jcc_false c.h706 (by dsimp only; rw [bv64_subFlags_eq_a, hUleK, decide_eq_true hLe]; rfl)]
            have hOffEq : ((BitVec.ofNat 64 k <<< 3#64) + 0x58#64) &&& 0x7f#64 = BitVec.ofNat 64 (88 + 8 * k) := by
              have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hk4 with hk | hk | hk | hk <;> (rw [hk]; rfl)
            have hInSlot : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 (88 + 8 * k)) 8 init.readable = true := by
              have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 (88 + 8 * k)) 8 (init.rdi, 128#64) = true :=
                inRangeSpanB_of_nat (by decide) (by decide) (by decide)
                  (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
              exact inAnyRangeSpanB_of_mem hReqRd h1
            have hS708 : ∃ s1, execStraight qa_bb_708 { s with flags := X86_64MemSem.subFlags s.r12 s.r10 } = some s1 ∧
                s1.rdi = init.rdi ∧ s1.r14 = init.rsi ∧ s1.r12 = readU64 init.mem0 (init.rdi + 80#64) ∧
                s1.r8 = 0#64 ∧ s1.r10 = BitVec.ofNat 64 k ∧
                s1.r11 = (s.r11 ||| readU64 init.mem0 (init.rdi + BitVec.ofNat 64 (88 + 8 * k))) ∧
                s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 128#64 ∧ s1.rsp0 = init.rsp0 ∧
                s1.stackAlloc = 128 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
                s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
                s1.stackMem = st.stackMem := by
              have hSplit708 : qa_bb_708 = [
                  .movRR (.w64) (.rsi) (.r10), .shift (.w64) (.shl) (.rsi) (.imm 3),
                  .lea (.w64) (.rbx) { base := some (.rsi), index := none, disp := some 0x0000000000000058#64 },
                  .movRR (.w64) (.rsi) (.rbx), .aluRI (.w64) (.and) (.rsi) 0x000000000000007f#64
                ] ++ [
                  .load (.w64) (.rbx) { base := some (.rdi), index := some (.rsi, 0), disp := none },
                  .aluRR (.w64) (.or) (.r11) (.rbx)
                ] := rfl
              rw [hSplit708, execStraight_append]
              have hP1 : execStraight [
                  .movRR (.w64) (.rsi) (.r10), .shift (.w64) (.shl) (.rsi) (.imm 3),
                  .lea (.w64) (.rbx) { base := some (.rsi), index := none, disp := some 0x0000000000000058#64 },
                  .movRR (.w64) (.rsi) (.rbx), .aluRI (.w64) (.and) (.rsi) 0x000000000000007f#64
                ] { s with flags := X86_64MemSem.subFlags s.r12 s.r10 } =
                some { s with rsi := BitVec.ofNat 64 (88 + 8 * k), rbx := (BitVec.ofNat 64 k <<< 3#64) + 0x58#64,
                              flags := X86_64MemSem.logicFlags (BitVec.ofNat 64 (88 + 8 * k)) } := by
                unfold execStraight
                simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, aluEval, execShift64,
                  hr10, BitVec.add_zero, BitVec.zero_add, show BitVec.ofNat 64 (Nat.mod 3 64) = 3#64 from rfl]
                dsimp only [k] at hOffEq ⊢; rw [hOffEq]
              rw [hP1]; dsimp only
              rw [execStraight_load64_caller (a := init.rdi + BitVec.ofNat 64 (88 + 8 * k))
                (by simp [evalMemAddr, getReg64, hdi]) (by exact hrd) hInSlot]; dsimp only [setReg64]
              simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval,
                hdi, h14, h12, hr8', hr10, hbp, hsp, hsp0, hal, hsk, hd, hfl, hm, hrd, hwr, hsm]
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨s1, hE708, h1di, h114, h112, h1r8, h1r10, h1r11, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1sm⟩ := hS708
            apply execUnifiedLoop_via_block c.h708 hE708 (by simp [qa_bb_708]; omega)
            apply execUnifiedLoop_via_block c.h733
              (st' := { s1 with r10 := BitVec.ofNat 64 (4 - rem),
                                flags := { X86_64MemSem.addFlags s1.r10 1#64 with cf := s1.flags.cf } })
              (by unfold qa_bb_733; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, h1r10, hInc])
              (by simp [qa_bb_708, qa_bb_733]; omega)
            have hf3 : f' - 4 - qa_bb_708.length - qa_bb_733.length = (f' - 13) + 1 := by simp [qa_bb_708, qa_bb_733]; omega
            rw [hf3, execUnifiedLoop_jmp c.h736]
            have hSlotZ : ∀ (off : BitVec 64),
                readU64 init.mem0 (init.rdi + off) = 0#64 ↔ slotIsZero (FleetStoreWorldRefineProof.sigSlotOfMem init.mem0 init.rdi off) := fun off => by
              rw [readU64_eq_zero_iff_readU32]
              unfold slotIsZero FleetStoreWorldRefineProof.sigSlotOfMem
              have hA : init.rdi + (off + 4#64) = (init.rdi + off) + 4#64 := (BitVec.add_assoc _ _ _).symm
              rw [hA]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
              · rintro ⟨h1, h2⟩; exact ⟨congrArg UInt32.toBitVec h1, congrArg UInt32.toBitVec h2⟩
            apply ih (f' - 13) { s1 with r10 := BitVec.ofNat 64 (4 - rem),
                                         flags := { X86_64MemSem.addFlags s1.r10 1#64 with cf := s1.flags.cf } }
              (by omega) (by omega) h1di h114 h112 h1r8 rfl h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
            rw [h1r11, bv64_or_eq_zero_iff, hInv, hSlotZ]
            have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk4 with hk0 | hk1 | hk2 | hk3
            · have hr3 : rem = 3 := by omega
              subst hr3; simp only [hk0, Nat.reduceSub, Nat.reduceMul, Nat.add_zero] at hLe ⊢
              unfold inp quorumInputOfMem at *; dsimp only at *
              constructor
              · rintro ⟨⟨hRz, _, _, _, _⟩, hS0⟩; exact ⟨hRz, fun _ _ => hS0, fun h => by omega, fun h => by omega, fun h => by omega⟩
              · rintro ⟨hRz, h0, _, _, _⟩; exact ⟨⟨hRz, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩, h0 (by decide) hLe⟩
            · have hr2 : rem = 2 := by omega
              subst hr2; simp only [hk1, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at hLe ⊢
              unfold inp quorumInputOfMem at *; dsimp only at *
              constructor
              · rintro ⟨⟨hRz, h0, _, _, _⟩, hS1⟩; exact ⟨hRz, fun _ => h0 (by decide), fun _ _ => hS1, fun h => by omega, fun h => by omega⟩
              · rintro ⟨hRz, h0, h1, _, _⟩; exact ⟨⟨hRz, fun _ => h0 (by decide), fun h => by omega, fun h => by omega, fun h => by omega⟩, h1 (by decide) hLe⟩
            · have hr1 : rem = 1 := by omega
              subst hr1; simp only [hk2, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at hLe ⊢
              unfold inp quorumInputOfMem at *; dsimp only at *
              constructor
              · rintro ⟨⟨hRz, h0, h1, _, _⟩, hS2⟩; exact ⟨hRz, fun _ => h0 (by decide), fun _ => h1 (by decide), fun _ _ => hS2, fun h => by omega⟩
              · rintro ⟨hRz, h0, h1, h2, _⟩; exact ⟨⟨hRz, fun _ => h0 (by decide), fun _ => h1 (by decide), fun h => by omega, fun h => by omega⟩, h2 (by decide) hLe⟩
            · have hr0 : rem = 0 := by omega
              subst hr0; simp only [hk3, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at hLe ⊢
              unfold inp quorumInputOfMem at *; dsimp only at *
              constructor
              · rintro ⟨⟨hRz, h0, h1, h2, _⟩, hS3⟩; exact ⟨hRz, fun _ => h0 (by decide), fun _ => h1 (by decide), fun _ => h2 (by decide), fun _ _ => hS3⟩
              · rintro ⟨hRz, h0, h1, h2, h3⟩; exact ⟨⟨hRz, fun _ => h0 (by decide), fun _ => h1 (by decide), fun _ => h2 (by decide), fun h => by omega⟩, h3 (by decide) hLe⟩
          · rw [execUnifiedLoop_jcc_true c.h706 (by dsimp only; rw [bv64_subFlags_eq_a, hUleK, decide_eq_false hLe]; rfl)]
            apply execUnifiedLoop_via_block c.h733
              (st' := { s with r10 := BitVec.ofNat 64 (4 - rem),
                               flags := { X86_64MemSem.addFlags s.r10 1#64 with cf := (X86_64MemSem.subFlags s.r12 s.r10).cf } })
              (by unfold qa_bb_733; simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64]; rw [hr10]; dsimp only [k] at hInc; rw [hInc, ← hr10]) (by simp [qa_bb_733]; omega)
            have hf3 : f' - 4 - qa_bb_733.length = (f' - 6) + 1 := by simp [qa_bb_733]; omega
            rw [hf3, execUnifiedLoop_jmp c.h736]
            apply ih (f' - 6) { s with r10 := BitVec.ofNat 64 (4 - rem),
                                       flags := { X86_64MemSem.addFlags s.r10 1#64 with cf := (X86_64MemSem.subFlags s.r12 s.r10).cf } }
              (by omega) (by omega) hdi h14 h12 hr8' rfl hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm
            rw [hInv]
            have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk4 with hk0 | hk1 | hk2 | hk3
            · have hr3 : rem = 3 := by omega
              subst hr3; simp only [hk0] at hLe ⊢; constructor <;> intro h <;> exact ⟨h.1, fun _ hle => absurd hle hLe, fun hlt => absurd hlt (by omega), fun hlt => absurd hlt (by omega), fun hlt => absurd hlt (by omega)⟩
            · have hr2 : rem = 2 := by omega
              subst hr2; simp only [hk1] at hLe ⊢; constructor <;> intro h <;> exact ⟨h.1, fun _ => h.2.1 (by omega), fun _ hle => absurd hle hLe, fun hlt => absurd hlt (by omega), fun hlt => absurd hlt (by omega)⟩
            · have hr1 : rem = 1 := by omega
              subst hr1; simp only [hk2] at hLe ⊢; constructor <;> intro h <;> exact ⟨h.1, fun _ => h.2.1 (by omega), fun _ => h.2.2.1 (by omega), fun _ hle => absurd hle hLe, fun hlt => absurd hlt (by omega)⟩
            · have hr0 : rem = 0 := by omega
              subst hr0; simp only [hk3] at hLe ⊢; constructor <;> intro h <;> exact ⟨h.1, fun _ => h.2.1 (by omega), fun _ => h.2.2.1 (by omega), fun _ => h.2.2.2.1 (by omega), fun _ hle => absurd hle hLe⟩
    have hRes := hFrom697 4 (fuel - 2 - qa_bb_690.length) s0 (by decide) (by simp [qa_bb_690]; omega)
      h0di h014 h012 h0r8 h0r10 h0bp h0sp h0sp0 h0al h0sk h0d h0f h0m h0rd h0wr h0sm
      (by rw [h0r11]; simp only [Nat.sub_self, Nat.not_lt_zero, false_implies, and_true]; constructor
          · intro h0; unfold inp quorumInputOfMem; dsimp only; rw [h0]; rfl
          · intro h0; exact congrArg UInt64.toBitVec h0)
    rw [if_pos hr8]; exact hRes
  · rw [execUnifiedLoop_jcc_true c.h688 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
    have hf2 : fuel - 2 = (fuel - 3) + 1 := by omega
    rw [hf2, execUnifiedLoop_jmp c.h757]
    have hEp := qa_epilogue_ok c (retAddr := retAddr) (fuel := fuel - 3)
      (st := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
      (by omega) hAudNW hR14 hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
    rw [if_neg hr8]
    obtain ⟨post, hEx, hax, haud, hRest⟩ := hEp
    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩


/-- Tier check at PC `608`: if `r8 ≠ 0`, jumps to `684 -> ret`; if `r8 = 0` (with `action_tier ≤ 2`
    and `[rbp-8] = popcount4(r9)`), enforces Tier 0 (`mask &&& 1 ≠ 0` else `-11`),
    Tier 1 (`mask &&& 5 ≠ 0` else `-12`), Tier 2 (`popcount4 mask ≥ 2` else `-13`), then calls `qa_post_tier_ok`! -/
private theorem qa_tier_check_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : QaCfg prog) (hf : 112 ≤ fuel)
    (hReqNW : init.rdi.toNat + 128 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 128#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi) (hR14 : st.r14 = init.rsi)
    (hR15 : st.r15 = readU64 init.mem0 (init.rdi + 0#64))
    (hR12 : st.r12 = readU64 init.mem0 (init.rdi + 80#64))
    (hTierLe : st.r8 = 0#64 → st.r15.toNat ≤ 2)
    (hPopEq : st.r8 = 0#64 → readU64 st.stackMem (init.rsp0 - 56#64) = BitVec.ofNat 64 (popcount4 (UInt64.ofBitVec st.r9)))
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 128#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 128)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init)
    (hResv : readU64 st.stackMem (init.rsp0 - 128#64) = readU64 init.mem0 (init.rdi + 120#64)) :
    let inp := quorumInputOfMem init.mem0 init.rdi init.rdx
    let mask := UInt64.ofBitVec st.r9
    let tierDec : Int :=
      if inp.action_tier = 0 then (if (mask &&& 1) ≠ 0 then 0 else -11)
      else if inp.action_tier = 1 then (if (mask &&& 5) ≠ 0 then 0 else -12)
      else (if 2 ≤ popcount4 mask then 0 else -13)
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 608 retAddr st = some post ∧
      post.rax = (if st.r8 = 0#64 then
                    if tierDec = 0 then
                      if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                    else BitVec.ofInt 64 tierDec
                  else st.r8) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro inp mask tierDec
  apply execUnifiedLoop_via_block c.h608 (st' := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
    (by unfold qa_bb_608 execStraight; rfl) (by simp [qa_bb_608]; omega)
  have hf1 : fuel - qa_bb_608.length = (fuel - 2) + 1 := by simp [qa_bb_608]; omega
  rw [hf1]
  by_cases hr8 : st.r8 = 0#64
  · rw [execUnifiedLoop_jcc_false c.h612 (by simp [bv64_subFlags_eq_ne, hr8])]
    apply execUnifiedLoop_via_block c.h614 (st' := { st with flags := X86_64MemSem.subFlags st.r15 0#64 })
      (by unfold qa_bb_614 execStraight; rfl) (by simp [qa_bb_614]; omega)
    have hf2 : fuel - 2 - qa_bb_614.length = (fuel - 4) + 1 := by simp [qa_bb_614]; omega
    rw [hf2]
    have hT0Iff : st.r15 = 0#64 ↔ inp.action_tier = 0 := by
      unfold inp quorumInputOfMem; rw [hR15]; constructor
      · intro h; rw [h]; rfl
      · intro h; exact congrArg UInt64.toBitVec h
    have hT1Iff : st.r15 = 1#64 ↔ inp.action_tier = 1 := by
      unfold inp quorumInputOfMem; rw [hR15]; constructor
      · intro h; rw [h]; rfl
      · intro h; exact congrArg UInt64.toBitVec h
    by_cases ht0 : st.r15 = 0#64
    · rw [execUnifiedLoop_jcc_false c.h618 (by simp [bv64_subFlags_eq_ne, ht0])]
      apply execUnifiedLoop_via_block c.h620
        (st' := { st with r10 := st.r9 &&& 1#64, flags := X86_64MemSem.subFlags (st.r9 &&& 1#64) 0#64 })
        (by unfold qa_bb_620 execStraight; rfl) (by simp [qa_bb_620]; omega)
      have hf3 : fuel - 4 - qa_bb_620.length = (fuel - 8) + 1 := by simp [qa_bb_620]; omega
      rw [hf3]
      have hM1Iff : (st.r9 &&& 1#64) = 0#64 ↔ (mask &&& 1) = 0 := by
        constructor
        · intro h; apply UInt64.eq_of_toBitVec_eq; exact h
        · intro h; exact congrArg UInt64.toBitVec h
      by_cases hm1 : (st.r9 &&& 1#64) = 0#64
      · rw [execUnifiedLoop_jcc_false c.h631 (by simp [bv64_subFlags_eq_ne, hm1])]
        apply execUnifiedLoop_via_block c.h633
          (st' := { st with r10 := st.r9 &&& 1#64, r8 := 0xfffffffffffffff5#64,
                            flags := X86_64MemSem.subFlags (st.r9 &&& 1#64) 0#64 })
          (by unfold qa_bb_633 execStraight; rfl) (by simp [qa_bb_633]; omega)
        have hf4 : fuel - 8 - qa_bb_633.length = (fuel - 10) + 1 := by simp [qa_bb_633]; omega
        rw [hf4, execUnifiedLoop_jmp c.h640]
        have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 10)
          (st := { st with r10 := st.r9 &&& 1#64, r8 := 0xfffffffffffffff5#64,
                           flags := X86_64MemSem.subFlags (st.r9 &&& 1#64) 0#64 })
          (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR12
          hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
        have hNeg11 : (0xfffffffffffffff5#64 : BitVec 64) = BitVec.ofInt 64 (-11) := rfl
        have hNe0 : (0xfffffffffffffff5#64 : BitVec 64) ≠ 0#64 := by decide
        simpa [hr8, tierDec, hT0Iff.mp ht0, hM1Iff.mp hm1, hNe0, hNeg11] using hP
      · rw [execUnifiedLoop_jcc_true c.h631 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hm1])]
        have hf4 : fuel - 8 = (fuel - 9) + 1 := by omega
        rw [hf4, execUnifiedLoop_jmp c.h640]
        have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 9)
          (st := { st with r10 := st.r9 &&& 1#64, flags := X86_64MemSem.subFlags (st.r9 &&& 1#64) 0#64 })
          (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR12
          hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
        have hm1' : (mask &&& 1) ≠ 0 := fun h => hm1 (hM1Iff.mpr h)
        simpa [hr8, tierDec, hT0Iff.mp ht0, hm1'] using hP
    · rw [execUnifiedLoop_jcc_true c.h618 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne ht0])]
      apply execUnifiedLoop_via_block c.h642 (st' := { st with flags := X86_64MemSem.subFlags st.r15 1#64 })
        (by unfold qa_bb_642 execStraight; rfl) (by simp [qa_bb_642]; omega)
      have hf3 : fuel - 4 - qa_bb_642.length = (fuel - 6) + 1 := by simp [qa_bb_642]; omega
      rw [hf3]
      have ht0' : inp.action_tier ≠ 0 := fun h => ht0 (hT0Iff.mpr h)
      by_cases ht1 : st.r15 = 1#64
      · rw [execUnifiedLoop_jcc_false c.h646 (by rw [bv64_subFlags_eq_ne, ht1]; rfl)]
        apply execUnifiedLoop_via_block c.h648
          (st' := { st with r10 := st.r9 &&& 5#64, flags := X86_64MemSem.subFlags (st.r9 &&& 5#64) 0#64 })
          (by unfold qa_bb_648 execStraight; rfl) (by simp [qa_bb_648]; omega)
        have hf4 : fuel - 6 - qa_bb_648.length = (fuel - 10) + 1 := by simp [qa_bb_648]; omega
        rw [hf4]
        have hM5Iff : (st.r9 &&& 5#64) = 0#64 ↔ (mask &&& 5) = 0 := by
          constructor
          · intro h; apply UInt64.eq_of_toBitVec_eq; exact h
          · intro h; exact congrArg UInt64.toBitVec h
        by_cases hm5 : (st.r9 &&& 5#64) = 0#64
        · rw [execUnifiedLoop_jcc_false c.h659 (by simp [bv64_subFlags_eq_ne, hm5])]
          apply execUnifiedLoop_via_block c.h661
            (st' := { st with r10 := st.r9 &&& 5#64, r8 := 0xfffffffffffffff4#64,
                              flags := X86_64MemSem.subFlags (st.r9 &&& 5#64) 0#64 })
            (by unfold qa_bb_661 execStraight; rfl) (by simp [qa_bb_661]; omega)
          have hf5 : fuel - 10 - qa_bb_661.length = (fuel - 12) + 1 := by simp [qa_bb_661]; omega
          rw [hf5, execUnifiedLoop_jmp c.h668]
          have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 12)
            (st := { st with r10 := st.r9 &&& 5#64, r8 := 0xfffffffffffffff4#64,
                             flags := X86_64MemSem.subFlags (st.r9 &&& 5#64) 0#64 })
            (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR12
            hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
          have hNeg12 : (0xfffffffffffffff4#64 : BitVec 64) = BitVec.ofInt 64 (-12) := rfl
          have hNe0 : (0xfffffffffffffff4#64 : BitVec 64) ≠ 0#64 := by decide
          simpa [hr8, tierDec, ht0', hT1Iff.mp ht1, hM5Iff.mp hm5, hNe0, hNeg12] using hP
        · rw [execUnifiedLoop_jcc_true c.h659 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hm5])]
          have hf5 : fuel - 10 = (fuel - 11) + 1 := by omega
          rw [hf5, execUnifiedLoop_jmp c.h668]
          have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 11)
            (st := { st with r10 := st.r9 &&& 5#64, flags := X86_64MemSem.subFlags (st.r9 &&& 5#64) 0#64 })
            (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR12
            hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
          have hm5' : (mask &&& 5) ≠ 0 := fun h => hm5 (hM5Iff.mpr h)
          simpa [hr8, tierDec, ht0', hT1Iff.mp ht1, hm5'] using hP
      · rw [execUnifiedLoop_jcc_true c.h646 (by rw [bv64_subFlags_eq_ne, beq_false_of_ne ht1]; rfl)]
        have ht1' : inp.action_tier ≠ 1 := fun h => ht1 (hT1Iff.mpr h)
        have hD8 : (init.rsp0 - 48#64) + 0xfffffffffffffff8#64 = init.rsp0 - 56#64 := by
          rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
              bv64_add_neg_disp _ 8 (by decide), bv64_sub_sub_nat init.rsp0 48 8 (by decide)]
        have hRdPop : readMem64Checked { st with flags := X86_64MemSem.subFlags st.r15 1#64 } (init.rsp0 - 56#64) =
            (BitVec.ofNat 64 (popcount4 mask), { st with flags := X86_64MemSem.subFlags st.r15 1#64 }) := by
          have hA : init.rsp0 - 56#64 = ({ st with flags := X86_64MemSem.subFlags st.r15 1#64 }).rsp0 - BitVec.ofNat 64 56 := by dsimp only; rw [hRsp0]
          rw [hA]
          have hR := readMem64Checked_stack (st := { st with flags := X86_64MemSem.subFlags st.r15 1#64 })
            (stackBytes := 128) (k := 56) (by decide) (by decide) (by dsimp only; rw [hRsp, hRsp0]) hAlloc
            (by dsimp only; rw [hRsp0, hRd]; exact hRdDisj) (by dsimp only; rw [hRsp0, hWr]; exact hWrDisj) (by decide) (by decide)
          rw [hR]; dsimp only; rw [hRsp0, hPopEq hr8]
        apply execUnifiedLoop_via_block c.h670
          (st' := { st with flags := X86_64MemSem.subFlags (BitVec.ofNat 64 (popcount4 mask)) 2#64 })
          (by
            unfold qa_bb_670
            simp only [execStraight, execUnifiedInstr, execMemInstr]
            rw [show evalMemAddr { st with flags := X86_64MemSem.subFlags st.r15 1#64 }
              { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } = init.rsp0 - 56#64 from
              by simp [evalMemAddr, getReg64, hRbp, hD8], hRdPop]
            rfl)
          (by simp [qa_bb_670]; omega)
        have hf4 : fuel - 6 - qa_bb_670.length = (fuel - 8) + 1 := by simp [qa_bb_670]; omega
        rw [hf4]
        have hPopLe4 : popcount4 mask ≤ 4 := by
          unfold popcount4
          have h0 : (mask &&& 1).toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
          have h1 : ((mask >>> 1) &&& 1).toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
          have h2 : ((mask >>> 2) &&& 1).toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
          have h3 : ((mask >>> 3) &&& 1).toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
          omega
        have hPopNat : (BitVec.ofNat 64 (popcount4 mask)).toNat = popcount4 mask := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hp2 : 2 ≤ popcount4 mask
        · rw [execUnifiedLoop_jcc_true c.h675 (by simp [bv64_subFlags_eq_ae, BitVec.ult, hPopNat]; omega)]
          have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 8)
            (st := { st with flags := X86_64MemSem.subFlags (BitVec.ofNat 64 (popcount4 mask)) 2#64 })
            (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR12
            hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
          simpa [hr8, tierDec, ht0', ht1', hp2] using hP
        · rw [execUnifiedLoop_jcc_false c.h675 (by simp [bv64_subFlags_eq_ae, BitVec.ult, hPopNat]; omega)]
          apply execUnifiedLoop_via_block c.h677
            (st' := { st with r8 := 0xfffffffffffffff3#64,
                              flags := X86_64MemSem.subFlags (BitVec.ofNat 64 (popcount4 mask)) 2#64 })
            (by unfold qa_bb_677 execStraight; rfl) (by simp [qa_bb_677]; omega)
          have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 8 - qa_bb_677.length)
            (st := { st with r8 := 0xfffffffffffffff3#64,
                             flags := X86_64MemSem.subFlags (BitVec.ofNat 64 (popcount4 mask)) 2#64 })
            (by simp [qa_bb_677]; omega)
            hReqNW hAudNW hReqRd hRdi hR14 hR12 hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
          have hNeg13 : (0xfffffffffffffff3#64 : BitVec 64) = BitVec.ofInt 64 (-13) := rfl
          have hNe0 : (0xfffffffffffffff3#64 : BitVec 64) ≠ 0#64 := by decide
          simpa [hr8, tierDec, ht0', ht1', hp2, hNe0, hNeg13] using hP
  · rw [execUnifiedLoop_jcc_true c.h612 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
    have hP := qa_post_tier_ok c (retAddr := retAddr) (fuel := fuel - 2)
      (st := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
      (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR12
      hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr hRdDisj hWrDisj hSaved hResv
    simpa [hr8] using hP

/-- Helper: `BitVec.zeroExtend 64 (readU32 m a)` equals `UInt32.toUInt64.toBitVec`. -/
private theorem bv64_zext_u32_toNat (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).toNat = x.toNat := by
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (by decide))]

/-- Loop 1 (`PC 399..608`): iterates `rbx = 0..sig_count` (`1 ≤ sig_count ≤ 4`) matching `evalSigSlots inp`
    1-to-1, then computes the exact 4-bit popcount into `[rbp-8]` and hands off to `qa_tier_check_ok`! -/
private theorem qa_loop1_and_popcount_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : QaCfg prog) (hf : 300 ≤ fuel)
    (hReqNW : init.rdi.toNat + 128 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 128#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi) (hR14 : st.r14 = init.rsi)
    (hR15 : st.r15 = readU64 init.mem0 (init.rdi + 0#64))
    (hR12 : st.r12 = readU64 init.mem0 (init.rdi + 80#64))
    (hR8 : st.r8 = 0#64) (hR9 : st.r9 = 0#64)
    (hTierLe : st.r15.toNat ≤ 2) (hSigLo : 1 ≤ st.r12.toNat) (hSigHi : st.r12.toNat ≤ 4)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 128#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 128)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init)
    (hResv : readU64 st.stackMem (init.rsp0 - 128#64) = readU64 init.mem0 (init.rdi + 120#64)) :
    let inp := quorumInputOfMem init.mem0 init.rdi init.rdx
    let slotRes := evalSigSlots inp
    let mask := slotRes.2
    let tierDec : Int :=
      if inp.action_tier = 0 then (if (mask &&& 1) ≠ 0 then 0 else -11)
      else if inp.action_tier = 1 then (if (mask &&& 5) ≠ 0 then 0 else -12)
      else (if 2 ≤ popcount4 mask then 0 else -13)
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 399 retAddr st = some post ∧
      post.rax = (if slotRes.1 = 0 then
                    if tierDec = 0 then
                      if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                    else BitVec.ofInt 64 tierDec
                  else BitVec.ofInt 64 slotRes.1) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro inp slotRes mask tierDec
  have hRspGe : 128 ≤ init.rsp0.toNat := hRdDisj.1
  -- PC 399: `xor ebx, ebx` -> `rbx = 0`
  apply execUnifiedLoop_via_block c.h399
    (st' := { st with rbx := 0#64, flags := { zf := some true, sf := some false, of := some false, cf := some false } })
    (by unfold qa_bb_399 execStraight; rfl) (by simp [qa_bb_399]; omega)
  -- Helper: from PC 526 (4-bit popcount -> PC 608 -> ret)
  have hFrom526 : ∀ (f' : Nat) (s : MemState) (dec : Int) (msk : UInt64), 140 ≤ f' →
      s.rdi = init.rdi → s.r14 = init.rsi → s.r15 = readU64 init.mem0 (init.rdi + 0#64) →
      s.r12 = readU64 init.mem0 (init.rdi + 80#64) →
      s.r8 = BitVec.ofInt 64 dec → s.r9 = msk.toBitVec →
      (dec = 0 ∨ dec = -8 ∨ dec = -9 ∨ dec = -10) →
      s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 → s.rsp0 = init.rsp0 →
      s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
      s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
      SavedRegs6 init.rsp0 s.stackMem init →
      readU64 s.stackMem (init.rsp0 - 128#64) = readU64 init.mem0 (init.rdi + 120#64) →
      let tDec : Int :=
        if inp.action_tier = 0 then (if (msk &&& 1) ≠ 0 then 0 else -11)
        else if inp.action_tier = 1 then (if (msk &&& 5) ≠ 0 then 0 else -12)
        else (if 2 ≤ popcount4 msk then 0 else -13)
      ∃ post : MemAbiPostState,
        execUnifiedLoop f' prog 526 retAddr s = some post ∧
        post.rax = (if dec = 0 then
                      if tDec = 0 then
                        if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                      else BitVec.ofInt 64 tDec
                    else BitVec.ofInt 64 dec) ∧
        readU64 post.mem init.rsi = post.rax ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
    intro f' s dec msk hf' hdi h14 h15 h12 hr8' hr9' hDecRng hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSav hRv tDec
    have hD8 : (init.rsp0 - 48#64) + 0xfffffffffffffff8#64 = init.rsp0 - 56#64 := by
      rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
          bv64_add_neg_disp _ 8 (by decide), bv64_sub_sub_nat init.rsp0 48 8 (by decide)]
    have hD16 : (init.rsp0 - 48#64) + 0xfffffffffffffff0#64 = init.rsp0 - 64#64 := by
      rw [show (0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
          bv64_add_neg_disp _ 16 (by decide), bv64_sub_sub_nat init.rsp0 48 16 (by decide)]
    have hD24 : (init.rsp0 - 48#64) + 0xffffffffffffffe8#64 = init.rsp0 - 72#64 := by
      rw [show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 24) from rfl,
          bv64_add_neg_disp _ 24 (by decide), bv64_sub_sub_nat init.rsp0 48 24 (by decide)]
    let b0 := msk.toBitVec &&& 1#64
    let b1 := (msk.toBitVec >>> 1#64) &&& 1#64
    let b2 := (msk.toBitVec >>> 2#64) &&& 1#64
    let b3 := (msk.toBitVec >>> 3#64) &&& 1#64
    have hPopSum : (b0 + b1) + (b2 + b3) = BitVec.ofNat 64 (popcount4 msk) := by
      have h0 : b0.toNat = (msk &&& 1).toNat := rfl
      have h1 : b1.toNat = ((msk >>> 1) &&& 1).toNat := rfl
      have h2 : b2.toNat = ((msk >>> 2) &&& 1).toNat := rfl
      have h3 : b3.toNat = ((msk >>> 3) &&& 1).toNat := rfl
      have hl0 : b0.toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
      have hl1 : b1.toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
      have hl2 : b2.toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
      have hl3 : b3.toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold popcount4; omega),
          h0, h1, h2, h3]; unfold popcount4; omega
    have hS526 : ∃ s1, execStraight qa_bb_526 s = some s1 ∧
        s1.rdi = init.rdi ∧ s1.r14 = init.rsi ∧ s1.r15 = readU64 init.mem0 (init.rdi + 0#64) ∧
        s1.r12 = readU64 init.mem0 (init.rdi + 80#64) ∧ s1.r8 = BitVec.ofInt 64 dec ∧
        s1.r9 = msk.toBitVec ∧ s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 128#64 ∧
        s1.rsp0 = init.rsp0 ∧ s1.stackAlloc = 128 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧
        s1.fault = false ∧ s1.mem = init.mem0 ∧ s1.readable = init.readable ∧
        s1.writable = [(init.rsi, 32#64)] ∧
        SavedRegs6 init.rsp0 s1.stackMem init ∧
        readU64 s1.stackMem (init.rsp0 - 56#64) = BitVec.ofNat 64 (popcount4 msk) ∧
        readU64 s1.stackMem (init.rsp0 - 128#64) = readU64 init.mem0 (init.rdi + 120#64) := by
      have hSplit526 : qa_bb_526 =
          [ .movRR (.w64) (.rax) (.r9), .aluRI (.w64) (.and) (.rax) 1#64 ] ++
          [ .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 } (.rax) ] ++
          [ .movRR (.w64) (.r10) (.r9), .shift (.w64) (.shr) (.r10) (.imm 1),
            .movRR (.w64) (.rax) (.r10), .aluRI (.w64) (.and) (.rax) 1#64 ] ++
          [ .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rax) ] ++
          [ .movRR (.w64) (.r10) (.r9), .shift (.w64) (.shr) (.r10) (.imm 2),
            .movRR (.w64) (.rbx) (.r10), .aluRI (.w64) (.and) (.rbx) 1#64,
            .movRR (.w64) (.r10) (.r9), .shift (.w64) (.shr) (.r10) (.imm 3),
            .movRR (.w64) (.r11) (.r10), .aluRI (.w64) (.and) (.r11) 1#64 ] ++
          [ .load (.w64) (.rax) { base := some (.rbp), index := none, disp := some 0xffffffffffffffe8#64 },
            .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } ] ++
          [ .aluRR (.w64) (.add) (.rax) (.rcx), .movRR (.w64) (.rsi) (.rax),
            .lea (.w64) (.r10) { base := some (.rbx), index := some (.r11, 0), disp := none },
            .lea (.w64) (.r11) { base := some (.rax), index := some (.r10, 0), disp := none } ] ++
          [ .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff8#64 } (.r11) ] := rfl
      rw [hSplit526, execStraight_append, execStraight_append, execStraight_append,
          execStraight_append, execStraight_append, execStraight_append, execStraight_append]
      have hP1 : execStraight [.movRR .w64 .rax .r9, .aluRI .w64 .and .rax 1#64] s =
          some { s with rax := b0, flags := X86_64MemSem.logicFlags b0 } := by
        unfold execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, hr9', b0]
      rw [hP1]; dsimp only
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 72)
        (by simp [evalMemAddr, getReg64, hbp, hD24]) (by decide) (by decide) hWrDisj (by decide) (by decide)
        (by exact hsp) (by exact hsp0) (by exact hal) (by exact hwr), execStraight_nil]; dsimp only [getReg64]
      have hP2 : execStraight [.movRR .w64 .r10 .r9, .shift .w64 .shr .r10 (.imm 1),
          .movRR .w64 .rax .r10, .aluRI .w64 .and .rax 1#64]
          { s with rax := b0, flags := X86_64MemSem.logicFlags b0, stackMem := writeU64 s.stackMem (init.rsp0 - 72#64) b0 } =
          some { s with r10 := msk.toBitVec >>> 1#64, rax := b1, flags := X86_64MemSem.logicFlags b1,
                        stackMem := writeU64 s.stackMem (init.rsp0 - 72#64) b0 } := by
        unfold execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, execShift64, hr9', b1]
      rw [hP2]; dsimp only
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 64)
        (by simp [evalMemAddr, getReg64, hbp, hD16]) (by decide) (by decide) hWrDisj (by decide) (by decide)
        (by exact hsp) (by exact hsp0) (by exact hal) (by exact hwr), execStraight_nil]; dsimp only [getReg64]
      let sm2 := writeU64 (writeU64 s.stackMem (init.rsp0 - 72#64) b0) (init.rsp0 - 64#64) b1
      have hP3 : execStraight [.movRR .w64 .r10 .r9, .shift .w64 .shr .r10 (.imm 2),
          .movRR .w64 .rbx .r10, .aluRI .w64 .and .rbx 1#64,
          .movRR .w64 .r10 .r9, .shift .w64 .shr .r10 (.imm 3),
          .movRR .w64 .r11 .r10, .aluRI .w64 .and .r11 1#64]
          { s with r10 := msk.toBitVec >>> 1#64, rax := b1, flags := X86_64MemSem.logicFlags b1, stackMem := sm2 } =
          some { s with r10 := msk.toBitVec >>> 3#64, rax := b1, rbx := b2, r11 := b3,
                        flags := X86_64MemSem.logicFlags b3, stackMem := sm2 } := by
        unfold execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, execShift64, hr9', b2, b3]
      rw [hP3]; dsimp only
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 72)
        (by simp [evalMemAddr, getReg64, hbp, hD24]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
        (by exact hsp) (by exact hsp0) (by exact hal) (by exact hrd) (by exact hwr)]; dsimp only [setReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 64)
        (by simp [evalMemAddr, getReg64, hbp, hD16]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
        (by exact hsp) (by exact hsp0) (by exact hal) (by exact hrd) (by exact hwr), execStraight_nil]; dsimp only [setReg64]
      have hRb0 : readU64 sm2 (init.rsp0 - 72#64) = b0 := by
        dsimp only [sm2]
        rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      have hRb1 : readU64 sm2 (init.rsp0 - 64#64) = b1 :=
        readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
      rw [hRb0, hRb1]
      have hP4 : execStraight [.aluRR .w64 .add .rax .rcx, .movRR .w64 .rsi .rax,
          .lea .w64 .r10 { base := some .rbx, index := some (.r11, 0), disp := none },
          .lea .w64 .r11 { base := some .rax, index := some (.r10, 0), disp := none }]
          { s with r10 := msk.toBitVec >>> 3#64, rax := b0, rcx := b1, rbx := b2, r11 := b3,
                   flags := X86_64MemSem.logicFlags b3, stackMem := sm2 } =
          some { s with r10 := b2 + b3, rax := b0 + b1, rcx := b1, rsi := b0 + b1, rbx := b2,
                        r11 := (b0 + b1) + (b2 + b3), flags := X86_64MemSem.addFlags b0 b1, stackMem := sm2 } := by
        unfold execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, aluEval, BitVec.shiftLeft_zero, BitVec.add_zero]
      rw [hP4]; dsimp only
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 56)
        (by simp [evalMemAddr, getReg64, hbp, hD8]) (by decide) (by decide) hWrDisj (by decide) (by decide)
        (by exact hsp) (by exact hsp0) (by exact hal) (by exact hwr)]; dsimp only [execStraight, getReg64]
      refine ⟨_, rfl, hdi, h14, h15, h12, hr8', hr9', hbp, hsp, hsp0, hal, hsk, hd, hfl, hm, hrd, hwr, ?_, ?_, ?_⟩
      · exact ((hSav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
      · rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hPopSum]
      · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
            readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), hRv]
    obtain ⟨s1, hE526, h1di, h114, h115, h112, h1r8, h1r9, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1Sav, h1Pop, h1Rv⟩ := hS526
    apply execUnifiedLoop_via_block c.h526 hE526 (by simp [qa_bb_526]; omega)
    have hT := qa_tier_check_ok c (retAddr := retAddr) (fuel := f' - qa_bb_526.length) (by simp [qa_bb_526]; omega)
      hReqNW hAudNW hReqRd h1di h114 h115 h112
      (fun _ => by rw [h115, ← hR15]; exact hTierLe)
      (fun _ => by rw [h1Pop, h1r9])
      h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr hRdDisj hWrDisj h1Sav h1Rv
    have hDecZ : BitVec.ofInt 64 dec = 0#64 ↔ dec = 0 := by
      rcases hDecRng with rfl | rfl | rfl | rfl <;> decide
    simpa [h1r8, h1r9, hDecZ, tDec] using hT
  -- Helper: one iteration of Loop 1 (`PC 401 -> 401`, with `rbx = k < sig_count`)
  have hFrom401 : ∀ (rem : Nat) (f' : Nat) (s : MemState) (dec : Int) (msk : UInt64),
      rem ≤ st.r12.toNat → 144 + 36 * rem ≤ f' →
      s.rdi = init.rdi → s.r14 = init.rsi → s.r15 = readU64 init.mem0 (init.rdi + 0#64) →
      s.r12 = readU64 init.mem0 (init.rdi + 80#64) →
      s.rbx = BitVec.ofNat 64 (st.r12.toNat - rem) →
      s.r8 = BitVec.ofInt 64 dec → s.r9 = msk.toBitVec →
      (dec = 0 ∨ dec = -8 ∨ dec = -9 ∨ dec = -10) →
      s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 → s.rsp0 = init.rsp0 →
      s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
      s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
      s.stackMem = st.stackMem →
      let k := st.r12.toNat - rem
      let s0 := if 0 < st.r12.toNat then evalSlotStep (0, 0) inp.slot0 else (0, 0)
      let s1 := if 1 < st.r12.toNat then evalSlotStep s0 inp.slot1 else s0
      let s2 := if 2 < st.r12.toNat then evalSlotStep s1 inp.slot2 else s1
      let s3 := if 3 < st.r12.toNat then evalSlotStep s2 inp.slot3 else s2
      (dec, msk) = (if k = 0 then (0, 0) else if k = 1 then s0 else if k = 2 then s1 else if k = 3 then s2 else s3) →
      ∃ post : MemAbiPostState,
        execUnifiedLoop f' prog 401 retAddr s = some post ∧
        post.rax = (if slotRes.1 = 0 then
                      if tierDec = 0 then
                        if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                      else BitVec.ofInt 64 tierDec
                    else BitVec.ofInt 64 slotRes.1) ∧
        readU64 post.mem init.rsi = post.rax ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
    intro rem
    induction rem with
    | zero =>
        intro f' s dec msk _ hf' hdi h14 h15 h12 hbx hr8' hr9' hDecRng hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm k s0 s1 s2 s3 hStEq
        have hkEq : k = st.r12.toNat := by omega
        have hbxEq : s.rbx = s.r12 := by
          rw [hbx, show st.r12.toNat - 0 = st.r12.toNat by omega, h12, ← hR12]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt st.r12.isLt]
        apply execUnifiedLoop_via_block c.h401 (st' := { s with flags := X86_64MemSem.subFlags s.rbx s.r12 })
          (by unfold qa_bb_401 execStraight; rfl) (by simp [qa_bb_401]; omega)
        have hf0 : f' - qa_bb_401.length = (f' - 2) + 1 := by simp [qa_bb_401]; omega
        rw [hf0, execUnifiedLoop_jcc_true c.h404 (by rw [hbxEq]; simp [bv64_subFlags_eq_ae, BitVec.ult])]
        have hSlotEq : (dec, msk) = slotRes := by
          rw [hStEq]
          have hN : inp.sig_count.toNat = st.r12.toNat := by unfold inp quorumInputOfMem; rw [hR12]; rfl
          have h4 : st.r12.toNat = 1 ∨ st.r12.toNat = 2 ∨ st.r12.toNat = 3 ∨ st.r12.toNat = 4 := by omega
          unfold slotRes evalSigSlots; rw [hN]
          rcases h4 with hn | hn | hn | hn <;> simp [k, s0, s1, s2, s3, hn]
        have hDecEq : dec = slotRes.1 := congrArg Prod.fst hSlotEq
        have hMskEq : msk = slotRes.2 := congrArg Prod.snd hSlotEq
        have hF := hFrom526 (f' - 2) { s with flags := X86_64MemSem.subFlags s.rbx s.r12 } dec msk (by omega) hdi h14 h15 h12 hr8' hr9' hDecRng
          hbp hsp hsp0 hal hsk hd hfl hm hrd hwr (by dsimp only; rw [hsm]; exact hSaved) (by dsimp only; rw [hsm]; exact hResv)
        simpa [hDecEq, hMskEq, mask, tierDec] using hF
    | succ rem ih =>
        intro f' s dec msk hrem hf' hdi h14 h15 h12 hbx hr8' hr9' hDecRng hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm k s0 s1 s2 s3 hStEq
        have hkLtN : k < st.r12.toNat := by omega
        have hkLt4 : k < 4 := by omega
        have hkSucc : st.r12.toNat - rem = k + 1 := by omega
        have hUlt : BitVec.ult s.rbx s.r12 = true := by
          rw [hbx, h12, ← hR12]
          dsimp only [k] at hkLtN
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st.r12.toNat - (rem + 1) < 2 ^ 64),
            decide_eq_true_eq]
          exact hkLtN
        have hInc : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (st.r12.toNat - rem) := by
          rw [hkSucc]; apply BitVec.eq_of_toNat_eq
          rw [bv64_add_nat_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        -- Helper for the next state at PC `521` (`inc rbx; jmp 401`)
        have hSigCntEq : inp.sig_count.toNat = st.r12.toNat := by
          unfold inp quorumInputOfMem; dsimp only; rw [← hR12]; rfl
        have hNextSlot : ∀ (dec' : Int) (msk' : UInt64),
            (dec', msk') = evalSlotStep (dec, msk)
              (FleetStoreWorldRefineProof.sigSlotOfMem init.mem0 init.rdi (BitVec.ofNat 64 (88 + 8 * k))) →
            (dec', msk') = (if k + 1 = 0 then (0, 0) else if k + 1 = 1 then s0 else if k + 1 = 2 then s1 else if k + 1 = 3 then s2 else s3) := by
          intro dec' msk' hEv
          rw [hEv, hStEq]
          have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk4 with hk0 | hk1 | hk2 | hk3
          · rw [hk0] at hkLtN
            simp only [hk0, Nat.zero_add, Nat.reduceMul, Nat.add_zero, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            dsimp only [s0]; rw [if_pos hkLtN]; rfl
          · rw [hk1] at hkLtN
            simp only [hk1, Nat.reduceAdd, Nat.reduceMul, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
            dsimp only [s1]; rw [if_pos hkLtN]; rfl
          · rw [hk2] at hkLtN
            simp only [hk2, Nat.reduceAdd, Nat.reduceMul, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
            dsimp only [s2]; rw [if_pos hkLtN]; rfl
          · rw [hk3] at hkLtN
            simp only [hk3, Nat.reduceAdd, Nat.reduceMul, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
            dsimp only [s3]; rw [if_pos hkLtN]; rfl
        have hStep521 : ∀ (f2 : Nat) (s2' : MemState) (dec' : Int) (msk' : UInt64),
            144 + 36 * rem + 3 ≤ f2 →
            s2'.rdi = init.rdi → s2'.r14 = init.rsi → s2'.r15 = readU64 init.mem0 (init.rdi + 0#64) →
            s2'.r12 = readU64 init.mem0 (init.rdi + 80#64) → s2'.rbx = BitVec.ofNat 64 k →
            s2'.r8 = BitVec.ofInt 64 dec' → s2'.r9 = msk'.toBitVec →
            (dec' = 0 ∨ dec' = -8 ∨ dec' = -9 ∨ dec' = -10) →
            (dec', msk') = evalSlotStep (dec, msk)
              (FleetStoreWorldRefineProof.sigSlotOfMem init.mem0 init.rdi (BitVec.ofNat 64 (88 + 8 * k))) →
            s2'.rbp = init.rsp0 - 48#64 → s2'.rsp = init.rsp0 - 128#64 → s2'.rsp0 = init.rsp0 →
            s2'.stackAlloc = 128 → s2'.stack = [] → s2'.rspDirty = false → s2'.fault = false →
            s2'.mem = init.mem0 → s2'.readable = init.readable → s2'.writable = [(init.rsi, 32#64)] →
            s2'.stackMem = st.stackMem →
            ∃ post : MemAbiPostState,
              execUnifiedLoop f2 prog 521 retAddr s2' = some post ∧
              post.rax = (if slotRes.1 = 0 then
                            if tierDec = 0 then
                              if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                            else BitVec.ofInt 64 tierDec
                          else BitVec.ofInt 64 slotRes.1) ∧
              readU64 post.mem init.rsi = post.rax ∧
              post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
              post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
              post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
              post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
          intro f2 s2' dec' msk' hf2 h2di h214 h215 h212 h2bx h2r8 h2r9 h2Rng h2Ev h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2sm
          apply execUnifiedLoop_via_block c.h521
            (st' := { s2' with rbx := BitVec.ofNat 64 (st.r12.toNat - rem),
                               flags := { X86_64MemSem.addFlags s2'.rbx 1#64 with cf := s2'.flags.cf } })
            (by unfold qa_bb_521; simp [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, h2bx, hInc]) (by simp [qa_bb_521]; omega)
          have hf3 : f2 - qa_bb_521.length = (f2 - 2) + 1 := by simp [qa_bb_521]; omega
          rw [hf3, execUnifiedLoop_jmp c.h524]
          exact ih (f2 - 2) { s2' with rbx := BitVec.ofNat 64 (st.r12.toNat - rem),
                                       flags := { X86_64MemSem.addFlags s2'.rbx 1#64 with cf := s2'.flags.cf } }
            dec' msk' (by omega) (by omega) h2di h214 h215 h212 rfl h2r8 h2r9 h2Rng
            h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2sm (by rw [hkSucc]; exact hNextSlot dec' msk' h2Ev)
        -- PC 401 -> 404 (not taken) -> 406 -> 410
        apply execUnifiedLoop_via_block c.h401 (st' := { s with flags := X86_64MemSem.subFlags s.rbx s.r12 })
          (by unfold qa_bb_401 execStraight; rfl) (by simp [qa_bb_401]; omega)
        have hf0 : f' - qa_bb_401.length = (f' - 2) + 1 := by simp [qa_bb_401]; omega
        rw [hf0, execUnifiedLoop_jcc_false c.h404 (by simp [bv64_subFlags_eq_ae, hUlt])]
        apply execUnifiedLoop_via_block c.h406 (st' := { s with flags := X86_64MemSem.subFlags s.r8 0#64 })
          (by unfold qa_bb_406 execStraight; rfl) (by simp [qa_bb_406]; omega)
        have hf1 : f' - 2 - qa_bb_406.length = (f' - 4) + 1 := by simp [qa_bb_406]; omega
        rw [hf1]
        have hDecZ : BitVec.ofInt 64 dec = 0#64 ↔ dec = 0 := by rcases hDecRng with rfl | rfl | rfl | rfl <;> decide
        by_cases hDec0 : dec = 0
        · rw [execUnifiedLoop_jcc_false c.h410 (by dsimp only; rw [hr8', hDec0]; rfl)]
          have hOff0 : ((BitVec.ofNat 64 k <<< 3#64) + 0x58#64) &&& 0x7f#64 = BitVec.ofNat 64 (88 + 8 * k) := by
            have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk4 with hk | hk | hk | hk <;> (rw [hk]; rfl)
          have hOff4 : (BitVec.ofNat 64 (88 + 8 * k) + 4#64) &&& 0x7f#64 = BitVec.ofNat 64 (88 + 8 * k) + 4#64 := by
            have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk4 with hk | hk | hk | hk <;> (rw [hk]; rfl)
          have hIn0 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 (88 + 8 * k)) 4 init.readable = true := by
            have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 (88 + 8 * k)) 4 (init.rdi, 128#64) = true :=
              inRangeSpanB_of_nat (by decide) (by decide) (by decide)
                (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
            exact inAnyRangeSpanB_of_mem hReqRd h1
          have hIn4 : inAnyRangeSpanB (init.rdi + (BitVec.ofNat 64 (88 + 8 * k) + 4#64)) 4 init.readable = true := by
            have hA : init.rdi + (BitVec.ofNat 64 (88 + 8 * k) + 4#64) = init.rdi + BitVec.ofNat 64 (92 + 8 * k) := by
              congr 1; have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hk4 with hk | hk | hk | hk <;> (rw [hk]; rfl)
            rw [hA]
            have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 (92 + 8 * k)) 4 (init.rdi, 128#64) = true :=
              inRangeSpanB_of_nat (by decide) (by decide) (by decide)
                (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
            exact inAnyRangeSpanB_of_mem hReqRd h1
          let shBv := readU32 init.mem0 (init.rdi + BitVec.ofNat 64 (88 + 8 * k))
          let vfBv := readU32 init.mem0 (init.rdi + (BitVec.ofNat 64 (88 + 8 * k) + 4#64))
          have hSlotEq : FleetStoreWorldRefineProof.sigSlotOfMem init.mem0 init.rdi (BitVec.ofNat 64 (88 + 8 * k)) =
              { shard_id := UInt32.ofBitVec shBv, sig_verified := UInt32.ofBitVec vfBv } := by
            unfold FleetStoreWorldRefineProof.sigSlotOfMem; dsimp only [shBv, vfBv]
          have hS412 : ∃ s1, execStraight qa_bb_412 { s with flags := X86_64MemSem.subFlags s.r8 0#64 } = some s1 ∧
              s1.rdi = init.rdi ∧ s1.r14 = init.rsi ∧ s1.r15 = readU64 init.mem0 (init.rdi + 0#64) ∧
              s1.r12 = readU64 init.mem0 (init.rdi + 80#64) ∧ s1.rbx = BitVec.ofNat 64 k ∧
              s1.r8 = 0#64 ∧ s1.r9 = msk.toBitVec ∧
              s1.r11 = BitVec.zeroExtend 64 shBv ∧ s1.r10 = BitVec.zeroExtend 64 vfBv ∧
              s1.flags = X86_64MemSem.subFlags (BitVec.zeroExtend 64 vfBv) 1#64 ∧
              s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 128#64 ∧ s1.rsp0 = init.rsp0 ∧
              s1.stackAlloc = 128 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
              s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
              s1.stackMem = st.stackMem := by
            have hSplit412 : qa_bb_412 = [
                .movRR (.w64) (.r10) (.rbx), .shift (.w64) (.shl) (.r10) (.imm 3),
                .lea (.w64) (.r11) { base := some (.r10), index := none, disp := some 0x58#64 },
                .movRR (.w64) (.r10) (.r11), .aluRI (.w64) (.and) (.r10) 0x7f#64,
                .lea (.w64) (.r11) { base := some (.r10), index := none, disp := some 4#64 },
                .movRR (.w64) (.rsi) (.r11), .aluRI (.w64) (.and) (.rsi) 0x7f#64
              ] ++ [
                .load (.w32) (.r11) { base := some (.rdi), index := some (.r10, 0), disp := none },
                .load (.w32) (.r10) { base := some (.rdi), index := some (.rsi, 0), disp := none },
                .aluRI (.w64) (.cmp) (.r10) 1#64
              ] := rfl
            rw [hSplit412, execStraight_append]
            have hP1 : execStraight [
                .movRR (.w64) (.r10) (.rbx), .shift (.w64) (.shl) (.r10) (.imm 3),
                .lea (.w64) (.r11) { base := some (.r10), index := none, disp := some 0x58#64 },
                .movRR (.w64) (.r10) (.r11), .aluRI (.w64) (.and) (.r10) 0x7f#64,
                .lea (.w64) (.r11) { base := some (.r10), index := none, disp := some 4#64 },
                .movRR (.w64) (.rsi) (.r11), .aluRI (.w64) (.and) (.rsi) 0x7f#64
              ] { s with flags := X86_64MemSem.subFlags s.r8 0#64 } =
              some { s with r10 := BitVec.ofNat 64 (88 + 8 * k), r11 := BitVec.ofNat 64 (88 + 8 * k) + 4#64,
                            rsi := BitVec.ofNat 64 (88 + 8 * k) + 4#64,
                            flags := X86_64MemSem.logicFlags (BitVec.ofNat 64 (88 + 8 * k) + 4#64) } := by
              unfold execStraight
              simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, aluEval, execShift64,
                hbx, BitVec.add_zero, BitVec.zero_add, show BitVec.ofNat 64 (Nat.mod 3 64) = 3#64 from rfl]
              dsimp only [k] at hOff0 hOff4 ⊢; rw [hOff0, hOff4]
            rw [hP1]; dsimp only
            rw [execStraight_load32_caller (a := init.rdi + BitVec.ofNat 64 (88 + 8 * k))
              (by simp [evalMemAddr, getReg64, hdi]) (by exact hrd) hIn0]; dsimp only [setReg32]
            rw [execStraight_load32_caller (a := init.rdi + (BitVec.ofNat 64 (88 + 8 * k) + 4#64))
              (by simp [evalMemAddr, getReg64, hdi]) (by exact hrd) hIn4]; dsimp only [setReg32]
            simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval,
              hdi, h14, h15, h12, hbx, hr8', hDec0, hr9', hbp, hsp, hsp0, hal, hsk, hd, hfl, hm, hrd, hwr, hsm]
            exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨s1, hE412, h1di, h114, h115, h112, h1bx, h1r8, h1r9, h1r11, h1r10, h1fl, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1sm⟩ := hS412
          apply execUnifiedLoop_via_block c.h412 hE412 (by simp [qa_bb_412]; omega)
          have hf2 : f' - 4 - qa_bb_412.length = (f' - 16) + 1 := by simp [qa_bb_412]; omega
          rw [hf2]
          have hVfIff : BitVec.zeroExtend 64 vfBv = 1#64 ↔ UInt32.ofBitVec vfBv = 1 := by
            constructor
            · intro h; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              have ht := congrArg BitVec.toNat h; rw [bv64_zext_u32_toNat] at ht; exact ht
            · intro h; apply BitVec.eq_of_toNat_eq; rw [bv64_zext_u32_toNat]
              exact congrArg UInt32.toNat h
          by_cases hVf : UInt32.ofBitVec vfBv = 1
          · rw [execUnifiedLoop_jcc_false c.h453 (by rw [h1fl, hVfIff.mpr hVf]; rfl)]
            apply execUnifiedLoop_via_block c.h455 (st' := { s1 with flags := X86_64MemSem.subFlags s1.r11 3#64 })
              (by unfold qa_bb_455 execStraight; rfl) (by simp [qa_bb_455]; omega)
            have hf3 : f' - 16 - qa_bb_455.length = (f' - 18) + 1 := by simp [qa_bb_455]; omega
            rw [hf3]
            have hShLeIff : BitVec.ule s1.r11 3#64 = decide (UInt32.ofBitVec shBv ≤ 3) := by
              apply Bool.eq_iff_iff.mpr
              rw [h1r11]; simp only [BitVec.ule, decide_eq_true_eq, bv64_zext_u32_toNat,
                UInt32.le_iff_toBitVec_le, BitVec.le_def, UInt32.toBitVec_ofBitVec]; rfl
            by_cases hShLe : UInt32.ofBitVec shBv ≤ 3
            · rw [execUnifiedLoop_jcc_false c.h459 (by dsimp only; rw [bv64_subFlags_eq_a, hShLeIff, decide_eq_true hShLe]; rfl)]
              have hSh4 : shBv.toNat = 0 ∨ shBv.toNat = 1 ∨ shBv.toNat = 2 ∨ shBv.toNat = 3 := by
                have : shBv.toNat ≤ 3 := hShLe; omega
              have hS461 : ∃ s2, execStraight qa_bb_461 { s1 with flags := X86_64MemSem.subFlags s1.r11 3#64 } = some s2 ∧
                  s2.rdi = init.rdi ∧ s2.r14 = init.rsi ∧ s2.r15 = readU64 init.mem0 (init.rdi + 0#64) ∧
                  s2.r12 = readU64 init.mem0 (init.rdi + 80#64) ∧ s2.rbx = BitVec.ofNat 64 k ∧
                  s2.r8 = 0#64 ∧ s2.r9 = msk.toBitVec ∧
                  s2.r10 = ((1 : UInt64) <<< (UInt32.ofBitVec shBv).toUInt64).toBitVec ∧
                  s2.flags = X86_64MemSem.subFlags (msk.toBitVec &&& ((1 : UInt64) <<< (UInt32.ofBitVec shBv).toUInt64).toBitVec) 0#64 ∧
                  s2.rbp = init.rsp0 - 48#64 ∧ s2.rsp = init.rsp0 - 128#64 ∧ s2.rsp0 = init.rsp0 ∧
                  s2.stackAlloc = 128 ∧ s2.stack = [] ∧ s2.rspDirty = false ∧ s2.fault = false ∧
                  s2.mem = init.mem0 ∧ s2.readable = init.readable ∧ s2.writable = [(init.rsi, 32#64)] ∧
                  s2.stackMem = st.stackMem := by
                unfold qa_bb_461 execStraight
                have hShEval : ∀ (s' : MemState), s'.rcx = BitVec.zeroExtend 64 shBv →
                    (execShift64 .shl 1#64 .cl s').1 = ((1 : UInt64) <<< (UInt32.ofBitVec shBv).toUInt64).toBitVec := fun s' hrcx => by
                  have hMod : (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 shBv)).toNat % 64 = shBv.toNat := by
                    have hbv : BitVec.zeroExtend 64 shBv = BitVec.ofNat 64 shBv.toNat := by
                      apply BitVec.eq_of_toNat_eq; rw [bv64_zext_u32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hbv]; rcases hSh4 with h | h | h | h <;> simp [h] <;> decide
                  unfold execShift64
                  simp only [getReg8, getReg64, hrcx, hMod]
                  have hEq : shBv = BitVec.ofNat 32 shBv.toNat := by
                    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt shBv.isLt]
                  rcases hSh4 with h | h | h | h <;> (rw [hEq, h]; rfl)
                simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, getReg64, setReg64, setReg32, aluEval,
                  h1di, h114, h115, h112, h1bx, h1r8, h1r9, h1r11, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1sm]
                rw [show (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 1#64)) = 1#64 by rfl,
                    hShEval _ rfl]
                exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨s2, hE461, h2di, h214, h215, h212, h2bx, h2r8, h2r9, h2r10, h2fl, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr, h2sm⟩ := hS461
              apply execUnifiedLoop_via_block c.h461 hE461 (by simp [qa_bb_461]; omega)
              have hf4 : f' - 18 - qa_bb_461.length = (f' - 25) + 1 := by simp [qa_bb_461]; omega
              rw [hf4]
              let shBitU : UInt64 := (1 : UInt64) <<< (UInt32.ofBitVec shBv).toUInt64
              have hBitZ : (msk.toBitVec &&& shBitU.toBitVec) = 0#64 ↔ (msk &&& shBitU) = 0 := by
                constructor
                · intro h; apply UInt64.eq_of_toBitVec_eq; exact h
                · intro h; exact congrArg UInt64.toBitVec h
              by_cases hDup : (msk &&& shBitU) = 0
              · rw [execUnifiedLoop_jcc_false c.h483 (by rw [h2fl, hBitZ.mpr hDup]; rfl)]
                apply execUnifiedLoop_via_block c.h485
                  (st' := { s2 with r11 := (msk ||| shBitU).toBitVec, r9 := (msk ||| shBitU).toBitVec,
                                    flags := X86_64MemSem.logicFlags (msk.toBitVec ||| shBitU.toBitVec) })
                  (by unfold qa_bb_485 execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, h2r9, h2r10]; rfl) (by simp [qa_bb_485]; omega)
                have hf5 : f' - 25 - qa_bb_485.length = (f' - 29) + 1 := by simp [qa_bb_485]; omega
                rw [hf5, execUnifiedLoop_jmp c.h494]
                have hf6 : f' - 29 = (f' - 30) + 1 := by omega
                rw [hf6, execUnifiedLoop_jmp c.h503]
                have hf7 : f' - 30 = (f' - 31) + 1 := by omega
                rw [hf7, execUnifiedLoop_jmp c.h512]
                exact hStep521 (f' - 31) _ 0 (msk ||| shBitU) (by omega) h2di h214 h215 h212 h2bx h2r8 rfl (Or.inl rfl)
                  (by rw [hSlotEq]; unfold evalSlotStep; dsimp only; rw [if_pos hDec0, if_pos hVf, if_pos hShLe]; dsimp only [shBitU] at hDup ⊢; rw [if_pos hDup])
                  h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2sm
              · rw [execUnifiedLoop_jcc_true c.h483 (by rw [h2fl, bv64_subFlags_eq_ne, beq_false_of_ne (fun h => hDup (hBitZ.mp h))]; rfl)]
                apply execUnifiedLoop_via_block c.h496 (st' := { s2 with r8 := 0xfffffffffffffff6#64 })
                  (by unfold qa_bb_496 execStraight; rfl) (by simp [qa_bb_496]; omega)
                have hf5 : f' - 25 - qa_bb_496.length = (f' - 27) + 1 := by simp [qa_bb_496]; omega
                rw [hf5, execUnifiedLoop_jmp c.h503]
                have hf6 : f' - 27 = (f' - 28) + 1 := by omega
                rw [hf6, execUnifiedLoop_jmp c.h512]
                exact hStep521 (f' - 28) _ (-10) msk (by omega) h2di h214 h215 h212 h2bx rfl h2r9 (Or.inr (Or.inr (Or.inr rfl)))
                  (by rw [hSlotEq]; unfold evalSlotStep; dsimp only; rw [if_pos hDec0, if_pos hVf, if_pos hShLe]; dsimp only [shBitU] at hDup ⊢; rw [if_neg hDup])
                  h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2sm
            · rw [execUnifiedLoop_jcc_true c.h459 (by dsimp only; rw [bv64_subFlags_eq_a, hShLeIff, decide_eq_false hShLe]; rfl)]
              apply execUnifiedLoop_via_block c.h505 (st' := { s1 with r8 := 0xfffffffffffffff7#64, flags := X86_64MemSem.subFlags s1.r11 3#64 })
                (by unfold qa_bb_505 execStraight; rfl) (by simp [qa_bb_505]; omega)
              have hf4 : f' - 18 - qa_bb_505.length = (f' - 20) + 1 := by simp [qa_bb_505]; omega
              rw [hf4, execUnifiedLoop_jmp c.h512]
              exact hStep521 (f' - 20) _ (-9) msk (by omega) h1di h114 h115 h112 h1bx rfl h1r9 (Or.inr (Or.inr (Or.inl rfl)))
                (by rw [hSlotEq]; unfold evalSlotStep; simp [hDec0, hVf, hShLe])
                h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
          · rw [execUnifiedLoop_jcc_true c.h453 (by rw [h1fl, bv64_subFlags_eq_ne, beq_false_of_ne (fun h => hVf (hVfIff.mp h))]; rfl)]
            apply execUnifiedLoop_via_block c.h514 (st' := { s1 with r8 := 0xfffffffffffffff8#64 })
              (by unfold qa_bb_514 execStraight; rfl) (by simp [qa_bb_514]; omega)
            exact hStep521 (f' - 16 - qa_bb_514.length) _ (-8) msk (by simp [qa_bb_514]; omega) h1di h114 h115 h112 h1bx rfl h1r9 (Or.inr (Or.inl rfl))
              (by rw [hSlotEq]; unfold evalSlotStep; simp [hDec0, hVf])
              h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
        · rw [execUnifiedLoop_jcc_true c.h410 (by rw [hr8', bv64_subFlags_eq_ne, beq_false_of_ne (fun h => hDec0 (hDecZ.mp h))]; rfl)]
          exact hStep521 (f' - 4) _ dec msk (by omega) hdi h14 h15 h12 hbx hr8' hr9' hDecRng
            (by unfold evalSlotStep; simp [hDec0]) hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm
  exact hFrom401 st.r12.toNat (fuel - qa_bb_399.length) _ 0 0 (Nat.le_refl _) (by simp [qa_bb_399]; omega)
    hRdi hR14 hR15 hR12 (by simp) hR8 hR9 (Or.inl rfl) hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr rfl
    (by simp)

/-- Error fast-path helper: once `st.r8 ≠ 0#64` at any header checkpoint `139 / 184 / 305 / 331 / 364 / 389`,
    every subsequent `cmp r8, 0; jne ...` skips straight to `608 -> 684 -> 757 -> 766 -> ret` returning `st.r8`! -/
private theorem qa_err_from_389 {prog retAddr fuel st} {init : MemAbiInitState}
    (c : QaCfg prog) (hf : 120 ≤ fuel) (hr8 : st.r8 ≠ 0#64)
    (hReqNW : init.rdi.toNat + 128 ≤ 2 ^ 64) (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 128#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi) (hR14 : st.r14 = init.rsi)
    (hR15 : st.r15 = readU64 init.mem0 (init.rdi + 0#64)) (hR12 : st.r12 = readU64 init.mem0 (init.rdi + 80#64))
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 128#64) (hRsp0 : st.rsp0 = init.rsp0)
    (hAlloc : st.stackAlloc = 128) (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init)
    (hResv : readU64 st.stackMem (init.rsp0 - 128#64) = readU64 init.mem0 (init.rdi + 120#64)) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 389 retAddr st = some post ∧
      post.rax = st.r8 ∧ readU64 post.mem init.rsi = st.r8 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  apply execUnifiedLoop_via_block c.h389 (st' := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
    (by unfold qa_bb_389 execStraight; rfl) (by simp [qa_bb_389]; omega)
  have hf1 : fuel - qa_bb_389.length = (fuel - 2) + 1 := by simp [qa_bb_389]; omega
  rw [hf1, execUnifiedLoop_jcc_true c.h393 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
  have hT := qa_tier_check_ok c (retAddr := retAddr) (fuel := fuel - 2)
    (st := { st with flags := X86_64MemSem.subFlags st.r8 0#64 })
    (by omega) hReqNW hAudNW hReqRd hRdi hR14 hR15 hR12
    (fun h => absurd h hr8) (fun h => absurd h hr8) hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr
    hRdDisj hWrDisj hSaved hResv
  dsimp only at hT; rw [if_neg hr8] at hT
  obtain ⟨post, hEx, hax, haud, hRest⟩ := hT
  exact ⟨post, hEx, hax, by rw [← hax]; exact haud, hRest⟩

/-- **Universal x86-64 Machine-Byte Refinement for `aspen_quorum_auth` (`aspen_quorum_auth_x86_refines_model`)**:
    For ALL arbitrary 128-byte attestation bundles in `init.mem0` at `[init.rdi, init.rdi + 128)`,
    ALL `reqLen = init.rdx`, ALL `stackMem0`, ALL 6 callee-saved GPRs, and ANY disjoint `audit[0..32)`
    and `128 B` local stack frame:
    executing the verbatim `807 B` (`233`-instruction, 2-loop) `quorumAuthX86Bytes` halts cleanly
    within `400` steps with:
    - `post.rax = BitVec.ofInt 64 (evalQuorumAuth (quorumInputOfMem init.mem0 init.rdi init.rdx))`,
    - `post.rax = (NobleMemSem.evalMemProgram aspenQuorumAuthMemProg [init.rdi, init.rsi, init.rdx] init.mem0).retVal`,
    - `readU64 post.mem init.rsi = post.rax` (exact audit word 0),
    - strict caller-memory frame preservation outside `[(init.rsi, 32#64)]`,
    - all 6 SysV callee-saved GPRs preserved and balanced `post.rsp = init.rsp0 + 8#64`! -/
theorem aspen_quorum_auth_x86_refines_model
    (init : MemAbiInitState) (stackMem0 : Mem)
    (fuel : Nat) (hFuel : 420 ≤ fuel)
    (hReqNW : init.rdi.toNat + 128 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 128#64) ∈ init.readable)
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)]) :
    let inp := quorumInputOfMem init.mem0 init.rdi init.rdx
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi quorumAuthX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (evalQuorumAuth inp) ∧
      post.rax = (NobleMemSem.evalMemProgram aspenQuorumAuthMemProg
        [init.rdi, init.rsi, init.rdx, init.rcx] init.mem0).retVal ∧
      readU64 post.mem init.rsi = post.rax ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, 32#64)] ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  intro inp
  obtain ⟨prog, hDec, _, hCfg0⟩ := decode_of_verifyFleetImage fleet_five_images_decode_and_cfg_verified.2.2.2.1
  have c := qaCfg_of_check hCfg0
  have hRspGe : 128 ≤ init.rsp0.toNat := hRdDisj.1
  have hAst := (aspen_quorum_auth_nssa_refines_model init.rdi init.rsi init.rdx init.rcx init.mem0).1
  have hWrapPost : ∀ {post : MemAbiPostState},
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some post →
      post.rax = BitVec.ofInt 64 (evalQuorumAuth inp) → readU64 post.mem init.rsi = post.rax →
      post.rbx = init.rbx0 → post.rbp = init.rbp0 →
      post.r12 = init.r12_0 → post.r13 = init.r13_0 → post.r14 = init.r14_0 → post.r15 = init.r15_0 →
      post.rsp = init.rsp0 + 8#64 → post.retPc = init.retAddr →
      ∃ p : MemAbiPostState,
        execUnifiedMemAbi quorumAuthX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some p ∧
        p.rax = BitVec.ofInt 64 (evalQuorumAuth inp) ∧
        p.rax = (NobleMemSem.evalMemProgram aspenQuorumAuthMemProg [init.rdi, init.rsi, init.rdx, init.rcx] init.mem0).retVal ∧
        readU64 p.mem init.rsi = p.rax ∧
        memFramePreserved init.mem0 p.mem [(init.rsi, 32#64)] ∧
        p.rbx = init.rbx0 ∧ p.rbp = init.rbp0 ∧ p.r12 = init.r12_0 ∧ p.r13 = init.r13_0 ∧
        p.r14 = init.r14_0 ∧ p.r15 = init.r15_0 ∧ p.rsp = init.rsp0 + 8#64 ∧ p.retPc = init.retAddr := by
    intro post hEx hax haud hbx hbp h12 h13 h14 h15 hsp hpc
    have hU : execUnifiedMemAbi quorumAuthX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post := by
      unfold execUnifiedMemAbi; rw [hDec]; exact hEx
    exact ⟨post, hU, hax, hax.trans hAst.symm, haud,
      execUnifiedMemAbi_frame_preserved quorumAuthX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 post hU,
      hbx, hbp, h12, h13, h14, h15, hsp, hpc⟩
  -- Negative displacement equations for `[rbp - d]` (`d ∈ {8..80}`)
  have hD : ∀ (d : Nat), 48 + d < 2 ^ 64 →
      (init.rsp0 - 48#64) + BitVec.ofNat 64 (2 ^ 64 - d) = init.rsp0 - BitVec.ofNat 64 (48 + d) := fun d hd => by
    rw [bv64_add_neg_disp _ d (by omega), bv64_sub_sub_nat init.rsp0 48 d hd]
  have hD8   : (init.rsp0 - 48#64) + 0xfffffffffffffff8#64 = init.rsp0 - 56#64  := by rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8)  from rfl]; exact hD 8 (by decide)
  have hD16  : (init.rsp0 - 48#64) + 0xfffffffffffffff0#64 = init.rsp0 - 64#64  := by rw [show (0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl]; exact hD 16 (by decide)
  have hD24  : (init.rsp0 - 48#64) + 0xffffffffffffffe8#64 = init.rsp0 - 72#64  := by rw [show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 24) from rfl]; exact hD 24 (by decide)
  have hD32  : (init.rsp0 - 48#64) + 0xffffffffffffffe0#64 = init.rsp0 - 80#64  := by rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl]; exact hD 32 (by decide)
  have hD40  : (init.rsp0 - 48#64) + 0xffffffffffffffd8#64 = init.rsp0 - 88#64  := by rw [show (0xffffffffffffffd8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 40) from rfl]; exact hD 40 (by decide)
  have hD48  : (init.rsp0 - 48#64) + 0xffffffffffffffd0#64 = init.rsp0 - 96#64  := by rw [show (0xffffffffffffffd0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 48) from rfl]; exact hD 48 (by decide)
  have hD56  : (init.rsp0 - 48#64) + 0xffffffffffffffc8#64 = init.rsp0 - 104#64 := by rw [show (0xffffffffffffffc8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 56) from rfl]; exact hD 56 (by decide)
  have hD64  : (init.rsp0 - 48#64) + 0xffffffffffffffc0#64 = init.rsp0 - 112#64 := by rw [show (0xffffffffffffffc0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 64) from rfl]; exact hD 64 (by decide)
  have hD72  : (init.rsp0 - 48#64) + 0xffffffffffffffb8#64 = init.rsp0 - 120#64 := by rw [show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 72) from rfl]; exact hD 72 (by decide)
  have hD80  : (init.rsp0 - 48#64) + 0xffffffffffffffb0#64 = init.rsp0 - 128#64 := by rw [show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl]; exact hD 80 (by decide)
  have hReqCan : ∀ (st : MemState) (d : Nat), st.readable = init.readable → d ≤ 120 →
      canReadCaller st (init.rdi + BitVec.ofNat 64 d) 8 = true := fun st d hrd hd => by
    have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 (init.rdi, 128#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide)
        (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    have h2 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 st.readable = true := by
      rw [hrd]; exact inAnyRangeSpanB_of_mem hReqRd h1
    unfold canReadCaller; rw [h2]; rfl
  -- Step 1: Execute `qa_bb_0` (prologue6 80 + zero r8,r9,rax,[rbp-8],[rbp-32],r11 + cmp rdx, 128)
  have hSplit0 : qa_bb_0 = prologue6 (BitVec.ofNat 64 80) ++ [
      .movRR .w64 .r14 .rsi, .movRR .w64 .r10 .rdx,
      .aluRR .w32 .xor .r8 .r8, .aluRR .w32 .xor .r9 .r9, .aluRR .w32 .xor .rax .rax,
      .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rax,
      .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rax,
      .aluRR .w32 .xor .r11 .r11, .aluRI .w64 .cmp .rdx 128#64 ] := rfl
  obtain ⟨sp, hEp0, hpdi, hpsi, hpdx, _, _, _, hpsp0, hpbp, hpsp, hpal, hpsk, hpd, hpf, hpm, hprd, hpwr, hpSaved⟩ :=
    execPrologue6_ok [(init.rsi, 32#64)] stackMem0 init 80 (by decide) hRspGe
  have hS0 : ∃ s0, execStraight qa_bb_0 (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some s0 ∧
      s0.rdi = init.rdi ∧ s0.r14 = init.rsi ∧ s0.rdx = init.rdx ∧ s0.r8 = 0#64 ∧ s0.r9 = 0#64 ∧
      s0.flags = X86_64MemSem.subFlags init.rdx 128#64 ∧
      s0.rbp = init.rsp0 - 48#64 ∧ s0.rsp = init.rsp0 - 128#64 ∧ s0.rsp0 = init.rsp0 ∧
      s0.stackAlloc = 128 ∧ s0.stack = [] ∧ s0.rspDirty = false ∧ s0.fault = false ∧
      s0.mem = init.mem0 ∧ s0.readable = init.readable ∧ s0.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s0.stackMem init := by
    have hSplit0b : ([
        .movRR .w64 .r14 .rsi, .movRR .w64 .r10 .rdx,
        .aluRR .w32 .xor .r8 .r8, .aluRR .w32 .xor .r9 .r9, .aluRR .w32 .xor .rax .rax,
        .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rax,
        .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rax,
        .aluRR .w32 .xor .r11 .r11, .aluRI .w64 .cmp .rdx 128#64 ] : List X86MemInstr) =
      [ .movRR .w64 .r14 .rsi, .movRR .w64 .r10 .rdx,
        .aluRR .w32 .xor .r8 .r8, .aluRR .w32 .xor .r9 .r9, .aluRR .w32 .xor .rax .rax ] ++
      [ .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rax,
        .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rax,
        .aluRR .w32 .xor .r11 .r11, .aluRI .w64 .cmp .rdx 128#64 ] := rfl
    rw [hSplit0, execStraight_append, hEp0]; dsimp only
    rw [hSplit0b, execStraight_append]
    have hP0 : execStraight [ .movRR .w64 .r14 .rsi, .movRR .w64 .r10 .rdx,
        .aluRR .w32 .xor .r8 .r8, .aluRR .w32 .xor .r9 .r9, .aluRR .w32 .xor .rax .rax ] sp =
        some { sp with r14 := init.rsi, r10 := init.rdx, r8 := 0#64, r9 := 0#64, rax := 0#64,
                       flags := { zf := some true, sf := some false, of := some false, cf := some false } } := by
      unfold execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, getReg64, setReg64, aluEval, hpsi, hpdx]
    rw [hP0]; dsimp only
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 56)
      (by simp [evalMemAddr, getReg64, hpbp, hD8]) (by decide) (by decide) hWrDisj (by decide) (by decide)
      (by exact hpsp) (by exact hpsp0) (by exact hpal) (by exact hpwr)]; dsimp only [getReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 80)
      (by simp [evalMemAddr, getReg64, hpbp, hD32]) (by decide) (by decide) hWrDisj (by decide) (by decide)
      (by exact hpsp) (by exact hpsp0) (by exact hpal) (by exact hpwr)]; dsimp only [getReg64]
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, getReg64, setReg64, aluEval,
      hpdi, hpsi, hpdx, hpsp0, hpbp, hpsp, hpal, hpsk, hpd, hpf, hpm, hprd, hpwr]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (hpSaved.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)⟩
  obtain ⟨s0, hE0, h0di, h014, h0dx, h0r8, h0r9, h0fl, h0bp, h0sp, h0sp0, h0al, h0sk, h0d, h0f, h0m, h0rd, h0wr, h0Sav⟩ := hS0
  have hLenIff : init.rdx = 128#64 ↔ inp.req_len = 128 := by
    unfold inp quorumInputOfMem; dsimp only
    simpa using (bv64_toInt_eq_small_f (x := init.rdx) (n := 128) (by decide)).symm
  have hReqIn : ∀ d : Nat, d ≤ 120 → inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 init.readable = true := fun d hd => by
    have h1 : inRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 (init.rdi, 128#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide)
        (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    exact inAnyRangeSpanB_of_mem hReqRd h1
  have hReqIn0 : inAnyRangeSpanB init.rdi 8 init.readable = true := by
    have := hReqIn 0 (by decide); rwa [BitVec.add_zero] at this
  by_cases hLen : init.rdx = 128#64
  · -- Check 1 passed (`req_len = 128`), execute PC `55` (load all 12 header words & spill 6 to stack + cmp action_tier, 2)
    have hMain : ∃ post : MemAbiPostState,
        execUnifiedLoop (fuel - qa_bb_0.length - 1) prog 55 init.retAddr s0 = some post ∧
        post.rax = BitVec.ofInt 64 (evalQuorumAuth inp) ∧ readU64 post.mem init.rsi = post.rax ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧ post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧ post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
      -- Load all 12 header words (`qa_bb_55`, 19 insns)
      let wTier := readU64 init.mem0 (init.rdi + 0#64)
      let wNow  := readU64 init.mem0 (init.rdi + 8#64)
      let wExp  := readU64 init.mem0 (init.rdi + 16#64)
      let wReqT := readU64 init.mem0 (init.rdi + 24#64)
      let wAppT := readU64 init.mem0 (init.rdi + 32#64)
      let wMaxT := readU64 init.mem0 (init.rdi + 40#64)
      let wNonc := readU64 init.mem0 (init.rdi + 48#64)
      let wLast := readU64 init.mem0 (init.rdi + 56#64)
      let wExpH := readU64 init.mem0 (init.rdi + 64#64)
      let wSgnH := readU64 init.mem0 (init.rdi + 72#64)
      let wSigC := readU64 init.mem0 (init.rdi + 80#64)
      let wResv := readU64 init.mem0 (init.rdi + 120#64)
      have hS55 : ∃ s1, execStraight qa_bb_55 s0 = some s1 ∧
          s1.rdi = init.rdi ∧ s1.r14 = init.rsi ∧ s1.r8 = 0#64 ∧ s1.r9 = 0#64 ∧
          s1.r15 = wTier ∧ s1.rbx = wNow ∧ s1.rsi = wExp ∧ s1.r13 = wAppT ∧
          s1.r10 = wMaxT ∧ s1.r12 = wSigC ∧ s1.flags = X86_64MemSem.subFlags wTier 2#64 ∧
          s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 128#64 ∧ s1.rsp0 = init.rsp0 ∧
          s1.stackAlloc = 128 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
          s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
          SavedRegs6 init.rsp0 s1.stackMem init ∧
          readU64 s1.stackMem (init.rsp0 - 64#64) = wReqT ∧
          readU64 s1.stackMem (init.rsp0 - 112#64) = wNonc ∧
          readU64 s1.stackMem (init.rsp0 - 104#64) = wLast ∧
          readU64 s1.stackMem (init.rsp0 - 72#64) = wExpH ∧
          readU64 s1.stackMem (init.rsp0 - 120#64) = wSgnH ∧
          readU64 s1.stackMem (init.rsp0 - 128#64) = wResv := by
        unfold qa_bb_55
        rw [execStraight_load64_caller (a := init.rdi) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) hReqIn0]; dsimp only [setReg64]
        rw [execStraight_load64_caller (a := init.rdi + 8#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 8 (by decide))]; dsimp only [setReg64]
        rw [execStraight_load64_caller (a := init.rdi + 16#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 16 (by decide))]; dsimp only [setReg64]
        rw [execStraight_load64_caller (a := init.rdi + 24#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 24 (by decide))]; dsimp only [setReg64]
        rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 64)
          (by simp [evalMemAddr, getReg64, h0bp, hD16]) (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr)]; dsimp only [getReg64]
        rw [execStraight_load64_caller (a := init.rdi + 32#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 32 (by decide))]; dsimp only [setReg64]
        rw [execStraight_load64_caller (a := init.rdi + 40#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 40 (by decide))]; dsimp only [setReg64]
        rw [execStraight_load64_caller (a := init.rdi + 48#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 48 (by decide))]; dsimp only [setReg64]
        rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 112)
          (by simp [evalMemAddr, getReg64, h0bp, hD64]) (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr)]; dsimp only [getReg64]
        rw [execStraight_load64_caller (a := init.rdi + 56#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 56 (by decide))]; dsimp only [setReg64]
        rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 104)
          (by simp [evalMemAddr, getReg64, h0bp, hD56]) (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr)]; dsimp only [getReg64]
        rw [execStraight_load64_caller (a := init.rdi + 64#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 64 (by decide))]; dsimp only [setReg64]
        rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 72)
          (by simp [evalMemAddr, getReg64, h0bp, hD24]) (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr)]; dsimp only [getReg64]
        rw [execStraight_load64_caller (a := init.rdi + 72#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 72 (by decide))]; dsimp only [setReg64]
        rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 120)
          (by simp [evalMemAddr, getReg64, h0bp, hD72]) (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr)]; dsimp only [getReg64]
        rw [execStraight_load64_caller (a := init.rdi + 80#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 80 (by decide))]; dsimp only [setReg64]
        rw [execStraight_load64_caller (a := init.rdi + 120#64) (by simp [evalMemAddr, getReg64, h0di]) (by exact h0rd) (hReqIn 120 (by decide))]; dsimp only [setReg64]
        rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 128)
          (by simp [evalMemAddr, getReg64, h0bp, hD80]) (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr)]; dsimp only [getReg64]
        simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval,
          h0di, h014, h0r8, h0r9, h0bp, h0sp, h0sp0, h0al, h0sk, h0d, h0f, h0m, h0rd, h0wr]
        have hW0Eq : readU64 init.mem0 init.rdi = wTier := by dsimp only [wTier]; rw [BitVec.add_zero]
        refine ⟨_, rfl, rfl, rfl, rfl, rfl, hW0Eq, rfl, rfl, rfl, rfl, rfl, by rw [hW0Eq],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (((((h0Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
        · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
        · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
        · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
        · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
        · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
              readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
        · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
      obtain ⟨s1, hE55, h1di, h114, h1r8, h1r9, h115, h1bx, h1si, h113, h110, h112, h1fl,
              h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1Sav, h1ReqT, h1Nonc, h1Last, h1ExpH, h1SgnH, h1Resv⟩ := hS55
      apply execUnifiedLoop_via_block c.h55 hE55 (by simp [qa_bb_0, qa_bb_55]; omega)
      have hf55 : fuel - qa_bb_0.length - 1 - qa_bb_55.length = (fuel - 38) + 1 := by simp [qa_bb_0, qa_bb_55]; omega
      rw [hf55]
      -- Helper for stack reads on any state sharing `s1`'s frame geometry
      have hRdS : ∀ (s : MemState) (k : Nat), s.rsp = init.rsp0 - 128#64 → s.rsp0 = init.rsp0 →
          s.stackAlloc = 128 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
          8 ≤ k → k ≤ 128 →
          readMem64Checked s (init.rsp0 - BitVec.ofNat 64 k) = (readU64 s.stackMem (init.rsp0 - BitVec.ofNat 64 k), s) :=
        fun s k hsp hsp0 hal hrd hwr hk1 hk2 => by
          have hR := readMem64Checked_stack (st := s) (stackBytes := 128) (k := k) (by decide) (by decide)
            (by rw [hsp, hsp0]) hal (by rw [hsp0, hrd]; exact hRdDisj) (by rw [hsp0, hwr]; exact hWrDisj) hk1 hk2
          simpa [hsp0] using hR
      -- Fast error chain from PC `364` / `331` / `305` / `184` / `139` when `r8 ≠ 0#64`
      have hErr364 : ∀ f' s, 130 ≤ f' → s.r8 ≠ 0#64 → s.rdi = init.rdi → s.r14 = init.rsi →
          s.r15 = wTier → s.r12 = wSigC → s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 →
          s.rsp0 = init.rsp0 → s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
          s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
          SavedRegs6 init.rsp0 s.stackMem init → readU64 s.stackMem (init.rsp0 - 128#64) = wResv →
          ∃ post, execUnifiedLoop f' prog 364 init.retAddr s = some post ∧
            post.rax = s.r8 ∧ readU64 post.mem init.rsi = s.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
            post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
            post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
        intro f' s hf' hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
        apply execUnifiedLoop_via_block c.h364 (st' := { s with flags := X86_64MemSem.subFlags s.r8 0#64 }) (by unfold qa_bb_364 execStraight; rfl) (by simp [qa_bb_364]; omega)
        rw [show f' - qa_bb_364.length = (f' - 2) + 1 by simp [qa_bb_364]; omega,
            execUnifiedLoop_jcc_true c.h368 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
        exact qa_err_from_389 (fuel := f' - 2) c (by omega) hr8 hReqNW hAudNW hReqRd hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hRdDisj hWrDisj hSv hRv
      have hErr331 : ∀ f' s, 134 ≤ f' → s.r8 ≠ 0#64 → s.rdi = init.rdi → s.r14 = init.rsi →
          s.r15 = wTier → s.r12 = wSigC → s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 →
          s.rsp0 = init.rsp0 → s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
          s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
          SavedRegs6 init.rsp0 s.stackMem init → readU64 s.stackMem (init.rsp0 - 128#64) = wResv →
          ∃ post, execUnifiedLoop f' prog 331 init.retAddr s = some post ∧
            post.rax = s.r8 ∧ readU64 post.mem init.rsi = s.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
            post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
            post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
        intro f' s hf' hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
        apply execUnifiedLoop_via_block c.h331 (st' := { s with flags := X86_64MemSem.subFlags s.r8 0#64 }) (by unfold qa_bb_331 execStraight; rfl) (by simp [qa_bb_331]; omega)
        rw [show f' - qa_bb_331.length = (f' - 2) + 1 by simp [qa_bb_331]; omega,
            execUnifiedLoop_jcc_true c.h335 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
        exact hErr364 (f' - 2) _ (by omega) hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
      have hErr305 : ∀ f' s, 138 ≤ f' → s.r8 ≠ 0#64 → s.rdi = init.rdi → s.r14 = init.rsi →
          s.r15 = wTier → s.r12 = wSigC → s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 →
          s.rsp0 = init.rsp0 → s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
          s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
          SavedRegs6 init.rsp0 s.stackMem init → readU64 s.stackMem (init.rsp0 - 128#64) = wResv →
          ∃ post, execUnifiedLoop f' prog 305 init.retAddr s = some post ∧
            post.rax = s.r8 ∧ readU64 post.mem init.rsi = s.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
            post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
            post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
        intro f' s hf' hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
        apply execUnifiedLoop_via_block c.h305 (st' := { s with flags := X86_64MemSem.subFlags s.r8 0#64 }) (by unfold qa_bb_305 execStraight; rfl) (by simp [qa_bb_305]; omega)
        rw [show f' - qa_bb_305.length = (f' - 2) + 1 by simp [qa_bb_305]; omega,
            execUnifiedLoop_jcc_true c.h309 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
        exact hErr331 (f' - 2) _ (by omega) hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
      have hErr184 : ∀ f' s, 142 ≤ f' → s.r8 ≠ 0#64 → s.rdi = init.rdi → s.r14 = init.rsi →
          s.r15 = wTier → s.r12 = wSigC → s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 128#64 →
          s.rsp0 = init.rsp0 → s.stackAlloc = 128 → s.stack = [] → s.rspDirty = false → s.fault = false →
          s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
          SavedRegs6 init.rsp0 s.stackMem init → readU64 s.stackMem (init.rsp0 - 128#64) = wResv →
          ∃ post, execUnifiedLoop f' prog 184 init.retAddr s = some post ∧
            post.rax = s.r8 ∧ readU64 post.mem init.rsi = s.r8 ∧ post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
            post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧ post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
            post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
        intro f' s hf' hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
        apply execUnifiedLoop_via_block c.h184 (st' := { s with flags := X86_64MemSem.subFlags s.r8 0#64 }) (by unfold qa_bb_184 execStraight; rfl) (by simp [qa_bb_184]; omega)
        rw [show f' - qa_bb_184.length = (f' - 2) + 1 by simp [qa_bb_184]; omega,
            execUnifiedLoop_jcc_true c.h188 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hr8])]
        exact hErr305 (f' - 2) _ (by omega) hr8 hdi h14 h15 h12 hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hSv hRv
      have hUleNat : ∀ (a b : BitVec 64), (UInt64.ofBitVec a ≤ UInt64.ofBitVec b) ↔ a.toNat ≤ b.toNat := fun _ _ => by
        simp [UInt64.le_iff_toBitVec_le, BitVec.le_def]
      have hUltNat : ∀ (a b : BitVec 64), (UInt64.ofBitVec a < UInt64.ofBitVec b) ↔ a.toNat < b.toNat := fun _ _ => by
        simp [UInt64.lt_iff_toBitVec_lt, BitVec.lt_def]
      -- Check 2: `action_tier ≤ 2` (else `-2`)
      unfold evalQuorumAuth; rw [if_pos (hLenIff.mp hLen)]
      by_cases hTier : inp.action_tier ≤ 2
      · rw [if_pos hTier]
        have hTierNat : wTier.toNat ≤ 2 := hTier
        rw [execUnifiedLoop_jcc_true c.h130 (by rw [h1fl, bv64_subFlags_eq_be]; simp [BitVec.ule, hTierNat])]
        -- PC 139: `cmp r8, 0; jne 184` (not taken since r8 = 0)
        apply execUnifiedLoop_via_block c.h139 (st' := { s1 with flags := X86_64MemSem.subFlags 0#64 0#64 })
          (by unfold qa_bb_139 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h1r8]; rfl) (by simp [qa_bb_139]; omega)
        rw [show fuel - 38 - qa_bb_139.length = (fuel - 40) + 1 by simp [qa_bb_139]; omega,
            execUnifiedLoop_jcc_false c.h143 rfl]
        -- Check 3: `now < expires_at ∧ expires_at - now ≤ max_ttl` (else `-3`)
        apply execUnifiedLoop_via_block c.h145 (st' := { s1 with flags := X86_64MemSem.subFlags wNow wExp })
          (by unfold qa_bb_145 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h1bx, h1si]; rfl) (by simp [qa_bb_145]; omega)
        rw [show fuel - 40 - qa_bb_145.length = (fuel - 42) + 1 by simp [qa_bb_145]; omega]
        by_cases hNowLt : inp.now < inp.expires_at
        · have hNowNat : wNow.toNat < wExp.toNat := hNowLt
          rw [execUnifiedLoop_jcc_false c.h148 (by simp [bv64_subFlags_eq_ae, BitVec.ult, hNowNat])]
          let remTtl := wExp - wNow
          have hS150 : ∃ s2, execStraight qa_bb_150 { s1 with flags := X86_64MemSem.subFlags wNow wExp } = some s2 ∧
              s2.rdi = init.rdi ∧ s2.r14 = init.rsi ∧ s2.r8 = 0#64 ∧ s2.r9 = 0#64 ∧
              s2.r15 = wTier ∧ s2.r13 = wAppT ∧ s2.r10 = wMaxT ∧ s2.r12 = wSigC ∧ s2.r11 = remTtl ∧
              s2.flags = X86_64MemSem.subFlags remTtl wMaxT ∧
              s2.rbp = init.rsp0 - 48#64 ∧ s2.rsp = init.rsp0 - 128#64 ∧ s2.rsp0 = init.rsp0 ∧
              s2.stackAlloc = 128 ∧ s2.stack = [] ∧ s2.rspDirty = false ∧ s2.fault = false ∧
              s2.mem = init.mem0 ∧ s2.readable = init.readable ∧ s2.writable = [(init.rsi, 32#64)] ∧
              SavedRegs6 init.rsp0 s2.stackMem init ∧
              readU64 s2.stackMem (init.rsp0 - 64#64) = wReqT ∧
              readU64 s2.stackMem (init.rsp0 - 112#64) = wNonc ∧
              readU64 s2.stackMem (init.rsp0 - 104#64) = wLast ∧
              readU64 s2.stackMem (init.rsp0 - 72#64) = wExpH ∧
              readU64 s2.stackMem (init.rsp0 - 120#64) = wSgnH ∧
              readU64 s2.stackMem (init.rsp0 - 128#64) = wResv := by
            unfold qa_bb_150 execStraight
            simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, setReg64, aluEval,
              h1di, h114, h1r8, h1r9, h115, h1bx, h1si, h113, h110, h112, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr,
              hD40, writeMem64Checked_stack_of (k := 88) (by decide) (by decide) hWrDisj (by decide) (by decide)]
            refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              h1Sav.writeSpill (by decide) (by omega) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h1ReqT]
            · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h1Nonc]
            · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h1Last]
            · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h1ExpH]
            · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h1SgnH]
            · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h1Resv]
          obtain ⟨s2, hE150, h2di, h214, h2r8, h2r9, h215, h213, h210, h212, h211, h2fl,
                  h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr, h2Sav, h2ReqT, h2Nonc, h2Last, h2ExpH, h2SgnH, h2Resv⟩ := hS150
          apply execUnifiedLoop_via_block c.h150 hE150 (by simp [qa_bb_150]; omega)
          rw [show fuel - 42 - qa_bb_150.length = (fuel - 48) + 1 by simp [qa_bb_150]; omega]
          by_cases hRemLe : inp.expires_at - inp.now ≤ inp.max_ttl
          · rw [if_pos ⟨hNowLt, hRemLe⟩]
            have hRemNat : remTtl.toNat ≤ wMaxT.toNat := hRemLe
            rw [execUnifiedLoop_jcc_true c.h166 (by rw [h2fl, bv64_subFlags_eq_be]; simp [BitVec.ule, hRemNat])]
            rw [show fuel - 48 = (fuel - 49) + 1 by omega, execUnifiedLoop_jmp c.h175]
            -- PC 184: `cmp r8, 0; jne 305` (not taken)
            apply execUnifiedLoop_via_block c.h184 (st' := { s2 with flags := X86_64MemSem.subFlags 0#64 0#64 })
              (by unfold qa_bb_184 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h2r8]; rfl) (by simp [qa_bb_184]; omega)
            rw [show fuel - 49 - qa_bb_184.length = (fuel - 51) + 1 by simp [qa_bb_184]; omega,
                execUnifiedLoop_jcc_false c.h188 rfl]
            -- Check 4: `1 ≤ approved ∧ approved ≤ requested ∧ approved ≤ rem_ttl ∧ requested ≤ max_ttl ∧ max_ttl ≤ 86400`
            let bA := !BitVec.ult wAppT 1#64
            let bB := BitVec.ule wAppT wReqT
            let bC := BitVec.ule wAppT remTtl
            let bD := BitVec.ule wReqT wMaxT
            let bE := BitVec.ule wMaxT 0x15180#64
            have hS190 : ∃ s3, execStraight qa_bb_190 { s2 with flags := X86_64MemSem.subFlags 0#64 0#64 } = some s3 ∧
                s3.rdi = init.rdi ∧ s3.r14 = init.rsi ∧ s3.r8 = 0#64 ∧ s3.r9 = 0#64 ∧
                s3.r15 = wTier ∧ s3.r13 = wAppT ∧ s3.r12 = wSigC ∧
                s3.r11 = cond (bA && bB && bC) 1#64 0#64 ∧
                s3.rbp = init.rsp0 - 48#64 ∧ s3.rsp = init.rsp0 - 128#64 ∧ s3.rsp0 = init.rsp0 ∧
                s3.stackAlloc = 128 ∧ s3.stack = [] ∧ s3.rspDirty = false ∧ s3.fault = false ∧
                s3.mem = init.mem0 ∧ s3.readable = init.readable ∧ s3.writable = [(init.rsi, 32#64)] ∧
                SavedRegs6 init.rsp0 s3.stackMem init ∧
                readU64 s3.stackMem (init.rsp0 - 88#64) = cond bD 1#64 0#64 ∧
                readU64 s3.stackMem (init.rsp0 - 64#64) = cond bE 1#64 0#64 ∧
                readU64 s3.stackMem (init.rsp0 - 112#64) = wNonc ∧
                readU64 s3.stackMem (init.rsp0 - 104#64) = wLast ∧
                readU64 s3.stackMem (init.rsp0 - 72#64) = wExpH ∧
                readU64 s3.stackMem (init.rsp0 - 120#64) = wSgnH ∧
                readU64 s3.stackMem (init.rsp0 - 128#64) = wResv := by
              have hSplit190 : qa_bb_190 =
                  [ .aluRI (.w64) (.cmp) (.r13) 1#64, .setcc (.ae) (.lo (.rax)), .movzx8 (.rax) (.lo (.rax)) ] ++
                  [ .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 } (.rax),
                    .load (.w64) (.rcx) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } ] ++
                  [ .aluRR (.w64) (.cmp) (.r13) (.rcx), .setcc (.be) (.lo (.rax)), .movzx8 (.rsi) (.lo (.rax)),
                    .aluRR (.w64) (.cmp) (.r13) (.r11), .setcc (.be) (.lo (.rax)), .movzx8 (.rbx) (.lo (.rax)),
                    .movRR (.w64) (.rax) (.rcx), .aluRR (.w64) (.cmp) (.rcx) (.r10), .setcc (.be) (.lo (.rax)),
                    .movzx8 (.rax) (.lo (.rax)) ] ++
                  [ .store (.w64) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd8#64 } (.rax) ] ++
                  [ .aluRI (.w64) (.cmp) (.r10) 0x15180#64, .setcc (.be) (.lo (.rax)), .movzx8 (.rax) (.lo (.rax)) ] ++
                  [ .store (.w64) { base := some (.rbp), index := none, disp := some 0xfffffffffffffff0#64 } (.rax),
                    .load (.w64) (.r10) { base := some (.rbp), index := none, disp := some 0xffffffffffffffd0#64 } ] ++
                  [ .aluRR (.w32) (.and) (.r10) (.rsi), .movRR (.w64) (.r11) (.r10), .aluRR (.w32) (.and) (.r11) (.rbx) ] := rfl
              rw [hSplit190, execStraight_append, execStraight_append, execStraight_append,
                  execStraight_append, execStraight_append, execStraight_append]
              have hP1 : execStraight [.aluRI .w64 .cmp .r13 1#64, .setcc .ae (.lo .rax), .movzx8 .rax (.lo .rax)]
                  { s2 with flags := X86_64MemSem.subFlags 0#64 0#64 } =
                  some { s2 with rax := cond bA 1#64 0#64, flags := X86_64MemSem.subFlags wAppT 1#64 } := by
                unfold execStraight
                simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, setReg8, getReg8, aluEval,
                  bv64_subFlags_eq_ae, bv64_setcc_movzx_lo, h213, bA]
              rw [hP1]; dsimp only
              rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 96)
                (by simp [evalMemAddr, getReg64, h2bp, hD48]) (by decide) (by decide) hWrDisj (by decide) (by decide)
                (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2wr)]; dsimp only [getReg64]
              rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 64)
                (by simp [evalMemAddr, getReg64, h2bp, hD16]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr), execStraight_nil]; dsimp only [setReg64]
              have hRd16Eq : readU64 (writeU64 s2.stackMem (init.rsp0 - 96#64) (cond bA 1#64 0#64)) (init.rsp0 - 64#64) = wReqT := by
                rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h2ReqT]
              rw [hRd16Eq]
              let sm1 := writeU64 s2.stackMem (init.rsp0 - 96#64) (cond bA 1#64 0#64)
              have hP2 : execStraight [.aluRR .w64 .cmp .r13 .rcx, .setcc .be (.lo .rax), .movzx8 .rsi (.lo .rax),
                  .aluRR .w64 .cmp .r13 .r11, .setcc .be (.lo .rax), .movzx8 .rbx (.lo .rax),
                  .movRR .w64 .rax .rcx, .aluRR .w64 .cmp .rcx .r10, .setcc .be (.lo .rax), .movzx8 .rax (.lo .rax)]
                  { s2 with rax := cond bA 1#64 0#64, rcx := wReqT, flags := X86_64MemSem.subFlags wAppT 1#64, stackMem := sm1 } =
                  some ({ s2 with
                    rax := cond bD 1#64 0#64, rcx := wReqT, rsi := cond bB 1#64 0#64, rbx := cond bC 1#64 0#64,
                    flags := X86_64MemSem.subFlags wReqT wMaxT, stackMem := sm1 }) := by
                unfold execStraight
                simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, setReg8, getReg8, aluEval,
                  bv64_subFlags_eq_be, bv64_setcc_movzx_lo, h213, h211, h210, bB, bC, bD]
              rw [hP2]; dsimp only
              rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 88)
                (by simp [evalMemAddr, getReg64, h2bp, hD40]) (by decide) (by decide) hWrDisj (by decide) (by decide)
                (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2wr), execStraight_nil]; dsimp only [getReg64]
              let sm2 := writeU64 sm1 (init.rsp0 - 88#64) (cond bD 1#64 0#64)
              have hP3 : execStraight [.aluRI .w64 .cmp .r10 0x15180#64, .setcc .be (.lo .rax), .movzx8 .rax (.lo .rax)]
                  ({ s2 with
                    rax := cond bD 1#64 0#64, rcx := wReqT, rsi := cond bB 1#64 0#64, rbx := cond bC 1#64 0#64,
                    flags := X86_64MemSem.subFlags wReqT wMaxT, stackMem := sm2 }) =
                  some ({ s2 with
                    rax := cond bE 1#64 0#64, rcx := wReqT, rsi := cond bB 1#64 0#64, rbx := cond bC 1#64 0#64,
                    flags := X86_64MemSem.subFlags wMaxT 0x15180#64, stackMem := sm2 }) := by
                unfold execStraight
                simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, setReg8, getReg8, aluEval,
                  bv64_subFlags_eq_be, bv64_setcc_movzx_lo, h210, bE]
              rw [hP3]; dsimp only
              rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 64)
                (by simp [evalMemAddr, getReg64, h2bp, hD16]) (by decide) (by decide) hWrDisj (by decide) (by decide)
                (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2wr)]; dsimp only [getReg64]
              rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 128) (k := 96)
                (by simp [evalMemAddr, getReg64, h2bp, hD48]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr), execStraight_nil]; dsimp only [setReg64]
              let sm3 := writeU64 sm2 (init.rsp0 - 64#64) (cond bE 1#64 0#64)
              have hRdA : readU64 sm3 (init.rsp0 - 96#64) = cond bA 1#64 0#64 := by
                dsimp only [sm3, sm2, sm1]
                rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
              rw [hRdA]
              have hP4 : execStraight [.aluRR .w32 .and .r10 .rsi, .movRR .w64 .r11 .r10, .aluRR .w32 .and .r11 .rbx]
                  ({ s2 with
                    rax := cond bE 1#64 0#64, rcx := wReqT, rsi := cond bB 1#64 0#64, rbx := cond bC 1#64 0#64,
                    r10 := cond bA 1#64 0#64, flags := X86_64MemSem.subFlags wMaxT 0x15180#64, stackMem := sm3 }) =
                  some ({ s2 with
                    rax := cond bE 1#64 0#64, rcx := wReqT, rsi := cond bB 1#64 0#64, rbx := cond bC 1#64 0#64,
                    r10 := cond (bA && bB) 1#64 0#64, r11 := cond (bA && bB && bC) 1#64 0#64,
                    flags := X86_64MemSem.logicFlags (BitVec.extractLsb' 0 32 (cond (bA && bB) 1#64 0#64) &&& BitVec.extractLsb' 0 32 (cond bC 1#64 0#64)),
                    stackMem := sm3 }) := by
                unfold execStraight
                simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, getReg32, setReg32, aluEval, bv64_extract32_and_cond]
              rw [hP4]
              refine ⟨_, rfl, h2di, h214, h2r8, h2r9, h215, h213, h212, rfl, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr,
                ((h2Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide),
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
              · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
              · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h2Nonc]
              · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h2Last]
              · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h2ExpH]
              · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h2SgnH]
              · rw [readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide),
                    readU64_writeU64_stack_ne _ init.rsp0 _ (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide), h2Resv]
            obtain ⟨s3, hE190, h3di, h314, h3r8, h3r9, h315, h313, h312, h311,
                    h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3m, h3rd, h3wr, h3Sav, h3bD, h3bE, h3Nonc, h3Last, h3ExpH, h3SgnH, h3Resv⟩ := hS190
            apply execUnifiedLoop_via_block c.h190 hE190 (by simp [qa_bb_190]; omega)
            let bAll := bA && bB && bC && bD && bE
            have hS272 : ∃ s4, execStraight qa_bb_272 s3 = some s4 ∧
                s4.rdi = init.rdi ∧ s4.r14 = init.rsi ∧ s4.r8 = 0#64 ∧ s4.r9 = 0#64 ∧
                s4.r15 = wTier ∧ s4.r13 = wAppT ∧ s4.r12 = wSigC ∧
                evalCond .ne s4.flags = some bAll ∧
                s4.rbp = init.rsp0 - 48#64 ∧ s4.rsp = init.rsp0 - 128#64 ∧ s4.rsp0 = init.rsp0 ∧
                s4.stackAlloc = 128 ∧ s4.stack = [] ∧ s4.rspDirty = false ∧ s4.fault = false ∧
                s4.mem = init.mem0 ∧ s4.readable = init.readable ∧ s4.writable = [(init.rsi, 32#64)] ∧
                s4.stackMem = s3.stackMem := by
              unfold qa_bb_272 execStraight
              simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, setReg64, setReg32, getReg32, aluEval,
                h3di, h314, h3r8, h3r9, h315, h313, h312, h311, h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3m, h3rd, h3wr,
                hD40, hD16,
                readMem64Checked_stack_of (k := 88) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                readMem64Checked_stack_of (k := 64) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                h3bD, h3bE, bv64_extract32_and_cond, bv64_testSelf_ne, bv64_cond_eq_zero, Bool.not_not]
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only [bAll]; cases (bA && bB && bC && bD && bE) <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨s4, hE272, h4di, h414, h4r8, h4r9, h415, h413, h412, h4fl,
                    h4bp, h4sp, h4sp0, h4al, h4sk, h4d, h4f, h4m, h4rd, h4wr, h4sm⟩ := hS272
            apply execUnifiedLoop_via_block c.h272 hE272 (by simp [qa_bb_190, qa_bb_272]; omega)
            rw [show fuel - 51 - qa_bb_190.length - qa_bb_272.length = (fuel - 84) + 1 by simp [qa_bb_190, qa_bb_272]; omega]
            have hTtlIff : bAll = true ↔
                1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
                inp.approved_ttl ≤ inp.expires_at - inp.now ∧
                inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 := by
              simp only [bAll, bA, bB, bC, bD, bE, Bool.and_eq_true, Bool.not_eq_true',
                BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq,
                bv64_15180_toNat, inp, quorumInputOfMem, UInt64.le_iff_toBitVec_le, BitVec.le_def,
                UInt64.toBitVec_ofBitVec, show (1#64 : BitVec 64).toNat = 1 from rfl,
                show (1 : UInt64).toBitVec.toNat = 1 from rfl,
                show (86400 : UInt64).toBitVec.toNat = 86400 from rfl]
              constructor
              · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨Nat.le_of_not_lt h1, h2, h3, h4, h5⟩
              · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨Nat.not_lt.mpr h1, h2⟩, h3⟩, h4⟩, h5⟩
            by_cases hTtl : 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
                inp.approved_ttl ≤ inp.expires_at - inp.now ∧
                inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400
            · rw [if_pos hTtl, execUnifiedLoop_jcc_true c.h296 (by rw [h4fl, hTtlIff.mpr hTtl])]
              -- Check 5: `last_seen_nonce < nonce_seq` (PC `305..324`)
              apply execUnifiedLoop_via_block c.h305 (st' := { s4 with flags := X86_64MemSem.subFlags 0#64 0#64 })
                (by unfold qa_bb_305 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h4r8]; rfl) (by simp [qa_bb_305]; omega)
              rw [show fuel - 84 - qa_bb_305.length = (fuel - 86) + 1 by simp [qa_bb_305]; omega,
                  execUnifiedLoop_jcc_false c.h309 rfl]
              have hS311 : ∃ s5, execStraight qa_bb_311 { s4 with flags := X86_64MemSem.subFlags 0#64 0#64 } = some s5 ∧
                  s5.rdi = init.rdi ∧ s5.r14 = init.rsi ∧ s5.r8 = 0#64 ∧ s5.r9 = 0#64 ∧
                  s5.r15 = wTier ∧ s5.r13 = wAppT ∧ s5.r12 = wSigC ∧
                  s5.flags = X86_64MemSem.subFlags wLast wNonc ∧
                  s5.rbp = init.rsp0 - 48#64 ∧ s5.rsp = init.rsp0 - 128#64 ∧ s5.rsp0 = init.rsp0 ∧
                  s5.stackAlloc = 128 ∧ s5.stack = [] ∧ s5.rspDirty = false ∧ s5.fault = false ∧
                  s5.mem = init.mem0 ∧ s5.readable = init.readable ∧ s5.writable = [(init.rsi, 32#64)] ∧
                  s5.stackMem = s3.stackMem := by
                unfold qa_bb_311 execStraight
                simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, setReg64, aluEval,
                  h4di, h414, h4r8, h4r9, h415, h413, h412, h4bp, h4sp, h4sp0, h4al, h4sk, h4d, h4f, h4m, h4rd, h4wr, h4sm,
                  hD56, hD64,
                  readMem64Checked_stack_of (k := 104) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                  readMem64Checked_stack_of (k := 112) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                  h3Last, h3Nonc]
                exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨s5, hE311, h5di, h514, h5r8, h5r9, h515, h513, h512, h5fl,
                      h5bp, h5sp, h5sp0, h5al, h5sk, h5d, h5f, h5m, h5rd, h5wr, h5sm⟩ := hS311
              apply execUnifiedLoop_via_block c.h311 hE311 (by simp [qa_bb_311]; omega)
              rw [show fuel - 86 - qa_bb_311.length = (fuel - 90) + 1 by simp [qa_bb_311]; omega]
              by_cases hNonc : inp.last_seen_nonce < inp.nonce_seq
              · rw [if_pos hNonc]
                have hNoncNat : wLast.toNat < wNonc.toNat := hNonc
                rw [execUnifiedLoop_jcc_true c.h322 (by rw [h5fl, bv64_subFlags_eq_b]; simp [BitVec.ult, hNoncNat])]
                -- Check 6: `signed_host = expected_host ∧ expected_host ≠ 0` (PC `331..357`)
                apply execUnifiedLoop_via_block c.h331 (st' := { s5 with flags := X86_64MemSem.subFlags 0#64 0#64 })
                  (by unfold qa_bb_331 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h5r8]; rfl) (by simp [qa_bb_331]; omega)
                rw [show fuel - 90 - qa_bb_331.length = (fuel - 92) + 1 by simp [qa_bb_331]; omega,
                    execUnifiedLoop_jcc_false c.h335 rfl]
                have hS337 : ∃ s6, execStraight qa_bb_337 { s5 with flags := X86_64MemSem.subFlags 0#64 0#64 } = some s6 ∧
                    s6.rdi = init.rdi ∧ s6.r14 = init.rsi ∧ s6.r8 = 0#64 ∧ s6.r9 = 0#64 ∧
                    s6.r15 = wTier ∧ s6.r13 = wAppT ∧ s6.r12 = wSigC ∧
                    s6.flags = X86_64MemSem.subFlags wSgnH wExpH ∧
                    s6.rbp = init.rsp0 - 48#64 ∧ s6.rsp = init.rsp0 - 128#64 ∧ s6.rsp0 = init.rsp0 ∧
                    s6.stackAlloc = 128 ∧ s6.stack = [] ∧ s6.rspDirty = false ∧ s6.fault = false ∧
                    s6.mem = init.mem0 ∧ s6.readable = init.readable ∧ s6.writable = [(init.rsi, 32#64)] ∧
                    s6.stackMem = s3.stackMem := by
                  unfold qa_bb_337 execStraight
                  simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, setReg64, aluEval,
                    h5di, h514, h5r8, h5r9, h515, h513, h512, h5bp, h5sp, h5sp0, h5al, h5sk, h5d, h5f, h5m, h5rd, h5wr, h5sm,
                    hD72, hD24,
                    readMem64Checked_stack_of (k := 120) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                    readMem64Checked_stack_of (k := 72) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                    h3SgnH, h3ExpH]
                  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                obtain ⟨s6, hE337, h6di, h614, h6r8, h6r9, h615, h613, h612, h6fl,
                        h6bp, h6sp, h6sp0, h6al, h6sk, h6d, h6f, h6m, h6rd, h6wr, h6sm⟩ := hS337
                apply execUnifiedLoop_via_block c.h337 hE337 (by simp [qa_bb_337]; omega)
                rw [show fuel - 92 - qa_bb_337.length = (fuel - 96) + 1 by simp [qa_bb_337]; omega]
                have hHostEqIff : wSgnH = wExpH ↔ inp.signed_host = inp.expected_host := by
                  unfold inp quorumInputOfMem; constructor
                  · intro h; exact congrArg UInt64.ofBitVec h
                  · intro h; exact congrArg UInt64.toBitVec h
                have hHostNeIff : wExpH ≠ 0#64 ↔ inp.expected_host ≠ 0 := by
                  unfold inp quorumInputOfMem; constructor
                  · intro h he; exact h (congrArg UInt64.toBitVec he)
                  · intro h he; exact h (congrArg UInt64.ofBitVec he)
                by_cases hHostEq : wSgnH = wExpH
                · rw [execUnifiedLoop_jcc_false c.h348 (by rw [h6fl, bv64_subFlags_eq_ne, hHostEq]; simp)]
                  apply execUnifiedLoop_via_block c.h350 (st' := { s6 with flags := X86_64MemSem.subFlags wExpH 0#64 })
                    (by unfold qa_bb_350 execStraight
                        simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, X86_64MemSem.initMemStateFromAbi, evalMemAddr, getReg64, aluEval,
                          h6bp, h6sp, h6sp0, h6al, h6rd, h6wr, hD24,
                          readMem64Checked_stack_of (k := 72) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
                          h6sm, h3ExpH])
                    (by simp [qa_bb_350]; omega)
                  rw [show fuel - 96 - qa_bb_350.length = (fuel - 98) + 1 by simp [qa_bb_350]; omega]
                  by_cases hHostNz : wExpH ≠ 0#64
                  · rw [if_pos ⟨hHostEqIff.mp hHostEq, hHostNeIff.mp hHostNz⟩,
                        execUnifiedLoop_jcc_true c.h355 (by simp [bv64_subFlags_eq_ne, beq_false_of_ne hHostNz])]
                    -- Check 7: `1 ≤ sig_count ∧ sig_count ≤ 4` (PC `364..382`)
                    apply execUnifiedLoop_via_block c.h364 (st' := { s6 with flags := X86_64MemSem.subFlags 0#64 0#64 })
                      (by unfold qa_bb_364 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h6r8]; rfl) (by simp [qa_bb_364]; omega)
                    rw [show fuel - 98 - qa_bb_364.length = (fuel - 100) + 1 by simp [qa_bb_364]; omega,
                        execUnifiedLoop_jcc_false c.h368 rfl]
                    apply execUnifiedLoop_via_block c.h370 (st' := { s6 with flags := X86_64MemSem.subFlags wSigC 1#64 })
                      (by unfold qa_bb_370 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h612]; rfl) (by simp [qa_bb_370]; omega)
                    rw [show fuel - 100 - qa_bb_370.length = (fuel - 102) + 1 by simp [qa_bb_370]; omega]
                    by_cases hSigLo : 1 ≤ wSigC.toNat
                    · rw [execUnifiedLoop_jcc_false c.h374 (by simp [bv64_subFlags_eq_b, BitVec.ult]; omega)]
                      apply execUnifiedLoop_via_block c.h376 (st' := { s6 with flags := X86_64MemSem.subFlags wSigC 4#64 })
                        (by unfold qa_bb_376 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h612]; rfl) (by simp [qa_bb_376]; omega)
                      rw [show fuel - 102 - qa_bb_376.length = (fuel - 104) + 1 by simp [qa_bb_376]; omega]
                      by_cases hSigHi : wSigC.toNat ≤ 4
                      · rw [if_pos ⟨hSigLo, hSigHi⟩,
                            execUnifiedLoop_jcc_true c.h380 (by rw [bv64_subFlags_eq_be]; simp [BitVec.ule, hSigHi])]
                        apply execUnifiedLoop_via_block c.h389 (st' := { s6 with flags := X86_64MemSem.subFlags 0#64 0#64 })
                          (by unfold qa_bb_389 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h6r8]; rfl) (by simp [qa_bb_389]; omega)
                        rw [show fuel - 104 - qa_bb_389.length = (fuel - 106) + 1 by simp [qa_bb_389]; omega,
                            execUnifiedLoop_jcc_false c.h393 rfl]
                        have hL := qa_loop1_and_popcount_ok c (retAddr := init.retAddr) (fuel := fuel - 106)
                          (st := { s6 with flags := X86_64MemSem.subFlags 0#64 0#64 }) (by omega) hReqNW hAudNW hReqRd
                          h6di h614 h615 h612 h6r8 h6r9 (by rw [h615]; exact hTierNat)
                          (by rw [h612]; exact hSigLo) (by rw [h612]; exact hSigHi)
                          h6bp h6sp h6sp0 h6al h6sk h6d h6f h6m h6rd h6wr hRdDisj hWrDisj
                          (by rw [h6sm]; exact h3Sav) (by rw [h6sm]; exact h3Resv)
                        obtain ⟨post, hEx, hax, haud, hRest⟩ := hL
                        refine ⟨post, hEx, ?_, haud, hRest⟩
                        rw [hax]; dsimp only
                        change (if (evalSigSlots inp).1 = 0 then
                          if (if inp.action_tier = 0 then (if ((evalSigSlots inp).2 &&& 1) ≠ 0 then 0 else -11)
                              else if inp.action_tier = 1 then (if ((evalSigSlots inp).2 &&& 5) ≠ 0 then 0 else -12)
                              else (if 2 ≤ popcount4 (evalSigSlots inp).2 then 0 else -13)) = 0 then
                            if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0#64 else BitVec.ofInt 64 (-14)
                          else BitVec.ofInt 64 (if inp.action_tier = 0 then (if ((evalSigSlots inp).2 &&& 1) ≠ 0 then 0 else -11)
                              else if inp.action_tier = 1 then (if ((evalSigSlots inp).2 &&& 5) ≠ 0 then 0 else -12)
                              else (if 2 ≤ popcount4 (evalSigSlots inp).2 then 0 else -13))
                        else BitVec.ofInt 64 (evalSigSlots inp).1) = _
                        by_cases hs : (evalSigSlots inp).1 = 0
                        · simp only [hs, ↓reduceIte]
                          by_cases ht : (if inp.action_tier = 0 then (if ((evalSigSlots inp).2 &&& 1) ≠ 0 then 0 else -11)
                                         else if inp.action_tier = 1 then (if ((evalSigSlots inp).2 &&& 5) ≠ 0 then 0 else -12)
                                         else (if 2 ≤ popcount4 (evalSigSlots inp).2 then 0 else -13)) = 0
                          · simp only [ht, ↓reduceIte]
                            by_cases hr : inp.reserved_zero = 0 ∧ unusedSlotsZero inp <;> simp only [hr, ↓reduceIte] <;> rfl
                          · simp only [ht, ↓reduceIte]
                        · simp only [hs, ↓reduceIte]
                      · rw [if_neg (fun h => hSigHi h.2),
                            execUnifiedLoop_jcc_false c.h380 (by rw [bv64_subFlags_eq_be]; simp [BitVec.ule, hSigHi])]
                        apply execUnifiedLoop_via_block c.h382
                          (st' := { s6 with r8 := 0xfffffffffffffff9#64, flags := X86_64MemSem.subFlags wSigC 4#64 })
                          (by unfold qa_bb_382 execStraight; rfl) (by simp [qa_bb_382]; omega)
                        obtain ⟨post, hEx, hax, haud, hRest⟩ := qa_err_from_389 c (retAddr := init.retAddr) (fuel := fuel - 104 - qa_bb_382.length)
                          (st := { s6 with r8 := 0xfffffffffffffff9#64, flags := X86_64MemSem.subFlags wSigC 4#64 })
                          (by simp [qa_bb_382]; omega)
                          (by dsimp only; decide) hReqNW hAudNW hReqRd h6di h614 h615 h612 h6bp h6sp h6sp0 h6al h6sk h6d h6f h6m h6rd h6wr
                          hRdDisj hWrDisj (by rw [h6sm]; exact h3Sav) (by rw [h6sm]; exact h3Resv)
                        exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

                    · rw [if_neg (fun h => hSigLo h.1),
                          execUnifiedLoop_jcc_true c.h374 (by simp [bv64_subFlags_eq_b, BitVec.ult]; omega)]
                      apply execUnifiedLoop_via_block c.h382
                        (st' := { s6 with r8 := 0xfffffffffffffff9#64, flags := X86_64MemSem.subFlags wSigC 1#64 })
                        (by unfold qa_bb_382 execStraight; rfl) (by simp [qa_bb_382]; omega)
                      obtain ⟨post, hEx, hax, haud, hRest⟩ := qa_err_from_389 c (retAddr := init.retAddr) (fuel := fuel - 102 - qa_bb_382.length)
                        (st := { s6 with r8 := 0xfffffffffffffff9#64, flags := X86_64MemSem.subFlags wSigC 1#64 })
                        (by simp [qa_bb_382]; omega)
                        (by dsimp only; decide) hReqNW hAudNW hReqRd h6di h614 h615 h612 h6bp h6sp h6sp0 h6al h6sk h6d h6f h6m h6rd h6wr
                        hRdDisj hWrDisj (by rw [h6sm]; exact h3Sav) (by rw [h6sm]; exact h3Resv)
                      exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

                  · rw [if_neg (fun h => hHostNz (hHostNeIff.mpr h.2)),
                        execUnifiedLoop_jcc_false c.h355 (by simp [bv64_subFlags_eq_ne, Classical.not_not.mp hHostNz])]
                    apply execUnifiedLoop_via_block c.h357
                      (st' := { s6 with r8 := 0xfffffffffffffffa#64, flags := X86_64MemSem.subFlags wExpH 0#64 })
                      (by unfold qa_bb_357 execStraight; rfl) (by simp [qa_bb_357]; omega)
                    obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr364 (fuel - 98 - qa_bb_357.length) { s6 with r8 := 0xfffffffffffffffa#64, flags := X86_64MemSem.subFlags wExpH 0#64 }
                      (by simp [qa_bb_357]; omega) (by dsimp only; decide)
                      h6di h614 h615 h612 h6bp h6sp h6sp0 h6al h6sk h6d h6f h6m h6rd h6wr
                      (by rw [h6sm]; exact h3Sav) (by rw [h6sm]; exact h3Resv)
                    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

                · rw [if_neg (fun h => hHostEq (hHostEqIff.mpr h.1)),
                      execUnifiedLoop_jcc_true c.h348 (by rw [h6fl, bv64_subFlags_eq_ne, beq_false_of_ne hHostEq]; rfl)]
                  apply execUnifiedLoop_via_block c.h357 (st' := { s6 with r8 := 0xfffffffffffffffa#64 })
                    (by unfold qa_bb_357 execStraight; rfl) (by simp [qa_bb_357]; omega)
                  obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr364 (fuel - 96 - qa_bb_357.length) { s6 with r8 := 0xfffffffffffffffa#64 }
                    (by simp [qa_bb_357]; omega) (by dsimp only; decide)
                    h6di h614 h615 h612 h6bp h6sp h6sp0 h6al h6sk h6d h6f h6m h6rd h6wr
                    (by rw [h6sm]; exact h3Sav) (by rw [h6sm]; exact h3Resv)
                  exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

              · rw [if_neg hNonc]
                have hNoncGe : ¬(wLast.toNat < wNonc.toNat) := hNonc
                rw [execUnifiedLoop_jcc_false c.h322 (by rw [h5fl, bv64_subFlags_eq_b]; simp [BitVec.ult, hNoncGe])]
                apply execUnifiedLoop_via_block c.h324 (st' := { s5 with r8 := 0xfffffffffffffffb#64 })
                  (by unfold qa_bb_324 execStraight; rfl) (by simp [qa_bb_324]; omega)
                obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr331 (fuel - 90 - qa_bb_324.length) { s5 with r8 := 0xfffffffffffffffb#64 }
                  (by simp [qa_bb_324]; omega) (by dsimp only; decide)
                  h5di h514 h515 h512 h5bp h5sp h5sp0 h5al h5sk h5d h5f h5m h5rd h5wr
                  (by rw [h5sm]; exact h3Sav) (by rw [h5sm]; exact h3Resv)
                exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

            · rw [if_neg hTtl]
              have hAllF : bAll = false := Bool.eq_false_iff.mpr (fun ht => hTtl (hTtlIff.mp ht))
              rw [execUnifiedLoop_jcc_false c.h296 (by rw [h4fl, hAllF])]
              apply execUnifiedLoop_via_block c.h298 (st' := { s4 with r8 := 0xfffffffffffffffc#64 })
                (by unfold qa_bb_298 execStraight; rfl) (by simp [qa_bb_298]; omega)
              obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr305 (fuel - 84 - qa_bb_298.length) { s4 with r8 := 0xfffffffffffffffc#64 }
                (by simp [qa_bb_298]; omega) (by dsimp only; decide)
                h4di h414 h415 h412 h4bp h4sp h4sp0 h4al h4sk h4d h4f h4m h4rd h4wr
                (by rw [h4sm]; exact h3Sav) (by rw [h4sm]; exact h3Resv)
              exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

          · rw [if_neg (fun h => hRemLe h.2)]
            have hRemGt : ¬(remTtl.toNat ≤ wMaxT.toNat) := hRemLe
            rw [execUnifiedLoop_jcc_false c.h166 (by rw [h2fl, bv64_subFlags_eq_be]; simp [BitVec.ule, hRemGt])]
            apply execUnifiedLoop_via_block c.h168 (st' := { s2 with r8 := 0xfffffffffffffffd#64 })
              (by unfold qa_bb_168 execStraight; rfl) (by simp [qa_bb_168]; omega)
            rw [show fuel - 48 - qa_bb_168.length = (fuel - 50) + 1 by simp [qa_bb_168]; omega,
                execUnifiedLoop_jmp c.h175]
            obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr184 (fuel - 50) { s2 with r8 := 0xfffffffffffffffd#64 } (by omega) (by dsimp only; decide) h2di h214 h215 h212 h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2Sav h2Resv
            exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

        · rw [if_neg (fun h => hNowLt h.1)]
          have hNowGe : ¬(wNow.toNat < wExp.toNat) := hNowLt
          rw [execUnifiedLoop_jcc_true c.h148 (by simp [bv64_subFlags_eq_ae, BitVec.ult, hNowGe])]
          apply execUnifiedLoop_via_block c.h177 (st' := { s1 with r8 := 0xfffffffffffffffd#64, flags := X86_64MemSem.subFlags wNow wExp })
            (by unfold qa_bb_177 execStraight; rfl) (by simp [qa_bb_177]; omega)
          obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr184 (fuel - 42 - qa_bb_177.length) { s1 with r8 := 0xfffffffffffffffd#64, flags := X86_64MemSem.subFlags wNow wExp }
            (by simp [qa_bb_177]; omega) (by dsimp only; decide)
            h1di h114 h115 h112 h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1Sav h1Resv
          exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

      · rw [if_neg hTier]
        have hTierGt : ¬(wTier.toNat ≤ 2) := hTier
        rw [execUnifiedLoop_jcc_false c.h130 (by rw [h1fl, bv64_subFlags_eq_be]; simp [BitVec.ule, hTierGt])]
        apply execUnifiedLoop_via_block c.h132 (st' := { s1 with r8 := 0xfffffffffffffffe#64 })
          (by unfold qa_bb_132 execStraight; rfl) (by simp [qa_bb_132]; omega)
        apply execUnifiedLoop_via_block c.h139 (st' := { s1 with r8 := 0xfffffffffffffffe#64, flags := X86_64MemSem.subFlags 0xfffffffffffffffe#64 0#64 })
          (by unfold qa_bb_139 execStraight; rfl) (by simp [qa_bb_132, qa_bb_139]; omega)
        rw [show fuel - 38 - qa_bb_132.length - qa_bb_139.length = (fuel - 41) + 1 by simp [qa_bb_132, qa_bb_139]; omega,
            execUnifiedLoop_jcc_true c.h143 rfl]
        obtain ⟨post, hEx, hax, haud, hRest⟩ := hErr184 (fuel - 41) { s1 with r8 := 0xfffffffffffffffe#64, flags := X86_64MemSem.subFlags 0xfffffffffffffffe#64 0#64 }
          (by omega) (by dsimp only; decide) h1di h114 h115 h112 h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1Sav h1Resv
        exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

    obtain ⟨post, hM, hax, haud, hbx, hbp, h12, h13, h14, h15, hsp, hpc⟩ := hMain
    apply hWrapPost _ hax haud hbx hbp h12 h13 h14 h15 hsp hpc
    have hRun : execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some post := by
      rw [show fuel = qa_bb_0.length + (fuel - qa_bb_0.length) by simp [qa_bb_0]; omega,
          execUnifiedLoop_of_straight_block prog init.retAddr qa_bb_0 0 49 (fuel - qa_bb_0.length) _ _ c.h0 hE0,
          show fuel - qa_bb_0.length = (fuel - qa_bb_0.length - 1) + 1 by simp [qa_bb_0]; omega,
          execUnifiedLoop_jcc_false c.h49 (by rw [h0fl, hLen]; rfl)]
      exact hM
    exact hRun
  · -- Check 1 failed (`req_len ≠ 128`): jumps `49 -> 759 -> 766 -> ret` returning `-1`
    have hFail : ∃ post : MemAbiPostState,
        execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some post ∧
        post.rax = BitVec.ofInt 64 (evalQuorumAuth inp) ∧ readU64 post.mem init.rsi = post.rax ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧ post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧ post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
      apply execUnifiedLoop_via_block c.h0 hE0 (by simp [qa_bb_0]; omega)
      rw [show fuel - qa_bb_0.length = (fuel - 18) + 1 by simp [qa_bb_0]; omega,
          execUnifiedLoop_jcc_true c.h49 (by rw [h0fl, bv64_subFlags_eq_ne, beq_false_of_ne hLen]; rfl)]
      apply execUnifiedLoop_via_block c.h759 (st' := { s0 with r8 := 0xffffffffffffffff#64 })
        (by unfold qa_bb_759 execStraight; rfl) (by simp [qa_bb_759]; omega)
      have hEp := qa_epilogue_ok c (retAddr := init.retAddr) (fuel := fuel - 18 - qa_bb_759.length)
        (st := { s0 with r8 := 0xffffffffffffffff#64 }) (by simp [qa_bb_759]; omega)
        hAudNW h014 h0bp h0sp h0sp0 h0al h0sk h0d h0f h0rd h0wr hRdDisj hWrDisj h0Sav
      have hEv : evalQuorumAuth inp = -1 := by unfold evalQuorumAuth; rw [if_neg (fun h => hLen (hLenIff.mpr h))]
      rw [hEv]
      obtain ⟨post, hEx, hax, haud, hRest⟩ := hEp
      exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

    obtain ⟨post, hEx, hax, haud, hbx, hbp, h12, h13, h14, h15, hsp, hpc⟩ := hFail
    exact hWrapPost hEx hax haud hbx hbp h12 h13 h14 h15 hsp hpc

/-- **End-to-End x86-64 Machine-Byte Cryptographic Producer Composition (`aspen_quorum_auth_x86_composed_with_verified_sig_producer`)**:
    Executing the verbatim `807 B` `quorumAuthX86Bytes` and receiving `post.rax = 0#64`
    guarantees cryptographic shard verification for BOTH Tier 0 (`VerifyShardSig 0`) and
    Tier 2 (`∃ s1 ≠ s2, VerifyShardSig s1 ∧ VerifyShardSig s2`)! -/
theorem aspen_quorum_auth_x86_composed_with_verified_sig_producer
    (VerifyShardSig : UInt32 → Prop)
    (init : MemAbiInitState) (stackMem0 : Mem)
    (fuel : Nat) (hFuel : 420 ≤ fuel)
    (hReqNW : init.rdi.toNat + 128 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 128#64) ∈ init.readable)
    (hRdDisj : StackDisjointFromRanges init.rsp0 128 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 128 [(init.rsi, 32#64)])
    (hBound : FleetStoreWorldRefineProof.QuorumSlotsBound VerifyShardSig (quorumInputOfMem init.mem0 init.rdi init.rdx))
    {post : MemAbiPostState}
    (hExec : execUnifiedMemAbi quorumAuthX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post)
    (hAdmit : post.rax = 0#64) :
    let inp := quorumInputOfMem init.mem0 init.rdi init.rdx
    (inp.action_tier = 0 → VerifyShardSig 0) ∧
    (inp.action_tier = 2 →
      ∃ s1 s2 : UInt32, s1 ≠ s2 ∧ s1 ≤ 3 ∧ s2 ≤ 3 ∧
        VerifyShardSig s1 ∧ VerifyShardSig s2) := by
  intro inp
  obtain ⟨post', hEx', hEq, _⟩ :=
    aspen_quorum_auth_x86_refines_model init stackMem0 fuel hFuel hReqNW hAudNW hReqRd hRdDisj hWrDisj
  rw [hEx'] at hExec; cases hExec
  rw [hAdmit] at hEq
  have hZero : evalQuorumAuth inp = 0 := by
    have hRng : evalQuorumAuth inp = 0 ∨ evalQuorumAuth inp = -1 ∨ evalQuorumAuth inp = -2 ∨
        evalQuorumAuth inp = -3 ∨ evalQuorumAuth inp = -4 ∨ evalQuorumAuth inp = -5 ∨
        evalQuorumAuth inp = -6 ∨ evalQuorumAuth inp = -7 ∨ evalQuorumAuth inp = -8 ∨
        evalQuorumAuth inp = -9 ∨ evalQuorumAuth inp = -10 ∨ evalQuorumAuth inp = -11 ∨
        evalQuorumAuth inp = -12 ∨ evalQuorumAuth inp = -13 ∨ evalQuorumAuth inp = -14 := by
      have hSlotRng : (evalSigSlots inp).1 = 0 ∨ (evalSigSlots inp).1 = -8 ∨
          (evalSigSlots inp).1 = -9 ∨ (evalSigSlots inp).1 = -10 := by
        have hStep : ∀ (st : Int × UInt64) (sl : SigSlot),
            (st.1 = 0 ∨ st.1 = -8 ∨ st.1 = -9 ∨ st.1 = -10) →
            ((evalSlotStep st sl).1 = 0 ∨ (evalSlotStep st sl).1 = -8 ∨
             (evalSlotStep st sl).1 = -9 ∨ (evalSlotStep st sl).1 = -10) := by
          intro st sl h; unfold evalSlotStep; repeat (first | split | simp [h])
        let p0 := if 0 < inp.sig_count.toNat then evalSlotStep (0, 0) inp.slot0 else (0, 0)
        let p1 := if 1 < inp.sig_count.toNat then evalSlotStep p0 inp.slot1 else p0
        let p2 := if 2 < inp.sig_count.toNat then evalSlotStep p1 inp.slot2 else p1
        let p3 := if 3 < inp.sig_count.toNat then evalSlotStep p2 inp.slot3 else p2
        have hp0 : p0.1 = 0 ∨ p0.1 = -8 ∨ p0.1 = -9 ∨ p0.1 = -10 := by
          dsimp only [p0]; split <;> first | exact hStep _ _ (Or.inl rfl) | exact Or.inl rfl
        have hp1 : p1.1 = 0 ∨ p1.1 = -8 ∨ p1.1 = -9 ∨ p1.1 = -10 := by
          dsimp only [p1]; split <;> first | exact hStep _ _ hp0 | exact hp0
        have hp2 : p2.1 = 0 ∨ p2.1 = -8 ∨ p2.1 = -9 ∨ p2.1 = -10 := by
          dsimp only [p2]; split <;> first | exact hStep _ _ hp1 | exact hp1
        dsimp only [evalSigSlots]
        change p3.1 = 0 ∨ p3.1 = -8 ∨ p3.1 = -9 ∨ p3.1 = -10
        dsimp only [p3]; split <;> first | exact hStep _ _ hp2 | exact hp2
      unfold evalQuorumAuth
      split <;> (try decide)
      split <;> (try decide)
      split <;> (try decide)
      split <;> (try decide)
      split <;> (try decide)
      split <;> (try decide)
      split <;> (try decide)
      dsimp only
      rcases hSlotRng with h | h | h | h <;> rw [h]
      · simp only [↓reduceIte]
        have hResvRng : ∀ (c : Prop) [Decidable c],
            (if c then (0 : Int) else -14) = 0 ∨ (if c then (0 : Int) else -14) = -1 ∨
            (if c then (0 : Int) else -14) = -2 ∨ (if c then (0 : Int) else -14) = -3 ∨
            (if c then (0 : Int) else -14) = -4 ∨ (if c then (0 : Int) else -14) = -5 ∨
            (if c then (0 : Int) else -14) = -6 ∨ (if c then (0 : Int) else -14) = -7 ∨
            (if c then (0 : Int) else -14) = -8 ∨ (if c then (0 : Int) else -14) = -9 ∨
            (if c then (0 : Int) else -14) = -10 ∨ (if c then (0 : Int) else -14) = -11 ∨
            (if c then (0 : Int) else -14) = -12 ∨ (if c then (0 : Int) else -14) = -13 ∨
            (if c then (0 : Int) else -14) = -14 := fun c _ => by by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> decide
        by_cases ht0 : inp.action_tier = 0
        · simp only [ht0, ↓reduceIte]
          split
          · simp only [↓reduceIte]; exact hResvRng _
          · simp only [show (-11 : Int) ≠ 0 by decide, ↓reduceIte]; decide
        · simp only [ht0, ↓reduceIte]
          by_cases ht1 : inp.action_tier = 1
          · simp only [ht1, ↓reduceIte]
            split
            · simp only [↓reduceIte]; exact hResvRng _
            · simp only [show (-12 : Int) ≠ 0 by decide, ↓reduceIte]; decide
          · simp only [ht1, ↓reduceIte]
            split
            · simp only [↓reduceIte]; exact hResvRng _
            · simp only [show (-13 : Int) ≠ 0 by decide, ↓reduceIte]; decide
      · simp only [show (-8 : Int) ≠ 0 by decide, ↓reduceIte]; decide
      · simp only [show (-9 : Int) ≠ 0 by decide, ↓reduceIte]; decide
      · simp only [show (-10 : Int) ≠ 0 by decide, ↓reduceIte]; decide
    rcases hRng with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact h
    all_goals (rw [h] at hEq; exact absurd hEq (by decide))
  exact quorum_auth_composed_with_verified_sig_producer VerifyShardSig inp hBound hZero

/-! ============================================================================
    SECTION 8: Kernel 5 — `mantle_seal_verify` (`mantleSealX86Bytes`, 1,523 B, 383 insns)
    Zero-Nix & Double-Build Enforcement, Constant-Time 256-bit NAR Digest Diff,
    Bounded Symlink Byte Scanner (`scanSymlink`), Exact `/dev/null` & `/nix/store/`
    Allowlist Policy, and End-to-End Cryptographic Producer Composition!
    ============================================================================ -/

private theorem bv64_zext8_toNat (a : UInt8) :
    (BitVec.zeroExtend 64 a.toBitVec).toNat = a.toNat := by
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.toBitVec.isLt (by decide))]
  rfl

private theorem bv64_zext8_xor (a : UInt8) (n : Nat) (hn : n < 256) :
    BitVec.zeroExtend 64 a.toBitVec ^^^ BitVec.ofNat 64 n =
      BitVec.zeroExtend 64 (a ^^^ UInt8.ofNat n).toBitVec := by
  have hb : BitVec.ofNat 64 n = BitVec.zeroExtend 64 (UInt8.ofNat n).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_zext8_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change n = (BitVec.ofNat 8 n).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [hb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold BitVec.zeroExtend
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, UInt8.toBitVec_xor]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · have hge : ∀ (x : BitVec 8), x.getLsbD i = false := fun x => by
      unfold BitVec.getLsbD Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))]
      rfl
    simp [h8, hi, hge]

private theorem bv64_zext8_or32 (a b : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 a.toBitVec) |||
       BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 b.toBitVec)) =
      BitVec.zeroExtend 64 (a ||| b).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold BitVec.zeroExtend
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb',
    Nat.zero_add, UInt8.toBitVec_or]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    simp [h8, h32, hi]
  · by_cases h32 : i < 32
    · simp only [h8, h32, hi, decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_or]
    · simp only [h8, h32, hi, decide_false, decide_true, Bool.false_and, Bool.true_and]
      have hge : ∀ (x : BitVec 8), x.getLsbD i = false := fun x => by
        unfold BitVec.getLsbD Nat.testBit
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))]
        rfl
      rw [hge a.toBitVec, hge b.toBitVec]

private theorem bv64_zext8_eq_iff (a b : UInt8) :
    BitVec.zeroExtend 64 a.toBitVec = BitVec.zeroExtend 64 b.toBitVec ↔ a = b := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    rw [bv64_zext8_toNat, bv64_zext8_toNat] at ht; exact ht
  · intro h; rw [h]

private theorem bv64_zext8_ult_nat (a : UInt8) (n : Nat) (hn : n < 256) :
    BitVec.ult (BitVec.zeroExtend 64 a.toBitVec) (BitVec.ofNat 64 n) = decide (a < UInt8.ofNat n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, decide_eq_true_eq, bv64_zext8_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), UInt8.lt_iff_toBitVec_lt, BitVec.lt_def]
  change a.toNat < n ↔ a.toNat < (BitVec.ofNat 8 n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem uint8_or_assoc (a b c : UInt8) : (a ||| b) ||| c = a ||| (b ||| c) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_or, BitVec.getLsbD_or, Bool.or_assoc]

private theorem uint8_or_zero (a : UInt8) : a ||| 0 = a := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp

private structure MsCfg (prog : List DecodedMemInstr) : Prop where
  h0     : checkStraightBlock prog 0 79 ms_bb_0 = true
  h79    : checkStraightBlock prog 79 124 ms_bb_79 = true
  h124   : checkCtrlAt prog 124 130 (.jcc .ne 1468) = true
  h130   : checkStraightBlock prog 130 133 ms_bb_130 = true
  h133   : checkCtrlAt prog 133 139 (.jcc .e 1449) = true
  h139   : checkStraightBlock prog 139 234 ms_bb_139 = true
  h234   : checkStraightBlock prog 234 317 ms_bb_234 = true
  h317   : checkStraightBlock prog 317 360 ms_bb_317 = true
  h360   : checkCtrlAt prog 360 366 (.jcc .e 1438) = true
  h366   : checkStraightBlock prog 366 387 ms_bb_366 = true
  h387   : checkCtrlAt prog 387 393 (.jcc .e 1425) = true
  h393   : checkStraightBlock prog 393 398 ms_bb_393 = true
  h398   : checkCtrlAt prog 398 404 (.jcc .ne 1412) = true
  h404   : checkStraightBlock prog 404 409 ms_bb_404 = true
  h409   : checkCtrlAt prog 409 411 (.jcc .e 422) = true
  h411   : checkStraightBlock prog 411 416 ms_bb_411 = true
  h416   : checkCtrlAt prog 416 422 (.jcc .ne 1399) = true
  h422   : checkStraightBlock prog 422 429 ms_bb_422 = true
  h429   : checkCtrlAt prog 429 435 (.jcc .a 1387) = true
  h435   : checkStraightBlock prog 435 440 ms_bb_435 = true
  h440   : checkCtrlAt prog 440 446 (.jcc .ne 1376) = true
  h446   : checkStraightBlock prog 446 466 ms_bb_446 = true
  h466   : checkCtrlAt prog 466 472 (.jcc .ne 1363) = true
  h472   : checkStraightBlock prog 472 476 ms_bb_472 = true
  h476   : checkCtrlAt prog 476 482 (.jcc .e 1353) = true
  h482   : checkStraightBlock prog 482 493 ms_bb_482 = true
  h493   : checkStraightBlock prog 493 496 ms_bb_493 = true
  h496   : checkCtrlAt prog 496 498 (.jcc .ae 587) = true
  h498   : checkStraightBlock prog 498 502 ms_bb_498 = true
  h502   : checkCtrlAt prog 502 504 (.jcc .ne 582) = true
  h504   : checkStraightBlock prog 504 530 ms_bb_504 = true
  h530   : checkCtrlAt prog 530 532 (.jcc .b 538) = true
  h532   : checkStraightBlock prog 532 536 ms_bb_532 = true
  h536   : checkCtrlAt prog 536 538 (.jcc .ne 550) = true
  h538   : checkStraightBlock prog 538 548 ms_bb_538 = true
  h548   : checkCtrlAt prog 548 550 (.jmp 579) = true
  h550   : checkStraightBlock prog 550 554 ms_bb_550 = true
  h554   : checkCtrlAt prog 554 556 (.jcc .ne 579) = true
  h556   : checkStraightBlock prog 556 560 ms_bb_556 = true
  h560   : checkCtrlAt prog 560 562 (.jcc .ne 579) = true
  h562   : checkStraightBlock prog 562 579 ms_bb_562 = true
  h579   : checkStraightBlock prog 579 582 ms_bb_579 = true
  h582   : checkStraightBlock prog 582 585 ms_bb_582 = true
  h585   : checkCtrlAt prog 585 587 (.jmp 493) = true
  h587   : checkStraightBlock prog 587 591 ms_bb_587 = true
  h591   : checkCtrlAt prog 591 597 (.jcc .ne 1342) = true
  h597   : checkStraightBlock prog 597 601 ms_bb_597 = true
  h601   : checkCtrlAt prog 601 607 (.jcc .ne 890) = true
  h607   : checkStraightBlock prog 607 733 ms_bb_607 = true
  h733   : checkStraightBlock prog 733 827 ms_bb_733 = true
  h827   : checkStraightBlock prog 827 858 ms_bb_827 = true
  h858   : checkCtrlAt prog 858 860 (.jcc .ne 873) = true
  h860   : checkStraightBlock prog 860 871 ms_bb_860 = true
  h871   : checkCtrlAt prog 871 873 (.jmp 885) = true
  h873   : checkStraightBlock prog 873 885 ms_bb_873 = true
  h885   : checkCtrlAt prog 885 890 (.jmp 1340) = true
  h890   : checkStraightBlock prog 890 894 ms_bb_890 = true
  h894   : checkCtrlAt prog 894 900 (.jcc .b 1328) = true
  h900   : checkStraightBlock prog 900 1042 ms_bb_900 = true
  h1042  : checkStraightBlock prog 1042 1146 ms_bb_1042 = true
  h1146  : checkStraightBlock prog 1146 1230 ms_bb_1146 = true
  h1230  : checkStraightBlock prog 1230 1299 ms_bb_1230 = true
  h1299  : checkCtrlAt prog 1299 1301 (.jcc .e 1314) = true
  h1301  : checkStraightBlock prog 1301 1312 ms_bb_1301 = true
  h1312  : checkCtrlAt prog 1312 1314 (.jmp 1326) = true
  h1314  : checkStraightBlock prog 1314 1326 ms_bb_1314 = true
  h1326  : checkCtrlAt prog 1326 1328 (.jmp 1340) = true
  h1328  : checkStraightBlock prog 1328 1340 ms_bb_1328 = true
  h1340  : checkCtrlAt prog 1340 1342 (.jmp 1351) = true
  h1342  : checkStraightBlock prog 1342 1351 ms_bb_1342 = true
  h1351  : checkCtrlAt prog 1351 1353 (.jmp 1361) = true
  h1353  : checkStraightBlock prog 1353 1361 ms_bb_1353 = true
  h1361  : checkCtrlAt prog 1361 1363 (.jmp 1374) = true
  h1363  : checkStraightBlock prog 1363 1374 ms_bb_1363 = true
  h1374  : checkCtrlAt prog 1374 1376 (.jmp 1385) = true
  h1376  : checkStraightBlock prog 1376 1385 ms_bb_1376 = true
  h1385  : checkCtrlAt prog 1385 1387 (.jmp 1397) = true
  h1387  : checkStraightBlock prog 1387 1397 ms_bb_1387 = true
  h1397  : checkCtrlAt prog 1397 1399 (.jmp 1410) = true
  h1399  : checkStraightBlock prog 1399 1410 ms_bb_1399 = true
  h1410  : checkCtrlAt prog 1410 1412 (.jmp 1423) = true
  h1412  : checkStraightBlock prog 1412 1423 ms_bb_1412 = true
  h1423  : checkCtrlAt prog 1423 1425 (.jmp 1436) = true
  h1425  : checkStraightBlock prog 1425 1436 ms_bb_1425 = true
  h1436  : checkCtrlAt prog 1436 1438 (.jmp 1447) = true
  h1438  : checkStraightBlock prog 1438 1447 ms_bb_1438 = true
  h1447  : checkCtrlAt prog 1447 1449 (.jmp 1466) = true
  h1449  : checkStraightBlock prog 1449 1466 ms_bb_1449 = true
  h1466  : checkCtrlAt prog 1466 1468 (.jmp 1479) = true
  h1468  : checkStraightBlock prog 1468 1479 ms_bb_1468 = true
  h1479  : checkStraightBlock prog 1479 1522 ms_bb_1479 = true
  h1522  : checkCtrlAt prog 1522 1523 .ret = true

private theorem msCfg_of_check {prog} (h : msCfgCheck prog = true) : MsCfg prog := by
  unfold msCfgCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h0, h79, h124, h130, h133, h139, h234, h317, h360, h366, h387, h393, h398,
    h404, h409, h411, h416, h422, h429, h435, h440, h446, h466, h472, h476, h482, h493, h496,
    h498, h502, h504, h530, h532, h536, h538, h548, h550, h554, h556, h560, h562, h579, h582,
    h585, h587, h591, h597, h601, h607, h733, h827, h858, h860, h871, h873, h885, h890, h894,
    h900, h1042, h1146, h1230, h1299, h1301, h1312, h1314, h1326, h1328, h1340, h1342, h1351,
    h1353, h1361, h1363, h1374, h1376, h1385, h1387, h1397, h1399, h1410, h1412, h1423, h1425,
    h1436, h1438, h1447, h1449, h1466, h1468, h1479, h1522⟩
  exact ⟨h0, h79, h124, h130, h133, h139, h234, h317, h360, h366, h387, h393, h398,
    h404, h409, h411, h416, h422, h429, h435, h440, h446, h466, h472, h476, h482, h493, h496,
    h498, h502, h504, h530, h532, h536, h538, h548, h550, h554, h556, h560, h562, h579, h582,
    h585, h587, h591, h597, h601, h607, h733, h827, h858, h860, h871, h873, h885, h890, h894,
    h900, h1042, h1146, h1230, h1299, h1301, h1312, h1314, h1326, h1328, h1340, h1342, h1351,
    h1353, h1361, h1363, h1374, h1376, h1385, h1387, h1397, h1399, h1410, h1412, h1423, h1425,
    h1436, h1438, h1447, h1449, h1466, h1468, h1479, h1522⟩

/-- Shared epilogue helper for `mantle_seal_verify` (`PC 1479 -> 1522 -> ret`):
    writes `audit[0..32)` from `(r11, rbx, r14, [rbp-56])`, sets `rax = r11`, and restores all 6 callee-saved GPRs! -/
private theorem ms_epilogue_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : MsCfg prog) (hf : 16 ≤ fuel)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hAudSlot : readU64 st.stackMem (init.rsp0 - 64#64) = init.rsi)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 208#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 208)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 1479 retAddr st = some post ∧
      post.rax = st.r11 ∧ readU64 post.mem init.rsi = st.r11 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  have hSplit : ms_bb_1479 = [
      .load .w64 .rdx { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 },
      .store .w64 { base := some .rdx, index := none, disp := none } .r11,
      .store .w64 { base := some .rdx, index := none, disp := some 8#64 } .rbx,
      .store .w64 { base := some .rdx, index := none, disp := some 16#64 } .r14,
      .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffc8#64 },
      .store .w64 { base := some .rdx, index := none, disp := some 24#64 } .rax,
      .movRR .w64 .rax .r11
    ] ++ epilogue6 (BitVec.ofNat 64 160) := rfl
  have hW0 : inAnyRangeSpanB init.rsi 8 [(init.rsi, 32#64)] = true := by
    have h : inRangeSpanB init.rsi 8 (init.rsi, 32#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide) (Nat.le_refl _) (by omega)
    dsimp only [inAnyRangeSpanB]; rw [h]; rfl
  have hW1 : inAnyRangeSpanB (init.rsi + 8#64) 8 [(init.rsi, 32#64)] = true := by
    have h : inRangeSpanB (init.rsi + 8#64) 8 (init.rsi, 32#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    dsimp only [inAnyRangeSpanB]; rw [h]; rfl
  have hW2 : inAnyRangeSpanB (init.rsi + 16#64) 8 [(init.rsi, 32#64)] = true := by
    have h : inRangeSpanB (init.rsi + 16#64) 8 (init.rsi, 32#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    dsimp only [inAnyRangeSpanB]; rw [h]; rfl
  have hW3 : inAnyRangeSpanB (init.rsi + 24#64) 8 [(init.rsi, 32#64)] = true := by
    have h : inRangeSpanB (init.rsi + 24#64) 8 (init.rsi, 32#64) = true :=
      inRangeSpanB_of_nat (by decide) (by decide) (by decide) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
    dsimp only [inAnyRangeSpanB]; rw [h]; rfl
  have hD16 : (init.rsp0 - 48#64) + 0xfffffffffffffff0#64 = init.rsp0 - 64#64 := by
    rw [show (0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        bv64_add_neg_disp _ 16 (by decide), bv64_sub_sub_nat init.rsp0 48 16 (by decide)]
  have hD56 : (init.rsp0 - 48#64) + 0xffffffffffffffc8#64 = init.rsp0 - 104#64 := by
    rw [show (0xffffffffffffffc8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 56) from rfl,
        bv64_add_neg_disp _ 56 (by decide), bv64_sub_sub_nat init.rsp0 48 56 (by decide)]
  let v3 := readU64 st.stackMem (init.rsp0 - 104#64)
  let m1 := writeU64 st.mem init.rsi st.r11
  let m2 := writeU64 m1 (init.rsi + 8#64) st.rbx
  let m3 := writeU64 m2 (init.rsi + 16#64) st.r14
  let m4 := writeU64 m3 (init.rsi + 24#64) v3
  have hPre : execStraight [
      .load .w64 .rdx { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 },
      .store .w64 { base := some .rdx, index := none, disp := none } .r11,
      .store .w64 { base := some .rdx, index := none, disp := some 8#64 } .rbx,
      .store .w64 { base := some .rdx, index := none, disp := some 16#64 } .r14,
      .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffc8#64 },
      .store .w64 { base := some .rdx, index := none, disp := some 24#64 } .rax,
      .movRR .w64 .rax .r11 ] st = some { st with rdx := init.rsi, mem := m4, rax := st.r11 } := by
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 64)
      (by simp [evalMemAddr, getReg64, hRbp, hD16]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
      (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hRd) (by exact hWr)]; dsimp only [setReg64]; rw [hAudSlot]
    rw [execStraight_store64_caller (a := init.rsi) (by simp [evalMemAddr, getReg64]) (by exact hWr) hW0]; dsimp only [getReg64]
    rw [execStraight_store64_caller (a := init.rsi + 8#64) (by simp [evalMemAddr, getReg64]) (by exact hWr) hW1]; dsimp only [getReg64]
    rw [execStraight_store64_caller (a := init.rsi + 16#64) (by simp [evalMemAddr, getReg64]) (by exact hWr) hW2]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 104)
      (by simp [evalMemAddr, getReg64, hRbp, hD56]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
      (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hRd) (by exact hWr)]; dsimp only [setReg64]
    rw [execStraight_store64_caller (a := init.rsi + 24#64) (by simp [evalMemAddr, getReg64]) (by exact hWr) hW3]; dsimp only [getReg64]
    rfl
  obtain ⟨st', hEp, hax, hbx, hbp, h12, h13, h14, h15, hsp, hal, hsk, hdi, hfl, hm⟩ :=
    execEpilogue6_ok (st := { st with rdx := init.rsi, mem := m4, rax := st.r11 }) (init := init) (frame := 160)
      (by decide) hRsp hAlloc hStk hDirty hFault hSaved
  have hS : execStraight ms_bb_1479 st = some st' := by
    rw [hSplit, execStraight_append, hPre]; exact hEp
  apply execUnifiedLoop_via_block c.h1479 hS (by simp [ms_bb_1479]; omega)
  have hf1 : fuel - ms_bb_1479.length = (fuel - 15) + 1 := by simp [ms_bb_1479]; omega
  rw [hf1, execUnifiedLoop_ret c.h1522 hdi hsk hal hfl]
  have hAud0 : readU64 m4 init.rsi = st.r11 := by
    dsimp only [m4, m3, m2, m1]
    rw [readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_disj_nat _ _ _ _ (by omega) (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega),
        readU64_writeU64_same _ _ _ (by omega)]
  exact ⟨_, rfl, hax, by rw [hm, hAud0], hbx, hbp, h12, h13, h14, h15, by rw [hsp], rfl⟩

/-- Unified exit-ladder helper for `mantle_seal_verify`: any jump landing on
    `pc ∈ {1340, 1351, 1361, 1374, 1385, 1397, 1410, 1423, 1436, 1447, 1466, 1479}`
    follows the unconditional jump chain directly to `ms_epilogue_ok` returning `st.r11`! -/
private theorem ms_jmp_ladder_ok {prog retAddr} {init : MemAbiInitState}
    (c : MsCfg prog) (pc : Nat)
    (hpc : pc = 1340 ∨ pc = 1351 ∨ pc = 1361 ∨ pc = 1374 ∨ pc = 1385 ∨ pc = 1397 ∨
           pc = 1410 ∨ pc = 1423 ∨ pc = 1436 ∨ pc = 1447 ∨ pc = 1466 ∨ pc = 1479)
    (fuel : Nat) (st : MemState) (hf : 30 ≤ fuel)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hAudSlot : readU64 st.stackMem (init.rsp0 - 64#64) = init.rsi)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 208#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 208)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog pc retAddr st = some post ∧
      post.rax = st.r11 ∧ readU64 post.mem init.rsi = st.r11 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1340,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1351,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1361,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1374,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1385,
        show fuel - 5 = (fuel - 6) + 1 by omega, execUnifiedLoop_jmp c.h1397,
        show fuel - 6 = (fuel - 7) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 7 = (fuel - 8) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 8 = (fuel - 9) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 9 = (fuel - 10) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 10 = (fuel - 11) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1351,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1361,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1374,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1385,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1397,
        show fuel - 5 = (fuel - 6) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 6 = (fuel - 7) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 7 = (fuel - 8) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 8 = (fuel - 9) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 9 = (fuel - 10) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1361,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1374,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1385,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1397,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 5 = (fuel - 6) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 6 = (fuel - 7) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 7 = (fuel - 8) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 8 = (fuel - 9) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1374,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1385,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1397,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 5 = (fuel - 6) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 6 = (fuel - 7) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 7 = (fuel - 8) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1385,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1397,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 5 = (fuel - 6) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 6 = (fuel - 7) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1397,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 5 = (fuel - 6) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1410,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 4 = (fuel - 5) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1423,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 3 = (fuel - 4) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1436,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 2 = (fuel - 3) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1447,
        show fuel - 1 = (fuel - 2) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · rw [show fuel = (fuel - 1) + 1 by omega, execUnifiedLoop_jmp c.h1466]
    exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
  · exact ms_epilogue_ok c (by omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved

private theorem execStraight_mov64_rr {dst src : Reg} {rest : List X86MemInstr} {st : MemState} :
    execStraight (.movRR .w64 dst src :: rest) st =
      execStraight rest (setReg64 st dst (getReg64 st src)) := rfl

private theorem execStraight_mov64_imm {dst : Reg} {imm : BitVec 64} {rest : List X86MemInstr} {st : MemState} :
    execStraight (.movImm .w64 dst imm :: rest) st =
      execStraight rest (setReg64 st dst imm) := rfl

private theorem execStraight_xor64_imm {dst : Reg} {imm : BitVec 64} {rest : List X86MemInstr} {st : MemState} :
    execStraight (.aluRI .w64 .xor dst imm :: rest) st =
      execStraight rest { setReg64 st dst (getReg64 st dst ^^^ imm) with flags := X86_64MemSem.logicFlags (getReg64 st dst ^^^ imm) } := by
  change (match execUnifiedInstr st (.aluRI .w64 .xor dst imm) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr aluEval; rfl

private theorem execStraight_or32_rr {dst src : Reg} {rest : List X86MemInstr} {st : MemState} :
    execStraight (.aluRR .w32 .or dst src :: rest) st =
      execStraight rest { setReg32 st dst (getReg32 st dst ||| getReg32 st src) with flags := X86_64MemSem.logicFlags (getReg32 st dst ||| getReg32 st src) } := by
  change (match execUnifiedInstr st (.aluRR .w32 .or dst src) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr aluEval; rfl

private theorem readU64_writeU64_ms_ne {mem : Mem} {rsp0 v : BitVec 64} {k1 k2 : Nat}
    (hRspGe : 208 ≤ rsp0.toNat) (h1 : 8 ≤ k1 ∧ k1 ≤ 208) (h2 : 8 ≤ k2 ∧ k2 ≤ 208)
    (hm1 : k1 % 8 = 0) (hm2 : k2 % 8 = 0) (hne : k2 ≠ k1) :
    readU64 (writeU64 mem (rsp0 - BitVec.ofNat 64 k1) v) (rsp0 - BitVec.ofNat 64 k2) =
      readU64 mem (rsp0 - BitVec.ofNat 64 k2) :=
  readU64_writeU64_stack_ne mem rsp0 v (by omega) (by omega) (by omega) (by omega) hm2 hm1 hne

private theorem ms_neg_disp (rsp0 : BitVec 64) (d : Nat) (hd : 48 + d < 2 ^ 64) :
    (rsp0 - 48#64) + BitVec.ofNat 64 (2 ^ 64 - d) = rsp0 - BitVec.ofNat 64 (48 + d) := by
  rw [bv64_add_neg_disp _ d (by omega), bv64_sub_sub_nat rsp0 48 d hd]

private theorem ms_in_req1 {rdi : BitVec 64} {readable : List MemRange}
    (hReqNW : rdi.toNat + 512 ≤ 2 ^ 64) (hReqRd : (rdi, 512#64) ∈ readable)
    (d : Nat) (hd : d < 512) :
    inAnyRangeSpanB (rdi + BitVec.ofNat 64 d) 1 readable = true := by
  have h1 : inRangeSpanB (rdi + BitVec.ofNat 64 d) 1 (rdi, 512#64) = true :=
    inRangeSpanB_of_nat (by decide) (by decide) (by decide)
      (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
  exact inAnyRangeSpanB_of_mem hReqRd h1

/-- Exact `/dev/null` 9-byte CT XOR/OR verifier (`PC 607..885 -> 1340 -> epilogue`). -/
private theorem ms_check_devnull_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : MsCfg prog) (hf : 100 ≤ fuel)
    (hReqNW : init.rdi.toNat + 512 ≤ 2 ^ 64) (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 512#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi)
    (hAudSlot : readU64 st.stackMem (init.rsp0 - 64#64) = init.rsi)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 208#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 208)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    let bs9 := FleetStoreWorldRefineProof.readMemBytes init.mem0 (init.rdi + 128#64) 9
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 607 retAddr st = some post ∧
      post.rax = BitVec.ofInt 64 (if ctBytesDiff bs9 devNullBytes = 0 then 0 else -11) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro bs9
  have hRspGe : 208 ≤ init.rsp0.toNat := hRdDisj.1
  let b0 := init.mem0 (init.rdi + 0x80#64)
  let b1 := init.mem0 (init.rdi + 0x81#64)
  let b2 := init.mem0 (init.rdi + 0x82#64)
  let b3 := init.mem0 (init.rdi + 0x83#64)
  let b4 := init.mem0 (init.rdi + 0x84#64)
  let b5 := init.mem0 (init.rdi + 0x85#64)
  let b6 := init.mem0 (init.rdi + 0x86#64)
  let b7 := init.mem0 (init.rdi + 0x87#64)
  let b8 := init.mem0 (init.rdi + 0x88#64)
  let d0 : UInt8 := b0 ^^^ 47
  let d1 : UInt8 := b1 ^^^ 100
  let d2 : UInt8 := b2 ^^^ 101
  let d3 : UInt8 := b3 ^^^ 118
  let d4 : UInt8 := b4 ^^^ 47
  let d5 : UInt8 := b5 ^^^ 110
  let d6 : UInt8 := b6 ^^^ 117
  let d7 : UInt8 := b7 ^^^ 108
  let d8 : UInt8 := b8 ^^^ 108
  have hIn : ∀ d, d < 512 → inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 1 init.readable = true :=
    ms_in_req1 hReqNW hReqRd
  have hS607 : ∃ s1, execStraight ms_bb_607 st = some s1 ∧
      s1.r8 = BitVec.zeroExtend 64 d1.toBitVec ∧ s1.r13 = BitVec.zeroExtend 64 b3.toBitVec ∧
      s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 208#64 ∧ s1.rsp0 = init.rsp0 ∧
      s1.stackAlloc = 208 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
      s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s1.stackMem init ∧
      readU64 s1.stackMem (init.rsp0 - 64#64) = init.rsi ∧
      readU64 s1.stackMem (init.rsp0 - 184#64) = BitVec.zeroExtend 64 d0.toBitVec ∧
      readU64 s1.stackMem (init.rsp0 - 144#64) = BitVec.zeroExtend 64 d2.toBitVec ∧
      readU64 s1.stackMem (init.rsp0 - 128#64) = BitVec.zeroExtend 64 b4.toBitVec ∧
      readU64 s1.stackMem (init.rsp0 - 152#64) = BitVec.zeroExtend 64 b5.toBitVec ∧
      readU64 s1.stackMem (init.rsp0 - 160#64) = BitVec.zeroExtend 64 b6.toBitVec ∧
      readU64 s1.stackMem (init.rsp0 - 168#64) = BitVec.zeroExtend 64 b7.toBitVec ∧
      readU64 s1.stackMem (init.rsp0 - 176#64) = BitVec.zeroExtend 64 b8.toBitVec := by
    unfold ms_bb_607
    rw [execStraight_load8_caller (a := init.rdi + 0x80#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 128 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x81#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 129 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x82#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 130 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x83#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 131 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x84#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 132 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x85#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 133 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x86#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 134 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 160)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff90#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 112) from rfl, ms_neg_disp _ 112 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x87#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 135 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 168)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff88#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 120) from rfl, ms_neg_disp _ 120 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load8_caller (a := init.rdi + 0x88#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 136 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 176)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 128) from rfl, ms_neg_disp _ 128 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 184)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff78#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 136) from rfl, ms_neg_disp _ 136 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 144)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffa0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 96) from rfl, ms_neg_disp _ 96 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hRd) (by exact hWr),
      execStraight_nil]; dsimp only [setReg64]
    rw [hMem]
    have hZ0 : BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x80#64)) ^^^ 0x2f#64 = BitVec.zeroExtend 64 d0.toBitVec := bv64_zext8_xor b0 47 (by decide)
    have hZ1 : BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x81#64)) ^^^ 0x64#64 = BitVec.zeroExtend 64 d1.toBitVec := bv64_zext8_xor b1 100 (by decide)
    have hZ2 : BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x82#64)) ^^^ 0x65#64 = BitVec.zeroExtend 64 d2.toBitVec := bv64_zext8_xor b2 101 (by decide)
    refine ⟨_, rfl, hZ1, ?_, hRbp, hRsp, hRsp0, hAlloc, hStk, hDirty, hFault, rfl, hRd, hWr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
    · exact (((((((hSaved.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hAudSlot
    · rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
          readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hZ0]
    · rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hZ2]
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s1, hE607, h1r8, h1r13, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1Sav, h1Aud,
          h1d0, h1d2, h1b4, h1b5, h1b6, h1b7, h1b8⟩ := hS607
  apply execUnifiedLoop_via_block c.h607 hE607 (by simp [ms_bb_607]; omega)
  have hS733 : ∃ s2, execStraight ms_bb_733 s1 = some s2 ∧
      s2.r12 = BitVec.zeroExtend 64 (d0 ||| d1).toBitVec ∧
      s2.r8  = BitVec.zeroExtend 64 (d2 ||| d3).toBitVec ∧
      s2.r13 = BitVec.zeroExtend 64 (d4 ||| d5).toBitVec ∧
      s2.r9  = BitVec.zeroExtend 64 (d6 ||| d7).toBitVec ∧
      s2.rbp = init.rsp0 - 48#64 ∧ s2.rsp = init.rsp0 - 208#64 ∧ s2.rsp0 = init.rsp0 ∧
      s2.stackAlloc = 208 ∧ s2.stack = [] ∧ s2.rspDirty = false ∧ s2.fault = false ∧
      s2.mem = init.mem0 ∧ s2.readable = init.readable ∧ s2.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s2.stackMem init ∧
      readU64 s2.stackMem (init.rsp0 - 64#64) = init.rsi ∧
      readU64 s2.stackMem (init.rsp0 - 152#64) = BitVec.zeroExtend 64 d8.toBitVec := by
    unfold ms_bb_733
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [h1r13, bv64_zext8_xor b3 118 (by decide)]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]; rw [h1b4]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b4 47 (by decide)]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1b5]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b5 110 (by decide)]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 160)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff90#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 112) from rfl, ms_neg_disp _ 112 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1b6]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b6 117 (by decide)]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 168)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff88#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 120) from rfl, ms_neg_disp _ 120 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1b7]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b7 108 (by decide)]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 176)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 128) from rfl, ms_neg_disp _ 128 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1b8]
    rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b8 108 (by decide)]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 184)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff78#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 136) from rfl, ms_neg_disp _ 136 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1d0]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h1r8, bv64_zext8_or32 d0 d1]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 144)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 96) from rfl, ms_neg_disp _ 96 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1d2]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
        readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
    rw [execStraight_mov64_rr, execStraight_nil]; dsimp only [getReg64, setReg64]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, ?_, ?_, ?_⟩
    · exact (((h1Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1Aud
    · rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide),
          readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      rfl
  obtain ⟨s2, hE733, h2r12, h2r8, h2r13, h2r9, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr, h2Sav, h2Aud, h2d8⟩ := hS733
  apply execUnifiedLoop_via_block c.h733 hE733 (by simp [ms_bb_607, ms_bb_733]; omega)
  let dAll : UInt8 := (((d0 ||| d1) ||| (d2 ||| d3)) ||| ((d4 ||| d5) ||| (d6 ||| d7))) ||| d8
  have hDiffEq : dAll = ctBytesDiff bs9 devNullBytes := by
    have hA : ∀ k : Nat, k < 16 → (init.rdi + 128#64) + BitVec.ofNat 64 k = init.rdi + BitVec.ofNat 64 (128 + k) := fun k hk => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    dsimp only [dAll, bs9, FleetStoreWorldRefineProof.readMemBytes, FleetStoreWorldRefineProof.readMemBytesFrom,
      devNullBytes, ctBytesDiff]
    rw [hA 0 (by decide), hA 1 (by decide), hA 2 (by decide), hA 3 (by decide), hA 4 (by decide),
        hA 5 (by decide), hA 6 (by decide), hA 7 (by decide), hA 8 (by decide)]
    simp only [d0, d1, d2, d3, d4, d5, d6, d7, d8, b0, b1, b2, b3, b4, b5, b6, b7, b8, uint8_or_zero, uint8_or_assoc]
  have hS827 : ∃ s3, execStraight ms_bb_827 s2 = some s3 ∧
      s3.flags = X86_64MemSem.subFlags (BitVec.zeroExtend 64 dAll.toBitVec) 0#64 ∧
      s3.rbp = init.rsp0 - 48#64 ∧ s3.rsp = init.rsp0 - 208#64 ∧ s3.rsp0 = init.rsp0 ∧
      s3.stackAlloc = 208 ∧ s3.stack = [] ∧ s3.rspDirty = false ∧ s3.fault = false ∧
      s3.mem = init.mem0 ∧ s3.readable = init.readable ∧ s3.writable = [(init.rsi, 32#64)] ∧
      s3.stackMem = s2.stackMem := by
    unfold ms_bb_827
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h2r12, h2r8, bv64_zext8_or32]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]; rw [h2r13]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h2r9, bv64_zext8_or32]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
      (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]; rw [h2d8]
    rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval]
    exact ⟨_, rfl, rfl, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr, rfl⟩
  obtain ⟨s3, hE827, h3fl, h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3m, h3rd, h3wr, h3sm⟩ := hS827
  apply execUnifiedLoop_via_block c.h827 hE827 (by simp [ms_bb_607, ms_bb_733, ms_bb_827]; omega)
  have hf858 : fuel - ms_bb_607.length - ms_bb_733.length - ms_bb_827.length = (fuel - 59) + 1 := by
    simp [ms_bb_607, ms_bb_733, ms_bb_827]; omega
  rw [hf858, ← hDiffEq]
  by_cases hZ : dAll = 0
  · rw [if_pos hZ, execUnifiedLoop_jcc_false c.h858 (by rw [h3fl, hZ]; rfl)]
    let sE : MemState :=
      { s3 with r11 := 0#64, rbx := 0#64, r14 := 1#64,
                flags := { zf := some true, sf := some false, of := some false, cf := some false } }
    apply execUnifiedLoop_via_block c.h860 (st' := sE)
      (by unfold ms_bb_860 execStraight; rfl) (by simp [ms_bb_860]; omega)
    rw [show fuel - 59 - ms_bb_860.length = (fuel - 63) + 1 by simp [ms_bb_860]; omega,
        execUnifiedLoop_jmp c.h871,
        show fuel - 63 = (fuel - 64) + 1 by omega,
        execUnifiedLoop_jmp c.h885]
    obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1340 (by simp) (fuel - 64) sE (by omega)
      hAudNW (by dsimp only [sE]; rw [h3sm]; exact h2Aud) h3bp h3sp h3sp0 h3al h3sk h3d h3f h3rd h3wr
      hRdDisj hWrDisj (by dsimp only [sE]; rw [h3sm]; exact h2Sav)
    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
  · rw [if_neg hZ]
    have hNz : BitVec.zeroExtend 64 dAll.toBitVec ≠ 0#64 := fun h => hZ ((bv64_zext8_eq_iff dAll 0).mp h)
    rw [execUnifiedLoop_jcc_true c.h858 (by rw [h3fl, bv64_subFlags_eq_ne, beq_false_of_ne hNz]; rfl)]
    let sE : MemState :=
      { s3 with r11 := 0xfffffffffffffff5#64, rbx := 0#64, r14 := 0#64,
                flags := { zf := some true, sf := some false, of := some false, cf := some false } }
    apply execUnifiedLoop_via_block c.h873 (st' := sE)
      (by unfold ms_bb_873 execStraight; rfl) (by simp [ms_bb_873]; omega)
    rw [show fuel - 59 - ms_bb_873.length = (fuel - 63) + 1 by simp [ms_bb_873]; omega,
        execUnifiedLoop_jmp c.h885]
    obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1340 (by simp) (fuel - 63) sE (by omega)
      hAudNW (by dsimp only [sE]; rw [h3sm]; exact h2Aud) h3bp h3sp h3sp0 h3al h3sk h3d h3f h3rd h3wr
      hRdDisj hWrDisj (by dsimp only [sE]; rw [h3sm]; exact h2Sav)
    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

/-- Exact `/nix/store/<entry>` prefix (11 B) + entry-start (`[11] ∉ {'/', '.'}`) verifier
    (`PC 890..1328 -> 1340 -> epilogue`). -/
private theorem ms_check_nixstore_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : MsCfg prog) (hf : 150 ≤ fuel)
    (hReqNW : init.rdi.toNat + 512 ≤ 2 ^ 64) (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 512#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi) (hSymLe : st.r15.toNat ≤ 384)
    (hAudSlot : readU64 st.stackMem (init.rsp0 - 64#64) = init.rsi)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 208#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 208)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    let bs := FleetStoreWorldRefineProof.readMemBytes init.mem0 (init.rdi + 128#64) st.r15.toNat
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 890 retAddr st = some post ∧
      post.rax = BitVec.ofInt 64 (
        if bs.length ≥ 12 then
          if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
            if storeEntryStartOk bs = true then 0 else -11
          else -11
        else -11) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro bs
  have hRspGe : 208 ≤ init.rsp0.toNat := hRdDisj.1
  have hBsLen : bs.length = st.r15.toNat := by
    have hLen : ∀ (s n : Nat), (FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) s n).length = n := by
      intro s n; induction n generalizing s with
      | zero => rfl
      | succ n ih => simp [FleetStoreWorldRefineProof.readMemBytesFrom, ih]
    exact hLen 0 st.r15.toNat
  apply execUnifiedLoop_via_block c.h890 (st' := { st with flags := X86_64MemSem.subFlags st.r15 12#64 })
    (by unfold ms_bb_890 execStraight; rfl) (by simp [ms_bb_890]; omega)
  rw [show fuel - ms_bb_890.length = (fuel - 2) + 1 by simp [ms_bb_890]; omega]
  by_cases hGe12 : st.r15.toNat ≥ 12
  · rw [if_pos (by omega : bs.length ≥ 12),
        execUnifiedLoop_jcc_false c.h894 (by rw [bv64_subFlags_eq_b]; simp [BitVec.ult]; omega)]
    let b0 := init.mem0 (init.rdi + 0x80#64)
    let b1 := init.mem0 (init.rdi + 0x81#64)
    let b2 := init.mem0 (init.rdi + 0x82#64)
    let b3 := init.mem0 (init.rdi + 0x83#64)
    let b4 := init.mem0 (init.rdi + 0x84#64)
    let b5 := init.mem0 (init.rdi + 0x85#64)
    let b6 := init.mem0 (init.rdi + 0x86#64)
    let b7 := init.mem0 (init.rdi + 0x87#64)
    let b8 := init.mem0 (init.rdi + 0x88#64)
    let b9 := init.mem0 (init.rdi + 0x89#64)
    let b10 := init.mem0 (init.rdi + 0x8a#64)
    let b11 := init.mem0 (init.rdi + 0x8b#64)
    let d0 : UInt8 := b0 ^^^ 47
    let d1 : UInt8 := b1 ^^^ 110
    let d2 : UInt8 := b2 ^^^ 105
    let d3 : UInt8 := b3 ^^^ 120
    let d4 : UInt8 := b4 ^^^ 47
    let d5 : UInt8 := b5 ^^^ 115
    let d6 : UInt8 := b6 ^^^ 116
    let d7 : UInt8 := b7 ^^^ 111
    let d8 : UInt8 := b8 ^^^ 114
    let d9 : UInt8 := b9 ^^^ 101
    let d10 : UInt8 := b10 ^^^ 47
    have hIn : ∀ d, d < 512 → inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 1 init.readable = true :=
      ms_in_req1 hReqNW hReqRd
    have hS900 : ∃ s1, execStraight ms_bb_900 { st with flags := X86_64MemSem.subFlags st.r15 12#64 } = some s1 ∧
        s1.rdi = init.rdi ∧
        s1.r9 = BitVec.zeroExtend 64 d1.toBitVec ∧ s1.r13 = BitVec.zeroExtend 64 b2.toBitVec ∧
        s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 208#64 ∧ s1.rsp0 = init.rsp0 ∧
        s1.stackAlloc = 208 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
        s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
        SavedRegs6 init.rsp0 s1.stackMem init ∧
        readU64 s1.stackMem (init.rsp0 - 64#64) = init.rsi ∧
        readU64 s1.stackMem (init.rsp0 - 208#64) = BitVec.zeroExtend 64 d0.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 120#64) = BitVec.zeroExtend 64 b3.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 128#64) = BitVec.zeroExtend 64 b4.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 136#64) = BitVec.zeroExtend 64 b5.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 152#64) = BitVec.zeroExtend 64 b6.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 176#64) = BitVec.zeroExtend 64 b7.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 184#64) = BitVec.zeroExtend 64 b8.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 192#64) = BitVec.zeroExtend 64 b9.toBitVec ∧
        readU64 s1.stackMem (init.rsp0 - 200#64) = BitVec.zeroExtend 64 b10.toBitVec := by
      unfold ms_bb_900
      rw [execStraight_load8_caller (a := init.rdi + 0x80#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 128 (by decide))]; dsimp only [setReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x81#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 129 (by decide))]; dsimp only [setReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x82#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 130 (by decide))]; dsimp only [setReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x83#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 131 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x84#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 132 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x85#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 133 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x86#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 134 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x87#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 135 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 176)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 128) from rfl, ms_neg_disp _ 128 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x88#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 136 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 184)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff78#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 136) from rfl, ms_neg_disp _ 136 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x89#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 137 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 192)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff70#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 144) from rfl, ms_neg_disp _ 144 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_load8_caller (a := init.rdi + 0x8a#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn 138 (by decide))]; dsimp only [setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 200)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff68#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 152) from rfl, ms_neg_disp _ 152 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 208)
        (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff60#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 160) from rfl, ms_neg_disp _ 160 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
      rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
      rw [execStraight_xor64_imm, execStraight_nil]; dsimp only [getReg64, setReg64]
      rw [hMem]
      have hZ0 : BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x80#64)) ^^^ 0x2f#64 = BitVec.zeroExtend 64 d0.toBitVec := bv64_zext8_xor b0 47 (by decide)
      have hZ1 : BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x81#64)) ^^^ 0x6e#64 = BitVec.zeroExtend 64 d1.toBitVec := bv64_zext8_xor b1 110 (by decide)
      refine ⟨_, rfl, hRdi, hZ1, rfl, hRbp, hRsp, hRsp0, hAlloc, hStk, hDirty, hFault, rfl, hRd, hWr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ((((((((hSaved.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
      · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hAudSlot
      · rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hZ0]
      all_goals (
        repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega))
    obtain ⟨s1, hE900, h1di, h1r9, h1r13, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1Sav, h1Aud,
            h1d0, h1b3, h1b4, h1b5, h1b6, h1b7, h1b8, h1b9, h1b10⟩ := hS900
    apply execUnifiedLoop_via_block c.h900 hE900 (by simp [ms_bb_900]; omega)
    have hS1042 : ∃ s2, execStraight ms_bb_1042 s1 = some s2 ∧
        s2.rdi = init.rdi ∧
        s2.r9 = BitVec.zeroExtend 64 d1.toBitVec ∧ s2.r12 = BitVec.zeroExtend 64 d3.toBitVec ∧
        s2.r8 = BitVec.zeroExtend 64 d5.toBitVec ∧ s2.r13 = BitVec.zeroExtend 64 d7.toBitVec ∧
        s2.rbp = init.rsp0 - 48#64 ∧ s2.rsp = init.rsp0 - 208#64 ∧ s2.rsp0 = init.rsp0 ∧
        s2.stackAlloc = 208 ∧ s2.stack = [] ∧ s2.rspDirty = false ∧ s2.fault = false ∧
        s2.mem = init.mem0 ∧ s2.readable = init.readable ∧ s2.writable = [(init.rsi, 32#64)] ∧
        SavedRegs6 init.rsp0 s2.stackMem init ∧
        readU64 s2.stackMem (init.rsp0 - 64#64) = init.rsi ∧
        readU64 s2.stackMem (init.rsp0 - 208#64) = BitVec.zeroExtend 64 d0.toBitVec ∧
        readU64 s2.stackMem (init.rsp0 - 168#64) = BitVec.zeroExtend 64 d2.toBitVec ∧
        readU64 s2.stackMem (init.rsp0 - 160#64) = BitVec.zeroExtend 64 d4.toBitVec ∧
        readU64 s2.stackMem (init.rsp0 - 144#64) = BitVec.zeroExtend 64 d6.toBitVec ∧
        readU64 s2.stackMem (init.rsp0 - 136#64) = BitVec.zeroExtend 64 d8.toBitVec ∧
        readU64 s2.stackMem (init.rsp0 - 120#64) = BitVec.zeroExtend 64 d9.toBitVec ∧
        readU64 s2.stackMem (init.rsp0 - 152#64) = BitVec.zeroExtend 64 d10.toBitVec := by
      unfold ms_bb_1042
      rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]; rw [h1r13]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b2 105 (by decide)]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 168)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff88#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 120) from rfl, ms_neg_disp _ 120 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1b3]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b3 120 (by decide)]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h1b4]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b4 47 (by decide)]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 160)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff90#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 112) from rfl, ms_neg_disp _ 112 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h1b5]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b5 115 (by decide)]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h1b6]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b6 116 (by decide)]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 144)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 96) from rfl, ms_neg_disp _ 96 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 176)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 128) from rfl, ms_neg_disp _ 128 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h1b7]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b7 111 (by decide)]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 184)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff78#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 136) from rfl, ms_neg_disp _ 136 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h1b8]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b8 114 (by decide)]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 192)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff70#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 144) from rfl, ms_neg_disp _ 144 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h1b9]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b9 101 (by decide)]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 200)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff68#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 152) from rfl, ms_neg_disp _ 152 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h1b10]
      rw [execStraight_xor64_imm]; dsimp only [getReg64, setReg64]; rw [bv64_zext8_xor b10 47 (by decide)]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
        (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr),
        execStraight_nil]; dsimp only [getReg64]
      refine ⟨_, rfl, h1di, h1r9, rfl, rfl, rfl, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (((((h1Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
      · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h1Aud
      · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h1d0
      all_goals (
        repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega))
    obtain ⟨s2, hE1042, h2di, h2d1, h2d3, h2d5, h2d7, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr,
            h2Sav, h2Aud, h2d0, h2d2, h2d4, h2d6, h2d8, h2d9, h2d10⟩ := hS1042
    apply execUnifiedLoop_via_block c.h1042 hE1042 (by simp [ms_bb_900, ms_bb_1042]; omega)
    let pLo : UInt8 := ((d0 ||| d1) ||| (d2 ||| d3)) ||| ((d4 ||| d5) ||| (d6 ||| d7))
    let pHi : UInt8 := (d8 ||| d9) ||| d10
    have hS1146 : ∃ s3, execStraight ms_bb_1146 s2 = some s3 ∧
        s3.rdi = init.rdi ∧
        s3.r9 = BitVec.zeroExtend 64 pLo.toBitVec ∧ s3.rax = BitVec.zeroExtend 64 pHi.toBitVec ∧
        s3.rbp = init.rsp0 - 48#64 ∧ s3.rsp = init.rsp0 - 208#64 ∧ s3.rsp0 = init.rsp0 ∧
        s3.stackAlloc = 208 ∧ s3.stack = [] ∧ s3.rspDirty = false ∧ s3.fault = false ∧
        s3.mem = init.mem0 ∧ s3.readable = init.readable ∧ s3.writable = [(init.rsi, 32#64)] ∧
        SavedRegs6 init.rsp0 s3.stackMem init ∧
        readU64 s3.stackMem (init.rsp0 - 64#64) = init.rsi := by
      unfold ms_bb_1146
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 208)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffff60#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 160) from rfl, ms_neg_disp _ 160 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]; rw [h2d0]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h2d1, bv64_zext8_or32]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2wr)]; dsimp only [getReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 168)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffff88#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 120) from rfl, ms_neg_disp _ 120 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h2d2]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h2d3, bv64_zext8_or32]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 160)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffff90#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 112) from rfl, ms_neg_disp _ 112 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h2d4]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h2d5, bv64_zext8_or32]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 144)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffa0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 96) from rfl, ms_neg_disp _ 96 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h2d6]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h2d7, bv64_zext8_or32]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h2d8]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide), h2d9]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
      rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
      rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
        (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2wr)]; dsimp only [getReg64]
      rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
      rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [h2d10]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
        (by simp [evalMemAddr, getReg64, h2bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
        (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h2sp) (by exact h2sp0) (by exact h2al) (by exact h2rd) (by exact h2wr)]; dsimp only [setReg64]
      rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
      rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [bv64_zext8_or32]
      rw [execStraight_mov64_rr, execStraight_nil]; dsimp only [getReg64, setReg64]
      refine ⟨_, rfl, h2di, rfl, rfl, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr, ?_, ?_⟩
      · exact (h2Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
      · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h2Aud
    obtain ⟨s3, hE1146, h3di, h3r9, h3ax, h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3m, h3rd, h3wr, h3Sav, h3Aud⟩ := hS1146
    apply execUnifiedLoop_via_block c.h1146 hE1146 (by simp [ms_bb_900, ms_bb_1042, ms_bb_1146]; omega)
    let pAll : UInt8 := pLo ||| pHi
    let okPfx : Bool := (pAll == 0)
    let okStart : Bool := !((b11 == 47) || (b11 == 46))
    let okAll : Bool := okPfx && okStart
    have hBsDecomp : ∃ rest, bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] ++ rest := by
      have hA : ∀ k : Nat, k < 16 → (init.rdi + 128#64) + BitVec.ofNat 64 k = init.rdi + BitVec.ofNat 64 (128 + k) := fun k hk => by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨m, hm⟩ : ∃ m, st.r15.toNat = m + 12 := ⟨st.r15.toNat - 12, by omega⟩
      refine ⟨FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) 12 m, ?_⟩
      dsimp only [bs, FleetStoreWorldRefineProof.readMemBytes]
      rw [hm]
      simp only [FleetStoreWorldRefineProof.readMemBytesFrom,
        hA 0 (by decide), hA 1 (by decide), hA 2 (by decide), hA 3 (by decide), hA 4 (by decide),
        hA 5 (by decide), hA 6 (by decide), hA 7 (by decide), hA 8 (by decide), hA 9 (by decide),
        hA 10 (by decide), hA 11 (by decide),
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, List.cons_append, List.nil_append]
    obtain ⟨rest, hBsEq⟩ := hBsDecomp
    have hPfxEq : pAll = ctBytesDiff (bs.take 11) nixStorePrefixBytes := by
      rw [hBsEq]; dsimp only [List.cons_append, List.take, ctBytesDiff, nixStorePrefixBytes, pAll, pLo, pHi,
        d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]
      simp only [uint8_or_zero, uint8_or_assoc]
    have hStartEq : okStart = storeEntryStartOk bs := by
      rw [hBsEq]; dsimp only [okStart, storeEntryStartOk, List.cons_append]
      by_cases h1 : b11 = 47 <;> by_cases h2 : b11 = 46 <;> simp [h1, h2, beq_eq_false_iff_ne]
    have hS1230 : ∃ s4, execStraight ms_bb_1230 s3 = some s4 ∧
        evalCond .e s4.flags = some (!okAll) ∧
        s4.rbp = init.rsp0 - 48#64 ∧ s4.rsp = init.rsp0 - 208#64 ∧ s4.rsp0 = init.rsp0 ∧
        s4.stackAlloc = 208 ∧ s4.stack = [] ∧ s4.rspDirty = false ∧ s4.fault = false ∧
        s4.mem = init.mem0 ∧ s4.readable = init.readable ∧ s4.writable = [(init.rsi, 32#64)] ∧
        s4.stackMem = s3.stackMem := by
      have hSplit1230 : ms_bb_1230 =
          [ .aluRR .w32 .or .r9 .rax, .aluRI .w64 .cmp .r9 0#64, .setcc .e (.lo .rax), .movzx8 .r12 (.lo .rax) ] ++
          [ .loadZx8 .r8 { base := some .rdi, index := none, disp := some 0x8b#64 } ] ++
          [ .aluRI .w64 .cmp .r8 0x2f#64, .setcc .e (.lo .rax), .movzx8 .rdi (.lo .rax),
            .aluRI .w64 .cmp .r8 0x2e#64, .setcc .e (.lo .rax), .movzx8 .r9 (.lo .rax),
            .movRR .w64 .r8 .rdi, .aluRR .w32 .or .r8 .r9,
            .aluRI .w64 .cmp .r8 0#64, .setcc .e (.lo .rax), .movzx8 .r9 (.lo .rax),
            .movRR .w64 .r8 .r12, .aluRR .w32 .and .r8 .r9, .testRR .w64 .r8 .r8 ] := rfl
      rw [hSplit1230, execStraight_append, execStraight_append]
      have hEq0 : (BitVec.zeroExtend 64 pAll.toBitVec == 0#64) = okPfx := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, okPfx]; exact bv64_zext8_eq_iff pAll 0
      have hEq47 : (BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x8b#64)) == 0x2f#64) = (b11 == 47) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact bv64_zext8_eq_iff b11 47
      have hEq46 : (BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + 0x8b#64)) == 0x2e#64) = (b11 == 46) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact bv64_zext8_eq_iff b11 46
      have hP1 : execStraight [.aluRR .w32 .or .r9 .rax, .aluRI .w64 .cmp .r9 0#64, .setcc .e (.lo .rax), .movzx8 .r12 (.lo .rax)] s3 =
          some ({ s3 with
            r9 := BitVec.zeroExtend 64 pAll.toBitVec,
            rax := (setReg8 { s3 with r9 := BitVec.zeroExtend 64 pAll.toBitVec,
                                      flags := X86_64MemSem.subFlags (BitVec.zeroExtend 64 pAll.toBitVec) 0#64 } (.lo .rax) (cond okPfx 1#8 0#8)).rax,
            r12 := cond okPfx 1#64 0#64,
            flags := X86_64MemSem.subFlags (BitVec.zeroExtend 64 pAll.toBitVec) 0#64 }) := by
        rw [execStraight_or32_rr]; dsimp only [getReg32, setReg32, getReg64, setReg64]; rw [h3r9, h3ax, bv64_zext8_or32]
        unfold execStraight
        simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, setReg8, getReg8, aluEval,
          bv64_subFlags_eq_e, show (BitVec.zeroExtend 64 (pLo ||| pHi).toBitVec == 0#64) = okPfx from hEq0, bv64_setcc_movzx_lo]
        rfl
      rw [hP1]; dsimp only
      rw [execStraight_load8_caller (a := init.rdi + 0x8b#64) (by simp [evalMemAddr, getReg64, h3di]) (by exact h3rd) (hIn 139 (by decide)),
          execStraight_nil]; dsimp only [setReg64]; rw [h3m]
      unfold execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, getReg32, setReg32, getReg8, setReg8, aluEval,
        bv64_subFlags_eq_e, hEq47, hEq46, bv64_setcc_movzx_lo, bv64_extract32_or_cond, bv64_extract32_and_cond,
        bv64_cond_eq_zero, h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3rd, h3wr]
      refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [okAll, okStart]; cases okPfx <;> cases (b11 == 47) <;> cases (b11 == 46) <;> rfl
    obtain ⟨s4, hE1230, h4fl, h4bp, h4sp, h4sp0, h4al, h4sk, h4d, h4f, h4m, h4rd, h4wr, h4sm⟩ := hS1230
    apply execUnifiedLoop_via_block c.h1230 hE1230 (by simp [ms_bb_900, ms_bb_1042, ms_bb_1146, ms_bb_1230]; omega)
    rw [show fuel - 2 - ms_bb_900.length - ms_bb_1042.length - ms_bb_1146.length - ms_bb_1230.length = (fuel - 94) + 1
          by simp [ms_bb_900, ms_bb_1042, ms_bb_1146, ms_bb_1230]; omega]
    rw [← hPfxEq, ← hStartEq]
    by_cases hOk : okAll = true
    · have hPfxT : pAll = 0 := by
        dsimp only [okAll, okPfx] at hOk; simp only [Bool.and_eq_true, beq_iff_eq] at hOk; exact hOk.1
      have hStT : okStart = true := by
        dsimp only [okAll] at hOk; simp only [Bool.and_eq_true] at hOk; exact hOk.2
      rw [if_pos hPfxT, if_pos hStT, execUnifiedLoop_jcc_false c.h1299 (by rw [h4fl, hOk]; rfl)]
      let sE : MemState :=
        { s4 with r11 := 0#64, rbx := 0#64, r14 := 2#64,
                  flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      apply execUnifiedLoop_via_block c.h1301 (st' := sE)
        (by unfold ms_bb_1301 execStraight; rfl) (by simp [ms_bb_1301]; omega)
      rw [show fuel - 94 - ms_bb_1301.length = (fuel - 98) + 1 by simp [ms_bb_1301]; omega,
          execUnifiedLoop_jmp c.h1312,
          show fuel - 98 = (fuel - 99) + 1 by omega, execUnifiedLoop_jmp c.h1326]
      obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1340 (by simp) (fuel - 99) sE (by omega)
        hAudNW (by dsimp only [sE]; rw [h4sm]; exact h3Aud) h4bp h4sp h4sp0 h4al h4sk h4d h4f h4rd h4wr
        hRdDisj hWrDisj (by dsimp only [sE]; rw [h4sm]; exact h3Sav)
      exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
    · have hOkF : okAll = false := Bool.eq_false_iff.mpr hOk
      rw [execUnifiedLoop_jcc_true c.h1299 (by rw [h4fl, hOkF]; rfl)]
      let sE : MemState :=
        { s4 with r11 := 0xfffffffffffffff5#64, rbx := 0#64, r14 := 0#64,
                  flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      apply execUnifiedLoop_via_block c.h1314 (st' := sE)
        (by unfold ms_bb_1314 execStraight; rfl) (by simp [ms_bb_1314]; omega)
      rw [show fuel - 94 - ms_bb_1314.length = (fuel - 98) + 1 by simp [ms_bb_1314]; omega,
          execUnifiedLoop_jmp c.h1326]
      have hNeg11 : (if pAll = 0 then if okStart = true then (0 : Int) else -11 else -11) = -11 := by
        by_cases hp : pAll = 0
        · rw [if_pos hp]
          have hStF : okStart ≠ true := fun hs => hOk (by simp [okAll, okPfx, hp, hs])
          rw [if_neg hStF]
        · rw [if_neg hp]
      rw [hNeg11]
      obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1340 (by simp) (fuel - 98) sE (by omega)
        hAudNW (by dsimp only [sE]; rw [h4sm]; exact h3Aud) h4bp h4sp h4sp0 h4al h4sk h4d h4f h4rd h4wr
        hRdDisj hWrDisj (by dsimp only [sE]; rw [h4sm]; exact h3Sav)
      exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
  · rw [if_neg (by omega : ¬(bs.length ≥ 12)),
        execUnifiedLoop_jcc_true c.h894 (by rw [bv64_subFlags_eq_b]; simp [BitVec.ult]; omega)]
    let sE : MemState :=
      { st with r11 := 0xfffffffffffffff5#64, rbx := 0#64, r14 := 0#64,
                flags := { zf := some true, sf := some false, of := some false, cf := some false } }
    apply execUnifiedLoop_via_block c.h1328 (st' := sE)
      (by unfold ms_bb_1328 execStraight; rfl) (by simp [ms_bb_1328]; omega)
    obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1340 (by simp) (fuel - 2 - ms_bb_1328.length) sE
      (by simp [ms_bb_1328]; omega) hAudNW hAudSlot hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hRd hWr hRdDisj hWrDisj hSaved
    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

private theorem scanSymlinkLoop_cons_ok (c : UInt8) (rest : List UInt8) (prev : UInt8)
    (h1 : ¬(c < 32)) (h2 : c ≠ 127) (h3 : ¬(prev = 46 ∧ c = 46)) :
    scanSymlinkLoop (c :: rest) prev = scanSymlinkLoop rest c := by
  change (if c < 32 ∨ c = 127 then -9 else if prev = 46 ∧ c = 46 then -10 else scanSymlinkLoop rest c) = _
  rw [if_neg (by intro h; rcases h with ha | hb; exact h1 ha; exact h2 hb), if_neg h3]

private theorem execStraight_cmp64_stack {a : MemAddr} {imm : BitVec 64} {rest : List X86MemInstr} {st : MemState}
    {rsp0 : BitVec 64} {stackBytes k : Nat}
    (hAddr : evalMemAddr st a = rsp0 - BitVec.ofNat 64 k)
    (hk1 : 8 ≤ k) (hk2 : k ≤ stackBytes)
    (hRdDisj : StackDisjointFromRanges rsp0 stackBytes st.readable)
    (hWrDisj : StackDisjointFromRanges rsp0 stackBytes st.writable)
    (hStack : stackBytes ≤ 4096) (hRspGe : stackBytes ≤ rsp0.toNat)
    (hsp : st.rsp = rsp0 - BitVec.ofNat 64 stackBytes) (hsp0 : st.rsp0 = rsp0)
    (hal : st.stackAlloc = stackBytes) :
    execStraight (.aluMI .w64 .cmp a imm :: rest) st =
      execStraight rest { st with flags := X86_64MemSem.subFlags (readU64 st.stackMem (rsp0 - BitVec.ofNat 64 k)) imm } := by
  change (match execUnifiedInstr st (.aluMI .w64 .cmp a imm) with | none => none | some st' => execStraight rest st') = _
  dsimp only [execUnifiedInstr, execMemInstr]
  rw [hAddr, readMem64Checked_stack_of (by omega) (by omega) hRdDisj hWrDisj hk1 hk2 hsp hsp0 hal rfl rfl]
  rfl

/-- Bounded symlink byte-scanner loop (`PC 482..601`) dispatching to `/dev/null`, `/nix/store/`,
    or scanner error (`-9` / `-10`)! Proved by downward induction on `rem = symLen - idx` matching
    `FleetMantleSealProof.scanSymlinkLoop` for EVERY `1 ≤ symLen ≤ 384`. -/
private theorem ms_scan_symlink_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : MsCfg prog) (hf : 24 * st.r15.toNat + 200 ≤ fuel)
    (hReqNW : init.rdi.toNat + 512 ≤ 2 ^ 64) (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 512#64) ∈ init.readable)
    (hRdi : st.rdi = init.rdi) (hSymLo : 1 ≤ st.r15.toNat) (hSymHi : st.r15.toNat ≤ 384)
    (hAudSlot : readU64 st.stackMem (init.rsp0 - 64#64) = init.rsi)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 208#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 208)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    let bs := FleetStoreWorldRefineProof.readMemBytes init.mem0 (init.rdi + 128#64) st.r15.toNat
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 482 retAddr st = some post ∧
      post.rax = BitVec.ofInt 64 (
        if scanSymlink bs = 0 then
          if bs.length = 9 then
            if ctBytesDiff bs devNullBytes = 0 then 0 else -11
          else if bs.length ≥ 12 then
            if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
              if storeEntryStartOk bs = true then 0 else -11
            else -11
          else -11
        else scanSymlink bs) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro bs
  have hBsLen : bs.length = st.r15.toNat := by
    have hLen : ∀ (s n : Nat), (FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) s n).length = n := by
      intro s n; induction n generalizing s with
      | zero => rfl
      | succ n ih => simp [FleetStoreWorldRefineProof.readMemBytesFrom, ih]
    exact hLen 0 st.r15.toNat
  apply execUnifiedLoop_via_block c.h482
    (st' := { st with r10 := 0#64, rsi := 0#64, r12 := 0#64, r9 := 0#64,
                      flags := { zf := some true, sf := some false, of := some false, cf := some false } })
    (by unfold ms_bb_482 execStraight; rfl) (by simp [ms_bb_482]; omega)
  have hLoop : ∀ (rem : Nat) (f' : Nat) (s : MemState) (err : Int) (prev : UInt8),
      rem ≤ st.r15.toNat → 24 * rem + 180 ≤ f' →
      s.rdi = init.rdi → s.r15 = st.r15 →
      s.r9 = BitVec.ofNat 64 (st.r15.toNat - rem) →
      s.r10 = BitVec.ofInt 64 err → s.r12 = BitVec.zeroExtend 64 prev.toBitVec →
      (err = 0 ∨ err = -9 ∨ err = -10) →
      (if err = 0 then scanSymlinkLoop (FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) (st.r15.toNat - rem) rem) prev else err) = scanSymlink bs →
      s.rbp = init.rsp0 - 48#64 → s.rsp = init.rsp0 - 208#64 → s.rsp0 = init.rsp0 →
      s.stackAlloc = 208 → s.stack = [] → s.rspDirty = false → s.fault = false →
      s.mem = init.mem0 → s.readable = init.readable → s.writable = [(init.rsi, 32#64)] →
      s.stackMem = st.stackMem →
      ∃ post : MemAbiPostState,
        execUnifiedLoop f' prog 493 retAddr s = some post ∧
        post.rax = BitVec.ofInt 64 (
          if scanSymlink bs = 0 then
            if bs.length = 9 then
              if ctBytesDiff bs devNullBytes = 0 then 0 else -11
            else if bs.length ≥ 12 then
              if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
                if storeEntryStartOk bs = true then 0 else -11
              else -11
            else -11
          else scanSymlink bs) ∧
        readU64 post.mem init.rsi = post.rax ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
    intro rem
    induction rem with
    | zero =>
        intro f' s err prev _ hf' hdi h15 hr9 hr10 _ hRng hInv hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm
        have hEq15 : s.r9 = s.r15 := by
          rw [hr9, h15, Nat.sub_zero]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt st.r15.isLt]
        have hErrEq : err = scanSymlink bs := by
          rw [← hInv]; by_cases h0 : err = 0 <;> simp [h0, FleetStoreWorldRefineProof.readMemBytesFrom, scanSymlinkLoop]
        apply execUnifiedLoop_via_block c.h493 (st' := { s with flags := X86_64MemSem.subFlags s.r9 s.r15 })
          (by unfold ms_bb_493 execStraight; rfl) (by simp [ms_bb_493]; omega)
        rw [show f' - ms_bb_493.length = (f' - 2) + 1 by simp [ms_bb_493]; omega,
            execUnifiedLoop_jcc_true c.h496 (by rw [hEq15, bv64_subFlags_eq_ae]; simp [BitVec.ult])]
        apply execUnifiedLoop_via_block c.h587 (st' := { s with flags := X86_64MemSem.subFlags s.r10 0#64 })
          (by unfold ms_bb_587 execStraight; rfl) (by simp [ms_bb_587]; omega)
        rw [show f' - 2 - ms_bb_587.length = (f' - 4) + 1 by simp [ms_bb_587]; omega]
        by_cases hE0 : err = 0
        · have hSc0 : scanSymlink bs = 0 := by rw [← hErrEq, hE0]
          rw [if_pos hSc0, execUnifiedLoop_jcc_false c.h591 (by dsimp only; rw [hr10, hE0]; rfl)]
          apply execUnifiedLoop_via_block c.h597 (st' := { s with flags := X86_64MemSem.subFlags s.r15 9#64 })
            (by unfold ms_bb_597 execStraight; rfl) (by simp [ms_bb_597]; omega)
          rw [show f' - 4 - ms_bb_597.length = (f' - 6) + 1 by simp [ms_bb_597]; omega]
          by_cases h9 : st.r15 = 9#64
          · have hLen9 : bs.length = 9 := by rw [hBsLen, h9]; rfl
            rw [if_pos hLen9, execUnifiedLoop_jcc_false c.h601 (by dsimp only; rw [h15, h9]; rfl)]
            have hD := ms_check_devnull_ok c (retAddr := retAddr) (fuel := f' - 6)
              (st := { s with flags := X86_64MemSem.subFlags s.r15 9#64 }) (by omega) hReqNW hAudNW hReqRd hdi
              (by dsimp only; rw [hsm]; exact hAudSlot) hbp hsp hsp0 hal hsk hd hfl hm hrd hwr
              hRdDisj hWrDisj (by dsimp only; rw [hsm]; exact hSaved)
            have hBs9 : bs = FleetStoreWorldRefineProof.readMemBytes init.mem0 (init.rdi + 128#64) 9 := by
              dsimp only [bs]; rw [h9]; rfl
            rw [hBs9]; exact hD
          · have hLenNe9 : bs.length ≠ 9 := by
              intro h; apply h9; apply BitVec.eq_of_toNat_eq; rw [← hBsLen, h]; rfl
            rw [if_neg hLenNe9, execUnifiedLoop_jcc_true c.h601 (by dsimp only; rw [h15, bv64_subFlags_eq_ne, beq_false_of_ne h9]; rfl)]
            have hN := ms_check_nixstore_ok c (retAddr := retAddr) (fuel := f' - 6)
              (st := { s with flags := X86_64MemSem.subFlags s.r15 9#64 }) (by omega) hReqNW hAudNW hReqRd hdi
              (by dsimp only; rw [h15]; exact hSymHi)
              (by dsimp only; rw [hsm]; exact hAudSlot) hbp hsp hsp0 hal hsk hd hfl hm hrd hwr
              hRdDisj hWrDisj (by dsimp only; rw [hsm]; exact hSaved)
            obtain ⟨post, hEx, hax, haud, hRest⟩ := hN
            dsimp only at hax; rw [h15] at hax
            exact ⟨post, hEx, hax, haud, hRest⟩
        · have hScNe0 : scanSymlink bs ≠ 0 := by rw [← hErrEq]; exact hE0
          have hR10Ne : BitVec.ofInt 64 err ≠ 0#64 := by rcases hRng with rfl | rfl | rfl; exact absurd rfl hE0; decide; decide
          rw [if_neg hScNe0, ← hErrEq, execUnifiedLoop_jcc_true c.h591 (by dsimp only; rw [hr10, bv64_subFlags_eq_ne, beq_false_of_ne hR10Ne]; rfl)]
          let sE : MemState :=
            { s with r11 := BitVec.ofInt 64 err, rbx := s.rsi, r14 := 0#64,
                     flags := { zf := some true, sf := some false, of := some false, cf := some false } }
          apply execUnifiedLoop_via_block c.h1342 (st' := sE)
            (by unfold ms_bb_1342 execStraight; simp [execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, hr10, sE]; rfl)
            (by simp [ms_bb_1342]; omega)
          obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1351 (by simp) (f' - 4 - ms_bb_1342.length) sE
            (by simp [ms_bb_1342]; omega) hAudNW (by dsimp only [sE]; rw [hsm]; exact hAudSlot)
            hbp hsp hsp0 hal hsk hd hfl hrd hwr hRdDisj hWrDisj (by dsimp only [sE]; rw [hsm]; exact hSaved)
          exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
    | succ rem ih =>
        intro f' s err prev hrem hf' hdi h15 hr9 hr10 hr12 hRng hInv hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm
        let idx := st.r15.toNat - (rem + 1)
        have hIdxLt : idx < st.r15.toNat := by omega
        have hIdxSucc : st.r15.toNat - rem = idx + 1 := by omega
        have hUlt : BitVec.ult s.r9 s.r15 = true := by
          rw [hr9, h15]; dsimp only [idx] at hIdxLt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st.r15.toNat - (rem + 1) < 2 ^ 64),
            decide_eq_true_eq]; exact hIdxLt
        have hInc : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (st.r15.toNat - rem) := by
          rw [hIdxSucc]; apply BitVec.eq_of_toNat_eq
          rw [bv64_add_nat_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hStep582 : ∀ (f2 : Nat) (s2 : MemState) (err' : Int) (prev' : UInt8),
            24 * rem + 180 + 3 ≤ f2 →
            s2.rdi = init.rdi → s2.r15 = st.r15 → s2.r9 = BitVec.ofNat 64 idx →
            s2.r10 = BitVec.ofInt 64 err' → s2.r12 = BitVec.zeroExtend 64 prev'.toBitVec →
            (err' = 0 ∨ err' = -9 ∨ err' = -10) →
            (if err' = 0 then scanSymlinkLoop (FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) (st.r15.toNat - rem) rem) prev' else err') = scanSymlink bs →
            s2.rbp = init.rsp0 - 48#64 → s2.rsp = init.rsp0 - 208#64 → s2.rsp0 = init.rsp0 →
            s2.stackAlloc = 208 → s2.stack = [] → s2.rspDirty = false → s2.fault = false →
            s2.mem = init.mem0 → s2.readable = init.readable → s2.writable = [(init.rsi, 32#64)] →
            s2.stackMem = st.stackMem →
            ∃ post : MemAbiPostState,
              execUnifiedLoop f2 prog 582 retAddr s2 = some post ∧
              post.rax = BitVec.ofInt 64 (
                if scanSymlink bs = 0 then
                  if bs.length = 9 then
                    if ctBytesDiff bs devNullBytes = 0 then 0 else -11
                  else if bs.length ≥ 12 then
                    if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
                      if storeEntryStartOk bs = true then 0 else -11
                    else -11
                  else -11
                else scanSymlink bs) ∧
              readU64 post.mem init.rsi = post.rax ∧
              post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
              post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
              post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
              post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
          intro f2 s2 err' prev' hf2 h2di h215 h2r9 h2r10 h2r12 h2Rng h2Inv h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2sm
          apply execUnifiedLoop_via_block c.h582
            (st' := { s2 with r9 := BitVec.ofNat 64 (st.r15.toNat - rem),
                              flags := { X86_64MemSem.addFlags s2.r9 1#64 with cf := s2.flags.cf } })
            (by unfold ms_bb_582 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, setReg64]; rw [h2r9, hInc]; rfl)
            (by simp [ms_bb_582]; omega)
          rw [show f2 - ms_bb_582.length = (f2 - 2) + 1 by simp [ms_bb_582]; omega, execUnifiedLoop_jmp c.h585]
          exact ih (f2 - 2) _ err' prev' (by omega) (by omega) h2di h215 rfl h2r10 h2r12 h2Rng h2Inv
            h2bp h2sp h2sp0 h2al h2sk h2d h2f h2m h2rd h2wr h2sm
        apply execUnifiedLoop_via_block c.h493 (st' := { s with flags := X86_64MemSem.subFlags s.r9 s.r15 })
          (by unfold ms_bb_493 execStraight; rfl) (by simp [ms_bb_493]; omega)
        rw [show f' - ms_bb_493.length = (f' - 2) + 1 by simp [ms_bb_493]; omega,
            execUnifiedLoop_jcc_false c.h496 (by simp [bv64_subFlags_eq_ae, hUlt])]
        apply execUnifiedLoop_via_block c.h498 (st' := { s with flags := X86_64MemSem.subFlags s.r10 0#64 })
          (by unfold ms_bb_498 execStraight; rfl) (by simp [ms_bb_498]; omega)
        rw [show f' - 2 - ms_bb_498.length = (f' - 4) + 1 by simp [ms_bb_498]; omega]
        by_cases hE0 : err = 0
        · rw [execUnifiedLoop_jcc_false c.h502 (by dsimp only; rw [hr10, hE0]; rfl)]
          have hOffEq : (BitVec.ofNat 64 idx + 0x80#64) &&& 0x1ff#64 = BitVec.ofNat 64 (128 + idx) := by
            have hAdd : BitVec.ofNat 64 idx + 0x80#64 = BitVec.ofNat 64 (128 + idx) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hAdd]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (0x1ff#64 : BitVec 64).toNat = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
                Nat.mod_eq_of_lt (by omega)]
          have hAddrEq : init.rdi + BitVec.ofNat 64 (128 + idx) = (init.rdi + 128#64) + BitVec.ofNat 64 idx := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hInCh : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 (128 + idx)) 1 init.readable = true :=
            ms_in_req1 hReqNW hReqRd (128 + idx) (by omega)
          let ch : UInt8 := init.mem0 ((init.rdi + 128#64) + BitVec.ofNat 64 idx)
          have hS504 : ∃ s1, execStraight ms_bb_504 { s with flags := X86_64MemSem.subFlags s.r10 0#64 } = some s1 ∧
              s1.rdi = init.rdi ∧ s1.r15 = st.r15 ∧ s1.r9 = BitVec.ofNat 64 idx ∧
              s1.r10 = 0#64 ∧ s1.r12 = BitVec.zeroExtend 64 prev.toBitVec ∧
              s1.r8 = BitVec.zeroExtend 64 ch.toBitVec ∧
              s1.flags = X86_64MemSem.subFlags (BitVec.zeroExtend 64 ch.toBitVec) 0x20#64 ∧
              s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 208#64 ∧ s1.rsp0 = init.rsp0 ∧
              s1.stackAlloc = 208 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
              s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
              s1.stackMem = st.stackMem := by
            have hSp : ms_bb_504 =
                [ .lea .w64 .r8 { base := some .r9, index := none, disp := some 0x80#64 },
                  .movRR .w64 .r13 .r8, .aluRI .w64 .and .r13 0x1ff#64 ] ++
                [ .loadZx8 .r8 { base := some .rdi, index := some (.r13, 0), disp := none },
                  .aluRI .w64 .cmp .r8 0x20#64 ] := rfl
            rw [hSp, execStraight_append]
            have hP1 : execStraight [ .lea .w64 .r8 { base := some .r9, index := none, disp := some 0x80#64 },
                  .movRR .w64 .r13 .r8, .aluRI .w64 .and .r13 0x1ff#64 ] { s with flags := X86_64MemSem.subFlags s.r10 0#64 } =
                some { s with r8 := BitVec.ofNat 64 idx + 0x80#64, r13 := BitVec.ofNat 64 (128 + idx),
                              flags := X86_64MemSem.logicFlags (BitVec.ofNat 64 (128 + idx)) } := by
              unfold execStraight
              simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, aluEval,
                hr9, BitVec.add_zero, BitVec.zero_add]; dsimp only [idx] at hOffEq ⊢; rw [hOffEq]
            rw [hP1]; dsimp only
            rw [execStraight_load8_caller (a := init.rdi + BitVec.ofNat 64 (128 + idx))
              (by simp [evalMemAddr, getReg64, hdi]) (by exact hrd) hInCh]; dsimp only [setReg64]
            simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, aluEval,
              hdi, h15, hr9, hr10, hE0, hr12, hbp, hsp, hsp0, hal, hsk, hd, hfl, hm, hrd, hwr, hsm, hAddrEq]
            exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨s1, hE504, h1di, h115, h1r9, h1r10, h1r12, h1r8, h1fl, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1sm⟩ := hS504
          apply execUnifiedLoop_via_block c.h504 hE504 (by simp [ms_bb_504]; omega)
          rw [show f' - 4 - ms_bb_504.length = (f' - 10) + 1 by simp [ms_bb_504]; omega]
          have hInvStep : scanSymlinkLoop (ch :: FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) (idx + 1) rem) prev = scanSymlink bs := by
            rw [if_pos hE0] at hInv; exact hInv
          have hStep579 : ∀ (f3 : Nat) (s3 : MemState) (err' : Int),
              24 * rem + 180 + 4 ≤ f3 →
              s3.rdi = init.rdi → s3.r15 = st.r15 → s3.r9 = BitVec.ofNat 64 idx →
              s3.r10 = BitVec.ofInt 64 err' → s3.r8 = BitVec.zeroExtend 64 ch.toBitVec →
              (err' = 0 ∨ err' = -9 ∨ err' = -10) →
              (if err' = 0 then scanSymlinkLoop (FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) (st.r15.toNat - rem) rem) ch else err') = scanSymlink bs →
              s3.rbp = init.rsp0 - 48#64 → s3.rsp = init.rsp0 - 208#64 → s3.rsp0 = init.rsp0 →
              s3.stackAlloc = 208 → s3.stack = [] → s3.rspDirty = false → s3.fault = false →
              s3.mem = init.mem0 → s3.readable = init.readable → s3.writable = [(init.rsi, 32#64)] →
              s3.stackMem = st.stackMem →
              ∃ post : MemAbiPostState,
                execUnifiedLoop f3 prog 579 retAddr s3 = some post ∧
                post.rax = BitVec.ofInt 64 (
                  if scanSymlink bs = 0 then
                    if bs.length = 9 then
                      if ctBytesDiff bs devNullBytes = 0 then 0 else -11
                    else if bs.length ≥ 12 then
                      if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
                        if storeEntryStartOk bs = true then 0 else -11
                      else -11
                    else -11
                  else scanSymlink bs) ∧
                readU64 post.mem init.rsi = post.rax ∧
                post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
                post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
                post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
                post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
            intro f3 s3 err' hf3 h3di h315 h3r9 h3r10 h3r8 h3Rng h3Inv h3bp h3sp h3sp0 h3al h3sk h3d h3f h3m h3rd h3wr h3sm
            apply execUnifiedLoop_via_block c.h579 (st' := { s3 with r12 := BitVec.zeroExtend 64 ch.toBitVec })
              (by unfold ms_bb_579 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, setReg64]; rw [h3r8]; rfl)
              (by simp [ms_bb_579]; omega)
            exact hStep582 (f3 - ms_bb_579.length) _ err' ch (by simp [ms_bb_579]; omega)
              h3di h315 h3r9 h3r10 rfl h3Rng h3Inv h3bp h3sp h3sp0 h3al h3sk h3d h3f h3m h3rd h3wr h3sm
          by_cases hLt32 : ch < 32
          · rw [execUnifiedLoop_jcc_true c.h530 (by rw [h1fl, bv64_subFlags_eq_b, bv64_zext8_ult_nat ch 32 (by decide), show UInt8.ofNat 32 = 32 from rfl, decide_eq_true hLt32])]
            apply execUnifiedLoop_via_block c.h538 (st' := { s1 with r10 := 0xfffffffffffffff7#64, rsi := s1.r9 })
              (by unfold ms_bb_538 execStraight; rfl) (by simp [ms_bb_538]; omega)
            rw [show f' - 10 - ms_bb_538.length = (f' - 13) + 1 by simp [ms_bb_538]; omega, execUnifiedLoop_jmp c.h548]
            exact hStep579 (f' - 13) _ (-9) (by omega) h1di h115 h1r9 rfl h1r8 (Or.inr (Or.inl rfl))
              (by rw [← hInvStep]; unfold scanSymlinkLoop; simp [hLt32]) h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
          · rw [execUnifiedLoop_jcc_false c.h530 (by rw [h1fl, bv64_subFlags_eq_b, bv64_zext8_ult_nat ch 32 (by decide), show UInt8.ofNat 32 = 32 from rfl, decide_eq_false hLt32])]
            apply execUnifiedLoop_via_block c.h532 (st' := { s1 with flags := X86_64MemSem.subFlags (BitVec.zeroExtend 64 ch.toBitVec) 0x7f#64 })
              (by unfold ms_bb_532 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h1r8]; rfl)
              (by simp [ms_bb_532]; omega)
            rw [show f' - 10 - ms_bb_532.length = (f' - 12) + 1 by simp [ms_bb_532]; omega]
            by_cases h127 : ch = 127
            · rw [execUnifiedLoop_jcc_false c.h536 (by dsimp only; rw [h127]; rfl)]
              apply execUnifiedLoop_via_block c.h538 (st' := { s1 with r10 := 0xfffffffffffffff7#64, rsi := s1.r9, flags := X86_64MemSem.subFlags (BitVec.zeroExtend 64 ch.toBitVec) 0x7f#64 })
                (by unfold ms_bb_538 execStraight; rfl) (by simp [ms_bb_538]; omega)
              rw [show f' - 12 - ms_bb_538.length = (f' - 15) + 1 by simp [ms_bb_538]; omega, execUnifiedLoop_jmp c.h548]
              exact hStep579 (f' - 15) _ (-9) (by omega) h1di h115 h1r9 rfl h1r8 (Or.inr (Or.inl rfl))
                (by rw [← hInvStep]; unfold scanSymlinkLoop; simp [h127]) h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
            · have hNe127 : BitVec.zeroExtend 64 ch.toBitVec ≠ 0x7f#64 := fun h => h127 ((bv64_zext8_eq_iff ch 127).mp h)
              rw [execUnifiedLoop_jcc_true c.h536 (by dsimp only; rw [bv64_subFlags_eq_ne, beq_false_of_ne hNe127]; rfl)]
              apply execUnifiedLoop_via_block c.h550 (st' := { s1 with flags := X86_64MemSem.subFlags (BitVec.zeroExtend 64 prev.toBitVec) 0x2e#64 })
                (by unfold ms_bb_550 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h1r12]; rfl)
                (by simp [ms_bb_550]; omega)
              rw [show f' - 12 - ms_bb_550.length = (f' - 14) + 1 by simp [ms_bb_550]; omega]
              by_cases hPrev46 : prev = 46
              · rw [execUnifiedLoop_jcc_false c.h554 (by dsimp only; rw [hPrev46]; rfl)]
                apply execUnifiedLoop_via_block c.h556 (st' := { s1 with flags := X86_64MemSem.subFlags (BitVec.zeroExtend 64 ch.toBitVec) 0x2e#64 })
                  (by unfold ms_bb_556 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h1r8]; rfl)
                  (by simp [ms_bb_556]; omega)
                rw [show f' - 14 - ms_bb_556.length = (f' - 16) + 1 by simp [ms_bb_556]; omega]
                by_cases hCh46 : ch = 46
                · rw [execUnifiedLoop_jcc_false c.h560 (by dsimp only; rw [hCh46]; rfl)]
                  apply execUnifiedLoop_via_block c.h562
                    (st' := { s1 with r10 := 0xfffffffffffffff6#64, r13 := s1.r9 - 1#64, rsi := s1.r9 - 1#64,
                                      flags := X86_64MemSem.subFlags s1.r9 1#64 })
                    (by unfold ms_bb_562 execStraight; rfl) (by simp [ms_bb_562]; omega)
                  exact hStep579 (f' - 16 - ms_bb_562.length) _ (-10) (by simp [ms_bb_562]; omega)
                    h1di h115 h1r9 rfl h1r8 (Or.inr (Or.inr rfl))
                    (by rw [← hInvStep]; unfold scanSymlinkLoop; simp [hLt32, h127, hPrev46, hCh46])
                    h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
                · have hNe46 : BitVec.zeroExtend 64 ch.toBitVec ≠ 0x2e#64 := fun h => hCh46 ((bv64_zext8_eq_iff ch 46).mp h)
                  rw [execUnifiedLoop_jcc_true c.h560 (by dsimp only; rw [bv64_subFlags_eq_ne, beq_false_of_ne hNe46]; rfl)]
                  exact hStep579 (f' - 16) _ 0 (by omega) h1di h115 h1r9 h1r10 h1r8 (Or.inl rfl)
                    (by rw [← hInvStep, show st.r15.toNat - rem = idx + 1 from hIdxSucc]
                        exact (scanSymlinkLoop_cons_ok ch _ prev hLt32 h127 (fun h => hCh46 h.2)).symm)
                    h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
              · have hPNe46 : BitVec.zeroExtend 64 prev.toBitVec ≠ 0x2e#64 := fun h => hPrev46 ((bv64_zext8_eq_iff prev 46).mp h)
                rw [execUnifiedLoop_jcc_true c.h554 (by dsimp only; rw [bv64_subFlags_eq_ne, beq_false_of_ne hPNe46]; rfl)]
                exact hStep579 (f' - 14) _ 0 (by omega) h1di h115 h1r9 h1r10 h1r8 (Or.inl rfl)
                  (by rw [← hInvStep, show st.r15.toNat - rem = idx + 1 from hIdxSucc]
                      exact (scanSymlinkLoop_cons_ok ch _ prev hLt32 h127 (fun h => hPrev46 h.1)).symm)
                  h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr h1sm
        · have hR10Ne : BitVec.ofInt 64 err ≠ 0#64 := by rcases hRng with rfl | rfl | rfl; exact absurd rfl hE0; decide; decide
          rw [execUnifiedLoop_jcc_true c.h502 (by dsimp only; rw [hr10, bv64_subFlags_eq_ne, beq_false_of_ne hR10Ne]; rfl)]
          exact hStep582 (f' - 4) _ err prev (by omega) hdi h15 hr9 hr10 hr12 hRng
            (by rw [if_neg hE0] at hInv ⊢; exact hInv) hbp hsp hsp0 hal hsk hd hfl hm hrd hwr hsm
  exact hLoop st.r15.toNat (fuel - ms_bb_482.length) _ 0 0 (Nat.le_refl _) (by simp [ms_bb_482]; omega)
    hRdi rfl (by simp) rfl rfl (Or.inl rfl) (by simp [scanSymlink, bs, FleetStoreWorldRefineProof.readMemBytes])
    hRbp hRsp hRsp0 hAlloc hStk hDirty hFault hMem hRd hWr rfl

private theorem execStraight_xor64_rr {dst src : Reg} {rest : List X86MemInstr} {st : MemState}
    (hne : X86_64MemSem.regEqb dst src = false) :
    execStraight (.aluRR .w64 .xor dst src :: rest) st =
      execStraight rest { setReg64 st dst (getReg64 st dst ^^^ getReg64 st src) with flags := X86_64MemSem.logicFlags (getReg64 st dst ^^^ getReg64 st src) } := by
  change (match execUnifiedInstr st (.aluRR .w64 .xor dst src) with | none => none | some st' => execStraight rest st') = _
  dsimp only [execUnifiedInstr, execMemInstr]; rw [hne]; rfl

private theorem execStraight_or64_rr {dst src : Reg} {rest : List X86MemInstr} {st : MemState} :
    execStraight (.aluRR .w64 .or dst src :: rest) st =
      execStraight rest { setReg64 st dst (getReg64 st dst ||| getReg64 st src) with flags := X86_64MemSem.logicFlags (getReg64 st dst ||| getReg64 st src) } := by
  change (match execUnifiedInstr st (.aluRR .w64 .or dst src) with | none => none | some st' => execStraight rest st') = _
  unfold execUnifiedInstr execMemInstr aluEval; rfl

private theorem ms_in_req8 {rdi : BitVec 64} {readable : List MemRange}
    (hReqNW : rdi.toNat + 512 ≤ 2 ^ 64) (hReqRd : (rdi, 512#64) ∈ readable)
    (d : Nat) (hd : d ≤ 504) :
    inAnyRangeSpanB (rdi + BitVec.ofNat 64 d) 8 readable = true := by
  have h1 : inRangeSpanB (rdi + BitVec.ofNat 64 d) 8 (rdi, 512#64) = true :=
    inRangeSpanB_of_nat (by decide) (by decide) (by decide)
      (by rw [bv64_add_nat_toNat (by omega)]; omega) (by rw [bv64_add_nat_toNat (by omega)]; omega)
  exact inAnyRangeSpanB_of_mem hReqRd h1

/-- Header load (`PC 139..317`) and Steps 3..9 checks (`PC 360..482`) for `mantle_seal_verify`,
    factored into its own top-level theorem to keep `nanoda_bin` stack depth shallow! -/
private theorem ms_header_and_checks_ok {prog retAddr fuel st} {init : MemAbiInitState}
    (c : MsCfg prog) (hf : 9800 ≤ fuel)
    (hReqNW : init.rdi.toNat + 512 ≤ 2 ^ 64) (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 512#64) ∈ init.readable)
    (hLen : init.rdx = 512#64) (hFlagsLe : init.rcx.toNat ≤ 3)
    (hRdi : st.rdi = init.rdi)
    (hAudSlot : readU64 st.stackMem (init.rsp0 - 64#64) = init.rsi)
    (hEnfZNSlot : readU64 st.stackMem (init.rsp0 - 176#64) = cond ((init.rcx &&& 1#64) == 0#64) 1#64 0#64)
    (hEnfDBSlot : readU64 st.stackMem (init.rsp0 - 168#64) = cond ((init.rcx &&& 2#64) == 0#64) 1#64 0#64)
    (hRbp : st.rbp = init.rsp0 - 48#64) (hRsp : st.rsp = init.rsp0 - 208#64)
    (hRsp0 : st.rsp0 = init.rsp0) (hAlloc : st.stackAlloc = 208)
    (hStk : st.stack = []) (hDirty : st.rspDirty = false) (hFault : st.fault = false)
    (hMem : st.mem = init.mem0) (hRd : st.readable = init.readable) (hWr : st.writable = [(init.rsi, 32#64)])
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hSaved : SavedRegs6 init.rsp0 st.stackMem init) :
    let inp := mantleSealInputOfMem init.mem0 init.rdi init.rdx init.rcx
    ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 139 retAddr st = some post ∧
      post.rax = BitVec.ofInt 64 (evalMantleSeal inp) ∧
      readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
  intro inp
  have hRspGe : 208 ≤ init.rsp0.toNat := hRdDisj.1
  have hIn8 : ∀ d, d ≤ 504 → inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 d) 8 init.readable = true :=
    ms_in_req8 hReqNW hReqRd
  have hIn8_0 : inAnyRangeSpanB init.rdi 8 init.readable = true := by
    have := hIn8 0 (by decide); rwa [BitVec.add_zero] at this
  let wBA := readU64 init.mem0 (init.rdi + 0#64)
  let wBB := readU64 init.mem0 (init.rdi + 8#64)
  let wA0 := readU64 init.mem0 (init.rdi + 16#64)
  let wA1 := readU64 init.mem0 (init.rdi + 24#64)
  let wA2 := readU64 init.mem0 (init.rdi + 32#64)
  let wA3 := readU64 init.mem0 (init.rdi + 40#64)
  let wB0 := readU64 init.mem0 (init.rdi + 48#64)
  let wB1 := readU64 init.mem0 (init.rdi + 56#64)
  let wB2 := readU64 init.mem0 (init.rdi + 64#64)
  let wB3 := readU64 init.mem0 (init.rdi + 72#64)
  let wPcr := readU64 init.mem0 (init.rdi + 80#64)
  let wNix := readU64 init.mem0 (init.rdi + 88#64)
  let wSym := readU64 init.mem0 (init.rdi + 96#64)
  let wSig := readU64 init.mem0 (init.rdi + 104#64)
  let wRs0 := readU64 init.mem0 (init.rdi + 112#64)
  let wRs1 := readU64 init.mem0 (init.rdi + 120#64)
  have hS139 : ∃ s1, execStraight ms_bb_139 st = some s1 ∧
      s1.rdi = init.rdi ∧ s1.r9 = wBA ∧ s1.r8 = wBB ∧ s1.r13 = wA0 ∧
      s1.r10 = wB0 ∧ s1.rsi = wB1 ∧ s1.r12 = wB2 ∧ s1.r15 = wSym ∧ s1.rax = wRs1 ∧
      s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 208#64 ∧ s1.rsp0 = init.rsp0 ∧
      s1.stackAlloc = 208 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
      s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s1.stackMem init ∧
      readU64 s1.stackMem (init.rsp0 - 64#64) = init.rsi ∧
      readU64 s1.stackMem (init.rsp0 - 176#64) = cond ((init.rcx &&& 1#64) == 0#64) 1#64 0#64 ∧
      readU64 s1.stackMem (init.rsp0 - 168#64) = cond ((init.rcx &&& 2#64) == 0#64) 1#64 0#64 ∧
      readU64 s1.stackMem (init.rsp0 - 120#64) = wA1 ∧
      readU64 s1.stackMem (init.rsp0 - 128#64) = wA2 ∧
      readU64 s1.stackMem (init.rsp0 - 136#64) = wA3 ∧
      readU64 s1.stackMem (init.rsp0 - 80#64)  = wB3 ∧
      readU64 s1.stackMem (init.rsp0 - 96#64)  = wPcr ∧
      readU64 s1.stackMem (init.rsp0 - 88#64)  = wNix ∧
      readU64 s1.stackMem (init.rsp0 - 144#64) = wSig ∧
      readU64 s1.stackMem (init.rsp0 - 160#64) = wRs0 := by
    unfold ms_bb_139
    rw [execStraight_load64_caller (a := init.rdi) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) hIn8_0]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 8#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 8 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 16#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 16 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 24#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 24 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 32#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 32 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 40#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 40 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 48#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 48 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 56#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 56 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 64#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 64 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 72#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 72 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 80)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) from rfl, ms_neg_disp _ 32 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 80#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 80 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 96)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffd0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 48) from rfl, ms_neg_disp _ 48 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 88#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 88 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 88)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffd8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 40) from rfl, ms_neg_disp _ 40 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 96#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 96 (by decide))]; dsimp only [setReg64]
    rw [execStraight_load64_caller (a := init.rdi + 104#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 104 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 144)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffffa0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 96) from rfl, ms_neg_disp _ 96 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 112#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 112 (by decide))]; dsimp only [setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 160)
      (by simp [evalMemAddr, getReg64, hRbp, show (0xffffffffffffff90#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 112) from rfl, ms_neg_disp _ 112 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hRsp) (by exact hRsp0) (by exact hAlloc) (by exact hWr)]; dsimp only [getReg64]
    rw [execStraight_load64_caller (a := init.rdi + 120#64) (by simp [evalMemAddr, getReg64, hRdi]) (by exact hRd) (hIn8 120 (by decide)),
        execStraight_nil]; dsimp only [setReg64]
    rw [hMem]
    have hBAEq : readU64 init.mem0 init.rdi = wBA := by dsimp only [wBA]; rw [BitVec.add_zero]
    refine ⟨_, rfl, hRdi, hBAEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRbp, hRsp, hRsp0, hAlloc, hStk, hDirty, hFault, rfl, hRd, hWr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((((((hSaved.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hAudSlot
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hEnfZNSlot
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hEnfDBSlot
    all_goals (
      repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega))
  obtain ⟨s1, hE139, h1di, h1BA, h1BB, h1A0, h1B0, h1B1, h1B2, h1Sym, h1Rs1,
          h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr, h1Sav,
          h1Aud, h1ZN, h1DB, h1A1, h1A2, h1A3, h1B3, h1Pcr, h1Nix, h1Sig, h1Rs0⟩ := hS139
  apply execUnifiedLoop_via_block c.h139 hE139 (by simp [ms_bb_139]; omega)
  let ctDiff : BitVec 64 := ((wA0 ^^^ wB0) ||| (wA1 ^^^ wB1)) ||| ((wA2 ^^^ wB2) ||| (wA3 ^^^ wB3))
  let bBANz : Bool := !(wBA == 0#64)
  let bBBNz : Bool := !(wBB == 0#64)
  have hS234 : ∃ s2, execStraight ms_bb_234 s1 = some s2 ∧
      s2.rdi = init.rdi ∧ s2.r9 = wBA ∧ s2.r8 = wBB ∧ s2.r15 = wSym ∧
      s2.r13 = cond bBANz 1#64 0#64 ∧ s2.rsi = cond bBBNz 1#64 0#64 ∧
      s2.rbp = init.rsp0 - 48#64 ∧ s2.rsp = init.rsp0 - 208#64 ∧ s2.rsp0 = init.rsp0 ∧
      s2.stackAlloc = 208 ∧ s2.stack = [] ∧ s2.rspDirty = false ∧ s2.fault = false ∧
      s2.mem = init.mem0 ∧ s2.readable = init.readable ∧ s2.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s2.stackMem init ∧
      readU64 s2.stackMem (init.rsp0 - 64#64) = init.rsi ∧
      readU64 s2.stackMem (init.rsp0 - 176#64) = cond ((init.rcx &&& 1#64) == 0#64) 1#64 0#64 ∧
      readU64 s2.stackMem (init.rsp0 - 168#64) = cond ((init.rcx &&& 2#64) == 0#64) 1#64 0#64 ∧
      readU64 s2.stackMem (init.rsp0 - 80#64) = ctDiff ∧
      readU64 s2.stackMem (init.rsp0 - 96#64) = wPcr ∧
      readU64 s2.stackMem (init.rsp0 - 88#64) = wNix ∧
      readU64 s2.stackMem (init.rsp0 - 144#64) = wSig ∧
      readU64 s2.stackMem (init.rsp0 - 160#64) = wRs0 ∧
      readU64 s2.stackMem (init.rsp0 - 152#64) = wRs1 := by
    unfold ms_bb_234
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_xor64_rr rfl]; dsimp only [getReg64, setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 72)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 24) from rfl, ms_neg_disp _ 24 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 120)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 72) from rfl, ms_neg_disp _ 72 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [h1A1]
    rw [execStraight_xor64_rr rfl]; dsimp only [getReg64, setReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 128)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 80) from rfl, ms_neg_disp _ 80 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [h1A2]
    rw [execStraight_xor64_rr rfl]; dsimp only [getReg64, setReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 136)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffa8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 88) from rfl, ms_neg_disp _ 88 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [h1A3]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 80)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) from rfl, ms_neg_disp _ 32 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [h1B3]
    rw [execStraight_xor64_rr rfl]; dsimp only [getReg64, setReg64]
    rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 72)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 24) from rfl, ms_neg_disp _ 24 (by decide)])
      (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]
    rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
    rw [execStraight_or64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_or64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_mov64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_or64_rr]; dsimp only [getReg64, setReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 80)
      (by simp [evalMemAddr, getReg64, h1bp, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) from rfl, ms_neg_disp _ 32 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr)]; dsimp only [getReg64]
    simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, getReg8, setReg8, aluEval,
      bv64_subFlags_eq_ne, bv64_setcc_movzx_lo,
      h1di, h1BA, h1BB, h1A0, h1B0, h1B1, h1B2, h1Sym, h1Rs1, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((h1Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1Aud
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1ZN
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1DB
    · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1Pcr
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1Nix
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1Sig
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1Rs0
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s2, hE234, h2di, h2BA, h2BB, h2Sym, h2r13, h2si, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr,
          h2Sav, h2Aud, h2ZN, h2DB, h2Diff, h2Pcr, h2Nix, h2Sig, h2Rs0, h2Rs1⟩ := hS234
  apply execUnifiedLoop_via_block c.h234 hE234 (by simp [ms_bb_139, ms_bb_234]; omega)
  let bSkipDB : Bool := !((init.rcx &&& 2#64) == 0#64)
  let bBNe : Bool := !(wBA == wBB)
  let bBldOk : Bool := bBANz && (bSkipDB || (bBBNz && bBNe))
  have hS317 : ∃ s3, execStraight ms_bb_317 s2 = some s3 ∧
      s3.rdi = init.rdi ∧ s3.r15 = wSym ∧ s3.r8 = cond bSkipDB 1#64 0#64 ∧
      evalCond .e s3.flags = some (!bBldOk) ∧
      s3.rbp = init.rsp0 - 48#64 ∧ s3.rsp = init.rsp0 - 208#64 ∧ s3.rsp0 = init.rsp0 ∧
      s3.stackAlloc = 208 ∧ s3.stack = [] ∧ s3.rspDirty = false ∧ s3.fault = false ∧
      s3.mem = init.mem0 ∧ s3.readable = init.readable ∧ s3.writable = [(init.rsi, 32#64)] ∧
      s3.stackMem = s2.stackMem := by
    have hD120 : (init.rsp0 - 48#64) + 0xffffffffffffff88#64 = init.rsp0 - 168#64 := by
      rw [show (0xffffffffffffff88#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 120) from rfl, ms_neg_disp _ 120 (by decide)]
    unfold ms_bb_317 execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, getReg32, setReg32, getReg8, setReg8, aluEval,
      h2di, h2BA, h2BB, h2Sym, h2r13, h2si, h2bp, h2sp, h2sp0, h2al, h2sk, h2d, h2f, h2m, h2rd, h2wr, hD120,
      readMem64Checked_stack_of (k := 168) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
      h2DB, bv64_subFlags_eq_ne, bv64_subFlags_eq_e, bv64_setcc_movzx_lo,
      bv64_extract32_and_cond, bv64_extract32_or_cond, bv64_cond_eq_zero]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [bBldOk, bSkipDB, bBANz, bBBNz, bBNe]
    cases (wBA == 0#64) <;> cases ((init.rcx &&& 2#64) == 0#64) <;> cases (wBB == 0#64) <;> cases (wBA == wBB) <;> rfl
  obtain ⟨s3, hE317, h3di, h3Sym, h3r8, h3fl, h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3m, h3rd, h3wr, h3sm⟩ := hS317
  apply execUnifiedLoop_via_block c.h317 hE317 (by simp [ms_bb_139, ms_bb_234, ms_bb_317]; omega)
  rw [show fuel - ms_bb_139.length - ms_bb_234.length - ms_bb_317.length = (fuel - 62) + 1
        by simp [ms_bb_139, ms_bb_234, ms_bb_317]; omega]
  -- Unfold `evalMantleSeal inp` past Checks 1 & 2 (`req_len = 512`, `flags ≤ 3`)
  have hReq512 : inp.req_len = 512 := by
    unfold inp mantleSealInputOfMem; dsimp only; rw [hLen]; rfl
  have hFlg3 : inp.flags ≤ 3 := hFlagsLe
  unfold evalMantleSeal; rw [if_pos hReq512, if_pos hFlg3]
  have hSkipDBIff : bSkipDB = true ↔ (inp.flags &&& 2) ≠ 0 := by
    dsimp only [bSkipDB, inp, mantleSealInputOfMem]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · intro h he; exact h (congrArg UInt64.toBitVec he)
    · intro h he; exact h (UInt64.eq_of_toBitVec_eq he)
  have hBldIff : bBldOk = true ↔
      inp.builder_a ≠ 0 ∧ ((inp.flags &&& 2) ≠ 0 ∨ (inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b)) := by
    have h1 : bBANz = true ↔ inp.builder_a ≠ 0 := by
      dsimp only [bBANz, inp, mantleSealInputOfMem]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨fun h he => h (congrArg UInt64.toBitVec he), fun h he => h (UInt64.eq_of_toBitVec_eq he)⟩
    have h2 : bBBNz = true ↔ inp.builder_b ≠ 0 := by
      dsimp only [bBBNz, inp, mantleSealInputOfMem]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨fun h he => h (congrArg UInt64.toBitVec he), fun h he => h (UInt64.eq_of_toBitVec_eq he)⟩
    have h3 : bBNe = true ↔ inp.builder_a ≠ inp.builder_b := by
      dsimp only [bBNe, inp, mantleSealInputOfMem]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨fun h he => h (congrArg UInt64.toBitVec he), fun h he => h (UInt64.eq_of_toBitVec_eq he)⟩
    simp only [bBldOk, Bool.and_eq_true, Bool.or_eq_true, h1, h2, h3, hSkipDBIff]
  -- Helper for reading any stack slot on `s3.stackMem (= s2.stackMem)`
  by_cases hBld : inp.builder_a ≠ 0 ∧ ((inp.flags &&& 2) ≠ 0 ∨ (inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b))
  · rw [if_pos hBld, execUnifiedLoop_jcc_false c.h360 (by rw [h3fl, hBldIff.mpr hBld]; rfl)]
    -- Check 4: `(flags & 2 ≠ 0) ∨ ctDigestDiff nar_a nar_b = 0` (`ms_bb_366`)
    let bDigOk : Bool := bSkipDB || (ctDiff == 0#64)
    have hS366 : ∃ s4, execStraight ms_bb_366 s3 = some s4 ∧
        s4.rdi = init.rdi ∧ s4.r15 = wSym ∧ evalCond .e s4.flags = some (!bDigOk) ∧
        s4.rbp = init.rsp0 - 48#64 ∧ s4.rsp = init.rsp0 - 208#64 ∧ s4.rsp0 = init.rsp0 ∧
        s4.stackAlloc = 208 ∧ s4.stack = [] ∧ s4.rspDirty = false ∧ s4.fault = false ∧
        s4.mem = init.mem0 ∧ s4.readable = init.readable ∧ s4.writable = [(init.rsi, 32#64)] ∧
        s4.stackMem = s2.stackMem := by
      have hD32 : (init.rsp0 - 48#64) + 0xffffffffffffffe0#64 = init.rsp0 - 80#64 := by
        rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) from rfl, ms_neg_disp _ 32 (by decide)]
      unfold ms_bb_366 execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, getReg32, setReg32, getReg8, setReg8, aluEval,
        h3di, h3Sym, h3r8, h3bp, h3sp, h3sp0, h3al, h3sk, h3d, h3f, h3m, h3rd, h3wr, h3sm, hD32,
        readMem64Checked_stack_of (k := 80) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
        h2Diff, bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bv64_extract32_or_cond]
      refine ⟨_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [bDigOk]; cases bSkipDB <;> cases (ctDiff == 0#64) <;> rfl
    obtain ⟨s4, hE366, h4di, h4Sym, h4fl, h4bp, h4sp, h4sp0, h4al, h4sk, h4d, h4f, h4m, h4rd, h4wr, h4sm⟩ := hS366
    apply execUnifiedLoop_via_block c.h366 hE366 (by simp [ms_bb_366]; omega)
    rw [show fuel - 62 - ms_bb_366.length = (fuel - 69) + 1 by simp [ms_bb_366]; omega]
    have hDigIff : bDigOk = true ↔ (inp.flags &&& 2) ≠ 0 ∨ ctDigestDiff inp.nar_a inp.nar_b = 0 := by
      have hc : (ctDiff == 0#64) = true ↔ ctDigestDiff inp.nar_a inp.nar_b = 0 := by
        simp only [beq_iff_eq, ctDigestDiff, inp, mantleSealInputOfMem]
        exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => congrArg UInt64.toBitVec h⟩
      simp only [bDigOk, Bool.or_eq_true, hSkipDBIff, hc]
    by_cases hDig : (inp.flags &&& 2) ≠ 0 ∨ ctDigestDiff inp.nar_a inp.nar_b = 0
    · rw [if_pos hDig, execUnifiedLoop_jcc_false c.h387 (by rw [h4fl, hDigIff.mpr hDig]; rfl)]
      -- Check 5: `uki_pcr_verified = 1` (`ms_bb_393`)
      have hD48 : (init.rsp0 - 48#64) + 0xffffffffffffffd0#64 = init.rsp0 - 96#64 := by
        rw [show (0xffffffffffffffd0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 48) from rfl, ms_neg_disp _ 48 (by decide)]
      apply execUnifiedLoop_via_block c.h393 (st' := { s4 with flags := X86_64MemSem.subFlags wPcr 1#64 })
        (by unfold ms_bb_393
            rw [execStraight_cmp64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 96)
              (by simp [evalMemAddr, getReg64, h4bp, hD48]) (by decide) (by decide)
              (by rw [h4rd]; exact hRdDisj) (by rw [h4wr]; exact hWrDisj) (by decide) hRspGe h4sp h4sp0 h4al,
              execStraight_nil, show readU64 s4.stackMem (init.rsp0 - 96#64) = wPcr by rw [h4sm, h2Pcr]])
        (by simp [ms_bb_393]; omega)
      rw [show fuel - 69 - ms_bb_393.length = (fuel - 71) + 1 by simp [ms_bb_393]; omega]
      have hPcrIff : wPcr = 1#64 ↔ inp.uki_pcr_verified = 1 := by
        unfold inp mantleSealInputOfMem; exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => congrArg UInt64.toBitVec h⟩
      by_cases hPcr : inp.uki_pcr_verified = 1
      · rw [if_pos hPcr, execUnifiedLoop_jcc_false c.h398 (by dsimp only; rw [hPcrIff.mpr hPcr]; rfl)]
        -- Check 6: `(flags & 1 ≠ 0) ∨ closure_has_nix_binary = 0` (`PC 404..422`)
        have hFrom422 : ∀ (f6 : Nat) (s6 : MemState), 9700 ≤ f6 →
            s6.rdi = init.rdi → s6.r15 = wSym →
            s6.rbp = init.rsp0 - 48#64 → s6.rsp = init.rsp0 - 208#64 → s6.rsp0 = init.rsp0 →
            s6.stackAlloc = 208 → s6.stack = [] → s6.rspDirty = false → s6.fault = false →
            s6.mem = init.mem0 → s6.readable = init.readable → s6.writable = [(init.rsi, 32#64)] →
            s6.stackMem = s2.stackMem →
            ∃ post : MemAbiPostState,
              execUnifiedLoop f6 prog 422 retAddr s6 = some post ∧
              post.rax = BitVec.ofInt 64 (
                if inp.symlink_bytes.length ≤ 384 then
                  if inp.sig_verified = 1 then
                    if (inp.reserved0 ||| inp.reserved1) = 0 then
                      if inp.symlink_bytes.length = 0 then 0
                      else if scanSymlink inp.symlink_bytes = 0 then
                        if inp.symlink_bytes.length = 9 then
                          if ctBytesDiff inp.symlink_bytes devNullBytes = 0 then 0 else -11
                        else if inp.symlink_bytes.length ≥ 12 then
                          if ctBytesDiff (inp.symlink_bytes.take 11) nixStorePrefixBytes = 0 then
                            if storeEntryStartOk inp.symlink_bytes = true then 0 else -11
                          else -11
                        else -11
                      else scanSymlink inp.symlink_bytes
                    else -8
                  else -7
                else -6) ∧
              readU64 post.mem init.rsi = post.rax ∧
              post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
              post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
              post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
              post.rsp = init.rsp0 + 8#64 ∧ post.retPc = retAddr := by
          intro f6 s6 hf6 h6di h6Sym h6bp h6sp h6sp0 h6al h6sk h6d h6f h6m h6rd h6wr h6sm
          have hSymLenEq : inp.symlink_bytes.length = min wSym.toNat 385 := by
            unfold inp mantleSealInputOfMem; dsimp only
            have hL : ∀ (s n : Nat), (FleetStoreWorldRefineProof.readMemBytesFrom init.mem0 (init.rdi + 128#64) s n).length = n := by
              intro s n; induction n generalizing s with
              | zero => rfl
              | succ n ih => simp [FleetStoreWorldRefineProof.readMemBytesFrom, ih]
            exact hL 0 (min wSym.toNat 385)
          apply execUnifiedLoop_via_block c.h422 (st' := { s6 with flags := X86_64MemSem.subFlags wSym 0x180#64 })
            (by unfold ms_bb_422 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h6Sym]; rfl)
            (by simp [ms_bb_422]; omega)
          rw [show f6 - ms_bb_422.length = (f6 - 2) + 1 by simp [ms_bb_422]; omega]
          by_cases hSymLe : wSym.toNat ≤ 384
          · have hSymLe' : inp.symlink_bytes.length ≤ 384 := by rw [hSymLenEq]; omega
            rw [if_pos hSymLe', execUnifiedLoop_jcc_false c.h429 (by rw [bv64_subFlags_eq_a]; simp [BitVec.ule]; omega)]
            -- Check 8: `sig_verified = 1` (`ms_bb_435`)
            have hD96 : (init.rsp0 - 48#64) + 0xffffffffffffffa0#64 = init.rsp0 - 144#64 := by
              rw [show (0xffffffffffffffa0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 96) from rfl, ms_neg_disp _ 96 (by decide)]
            apply execUnifiedLoop_via_block c.h435 (st' := { s6 with flags := X86_64MemSem.subFlags wSig 1#64 })
              (by unfold ms_bb_435
                  rw [execStraight_cmp64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 144)
                    (by simp [evalMemAddr, getReg64, h6bp, hD96]) (by decide) (by decide)
                    (by dsimp only; rw [h6rd]; exact hRdDisj) (by dsimp only; rw [h6wr]; exact hWrDisj) (by decide) hRspGe
                    (by exact h6sp) (by exact h6sp0) (by exact h6al),
                    execStraight_nil]; dsimp only
                  rw [show readU64 s6.stackMem (init.rsp0 - 144#64) = wSig by rw [h6sm, h2Sig]])
              (by simp [ms_bb_435]; omega)
            rw [show f6 - 2 - ms_bb_435.length = (f6 - 4) + 1 by simp [ms_bb_435]; omega]
            have hSigIff : wSig = 1#64 ↔ inp.sig_verified = 1 := by
              unfold inp mantleSealInputOfMem; exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => congrArg UInt64.toBitVec h⟩
            by_cases hSig : inp.sig_verified = 1
            · rw [if_pos hSig, execUnifiedLoop_jcc_false c.h440 (by dsimp only; rw [hSigIff.mpr hSig]; rfl)]
              -- Check 9: `(reserved0 ||| reserved1) = 0` (`ms_bb_446`)
              have hS446 : ∃ s7, execStraight ms_bb_446 { s6 with flags := X86_64MemSem.subFlags wSig 1#64 } = some s7 ∧
                  s7.rdi = init.rdi ∧ s7.r15 = wSym ∧
                  s7.flags = X86_64MemSem.subFlags (wRs0 ||| wRs1) 0#64 ∧
                  s7.rbp = init.rsp0 - 48#64 ∧ s7.rsp = init.rsp0 - 208#64 ∧ s7.rsp0 = init.rsp0 ∧
                  s7.stackAlloc = 208 ∧ s7.stack = [] ∧ s7.rspDirty = false ∧ s7.fault = false ∧
                  s7.mem = init.mem0 ∧ s7.readable = init.readable ∧ s7.writable = [(init.rsi, 32#64)] ∧
                  SavedRegs6 init.rsp0 s7.stackMem init ∧
                  readU64 s7.stackMem (init.rsp0 - 64#64) = init.rsi := by
                unfold ms_bb_446
                rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 160)
                  (by simp [evalMemAddr, getReg64, h6bp, show (0xffffffffffffff90#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 112) from rfl, ms_neg_disp _ 112 (by decide)])
                  (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h6sp) (by exact h6sp0) (by exact h6al) (by exact h6rd) (by exact h6wr)]; dsimp only [setReg64]; rw [h6sm, h2Rs0]
                rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 152)
                  (by simp [evalMemAddr, getReg64, h6bp, show (0xffffffffffffff98#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 104) from rfl, ms_neg_disp _ 104 (by decide)])
                  (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide) (by exact h6sp) (by exact h6sp0) (by exact h6al) (by exact h6rd) (by exact h6wr)]; dsimp only [setReg64]; rw [h2Rs1]
                rw [execStraight_or64_rr]; dsimp only [getReg64, setReg64]
                rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 72)
                  (by simp [evalMemAddr, getReg64, h6bp, show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 24) from rfl, ms_neg_disp _ 24 (by decide)])
                  (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h6sp) (by exact h6sp0) (by exact h6al) (by exact h6wr)]; dsimp only [getReg64]
                have hD24 : (init.rsp0 - 48#64) + 0xffffffffffffffe8#64 = init.rsp0 - 72#64 := by
                  rw [show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 24) from rfl, ms_neg_disp _ 24 (by decide)]
                rw [execStraight_cmp64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 72)
                  (by simp [evalMemAddr, getReg64, h6bp, hD24]) (by decide) (by decide)
                  (by dsimp only; rw [h6rd]; exact hRdDisj) (by dsimp only; rw [h6wr]; exact hWrDisj) (by decide) hRspGe
                  (by exact h6sp) (by exact h6sp0) (by exact h6al), execStraight_nil]
                dsimp only
                rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)]
                refine ⟨_, rfl, h6di, h6Sym, rfl, h6bp, h6sp, h6sp0, h6al, h6sk, h6d, h6f, h6m, h6rd, h6wr,
                  (by exact h2Sav.writeSpill (by decide) (by omega) (by decide)),
                  (by rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2Aud)⟩
              obtain ⟨s7, hE446, h7di, h7Sym, h7fl, h7bp, h7sp, h7sp0, h7al, h7sk, h7d, h7f, h7m, h7rd, h7wr, h7Sav, h7Aud⟩ := hS446
              apply execUnifiedLoop_via_block c.h446 hE446 (by simp [ms_bb_446]; omega)
              rw [show f6 - 4 - ms_bb_446.length = (f6 - 10) + 1 by simp [ms_bb_446]; omega]
              have hResIff : (wRs0 ||| wRs1) = 0#64 ↔ (inp.reserved0 ||| inp.reserved1) = 0 := by
                unfold inp mantleSealInputOfMem; exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => congrArg UInt64.toBitVec h⟩
              by_cases hRes0 : (inp.reserved0 ||| inp.reserved1) = 0
              · rw [if_pos hRes0, execUnifiedLoop_jcc_false c.h466 (by rw [h7fl, hResIff.mpr hRes0]; rfl)]
                -- Check 10: `symLen = 0` vs `ms_scan_symlink_ok` (`ms_bb_472`)
                apply execUnifiedLoop_via_block c.h472 (st' := { s7 with flags := X86_64MemSem.subFlags wSym 0#64 })
                  (by unfold ms_bb_472 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h7Sym]; rfl)
                  (by simp [ms_bb_472]; omega)
                rw [show f6 - 10 - ms_bb_472.length = (f6 - 12) + 1 by simp [ms_bb_472]; omega]
                by_cases hSym0 : wSym = 0#64
                · have hLen0 : inp.symlink_bytes.length = 0 := by rw [hSymLenEq, hSym0]; rfl
                  rw [if_pos hLen0, execUnifiedLoop_jcc_true c.h476 (by dsimp only; rw [hSym0]; rfl)]
                  let sE : MemState :=
                    { s7 with r11 := 0#64, rbx := 0#64, r14 := 0#64,
                              flags := { zf := some true, sf := some false, of := some false, cf := some false } }
                  apply execUnifiedLoop_via_block c.h1353 (st' := sE)
                    (by unfold ms_bb_1353 execStraight; rfl) (by simp [ms_bb_1353]; omega)
                  obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1361 (by simp) (f6 - 12 - ms_bb_1353.length) sE
                    (by simp [ms_bb_1353]; omega) hAudNW h7Aud h7bp h7sp h7sp0 h7al h7sk h7d h7f h7rd h7wr hRdDisj hWrDisj h7Sav
                  exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
                · have hSymLo : 1 ≤ wSym.toNat :=
                    Nat.pos_of_ne_zero (fun h => hSym0 (BitVec.eq_of_toNat_eq h))
                  have hLenNe0 : inp.symlink_bytes.length ≠ 0 := by rw [hSymLenEq]; omega
                  rw [if_neg hLenNe0, execUnifiedLoop_jcc_false c.h476 (by dsimp only; rw [bv64_subFlags_eq_e, beq_false_of_ne hSym0])]
                  have hBsEq : inp.symlink_bytes = FleetStoreWorldRefineProof.readMemBytes init.mem0 (init.rdi + 128#64) wSym.toNat := by
                    unfold inp mantleSealInputOfMem; dsimp only; rw [Nat.min_eq_left (Nat.le_trans hSymLe (by decide))]
                  rw [hBsEq]
                  have hSc := ms_scan_symlink_ok c (retAddr := retAddr) (fuel := f6 - 12)
                    (st := { s7 with flags := X86_64MemSem.subFlags wSym 0#64 })
                    (by dsimp only; rw [h7Sym]; omega) hReqNW hAudNW hReqRd h7di
                    (by dsimp only; rw [h7Sym]; exact hSymLo) (by dsimp only; rw [h7Sym]; exact hSymLe)
                    h7Aud h7bp h7sp h7sp0 h7al h7sk h7d h7f h7m h7rd h7wr hRdDisj hWrDisj h7Sav
                  obtain ⟨post, hEx, hax, haud, hRest⟩ := hSc
                  dsimp only at hax; rw [h7Sym] at hax
                  exact ⟨post, hEx, hax, haud, hRest⟩
              · rw [if_neg hRes0]
                have hResNe : (wRs0 ||| wRs1) ≠ 0#64 := fun h => hRes0 (hResIff.mp h)
                rw [execUnifiedLoop_jcc_true c.h466 (by rw [h7fl, bv64_subFlags_eq_ne, beq_false_of_ne hResNe]; rfl)]
                let sE : MemState := { s7 with r11 := 0xfffffffffffffff8#64, rbx := readU64 s7.stackMem (init.rsp0 - 72#64) }
                apply execUnifiedLoop_via_block c.h1363 (st' := sE)
                  (by unfold ms_bb_1363
                      have hD24 : (init.rsp0 - 48#64) + 0xffffffffffffffe8#64 = init.rsp0 - 72#64 := by
                        rw [show (0xffffffffffffffe8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 24) from rfl, ms_neg_disp _ 24 (by decide)]
                      rw [execStraight_mov64_imm]; dsimp only [setReg64]
                      rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 72)
                        (by simp [evalMemAddr, getReg64, h7bp, hD24]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                        (by exact h7sp) (by exact h7sp0) (by exact h7al) (by exact h7rd) (by exact h7wr), execStraight_nil]; rfl)
                  (by simp [ms_bb_1363]; omega)
                obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1374 (by simp) (f6 - 10 - ms_bb_1363.length) sE
                  (by simp [ms_bb_1363]; omega) hAudNW h7Aud h7bp h7sp h7sp0 h7al h7sk h7d h7f h7rd h7wr hRdDisj hWrDisj h7Sav
                exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
            · rw [if_neg hSig]
              have hSigNe : wSig ≠ 1#64 := fun h => hSig (hSigIff.mp h)
              rw [execUnifiedLoop_jcc_true c.h440 (by dsimp only; rw [bv64_subFlags_eq_ne, beq_false_of_ne hSigNe]; rfl)]
              let sE : MemState :=
                { s6 with r11 := 0xfffffffffffffff9#64, rbx := 0#64,
                          flags := { zf := some true, sf := some false, of := some false, cf := some false } }
              apply execUnifiedLoop_via_block c.h1376 (st' := sE)
                (by unfold ms_bb_1376 execStraight; rfl) (by simp [ms_bb_1376]; omega)
              obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1385 (by simp) (f6 - 4 - ms_bb_1376.length) sE
                (by simp [ms_bb_1376]; omega) hAudNW (by dsimp only [sE]; rw [h6sm]; exact h2Aud)
                h6bp h6sp h6sp0 h6al h6sk h6d h6f h6rd h6wr hRdDisj hWrDisj (by dsimp only [sE]; rw [h6sm]; exact h2Sav)
              exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
          · have hSymGt' : ¬(inp.symlink_bytes.length ≤ 384) := by rw [hSymLenEq]; omega
            rw [if_neg hSymGt', execUnifiedLoop_jcc_true c.h429 (by rw [bv64_subFlags_eq_a]; simp [BitVec.ule]; omega)]
            let sE : MemState := { s6 with r11 := 0xfffffffffffffffa#64, rbx := s6.r15, flags := X86_64MemSem.subFlags wSym 0x180#64 }
            apply execUnifiedLoop_via_block c.h1387 (st' := sE)
              (by unfold ms_bb_1387 execStraight; rfl) (by simp [ms_bb_1387]; omega)
            obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1397 (by simp) (f6 - 2 - ms_bb_1387.length) sE
              (by simp [ms_bb_1387]; omega) hAudNW (by dsimp only [sE]; rw [h6sm]; exact h2Aud)
              h6bp h6sp h6sp0 h6al h6sk h6d h6f h6rd h6wr hRdDisj hWrDisj (by dsimp only [sE]; rw [h6sm]; exact h2Sav)
            exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
        -- Execute Check 6 (`PC 404..422`)
        have hD128 : (init.rsp0 - 48#64) + 0xffffffffffffff80#64 = init.rsp0 - 176#64 := by
          rw [show (0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 128) from rfl, ms_neg_disp _ 128 (by decide)]
        apply execUnifiedLoop_via_block c.h404 (st' := { s4 with flags := X86_64MemSem.subFlags (cond ((init.rcx &&& 1#64) == 0#64) 1#64 0#64) 0#64 })
          (by unfold ms_bb_404
              rw [execStraight_cmp64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 176)
                (by simp [evalMemAddr, getReg64, h4bp, hD128]) (by decide) (by decide)
                (by dsimp only; rw [h4rd]; exact hRdDisj) (by dsimp only; rw [h4wr]; exact hWrDisj) (by decide) hRspGe
                (by exact h4sp) (by exact h4sp0) (by exact h4al), execStraight_nil]; dsimp only
              rw [show readU64 s4.stackMem (init.rsp0 - 176#64) = cond ((init.rcx &&& 1#64) == 0#64) 1#64 0#64 by rw [h4sm, h2ZN]])
          (by simp [ms_bb_404]; omega)
        rw [show fuel - 71 - ms_bb_404.length = (fuel - 73) + 1 by simp [ms_bb_404]; omega]
        by_cases hZN : (init.rcx &&& 1#64) = 0#64
        · rw [execUnifiedLoop_jcc_false c.h409 (by dsimp only; rw [hZN]; rfl)]
          have hD40 : (init.rsp0 - 48#64) + 0xffffffffffffffd8#64 = init.rsp0 - 88#64 := by
            rw [show (0xffffffffffffffd8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 40) from rfl, ms_neg_disp _ 40 (by decide)]
          apply execUnifiedLoop_via_block c.h411 (st' := { s4 with flags := X86_64MemSem.subFlags wNix 0#64 })
            (by unfold ms_bb_411
                rw [execStraight_cmp64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 88)
                  (by simp [evalMemAddr, getReg64, h4bp, hD40]) (by decide) (by decide)
                  (by dsimp only; rw [h4rd]; exact hRdDisj) (by dsimp only; rw [h4wr]; exact hWrDisj) (by decide) hRspGe
                  (by exact h4sp) (by exact h4sp0) (by exact h4al), execStraight_nil]; dsimp only
                rw [show readU64 s4.stackMem (init.rsp0 - 88#64) = wNix by rw [h4sm, h2Nix]])
            (by simp [ms_bb_411]; omega)
          rw [show fuel - 73 - ms_bb_411.length = (fuel - 75) + 1 by simp [ms_bb_411]; omega]
          have hNixIff : wNix = 0#64 ↔ inp.closure_has_nix_binary = 0 := by
            unfold inp mantleSealInputOfMem; exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => congrArg UInt64.toBitVec h⟩
          by_cases hNix0 : inp.closure_has_nix_binary = 0
          · rw [if_pos (Or.inr hNix0), execUnifiedLoop_jcc_false c.h416 (by dsimp only; rw [hNixIff.mpr hNix0]; rfl)]
            exact hFrom422 (fuel - 75) _ (by omega) h4di h4Sym h4bp h4sp h4sp0 h4al h4sk h4d h4f h4m h4rd h4wr h4sm
          · have hNotZN : ¬((inp.flags &&& 1) ≠ 0 ∨ inp.closure_has_nix_binary = 0) := by
              rintro (hf1 | h0)
              · exact hf1 (UInt64.eq_of_toBitVec_eq hZN)
              · exact hNix0 h0
            have hNixNe : wNix ≠ 0#64 := fun h => hNix0 (hNixIff.mp h)
            rw [if_neg hNotZN, execUnifiedLoop_jcc_true c.h416 (by dsimp only; rw [bv64_subFlags_eq_ne, beq_false_of_ne hNixNe]; rfl)]
            let sE : MemState := { s4 with r11 := 0xfffffffffffffffb#64, rbx := wNix, flags := X86_64MemSem.subFlags wNix 0#64 }
            apply execUnifiedLoop_via_block c.h1399 (st' := sE)
              (by unfold ms_bb_1399
                  rw [execStraight_mov64_imm]; dsimp only [setReg64]
                  rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 88)
                    (by simp [evalMemAddr, getReg64, h4bp, hD40]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                    (by exact h4sp) (by exact h4sp0) (by exact h4al) (by exact h4rd) (by exact h4wr), execStraight_nil]; dsimp only [setReg64]
                  rw [show readU64 s4.stackMem (init.rsp0 - 88#64) = wNix by rw [h4sm, h2Nix]])
              (by simp [ms_bb_1399]; omega)
            obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1410 (by simp) (fuel - 75 - ms_bb_1399.length) sE
              (by simp [ms_bb_1399]; omega) hAudNW (by dsimp only [sE]; rw [h4sm]; exact h2Aud)
              h4bp h4sp h4sp0 h4al h4sk h4d h4f h4rd h4wr hRdDisj hWrDisj (by dsimp only [sE]; rw [h4sm]; exact h2Sav)
            exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
        · have hFlg1Ne : (inp.flags &&& 1) ≠ 0 := fun h => hZN (congrArg UInt64.toBitVec h)
          rw [if_pos (Or.inl hFlg1Ne),
              execUnifiedLoop_jcc_true c.h409 (by dsimp only; rw [beq_false_of_ne hZN]; rfl)]
          exact hFrom422 (fuel - 73) _ (by omega) h4di h4Sym h4bp h4sp h4sp0 h4al h4sk h4d h4f h4m h4rd h4wr h4sm
      · rw [if_neg hPcr]
        have hPcrNe : wPcr ≠ 1#64 := fun h => hPcr (hPcrIff.mp h)
        rw [execUnifiedLoop_jcc_true c.h398 (by dsimp only; rw [bv64_subFlags_eq_ne, beq_false_of_ne hPcrNe]; rfl)]
        let sE : MemState := { s4 with r11 := 0xfffffffffffffffc#64, rbx := wPcr, flags := X86_64MemSem.subFlags wPcr 1#64 }
        apply execUnifiedLoop_via_block c.h1412 (st' := sE)
          (by unfold ms_bb_1412
              rw [execStraight_mov64_imm]; dsimp only [setReg64]
              rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 96)
                (by simp [evalMemAddr, getReg64, h4bp, hD48]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                (by exact h4sp) (by exact h4sp0) (by exact h4al) (by exact h4rd) (by exact h4wr), execStraight_nil]; dsimp only [setReg64]
              rw [show readU64 s4.stackMem (init.rsp0 - 96#64) = wPcr by rw [h4sm, h2Pcr]])
          (by simp [ms_bb_1412]; omega)
        obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1423 (by simp) (fuel - 71 - ms_bb_1412.length) sE
          (by simp [ms_bb_1412]; omega) hAudNW (by dsimp only [sE]; rw [h4sm]; exact h2Aud)
          h4bp h4sp h4sp0 h4al h4sk h4d h4f h4rd h4wr hRdDisj hWrDisj (by dsimp only [sE]; rw [h4sm]; exact h2Sav)
        exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
    · rw [if_neg hDig]
      have hDigF : bDigOk = false := Bool.eq_false_iff.mpr (fun h => hDig (hDigIff.mp h))
      rw [execUnifiedLoop_jcc_true c.h387 (by rw [h4fl, hDigF]; rfl)]
      have hD32 : (init.rsp0 - 48#64) + 0xffffffffffffffe0#64 = init.rsp0 - 80#64 := by
        rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) from rfl, ms_neg_disp _ 32 (by decide)]
      let sE : MemState := { s4 with r11 := 0xfffffffffffffffd#64, rbx := ctDiff }
      apply execUnifiedLoop_via_block c.h1425 (st' := sE)
        (by unfold ms_bb_1425
            rw [execStraight_mov64_imm]; dsimp only [setReg64]
            rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 80)
              (by simp [evalMemAddr, getReg64, h4bp, hD32]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
              (by exact h4sp) (by exact h4sp0) (by exact h4al) (by exact h4rd) (by exact h4wr), execStraight_nil]; dsimp only [setReg64]
            rw [show readU64 s4.stackMem (init.rsp0 - 80#64) = ctDiff by rw [h4sm, h2Diff]])
        (by simp [ms_bb_1425]; omega)
      obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1436 (by simp) (fuel - 69 - ms_bb_1425.length) sE
        (by simp [ms_bb_1425]; omega) hAudNW (by dsimp only [sE]; rw [h4sm]; exact h2Aud)
        h4bp h4sp h4sp0 h4al h4sk h4d h4f h4rd h4wr hRdDisj hWrDisj (by dsimp only [sE]; rw [h4sm]; exact h2Sav)
      exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
  · rw [if_neg hBld]
    have hBldF : bBldOk = false := Bool.eq_false_iff.mpr (fun h => hBld (hBldIff.mp h))
    rw [execUnifiedLoop_jcc_true c.h360 (by rw [h3fl, hBldF]; rfl)]
    let sE : MemState :=
      { s3 with r11 := 0xfffffffffffffffe#64, rbx := 0#64,
                flags := { zf := some true, sf := some false, of := some false, cf := some false } }
    apply execUnifiedLoop_via_block c.h1438 (st' := sE)
      (by unfold ms_bb_1438 execStraight; rfl) (by simp [ms_bb_1438]; omega)
    obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1447 (by simp) (fuel - 62 - ms_bb_1438.length) sE
      (by simp [ms_bb_1438]; omega) hAudNW (by dsimp only [sE]; rw [h3sm]; exact h2Aud)
      h3bp h3sp h3sp0 h3al h3sk h3d h3f h3rd h3wr hRdDisj hWrDisj (by dsimp only [sE]; rw [h3sm]; exact h2Sav)
    exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩

/-- **Universal x86-64 Machine-Byte Refinement for `mantle_seal_verify` (`mantle_seal_verify_x86_refines_model`)**:
    For ALL arbitrary 512-byte Mantle Seal descriptors in `init.mem0` at `[init.rdi, init.rdi + 512)`,
    ALL `reqLen = init.rdx`, ALL `flags = init.rcx`, ALL `stackMem0`, ALL 6 callee-saved GPRs,
    and ANY disjoint 32-byte audit buffer `[init.rsi, init.rsi + 32)`, executing the verbatim
    `1,523 B` `mantleSealX86Bytes` returns the EXACT `BitVec.ofInt 64 (evalMantleSeal inp)`
    (equal to `NobleMemSem.evalMemProgram mantleSealVerifyMemProg`), writes the decision to `audit[0]`,
    preserves ALL caller memory outside `audit[0..32)`, restores all 6 callee-saved GPRs + `rsp`,
    and returns cleanly to `init.retAddr`! -/
theorem mantle_seal_verify_x86_refines_model
    (init : MemAbiInitState) (stackMem0 : Mem)
    (fuel : Nat) (hFuel : 10000 ≤ fuel)
    (hReqNW : init.rdi.toNat + 512 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 512#64) ∈ init.readable)
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)]) :
    let inp := mantleSealInputOfMem init.mem0 init.rdi init.rdx init.rcx
    ∃ post : MemAbiPostState,
      execUnifiedMemAbi mantleSealX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (evalMantleSeal inp) ∧
      post.rax = (NobleMemSem.evalMemProgram mantleSealVerifyMemProg
        [init.rdi, init.rsi, init.rdx, init.rcx] init.mem0).retVal ∧
      readU64 post.mem init.rsi = post.rax ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, 32#64)] ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  intro inp
  obtain ⟨prog, hDec, _, hCfg0⟩ := decode_of_verifyFleetImage fleet_five_images_decode_and_cfg_verified.2.2.2.2
  have c := msCfg_of_check hCfg0
  have hRspGe : 208 ≤ init.rsp0.toNat := hRdDisj.1
  have hAst := (mantle_seal_verify_nssa_refines_model init.rdi init.rsi init.rdx init.rcx init.mem0).1
  have hWrapPost : ∀ {post : MemAbiPostState},
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some post →
      post.rax = BitVec.ofInt 64 (evalMantleSeal inp) → readU64 post.mem init.rsi = post.rax →
      post.rbx = init.rbx0 → post.rbp = init.rbp0 →
      post.r12 = init.r12_0 → post.r13 = init.r13_0 → post.r14 = init.r14_0 → post.r15 = init.r15_0 →
      post.rsp = init.rsp0 + 8#64 → post.retPc = init.retAddr →
      ∃ p : MemAbiPostState,
        execUnifiedMemAbi mantleSealX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some p ∧
        p.rax = BitVec.ofInt 64 (evalMantleSeal inp) ∧
        p.rax = (NobleMemSem.evalMemProgram mantleSealVerifyMemProg [init.rdi, init.rsi, init.rdx, init.rcx] init.mem0).retVal ∧
        readU64 p.mem init.rsi = p.rax ∧
        memFramePreserved init.mem0 p.mem [(init.rsi, 32#64)] ∧
        p.rbx = init.rbx0 ∧ p.rbp = init.rbp0 ∧ p.r12 = init.r12_0 ∧ p.r13 = init.r13_0 ∧
        p.r14 = init.r14_0 ∧ p.r15 = init.r15_0 ∧ p.rsp = init.rsp0 + 8#64 ∧ p.retPc = init.retAddr := by
    intro post hEx hax haud hbx hbp h12 h13 h14 h15 hsp hpc
    have hU : execUnifiedMemAbi mantleSealX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post := by
      unfold execUnifiedMemAbi; rw [hDec]; exact hEx
    exact ⟨post, hU, hax, hax.trans hAst.symm, haud,
      execUnifiedMemAbi_frame_preserved mantleSealX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 post hU,
      hbx, hbp, h12, h13, h14, h15, hsp, hpc⟩
  obtain ⟨sp, hEp0, hpdi, hpsi, hpdx, hpcx, _, _, hpsp0, hpbp, hpsp, hpal, hpsk, hpd, hpf, hpm, hprd, hpwr, hpSaved⟩ :=
    execPrologue6_ok [(init.rsi, 32#64)] stackMem0 init 160 (by decide) hRspGe
  let bFlagsOk : Bool := BitVec.ule init.rcx 3#64
  let bEnfZN : Bool := (init.rcx &&& 1#64) == 0#64
  let bEnfDB : Bool := (init.rcx &&& 2#64) == 0#64
  have hS0 : ∃ s0, execStraight ms_bb_0 (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some s0 ∧
      s0.rdi = init.rdi ∧ s0.rcx = init.rcx ∧ s0.r10 = cond bFlagsOk 1#64 0#64 ∧
      getReg8 s0 (.lo .rax) = cond bEnfDB 1#8 0#8 ∧
      s0.rbp = init.rsp0 - 48#64 ∧ s0.rsp = init.rsp0 - 208#64 ∧ s0.rsp0 = init.rsp0 ∧
      s0.stackAlloc = 208 ∧ s0.stack = [] ∧ s0.rspDirty = false ∧ s0.fault = false ∧
      s0.mem = init.mem0 ∧ s0.readable = init.readable ∧ s0.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s0.stackMem init ∧
      readU64 s0.stackMem (init.rsp0 - 64#64) = init.rsi ∧
      readU64 s0.stackMem (init.rsp0 - 112#64) = init.rdx ∧
      readU64 s0.stackMem (init.rsp0 - 56#64) = init.rcx ∧
      readU64 s0.stackMem (init.rsp0 - 176#64) = cond bEnfZN 1#64 0#64 := by
    have hSp0 : ms_bb_0 = prologue6 (BitVec.ofNat 64 160) ++
        [ .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rsi,
          .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffc0#64 } .rdx,
          .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rcx ] ++
        [ .aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } 3#64,
          .setcc .be (.lo .rax), .movzx8 .r10 (.lo .rax),
          .movRR .w64 .r8 .rcx, .aluRI .w64 .and .r8 1#64,
          .movRR .w64 .r9 .rcx, .aluRI .w64 .and .r9 2#64,
          .aluRI .w64 .cmp .r8 0#64, .setcc .e (.lo .rax), .movzx8 .rax (.lo .rax) ] ++
        [ .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffff80#64 } .rax ] ++
        [ .aluRI .w64 .cmp .r9 0#64, .setcc .e (.lo .rax) ] := rfl
    rw [hSp0, execStraight_append, execStraight_append, execStraight_append, execStraight_append, hEp0]; dsimp only
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 64)
      (by simp [evalMemAddr, getReg64, hpbp, show (0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 16) from rfl, ms_neg_disp _ 16 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hpsp) (by exact hpsp0) (by exact hpal) (by exact hpwr)]; dsimp only [getReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 112)
      (by simp [evalMemAddr, getReg64, hpbp, show (0xffffffffffffffc0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 64) from rfl, ms_neg_disp _ 64 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hpsp) (by exact hpsp0) (by exact hpal) (by exact hpwr)]; dsimp only [getReg64]
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 56)
      (by simp [evalMemAddr, getReg64, hpbp, show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 8) from rfl, ms_neg_disp _ 8 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hpsp) (by exact hpsp0) (by exact hpal) (by exact hpwr), execStraight_nil]; dsimp only [getReg64]
    let sm1 := writeU64 (writeU64 (writeU64 sp.stackMem (init.rsp0 - 64#64) sp.rsi) (init.rsp0 - 112#64) sp.rdx) (init.rsp0 - 56#64) sp.rcx
    have hD8 : (init.rsp0 - 48#64) + 0xfffffffffffffff8#64 = init.rsp0 - 56#64 := by
      rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 8) from rfl, ms_neg_disp _ 8 (by decide)]
    have hP1 : execStraight [ .aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } 3#64,
          .setcc .be (.lo .rax), .movzx8 .r10 (.lo .rax),
          .movRR .w64 .r8 .rcx, .aluRI .w64 .and .r8 1#64,
          .movRR .w64 .r9 .rcx, .aluRI .w64 .and .r9 2#64,
          .aluRI .w64 .cmp .r8 0#64, .setcc .e (.lo .rax), .movzx8 .rax (.lo .rax) ] { sp with stackMem := sm1 } =
        some { sp with stackMem := sm1, r10 := cond bFlagsOk 1#64 0#64, r8 := init.rcx &&& 1#64, r9 := init.rcx &&& 2#64,
                       rax := cond bEnfZN 1#64 0#64, flags := X86_64MemSem.subFlags (init.rcx &&& 1#64) 0#64 } := by
      unfold execStraight
      simp only [execStraight, execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, setReg64, getReg8, setReg8, aluEval,
        hpbp, hpsp, hpsp0, hpal, hprd, hpwr, hpcx, hD8,
        readMem64Checked_stack_of (k := 56) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide),
        show readU64 sm1 (init.rsp0 - 56#64) = init.rcx by
          rw [show readU64 sm1 (init.rsp0 - 56#64) = sp.rcx from readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hpcx],
        bv64_subFlags_eq_be, bv64_subFlags_eq_e, bv64_setcc_movzx_lo, bFlagsOk, bEnfZN]
    rw [hP1]; dsimp only
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 176)
      (by simp [evalMemAddr, getReg64, hpbp, show (0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 128) from rfl, ms_neg_disp _ 128 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact hpsp) (by exact hpsp0) (by exact hpal) (by exact hpwr), execStraight_nil]; dsimp only [getReg64]
    unfold execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, getReg8, setReg8, aluEval,
      bv64_subFlags_eq_e, hpdi, hpcx, hpbp, hpsp, hpsp0, hpal, hpsk, hpd, hpf, hpm, hprd, hpwr, bEnfDB]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · cases bEnfZN <;> cases ((init.rcx &&& 2#64) == 0#64) <;> rfl
    · exact (((hpSaved.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hpsi]
    · repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hpdx]
    · rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega), hpcx]
    · exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s0, hE0, h0di, h0cx, h0r10, h0al8, h0bp, h0sp, h0sp0, h0al, h0sk, h0d, h0f, h0m, h0rd, h0wr,
          h0Sav, h0Aud, h0Len, h0Flg, h0ZN⟩ := hS0
  have hS79 : ∃ s1, execStraight ms_bb_79 s0 = some s1 ∧
      s1.rdi = init.rdi ∧ s1.r10 = cond bFlagsOk 1#64 0#64 ∧
      s1.flags = X86_64MemSem.subFlags init.rdx 0x200#64 ∧
      s1.rbp = init.rsp0 - 48#64 ∧ s1.rsp = init.rsp0 - 208#64 ∧ s1.rsp0 = init.rsp0 ∧
      s1.stackAlloc = 208 ∧ s1.stack = [] ∧ s1.rspDirty = false ∧ s1.fault = false ∧
      s1.mem = init.mem0 ∧ s1.readable = init.readable ∧ s1.writable = [(init.rsi, 32#64)] ∧
      SavedRegs6 init.rsp0 s1.stackMem init ∧
      readU64 s1.stackMem (init.rsp0 - 64#64) = init.rsi ∧
      readU64 s1.stackMem (init.rsp0 - 112#64) = init.rdx ∧
      readU64 s1.stackMem (init.rsp0 - 56#64) = init.rcx ∧
      readU64 s1.stackMem (init.rsp0 - 176#64) = cond bEnfZN 1#64 0#64 ∧
      readU64 s1.stackMem (init.rsp0 - 168#64) = cond bEnfDB 1#64 0#64 := by
    have hSp79 : ms_bb_79 =
        [ .movzx8 .rax (.lo .rax) ] ++
        [ .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffff88#64 } .rax ] ++
        [ .movRR .w64 .r8 .rcx, .aluRI .w64 .and .r8 3#64, .movRR .w64 .r9 .r8, .aluRI .w64 .xor .r9 3#64 ] ++
        [ .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffc8#64 } .r9 ] ++
        [ .movImm .w64 .r11 0xffffffffffffffff#64, .aluRR .w32 .xor .rbx .rbx, .aluRR .w32 .xor .r14 .r14,
          .aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xffffffffffffffc0#64 } 0x200#64 ] := rfl
    rw [hSp79, execStraight_append, execStraight_append, execStraight_append, execStraight_append]
    have hP0 : execStraight [.movzx8 .rax (.lo .rax)] s0 = some { s0 with rax := cond bEnfDB 1#64 0#64 } := by
      unfold execStraight execUnifiedInstr execMemInstr; dsimp only [setReg64]; rw [h0al8]; cases bEnfDB <;> rfl
    rw [hP0]; dsimp only
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 168)
      (by simp [evalMemAddr, getReg64, h0bp, show (0xffffffffffffff88#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 120) from rfl, ms_neg_disp _ 120 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr), execStraight_nil]; dsimp only [getReg64]
    let sm1 := writeU64 s0.stackMem (init.rsp0 - 168#64) (cond bEnfDB 1#64 0#64)
    have hP1 : execStraight [.movRR .w64 .r8 .rcx, .aluRI .w64 .and .r8 3#64, .movRR .w64 .r9 .r8, .aluRI .w64 .xor .r9 3#64]
        { s0 with rax := cond bEnfDB 1#64 0#64, stackMem := sm1 } =
        some { s0 with rax := cond bEnfDB 1#64 0#64, r8 := init.rcx &&& 3#64, r9 := (init.rcx &&& 3#64) ^^^ 3#64,
                       flags := X86_64MemSem.logicFlags ((init.rcx &&& 3#64) ^^^ 3#64), stackMem := sm1 } := by
      unfold execStraight; simp only [execStraight, execUnifiedInstr, execMemInstr, getReg64, setReg64, aluEval, h0cx]
    rw [hP1]; dsimp only
    rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 104)
      (by simp [evalMemAddr, getReg64, h0bp, show (0xffffffffffffffc8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 56) from rfl, ms_neg_disp _ 56 (by decide)])
      (by decide) (by decide) hWrDisj (by decide) (by decide) (by exact h0sp) (by exact h0sp0) (by exact h0al) (by exact h0wr), execStraight_nil]; dsimp only [getReg64]
    have hD64 : (init.rsp0 - 48#64) + 0xffffffffffffffc0#64 = init.rsp0 - 112#64 := by
      rw [show (0xffffffffffffffc0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 64) from rfl, ms_neg_disp _ 64 (by decide)]
    unfold execStraight
    simp only [execStraight, execUnifiedInstr, execMemInstr, X86_64MemSem.regEqb, evalMemAddr, getReg64, setReg64, aluEval,
      h0di, h0r10, h0bp, h0sp, h0sp0, h0al, h0sk, h0d, h0f, h0m, h0rd, h0wr, hD64,
      readMem64Checked_stack_of (k := 112) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)]
    have hRdLen : readU64 (writeU64 sm1 (init.rsp0 - 104#64) ((init.rcx &&& 3#64) ^^^ 3#64)) (init.rsp0 - 112#64) = init.rdx := by
      dsimp only [sm1]; repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h0Len
    rw [hRdLen]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hRdLen, ?_, ?_, ?_⟩
    · exact (h0Sav.writeSpill (by decide) (by omega) (by decide)).writeSpill (by decide) (by omega) (by decide)
    · dsimp only [sm1]; repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h0Aud
    · dsimp only [sm1]; repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h0Flg
    · dsimp only [sm1]; repeat rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h0ZN
    · dsimp only [sm1]; rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact readU64_writeU64_same _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega)
  obtain ⟨s1, hE79, h1di, h1r10, h1fl, h1bp, h1sp, h1sp0, h1al, h1sk, h1d, h1f, h1m, h1rd, h1wr,
          h1Sav, h1Aud, h1Len, h1Flg, h1ZN, h1DB⟩ := hS79
  have hMain : ∃ post : MemAbiPostState,
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack [(init.rsi, 32#64)] stackMem0 init) = some post ∧
      post.rax = BitVec.ofInt 64 (evalMantleSeal inp) ∧ readU64 post.mem init.rsi = post.rax ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧ post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧ post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
    apply execUnifiedLoop_via_block c.h0 hE0 (by simp [ms_bb_0]; omega)
    apply execUnifiedLoop_via_block c.h79 hE79 (by simp [ms_bb_0, ms_bb_79]; omega)
    rw [show fuel - ms_bb_0.length - ms_bb_79.length = (fuel - 36) + 1 by simp [ms_bb_0, ms_bb_79]; omega]
    have hLenIff : init.rdx = 512#64 ↔ inp.req_len = 512 := by
      unfold inp mantleSealInputOfMem; dsimp only
      simpa using (bv64_toInt_eq_small_f (x := init.rdx) (n := 512) (by decide)).symm
    by_cases hLen : init.rdx = 512#64
    · rw [execUnifiedLoop_jcc_false c.h124 (by rw [h1fl, hLen]; rfl)]
      apply execUnifiedLoop_via_block c.h130
        (st' := { s1 with flags := X86_64MemSem.logicFlags (cond bFlagsOk 1#64 0#64 &&& cond bFlagsOk 1#64 0#64) })
        (by unfold ms_bb_130 execStraight execUnifiedInstr execMemInstr; dsimp only [getReg64, aluEval]; rw [h1r10]; rfl)
        (by simp [ms_bb_130]; omega)
      rw [show fuel - 36 - ms_bb_130.length = (fuel - 38) + 1 by simp [ms_bb_130]; omega]
      by_cases hFlg : init.rcx.toNat ≤ 3
      · have hFOk : bFlagsOk = true := by dsimp only [bFlagsOk]; simp [BitVec.ule, hFlg]
        rw [execUnifiedLoop_jcc_false c.h133 (by dsimp only; rw [hFOk]; rfl)]
        exact ms_header_and_checks_ok c (retAddr := init.retAddr) (fuel := fuel - 38)
          (st := { s1 with flags := X86_64MemSem.logicFlags (cond bFlagsOk 1#64 0#64 &&& cond bFlagsOk 1#64 0#64) })
          (by omega) hReqNW hAudNW hReqRd hLen hFlg h1di h1Aud h1ZN h1DB h1bp h1sp h1sp0 h1al h1sk h1d h1f h1m h1rd h1wr hRdDisj hWrDisj h1Sav
      · have hFF : bFlagsOk = false := by dsimp only [bFlagsOk]; simp [BitVec.ule, hFlg]
        rw [execUnifiedLoop_jcc_true c.h133 (by dsimp only; rw [hFF]; rfl)]
        have hEv : evalMantleSeal inp = -12 := by
          unfold evalMantleSeal; rw [if_pos (hLenIff.mp hLen), if_neg (by exact hFlg)]
        rw [hEv]
        have hD8 : (init.rsp0 - 48#64) + 0xfffffffffffffff8#64 = init.rsp0 - 56#64 := by
          rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 8) from rfl, ms_neg_disp _ 8 (by decide)]
        have hD56 : (init.rsp0 - 48#64) + 0xffffffffffffffc8#64 = init.rsp0 - 104#64 := by
          rw [show (0xffffffffffffffc8#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 56) from rfl, ms_neg_disp _ 56 (by decide)]
        let sE : MemState :=
          { s1 with r11 := 0xfffffffffffffff4#64, rbx := init.rcx, rax := 0#64,
                    flags := { zf := some true, sf := some false, of := some false, cf := some false },
                    stackMem := writeU64 s1.stackMem (init.rsp0 - 104#64) 0#64 }
        apply execUnifiedLoop_via_block c.h1449 (st' := sE)
          (by unfold ms_bb_1449
              rw [execStraight_mov64_imm]; dsimp only [setReg64]
              rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 56)
                (by simp [evalMemAddr, getReg64, h1bp, hD8]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
                (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr)]; dsimp only [setReg64]; rw [h1Flg]
              have hXorStep : execStraight
                  [ .aluRR .w32 .xor .rax .rax,
                    .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffc8#64 } .rax ]
                  { s1 with r11 := 0xfffffffffffffff4#64, rbx := init.rcx,
                            flags := X86_64MemSem.logicFlags (cond bFlagsOk 1#64 0#64 &&& cond bFlagsOk 1#64 0#64) } =
                execStraight
                  [ .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffc8#64 } .rax ]
                  { s1 with r11 := 0xfffffffffffffff4#64, rbx := init.rcx, rax := 0#64,
                            flags := { zf := some true, sf := some false, of := some false, cf := some false } } := rfl
              rw [hXorStep]
              rw [execStraight_store64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 104)
                (by simp [evalMemAddr, getReg64, h1bp, hD56]) (by decide) (by decide) hWrDisj (by decide) (by decide)
                (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1wr), execStraight_nil]; rfl)
          (by simp [ms_bb_1449]; omega)
        obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_jmp_ladder_ok c 1466 (by simp) (fuel - 38 - ms_bb_1449.length) sE
          (by simp [ms_bb_1449]; omega) hAudNW
          (by dsimp only [sE]; rw [readU64_writeU64_ms_ne hRspGe (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1Aud)
          h1bp h1sp h1sp0 h1al h1sk h1d h1f h1rd h1wr hRdDisj hWrDisj (h1Sav.writeSpill (by decide) (by omega) (by decide))
        exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
    · rw [execUnifiedLoop_jcc_true c.h124 (by rw [h1fl, bv64_subFlags_eq_ne, beq_false_of_ne hLen]; rfl)]
      have hEv : evalMantleSeal inp = -1 := by unfold evalMantleSeal; rw [if_neg (fun h => hLen (hLenIff.mpr h))]
      rw [hEv]
      have hD64 : (init.rsp0 - 48#64) + 0xffffffffffffffc0#64 = init.rsp0 - 112#64 := by
        rw [show (0xffffffffffffffc0#64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 64) from rfl, ms_neg_disp _ 64 (by decide)]
      let sE : MemState := { s1 with r11 := 0xffffffffffffffff#64, rbx := init.rdx }
      apply execUnifiedLoop_via_block c.h1468 (st' := sE)
        (by unfold ms_bb_1468
            rw [execStraight_mov64_imm]; dsimp only [setReg64]
            rw [execStraight_load64_stack (rsp0 := init.rsp0) (stackBytes := 208) (k := 112)
              (by simp [evalMemAddr, getReg64, h1bp, hD64]) (by decide) (by decide) hRdDisj hWrDisj (by decide) (by decide)
              (by exact h1sp) (by exact h1sp0) (by exact h1al) (by exact h1rd) (by exact h1wr), execStraight_nil]; dsimp only [setReg64]; rw [h1Len])
        (by simp [ms_bb_1468]; omega)
      obtain ⟨post, hEx, hax, haud, hRest⟩ := ms_epilogue_ok c (retAddr := init.retAddr)
        (fuel := fuel - 36 - ms_bb_1468.length) (st := sE) (by simp [ms_bb_1468]; omega)
        hAudNW h1Aud h1bp h1sp h1sp0 h1al h1sk h1d h1f h1rd h1wr hRdDisj hWrDisj h1Sav
      exact ⟨post, hEx, hax, by rw [hax]; exact haud, hRest⟩
  obtain ⟨post, hEx, hax, haud, hbx, hbp, h12, h13, h14, h15, hsp, hpc⟩ := hMain
  exact hWrapPost hEx hax haud hbx hbp h12 h13 h14 h15 hsp hpc

private theorem evalMantleSeal_range (inp : MantleSealInput) :
    evalMantleSeal inp = 0 ∨ evalMantleSeal inp = -1 ∨ evalMantleSeal inp = -2 ∨
    evalMantleSeal inp = -3 ∨ evalMantleSeal inp = -4 ∨ evalMantleSeal inp = -5 ∨
    evalMantleSeal inp = -6 ∨ evalMantleSeal inp = -7 ∨ evalMantleSeal inp = -8 ∨
    evalMantleSeal inp = -9 ∨ evalMantleSeal inp = -10 ∨ evalMantleSeal inp = -11 ∨
    evalMantleSeal inp = -12 := by
  have hScanRng : ∀ (bs : List UInt8) (p : UInt8),
      scanSymlinkLoop bs p = 0 ∨ scanSymlinkLoop bs p = -9 ∨ scanSymlinkLoop bs p = -10 := by
    intro bs; induction bs with
    | nil => intro _; exact Or.inl rfl
    | cons c rest ih =>
      intro p; unfold scanSymlinkLoop
      split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inr rfl)
        · exact ih c
  have hSc := hScanRng inp.symlink_bytes 0
  generalize hV : evalMantleSeal inp = v
  unfold evalMantleSeal at hV
  by_cases h1 : inp.req_len = 512
  · rw [if_pos h1] at hV
    by_cases h2 : inp.flags ≤ 3
    · rw [if_pos h2] at hV
      by_cases h3 : inp.builder_a ≠ 0 ∧ ((inp.flags &&& 2) ≠ 0 ∨ (inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b))
      · rw [if_pos h3] at hV
        by_cases h4 : (inp.flags &&& 2) ≠ 0 ∨ ctDigestDiff inp.nar_a inp.nar_b = 0
        · rw [if_pos h4] at hV
          by_cases h5 : inp.uki_pcr_verified = 1
          · rw [if_pos h5] at hV
            by_cases h6 : (inp.flags &&& 1) ≠ 0 ∨ inp.closure_has_nix_binary = 0
            · rw [if_pos h6] at hV
              by_cases h7 : inp.symlink_bytes.length ≤ 384
              · rw [if_pos h7] at hV
                by_cases h8 : inp.sig_verified = 1
                · rw [if_pos h8] at hV
                  by_cases h9 : (inp.reserved0 ||| inp.reserved1) = 0
                  · rw [if_pos h9] at hV
                    by_cases h10 : inp.symlink_bytes.length = 0
                    · rw [if_pos h10] at hV; subst hV; decide
                    · rw [if_neg h10] at hV
                      have hSc' : scanSymlink inp.symlink_bytes = 0 ∨ scanSymlink inp.symlink_bytes = -9 ∨ scanSymlink inp.symlink_bytes = -10 := hSc
                      by_cases hs0 : scanSymlink inp.symlink_bytes = 0
                      · rw [if_pos hs0] at hV
                        by_cases h11 : inp.symlink_bytes.length = 9
                        · rw [if_pos h11] at hV
                          by_cases h12 : ctBytesDiff inp.symlink_bytes devNullBytes = 0
                          · rw [if_pos h12] at hV; subst hV; decide
                          · rw [if_neg h12] at hV; subst hV; decide
                        · rw [if_neg h11] at hV
                          by_cases h12 : inp.symlink_bytes.length ≥ 12
                          · rw [if_pos h12] at hV
                            by_cases h13 : ctBytesDiff (inp.symlink_bytes.take 11) nixStorePrefixBytes = 0
                            · rw [if_pos h13] at hV
                              by_cases h14 : storeEntryStartOk inp.symlink_bytes = true
                              · rw [if_pos h14] at hV; subst hV; decide
                              · rw [if_neg h14] at hV; subst hV; decide
                            · rw [if_neg h13] at hV; subst hV; decide
                          · rw [if_neg h12] at hV; subst hV; decide
                      · rw [if_neg hs0] at hV
                        rcases hSc' with hs | hs | hs
                        · exact absurd hs hs0
                        · rw [hs] at hV; subst hV; decide
                        · rw [hs] at hV; subst hV; decide
                  · rw [if_neg h9] at hV; subst hV; decide
                · rw [if_neg h8] at hV; subst hV; decide
              · rw [if_neg h7] at hV; subst hV; decide
            · rw [if_neg h6] at hV; subst hV; decide
          · rw [if_neg h5] at hV; subst hV; decide
        · rw [if_neg h4] at hV; subst hV; decide
      · rw [if_neg h3] at hV; subst hV; decide
    · rw [if_neg h2] at hV; subst hV; decide
  · rw [if_neg h1] at hV; subst hV; decide

/-- **End-to-End x86-64 Machine-Byte Cryptographic Producer Composition
    (`mantle_seal_verify_x86_composed_with_crypto_producers`)**:
    Executing the verbatim `1,523 B` `mantleSealX86Bytes` with default fail-closed policy (`flags = 0`)
    and observing `post.rax = 0#64` guarantees ALL FIVE security invariants end-to-end:
    `VerifyMantleSig`, `VerifyUkiPcr`, distinct non-zero double-build builders, bit-identical 256-bit
    NAR digests (`nar_a = nar_b`), and zero Nix binary in the closure (`closure_has_nix_binary = 0`)! -/
theorem mantle_seal_verify_x86_composed_with_crypto_producers
    (VerifyMantleSig VerifyUkiPcr : Prop)
    (init : MemAbiInitState) (stackMem0 : Mem)
    (fuel : Nat) (hFuel : 10000 ≤ fuel)
    (hReqNW : init.rdi.toNat + 512 ≤ 2 ^ 64)
    (hAudNW : init.rsi.toNat + 32 ≤ 2 ^ 64)
    (hReqRd : (init.rdi, 512#64) ∈ init.readable)
    (hRdDisj : StackDisjointFromRanges init.rsp0 208 init.readable)
    (hWrDisj : StackDisjointFromRanges init.rsp0 208 [(init.rsi, 32#64)])
    (hFlags : init.rcx = 0#64)
    (hSigBound : (mantleSealInputOfMem init.mem0 init.rdi init.rdx init.rcx).sig_verified = 1 → VerifyMantleSig)
    (hPcrBound : (mantleSealInputOfMem init.mem0 init.rdi init.rdx init.rcx).uki_pcr_verified = 1 → VerifyUkiPcr)
    {post : MemAbiPostState}
    (hExec : execUnifiedMemAbi mantleSealX86Bytes [(init.rsi, 32#64)] fuel init stackMem0 = some post)
    (hAdmit : post.rax = 0#64) :
    let inp := mantleSealInputOfMem init.mem0 init.rdi init.rdx init.rcx
    VerifyMantleSig ∧ VerifyUkiPcr ∧
    inp.builder_a ≠ 0 ∧ inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b ∧
    inp.nar_a = inp.nar_b ∧ inp.closure_has_nix_binary = 0 := by
  intro inp
  obtain ⟨post', hEx', hEq, _⟩ :=
    mantle_seal_verify_x86_refines_model init stackMem0 fuel hFuel hReqNW hAudNW hReqRd hRdDisj hWrDisj
  rw [hEx'] at hExec; cases hExec
  rw [hAdmit] at hEq
  have hZero : evalMantleSeal inp = 0 := by
    rcases evalMantleSeal_range inp with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact h
    all_goals (rw [h] at hEq; exact absurd hEq (by decide))
  exact mantle_seal_composed_with_crypto_producers VerifyMantleSig VerifyUkiPcr inp
    hSigBound hPcrBound (by unfold inp mantleSealInputOfMem; dsimp only; rw [hFlags]; rfl) hZero

/-! ============================================================================
    SECTION 9: 1-Byte Tamper Negative Control (`neg_tamper_fleet_mesh_byte_breaks_refinement`)
    Flips byte 45 (`0x01 -> 0x02`, `cmp rsi, 1` -> `cmp rsi, 2`) in `meshX86Bytes`
    and proves that refinement against `dropTransition` breaks on `(0, 1)`.
    ============================================================================ -/

/-- Exact 1-byte tampered copy of `meshX86Bytes` with byte 45 flipped `0x01 -> 0x02`. -/
def tamperedMeshX86Bytes : List UInt8 :=
  meshX86Bytes.set 45 0x02

private def tamperMeshInit0 : MemAbiInitState :=
  { rdi := 0#64, rsi := 1#64, rdx := 0#64, rcx := 0#64,
    rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
    rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
    rsp0 := 0x1000#64, retAddr := 0xdeadbeef#64,
    zf0 := none, sf0 := none, of0 := none, cf0 := none,
    mem0 := fun _ => 0, readable := [] }

private theorem tamperedMeshX86Bytes_exec_0_1 :
    (execX86MemAbiWithStack tamperedMeshX86Bytes [] 160 (fun _ => 0) tamperMeshInit0).map (fun p => p.1.rax) =
      some 0#64 := by
  decide +kernel

/-- **1-Byte Tamper Negative Control (`neg_tamper_fleet_mesh_byte_breaks_refinement`)**:
    Flipping a single immediate byte (offset 45: `0x01 -> 0x02`) in `meshX86Bytes` produces a
    well-formed x86-64 binary of identical length that executes cleanly under unmodified
    `X86_64MemSem.execX86MemAbiWithStack` on `(rdi = 0, rsi = 1)` to `0#64`, contradicting
    `dropTransition 0 1 = 1` (`1#64`) and breaking universal refinement! -/
theorem neg_tamper_fleet_mesh_byte_breaks_refinement :
    tamperedMeshX86Bytes.length = meshX86Bytes.length ∧
    meshX86Bytes[45]? = some 0x01 ∧
    tamperedMeshX86Bytes[45]? = some 0x02 ∧
    ¬ (∀ (init : MemAbiInitState) (stackMem0 : Mem) (writable : List MemRange)
         (fuel : Nat), 160 ≤ fuel → 16 ≤ init.rsp0.toNat →
         ∃ (post : MemAbiPostState) (peakStack : Nat),
           execX86MemAbiWithStack tamperedMeshX86Bytes writable fuel stackMem0 init = some (post, peakStack) ∧
           post.rax = BitVec.ofInt 64 (dropTransition init.rdi.toInt init.rsi.toInt)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro hAll
  obtain ⟨post, peak, hEx, hRax⟩ := hAll tamperMeshInit0 (fun _ => 0) [] 160 (by decide) (by decide)
  have hMap := congrArg (Option.map (fun p : MemAbiPostState × Nat => p.1.rax)) hEx
  rw [tamperedMeshX86Bytes_exec_0_1] at hMap
  dsimp only [Option.map] at hMap
  have h0 : post.rax = 0#64 := Option.some.inj hMap.symm
  rw [h0] at hRax
  exact absurd hRax (by decide)

end FleetX86_64ByteProof
