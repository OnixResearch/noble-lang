/-
  NobleCtCallReturn.lean
  ======================
  Call-site step of the two-run CT composition: the exact `StepRALinkedCtLogged.callRel32`
  post-state, and the proof that the call transfer's post-taint agrees across two runs.

  ## What this module establishes

  1. `ctCallState` is the call post-state of `StepRALinkedCtLogged.callRel32`, definitionally
     (same registers from `applyCallPostRegs`, same havoc flags, same child-stack/havoc memory
     split, same pc/retPc/stackDepth/peakStack/callCount).
  2. `ctCall_agree`: given `ctStepInst (.callRel32 rel) t v c = some post`, agreement of the
     incoming state pair (`CtTaintAgree t a b`), per-run private spill privacy
     (`CtCallSpillPrivate t lc · writable`), a callee whose unified interface holds, and the
     actual child executions, the post-taint (`regs := t.regs &&& calleeSavedMask`,
     `spills := t.spills`, `flags := false`) agrees on the two call post-states.

  The unary contract extracted from `CalleeInterfaceHolds` (`ctCallChild_preserved`) is:
  - `rbx, rbp, r12..r15` are returned exactly as the caller had them (System V callee-saved),
  - the returned memory equals the caller's memory at every byte outside the authorized
    `writable` ranges and outside the pushed return-address slot.
  Both facts need the child's 16-byte ABI alignment (`(rsp - 8) % 16 = 8`), which the step
  carries as `halign`; it is therefore an explicit premise here.

  ## Non-claims

  - No CT leakage-trace equality is claimed; `instLeakEvents (.callRel32 rel) s` and the
    callee trace are the composition module's separate obligation.
  - `rsp` is recovered from the step's `cPost.rsp = st.regs.rsp` conjunct, not from the
    callee interface; the interface's `post.rsp = init.rsp0 + 8` is not used.

  `#print axioms` at the end must stay within `[propext, Classical.choice, Quot.sound]`.
-/

import NobleWholeProtocolCryptoByteProof

namespace NobleWholeProtocolCryptoByteProof

open NobleMemSem (MemRange inRange memFramePreserved)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem (StackMemDisjoint CalleeFramePreserving)
open X86_64RegAllocSem (Gpr readMem64Le writeMem64Le writeMem64Le_outside readMem64Le_congr)
open X86_64RegAllocLinkedSem (RALinkedState RALinkedCallee RAHavoc applyCallPostRegs
  CalleeInterfaceHolds CalleeResourceSoundUnified inStackRegionB)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: The Call Post-State and the Call Transfer Decomposition
    ============================================================================ -/

/-- The `.callRel32` post-state of `StepRALinkedCtLogged`, exactly: System V post-call registers
from the child's actual `MemAbiPostState`, the havoc schedule applied at the caller's call
counter, the child-stack window replaced by the havoc'd child stack, and the caller's
`retPc`/`stackDepth`/`peakStack`/`callCount` updated. Definitionally the step post-state. -/
def ctCallState (s : RALinkedState) (h : RAHavoc) (lc : RALinkedCallee)
    (next peak : Nat) (p : MemAbiPostState) : RALinkedState :=
  { regs := applyCallPostRegs p (h.callerSaved s.callCount)
    flags := h.flags s.callCount
    mem := fun a =>
      if inStackRegionB (s.regs .rsp - 8#64) lc.contract.calleeStackBytes a
      then h.childStack s.callCount a
      else p.mem a
    pc := next
    halted := false
    retPc := s.retPc
    stackDepth := s.stackDepth
    peakStack := Nat.max s.peakStack (s.stackDepth + 8 + peak)
    callCount := s.callCount + 1 }

/-- Decomposition of a successful abstract call transfer: the checker admits the call
(`allowCalls` true and `rsp` public) and the post taint is exactly the callee-saved-mask
projection with spills unchanged and flags private. -/
theorem ctStepInst_callRel32 {rel : BitVec 32} {t post : CtTaint} {v c : Bool}
    (h : ctStepInst (.callRel32 rel) t v c = some post) :
    c = true ∧ t.regPub .rsp = true ∧
      post = { regs := t.regs &&& calleeSavedMask, spills := t.spills, flags := false } := by
  have hguard : (ctWritesRbp (.callRel32 rel) && t.spills != 0) = false := rfl
  simp only [ctStepInst, hguard, Bool.false_eq_true, ↓reduceIte, ctStepInstCore] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    exact ⟨hcond.1, hcond.2, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-! ============================================================================
    SECTION 2: The Unary Call Contract Extracted From `CalleeInterfaceHolds`
    ============================================================================ -/

/-- Child stack alignment at a call: prompt `rsp` is 16-byte aligned, so the pushed child entry
`rsp - 8` is `8` mod 16. -/
theorem childRsp0_mod16 {s : RALinkedState}
    (halign : (s.regs .rsp).toNat % 16 = 0) :
    (s.regs .rsp - 8#64).toNat % 16 = 8 := by
  have hsub : (s.regs .rsp - 8#64).toNat = (2 ^ 64 - 8 + (s.regs .rsp).toNat) % 2 ^ 64 :=
    BitVec.toNat_sub (s.regs .rsp) 8#64
  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
  rw [hsub]
  exact (by omega : ((2 ^ 64 - 8 + (s.regs .rsp).toNat) % 2 ^ 64) % 16 = 8)

/-- Unary contract at one call site, justified from `CalleeInterfaceHolds` and the actual child
execution: the child returns `rbx, rbp, r12..r15` untouched and returns memory equal to the
caller's at every byte outside `writable` and outside the eight pushed return-address bytes. -/
theorem ctCallChild_preserved {lc : RALinkedCallee} (abi : CalleeInterfaceHolds lc)
    {s : RALinkedState} {next : Nat} {readable writable : List MemRange}
    {fuel : Nat} {p : MemAbiPostState}
    (halign : (s.regs .rsp).toNat % 16 = 0)
    (hdisj : StackMemDisjoint (s.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
    (hpre : lc.contract.precond (s.regs .rdi) (s.regs .rsi) (s.regs .rdx) (s.regs .rcx)
      (writeMem64Le s.mem (s.regs .rsp - 8#64) (BitVec.ofNat 64 next)) readable writable)
    (hexec : lc.execFn lc.calleeBytes writable fuel (mkCallChildInit s next readable) = some p) :
    p.rbx = s.regs .rbx ∧ p.rbp = s.regs .rbp ∧
    p.r12 = s.regs .r12 ∧ p.r13 = s.regs .r13 ∧ p.r14 = s.regs .r14 ∧
    p.r15 = s.regs .r15 ∧
    (∀ a : BitVec 64, (∀ r ∈ writable, ¬ inRange a r) →
      (∀ k : Nat, k < 8 → a ≠ (s.regs .rsp - 8#64) + BitVec.ofNat 64 k) →
      p.mem a = s.mem a) := by
  have hres : CalleeResourceSoundUnified lc.execFn lc.peakStackFn lc.calleeBytes lc.contract :=
    abi.1
  have hfrm : CalleeFramePreserving lc.contract := abi.2.1
  have halign' : (mkCallChildInit s next readable).rsp0.toNat % 16 = 8 := by
    dsimp only [mkCallChildInit]
    exact childRsp0_mod16 halign
  have hdisj' : StackMemDisjoint (mkCallChildInit s next readable).rsp0
      lc.contract.calleeStackBytes (mkCallChildInit s next readable).readable writable := by
    dsimp only [mkCallChildInit]
    exact hdisj
  have hpre' : lc.contract.precond (mkCallChildInit s next readable).rdi
      (mkCallChildInit s next readable).rsi (mkCallChildInit s next readable).rdx
      (mkCallChildInit s next readable).rcx (mkCallChildInit s next readable).mem0
      (mkCallChildInit s next readable).readable writable := by
    dsimp only [mkCallChildInit]
    exact hpre
  obtain ⟨fuel', peak', p', -, -, hexec', -, -, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15,
    -, -, hdet, -⟩ := hres (mkCallChildInit s next readable) writable halign' hdisj' hpre'
  have hpp : p = p' := hdet fuel fuel' p p' hexec hexec'
  subst p'
  have hrbx' : p.rbx = s.regs .rbx := by
    dsimp only [mkCallChildInit] at hrbx
    exact hrbx
  have hrbp' : p.rbp = s.regs .rbp := by
    dsimp only [mkCallChildInit] at hrbp
    exact hrbp
  have hr12' : p.r12 = s.regs .r12 := by
    dsimp only [mkCallChildInit] at hr12
    exact hr12
  have hr13' : p.r13 = s.regs .r13 := by
    dsimp only [mkCallChildInit] at hr13
    exact hr13
  have hr14' : p.r14 = s.regs .r14 := by
    dsimp only [mkCallChildInit] at hr14
    exact hr14
  have hr15' : p.r15 = s.regs .r15 := by
    dsimp only [mkCallChildInit] at hr15
    exact hr15
  refine ⟨hrbx', hrbp', hr12', hr13', hr14', hr15', ?_⟩
  intro a hwr hpush
  have hframe : lc.contract.specMem (mkCallChildInit s next readable).rdi
      (mkCallChildInit s next readable).rsi (mkCallChildInit s next readable).rdx
      (mkCallChildInit s next readable).rcx (mkCallChildInit s next readable).mem0 a =
      (mkCallChildInit s next readable).mem0 a :=
    hfrm _ _ _ _ _ readable writable hpre' a hwr
  have hpost : p.mem a = lc.contract.specMem (mkCallChildInit s next readable).rdi
      (mkCallChildInit s next readable).rsi (mkCallChildInit s next readable).rdx
      (mkCallChildInit s next readable).rcx (mkCallChildInit s next readable).mem0 a := hmem a
  have hinit : (mkCallChildInit s next readable).mem0 a = s.mem a := by
    dsimp only [mkCallChildInit]
    exact writeMem64Le_outside s.mem (s.regs .rsp - 8#64) (BitVec.ofNat 64 next) a hpush
  exact hpost.trans (hframe.trans hinit)

/-! ============================================================================
    SECTION 3: The Call Agreement Theorem
    ============================================================================ -/

/-- Mask reassociation: a post-taint public register was already public in the incoming taint.
The call transfer's post registers are `t.regs &&& calleeSavedMask`, so agreement of the
incoming state pair supplies agreement of every returned callee-saved register. -/
theorem regPub_of_callPost {t : CtTaint} {r : Gpr}
    (hr : (((t.regs &&& calleeSavedMask) &&& gprBit r) != 0) = true) : t.regPub r = true := by
  show ((t.regs &&& gprBit r) != 0) = true
  simp only [bne_iff_ne, ne_eq]
  intro h0
  have hne : ((t.regs &&& calleeSavedMask) &&& gprBit r) ≠ 0 := by
    simpa only [bne_iff_ne, ne_eq] using hr
  apply hne
  rw [UInt16.and_assoc, UInt16.and_comm calleeSavedMask (gprBit r), ← UInt16.and_assoc, h0,
    UInt16.zero_and]

/-- A register outside the callee-saved mask (`calleeSavedMask = 0xf038`) can never be public in
a call post taint, so its (havoc'd) value carries no agreement obligation. -/
theorem not_regPub_callPost {t : CtTaint} {r : Gpr}
    (hzero : gprBit r &&& calleeSavedMask = 0)
    (hr : (((t.regs &&& calleeSavedMask) &&& gprBit r) != 0) = true) : False := by
  have hz : (t.regs &&& calleeSavedMask) &&& gprBit r = 0 := by
    rw [UInt16.and_assoc, UInt16.and_comm calleeSavedMask (gprBit r), hzero, UInt16.and_zero]
  rw [hz] at hr
  simp at hr

/-- **Call agreement (`ctCall_agree`)**: for two runs that agree on the incoming taint `t`, that
satisfy the per-call private spill privacy `CtCallSpillPrivate t lc · writable`, whose same
callee `lc` satisfies `CalleeInterfaceHolds` and succeeds on each side's `mkCallChildInit`, the
call post-taint agrees on the two `ctCallState`s.

The shared callee is sound: `CtCallSpillPrivate` keeps every public spill-slot byte outside
`writable`, outside the havoc'd child-stack window and outside the pushed return-address slot;
`CalleeFramePreserving` restores those bytes to the caller's own memory, so the incoming spill
agreement transports through the call unchanged. Callee-saved registers return exactly as the
caller had them, so incoming register agreement transports as well. Flags are forced private by
the transfer. `h₁`/`h₂` may be different adversarial havoc schedules; the child stack window is
replaced separately on each side. -/
theorem ctCall_agree
    {a b : RALinkedState} {lc : RALinkedCallee} {next : Nat} {rel : BitVec 32}
    {t post : CtTaint} {v c : Bool} {readable writable : List MemRange}
    {fuel₁ fuel₂ : Nat} {out₁ out₂ : MemAbiPostState}
    (h₁ : RAHavoc) (h₂ : RAHavoc) (peak₁ peak₂ : Nat)
    (transfer : ctStepInst (.callRel32 rel) t v c = some post)
    (ag : CtTaintAgree t a b)
    (pr1 : CtCallSpillPrivate t lc a writable)
    (pr2 : CtCallSpillPrivate t lc b writable)
    (abi : CalleeInterfaceHolds lc)
    (dis1 : StackMemDisjoint (a.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
    (dis2 : StackMemDisjoint (b.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
    (pre1 : lc.contract.precond (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
      (writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 next)) readable writable)
    (pre2 : lc.contract.precond (b.regs .rdi) (b.regs .rsi) (b.regs .rdx) (b.regs .rcx)
      (writeMem64Le b.mem (b.regs .rsp - 8#64) (BitVec.ofNat 64 next)) readable writable)
    (ret1 : lc.execFn lc.calleeBytes writable fuel₁ (mkCallChildInit a next readable) = some out₁ ∧
      lc.peakStackFn lc.calleeBytes writable fuel₁ (mkCallChildInit a next readable) = some peak₁ ∧
      out₁.retPc = BitVec.ofNat 64 next ∧ out₁.rsp = a.regs .rsp)
    (ret2 : lc.execFn lc.calleeBytes writable fuel₂ (mkCallChildInit b next readable) = some out₂ ∧
      lc.peakStackFn lc.calleeBytes writable fuel₂ (mkCallChildInit b next readable) = some peak₂ ∧
      out₂.retPc = BitVec.ofNat 64 next ∧ out₂.rsp = b.regs .rsp)
    (halign₁ : (a.regs .rsp).toNat % 16 = 0)
    (halign₂ : (b.regs .rsp).toNat % 16 = 0) :
    CtTaintAgree post (ctCallState a h₁ lc next peak₁ out₁)
      (ctCallState b h₂ lc next peak₂ out₂) := by
  obtain ⟨-, hrspPub, hpost⟩ := ctStepInst_callRel32 transfer
  subst post
  obtain ⟨hrbxA, hrbpA, hr12A, hr13A, hr14A, hr15A, hframeA⟩ :=
    ctCallChild_preserved abi halign₁ dis1 pre1 ret1.1
  obtain ⟨hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B, hframeB⟩ :=
    ctCallChild_preserved abi halign₂ dis2 pre2 ret2.1
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hr' : (((t.regs &&& calleeSavedMask) &&& gprBit r) != 0) = true := by
      simpa only [CtTaint.regPub] using hr
    cases r with
    | rbx =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [hrbxA, hrbxB]
      exact ag.1 .rbx (regPub_of_callPost hr')
    | rbp =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [hrbpA, hrbpB]
      exact ag.1 .rbp (regPub_of_callPost hr')
    | rsp =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [ret1.2.2.2, ret2.2.2.2]
      exact ag.1 .rsp hrspPub
    | r12 =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [hr12A, hr12B]
      exact ag.1 .r12 (regPub_of_callPost hr')
    | r13 =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [hr13A, hr13B]
      exact ag.1 .r13 (regPub_of_callPost hr')
    | r14 =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [hr14A, hr14B]
      exact ag.1 .r14 (regPub_of_callPost hr')
    | r15 =>
      dsimp only [ctCallState, applyCallPostRegs]
      rw [hr15A, hr15B]
      exact ag.1 .r15 (regPub_of_callPost hr')
    | rax => exact (not_regPub_callPost (by decide) hr').elim
    | rcx => exact (not_regPub_callPost (by decide) hr').elim
    | rdx => exact (not_regPub_callPost (by decide) hr').elim
    | rsi => exact (not_regPub_callPost (by decide) hr').elim
    | rdi => exact (not_regPub_callPost (by decide) hr').elim
    | r8 => exact (not_regPub_callPost (by decide) hr').elim
    | r9 => exact (not_regPub_callPost (by decide) hr').elim
    | r10 => exact (not_regPub_callPost (by decide) hr').elim
    | r11 => exact (not_regPub_callPost (by decide) hr').elim
  · intro i hi hs
    have hti : t.spillPub i = true := by
      unfold CtTaint.spillPub
      exact hs
    have hxb : (ctCallState a h₁ lc next peak₁ out₁).regs .rbp = a.regs .rbp := by
      dsimp only [ctCallState, applyCallPostRegs]
      exact hrbpA
    have hyb : (ctCallState b h₂ lc next peak₂ out₂).regs .rbp = b.regs .rbp := by
      dsimp only [ctCallState, applyCallPostRegs]
      exact hrbpB
    rw [hxb, hyb]
    have hreadA : readMem64Le (ctCallState a h₁ lc next peak₁ out₁).mem
        (a.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) =
        readMem64Le a.mem (a.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) := by
      apply readMem64Le_congr
      intro j hj
      dsimp only [ctCallState]
      have hbyte := pr1 i hi hti j hj
      dsimp only at hbyte
      obtain ⟨hwr, hstack, hpush⟩ := hbyte
      rw [hstack]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hframeA _ hwr hpush
    have hreadB : readMem64Le (ctCallState b h₂ lc next peak₂ out₂).mem
        (b.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) =
        readMem64Le b.mem (b.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) := by
      apply readMem64Le_congr
      intro j hj
      dsimp only [ctCallState]
      have hbyte := pr2 i hi hti j hj
      dsimp only at hbyte
      obtain ⟨hwr, hstack, hpush⟩ := hbyte
      rw [hstack]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hframeB _ hwr hpush
    exact hreadA.trans ((ag.2.1 i hi hti).trans hreadB.symm)
  · intro hf
    simp only [Bool.false_eq_true] at hf

end NobleWholeProtocolCryptoByteProof

#print axioms NobleWholeProtocolCryptoByteProof.ctCallState
#print axioms NobleWholeProtocolCryptoByteProof.ctStepInst_callRel32
#print axioms NobleWholeProtocolCryptoByteProof.childRsp0_mod16
#print axioms NobleWholeProtocolCryptoByteProof.ctCallChild_preserved
#print axioms NobleWholeProtocolCryptoByteProof.regPub_of_callPost
#print axioms NobleWholeProtocolCryptoByteProof.not_regPub_callPost
#print axioms NobleWholeProtocolCryptoByteProof.ctCall_agree
