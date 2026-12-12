/-
  NobleCtNonCall.lean
  ===================
  Relational (two-run) agreement for every non-`call` instruction of the linked
  regalloc machine: if the abstract CT transfer accepts `inst` from taint `t` and
  two concrete states `a, b` agree on `t`, then the two one-instruction
  `stepRANonCall` results agree on the post taint.  Only the *frame privacy*
  hypothesis `CtSpillPrivate` (public spill-slot bytes are outside the authorized
  `writable` ranges) is needed, and only for heap stores; every register- and
  flag-only instruction is handled by frame reasoning.

  The proof is instruction-by-instruction over `LinkedX86Inst`.  The single
  `callRel32` case is vacuous because `stepRANonCall` refuses calls, and
  `loadSpill32`/`storeSpill32` are vacuous because the abstract transfer refuses
  them.  `storeSpill`/`storeSpillNeg128` are frame writes at `[rbp - disp]`:
  the stored slot is either the public slot itself (value agreement follows from
  the source register) or a distinct 8-byte slot (byte-disjointness from
  `spill_slot_rangesDisjoint`).  Heap stores are the only place where
  `CtSpillPrivate` is used: the store is authorized inside `writable`, and every
  public slot byte is outside all `writable` ranges.

  No `sorry`, no `native_decide`, no `bv_decide`, no new axioms.
-/

import NobleWholeProtocolCryptoByteProof

set_option autoImplicit false
set_option linter.unusedVariables false

namespace NobleWholeProtocolCryptoByteProof

open NobleMemSem (Mem MemRange inRange inAnyRangeSpanB)
open X86_64StoreWorldSem (StoreWidth writeStoreWidth)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode updateReg updateReg_eq updateReg_ne applyRel32
  readMem64Le writeMem64Le readMem64Le_congr readMem64Le_writeMem64Le_eq
  readMem64Le_writeMem64Le_disjoint writeMem64Le_outside rangesDisjoint
  evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest)
open X86_64RegAllocLinkedSem (LinkedX86Inst RALinkedState stepRANonCall SubWidth
  writeMem64Le_eq_writeU64 readMem64Le_eq_readU64)

set_option maxHeartbeats 4000000

/-! ### Mask / spill-projection helpers -/

private theorem ctSpillPub_zero_of_spills (t : CtTaint) (h : t.spills = 0) (i : Nat) :
    t.spillPub i = false := by
  simp [CtTaint.spillPub, h]

private theorem ctSpillPub_congr_spills {t1 t2 : CtTaint} (h : t1.spills = t2.spills)
    (i : Nat) : t1.spillPub i = t2.spillPub i := by
  unfold CtTaint.spillPub
  rw [h]

private theorem ctRegPub_setSpill (t : CtTaint) (idx : Nat) (p : Bool) (hi : idx < 16)
    (r : Gpr) : (t.setSpill idx p).regPub r = t.regPub r := by
  unfold CtTaint.setSpill
  rw [if_pos hi]
  rfl

private theorem ctFlags_setSpill (t : CtTaint) (idx : Nat) (p : Bool) (hi : idx < 16) :
    (t.setSpill idx p).flags = t.flags := by
  unfold CtTaint.setSpill
  rw [if_pos hi]

/-- `regPub` of the raw record shape produced by the register-writing transfers
only depends on the `regs` field. -/
private theorem ctRegPub_setReg_raw (t : CtTaint) (dst : Gpr) (p : Bool)
    (sp : UInt16) (fl : Bool) (r : Gpr) :
    ({ regs := (t.setReg dst p).regs, spills := sp, flags := fl } : CtTaint).regPub r =
      (t.setReg dst p).regPub r := rfl

/-! ### The frame guard: no `rbp` write while a spill claim is live -/

private theorem ctStepInst_core_of_some {inst : LinkedX86Inst} {t post : CtTaint}
    {v c : Bool} (h : ctStepInst inst t v c = some post) :
    ctStepInstCore inst t v c = some post := by
  dsimp only [ctStepInst] at h
  split at h
  · cases h
  · exact h

private theorem ctSpills_zero_of_write_rbp {inst : LinkedX86Inst} {t post : CtTaint}
    {v c : Bool} (h : ctStepInst inst t v c = some post)
    (hdst : ctWriteDst inst = some .rbp) : t.spills = 0 := by
  by_cases hs : t.spills = 0
  · exact hs
  · have hw : ctWritesRbp inst = true := by
      unfold ctWritesRbp
      rw [hdst]
      rfl
    dsimp only [ctStepInst] at h
    rw [if_pos (by simp [hw, hs])] at h
    cases h

/-! ### Byte-level geometry of an authorized heap store

An authorized store writes only bytes inside some `writable` range; every byte of
a public spill slot lies outside every `writable` range, so an 8-byte slot read is
untouched by the store. -/

private theorem writeU8Bv_at_ne {m : Mem} {addr a : BitVec 64} {v : BitVec 8}
    (h : a ≠ addr) : NobleMemSem.writeU8Bv m addr v a = m a := by
  simp [NobleMemSem.writeU8Bv, NobleMemSem.writeU8, beq_false_of_ne h]

private theorem writeStoreWidth_outside (m : Mem) {addr a : BitVec 64} {sw : StoreWidth}
    {v : BitVec 64}
    (hout : ∀ k : Nat, k < StoreWidth.byteWidth sw → a ≠ addr + BitVec.ofNat 64 k) :
    writeStoreWidth m addr sw v a = m a := by
  have h0 : a ≠ addr := by simpa using hout 0 (by cases sw <;> decide)
  cases sw with
  | u8 => simp [writeStoreWidth, NobleMemSem.writeU8Bv, NobleMemSem.writeU8, beq_false_of_ne h0]
  | u16 =>
    simp only [writeStoreWidth, NobleMemSem.writeU16]
    rw [writeU8Bv_at_ne (hout 1 (by decide)), writeU8Bv_at_ne h0]
  | u32 =>
    simp only [writeStoreWidth, NobleMemSem.writeU32]
    rw [writeU8Bv_at_ne (hout 3 (by decide)), writeU8Bv_at_ne (hout 2 (by decide)),
        writeU8Bv_at_ne (hout 1 (by decide)), writeU8Bv_at_ne h0]
  | u64 =>
    simp only [writeStoreWidth]
    rw [← writeMem64Le_eq_writeU64]
    exact writeMem64Le_outside m addr v a (fun k hk => hout k hk)

private theorem readMem64Le_writeStoreWidth_of_forall_ne (m : Mem) (addr : BitVec 64)
    (sw : StoreWidth) (v : BitVec 64) (slot : BitVec 64)
    (hout : ∀ j k : Nat, j < 8 → k < StoreWidth.byteWidth sw →
      slot + BitVec.ofNat 64 j ≠ addr + BitVec.ofNat 64 k) :
    readMem64Le (writeStoreWidth m addr sw v) slot = readMem64Le m slot := by
  apply readMem64Le_congr
  intro j hj
  exact writeStoreWidth_outside m (fun k hk => hout j k hj hk)

private theorem readMem64Le_writeStoreWidth_authorized
    {t : CtTaint} {s : RALinkedState} {writable : List MemRange} {m : Mem}
    {addr : BitVec 64} {sw : StoreWidth} {v : BitVec 64}
    (priv : CtSpillPrivate t s writable)
    (auth : inAnyRangeSpanB addr (StoreWidth.byteWidth sw) writable = true)
    {i : Nat} (hi : i < 16) (hp : t.spillPub i = true) :
    readMem64Le (writeStoreWidth m addr sw v)
        (s.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) =
      readMem64Le m (s.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) := by
  rcases NobleMemSem.inAnyRangeSpanB_exists auth with ⟨r, hr, hspan⟩
  apply readMem64Le_writeStoreWidth_of_forall_ne
  intro j k hj hk heq
  have hwlt : StoreWidth.byteWidth sw < 2 ^ 64 := by cases sw <;> decide
  have hin : inRange (addr + BitVec.ofNat 64 k) r :=
    NobleMemSem.span_byte_inRange_offset addr (StoreWidth.byteWidth sw) k r hwlt hk hspan
  exact priv i hi hp j hj r hr (heq.symm ▸ hin)

private theorem readMem64Le_writeMem64Le_authorized
    {t : CtTaint} {s : RALinkedState} {writable : List MemRange} {m : Mem}
    {addr : BitVec 64} {v : BitVec 64}
    (priv : CtSpillPrivate t s writable)
    (auth : inAnyRangeSpanB addr 8 writable = true)
    {i : Nat} (hi : i < 16) (hp : t.spillPub i = true) :
    readMem64Le (writeMem64Le m addr v)
        (s.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) =
      readMem64Le m (s.regs .rbp - BitVec.ofNat 64 (8 * (i + 1))) := by
  simpa only [writeStoreWidth, writeMem64Le_eq_writeU64] using
    readMem64Le_writeStoreWidth_authorized (t := t) (s := s) (writable := writable)
      (m := m) (addr := addr) (sw := .u64) (v := v) priv auth hi hp

/-! ### Generic agreement-preservation lemmas

`ctAgree_regs_update`: one register `dst` is overwritten with `v1`/`v2` (all
other projections frame), the taint only gains information, and the post spill
mask is either `0` (vacuous) or `t.spills` (then the guard excludes `dst = rbp`).

`ctAgree_regs_update_spillfree`: same but the post spill mask is `0`.

`ctAgree_frame_flags`: registers and memory are frame, the spill mask is
preserved, and only the flags may be recomputed from public registers. -/

private theorem ctAgree_regs_update
    {t post : CtTaint} {a b x y : RALinkedState} {dst : Gpr} {v1 v2 : BitVec 64}
    (ag : CtTaintAgree t a b)
    (hxr : ∀ r, x.regs r = updateReg a.regs dst v1 r)
    (hyr : ∀ r, y.regs r = updateReg b.regs dst v2 r)
    (hxm : x.mem = a.mem) (hym : y.mem = b.mem)
    (hmono : ∀ r, r ≠ dst → post.regPub r = true → t.regPub r = true)
    (hv : post.regPub dst = true → v1 = v2)
    (hspp : post.spills ≠ 0 → post.spills = t.spills)
    (hrbp : dst = .rbp → t.spills = 0)
    (hfl : post.flags = true → x.flags = y.flags) :
    CtTaintAgree post x y := by
  refine ⟨?_, ?_, hfl⟩
  · intro r hr
    rw [hxr r, hyr r]
    exact ctRegs_update_eq (st1 := a) (st2 := b) (dst := dst) ag hv hmono r hr
  · intro i hi hp
    by_cases hpost0 : post.spills = 0
    · rw [ctSpillPub_zero_of_spills post hpost0 i] at hp
      cases hp
    · have hsp_eq : post.spills = t.spills := hspp hpost0
      have hspne : t.spills ≠ 0 := by
        intro h0
        exact hpost0 (by rw [hsp_eq, h0])
      have hne : dst ≠ .rbp := fun hd => hspne (hrbp hd)
      have hp' : t.spillPub i = true := by
        rw [ctSpillPub_congr_spills hsp_eq i] at hp
        exact hp
      rw [hxr, hyr, hxm, hym]
      rw [updateReg_ne a.regs _ (Ne.symm hne), updateReg_ne b.regs _ (Ne.symm hne)]
      exact ag.2.1 i hi hp'

private theorem ctAgree_regs_update_spillfree
    {t post : CtTaint} {a b x y : RALinkedState} {dst : Gpr} {v1 v2 : BitVec 64}
    (ag : CtTaintAgree t a b)
    (hxr : ∀ r, x.regs r = updateReg a.regs dst v1 r)
    (hyr : ∀ r, y.regs r = updateReg b.regs dst v2 r)
    (hmono : ∀ r, r ≠ dst → post.regPub r = true → t.regPub r = true)
    (hv : post.regPub dst = true → v1 = v2)
    (hsp0 : post.spills = 0)
    (hfl : post.flags = true → x.flags = y.flags) :
    CtTaintAgree post x y := by
  refine ⟨?_, ?_, hfl⟩
  · intro r hr
    rw [hxr r, hyr r]
    exact ctRegs_update_eq (st1 := a) (st2 := b) (dst := dst) ag hv hmono r hr
  · intro i hi hp
    rw [ctSpillPub_zero_of_spills post hsp0 i] at hp
    cases hp

private theorem ctAgree_frame_flags
    {t post : CtTaint} {a b x y : RALinkedState}
    (ag : CtTaintAgree t a b)
    (hxr : ∀ r, x.regs r = a.regs r) (hyr : ∀ r, y.regs r = b.regs r)
    (hxm : x.mem = a.mem) (hym : y.mem = b.mem)
    (hmono : ∀ r, post.regPub r = true → t.regPub r = true)
    (hsp : post.spills = t.spills)
    (hfl : post.flags = true → x.flags = y.flags) :
    CtTaintAgree post x y := by
  refine ⟨?_, ?_, hfl⟩
  · intro r hr
    rw [hxr r, hyr r]
    exact ag.1 r (hmono r hr)
  · intro i hi hp
    have hp' : t.spillPub i = true := by
      rw [ctSpillPub_congr_spills hsp i] at hp
      exact hp
    rw [hxr, hyr, hxm, hym]
    exact ag.2.1 i hi hp'

/-! ### Branch-only steps keep registers, flags and memory -/

private theorem ctJccStep_frame {rr wr : List MemRange} {s t : RALinkedState} {cc : CondCode}
    {rel32 : BitVec 32} {next : Nat}
    (h : stepRANonCall rr wr (.base (.jccRel32 cc rel32)) s next = some t) :
    t.regs = s.regs ∧ t.flags = s.flags ∧ t.mem = s.mem := by
  dsimp only [stepRANonCall] at h
  by_cases hc : evalCond cc s.flags = true
  · rw [if_pos hc] at h
    cases hrel : applyRel32 next rel32 with
    | none =>
      rw [hrel] at h
      cases h
    | some tgt =>
      rw [hrel] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg hc] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

private theorem ctJmpStep_frame {rr wr : List MemRange} {s t : RALinkedState}
    {rel32 : BitVec 32} {next : Nat}
    (h : stepRANonCall rr wr (.base (.jmpRel32 rel32)) s next = some t) :
    t.regs = s.regs ∧ t.flags = s.flags ∧ t.mem = s.mem := by
  dsimp only [stepRANonCall] at h
  cases hrel : applyRel32 next rel32 with
  | none =>
    rw [hrel] at h
    cases h
  | some tgt =>
    rw [hrel] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-! ### Main theorem -/

/-- **Non-call two-run CT agreement.** For any linked instruction that is not a
`call` (and whose abstract transfer accepts from `t`), the two concrete
`stepRANonCall` results agree on the post taint, given relational agreement on
`t` and frame privacy for both concrete frames.  No PC equality is required:
`CtTaintAgree` observes registers, tracked spill slots and flags only. -/
theorem ctNonCall_agree {rr wr : List MemRange} {a b x y : RALinkedState}
    {inst : LinkedX86Inst} {t post : CtTaint} {v c : Bool} {next : Nat}
    (h : ctStepInst inst t v c = some post)
    (ag : CtTaintAgree t a b)
    (pa : CtSpillPrivate t a wr) (pb : CtSpillPrivate t b wr)
    (ha : stepRANonCall rr wr inst a next = some x)
    (hb : stepRANonCall rr wr inst b next = some y) :
    CtTaintAgree post x y := by
  have hcore := ctStepInst_core_of_some h
  cases inst with
  | callRel32 rel =>
    dsimp only [ctStepInstCore] at hcore
    split at hcore
    · dsimp only [stepRANonCall] at ha
      cases ha
    · cases hcore
  | loadMemSub w dst base idx =>
    dsimp only [ctStepInstCore] at hcore
    split at hcore
    · cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hread : inAnyRangeSpanB (a.regs base + a.regs idx) w.toLoadWidth.byteWidth rr = true
      · by_cases hrsp : (dst == .rsp) = true
        · rw [if_pos hread, if_pos hrsp] at ha
          cases ha
        · rw [if_pos hread, if_neg hrsp] at ha
          cases ha
          dsimp only [stepRANonCall] at hb
          by_cases hread' : inAnyRangeSpanB (b.regs base + b.regs idx) w.toLoadWidth.byteWidth rr = true
          · by_cases hrsp' : (dst == .rsp) = true
            · rw [if_pos hread', if_pos hrsp'] at hb
              cases hb
            · rw [if_pos hread', if_neg hrsp'] at hb
              cases hb
              exact ctAgree_regs_update (t := t) (post := t.setReg dst false) ag
                (fun _ => rfl) (fun _ => rfl) rfl rfl
                (fun _ hne hr => by
                  try simp only [ctRegPub_setReg_raw] at hr
                  rw [CtTaint.setReg_regPub_other t false hne] at hr
                  exact hr)
                (fun hp => by
                  try simp only [ctRegPub_setReg_raw] at hp
                  rw [CtTaint.setReg_regPub_self] at hp
                  cases hp)
                (fun _ => rfl)
                (fun hd => ctSpills_zero_of_write_rbp h (by
                  dsimp only [ctWriteDst]
                  rw [hd]))
                (fun hf => ag.2.2 hf)
          · rw [if_neg hread'] at hb
            cases hb
      · rw [if_neg hread] at ha
        cases ha
    · cases hcore
  | storeMemSub w base idx src =>
    dsimp only [ctStepInstCore] at hcore
    split at hcore
    · cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hwr : inAnyRangeSpanB (a.regs base + a.regs idx) w.toStoreWidth.byteWidth wr = true
      · rw [if_pos hwr] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hwr' : inAnyRangeSpanB (b.regs base + b.regs idx) w.toStoreWidth.byteWidth wr = true
        · rw [if_pos hwr'] at hb
          cases hb
          refine ⟨?_, ?_, ?_⟩
          · intro r hr
            exact ag.1 r hr
          · intro i hi hp
            try dsimp only
            rw [readMem64Le_writeStoreWidth_authorized (t := t) (s := a) (writable := wr)
                  (m := a.mem) (addr := a.regs base + a.regs idx) (sw := w.toStoreWidth)
                  (v := a.regs src) pa hwr hi hp,
                readMem64Le_writeStoreWidth_authorized (t := t) (s := b) (writable := wr)
                  (m := b.mem) (addr := b.regs base + b.regs idx) (sw := w.toStoreWidth)
                  (v := b.regs src) pb hwr' hi hp]
            exact ag.2.1 i hi hp
          · intro hf
            exact ag.2.2 hf
        · rw [if_neg hwr'] at hb
          cases hb
      · rw [if_neg hwr] at ha
        cases ha
    · cases hcore
  | bswap16Reg r | bswap32Reg r | bswap64Reg r =>
    dsimp only [ctStepInstCore] at hcore
    cases hcore
    dsimp only [stepRANonCall] at ha
    by_cases hrsp : (r == .rsp) = true
    · rw [if_pos hrsp] at ha
      cases ha
    · rw [if_neg hrsp] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      by_cases hrsp' : (r == .rsp) = true
      · rw [if_pos hrsp'] at hb
        cases hb
      · rw [if_neg hrsp'] at hb
        cases hb
        exact ctAgree_regs_update (t := t) (post := t) ag
          (fun _ => rfl) (fun _ => rfl) rfl rfl
          (fun _ _ hr => hr)
          (fun hp => by rw [ag.1 r hp])
          (fun _ => rfl)
          (fun hd => ctSpills_zero_of_write_rbp h (by
            dsimp only [ctWriteDst]
            rw [hd]))
          (fun hf => ag.2.2 hf)
  | loadSpillNeg128 dst =>
    dsimp only [ctStepInstCore] at hcore
    split at hcore
    · cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := t.setReg dst (t.spillPub 15)) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              exact ag.2.1 15 (by omega) hp)
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    · cases hcore
  | storeSpillNeg128 src =>
    dsimp only [ctStepInstCore] at hcore
    split at hcore
    · cases hcore
      dsimp only [stepRANonCall] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      cases hb
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        rw [ctRegPub_setSpill t 15 (t.regPub src) (by omega) r] at hr
        exact ag.1 r hr
      · intro i hi hp
        try dsimp only
        by_cases hself : i = 15
        · subst hself
          have hsrc : t.regPub src = true := by
            rwa [CtTaint.setSpill_spillPub_self t 15 (t.regPub src) (by omega)] at hp
          rw [show a.regs .rbp - BitVec.ofNat 64 (8 * (15 + 1)) =
                a.regs .rbp - BitVec.ofNat 64 128 from by rfl]
          rw [show b.regs .rbp - BitVec.ofNat 64 (8 * (15 + 1)) =
                b.regs .rbp - BitVec.ofNat 64 128 from by rfl]
          rw [readMem64Le_writeMem64Le_eq, readMem64Le_writeMem64Le_eq]
          exact ag.1 src hsrc
        · have hp' : t.spillPub i = true := by
            rwa [CtTaint.setSpill_spillPub_other t (t.regPub src) hi hself] at hp
          rw [readMem64Le_writeMem64Le_disjoint a.mem _ _ _
                (spill_slot_rangesDisjoint hi (by omega) hself),
              readMem64Le_writeMem64Le_disjoint b.mem _ _ _
                (spill_slot_rangesDisjoint hi (by omega) hself)]
          exact ag.2.1 i hi hp'
      · intro hf
        rw [ctFlags_setSpill t 15 (t.regPub src) (by omega)] at hf
        exact ag.2.2 hf
    · cases hcore
  | loadSpill32 dst disp32 =>
    dsimp only [ctStepInstCore] at hcore
    cases hcore
  | storeSpill32 disp32 src =>
    dsimp only [ctStepInstCore] at hcore
    cases hcore
  | base b =>
    cases b with
    | ret =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · cases hcore
        dsimp only [stepRANonCall] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        cases hb
        exact ctAgree_regs_update_spillfree (t := t) (post := { t with spills := 0, flags := false }) ag
          (fun _ => rfl) (fun _ => rfl)
          (fun _ _ hr => hr)
          (fun hp => by
            rw [show ({ t with spills := 0, flags := false } : CtTaint).regPub .rsp =
                t.regPub .rsp from rfl] at hp
            exact congrArg (fun z => z + 8#64) (ag.1 .rsp hp))
          rfl
          (fun hf => by cases hf)
      · cases hcore
    | pushReg r =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases hcore
        dsimp only [stepRANonCall] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        cases hb
        exact ctAgree_regs_update_spillfree (t := t) (post := t) ag
          (fun _ => rfl) (fun _ => rfl)
          (fun _ _ hr => hr)
          (fun hp => by
            rw [show t.regPub .rsp = t.regPub .rsp from rfl] at hp
            exact congrArg (fun z => z - 8#64) (ag.1 .rsp hp))
          hcond.2
          (fun hf => ag.2.2 hf)
      · cases hcore
    | popReg r =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases hcore
        dsimp only [stepRANonCall] at ha
        by_cases hdepth : a.stackDepth ≥ 8
        · rw [if_pos hdepth] at ha
          cases ha
          dsimp only [stepRANonCall] at hb
          by_cases hdepth' : b.stackDepth ≥ 8
          · rw [if_pos hdepth'] at hb
            cases hb
            refine ⟨?_, ?_, ?_⟩
            · intro r' hr'
              have hrself : r' ≠ r := by
                intro he
                subst he
                rw [CtTaint.setReg_regPub_self] at hr'
                cases hr'
              have hpub : t.regPub r' = true := by
                rwa [CtTaint.setReg_regPub_other t false hrself] at hr'
              try dsimp only
              by_cases hrsp : r' = .rsp
              · subst hrsp
                by_cases hreq : r = .rsp
                · subst hreq
                  rw [CtTaint.setReg_regPub_self] at hr'
                  cases hr'
                · rw [updateReg_ne _ _ (Ne.symm hreq), updateReg_eq,
                      updateReg_ne _ _ (Ne.symm hreq), updateReg_eq]
                  exact congrArg (fun z => z + 8#64) (ag.1 .rsp hpub)
              · rw [updateReg_ne _ _ hrself, updateReg_ne _ _ hrsp,
                    updateReg_ne _ _ hrself, updateReg_ne _ _ hrsp]
                exact ag.1 r' hpub
            · intro i hi hp
              have hpost0 : (t.setReg r false).spills = 0 := hcond.2
              rw [ctSpillPub_zero_of_spills _ hpost0 i] at hp
              cases hp
            · intro hf
              exact ag.2.2 hf
          · rw [if_neg hdepth'] at hb
            cases hb
        · rw [if_neg hdepth] at ha
          cases ha
      · cases hcore
    | movRR dst src =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := t.setReg dst (t.regPub src)) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              exact ag.1 src hp)
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | movImm64 dst imm =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := t.setReg dst true) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun _ => rfl) (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | movImm32Z dst imm =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := t.setReg dst true) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun _ => rfl) (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | movImm32S dst imm =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := t.setReg dst true) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun _ => rfl) (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | xorSelf32 dst =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := { (t.setReg dst true) with flags := true }) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t true hne] at hr
              exact hr)
            (fun _ => rfl)
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun _ => rfl)
    | aluRR op dst src =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              simp only [Bool.and_eq_true] at hp
              rw [ag.1 dst hp.1, ag.1 src hp.2])
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | aluRI8 op dst imm8 =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        have hd : dst = .rsp := beq_iff_eq.mp hrsp
        subst hd
        by_cases hsub : (op == .sub && imm8.toNat < 128) = true
        · rw [if_pos hsub] at ha
          cases ha
          dsimp only [stepRANonCall] at hb
          by_cases hrsp' : (Gpr.rsp == Gpr.rsp) = true
          · rw [if_pos hrsp'] at hb
            by_cases hsub' : (op == .sub && imm8.toNat < 128) = true
            · rw [if_pos hsub'] at hb
              cases hb
              exact ctAgree_regs_update_spillfree (t := t) ag
                (fun _ => rfl) (fun _ => rfl)
                (fun _ hne hr => by
                  try simp only [ctRegPub_setReg_raw] at hr
                  rw [CtTaint.setReg_regPub_other t _ hne] at hr
                  exact hr)
                (fun hp => by
                  try simp only [ctRegPub_setReg_raw] at hp
                  rw [CtTaint.setReg_regPub_self] at hp
                  rw [ag.1 .rsp hp])
                (by rfl)
                (fun hf => ag.2.2 hf)
            · rw [if_neg hsub'] at hb
              by_cases hadd' : (op == .add && imm8.toNat < 128 && b.stackDepth ≥ imm8.toNat) = true
              · rw [if_pos hadd'] at hb
                cases hb
                exact ctAgree_regs_update_spillfree (t := t) ag
                  (fun _ => rfl) (fun _ => rfl)
                  (fun _ hne hr => by
                    try simp only [ctRegPub_setReg_raw] at hr
                    rw [CtTaint.setReg_regPub_other t _ hne] at hr
                    exact hr)
                  (fun hp => by
                    try simp only [ctRegPub_setReg_raw] at hp
                    rw [CtTaint.setReg_regPub_self] at hp
                    rw [ag.1 .rsp hp])
                  (by rfl)
                  (fun hf => ag.2.2 hf)
              · rw [if_neg hadd'] at hb
                cases hb
          · rw [if_neg hrsp'] at hb
            cases hb
            exact absurd (by rfl : (Gpr.rsp == Gpr.rsp) = true) hrsp'
        · rw [if_neg hsub] at ha
          by_cases hadd : (op == .add && imm8.toNat < 128 && a.stackDepth ≥ imm8.toNat) = true
          · rw [if_pos hadd] at ha
            cases ha
            dsimp only [stepRANonCall] at hb
            by_cases hrsp' : (Gpr.rsp == Gpr.rsp) = true
            · rw [if_pos hrsp'] at hb
              by_cases hsub' : (op == .sub && imm8.toNat < 128) = true
              · rw [if_pos hsub'] at hb
                cases hb
                exact ctAgree_regs_update_spillfree (t := t) ag
                                (fun _ => rfl) (fun _ => rfl)
                                (fun _ hne hr => by
                                  try simp only [ctRegPub_setReg_raw] at hr
                                  rw [CtTaint.setReg_regPub_other t _ hne] at hr
                                  exact hr)
                                (fun hp => by
                                  try simp only [ctRegPub_setReg_raw] at hp
                                  rw [CtTaint.setReg_regPub_self] at hp
                                  rw [ag.1 Gpr.rsp hp])
                                (by rfl)
                                (fun hf => ag.2.2 hf)
              · rw [if_neg hsub'] at hb
                by_cases hadd' : (op == .add && imm8.toNat < 128 && b.stackDepth ≥ imm8.toNat) = true
                · rw [if_pos hadd'] at hb
                  cases hb
                  exact ctAgree_regs_update_spillfree (t := t) ag
                    (fun _ => rfl) (fun _ => rfl)
                    (fun _ hne hr => by
                      try simp only [ctRegPub_setReg_raw] at hr
                      rw [CtTaint.setReg_regPub_other t _ hne] at hr
                      exact hr)
                    (fun hp => by
                      try simp only [ctRegPub_setReg_raw] at hp
                      rw [CtTaint.setReg_regPub_self] at hp
                      rw [ag.1 .rsp hp])
                    (by rfl)
                    (fun hf => ag.2.2 hf)
                · rw [if_neg hadd'] at hb
                  cases hb
            · rw [if_neg hrsp'] at hb
              cases hb
              exact absurd (by rfl : (Gpr.rsp == Gpr.rsp) = true) hrsp'
          · rw [if_neg hadd] at ha
            cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · exact absurd hrsp' hrsp
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              rw [ag.1 dst hp])
            (fun hsp => by
              show (if (dst == .rsp) = true then (0 : UInt16) else t.spills) = t.spills
              by_cases hr : (dst == .rsp) = true
              · rw [if_pos hr] at hsp
                exact absurd rfl hsp
              · rw [if_neg hr])
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | aluRI32 op dst imm32 =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        have hd : dst = .rsp := beq_iff_eq.mp hrsp
        subst hd
        by_cases hsub : (op == .sub && imm32.toNat < 2 ^ 31) = true
        · rw [if_pos hsub] at ha
          cases ha
          dsimp only [stepRANonCall] at hb
          by_cases hrsp' : (Gpr.rsp == Gpr.rsp) = true
          · rw [if_pos hrsp'] at hb
            by_cases hsub' : (op == .sub && imm32.toNat < 2 ^ 31) = true
            · rw [if_pos hsub'] at hb
              cases hb
              exact ctAgree_regs_update_spillfree (t := t) ag
                (fun _ => rfl) (fun _ => rfl)
                (fun _ hne hr => by
                  try simp only [ctRegPub_setReg_raw] at hr
                  rw [CtTaint.setReg_regPub_other t _ hne] at hr
                  exact hr)
                (fun hp => by
                  try simp only [ctRegPub_setReg_raw] at hp
                  rw [CtTaint.setReg_regPub_self] at hp
                  rw [ag.1 .rsp hp])
                (by rfl)
                (fun hf => ag.2.2 hf)
            · rw [if_neg hsub'] at hb
              by_cases hadd' : (op == .add && imm32.toNat < 2 ^ 31 && b.stackDepth ≥ imm32.toNat) = true
              · rw [if_pos hadd'] at hb
                cases hb
                exact ctAgree_regs_update_spillfree (t := t) ag
                  (fun _ => rfl) (fun _ => rfl)
                  (fun _ hne hr => by
                    try simp only [ctRegPub_setReg_raw] at hr
                    rw [CtTaint.setReg_regPub_other t _ hne] at hr
                    exact hr)
                  (fun hp => by
                    try simp only [ctRegPub_setReg_raw] at hp
                    rw [CtTaint.setReg_regPub_self] at hp
                    rw [ag.1 .rsp hp])
                  (by rfl)
                  (fun hf => ag.2.2 hf)
              · rw [if_neg hadd'] at hb
                cases hb
          · rw [if_neg hrsp'] at hb
            cases hb
            exact absurd (by rfl : (Gpr.rsp == Gpr.rsp) = true) hrsp'
        · rw [if_neg hsub] at ha
          by_cases hadd : (op == .add && imm32.toNat < 2 ^ 31 && a.stackDepth ≥ imm32.toNat) = true
          · rw [if_pos hadd] at ha
            cases ha
            dsimp only [stepRANonCall] at hb
            by_cases hrsp' : (Gpr.rsp == Gpr.rsp) = true
            · rw [if_pos hrsp'] at hb
              by_cases hsub' : (op == .sub && imm32.toNat < 2 ^ 31) = true
              · rw [if_pos hsub'] at hb
                cases hb
                exact ctAgree_regs_update_spillfree (t := t) ag
                                (fun _ => rfl) (fun _ => rfl)
                                (fun _ hne hr => by
                                  try simp only [ctRegPub_setReg_raw] at hr
                                  rw [CtTaint.setReg_regPub_other t _ hne] at hr
                                  exact hr)
                                (fun hp => by
                                  try simp only [ctRegPub_setReg_raw] at hp
                                  rw [CtTaint.setReg_regPub_self] at hp
                                  rw [ag.1 Gpr.rsp hp])
                                (by rfl)
                                (fun hf => ag.2.2 hf)
              · rw [if_neg hsub'] at hb
                by_cases hadd' : (op == .add && imm32.toNat < 2 ^ 31 && b.stackDepth ≥ imm32.toNat) = true
                · rw [if_pos hadd'] at hb
                  cases hb
                  exact ctAgree_regs_update_spillfree (t := t) ag
                    (fun _ => rfl) (fun _ => rfl)
                    (fun _ hne hr => by
                      try simp only [ctRegPub_setReg_raw] at hr
                      rw [CtTaint.setReg_regPub_other t _ hne] at hr
                      exact hr)
                    (fun hp => by
                      try simp only [ctRegPub_setReg_raw] at hp
                      rw [CtTaint.setReg_regPub_self] at hp
                      rw [ag.1 .rsp hp])
                    (by rfl)
                    (fun hf => ag.2.2 hf)
                · rw [if_neg hadd'] at hb
                  cases hb
            · rw [if_neg hrsp'] at hb
              cases hb
              exact absurd (by rfl : (Gpr.rsp == Gpr.rsp) = true) hrsp'
          · rw [if_neg hadd] at ha
            cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · exact absurd hrsp' hrsp
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              rw [ag.1 dst hp])
            (fun hsp => by
              show (if (dst == .rsp) = true then (0 : UInt16) else t.spills) = t.spills
              by_cases hr : (dst == .rsp) = true
              · rw [if_pos hr] at hsp
                exact absurd rfl hsp
              · rw [if_neg hr])
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | imulRR dst src =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              simp only [Bool.and_eq_true] at hp
              rw [ag.1 dst hp.1, ag.1 src hp.2])
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => by cases hf)
    | shiftImm8 op dst shamt =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := { t with flags := false }) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ _ hr => hr)
            (fun hp => by rw [ag.1 dst hp])
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => by cases hf)
    | shiftCl op dst =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              simp only [Bool.and_eq_true] at hp
              rw [ag.1 dst hp.1, ag.1 .rcx hp.2])
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => by cases hf)
    | cmpRR lhs rhs =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      cases hb
      exact ctAgree_frame_flags ag (fun _ => rfl) (fun _ => rfl) rfl rfl
        (fun _ hr => hr) rfl
        (fun hf => by
          simp only [Bool.and_eq_true] at hf
          rw [ag.1 lhs hf.1, ag.1 rhs hf.2])
    | cmpRI8 lhs imm8 =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      cases hb
      exact ctAgree_frame_flags ag (fun _ => rfl) (fun _ => rfl) rfl rfl
        (fun _ hr => hr) rfl
        (fun hf => by rw [ag.1 lhs hf])
    | cmpRI32 lhs imm32 =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      cases hb
      exact ctAgree_frame_flags ag (fun _ => rfl) (fun _ => rfl) rfl rfl
        (fun _ hr => hr) rfl
        (fun hf => by rw [ag.1 lhs hf])
    | testSelf r =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      cases hb
      exact ctAgree_frame_flags ag (fun _ => rfl) (fun _ => rfl) rfl rfl
        (fun _ hr => hr) rfl
        (fun hf => by rw [ag.1 r hf])
    | incReg dst =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := { t with flags := false }) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ _ hr => hr)
            (fun hp => by rw [ag.1 dst hp])
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => by cases hf)
    | setccAl cc =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      cases ha
      dsimp only [stepRANonCall] at hb
      cases hb
      exact ctAgree_regs_update (t := t)
        (post := t.setReg .rax (t.flags && t.regPub .rax)) ag
        (fun _ => rfl) (fun _ => rfl) rfl rfl
        (fun _ hne hr => by
          try simp only [ctRegPub_setReg_raw] at hr
          rw [CtTaint.setReg_regPub_other t _ hne] at hr
          exact hr)
        (fun hp => by
          try simp only [ctRegPub_setReg_raw] at hp
          rw [CtTaint.setReg_regPub_self] at hp
          simp only [Bool.and_eq_true] at hp
          rw [ag.2.2 hp.1, ag.1 .rax hp.2])
        (fun _ => rfl)
        (fun hd => by cases hd)
        (fun hf => ag.2.2 hf)
    | movzxAl dst =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      dsimp only [stepRANonCall] at ha
      by_cases hrsp : (dst == .rsp) = true
      · rw [if_pos hrsp] at ha
        cases ha
      · rw [if_neg hrsp] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        by_cases hrsp' : (dst == .rsp) = true
        · rw [if_pos hrsp'] at hb
          cases hb
        · rw [if_neg hrsp'] at hb
          cases hb
          exact ctAgree_regs_update (t := t) (post := t.setReg dst (t.regPub .rax)) ag
            (fun _ => rfl) (fun _ => rfl) rfl rfl
            (fun _ hne hr => by
              try simp only [ctRegPub_setReg_raw] at hr
              rw [CtTaint.setReg_regPub_other t _ hne] at hr
              exact hr)
            (fun hp => by
              try simp only [ctRegPub_setReg_raw] at hp
              rw [CtTaint.setReg_regPub_self] at hp
              rw [ag.1 .rax hp])
            (fun _ => rfl)
            (fun hd => ctSpills_zero_of_write_rbp h (by
              dsimp only [ctWriteDst]
              rw [hd]))
            (fun hf => ag.2.2 hf)
    | loadSpill dst disp8 =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        cases hcore
        have hidx_lt : disp8.toNat / 8 - 1 < 16 := by omega
        have hdisp : 8 * (disp8.toNat / 8 - 1 + 1) = disp8.toNat := by omega
        dsimp only [stepRANonCall] at ha
        by_cases hrsp : (dst == .rsp) = true
        · rw [if_pos hrsp] at ha
          cases ha
        · rw [if_neg hrsp] at ha
          cases ha
          dsimp only [stepRANonCall] at hb
          by_cases hrsp' : (dst == .rsp) = true
          · rw [if_pos hrsp'] at hb
            cases hb
          · rw [if_neg hrsp'] at hb
            cases hb
            exact ctAgree_regs_update (t := t)
              (post := t.setReg dst (t.spillPub (disp8.toNat / 8 - 1))) ag
              (fun _ => rfl) (fun _ => rfl) rfl rfl
              (fun _ hne hr => by
                try simp only [ctRegPub_setReg_raw] at hr
                rw [CtTaint.setReg_regPub_other t _ hne] at hr
                exact hr)
              (fun hp => by
                try simp only [ctRegPub_setReg_raw] at hp
                rw [CtTaint.setReg_regPub_self] at hp
                have hread := ag.2.1 (disp8.toNat / 8 - 1) hidx_lt hp
                rw [show a.regs .rbp - BitVec.ofNat 64 disp8.toNat =
                      a.regs .rbp - BitVec.ofNat 64 (8 * (disp8.toNat / 8 - 1 + 1))
                      from by rw [hdisp],
                    show b.regs .rbp - BitVec.ofNat 64 disp8.toNat =
                      b.regs .rbp - BitVec.ofNat 64 (8 * (disp8.toNat / 8 - 1 + 1))
                      from by rw [hdisp]]
                exact hread)
              (fun _ => rfl)
              (fun hd => ctSpills_zero_of_write_rbp h (by
                dsimp only [ctWriteDst]
                rw [hd]))
              (fun hf => ag.2.2 hf)
      · cases hcore
    | storeSpill disp8 src =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        cases hcore
        have hidx_lt : disp8.toNat / 8 - 1 < 16 := by omega
        have hdisp : 8 * (disp8.toNat / 8 - 1 + 1) = disp8.toNat := by omega
        dsimp only [stepRANonCall] at ha
        cases ha
        dsimp only [stepRANonCall] at hb
        cases hb
        refine ⟨?_, ?_, ?_⟩
        · intro r hr
          rw [ctRegPub_setSpill t (disp8.toNat / 8 - 1) (t.regPub src) hidx_lt r] at hr
          exact ag.1 r hr
        · intro i hi hp
          try dsimp only
          by_cases hself : i = disp8.toNat / 8 - 1
          · subst hself
            have hsrc : t.regPub src = true := by
              rwa [CtTaint.setSpill_spillPub_self t (disp8.toNat / 8 - 1) (t.regPub src)
                hidx_lt] at hp
            rw [show a.regs .rbp - BitVec.ofNat 64 (8 * (disp8.toNat / 8 - 1 + 1)) =
                  a.regs .rbp - BitVec.ofNat 64 disp8.toNat from by rw [hdisp],
                show b.regs .rbp - BitVec.ofNat 64 (8 * (disp8.toNat / 8 - 1 + 1)) =
                  b.regs .rbp - BitVec.ofNat 64 disp8.toNat from by rw [hdisp],
                readMem64Le_writeMem64Le_eq, readMem64Le_writeMem64Le_eq]
            exact ag.1 src hsrc
          · have hp' : t.spillPub i = true := by
              rwa [CtTaint.setSpill_spillPub_other t (t.regPub src) hi hself] at hp
            rw [show a.regs .rbp - BitVec.ofNat 64 disp8.toNat =
                  a.regs .rbp - BitVec.ofNat 64 (8 * (disp8.toNat / 8 - 1 + 1))
                  from by rw [hdisp],
                show b.regs .rbp - BitVec.ofNat 64 disp8.toNat =
                  b.regs .rbp - BitVec.ofNat 64 (8 * (disp8.toNat / 8 - 1 + 1))
                  from by rw [hdisp],
                readMem64Le_writeMem64Le_disjoint a.mem _ _ _
                  (spill_slot_rangesDisjoint hi hidx_lt hself),
                readMem64Le_writeMem64Le_disjoint b.mem _ _ _
                  (spill_slot_rangesDisjoint hi hidx_lt hself)]
            exact ag.2.1 i hi hp'
        · intro hf
          rw [ctFlags_setSpill t (disp8.toNat / 8 - 1) (t.regPub src) hidx_lt] at hf
          exact ag.2.2 hf
      · cases hcore
    | loadMemIdx dst base idx =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · cases hcore
        dsimp only [stepRANonCall] at ha
        by_cases hread : inAnyRangeSpanB (a.regs base + a.regs idx) 8 rr = true
        · by_cases hrsp : (dst == .rsp) = true
          · rw [if_pos hread, if_pos hrsp] at ha
            cases ha
          · rw [if_pos hread, if_neg hrsp] at ha
            cases ha
            dsimp only [stepRANonCall] at hb
            by_cases hread' : inAnyRangeSpanB (b.regs base + b.regs idx) 8 rr = true
            · by_cases hrsp' : (dst == .rsp) = true
              · rw [if_pos hread', if_pos hrsp'] at hb
                cases hb
              · rw [if_pos hread', if_neg hrsp'] at hb
                cases hb
                exact ctAgree_regs_update (t := t) (post := t.setReg dst false) ag
                  (fun _ => rfl) (fun _ => rfl) rfl rfl
                  (fun _ hne hr => by
                    try simp only [ctRegPub_setReg_raw] at hr
                    rw [CtTaint.setReg_regPub_other t false hne] at hr
                    exact hr)
                  (fun hp => by
                    try simp only [ctRegPub_setReg_raw] at hp
                    rw [CtTaint.setReg_regPub_self] at hp
                    cases hp)
                  (fun _ => rfl)
                  (fun hd => ctSpills_zero_of_write_rbp h (by
                    dsimp only [ctWriteDst]
                    rw [hd]))
                  (fun hf => ag.2.2 hf)
            · rw [if_neg hread'] at hb
              cases hb
        · rw [if_neg hread] at ha
          cases ha
      · cases hcore
    | storeMemIdx base idx src =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · cases hcore
        dsimp only [stepRANonCall] at ha
        by_cases hwr : inAnyRangeSpanB (a.regs base + a.regs idx) 8 wr = true
        · rw [if_pos hwr] at ha
          cases ha
          dsimp only [stepRANonCall] at hb
          by_cases hwr' : inAnyRangeSpanB (b.regs base + b.regs idx) 8 wr = true
          · rw [if_pos hwr'] at hb
            cases hb
            refine ⟨?_, ?_, ?_⟩
            · intro r hr
              exact ag.1 r hr
            · intro i hi hp
              try dsimp only
              rw [readMem64Le_writeMem64Le_authorized (t := t) (s := a) (writable := wr)
                    (m := a.mem) (addr := a.regs base + a.regs idx) (v := a.regs src)
                    pa hwr hi hp,
                  readMem64Le_writeMem64Le_authorized (t := t) (s := b) (writable := wr)
                    (m := b.mem) (addr := b.regs base + b.regs idx) (v := b.regs src)
                    pb hwr' hi hp]
              exact ag.2.1 i hi hp
            · intro hf
              exact ag.2.2 hf
          · rw [if_neg hwr'] at hb
            cases hb
        · rw [if_neg hwr] at ha
          cases ha
      · cases hcore
    | jccRel32 cc rel32 =>
      dsimp only [ctStepInstCore] at hcore
      split at hcore
      · cases hcore
        have fa := ctJccStep_frame ha
        have fb := ctJccStep_frame hb
        exact ctAgree_frame_flags ag
          (fun r => congrFun fa.1 r) (fun r => congrFun fb.1 r)
          fa.2.2 fb.2.2 (fun _ hr => hr) rfl
          (fun hf => by rw [fa.2.1, fb.2.1]; exact ag.2.2 hf)
      · cases hcore
    | jmpRel32 rel32 =>
      dsimp only [ctStepInstCore] at hcore
      cases hcore
      have fa := ctJmpStep_frame ha
      have fb := ctJmpStep_frame hb
      exact ctAgree_frame_flags ag
        (fun r => congrFun fa.1 r) (fun r => congrFun fb.1 r)
        fa.2.2 fb.2.2 (fun _ hr => hr) rfl
        (fun hf => by rw [fa.2.1, fb.2.1]; exact ag.2.2 hf)

end NobleWholeProtocolCryptoByteProof

#print axioms NobleWholeProtocolCryptoByteProof.ctNonCall_agree
