import NobleNativeSrc
import NobleMemFillSource

/-!
Writable-output pilot proof for `fixtures/pilot/mem_fill.nssa`
(`compile-store-world-regalloc`, 47 B, 13 instructions, 5 fragments):

1. Independently pinned behavioral specification `memFillSpec`:
   - Every byte in `[outBase, outBase + len)` equals `some fillByte` in caller-visible
     final memory (`callerVisibleMem`).
   - Every byte in the writable buffer tail `[outBase + len, outBase + outSize)` is
     preserved unchanged from entry memory.
   - Every byte in the read-only guard region `[roBase, roBase + roSize)` is preserved
     unchanged from entry memory.
2. End-to-end `mem_fill_run` combining `validate_run_bound`, `source_spec`, and
   `source_measure_bound` to certify strict `ImageBound`, scalar return `rax = len`,
   `memFillSpec` final-memory agreement & preservation, and computable inclusive
   native-instruction bound `insns ≤ insnBound layout (len + 3)`.
3. Mutant negative control (`neg_mutant_rejected_by_validator`,
   `neg_mutant_right_rax_wrong_memory`): mutating `and r10, 0xff` -> `and r10, 0x00`
   produces a well-formed strictly-bound x86-64 image that returns the EXACT right
   scalar `rax = len` while writing `0x00` instead of `0x42`, failing both the
   validator and `memFillSpec`.
4. Out-of-footprint write negative controls (`neg_oob_write_past_writable_region`,
   `neg_oob_write_readonly_region`, `neg_oob_write_outside_regions_and_stack`,
   `neg_oob_overrun_run_fails`): any write outside both the declared writable region
   and the private stack frame faults in `NobleRegionMachine` and fails `evalG`.
-/
set_option autoImplicit false
namespace NoblePilot.MemFill
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Refine
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth)

/-- The `mem_fill` call contract: a read-only caller region at `rdi` and a writable
output buffer at `rsi` (accepting either initialized caller bytes or uninitialized
scratch bytes). -/
def memFillCall (regs : RegFile) (stackMem0 : Mem) (ro : Array UInt8) (out0 : Buf) : Call :=
  ⟨regs, stackMem0, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
    ro.map some ++ out0⟩

/-- Independently pinned behavioral specification for `mem_fill`:
1. Every byte in `[outBase, outBase + len)` holds `some fillByte` in caller-visible memory.
2. Every byte in `[outBase + len, outBase + outSize)` is preserved unchanged.
3. Every byte in `[roBase, roBase + roSize)` is preserved unchanged. -/
def memFillSpec (a : Call) (roBase outBase : W) (roSize outSize len : Nat) (fillByte : UInt8)
    (heap : Buf) : Prop :=
  (∀ i, i < len → callerVisibleMem a heap (outBase + w i) = some fillByte) ∧
  (∀ i, len ≤ i → i < outSize →
    callerVisibleMem a heap (outBase + w i) = callerVisibleMem a a.heap0 (outBase + w i)) ∧
  (∀ i, i < roSize →
    callerVisibleMem a heap (roBase + w i) = callerVisibleMem a a.heap0 (roBase + w i))

/-- Closed-form source-level sync-segment bound for `mem_fill`. -/
def memFillSourceBound (len : Nat) : Nat := len + 3

set_option maxRecDepth 100000 in
/-- The 47-byte `mem_fill` image strictly binds to its raw bytes and refines its
NSSA source under the lowering's hints. -/
theorem validated :
    validateBound layout (imageBytes layout.image) hints source 100000 = true := by
  decide +kernel

/-- Exact layout constants for the 47-byte `mem_fill` regalloc build:
5 fragments, max 6 instructions/fragment, 13 total instructions, `A(L) = 30`, `B(L) = 6`. -/
theorem layout_constants_eq :
    layoutConstants layout = ⟨5, 6, 5, 13, 30, 6⟩ := by
  decide

/-! ### Region placement helpers -/

section
variable {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}

private theorem call_parts (hv : valid layout (memFillCall regs stk ro out0) = true) :
    (regs .rdi).toNat + ro.size ≤ 2^64 ∧
    (regs .rsi).toNat + out0.size ≤ 2^64 ∧
    ((regs .rdi).toNat + ro.size ≤ (regs .rsi).toNat ∨
      (regs .rsi).toNat + out0.size ≤ (regs .rdi).toNat) := by
  simp only [valid, memFillCall, total, disjoint, apart, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  omega

private theorem locate_ro (hv : valid layout (memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < ro.size) :
    locate (memFillCall regs stk ro out0).regions 0 (regs .rdi + w i).toNat 1 = some (i, false) := by
  obtain ⟨h1, -, -⟩ := call_parts hv
  have hj : (regs .rdi + w i).toNat = (regs .rdi).toNat + i := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rdi).toNat + i) &&
      decide ((regs .rdi).toNat + i + 1 ≤ (regs .rdi).toNat + ro.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [memFillCall, locate, hj, c1, ↓reduceIte]
  simp

private theorem locate_out (hv : valid layout (memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < out0.size) :
    locate (memFillCall regs stk ro out0).regions 0 (regs .rsi + w i).toNat 1 =
      some (ro.size + i, true) := by
  obtain ⟨-, h2, h3⟩ := call_parts hv
  have hj : (regs .rsi + w i).toNat = (regs .rsi).toNat + i := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rsi).toNat + i) &&
      decide ((regs .rsi).toNat + i + 1 ≤ (regs .rdi).toNat + ro.size)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide ((regs .rsi).toNat ≤ (regs .rsi).toNat + i) &&
      decide ((regs .rsi).toNat + i + 1 ≤ (regs .rsi).toNat + out0.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [memFillCall, locate, hj, c1, c2, Bool.false_eq_true, ↓reduceIte]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

private theorem storeFits_out (hv : valid layout (memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < out0.size) :
    storeFits (memFillCall regs stk ro out0) (regs .rsi + w i) 1 = true ∧
    heapOff (memFillCall regs stk ro out0) (regs .rsi + w i) 1 = ro.size + i := by
  have hloc := locate_out hv hi
  simp only [storeFits, heapOff, hloc, and_self]

/-! ### Source-level functional correctness & closed-form measure bound -/

theorem source_measure_bound (a0 a1 a2 a3 : W) (mem0 : SMem) :
    sourceMeasure source a0 a1 a2 a3 mem0 ≤ memFillSourceBound a2.toNat := by
  unfold sourceMeasure memFillSourceBound source
  dsimp only
  simp only [evalSegs, NobleBoundedBreakSem.evalSWBreakStmt, upd_apply, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, X86_64CallLinkSem.initSlotEnv]
  have hiter := iterSegs_of_noLoops (body := loop0) (by decide) 6 0 a2.toNat
    (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot
        (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.initSlotEnv a0 a1 a2 a3) 4 0xff#64)
        5 (evalScalarBinOp .band a3 0xff#64))
      6 0#64)
    ⟨mem0⟩
  omega

private theorem loop0_inv (hv : valid layout (memFillCall regs stk ro out0) = true)
    {len : Nat} (hlen : len ≤ out0.size) (hrcx : (regs .rdx).toNat = len) (mem0 : SMem) :
    let a := memFillCall regs stk ro out0
    let fillWord : W := regs .rcx &&& 0xff#64
    let fillByte : UInt8 := fillWord.toNat.toUInt8
    let env0 := X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
        4 0xff#64)
      5 fillWord
    let res := loopRes a 2 6 loop0 env0 ⟨mem0⟩ ⟨fun _ => false, true⟩
    res.1 2 = regs .rdx ∧
    res.2.2.ok = true ∧
    (∀ i, i < len → res.2.1.mem (regs .rsi + w i) = fillByte ∧ res.2.2.init (ro.size + i) = true) ∧
    (∀ i, len ≤ i → res.2.2.init (ro.size + i) = false) := by
  intro a fillWord fillByte env0 res
  obtain ⟨-, h2, -⟩ := call_parts hv
  let Inv : Nat → SEnv → World → Gh → Prop := fun k e mw g =>
    e 1 = regs .rsi ∧
    e 2 = regs .rdx ∧
    e 5 = fillWord ∧
    e 6 = BitVec.ofNat 64 k ∧
    g.ok = true ∧
    (∀ i, i < k → mw.mem (regs .rsi + w i) = fillByte ∧ g.init (ro.size + i) = true) ∧
    (∀ i, k ≤ i → g.init (ro.size + i) = false)
  have hrun := loop_inv (A := a) (cnt := 2) (it := 6) (body := loop0) (env := env0)
    (mw := ⟨mem0⟩) (g := ⟨fun _ => false, true⟩) Inv (N := len)
    (by simp only [env0, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          X86_64CallLinkSem.initSlotEnv, hrcx])
    (fun k e mw g hk ⟨h1, h2e, h5, h6, hok, hdone, htail⟩ => by
      have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
        storeFits_out hv (i := k) (by omega)
      have hwk : BitVec.ofNat 64 k = w k := rfl
      refine ⟨rfl, ?_⟩
      simp only [stepG, evalG, loop0, h1, h5, h6, hwk, Gh.store, X86_64StoreWorldSem.StoreWidth.byteWidth,
        hsf.1, hsf.2, hok, beq_self_eq_true, Bool.and_self]
      refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
      · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h1]
      · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2e]
      · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h5]
      · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, w]
        omega
      · intro i hi
        by_cases hik : i = k
        · subst hik
          refine ⟨?_, ?_⟩
          · have hs := store_at (sw' := .u8) (n := 1) rfl mw.mem (regs .rsi + w i) fillWord 0 (by decide)
            simp only [w, BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at hs
            exact hs
          · simp
        · have hilt : i < k := by omega
          have hne : regs .rsi + w i ≠ regs .rsi + w k := by
            intro he
            have := congrArg BitVec.toNat he
            rw [toNat_add_w (by omega), toNat_add_w (by omega)] at this
            omega
          have hs := store_other (sw' := .u8) (n := 1) rfl mw.mem (regs .rsi + w k) fillWord
            (regs .rsi + w i) (fun j hj => by
              have : j = 0 := by omega
              subst this; simp [w, hne])
          dsimp only
          rw [hs]
          exact ⟨(hdone i hilt).1, by simp [(hdone i hilt).2]⟩
      · intro i hi
        have hprev := htail i (by omega)
        have hne : ¬ (ro.size + k ≤ ro.size + i ∧ ro.size + i < ro.size + k + 1) := by omega
        simp only [hprev, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega)
    ⟨by simp [env0, X86_64CallLinkSem.initSlotEnv],
     by simp [env0, X86_64CallLinkSem.initSlotEnv],
     by simp [env0],
     by simp,
     rfl,
     fun _ hi => absurd hi (Nat.not_lt_zero _),
     fun _ _ => rfl⟩
  exact ⟨hrun.2.1, hrun.2.2.2.2.1, hrun.2.2.2.2.2.1, hrun.2.2.2.2.2.2⟩

/-- End-to-end verified execution of `mem_fill` for EVERY valid call with `len ≤ out0.size`:
- Strict image binding (`ImageBound layout (imageBytes layout.image) = true`).
- Exact computable fragment bound `fragBound layout (len + 3)` and inclusive native-instruction
  bound `insns ≤ insnBound layout (len + 3)` (`= 30 * (len + 3) + 6`).
- Full `Returned` contract (return-slot integrity on arbitrary `stk`, stack/callee-saved
  restoration, scalar return `rax = len`, and `FinalMem`).
- Independently pinned `memFillSpec` (every filled byte equals `val & 0xff`, every tail
  output byte and every read-only guard byte preserved unchanged). -/
theorem mem_fill_run (hv : valid layout (memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a := memFillCall regs stk ro out0
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := memFillSourceBound len
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout Smax ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout Smax ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout Smax ∧
      u.ok = true ∧
      u.returned = some (readMem64Le stk (regs .rsp)) ∧
      u.r .rax = regs .rdx ∧
      u.r .rsp = regs .rsp + 8 ∧
      memFillSpec a (regs .rdi) (regs .rsi) ro.size out0.size len fillByte u.heap := by
  intro a len fillByte Smax
  have hloop := loop0_inv hv hlen rfl (memOf a)
  have hevg : evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩ =
      ((loopRes a 2 6 loop0
        (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot
            (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
            4 0xff#64)
          5 (regs .rcx &&& 0xff#64))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩).1,
       (loopRes a 2 6 loop0
        (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot
            (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
            4 0xff#64)
          5 (regs .rcx &&& 0xff#64))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.1,
       .cont,
       (loopRes a 2 6 loop0
        (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot
            (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
            4 0xff#64)
          5 (regs .rcx &&& 0xff#64))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2) := by
    simp only [source, evalG, loopRes, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, evalScalarBinOp, X86_64CallLinkSem.initSlotEnv]
  have hok : (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true := by
    change (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true
    rw [hevg]; exact hloop.2.1
  obtain ⟨_, hib, u, insns, hexec, hrun, hinsns, ret⟩ :=
    validate_run_bound validated hv (memOf_callMem hv) hok
  have hS : sourceMeasure source (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) (memOf a) ≤ Smax :=
    source_measure_bound (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) (memOf a)
  have hfrag_mono : fragBound layout
      (sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)) ≤
      fragBound layout Smax := by
    simp only [fragBound, show a.regs = regs from rfl]
    have := Nat.mul_le_mul_left (layoutConstants layout).maxStepFrags hS
    omega
  have hinsn_mono : insnBound layout
      (sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)) ≤
      insnBound layout Smax := by
    simp only [insnBound, show a.regs = regs from rfl]
    have := Nat.mul_le_mul_left (layoutConstants layout).insnPerSeg hS
    omega
  have hag := evalG_agree a source.body
    (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
    ⟨memOf a⟩ ⟨fun _ => false, true⟩
  rw [hevg] at hag
  have hres1 : (NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)).1 = regs .rdx := by
    simp only [NobleBoundedBreakSem.evalSWBreakProg, show a.regs = regs from rfl, source] at hag ⊢
    rw [hag]
    exact hloop.1
  have hres2 : (NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)).2 =
      (loopRes a 2 6 loop0
        (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot
            (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
            4 0xff#64)
          5 (regs .rcx &&& 0xff#64))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.1.mem := by
    simp only [NobleBoundedBreakSem.evalSWBreakProg, show a.regs = regs from rfl, source] at hag ⊢
    rw [hag]
  have hinit_eq : (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init =
      (loopRes a 2 6 loop0
        (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot
            (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
            4 0xff#64)
          5 (regs .rcx &&& 0xff#64))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.init := by
    change (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init = _
    rw [hevg]
  refine ⟨hib, u, insns,
    fun f hf => hexec f (Nat.le_trans hfrag_mono hf),
    fun f hf => hrun f (Nat.le_trans hfrag_mono hf),
    Nat.le_trans hinsns hinsn_mono,
    ret.ok, ret.ret, by rw [ret.rax, hres1], ret.rsp, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hloc := locate_out hv (show i < out0.size by omega)
    have hdef := ret.mem.defined (regs .rsi + w i) (ro.size + i) true hloc
      (Or.inl (by rw [hinit_eq]; exact (hloop.2.2.1 i hi).2))
    rw [hdef, hres2, (hloop.2.2.1 i hi).1]
  · intro i hge hi
    have hloc := locate_out hv hi
    exact ret.mem.unwritten_heap (regs .rsi + w i) (ro.size + i) true hloc
      (by rw [hinit_eq]; exact hloop.2.2.2 i hge)
  · intro i hi
    have hloc := locate_ro hv hi
    exact ret.mem.ro_heap (regs .rdi + w i) i hloc

end

/-! ### Mutant & out-of-footprint negative controls -/

/-- Mutant fragment `b000`: replaces `and r10, 0xff` with `and r10, 0x00`, so the
kernel returns the exact right scalar `rax = len` while writing `0x00` bytes. -/
def mutantB000 : Fragment := ⟨0x0, [
    0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xc8, 0x4d, 0x89, 0xc2, 0x49, 0x81, 0xe2, 0x00,
    0x00, 0x00, 0x00, 0x45, 0x31, 0xc0]⟩

def mutantImage : List Fragment := [mutantB000, b016, b01f, b023, b02b]

def mutantLayout : Layout := ⟨mutantImage, [], 0⟩

/-- Concrete valid call: 2-byte read-only guard at `0x2000`, 4-byte writable output
at `0x3000`, `len = 4`, fill byte `val = 0x42`, entry `rsp = 0x8008`. -/
def probeRegs (len : W) : RegFile := fun r => match r with
  | .rdi => 0x2000#64
  | .rsi => 0x3000#64
  | .rdx => len
  | .rcx => 0x42#64
  | .rsp => 0x8008#64
  | _ => 0x100#64

def probeRo : Array UInt8 := #[0xAA, 0xBB]
def probeOut : Buf := #[some 0x11, some 0x22, some 0x33, some 0x44]
def probeCall : Call := memFillCall (probeRegs 4#64) (fun _ => 0x55) probeRo probeOut
def probeCallOverrun : Call := memFillCall (probeRegs 5#64) (fun _ => 0x55) probeRo probeOut

theorem probeCall_valid : valid layout probeCall = true := by decide +kernel

/-- Mutant negative control (a): the mutated image is well-formed and strictly bound. -/
theorem neg_mutant_imageBound_ok :
    ImageBound mutantLayout (imageBytes mutantImage) = true := by
  decide

set_option maxRecDepth 100000 in
/-- Mutant negative control (b): the validator rejects the mutated image even though
it computes the right scalar return value `rax = len`. -/
theorem neg_mutant_rejected_by_validator :
    validateBound mutantLayout (imageBytes mutantImage) hints source 100000 = false := by
  decide +kernel

/-- Mutant negative control (c): on `probeCall` (`len = 4`, `val = 0x42`), the mutant
returns the exact right scalar `rax = 4` with intact stack pointer, yet writes `0x00`
instead of `0x42` and FAILS the behavioral final-memory specification `memFillSpec`. -/
theorem neg_mutant_right_rax_wrong_memory :
    ∃ u, runMachine mutantLayout probeCall 64 (entry probeCall) = some u ∧
      u.ok = true ∧
      u.r .rax = 4#64 ∧
      u.r .rsp = probeCall.sp + 8 ∧
      callerVisibleMem probeCall u.heap (probeCall.regs .rsi + w 0) = some 0x00 ∧
      ¬ memFillSpec probeCall (probeCall.regs .rdi) (probeCall.regs .rsi) 2 4 4 0x42 u.heap := by
  have hrun : (runMachine mutantLayout probeCall 64 (entry probeCall)).isSome = true := by decide +kernel
  cases hm : runMachine mutantLayout probeCall 64 (entry probeCall) with
  | none => rw [hm] at hrun; cases hrun
  | some u =>
    have hok : u.ok = true := by
      have : (runMachine mutantLayout probeCall 64 (entry probeCall)).map Cpu.ok = some true := by
        decide +kernel
      rw [hm] at this; exact Option.some.inj this
    have hrax : u.r .rax = 4#64 := by
      have : (runMachine mutantLayout probeCall 64 (entry probeCall)).map (fun s => s.r .rax) = some 4#64 := by
        decide +kernel
      rw [hm] at this; exact Option.some.inj this
    have hrsp : u.r .rsp = probeCall.sp + 8 := by
      have : (runMachine mutantLayout probeCall 64 (entry probeCall)).map (fun s => s.r .rsp) =
          some (probeCall.sp + 8) := by decide +kernel
      rw [hm] at this; exact Option.some.inj this
    have hbyte : callerVisibleMem probeCall u.heap (probeCall.regs .rsi + w 0) = some 0x00 := by
      have : (runMachine mutantLayout probeCall 64 (entry probeCall)).bind
          (fun s => callerVisibleMem probeCall s.heap (probeCall.regs .rsi + w 0)) = some 0x00 := by
        decide +kernel
      rw [hm] at this; exact this
    refine ⟨u, rfl, hok, hrax, hrsp, hbyte, ?_⟩
    intro hspec
    have h0 := hspec.1 0 (by decide)
    rw [hbyte] at h0
    cases h0

/-- Out-of-footprint negative control (a): a byte write 1 byte past the writable output
region `[0x3000, 0x3004)` faults in `NobleRegionMachine` and fails `storeFits`. -/
theorem neg_oob_write_past_writable_region :
    (step layout probeCall (entry probeCall) (.store true ⟨.rsi, none, 4#64⟩ .rcx)).ok = false ∧
    storeFits probeCall (probeCall.regs .rsi + 4#64) 1 = false := ⟨rfl, rfl⟩

/-- Out-of-footprint negative control (b): a byte write into the read-only guard region
`[0x2000, 0x2002)` faults in `NobleRegionMachine` and fails `storeFits`. -/
theorem neg_oob_write_readonly_region :
    (step layout probeCall (entry probeCall) (.store true ⟨.rdi, none, 0#64⟩ .rcx)).ok = false ∧
    storeFits probeCall (probeCall.regs .rdi) 1 = false := ⟨rfl, rfl⟩

/-- Out-of-footprint negative control (c): a write outside BOTH all declared regions
and the private stack frame (`0x5000`) faults in `NobleRegionMachine`, and an overrun
call (`len = 5` on a 4-byte output buffer) fails both `runMachine` and `evalG`. -/
theorem neg_oob_write_outside_regions_and_stack :
    (step layout probeCall (entry probeCall) (.store true ⟨.rsi, none, 0x2000#64⟩ .rcx)).ok = false ∧
    runMachine layout probeCallOverrun 64 (entry probeCallOverrun) = none ∧
    (evalG probeCallOverrun source.body
      (X86_64CallLinkSem.initSlotEnv (probeCallOverrun.regs .rdi) (probeCallOverrun.regs .rsi)
        (probeCallOverrun.regs .rdx) (probeCallOverrun.regs .rcx))
      ⟨memOf probeCallOverrun⟩ ⟨fun _ => false, true⟩).2.2.2.ok = false :=
  ⟨rfl, by decide, by decide⟩

end NoblePilot.MemFill
