import NobleRegionBridge

/-!
# Step 7B: Broader Model Migrations Under Step 4 Invariants (`NobleModelMigrations`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).

Migrates the remaining 3 admitted x86-64 models from `NobleRegionMachine` one at a time,
each under Step 4's explicit 7 invariants (`FlagLivenessInv`, `MemPermInv`, `InitReadInv`,
`StackRepInv`, `RetContInv`, `FaultInv`, `ResourceAccInv`):

1. **Model 2 (`NobleRegionMachine -> X86_64RegAllocSem`):**
   - `BridgeToRegAllocRel`, `bridge_to_regalloc_entry`, `bridge_to_regalloc_step`,
     `bridge_to_regalloc_transfer` (handling halt-on-return semantics explicitly:
     `stFin.regs .rsp = a.sp` vs `u.r .rsp = a.sp + 8#64`, with intact `[a.sp, a.sp + 8)`
     return slot equal to `readMem64Le a.stackMem0 a.sp`), transferring to BOTH
     `X86_64FlagSafety.execX86StrictFlags` AND `X86_64RegAllocSem.execX86`.
   - Concrete instance: `bridge_regalloc_inst_spilling_leaf` (spilling leaf with `[rbp - 8]` /
     `[rbp - 16]` spills, read-only `[rdi + rcx]` 64-bit load, writable `[rsi + rdx]` 64-bit
     store, arbitrary `stackMem0 : Mem` and `mem0 : Mem`).

2. **Model 3 (`NobleRegionMachine -> X86_64StoreWorldSem`):**
   - `BridgeToStoreWorldRel`, `bridge_to_storeworld_entry`, `bridge_to_storeworld_step`,
     `bridge_to_storeworld_transfer`, transferring with strict flag-clearing correspondence via
     `X86_64FlagSafety` to ALL FOUR `StoreWorld` execution relations:
     `ExecStoreWorldStrictFlags`, `ExecStoreWorld`, `ExecStoreWorldLinkedStrictFlags`, and
     `ExecStoreWorldLinked`.
   - Concrete instance: `bridge_storeworld_inst` (`push rbx`, `sub rsp, 16`, flag-sensitive
     branch, flag-clearing arithmetic + fresh `test`, mutable byte store to writable region,
     `add rsp, 16`, `pop rbx`, `ret`, arbitrary `stackMem0 : Mem`, `mem0 : Mem`, `havoc`).

3. **Model 4 (`NobleRegionMachine -> X86_64CallLinkSem`):**
   - `BridgeToCallLinkRel`, `bridge_to_calllink_entry`, `bridge_to_calllink_step`,
     `bridge_to_calllink_transfer` (with concrete call-link state & callee-table correspondence
     `CalleeTableCorresp`), transferring to `ExecCallLinkStrictFlags`, `ExecCallLink`, and
     `ExecLinkedBinary`.
   - Concrete instance: `bridge_calllink_inst` (concrete caller invoking a
     `bridge_to_calllink_transfer`-promoted `NobleRegionMachine` callee placed in one contiguous
     linked image, proved across `ExecCallLinkStrictFlags`, `ExecCallLink`, `ExecLinkedBinary`,
     and `ExecLinkedBinaryResource` with exact inclusive native-instruction total).
-/

set_option autoImplicit false

namespace NobleModelMigrations

open X86_64RegAllocSem hiding Mem
open X86_64ScalarSuperoptSem
open NobleMemSem
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem
open X86_64FlagSafety
open X86_64FlagSafety.CallLinkAndStoreWorld
open NobleNative
open NobleNative.Refine
open NobleRegionBridge

/-! ============================================================================
    SECTION 0: Shared Factored BitVec, Memory, Flag & Stack Helpers (8 MiB Safe)
    ============================================================================ -/

private theorem valid_stack_parts_m {L : Layout} {a : Call} (hv : valid L a = true) :
    L.frame ≤ a.sp.toNat ∧ a.sp.toNat % 16 = 8 ∧ a.sp.toNat + 8 < 2 ^ 64 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.2, hv.1.2, hv.2⟩

private theorem w_of_toNat_m (p : W) : w p.toNat = p := by
  apply BitVec.eq_of_toNat_eq
  exact w_toNat p.toNat p.isLt

private theorem ofNat_add_ofNat_m (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

private theorem sub_w_add_w_cancel_m (sp : W) (d k : Nat) (h : k ≤ d) :
    sp - w d + w k = sp - w (d - k) := by
  have hd : w d = w (d - k) + w k := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_ofNat, BitVec.toNat_add]
    rw [← Nat.add_mod, Nat.sub_add_cancel h]
  rw [hd, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem sub_w_sub_w_m (sp : W) (d k : Nat) :
    sp - w d - w k = sp - w (d + k) := by
  rw [BitVec.sub_sub]
  congr 1
  exact ofNat_add_ofNat_m d k

private theorem testBit_of_lt_two_pow_m {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.and_zero,
    bne_self_eq_false]

private theorem bv8_getLsbD_ge_m (b : BitVec 8) (i : Nat) (h : 8 ≤ i) : b.getLsbD i = false := by
  rw [← BitVec.testBit_toNat]
  have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
  have hlt := b.isLt
  exact testBit_of_lt_two_pow_m (by omega)

private theorem signExtend_lt128_m (v : BitVec 8) (h : v.toNat < 128) :
    v.signExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat]
  simp only [decide_eq_true hi, Bool.true_and]
  by_cases hi8 : i < 8
  · simp only [hi8, ↓reduceIte, BitVec.getLsbD_eq_getElem]
    rw [BitVec.getElem_eq_testBit_toNat]
  · simp only [hi8, ↓reduceIte]
    have hmsb : v.msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_false_iff_not]
      change ¬ (2 ^ 7 ≤ v.toNat)
      omega
    have hpow : 128 ≤ 2 ^ i :=
      Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hmsb, testBit_of_lt_two_pow_m (by omega)]

private theorem signExtend32_lt2p31_m (v : BitVec 32) (h : v.toNat < 2 ^ 31) :
    v.signExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat]
  simp only [decide_eq_true hi, Bool.true_and]
  by_cases hi32 : i < 32
  · simp only [hi32, ↓reduceIte, BitVec.getLsbD_eq_getElem]
    rw [BitVec.getElem_eq_testBit_toNat]
  · simp only [hi32, ↓reduceIte]
    have hmsb : v.msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_false_iff_not]
      change ¬ (2 ^ 31 ≤ v.toNat)
      omega
    have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hmsb, testBit_of_lt_two_pow_m (by omega)]

private theorem applyRel32_eq_some_int {nextPc tgt : Nat} {d : BitVec 32}
    (h : applyRel32 nextPc d = some tgt) :
    (nextPc : Int) + d.toInt = (tgt : Int) := by
  unfold applyRel32 at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hge
    simp only [Option.some.injEq] at h
    rw [← h]
    omega

private theorem shr8_shl8_eq_mask_m (x : BitVec 64) :
    ((x >>> 8) <<< 8) = x &&& 0xffffffffffffff00#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : ∀ (j : Fin 64), (0xffffffffffffff00#64 : BitVec 64).getLsbD j.val = decide (8 ≤ j.val) := by
    decide
  have hm := hmask ⟨i, hi⟩
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    decide_eq_true hi, Bool.true_and, hm]
  by_cases hi8 : i < 8
  · have hnot : ¬ (8 ≤ i) := by omega
    simp [hi8, hnot]
  · have hge : 8 ≤ i := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hi8, hge, hadd]

private theorem movzxAl_mask_m (x : BitVec 64) :
    BitVec.zeroExtend 64 (x.extractLsb' 0 8) = x &&& 255#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
    decide_eq_true hi, Bool.true_and, Nat.zero_add]
  by_cases hi8 : i < 8
  · have hm : (255#64 : BitVec 64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hi8, hm]
  · have hm : (255#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [decide_eq_true hi, Bool.true_and]
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      exact testBit_of_lt_two_pow_m (by omega)
    simp [hi8, hm]

private theorem setcc_val_eq_m (b : Bool) :
    (if b then 1#64 else 0#64) = BitVec.ofNat 64 b.toNat := by
  cases b <;> rfl

private theorem readMem64Le_eq_readU64_m (m : Mem) (addr : BitVec 64) :
    readMem64Le m addr = readU64 m addr := by
  simp only [readMem64Le, readU64, BitVec.add_zero]
  rfl

private theorem writeMem64Le_eq_writeU64_m (m : Mem) (addr val : BitVec 64) :
    writeMem64Le m addr val = writeU64 m addr val := by
  funext a
  have hne : ∀ (j k : Nat), j < 8 → k < 8 → j ≠ k →
      addr + BitVec.ofNat 64 j ≠ addr + BitVec.ofNat 64 k := by
    intro j k hj hk hjk heq
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have := addr.isLt; omega
  have hne0 : ∀ k, 0 < k → k < 8 → addr ≠ addr + BitVec.ofNat 64 k := fun k hk1 hk2 heq =>
    hne 0 k (by decide) hk2 (by omega) (by simpa using heq)
  unfold writeMem64Le writeU64 writeU8Bv writeU8
  by_cases h0 : a = addr
  · rw [h0]
    simp [beq_false_of_ne (hne0 1 (by decide) (by decide)),
      beq_false_of_ne (hne0 2 (by decide) (by decide)),
      beq_false_of_ne (hne0 3 (by decide) (by decide)),
      beq_false_of_ne (hne0 4 (by decide) (by decide)),
      beq_false_of_ne (hne0 5 (by decide) (by decide)),
      beq_false_of_ne (hne0 6 (by decide) (by decide)),
      beq_false_of_ne (hne0 7 (by decide) (by decide))]
  · by_cases h1 : a = addr + 1#64
    · rw [h1]
      simp [beq_false_of_ne (Ne.symm (hne0 1 (by decide) (by decide))),
        beq_false_of_ne (hne 1 2 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne 1 3 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne 1 4 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne 1 5 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne 1 6 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hne 1 7 (by decide) (by decide) (by decide))]
    · by_cases h2 : a = addr + 2#64
      · rw [h2]
        simp [beq_false_of_ne (Ne.symm (hne0 2 (by decide) (by decide))),
          beq_false_of_ne (hne 2 1 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hne 2 3 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hne 2 4 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hne 2 5 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hne 2 6 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hne 2 7 (by decide) (by decide) (by decide))]
      · by_cases h3 : a = addr + 3#64
        · rw [h3]
          simp [beq_false_of_ne (Ne.symm (hne0 3 (by decide) (by decide))),
            beq_false_of_ne (hne 3 1 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 2 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 4 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 7 (by decide) (by decide) (by decide))]
        · by_cases h4 : a = addr + 4#64
          · rw [h4]
            simp [beq_false_of_ne (Ne.symm (hne0 4 (by decide) (by decide))),
              beq_false_of_ne (hne 4 1 (by decide) (by decide) (by decide)),
              beq_false_of_ne (hne 4 2 (by decide) (by decide) (by decide)),
              beq_false_of_ne (hne 4 3 (by decide) (by decide) (by decide)),
              beq_false_of_ne (hne 4 5 (by decide) (by decide) (by decide)),
              beq_false_of_ne (hne 4 6 (by decide) (by decide) (by decide)),
              beq_false_of_ne (hne 4 7 (by decide) (by decide) (by decide))]
          · by_cases h5 : a = addr + 5#64
            · rw [h5]
              simp [beq_false_of_ne (Ne.symm (hne0 5 (by decide) (by decide))),
                beq_false_of_ne (hne 5 1 (by decide) (by decide) (by decide)),
                beq_false_of_ne (hne 5 2 (by decide) (by decide) (by decide)),
                beq_false_of_ne (hne 5 3 (by decide) (by decide) (by decide)),
                beq_false_of_ne (hne 5 4 (by decide) (by decide) (by decide)),
                beq_false_of_ne (hne 5 6 (by decide) (by decide) (by decide)),
                beq_false_of_ne (hne 5 7 (by decide) (by decide) (by decide))]
            · by_cases h6 : a = addr + 6#64
              · rw [h6]
                simp [beq_false_of_ne (Ne.symm (hne0 6 (by decide) (by decide))),
                  beq_false_of_ne (hne 6 1 (by decide) (by decide) (by decide)),
                  beq_false_of_ne (hne 6 2 (by decide) (by decide) (by decide)),
                  beq_false_of_ne (hne 6 3 (by decide) (by decide) (by decide)),
                  beq_false_of_ne (hne 6 4 (by decide) (by decide) (by decide)),
                  beq_false_of_ne (hne 6 5 (by decide) (by decide) (by decide)),
                  beq_false_of_ne (hne 6 7 (by decide) (by decide) (by decide))]
              · by_cases h7 : a = addr + 7#64
                · rw [h7]
                  simp [beq_false_of_ne (Ne.symm (hne0 7 (by decide) (by decide))),
                    beq_false_of_ne (hne 7 1 (by decide) (by decide) (by decide)),
                    beq_false_of_ne (hne 7 2 (by decide) (by decide) (by decide)),
                    beq_false_of_ne (hne 7 3 (by decide) (by decide) (by decide)),
                    beq_false_of_ne (hne 7 4 (by decide) (by decide) (by decide)),
                    beq_false_of_ne (hne 7 5 (by decide) (by decide) (by decide)),
                    beq_false_of_ne (hne 7 6 (by decide) (by decide) (by decide))]
                · simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                    beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
                    beq_false_of_ne h6, beq_false_of_ne h7]

private theorem authorized_read_outside_stack_m
    {sp : W} {frame : Nat} {readable writable : List MemRange}
    (hdisj : StackMemDisjoint sp frame readable writable)
    {addr : W} {n : Nat} (hn : n < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr n readable = true)
    (j : Nat) (hj : j < n) :
    ¬ inStackRegion sp frame (addr + BitVec.ofNat 64 j) := by
  rintro ⟨off, hoff, heq⟩
  exact stackMem_mem_unified_disjoint hdisj hn hauth j hj off hoff heq

private theorem authorized_write_outside_stack_m
    {sp : W} {frame : Nat} {readable writable : List MemRange}
    (hdisj : StackMemDisjoint sp frame readable writable)
    {addr : W} {n : Nat} (hn : n < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr n writable = true)
    (j : Nat) (hj : j < n) :
    ¬ inStackRegion sp frame (addr + BitVec.ofNat 64 j) := by
  rintro ⟨off, hoff, heq⟩
  exact stackMem_writable_unified_disjoint hdisj hn hauth j hj off hoff heq

private theorem stack_and_ret_preserved_of_inStackRegion_eq_m
    {L : Layout} {a : Call} {m m' : Mem}
    (heq : ∀ p, inStackRegion a.sp L.frame p → m' p = m p) :
    readMem64Le m' a.sp = readMem64Le m a.sp ∧
    (∀ d, 8 ≤ d → d ≤ L.frame → readMem64Le m' (a.sp - w d) = readMem64Le m (a.sp - w d)) := by
  constructor
  · apply readMem64Le_congr
    intro k hk
    apply heq
    refine ⟨L.frame + k, by omega, ?_⟩
    rw [← ofNat_add_ofNat_m, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · intro d hdlo hdhi
    apply readMem64Le_congr
    intro k hk
    apply heq
    refine ⟨L.frame - d + k, by omega, ?_⟩
    have h1 := sub_w_add_w_cancel_m a.sp L.frame (L.frame - d) (by omega)
    rw [Nat.sub_sub_self hdhi] at h1
    rw [← h1, BitVec.add_assoc]
    congr 1
    exact ofNat_add_ofNat_m (L.frame - d) k

private theorem writeStackSlot_preserves_m
    {L : Layout} {a : Call} {m : Mem} {d : Nat} {val : W}
    (hfr : L.frame ≤ a.sp.toNat) (hsp8 : a.sp.toNat + 8 < 2 ^ 64)
    (hdlo : 8 ≤ d) (hdhi : d ≤ L.frame) (hdmod : d % 8 = 0) :
    let m' := writeMem64Le m (a.sp - w d) val
    readMem64Le m' (a.sp - w d) = val ∧
    readMem64Le m' a.sp = readMem64Le m a.sp ∧
    (∀ p, ¬ inStackRegion a.sp L.frame p → m' p = m p) ∧
    (∀ d', 8 ≤ d' → d' ≤ L.frame → d' % 8 = 0 → d' ≠ d →
      readMem64Le m' (a.sp - w d') = readMem64Le m (a.sp - w d')) := by
  intro m'
  have hbase : (a.sp - w d).toNat = a.sp.toNat - d := by
    rw [BitVec.toNat_sub, w_toNat d (by omega)]; omega
  refine ⟨readMem64Le_writeMem64Le_eq m (a.sp - w d) val, ?_, ?_, ?_⟩
  · apply readMem64Le_writeMem64Le_disjoint
    intro ka kb hka hkb heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rw [hbase, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  · intro p hout
    apply writeMem64Le_outside
    intro k hk heq
    apply hout
    refine ⟨L.frame - d + k, by omega, ?_⟩
    rw [heq]
    have hstep : a.sp - w d = (a.sp - w L.frame) + w (L.frame - d) := by
      have h1 := sub_w_add_w_cancel_m a.sp L.frame (L.frame - d) (by omega)
      rw [Nat.sub_sub_self hdhi] at h1
      exact h1.symm
    rw [hstep, BitVec.add_assoc]
    congr 1
    exact ofNat_add_ofNat_m (L.frame - d) k
  · intro d' hd'lo hd'hi hd'mod hne
    apply readMem64Le_writeMem64Le_disjoint
    intro ka kb hka hkb heq
    have hbase' : (a.sp - w d').toNat = a.sp.toNat - d' := by
      rw [BitVec.toNat_sub, w_toNat d' (by omega)]; omega
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rw [hbase, hbase', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega

private theorem loadBytes_eq_readLoadWidth_m
    {a : Call} {heap : Buf} {m : Mem} {addr v : W} {lw : LoadWidth} {o : Nat} {wr : Bool}
    (hdisj : disjoint a.regions = true)
    (hfit : ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64)
    (hinit : ∀ p b, callerVisibleMem a heap p = some b → m p = b)
    (hloc : locate a.regions 0 addr.toNat lw.byteWidth = some (o, wr))
    (hld : loadBytes heap o lw.byteWidth = some v) :
    readLoadWidth m addr lw = v := by
  have haddrFit : addr.toNat + lw.byteWidth ≤ 2 ^ 64 :=
    locate_fit a.regions 0 addr.toNat lw.byteWidth o wr (fun r hr => (hfit r hr).1) hloc
  have hbyte : ∀ k b, k < lw.byteWidth → heap[o + k]? = some (some b) →
      m (addr + w k) = b := by
    intro k b hk hget
    have hsub := locate_sub a.regions 0 addr.toNat lw.byteWidth o wr k hdisj hloc hk
    have hto : (addr + w k).toNat = addr.toNat + k := toNat_add_w (by omega)
    apply hinit (addr + w k) b
    simp only [callerVisibleMem, hto, hsub, hget, Option.join_some]
  cases lw with
  | u8 =>
    change loadBytes heap o 1 = some v at hld
    cases h0 : heap[o]? with
    | none => simp [loadBytes, h0] at hld
    | some opt0 =>
      cases opt0 with
      | none => simp [loadBytes, h0] at hld
      | some b0 =>
        have hv1 := loadBytes_one h0
        rw [hld] at hv1
        simp only [Option.some.injEq] at hv1
        have hm0 : m addr = b0 := by
          have := hbyte 0 b0 (by decide) (by simpa using h0)
          simpa [w, BitVec.add_zero] using this
        rw [hv1]
        simp [readLoadWidth, readU8Bv, hm0, BitVec.zeroExtend]
  | u16 =>
    change loadBytes heap o 2 = some v at hld
    simp only [loadBytes, Nat.add_zero] at hld
    cases h1 : heap[o + 1]? with
    | none => simp [h1] at hld
    | some opt1 =>
      cases opt1 with
      | none => simp [h1] at hld
      | some b1 =>
        cases h0 : heap[o]? with
        | none => simp [h1, h0] at hld
        | some opt0 =>
          cases opt0 with
          | none => simp [h1, h0] at hld
          | some b0 =>
            simp only [h1, h0, Option.join_some, Bind.bind, Option.bind, Pure.pure,
              Option.some.injEq] at hld
            have hm0 : m addr = b0 := by
              have := hbyte 0 b0 (by decide) (by simpa using h0)
              simpa [w, BitVec.add_zero] using this
            have hm1 : m (addr + 1#64) = b1 := hbyte 1 b1 (by decide) h1
            rw [← hld]
            simp only [readLoadWidth, readU16, hm0, hm1, BitVec.zeroExtend]
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            by_cases hi16 : i < 16
            · by_cases hi8 : i < 8 <;> simp [hi, hi16, hi8]
            · have hb0 : b0.toBitVec.getLsbD i = false := bv8_getLsbD_ge_m _ i (by omega)
              have hb1 : b1.toBitVec.getLsbD (i - 8) = false := bv8_getLsbD_ge_m _ (i - 8) (by omega)
              simp [hi, hi16, hb0, hb1]
  | u32 =>
    change loadBytes heap o 4 = some v at hld
    simp only [loadBytes, Nat.add_zero] at hld
    cases h3 : heap[o + 3]? with
    | none => simp [h3] at hld
    | some opt3 => cases opt3 with
      | none => simp [h3] at hld
      | some b3 =>
        cases h2 : heap[o + 2]? with
        | none => simp [h3, h2] at hld
        | some opt2 => cases opt2 with
          | none => simp [h3, h2] at hld
          | some b2 =>
            cases h1 : heap[o + 1]? with
            | none => simp [h3, h2, h1] at hld
            | some opt1 => cases opt1 with
              | none => simp [h3, h2, h1] at hld
              | some b1 =>
                cases h0 : heap[o]? with
                | none => simp [h3, h2, h1, h0] at hld
                | some opt0 => cases opt0 with
                  | none => simp [h3, h2, h1, h0] at hld
                  | some b0 =>
                    simp only [h3, h2, h1, h0, Option.join_some, Bind.bind, Option.bind,
                      Pure.pure, Option.some.injEq] at hld
                    have hm0 : m addr = b0 := by
                      have := hbyte 0 b0 (by decide) (by simpa using h0)
                      simpa [w, BitVec.add_zero] using this
                    have hm1 : m (addr + 1#64) = b1 := hbyte 1 b1 (by decide) h1
                    have hm2 : m (addr + 2#64) = b2 := hbyte 2 b2 (by decide) h2
                    have hm3 : m (addr + 3#64) = b3 := hbyte 3 b3 (by decide) h3
                    rw [← hld]
                    simp only [readLoadWidth, readU32, hm0, hm1, hm2, hm3, BitVec.zeroExtend]
                    apply BitVec.eq_of_getLsbD_eq
                    intro i hi
                    by_cases hi32 : i < 32
                    · by_cases hi8 : i < 8
                      · simp [hi, hi32, hi8]
                      · by_cases hi16 : i < 16
                        · simp [hi, hi32, hi8, hi16]
                        · by_cases hi24 : i < 24
                          · simp [hi, hi32, hi8, hi16, hi24]
                          · simp [hi, hi32, hi8, hi16, hi24]
                    · have hb0 : b0.toBitVec.getLsbD i = false := bv8_getLsbD_ge_m _ i (by omega)
                      have hb1 : b1.toBitVec.getLsbD (i - 8) = false := bv8_getLsbD_ge_m _ (i - 8) (by omega)
                      have hb2 : b2.toBitVec.getLsbD (i - 16) = false := bv8_getLsbD_ge_m _ (i - 16) (by omega)
                      have hb3 : b3.toBitVec.getLsbD (i - 24) = false := bv8_getLsbD_ge_m _ (i - 24) (by omega)
                      simp [hi, hi32, hb0, hb1, hb2, hb3]
  | u64 =>
    change loadBytes heap o 8 = some v at hld
    have hbytes8 : ∀ k, k < 8 → heap[o + k]? = some (some (m (addr + w k))) := by
      have extract : ∀ n (acc : W), loadBytes heap o n = some acc →
          ∀ k, k < n → ∃ b, heap[o + k]? = some (some b) := by
        intro n
        induction n with
        | zero => intro _ _ k hk; omega
        | succ n ih =>
          intro acc hacc k hk
          simp only [loadBytes] at hacc
          cases hg : heap[o + n]? with
          | none => simp [hg] at hacc
          | some opt =>
            cases opt with
            | none => simp [hg] at hacc
            | some b =>
              simp only [hg, Option.join_some] at hacc
              cases hp : loadBytes heap o n with
              | none => simp [hp] at hacc
              | some prev =>
                by_cases hkn : k < n
                · exact ih prev hp k hkn
                · have : k = n := by omega
                  subst this; exact ⟨b, hg⟩
      intro k hk
      obtain ⟨b, hb⟩ := extract 8 v hld k hk
      rw [hbyte k b hk hb]
      exact hb
    have hld8 := loadBytes_eight hbytes8
    rw [hld] at hld8
    simp only [Option.some.injEq] at hld8
    rw [readLoadWidth, readU64_bytes, ← hld8]

private theorem writeStoreWidth_byte_at_m (m : Mem) (addr val : W) (sw : StoreWidth)
    (k : Nat) (hk : k < sw.byteWidth) :
    writeStoreWidth m addr sw val (addr + w k) = (val >>> (8 * k)).toNat.toUInt8 := by
  rw [byte_eq]
  cases sw with
  | u8 =>
    have : k = 0 := by simp [StoreWidth.byteWidth] at hk; omega
    subst this; simp [writeStoreWidth, writeU8Bv, writeU8, w]
  | u16 =>
    have : k = 0 ∨ k = 1 := by simp [StoreWidth.byteWidth] at hk; omega
    rcases this with rfl | rfl <;>
      simp [writeStoreWidth, writeU16, writeU8Bv, writeU8, w]
  | u32 =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [StoreWidth.byteWidth] at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [writeStoreWidth, writeU32, writeU8Bv, writeU8, w, BitVec.add_right_inj]
  | u64 =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      simp [StoreWidth.byteWidth] at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [writeStoreWidth, writeU64, writeU8Bv, writeU8, w, BitVec.add_right_inj]

private theorem writeStoreWidth_byte_other_m (m : Mem) (addr val q : W) (sw : StoreWidth)
    (hout : ∀ k, k < sw.byteWidth → q ≠ addr + w k) :
    writeStoreWidth m addr sw val q = m q := by
  cases sw with
  | u8 =>
    have h0 : q ≠ addr := by simpa [w, BitVec.add_zero] using hout 0 (by decide)
    simp [writeStoreWidth, writeU8Bv, writeU8, h0]
  | u16 =>
    have h0 : q ≠ addr := by simpa [w, BitVec.add_zero] using hout 0 (by decide)
    have h1 := hout 1 (by decide)
    simp [writeStoreWidth, writeU16, writeU8Bv, writeU8, h0, h1]
  | u32 =>
    have h0 : q ≠ addr := by simpa [w, BitVec.add_zero] using hout 0 (by decide)
    have h1 := hout 1 (by decide); have h2 := hout 2 (by decide); have h3 := hout 3 (by decide)
    simp [writeStoreWidth, writeU32, writeU8Bv, writeU8, h0, h1, h2, h3]
  | u64 =>
    exact writeU64_other m addr val q hout

/-- Split-memory heap store synchronization (used by `StoreWorld` / `CallLink`). -/
private theorem heapStore_preserves_split
    {a : Call} {mem0 m : Mem} {heap : Buf} {addr val : W}
    {sw : StoreWidth} {o : Nat}
    (hdisjR : disjoint a.regions = true)
    (hfit : ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64)
    (hsz : heap.size = total a.regions)
    (hinit : ∀ p b, callerVisibleMem a heap p = some b → m p = b)
    (hframe : memFramePreserved mem0 m (regionsWritable a.regions))
    (hloc : locate a.regions 0 addr.toNat sw.byteWidth = some (o, true)) :
    let m' := writeStoreWidth m addr sw val
    let heap' := writeBytes o val sw.byteWidth heap
    (∀ p b, callerVisibleMem a heap' p = some b → m' p = b) ∧
    memFramePreserved mem0 m' (regionsWritable a.regions) := by
  intro m' heap'
  have hnlt : sw.byteWidth < 2 ^ 64 := by cases sw <;> decide
  have hauth : inAnyRangeSpanB addr sw.byteWidth (regionsWritable a.regions) = true :=
    locate_to_inAnyRangeSpanB_writable a.regions 0 addr sw.byteWidth o hfit hnlt hloc
  have haddrFit : addr.toNat + sw.byteWidth ≤ 2 ^ 64 :=
    locate_fit a.regions 0 addr.toNat sw.byteWidth o true (fun r hr => (hfit r hr).1) hloc
  have hrange := locate_range a.regions 0 addr.toNat sw.byteWidth o true hloc
  refine ⟨?_, ?_⟩
  · intro p b hcv
    unfold callerVisibleMem at hcv
    cases hlp : locate a.regions 0 p.toNat 1 with
    | none => simp [hlp] at hcv
    | some ow =>
      rcases ow with ⟨op, wrp⟩
      simp only [hlp] at hcv
      by_cases hin : o ≤ op ∧ op < o + sw.byteWidth
      · have hk : op - o < sw.byteWidth := by omega
        have hsub := locate_sub a.regions 0 addr.toNat sw.byteWidth o true (op - o) hdisjR hloc hk
        rw [Nat.add_sub_of_le hin.1] at hsub
        have hpEqNat : p.toNat = addr.toNat + (op - o) :=
          locate_inj a.regions 0 p.toNat (addr.toNat + (op - o)) op wrp true hlp hsub
        have hpEq : p = addr + w (op - o) := by
          apply BitVec.eq_of_toNat_eq
          rw [hpEqNat, toNat_add_w (by omega)]
        have hwr := writeBytes_get_written o val sw.byteWidth heap (op - o) hk (by omega)
        rw [Nat.add_sub_of_le hin.1] at hwr
        rw [hwr] at hcv
        simp only [Option.join_some, Option.some.injEq] at hcv
        rw [hpEq, ← hcv]
        exact writeStoreWidth_byte_at_m m addr val sw (op - o) hk
      · have hget : heap'[op]? = heap[op]? := by
          by_cases hlt : op < o
          · exact writeBytes_get_of_lt o val sw.byteWidth heap op hlt
          · exact writeBytes_get_of_le o val sw.byteWidth heap op (by omega)
        rw [hget] at hcv
        have hneAll : ∀ k, k < sw.byteWidth → p ≠ addr + w k := by
          intro k hk heq
          have hsub := locate_sub a.regions 0 addr.toNat sw.byteWidth o true k hdisjR hloc hk
          have hto : p.toNat = addr.toNat + k := by rw [heq, toNat_add_w (by omega)]
          rw [hto, hsub] at hlp
          simp only [Option.some.injEq, Prod.mk.injEq] at hlp
          omega
        dsimp only [m']
        rw [writeStoreWidth_byte_other_m m addr val p sw hneAll]
        exact hinit p b (by simp [callerVisibleMem, hlp, hcv])
  · intro p hnotW
    exact (writeStoreWidth_preserves_frame m addr sw val (regionsWritable a.regions) hauth p hnotW).trans
      (hframe p hnotW)

/-- Unified-memory heap store synchronization (used by `RegAlloc`). -/
private theorem heapStore_preserves_unified
    {L : Layout} {a : Call} {mem0 m : Mem} {heap : Buf} {addr val : W}
    {sw : StoreWidth} {o : Nat}
    (hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions))
    (hdisjR : disjoint a.regions = true)
    (hfit : ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64)
    (hsz : heap.size = total a.regions)
    (hinit : ∀ p b, callerVisibleMem a heap p = some b → m p = b)
    (hframe : ∀ p, ¬ inStackRegion a.sp L.frame p →
      (∀ r ∈ regionsWritable a.regions, ¬ inRange p r) → m p = mem0 p)
    (hloc : locate a.regions 0 addr.toNat sw.byteWidth = some (o, true)) :
    let m' := writeStoreWidth m addr sw val
    let heap' := writeBytes o val sw.byteWidth heap
    (∀ p, inStackRegion a.sp L.frame p → m' p = m p) ∧
    (∀ p b, callerVisibleMem a heap' p = some b → m' p = b) ∧
    (∀ p, ¬ inStackRegion a.sp L.frame p →
      (∀ r ∈ regionsWritable a.regions, ¬ inRange p r) → m' p = mem0 p) := by
  intro m' heap'
  have hnlt : sw.byteWidth < 2 ^ 64 := by cases sw <;> decide
  have hauth : inAnyRangeSpanB addr sw.byteWidth (regionsWritable a.regions) = true :=
    locate_to_inAnyRangeSpanB_writable a.regions 0 addr sw.byteWidth o hfit hnlt hloc
  have hsplit := heapStore_preserves_split (a := a) (mem0 := m) (m := m) (heap := heap)
    (addr := addr) (val := val) (sw := sw) (o := o)
    hdisjR hfit hsz hinit (fun _ _ => rfl) hloc
  refine ⟨?_, ?_, ?_⟩
  · intro p hin
    apply writeStoreWidth_byte_other_m
    intro k hk heq
    exact authorized_write_outside_stack_m hdisjS hnlt hauth k hk (by rwa [← heq])
  · exact hsplit.1
  · intro p hout hnotW
    exact (writeStoreWidth_preserves_frame m addr sw val (regionsWritable a.regions) hauth p hnotW).trans
      (hframe p hout hnotW)

private theorem step_ok_monotone_m {L : Layout} {a : Call} {s : Cpu} {op : X86_64ScalarSuperoptSem.Inst}
    (hok : (NobleNative.step L a s op).ok = true) : s.ok = true := by
  cases hs : s.ok with
  | true => rfl
  | false =>
    cases op with
    | reg i =>
      cases i with
      | jccRel32 _ _ =>
        simp only [NobleNative.step, regOp, requireB, hs, Bool.false_and] at hok
        split at hok
        · simp only [branch] at hok; split at hok <;> simp at hok
        · simp at hok
      | jmpRel32 _ =>
        simp only [NobleNative.step, regOp, branch] at hok
        split at hok <;> simp [hs] at hok
      | _ => simp [NobleNative.step, regOp, put, arith, save, requireB, hs] at hok
    | lea _ _ | imul _ _ _ | cmpSlot _ _ | mov32 _ _ =>
      simp [NobleNative.step, put, arith, readSlot, requireB, hs] at hok
    | load _ _ _ =>
      simp only [NobleNative.step] at hok
      split at hok <;> simp [put, readSlot, requireB, hs] at hok
    | store _ _ _ =>
      simp only [NobleNative.step] at hok
      split at hok
      · simp [save, requireB, hs] at hok
      · simp only [storeAt] at hok; split at hok <;> simp [hs] at hok
    | loadZ _ _ _ =>
      simp [NobleNative.step, put, requireB, hs] at hok
    | storeN _ _ _ =>
      simp only [NobleNative.step, storeAt] at hok
      split at hok <;> simp [hs] at hok

private theorem foldl_step_ok_imp_m {L : Layout} {a : Call} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (s : Cpu),
      (ops.foldl (NobleNative.step L a) s).ok = true → s.ok = true
  | [], _, h => h
  | op :: ops, s, h => step_ok_monotone_m (foldl_step_ok_imp_m ops (NobleNative.step L a s op) h)

private theorem transfer_eq_true_cases_m :
    ∀ {op : X86_64ScalarSuperoptSem.Inst},
      X86_64ScalarSuperoptSem.transfer op = true →
      (∃ d, op = .reg (.jmpRel32 d)) ∨ (∃ cc d, op = .reg (.jccRel32 cc d)) ∨ op = .reg .ret
  | .reg (.jmpRel32 d), _ => Or.inl ⟨d, rfl⟩
  | .reg (.jccRel32 cc d), _ => Or.inr (Or.inl ⟨cc, d, rfl⟩)
  | .reg .ret, _ => Or.inr (Or.inr rfl)
  | .reg (.pushReg _), h | .reg (.popReg _), h | .reg (.movRR _ _), h
  | .reg (.movImm64 _ _), h | .reg (.movImm32Z _ _), h | .reg (.movImm32S _ _), h
  | .reg (.xorSelf32 _), h | .reg (.aluRR _ _ _), h | .reg (.aluRI8 _ _ _), h
  | .reg (.aluRI32 _ _ _), h | .reg (.imulRR _ _), h | .reg (.shiftCl _ _), h
  | .reg (.shiftImm8 _ _ _), h | .reg (.cmpRR _ _), h | .reg (.cmpRI8 _ _), h
  | .reg (.cmpRI32 _ _), h | .reg (.testSelf _), h | .reg (.incReg _), h
  | .reg (.setccAl _), h | .reg (.movzxAl _), h
  | .reg (.loadSpill _ _), h | .reg (.storeSpill _ _), h
  | .reg (.loadMemIdx _ _ _), h | .reg (.storeMemIdx _ _ _), h
  | .lea _ _, h | .imul _ _ _, h | .cmpSlot _ _, h
  | .load _ _ _, h | .loadZ _ _ _, h | .store _ _ _, h | .storeN _ _ _, h
  | .mov32 _ _, h => by cases h

private theorem checkFragStackDepth_single_nonTransfer_m
    {frame endPc depth depth' : Nat} {depthOf : Nat → Nat} :
    ∀ {op : X86_64ScalarSuperoptSem.Inst},
      X86_64ScalarSuperoptSem.transfer op = false →
      stackDepthStep frame depth op = some depth' →
      checkFragStackDepth frame depthOf endPc depth [op] = true →
      depth' ≤ frame ∧ depth' = depthOf endPc
  | .reg (.jmpRel32 _), hnt, _, _ => by cases hnt
  | .reg (.jccRel32 _ _), hnt, _, _ => by cases hnt
  | .reg .ret, hnt, _, _ => by cases hnt
  | .reg (.pushReg _), _, hds, hstk | .reg (.popReg _), _, hds, hstk
  | .reg (.movRR _ _), _, hds, hstk | .reg (.movImm64 _ _), _, hds, hstk
  | .reg (.movImm32Z _ _), _, hds, hstk | .reg (.movImm32S _ _), _, hds, hstk
  | .reg (.xorSelf32 _), _, hds, hstk | .reg (.aluRR _ _ _), _, hds, hstk
  | .reg (.aluRI8 _ _ _), _, hds, hstk | .reg (.aluRI32 _ _ _), _, hds, hstk
  | .reg (.imulRR _ _), _, hds, hstk | .reg (.shiftCl _ _), _, hds, hstk
  | .reg (.shiftImm8 _ _ _), _, hds, hstk | .reg (.cmpRR _ _), _, hds, hstk
  | .reg (.cmpRI8 _ _), _, hds, hstk | .reg (.cmpRI32 _ _), _, hds, hstk
  | .reg (.testSelf _), _, hds, hstk | .reg (.incReg _), _, hds, hstk
  | .reg (.setccAl _), _, hds, hstk | .reg (.movzxAl _), _, hds, hstk
  | .reg (.loadSpill _ _), _, hds, hstk | .reg (.storeSpill _ _), _, hds, hstk
  | .reg (.loadMemIdx _ _ _), _, hds, hstk | .reg (.storeMemIdx _ _ _), _, hds, hstk
  | .lea _ _, _, hds, hstk | .imul _ _ _, _, hds, hstk | .cmpSlot _ _, _, hds, hstk
  | .load _ _ _, _, hds, hstk | .loadZ _ _ _, _, hds, hstk
  | .store _ _ _, _, hds, hstk | .storeN _ _ _, _, hds, hstk
  | .mov32 _ _, _, hds, hstk => by
    simp only [checkFragStackDepth, hds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    exact hstk

private theorem execRegionInsns_preserves_reg_m {L : Layout} {a : Call} {r : Gpr}
    (hpres : layoutPreservesReg L r = true) :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat},
      execRegionInsns L a f s = some (u, insns) → u.r r = s.r r := by
  have hstep : ∀ (s : Cpu) (op : X86_64ScalarSuperoptSem.Inst),
      instPreservesReg r op = true → (NobleNative.step L a s op).r r = s.r r := by
    intro s op h
    cases op with
    | reg i =>
      cases i with
      | pushReg _ | ret =>
        simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
        simp [NobleNative.step, regOp, save, requireB, put, updateReg_ne _ _ h]
      | popReg d =>
        simp only [instPreservesReg, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        simp [NobleNative.step, regOp, requireB, put, updateReg_ne _ _ h.2, updateReg_ne _ _ h.1]
      | movRR d _ | movImm64 d _ | movImm32Z d _ | movImm32S d _
      | xorSelf32 d | aluRR _ d _ | aluRI8 _ d _ | aluRI32 _ d _
      | imulRR d _ | shiftCl _ d | shiftImm8 _ d _ | incReg d | movzxAl d =>
        simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
        simp [NobleNative.step, regOp, arith, put, updateReg_ne _ _ h]
      | setccAl _ =>
        simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
        simp [NobleNative.step, regOp, requireB, put, updateReg_ne _ _ h]
      | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ | loadSpill _ _ | storeSpill _ _
      | loadMemIdx _ _ _ | storeMemIdx _ _ _ => rfl
      | jccRel32 _ _ =>
        simp only [NobleNative.step, regOp, requireB]
        split
        · simp only [branch]; split <;> rfl
        · rfl
      | jmpRel32 _ =>
        simp only [NobleNative.step, regOp, branch]; split <;> rfl
    | lea d _ | imul d _ _ | loadZ _ d _ | mov32 d _ =>
      simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
      simp [NobleNative.step, arith, put, requireB, updateReg_ne _ _ h]
    | load _ d _ =>
      simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
      simp only [NobleNative.step]
      split <;> simp [put, readSlot, requireB, updateReg_ne _ _ h]
    | cmpSlot _ _ => rfl
    | store _ _ _ =>
      simp only [NobleNative.step]
      split
      · rfl
      · simp only [storeAt]; split <;> rfl
    | storeN _ _ _ =>
      simp only [NobleNative.step, storeAt]; split <;> rfl
  have hfold : ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (s : Cpu),
      ops.all (instPreservesReg r) = true → (ops.foldl (NobleNative.step L a) s).r r = s.r r := by
    intro ops
    induction ops with
    | nil => intro _ _; rfl
    | cons op ops ih =>
      intro s h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact (ih _ h.2).trans (hstep s op h.1)
  intro f
  induction f with
  | zero =>
    intro s u insns h
    simp only [execRegionInsns] at h
    split at h <;> simp_all
  | succ f ih =>
    intro s u insns h
    simp only [execRegionInsns] at h
    split at h
    · cases h; rfl
    · cases hadv : advance L a s with
      | none => simp [hadv] at h
      | some t =>
        simp only [hadv] at h
        cases hrest : execRegionInsns L a f t with
        | none => simp [hrest] at h
        | some p =>
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have htEq : t = tick L a s.pc s := advance_eq rfl hadv
          have hstepR : t.r r = s.r r := by
            rw [htEq]; unfold tick
            cases hat : atPC L s.pc with
            | none => rfl
            | some b =>
              simp only
              have hbAll : b.ops.all (instPreservesReg r) = true :=
                List.all_eq_true.mp hpres b (List.mem_of_find?_eq_some hat)
              unfold shrink
              split
              · rw [(compact_preserves L (evalCode L a b s) 0 rfl (Nat.zero_le _)).1]
                exact hfold b.ops { s with pc := b.nextPC } hbAll
              · exact hfold b.ops { s with pc := b.nextPC } hbAll
          exact (ih hrest).trans hstepR

/-! ============================================================================
    SECTION 1: MODEL 2 — `NobleRegionMachine -> X86_64RegAllocSem`
    (Strict Flag-Clearing + Explicit Halt-on-Return Semantics)
    ============================================================================ -/

/-- **Unconditional Reverse Soundness (`execX86StrictFlags_to_execX86`):**
Every succeeding strict flag-clearing execution `execX86StrictFlags code fuel stS = some stSFin`
simulates identically in base `X86_64RegAllocSem.execX86 code fuel st` for ANY initial concrete
`st.flags` agreeing with `stS.flags` when live! -/
private theorem stepInstStrictFlags_to_stepInst {inst : X86Inst} {nextPc : Nat}
    {st : RegAllocState} {stS stS' : StrictRAState}
    (hagree : raStatesAgree st stS)
    (hfl : ∀ fl, stS.flags = some fl → st.flags = fl)
    (hstep : stepInstStrictFlags inst nextPc stS = some stS') :
    ∃ st', stepInst inst nextPc st = some st' ∧
      raStatesAgree st' stS' ∧ (∀ fl, stS'.flags = some fl → st'.flags = fl) := by
  rcases hagree with ⟨hregs, hmem, hpc, hhalted, hsteps⟩
  cases inst with
  | pushReg _ | popReg _ | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _
  | movzxAl _ | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ =>
    simp only [stepInstStrictFlags, Option.some.injEq] at hstep
    subst hstep
    exact ⟨_, rfl, ⟨by simp [hregs, hmem], by simp [hregs, hmem], rfl, hhalted, congrArg (· + 1) hsteps⟩, hfl⟩
  | ret =>
    simp only [stepInstStrictFlags, Option.some.injEq] at hstep
    subst hstep
    exact ⟨_, rfl, ⟨hregs, hmem, rfl, rfl, congrArg (· + 1) hsteps⟩, hfl⟩
  | xorSelf32 _ | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
  | shiftCl _ _ | shiftImm8 _ _ _ | incReg _ =>
    simp only [stepInstStrictFlags, Option.some.injEq] at hstep
    subst hstep
    exact ⟨_, rfl, ⟨by simp [hregs], hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩,
      fun _ h => by cases h⟩
  | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ =>
    simp only [stepInstStrictFlags, Option.some.injEq] at hstep
    subst hstep
    exact ⟨_, rfl, ⟨hregs, hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩,
      fun fl h => by simp only [Option.some.injEq] at h; rw [← h, hregs]⟩
  | setccAl cc =>
    simp only [stepInstStrictFlags] at hstep
    cases hopt : stS.flags with
    | none => simp [hopt] at hstep
    | some fl =>
      simp only [hopt, Option.some.injEq] at hstep
      subst hstep
      have hfeq : st.flags = fl := hfl fl hopt
      exact ⟨_, rfl, ⟨by simp [hregs, hfeq], hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩,
        fun fl' hf' => by simp only [Option.some.injEq] at hf'; rw [← hf', hfeq]⟩
  | jccRel32 cc rel32 =>
    simp only [stepInstStrictFlags] at hstep
    cases hopt : stS.flags with
    | none => simp [hopt] at hstep
    | some fl =>
      simp only [hopt] at hstep
      have hfeq : st.flags = fl := hfl fl hopt
      cases hev : evalCond cc fl with
      | false =>
        simp only [hev, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨{ st with pc := nextPc, steps := st.steps + 1 }, by simp [stepInst, hfeq, hev],
          ⟨hregs, hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩,
          fun fl' hf' => by simp only [Option.some.injEq] at hf'; rw [← hf', hfeq]⟩
      | true =>
        simp only [hev, ↓reduceIte] at hstep
        cases happ : applyRel32 nextPc rel32 with
        | none => simp [happ] at hstep
        | some tgt =>
          simp only [happ, Option.some.injEq] at hstep
          subst hstep
          refine ⟨{ st with pc := tgt, steps := st.steps + 1 }, by simp [stepInst, hfeq, hev, happ],
            ⟨hregs, hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩,
            fun fl' hf' => by simp only [Option.some.injEq] at hf'; rw [← hf', hfeq]⟩
  | jmpRel32 rel32 =>
    simp only [stepInstStrictFlags] at hstep
    cases happ : applyRel32 nextPc rel32 with
    | none => simp [happ] at hstep
    | some tgt =>
      simp only [happ, Option.some.injEq] at hstep
      subst hstep
      refine ⟨{ st with pc := tgt, steps := st.steps + 1 }, by simp [stepInst, happ],
        ⟨hregs, hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩, hfl⟩

theorem execX86StrictFlags_to_execX86 {code : List UInt8} :
    ∀ {fuel : Nat} {st : RegAllocState} {stS stSFin : StrictRAState},
      raStatesAgree st stS →
      (∀ fl, stS.flags = some fl → st.flags = fl) →
      execX86StrictFlags code fuel stS = some stSFin →
      ∃ stFin, execX86 code fuel st = some stFin ∧ raStatesAgree stFin stSFin
  | 0, st, stS, stSFin, hagree, _, hex => by
    simp only [execX86StrictFlags, Option.some.injEq] at hex
    subst hex
    exact ⟨st, rfl, hagree⟩
  | fuel + 1, st, stS, stSFin, hagree, hfl, hex => by
    have hhaltEq : st.halted = stS.halted := hagree.2.2.2.1
    have hpcEq : st.pc = stS.pc := hagree.2.2.1
    simp only [execX86StrictFlags] at hex
    cases hh : stS.halted with
    | true =>
      simp only [hh, ↓reduceIte, Option.some.injEq] at hex
      subst hex
      exact ⟨st, by simp [execX86, hhaltEq.trans hh], hagree⟩
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at hex
      cases hdec : decodeAt code stS.pc with
      | none => simp [hdec] at hex
      | some p =>
        rcases p with ⟨inst, nextPc⟩
        simp only [hdec] at hex
        cases hs : stepInstStrictFlags inst nextPc stS with
        | none => simp [hs] at hex
        | some stS1 =>
          simp only [hs] at hex
          obtain ⟨st1, hs1, hagree1, hfl1⟩ := stepInstStrictFlags_to_stepInst hagree hfl hs
          obtain ⟨stFin, hexFin, hagreeFin⟩ := execX86StrictFlags_to_execX86 hagree1 hfl1 hex
          refine ⟨stFin, ?_, hagreeFin⟩
          simp only [execX86, hhaltEq.trans hh, Bool.false_eq_true, ↓reduceIte, hpcEq, hdec, hs1]
          exact hexFin

private theorem execX86StrictFlags_compose (code : List UInt8) :
    ∀ {f1 f2 : Nat} {st0 st1 st2 : StrictRAState},
      execX86StrictFlags code f1 st0 = some st1 →
      execX86StrictFlags code f2 st1 = some st2 →
      execX86StrictFlags code (f1 + f2) st0 = some st2
  | 0, f2, st0, st1, st2, h1, h2 => by
    simp only [execX86StrictFlags, Option.some.injEq] at h1
    subst h1; simpa using h2
  | f1 + 1, f2, st0, st1, st2, h1, h2 => by
    rw [Nat.succ_add]
    simp only [execX86StrictFlags] at h1 ⊢
    cases hh : st0.halted with
    | true =>
      simp only [hh, ↓reduceIte, Option.some.injEq] at h1 ⊢
      subst h1
      cases f2 with
      | zero => simpa [execX86StrictFlags] using h2
      | succ k => simpa [execX86StrictFlags, hh] using h2
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hdec : decodeAt code st0.pc with
      | none => simp [hdec] at h1
      | some p =>
        simp only [hdec] at h1 ⊢
        cases hs : stepInstStrictFlags p.1 p.2 st0 with
        | none => simp [hs] at h1
        | some stMid =>
          simp only [hs] at h1 ⊢
          exact execX86StrictFlags_compose code h1 h2

/-! ### All 7 Step 4 Invariants & `BridgeToRegAllocRel` for Model 2 -/

/-- **Model 2 Invariant 1 (`FlagLivenessInvRA`):** exact `Option X86Flags` agreement. -/
def FlagLivenessInvRA (s : Cpu) (stS : StrictRAState) : Prop :=
  stS.flags = s.flags

/-- **Model 2 Invariant 3 (`InitReadInvRA`):** initialized heap bytes and aligned stack slots
in `NobleRegionMachine` match unified `StrictRAState.mem`. -/
def InitReadInvRA (L : Layout) (a : Call) (s : Cpu) (stS : StrictRAState) : Prop :=
  (∀ p b, callerVisibleMem a s.heap p = some b → stS.mem p = b) ∧
  (∀ d v, 8 ≤ d → d ≤ L.frame → d % 8 = 0 → s.stack d = some v →
    readMem64Le stS.mem (a.sp - w d) = v)

/-- **Model 2 Invariant 4 (`StackRepInvRA`):** arbitrary `a.stackMem0 : Mem`, 16-byte aligned
entry stack, `StackMemDisjoint`, intact return address slot `[a.sp, a.sp + 8)`, and live
stack pointer tracking `stS.regs .rsp = a.sp - w (depthOf s.pc)`. -/
def StackRepInvRA (L : Layout) (a : Call) (depthOf : Nat → Nat)
    (s : Cpu) (stS : StrictRAState) : Prop :=
  L.frame ≤ a.sp.toNat ∧
  a.sp.toNat % 16 = 8 ∧
  a.sp.toNat + 8 < 2 ^ 64 ∧
  L.locals % 8 = 0 ∧
  StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) ∧
  readMem64Le stS.mem a.sp = readMem64Le a.stackMem0 a.sp ∧
  (s.returned = none →
    depthOf s.pc ≤ L.frame ∧
    stS.regs .rsp = a.sp - w (depthOf s.pc))

/-- **Model 2 Invariant 5 (`RetContInvRA` — Explicit Halt-on-Return Semantics):**
`X86_64RegAllocSem.stepInst .ret` sets `halted := true` WITHOUT incrementing `rsp` by 8
(halt-on-return), while `NobleRegionMachine` pops `[a.sp]` into `returned` and advances
`u.r .rsp = a.sp + 8#64`. `RetContInvRA` records this exact correspondence explicitly:
when returned with `rv`, `stS.halted = true`, `readMem64Le stS.mem a.sp = rv = readMem64Le a.stackMem0 a.sp`,
`stS.regs .rsp = a.sp`, and `s.r .rsp = a.sp + 8#64`. -/
def RetContInvRA (a : Call) (s : Cpu) (stS : StrictRAState) : Prop :=
  s.returned.isSome = stS.halted ∧
  (∀ rv, s.returned = some rv →
    readMem64Le stS.mem a.sp = rv ∧
    rv = readMem64Le a.stackMem0 a.sp ∧
    stS.regs .rsp = a.sp ∧
    s.r .rsp = a.sp + 8#64)

/-- **Model 2 Invariant 7 (`ResourceAccInvRA`):** exact native-instruction step count in
`execX86StrictFlags` (and `stSFin.steps = stS0.steps + insns`). -/
def ResourceAccInvRA (L : Layout) (a : Call) (image : List UInt8)
    (s0 : Cpu) (stS0 : StrictRAState) : Prop :=
  ∀ f u insns,
    execRegionInsns L a f s0 = some (u, insns) →
    ∃ stSFin,
      execX86StrictFlags image insns stS0 = some stSFin ∧
      stSFin.halted = true ∧
      stSFin.steps = stS0.steps + insns

/-- Bundle of Step 4 invariants at a synchronized `(Cpu, StrictRAState)` pair. -/
structure BridgeInvariantsRA (L : Layout) (a : Call) (depthOf : Nat → Nat)
    (readable writable : List MemRange) (s : Cpu) (stS : StrictRAState) : Prop where
  flagLiveness : FlagLivenessInvRA s stS
  memPerm      : MemPermInv a readable writable
  initRead     : InitReadInvRA L a s stS
  stackRep     : StackRepInvRA L a depthOf s stS
  retCont      : RetContInvRA a s stS
  fault        : FaultInv s

/-- **Model 2 State Relation (`BridgeToRegAllocRel`):** synchronized state relation between
`NobleRegionMachine.Cpu` and `X86_64FlagSafety.StrictRAState` (handling halt-on-return
explicitly: all 16 regs agree while live; all 15 non-`rsp` regs agree after `ret`, while
`stS.regs .rsp = a.sp` and `s.r .rsp = a.sp + 8#64`). -/
structure BridgeToRegAllocRel (L : Layout) (a : Call) (depthOf : Nat → Nat) (mem0 : Mem)
    (readable writable : List MemRange) (s : Cpu) (stS : StrictRAState) : Prop where
  regsEq   : ∀ r, (s.returned = none ∨ r ≠ .rsp) → stS.regs r = s.r r
  pcEq     : s.returned = none → stS.pc = s.pc
  heapSize : s.heap.size = total a.regions
  frameOut : ∀ p, ¬ inStackRegion a.sp L.frame p →
               (∀ r ∈ writable, ¬ inRange p r) → stS.mem p = mem0 p
  invs     : BridgeInvariantsRA L a depthOf readable writable s stS

/-! ### Model 2 Declared Bridged Program Class (`BridgeRegAllocProgramClass`) -/

def regAllocOfRegOp : X86Inst → Option X86Inst
  | .pushReg r => some (.pushReg r)
  | .popReg r => if r != .rsp then some (.popReg r) else none
  | .movRR d s => if d != .rsp then some (.movRR d s) else none
  | .movImm64 d v => if d != .rsp then some (.movImm64 d v) else none
  | .movImm32Z d v => if d != .rsp then some (.movImm32Z d v) else none
  | .movImm32S d v => if d != .rsp then some (.movImm32S d v) else none
  | .xorSelf32 d => if d != .rsp then some (.xorSelf32 d) else none
  | .aluRR op d s => if d != .rsp then some (.aluRR op d s) else none
  | .aluRI8 op d v =>
    if d == .rsp then
      if (op == .sub || op == .add) && v.toNat < 128 then some (.aluRI8 op d v) else none
    else some (.aluRI8 op d v)
  | .aluRI32 op d v =>
    if d == .rsp then
      if (op == .sub || op == .add) && v.toNat < 2 ^ 31 then some (.aluRI32 op d v) else none
    else some (.aluRI32 op d v)
  | .imulRR d s => if d != .rsp then some (.imulRR d s) else none
  | .shiftCl op d => if d != .rsp then some (.shiftCl op d) else none
  | .shiftImm8 op d n => if d != .rsp then some (.shiftImm8 op d n) else none
  | .cmpRR l r => some (.cmpRR l r)
  | .cmpRI8 l v => some (.cmpRI8 l v)
  | .cmpRI32 l v => some (.cmpRI32 l v)
  | .testSelf r => some (.testSelf r)
  | .incReg d => if d != .rsp then some (.incReg d) else none
  | .setccAl cc => some (.setccAl cc)
  | .movzxAl d => if d != .rsp then some (.movzxAl d) else none
  | .jccRel32 cc d => some (.jccRel32 cc d)
  | .jmpRel32 d => some (.jmpRel32 d)
  | .ret => some .ret
  | .loadSpill _ _ | .storeSpill _ _ | .loadMemIdx _ _ _ | .storeMemIdx _ _ _ => none

def regAllocOfBridgeOp : X86_64ScalarSuperoptSem.Inst → Option X86Inst
  | .reg i => regAllocOfRegOp i
  | .load false dst p =>
    match p.index with
    | none =>
      if p.base == .rbp && dst != .rsp then
        let d := (-p.disp).toNat
        if 1 ≤ d && d ≤ 127 then some (.loadSpill dst (UInt8.ofNat d)) else none
      else none
    | some idx =>
      if p.disp == 0#64 && dst != .rsp && idx != .rsp then some (.loadMemIdx dst p.base idx)
      else none
  | .store false p src =>
    match p.index with
    | none =>
      if p.base == .rbp then
        let d := (-p.disp).toNat
        if 1 ≤ d && d ≤ 127 then some (.storeSpill (UInt8.ofNat d) src) else none
      else none
    | some idx =>
      if p.disp == 0#64 && idx != .rsp then some (.storeMemIdx p.base idx src) else none
  | _ => none

def instBridgeMatchRA (op : X86_64ScalarSuperoptSem.Inst) (xi : X86Inst) : Bool :=
  regAllocOfBridgeOp op == some xi

def checkFragBridgeRA (image : List UInt8) (pc endPc : Nat) :
    List X86_64ScalarSuperoptSem.Inst → Bool
  | [] => pc == endPc
  | [op] =>
    match decodeAt image pc with
    | some (xi, nextPc) => nextPc == endPc && instBridgeMatchRA op xi
    | none => false
  | op :: ops =>
    !X86_64ScalarSuperoptSem.transfer op &&
    match decodeAt image pc with
    | some (xi, nextPc) =>
      instBridgeMatchRA op xi && checkFragBridgeRA image nextPc endPc ops
    | none => false

def checkProgramBridgeRA (L : Layout) (image : List UInt8) (depthOf : Nat → Nat) : Bool :=
  ImageBound L image &&
  (L.locals % 8 == 0) &&
  (depthOf 0 == 0) &&
  (program L).all fun b =>
    decide (depthOf b.pc ≤ L.frame) &&
    checkFragBridgeRA image b.pc b.nextPC b.ops &&
    checkFragStackDepth L.frame depthOf b.nextPC (depthOf b.pc) b.ops

def BridgeRegAllocProgramClass (L : Layout) (image : List UInt8) (depthOf : Nat → Nat) : Prop :=
  checkProgramBridgeRA L image depthOf = true

private structure MidStateRelRA (L : Layout) (a : Call) (mem0 : Mem)
    (readable writable : List MemRange) (endPc curPc depth : Nat)
    (s : Cpu) (stS : StrictRAState) : Prop where
  regsEq   : stS.regs = s.r
  srcPc    : s.pc = endPc
  tgtPc    : stS.pc = curPc
  live     : s.returned = none
  notHalt  : stS.halted = false
  ok       : s.ok = true
  heapSize : s.heap.size = total a.regions
  flags    : FlagLivenessInvRA s stS
  memPerm  : MemPermInv a readable writable
  initRead : InitReadInvRA L a s stS
  frameLe  : L.frame ≤ a.sp.toNat
  spAlign  : a.sp.toNat % 16 = 8
  spFit    : a.sp.toNat + 8 < 2 ^ 64
  locMod   : L.locals % 8 = 0
  disj     : StackMemDisjoint a.sp L.frame readable writable
  depthLe  : depth ≤ L.frame
  rspEq    : stS.regs .rsp = a.sp - w depth
  retSlot  : readMem64Le stS.mem a.sp = readMem64Le a.stackMem0 a.sp
  frameOut : ∀ p, ¬ inStackRegion a.sp L.frame p →
               (∀ r ∈ writable, ¬ inRange p r) → stS.mem p = mem0 p

private theorem midRA_step_reg_nonTransfer
    {L : Layout} {a : Call} {mem0 : Mem} {readable writable : List MemRange}
    {endPc curPc nextPc depth depth' : Nat} {i : X86Inst} {xi : X86Inst}
    {s : Cpu} {stS : StrictRAState}
    (hmid : MidStateRelRA L a mem0 readable writable endPc curPc depth s stS)
    (hnt : X86_64ScalarSuperoptSem.transfer (.reg i) = false)
    (hmap : regAllocOfRegOp i = some xi)
    (hds : stackDepthRegStep L.frame depth i = some depth')
    (hd'le : depth' ≤ L.frame)
    (hok' : (NobleNative.step L a s (.reg i)).ok = true) :
    ∃ stS',
      stepInstStrictFlags xi nextPc stS = some stS' ∧
      stS'.steps = stS.steps + 1 ∧
      MidStateRelRA L a mem0 readable writable endPc nextPc depth'
        (NobleNative.step L a s (.reg i)) stS' := by
  have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
    rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
  cases i with
  | jmpRel32 _ => cases hnt
  | jccRel32 _ _ => cases hnt
  | ret => cases hnt
  | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ => cases hmap
  | pushReg r =>
    simp only [regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthRegStep] at hds
    split at hds
    · rename_i hle8
      simp only [Option.some.injEq] at hds; subst hds
      have hnewRsp : stS.regs .rsp - 8#64 = a.sp - w (depth + 8) := by
        rw [hmid.rspEq]; exact sub_w_sub_w_m a.sp depth 8
      have hspNat : (s.r .rsp - 8#64).toNat = a.sp.toNat - (depth + 8) := by
        rw [← hmid.regsEq, hnewRsp, BitVec.toNat_sub, w_toNat (depth + 8) (by have := hmid.frameLe; omega)]
        have := hmid.frameLe; omega
      have hdEq : a.sp.toNat - (s.r .rsp - 8).toNat = depth + 8 := by
        change a.sp.toNat - (s.r .rsp - 8#64).toNat = depth + 8
        rw [hspNat]; have := hmid.frameLe; omega
      have hmod8 : (depth + 8) % 8 = 0 := by
        have hok2 := hok'
        simp only [NobleNative.step, regOp, save, requireB, put,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
        rw [← hdEq]
        exact hok2.2.2
      have hws := writeStackSlot_preserves_m (L := L) (a := a) (m := stS.mem)
        (d := depth + 8) (val := stS.regs r) hmid.frameLe hmid.spFit (by omega) hd'le hmod8
      refine ⟨_, rfl, rfl, ?_⟩
      refine {
        regsEq := by simp [NobleNative.step, regOp, save, requireB, put, hmid.regsEq]
        srcPc := hmid.srcPc
        tgtPc := rfl
        live := hmid.live
        notHalt := hmid.notHalt
        ok := hok'
        heapSize := hmid.heapSize
        flags := hmid.flags
        memPerm := hmid.memPerm
        initRead := ⟨?_, ?_⟩
        frameLe := hmid.frameLe
        spAlign := hmid.spAlign
        spFit := hmid.spFit
        locMod := hmid.locMod
        disj := hmid.disj
        depthLe := hd'le
        rspEq := by simp [updateReg, hnewRsp]
        retSlot := by dsimp only; rw [hnewRsp]; exact hws.2.1.trans hmid.retSlot
        frameOut := fun p hout hnotW => by
          dsimp only; rw [hnewRsp]; exact (hws.2.2.1 p hout).trans (hmid.frameOut p hout hnotW)
      }
      · intro p b hcv
        dsimp only; rw [hnewRsp]
        have hout : ¬ inStackRegion a.sp L.frame p := by
          unfold callerVisibleMem at hcv
          cases hlp : locate a.regions 0 p.toNat 1 with
          | none => simp [hlp] at hcv
          | some ow =>
            have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 ow.1 ow.2
              hmid.memPerm.2.2.1 (by decide) hlp
            simpa [BitVec.add_zero] using authorized_read_outside_stack_m hdisjS (by decide) hauth 0 (by decide)
        exact (hws.2.2.1 p hout).trans (hmid.initRead.1 p b hcv)
      · intro d' v hd'lo hd'hi hd'mod hstk
        dsimp only
        simp only [NobleNative.step, regOp, save, requireB, put] at hstk
        rw [hdEq] at hstk
        rw [hnewRsp]
        by_cases heq : d' = depth + 8
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstk
          rw [← hstk, ← hmid.regsEq]
          exact hws.1
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hstk
          exact (hws.2.2.2 d' hd'lo hd'hi hd'mod heq).trans
            (hmid.initRead.2 d' v hd'lo hd'hi hd'mod hstk)
    · cases hds
  | popReg r =>
    simp only [regAllocOfRegOp] at hmap
    cases hrne : (r != .rsp) with
    | false => simp [hrne] at hmap
    | true =>
      simp only [hrne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      have hrNeRsp : r ≠ .rsp := bne_iff_ne.mp hrne
      simp only [stackDepthRegStep] at hds
      split at hds
      · rename_i h8le
        simp only [Option.some.injEq] at hds; subst hds
        have hspNat : (s.r .rsp).toNat = a.sp.toNat - depth := by
          rw [← hmid.regsEq, hmid.rspEq, BitVec.toNat_sub,
            w_toNat depth (by have := hmid.frameLe; have := hmid.depthLe; have := hmid.spFit; omega)]
          have := hmid.frameLe; have := hmid.depthLe; have := hmid.spFit; omega
        have hdEq : a.sp.toNat - (s.r .rsp).toNat = depth := by
          rw [hspNat]; have := hmid.frameLe; have := hmid.depthLe; omega
        have hokParts : 8 ≤ depth ∧ depth ≤ L.top ∧ depth % 8 = 0 ∧ (s.stack depth).isSome = true := by
          have hok2 := hok'
          simp only [NobleNative.step, regOp, requireB, put,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
          rw [hdEq] at hok2
          exact ⟨hok2.2.1.1.1, hok2.2.1.1.2, hok2.2.1.2, hok2.2.2⟩
        cases hval : s.stack depth with
        | none => rw [hval] at hokParts; cases hokParts.2.2.2
        | some v =>
          have hreadV : readMem64Le stS.mem (stS.regs .rsp) = v := by
            rw [hmid.rspEq]
            exact hmid.initRead.2 depth v hokParts.1 hmid.depthLe hokParts.2.2.1 hval
          have hnewRsp : stS.regs .rsp + 8#64 = a.sp - w (depth - 8) := by
            rw [hmid.rspEq]; exact sub_w_add_w_cancel_m a.sp depth 8 h8le
          refine ⟨_, rfl, rfl, ?_⟩
          exact {
            regsEq := by
              dsimp only
              rw [hreadV]
              simp only [NobleNative.step, regOp, requireB, put, hdEq, hval, Option.getD_some,
                hmid.regsEq]; rfl
            srcPc := hmid.srcPc
            tgtPc := rfl
            live := hmid.live
            notHalt := hmid.notHalt
            ok := hok'
            heapSize := hmid.heapSize
            flags := hmid.flags
            memPerm := hmid.memPerm
            initRead := hmid.initRead
            frameLe := hmid.frameLe
            spAlign := hmid.spAlign
            spFit := hmid.spFit
            locMod := hmid.locMod
            disj := hmid.disj
            depthLe := hd'le
            rspEq := by
              dsimp only
              rw [updateReg_ne _ _ (Ne.symm hrNeRsp), updateReg_eq, hnewRsp]
            retSlot := hmid.retSlot
            frameOut := hmid.frameOut
          }
      · cases hds
  | movRR d src =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | movImm64 d v =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | movImm32Z d v =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, put, BitVec.zeroExtend, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | movImm32S d v =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | xorSelf32 d =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | aluRR op d src =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | aluRI8 op d v =>
    simp only [regAllocOfRegOp] at hmap
    cases hdeq : (d == .rsp) with
    | false =>
      simp only [hdeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, hdeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := fun h => by rw [h] at hdeq; simp at hdeq
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
    | true =>
      have hdRsp : d = .rsp := beq_iff_eq.mp hdeq
      subst hdRsp
      simp only [beq_self_eq_true, ↓reduceIte] at hmap
      split at hmap
      · rename_i hcond
        simp only [Option.some.injEq] at hmap; subst hmap
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        have hse := signExtend_lt128_m v hcond.2
        rcases hcond.1 with rfl | rfl
        · simp only [stackDepthRegStep, beq_self_eq_true, ↓reduceIte] at hds
          split at hds
          · simp only [Option.some.injEq] at hds; subst hds
            refine ⟨_, rfl, rfl, {
              regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
              srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
              ok := hok', heapSize := hmid.heapSize, flags := rfl
              memPerm := hmid.memPerm, initRead := hmid.initRead
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
              rspEq := by
                simp only [updateReg_eq, evalAluOp, hse, hmid.rspEq]
                exact sub_w_sub_w_m a.sp depth v.toNat
              retSlot := hmid.retSlot, frameOut := hmid.frameOut
            }⟩
          · cases hds
        · simp only [stackDepthRegStep, beq_self_eq_true, ↓reduceIte] at hds
          split at hds
          · rename_i hleD
            simp only [Option.some.injEq] at hds; subst hds
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hleD
            refine ⟨_, rfl, rfl, {
              regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
              srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
              ok := hok', heapSize := hmid.heapSize, flags := rfl
              memPerm := hmid.memPerm, initRead := hmid.initRead
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
              rspEq := by
                simp only [updateReg_eq, evalAluOp, hse, hmid.rspEq]
                exact sub_w_add_w_cancel_m a.sp depth v.toNat hleD.2
              retSlot := hmid.retSlot, frameOut := hmid.frameOut
            }⟩
          · cases hds
      · cases hmap
  | aluRI32 op d v =>
    simp only [regAllocOfRegOp] at hmap
    cases hdeq : (d == .rsp) with
    | false =>
      simp only [hdeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, hdeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := fun h => by rw [h] at hdeq; simp at hdeq
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
    | true =>
      have hdRsp : d = .rsp := beq_iff_eq.mp hdeq
      subst hdRsp
      simp only [beq_self_eq_true, ↓reduceIte] at hmap
      split at hmap
      · rename_i hcond
        simp only [Option.some.injEq] at hmap; subst hmap
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        have hse := signExtend32_lt2p31_m v hcond.2
        rcases hcond.1 with rfl | rfl
        · simp only [stackDepthRegStep, beq_self_eq_true, ↓reduceIte] at hds
          split at hds
          · simp only [Option.some.injEq] at hds; subst hds
            refine ⟨_, rfl, rfl, {
              regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
              srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
              ok := hok', heapSize := hmid.heapSize, flags := rfl
              memPerm := hmid.memPerm, initRead := hmid.initRead
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
              rspEq := by
                simp only [updateReg_eq, evalAluOp, hse, hmid.rspEq]
                exact sub_w_sub_w_m a.sp depth v.toNat
              retSlot := hmid.retSlot, frameOut := hmid.frameOut
            }⟩
          · cases hds
        · simp only [stackDepthRegStep, beq_self_eq_true, ↓reduceIte] at hds
          split at hds
          · rename_i hleD
            simp only [Option.some.injEq] at hds; subst hds
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hleD
            refine ⟨_, rfl, rfl, {
              regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
              srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
              ok := hok', heapSize := hmid.heapSize, flags := rfl
              memPerm := hmid.memPerm, initRead := hmid.initRead
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
              rspEq := by
                simp only [updateReg_eq, evalAluOp, hse, hmid.rspEq]
                exact sub_w_add_w_cancel_m a.sp depth v.toNat hleD.2
              retSlot := hmid.retSlot, frameOut := hmid.frameOut
            }⟩
          · cases hds
      · cases hmap
  | imulRR d src =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | shiftCl op d =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | shiftImm8 op d n =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | cmpRR l r =>
    simp only [regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
    refine ⟨_, rfl, rfl, {
      regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live
      notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize
      flags := by simp [FlagLivenessInvRA, NobleNative.step, regOp, hmid.regsEq]
      memPerm := hmid.memPerm, initRead := hmid.initRead
      frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
      locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
      rspEq := hmid.rspEq, retSlot := hmid.retSlot, frameOut := hmid.frameOut
    }⟩
  | cmpRI8 l v =>
    simp only [regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
    refine ⟨_, rfl, rfl, {
      regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live
      notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize
      flags := by simp [FlagLivenessInvRA, NobleNative.step, regOp, hmid.regsEq]
      memPerm := hmid.memPerm, initRead := hmid.initRead
      frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
      locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
      rspEq := hmid.rspEq, retSlot := hmid.retSlot, frameOut := hmid.frameOut
    }⟩
  | cmpRI32 l v =>
    simp only [regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
    refine ⟨_, rfl, rfl, {
      regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live
      notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize
      flags := by simp [FlagLivenessInvRA, NobleNative.step, regOp, hmid.regsEq]
      memPerm := hmid.memPerm, initRead := hmid.initRead
      frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
      locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
      rspEq := hmid.rspEq, retSlot := hmid.retSlot, frameOut := hmid.frameOut
    }⟩
  | testSelf r =>
    simp only [regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
    refine ⟨_, rfl, rfl, {
      regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live
      notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize
      flags := by simp [FlagLivenessInvRA, NobleNative.step, regOp, hmid.regsEq]
      memPerm := hmid.memPerm, initRead := hmid.initRead
      frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
      locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
      rspEq := hmid.rspEq, retSlot := hmid.retSlot, frameOut := hmid.frameOut
    }⟩
  | incReg d =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := rfl
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | setccAl cc =>
    simp only [regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
    cases hfl : s.flags with
    | none => simp [NobleNative.step, regOp, requireB, hfl] at hok'
    | some fl =>
      have hflS : stS.flags = some fl := hmid.flags.trans hfl
      let v : BitVec 64 := if evalCond cc fl then 1#64 else 0#64
      let newRax := ((stS.regs .rax >>> 8) <<< 8) ||| v
      refine ⟨{ stS with regs := updateReg stS.regs .rax newRax, pc := nextPc, steps := stS.steps + 1 },
        by simp [stepInstStrictFlags, hflS, newRax, v], rfl, {
        regsEq := by
          dsimp only [newRax, v]
          simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some,
            hmid.regsEq, shr8_shl8_eq_mask_m, setcc_val_eq_m]
          rfl
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize
        flags := by simp [FlagLivenessInvRA, NobleNative.step, regOp, requireB, put, hfl, hflS]
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (by decide), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩
  | movzxAl d =>
    simp only [regAllocOfRegOp] at hmap
    cases hdne : (d != .rsp) with
    | false => simp [hdne] at hmap
    | true =>
      simp only [hdne, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [stackDepthRegStep, Option.some.injEq] at hds; subst hds
      have hdNe : d ≠ .rsp := bne_iff_ne.mp hdne
      refine ⟨_, rfl, rfl, {
        regsEq := by simp [NobleNative.step, regOp, put, hmid.regsEq, movzxAl_mask_m]
        srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
        memPerm := hmid.memPerm, initRead := hmid.initRead
        frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
        rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hdNe), hmid.rspEq]
        retSlot := hmid.retSlot, frameOut := hmid.frameOut
      }⟩

private theorem midRA_step_mem_nonTransfer
    {L : Layout} {a : Call} {mem0 : Mem} {readable writable : List MemRange}
    {endPc curPc nextPc depth depth' : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {xi : X86Inst}
    {s : Cpu} {stS : StrictRAState}
    (hmid : MidStateRelRA L a mem0 readable writable endPc curPc depth s stS)
    (hnt : X86_64ScalarSuperoptSem.transfer op = false)
    (hmap : regAllocOfBridgeOp op = some xi)
    (hds : stackDepthStep L.frame depth op = some depth')
    (hd'le : depth' ≤ L.frame)
    (hok' : (NobleNative.step L a s op).ok = true) :
    ∃ stS',
      stepInstStrictFlags xi nextPc stS = some stS' ∧
      stS'.steps = stS.steps + 1 ∧
      MidStateRelRA L a mem0 readable writable endPc nextPc depth'
        (NobleNative.step L a s op) stS' := by
  have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
    rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
  cases op with
  | reg i =>
    exact midRA_step_reg_nonTransfer hmid hnt hmap hds hd'le hok'
  | load byteOp dst p =>
    cases byteOp with
    | true => cases hmap
    | false =>
      simp only [stackDepthStep, Option.some.injEq] at hds; subst hds
      cases hidx : p.index with
      | none =>
        simp only [regAllocOfBridgeOp, hidx] at hmap
        split at hmap
        · rename_i hbp
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbp
          split at hmap
          · rename_i hd127
            simp only [Option.some.injEq] at hmap; subst hmap
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd127
            have hdU8 : (UInt8.ofNat (-p.disp).toNat).toNat = (-p.disp).toNat := by
              change (-p.disp).toNat % 256 = (-p.disp).toNat; omega
            have hstepEq : NobleNative.step L a s (.load false dst p) =
                put (readSlot L a s (-p.disp).toNat) dst (s.slot L (-p.disp).toNat) := by
              simp [NobleNative.step, hbp.1, hidx]
            rw [hstepEq] at hok' ⊢
            have hok2 := hok'
            simp only [put, readSlot, requireB, inFrame, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hok2
            have hrbp : s.r .rbp = a.sp - w L.top := hok2.2.1.1.1.1.1
            have hd8 : 8 ≤ (-p.disp).toNat := hok2.2.1.1.1.2
            have hdLoc : (-p.disp).toNat ≤ L.locals := hok2.2.1.1.2
            have hdMod : (-p.disp).toNat % 8 = 0 := hok2.2.1.2
            have hsome : (s.stack (L.top + (-p.disp).toNat)).isSome = true := hok2.2.2
            cases hst : s.stack (L.top + (-p.disp).toNat) with
            | none => rw [hst] at hsome; cases hsome
            | some v =>
              have htotLe : L.top + (-p.disp).toNat ≤ L.frame := by unfold Layout.frame; omega
              have htotMod : (L.top + (-p.disp).toNat) % 8 = 0 := by
                have := L.top_mod; omega
              have haddr : stS.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat (-p.disp).toNat).toNat =
                  a.sp - w (L.top + (-p.disp).toNat) := by
                rw [hmid.regsEq, hrbp, hdU8]
                exact sub_w_sub_w_m a.sp L.top (-p.disp).toNat
              have hread : readMem64Le stS.mem
                  (stS.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat (-p.disp).toNat).toNat) = v := by
                rw [haddr]
                exact hmid.initRead.2 (L.top + (-p.disp).toNat) v (by omega) htotLe htotMod hst
              refine ⟨_, rfl, rfl, {
                regsEq := by
                  dsimp only
                  rw [hread]
                  simp only [put, readSlot, requireB, Cpu.slot, hst, Option.getD_some, hmid.regsEq]
                srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
                ok := hok'
                heapSize := hmid.heapSize, flags := hmid.flags
                memPerm := hmid.memPerm, initRead := hmid.initRead
                frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
                locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
                rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hbp.2), hmid.rspEq]
                retSlot := hmid.retSlot, frameOut := hmid.frameOut
              }⟩
          · cases hmap
        · cases hmap
      | some idx =>
        simp only [regAllocOfBridgeOp, hidx] at hmap
        split at hmap
        · rename_i hc
          simp only [Option.some.injEq] at hmap; subst hmap
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          have hstepEq : NobleNative.step L a s (.load false dst p) =
              let v := loadAt a s (s.r p.base + s.r idx) 8
              put (requireB s v.isSome) dst (v.getD 0) := by
            simp [NobleNative.step, effective, hidx, hc.1.1]
          rw [hstepEq] at hok' ⊢
          dsimp only at hok' ⊢
          cases hloc : locate a.regions 0 (s.r p.base + s.r idx).toNat 8 with
          | none => simp only [loadAt, hloc, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
          | some ow =>
            rcases ow with ⟨o, wr⟩
            cases hld : loadBytes s.heap o 8 with
            | none => simp only [loadAt, hloc, hld, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
            | some v =>
              have hread : readMem64Le stS.mem (stS.regs p.base + stS.regs idx) = v := by
                rw [hmid.regsEq, readMem64Le_eq_readU64_m]
                exact loadBytes_eq_readLoadWidth_m (lw := .u64) hmid.memPerm.2.2.2 hmid.memPerm.2.2.1
                  hmid.initRead.1 hloc hld
              refine ⟨_, rfl, rfl, {
                regsEq := by
                  dsimp only
                  rw [hread]
                  simp only [loadAt, hloc, hld, put, requireB, Option.getD_some, hmid.regsEq]
                srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live, notHalt := hmid.notHalt
                ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
                memPerm := hmid.memPerm, initRead := hmid.initRead
                frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
                locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le
                rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hc.1.2), hmid.rspEq]
                retSlot := hmid.retSlot, frameOut := hmid.frameOut
              }⟩
        · cases hmap
  | store byteOp p src =>
    cases byteOp with
    | true => cases hmap
    | false =>
      simp only [stackDepthStep, Option.some.injEq] at hds; subst hds
      cases hidx : p.index with
      | none =>
        simp only [regAllocOfBridgeOp, hidx] at hmap
        split at hmap
        · rename_i hbp
          have hbpEq : p.base = .rbp := beq_iff_eq.mp hbp
          split at hmap
          · rename_i hd127
            simp only [Option.some.injEq] at hmap; subst hmap
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd127
            have hdU8 : (UInt8.ofNat (-p.disp).toNat).toNat = (-p.disp).toNat := by
              change (-p.disp).toNat % 256 = (-p.disp).toNat; omega
            have hstepEq : NobleNative.step L a s (.store false p src) =
                save (requireB s (inFrame L a s (-p.disp).toNat)) (L.top + (-p.disp).toNat) (s.r src) := by
              simp [NobleNative.step, hbpEq, hidx]
            rw [hstepEq] at hok' ⊢
            have hok2 := hok'
            simp only [save, requireB, inFrame, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok2
            have hrbp : s.r .rbp = a.sp - w L.top := hok2.2.1.1.1.1
            have hd8 : 8 ≤ (-p.disp).toNat := hok2.2.1.1.2
            have hdLoc : (-p.disp).toNat ≤ L.locals := hok2.2.1.2
            have hdMod : (-p.disp).toNat % 8 = 0 := hok2.2.2
            have htotLe : L.top + (-p.disp).toNat ≤ L.frame := by unfold Layout.frame; omega
            have htotMod : (L.top + (-p.disp).toNat) % 8 = 0 := by
              have := L.top_mod; omega
            have haddr : stS.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat (-p.disp).toNat).toNat =
                a.sp - w (L.top + (-p.disp).toNat) := by
              rw [hmid.regsEq, hrbp, hdU8]
              exact sub_w_sub_w_m a.sp L.top (-p.disp).toNat
            have hws := writeStackSlot_preserves_m (L := L) (a := a) (m := stS.mem)
              (d := L.top + (-p.disp).toNat) (val := stS.regs src) hmid.frameLe hmid.spFit
              (by omega) htotLe htotMod
            refine ⟨_, rfl, rfl, ?_⟩
            refine {
              regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := rfl, live := hmid.live
              notHalt := hmid.notHalt
              ok := hok'
              heapSize := hmid.heapSize, flags := hmid.flags, memPerm := hmid.memPerm
              initRead := ⟨?_, ?_⟩
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le, rspEq := hmid.rspEq
              retSlot := by dsimp only; rw [haddr]; exact hws.2.1.trans hmid.retSlot
              frameOut := fun p' hout hnotW => by
                dsimp only; rw [haddr]; exact (hws.2.2.1 p' hout).trans (hmid.frameOut p' hout hnotW)
            }
            · intro p' b hcv
              dsimp only; rw [haddr]
              have hout : ¬ inStackRegion a.sp L.frame p' := by
                unfold callerVisibleMem at hcv
                cases hlp : locate a.regions 0 p'.toNat 1 with
                | none => simp [hlp] at hcv
                | some ow =>
                  have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p' 1 ow.1 ow.2
                    hmid.memPerm.2.2.1 (by decide) hlp
                  simpa [BitVec.add_zero] using authorized_read_outside_stack_m hdisjS (by decide) hauth 0 (by decide)
              exact (hws.2.2.1 p' hout).trans (hmid.initRead.1 p' b hcv)
            · intro d' v hd'lo hd'hi hd'mod hstk
              dsimp only
              simp only [save] at hstk
              rw [haddr]
              by_cases heq : d' = L.top + (-p.disp).toNat
              · subst heq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstk
                rw [← hstk, ← hmid.regsEq]
                exact hws.1
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hstk
                exact (hws.2.2.2 d' hd'lo hd'hi hd'mod heq).trans
                  (hmid.initRead.2 d' v hd'lo hd'hi hd'mod hstk)
          · cases hmap
        · cases hmap
      | some idx =>
        simp only [regAllocOfBridgeOp, hidx] at hmap
        split at hmap
        · rename_i hc
          simp only [Option.some.injEq] at hmap; subst hmap
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          have hstepEq : NobleNative.step L a s (.store false p src) =
              storeAt a s (s.r p.base + s.r idx) (s.r src) 8 := by
            simp [NobleNative.step, effective, hidx, hc.1]
          rw [hstepEq] at hok' ⊢
          cases hloc : locate a.regions 0 (s.r p.base + s.r idx).toNat 8 with
          | none => simp only [storeAt, hloc] at hok'; cases hok'
          | some ow =>
            rcases ow with ⟨o, wr⟩
            cases wr with
            | false => simp only [storeAt, hloc] at hok'; cases hok'
            | true =>
              have hfrW : ∀ p', ¬ inStackRegion a.sp L.frame p' →
                  (∀ r ∈ regionsWritable a.regions, ¬ inRange p' r) → stS.mem p' = mem0 p' := by
                intro p' hout hnotW; exact hmid.frameOut p' hout (by rw [hmid.memPerm.2.1]; exact hnotW)
              have hhs := heapStore_preserves_unified (L := L) (a := a) (mem0 := mem0)
                (m := stS.mem) (heap := s.heap) (addr := s.r p.base + s.r idx)
                (val := s.r src) (sw := .u64) (o := o)
                hdisjS hmid.memPerm.2.2.2 hmid.memPerm.2.2.1 hmid.heapSize hmid.initRead.1 hfrW hloc
              have hmEq : writeMem64Le stS.mem (stS.regs p.base + stS.regs idx) (stS.regs src) =
                  writeStoreWidth stS.mem (s.r p.base + s.r idx) .u64 (s.r src) := by
                rw [hmid.regsEq, writeMem64Le_eq_writeU64_m]; rfl
              have hsrPres := stack_and_ret_preserved_of_inStackRegion_eq_m (L := L) (a := a) hhs.1
              have hstAtEq : storeAt a s (s.r p.base + s.r idx) (s.r src) 8 =
                  { s with heap := writeBytes o (s.r src) 8 s.heap } := by
                simp only [storeAt, hloc]
              rw [hstAtEq] at hok' ⊢
              refine ⟨{ stS with
                mem := writeMem64Le stS.mem (stS.regs p.base + stS.regs idx) (stS.regs src),
                pc := nextPc, steps := stS.steps + 1 }, rfl, rfl, {
                regsEq := hmid.regsEq
                srcPc := hmid.srcPc
                tgtPc := rfl
                live := hmid.live
                notHalt := hmid.notHalt
                ok := hok'
                heapSize := by simp only [writeBytes_size, hmid.heapSize]
                flags := by dsimp [FlagLivenessInvRA]; exact hmid.flags
                memPerm := hmid.memPerm
                initRead := ⟨fun p' b hcv => by dsimp only at hcv ⊢; rw [hmEq]; exact hhs.2.1 p' b hcv,
                  fun d' v hd'lo hd'hi hd'mod hstk => by
                    dsimp only at hstk ⊢; rw [hmEq, hsrPres.2 d' hd'lo hd'hi]
                    exact hmid.initRead.2 d' v hd'lo hd'hi hd'mod hstk⟩
                frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
                locMod := hmid.locMod, disj := hmid.disj, depthLe := hd'le, rspEq := hmid.rspEq
                retSlot := by dsimp only; rw [hmEq, hsrPres.1, hmid.retSlot]
                frameOut := fun p' hout hnotW => by
                  dsimp only at hnotW ⊢; rw [hmEq]
                  exact hhs.2.2 p' hout (by rw [← hmid.memPerm.2.1]; exact hnotW)
              }⟩
        · cases hmap
  | _ => cases hmap

private theorem midRA_step_last
    {L : Layout} {a : Call} {image : List UInt8}
    {depthOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {endPc curPc depth : Nat} {op : X86_64ScalarSuperoptSem.Inst} {xi : X86Inst}
    {s : Cpu} {stS : StrictRAState}
    (hmid : MidStateRelRA L a mem0 readable writable endPc curPc depth s stS)
    (hdec : decodeAt image curPc = some (xi, endPc))
    (hmatch : instBridgeMatchRA op xi = true)
    (hstk : checkFragStackDepth L.frame depthOf endPc depth [op] = true)
    (hok' : (NobleNative.step L a s op).ok = true) :
    ∃ stS',
      execX86StrictFlags image 1 stS = some stS' ∧
      stS'.steps = stS.steps + 1 ∧
      BridgeToRegAllocRel L a depthOf mem0 readable writable (NobleNative.step L a s op) stS' := by
  have hdec' : decodeAt image stS.pc = some (xi, endPc) := by rw [hmid.tgtPc]; exact hdec
  have hmap : regAllocOfBridgeOp op = some xi := beq_iff_eq.mp hmatch
  have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
    rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
  cases htr : X86_64ScalarSuperoptSem.transfer op with
  | false =>
    cases hds : stackDepthStep L.frame depth op with
    | none => simp [checkFragStackDepth, hds] at hstk
    | some depth' =>
      obtain ⟨hd'le, hdeq⟩ := checkFragStackDepth_single_nonTransfer_m htr hds hstk
      obtain ⟨stS', hstep, hsteps, hmid'⟩ :=
        midRA_step_mem_nonTransfer (nextPc := endPc) hmid htr hmap hds hd'le hok'
      have hex1 : execX86StrictFlags image 1 stS = some stS' := by
        change (if stS.halted then some stS else
          match decodeAt image stS.pc with
          | some (inst, nextPc) =>
            match stepInstStrictFlags inst nextPc stS with
            | some st' => execX86StrictFlags image 0 st'
            | none => none
          | none => none) = some stS'
        simp [hmid.notHalt, hdec', hstep, execX86StrictFlags]
      refine ⟨stS', hex1, hsteps, {
        regsEq := fun r _ => by rw [hmid'.regsEq]
        pcEq := fun _ => by rw [hmid'.tgtPc, hmid'.srcPc]
        heapSize := hmid'.heapSize
        frameOut := hmid'.frameOut
        invs := {
          flagLiveness := hmid'.flags
          memPerm := hmid'.memPerm
          initRead := hmid'.initRead
          stackRep := ⟨hmid'.frameLe, hmid'.spAlign, hmid'.spFit, hmid'.locMod, hdisjS,
            hmid'.retSlot, fun _ => ⟨by rw [hmid'.srcPc, ← hdeq]; exact hd'le,
              by rw [hmid'.srcPc, ← hdeq]; exact hmid'.rspEq⟩⟩
          retCont := ⟨by rw [hmid'.live, hmid'.notHalt]; rfl,
            fun _ h => by rw [hmid'.live] at h; cases h⟩
          fault := hmid'.ok
        }
      }⟩
  | true =>
    rcases transfer_eq_true_cases_m htr with ⟨d, rfl⟩ | ⟨cc, d, rfl⟩ | rfl
    · simp only [regAllocOfBridgeOp, regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
      simp only [checkFragStackDepth, stackDepthStep, stackDepthRegStep, Bool.and_eq_true,
        decide_eq_true_eq] at hstk
      cases happ : applyRel32 endPc d with
      | none => rw [happ] at hstk; simp at hstk
      | some tgt =>
        rw [happ] at hstk
        have hdeq : depth = depthOf tgt := beq_iff_eq.mp hstk.2
        have hstep : stepInstStrictFlags (.jmpRel32 d) endPc stS =
            some { stS with pc := tgt, steps := stS.steps + 1 } := by
          simp [stepInstStrictFlags, happ]
        have hsrc : NobleNative.step L a s (.reg (.jmpRel32 d)) = { s with pc := tgt } := by
          simp [NobleNative.step, regOp, branch, hmid.srcPc, happ]
        refine ⟨{ stS with pc := tgt, steps := stS.steps + 1 },
          by simp [execX86StrictFlags, hmid.notHalt, hdec', hstep], rfl, ?_⟩
        rw [hsrc]
        exact {
          regsEq := fun r _ => by rw [hmid.regsEq]
          pcEq := fun _ => rfl
          heapSize := hmid.heapSize
          frameOut := hmid.frameOut
          invs := {
            flagLiveness := hmid.flags
            memPerm := hmid.memPerm
            initRead := hmid.initRead
            stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisjS,
              hmid.retSlot, fun _ => ⟨by rw [← hdeq]; exact hmid.depthLe,
                by rw [← hdeq]; exact hmid.rspEq⟩⟩
            retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl,
              fun _ h => by rw [hmid.live] at h; cases h⟩
            fault := hmid.ok
          }
        }
    · simp only [regAllocOfBridgeOp, regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
      simp only [checkFragStackDepth, stackDepthStep, stackDepthRegStep, Bool.and_eq_true,
        decide_eq_true_eq] at hstk
      cases happ : applyRel32 endPc d with
      | none => rw [happ] at hstk; simp at hstk
      | some tgt =>
        rw [happ] at hstk
        simp only [Bool.and_eq_true, beq_iff_eq] at hstk
        obtain ⟨_, hdeqEnd, hdeqTgt⟩ := hstk
        cases hfl : s.flags with
        | none =>
          simp only [NobleNative.step, regOp, requireB, hfl, Option.isSome_none,
            Bool.and_false] at hok'
          split at hok'
          · simp [branch] at hok'; split at hok' <;> cases hok'
          · cases hok'
        | some fl =>
          have hflS : stS.flags = some fl := hmid.flags.trans hfl
          cases hcond : evalCond cc fl with
          | true =>
            have hstep : stepInstStrictFlags (.jccRel32 cc d) endPc stS =
                some { stS with pc := tgt, steps := stS.steps + 1 } := by
              simp [stepInstStrictFlags, hflS, hcond, happ]
            have hsrc : NobleNative.step L a s (.reg (.jccRel32 cc d)) =
                { s with pc := tgt, ok := s.ok && true } := by
              simp [NobleNative.step, regOp, requireB, branch, hfl, hcond, hmid.srcPc, happ]
            refine ⟨{ stS with pc := tgt, steps := stS.steps + 1 },
              by simp [execX86StrictFlags, hmid.notHalt, hdec', hstep], rfl, ?_⟩
            rw [hsrc]
            exact {
              regsEq := fun r _ => by rw [hmid.regsEq]
              pcEq := fun _ => rfl
              heapSize := hmid.heapSize
              frameOut := hmid.frameOut
              invs := {
                flagLiveness := by simp [FlagLivenessInvRA, hfl, hflS]
                memPerm := hmid.memPerm
                initRead := hmid.initRead
                stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisjS,
                  hmid.retSlot, fun _ => ⟨by rw [← hdeqTgt]; exact hmid.depthLe,
                    by rw [← hdeqTgt]; exact hmid.rspEq⟩⟩
                retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl,
                  fun _ h => by rw [hmid.live] at h; cases h⟩
                fault := by simp [FaultInv, hmid.ok]
              }
            }
          | false =>
            have hstep : stepInstStrictFlags (.jccRel32 cc d) endPc stS =
                some { stS with pc := endPc, steps := stS.steps + 1 } := by
              simp [stepInstStrictFlags, hflS, hcond]
            have hsrc : NobleNative.step L a s (.reg (.jccRel32 cc d)) =
                { s with ok := s.ok && true } := by
              simp [NobleNative.step, regOp, requireB, hfl, hcond]
            refine ⟨{ stS with pc := endPc, steps := stS.steps + 1 },
              by simp [execX86StrictFlags, hmid.notHalt, hdec', hstep], rfl, ?_⟩
            rw [hsrc]
            exact {
              regsEq := fun r _ => by rw [hmid.regsEq]
              pcEq := fun _ => hmid.srcPc.symm
              heapSize := hmid.heapSize
              frameOut := hmid.frameOut
              invs := {
                flagLiveness := by simp [FlagLivenessInvRA, hfl, hflS]
                memPerm := hmid.memPerm
                initRead := hmid.initRead
                stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisjS,
                  hmid.retSlot, fun _ => ⟨by rw [hmid.srcPc, ← hdeqEnd]; exact hmid.depthLe,
                    by rw [hmid.srcPc, ← hdeqEnd]; exact hmid.rspEq⟩⟩
                retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl,
                  fun _ h => by rw [hmid.live] at h; cases h⟩
                fault := by simp [FaultInv, hmid.ok]
              }
            }
    · -- Explicit Halt-on-Return: `stepInstStrictFlags .ret` sets `halted := true` and keeps
      -- `stS.regs .rsp = a.sp`, while `NobleRegionMachine` sets `u.r .rsp = a.sp + 8#64`!
      simp only [regAllocOfBridgeOp, regAllocOfRegOp, Option.some.injEq] at hmap; subst hmap
      cases h0 : (depth == 0) with
      | false => simp [checkFragStackDepth, stackDepthStep, stackDepthRegStep, h0] at hstk
      | true =>
        have hd0' : depth = 0 := beq_iff_eq.mp h0
        have hrsp0 : stS.regs .rsp = a.sp := by rw [hmid.rspEq, hd0']; simp [w]
        have hsrsp0 : s.r .rsp = a.sp := by rw [← hmid.regsEq, hrsp0]
        refine ⟨{ stS with halted := true, pc := endPc, steps := stS.steps + 1 },
          by simp [execX86StrictFlags, hmid.notHalt, hdec', stepInstStrictFlags], rfl, ?_⟩
        exact {
          regsEq := fun r hr => by
            rcases hr with hlive | hne
            · simp [NobleNative.step, regOp] at hlive
            · simp [NobleNative.step, regOp, put, updateReg_ne _ _ hne, hmid.regsEq]
          pcEq := fun h => by simp [NobleNative.step, regOp] at h
          heapSize := hmid.heapSize
          frameOut := hmid.frameOut
          invs := {
            flagLiveness := hmid.flags
            memPerm := hmid.memPerm
            initRead := hmid.initRead
            stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisjS,
              hmid.retSlot, fun h => by simp [NobleNative.step, regOp] at h⟩
            retCont := ⟨by simp [NobleNative.step, regOp], fun rv hrv => by
              simp only [NobleNative.step, regOp, hsrsp0, Option.some.injEq] at hrv
              subst hrv
              exact ⟨hmid.retSlot, rfl, hrsp0, by simp [NobleNative.step, regOp, put, hsrsp0]⟩⟩
            fault := by simp [FaultInv, NobleNative.step, regOp, hsrsp0, hmid.ok]
          }
        }

private theorem midRA_step_ops
    {L : Layout} {a : Call} {image : List UInt8}
    {depthOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {endPc : Nat} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (curPc depth : Nat)
      (s : Cpu) (stS : StrictRAState),
      MidStateRelRA L a mem0 readable writable endPc curPc depth s stS →
      checkFragBridgeRA image curPc endPc ops = true →
      checkFragStackDepth L.frame depthOf endPc depth ops = true →
      (ops.foldl (NobleNative.step L a) s).ok = true →
      ∃ stS',
        execX86StrictFlags image ops.length stS = some stS' ∧
        stS'.steps = stS.steps + ops.length ∧
        BridgeToRegAllocRel L a depthOf mem0 readable writable (ops.foldl (NobleNative.step L a) s) stS'
  | [], curPc, depth, s, stS, hmid, hcb, hstk, _ => by
    simp only [checkFragBridgeRA, beq_iff_eq] at hcb
    simp only [checkFragStackDepth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
      rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
    refine ⟨stS, rfl, rfl, {
      regsEq := fun r _ => by dsimp only [List.foldl]; rw [hmid.regsEq]
      pcEq := fun _ => by dsimp only [List.foldl]; rw [hmid.tgtPc, hmid.srcPc, hcb]
      heapSize := hmid.heapSize
      frameOut := hmid.frameOut
      invs := {
        flagLiveness := hmid.flags, memPerm := hmid.memPerm, initRead := hmid.initRead
        stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisjS,
          hmid.retSlot, fun _ => ⟨by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.2]; exact hmid.depthLe,
            by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.2]; exact hmid.rspEq⟩⟩
        retCont := ⟨by dsimp only [List.foldl]; rw [hmid.live, hmid.notHalt]; rfl,
          fun _ h => by dsimp only [List.foldl] at h; rw [hmid.live] at h; cases h⟩
        fault := hmid.ok
      }
    }⟩
  | [op], curPc, depth, s, stS, hmid, hcb, hstk, hok => by
    simp only [checkFragBridgeRA] at hcb
    cases hdec : decodeAt image curPc with
    | none => simp [hdec] at hcb
    | some p =>
      rcases p with ⟨xi, nextPc⟩
      simp only [hdec, Bool.and_eq_true, beq_iff_eq] at hcb
      obtain ⟨rfl, hmatch⟩ := hcb
      exact midRA_step_last hmid hdec hmatch hstk hok
  | op :: op2 :: rest, curPc, depth, s, stS, hmid, hcb, hstk, hok => by
    simp only [checkFragBridgeRA, Bool.and_eq_true, Bool.not_eq_true'] at hcb
    obtain ⟨hnt, hcb⟩ := hcb
    cases hdec : decodeAt image curPc with
    | none => simp [hdec] at hcb
    | some p =>
      rcases p with ⟨xi, nextPc⟩
      simp only [hdec, Bool.and_eq_true] at hcb
      obtain ⟨hmatch, hcbRest⟩ := hcb
      simp only [checkFragStackDepth] at hstk
      cases hds : stackDepthStep L.frame depth op with
      | none => simp [hds] at hstk
      | some depth' =>
        simp only [hds, Bool.and_eq_true, decide_eq_true_eq] at hstk
        obtain ⟨hd'le, hstkRest⟩ := hstk
        have hok1 : (NobleNative.step L a s op).ok = true :=
          foldl_step_ok_imp_m (op2 :: rest) (NobleNative.step L a s op) hok
        obtain ⟨stS1, hstep1, hsteps1, hmid1⟩ :=
          midRA_step_mem_nonTransfer hmid hnt (beq_iff_eq.mp hmatch) hds hd'le hok1
        obtain ⟨stSFin, hexRest, hstepsRest, hrelFin⟩ :=
          midRA_step_ops (op2 :: rest) nextPc depth' (NobleNative.step L a s op) stS1
            hmid1 hcbRest hstkRest hok
        have hdec' : decodeAt image stS.pc = some (xi, nextPc) := by rw [hmid.tgtPc]; exact hdec
        refine ⟨stSFin, ?_, by simp only [List.length_cons] at hstepsRest ⊢; omega, hrelFin⟩
        change execX86StrictFlags image ((op2 :: rest).length + 1) stS = some stSFin
        simp only [execX86StrictFlags, hmid.notHalt, Bool.false_eq_true, ↓reduceIte, hdec', hstep1]
        exact hexRest

private theorem compact_preserves_ra
    {L : Layout} {a : Call} {depthOf : Nat → Nat} {mem0 : Mem}
    {readable writable : List MemRange} {t : Cpu} {stS : StrictRAState}
    (hrel : BridgeToRegAllocRel L a depthOf mem0 readable writable t stS) :
    BridgeToRegAllocRel L a depthOf mem0 readable writable (compact L t) stS := by
  have hr : (compact L t).r = t.r := (compact_preserves L t 0 rfl (Nat.zero_le _)).1
  exact {
    regsEq := fun r h => by rw [hr]; exact hrel.regsEq r h
    pcEq := hrel.pcEq
    heapSize := hrel.heapSize
    frameOut := hrel.frameOut
    invs := {
      flagLiveness := hrel.invs.flagLiveness
      memPerm := hrel.invs.memPerm
      initRead := ⟨hrel.invs.initRead.1, fun d v hdlo hdhi hdmod hstk => by
        rw [(compact_preserves L t d hdmod hdhi).2] at hstk
        exact hrel.invs.initRead.2 d v hdlo hdhi hdmod hstk⟩
      stackRep := hrel.invs.stackRep
      retCont := ⟨hrel.invs.retCont.1, fun rv hrv => by
        have h := hrel.invs.retCont.2 rv hrv
        exact ⟨h.1, h.2.1, h.2.2.1, by rw [hr]; exact h.2.2.2⟩⟩
      fault := hrel.invs.fault
    }
  }

/-- Canonical entry `StrictRAState` for `NobleRegionMachine -> X86_64RegAllocSem`. -/
def mkRegAllocEntryState (L : Layout) (a : Call) (mem0 : Mem) : StrictRAState :=
  { regs := a.regs
    flags := none
    pc := 0
    mem := mkUnifiedMem a.sp L.frame mem0 a.stackMem0 (readMem64Le a.stackMem0 a.sp)
    halted := false
    steps := 0 }

/-- **Model 2 Entry Theorem (`bridge_to_regalloc_entry`):** establishes `BridgeToRegAllocRel`
and all Step 4 invariants at entry for arbitrary `a.stackMem0 : Mem` and `mem0 : Mem`. -/
theorem bridge_to_regalloc_entry {L : Layout} {a : Call} {image : List UInt8}
    {depthOf : Nat → Nat} {mem0 : Mem}
    (hprog : BridgeRegAllocProgramClass L image depthOf)
    (hv : valid L a = true)
    (hcm : CallMem a mem0) :
    BridgeToRegAllocRel L a depthOf mem0 (regionsReadable a.regions) (regionsWritable a.regions)
      (entry a) (mkRegAllocEntryState L a mem0) := by
  unfold BridgeRegAllocProgramClass checkProgramBridgeRA at hprog
  simp only [Bool.and_eq_true, beq_iff_eq] at hprog
  obtain ⟨⟨⟨_, hlocMod⟩, hd0⟩, _⟩ := hprog
  obtain ⟨hfr, halign, hsp8⟩ := valid_stack_parts_m hv
  have hdisjS := valid_to_stackMemDisjoint hv
  have hlimLt : L.frame + 8 < 2 ^ 64 := by omega
  refine {
    regsEq := fun _ _ => rfl
    pcEq := fun _ => rfl
    heapSize := valid_heap hv
    frameOut := fun p hout _ =>
      mkUnifiedMem_outside a.sp L.frame hlimLt mem0 a.stackMem0 (readMem64Le a.stackMem0 a.sp) p hout
    invs := {
      flagLiveness := rfl
      memPerm := ⟨rfl, rfl, valid_region_bounds hv, valid_disjoint hv⟩
      initRead := ⟨?_, fun _ _ _ _ _ h => by cases h⟩
      stackRep := ⟨hfr, halign, hsp8, hlocMod, hdisjS,
        mkUnifiedMem_retAddr a.sp L.frame hlimLt mem0 a.stackMem0 (readMem64Le a.stackMem0 a.sp),
        fun _ => ⟨by change depthOf 0 ≤ L.frame; rw [hd0]; exact Nat.zero_le _,
          by change a.regs .rsp = a.sp - w (depthOf 0); rw [hd0]; simp [Call.sp, w]⟩⟩
      retCont := ⟨rfl, fun _ h => by cases h⟩
      fault := rfl
    }
  }
  intro p b hcv
  unfold callerVisibleMem at hcv
  cases hlp : locate a.regions 0 p.toNat 1 with
  | none => simp [hlp] at hcv
  | some ow =>
    rcases ow with ⟨o, wr⟩
    simp only [entry, hlp] at hcv
    cases hget : a.heap0[o]? with
    | none => simp [hget] at hcv
    | some opt =>
      cases opt with
      | none => simp [hget] at hcv
      | some b' =>
        simp only [hget, Option.join_some, Option.some.injEq] at hcv
        subst hcv
        have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 o wr
          (valid_region_bounds hv) (by decide) hlp
        have hout : ¬ inStackRegion a.sp L.frame p := by
          simpa [BitVec.add_zero] using authorized_read_outside_stack_m hdisjS (by decide) hauth 0 (by decide)
        dsimp only [mkRegAllocEntryState]
        rw [mkUnifiedMem_outside a.sp L.frame hlimLt mem0 a.stackMem0 _ p hout]
        have hmb := hcm p.toNat o wr b' hlp hget
        rwa [w_of_toNat_m] at hmb

/-- **Model 2 Step Theorem (`bridge_to_regalloc_step`):** every committed `NobleRegionMachine.advance`
fragment step preserves `BridgeToRegAllocRel` and executes exactly `fragInsnCount L s.pc`
instructions in `execX86StrictFlags`. -/
theorem bridge_to_regalloc_step {L : Layout} {a : Call} {image : List UInt8}
    {depthOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {s s' : Cpu} {stS : StrictRAState}
    (hprog : BridgeRegAllocProgramClass L image depthOf)
    (hrel : BridgeToRegAllocRel L a depthOf mem0 readable writable s stS)
    (hadv : advance L a s = some s') :
    ∃ stS',
      execX86StrictFlags image (fragInsnCount L s.pc) stS = some stS' ∧
      stS'.steps = stS.steps + fragInsnCount L s.pc ∧
      BridgeToRegAllocRel L a depthOf mem0 readable writable s' stS' := by
  have hlive : s.returned = none := advance_live hadv
  have htickEq : s' = tick L a s.pc s := advance_eq rfl hadv
  have hok' : s'.ok = true := by
    simp only [advance] at hadv
    split at hadv
    · rename_i hc; cases hadv; exact (Bool.and_eq_true_iff.mp hc).2
    · cases hadv
  unfold tick at htickEq
  cases hat : atPC L s.pc with
  | none => simp only [hat] at htickEq; subst htickEq; cases hok'
  | some b =>
    simp only [hat] at htickEq
    have hbMem : b ∈ program L := List.mem_of_find?_eq_some hat
    have hbPc : b.pc = s.pc := by
      have h := List.find?_some (l := program L) (p := fun c => c.pc == s.pc) (by unfold atPC at hat; exact hat)
      exact beq_iff_eq.mp h
    unfold BridgeRegAllocProgramClass checkProgramBridgeRA at hprog
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hprog
    obtain ⟨⟨hdle, hcb⟩, hstk⟩ := hprog.2 b hbMem
    have hnotHalt : stS.halted = false := by
      have h := hrel.invs.retCont.1; rw [hlive] at h; exact h.symm
    obtain ⟨hfr, halign, hsp8, hlocMod, hdisjS, hretSlot, hliveStk⟩ := hrel.invs.stackRep
    obtain ⟨_, hrspEq⟩ := hliveStk hlive
    have hdisjRW : StackMemDisjoint a.sp L.frame readable writable := by
      rw [hrel.invs.memPerm.1, hrel.invs.memPerm.2.1]; exact hdisjS
    have hmid0 : MidStateRelRA L a mem0 readable writable b.nextPC b.pc (depthOf b.pc)
        { s with pc := b.nextPC } stS := {
      regsEq := funext fun r => hrel.regsEq r (Or.inl hlive)
      srcPc := rfl
      tgtPc := by rw [hbPc]; exact hrel.pcEq hlive
      live := hlive
      notHalt := hnotHalt
      ok := hrel.invs.fault
      heapSize := hrel.heapSize
      flags := hrel.invs.flagLiveness
      memPerm := hrel.invs.memPerm
      initRead := hrel.invs.initRead
      frameLe := hfr, spAlign := halign, spFit := hsp8, locMod := hlocMod, disj := hdisjRW
      depthLe := hdle
      rspEq := by rw [hbPc]; exact hrspEq
      retSlot := hretSlot
      frameOut := hrel.frameOut
    }
    have hokEval : (evalCode L a b s).ok = true := by
      rw [htickEq] at hok'
      unfold shrink at hok'
      split at hok'
      · rwa [compact_ok] at hok'
      · exact hok'
    obtain ⟨stS', hex, hsteps, hrelEval⟩ := midRA_step_ops b.ops b.pc (depthOf b.pc)
      { s with pc := b.nextPC } stS hmid0 hcb hstk hokEval
    have hcount : fragInsnCount L s.pc = b.ops.length := by unfold fragInsnCount; rw [hat]
    rw [hcount]
    refine ⟨stS', hex, hsteps, ?_⟩
    rw [htickEq]
    unfold shrink
    split
    · exact compact_preserves_ra hrelEval
    · exact hrelEval

theorem bridge_to_regalloc_sim {L : Layout} {a : Call} {image : List UInt8}
    {depthOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    (hprog : BridgeRegAllocProgramClass L image depthOf) :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat} {stS : StrictRAState},
      BridgeToRegAllocRel L a depthOf mem0 readable writable s stS →
      execRegionInsns L a f s = some (u, insns) →
      ∃ stSFin,
        execX86StrictFlags image insns stS = some stSFin ∧
        stSFin.steps = stS.steps + insns ∧
        BridgeToRegAllocRel L a depthOf mem0 readable writable u stSFin ∧
        stSFin.halted = true
  | 0, s, u, insns, stS, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret; cases hex
      exact ⟨stS, rfl, rfl, hrel, hrel.invs.retCont.1.symm.trans hret⟩
    · cases hex
  | f + 1, s, u, insns, stS, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret; cases hex
      exact ⟨stS, rfl, rfl, hrel, hrel.invs.retCont.1.symm.trans hret⟩
    · cases hadv : advance L a s with
      | none => simp [hadv] at hex
      | some t =>
        simp only [hadv] at hex
        cases hrest : execRegionInsns L a f t with
        | none => simp [hrest] at hex
        | some p =>
          rcases p with ⟨u', insns'⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          obtain ⟨stS1, hex1, hsteps1, hrel1⟩ := bridge_to_regalloc_step hprog hrel hadv
          obtain ⟨stSFin, hex2, hsteps2, hrelFin, hhalt⟩ := bridge_to_regalloc_sim hprog hrel1 hrest
          exact ⟨stSFin, execX86StrictFlags_compose image hex1 hex2, by omega, hrelFin, hhalt⟩

/-- **Model 2 Transfer Theorem (`bridge_to_regalloc_transfer`):** transfers ANY `NobleRegionMachine`
run (`execRegionInsns`) in `BridgeRegAllocProgramClass` to BOTH `X86_64FlagSafety.execX86StrictFlags`
AND `X86_64RegAllocSem.execX86` (for arbitrary `stackMem0 : Mem`, `mem0 : Mem`, `flags0 : X86Flags`),
handling halt-on-return semantics explicitly! -/
theorem bridge_to_regalloc_transfer {L : Layout} {a : Call} {image : List UInt8}
    {depthOf : Nat → Nat} {mem0 : Mem} {flags0 : X86Flags}
    {f : Nat} {u : Cpu} {insns : Nat}
    (hprog : BridgeRegAllocProgramClass L image depthOf)
    (hv : valid L a = true)
    (hcm : CallMem a mem0)
    (hex : execRegionInsns L a f (entry a) = some (u, insns)) :
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let stS0 := mkRegAllocEntryState L a mem0
    let st0 : RegAllocState :=
      { regs := stS0.regs, flags := flags0, pc := 0, mem := stS0.mem, halted := false, steps := 0 }
    ResourceAccInvRA L a image (entry a) stS0 ∧
    ∃ stSFin stFin,
      execX86StrictFlags image insns stS0 = some stSFin ∧
      execX86 image insns st0 = some stFin ∧
      raStatesAgree stFin stSFin ∧
      BridgeToRegAllocRel L a depthOf mem0 readable writable u stSFin ∧
      stFin.halted = true ∧
      stFin.steps = insns ∧
      (∀ r, r ≠ .rsp → stFin.regs r = u.r r) ∧
      stFin.regs .rax = u.r .rax ∧
      stFin.regs .rsp = a.sp ∧
      u.r .rsp = a.sp + 8#64 ∧
      readMem64Le stFin.mem a.sp = readMem64Le a.stackMem0 a.sp ∧
      (∀ p b, callerVisibleMem a u.heap p = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.mem p = b) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stFin.mem) writable := by
  intro readable writable stS0 st0
  have hrel0 := bridge_to_regalloc_entry hprog hv hcm
  have hresAcc : ResourceAccInvRA L a image (entry a) stS0 := by
    intro f' u' insns' hex'
    obtain ⟨stSF, htrF, hstepsF, _, hhF⟩ := bridge_to_regalloc_sim hprog hrel0 hex'
    exact ⟨stSF, htrF, hhF, hstepsF⟩
  obtain ⟨stSFin, htrStrict, hstepsFin, hrelFin, hhalt⟩ := bridge_to_regalloc_sim hprog hrel0 hex
  obtain ⟨stFin, htrBase, hagree⟩ := execX86StrictFlags_to_execX86
    (⟨rfl, rfl, rfl, rfl, rfl⟩ : raStatesAgree st0 stS0) (fun _ h => by cases h) htrStrict
  have huRet : ∃ rv, u.returned = some rv := by
    have hs := hrelFin.invs.retCont.1
    rw [hhalt] at hs
    cases hr : u.returned with
    | none => rw [hr] at hs; cases hs
    | some rv => exact ⟨rv, rfl⟩
  obtain ⟨rv, hrv⟩ := huRet
  obtain ⟨hretSlot, hrvEq, hrspHalt, hrspSrc⟩ := hrelFin.invs.retCont.2 rv hrv
  have hdisjS := valid_to_stackMemDisjoint hv
  obtain ⟨hfr, _, hsp8⟩ := valid_stack_parts_m hv
  rcases hagree with ⟨hregsA, hmemA, hpcA, hhaltA, hstepsA⟩
  refine ⟨hresAcc, stSFin, stFin, htrStrict, htrBase, ⟨hregsA, hmemA, hpcA, hhaltA, hstepsA⟩,
    hrelFin, hhaltA.trans hhalt, by rw [hstepsA, hstepsFin]; simp [mkRegAllocEntryState],
    fun r hne => by rw [hregsA]; exact hrelFin.regsEq r (Or.inr hne),
    by rw [hregsA]; exact hrelFin.regsEq .rax (Or.inr (by decide)),
    by rw [hregsA]; exact hrspHalt, hrspSrc,
    by rw [hmemA, hretSlot, hrvEq], ?_, ?_⟩
  · intro p b hcv
    unfold unifiedToHeapMem
    have hout : ¬ inStackRegion a.sp L.frame p := by
      unfold callerVisibleMem at hcv
      cases hlp : locate a.regions 0 p.toNat 1 with
      | none => simp [hlp] at hcv
      | some ow =>
        have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 ow.1 ow.2
          (valid_region_bounds hv) (by decide) hlp
        simpa [BitVec.add_zero] using authorized_read_outside_stack_m hdisjS (by decide) hauth 0 (by decide)
    have hb : inStackRegionB a.sp L.frame p = false := by
      cases h : inStackRegionB a.sp L.frame p with
      | false => rfl
      | true => exact absurd ((inStackRegionB_iff a.sp L.frame (by omega) p).mp h) hout
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hmemA]
    exact hrelFin.invs.initRead.1 p b hcv
  · intro p hnotW
    unfold unifiedToHeapMem
    cases hb : inStackRegionB a.sp L.frame p with
    | true => rfl
    | false =>
      have hout : ¬ inStackRegion a.sp L.frame p := fun hin => by
        have ht := (inStackRegionB_iff a.sp L.frame (by omega) p).mpr hin
        rw [hb] at ht; cases ht
      rw [hmemA]
      exact hrelFin.frameOut p hout hnotW

/-! ### Model 2 Concrete Instance: Spilling Leaf with Arbitrary `stackMem0 : Mem` -/

/-- Spilling leaf kernel (`raSpillLayout`, 15 instructions, `frame = 32` B):
pushes callee-saved `rbx` & `rbp`, sets `rbp = rsp`, allocates 16 B spill frame (`sub rsp, 16`),
loads 64-bit word from read-only `[rdi + rcx]`, spills to `[rbp - 8]` and `rdx` to `[rbp - 16]`,
reloads both spills, sums them into `rax`, stores the 64-bit result into writable `[rsi + rcx]`,
tears down the spill frame, restores `rbp` and `rbx`, and executes `ret`. -/
def raSpillF0 : Fragment := ⟨0x00,
  encodeInst (.pushReg .rbx) ++             -- 1 B
  encodeInst (.pushReg .rbp) ++             -- 1 B
  encodeInst (.movRR .rbp .rsp) ++          -- 3 B
  encodeInst (.aluRI8 .sub .rsp 16#8) ++    -- 4 B
  encodeInst (.loadMemIdx .rbx .rdi .rcx) ++ -- 4 B (read-only 64-bit load)
  encodeInst (.storeSpill 8 .rbx) ++        -- 4 B (`[rbp - 8] := readU64(rdi+rcx)`)
  encodeInst (.storeSpill 16 .rdx) ++       -- 4 B (`[rbp - 16] := rdx`)
  encodeInst (.loadSpill .rax 8) ++         -- 4 B
  encodeInst (.loadSpill .rbx 16) ++        -- 4 B
  encodeInst (.aluRR .add .rax .rbx) ++     -- 3 B (`rax := load + rdx`, clears flags!)
  encodeInst (.storeMemIdx .rsi .rcx .rax) ++ -- 4 B (writable 64-bit store!)
  encodeInst (.aluRI8 .add .rsp 16#8) ++    -- 4 B
  encodeInst (.popReg .rbp) ++              -- 1 B
  encodeInst (.popReg .rbx) ++              -- 1 B
  encodeInst .ret⟩                          -- 1 B (43 B, 15 instructions)

def raSpillLayout : Layout := ⟨[raSpillF0], [.rbx], 16⟩
def raSpillImage : List UInt8 := imageBytes raSpillLayout.image

theorem raSpill_in_bridge_class :
    BridgeRegAllocProgramClass raSpillLayout raSpillImage (fun _ => 0) ∧
    checkImageFlagLivenessB raSpillLayout = true := by
  exact ⟨by unfold BridgeRegAllocProgramClass; decide +kernel, by decide +kernel⟩

private theorem raSpill_atPC_00 : atPC raSpillLayout 0x00 = some ⟨0x00, 43, [
    .reg (.pushReg .rbx), .reg (.pushReg .rbp), .reg (.movRR .rbp .rsp),
    .reg (.aluRI8 .sub .rsp 16#8),
    .load false .rbx ⟨.rdi, some .rcx, 0#64⟩,
    .store false ⟨.rbp, none, -8#64⟩ .rbx,
    .store false ⟨.rbp, none, -16#64⟩ .rdx,
    .load false .rax ⟨.rbp, none, -8#64⟩,
    .load false .rbx ⟨.rbp, none, -16#64⟩,
    .reg (.aluRR .add .rax .rbx),
    .store false ⟨.rsi, some .rcx, 0#64⟩ .rax,
    .reg (.aluRI8 .add .rsp 16#8),
    .reg (.popReg .rbp), .reg (.popReg .rbx), .reg .ret]⟩ := rfl

/-- **Model 2 Concrete Instance (`bridge_regalloc_inst_spilling_leaf`):**
End-to-end promotion of `raSpillLayout` (15 instructions, 32 B stack frame, `[rbp - 8]`/`[rbp - 16]`
spills, read-only `[rdi + rcx]` load, writable `[rsi + rcx]` store) into BOTH
`X86_64FlagSafety.execX86StrictFlags` AND `X86_64RegAllocSem.execX86` for arbitrary
`stackMem0 : Mem`, `mem0 : Mem`, `flags0 : X86Flags`, and valid read-only/writable regions! -/
theorem bridge_regalloc_inst_spilling_leaf
    (regs : RegFile) (stackMem0 mem0 : Mem) (flags0 : X86Flags)
    (roBytes : Array UInt8) (outBuf : Buf)
    (hroSz : roBytes.size = 8) (houtSz : outBuf.size = 8) (hrcx0 : regs .rcx = 0#64)
    (hv : valid raSpillLayout ⟨regs, stackMem0,
      [⟨regs .rdi, roBytes.size, false⟩, ⟨regs .rsi, outBuf.size, true⟩],
      roBytes.map some ++ outBuf⟩ = true)
    (hcm : CallMem ⟨regs, stackMem0,
      [⟨regs .rdi, roBytes.size, false⟩, ⟨regs .rsi, outBuf.size, true⟩],
      roBytes.map some ++ outBuf⟩ mem0) :
    let a : Call := ⟨regs, stackMem0,
      [⟨regs .rdi, roBytes.size, false⟩, ⟨regs .rsi, outBuf.size, true⟩],
      roBytes.map some ++ outBuf⟩
    let stS0 := mkRegAllocEntryState raSpillLayout a mem0
    let st0 : RegAllocState :=
      { regs := stS0.regs, flags := flags0, pc := 0, mem := stS0.mem, halted := false, steps := 0 }
    let expected := readU64 mem0 (regs .rdi) + regs .rdx
    ∃ stSFin stFin,
      execX86StrictFlags raSpillImage 15 stS0 = some stSFin ∧
      execX86 raSpillImage 15 st0 = some stFin ∧
      raStatesAgree stFin stSFin ∧
      stFin.halted = true ∧
      stFin.steps = 15 ∧
      stFin.regs .rax = expected ∧
      stFin.regs .rbx = regs .rbx ∧
      stFin.regs .rbp = regs .rbp ∧
      stFin.regs .r12 = regs .r12 ∧
      stFin.regs .r13 = regs .r13 ∧
      stFin.regs .r14 = regs .r14 ∧
      stFin.regs .r15 = regs .r15 ∧
      stFin.regs .rsp = regs .rsp ∧
      readMem64Le stFin.mem (regs .rsp) = readMem64Le stackMem0 (regs .rsp) ∧
      readU64 (unifiedToHeapMem a.sp raSpillLayout.frame mem0 stFin.mem) (regs .rsi) = expected ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp raSpillLayout.frame mem0 stFin.mem)
        (regionsWritable a.regions) := by
  intro a stS0 st0 expected
  obtain ⟨hfr, halign, hsp8⟩ := valid_stack_parts_m hv
  have hspLo : 32 ≤ (regs .rsp).toNat := by simpa [raSpillLayout, Layout.frame, Layout.top, Layout.pushes, a, Call.sp] using hfr
  have hdisj : disjoint a.regions = true := valid_disjoint hv
  have hfit := valid_region_bounds hv
  have hlocRo : locate a.regions 0 (regs .rdi).toNat 8 = some (0, false) := by
    have h1 := (hfit ⟨regs .rdi, roBytes.size, false⟩ (List.mem_cons_self ..)).1
    simp [a, locate, hroSz]
  have hlocOut : locate a.regions 0 (regs .rsi).toNat 8 = some (8, true) := by
    have hap : apart (regs .rdi).toNat roBytes.size (regs .rsi).toNat outBuf.size = true := by
      simpa only [disjoint, a, List.all_cons, List.all_nil, Bool.and_true] using hdisj
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, hroSz, houtSz] at hap
    have hnot : (decide ((regs .rdi).toNat ≤ (regs .rsi).toNat) &&
        decide ((regs .rsi).toNat + 8 ≤ (regs .rdi).toNat + 8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [a, locate, hroSz, houtSz]; omega
  have hroInit : ∀ k, k < 8 → a.heap0[0 + k]? = some (some (mem0 (regs .rdi + w k))) := by
    intro k hk
    have hlen : k < roBytes.size := by omega
    have hget : a.heap0[0 + k]? = some (some roBytes[k]) := by
      simp [a, Array.getElem?_append_left, hlen]
    have hsub := locate_sub a.regions 0 (regs .rdi).toNat 8 0 false k hdisj hlocRo hk
    have hmb := hcm ((regs .rdi).toNat + k) (0 + k) false roBytes[k] hsub hget
    rw [w_add] at hmb
    rw [hmb, hget]
  have hldRo : loadBytes a.heap0 0 8 = some (readU64 mem0 (regs .rdi)) := by
    rw [loadBytes_eight hroInit, readU64_bytes]
  -- Stack offset arithmetic for the 32-byte frame
  have hsign16 : (16#8 : BitVec 8).signExtend 64 = 16#64 := rfl
  have hsp8sub : (regs .rsp).toNat - (regs .rsp - 8#64).toNat = 8 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hsp16sub : (regs .rsp).toNat - (regs .rsp - 8#64 - 8#64).toNat = 16 := by
    have : regs .rsp - 8#64 - 8#64 = regs .rsp - 16#64 := by rw [BitVec.sub_sub]; rfl
    rw [this, BitVec.toNat_sub]; simp; omega
  have hsp16eq : regs .rsp - 8#64 - 8#64 = regs .rsp - w 16 := by rw [BitVec.sub_sub]; rfl
  have hsp32eq : regs .rsp - w 16 - 16#64 = regs .rsp - w 32 := by
    rw [BitVec.sub_sub]; rfl
  have hsp32back : regs .rsp - w 32 + 16#64 = regs .rsp - w 16 := by
    rw [← hsp32eq, BitVec.sub_add_cancel]
  have hsp16back : regs .rsp - w 16 + 8#64 = regs .rsp - 8#64 := by
    rw [← hsp16eq, BitVec.sub_add_cancel]
  have hsp16wsub : (regs .rsp).toNat - (regs .rsp - w 16).toNat = 16 := by
    rw [← hsp16eq]; exact hsp16sub
  have hspBack0 : regs .rsp - 8#64 + 8#64 = regs .rsp := BitVec.sub_add_cancel _ _
  have hd8 : (-(-8#64 : W)).toNat = 8 := rfl
  have hd16 : (-(-16#64 : W)).toNat = 16 := rfl
  have htop : raSpillLayout.top = 16 := rfl
  have hfrEq : raSpillLayout.frame = 32 := rfl
  have hlocEq : raSpillLayout.locals = 16 := rfl
  have hdiAdd : regs .rdi + 0#64 = regs .rdi := BitVec.add_zero _
  have hsiAdd : regs .rsi + 0#64 = regs .rsi := BitVec.add_zero _
  have heval : execRegionInsns raSpillLayout a 2 (entry a) =
      some (tick raSpillLayout a 0x00 (entry a), 15) := by
    simp [execRegionInsns, advance, tick, fragInsnCount, raSpill_atPC_00, evalCode,
      NobleNative.step, regOp, entry, shrink, put, arith, requireB, save, readSlot, inFrame,
      Cpu.slot, effective, loadAt, storeAt, evalAluOp, updateReg, htop, hfrEq, hlocEq,
      Call.sp, hrcx0, hdiAdd, hsiAdd, hlocRo, hldRo, hlocOut, hsign16,
      hsp8sub, hsp16wsub, hsp16eq, hsp32eq, hsp32back, hsp16back, hspBack0, a,
      -BitVec.toNat_sub, -BitVec.toNat_add]
  obtain ⟨_, stSFin, stFin, htrS, htrB, hagree, _, hhalt, hsteps, hregsNe, hrax,
    hrspHalt, _, hretSlot, hcvAgree, hframe⟩ :=
    bridge_to_regalloc_transfer (flags0 := flags0) raSpill_in_bridge_class.1 hv hcm heval
  have htick :
      (tick raSpillLayout a 0x00 (entry a)).r .rax = expected ∧
      (tick raSpillLayout a 0x00 (entry a)).r .rbx = regs .rbx ∧
      (tick raSpillLayout a 0x00 (entry a)).r .rbp = regs .rbp ∧
      (tick raSpillLayout a 0x00 (entry a)).r .r12 = regs .r12 ∧
      (tick raSpillLayout a 0x00 (entry a)).r .r13 = regs .r13 ∧
      (tick raSpillLayout a 0x00 (entry a)).r .r14 = regs .r14 ∧
      (tick raSpillLayout a 0x00 (entry a)).r .r15 = regs .r15 ∧
      (tick raSpillLayout a 0x00 (entry a)).heap = writeBytes 8 expected 8 a.heap0 := by
    simp [tick, raSpill_atPC_00, evalCode, NobleNative.step, regOp, entry, shrink,
      put, arith, requireB, save, readSlot, inFrame, Cpu.slot, effective, loadAt, storeAt, evalAluOp,
      updateReg, htop, hfrEq, hlocEq, Call.sp, hrcx0, hdiAdd, hsiAdd, hlocRo, hldRo, hlocOut, hsign16,
      hsp8sub, hsp16wsub, hsp16eq, hsp32eq, hsp32back, hsp16back, hspBack0,
      expected, a, -BitVec.toNat_sub, -BitVec.toNat_add]
  have hheapSz : a.heap0.size = 16 := by simp [a, hroSz, houtSz]
  have houtRead : readU64 (unifiedToHeapMem a.sp raSpillLayout.frame mem0 stFin.mem) (regs .rsi) = expected := by
    have hsiFit : (regs .rsi).toNat + 8 ≤ 2 ^ 64 :=
      locate_fit a.regions 0 (regs .rsi).toNat 8 8 true (fun r hr => (hfit r hr).1) hlocOut
    have hbyteEq : ∀ k, k < 8 →
        unifiedToHeapMem a.sp raSpillLayout.frame mem0 stFin.mem (regs .rsi + w k) =
        (expected >>> (8 * k)).toNat.toUInt8 := by
      intro k hk
      apply hcvAgree
      have hsub := locate_sub a.regions 0 (regs .rsi).toNat 8 8 true k hdisj hlocOut hk
      have hto : (regs .rsi + w k).toNat = (regs .rsi).toNat + k := toNat_add_w (by omega)
      have hwr := writeBytes_get_written 8 expected 8 a.heap0 k hk (by omega)
      unfold callerVisibleMem
      rw [hto, hsub]; dsimp only; rw [htick.2.2.2.2.2.2.2, hwr]; rfl
    have hbuf8 : ∀ k, k < 8 →
        (writeBytes 8 expected 8 a.heap0)[8 + k]? =
        some (some (unifiedToHeapMem a.sp raSpillLayout.frame mem0 stFin.mem (regs .rsi + w k))) := by
      intro k hk
      rw [hbyteEq k hk]
      exact writeBytes_get_written 8 expected 8 a.heap0 k hk (by omega)
    have hld8 := loadBytes_eight hbuf8
    have hldW : loadBytes (writeBytes 8 expected 8 a.heap0) 8 8 = some expected :=
      roundtrip8 8 expected a.heap0 (by omega)
    rw [hldW] at hld8
    rw [readU64_bytes]
    exact (Option.some.inj hld8).symm
  refine ⟨stSFin, stFin, htrS, htrB, hagree, hhalt, hsteps,
    by rw [hrax]; exact htick.1,
    by rw [hregsNe .rbx (by decide)]; exact htick.2.1,
    by rw [hregsNe .rbp (by decide)]; exact htick.2.2.1,
    by rw [hregsNe .r12 (by decide)]; exact htick.2.2.2.1,
    by rw [hregsNe .r13 (by decide)]; exact htick.2.2.2.2.1,
    by rw [hregsNe .r14 (by decide)]; exact htick.2.2.2.2.2.1,
    by rw [hregsNe .r15 (by decide)]; exact htick.2.2.2.2.2.2.1,
    hrspHalt, hretSlot, houtRead, hframe⟩

/-! ============================================================================
    SECTION 2: MODEL 3 — `NobleRegionMachine -> X86_64StoreWorldSem`
    (Strict Flag-Clearing Correspondence via `X86_64FlagSafety`)
    ============================================================================ -/

/-- Exact isomorphism between `X86_64RegAllocSem.X86Flags` and `X86_64CallLinkSem.CallFlags`. -/
def x86FlagsToCallFlags (fl : X86Flags) : CallFlags :=
  { zf := fl.zf, sf := fl.sf, of := fl.of_, cf := fl.cf }

private theorem x86FlagsToCallFlags_sub (a b : BitVec 64) :
    x86FlagsToCallFlags (flagsOfSub a b) = cmpFlags64 a b := by
  unfold x86FlagsToCallFlags flagsOfSub cmpFlags64
  have hzf : (a == b) = (a - b == 0#64) := by
    by_cases h : a = b
    · subst h; simp
    · have hne : a - b ≠ 0#64 := fun hz => h (by
        have h1 := congrArg (· + b) hz; simpa [BitVec.sub_add_cancel] using h1)
      simp [beq_false_of_ne h, beq_false_of_ne hne]
  have hof : ((a - b).msb != a.msb) = (a.msb != (a - b).msb) := by
    cases (a - b).msb <;> cases a.msb <;> rfl
  have hcf : decide (a.toNat < b.toNat) = BitVec.ult a b := rfl
  rw [hzf, hof, hcf]

private theorem x86FlagsToCallFlags_test (a : BitVec 64) :
    x86FlagsToCallFlags (flagsOfTest a) =
      { zf := a == 0#64, sf := a.msb, of := false, cf := false } := rfl

/-- Project `CallLinkState`'s 16 named GPR fields into a total `RegFile`. -/
def callLinkRegs (st : CallLinkState) : RegFile := fun
  | .rax => st.rax | .rcx => st.rcx | .rdx => st.rdx | .rbx => st.rbx
  | .rsp => st.rsp | .rbp => st.rbp | .rsi => st.rsi | .rdi => st.rdi
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11
  | .r12 => st.r12 | .r13 => st.r13 | .r14 => st.r14 | .r15 => st.r15

private theorem callLinkRegs_with_rax (st : CallLinkState) (r : RegFile) (v : BitVec 64)
    (h : callLinkRegs st = r) {st' : CallLinkState}
    (hrax : st'.rax = v := by rfl) (hrcx : st'.rcx = st.rcx := by rfl)
    (hrdx : st'.rdx = st.rdx := by rfl) (hrbx : st'.rbx = st.rbx := by rfl)
    (hrsp : st'.rsp = st.rsp := by rfl) (hrbp : st'.rbp = st.rbp := by rfl)
    (hrsi : st'.rsi = st.rsi := by rfl) (hrdi : st'.rdi = st.rdi := by rfl)
    (hr8 : st'.r8 = st.r8 := by rfl) (hr9 : st'.r9 = st.r9 := by rfl)
    (hr10 : st'.r10 = st.r10 := by rfl) (hr11 : st'.r11 = st.r11 := by rfl)
    (hr12 : st'.r12 = st.r12 := by rfl) (hr13 : st'.r13 = st.r13 := by rfl)
    (hr14 : st'.r14 = st.r14 := by rfl) (hr15 : st'.r15 = st.r15 := by rfl) :
    callLinkRegs st' = updateReg r .rax v := by
  funext g; have hg := congrFun h g
  cases g <;> simp [callLinkRegs, updateReg, hrax, hrcx, hrdx, hrbx, hrsp, hrbp, hrsi, hrdi, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15] at hg ⊢ <;> exact hg

private theorem callLinkRegs_with_rsp (st : CallLinkState) (r : RegFile) (v : BitVec 64)
    (h : callLinkRegs st = r) {st' : CallLinkState}
    (hrax : st'.rax = st.rax := by rfl) (hrcx : st'.rcx = st.rcx := by rfl)
    (hrdx : st'.rdx = st.rdx := by rfl) (hrbx : st'.rbx = st.rbx := by rfl)
    (hrsp : st'.rsp = v := by rfl) (hrbp : st'.rbp = st.rbp := by rfl)
    (hrsi : st'.rsi = st.rsi := by rfl) (hrdi : st'.rdi = st.rdi := by rfl)
    (hr8 : st'.r8 = st.r8 := by rfl) (hr9 : st'.r9 = st.r9 := by rfl)
    (hr10 : st'.r10 = st.r10 := by rfl) (hr11 : st'.r11 = st.r11 := by rfl)
    (hr12 : st'.r12 = st.r12 := by rfl) (hr13 : st'.r13 = st.r13 := by rfl)
    (hr14 : st'.r14 = st.r14 := by rfl) (hr15 : st'.r15 = st.r15 := by rfl) :
    callLinkRegs st' = updateReg r .rsp v := by
  funext g; have hg := congrFun h g
  cases g <;> simp [callLinkRegs, updateReg, hrax, hrcx, hrdx, hrbx, hrsp, hrbp, hrsi, hrdi, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15] at hg ⊢ <;> exact hg

private theorem callLinkRegs_with_rbx_rsp (st : CallLinkState) (r : RegFile) (v sp' : BitVec 64)
    (h : callLinkRegs st = r) {st' : CallLinkState}
    (hrax : st'.rax = st.rax := by rfl) (hrcx : st'.rcx = st.rcx := by rfl)
    (hrdx : st'.rdx = st.rdx := by rfl) (hrbx : st'.rbx = v := by rfl)
    (hrsp : st'.rsp = sp' := by rfl) (hrbp : st'.rbp = st.rbp := by rfl)
    (hrsi : st'.rsi = st.rsi := by rfl) (hrdi : st'.rdi = st.rdi := by rfl)
    (hr8 : st'.r8 = st.r8 := by rfl) (hr9 : st'.r9 = st.r9 := by rfl)
    (hr10 : st'.r10 = st.r10 := by rfl) (hr11 : st'.r11 = st.r11 := by rfl)
    (hr12 : st'.r12 = st.r12 := by rfl) (hr13 : st'.r13 = st.r13 := by rfl)
    (hr14 : st'.r14 = st.r14 := by rfl) (hr15 : st'.r15 = st.r15 := by rfl) :
    callLinkRegs st' = updateReg (updateReg r .rsp sp') .rbx v := by
  funext g; have hg := congrFun h g
  cases g <;> simp [callLinkRegs, updateReg, hrax, hrcx, hrdx, hrbx, hrsp, hrbp, hrsi, hrdi, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15] at hg ⊢ <;> exact hg

/-! ### All 7 Step 4 Invariants & `BridgeToStoreWorldRel` for Model 3 (Shared with Model 4) -/

/-- **Models 3 & 4 Invariant 1 (`FlagLivenessInvCL`):** strict flag-clearing correspondence
between `NobleRegionMachine.Cpu.flags` and `StrictCallLinkState.flagsOpt`/`base.flags`. -/
def FlagLivenessInvCL (s : Cpu) (st : StrictCallLinkState) : Prop :=
  st.flagsOpt = s.flags.map x86FlagsToCallFlags ∧
  (∀ fl, st.flagsOpt = some fl → fl = st.base.flags)

/-- **Models 3 & 4 Invariant 3 (`InitReadInvCL`):** every initialized byte in `s.heap` agrees
with `st.base.mem`, AND every saved `rbx` entry in `st.base.savedRbx` matches its exact slot
in `s.stack`. -/
def InitReadInvCL (a : Call) (s : Cpu) (st : StrictCallLinkState) : Prop :=
  (∀ p b, callerVisibleMem a s.heap p = some b → st.base.mem p = b) ∧
  (∀ i (hi : i < st.base.savedRbx.length),
    s.stack (8 * (st.base.savedRbx.length - i)) = some (st.base.savedRbx[i]))

/-- **Models 3 & 4 Invariant 4 (`StackRepInvCL`):** arbitrary `a.stackMem0 : Mem` (passed directly
to `initCallLinkState`), 16-byte aligned entry stack, `StackMemDisjoint`, `L.frame ≤ st.base.stackLimit`,
bounded `st.base.maxStackUsed ≤ L.frame`, exact `stackDepth = savedRbx.length * 8 + stackAlloc`,
and live `st.base.rsp = a.sp - w st.base.stackDepth`. -/
def StackRepInvCL (L : Layout) (a : Call) (depthOf allocOf : Nat → Nat)
    (s : Cpu) (st : StrictCallLinkState) : Prop :=
  L.frame ≤ a.sp.toNat ∧
  a.sp.toNat % 16 = 8 ∧
  a.sp.toNat + 8 < 2 ^ 64 ∧
  L.frame ≤ st.base.stackLimit ∧
  st.base.rsp0 = a.sp ∧
  st.base.readable = regionsReadable a.regions ∧
  st.base.writable = regionsWritable a.regions ∧
  StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) ∧
  st.base.maxStackUsed ≤ L.frame ∧
  st.base.stackDepth = st.base.savedRbx.length * 8 + st.base.stackAlloc ∧
  (s.returned = none →
    st.base.stackDepth = depthOf s.pc ∧
    st.base.stackAlloc = allocOf s.pc ∧
    st.base.stackDepth ≤ L.frame ∧
    st.base.rsp = a.sp - w st.base.stackDepth)

/-- **Models 3 & 4 Invariant 5 (`RetContInvCL`):** exact return-continuation correspondence
between `NobleRegionMachine.Cpu.returned` and `CallLinkState.halted`/`retPc`/`rsp`. -/
def RetContInvCL (a : Call) (s : Cpu) (st : StrictCallLinkState) : Prop :=
  s.returned.isSome = st.base.halted ∧
  st.base.retPc = readMem64Le a.stackMem0 a.sp ∧
  (∀ rv, s.returned = some rv →
    st.base.retPc = rv ∧
    st.base.rsp = a.sp + 8#64 ∧
    st.base.stackDepth = 0 ∧
    st.base.stackAlloc = 0 ∧
    st.base.savedRbx = [])

/-- **Model 3 Invariant 7 (`ResourceAccInvSW`):** exact native-instruction count `insns` in
BOTH `ExecStoreWorldStrictFlags` AND `ExecStoreWorldLinkedStrictFlags`. -/
def ResourceAccInvSW (L : Layout) (a : Call) (image : List UInt8)
    (linkEnv : LinkEnv) (callees : List LinkedCallee) (havoc : Nat → CallerSavedHavoc)
    (s0 : Cpu) (st0 : StrictCallLinkState) : Prop :=
  ∀ f u insns,
    execRegionInsns L a f s0 = some (u, insns) →
    ∃ stFin,
      ExecStoreWorldStrictFlags image linkEnv havoc insns st0 stFin ∧
      ExecStoreWorldLinkedStrictFlags image callees havoc insns st0 stFin ∧
      stFin.base.halted = true

structure BridgeInvariantsCL (L : Layout) (a : Call) (depthOf allocOf : Nat → Nat)
    (readable writable : List MemRange) (s : Cpu) (st : StrictCallLinkState) : Prop where
  flagLiveness : FlagLivenessInvCL s st
  memPerm      : MemPermInv a readable writable
  initRead     : InitReadInvCL a s st
  stackRep     : StackRepInvCL L a depthOf allocOf s st
  retCont      : RetContInvCL a s st
  fault        : FaultInv s

/-- **Model 3 State Relation (`BridgeToStoreWorldRel`):** synchronized state relation between
`NobleRegionMachine.Cpu` and `X86_64FlagSafety.StrictCallLinkState` for `X86_64StoreWorldSem`. -/
structure BridgeToStoreWorldRel (L : Layout) (a : Call) (depthOf allocOf : Nat → Nat) (mem0 : Mem)
    (readable writable : List MemRange) (s : Cpu) (st : StrictCallLinkState) : Prop where
  regsEq   : callLinkRegs st.base = s.r
  pcEq     : s.returned = none → st.base.pc = s.pc
  heapSize : s.heap.size = total a.regions
  frameOut : memFramePreserved mem0 st.base.mem writable
  invs     : BridgeInvariantsCL L a depthOf allocOf readable writable s st

/-! ### Model 3 Declared Bridged Program Class (`BridgeStoreWorldProgramClass`) -/

def clOfRegOp : X86Inst → Option CallLinkInstr
  | .pushReg r => if r == .rbx then some .pushRbx else none
  | .popReg r => if r == .rbx then some .popRbx else none
  | .movRR _ _ => none
  | .movImm64 d imm => if d == .rax then some (.movabsRax imm) else none
  | .movImm32Z _ _ => none
  | .movImm32S _ _ => none
  | .xorSelf32 d => if d == .rax then some .xorEaxEax else none
  | .aluRR op d src =>
    if d == .rax && src == .rcx then
      match op with
      | .add => some .addRaxRcx
      | .sub => some .subRaxRcx
      | .band => some .andRaxRcx
      | .bor => some .orRaxRcx
      | .bxor => some .xorRaxRcx
    else none
  | .aluRI8 _ _ _ => none
  | .aluRI32 op d v =>
    if d == .rsp && v.toNat < 2 ^ 31 then
      match op with
      | .sub => some (.subRspImm32 v.toNat)
      | .add => some (.addRspImm32 v.toNat)
      | .band => none
      | .bor => none
      | .bxor => none
    else none
  | .imulRR d src => if d == .rax && src == .rcx then some .imulRaxRcx else none
  | .shiftCl op d =>
    if d == .rax then
      match op with
      | .shl => some .shlRaxCl
      | .shr => some .shrRaxCl
    else none
  | .shiftImm8 _ _ _ => none
  | .cmpRR l r => if l == .rax && r == .rcx then some .cmpRaxRcx else none
  | .cmpRI8 _ _ => none
  | .cmpRI32 _ _ => none
  | .testSelf r => if r == .rax then some .testRaxRax else none
  | .incReg d => if d == .rax then some .incRax else none
  | .setccAl cc =>
    match cc with
    | .eq => some .seteAl
    | .ne => some .setneAl
    | .ult => some .setbAl
    | .ule => some .setbeAl
    | .ugt => none
    | .uge => none
    | .slt => some .setlAl
    | .sle => some .setleAl
    | .sgt => none
    | .sge => none
  | .movzxAl _ => none
  | .loadSpill _ _ => none
  | .storeSpill _ _ => none
  | .loadMemIdx _ _ _ => none
  | .storeMemIdx _ _ _ => none
  | .jccRel32 cc d =>
    match cc with
    | .eq => some (.jeRel32 d)
    | .ne => none
    | .ult => none
    | .ule => none
    | .ugt => none
    | .uge => some (.jaeRel32 d)
    | .slt => none
    | .sle => none
    | .sgt => none
    | .sge => none
  | .jmpRel32 d => some (.jmpRel32 d)
  | .ret => some .ret

def clOfBridgeOp : X86_64ScalarSuperoptSem.Inst → Option CallLinkInstr
  | .reg i => clOfRegOp i
  | .load byteOp dst p =>
    if !byteOp && dst == .rax && p == ⟨.rdi, some .rcx, 0#64⟩ then some (.loadMem .u64) else none
  | .loadZ wd dst p =>
    if dst == .rax && p == ⟨.rdi, some .rcx, 0#64⟩ then
      match wd with
      | .w32 => some (.loadMem .u32)
      | .w16 => some (.loadMem .u16)
    else none
  | .lea _ _ => none
  | .imul _ _ _ => none
  | .cmpSlot _ _ => none
  | .store _ _ _ => none
  | .storeN _ _ _ => none
  | .mov32 _ _ => none

def swOfBridgeOp : X86_64ScalarSuperoptSem.Inst → Option StoreWorldInstr
  | .reg i => (clOfRegOp i).map StoreWorldInstr.base
  | .load byteOp dst p => (clOfBridgeOp (.load byteOp dst p)).map StoreWorldInstr.base
  | .loadZ wd dst p => (clOfBridgeOp (.loadZ wd dst p)).map StoreWorldInstr.base
  | .store byteOp p src =>
    if src == .rax && p == ⟨.rdi, some .rcx, 0#64⟩ then
      some (.storeMem (if byteOp then .u8 else .u64))
    else none
  | .storeN wd p src =>
    if src == .rax && p == ⟨.rdi, some .rcx, 0#64⟩ then
      match wd with
      | .w16 => some (.storeMem .u16)
      | .w32 => some (.storeMem .u32)
    else none
  | .lea _ _ => none
  | .imul _ _ _ => none
  | .cmpSlot _ _ => none
  | .mov32 _ _ => none

def clLenMatches (cli : CallLinkInstr) (len : Nat) : Bool :=
  match cli with
  | .pushRbx | .popRbx | .ret => len == 1
  | .xorEaxEax => len == 2
  | .addRaxRcx | .subRaxRcx | .andRaxRcx | .orRaxRcx
  | .xorRaxRcx | .shlRaxCl | .shrRaxCl | .cmpRaxRcx
  | .seteAl | .setneAl | .setbAl | .setbeAl
  | .setlAl | .setleAl | .testRaxRax | .incRax => len == 3
  | .imulRaxRcx | .movzxRaxAl => len == 4
  | .jmpRel32 _ | .callRel32 _ => len == 5
  | .jeRel32 _ | .jaeRel32 _ => len == 6
  | .subRspImm32 _ | .addRspImm32 _ => len == 7
  | .loadSlot _ _ | .storeSlot _ _ => len == 8
  | .movabsRax _ => len == 10
  | .loadMem _ => true

def swLenMatches (swi : StoreWorldInstr) (len : Nat) : Bool :=
  match swi with
  | .base cli => clLenMatches cli len
  | .bswap16Ax | .bswap32Eax => len == 2
  | .bswap64Rax => len == 3
  | .storeMem _ => true

def instBridgeMatchSW (op : X86_64ScalarSuperoptSem.Inst) (swi : StoreWorldInstr) (len : Nat) : Bool :=
  swOfBridgeOp op == some swi && swLenMatches swi len

def checkFragBridgeSW (image : List UInt8) (pc endPc : Nat) :
    List X86_64ScalarSuperoptSem.Inst → Bool
  | [] => pc == endPc
  | [op] =>
    match decodeStoreWorldAt image pc with
    | some (swi, len) => pc + len == endPc && instBridgeMatchSW op swi len
    | none => false
  | op :: ops =>
    !X86_64ScalarSuperoptSem.transfer op &&
    match decodeStoreWorldAt image pc with
    | some (swi, len) =>
      instBridgeMatchSW op swi len && checkFragBridgeSW image (pc + len) endPc ops
    | none => false

def clStackStepReg (frame d al : Nat) : X86Inst → Option (Nat × Nat)
  | .pushReg r =>
    if r == .rbx then (if al == 0 && d + 8 ≤ frame then some (d + 8, 0) else none) else some (d, al)
  | .popReg r =>
    if r == .rbx then (if al == 0 && 8 ≤ d then some (d - 8, 0) else none) else some (d, al)
  | .movRR _ _ => some (d, al)
  | .movImm64 _ _ => some (d, al)
  | .movImm32Z _ _ => some (d, al)
  | .movImm32S _ _ => some (d, al)
  | .xorSelf32 _ => some (d, al)
  | .aluRR _ _ _ => some (d, al)
  | .aluRI8 _ _ _ => some (d, al)
  | .aluRI32 op dst v =>
    if dst == .rsp then
      match op with
      | .sub => if v.toNat < 2 ^ 31 && d + v.toNat ≤ frame then some (d + v.toNat, al + v.toNat) else none
      | .add => if v.toNat < 2 ^ 31 && v.toNat ≤ al && v.toNat ≤ d then some (d - v.toNat, al - v.toNat) else none
      | .band => some (d, al)
      | .bor => some (d, al)
      | .bxor => some (d, al)
    else some (d, al)
  | .imulRR _ _ => some (d, al)
  | .shiftCl _ _ => some (d, al)
  | .shiftImm8 _ _ _ => some (d, al)
  | .cmpRR _ _ => some (d, al)
  | .cmpRI8 _ _ => some (d, al)
  | .cmpRI32 _ _ => some (d, al)
  | .testSelf _ => some (d, al)
  | .incReg _ => some (d, al)
  | .setccAl _ => some (d, al)
  | .movzxAl _ => some (d, al)
  | .loadSpill _ _ => some (d, al)
  | .storeSpill _ _ => some (d, al)
  | .loadMemIdx _ _ _ => some (d, al)
  | .storeMemIdx _ _ _ => some (d, al)
  | .jccRel32 _ _ => some (d, al)
  | .jmpRel32 _ => some (d, al)
  | .ret => if d == 0 && al == 0 then some (0, 0) else none

/-- Abstract `(stackDepth, stackAlloc)` transition for `CallLink`/`StoreWorld`. -/
def clStackStep (frame d al : Nat) : X86_64ScalarSuperoptSem.Inst → Option (Nat × Nat)
  | .reg i => clStackStepReg frame d al i
  | .lea _ _ => some (d, al)
  | .imul _ _ _ => some (d, al)
  | .cmpSlot _ _ => some (d, al)
  | .load _ _ _ => some (d, al)
  | .loadZ _ _ _ => some (d, al)
  | .store _ _ _ => some (d, al)
  | .storeN _ _ _ => some (d, al)
  | .mov32 _ _ => some (d, al)

def checkFragStackCL (frame : Nat) (depthOf allocOf : Nat → Nat) (endPc : Nat) :
    Nat → Nat → List X86_64ScalarSuperoptSem.Inst → Bool
  | d, al, [] => decide (d ≤ frame) && (d == depthOf endPc) && (al == allocOf endPc)
  | d, al, [op] =>
    match clStackStep frame d al op with
    | none => false
    | some (d', al') =>
      decide (d' ≤ frame) &&
      match op with
      | .reg .ret => d == 0 && al == 0
      | .reg (.jmpRel32 rel) =>
        match applyRel32 endPc rel with
        | some tgt => (d' == depthOf tgt) && (al' == allocOf tgt)
        | none => false
      | .reg (.jccRel32 _ rel) =>
        match applyRel32 endPc rel with
        | some tgt =>
          (d' == depthOf endPc) && (al' == allocOf endPc) &&
          (d' == depthOf tgt) && (al' == allocOf tgt)
        | none => false
      | _ => (d' == depthOf endPc) && (al' == allocOf endPc)
  | d, al, op :: ops =>
    match clStackStep frame d al op with
    | none => false
    | some (d', al') => decide (d' ≤ frame) && checkFragStackCL frame depthOf allocOf endPc d' al' ops

def checkProgramBridgeSW (L : Layout) (image : List UInt8) (depthOf allocOf : Nat → Nat) : Bool :=
  ImageBound L image &&
  (depthOf 0 == 0) &&
  (allocOf 0 == 0) &&
  (program L).all fun b =>
    decide (depthOf b.pc ≤ L.frame) &&
    checkFragBridgeSW image b.pc b.nextPC b.ops &&
    checkFragStackCL L.frame depthOf allocOf b.nextPC (depthOf b.pc) (allocOf b.pc) b.ops

def BridgeStoreWorldProgramClass (L : Layout) (image : List UInt8) (depthOf allocOf : Nat → Nat) : Prop :=
  checkProgramBridgeSW L image depthOf allocOf = true

private theorem checkFragStackCL_single_nonTransfer
    {frame endPc d al d' al' : Nat} {depthOf allocOf : Nat → Nat} :
    ∀ {op : X86_64ScalarSuperoptSem.Inst},
      X86_64ScalarSuperoptSem.transfer op = false →
      clStackStep frame d al op = some (d', al') →
      checkFragStackCL frame depthOf allocOf endPc d al [op] = true →
      d' ≤ frame ∧ d' = depthOf endPc ∧ al' = allocOf endPc
  | .reg (.jmpRel32 _), hnt, _, _ => by cases hnt
  | .reg (.jccRel32 _ _), hnt, _, _ => by cases hnt
  | .reg .ret, hnt, _, _ => by cases hnt
  | .reg (.pushReg _), _, hds, hstk | .reg (.popReg _), _, hds, hstk
  | .reg (.movRR _ _), _, hds, hstk | .reg (.movImm64 _ _), _, hds, hstk
  | .reg (.movImm32Z _ _), _, hds, hstk | .reg (.movImm32S _ _), _, hds, hstk
  | .reg (.xorSelf32 _), _, hds, hstk | .reg (.aluRR _ _ _), _, hds, hstk
  | .reg (.aluRI8 _ _ _), _, hds, hstk | .reg (.aluRI32 _ _ _), _, hds, hstk
  | .reg (.imulRR _ _), _, hds, hstk | .reg (.shiftCl _ _), _, hds, hstk
  | .reg (.shiftImm8 _ _ _), _, hds, hstk | .reg (.cmpRR _ _), _, hds, hstk
  | .reg (.cmpRI8 _ _), _, hds, hstk | .reg (.cmpRI32 _ _), _, hds, hstk
  | .reg (.testSelf _), _, hds, hstk | .reg (.incReg _), _, hds, hstk
  | .reg (.setccAl _), _, hds, hstk | .reg (.movzxAl _), _, hds, hstk
  | .reg (.loadSpill _ _), _, hds, hstk | .reg (.storeSpill _ _), _, hds, hstk
  | .reg (.loadMemIdx _ _ _), _, hds, hstk | .reg (.storeMemIdx _ _ _), _, hds, hstk
  | .lea _ _, _, hds, hstk | .imul _ _ _, _, hds, hstk | .cmpSlot _ _, _, hds, hstk
  | .load _ _ _, _, hds, hstk | .loadZ _ _ _, _, hds, hstk
  | .store _ _ _, _, hds, hstk | .storeN _ _ _, _, hds, hstk
  | .mov32 _ _, _, hds, hstk => by
    simp only [checkFragStackCL, hds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    exact ⟨hstk.1, hstk.2.1, hstk.2.2⟩

private structure MidStateRelCL (L : Layout) (a : Call) (mem0 : Mem)
    (readable writable : List MemRange) (endPc curPc depth alloc : Nat)
    (s : Cpu) (st : StrictCallLinkState) : Prop where
  regsEq   : callLinkRegs st.base = s.r
  srcPc    : s.pc = endPc
  tgtPc    : st.base.pc = curPc
  live     : s.returned = none
  notHalt  : st.base.halted = false
  ok       : s.ok = true
  heapSize : s.heap.size = total a.regions
  flags    : FlagLivenessInvCL s st
  memPerm  : MemPermInv a readable writable
  initRead : InitReadInvCL a s st
  frameLe  : L.frame ≤ a.sp.toNat
  spAlign  : a.sp.toNat % 16 = 8
  spFit    : a.sp.toNat + 8 < 2 ^ 64
  limGe    : L.frame ≤ st.base.stackLimit
  rsp0Eq   : st.base.rsp0 = a.sp
  rdEq     : st.base.readable = readable
  wrEq     : st.base.writable = writable
  disj     : StackMemDisjoint a.sp L.frame readable writable
  maxLe    : st.base.maxStackUsed ≤ L.frame
  depthInv : st.base.stackDepth = st.base.savedRbx.length * 8 + st.base.stackAlloc
  depthEq  : st.base.stackDepth = depth
  allocEq  : st.base.stackAlloc = alloc
  depthLe  : depth ≤ L.frame
  rspEq    : st.base.rsp = a.sp - w depth
  retPcEq  : st.base.retPc = readMem64Le a.stackMem0 a.sp
  frameOut : memFramePreserved mem0 st.base.mem writable

private theorem midSW_step_reg_nonTransfer
    {L : Layout} {a : Call} {image : List UInt8} {mem0 : Mem}
    {readable writable : List MemRange}
    {endPc curPc len depth alloc depth' alloc' : Nat}
    {i : X86Inst} {cli : CallLinkInstr} {s : Cpu} {st : StrictCallLinkState}
    (hmid : MidStateRelCL L a mem0 readable writable endPc curPc depth alloc s st)
    (hnt : X86_64ScalarSuperoptSem.transfer (.reg i) = false)
    (hdec : decodeStoreWorldAt image curPc = some (.base cli, len))
    (hmap : clOfRegOp i = some cli)
    (hlen : swLenMatches (.base cli) len = true)
    (hds : clStackStep L.frame depth alloc (.reg i) = some (depth', alloc'))
    (hd'le : depth' ≤ L.frame)
    (hok' : (NobleNative.step L a s (.reg i)).ok = true) :
    ∃ st',
      StepStoreWorldNonCallStrictFlags image st st' ∧
      MidStateRelCL L a mem0 readable writable endPc (curPc + len) depth' alloc'
        (NobleNative.step L a s (.reg i)) st' := by
  have hdec' : decodeStoreWorldAt image st.base.pc = some (.base cli, len) := by
    rw [hmid.tgtPc]; exact hdec
  have hraxEq : st.base.rax = s.r .rax := congrFun hmid.regsEq .rax
  have hrcxEq : st.base.rcx = s.r .rcx := congrFun hmid.regsEq .rcx
  have hrbxEq : st.base.rbx = s.r .rbx := congrFun hmid.regsEq .rbx
  have hrspEq0 : st.base.rsp = s.r .rsp := congrFun hmid.regsEq .rsp
  cases i with
  | jmpRel32 _ | jccRel32 _ _ | ret => cases hnt
  | pushReg r =>
    simp only [clOfRegOp] at hmap
    cases hr : (r == .rbx) with
    | false => simp [hr] at hmap
    | true =>
      have hrEq : r = .rbx := beq_iff_eq.mp hr
      subst hrEq
      simp only [hr, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      simp only [clStackStep, clStackStepReg, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hds
      split at hds
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hds
        obtain ⟨rfl, rfl⟩ := hds
        have hal0 : st.base.stackAlloc = 0 := hmid.allocEq.trans hc.1
        have hlim : st.base.stackDepth + 8 ≤ st.base.stackLimit := by
          rw [hmid.depthEq]; have := hmid.limGe; omega
        have hstep : StepStoreWorldNonCall image st.base
            { st.base with
              rsp := st.base.rsp - 8#64,
              stackDepth := st.base.stackDepth + 8,
              maxStackUsed := Nat.max st.base.maxStackUsed (st.base.stackDepth + 8),
              savedRbx := st.base.rbx :: st.base.savedRbx,
              pc := st.base.pc + 1 } :=
          .pushRbx hmid.notHalt hdec' hlim
        have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨_, st.flagsOpt⟩ :=
          .step hdec' (fun h => by cases h) hstep rfl
        have hnewRsp : st.base.rsp - 8#64 = a.sp - w (depth + 8) := by
          rw [hmid.rspEq]; exact sub_w_sub_w_m a.sp depth 8
        have hspNat : (s.r .rsp - 8#64).toNat = a.sp.toNat - (depth + 8) := by
          rw [← hrspEq0, hnewRsp, BitVec.toNat_sub, w_toNat (depth + 8) (by have := hmid.frameLe; omega)]
          have := hmid.frameLe; omega
        have hdEq : a.sp.toNat - (s.r .rsp - 8).toNat = depth + 8 := by
          change a.sp.toNat - (s.r .rsp - 8#64).toNat = depth + 8
          rw [hspNat]; have := hmid.frameLe; omega
        have hlenMul : st.base.savedRbx.length * 8 = depth := by
          have := hmid.depthInv; rw [hmid.depthEq, hal0, Nat.add_zero] at this; exact this.symm
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, save, requireB, put]
            exact callLinkRegs_with_rsp st.base s.r _ hmid.regsEq (hrsp := by simp [hrspEq0])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc]
          live := hmid.live, notHalt := hmid.notHalt, ok := hok'
          heapSize := hmid.heapSize, flags := hmid.flags, memPerm := hmid.memPerm
          initRead := ⟨hmid.initRead.1, fun idx hidx => by
            simp only [NobleNative.step, regOp, save, requireB, put, hdEq, List.length_cons] at hidx ⊢
            cases idx with
            | zero =>
              have h8eq : 8 * (st.base.savedRbx.length + 1 - 0) = depth + 8 := by omega
              rw [h8eq]; simp [hrbxEq]
            | succ j =>
              have hj : j < st.base.savedRbx.length := by omega
              have hne : (8 * (st.base.savedRbx.length + 1 - (j + 1)) == depth + 8) = false :=
                beq_false_of_ne (by omega)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
              have hsubEq : st.base.savedRbx.length + 1 - (j + 1) = st.base.savedRbx.length - j := by omega
              rw [hsubEq]
              exact hmid.initRead.2 j hj⟩
          frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
          limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
          disj := hmid.disj
          maxLe := Nat.max_le.mpr ⟨hmid.maxLe, by rw [hmid.depthEq]; exact hd'le⟩
          depthInv := by dsimp only; have := hmid.depthInv; rw [hal0] at this ⊢; rw [List.length_cons]; omega
          depthEq := by dsimp only; rw [hmid.depthEq]
          allocEq := hal0
          depthLe := hd'le
          rspEq := hnewRsp
          retPcEq := hmid.retPcEq
          frameOut := hmid.frameOut
        }⟩
      · cases hds
  | popReg r =>
    simp only [clOfRegOp] at hmap
    cases hr : (r == .rbx) with
    | false => simp [hr] at hmap
    | true =>
      have hrEq : r = .rbx := beq_iff_eq.mp hr
      subst hrEq
      simp only [hr, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      simp only [clStackStep, clStackStepReg, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hds
      split at hds
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hds
        obtain ⟨rfl, rfl⟩ := hds
        have hal0 : st.base.stackAlloc = 0 := hmid.allocEq.trans hc.1
        have hlenPos : 0 < st.base.savedRbx.length := by
          have := hmid.depthInv; rw [hmid.depthEq, hal0, Nat.add_zero] at this; omega
        cases hsb : st.base.savedRbx with
        | nil => rw [hsb] at hlenPos; cases hlenPos
        | cons v rest =>
          have hdepEq : depth = (rest.length + 1) * 8 := by
            have := hmid.depthInv; rw [hmid.depthEq, hal0, hsb, List.length_cons, Nat.add_zero] at this
            exact this
          have hstep : StepStoreWorldNonCall image st.base
              { st.base with
                rbx := v, rsp := st.base.rsp + 8#64,
                stackDepth := st.base.stackDepth - 8,
                savedRbx := rest, pc := st.base.pc + 1 } :=
            .popRbx hmid.notHalt hdec' hsb hal0 (by rw [hmid.depthEq]; exact hc.2)
          have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨_, st.flagsOpt⟩ :=
            .step hdec' (fun h => by cases h) hstep rfl
          have hspNat : (s.r .rsp).toNat = a.sp.toNat - depth := by
            rw [← hrspEq0, hmid.rspEq, BitVec.toNat_sub,
              w_toNat depth (by have := hmid.depthLe; have := hmid.frameLe; have := hmid.spFit; omega)]
            have := hmid.depthLe; have := hmid.frameLe; omega
          have hdEq : a.sp.toNat - (s.r .rsp).toNat = depth := by
            rw [hspNat]; have := hmid.depthLe; have := hmid.frameLe; omega
          have hstkV : s.stack depth = some v := by
            have h0 := hmid.initRead.2 0 (by rw [hsb]; simp)
            simp only [hsb, List.length_cons, Nat.sub_zero, List.getElem_cons_zero] at h0
            rwa [show 8 * (rest.length + 1) = depth by omega] at h0
          have hnewRsp : st.base.rsp + 8#64 = a.sp - w (depth - 8) := by
            rw [hmid.rspEq]; exact sub_w_add_w_cancel_m a.sp depth 8 hc.2
          refine ⟨_, hstrict, {
            regsEq := by
              simp only [NobleNative.step, regOp, requireB, put, hdEq, hstkV, Option.getD_some]
              exact callLinkRegs_with_rbx_rsp st.base s.r v _ hmid.regsEq (hrsp := by simp [hrspEq0])
            srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc]
            live := hmid.live, notHalt := hmid.notHalt, ok := hok'
            heapSize := hmid.heapSize, flags := hmid.flags, memPerm := hmid.memPerm
            initRead := ⟨hmid.initRead.1, fun j hj => by
              have hj' : j < rest.length := hj
              have hprev := hmid.initRead.2 (j + 1) (by rw [hsb, List.length_cons]; omega)
              simp only [hsb, List.length_cons, List.getElem_cons_succ] at hprev
              have hsubEq : rest.length + 1 - (j + 1) = rest.length - j := by omega
              rw [hsubEq] at hprev
              exact hprev⟩
            frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
            limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
            disj := hmid.disj, maxLe := hmid.maxLe
            depthInv := by dsimp only; rw [hmid.depthEq, hal0, hdepEq]; omega
            depthEq := by dsimp only; rw [hmid.depthEq]
            allocEq := hal0
            depthLe := hd'le
            rspEq := hnewRsp
            retPcEq := hmid.retPcEq
            frameOut := hmid.frameOut
          }⟩
      · cases hds
  | aluRI32 op d v =>
    simp only [clOfRegOp] at hmap
    cases hc0 : (d == .rsp && v.toNat < 2 ^ 31) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte] at hmap
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc0
      obtain ⟨rfl, hvlt⟩ := hc0
      cases op with
      | sub =>
        simp only [Option.some.injEq] at hmap; subst hmap
        simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        simp only [clStackStep, clStackStepReg, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hds
        split at hds
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hds
          obtain ⟨rfl, rfl⟩ := hds
          have hse := signExtend32_lt2p31_m v hvlt
          have hlim : st.base.stackDepth + v.toNat ≤ st.base.stackLimit := by
            rw [hmid.depthEq]; have := hmid.limGe; omega
          have hstep : StepStoreWorldNonCall image st.base
              { st.base with
                rsp := st.base.rsp - BitVec.ofNat 64 v.toNat,
                stackDepth := st.base.stackDepth + v.toNat,
                stackAlloc := st.base.stackAlloc + v.toNat,
                maxStackUsed := Nat.max st.base.maxStackUsed (st.base.stackDepth + v.toNat),
                pc := st.base.pc + 7 } :=
            .subRspImm32 hmid.notHalt hdec' hlim
          have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨_, none⟩ :=
            .step hdec' (fun h => by cases h) hstep rfl
          refine ⟨_, hstrict, {
            regsEq := by
              simp only [NobleNative.step, regOp, arith, put, evalAluOp, hse]
              exact callLinkRegs_with_rsp st.base s.r _ hmid.regsEq (hrsp := by simp [hrspEq0])
            srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc]
            live := hmid.live, notHalt := hmid.notHalt, ok := hok'
            heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
            memPerm := hmid.memPerm, initRead := hmid.initRead
            frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
            limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
            disj := hmid.disj
            maxLe := Nat.max_le.mpr ⟨hmid.maxLe, by rw [hmid.depthEq]; exact hd'le⟩
            depthInv := by dsimp only; have := hmid.depthInv; omega
            depthEq := by dsimp only; rw [hmid.depthEq]
            allocEq := by dsimp only; rw [hmid.allocEq]
            depthLe := hd'le
            rspEq := by dsimp only; rw [hmid.rspEq]; exact sub_w_sub_w_m a.sp depth v.toNat
            retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
          }⟩
        · cases hds
      | add =>
        simp only [Option.some.injEq] at hmap; subst hmap
        simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        simp only [clStackStep, clStackStepReg, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hds
        split at hds
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hds
          obtain ⟨rfl, rfl⟩ := hds
          have hse := signExtend32_lt2p31_m v hvlt
          have hstep : StepStoreWorldNonCall image st.base
              { st.base with
                rsp := st.base.rsp + BitVec.ofNat 64 v.toNat,
                stackDepth := st.base.stackDepth - v.toNat,
                stackAlloc := st.base.stackAlloc - v.toNat,
                pc := st.base.pc + 7 } :=
            .addRspImm32 hmid.notHalt hdec' (by rw [hmid.allocEq]; exact hc.1.2) (by rw [hmid.depthEq]; exact hc.2)
          have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨_, none⟩ :=
            .step hdec' (fun h => by cases h) hstep rfl
          refine ⟨_, hstrict, {
            regsEq := by
              simp only [NobleNative.step, regOp, arith, put, evalAluOp, hse]
              exact callLinkRegs_with_rsp st.base s.r _ hmid.regsEq (hrsp := by simp [hrspEq0])
            srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc]
            live := hmid.live, notHalt := hmid.notHalt, ok := hok'
            heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
            memPerm := hmid.memPerm, initRead := hmid.initRead
            frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
            limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
            disj := hmid.disj, maxLe := hmid.maxLe
            depthInv := by dsimp only; have := hmid.depthInv; rw [hmid.allocEq] at this ⊢; omega
            depthEq := by dsimp only; rw [hmid.depthEq]
            allocEq := by dsimp only; rw [hmid.allocEq]
            depthLe := hd'le
            rspEq := by dsimp only; rw [hmid.rspEq]; exact sub_w_add_w_cancel_m a.sp depth v.toNat hc.2
            retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
          }⟩
        · cases hds
      | _ => cases hmap
  | movImm64 d imm =>
    simp only [clOfRegOp] at hmap
    cases hd : (d == .rax) with
    | false => simp [hd] at hmap
    | true =>
      have hdEq : d = .rax := beq_iff_eq.mp hd
      subst hdEq
      simp only [hd, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨{ st.base with rax := imm, pc := st.base.pc + 10 }, st.flagsOpt⟩ :=
        .step hdec' (fun h => by cases h) (.movabsRax hmid.notHalt hdec') rfl
      refine ⟨_, hstrict, {
        regsEq := by simp only [NobleNative.step, regOp, put]; exact callLinkRegs_with_rax st.base s.r imm hmid.regsEq
        srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := hmid.flags, memPerm := hmid.memPerm
        initRead := hmid.initRead, frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
        limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
        disj := hmid.disj, maxLe := hmid.maxLe, depthInv := hmid.depthInv
        depthEq := hmid.depthEq, allocEq := hmid.allocEq, depthLe := hd'le, rspEq := hmid.rspEq
        retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
      }⟩
  | aluRR op d src =>
    simp only [clOfRegOp] at hmap
    cases hc0 : (d == .rax && src == .rcx) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte] at hmap
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      obtain ⟨rfl, rfl⟩ := hc0
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      cases op with
      | add =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.addRaxRcx hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalAluOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | sub =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.subRaxRcx hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalAluOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | band =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.andRaxRcx hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalAluOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | bor =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.orRaxRcx hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalAluOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | bxor =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.xorRaxRcx hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalAluOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
  | imulRR d src =>
    simp only [clOfRegOp] at hmap
    cases hc0 : (d == .rax && src == .rcx) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      obtain ⟨rfl, rfl⟩ := hc0
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨_, .step hdec' (fun h => by cases h) (.imulRaxRcx hmid.notHalt hdec') rfl, {
        regsEq := by
          simp only [NobleNative.step, regOp, arith, put]
          exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
        srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
        memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
        spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
        rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
        depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
        depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
      }⟩
  | shiftCl op d =>
    simp only [clOfRegOp] at hmap
    cases hd : (d == .rax) with
    | false => simp [hd] at hmap
    | true =>
      have hdEq : d = .rax := beq_iff_eq.mp hd
      subst hdEq
      simp only [hd, ↓reduceIte] at hmap
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      cases op with
      | shl =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.shlRaxCl hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalShiftOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | shr =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        refine ⟨_, .step hdec' (fun h => by cases h) (.shrRaxCl hmid.notHalt hdec') rfl, {
          regsEq := by
            simp only [NobleNative.step, regOp, arith, put, evalShiftOp]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq, hrcxEq])
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
  | xorSelf32 d =>
    simp only [clOfRegOp] at hmap
    cases hd : (d == .rax) with
    | false => simp [hd] at hmap
    | true =>
      have hdEq : d = .rax := beq_iff_eq.mp hd
      subst hdEq
      simp only [hd, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨_, .step hdec' (fun h => by cases h) (.xorEaxEax hmid.notHalt hdec') rfl, {
        regsEq := by
          simp only [NobleNative.step, regOp, arith, put]
          exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := rfl)
        srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
        memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
        spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
        rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
        depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
        depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
      }⟩
  | incReg d =>
    simp only [clOfRegOp] at hmap
    cases hd : (d == .rax) with
    | false => simp [hd] at hmap
    | true =>
      have hdEq : d = .rax := beq_iff_eq.mp hd
      subst hdEq
      simp only [hd, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨_, .step hdec' (fun h => by cases h) (.incRax hmid.notHalt hdec') rfl, {
        regsEq := by
          simp only [NobleNative.step, regOp, arith, put]
          exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by simp [hraxEq])
        srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
        ok := hok', heapSize := hmid.heapSize, flags := ⟨rfl, fun _ h => by cases h⟩
        memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
        spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
        rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
        depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
        depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
      }⟩
  | cmpRR l r =>
    simp only [clOfRegOp] at hmap
    cases hc0 : (l == .rax && r == .rcx) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      obtain ⟨rfl, rfl⟩ := hc0
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨_, .step hdec' (fun h => by cases h) (.cmpRaxRcx hmid.notHalt hdec') rfl, {
        regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc]
        live := hmid.live, notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize
        flags := ⟨by simp [NobleNative.step, regOp, hraxEq, hrcxEq, x86FlagsToCallFlags_sub],
          fun fl hf => (Option.some.inj hf).symm⟩
        memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
        spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
        rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
        depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
        depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
      }⟩
  | testSelf r =>
    simp only [clOfRegOp] at hmap
    cases hr : (r == .rax) with
    | false => simp [hr] at hmap
    | true =>
      have hrEq : r = .rax := beq_iff_eq.mp hr
      subst hrEq
      simp only [hr, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨_, .step hdec' (fun h => by cases h) (.testRaxRax hmid.notHalt hdec') rfl, {
        regsEq := hmid.regsEq, srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc]
        live := hmid.live, notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize
        flags := ⟨by simp [NobleNative.step, regOp, hraxEq, x86FlagsToCallFlags_test],
          fun fl hf => (Option.some.inj hf).symm⟩
        memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
        spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
        rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
        depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
        depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
      }⟩
  | setccAl cc =>
    simp only [clOfRegOp] at hmap
    simp only [clStackStep, clStackStepReg, Option.some.injEq, Prod.mk.injEq] at hds; obtain ⟨rfl, rfl⟩ := hds
    cases hfl : s.flags with
    | none => simp [NobleNative.step, regOp, requireB, hfl] at hok'
    | some fl =>
      have hflOpt : st.flagsOpt = some (x86FlagsToCallFlags fl) := by
        rw [hmid.flags.1, hfl]; rfl
      have hflEq : st.base.flags = x86FlagsToCallFlags fl := (hmid.flags.2 _ hflOpt).symm
      cases cc with
      | eq =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with
                rax := (st.base.rax &&& 0xffffffffffffff00#64) ||| (if st.base.flags.zf then 1#64 else 0#64),
                pc := st.base.pc + 3 }, some (x86FlagsToCallFlags fl)⟩ :=
          .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.seteAl hmid.notHalt hdec') (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some, evalCond]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by rw [hflEq, hraxEq, ← setcc_val_eq_m]; rfl)
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize
          flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | ne =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with
                rax := (st.base.rax &&& 0xffffffffffffff00#64) ||| (if !st.base.flags.zf then 1#64 else 0#64),
                pc := st.base.pc + 3 }, some (x86FlagsToCallFlags fl)⟩ :=
          .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.setneAl hmid.notHalt hdec') (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some, evalCond]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by rw [hflEq, hraxEq, ← setcc_val_eq_m]; rfl)
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize
          flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | ult =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with
                rax := (st.base.rax &&& 0xffffffffffffff00#64) ||| (if st.base.flags.cf then 1#64 else 0#64),
                pc := st.base.pc + 3 }, some (x86FlagsToCallFlags fl)⟩ :=
          .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.setbAl hmid.notHalt hdec') (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some, evalCond]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by rw [hflEq, hraxEq, ← setcc_val_eq_m]; rfl)
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize
          flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | ule =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with
                rax := (st.base.rax &&& 0xffffffffffffff00#64) ||| (if st.base.flags.cf || st.base.flags.zf then 1#64 else 0#64),
                pc := st.base.pc + 3 }, some (x86FlagsToCallFlags fl)⟩ :=
          .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.setbeAl hmid.notHalt hdec') (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some, evalCond]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by rw [hflEq, hraxEq, ← setcc_val_eq_m]; rfl)
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize
          flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | slt =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with
                rax := (st.base.rax &&& 0xffffffffffffff00#64) ||| (if st.base.flags.sf != st.base.flags.of then 1#64 else 0#64),
                pc := st.base.pc + 3 }, some (x86FlagsToCallFlags fl)⟩ :=
          .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.setlAl hmid.notHalt hdec') (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some, evalCond]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by rw [hflEq, hraxEq, ← setcc_val_eq_m]; rfl)
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize
          flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | sle =>
        simp only [Option.some.injEq] at hmap; subst hmap; simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with
                rax := (st.base.rax &&& 0xffffffffffffff00#64) ||| (if st.base.flags.zf || (st.base.flags.sf != st.base.flags.of) then 1#64 else 0#64),
                pc := st.base.pc + 3 }, some (x86FlagsToCallFlags fl)⟩ :=
          .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.setleAl hmid.notHalt hdec') (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some, evalCond]
            exact callLinkRegs_with_rax st.base s.r _ hmid.regsEq (hrax := by rw [hflEq, hraxEq, ← setcc_val_eq_m]; rfl)
          srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live, notHalt := hmid.notHalt
          ok := hok', heapSize := hmid.heapSize
          flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
          memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
          spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
          rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
          depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
          depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
        }⟩
      | _ => cases hmap
  | _ => cases hmap

private theorem midSW_step_nonTransfer
    {L : Layout} {a : Call} {image : List UInt8} {mem0 : Mem}
    {readable writable : List MemRange}
    {endPc curPc len depth alloc depth' alloc' : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {swi : StoreWorldInstr}
    {s : Cpu} {st : StrictCallLinkState}
    (hmid : MidStateRelCL L a mem0 readable writable endPc curPc depth alloc s st)
    (hnt : X86_64ScalarSuperoptSem.transfer op = false)
    (hdec : decodeStoreWorldAt image curPc = some (swi, len))
    (hmap : swOfBridgeOp op = some swi)
    (hlen : swLenMatches swi len = true)
    (hds : clStackStep L.frame depth alloc op = some (depth', alloc'))
    (hd'le : depth' ≤ L.frame)
    (hok' : (NobleNative.step L a s op).ok = true) :
    ∃ st',
      StepStoreWorldNonCallStrictFlags image st st' ∧
      MidStateRelCL L a mem0 readable writable endPc (curPc + len) depth' alloc'
        (NobleNative.step L a s op) st' := by
  have hdec' : decodeStoreWorldAt image st.base.pc = some (swi, len) := by
    rw [hmid.tgtPc]; exact hdec
  have hrdiEq : st.base.rdi = s.r .rdi := congrFun hmid.regsEq .rdi
  have hrcxEq : st.base.rcx = s.r .rcx := congrFun hmid.regsEq .rcx
  have hraxEq : st.base.rax = s.r .rax := congrFun hmid.regsEq .rax
  cases op with
  | reg i =>
    simp only [swOfBridgeOp, Option.map_eq_some_iff] at hmap
    obtain ⟨cli, hcli, rfl⟩ := hmap
    exact midSW_step_reg_nonTransfer hmid hnt hdec hcli hlen hds hd'le hok'
  | load byteOp dst p =>
    simp only [swOfBridgeOp, clOfBridgeOp] at hmap
    cases hc0 : (!byteOp && dst == .rax && p == ⟨.rdi, some .rcx, 0#64⟩) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte, Option.map_some, Option.some.injEq] at hmap; subst hmap
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc0
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc0
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hstepEq : NobleNative.step L a s (.load false .rax ⟨.rdi, some .rcx, 0#64⟩) =
          let v := loadAt a s (s.r .rdi + s.r .rcx) 8
          put (requireB s v.isSome) .rax (v.getD 0) := by
        simp [NobleNative.step, effective]
      rw [hstepEq] at hok' ⊢; dsimp only at hok' ⊢
      cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 8 with
      | none => simp only [loadAt, hloc, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
      | some ow =>
        rcases ow with ⟨o, wr⟩
        cases hld : loadBytes s.heap o 8 with
        | none => simp only [loadAt, hloc, hld, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
        | some v =>
          have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (LoadWidth.u64).byteWidth st.base.readable = true := by
            rw [hmid.rdEq, hmid.memPerm.1, hrdiEq, hrcxEq]
            exact locate_to_inAnyRangeSpanB_readable a.regions 0 (s.r .rdi + s.r .rcx) 8 o wr
              hmid.memPerm.2.2.1 (by decide) hloc
          have hread : readLoadWidth st.base.mem (st.base.rdi + st.base.rcx) .u64 = v := by
            rw [hrdiEq, hrcxEq]
            exact loadBytes_eq_readLoadWidth_m (lw := .u64) hmid.memPerm.2.2.2 hmid.memPerm.2.2.1
              hmid.initRead.1 hloc hld
          refine ⟨_, .step hdec' (fun h => by cases h) (.loadMem hmid.notHalt hdec' hauth) rfl, {
            regsEq := by
              simp only [loadAt, hloc, hld, put, requireB, Option.getD_some]
              rw [hread]
              exact callLinkRegs_with_rax st.base s.r v hmid.regsEq
            srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live
            notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
            memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
            spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
            rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
            depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
            depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
          }⟩
  | loadZ wd dst p =>
    simp only [swOfBridgeOp, clOfBridgeOp] at hmap
    cases hc0 : (dst == .rax && p == ⟨.rdi, some .rcx, 0#64⟩) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte] at hmap
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      obtain ⟨rfl, rfl⟩ := hc0
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      cases wd with
      | w16 =>
        simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
        have hstepEq : NobleNative.step L a s (.loadZ .w16 .rax ⟨.rdi, some .rcx, 0#64⟩) =
            let v := loadAt a s (s.r .rdi + s.r .rcx) 2
            put (requireB s v.isSome) .rax (v.getD 0) := by
          simp [NobleNative.step, effective, Width.bytes]
        rw [hstepEq] at hok' ⊢; dsimp only at hok' ⊢
        cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 2 with
        | none => simp only [loadAt, hloc, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
        | some ow =>
          rcases ow with ⟨o, wr⟩
          cases hld : loadBytes s.heap o 2 with
          | none => simp only [loadAt, hloc, hld, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
          | some v =>
            have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (LoadWidth.u16).byteWidth st.base.readable = true := by
              rw [hmid.rdEq, hmid.memPerm.1, hrdiEq, hrcxEq]
              exact locate_to_inAnyRangeSpanB_readable a.regions 0 (s.r .rdi + s.r .rcx) 2 o wr
                hmid.memPerm.2.2.1 (by decide) hloc
            have hread : readLoadWidth st.base.mem (st.base.rdi + st.base.rcx) .u16 = v := by
              rw [hrdiEq, hrcxEq]
              exact loadBytes_eq_readLoadWidth_m (lw := .u16) hmid.memPerm.2.2.2 hmid.memPerm.2.2.1
                hmid.initRead.1 hloc hld
            refine ⟨_, .step hdec' (fun h => by cases h) (.loadMem hmid.notHalt hdec' hauth) rfl, {
              regsEq := by
                simp only [loadAt, hloc, hld, put, requireB, Option.getD_some]
                rw [hread]
                exact callLinkRegs_with_rax st.base s.r v hmid.regsEq
              srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live
              notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
              memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
              spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
              rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
              depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
              depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
            }⟩
      | w32 =>
        simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
        have hstepEq : NobleNative.step L a s (.loadZ .w32 .rax ⟨.rdi, some .rcx, 0#64⟩) =
            let v := loadAt a s (s.r .rdi + s.r .rcx) 4
            put (requireB s v.isSome) .rax (v.getD 0) := by
          simp [NobleNative.step, effective, Width.bytes]
        rw [hstepEq] at hok' ⊢; dsimp only at hok' ⊢
        cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 4 with
        | none => simp only [loadAt, hloc, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
        | some ow =>
          rcases ow with ⟨o, wr⟩
          cases hld : loadBytes s.heap o 4 with
          | none => simp only [loadAt, hloc, hld, put, requireB, Option.isSome_none, Bool.and_false] at hok'; cases hok'
          | some v =>
            have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (LoadWidth.u32).byteWidth st.base.readable = true := by
              rw [hmid.rdEq, hmid.memPerm.1, hrdiEq, hrcxEq]
              exact locate_to_inAnyRangeSpanB_readable a.regions 0 (s.r .rdi + s.r .rcx) 4 o wr
                hmid.memPerm.2.2.1 (by decide) hloc
            have hread : readLoadWidth st.base.mem (st.base.rdi + st.base.rcx) .u32 = v := by
              rw [hrdiEq, hrcxEq]
              exact loadBytes_eq_readLoadWidth_m (lw := .u32) hmid.memPerm.2.2.2 hmid.memPerm.2.2.1
                hmid.initRead.1 hloc hld
            refine ⟨_, .step hdec' (fun h => by cases h) (.loadMem hmid.notHalt hdec' hauth) rfl, {
              regsEq := by
                simp only [loadAt, hloc, hld, put, requireB, Option.getD_some]
                rw [hread]
                exact callLinkRegs_with_rax st.base s.r v hmid.regsEq
              srcPc := hmid.srcPc, tgtPc := by simp [hmid.tgtPc], live := hmid.live
              notHalt := hmid.notHalt, ok := hok', heapSize := hmid.heapSize, flags := hmid.flags
              memPerm := hmid.memPerm, initRead := hmid.initRead, frameLe := hmid.frameLe
              spAlign := hmid.spAlign, spFit := hmid.spFit, limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq
              rdEq := hmid.rdEq, wrEq := hmid.wrEq, disj := hmid.disj, maxLe := hmid.maxLe
              depthInv := hmid.depthInv, depthEq := hmid.depthEq, allocEq := hmid.allocEq
              depthLe := hd'le, rspEq := hmid.rspEq, retPcEq := hmid.retPcEq, frameOut := hmid.frameOut
            }⟩
  | store byteOp p src =>
    simp only [swOfBridgeOp] at hmap
    cases hc0 : (src == .rax && p == ⟨.rdi, some .rcx, 0#64⟩) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte, Option.some.injEq] at hmap; subst hmap
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      obtain ⟨rfl, rfl⟩ := hc0
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      cases byteOp with
      | true =>
        have hstepEq : NobleNative.step L a s (.store true ⟨.rdi, some .rcx, 0#64⟩ .rax) =
            storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 1 := by
          simp [NobleNative.step, effective]
        rw [hstepEq] at hok' ⊢
        cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 1 with
        | none => simp only [storeAt, hloc] at hok'; cases hok'
        | some ow =>
          rcases ow with ⟨o, wr⟩
          cases wr with
          | false => simp only [storeAt, hloc] at hok'; cases hok'
          | true =>
            have hstEq : storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 1 =
                { s with heap := writeBytes o (s.r .rax) 1 s.heap } := by
              simp only [storeAt, hloc]
            rw [hstEq] at hok' ⊢
            have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (StoreWidth.u8).byteWidth st.base.writable = true := by
              rw [hmid.wrEq, hmid.memPerm.2.1, hrdiEq, hrcxEq]
              exact locate_to_inAnyRangeSpanB_writable a.regions 0 (s.r .rdi + s.r .rcx) 1 o
                hmid.memPerm.2.2.1 (by decide) hloc
            have hhs := heapStore_preserves_split (a := a) (mem0 := mem0) (m := st.base.mem)
              (heap := s.heap) (addr := s.r .rdi + s.r .rcx) (val := s.r .rax) (sw := .u8) (o := o)
              hmid.memPerm.2.2.2 hmid.memPerm.2.2.1 hmid.heapSize hmid.initRead.1
              (by rw [← hmid.memPerm.2.1]; exact hmid.frameOut) hloc
            refine ⟨_, .step hdec' (fun h => by cases h) (.storeMem hmid.notHalt hdec' hauth) rfl, {
              regsEq := hmid.regsEq
              srcPc := hmid.srcPc
              tgtPc := by simp [hmid.tgtPc]
              live := hmid.live
              notHalt := hmid.notHalt, ok := hok'
              heapSize := by simp only [writeBytes_size, hmid.heapSize]
              flags := by dsimp [FlagLivenessInvCL]; exact hmid.flags
              memPerm := hmid.memPerm
              initRead := ⟨by dsimp only; rw [hrdiEq, hrcxEq, hraxEq]; exact hhs.1,
                by dsimp only; exact hmid.initRead.2⟩
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
              disj := hmid.disj, maxLe := hmid.maxLe, depthInv := hmid.depthInv
              depthEq := hmid.depthEq, allocEq := hmid.allocEq, depthLe := hd'le, rspEq := hmid.rspEq
              retPcEq := hmid.retPcEq
              frameOut := by dsimp only; rw [hrdiEq, hrcxEq, hraxEq, hmid.memPerm.2.1]; exact hhs.2
            }⟩
      | false =>
        have hstepEq : NobleNative.step L a s (.store false ⟨.rdi, some .rcx, 0#64⟩ .rax) =
            storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 8 := by
          simp [NobleNative.step, effective]
        rw [hstepEq] at hok' ⊢
        cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 8 with
        | none => simp only [storeAt, hloc] at hok'; cases hok'
        | some ow =>
          rcases ow with ⟨o, wr⟩
          cases wr with
          | false => simp only [storeAt, hloc] at hok'; cases hok'
          | true =>
            have hstEq : storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 8 =
                { s with heap := writeBytes o (s.r .rax) 8 s.heap } := by
              simp only [storeAt, hloc]
            rw [hstEq] at hok' ⊢
            have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (StoreWidth.u64).byteWidth st.base.writable = true := by
              rw [hmid.wrEq, hmid.memPerm.2.1, hrdiEq, hrcxEq]
              exact locate_to_inAnyRangeSpanB_writable a.regions 0 (s.r .rdi + s.r .rcx) 8 o
                hmid.memPerm.2.2.1 (by decide) hloc
            have hhs := heapStore_preserves_split (a := a) (mem0 := mem0) (m := st.base.mem)
              (heap := s.heap) (addr := s.r .rdi + s.r .rcx) (val := s.r .rax) (sw := .u64) (o := o)
              hmid.memPerm.2.2.2 hmid.memPerm.2.2.1 hmid.heapSize hmid.initRead.1
              (by rw [← hmid.memPerm.2.1]; exact hmid.frameOut) hloc
            refine ⟨_, .step hdec' (fun h => by cases h) (.storeMem hmid.notHalt hdec' hauth) rfl, {
              regsEq := hmid.regsEq
              srcPc := hmid.srcPc
              tgtPc := by simp [hmid.tgtPc]
              live := hmid.live
              notHalt := hmid.notHalt, ok := hok'
              heapSize := by simp only [writeBytes_size, hmid.heapSize]
              flags := by dsimp [FlagLivenessInvCL]; exact hmid.flags
              memPerm := hmid.memPerm
              initRead := ⟨by dsimp only; rw [hrdiEq, hrcxEq, hraxEq]; exact hhs.1,
                by dsimp only; exact hmid.initRead.2⟩
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
              disj := hmid.disj, maxLe := hmid.maxLe, depthInv := hmid.depthInv
              depthEq := hmid.depthEq, allocEq := hmid.allocEq, depthLe := hd'le, rspEq := hmid.rspEq
              retPcEq := hmid.retPcEq
              frameOut := by dsimp only; rw [hrdiEq, hrcxEq, hraxEq, hmid.memPerm.2.1]; exact hhs.2
            }⟩
  | storeN wd p src =>
    simp only [swOfBridgeOp] at hmap
    cases hc0 : (src == .rax && p == ⟨.rdi, some .rcx, 0#64⟩) with
    | false => simp [hc0] at hmap
    | true =>
      simp only [hc0, ↓reduceIte] at hmap
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      obtain ⟨rfl, rfl⟩ := hc0
      injection hds with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      cases wd with
      | w16 =>
        simp only [Option.some.injEq] at hmap; subst hmap
        have hstepEq : NobleNative.step L a s (.storeN .w16 ⟨.rdi, some .rcx, 0#64⟩ .rax) =
            storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 2 := by
          simp [NobleNative.step, effective, Width.bytes]
        rw [hstepEq] at hok' ⊢
        cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 2 with
        | none => simp only [storeAt, hloc] at hok'; cases hok'
        | some ow =>
          rcases ow with ⟨o, wr⟩
          cases wr with
          | false => simp only [storeAt, hloc] at hok'; cases hok'
          | true =>
            have hstEq : storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 2 =
                { s with heap := writeBytes o (s.r .rax) 2 s.heap } := by
              simp only [storeAt, hloc]
            rw [hstEq] at hok' ⊢
            have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (StoreWidth.u16).byteWidth st.base.writable = true := by
              rw [hmid.wrEq, hmid.memPerm.2.1, hrdiEq, hrcxEq]
              exact locate_to_inAnyRangeSpanB_writable a.regions 0 (s.r .rdi + s.r .rcx) 2 o
                hmid.memPerm.2.2.1 (by decide) hloc
            have hhs := heapStore_preserves_split (a := a) (mem0 := mem0) (m := st.base.mem)
              (heap := s.heap) (addr := s.r .rdi + s.r .rcx) (val := s.r .rax) (sw := .u16) (o := o)
              hmid.memPerm.2.2.2 hmid.memPerm.2.2.1 hmid.heapSize hmid.initRead.1
              (by rw [← hmid.memPerm.2.1]; exact hmid.frameOut) hloc
            refine ⟨_, .step hdec' (fun h => by cases h) (.storeMem hmid.notHalt hdec' hauth) rfl, {
              regsEq := hmid.regsEq
              srcPc := hmid.srcPc
              tgtPc := by simp [hmid.tgtPc]
              live := hmid.live
              notHalt := hmid.notHalt, ok := hok'
              heapSize := by simp only [writeBytes_size, hmid.heapSize]
              flags := by dsimp [FlagLivenessInvCL]; exact hmid.flags
              memPerm := hmid.memPerm
              initRead := ⟨by dsimp only; rw [hrdiEq, hrcxEq, hraxEq]; exact hhs.1,
                by dsimp only; exact hmid.initRead.2⟩
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
              disj := hmid.disj, maxLe := hmid.maxLe, depthInv := hmid.depthInv
              depthEq := hmid.depthEq, allocEq := hmid.allocEq, depthLe := hd'le, rspEq := hmid.rspEq
              retPcEq := hmid.retPcEq
              frameOut := by dsimp only; rw [hrdiEq, hrcxEq, hraxEq, hmid.memPerm.2.1]; exact hhs.2
            }⟩
      | w32 =>
        simp only [Option.some.injEq] at hmap; subst hmap
        have hstepEq : NobleNative.step L a s (.storeN .w32 ⟨.rdi, some .rcx, 0#64⟩ .rax) =
            storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 4 := by
          simp [NobleNative.step, effective, Width.bytes]
        rw [hstepEq] at hok' ⊢
        cases hloc : locate a.regions 0 (s.r .rdi + s.r .rcx).toNat 4 with
        | none => simp only [storeAt, hloc] at hok'; cases hok'
        | some ow =>
          rcases ow with ⟨o, wr⟩
          cases wr with
          | false => simp only [storeAt, hloc] at hok'; cases hok'
          | true =>
            have hstEq : storeAt a s (s.r .rdi + s.r .rcx) (s.r .rax) 4 =
                { s with heap := writeBytes o (s.r .rax) 4 s.heap } := by
              simp only [storeAt, hloc]
            rw [hstEq] at hok' ⊢
            have hauth : inAnyRangeSpanB (st.base.rdi + st.base.rcx) (StoreWidth.u32).byteWidth st.base.writable = true := by
              rw [hmid.wrEq, hmid.memPerm.2.1, hrdiEq, hrcxEq]
              exact locate_to_inAnyRangeSpanB_writable a.regions 0 (s.r .rdi + s.r .rcx) 4 o
                hmid.memPerm.2.2.1 (by decide) hloc
            have hhs := heapStore_preserves_split (a := a) (mem0 := mem0) (m := st.base.mem)
              (heap := s.heap) (addr := s.r .rdi + s.r .rcx) (val := s.r .rax) (sw := .u32) (o := o)
              hmid.memPerm.2.2.2 hmid.memPerm.2.2.1 hmid.heapSize hmid.initRead.1
              (by rw [← hmid.memPerm.2.1]; exact hmid.frameOut) hloc
            refine ⟨_, .step hdec' (fun h => by cases h) (.storeMem hmid.notHalt hdec' hauth) rfl, {
              regsEq := hmid.regsEq
              srcPc := hmid.srcPc
              tgtPc := by simp [hmid.tgtPc]
              live := hmid.live
              notHalt := hmid.notHalt, ok := hok'
              heapSize := by simp only [writeBytes_size, hmid.heapSize]
              flags := by dsimp [FlagLivenessInvCL]; exact hmid.flags
              memPerm := hmid.memPerm
              initRead := ⟨by dsimp only; rw [hrdiEq, hrcxEq, hraxEq]; exact hhs.1,
                by dsimp only; exact hmid.initRead.2⟩
              frameLe := hmid.frameLe, spAlign := hmid.spAlign, spFit := hmid.spFit
              limGe := hmid.limGe, rsp0Eq := hmid.rsp0Eq, rdEq := hmid.rdEq, wrEq := hmid.wrEq
              disj := hmid.disj, maxLe := hmid.maxLe, depthInv := hmid.depthInv
              depthEq := hmid.depthEq, allocEq := hmid.allocEq, depthLe := hd'le, rspEq := hmid.rspEq
              retPcEq := hmid.retPcEq
              frameOut := by dsimp only; rw [hrdiEq, hrcxEq, hraxEq, hmid.memPerm.2.1]; exact hhs.2
            }⟩
  | _ => cases hmap

private theorem midSW_step_last
    {L : Layout} {a : Call} {image : List UInt8}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {endPc curPc len depth alloc : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {swi : StoreWorldInstr}
    {s : Cpu} {st : StrictCallLinkState}
    (hmid : MidStateRelCL L a mem0 readable writable endPc curPc depth alloc s st)
    (hdec : decodeStoreWorldAt image curPc = some (swi, len))
    (hend : curPc + len = endPc)
    (hmatch : instBridgeMatchSW op swi len = true)
    (hstk : checkFragStackCL L.frame depthOf allocOf endPc depth alloc [op] = true)
    (hok' : (NobleNative.step L a s op).ok = true) :
    ∃ st',
      StepStoreWorldNonCallStrictFlags image st st' ∧
      BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable (NobleNative.step L a s op) st' := by
  have hdec' : decodeStoreWorldAt image st.base.pc = some (swi, len) := by
    rw [hmid.tgtPc]; exact hdec
  simp only [instBridgeMatchSW, Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨hmap, hlen⟩ := hmatch
  have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
    rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
  have hrdS : st.base.readable = regionsReadable a.regions := hmid.rdEq.trans hmid.memPerm.1
  have hwrS : st.base.writable = regionsWritable a.regions := hmid.wrEq.trans hmid.memPerm.2.1
  cases htr : X86_64ScalarSuperoptSem.transfer op with
  | false =>
    cases hds : clStackStep L.frame depth alloc op with
    | none => simp [checkFragStackCL, hds] at hstk
    | some da =>
      rcases da with ⟨depth', alloc'⟩
      obtain ⟨hd'le, hdeq, haleq⟩ := checkFragStackCL_single_nonTransfer htr hds hstk
      obtain ⟨st', hst, hmid'⟩ := midSW_step_nonTransfer hmid htr hdec hmap hlen hds hd'le hok'
      have hdisjS' : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
        rw [← hmid'.memPerm.1, ← hmid'.memPerm.2.1]; exact hmid'.disj
      refine ⟨st', hst, {
        regsEq := hmid'.regsEq
        pcEq := fun _ => by rw [hmid'.tgtPc, hmid'.srcPc, hend]
        heapSize := hmid'.heapSize
        frameOut := hmid'.frameOut
        invs := {
          flagLiveness := hmid'.flags, memPerm := hmid'.memPerm, initRead := hmid'.initRead
          stackRep := ⟨hmid'.frameLe, hmid'.spAlign, hmid'.spFit, hmid'.limGe, hmid'.rsp0Eq,
            hmid'.rdEq.trans hmid'.memPerm.1, hmid'.wrEq.trans hmid'.memPerm.2.1,
            hdisjS', hmid'.maxLe, hmid'.depthInv,
            fun _ => ⟨by rw [hmid'.srcPc, ← hdeq]; exact hmid'.depthEq,
              by rw [hmid'.srcPc, ← haleq]; exact hmid'.allocEq,
              by rw [hmid'.depthEq]; exact hd'le, by rw [hmid'.depthEq]; exact hmid'.rspEq⟩⟩
          retCont := ⟨by rw [hmid'.live, hmid'.notHalt]; rfl, hmid'.retPcEq,
            fun _ h => by rw [hmid'.live] at h; cases h⟩
          fault := hmid'.ok
        }
      }⟩
  | true =>
    rcases transfer_eq_true_cases_m htr with ⟨d, rfl⟩ | ⟨cc, d, rfl⟩ | rfl
    · simp only [swOfBridgeOp, clOfRegOp, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      simp only [checkFragStackCL, clStackStep, clStackStepReg, Bool.and_eq_true, decide_eq_true_eq] at hstk
      cases happ : applyRel32 endPc d with
      | none => rw [happ] at hstk; simp at hstk
      | some tgt =>
        rw [happ] at hstk
        simp only [Bool.and_eq_true, beq_iff_eq] at hstk
        obtain ⟨_, hdeq, haleq⟩ := hstk
        have htgtInt : (st.base.pc + 5 : Int) + d.toInt = (tgt : Int) := by
          have hcast : (curPc : Int) + 5 = (endPc : Int) := by omega
          rw [hmid.tgtPc, hcast]; exact applyRel32_eq_some_int happ
        have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨{ st.base with pc := tgt }, st.flagsOpt⟩ :=
          .step hdec' (fun h => by cases h) (.jmpRel32 hmid.notHalt hdec' htgtInt) rfl
        have hsrc : NobleNative.step L a s (.reg (.jmpRel32 d)) = { s with pc := tgt } := by
          simp [NobleNative.step, regOp, branch, hmid.srcPc, happ]
        refine ⟨_, hstrict, ?_⟩
        rw [hsrc]
        exact {
          regsEq := hmid.regsEq, pcEq := fun _ => rfl, heapSize := hmid.heapSize
          frameOut := hmid.frameOut
          invs := {
            flagLiveness := hmid.flags, memPerm := hmid.memPerm, initRead := hmid.initRead
            stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
              hrdS, hwrS, hdisjS, hmid.maxLe, hmid.depthInv,
              fun _ => ⟨by rw [← hdeq]; exact hmid.depthEq, by rw [← haleq]; exact hmid.allocEq,
                by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
            retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
              fun _ h => by rw [hmid.live] at h; cases h⟩
            fault := hmid.ok
          }
        }
    · simp only [checkFragStackCL, clStackStep, clStackStepReg, Bool.and_eq_true, decide_eq_true_eq] at hstk
      cases happ : applyRel32 endPc d with
      | none => rw [happ] at hstk; simp at hstk
      | some tgt =>
        rw [happ] at hstk
        simp only [Bool.and_eq_true, beq_iff_eq] at hstk
        obtain ⟨_, ⟨⟨⟨hdeqEnd, haleqEnd⟩, hdeqTgt⟩, haleqTgt⟩⟩ := hstk
        cases hfl : s.flags with
        | none =>
          simp only [NobleNative.step, regOp, requireB, hfl, Option.isSome_none, Bool.and_false] at hok'
          split at hok'
          · simp [branch] at hok'; split at hok' <;> cases hok'
          · cases hok'
        | some fl =>
          have hflOpt : st.flagsOpt = some (x86FlagsToCallFlags fl) := by
            rw [hmid.flags.1, hfl]; rfl
          have hflEq : st.base.flags = x86FlagsToCallFlags fl := (hmid.flags.2 _ hflOpt).symm
          cases cc with
          | eq =>
            simp only [swOfBridgeOp, clOfRegOp, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
            cases hzf : fl.zf with
            | true =>
              have htgtInt : (if st.base.flags.zf then (st.base.pc + 6 : Int) + d.toInt else (st.base.pc + 6 : Int)) = (tgt : Int) := by
                rw [hflEq, x86FlagsToCallFlags, hzf]; dsimp only
                have hcast : (curPc : Int) + 6 = (endPc : Int) := by omega
                rw [hmid.tgtPc, hcast]; exact applyRel32_eq_some_int happ
              have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨{ st.base with pc := tgt }, some (x86FlagsToCallFlags fl)⟩ :=
                .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.jeRel32 hmid.notHalt hdec' htgtInt)
                  (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
              have hsrc : NobleNative.step L a s (.reg (.jccRel32 .eq d)) = { s with pc := tgt, ok := s.ok && true } := by
                simp [NobleNative.step, regOp, requireB, branch, hfl, evalCond, hzf, hmid.srcPc, happ]
              refine ⟨_, hstrict, ?_⟩
              rw [hsrc]
              exact {
                regsEq := hmid.regsEq, pcEq := fun _ => rfl, heapSize := hmid.heapSize
                frameOut := hmid.frameOut
                invs := {
                  flagLiveness := ⟨by simp [hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
                  memPerm := hmid.memPerm, initRead := hmid.initRead
                  stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
                    hrdS, hwrS, hdisjS, hmid.maxLe, hmid.depthInv,
                    fun _ => ⟨by rw [← hdeqTgt]; exact hmid.depthEq, by rw [← haleqTgt]; exact hmid.allocEq,
                      by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
                  retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
                    fun _ h => by rw [hmid.live] at h; cases h⟩
                  fault := by simp [FaultInv, hmid.ok]
                }
              }
            | false =>
              have htgtInt : (if st.base.flags.zf then (st.base.pc + 6 : Int) + d.toInt else (st.base.pc + 6 : Int)) = (endPc : Int) := by
                simp only [hflEq, x86FlagsToCallFlags, hzf, Bool.false_eq_true, ↓reduceIte]
                rw [hmid.tgtPc]; omega
              have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨{ st.base with pc := endPc }, some (x86FlagsToCallFlags fl)⟩ :=
                .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.jeRel32 hmid.notHalt hdec' htgtInt)
                  (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
              have hsrc : NobleNative.step L a s (.reg (.jccRel32 .eq d)) = { s with ok := s.ok && true } := by
                simp [NobleNative.step, regOp, requireB, hfl, evalCond, hzf]
              refine ⟨_, hstrict, ?_⟩
              rw [hsrc]
              exact {
                regsEq := hmid.regsEq, pcEq := fun _ => hmid.srcPc.symm, heapSize := hmid.heapSize
                frameOut := hmid.frameOut
                invs := {
                  flagLiveness := ⟨by simp [hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
                  memPerm := hmid.memPerm, initRead := hmid.initRead
                  stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
                    hrdS, hwrS, hdisjS, hmid.maxLe, hmid.depthInv,
                    fun _ => ⟨by rw [hmid.srcPc, ← hdeqEnd]; exact hmid.depthEq,
                      by rw [hmid.srcPc, ← haleqEnd]; exact hmid.allocEq,
                      by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
                  retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
                    fun _ h => by rw [hmid.live] at h; cases h⟩
                  fault := by simp [FaultInv, hmid.ok]
                }
              }
          | uge =>
            simp only [swOfBridgeOp, clOfRegOp, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
            cases hcf : fl.cf with
            | false =>
              have htgtInt : (if !st.base.flags.cf then (st.base.pc + 6 : Int) + d.toInt else (st.base.pc + 6 : Int)) = (tgt : Int) := by
                rw [hflEq, x86FlagsToCallFlags, hcf]; dsimp only
                have hcast : (curPc : Int) + 6 = (endPc : Int) := by omega
                rw [hmid.tgtPc, hcast]; exact applyRel32_eq_some_int happ
              have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨{ st.base with pc := tgt }, some (x86FlagsToCallFlags fl)⟩ :=
                .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.jaeRel32 hmid.notHalt hdec' htgtInt)
                  (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
              have hsrc : NobleNative.step L a s (.reg (.jccRel32 .uge d)) = { s with pc := tgt, ok := s.ok && true } := by
                simp [NobleNative.step, regOp, requireB, branch, hfl, evalCond, hcf, hmid.srcPc, happ]
              refine ⟨_, hstrict, ?_⟩
              rw [hsrc]
              exact {
                regsEq := hmid.regsEq, pcEq := fun _ => rfl, heapSize := hmid.heapSize
                frameOut := hmid.frameOut
                invs := {
                  flagLiveness := ⟨by simp [hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
                  memPerm := hmid.memPerm, initRead := hmid.initRead
                  stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
                    hrdS, hwrS, hdisjS, hmid.maxLe, hmid.depthInv,
                    fun _ => ⟨by rw [← hdeqTgt]; exact hmid.depthEq, by rw [← haleqTgt]; exact hmid.allocEq,
                      by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
                  retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
                    fun _ h => by rw [hmid.live] at h; cases h⟩
                  fault := by simp [FaultInv, hmid.ok]
                }
              }
            | true =>
              have htgtInt : (if !st.base.flags.cf then (st.base.pc + 6 : Int) + d.toInt else (st.base.pc + 6 : Int)) = (endPc : Int) := by
                simp only [hflEq, x86FlagsToCallFlags, hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hmid.tgtPc]; omega
              have hstrict : StepStoreWorldNonCallStrictFlags image st ⟨{ st.base with pc := endPc }, some (x86FlagsToCallFlags fl)⟩ :=
                .step hdec' (fun _ => by rw [hflOpt, hflEq]) (.jaeRel32 hmid.notHalt hdec' htgtInt)
                  (by simp [strictFlagsTransitionSW, flagConsumingSW, flagConsumingCL, hflOpt])
              have hsrc : NobleNative.step L a s (.reg (.jccRel32 .uge d)) = { s with ok := s.ok && true } := by
                simp [NobleNative.step, regOp, requireB, hfl, evalCond, hcf]
              refine ⟨_, hstrict, ?_⟩
              rw [hsrc]
              exact {
                regsEq := hmid.regsEq, pcEq := fun _ => hmid.srcPc.symm, heapSize := hmid.heapSize
                frameOut := hmid.frameOut
                invs := {
                  flagLiveness := ⟨by simp [hfl], fun f hf => by simp at hf; rw [← hf, hflEq]⟩
                  memPerm := hmid.memPerm, initRead := hmid.initRead
                  stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
                    hrdS, hwrS, hdisjS, hmid.maxLe, hmid.depthInv,
                    fun _ => ⟨by rw [hmid.srcPc, ← hdeqEnd]; exact hmid.depthEq,
                      by rw [hmid.srcPc, ← haleqEnd]; exact hmid.allocEq,
                      by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
                  retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
                    fun _ h => by rw [hmid.live] at h; cases h⟩
                  fault := by simp [FaultInv, hmid.ok]
                }
              }
          | _ => simp [swOfBridgeOp, clOfRegOp] at hmap
    · simp only [swOfBridgeOp, clOfRegOp, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      simp only [swLenMatches, clLenMatches, beq_iff_eq] at hlen; subst hlen
      simp only [checkFragStackCL, clStackStep, clStackStepReg] at hstk
      cases h0 : (depth == 0 && alloc == 0) with
      | false => simp [h0] at hstk
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨hd0, hal0⟩ := h0
        have hstDepth0 : st.base.stackDepth = 0 := hmid.depthEq.trans hd0
        have hstAlloc0 : st.base.stackAlloc = 0 := hmid.allocEq.trans hal0
        have hsbNil : st.base.savedRbx = [] := by
          have := hmid.depthInv
          rw [hstDepth0, hstAlloc0] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hrsp0 : st.base.rsp = a.sp := by rw [hmid.rspEq, hd0]; simp [w]
        have hsrsp0 : s.r .rsp = a.sp := by
          have : st.base.rsp = s.r .rsp := congrFun hmid.regsEq .rsp
          rw [← this, hrsp0]
        have hstrict : StepStoreWorldNonCallStrictFlags image st
            ⟨{ st.base with rsp := st.base.rsp + 8#64, halted := true }, st.flagsOpt⟩ :=
          .step hdec' (fun h => by cases h) (.ret hmid.notHalt hdec' hstDepth0 hstAlloc0 hsbNil) rfl
        refine ⟨_, hstrict, {
          regsEq := by
            simp only [NobleNative.step, regOp, put]
            exact callLinkRegs_with_rsp st.base s.r _ hmid.regsEq (hrsp := by simp [hrsp0, hsrsp0])
          pcEq := fun h => by simp [NobleNative.step, regOp] at h
          heapSize := hmid.heapSize
          frameOut := hmid.frameOut
          invs := {
            flagLiveness := hmid.flags, memPerm := hmid.memPerm, initRead := hmid.initRead
            stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
              hrdS, hwrS, hdisjS, hmid.maxLe, hmid.depthInv,
              fun h => by simp [NobleNative.step, regOp] at h⟩
            retCont := ⟨by simp [NobleNative.step, regOp], hmid.retPcEq, fun rv hrv => by
              simp only [NobleNative.step, regOp, hsrsp0, Option.some.injEq] at hrv
              subst hrv
              exact ⟨hmid.retPcEq, by simp [hrsp0], hstDepth0, hstAlloc0, hsbNil⟩⟩
            fault := by simp [FaultInv, NobleNative.step, regOp, hsrsp0, hmid.ok]
          }
        }⟩

private theorem stepSWNonCallStrict_to_both {image : List UInt8} {linkEnv : LinkEnv}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc} {s0 s1 : StrictCallLinkState}
    (h : StepStoreWorldNonCallStrictFlags image s0 s1) :
    StepStoreWorldStrictFlags image linkEnv havoc s0 s1 ∧
    StepStoreWorldLinkedStrictFlags image callees havoc s0 s1 := by
  cases h with
  | step hdec hfl hstep hnext =>
    exact ⟨.step hdec hfl (.nonCall hstep) hnext, .callerInstr (.step hdec hfl hstep hnext)⟩

private theorem midSW_step_ops
    {L : Layout} {a : Call} {image : List UInt8} {linkEnv : LinkEnv}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {endPc : Nat} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (curPc depth alloc : Nat)
      (s : Cpu) (st : StrictCallLinkState),
      MidStateRelCL L a mem0 readable writable endPc curPc depth alloc s st →
      checkFragBridgeSW image curPc endPc ops = true →
      checkFragStackCL L.frame depthOf allocOf endPc depth alloc ops = true →
      (ops.foldl (NobleNative.step L a) s).ok = true →
      ∃ st',
        ExecStoreWorldStrictFlags image linkEnv havoc ops.length st st' ∧
        ExecStoreWorldLinkedStrictFlags image callees havoc ops.length st st' ∧
        BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable
          (ops.foldl (NobleNative.step L a) s) st'
  | [], curPc, depth, alloc, s, st, hmid, hcb, hstk, _ => by
    simp only [checkFragBridgeSW, beq_iff_eq] at hcb
    simp only [checkFragStackCL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
      rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
    refine ⟨st, .zero st, .zero st, {
      regsEq := hmid.regsEq
      pcEq := fun _ => by dsimp only [List.foldl]; rw [hmid.tgtPc, hmid.srcPc, hcb]
      heapSize := hmid.heapSize, frameOut := hmid.frameOut
      invs := {
        flagLiveness := hmid.flags, memPerm := hmid.memPerm, initRead := hmid.initRead
        stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
          hmid.rdEq.trans hmid.memPerm.1, hmid.wrEq.trans hmid.memPerm.2.1,
          hdisjS, hmid.maxLe, hmid.depthInv,
          fun _ => ⟨by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.1.2]; exact hmid.depthEq,
            by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.2]; exact hmid.allocEq,
            by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
        retCont := ⟨by dsimp only [List.foldl]; rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
          fun _ h => by dsimp only [List.foldl] at h; rw [hmid.live] at h; cases h⟩
        fault := hmid.ok
      }
    }⟩
  | [op], curPc, depth, alloc, s, st, hmid, hcb, hstk, hok => by
    simp only [checkFragBridgeSW] at hcb
    cases hdec : decodeStoreWorldAt image curPc with
    | none => rw [hdec] at hcb; cases hcb
    | some p =>
      rcases p with ⟨swi, len⟩
      rw [hdec] at hcb
      simp only [Bool.and_eq_true, beq_iff_eq] at hcb
      obtain ⟨hend, hmatch⟩ := hcb
      obtain ⟨st', hst, hrel⟩ := midSW_step_last hmid hdec hend hmatch hstk hok
      obtain ⟨hs1, hs2⟩ := stepSWNonCallStrict_to_both (linkEnv := linkEnv) (callees := callees) (havoc := havoc) hst
      exact ⟨st', .step hs1 (.zero st'), .step hs2 (.zero st'), hrel⟩
  | op :: op2 :: rest, curPc, depth, alloc, s, st, hmid, hcb, hstk, hok => by
    simp only [checkFragBridgeSW, Bool.and_eq_true, Bool.not_eq_true'] at hcb
    obtain ⟨hnt, hcb⟩ := hcb
    cases hdec : decodeStoreWorldAt image curPc with
    | none => rw [hdec] at hcb; cases hcb
    | some p =>
      rcases p with ⟨swi, len⟩
      rw [hdec] at hcb
      simp only [Bool.and_eq_true] at hcb
      obtain ⟨hmatch, hcbRest⟩ := hcb
      simp only [checkFragStackCL] at hstk
      cases hds : clStackStep L.frame depth alloc op with
      | none => simp [hds] at hstk
      | some da =>
        rcases da with ⟨depth', alloc'⟩
        simp only [hds, Bool.and_eq_true, decide_eq_true_eq] at hstk
        obtain ⟨hd'le, hstkRest⟩ := hstk
        have hok1 : (NobleNative.step L a s op).ok = true :=
          foldl_step_ok_imp_m (op2 :: rest) (NobleNative.step L a s op) hok
        simp only [instBridgeMatchSW, Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨hmap, hlen⟩ := hmatch
        obtain ⟨st1, hst1, hmid1⟩ :=
          midSW_step_nonTransfer hmid hnt hdec hmap hlen hds hd'le hok1
        obtain ⟨hs1a, hs1b⟩ := stepSWNonCallStrict_to_both (linkEnv := linkEnv) (callees := callees) (havoc := havoc) hst1
        obtain ⟨stFin, hex1, hex2, hrelFin⟩ :=
          midSW_step_ops (op2 :: rest) (curPc + len) depth' alloc' (NobleNative.step L a s op) st1
            hmid1 hcbRest hstkRest hok
        exact ⟨stFin, .step hs1a hex1, .step hs1b hex2, hrelFin⟩

private theorem compact_preserves_sw
    {L : Layout} {a : Call} {depthOf allocOf : Nat → Nat} {mem0 : Mem}
    {readable writable : List MemRange} {t : Cpu} {st : StrictCallLinkState}
    (hrel : BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable t st) :
    BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable (compact L t) st := by
  have hr : (compact L t).r = t.r := (compact_preserves L t 0 rfl (Nat.zero_le _)).1
  exact {
    regsEq := hrel.regsEq.trans hr.symm
    pcEq := hrel.pcEq
    heapSize := hrel.heapSize
    frameOut := hrel.frameOut
    invs := {
      flagLiveness := hrel.invs.flagLiveness
      memPerm := hrel.invs.memPerm
      initRead := ⟨hrel.invs.initRead.1, fun i hi => by
        have hdepthLe : st.base.savedRbx.length * 8 ≤ L.frame := by
          obtain ⟨_, _, _, _, _, _, _, _, _, hinv, hlive⟩ := hrel.invs.stackRep
          cases hr' : t.returned with
          | none =>
            obtain ⟨_, _, hdle, _⟩ := hlive hr'
            omega
          | some rv =>
            obtain ⟨_, _, hd0, _, _⟩ := hrel.invs.retCont.2.2 rv hr'
            omega
        have hdBound : 8 * (st.base.savedRbx.length - i) ≤ L.frame := by
          have : 8 * (st.base.savedRbx.length - i) ≤ st.base.savedRbx.length * 8 := by omega
          omega
        rw [(compact_preserves L t (8 * (st.base.savedRbx.length - i)) (Nat.mul_mod_right 8 _) hdBound).2]
        exact hrel.invs.initRead.2 i hi⟩
      stackRep := hrel.invs.stackRep
      retCont := hrel.invs.retCont
      fault := hrel.invs.fault
    }
  }

/-- Canonical entry `StrictCallLinkState` for `NobleRegionMachine -> X86_64StoreWorldSem` / `X86_64CallLinkSem`,
constructed directly via `initCallLinkState` with arbitrary `a.stackMem0 : Mem` and `retAddr = readMem64Le a.stackMem0 a.sp`. -/
def mkCallLinkEntryState (a : Call) (mem0 : Mem) (stackLimit : Nat) : StrictCallLinkState :=
  let init : MemAbiInitState := {
    rdi := a.regs .rdi, rsi := a.regs .rsi, rdx := a.regs .rdx, rcx := a.regs .rcx,
    rax0 := a.regs .rax, rbx0 := a.regs .rbx, rbp0 := a.regs .rbp,
    r8_0 := a.regs .r8, r9_0 := a.regs .r9, r10_0 := a.regs .r10, r11_0 := a.regs .r11,
    r12_0 := a.regs .r12, r13_0 := a.regs .r13, r14_0 := a.regs .r14, r15_0 := a.regs .r15,
    zf0 := none, sf0 := none, of0 := none, cf0 := none,
    rsp0 := a.sp, retAddr := readMem64Le a.stackMem0 a.sp,
    mem0 := mem0, readable := regionsReadable a.regions }
  ⟨initCallLinkState init (regionsWritable a.regions) stackLimit a.stackMem0, none⟩

/-- **Model 3 Entry Theorem (`bridge_to_storeworld_entry`):** establishes `BridgeToStoreWorldRel`
and all Step 4 invariants at entry for arbitrary `a.stackMem0 : Mem`, `mem0 : Mem`, and `L.frame ≤ stackLimit`. -/
theorem bridge_to_storeworld_entry {L : Layout} {a : Call} {image : List UInt8}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {stackLimit : Nat}
    (hprog : BridgeStoreWorldProgramClass L image depthOf allocOf)
    (hv : valid L a = true)
    (hlim : L.frame ≤ stackLimit)
    (hcm : CallMem a mem0) :
    BridgeToStoreWorldRel L a depthOf allocOf mem0 (regionsReadable a.regions) (regionsWritable a.regions)
      (entry a) (mkCallLinkEntryState a mem0 stackLimit) := by
  unfold BridgeStoreWorldProgramClass checkProgramBridgeSW at hprog
  simp only [Bool.and_eq_true, beq_iff_eq] at hprog
  obtain ⟨⟨⟨_, hd0⟩, hal0⟩, _⟩ := hprog
  obtain ⟨hfr, halign, hsp8⟩ := valid_stack_parts_m hv
  have hdisjS := valid_to_stackMemDisjoint hv
  refine {
    regsEq := by funext r; cases r <;> rfl
    pcEq := fun _ => rfl
    heapSize := valid_heap hv
    frameOut := fun _ _ => rfl
    invs := {
      flagLiveness := ⟨rfl, fun _ h => by cases h⟩
      memPerm := ⟨rfl, rfl, valid_region_bounds hv, valid_disjoint hv⟩
      initRead := ⟨?_, fun _ hi => by cases hi⟩
      stackRep := ⟨hfr, halign, hsp8, hlim, rfl, rfl, rfl, hdisjS, Nat.zero_le _, rfl,
        fun _ => ⟨hd0.symm, hal0.symm, Nat.zero_le _, by simp [mkCallLinkEntryState, Call.sp, w]⟩⟩
      retCont := ⟨rfl, rfl, fun _ h => by cases h⟩
      fault := rfl
    }
  }
  intro p b hcv
  unfold callerVisibleMem at hcv
  cases hlp : locate a.regions 0 p.toNat 1 with
  | none => simp [hlp] at hcv
  | some ow =>
    rcases ow with ⟨o, wr⟩
    simp only [entry, hlp] at hcv
    cases hget : a.heap0[o]? with
    | none => simp [hget] at hcv
    | some opt =>
      cases opt with
      | none => simp [hget] at hcv
      | some b' =>
        simp only [hget, Option.join_some, Option.some.injEq] at hcv
        subst hcv
        have hmb := hcm p.toNat o wr b' hlp hget
        rwa [w_of_toNat_m] at hmb

/-- **Model 3 Step Theorem (`bridge_to_storeworld_step`):** every committed `NobleRegionMachine.advance`
step preserves `BridgeToStoreWorldRel` and executes exactly `fragInsnCount L s.pc` strict
flag-clearing steps in BOTH `ExecStoreWorldStrictFlags` AND `ExecStoreWorldLinkedStrictFlags`. -/
theorem bridge_to_storeworld_step {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {s s' : Cpu} {st : StrictCallLinkState}
    (hprog : BridgeStoreWorldProgramClass L image depthOf allocOf)
    (hrel : BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable s st)
    (hadv : advance L a s = some s') :
    ∃ st',
      ExecStoreWorldStrictFlags image linkEnv havoc (fragInsnCount L s.pc) st st' ∧
      ExecStoreWorldLinkedStrictFlags image callees havoc (fragInsnCount L s.pc) st st' ∧
      BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable s' st' := by
  have hlive : s.returned = none := advance_live hadv
  have htickEq : s' = tick L a s.pc s := advance_eq rfl hadv
  have hok' : s'.ok = true := by
    simp only [advance] at hadv
    split at hadv
    · rename_i hc; cases hadv; exact (Bool.and_eq_true_iff.mp hc).2
    · cases hadv
  unfold tick at htickEq
  cases hat : atPC L s.pc with
  | none => simp only [hat] at htickEq; subst htickEq; cases hok'
  | some b =>
    simp only [hat] at htickEq
    have hbMem : b ∈ program L := List.mem_of_find?_eq_some hat
    have hbPc : b.pc = s.pc := by
      have h := List.find?_some (l := program L) (p := fun c => c.pc == s.pc) (by unfold atPC at hat; exact hat)
      exact beq_iff_eq.mp h
    unfold BridgeStoreWorldProgramClass checkProgramBridgeSW at hprog
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hprog
    obtain ⟨⟨hdle, hcb⟩, hstk⟩ := hprog.2 b hbMem
    have hnotHalt : st.base.halted = false := by
      have h := hrel.invs.retCont.1; rw [hlive] at h; exact h.symm
    obtain ⟨hfr, halign, hsp8, hlimGe, hrsp0, hrdS, hwrS, hdisjS, hmaxLe, hdepthInv, hliveStk⟩ :=
      hrel.invs.stackRep
    obtain ⟨hdEq, halEq, _, hrspEq⟩ := hliveStk hlive
    have hdisjRW : StackMemDisjoint a.sp L.frame readable writable := by
      rw [hrel.invs.memPerm.1, hrel.invs.memPerm.2.1]; exact hdisjS
    have hmid0 : MidStateRelCL L a mem0 readable writable b.nextPC b.pc (depthOf b.pc) (allocOf b.pc)
        { s with pc := b.nextPC } st := {
      regsEq := hrel.regsEq, srcPc := rfl, tgtPc := by rw [hbPc]; exact hrel.pcEq hlive
      live := hlive, notHalt := hnotHalt, ok := hrel.invs.fault, heapSize := hrel.heapSize
      flags := hrel.invs.flagLiveness, memPerm := hrel.invs.memPerm, initRead := hrel.invs.initRead
      frameLe := hfr, spAlign := halign, spFit := hsp8, limGe := hlimGe, rsp0Eq := hrsp0
      rdEq := hrdS.trans hrel.invs.memPerm.1.symm
      wrEq := hwrS.trans hrel.invs.memPerm.2.1.symm
      disj := hdisjRW, maxLe := hmaxLe, depthInv := hdepthInv
      depthEq := by rw [hbPc]; exact hdEq
      allocEq := by rw [hbPc]; exact halEq
      depthLe := hdle
      rspEq := by rw [hbPc, ← hdEq]; exact hrspEq
      retPcEq := hrel.invs.retCont.2.1
      frameOut := hrel.frameOut
    }
    have hokEval : (evalCode L a b s).ok = true := by
      rw [htickEq] at hok'
      unfold shrink at hok'
      split at hok'
      · rwa [compact_ok] at hok'
      · exact hok'
    obtain ⟨st', hex1, hex2, hrelEval⟩ := midSW_step_ops b.ops b.pc (depthOf b.pc) (allocOf b.pc)
      { s with pc := b.nextPC } st hmid0 hcb hstk hokEval
    have hcount : fragInsnCount L s.pc = b.ops.length := by unfold fragInsnCount; rw [hat]
    rw [hcount]
    refine ⟨st', hex1, hex2, ?_⟩
    rw [htickEq]
    unfold shrink
    split
    · exact compact_preserves_sw hrelEval
    · exact hrelEval

private theorem execSWStrict_trans {image linkEnv havoc n1 n2 s0 s1 s2}
    (h1 : ExecStoreWorldStrictFlags image linkEnv havoc n1 s0 s1)
    (h2 : ExecStoreWorldStrictFlags image linkEnv havoc n2 s1 s2) :
    ExecStoreWorldStrictFlags image linkEnv havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hs _ ih =>
    have := ExecStoreWorldStrictFlags.step hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem execSWLinkedStrict_trans {image callees havoc n1 n2 s0 s1 s2}
    (h1 : ExecStoreWorldLinkedStrictFlags image callees havoc n1 s0 s1)
    (h2 : ExecStoreWorldLinkedStrictFlags image callees havoc n2 s1 s2) :
    ExecStoreWorldLinkedStrictFlags image callees havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hs _ ih =>
    have := ExecStoreWorldLinkedStrictFlags.step hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem bridge_to_storeworld_sim {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    (hprog : BridgeStoreWorldProgramClass L image depthOf allocOf) :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat} {st : StrictCallLinkState},
      BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable s st →
      execRegionInsns L a f s = some (u, insns) →
      ∃ stFin,
        ExecStoreWorldStrictFlags image linkEnv havoc insns st stFin ∧
        ExecStoreWorldLinkedStrictFlags image callees havoc insns st stFin ∧
        BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable u stFin ∧
        stFin.base.halted = true
  | 0, s, u, insns, st, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret; cases hex
      exact ⟨st, .zero st, .zero st, hrel, hrel.invs.retCont.1.symm.trans hret⟩
    · cases hex
  | f + 1, s, u, insns, st, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret; cases hex
      exact ⟨st, .zero st, .zero st, hrel, hrel.invs.retCont.1.symm.trans hret⟩
    · cases hadv : advance L a s with
      | none => simp [hadv] at hex
      | some t =>
        simp only [hadv] at hex
        cases hrest : execRegionInsns L a f t with
        | none => simp [hrest] at hex
        | some p =>
          rcases p with ⟨u', insns'⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          obtain ⟨st1, hex1a, hex1b, hrel1⟩ := bridge_to_storeworld_step hprog hrel hadv
          obtain ⟨stFin, hex2a, hex2b, hrelFin, hhalt⟩ := bridge_to_storeworld_sim hprog hrel1 hrest
          exact ⟨stFin, execSWStrict_trans hex1a hex2a, execSWLinkedStrict_trans hex1b hex2b, hrelFin, hhalt⟩

/-- **Model 3 Transfer Theorem (`bridge_to_storeworld_transfer`):** transfers ANY `NobleRegionMachine`
run in `BridgeStoreWorldProgramClass` with strict flag-clearing correspondence via `X86_64FlagSafety`
to ALL FOUR `X86_64StoreWorldSem` execution relations (`ExecStoreWorldStrictFlags`, `ExecStoreWorld`,
`ExecStoreWorldLinkedStrictFlags`, `ExecStoreWorldLinked`)! -/
theorem bridge_to_storeworld_transfer {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {stackLimit : Nat}
    {f : Nat} {u : Cpu} {insns : Nat}
    (hprog : BridgeStoreWorldProgramClass L image depthOf allocOf)
    (hv : valid L a = true)
    (hlim : L.frame ≤ stackLimit)
    (hcm : CallMem a mem0)
    (hcallees : ∀ lc ∈ callees, LinkedCalleeEntryFlagsInvariant lc)
    (hex : execRegionInsns L a f (entry a) = some (u, insns)) :
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let st0 := mkCallLinkEntryState a mem0 stackLimit
    ResourceAccInvSW L a image linkEnv callees havoc (entry a) st0 ∧
    ∃ stFin,
      ExecStoreWorldStrictFlags image linkEnv havoc insns st0 stFin ∧
      ExecStoreWorld image linkEnv havoc insns st0.base stFin.base ∧
      ExecStoreWorldLinkedStrictFlags image callees havoc insns st0 stFin ∧
      ExecStoreWorldLinked image callees havoc insns st0.base stFin.base ∧
      BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable u stFin ∧
      stFin.base.halted = true ∧
      callLinkRegs stFin.base = u.r ∧
      stFin.base.rax = u.r .rax ∧
      stFin.base.rsp = a.sp + 8#64 ∧
      stFin.base.retPc = readMem64Le a.stackMem0 a.sp ∧
      stFin.base.maxStackUsed ≤ L.frame ∧
      (∀ p b, callerVisibleMem a u.heap p = some b → stFin.base.mem p = b) ∧
      memFramePreserved mem0 stFin.base.mem writable := by
  intro readable writable st0
  have hrel0 := bridge_to_storeworld_entry hprog hv hlim hcm
  have hresAcc : ResourceAccInvSW L a image linkEnv callees havoc (entry a) st0 := by
    intro f' u' insns' hex'
    obtain ⟨stF, htrA, htrB, _, hhF⟩ := bridge_to_storeworld_sim hprog hrel0 hex'
    exact ⟨stF, htrA, htrB, hhF⟩
  obtain ⟨stFin, htrStrict, htrLStrict, hrelFin, hhalt⟩ := bridge_to_storeworld_sim hprog hrel0 hex
  have htrBase : ExecStoreWorld image linkEnv havoc insns st0.base stFin.base :=
    execStoreWorldStrictFlags_to_exec htrStrict
  have htrLBase : ExecStoreWorldLinked image callees havoc insns st0.base stFin.base :=
    execStoreWorldLinkedStrictFlags_to_exec hcallees htrLStrict
  have huRet : ∃ rv, u.returned = some rv := by
    have hs := hrelFin.invs.retCont.1; rw [hhalt] at hs
    cases hr : u.returned with
    | none => rw [hr] at hs; cases hs
    | some rv => exact ⟨rv, rfl⟩
  obtain ⟨rv, hrv⟩ := huRet
  obtain ⟨_, hrspFin, _, _, _⟩ := hrelFin.invs.retCont.2.2 rv hrv
  exact ⟨hresAcc, stFin, htrStrict, htrBase, htrLStrict, htrLBase, hrelFin, hhalt,
    hrelFin.regsEq, congrFun hrelFin.regsEq .rax, hrspFin, hrelFin.invs.retCont.2.1,
    hrelFin.invs.stackRep.2.2.2.2.2.2.2.2.1, hrelFin.invs.initRead.1, hrelFin.frameOut⟩

/-! ### Model 3 Concrete Instance (`bridge_storeworld_inst`) -/

/-- Concrete `StoreWorld` kernel (`swInstLayout`, 3 fragments, 24 B frame = `push rbx` + `sub rsp, 16`):
- `F0 (0x00)`: `push rbx; sub rsp, 16; mov rax, [rdi+rcx]; cmp rax, rcx; je +5` (21 B, 5 insns)
- `F1 (0x15)`: `add rax, rcx; inc rax` (6 B, 2 insns — arithmetic clears flags!)
- `F2 (0x1b)`: `test rax, rax; mov byte [rdi+rcx], al; add rsp, 16; pop rbx; ret` (15 B, 5 insns — fresh `test` + mutable byte store!) -/
def swInstF0 : Fragment := ⟨0x00,
  [0x53] ++                               -- push rbx (1 B)
  [0x48, 0x81, 0xec, 16, 0, 0, 0] ++      -- sub rsp, 16 (7 B)
  [0x48, 0x8b, 0x04, 0x0f] ++             -- mov rax, [rdi + rcx] (4 B)
  [0x48, 0x39, 0xc8] ++                   -- cmp rax, rcx (3 B)
  [0x0f, 0x84, 6, 0, 0, 0]⟩               -- je +6 -> 21 + 6 = 27 = 0x1b (6 B)

def swInstF1 : Fragment := ⟨0x15,
  [0x48, 0x01, 0xc8] ++                   -- add rax, rcx (3 B, clears flags!)
  [0x48, 0xff, 0xc0]⟩                     -- inc rax (3 B, clears flags!)

def swInstF2 : Fragment := ⟨0x1b,
  [0x48, 0x85, 0xc0] ++                   -- test rax, rax (3 B, fresh flags!)
  [0x88, 0x04, 0x0f] ++                   -- mov byte [rdi + rcx], al (3 B, mutable store!)
  [0x48, 0x81, 0xc4, 16, 0, 0, 0] ++      -- add rsp, 16 (7 B)
  [0x5b] ++                               -- pop rbx (1 B)
  [0xc3]⟩                                 -- ret (1 B)

def swInstLayout : Layout := ⟨[swInstF0, swInstF1, swInstF2], [.rbx], 16⟩
def swInstImage : List UInt8 := imageBytes swInstLayout.image

def swInstDepth : Nat → Nat
  | 0x00 => 0
  | 0x15 => 24
  | 0x1b => 24
  | _ => 0

def swInstAlloc : Nat → Nat
  | 0x00 => 0
  | 0x15 => 16
  | 0x1b => 16
  | _ => 0

theorem swInst_in_bridge_class :
    BridgeStoreWorldProgramClass swInstLayout swInstImage swInstDepth swInstAlloc ∧
    checkImageFlagLivenessB swInstLayout = true := by
  exact ⟨by unfold BridgeStoreWorldProgramClass; decide +kernel, by decide +kernel⟩

private theorem swInst_atPC_00 : atPC swInstLayout 0x00 = some ⟨0x00, 0x15, [
    .reg (.pushReg .rbx), .reg (.aluRI32 .sub .rsp 16#32),
    .load false .rax ⟨.rdi, some .rcx, 0#64⟩,
    .reg (.cmpRR .rax .rcx), .reg (.jccRel32 .eq 6#32)]⟩ := rfl

private theorem swInst_atPC_15 : atPC swInstLayout 0x15 = some ⟨0x15, 0x1b, [
    .reg (.aluRR .add .rax .rcx), .reg (.incReg .rax)]⟩ := rfl

private theorem swInst_atPC_1b : atPC swInstLayout 0x1b = some ⟨0x1b, 0x2a, [
    .reg (.testSelf .rax), .store true ⟨.rdi, some .rcx, 0#64⟩ .rax,
    .reg (.aluRI32 .add .rsp 16#32), .reg (.popReg .rbx), .reg .ret]⟩ := rfl

/-- Reference spec for `swInstLayout`: reads 64-bit word `v = readU64 mem0 rdi`; if `v = 0`
returns `v` (`0`), else returns `v + 1`, and writes the low byte of the return value to `[rdi]`. -/
def swInstSpec (v : BitVec 64) : BitVec 64 :=
  if v == 0#64 then v else v + 1#64

/-- **Model 3 Concrete Instance (`bridge_storeworld_inst`):**
Promotes `swInstLayout` (flag-sensitive branch + flag-clearing arithmetic + mutable byte store +
24 B stack frame) into ALL FOUR `X86_64StoreWorldSem` execution relations (`ExecStoreWorldStrictFlags`,
`ExecStoreWorld`, `ExecStoreWorldLinkedStrictFlags`, `ExecStoreWorldLinked`) for arbitrary
`stackMem0 : Mem`, `mem0 : Mem`, and adversarial `havoc`! -/
theorem bridge_storeworld_inst
    (regs : RegFile) (stackMem0 mem0 : Mem) (havoc : Nat → CallerSavedHavoc)
    (bufBytes : Array UInt8) (stackLimit : Nat)
    (hbufSz : bufBytes.size = 8) (hrcx0 : regs .rcx = 0#64)
    (hlim : 32 ≤ stackLimit)
    (hv : valid swInstLayout ⟨regs, stackMem0, [⟨regs .rdi, bufBytes.size, true⟩], bufBytes.map some⟩ = true)
    (hcm : CallMem ⟨regs, stackMem0, [⟨regs .rdi, bufBytes.size, true⟩], bufBytes.map some⟩ mem0) :
    let a : Call := ⟨regs, stackMem0, [⟨regs .rdi, bufBytes.size, true⟩], bufBytes.map some⟩
    let st0 := mkCallLinkEntryState a mem0 stackLimit
    let v0 := readU64 mem0 (regs .rdi)
    let expected := swInstSpec v0
    ∃ insns stFin,
      insns ≤ 12 ∧
      ExecStoreWorldStrictFlags swInstImage (fun _ => none) havoc insns st0 stFin ∧
      ExecStoreWorld swInstImage (fun _ => none) havoc insns st0.base stFin.base ∧
      ExecStoreWorldLinkedStrictFlags swInstImage [] havoc insns st0 stFin ∧
      ExecStoreWorldLinked swInstImage [] havoc insns st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.rax = expected ∧
      stFin.base.rbx = regs .rbx ∧
      stFin.base.rbp = regs .rbp ∧
      stFin.base.r12 = regs .r12 ∧
      stFin.base.r13 = regs .r13 ∧
      stFin.base.r14 = regs .r14 ∧
      stFin.base.r15 = regs .r15 ∧
      stFin.base.rsp = regs .rsp + 8#64 ∧
      stFin.base.retPc = readMem64Le stackMem0 (regs .rsp) ∧
      stFin.base.maxStackUsed ≤ swInstLayout.frame ∧
      stFin.base.mem (regs .rdi) = expected.toNat.toUInt8 ∧
      memFramePreserved mem0 stFin.base.mem (regionsWritable a.regions) := by
  intro a st0 v0 expected
  obtain ⟨hfr, _, _⟩ := valid_stack_parts_m hv
  have hspLo : 32 ≤ (regs .rsp).toNat := by
    simpa [swInstLayout, Layout.frame, Layout.top, Layout.pushes, a, Call.sp] using hfr
  have hdisj : disjoint a.regions = true := valid_disjoint hv
  have hloc8 : locate a.regions 0 (regs .rdi).toNat 8 = some (0, true) := by
    simp [a, locate, hbufSz]
  have hloc1 : locate a.regions 0 (regs .rdi).toNat 1 = some (0, true) := by
    simp [a, locate, hbufSz]
  have hinit8 : ∀ k, k < 8 → a.heap0[0 + k]? = some (some (mem0 (regs .rdi + w k))) := by
    intro k hk
    have hlen : k < bufBytes.size := by omega
    have hget : a.heap0[0 + k]? = some (some bufBytes[k]) := by simp [a, hlen]
    have hsub := locate_sub a.regions 0 (regs .rdi).toNat 8 0 true k hdisj hloc8 hk
    have hmb := hcm ((regs .rdi).toNat + k) (0 + k) true bufBytes[k] hsub hget
    rw [w_add] at hmb; rw [hmb, hget]
  have hld : loadBytes a.heap0 0 8 = some v0 := by
    dsimp only [v0]; rw [loadBytes_eight hinit8, ← readU64_bytes]
  have hsign16 : (16#32 : BitVec 32).signExtend 64 = 16#64 := rfl
  have hsp8sub : (regs .rsp).toNat - (regs .rsp - 8#64).toNat = 8 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hsp24 : regs .rsp - 8#64 - 16#64 = regs .rsp - 24#64 := by rw [BitVec.sub_sub]; rfl
  have hsp24back : regs .rsp - 24#64 + 16#64 = regs .rsp - 8#64 := by
    rw [← hsp24, BitVec.sub_add_cancel]
  have hspBack0 : regs .rsp - 8#64 + 8#64 = regs .rsp := BitVec.sub_add_cancel _ _
  have htop : swInstLayout.top = 16 := rfl
  have hdiAdd : regs .rdi + 0#64 = regs .rdi := BitVec.add_zero _
  have hvAdd0 : v0 + 0#64 = v0 := BitVec.add_zero _
  have hrun : ∃ u insns, insns ≤ 12 ∧ execRegionInsns swInstLayout a 4 (entry a) = some (u, insns) ∧
      u.r .rax = expected ∧ u.r .rbx = regs .rbx ∧ u.r .rbp = regs .rbp ∧
      u.r .r12 = regs .r12 ∧ u.r .r13 = regs .r13 ∧ u.r .r14 = regs .r14 ∧ u.r .r15 = regs .r15 ∧
      callerVisibleMem a u.heap (regs .rdi) = some expected.toNat.toUInt8 := by
    have hheapSz : a.heap0.size = 8 := by simp [a, hbufSz]
    by_cases hv0 : v0 == 0#64
    · -- Taken branch: F0 -> F2 (5 + 5 = 10 instructions)
      have heval : execRegionInsns swInstLayout a 4 (entry a) =
          some (tick swInstLayout a 0x1b (tick swInstLayout a 0x00 (entry a)), 10) := by
        simp [execRegionInsns, advance, tick, fragInsnCount, swInst_atPC_00, swInst_atPC_1b,
          evalCode, NobleNative.step, regOp, entry, shrink, put, arith, requireB, save, branch, effective,
          loadAt, storeAt, evalAluOp, flagsOfSub, evalCond, applyRel32, updateReg, htop, Call.sp,
          hrcx0, hdiAdd, hloc8, hloc1, hld, hv0, hsign16, hsp8sub, hsp24, hsp24back, hspBack0, a,
          -BitVec.toNat_sub, -BitVec.toNat_add]
      refine ⟨_, 10, by decide, heval, ?_⟩
      have hwr : (writeBytes 0 v0 1 a.heap0)[0]? = some (some v0.toNat.toUInt8) := by
        simpa [BitVec.ushiftRight_zero] using writeBytes_get_written 0 v0 1 a.heap0 0 (by decide) (by omega)
      simp [tick, swInst_atPC_00, swInst_atPC_1b, evalCode, NobleNative.step, regOp, entry, shrink,
        put, arith, requireB, save, branch, effective, loadAt, storeAt, evalAluOp, flagsOfSub, evalCond,
        applyRel32, updateReg, htop, Call.sp, hrcx0, hdiAdd, hloc8, hloc1, hld, hv0, hsign16, hsp8sub,
        hsp24, hsp24back, hspBack0, expected, swInstSpec, callerVisibleMem, hwr, a,
        -BitVec.toNat_sub, -BitVec.toNat_add]
    · -- Fallthrough branch: F0 -> F1 -> F2 (5 + 2 + 5 = 12 instructions)
      have hne : (v0 == 0#64) = false := by cases h : (v0 == 0#64) <;> simp_all
      have heval : execRegionInsns swInstLayout a 4 (entry a) =
          some (tick swInstLayout a 0x1b (tick swInstLayout a 0x15 (tick swInstLayout a 0x00 (entry a))), 12) := by
        simp [execRegionInsns, advance, tick, fragInsnCount, swInst_atPC_00, swInst_atPC_15, swInst_atPC_1b,
          evalCode, NobleNative.step, regOp, entry, shrink, put, arith, requireB, save, effective,
          loadAt, storeAt, evalAluOp, flagsOfSub, evalCond, updateReg, htop, Call.sp,
          hrcx0, hdiAdd, hloc8, hloc1, hld, hne, hsign16, hsp8sub, hsp24, hsp24back, hspBack0, a,
          -BitVec.toNat_sub, -BitVec.toNat_add]
      refine ⟨_, 12, by decide, heval, ?_⟩
      have hwr : (writeBytes 0 (v0 + 1#64) 1 a.heap0)[0]? = some (some (v0 + 1#64).toNat.toUInt8) := by
        simpa [BitVec.ushiftRight_zero] using writeBytes_get_written 0 (v0 + 1#64) 1 a.heap0 0 (by decide) (by omega)
      simp [tick, swInst_atPC_00, swInst_atPC_15, swInst_atPC_1b, evalCode, NobleNative.step, regOp,
        entry, shrink, put, arith, requireB, save, effective, loadAt, storeAt, evalAluOp, flagsOfSub,
        evalCond, updateReg, htop, Call.sp, hrcx0, hdiAdd, hvAdd0, hloc8, hloc1, hld,
        hne, hsign16, hsp8sub, hsp24, hsp24back, hspBack0, expected, swInstSpec, callerVisibleMem, hwr, a,
        -BitVec.toNat_sub, -BitVec.toNat_add]
  obtain ⟨u, insns, hinsLe, hexec, hrax, hrbx, hrbp, hr12, hr13, hr14, hr15, hbyte⟩ := hrun
  obtain ⟨_, stFin, htrS, htrB, htrLS, htrLB, _, hhalt, hregs, hraxEq, hrsp, hretPc, hmax, hcv, hframe⟩ :=
    bridge_to_storeworld_transfer (linkEnv := fun _ => none) (callees := []) (havoc := havoc)
      swInst_in_bridge_class.1 hv (by simpa [swInstLayout, Layout.frame, Layout.top, Layout.pushes] using hlim)
      hcm (fun _ h => by cases h) hexec
  exact ⟨insns, stFin, hinsLe, htrS, htrB, htrLS, htrLB, hhalt,
    hraxEq.trans hrax,
    (congrFun hregs .rbx).trans hrbx, (congrFun hregs .rbp).trans hrbp,
    (congrFun hregs .r12).trans hr12, (congrFun hregs .r13).trans hr13,
    (congrFun hregs .r14).trans hr14, (congrFun hregs .r15).trans hr15,
    hrsp, hretPc, hmax, hcv (regs .rdi) _ hbyte, hframe⟩

/-! ============================================================================
    SECTION 3: MODEL 4 — `NobleRegionMachine -> X86_64CallLinkSem`
    (Concrete Call-Link State & Callee-Table Correspondence)
    ============================================================================ -/

/-- **Callee-Table Correspondence (`CalleeTableCorresp`):** connects the abstract `linkEnv`
and concrete `callees : List LinkedCallee` placed inside `image` with well-formed unique
target offsets, exact byte placement (`hasBytesAt`), and `LinkedCalleeEntryFlagsInvariant`. -/
def CalleeTableCorresp (image : List UInt8) (linkEnv : LinkEnv)
    (callees : List LinkedCallee) : Prop :=
  linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true ∧
  (∀ lc ∈ callees,
    linkEnv (BitVec.ofNat 64 lc.targetOff) = some lc.contract ∧
    hasBytesAt image lc.targetOff lc.calleeBytes ∧
    LinkedCalleeEntryFlagsInvariant lc)

/-- **Model 4 Invariant 7 (`ResourceAccInvCL`):** exact native-instruction count `insns` in
BOTH `ExecCallLinkStrictFlags` AND `ExecLinkedBinary`. -/
def ResourceAccInvCL (L : Layout) (a : Call) (image : List UInt8)
    (linkEnv : LinkEnv) (callees : List LinkedCallee) (havoc : Nat → CallerSavedHavoc)
    (s0 : Cpu) (st0 : StrictCallLinkState) : Prop :=
  ∀ f u insns,
    execRegionInsns L a f s0 = some (u, insns) →
    ∃ stFin,
      ExecCallLinkStrictFlags image linkEnv havoc insns st0 stFin ∧
      ExecLinkedBinary image callees havoc insns st0.base stFin.base ∧
      stFin.base.halted = true

/-- **Model 4 State Relation (`BridgeToCallLinkRel`):** synchronized state relation between
`NobleRegionMachine.Cpu` and `X86_64FlagSafety.StrictCallLinkState` for `X86_64CallLinkSem`,
carrying all 7 Step 4 invariants plus concrete callee-table correspondence `CalleeTableCorresp`. -/
structure BridgeToCallLinkRel (L : Layout) (a : Call) (image : List UInt8)
    (linkEnv : LinkEnv) (callees : List LinkedCallee)
    (depthOf allocOf : Nat → Nat) (mem0 : Mem)
    (readable writable : List MemRange) (s : Cpu) (st : StrictCallLinkState) : Prop where
  regsEq      : callLinkRegs st.base = s.r
  pcEq        : s.returned = none → st.base.pc = s.pc
  heapSize    : s.heap.size = total a.regions
  frameOut    : memFramePreserved mem0 st.base.mem writable
  calleeTable : CalleeTableCorresp image linkEnv callees
  invs        : BridgeInvariantsCL L a depthOf allocOf readable writable s st

/-! ### Model 4 Declared Bridged Program Class (`BridgeCallLinkProgramClass`) -/

def instBridgeMatchCL (op : X86_64ScalarSuperoptSem.Inst) (cli : CallLinkInstr) : Bool :=
  clOfBridgeOp op == some cli

def checkFragBridgeCL (image : List UInt8) (pc endPc : Nat) :
    List X86_64ScalarSuperoptSem.Inst → Bool
  | [] => pc == endPc
  | [op] =>
    match decodeCallLinkAt image pc, decodeStoreWorldAt image pc with
    | some (cli, len), some (swi, len') =>
      pc + len == endPc && (swi == .base cli) && (len' == len) &&
      instBridgeMatchCL op cli && swLenMatches (.base cli) len
    | _, _ => false
  | op :: ops =>
    !X86_64ScalarSuperoptSem.transfer op &&
    match decodeCallLinkAt image pc, decodeStoreWorldAt image pc with
    | some (cli, len), some (swi, len') =>
      (swi == .base cli) && (len' == len) &&
      instBridgeMatchCL op cli && swLenMatches (.base cli) len &&
      checkFragBridgeCL image (pc + len) endPc ops
    | _, _ => false

def checkProgramBridgeCL (L : Layout) (image : List UInt8) (depthOf allocOf : Nat → Nat) : Bool :=
  ImageBound L image &&
  (depthOf 0 == 0) &&
  (allocOf 0 == 0) &&
  (program L).all fun b =>
    decide (depthOf b.pc ≤ L.frame) &&
    checkFragBridgeCL image b.pc b.nextPC b.ops &&
    checkFragStackCL L.frame depthOf allocOf b.nextPC (depthOf b.pc) (allocOf b.pc) b.ops

def BridgeCallLinkProgramClass (L : Layout) (image : List UInt8) (depthOf allocOf : Nat → Nat) : Prop :=
  checkProgramBridgeCL L image depthOf allocOf = true

/-- Exact non-call step correspondence: any `StepStoreWorldNonCall` on a `CallLinkInstr` decoded
by `decodeCallLinkAt` IS a `StepCallLink` (for ANY `linkEnv` and `havoc`) AND a `StepLinkedBinary.callerInstr`! -/
private theorem stepSWNonCall_to_stepCL {image : List UInt8} {linkEnv : LinkEnv}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {s0 s1 : CallLinkState} {cli : CallLinkInstr} {len : Nat}
    (hdecCL : decodeCallLinkAt image s0.pc = some (cli, len))
    (hdecSW : decodeStoreWorldAt image s0.pc = some (.base cli, len))
    (hnotCall : ∀ disp, cli ≠ .callRel32 disp)
    (hstep : StepStoreWorldNonCall image s0 s1) :
    StepCallLink image linkEnv havoc s0 s1 ∧
    StepLinkedBinary image callees havoc s0 s1 := by
  have hnc : ∀ disp, decodeCallLinkAt image s0.pc ≠ some (.callRel32 disp, 5) := by
    intro disp heq; rw [hdecCL] at heq; injection heq with hp
    exact hnotCall disp (Prod.mk.inj hp).1
  have hcl : ∀ (le : LinkEnv), StepCallLink image le havoc s0 s1 := by
    intro le
    cases hstep with
    | pushRbx hrun hd hlim => rw [hdecSW] at hd; cases hd; exact .pushRbx hrun hdecCL hlim
    | popRbx hrun hd hs ha hd' => rw [hdecSW] at hd; cases hd; exact .popRbx hrun hdecCL hs ha hd'
    | subRspImm32 hrun hd hlim => rw [hdecSW] at hd; cases hd; exact .subRspImm32 hrun hdecCL hlim
    | addRspImm32 hrun hd ha hd' => rw [hdecSW] at hd; cases hd; exact .addRspImm32 hrun hdecCL ha hd'
    | loadSlot hrun hd hb => rw [hdecSW] at hd; cases hd; exact .loadSlot hrun hdecCL hb
    | storeSlot hrun hd hb => rw [hdecSW] at hd; cases hd; exact .storeSlot hrun hdecCL hb
    | movabsRax hrun hd => rw [hdecSW] at hd; cases hd; exact .movabsRax hrun hdecCL
    | addRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .addRaxRcx hrun hdecCL
    | subRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .subRaxRcx hrun hdecCL
    | imulRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .imulRaxRcx hrun hdecCL
    | andRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .andRaxRcx hrun hdecCL
    | orRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .orRaxRcx hrun hdecCL
    | xorRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .xorRaxRcx hrun hdecCL
    | shlRaxCl hrun hd => rw [hdecSW] at hd; cases hd; exact .shlRaxCl hrun hdecCL
    | shrRaxCl hrun hd => rw [hdecSW] at hd; cases hd; exact .shrRaxCl hrun hdecCL
    | cmpRaxRcx hrun hd => rw [hdecSW] at hd; cases hd; exact .cmpRaxRcx hrun hdecCL
    | seteAl hrun hd => rw [hdecSW] at hd; cases hd; exact .seteAl hrun hdecCL
    | setneAl hrun hd => rw [hdecSW] at hd; cases hd; exact .setneAl hrun hdecCL
    | setbAl hrun hd => rw [hdecSW] at hd; cases hd; exact .setbAl hrun hdecCL
    | setbeAl hrun hd => rw [hdecSW] at hd; cases hd; exact .setbeAl hrun hdecCL
    | setlAl hrun hd => rw [hdecSW] at hd; cases hd; exact .setlAl hrun hdecCL
    | setleAl hrun hd => rw [hdecSW] at hd; cases hd; exact .setleAl hrun hdecCL
    | movzxRaxAl hrun hd => rw [hdecSW] at hd; cases hd; exact .movzxRaxAl hrun hdecCL
    | loadMem hrun hd hauth => rw [hdecSW] at hd; cases hd; exact .loadMem hrun hdecCL hauth
    | storeMem _ hd _ => rw [hdecSW] at hd; cases hd
    | bswap16Ax _ hd => rw [hdecSW] at hd; cases hd
    | bswap32Eax _ hd => rw [hdecSW] at hd; cases hd
    | bswap64Rax _ hd => rw [hdecSW] at hd; cases hd
    | testRaxRax hrun hd => rw [hdecSW] at hd; cases hd; exact .testRaxRax hrun hdecCL
    | jeRel32 hrun hd ht =>
      rw [hdecSW] at hd; cases hd
      refine .jeRel32 hrun hdecCL ?_
      by_cases hzf : s0.flags.zf
      · simp only [hzf, ↓reduceIte] at ht ⊢; exact ht
      · simp only [hzf, Bool.false_eq_true, ↓reduceIte] at ht ⊢; exact Int.ofNat.inj ht.symm
    | jaeRel32 hrun hd ht =>
      rw [hdecSW] at hd; cases hd
      refine .jaeRel32 hrun hdecCL ?_
      by_cases hcf : s0.flags.cf
      · simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht ⊢; exact Int.ofNat.inj ht.symm
      · simp only [hcf, Bool.not_false, ↓reduceIte] at ht ⊢; exact ht
    | jmpRel32 hrun hd ht => rw [hdecSW] at hd; cases hd; exact .jmpRel32 hrun hdecCL ht
    | xorEaxEax hrun hd => rw [hdecSW] at hd; cases hd; exact .xorEaxEax hrun hdecCL
    | incRax hrun hd => rw [hdecSW] at hd; cases hd; exact .incRax hrun hdecCL
    | ret hrun hd h1 h2 h3 => rw [hdecSW] at hd; cases hd; exact .ret hrun hdecCL h1 h2 h3
  exact ⟨hcl linkEnv, .callerInstr hnc (hcl (fun _ => none))⟩

private theorem clOfBridgeOp_not_call {op : X86_64ScalarSuperoptSem.Inst} {cli : CallLinkInstr}
    (h : clOfBridgeOp op = some cli) : ∀ disp, cli ≠ .callRel32 disp := by
  intro disp heq; subst heq
  cases op with
  | reg i =>
    cases i <;> simp only [clOfBridgeOp, clOfRegOp] at h <;>
      repeat (first | cases h | (split at h))
  | load _ _ _ => simp only [clOfBridgeOp] at h; split at h <;> cases h
  | loadZ _ _ _ => simp only [clOfBridgeOp] at h; split at h <;> first | cases h | (split at h <;> cases h)
  | _ => simp only [clOfBridgeOp] at h; cases h

private theorem clOfBridgeOp_to_swOfBridgeOp {op : X86_64ScalarSuperoptSem.Inst} {cli : CallLinkInstr}
    (h : clOfBridgeOp op = some cli) :
    swOfBridgeOp op = some (.base cli) := by
  cases op with
  | reg _ => simp only [swOfBridgeOp, clOfBridgeOp] at h ⊢; rw [h]; rfl
  | load _ _ _ | loadZ _ _ _ => simp [swOfBridgeOp, h]
  | _ => simp [clOfBridgeOp] at h

private theorem checkFragBridgeCL_to_SW {image : List UInt8} {endPc : Nat} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (pc : Nat),
      checkFragBridgeCL image pc endPc ops = true →
      checkFragBridgeSW image pc endPc ops = true
  | [], pc, h => h
  | [op], pc, h => by
    simp only [checkFragBridgeCL] at h
    cases hdec : decodeCallLinkAt image pc with
    | none => rw [hdec] at h; cases h
    | some p =>
      rcases p with ⟨cli, len⟩
      cases hdecSW : decodeStoreWorldAt image pc with
      | none => rw [hdec, hdecSW] at h; cases h
      | some p2 =>
        rcases p2 with ⟨swi, len'⟩
        rw [hdec, hdecSW] at h
        simp only [Bool.and_eq_true, beq_iff_eq, instBridgeMatchCL] at h
        obtain ⟨⟨⟨⟨hend, rfl⟩, hlenEq⟩, hcl⟩, hlen⟩ := h
        subst hlenEq
        simp only [checkFragBridgeSW]
        rw [hdecSW]
        simp only [hend, instBridgeMatchSW, clOfBridgeOp_to_swOfBridgeOp hcl, hlen,
          beq_self_eq_true, Bool.and_self]
  | op :: op2 :: rest, pc, h => by
    simp only [checkFragBridgeCL, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hnt, hrest⟩ := h
    cases hdec : decodeCallLinkAt image pc with
    | none => rw [hdec] at hrest; cases hrest
    | some p =>
      rcases p with ⟨cli, len⟩
      cases hdecSW : decodeStoreWorldAt image pc with
      | none => rw [hdec, hdecSW] at hrest; cases hrest
      | some p2 =>
        rcases p2 with ⟨swi, len'⟩
        rw [hdec, hdecSW] at hrest
        simp only [Bool.and_eq_true, instBridgeMatchCL, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨rfl, hlenEq⟩, hcl⟩, hlen⟩, htail⟩ := hrest
        subst hlenEq
        simp only [checkFragBridgeSW, hnt, Bool.not_false, Bool.true_and]
        rw [hdecSW]
        simp only [instBridgeMatchSW, clOfBridgeOp_to_swOfBridgeOp hcl, hlen,
          beq_self_eq_true, Bool.and_self, Bool.true_and]
        exact checkFragBridgeCL_to_SW (op2 :: rest) (pc + len') htail

private theorem bridgeCL_to_SW_class {L : Layout} {image : List UInt8} {depthOf allocOf : Nat → Nat}
    (h : BridgeCallLinkProgramClass L image depthOf allocOf) :
    BridgeStoreWorldProgramClass L image depthOf allocOf := by
  unfold BridgeCallLinkProgramClass checkProgramBridgeCL at h
  unfold BridgeStoreWorldProgramClass checkProgramBridgeSW
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun b hb => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.2 b hb
  exact ⟨⟨h1, checkFragBridgeCL_to_SW b.ops b.pc h2⟩, h3⟩

private theorem midCL_step_ops
    {L : Layout} {a : Call} {image : List UInt8} {linkEnv : LinkEnv}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {endPc : Nat}
    (hct : CalleeTableCorresp image linkEnv callees) :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (curPc depth alloc : Nat)
      (s : Cpu) (st : StrictCallLinkState),
      MidStateRelCL L a mem0 readable writable endPc curPc depth alloc s st →
      checkFragBridgeCL image curPc endPc ops = true →
      checkFragStackCL L.frame depthOf allocOf endPc depth alloc ops = true →
      (ops.foldl (NobleNative.step L a) s).ok = true →
      ∃ st',
        ExecCallLinkStrictFlags image linkEnv havoc ops.length st st' ∧
        ExecLinkedBinary image callees havoc ops.length st.base st'.base ∧
        BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable
          (ops.foldl (NobleNative.step L a) s) st'
  | [], curPc, depth, alloc, s, st, hmid, hcb, hstk, _ => by
    simp only [checkFragBridgeCL, beq_iff_eq] at hcb
    simp only [checkFragStackCL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    have hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
      rw [← hmid.memPerm.1, ← hmid.memPerm.2.1]; exact hmid.disj
    refine ⟨st, .zero st, .zero st.base, {
      regsEq := hmid.regsEq
      pcEq := fun _ => by dsimp only [List.foldl]; rw [hmid.tgtPc, hmid.srcPc, hcb]
      heapSize := hmid.heapSize, frameOut := hmid.frameOut, calleeTable := hct
      invs := {
        flagLiveness := hmid.flags, memPerm := hmid.memPerm, initRead := hmid.initRead
        stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.limGe, hmid.rsp0Eq,
          hmid.rdEq.trans hmid.memPerm.1, hmid.wrEq.trans hmid.memPerm.2.1,
          hdisjS, hmid.maxLe, hmid.depthInv,
          fun _ => ⟨by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.1.2]; exact hmid.depthEq,
            by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.2]; exact hmid.allocEq,
            by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
        retCont := ⟨by dsimp only [List.foldl]; rw [hmid.live, hmid.notHalt]; rfl, hmid.retPcEq,
          fun _ h => by dsimp only [List.foldl] at h; rw [hmid.live] at h; cases h⟩
        fault := hmid.ok
      }
    }⟩
  | [op], curPc, depth, alloc, s, st, hmid, hcb, hstk, hok => by
    simp only [checkFragBridgeCL] at hcb
    cases hdec : decodeCallLinkAt image curPc with
    | none => rw [hdec] at hcb; cases hcb
    | some p =>
      rcases p with ⟨cli, len⟩
      cases hdecSW : decodeStoreWorldAt image curPc with
      | none => rw [hdec, hdecSW] at hcb; cases hcb
      | some p2 =>
        rcases p2 with ⟨swi, len'⟩
        rw [hdec, hdecSW] at hcb
        simp only [Bool.and_eq_true, beq_iff_eq, instBridgeMatchCL] at hcb
        obtain ⟨⟨⟨⟨hend, rfl⟩, hlenEq⟩, hcl⟩, hlen⟩ := hcb
        subst hlenEq
        have hswMatch : instBridgeMatchSW op (.base cli) len' = true := by
          simp [instBridgeMatchSW, clOfBridgeOp_to_swOfBridgeOp hcl, hlen]
        obtain ⟨st', hstSW, hrelSW⟩ := midSW_step_last hmid hdecSW hend hswMatch hstk hok
        have hdecCL' : decodeCallLinkAt image st.base.pc = some (cli, len') := by
          rw [hmid.tgtPc]; exact hdec
        have hdecSW_eq : decodeStoreWorldAt image st.base.pc = some (.base cli, len') := by
          rw [hmid.tgtPc]; exact hdecSW
        match hstSW with
        | .step hdecSW' hflUse hstepSW hflNext =>
          rw [hdecSW_eq] at hdecSW'
          injection hdecSW' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          obtain ⟨hstCL, hstLB⟩ := stepSWNonCall_to_stepCL (linkEnv := linkEnv) (callees := callees)
            (havoc := havoc) hdecCL' hdecSW_eq (clOfBridgeOp_not_call hcl) hstepSW
          have hstStrictCL : StepCallLinkStrictFlags image linkEnv havoc st st' :=
            .step hdecCL' hflUse hstCL hflNext
          exact ⟨st', .step hstStrictCL (.zero st'), .step hstLB (.zero st'.base), {
            regsEq := hrelSW.regsEq, pcEq := hrelSW.pcEq, heapSize := hrelSW.heapSize
            frameOut := hrelSW.frameOut, calleeTable := hct, invs := hrelSW.invs
          }⟩
  | op :: op2 :: rest, curPc, depth, alloc, s, st, hmid, hcb, hstk, hok => by
    simp only [checkFragBridgeCL, Bool.and_eq_true, Bool.not_eq_true'] at hcb
    obtain ⟨hnt, hcb⟩ := hcb
    cases hdec : decodeCallLinkAt image curPc with
    | none => rw [hdec] at hcb; cases hcb
    | some p =>
      rcases p with ⟨cli, len⟩
      cases hdecSW : decodeStoreWorldAt image curPc with
      | none => rw [hdec, hdecSW] at hcb; cases hcb
      | some p2 =>
        rcases p2 with ⟨swi, len'⟩
        rw [hdec, hdecSW] at hcb
        simp only [Bool.and_eq_true, instBridgeMatchCL, beq_iff_eq] at hcb
        obtain ⟨⟨⟨⟨rfl, hlenEq⟩, hcl⟩, hlen⟩, hcbRest⟩ := hcb
        subst hlenEq
        simp only [checkFragStackCL] at hstk
        cases hds : clStackStep L.frame depth alloc op with
        | none => simp [hds] at hstk
        | some da =>
          rcases da with ⟨depth', alloc'⟩
          simp only [hds, Bool.and_eq_true, decide_eq_true_eq] at hstk
          obtain ⟨hd'le, hstkRest⟩ := hstk
          have hok1 : (NobleNative.step L a s op).ok = true :=
            foldl_step_ok_imp_m (op2 :: rest) (NobleNative.step L a s op) hok
          obtain ⟨st1, hstSW1, hmid1⟩ := midSW_step_nonTransfer hmid hnt
            hdecSW (clOfBridgeOp_to_swOfBridgeOp hcl) hlen hds hd'le hok1
          have hdecCL' : decodeCallLinkAt image st.base.pc = some (cli, len') := by
            rw [hmid.tgtPc]; exact hdec
          have hdecSW_eq : decodeStoreWorldAt image st.base.pc = some (.base cli, len') := by
            rw [hmid.tgtPc]; exact hdecSW
          match hstSW1 with
          | .step hdecSW' hflUse hstepSW hflNext =>
            rw [hdecSW_eq] at hdecSW'
            injection hdecSW' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            obtain ⟨hstCL1, hstLB1⟩ := stepSWNonCall_to_stepCL (linkEnv := linkEnv) (callees := callees)
              (havoc := havoc) hdecCL' hdecSW_eq (clOfBridgeOp_not_call hcl) hstepSW
            have hstStrictCL1 : StepCallLinkStrictFlags image linkEnv havoc st st1 :=
              .step hdecCL' hflUse hstCL1 hflNext
            obtain ⟨stFin, hex1, hex2, hrelFin⟩ :=
              midCL_step_ops hct (op2 :: rest) (curPc + len') depth' alloc' (NobleNative.step L a s op) st1
                hmid1 hcbRest hstkRest hok
            exact ⟨stFin, .step hstStrictCL1 hex1, .step hstLB1 hex2, hrelFin⟩

private theorem compact_preserves_cl
    {L : Layout} {a : Call} {image : List UInt8} {linkEnv : LinkEnv}
    {callees : List LinkedCallee} {depthOf allocOf : Nat → Nat} {mem0 : Mem}
    {readable writable : List MemRange} {t : Cpu} {st : StrictCallLinkState}
    (hrel : BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable t st) :
    BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable (compact L t) st := by
  have hsw : BridgeToStoreWorldRel L a depthOf allocOf mem0 readable writable (compact L t) st :=
    compact_preserves_sw ⟨hrel.regsEq, hrel.pcEq, hrel.heapSize, hrel.frameOut, hrel.invs⟩
  exact ⟨hsw.regsEq, hsw.pcEq, hsw.heapSize, hsw.frameOut, hrel.calleeTable, hsw.invs⟩

/-- **Model 4 Entry Theorem (`bridge_to_calllink_entry`):** establishes `BridgeToCallLinkRel`
(all 7 Step 4 invariants + `CalleeTableCorresp`) at entry for arbitrary `a.stackMem0 : Mem`
and `mem0 : Mem`. -/
theorem bridge_to_calllink_entry {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {stackLimit : Nat}
    (hprog : BridgeCallLinkProgramClass L image depthOf allocOf)
    (hv : valid L a = true)
    (hlim : L.frame ≤ stackLimit)
    (hcm : CallMem a mem0)
    (hct : CalleeTableCorresp image linkEnv callees) :
    BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0
      (regionsReadable a.regions) (regionsWritable a.regions)
      (entry a) (mkCallLinkEntryState a mem0 stackLimit) := by
  have hsw := bridge_to_storeworld_entry (bridgeCL_to_SW_class hprog) hv hlim hcm
  exact ⟨hsw.regsEq, hsw.pcEq, hsw.heapSize, hsw.frameOut, hct, hsw.invs⟩

/-- **Model 4 Step Theorem (`bridge_to_calllink_step`):** every committed `NobleRegionMachine.advance`
step preserves `BridgeToCallLinkRel` and executes exactly `fragInsnCount L s.pc` steps in BOTH
`ExecCallLinkStrictFlags` AND `ExecLinkedBinary`. -/
theorem bridge_to_calllink_step {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    {s s' : Cpu} {st : StrictCallLinkState}
    (hprog : BridgeCallLinkProgramClass L image depthOf allocOf)
    (hrel : BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable s st)
    (hadv : advance L a s = some s') :
    ∃ st',
      ExecCallLinkStrictFlags image linkEnv havoc (fragInsnCount L s.pc) st st' ∧
      ExecLinkedBinary image callees havoc (fragInsnCount L s.pc) st.base st'.base ∧
      BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable s' st' := by
  have hlive : s.returned = none := advance_live hadv
  have htickEq : s' = tick L a s.pc s := advance_eq rfl hadv
  have hok' : s'.ok = true := by
    simp only [advance] at hadv
    split at hadv
    · rename_i hc; cases hadv; exact (Bool.and_eq_true_iff.mp hc).2
    · cases hadv
  unfold tick at htickEq
  cases hat : atPC L s.pc with
  | none => simp only [hat] at htickEq; subst htickEq; cases hok'
  | some b =>
    simp only [hat] at htickEq
    have hbMem : b ∈ program L := List.mem_of_find?_eq_some hat
    have hbPc : b.pc = s.pc := by
      have h := List.find?_some (l := program L) (p := fun c => c.pc == s.pc) (by unfold atPC at hat; exact hat)
      exact beq_iff_eq.mp h
    unfold BridgeCallLinkProgramClass checkProgramBridgeCL at hprog
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hprog
    obtain ⟨⟨hdle, hcb⟩, hstk⟩ := hprog.2 b hbMem
    have hnotHalt : st.base.halted = false := by
      have h := hrel.invs.retCont.1; rw [hlive] at h; exact h.symm
    obtain ⟨hfr, halign, hsp8, hlimGe, hrsp0, hrdS, hwrS, hdisjS, hmaxLe, hdepthInv, hliveStk⟩ :=
      hrel.invs.stackRep
    obtain ⟨hdEq, halEq, _, hrspEq⟩ := hliveStk hlive
    have hdisjRW : StackMemDisjoint a.sp L.frame readable writable := by
      rw [hrel.invs.memPerm.1, hrel.invs.memPerm.2.1]; exact hdisjS
    have hmid0 : MidStateRelCL L a mem0 readable writable b.nextPC b.pc (depthOf b.pc) (allocOf b.pc)
        { s with pc := b.nextPC } st := {
      regsEq := hrel.regsEq, srcPc := rfl, tgtPc := by rw [hbPc]; exact hrel.pcEq hlive
      live := hlive, notHalt := hnotHalt, ok := hrel.invs.fault, heapSize := hrel.heapSize
      flags := hrel.invs.flagLiveness, memPerm := hrel.invs.memPerm, initRead := hrel.invs.initRead
      frameLe := hfr, spAlign := halign, spFit := hsp8, limGe := hlimGe, rsp0Eq := hrsp0
      rdEq := hrdS.trans hrel.invs.memPerm.1.symm
      wrEq := hwrS.trans hrel.invs.memPerm.2.1.symm
      disj := hdisjRW, maxLe := hmaxLe, depthInv := hdepthInv
      depthEq := by rw [hbPc]; exact hdEq
      allocEq := by rw [hbPc]; exact halEq
      depthLe := hdle
      rspEq := by rw [hbPc, ← hdEq]; exact hrspEq
      retPcEq := hrel.invs.retCont.2.1
      frameOut := hrel.frameOut
    }
    have hokEval : (evalCode L a b s).ok = true := by
      rw [htickEq] at hok'
      unfold shrink at hok'
      split at hok'
      · rwa [compact_ok] at hok'
      · exact hok'
    obtain ⟨st', hex1, hex2, hrelEval⟩ := midCL_step_ops hrel.calleeTable b.ops b.pc
      (depthOf b.pc) (allocOf b.pc) { s with pc := b.nextPC } st hmid0 hcb hstk hokEval
    have hcount : fragInsnCount L s.pc = b.ops.length := by unfold fragInsnCount; rw [hat]
    rw [hcount]
    refine ⟨st', hex1, hex2, ?_⟩
    rw [htickEq]
    unfold shrink
    split
    · exact compact_preserves_cl hrelEval
    · exact hrelEval

private theorem execCLStrict_trans {image linkEnv havoc n1 n2 s0 s1 s2}
    (h1 : ExecCallLinkStrictFlags image linkEnv havoc n1 s0 s1)
    (h2 : ExecCallLinkStrictFlags image linkEnv havoc n2 s1 s2) :
    ExecCallLinkStrictFlags image linkEnv havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hs _ ih =>
    have := ExecCallLinkStrictFlags.step hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem execLinkedBinary_trans {image callees havoc n1 n2 s0 s1 s2}
    (h1 : ExecLinkedBinary image callees havoc n1 s0 s1)
    (h2 : ExecLinkedBinary image callees havoc n2 s1 s2) :
    ExecLinkedBinary image callees havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hs _ ih =>
    have := ExecLinkedBinary.step hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem bridge_to_calllink_sim {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange}
    (hprog : BridgeCallLinkProgramClass L image depthOf allocOf) :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat} {st : StrictCallLinkState},
      BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable s st →
      execRegionInsns L a f s = some (u, insns) →
      ∃ stFin,
        ExecCallLinkStrictFlags image linkEnv havoc insns st stFin ∧
        ExecLinkedBinary image callees havoc insns st.base stFin.base ∧
        BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable u stFin ∧
        stFin.base.halted = true
  | 0, s, u, insns, st, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret; cases hex
      exact ⟨st, .zero st, .zero st.base, hrel, hrel.invs.retCont.1.symm.trans hret⟩
    · cases hex
  | f + 1, s, u, insns, st, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret; cases hex
      exact ⟨st, .zero st, .zero st.base, hrel, hrel.invs.retCont.1.symm.trans hret⟩
    · cases hadv : advance L a s with
      | none => simp [hadv] at hex
      | some t =>
        simp only [hadv] at hex
        cases hrest : execRegionInsns L a f t with
        | none => simp [hrest] at hex
        | some p =>
          rcases p with ⟨u', insns'⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          obtain ⟨st1, hex1a, hex1b, hrel1⟩ := bridge_to_calllink_step hprog hrel hadv
          obtain ⟨stFin, hex2a, hex2b, hrelFin, hhalt⟩ := bridge_to_calllink_sim hprog hrel1 hrest
          exact ⟨stFin, execCLStrict_trans hex1a hex2a, execLinkedBinary_trans hex1b hex2b, hrelFin, hhalt⟩

/-- **Model 4 Transfer Theorem (`bridge_to_calllink_transfer`):** transfers ANY `NobleRegionMachine`
run in `BridgeCallLinkProgramClass` to `ExecCallLinkStrictFlags`, `ExecCallLink`, AND
`ExecLinkedBinary` with concrete callee-table correspondence `CalleeTableCorresp`! -/
theorem bridge_to_calllink_transfer {L : Layout} {a : Call} {image : List UInt8}
    {linkEnv : LinkEnv} {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {depthOf allocOf : Nat → Nat} {mem0 : Mem} {stackLimit : Nat}
    {f : Nat} {u : Cpu} {insns : Nat}
    (hprog : BridgeCallLinkProgramClass L image depthOf allocOf)
    (hv : valid L a = true)
    (hlim : L.frame ≤ stackLimit)
    (hcm : CallMem a mem0)
    (hct : CalleeTableCorresp image linkEnv callees)
    (hex : execRegionInsns L a f (entry a) = some (u, insns)) :
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let st0 := mkCallLinkEntryState a mem0 stackLimit
    ResourceAccInvCL L a image linkEnv callees havoc (entry a) st0 ∧
    ∃ stFin,
      ExecCallLinkStrictFlags image linkEnv havoc insns st0 stFin ∧
      ExecCallLink image linkEnv havoc insns st0.base stFin.base ∧
      ExecLinkedBinary image callees havoc insns st0.base stFin.base ∧
      BridgeToCallLinkRel L a image linkEnv callees depthOf allocOf mem0 readable writable u stFin ∧
      stFin.base.halted = true ∧
      callLinkRegs stFin.base = u.r ∧
      stFin.base.rax = u.r .rax ∧
      stFin.base.rsp = a.sp + 8#64 ∧
      stFin.base.retPc = readMem64Le a.stackMem0 a.sp ∧
      stFin.base.maxStackUsed ≤ L.frame ∧
      (∀ p b, callerVisibleMem a u.heap p = some b → stFin.base.mem p = b) ∧
      memFramePreserved mem0 stFin.base.mem writable := by
  intro readable writable st0
  have hrel0 := bridge_to_calllink_entry hprog hv hlim hcm hct
  have hresAcc : ResourceAccInvCL L a image linkEnv callees havoc (entry a) st0 := by
    intro f' u' insns' hex'
    obtain ⟨stF, htrA, htrB, _, hhF⟩ := bridge_to_calllink_sim hprog hrel0 hex'
    exact ⟨stF, htrA, htrB, hhF⟩
  obtain ⟨stFin, htrStrict, htrLB, hrelFin, hhalt⟩ := bridge_to_calllink_sim hprog hrel0 hex
  have htrBase : ExecCallLink image linkEnv havoc insns st0.base stFin.base :=
    execCallLinkStrictFlags_to_exec htrStrict
  have huRet : ∃ rv, u.returned = some rv := by
    have hs := hrelFin.invs.retCont.1; rw [hhalt] at hs
    cases hr : u.returned with
    | none => rw [hr] at hs; cases hs
    | some rv => exact ⟨rv, rfl⟩
  obtain ⟨rv, hrv⟩ := huRet
  obtain ⟨_, hrspFin, _, _, _⟩ := hrelFin.invs.retCont.2.2 rv hrv
  exact ⟨hresAcc, stFin, htrStrict, htrBase, htrLB, hrelFin, hhalt,
    hrelFin.regsEq, congrFun hrelFin.regsEq .rax, hrspFin, hrelFin.invs.retCont.2.1,
    hrelFin.invs.stackRep.2.2.2.2.2.2.2.2.1, hrelFin.invs.initRead.1, hrelFin.frameOut⟩

/-! ### Model 4 Concrete Instance (`bridge_calllink_inst`): Promoted Callee + Concrete Linked Caller -/

/-- Concrete `NobleRegionMachine` leaf callee (`clCalleeLayout`, 11 B, 4 instructions, `frame = 0`):
`mov rax, [rdi + rcx]; add rax, rcx; inc rax; ret`. -/
def clCalleeF0 : Fragment := ⟨0x00,
  [0x48, 0x8b, 0x04, 0x0f] ++  -- mov rax, [rdi + rcx] (4 B)
  [0x48, 0x01, 0xc8] ++        -- add rax, rcx (3 B)
  [0x48, 0xff, 0xc0] ++        -- inc rax (3 B)
  [0xc3]⟩                      -- ret (1 B)

def clCalleeLayout : Layout := ⟨[clCalleeF0], [], 0⟩
def clCalleeBytes : List UInt8 := imageBytes clCalleeLayout.image

theorem clCallee_in_bridge_class :
    BridgeCallLinkProgramClass clCalleeLayout clCalleeBytes (fun _ => 0) (fun _ => 0) ∧
    checkImageFlagLivenessB clCalleeLayout = true := by
  exact ⟨by unfold BridgeCallLinkProgramClass; decide +kernel, by decide +kernel⟩

private theorem clCallee_atPC_00 : atPC clCalleeLayout 0x00 = some ⟨0x00, 11, [
    .load false .rax ⟨.rdi, some .rcx, 0#64⟩,
    .reg (.aluRR .add .rax .rcx),
    .reg (.incReg .rax),
    .reg .ret]⟩ := rfl

/-- Construct the 8-byte read-only `NobleRegionMachine.Call` for `clCalleeLayout` from a `MemAbiInitState`. -/
def clCalleeRegionCall (init : MemAbiInitState) : Call :=
  let addr := init.rdi + init.rcx
  let bytes8 : Array (Option UInt8) :=
    #[some (init.mem0 addr), some (init.mem0 (addr + 1#64)),
      some (init.mem0 (addr + 2#64)), some (init.mem0 (addr + 3#64)),
      some (init.mem0 (addr + 4#64)), some (init.mem0 (addr + 5#64)),
      some (init.mem0 (addr + 6#64)), some (init.mem0 (addr + 7#64))]
  ⟨memAbiInitToRegs init, writeMem64Le init.mem0 init.rsp0 init.retAddr,
    [⟨addr, 8, false⟩], bytes8⟩

/-- Concrete byte-checked executor for `clCalleeLayout` on `NobleRegionMachine` (strictly binds
`bytes == clCalleeBytes` and is completely independent of caller flags `zf0/sf0/of0/cf0`,
establishing `LinkedCalleeEntryFlagsInvariant` honestly!). -/
def execClBridgedCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  if bytes == clCalleeBytes then
    if fuel < 4 then none
    else
      let a := clCalleeRegionCall init
      match execRegionInsns clCalleeLayout a 2 (entry a) with
      | none => none
      | some (u, insns) =>
        if insns ≤ fuel then
          match u.returned with
          | none => none
          | some rv =>
            some {
              rax := u.r .rax, rbx := u.r .rbx, rbp := u.r .rbp,
              r12 := u.r .r12, r13 := u.r .r13, r14 := u.r .r14, r15 := u.r .r15,
              rsp := u.r .rsp, retPc := rv,
              flags := { zf := none, sf := none, of := none, cf := none },
              mem := init.mem0
            }
        else none
  else none

def peakStackClBridgedCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  if bytes == clCalleeBytes then
    if fuel < 4 then none
    else
      let a := clCalleeRegionCall init
      match execRegionInsns clCalleeLayout a 2 (entry a) with
      | none => none
      | some (_, insns) => if insns ≤ fuel then some 0 else none
  else none

/-- Callee contract for `clCalleeLayout`: reads `[rdi + rcx]`, returns `readU64 mem (rdi + rcx) + rcx + 1`,
preserves memory unchanged, exact step bound `4`, `calleeStackBytes = 0`. -/
def clCalleeContract : CalleeContract where
  fnHash           := "bridge_cl_load_add_inc"
  arity            := 4
  precond          := fun a0 _ _ a3 _ readable _ =>
    inAnyRangeSpanB (a0 + a3) 8 readable = true ∧ (a0 + a3).toNat + 8 ≤ 2 ^ 64
  specRet          := fun a0 _ _ a3 m => readU64 m (a0 + a3) + a3 + 1#64
  specMem          := fun _ _ _ _ m => m
  calleeStackBytes := 0
  calleeFuel       := fun _ => 4
  calleeStepBound  := fun _ _ _ _ _ => 4
  arity_ok         := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 _ _ h3
    rw [h0 (by decide), h3 (by decide)]
    exact ⟨Iff.rfl, rfl, rfl⟩

private theorem clCallee_exec_lemma (init : MemAbiInitState)
    (_hfit : (init.rdi + init.rcx).toNat + 8 ≤ 2 ^ 64) :
    let a := clCalleeRegionCall init
    execRegionInsns clCalleeLayout a 2 (entry a) = some (tick clCalleeLayout a 0x00 (entry a), 4) ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .rax = readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 1#64 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .rbx = init.rbx0 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .rbp = init.rbp0 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .r12 = init.r12_0 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .r13 = init.r13_0 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .r14 = init.r14_0 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .r15 = init.r15_0 ∧
    (tick clCalleeLayout a 0x00 (entry a)).r .rsp = init.rsp0 + 8#64 ∧
    (tick clCalleeLayout a 0x00 (entry a)).returned = some init.retAddr := by
  intro a
  have hloc : locate a.regions 0 (init.rdi + init.rcx).toNat 8 = some (0, false) := by
    simp [a, clCalleeRegionCall, locate]
  have hld : loadBytes a.heap0 0 8 = some (readU64 init.mem0 (init.rdi + init.rcx)) := by
    have h8 : ∀ k, k < 8 → a.heap0[0 + k]? = some (some (init.mem0 ((init.rdi + init.rcx) + w k))) := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [a, clCalleeRegionCall, w]
    rw [loadBytes_eight h8, ← readU64_bytes]
  have hret : readMem64Le (writeMem64Le init.mem0 init.rsp0 init.retAddr) init.rsp0 = init.retAddr :=
    readMem64Le_writeMem64Le_eq init.mem0 init.rsp0 init.retAddr
  have hregs : a.regs = memAbiInitToRegs init := rfl
  have hstk : a.stackMem0 = writeMem64Le init.mem0 init.rsp0 init.retAddr := rfl
  constructor
  · simp [execRegionInsns, advance, tick, fragInsnCount, clCallee_atPC_00, evalCode,
      NobleNative.step, regOp, entry, shrink, put, arith, requireB, effective, loadAt,
      evalAluOp, updateReg, Call.sp, hregs, hstk, memAbiInitToRegs, hloc, hld,
      -BitVec.toNat_add]
  · simp [tick, clCallee_atPC_00, evalCode, NobleNative.step, regOp, entry, shrink,
      put, arith, requireB, effective, loadAt, evalAluOp, updateReg, Call.sp, hregs, hstk,
      memAbiInitToRegs, hloc, hld, hret, -BitVec.toNat_add]

/-- Concrete caller bytes (23 B, 7 instructions):
- `0x00`: `push rbx` (1 B) — aligns `rsp` to 16 B (`% 16 = 0`)
- `0x01`: `sub rsp, 16` (7 B) — allocates 16 B caller frame (keeps `rsp % 16 = 0`)
- `0x08`: `call +10` (5 B, `nextPc = 0x0d = 13`, target = `13 + 10 = 23 = 0x17`)
- `0x0d`: `inc rax` (3 B) — adds 1 to callee's return value (independent of caller-saved havoc!)
- `0x10`: `add rsp, 16` (7 B)
- `0x17`? Wait: `0x00(1) + 7 = 8; 8 + 5 = 13; 13 + 3 = 16; 16 + 7 = 23; 23 + 1 = 24; 24 + 1 = 25`!
So caller length = 25 B, callee placed at `targetOff = 25`, `call +12` (`13 + 12 = 25`)! -/
def clCallerBytes : List UInt8 :=
  [0x53] ++                               -- 0x00..0x01: push rbx (1 B)
  [0x48, 0x81, 0xec, 16, 0, 0, 0] ++      -- 0x01..0x08: sub rsp, 16 (7 B)
  [0xe8, 12, 0, 0, 0] ++                  -- 0x08..0x0d: call +12 -> 13 + 12 = 25 (5 B)
  [0x48, 0xff, 0xc0] ++                   -- 0x0d..0x10: inc rax (3 B)
  [0x48, 0x81, 0xc4, 16, 0, 0, 0] ++      -- 0x10..0x17: add rsp, 16 (7 B)
  [0x5b] ++                               -- 0x17..0x18: pop rbx (1 B)
  [0xc3]                                  -- 0x18..0x19: ret (1 B) (total 25 B)

/-- Contiguous linked x86-64 image: concrete `CallLink` caller (`0..25`) ++ bridge-verified
`NobleRegionMachine` callee (`25..36`). -/
def clLinkedImage : List UInt8 := clCallerBytes ++ clCalleeBytes

/-- Concrete `X86_64CallLinkSem.LinkedCallee` record for `clCalleeLayout` placed at `targetOff = 25`. -/
def clPlacedCallee : LinkedCallee where
  targetOff   := 25
  contract    := clCalleeContract
  calleeBytes := clCalleeBytes
  execFn      := execClBridgedCallee
  peakStackFn := peakStackClBridgedCallee
  sound       := by
    intro init writable _ hpre
    have hcl := clCallee_exec_lemma init hpre.2
    let post : MemAbiPostState :=
      { rax := readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 1#64,
        rbx := init.rbx0, rbp := init.rbp0,
        r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
        rsp := init.rsp0 + 8#64, retPc := init.retAddr,
        flags := { zf := none, sf := none, of := none, cf := none },
        mem := init.mem0 }
    refine ⟨4, post, ?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execClBridgedCallee, post, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1,
      hcl.2.2.2.2.2.1, hcl.2.2.2.2.2.2.1, hcl.2.2.2.2.2.2.2.1, hcl.2.2.2.2.2.2.2.2.1,
      hcl.2.2.2.2.2.2.2.2.2]

/-- The placed callee satisfies `CalleeResourceSound`, `CalleeFramePreserving`,
`LinkedCalleeEntryFlagsInvariant`, `CalleeTableCorresp`, AND its standalone execution is directly
certified by `bridge_to_calllink_transfer`! -/
theorem clPlacedCallee_bridge_certified :
    CalleeResourceSound execClBridgedCallee peakStackClBridgedCallee clCalleeBytes clCalleeContract ∧
    CalleeFramePreserving clCalleeContract ∧
    CalleeTableCorresp clLinkedImage (mkLinkEnv [clPlacedCallee.toLinkEntry]) [clPlacedCallee] ∧
    (∀ (init : MemAbiInitState) (havoc : Nat → CallerSavedHavoc),
      valid clCalleeLayout (clCalleeRegionCall init) = true →
      let a := clCalleeRegionCall init
      let st0 := mkCallLinkEntryState a init.mem0 0
      ∃ stFin,
        ExecCallLinkStrictFlags clCalleeBytes (fun _ => none) havoc 4 st0 stFin ∧
        ExecCallLink clCalleeBytes (fun _ => none) havoc 4 st0.base stFin.base ∧
        ExecLinkedBinary clCalleeBytes [] havoc 4 st0.base stFin.base ∧
        stFin.base.halted = true ∧
        stFin.base.rax = readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 1#64 ∧
        stFin.base.rsp = init.rsp0 + 8#64 ∧
        stFin.base.retPc = init.retAddr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init writable _ hpre
    have hcl := clCallee_exec_lemma init hpre.2
    let post : MemAbiPostState :=
      { rax := readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 1#64,
        rbx := init.rbx0, rbp := init.rbp0,
        r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
        rsp := init.rsp0 + 8#64, retPc := init.retAddr,
        flags := { zf := none, sf := none, of := none, cf := none },
        mem := init.mem0 }
    refine ⟨4, 0, post, Nat.le_refl 4, Nat.le_refl 0, ?_, ?_,
      rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [execClBridgedCallee, post, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1,
        hcl.2.2.2.2.2.1, hcl.2.2.2.2.2.2.1, hcl.2.2.2.2.2.2.2.1, hcl.2.2.2.2.2.2.2.2.1,
        hcl.2.2.2.2.2.2.2.2.2]
    · simp [peakStackClBridgedCallee, hcl.1]
  · intro _ _ _ _ _ _ _ _ _ _; rfl
  · refine ⟨by decide, fun lc hlc => ?_⟩
    simp only [List.mem_singleton] at hlc; subst hlc
    refine ⟨?_, ?_, fun _ _ _ _ => rfl⟩
    · exact mkLinkEnv_getElem (table := [clPlacedCallee.toLinkEntry]) (idx := 0) (by decide) rfl
    · unfold hasBytesAt clLinkedImage; decide
  · intro init havoc hv a st0
    have hfit : (init.rdi + init.rcx).toNat + 8 ≤ 2 ^ 64 :=
      (valid_region_bounds hv ⟨init.rdi + init.rcx, 8, false⟩ (List.mem_cons_self ..)).1
    have hcm : CallMem a init.mem0 := by
      intro p o wr b hloc hget
      simp only [a, clCalleeRegionCall, locate] at hloc
      split at hloc
      · rename_i hin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        simp only [Option.some.injEq, Prod.mk.injEq] at hloc
        obtain ⟨rfl, rfl⟩ := hloc
        have hk : p - (init.rdi + init.rcx).toNat < 8 := by omega
        have hpEq : w p = (init.rdi + init.rcx) + w (p - (init.rdi + init.rcx).toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [w_toNat p (by omega), toNat_add_w (by omega)]
          omega
        have hkCases : p - (init.rdi + init.rcx).toNat = 0 ∨ p - (init.rdi + init.rcx).toNat = 1 ∨
            p - (init.rdi + init.rcx).toNat = 2 ∨ p - (init.rdi + init.rcx).toNat = 3 ∨
            p - (init.rdi + init.rcx).toNat = 4 ∨ p - (init.rdi + init.rcx).toNat = 5 ∨
            p - (init.rdi + init.rcx).toNat = 6 ∨ p - (init.rdi + init.rcx).toNat = 7 := by omega
        rw [hpEq]
        rcases hkCases with h | h | h | h | h | h | h | h <;>
          (simp only [a, clCalleeRegionCall, Nat.zero_add, h] at hget ⊢; simp [w] at hget ⊢; exact hget)
      · cases hloc
    have hcl := clCallee_exec_lemma init hfit
    have hctEmpty : CalleeTableCorresp clCalleeBytes (fun _ => none) [] :=
      ⟨rfl, fun _ h => by cases h⟩
    obtain ⟨_, stFin, htrS, htrB, htrLB, _, hhalt, _, hrax, hrsp, hretPc, _, _, _⟩ :=
      bridge_to_calllink_transfer (linkEnv := fun _ => none) (callees := []) (havoc := havoc)
        clCallee_in_bridge_class.1 hv (Nat.le_refl 0) hcm hctEmpty hcl.1
    have hretEq : readMem64Le (writeMem64Le init.mem0 init.rsp0 init.retAddr) init.rsp0 = init.retAddr :=
      readMem64Le_writeMem64Le_eq init.mem0 init.rsp0 init.retAddr
    exact ⟨stFin, htrS, htrB, htrLB, hhalt, hrax.trans hcl.2.1, hrsp, hretPc.trans hretEq⟩

/-- **Model 4 Concrete Instance (`bridge_calllink_inst`):**
End-to-end linked execution of `clLinkedImage = clCallerBytes ++ clCalleeBytes` invoking the
`bridge_to_calllink_transfer`-certified `NobleRegionMachine` callee (`clPlacedCallee` at `targetOff = 25`),
proved across ALL FOUR `X86_64CallLinkSem` relations (`ExecCallLinkStrictFlags`, `ExecCallLink`,
`ExecLinkedBinary`, and `ExecLinkedBinaryResource` with exact inclusive count `7 + 4 = 11`),
for arbitrary `stackMem0 : Mem`, `mem0 : Mem`, and adversarial `havoc`! -/
theorem bridge_calllink_inst
    (init : MemAbiInitState) (writable : List MemRange)
    (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hlim : 32 ≤ stackLimit)
    (hpre : clCalleeContract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkEnv := mkLinkEnv [clPlacedCallee.toLinkEntry]
    let st0 : StrictCallLinkState := ⟨initCallLinkState init writable stackLimit stackMem0, none⟩
    let callerSteps := 7
    let calleeInsns := 4
    let inclusiveInsns := callerSteps + calleeInsns
    inclusiveInsns = 11 ∧
    CalleeTableCorresp clLinkedImage linkEnv [clPlacedCallee] ∧
    ∃ stFin,
      ExecCallLinkStrictFlags clLinkedImage linkEnv havoc callerSteps st0 stFin ∧
      ExecCallLink clLinkedImage linkEnv havoc callerSteps st0.base stFin.base ∧
      ExecLinkedBinary clLinkedImage [clPlacedCallee] havoc callerSteps st0.base stFin.base ∧
      ExecLinkedBinaryResource clLinkedImage [clPlacedCallee] havoc callerSteps inclusiveInsns st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.rax = readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 2#64 ∧
      stFin.base.rbx = init.rbx0 ∧
      stFin.base.rbp = init.rbp0 ∧
      stFin.base.r12 = init.r12_0 ∧
      stFin.base.r13 = init.r13_0 ∧
      stFin.base.r14 = init.r14_0 ∧
      stFin.base.r15 = init.r15_0 ∧
      stFin.base.rsp = init.rsp0 + 8#64 ∧
      stFin.base.retPc = init.retAddr ∧
      stFin.base.maxStackUsed ≤ 32 ∧
      (∀ p, stFin.base.mem p = init.mem0 p) := by
  intro linkEnv st0 callerSteps calleeInsns inclusiveInsns
  -- Factored concrete decode facts on `clLinkedImage`
  have hd0 : decodeCallLinkAt clLinkedImage 0 = some (.pushRbx, 1) := by decide
  have hd1 : decodeCallLinkAt clLinkedImage 1 = some (.subRspImm32 16, 7) := by decide
  have hd8 : decodeCallLinkAt clLinkedImage 8 = some (.callRel32 12#32, 5) := by decide
  have hd13 : decodeCallLinkAt clLinkedImage 13 = some (.incRax, 3) := by decide
  have hd16 : decodeCallLinkAt clLinkedImage 16 = some (.addRspImm32 16, 7) := by decide
  have hd23 : decodeCallLinkAt clLinkedImage 23 = some (.popRbx, 1) := by decide
  have hd24 : decodeCallLinkAt clLinkedImage 24 = some (.ret, 1) := by decide
  have hct := clPlacedCallee_bridge_certified.2.2.1
  have hlink : linkEnv (BitVec.ofNat 64 25) = some clCalleeContract :=
    (hct.2 clPlacedCallee (List.mem_cons_self ..)).1
  have hbytes : hasBytesAt clLinkedImage 25 clCalleeBytes :=
    (hct.2 clPlacedCallee (List.mem_cons_self ..)).2.1
  -- Step 1: `push rbx` (0 -> 1)
  let s1 : CallLinkState :=
    { st0.base with
      rsp := init.rsp0 - 8#64, stackDepth := 8, maxStackUsed := 8,
      savedRbx := [init.rbx0], pc := 1 }
  have hcl1 : ∀ le, StepCallLink clLinkedImage le havoc st0.base s1 := fun _ =>
    .pushRbx rfl hd0 (by simp [st0]; omega)
  -- Step 2: `sub rsp, 16` (1 -> 8)
  let s2 : CallLinkState :=
    { s1 with
      rsp := init.rsp0 - 8#64 - 16#64, stackDepth := 24, stackAlloc := 16,
      maxStackUsed := 24, pc := 8 }
  have hcl2 : ∀ le, StepCallLink clLinkedImage le havoc s1 s2 := fun _ =>
    .subRspImm32 rfl hd1 (by simp [s1, st0]; omega)
  -- Step 3: `call +12` -> `clPlacedCallee` at `targetOff = 25` (8 -> 13)
  have halign2 : s2.rsp.toNat % 16 = 0 := by
    have h24 : init.rsp0 - 8#64 - 16#64 = init.rsp0 - 24#64 := by rw [BitVec.sub_sub]; rfl
    change (init.rsp0 - 8#64 - 16#64).toNat % 16 = 0
    rw [h24, BitVec.toNat_sub]; simp; omega
  have hcallLim : s2.stackDepth + 8 + clCalleeContract.calleeStackBytes ≤ s2.stackLimit := by
    simp [s2, s1, st0, clCalleeContract]; omega
  let hv0 := havoc 0
  let calleeRet := readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 1#64
  let s3 : CallLinkState :=
    { s2 with
      rax := calleeRet, mem := init.mem0,
      rcx := hv0.rcx, rdx := hv0.rdx, rsi := hv0.rsi, rdi := hv0.rdi,
      r8 := hv0.r8, r9 := hv0.r9, r10 := hv0.r10, r11 := hv0.r11,
      flags := hv0.flags,
      maxStackUsed := 32,
      pc := 13, callCount := 1 }
  have hcallTgt : (s2.pc + 5 : Int) + (12#32 : BitVec 32).toInt = (25 : Int) := by
    dsimp only [s2]; decide
  have hcl3 : StepCallLink clLinkedImage linkEnv havoc s2 s3 :=
    .callRel32 rfl hd8 hcallTgt hlink halign2 hcallLim hpre
  -- Concrete callee execution for `StepLinkedBinary` & `StepLinkedBinaryResource`
  let cInit : MemAbiInitState :=
    { rdi := s2.rdi, rsi := s2.rsi, rdx := s2.rdx, rcx := s2.rcx,
      rax0 := s2.rax, r8_0 := s2.r8, r9_0 := s2.r9, r10_0 := s2.r10, r11_0 := s2.r11,
      rbx0 := s2.rbx, rbp0 := s2.rbp, r12_0 := s2.r12, r13_0 := s2.r13,
      r14_0 := s2.r14, r15_0 := s2.r15, rsp0 := s2.rsp - 8#64,
      zf0 := some s2.flags.zf, sf0 := some s2.flags.sf, of0 := some s2.flags.of, cf0 := some s2.flags.cf,
      mem0 := s2.mem, readable := s2.readable, retAddr := BitVec.ofNat 64 (s2.pc + 5) }
  have hcExec := clCallee_exec_lemma cInit hpre.2
  let cPost : MemAbiPostState :=
    { rax := calleeRet, rbx := init.rbx0, rbp := init.rbp0,
      r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
      rsp := s2.rsp, retPc := 13#64,
      flags := { zf := none, sf := none, of := none, cf := none }, mem := init.mem0 }
  have hcExecEq : execClBridgedCallee clCalleeBytes writable 4 cInit = some cPost := by
    unfold execClBridgedCallee
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hcExec.1]
    dsimp only
    rw [hcExec.2.2.2.2.2.2.2.2.2]
    dsimp only
    rw [hcExec.2.1, hcExec.2.2.1, hcExec.2.2.2.1, hcExec.2.2.2.2.1,
      hcExec.2.2.2.2.2.1, hcExec.2.2.2.2.2.2.1, hcExec.2.2.2.2.2.2.2.1, hcExec.2.2.2.2.2.2.2.2.1]
    have hrspCancel : s2.rsp - 8#64 + 8#64 = s2.rsp := BitVec.sub_add_cancel _ _
    dsimp only [cInit, cPost, calleeRet]
    rw [hrspCancel]
    rfl
  have hcPeakEq : peakStackClBridgedCallee clCalleeBytes writable 4 cInit = some 0 := by
    simp [peakStackClBridgedCallee, hcExec.1]
  have hlb3 : StepLinkedBinary clLinkedImage [clPlacedCallee] havoc s2 s3 :=
    .concreteCall (cPost := cPost) (fuel := 4) rfl hd8 hcallTgt (List.mem_cons_self ..) rfl hbytes halign2 hcallLim hpre
      ⟨hcExecEq, rfl, rfl⟩
  have hlbr3 : StepLinkedBinaryResource clLinkedImage [clPlacedCallee] havoc (1 + 4) s2 s3 :=
    .concreteCall (cPost := cPost) (fuel := 4) (peakStack := 0) rfl hd8 hcallTgt (List.mem_cons_self ..) rfl hbytes halign2
      (Nat.le_refl 0) (Nat.le_refl 4) hcallLim hpre
      ⟨hcExecEq, hcPeakEq, rfl, rfl⟩
  -- Step 4: `inc rax` (13 -> 16)
  let s4 : CallLinkState := { s3 with rax := calleeRet + 1#64, pc := 16 }
  have hcl4 : ∀ le, StepCallLink clLinkedImage le havoc s3 s4 := fun _ => .incRax rfl hd13
  -- Step 5: `add rsp, 16` (16 -> 23)
  let s5 : CallLinkState :=
    { s4 with rsp := init.rsp0 - 8#64, stackDepth := 8, stackAlloc := 0, pc := 23 }
  have hcl5 : ∀ le, StepCallLink clLinkedImage le havoc s4 s5 := fun le => by
    have h24 : init.rsp0 - 8#64 - 16#64 = init.rsp0 - 24#64 := by rw [BitVec.sub_sub]; rfl
    have hspCancel : init.rsp0 - 24#64 + 16#64 = init.rsp0 - 8#64 := by
      rw [← h24, BitVec.sub_add_cancel]
    have hstep := StepCallLink.addRspImm32 (code := clLinkedImage) (linkEnv := le) (havoc := havoc)
      (st := s4) (imm := 16) rfl hd16 (Nat.le_refl 16) (by dsimp only [s4, s3, s2]; decide)
    simpa [s5, s4, s3, s2, s1, hspCancel] using hstep
  -- Step 6: `pop rbx` (23 -> 24)
  let s6 : CallLinkState :=
    { s5 with rbx := init.rbx0, rsp := init.rsp0, stackDepth := 0, savedRbx := [], pc := 24 }
  have hcl6 : ∀ le, StepCallLink clLinkedImage le havoc s5 s6 := fun le => by
    have hspCancel : s5.rsp + 8#64 = init.rsp0 := BitVec.sub_add_cancel _ _
    have hstep := StepCallLink.popRbx (code := clLinkedImage) (linkEnv := le) (havoc := havoc)
      (st := s5) (v := init.rbx0) (rest := []) rfl hd23 rfl rfl (Nat.le_refl 8)
    simpa [s6, s5, hspCancel] using hstep
  -- Step 7: `ret` (24 -> halted)
  let s7 : CallLinkState := { s6 with rsp := init.rsp0 + 8#64, halted := true }
  have hcl7 : ∀ le, StepCallLink clLinkedImage le havoc s6 s7 := fun _ =>
    .ret rfl hd24 rfl rfl rfl
  -- Strict flag-clearing trace (7 steps)
  have htrStrict : ExecCallLinkStrictFlags clLinkedImage linkEnv havoc 7 st0 ⟨s7, none⟩ :=
    .step (.step hd0 (fun h => by cases h) (hcl1 linkEnv) rfl)
      (.step (.step hd1 (fun h => by cases h) (hcl2 linkEnv) rfl)
        (.step (.step hd8 (fun h => by cases h) hcl3 rfl)
          (.step (.step hd13 (fun h => by cases h) (hcl4 linkEnv) rfl)
            (.step (.step hd16 (fun h => by cases h) (hcl5 linkEnv) rfl)
              (.step (.step hd23 (fun h => by cases h) (hcl6 linkEnv) rfl)
                (.step (.step hd24 (fun h => by cases h) (hcl7 linkEnv) rfl) (.zero _)))))))
  have htrBase : ExecCallLink clLinkedImage linkEnv havoc 7 st0.base s7 :=
    execCallLinkStrictFlags_to_exec htrStrict
  have hnc0 : ∀ d, decodeCallLinkAt clLinkedImage 0 ≠ some (.callRel32 d, 5) := fun d h => by rw [hd0] at h; cases h
  have hnc1 : ∀ d, decodeCallLinkAt clLinkedImage 1 ≠ some (.callRel32 d, 5) := fun d h => by rw [hd1] at h; cases h
  have hnc13 : ∀ d, decodeCallLinkAt clLinkedImage 13 ≠ some (.callRel32 d, 5) := fun d h => by rw [hd13] at h; cases h
  have hnc16 : ∀ d, decodeCallLinkAt clLinkedImage 16 ≠ some (.callRel32 d, 5) := fun d h => by rw [hd16] at h; cases h
  have hnc23 : ∀ d, decodeCallLinkAt clLinkedImage 23 ≠ some (.callRel32 d, 5) := fun d h => by rw [hd23] at h; cases h
  have hnc24 : ∀ d, decodeCallLinkAt clLinkedImage 24 ≠ some (.callRel32 d, 5) := fun d h => by rw [hd24] at h; cases h
  have htrLB : ExecLinkedBinary clLinkedImage [clPlacedCallee] havoc 7 st0.base s7 :=
    .step (.callerInstr hnc0 (hcl1 _))
      (.step (.callerInstr hnc1 (hcl2 _))
        (.step hlb3
          (.step (.callerInstr hnc13 (hcl4 _))
            (.step (.callerInstr hnc16 (hcl5 _))
              (.step (.callerInstr hnc23 (hcl6 _))
                (.step (.callerInstr hnc24 (hcl7 _)) (.zero _)))))))
  have htrLBR : ExecLinkedBinaryResource clLinkedImage [clPlacedCallee] havoc 7 11 st0.base s7 :=
    .step (.callerInstr hnc0 (hcl1 _))
      (.step (.callerInstr hnc1 (hcl2 _))
        (.step hlbr3
          (.step (.callerInstr hnc13 (hcl4 _))
            (.step (.callerInstr hnc16 (hcl5 _))
              (.step (.callerInstr hnc23 (hcl6 _))
                (.step (.callerInstr hnc24 (hcl7 _)) (.zero _)))))))
  have hraxSum : calleeRet + 1#64 = readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 2#64 := by
    simp only [calleeRet, BitVec.add_assoc]; rfl
  exact ⟨rfl, hct, ⟨s7, none⟩, htrStrict, htrBase, htrLB, htrLBR, rfl, hraxSum,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 32, fun _ => rfl⟩

/-! ============================================================================
    SECTION 4: P2 #4 Closure — Byte-Tamper Negative Control & Constructive
               Non-Vacuity Witnesses (`RegAlloc`, `StoreWorld`, `CallLink`)
    ============================================================================ -/

/-- 1-bit tampered copy of `clCalleeBytes` (flips bit 0 of byte 0: `0x48 -> 0x49`). -/
def clCalleeBytesTampered : List UInt8 :=
  match clCalleeBytes with
  | b :: rest => (b ^^^ 1) :: rest
  | [] => [1]

/-- General fail-closed byte-binding check: passing ANY `bytes ≠ clCalleeBytes` causes BOTH
`execClBridgedCallee` and `peakStackClBridgedCallee` to return `none`. -/
theorem execClBridgedCallee_rejects_ne_bytes
    {bytes : List UInt8} (hne : bytes ≠ clCalleeBytes)
    (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) :
    execClBridgedCallee bytes writable fuel init = none ∧
    peakStackClBridgedCallee bytes writable fuel init = none := by
  have hbeq : (bytes == clCalleeBytes) = false := beq_eq_false_iff_ne.mpr hne
  simp [execClBridgedCallee, peakStackClBridgedCallee, hbeq]

/-- **Fail-Closed Negative Control (`neg_cl_bridged_callee_byte_tamper_rejected`):**
Mutating 1 bit of byte 0 of `clCalleeBytes` preserves length (`11 B`) yet causes BOTH
`execClBridgedCallee` and `peakStackClBridgedCallee` to fail closed (`none`) for EVERY
`writable`, `fuel`, and `init`! -/
theorem neg_cl_bridged_callee_byte_tamper_rejected
    (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) :
    clCalleeBytesTampered ≠ clCalleeBytes ∧
    clCalleeBytesTampered.length = clCalleeBytes.length ∧
    execClBridgedCallee clCalleeBytesTampered writable fuel init = none ∧
    peakStackClBridgedCallee clCalleeBytesTampered writable fuel init = none := by
  have hne : clCalleeBytesTampered ≠ clCalleeBytes := by decide
  have hlen : clCalleeBytesTampered.length = clCalleeBytes.length := by decide
  obtain ⟨he, hp⟩ := execClBridgedCallee_rejects_ne_bytes hne writable fuel init
  exact ⟨hne, hlen, he, hp⟩

/-- Concrete register file witnessing Model 2 (`bridge_regalloc_inst_spilling_leaf`):
8-byte read-only input at `0x2000`, 8-byte writable output at `0x3000`, `rdx = 7`, `rcx = 0`,
16-byte aligned entry `rsp = 0x8008`. -/
def raWitnessRegs : RegFile := fun r => match r with
  | .rdi => 0x2000#64
  | .rsi => 0x3000#64
  | .rdx => 7#64
  | .rcx => 0#64
  | .rsp => 0x8008#64
  | _ => 0x100#64

def raWitnessRo : Array UInt8 := #[0x23, 0, 0, 0, 0, 0, 0, 0]
def raWitnessOut : Buf := Array.replicate 8 none

private theorem valid_stackMem0_irrel (L : Layout) (regs : RegFile) (s1 s2 : Mem)
    (rs : List Region) (h0 : Buf) :
    valid L ⟨regs, s1, rs, h0⟩ = valid L ⟨regs, s2, rs, h0⟩ := rfl

private theorem raWitness_valid (stackMem0 : Mem) :
    valid raSpillLayout ⟨raWitnessRegs, stackMem0,
      [⟨raWitnessRegs .rdi, raWitnessRo.size, false⟩,
       ⟨raWitnessRegs .rsi, raWitnessOut.size, true⟩],
      raWitnessRo.map some ++ raWitnessOut⟩ = true := by
  rw [valid_stackMem0_irrel _ _ _ (fun _ => 0x55)]
  decide +kernel

/-- **Constructive Non-Vacuity Witness (`bridge_regalloc_inst_nonvacuous`):**
For arbitrary initial stack memory `stackMem0 : Mem` and arbitrary initial `flags0 : X86Flags`,
exhibits concrete valid `Call` and `CallMem` satisfying ALL hypotheses of
`bridge_regalloc_inst_spilling_leaf` and producing a halting verified `ExecX86StrictFlags` +
`execX86` run with `rax = readU64 mem0 0x2000 + 7` and intact return slot `readMem64Le stackMem0 0x8008`. -/
theorem bridge_regalloc_inst_nonvacuous (stackMem0 : Mem) (flags0 : X86Flags) :
    let a : Call := ⟨raWitnessRegs, stackMem0,
      [⟨raWitnessRegs .rdi, raWitnessRo.size, false⟩,
       ⟨raWitnessRegs .rsi, raWitnessOut.size, true⟩],
      raWitnessRo.map some ++ raWitnessOut⟩
    let mem0 : Mem := memOf a
    let stS0 := mkRegAllocEntryState raSpillLayout a mem0
    let st0 : RegAllocState :=
      { regs := stS0.regs, flags := flags0, pc := 0, mem := stS0.mem, halted := false, steps := 0 }
    valid raSpillLayout a = true ∧
    CallMem a mem0 ∧
    ∃ stSFin stFin,
      execX86StrictFlags raSpillImage 15 stS0 = some stSFin ∧
      execX86 raSpillImage 15 st0 = some stFin ∧
      raStatesAgree stFin stSFin ∧
      stFin.halted = true ∧
      stFin.steps = 15 ∧
      stFin.regs .rax = readU64 mem0 (raWitnessRegs .rdi) + 7#64 ∧
      stFin.regs .rsp = raWitnessRegs .rsp ∧
      readMem64Le stFin.mem (raWitnessRegs .rsp) = readMem64Le stackMem0 (raWitnessRegs .rsp) ∧
      readU64 (unifiedToHeapMem a.sp raSpillLayout.frame mem0 stFin.mem) (raWitnessRegs .rsi) =
        readU64 mem0 (raWitnessRegs .rdi) + 7#64 := by
  intro a mem0 stS0 st0
  have hv : valid raSpillLayout a = true := raWitness_valid stackMem0
  have hcm : CallMem a mem0 := memOf_callMem hv
  obtain ⟨stSFin, stFin, hS, hB, hag, hhalt, hsteps, hrax, _, _, _, _, _, _, hrsp, hret, hout, _⟩ :=
    bridge_regalloc_inst_spilling_leaf raWitnessRegs stackMem0 mem0 flags0
      raWitnessRo raWitnessOut rfl rfl rfl hv hcm
  exact ⟨hv, hcm, stSFin, stFin, hS, hB, hag, hhalt, hsteps, hrax, hrsp, hret, hout⟩

/-- Concrete register file witnessing Model 3 (`bridge_storeworld_inst`):
8-byte writable buffer at `0x2000`, `rcx = 0`, 16-byte aligned entry `rsp = 0x8008`. -/
def swWitnessRegs : RegFile := fun r => match r with
  | .rdi => 0x2000#64
  | .rcx => 0#64
  | .rsp => 0x8008#64
  | _ => 0x100#64

def swWitnessBuf : Array UInt8 := #[0x2a, 0, 0, 0, 0, 0, 0, 0]

private theorem swWitness_valid (stackMem0 : Mem) :
    valid swInstLayout ⟨swWitnessRegs, stackMem0,
      [⟨swWitnessRegs .rdi, swWitnessBuf.size, true⟩],
      swWitnessBuf.map some⟩ = true := by
  rw [valid_stackMem0_irrel _ _ _ (fun _ => 0x55)]
  decide +kernel

/-- **Constructive Non-Vacuity Witness (`bridge_storeworld_inst_nonvacuous`):**
For arbitrary initial stack memory `stackMem0 : Mem` and universal adversarial `havoc`,
exhibits concrete valid `Call` and `CallMem` satisfying ALL hypotheses of `bridge_storeworld_inst`
and producing halting verified executions across ALL FOUR `X86_64StoreWorldSem` relations! -/
theorem bridge_storeworld_inst_nonvacuous (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc) :
    let a : Call := ⟨swWitnessRegs, stackMem0,
      [⟨swWitnessRegs .rdi, swWitnessBuf.size, true⟩],
      swWitnessBuf.map some⟩
    let mem0 : Mem := memOf a
    let st0 := mkCallLinkEntryState a mem0 32
    let expected := swInstSpec (readU64 mem0 (swWitnessRegs .rdi))
    valid swInstLayout a = true ∧
    CallMem a mem0 ∧
    ∃ insns stFin,
      insns ≤ 12 ∧
      ExecStoreWorldStrictFlags swInstImage (fun _ => none) havoc insns st0 stFin ∧
      ExecStoreWorld swInstImage (fun _ => none) havoc insns st0.base stFin.base ∧
      ExecStoreWorldLinkedStrictFlags swInstImage [] havoc insns st0 stFin ∧
      ExecStoreWorldLinked swInstImage [] havoc insns st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.rax = expected ∧
      stFin.base.rsp = swWitnessRegs .rsp + 8#64 ∧
      stFin.base.retPc = readMem64Le stackMem0 (swWitnessRegs .rsp) ∧
      stFin.base.mem (swWitnessRegs .rdi) = expected.toNat.toUInt8 := by
  intro a mem0 st0 expected
  have hv : valid swInstLayout a = true := swWitness_valid stackMem0
  have hcm : CallMem a mem0 := memOf_callMem hv
  obtain ⟨insns, stFin, hinsns, h1, h2, h3, h4, hhalt, hrax, _, _, _, _, _, _, hrsp, hret, _, hmem, _⟩ :=
    bridge_storeworld_inst swWitnessRegs stackMem0 mem0 havoc swWitnessBuf 32 rfl rfl (Nat.le_refl 32) hv hcm
  exact ⟨hv, hcm, insns, stFin, hinsns, h1, h2, h3, h4, hhalt, hrax, hrsp, hret, hmem⟩

/-- Concrete `MemAbiInitState` witnessing Model 4 (`bridge_calllink_inst`):
16-byte readable region `[0x2000, 0x2010)`, `rdi = 0x2000`, `rcx = 8` (reading `[0x2008, 0x2010)`),
16-byte aligned entry `rsp0 = 0x8008`, non-trivial initial memory `[0x2008] = 0x10`. -/
def clWitnessInit : MemAbiInitState where
  rdi      := 0x2000#64
  rsi      := 0x3000#64
  rdx      := 0#64
  rcx      := 8#64
  rax0     := 0#64
  rbx0     := 0x1111#64
  rbp0     := 0x2222#64
  r8_0     := 0#64
  r9_0     := 0#64
  r10_0    := 0#64
  r11_0    := 0#64
  r12_0    := 0x3333#64
  r13_0    := 0x4444#64
  r14_0    := 0x5555#64
  r15_0    := 0x6666#64
  zf0      := none
  sf0      := none
  of0      := none
  cf0      := none
  rsp0     := 0x8008#64
  retAddr  := 0xdeadbeef#64
  mem0     := fun a => if a == 0x2008#64 then 0x10 else 0
  readable := [(0x2000#64, 16#64)]

def clWitnessWritable : List MemRange := [(0x3000#64, 16#64)]

private theorem clWitness_pre :
    clWitnessInit.rsp0.toNat % 16 = 8 ∧
    clCalleeContract.precond clWitnessInit.rdi clWitnessInit.rsi clWitnessInit.rdx clWitnessInit.rcx
      clWitnessInit.mem0 clWitnessInit.readable clWitnessWritable := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold clWitnessInit inAnyRangeSpanB inRangeSpanB; decide
  · unfold clWitnessInit; decide

/-- **Constructive Non-Vacuity Witness (`bridge_calllink_inst_nonvacuous`):**
For arbitrary initial stack memory `stackMem0 : Mem` and universal adversarial `havoc`,
exhibits concrete `clWitnessInit` and `clWitnessWritable` satisfying ALL entry hypotheses of
`bridge_calllink_inst` and producing halting verified linked executions across ALL FOUR
`X86_64CallLinkSem` relations with exact inclusive native-instruction total `11` and concrete
return value `rax = 0x10 + 8 + 2 = 0x1a`! -/
theorem bridge_calllink_inst_nonvacuous (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc) :
    let linkEnv := mkLinkEnv [clPlacedCallee.toLinkEntry]
    let st0 : StrictCallLinkState := ⟨initCallLinkState clWitnessInit clWitnessWritable 32 stackMem0, none⟩
    clWitnessInit.rsp0.toNat % 16 = 8 ∧
    clCalleeContract.precond clWitnessInit.rdi clWitnessInit.rsi clWitnessInit.rdx clWitnessInit.rcx
      clWitnessInit.mem0 clWitnessInit.readable clWitnessWritable ∧
    CalleeTableCorresp clLinkedImage linkEnv [clPlacedCallee] ∧
    ∃ stFin,
      ExecCallLinkStrictFlags clLinkedImage linkEnv havoc 7 st0 stFin ∧
      ExecCallLink clLinkedImage linkEnv havoc 7 st0.base stFin.base ∧
      ExecLinkedBinary clLinkedImage [clPlacedCallee] havoc 7 st0.base stFin.base ∧
      ExecLinkedBinaryResource clLinkedImage [clPlacedCallee] havoc 7 11 st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.rax = 0x1a#64 ∧
      stFin.base.rsp = clWitnessInit.rsp0 + 8#64 ∧
      stFin.base.retPc = clWitnessInit.retAddr ∧
      stFin.base.maxStackUsed ≤ 32 := by
  intro linkEnv st0
  obtain ⟨halign, hpre⟩ := clWitness_pre
  obtain ⟨_, hct, stFin, h1, h2, h3, h4, hhalt, hrax, _, _, _, _, _, _, hrsp, hret, hstk, _⟩ :=
    bridge_calllink_inst clWitnessInit clWitnessWritable stackMem0 havoc 32 halign (Nat.le_refl 32) hpre
  have hraxVal : readU64 clWitnessInit.mem0 (clWitnessInit.rdi + clWitnessInit.rcx) + clWitnessInit.rcx + 2#64 = 0x1a#64 := by
    unfold clWitnessInit readU64; decide
  exact ⟨halign, hpre, hct, stFin, h1, h2, h3, h4, hhalt, hrax.trans hraxVal, hrsp, hret, hstk⟩

end NobleModelMigrations
