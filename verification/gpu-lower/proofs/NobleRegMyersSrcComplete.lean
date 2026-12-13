import NobleRegMyersSrcLong

/-!
The source program of the regalloc Myers kernel returns the edit distance and
keeps every access inside the call's regions: the prefix checks `n` and the
order of the lengths, `m = 0` returns `n`, `m = 1` scans the text
(`branch2_run`), and otherwise the table is cleared (`branch4_run`,
`branch5_run`) and one word (`branch6_run`), two words (`table_run`,
`branch8_run`) or more (`table_run`, `branch9_run`) run every text byte.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- The distance in the return slot, every access in bounds. -/
def Spec (a : Call) (r : SEnv × World × LoopCtrl × Gh) : Prop :=
  r.1 22 = w (D a.x a.y) ∧ r.2.2.2.ok = true

theorem el_then {a : Call} {sp : Nat} {s : SWBreakStmt} {rest : List SWBreakStmt} {env : SEnv} {mw : World}
    {g : Gh} (Out : SEnv → World → Gh → Prop) (P : SEnv × World × LoopCtrl × Gh → Prop)
    (hs : (evalG a sp s env mw g).2.2.1 = .cont ∧
      Out (evalG a sp s env mw g).1 (evalG a sp s env mw g).2.1 (evalG a sp s env mw g).2.2.2)
    (hP : ∀ e' w' g', Out e' w' g' → P (evalListG a sp rest e' w' g')) :
    P (evalListG a sp (s :: rest) env mw g) := by
  have e : evalListG a sp (s :: rest) env mw g = evalListG a sp rest (evalG a sp s env mw g).1
      (evalG a sp s env mw g).2.1 (evalG a sp s env mw g).2.2.2 := by
    simp only [evalListG, hs.1]
  rw [e]
  exact hP _ _ _ hs.2

theorem w_beq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : (w x == w y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_w hx, toNat_w hy]

theorem w_ule {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : BitVec.ule (w x) (w y) = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff]
  simp [BitVec.ule, toNat_w hx, toNat_w hy]

theorem w_ult {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : BitVec.ult (w x) (w y) = decide (x < y) := by
  rw [Bool.eq_iff_iff]
  simp [BitVec.ult, toNat_w hx, toNat_w hy]

theorem SCleared.upd {a : Call} {env : SEnv} {mw : World} {g : Gh} (h : SCleared a env mw g) {k : Nat}
    (hk : kept.contains k = false) (v : W) : SCleared a (X86_64CallLinkSem.updateSlot env k v) mw g :=
  ⟨h.toBase.upd hk v, h.zero⟩

/-- The score slot after a pattern region. -/
def Scored (a : Call) (env : SEnv) (_ : World) (g : Gh) : Prop := env 53 = w (D a.x a.y) ∧ g.ok = true

theorem ret_spec {a : Call} {env : SEnv} {mw : World} {g : Gh} (h : Scored a env mw g) :
    Spec a (evalListG a (layout.space a.m) [.copy 22 53] env mw g) := by
  run_src
  unfold Spec
  simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
  exact h

theorem branch2_spec {a : Call} (hv : valid layout a = true) (hm1 : a.m = 1) {env : SEnv} {mw : World} {g : Gh}
    (hfix : Fixed a ptrs env) (hmem : CallMem a mw.mem) (hok : g.ok = true) :
    Spec a (evalListG a (layout.space a.m) [branch2] env mw g) := by
  rw [evalListG_single]
  obtain ⟨-, h22, hk⟩ := branch2_run hv hm1 hfix hmem hok
  exact ⟨h22, hk⟩

/-- After the table is cleared: one word, two words or more, then the return slot. -/
theorem words_spec {a : Call} (hv : valid layout a = true) {env : SEnv} {mw : World} {g : Gh}
    (h : SCleared a env mw g) :
    Spec a (evalListG a (layout.space a.m)
      [.copy 53 2, .binOp .eq 54 36 5, .ifNz 54 branch6 branch7, .copy 22 53] env mw g) := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hW := words_small hv
  have hw1 : 1 ≤ words a := by have := h.two; unfold words; omega
  have h2 : env 2 = w a.m := h.fix.get (k := 2) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h2, h5, h.ws,
    evalScalarBinOp]
  have hS := (h.upd (k := 53) rfl (w a.m)).upd (k := 54) rfl (if (w (words a) == 1#64) = true then 1#64 else 0#64)
  have hsc : X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 53 (w a.m)) 54
      (if (w (words a) == 1#64) = true then 1#64 else 0#64) 53 = w a.m := by
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  rcases Nat.lt_or_ge (words a) 2 with one | many
  · have e1 : (w (words a) == 1#64) = true := by rw [show words a = 1 by omega]; rfl
    simp only [e1, ↓reduceIte, show ((1#64 : W) != 0#64) = true from rfl] at hS hsc ⊢
    have r6 := branch6_run hv hS (by omega) hsc
    exact el_then (Scored a) (Spec a) ⟨r6.1, r6.2⟩ fun _ _ _ hs => ret_spec hs
  · have e1 : (w (words a) == 1#64) = false := by
      rw [show (1#64 : W) = w 1 from rfl, w_beq (by omega) (by decide)]
      simp only [decide_eq_false_iff_not]
      omega
    simp only [e1, Bool.false_eq_true, ↓reduceIte, show ((0#64 : W) != 0#64) = false from rfl] at hS hsc ⊢
    have r7 := table_run hv hS many hsc (fun r => r.2.2.1 = .cont ∧ Scored a r.1 r.2.1 r.2.2.2)
      (fun e' w' g' hM h101 => by
        rw [h101]
        simp only [evalScalarBinOp]
        rcases Nat.lt_or_ge (words a) 3 with two | more
        · have e2 : (w (words a) == 2#64) = true := by rw [show words a = 2 by omega]; rfl
          simp only [e2, ↓reduceIte, show ((1#64 : W) != 0#64) = true from rfl, evalListG_single]
          obtain ⟨c, s53, ok⟩ := branch8_run hv hM (by omega)
          exact ⟨c, s53, ok⟩
        · have e2 : (w (words a) == 2#64) = false := by
            rw [show (2#64 : W) = w 2 from rfl, w_beq (by omega) (by decide)]
            simp only [decide_eq_false_iff_not]
            omega
          simp only [e2, Bool.false_eq_true, ↓reduceIte, show ((0#64 : W) != 0#64) = false from rfl,
            evalListG_single]
          obtain ⟨c, s53, ok⟩ := branch9_run hv hM more
          exact ⟨c, s53, ok⟩)
    rw [evalListG_single] at r7
    exact el_then (Scored a) (Spec a) r7 fun _ _ _ hs => ret_spec hs

/-- Two or more pattern bytes: clear the table, then one word, two words or more. -/
theorem branch3_spec {a : Call} (hv : valid layout a = true) (hm : 2 ≤ a.m) {env : SEnv} {mw : World} {g : Gh}
    (hfix : Fixed a ptrs env) (hmem : CallMem a mw.mem) (hok : g.ok = true) :
    Spec a (evalListG a (layout.space a.m) [branch3] env mw g) := by
  obtain ⟨hx, hy, hmn, hnb⟩ := valid_extent hv
  have hW := words_small hv
  have h2 : env 2 = w a.m := hfix.get (k := 2) (by decide)
  have h3 : env 3 = w a.n := hfix.get (k := 3) (by decide)
  have h5 : env 5 = 1#64 := hfix.get (k := 5) (by decide)
  have h9 : env 9 = 6#64 := hfix.get (k := 9) (by decide)
  have h14 : env 14 = 63#64 := hfix.get (k := 14) (by decide)
  have h15 : env 15 = 48#64 := hfix.get (k := 15) (by decide)
  have a35 : w a.m + 63#64 = w (a.m + 63) := w_add _ _
  have s36 : w (a.m + 63) >>> 6 = w (words a) := shr6 (by omega)
  have s37 : w a.m - 0x1#64 = w (a.m - 1) := sub_one_w (by omega) (by omega)
  have s38 : w (a.m - 1) &&& 0x3f#64 = w ((a.m - 1) % 64) := and63 (by omega)
  unfold branch3
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h2, h3, h5, h9, h14,
    h15, evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, a35, s36, s37, s38]
  have base : ∀ c : W, Base a (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 35
        (w (a.m + 63))) 36 (w (words a))) 37 (w (a.m - 1))) 38 (w ((a.m - 1) % 64))) 39 c) mw g := by
    intro c
    refine ⟨((((hfix.upd (k := 35) rfl _).upd (k := 36) rfl _).upd (k := 37) rfl _).upd (k := 38) rfl _).upd
        (k := 39) rfl _, hmem, hok, hm, ?_, ?_⟩ <;>
      simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  rcases Nat.lt_or_ge a.n 48 with small | large
  · have e39 : BitVec.ult (w a.n) 48#64 = true := by
      rw [show (48#64 : W) = w 48 from rfl, w_ult (by omega) (by decide)]
      simp only [decide_eq_true_eq]
      exact small
    simp only [e39, ↓reduceIte, show ((1#64 : W) != 0#64) = true from rfl]
    exact el_then (SCleared a) (Spec a) (branch4_run hv small (base _)) fun _ _ _ hc => words_spec hv hc
  · have e39 : BitVec.ult (w a.n) 48#64 = false := by
      rw [show (48#64 : W) = w 48 from rfl, w_ult (by omega) (by decide)]
      simp only [decide_eq_false_iff_not]
      omega
    simp only [e39, Bool.false_eq_true, ↓reduceIte, show ((0#64 : W) != 0#64) = false from rfl]
    exact el_then (SCleared a) (Spec a) (branch5_run hv (base _)) fun _ _ _ hc => words_spec hv hc

theorem source_spec {a : Call} (hv : valid layout a = true) {mem0 : SMem} (hm : CallMem a mem0) :
    Spec a (evalG a (layout.space a.m) source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨mem0⟩ ⟨fun _ => false, true⟩) := by
  obtain ⟨hx, hy, hmn, hnb⟩ := valid_extent hv
  have regs : (a.regs .rdx).toNat = a.m ∧ (a.regs .rcx).toNat = a.n := by
    have h := hv
    simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega
  have hrdx : a.regs .rdx = w a.m := BitVec.eq_of_toNat_eq (by rw [regs.1, toNat_w (by omega)])
  have hrcx : a.regs .rcx = w a.n := BitVec.eq_of_toNat_eq (by rw [regs.2, toNat_w (by omega)])
  have i0 : X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) 0 = a.ctx :=
    rfl
  have i1 : X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) 1 = a.io :=
    rfl
  have i2 : X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) 2 = w a.m :=
    hrdx
  have i3 : X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) 3 = w a.n :=
    hrcx
  have u19 : BitVec.ule (w a.n) 1073741823#64 = true := by
    rw [show (1073741823#64 : W) = w 1073741823 from rfl, w_ule (by omega) (by decide)]
    simp only [decide_eq_true_eq]
    omega
  have u20 : BitVec.ule (w a.m) (w a.n) = true := by
    rw [w_ule (by omega) (by omega)]
    simp only [decide_eq_true_eq]
    omega
  have one_ne : ((1#64 : W) != 0#64) = true := rfl
  have zero_ne : ((0#64 : W) != 0#64) = false := rfl
  rw [← evalListG_single]
  unfold source
  dsimp only
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, i2, i3]
  simp only [evalScalarBinOp, u19, u20, ↓reduceIte, BitVec.and_self, one_ne]
  unfold branch0
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, i2, i3,
    evalScalarBinOp]
  rcases Nat.lt_or_ge a.m 1 with m0 | m1
  · have e0 : (w a.m == 0#64) = true := by rw [show a.m = 0 by omega]; rfl
    simp only [e0, ↓reduceIte, one_ne]
    unfold Spec
    simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, (by first | trivial | rfl)⟩
    rw [List.eq_nil_of_length_eq_zero (show a.x.length = 0 by omega), nil_D, hy]
  have e0 : (w a.m == 0#64) = false := by
    rw [show (0#64 : W) = w 0 from rfl, w_beq (by omega) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  simp only [e0, Bool.false_eq_true, ↓reduceIte, zero_ne]
  unfold branch1
  run_src
  obtain ⟨hd0, ok0⟩ := ld_hdr0 (L := layout) hm ⟨fun _ => false, true⟩
  obtain ⟨hd8, ok8⟩ := ld_hdr8 (L := layout) hv hm
    ((⟨fun _ => false, true⟩ : Gh).load a (layout.space a.m) .ram (a.ctx + 0#64) (LoadWidth.byteWidth .u64))
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, i0, i1, i2,
    evalScalarBinOp, hd0, hd8]
  have fix : ∀ c : W, Fixed a ptrs
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.initSlotEnv (a.regs .rdi)
      (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)) 4 0#64) 5 1#64) 6 2#64) 7 3#64) 8 4#64) 9 6#64) 10 8#64) 11
      11#64) 12 16#64) 13 24#64) 14 63#64) 15 48#64) 16 64#64) 17 1073741823#64) 18 18446744073709551615#64)
      19 1#64) 20 1#64) 21 1#64) 22 18446744073709551615#64) 23 0#64) 24 (w a.xo)) 25 (w a.yo)) 26 (a.io + w
      a.xo)) 27 (a.io + w a.yo)) 28 (a.ctx + 16#64)) 29 c) := by
    intro c k hk
    simp only [ptrs, consts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [upd_apply, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, i0, i1, i2, i3, fixed] <;> rfl
  have ok : (Gh.load a (layout.space a.m) (Gh.load a (layout.space a.m) ⟨fun _ => false, true⟩ .ram
      (a.ctx + 0#64) (LoadWidth.byteWidth .u64)) .ram (a.ctx + 8#64) (LoadWidth.byteWidth .u64)).ok = true := by
    rw [ok8, ok0]
  rcases Nat.lt_or_ge a.m 2 with m1' | m2
  · have e1 : (w a.m == 1#64) = true := by rw [show a.m = 1 by omega]; rfl
    simp only [e1, ↓reduceIte, one_ne]
    exact branch2_spec hv (by omega) (fix _) hm ok
  · have e1 : (w a.m == 1#64) = false := by
      rw [show (1#64 : W) = w 1 from rfl, w_beq (by omega) (by decide)]
      simp only [decide_eq_false_iff_not]
      omega
    simp only [e1, Bool.false_eq_true, ↓reduceIte, zero_ne]
    exact branch3_spec hv m2 (fix _) hm ok

end NobleByteLev.Myers.Reg
