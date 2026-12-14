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
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- The distance in the return slot, every access in bounds. -/
def Spec (a : Call) (r : SEnv × World × LoopCtrl × Gh) : Prop :=
  r.1 22 = w (D a.x a.y) ∧ r.2.2.2.ok = true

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
    Spec a (evalListG (toCall (contract.space a.m) a) [.copy 22 53] env mw g) := by
  run_src
  unfold Spec
  simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
  exact h

theorem branch2_spec {a : Call} (hv : valid contract a = true) (hm1 : a.m = 1) {env : SEnv} {mw : World} {g : Gh}
    (hfix : Fixed a ptrs env) (hmem : LevMem a mw.mem) (hok : g.ok = true) :
    Spec a (evalListG (toCall (contract.space a.m) a) [branch2] env mw g) := by
  rw [evalListG_single]
  obtain ⟨-, h22, hk⟩ := branch2_run hv hm1 hfix hmem hok
  exact ⟨h22, hk⟩

/-- After the table is cleared: one word, two words or more, then the return slot. -/
theorem words_spec {a : Call} (hv : valid contract a = true) {env : SEnv} {mw : World} {g : Gh}
    (h : SCleared a env mw g) :
    Spec a (evalListG (toCall (contract.space a.m) a)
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
theorem branch3_spec {a : Call} (hv : valid contract a = true) (hm : 2 ≤ a.m) {env : SEnv} {mw : World} {g : Gh}
    (hfix : Fixed a ptrs env) (hmem : LevMem a mw.mem) (hok : g.ok = true) :
    Spec a (evalListG (toCall (contract.space a.m) a) [branch3] env mw g) := by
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

theorem source_spec {a : Call} (hv : valid contract a = true) {mem0 : SMem} (hm : LevMem a mem0) :
    Spec a (evalG (toCall (contract.space a.m) a) source.body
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
  obtain ⟨hd0, ok0⟩ := ld_hdr0 (L := contract) hv hm ⟨fun _ => false, true⟩
  obtain ⟨hd8, ok8⟩ := ld_hdr8 (L := contract) hv hm
    ((⟨fun _ => false, true⟩ : Gh).load (toCall (contract.space a.m) a) .ram (a.ctx + 0#64) (LoadWidth.byteWidth .u64))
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
  have ok : (Gh.load (toCall (contract.space a.m) a) (Gh.load (toCall (contract.space a.m) a) ⟨fun _ => false, true⟩ .ram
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

/-! ### Shared source-level sync-segment bound for ALL Myers lowerings

Proved ONCE on `NobleRegMyersSource.source` (`= NobleSupMyersSource.source`),
completely independent of native layout. Both regalloc Myers and superopt Myers
obtain their certified inclusive native-instruction upper bounds directly from
`source_measure_bound`. -/

/-- Closed-form source-level sync-segment upper bound for Myers (`m = a.m`, `n = a.n`,
`W = (m + 63) / 64`), shared across all native lowerings of `kernels/search/levenshtein.nssa`. -/
def myersSourceBound (m n : Nat) : Nat :=
  let W := (m + 63) / 64
  2 * m + n * (W + 3) + 33 * W + 11

private theorem evalSegs_pair_noLoops_left {x y : SWBreakStmt} (hx : noLoops x = true)
    (env : SEnv) (w : World) :
    evalSegs (.pair x y) env w ≤
      evalSegs y (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).1
        (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).2.1 := by
  simp only [evalSegs]
  rw [evalSegs_of_noLoops x env w hx]
  cases (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).2.2 <;> simp

private theorem evalSegs_pair_noLoops_left_le {x y : SWBreakStmt} {env : SEnv} {w : World} {b : Nat}
    (hx : noLoops x = true)
    (hy : evalSegs y (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).1
      (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).2.1 ≤ b) :
    evalSegs (.pair x y) env w ≤ b :=
  Nat.le_trans (evalSegs_pair_noLoops_left hx env w) hy

private theorem evalSegs_pair_noLoops_right {x y : SWBreakStmt} (hy : noLoops y = true)
    (env : SEnv) (w : World) :
    evalSegs (.pair x y) env w = evalSegs x env w := by
  simp only [evalSegs]
  cases (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).2.2
  · rw [evalSegs_of_noLoops y _ _ hy, Nat.add_zero]
  · rfl

private theorem evalSegs_pair_le {x y : SWBreakStmt} {env : SEnv} {w : World} {bx by_ : Nat}
    (hx : evalSegs x env w ≤ bx)
    (hy : evalSegs y (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).1
      (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).2.1 ≤ by_) :
    evalSegs (.pair x y) env w ≤ bx + by_ := by
  simp only [evalSegs]
  cases (NobleBoundedBreakSem.evalSWBreakStmt [] x env w).2.2 <;> (dsimp only; omega)

private theorem evalSegs_forLoop_noLoops {cnt it : Nat} {body : SWBreakStmt}
    (h : noLoops body = true) (env : SEnv) (w : World) :
    evalSegs (.forLoop cnt it body) env w ≤ (env cnt).toNat + 2 := by
  simp only [evalSegs]
  have := iterSegs_of_noLoops h it 0 (env cnt).toNat
    (X86_64CallLinkSem.updateSlot env it 0#64) w
  omega

private theorem evalSegs_forLoop_noLoops_le {cnt it : Nat} {body : SWBreakStmt} {env : SEnv}
    {w : World} {b : Nat} (h : noLoops body = true) (hb : (env cnt).toNat + 2 ≤ b) :
    evalSegs (.forLoop cnt it body) env w ≤ b :=
  Nat.le_trans (evalSegs_forLoop_noLoops h env w) hb

private theorem preserves_slot {slot : Nat} {s : SWBreakStmt}
    (h : NobleBoundedBreakSem.swBreakSlotNotWritten slot s = true) (env : SEnv) (w : World) :
    (NobleBoundedBreakSem.evalSWBreakStmt [] s env w).1 slot = env slot :=
  NobleBoundedBreakSem.evalSWBreakStmt_preserves_unwritten [] slot s env w h

private theorem evalSegs_branch2_le (env : SEnv) (mw : World) :
    evalSegs branch2 env mw ≤ (env 3).toNat + 2 := by
  unfold branch2
  apply evalSegs_pair_noLoops_left_le (by decide)
  rw [evalSegs_pair_noLoops_right (by decide)]
  apply evalSegs_forLoop_noLoops_le (by decide)
  rw [preserves_slot (by decide)]
  exact Nat.le_refl _

private theorem evalSegs_branch4_le (env : SEnv) (mw : World) :
    evalSegs branch4 env mw ≤ (env 2).toNat + (env 3).toNat + 4 := by
  unfold branch4
  have h1 := evalSegs_forLoop_noLoops (cnt := 2) (it := 40) (body := loop1) (by decide) env mw
  have h3 : (NobleBoundedBreakSem.evalSWBreakStmt [] (.forLoop 2 40 loop1) env mw).1 3 = env 3 :=
    preserves_slot (by decide) env mw
  have h2 := evalSegs_forLoop_noLoops (cnt := 3) (it := 43) (body := loop2) (by decide)
    (NobleBoundedBreakSem.evalSWBreakStmt [] (.forLoop 2 40 loop1) env mw).1
    (NobleBoundedBreakSem.evalSWBreakStmt [] (.forLoop 2 40 loop1) env mw).2.1
  rw [h3] at h2
  have := evalSegs_pair_le h1 h2
  omega

private theorem evalSegs_branch5_le {W : Nat} {env : SEnv} {mw : World}
    (h36 : env 36 = w W) (hW : 32 * W < 2^64) :
    evalSegs branch5 env mw ≤ 32 * W + 2 := by
  unfold branch5
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_forLoop_noLoops_le (by decide)
  have h49 : (NobleBoundedBreakSem.evalSWBreakStmt [] (.binOp .mul 49 36 46)
      (NobleBoundedBreakSem.evalSWBreakStmt [] (.setConst 48 0x38#64)
        (NobleBoundedBreakSem.evalSWBreakStmt [] (.pair (.setConst 46 0x20#64) (.setConst 47 0x28#64))
          env mw).1
        (NobleBoundedBreakSem.evalSWBreakStmt [] (.pair (.setConst 46 0x20#64) (.setConst 47 0x28#64))
          env mw).2.1).1
      (NobleBoundedBreakSem.evalSWBreakStmt [] (.setConst 48 0x38#64)
        (NobleBoundedBreakSem.evalSWBreakStmt [] (.pair (.setConst 46 0x20#64) (.setConst 47 0x28#64))
          env mw).1
        (NobleBoundedBreakSem.evalSWBreakStmt [] (.pair (.setConst 46 0x20#64) (.setConst 47 0x28#64))
          env mw).2.1).2.1).1 49 = w (32 * W) := by
    simp only [NobleBoundedBreakSem.evalSWBreakStmt, upd_apply, Nat.reduceBEq, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, h36, evalScalarBinOp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, w, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show W < 2^64 by omega), Nat.mod_eq_of_lt (show 32 < 2^64 by decide),
      Nat.mul_comm, Nat.mod_eq_of_lt hW]
  rw [h49, toNat_w hW]
  exact Nat.le_refl _

private theorem evalSegs_branch6_le (env : SEnv) (mw : World) :
    evalSegs branch6 env mw ≤ (env 2).toNat + (env 3).toNat + 4 := by
  unfold branch6
  have h1 : evalSegs (.pair (.binOp .sub 55 16 2) (.pair (.binOp .shl 56 5 55) (.forLoop 2 57 loop4)))
      env mw ≤ (env 2).toNat + 2 := by
    apply evalSegs_pair_noLoops_left_le (by decide)
    apply evalSegs_pair_noLoops_left_le (by decide)
    apply evalSegs_forLoop_noLoops_le (by decide)
    rw [preserves_slot (by decide), preserves_slot (by decide)]
    exact Nat.le_refl _
  have h2 : evalSegs (.pair (.setConst 63 0xffffffffffffffff#64) (.pair (.setConst 64 0x0#64) (.forLoop 3 65 loop5)))
      (NobleBoundedBreakSem.evalSWBreakStmt []
        (.pair (.binOp .sub 55 16 2) (.pair (.binOp .shl 56 5 55) (.forLoop 2 57 loop4))) env mw).1
      (NobleBoundedBreakSem.evalSWBreakStmt []
        (.pair (.binOp .sub 55 16 2) (.pair (.binOp .shl 56 5 55) (.forLoop 2 57 loop4))) env mw).2.1
      ≤ (env 3).toNat + 2 := by
    apply evalSegs_pair_noLoops_left_le (by decide)
    apply evalSegs_pair_noLoops_left_le (by decide)
    apply evalSegs_forLoop_noLoops_le (by decide)
    rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide)]
    exact Nat.le_refl _
  have := evalSegs_pair_le h1 h2
  omega

private theorem evalSegs_branch8_le (env : SEnv) (mw : World) :
    evalSegs branch8 env mw ≤ (env 3).toNat + 2 :=
  evalSegs_forLoop_noLoops (cnt := 3) (it := 102) (body := loop8) (by decide) env mw

private theorem evalSegs_loop9_le (env : SEnv) (mw : World) :
    evalSegs loop9 env mw ≤ (env 153).toNat + 2 := by
  unfold loop9
  rw [evalSegs_pair_noLoops_right (by decide)]
  rw [evalSegs_pair_noLoops_right (by decide)]
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  rw [evalSegs_pair_noLoops_right (by decide)]
  apply evalSegs_forLoop_noLoops_le (by decide)
  rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide)]
  exact Nat.le_refl _

private theorem evalSegs_branch9_le {W : Nat} {env : SEnv} {mw : World}
    (h36 : env 36 = w W) (h5 : env 5 = 1#64) (hW1 : 1 ≤ W) (hW : W < 2^64) :
    evalSegs branch9 env mw ≤ (env 3).toNat * (W + 2) + 2 := by
  unfold branch9
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  let r1 := NobleBoundedBreakSem.evalSWBreakStmt []
    (.pair (.binOp .sub 153 36 5) (.pair (.binOp .shl 154 36 7) (.copy 155 4))) env mw
  let r2 := NobleBoundedBreakSem.evalSWBreakStmt [] (.copy 156 4) r1.1 r1.2.1
  let r3 := NobleBoundedBreakSem.evalSWBreakStmt [] (.copy 157 4) r2.1 r2.2.1
  change evalSegs (.forLoop 3 158 loop9) r3.1 r3.2.1 ≤ (env 3).toNat * (W + 2) + 2
  have h3 : r3.1 3 = env 3 := by
    show (NobleBoundedBreakSem.evalSWBreakStmt [] (.copy 157 4) r2.1 r2.2.1).1 3 = env 3
    rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide)]
  have h153 : r3.1 153 = w (W - 1) := by
    show (NobleBoundedBreakSem.evalSWBreakStmt [] (.copy 157 4) r2.1 r2.2.1).1 153 = w (W - 1)
    simp only [r2, r1, NobleBoundedBreakSem.evalSWBreakStmt, upd_apply, Nat.reduceBEq, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, h36, h5, evalScalarBinOp]
    exact sub_one_w hW1 hW
  simp only [evalSegs, h3]
  have hiter := iterSegs_bound (NobleBoundedBreakSem.evalSWBreakStmt [] loop9) (evalSegs loop9)
    158 (W + 1) (fun e _ => e 153 = w (W - 1))
    (fun _ e w' he => by
      refine ⟨?_, ?_⟩
      · have := evalSegs_loop9_le e w'
        rw [he, toNat_w (by omega)] at this
        omega
      · intro _
        simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [preserves_slot (by decide), he])
    0 (env 3).toNat (X86_64CallLinkSem.updateSlot r3.1 158 0#64) r3.2.1
    (by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h153])
  rw [show W + 1 + 1 = W + 2 by omega] at hiter
  omega

private theorem evalSegs_branch7_le {W : Nat} {env : SEnv} {mw : World}
    (h36 : env 36 = w W) (h5 : env 5 = 1#64) (hW1 : 1 ≤ W) (hW : W < 2^64) :
    evalSegs branch7 env mw ≤ (env 2).toNat + W + (env 3).toNat * (W + 2) + 6 := by
  unfold branch7
  have h1 : evalSegs (.pair (.forLoop 2 86 loop6) (.pair (.binOp .shl 96 36 11) (.binOp .add 97 28 96)))
      env mw ≤ (env 2).toNat + 2 := by
    rw [evalSegs_pair_noLoops_right (by decide)]
    exact evalSegs_forLoop_noLoops (cnt := 2) (it := 86) (body := loop6) (by decide) env mw
  let r1 := NobleBoundedBreakSem.evalSWBreakStmt []
    (.pair (.forLoop 2 86 loop6) (.pair (.binOp .shl 96 36 11) (.binOp .add 97 28 96))) env mw
  have hr1_3 : r1.1 3 = env 3 := preserves_slot (by decide) env mw
  have hr1_5 : r1.1 5 = 1#64 := (preserves_slot (by decide) env mw).trans h5
  have hr1_36 : r1.1 36 = w W := (preserves_slot (by decide) env mw).trans h36
  have h2 : evalSegs (.pair (.copy 98 4) (.forLoop 36 99 loop7)) r1.1 r1.2.1 ≤ W + 2 := by
    apply evalSegs_pair_noLoops_left_le (by decide)
    apply evalSegs_forLoop_noLoops_le (by decide)
    rw [preserves_slot (by decide), hr1_36, toNat_w hW]
    exact Nat.le_refl _
  let r2 := NobleBoundedBreakSem.evalSWBreakStmt []
    (.pair (.copy 98 4) (.forLoop 36 99 loop7)) r1.1 r1.2.1
  have hr2_3 : r2.1 3 = env 3 := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_3
  have hr2_5 : r2.1 5 = 1#64 := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_5
  have hr2_36 : r2.1 36 = w W := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_36
  have h3 : evalSegs (.pair (.binOp .eq 101 36 6) (.ifNz 101 branch8 branch9)) r2.1 r2.2.1 ≤
      (env 3).toNat * (W + 2) + 2 := by
    apply evalSegs_pair_noLoops_left_le (by decide)
    let r3 := NobleBoundedBreakSem.evalSWBreakStmt [] (.binOp .eq 101 36 6) r2.1 r2.2.1
    have hr3_3 : r3.1 3 = env 3 := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_3
    have hr3_5 : r3.1 5 = 1#64 := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_5
    have hr3_36 : r3.1 36 = w W := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_36
    change evalSegs (.ifNz 101 branch8 branch9) r3.1 r3.2.1 ≤ _
    simp only [evalSegs]
    split
    · have hb8 := evalSegs_branch8_le r3.1 r3.2.1
      rw [hr3_3] at hb8
      have : (env 3).toNat ≤ (env 3).toNat * (W + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hb9 := evalSegs_branch9_le (mw := r3.2.1) hr3_36 hr3_5 hW1 hW
      rwa [hr3_3] at hb9
  have h23 := evalSegs_pair_le h2 h3
  have hall := evalSegs_pair_le h1 h23
  omega

private theorem evalSegs_branch3_le {m n : Nat} {env : SEnv} {mw : World}
    (h2 : env 2 = w m) (h3 : env 3 = w n) (h5 : env 5 = 1#64) (h9 : env 9 = 6#64)
    (h14 : env 14 = 63#64) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ 1073741823) :
    evalSegs branch3 env mw ≤ 2 * m + n * ((m + 63) / 64 + 3) + 33 * ((m + 63) / 64) + 10 := by
  let W := (m + 63) / 64
  have hW1 : 1 ≤ W := by omega
  have hW32 : 32 * W < 2^64 := by omega
  have hW64 : W < 2^64 := by omega
  unfold branch3
  apply evalSegs_pair_noLoops_left_le (by decide)
  let pre := SWBreakStmt.pair (.pair (.binOp .add 35 2 14) (.binOp .shr 36 35 9))
    (.pair (.binOp .sub 37 2 5) (.pair (.binOp .band 38 37 14) (.binOp .ult 39 3 15)))
  let r1 := NobleBoundedBreakSem.evalSWBreakStmt [] pre env mw
  have hr1_2 : r1.1 2 = w m := (preserves_slot (by decide) env mw).trans h2
  have hr1_3 : r1.1 3 = w n := (preserves_slot (by decide) env mw).trans h3
  have hr1_5 : r1.1 5 = 1#64 := (preserves_slot (by decide) env mw).trans h5
  have hr1_36 : r1.1 36 = w W := by
    have ha35 : w m + 63#64 = w (m + 63) := w_add _ _
    have hs36 : w (m + 63) >>> 6 = w W := shr6 (by omega)
    simp only [r1, pre, NobleBoundedBreakSem.evalSWBreakStmt, upd_apply, Nat.reduceBEq,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h2, h9, h14, evalScalarBinOp,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ha35, hs36]
  have hclr : evalSegs (.pair (.ifNz 39 branch4 branch5) (.copy 53 2)) r1.1 r1.2.1 ≤
      m + n + 32 * W + 4 := by
    rw [evalSegs_pair_noLoops_right (by decide)]
    simp only [evalSegs]
    split
    · have hb4 := evalSegs_branch4_le r1.1 r1.2.1
      rw [hr1_2, hr1_3, toNat_w (by omega), toNat_w (by omega)] at hb4
      omega
    · have hb5 := evalSegs_branch5_le (mw := r1.2.1) hr1_36 hW32
      omega
  let r2 := NobleBoundedBreakSem.evalSWBreakStmt [] (.pair (.ifNz 39 branch4 branch5) (.copy 53 2)) r1.1 r1.2.1
  have hr2_2 : r2.1 2 = w m := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_2
  have hr2_3 : r2.1 3 = w n := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_3
  have hr2_5 : r2.1 5 = 1#64 := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_5
  have hr2_36 : r2.1 36 = w W := (preserves_slot (by decide) r1.1 r1.2.1).trans hr1_36
  have hwrds : evalSegs (.pair (.binOp .eq 54 36 5) (.pair (.ifNz 54 branch6 branch7) (.copy 22 53)))
      r2.1 r2.2.1 ≤ m + W + n * (W + 2) + 6 := by
    apply evalSegs_pair_noLoops_left_le (by decide)
    rw [evalSegs_pair_noLoops_right (by decide)]
    let r3 := NobleBoundedBreakSem.evalSWBreakStmt [] (.binOp .eq 54 36 5) r2.1 r2.2.1
    have hr3_2 : r3.1 2 = w m := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_2
    have hr3_3 : r3.1 3 = w n := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_3
    have hr3_5 : r3.1 5 = 1#64 := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_5
    have hr3_36 : r3.1 36 = w W := (preserves_slot (by decide) r2.1 r2.2.1).trans hr2_36
    change evalSegs (.ifNz 54 branch6 branch7) r3.1 r3.2.1 ≤ _
    simp only [evalSegs]
    split
    · have hb6 := evalSegs_branch6_le r3.1 r3.2.1
      rw [hr3_2, hr3_3, toNat_w (by omega), toNat_w (by omega)] at hb6
      have : n ≤ n * (W + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hb7 := evalSegs_branch7_le (mw := r3.2.1) hr3_36 hr3_5 hW1 hW64
      rw [hr3_2, hr3_3, toNat_w (by omega), toNat_w (by omega)] at hb7
      exact hb7
  have hall := evalSegs_pair_le hclr hwrds
  have hmul : n * (W + 3) = n * (W + 2) + n := by
    rw [show W + 3 = (W + 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  change evalSegs _ r1.1 r1.2.1 ≤ 2 * m + n * (W + 3) + 33 * W + 10
  omega

private theorem evalSegs_branch1_le {m n : Nat} {env : SEnv} {mw : World}
    (h2 : env 2 = w m) (h3 : env 3 = w n) (h5 : env 5 = 1#64) (h9 : env 9 = 6#64)
    (h14 : env 14 = 63#64) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ 1073741823) :
    evalSegs branch1 env mw ≤ 2 * m + n * ((m + 63) / 64 + 3) + 33 * ((m + 63) / 64) + 10 := by
  unfold branch1
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  simp only [evalSegs]
  split
  · refine Nat.le_trans (evalSegs_branch2_le _ _) ?_
    rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide), h3,
      toNat_w (by omega)]
    have : n ≤ n * ((m + 63) / 64 + 3) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · apply evalSegs_branch3_le (m := m) (n := n)
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide), h2]
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide), h3]
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide), h5]
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide), h9]
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide), h14]
    · exact hm1
    · exact hmn
    · exact hn

private theorem evalSegs_branch0_le {m n : Nat} {env : SEnv} {mw : World}
    (h2 : env 2 = w m) (h3 : env 3 = w n) (h4 : env 4 = 0#64) (h5 : env 5 = 1#64)
    (h9 : env 9 = 6#64) (h14 : env 14 = 63#64) (hmn : m ≤ n) (hn : n ≤ 1073741823) :
    evalSegs branch0 env mw ≤ 2 * m + n * ((m + 63) / 64 + 3) + 33 * ((m + 63) / 64) + 10 := by
  unfold branch0
  apply evalSegs_pair_noLoops_left_le (by decide)
  simp only [evalSegs]
  split
  · exact Nat.zero_le _
  · rename_i hne0
    have hm1 : 1 ≤ m := by
      by_cases hm0 : m = 0
      · simp only [NobleBoundedBreakSem.evalSWBreakStmt, upd_apply, beq_self_eq_true, ↓reduceIte,
          h2, h4, hm0, evalScalarBinOp] at hne0
        cases hne0 (by decide)
      · omega
    apply evalSegs_branch1_le (m := m) (n := n)
    · rw [preserves_slot (by decide), h2]
    · rw [preserves_slot (by decide), h3]
    · rw [preserves_slot (by decide), h5]
    · rw [preserves_slot (by decide), h9]
    · rw [preserves_slot (by decide), h14]
    · exact hm1
    · exact hmn
    · exact hn

/-- ONE shared source-level bound theorem for Myers: bounds `sourceMeasure source`
as a closed-form expression in `a.m`, `a.n`, and `W = (a.m + 63) / 64`, independent
of native layout. Both `NobleRegMyersComplete` and `NobleSupMyersComplete` instantiate
this single theorem directly without writing per-build bound proofs. -/
theorem source_measure_bound {a : Call} (hv : valid contract a = true) (mem0 : SMem) :
    sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) mem0 ≤
      myersSourceBound a.m a.n := by
  obtain ⟨-, -, hmn, hnb⟩ := valid_extent hv
  have regs : (a.regs .rdx).toNat = a.m ∧ (a.regs .rcx).toNat = a.n := by
    have h := hv
    simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega
  have hrdx : a.regs .rdx = w a.m := BitVec.eq_of_toNat_eq (by rw [regs.1, toNat_w (by omega)])
  have hrcx : a.regs .rcx = w a.n := BitVec.eq_of_toNat_eq (by rw [regs.2, toNat_w (by omega)])
  unfold sourceMeasure myersSourceBound
  dsimp only
  let env0 := X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
  suffices h : evalSegs source.body env0 ⟨mem0⟩ ≤
      2 * a.m + a.n * ((a.m + 63) / 64 + 3) + 33 * ((a.m + 63) / 64) + 10 from
    Nat.succ_le_succ h
  unfold source
  dsimp only
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  apply evalSegs_pair_noLoops_left_le (by decide)
  simp only [evalSegs]
  split
  · apply evalSegs_branch0_le (m := a.m) (n := a.n)
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide),
        preserves_slot (by decide), preserves_slot (by decide)]
      exact hrdx
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide),
        preserves_slot (by decide), preserves_slot (by decide)]
      exact hrcx
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide),
        preserves_slot (by decide)]
      rfl
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide),
        preserves_slot (by decide)]
      rfl
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide),
        preserves_slot (by decide)]
      rfl
    · rw [preserves_slot (by decide), preserves_slot (by decide), preserves_slot (by decide)]
      rfl
    · exact hmn
    · exact hnb
  · exact Nat.zero_le _

end NobleByteLev.Myers.Reg
