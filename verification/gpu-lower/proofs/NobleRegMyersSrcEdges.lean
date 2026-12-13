import NobleRegMyersSrcBase

/-!
The source program on the empty and one-byte patterns, and the frame of
facts every later region keeps.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- Statement-list evaluation, one statement at a time. -/
syntax "run_src" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| run_src $[$loc]?) => `(tactic| simp only [el_pair, flatS, List.cons_append,
      List.nil_append, List.append_nil, el_nop, el_set, el_copy, el_bin, el_load, el_store, el_if, el_brk,
      el_nil] $[$loc]?)

theorem byteW_inj {x y : UInt8} (h : byteW x = byteW y) : x = y := by
  apply UInt8.toNat_inj.mp
  have := congrArg BitVec.toNat h
  simp only [byteW, BitVec.toNat_setWidth, UInt8.toNat_toBitVec] at this
  rwa [Nat.mod_eq_of_lt (by have := x.toNat_lt; omega),
    Nat.mod_eq_of_lt (by have := y.toNat_lt; omega)] at this

theorem eq_byte (x y : UInt8) :
    evalScalarBinOp .eq (byteW x) (byteW y) = w (x == y).toNat := by
  simp only [evalScalarBinOp]
  by_cases e : x = y
  · subst e; simp [w]
  · have : (byteW x == byteW y) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => e (byteW_inj h)
    have e' : (x == y) = false := by simp [e]
    simp [this, e', w]

/-! ### One pattern byte: loop 0 -/

/-- At the head of loop 0 after `k` text bytes without a hit. -/
structure Scan (a : Call) (x0 : UInt8) (k : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop where
  fix : Fixed a ptrs env
  mem : CallMem a mw.mem
  ok : g.ok = true
  pat : env 30 = byteW x0
  hit : env 31 = 0#64
  ctr : env 32 = BitVec.ofNat 64 k
  miss : ∀ i b, i < k → a.y[i]? = some b → b ≠ x0

/-- After loop 0: whether the byte occurs in the text. -/
def ScanOut (a : Call) (x0 : UInt8) (env : SEnv) (_mw : World) (g : Gh) : Prop :=
  Fixed a ptrs env ∧ g.ok = true ∧ env 31 = w (a.y.any (· == x0)).toNat

theorem scan_step {a : Call} (hv : valid layout a = true) {x0 : UInt8} {k : Nat} {env : SEnv}
    {mw : World} {g : Gh} (hk : k < a.n) (h : Scan a x0 k env mw g) :
    let r := stepG (evalG a (layout.space a.m) loop0) 32 (BitVec.ofNat 64 k) env mw g
    (r.2.2.1 = .cont ∧ Scan a x0 (k+1) r.1 r.2.1 r.2.2.2) ∨
      (r.2.2.1 = .brk ∧ ScanOut a x0 r.1 r.2.1 r.2.2.2) := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.y[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ha, hin, hgc⟩ := yptr_byte hv hc
  have hwk : BitVec.ofNat 64 k = w k := rfl
  obtain ⟨hld, hok⟩ := ld_byte (L := layout) hv h.mem g hin
  have h27 : env 27 = a.yptr := h.fix.get (k := 27) (by decide)
  have hget : a.input[a.yo + k] = c := by
    rw [Array.getElem?_eq_getElem hin] at hgc
    exact Option.some.inj hgc
  have hb : evalG a (layout.space a.m) loop0 env mw g =
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot env 33 (byteW c)) 34 (w (c == x0).toNat)) 31 (w (c == x0).toNat),
        mw, if c == x0 then .brk else .cont, g.load a (layout.space a.m) .ram (a.io + w (a.yo + k)) 1) := by
    rw [← evalListG_single]
    unfold loop0
    run_src
    simp only [h27, h.ctr, hwk, ha, hld, upd_apply, h.pat, Nat.reduceBEq, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, hget, eq_byte]
    cases (c == x0) <;> rfl
  have hok1 : (g.load a (layout.space a.m) .ram (a.io + w (a.yo + k)) 1).ok = true := by
    rw [show (1 : Nat) = LoadWidth.byteWidth .u8 from rfl, hok, h.ok]
  have hfix : Fixed a ptrs (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
      (X86_64CallLinkSem.updateSlot env 33 (byteW c)) 34 (w (c == x0).toNat)) 31 (w (c == x0).toNat)) :=
    ((h.fix.upd (k := 33) rfl _).upd (k := 34) rfl _).upd (k := 31) rfl _
  intro r
  have hst : r = stepG (fun e m g0 => evalG a (layout.space a.m) loop0 e m g0) 32 (BitVec.ofNat 64 k) env mw g :=
    rfl
  by_cases e : c = x0
  · subst e
    right
    have hr : r = (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot env 33 (byteW c)) 34 (w (c == c).toNat)) 31 (w (c == c).toNat),
        mw, .brk, g.load a (layout.space a.m) .ram (a.io + w (a.yo + k)) 1) := by
      rw [hst]; simp only [stepG, hb, beq_self_eq_true, ↓reduceIte]
    rw [hr]
    refine ⟨rfl, hfix, hok1, ?_⟩
    have hany : a.y.any (· == c) = true := List.any_eq_true.mpr ⟨c, List.mem_of_getElem? hc, by simp⟩
    simp only [upd_apply, beq_self_eq_true, ↓reduceIte, hany]
  · left
    have ne : (c == x0) = false := by simp [e]
    have hr : r = (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot env 33 (byteW c)) 34 (w (c == x0).toNat)) 31 (w (c == x0).toNat))
          32 (BitVec.ofNat 64 k + 1#64),
        mw, .cont, g.load a (layout.space a.m) .ram (a.io + w (a.yo + k)) 1) := by
      rw [hst]; simp only [stepG, hb, ne, Bool.false_eq_true, ↓reduceIte]
    rw [hr]
    refine ⟨rfl, hfix.upd (k := 32) rfl _, h.mem, hok1, ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.pat
    · simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, ne]; rfl
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro i b hi hb'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact h.miss i b lt hb'
      · rw [hc] at hb'; cases hb'; exact e

theorem scan_done {a : Call} (hv : valid layout a = true) {x0 : UInt8} {env : SEnv} {mw : World}
    {g : Gh} (h : Scan a x0 a.n env mw g) : ScanOut a x0 env mw g := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  refine ⟨h.fix, h.ok, ?_⟩
  have none : a.y.any (· == x0) = false := by
    rw [List.any_eq_false]
    intro b mem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < a.n := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
    simpa using h.miss i b lt hi
  rw [h.hit, none]
  rfl

/-- One pattern byte: the distance is the text length, less one on a hit. -/
theorem branch2_run {a : Call} (hv : valid layout a = true) (hm1 : a.m = 1) {env : SEnv}
    {mw : World} {g : Gh} (hfix : Fixed a ptrs env) (hmem : CallMem a mw.mem) (hok : g.ok = true) :
    (evalG a (layout.space a.m) branch2 env mw g).2.2.1 = .cont ∧
      (evalG a (layout.space a.m) branch2 env mw g).1 22 = w (D a.x a.y) ∧
      (evalG a (layout.space a.m) branch2 env mw g).2.2.2.ok = true := by
  obtain ⟨hx, hy, hmn, -⟩ := valid_extent hv
  have hn := n_small hv
  obtain ⟨x0, hx0⟩ : ∃ x0, a.x[0]? = some x0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hxs : a.x = [x0] := by
    match e : a.x with
    | [] => rw [e] at hx; simp at hx; omega
    | [c] => rw [e] at hx0; cases hx0; rfl
    | _ :: _ :: _ => rw [e] at hx; simp at hx; omega
  obtain ⟨hax, hinx, hgx⟩ := xptr_byte hv hx0
  obtain ⟨hld, hok0⟩ := ld_byte (L := layout) hv hmem g hinx
  have hgetx : a.input[a.xo + 0] = x0 := by
    rw [Array.getElem?_eq_getElem hinx] at hgx
    exact Option.some.inj hgx
  have h26 : env 26 = a.xptr := hfix.get (k := 26) (by decide)
  have h4 : env 4 = 0#64 := hfix.get (k := 4) (by decide)
  have h3 : env 3 = w a.n := hfix.get (k := 3) (by decide)
  have hx0w : a.xptr + 0#64 = a.io + w (a.xo + 0) := by rw [← hax]
  rw [← evalListG_single]
  unfold branch2
  run_src
  rw [el_loop]
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h26, h4, hx0w,
    hld, hgetx]
  -- the scan
  let env1 := X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 30 (byteW x0)) 31 0#64
  let g1 := g.load a (layout.space a.m) .ram (a.io + w (a.xo + 0)) (LoadWidth.byteWidth .u8)
  have hscan0 : Scan a x0 0 (X86_64CallLinkSem.updateSlot env1 32 0#64) mw g1 := by
    refine ⟨((hfix.upd (k := 30) rfl _).upd (k := 31) rfl _).upd (k := 32) rfl _, hmem,
      by simp only [g1, hok0, hok], ?_, ?_, rfl, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · simp only [env1, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    · simp only [env1, upd_apply, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hN : (env1 3).toNat = a.n := by
    simp only [env1, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h3]
    exact toNat_w (by omega)
  have hout := iter_brk (step := stepG (evalG a (layout.space a.m) loop0) 32) (N := a.n)
    (Scan a x0) (ScanOut a x0) (fun k e m g0 hk hs => scan_step hv hk hs)
    (fun e m g0 hs => scan_done hv hs) (a.n - 0) 0 _ mw g1 rfl (Nat.zero_le _) hscan0
  rw [Nat.sub_zero, ← hN] at hout
  obtain ⟨hfix2, hok2, h31⟩ := hout
  have e31 : (loopRes a (layout.space a.m) 3 32 loop0
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 30 (byteW x0)) 31 0#64) mw
      (g.load a (layout.space a.m) .ram (a.io + w (a.xo + 0)) (LoadWidth.byteWidth .u8))).1 31 =
        w (a.y.any (· == x0)).toNat := h31
  have e3 : (loopRes a (layout.space a.m) 3 32 loop0
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 30 (byteW x0)) 31 0#64) mw
      (g.load a (layout.space a.m) .ram (a.io + w (a.xo + 0)) (LoadWidth.byteWidth .u8))).1 3 = w a.n :=
    hfix2.get (k := 3) (by decide)
  refine ⟨trivial, ?_, hok2⟩
  rw [e3, e31]
  obtain ⟨c, ys, hys⟩ : ∃ c ys, a.y = c :: ys := by
    cases e' : a.y with
    | nil => rw [e'] at hy; simp at hy; omega
    | cons c ys => exact ⟨c, ys, rfl⟩
  rw [hxs, hys, ← one_eq, one, ← hys, hy]
  have hb : (a.y.any (· == x0)).toNat ≤ a.n := by
    have : (a.y.any (· == x0)).toNat ≤ 1 := Bool.toNat_le _
    omega
  simp only [evalScalarBinOp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, toNat_w (show a.n < 2^64 by omega),
    toNat_w (show (a.y.any (· == x0)).toNat < 2^64 by have := Bool.toNat_le (a.y.any (· == x0)); omega),
    toNat_w (show a.n - (a.y.any (· == x0)).toNat < 2^64 by omega)]
  omega

end NobleByteLev.Myers.Reg
