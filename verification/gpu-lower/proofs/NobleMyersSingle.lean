import NobleMyersFrame

/-!
One pattern word (2 ≤ m ≤ 64): 0x192 .. 0x2bc. The pattern occupies the top
`m` bits (pad `64 - m`), the equality word of letter `b` is the qword at
`8·b`, and every text byte runs `update blk first b` of `start x = [seed x pad]`.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic -/

private theorem m_lt {a : Call} (hv : valid layout a = true) : a.m < 2^30 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  omega

private theorem n_lt {a : Call} (hv : valid layout a = true) : a.n < 2^30 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

private theorem ones8 : (0xff#8).signExtend 64 = BitVec.allOnes 64 := by decide

private theorem ones32 : (0xffffffff#32).signExtend 64 = BitVec.allOnes 64 := by decide

private theorem xor_lit (x : W) : x ^^^ 18446744073709551615#64 = ~~~x := by
  rw [show (18446744073709551615#64 : W) = BitVec.allOnes 64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not]
  simp [hi]

private theorem xor_ones (x : W) : evalAluOp .bxor x ((0xff#8).signExtend 64) = ~~~x := by
  rw [ones8]; exact xor_lit x

private theorem pad_val {m : Nat} (h : m ≤ 64) :
    evalAluOp .sub ((0x40#32).setWidth 64) (w m) = w (64 - m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalAluOp, BitVec.toNat_sub, w, BitVec.toNat_ofNat]
  rw [show ((0x40#32).setWidth 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega : m < 2^64),
    Nat.mod_eq_of_lt (by omega : 64 - m < 2^64)]
  omega

private theorem r12_val {m : Nat} (h1 : 1 ≤ m) (h : m ≤ 64) :
    evalShiftOp .shl ((0x1#32).setWidth 64) (w (64 - m)).toNat = 1#64 <<< (64 - m) := by
  rw [toNat_w (by omega)]
  simp only [evalShiftOp]
  rw [Nat.mod_eq_of_lt (by omega)]; rfl

private theorem shl_cnt (x : W) {i : Nat} (hi : i < 64) : evalShiftOp .shl x (w i).toNat = x <<< i := by
  rw [toNat_w (by omega)]; simp [evalShiftOp, Nat.mod_eq_of_lt hi]

private theorem byte_off (b : UInt8) : evalShiftOp .shl (byteW b) 3 = w (8 * b.toNat) := by
  rw [byteW_w, shl_w (by decide) (by have := b.toNat_lt; omega)]
  congr 1
  omega

private theorem fits_byte (b : UInt8) (m : Nat) : 8 * b.toNat + 8 ≤ 2048 + 40 * m := by
  have := b.toNat_lt; omega

private theorem disj {i j : Nat} (h : i ≠ j) : 8*i + 8 ≤ 8*j ∨ 8*j + 8 ≤ 8*i := by omega

/-! ### The model word -/

/-- The single block with the given planes. -/
private def blk (a : Call) (P M : W) : Block := ⟨a.x, 64 - a.m, ⟨P, M⟩⟩

private theorem mask_blk (a : Call) (P M : W) (b : UInt8) :
    mask (blk a P M) b = mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b := rfl

/-- What 0x215 .. 0x24c compute: the horizontal planes. -/
private theorem horiz (P M eq : W) :
    evalAluOp .bor M (evalAluOp .bxor (evalAluOp .bor P (evalAluOp .bor (evalAluOp .bxor
      (P + evalAluOp .band eq P) P) eq)) ((0xff#8).signExtend 64)) =
        (horizontal ⟨P, M⟩ eq false).p ∧
    evalAluOp .band P (evalAluOp .bor (evalAluOp .bxor (P + evalAluOp .band eq P) P) eq) =
        (horizontal ⟨P, M⟩ eq false).m := by
  simp only [horizontal, inject, evalAluOp, ones8]
  constructor
  · rw [show (BitVec.allOnes 64 : W) = 18446744073709551615#64 by decide, xor_lit]
    simp [BitVec.add_comm]
  · simp [BitVec.add_comm]

/-- What 0x281 computes: the next planes. -/
private theorem vert (P M eq : W) (h : Plane) (pad : Nat) :
    evalAluOp .band (evalAluOp .bor (evalShiftOp .shl h.p 1) (1#64 <<< pad)) (evalAluOp .bor eq M) =
        (vertical ⟨P, M⟩ h eq first pad).m ∧
    evalAluOp .bor (evalShiftOp .shl h.m 1) (evalAluOp .bxor (evalAluOp .bor (evalAluOp .bor
      (evalShiftOp .shl h.p 1) (1#64 <<< pad)) (evalAluOp .bor eq M)) ((0xff#8).signExtend 64)) =
        (vertical ⟨P, M⟩ h eq first pad).p := by
  simp only [vertical, shiftIn, inject, first, evalAluOp, evalShiftOp, ones8]
  constructor
  · rfl
  · rw [show (BitVec.allOnes 64 : W) = 18446744073709551615#64 by decide, xor_lit]
    simp [BitVec.or_comm]

/-- The outgoing edge of the single block is bit 63 of the horizontal planes. -/
private theorem out63 (a : Call) (P M : W) (b : UInt8) (hm : 2 ≤ a.m) (hx : a.x.length = a.m)
    (h64 : a.m ≤ 64) :
    (update (blk a P M) first b).2 =
      ⟨(horizontal ⟨P, M⟩ (mask (blk a P M) b) false).p.getLsbD 63,
        (horizontal ⟨P, M⟩ (mask (blk a P M) b) false).m.getLsbD 63⟩ := by
  have hl : (blk a P M).x.length = a.m := hx
  have hp : (blk a P M).pad = 64 - a.m := rfl
  unfold update
  dsimp only
  rw [hl]
  split
  · rw [show (blk a P M).v = ⟨P, M⟩ from rfl, show first.m = false from rfl, carryOut_eq_mh]
  · obtain ⟨k, hk⟩ : ∃ k, a.m = k + 1 := ⟨a.m - 1, by omega⟩
    rw [hk, incoming, hp, show 64 - a.m + k = 63 by omega]
    rfl

/-! ### The kept part of the state -/

private structure One (a : Call) (s : Cpu) : Prop extends Frame a s where
  one : words a = 1
  two : 2 ≤ a.m
  m : Has s 16 (w a.m)
  yb : Has s 56 a.yptr
  xb : s.r .r10 = a.xptr
  base : s.r .r15 = a.base

private theorem One.carry {a : Call} {s t : Cpu} (h : One a s) (ok : t.ok = true)
    (live : t.returned = s.returned) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (r10 : t.r .r10 = s.r .r10) (r15 : t.r .r15 = s.r .r15)
    (stk : ∀ k, k ≠ 96 → k ≠ 56 → t.stack k = s.stack k) (sz : t.scratch.size = s.scratch.size) :
    One a t where
  toFrame := h.toFrame.carry ok live sp bp (fun k _ hk => stk k (by omega) (by omega)) sz
  one := h.one
  two := h.two
  m := by unfold Has; rw [stk _ (by decide) (by decide)]; exact h.m
  yb := by unfold Has; rw [stk _ (by decide) (by decide)]; exact h.yb
  xb := r10.trans h.xb
  base := r15.trans h.base

private theorem One.compact {a : Call} {s : Cpu} (h : One a s) : One a (compact layout s) where
  toFrame := h.toFrame.compact
  one := h.one
  two := h.two
  m := h.m.compact (by decide) (by decide)
  yb := h.yb.compact (by decide) (by decide)
  xb := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.xb
  base := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.base

private theorem One.with_pc {a : Call} {s : Cpu} (h : One a s) (pc : Nat) : One a {s with pc} :=
  h.carry h.ok rfl rfl rfl rfl rfl (fun _ _ _ => rfl) rfl

private theorem One.m64 {a : Call} {s : Cpu} (h : One a s) : a.m ≤ 64 := by
  have := h.one; unfold words at this; omega

/-! ### 0x192 and 0x1a5 -/

/-- The table of the first `i` pattern bytes, for every letter that is read. -/
private def Tab (a : Call) (i : Nat) (buf : Buf) : Prop :=
  ∀ b, (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
    loadBytes buf (8 * b.toNat) 8 = some (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ b)

/-- At 0x1c3 after `i` pattern bytes. -/
private structure Pop (a : Call) (i : Nat) (s : Cpu) : Prop extends One a s where
  pc : s.pc = 451
  le : i ≤ a.m
  r9 : s.r .r9 = w i
  lead : s.r .r12 = 1#64 <<< (64 - a.m)
  score : Has s 48 (w a.m)
  tab : Tab a i s.scratch

private theorem start192 {a : Call} {s : Cpu} (h : Cleared a s)
    (hw : words a = 1) : ∃ t, Path layout a 2 s t ∧ Pop a 0 t := by
  have m64 : s.stack 64 = some (w a.m) := h.m
  have w80 : s.stack 80 = some (w (words a)) := h.ws
  have ok1 : (j192 a s).ok = true := by
    rw [j192_eq]
    simp [s192_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide),
      h.inFrame (d := 48) (by decide) (by decide) (by decide),
      h.inFrame (d := 32) (by decide) (by decide) (by decide), m64, w80]
  have t1 := tick192_fall a s (by rw [h.ws.val, hw, ne_w (by decide) (by decide)]; decide)
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have o1 : One a (j192 a s) :=
    ⟨h.toFrame.carry ok1 (by rw [j192_eq, s192_returned])
      (by rw [j192_eq, s192_keep a s .rsp (by decide)]) (by rw [j192_eq, s192_keep a s .rbp (by decide)])
      (fun k _ hk => by rw [j192_eq, s192_stack_keep a s k (by omega)]) (by rw [j192_eq, s192_scratch]),
      hw, h.two, (by show (j192 a s).stack 64 = _; rw [j192_eq, s192_stack_keep a s 64 (by decide)]; exact h.m),
      (by show (j192 a s).stack 104 = _; rw [j192_eq, s192_stack_keep a s 104 (by decide)]; exact h.yb),
      (by rw [j192_eq, s192_keep a s .r10 (by decide)]; exact h.xb),
      (by rw [j192_eq, s192_keep a s .r15 (by decide)]; exact h.base)⟩
  have sc1 : Has (j192 a s) 48 (w a.m) := by
    show (j192 a s).stack 96 = _
    rw [j192_eq, s192_slot96, h.m.val]
  -- 0x1a5
  have h64 := o1.m64
  have m64' : (j192 a s).stack 64 = some (w a.m) := o1.m
  have ok2 : (s1a5 a (j192 a s)).ok = true := by
    simp [s1a5_ok, o1.ok, o1.inFrame (d := 16) (by decide) (by decide) (by decide), m64']
  have p2 := step1 o1.toFrame (show (j192 a s).pc = 421 by rw [j192_eq, s192_pc])
    (by rw [tick1a5]; exact ok2)
  rw [tick1a5] at p2
  refine ⟨_, p1.cat p2, ⟨o1.carry ok2 (s1a5_returned a _)
    (s1a5_keep a _ .rsp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s1a5_keep a _ .rbp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s1a5_keep a _ .r10 (by decide) (by decide) (by decide) (by decide) (by decide))
    (s1a5_keep a _ .r15 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun _ _ _ => by rw [s1a5_stack]) (by rw [s1a5_scratch]), s1a5_pc a _, Nat.zero_le _,
    by rw [s1a5_r9], ?_, ?_, ?_⟩⟩
  · rw [s1a5_r12, o1.m.val, pad_val h64, r12_val (by have := o1.two; omega) h64]
  · show (s1a5 a (j192 a s)).stack 96 = _
    rw [s1a5_stack]; exact sc1
  · intro b which
    rw [s1a5_scratch, j192_eq, s192_scratch, show a.x.take 0 = [] from rfl, mask_nil]
    have := h.zero b 0 (by rw [hw]; decide) which
    rwa [hw, show 8 * (b.toNat * 1 + 0) = 8 * b.toNat by omega] at this

/-! ### Populate the table (0x1c3 .. 0x1ef) -/

private theorem ok1c3 {a : Call} {s : Cpu} (h : One a s) : (j1c3 a s).ok = true := by
  have m64 : s.stack 64 = some (w a.m) := h.m
  rw [j1c3_eq]
  simp [s1c3_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide), m64]

private theorem one1c3 {a : Call} {s : Cpu} (h : One a s) : One a (j1c3 a s) :=
  h.carry (ok1c3 h) (by rw [j1c3_eq, s1c3_returned]) (by rw [j1c3_eq, s1c3_keep a s .rsp (by decide)])
    (by rw [j1c3_eq, s1c3_keep a s .rbp (by decide)]) (by rw [j1c3_eq, s1c3_keep a s .r10 (by decide)])
    (by rw [j1c3_eq, s1c3_keep a s .r15 (by decide)]) (fun _ _ _ => by rw [j1c3_eq, s1c3_stack])
    (by rw [j1c3_eq, s1c3_scratch])

set_option maxHeartbeats 1000000 in
/-- 0x1cc: OR the pattern bit into the letter's word. -/
private theorem pop1cc {a : Call} {s : Cpu} {c : UInt8} {i : Nat} {old : W}
    (hv : valid layout a = true) (h : One a s) (pc : s.pc = 460)
    (byte : loadHeap a s (s.r .r10 + s.r .r9) true = some (byteW c))
    (word : loadHeap a s (s.r .r15 + evalShiftOp .shl (byteW c) 3) false = some old)
    (r9 : s.r .r9 = w i) (hi : i < 64) :
    ∃ t, Path layout a 1 s t ∧ One a t ∧ t.pc = 495 ∧ t.r .r9 = s.r .r9 ∧ t.r .r12 = s.r .r12 ∧
      t.stack = s.stack ∧ t.scratch = writeBytes (8 * c.toNat) (old ||| s.r .r12 <<< i) 8 s.scratch := by
  have ok : (s1cc a s).ok = true := by simp [s1cc_ok, h.ok, byte, word]
  have rdi : (s1cc a s).r .rdi = old ||| s.r .r12 <<< i := by
    rw [s1cc_rdi, byte, Option.getD_some, word, Option.getD_some, r9, shl_cnt _ hi]
    rfl
  have eff : effective (s1cc a s) ⟨.r15, some .r8, 0x0#64⟩ = a.base + w (8 * c.toNat) := by
    show (s1cc a s).r .r15 + (s1cc a s).r .r8 = _
    rw [s1cc_keep a s .r15 (by decide) (by decide) (by decide) (by decide) (by decide), h.base,
      s1cc_r8, byte, Option.getD_some, byte_off]
  have st := store_scratch (r := .rdi) hv (show Gpr.r15 ≠ Gpr.rbp by decide) eff
    (by rw [s1cc_scratch]; exact h.size) (fits_byte c a.m)
  have t : tick layout a 460 s =
      {s1cc a s with scratch := writeBytes (8 * c.toNat) ((s1cc a s).r .rdi) 8 (s1cc a s).scratch} := by
    rw [tick1cc, st, shrink_fwd]; show 460 < (s1cc a s).pc; rw [s1cc_pc]; decide
  have p := step1 h.toFrame pc (by rw [t]; exact ok)
  rw [t] at p
  dsimp only at p
  refine ⟨_, p, h.carry ok (s1cc_returned a s)
    (s1cc_keep a s .rsp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s1cc_keep a s .rbp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s1cc_keep a s .r10 (by decide) (by decide) (by decide) (by decide) (by decide))
    (s1cc_keep a s .r15 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun _ _ _ => by rw [s1cc_stack]) (by simp only [writeBytes_size, s1cc_scratch]), s1cc_pc a s,
    s1cc_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide),
    s1cc_keep a s .r12 (by decide) (by decide) (by decide) (by decide) (by decide),
    s1cc_stack a s, ?_⟩
  rw [rdi, s1cc_scratch]

/-- The new mask word of the letter just populated. -/
private theorem tab_step {a : Call} {i : Nat} {c : UInt8} {buf : Buf} (hx : a.x.length = a.m)
    (lt : i < a.m) (hc : a.x[i]? = some c) (tab : Tab a i buf) (sz : 2048 ≤ buf.size) :
    Tab a (i+1) (writeBytes (8 * c.toNat)
      (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c ||| 1#64 <<< (64 - a.m) <<< i) 8 buf) := by
  have take : a.x.take (i+1) = a.x.take i ++ [c] := by
    rw [List.take_add_one, hc]; rfl
  have len : (a.x.take i).length = i := by simp; omega
  intro b which
  by_cases e : b = c
  · subst e
    rw [roundtrip8 _ _ _ (by have := fits_byte b 0; omega), take, mask_snoc, len,
      BitVec.shiftLeft_add]
    simp
  · rw [preserve _ _ _ _ _ _ (disj (fun hh => e (UInt8.toNat_inj.mp (by omega)))), tab b which,
      take, mask_snoc]
    simp [show (c == b) = false by simp; exact fun hh => e hh.symm]

/-- One pattern byte ORs its bit into its letter's word. -/
private theorem pop_step {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : Pop a i s)
    (lt : i < a.m) : ∃ t, Path layout a 3 s t ∧ Pop a (i+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have h64 := h.m64
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cond : evalCond .uge (flagsOfSub (s.r .r9) (s.slot 16)) = false := by
    rw [h.r9, h.m.val, uge_w (by omega) (by omega)]; simp; omega
  have t1 := tick1c3_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1c3 h.toOne)
  rw [t1] at p1
  have o1 := one1c3 h.toOne
  have r9 : (j1c3 a s).r .r9 = w i := by rw [j1c3_eq, s1c3_keep a s .r9 (by decide)]; exact h.r9
  have r12 : (j1c3 a s).r .r12 = 1#64 <<< (64 - a.m) := by
    rw [j1c3_eq, s1c3_keep a s .r12 (by decide)]; exact h.lead
  have scr : (j1c3 a s).scratch = s.scratch := by rw [j1c3_eq, s1c3_scratch]
  have stk : (j1c3 a s).stack = s.stack := by rw [j1c3_eq, s1c3_stack]
  have byte : loadHeap a (j1c3 a s) ((j1c3 a s).r .r10 + (j1c3 a s).r .r9) true = some (byteW c) := by
    rw [o1.xb, r9]; exact readX hv _ hc
  have cmem : c ∈ a.x := List.mem_of_getElem? hc
  have word : loadHeap a (j1c3 a s) ((j1c3 a s).r .r15 + evalShiftOp .shl (byteW c) 3) false =
      some (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c) := by
    rw [o1.base, byte_off, readScratch hv _ (by simp; have := fits_byte c a.m; omega), scr]
    exact h.tab c (.inr (.inl cmem))
  obtain ⟨s2, p2, o2, pc2, r9₂, r12₂, stk₂, scr₂⟩ :=
    pop1cc hv o1 (by rw [j1c3_eq, s1c3_pc]) byte word r9 (by omega)
  have t3 := tick1ef a s2
  have p3 := step1 o2.toFrame pc2 (by rw [t3, compact_ok, s1ef_ok]; exact o2.ok)
  rw [t3] at p3
  have o3 : One a (s1ef a s2) := o2.carry (by rw [s1ef_ok]; exact o2.ok) (s1ef_returned a s2)
    (s1ef_keep a s2 .rsp (by decide)) (s1ef_keep a s2 .rbp (by decide))
    (s1ef_keep a s2 .r10 (by decide)) (s1ef_keep a s2 .r15 (by decide))
    (fun _ _ _ => by rw [s1ef_stack]) (by rw [s1ef_scratch])
  have rr := (compact_preserves layout {s1ef a s2 with pc := 451} 0 (by decide) (by decide)).1
  refine ⟨_, (p1.cat p2).cat p3, ⟨(o3.with_pc 451).compact, rfl, by omega, ?_, ?_, ?_, ?_⟩⟩
  · rw [rr]
    show (s1ef a s2).r .r9 = _
    rw [s1ef_r9, r9₂, r9, w_succ]
  · rw [rr]
    show (s1ef a s2).r .r12 = _
    rw [s1ef_keep a s2 .r12 (by decide), r12₂, r12]
  · apply Has.compact _ (by decide) (by decide)
    show (s1ef a s2).stack 96 = _
    rw [s1ef_stack, stk₂, stk]
    exact h.score
  · show Tab a (i+1) (s1ef a s2).scratch
    rw [s1ef_scratch, scr₂, scr, r12]
    exact tab_step hx lt hc h.tab (by rw [h.size]; omega)

private theorem pop_run {a : Call} (hv : valid layout a = true) :
    ∀ (r i : Nat) (s : Cpu), a.m - i = r → Pop a i s →
      ∃ t, Path layout a (3 * r) s t ∧ Pop a a.m t
  | 0, i, s, hr, h => by
    have : i = a.m := by have := h.le; omega
    subst this
    exact ⟨s, Path.nil s |>.mono (by omega), h⟩
  | r+1, i, s, hr, h => by
    obtain ⟨t, p, h'⟩ := pop_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := pop_run hv r (i+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-! ### Text rows (0x1f4 .. 0x2bc) -/

/-- At 0x204 after \`j\` text bytes. -/
private structure Row (a : Call) (j : Nat) (s : Cpu) : Prop extends One a s where
  pc : s.pc = 516
  le : j ≤ a.n
  ctr : Has s 8 (w j)
  score : Has s 48 (w (D a.x (a.y.take j)))
  lead : s.r .r12 = 1#64 <<< (64 - a.m)
  rows : Rows (a.y.take j) [] [blk a (s.r .r8) (s.r .r11)] a.x
  tab : ∀ b, b ∈ a.y → loadBytes s.scratch (8 * b.toNat) 8 = some (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b)

private theorem pop_end {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Pop a a.m s) :
    ∃ t, Path layout a 2 s t ∧ Row a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have h64 := h.m64
  have cond : evalCond .uge (flagsOfSub (s.r .r9) (s.slot 16)) = true := by
    rw [h.r9, h.m.val, uge_w (by omega) (by omega)]; simp
  have t1 := tick1c3_taken a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1c3 h.toOne)
  rw [t1] at p1
  have o1 := (one1c3 h.toOne).with_pc 500
  have ok2 : (s1f4 a {j1c3 a s with pc := 500}).ok = true := by
    rw [s1f4_ok, o1.ok, o1.inFrame (d := 8) (by decide) (by decide) (by decide)]; rfl
  have p2 := step1 o1.toFrame rfl (by rw [tick1f4]; exact ok2)
  rw [tick1f4] at p2
  have stk : ({j1c3 a s with pc := 500} : Cpu).stack = s.stack := by
    show (j1c3 a s).stack = _; rw [j1c3_eq, s1c3_stack]
  refine ⟨_, p1.cat p2, ⟨o1.carry ok2 (s1f4_returned a _)
    (s1f4_keep a _ .rsp (by decide) (by decide) (by decide))
    (s1f4_keep a _ .rbp (by decide) (by decide) (by decide))
    (s1f4_keep a _ .r10 (by decide) (by decide) (by decide))
    (s1f4_keep a _ .r15 (by decide) (by decide) (by decide))
    (fun k _ hk => s1f4_stack_keep a _ k hk) (by rw [s1f4_scratch]), s1f4_pc a _, Nat.zero_le _,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · show (s1f4 a {j1c3 a s with pc := 500}).stack 56 = _
    rw [s1f4_slot56]
  · show (s1f4 a {j1c3 a s with pc := 500}).stack 96 = _
    rw [s1f4_stack_keep a _ 96 (by decide), stk, show a.y.take 0 = [] from rfl, D_nil, hx]
    exact h.score
  · rw [s1f4_keep a _ .r12 (by decide) (by decide) (by decide)]
    show (j1c3 a s).r .r12 = _
    rw [j1c3_eq, s1c3_keep a s .r12 (by decide)]; exact h.lead
  · rw [s1f4_r8, s1f4_r11, ones32]
    have st := rows_start a.x
    unfold start at st
    split at st
    · rw [hx] at st; exact st
    · rename_i no
      have two := h.two
      exact (no ⟨by omega, by omega⟩).elim
  · intro b mem
    rw [s1f4_scratch]
    show loadBytes (j1c3 a s).scratch _ 8 = _
    rw [j1c3_eq, s1c3_scratch, ← List.take_of_length_le (show a.x.length ≤ a.m by omega)]
    exact h.tab b (.inr (.inr mem))

/-- The model side of one text byte. -/
private theorem model_row {a : Call} {j : Nat} {P M : W} {b : UInt8} (hm : 2 ≤ a.m)
    (hx : a.x.length = a.m) (h64 : a.m ≤ 64) (rows : Rows (a.y.take j) [] [blk a P M] a.x)
    (hb : a.y[j]? = some b) :
    Rows (a.y.take (j+1)) [] [blk a
      (vertical ⟨P, M⟩ (horizontal ⟨P, M⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false)
        (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) first (64 - a.m)).p
      (vertical ⟨P, M⟩ (horizontal ⟨P, M⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false)
        (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) first (64 - a.m)).m] a.x ∧
      w (D a.x (a.y.take j)) +
        w ((horizontal ⟨P, M⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false).p.getLsbD 63).toNat -
        w ((horizontal ⟨P, M⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false).m.getLsbD 63).toNat =
      w (D a.x (a.y.take (j+1))) := by
  have take : a.y.take (j+1) = a.y.take j ++ [b] := by rw [List.take_add_one, hb]; rfl
  have first_ok : Delta (D [] (a.y.take j)) (D [] (a.y.take j ++ [b])) first := by
    simp [nil_D, Delta, first]
  obtain ⟨next, delta⟩ := rows_advance b first rows first_ok
  rw [take]
  constructor
  · exact next
  · have out := out63 a P M b hm hx h64
    simp only [NobleByteLev.advance] at delta
    rw [out] at delta
    exact score_step delta

set_option maxHeartbeats 1000000 in
/-- One text byte: the full single-word Myers step and the score update. -/
private theorem row_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Row a j s)
    (lt : j < a.n) : ∃ t, Path layout a 5 s t ∧ Row a (j+1) t := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have h64 := h.m64
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have bmem : b ∈ a.y := List.mem_of_getElem? hb
  -- 0x204
  have s56 : s.stack 56 = some (w j) := h.ctr
  have n144 : s.stack 144 = some (w a.n) := h.n
  have cond : evalCond .uge (flagsOfSub (s.slot 8) (s.slot 96)) = false := by
    rw [h.ctr.val, h.n.val, uge_w (by have := n_lt hv; omega) (by have := n_lt hv; omega)]
    simp; omega
  have ok1 : (j204 a s).ok = true := by
    rw [j204_eq]
    simp [s204_ok, h.ok, h.inFrame (d := 8) (by decide) (by decide) (by decide),
      h.inFrame (d := 96) (by decide) (by decide) (by decide), s56, n144]
  have t1 := tick204_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have o1 : One a (j204 a s) := h.carry ok1 (by rw [j204_eq, s204_returned])
    (by rw [j204_eq, s204_keep a s .rsp (by decide) (by decide)])
    (by rw [j204_eq, s204_keep a s .rbp (by decide) (by decide)])
    (by rw [j204_eq, s204_keep a s .r10 (by decide) (by decide)])
    (by rw [j204_eq, s204_keep a s .r15 (by decide) (by decide)])
    (fun _ _ _ => by rw [j204_eq, s204_stack]) (by rw [j204_eq, s204_scratch])
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rcx → (j204 a s).r r = s.r r := fun r h1 h2 => by
    rw [j204_eq, s204_keep a s r h1 h2]
  have stk1 : (j204 a s).stack = s.stack := by rw [j204_eq, s204_stack]
  have scr1 : (j204 a s).scratch = s.scratch := by rw [j204_eq, s204_scratch]
  -- loads of 0x215
  have byte : loadHeap a (j204 a s) ((j204 a s).slot 56 + (j204 a s).slot 8) true = some (byteW b) := by
    rw [o1.yb.val, show (j204 a s).slot 8 = w j by
      show ((j204 a s).stack 56).getD 0 = _; rw [stk1, s56]; rfl]
    exact readY hv _ hb
  have word : loadHeap a (j204 a s) ((j204 a s).r .r15 + evalShiftOp .shl (byteW b) 3) false =
      some (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) := by
    rw [o1.base, byte_off, readScratch hv _ (by simp; have := fits_byte b a.m; omega), scr1]
    exact h.tab b bmem
  have s56' : (j204 a s).stack 104 = some a.yptr := o1.yb
  have s56'' : (j204 a s).stack 56 = some (w j) := by rw [stk1]; exact s56
  have ok2 : (s215 a (j204 a s)).ok = true := by
    rw [s215_ok, o1.ok, o1.inFrame (d := 56) (by decide) (by decide) (by decide), s56',
      o1.inFrame (d := 8) (by decide) (by decide) (by decide), s56'', byte, Option.getD_some, word]
    rfl
  have p2 := step1 o1.toFrame (show (j204 a s).pc = 533 by rw [j204_eq, s204_pc])
    (by rw [tick215]; exact ok2)
  rw [tick215] at p2
  -- facts after 0x215
  have o2 : One a (s215 a (j204 a s)) := o1.carry ok2 (s215_returned a _)
    (s215_keep a _ .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s215_keep a _ .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s215_keep a _ .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s215_keep a _ .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun _ _ _ => by rw [s215_stack]) (by rw [s215_scratch])
  have P1 : (j204 a s).r .r8 = s.r .r8 := keep1 .r8 (by decide) (by decide)
  have M1 : (j204 a s).r .r11 = s.r .r11 := keep1 .r11 (by decide) (by decide)
  have P2 : (s215 a (j204 a s)).r .r8 = s.r .r8 := by rw [s215_keep a _ .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), P1]
  have M2 : (s215 a (j204 a s)).r .r11 = s.r .r11 := by rw [s215_keep a _ .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), M1]
  have L2 : (s215 a (j204 a s)).r .r12 = 1#64 <<< (64 - a.m) := by
    rw [s215_keep a _ .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), keep1 .r12 (by decide) (by decide), h.lead]
  have X2 : (s215 a (j204 a s)).r .rdi = evalAluOp .bor (evalAluOp .bxor
      (s.r .r8 + evalAluOp .band (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) (s.r .r8)) (s.r .r8))
      (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) := by
    rw [s215_rdi, byte, Option.getD_some, word, Option.getD_some, P1]
  have Q2 : (s215 a (j204 a s)).r .rsi = s.r .r8 := by rw [s215_rsi, P1]
  have V2 : (s215 a (j204 a s)).r .rbx = evalAluOp .bor (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) (s.r .r11) := by
    rw [s215_rbx, byte, Option.getD_some, word, Option.getD_some, M1]
  have stk2 : (s215 a (j204 a s)).stack = s.stack := by rw [s215_stack, stk1]
  have scr2 : (s215 a (j204 a s)).scratch = s.scratch := by rw [s215_scratch, scr1]
  have pc2 : (s215 a (j204 a s)).pc = 588 := s215_pc a _
  generalize s215 a (j204 a s) = S2 at o2 P2 M2 L2 X2 Q2 V2 stk2 scr2 pc2 p2
  -- 0x24c: horizontal planes and the score
  have s96 : S2.stack 96 = some (w (D a.x (a.y.take j))) := by rw [stk2]; exact h.score
  have ok3 : (s24c a S2).ok = true := by
    rw [s24c_ok, o2.ok, o2.inFrame (d := 48) (by decide) (by decide) (by decide), s96]
    rfl
  have p3 := step1 o2.toFrame pc2 (by rw [tick24c]; exact ok3)
  rw [tick24c] at p3
  have model := model_row (P := s.r .r8) (M := s.r .r11) h.two hx h64 h.rows hb
  have o3 : One a (s24c a S2) := o2.carry ok3 (s24c_returned a _)
    (s24c_keep a _ .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s24c_keep a _ .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s24c_keep a _ .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s24c_keep a _ .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun k h96 _ => s24c_stack_keep a _ k h96) (by rw [s24c_scratch])
  have HP : (s24c a S2).r .r9 =
      (horizontal ⟨s.r .r8, s.r .r11⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false).p := by
    rw [s24c_r9, M2, P2, X2]; exact (horiz _ _ _).1
  have HM : (s24c a S2).r .rsi =
      (horizontal ⟨s.r .r8, s.r .r11⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false).m := by
    rw [s24c_rsi, Q2, X2]; exact (horiz _ _ _).2
  have SC : (s24c a S2).stack 96 = some (w (D a.x (a.y.take (j+1)))) := by
    rw [s24c_slot96, show S2.slot 48 = w (D a.x (a.y.take j)) by
      show (S2.stack 96).getD 0 = _; rw [s96]; rfl, M2, P2, X2, Q2, (horiz _ _ _).1, (horiz _ _ _).2,
      shr63, shr63, ← model.2]
    rfl
  have V3 : (s24c a S2).r .rbx = evalAluOp .bor (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) (s.r .r11) := by
    rw [s24c_keep a _ .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), V2]
  have L3 : (s24c a S2).r .r12 = 1#64 <<< (64 - a.m) := by rw [s24c_keep a _ .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), L2]
  have c3 : (s24c a S2).stack 56 = some (w j) := by
    rw [s24c_stack_keep a _ 56 (by decide), stk2]; exact s56
  have scr3 : (s24c a S2).scratch = s.scratch := by rw [s24c_scratch, scr2]
  have pc3 : (s24c a S2).pc = 641 := s24c_pc a _
  generalize s24c a S2 = S3 at o3 HP HM SC V3 L3 c3 scr3 pc3 p3
  -- 0x281: the next planes
  have ok4 : (s281 a S3).ok = true := by
    rw [s281_ok, o3.ok, o3.inFrame (d := 8) (by decide) (by decide) (by decide), c3]
    rfl
  have p4 := step1 o3.toFrame pc3 (by rw [tick281]; exact ok4)
  rw [tick281] at p4
  have o4 : One a (s281 a S3) := o3.carry ok4 (s281_returned a _)
    (s281_keep a _ .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s281_keep a _ .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s281_keep a _ .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s281_keep a _ .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun _ _ _ => by rw [s281_stack]) (by rw [s281_scratch])
  have NP : (s281 a S3).r .r8 = (vertical ⟨s.r .r8, s.r .r11⟩
      (horizontal ⟨s.r .r8, s.r .r11⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false)
      (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) first (64 - a.m)).p := by
    rw [s281_r8, HM, HP, L3, V3]; exact (vert _ _ _ _ _).2
  have NM : (s281 a S3).r .r11 = (vertical ⟨s.r .r8, s.r .r11⟩
      (horizontal ⟨s.r .r8, s.r .r11⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false)
      (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) first (64 - a.m)).m := by
    rw [s281_r11, HP, L3, V3]; exact (vert _ _ _ _ _).1
  have AX : (s281 a S3).r .rax = w (j + 1) := by
    rw [s281_rax, show S3.slot 8 = w j by show (S3.stack 56).getD 0 = _; rw [c3]; rfl, w_succ]
  have L4 : (s281 a S3).r .r12 = 1#64 <<< (64 - a.m) := by rw [s281_keep a _ .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), L3]
  have SC4 : (s281 a S3).stack 96 = some (w (D a.x (a.y.take (j+1)))) := by rw [s281_stack]; exact SC
  have scr4 : (s281 a S3).scratch = s.scratch := by rw [s281_scratch, scr3]
  have pc4 : (s281 a S3).pc = 691 := s281_pc a _
  generalize s281 a S3 = S4 at o4 NP NM AX L4 SC4 scr4 pc4 p4
  -- 0x2b3: store the counter and loop
  have ok5 : (s2b3 a S4).ok = true := by
    rw [s2b3_ok, o4.ok, o4.inFrame (d := 8) (by decide) (by decide) (by decide)]
    rfl
  have t5 := tick2b3 a S4
  have p5 := step1 o4.toFrame pc4 (by rw [t5, compact_ok]; exact ok5)
  rw [t5] at p5
  have o5 : One a (s2b3 a S4) := o4.carry ok5 (s2b3_returned a _) (by rw [s2b3_regs])
    (by rw [s2b3_regs]) (by rw [s2b3_regs]) (by rw [s2b3_regs])
    (fun k _ h56 => s2b3_stack_keep a _ k h56) (by rw [s2b3_scratch])
  have rr := (compact_preserves layout {s2b3 a S4 with pc := 516} 0 (by decide) (by decide)).1
  refine ⟨_, (((p1.cat p2).cat p3).cat p4).cat p5, ⟨(o5.with_pc 516).compact, rfl, by omega,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply Has.compact _ (by decide) (by decide)
    show (s2b3 a S4).stack 56 = _
    rw [s2b3_slot56, AX]
  · apply Has.compact _ (by decide) (by decide)
    show (s2b3 a S4).stack 96 = _
    rw [s2b3_stack_keep a _ 96 (by decide)]; exact SC4
  · rw [rr]; show (s2b3 a S4).r .r12 = _; rw [s2b3_regs]; exact L4
  · rw [rr]; show Rows _ [] [blk a ((s2b3 a S4).r .r8) ((s2b3 a S4).r .r11)] a.x
    rw [s2b3_regs, NP, NM]; exact model.1
  · intro c mem
    rw [compact_scratch]; show loadBytes (s2b3 a S4).scratch _ 8 = _
    rw [s2b3_scratch, scr4]; exact h.tab c mem

private theorem row_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Row a j s)
    (done : a.n ≤ j) : ∃ t, Path layout a 2 s t ∧ Done a t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have s56 : s.stack 56 = some (w j) := h.ctr
  have n144 : s.stack 144 = some (w a.n) := h.n
  have cond : evalCond .uge (flagsOfSub (s.slot 8) (s.slot 96)) = true := by
    rw [h.ctr.val, h.n.val, uge_w (by have := n_lt hv; have := h.le; omega) (by have := n_lt hv; omega)]
    simp [done]
  have ok1 : (j204 a s).ok = true := by
    rw [j204_eq]
    simp [s204_ok, h.ok, h.inFrame (d := 8) (by decide) (by decide) (by decide),
      h.inFrame (d := 96) (by decide) (by decide) (by decide), s56, n144]
  have t1 := tick204_taken a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have o1 : One a (j204 a s) := h.carry ok1 (by rw [j204_eq, s204_returned])
    (by rw [j204_eq, s204_keep a s .rsp (by decide) (by decide)])
    (by rw [j204_eq, s204_keep a s .rbp (by decide) (by decide)])
    (by rw [j204_eq, s204_keep a s .r10 (by decide) (by decide)])
    (by rw [j204_eq, s204_keep a s .r15 (by decide) (by decide)])
    (fun _ _ _ => by rw [j204_eq, s204_stack]) (by rw [j204_eq, s204_scratch])
  have o1' := o1.with_pc 700
  have p2 := step1 o1'.toFrame rfl (by rw [tick2bc, s2bc_ok]; exact o1'.ok)
  rw [tick2bc] at p2
  refine ⟨_, p1.cat p2, ⟨with_pc (o1'.toFrame.carry (by rw [s2bc_ok]; exact o1'.ok) (s2bc_returned a _)
    (by rw [s2bc_regs]) (by rw [s2bc_regs]) (fun _ _ _ => by rw [s2bc_stack]) (by rw [s2bc_scratch]))
    1890, rfl, ?_⟩⟩
  show (s2bc a {j204 a s with pc := 700}).stack 96 = _
  rw [s2bc_stack]
  show (j204 a s).stack 96 = _
  rw [j204_eq, s204_stack, ← List.take_of_length_le (show a.y.length ≤ j by omega)]
  exact h.score

private theorem row_run {a : Call} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Row a j s →
      ∃ t, Path layout a (5 * r + 2) s t ∧ Done a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, d⟩ := row_end hv h (by omega)
    exact ⟨t, p.mono (by omega), d⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := row_step hv h (by omega)
    obtain ⟨u, q, d⟩ := row_run hv r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), d⟩

theorem single_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Cleared a s)
    (hw : words a = 1) : ∃ t, Path layout a (4 * a.m + 6 * a.n + 16) s t ∧ Done a t := by
  obtain ⟨s1, p1, h1⟩ := start192 h hw
  obtain ⟨s2, p2, h2⟩ := pop_run hv (a.m - 0) 0 s1 rfl h1
  obtain ⟨s3, p3, h3⟩ := pop_end hv h2
  obtain ⟨t, p4, d⟩ := row_run hv (a.n - 0) 0 s3 rfl h3
  exact ⟨t, (((p1.cat p2).cat p3).cat p4).mono (by omega), d⟩

end NobleByteLev.Myers.Native
