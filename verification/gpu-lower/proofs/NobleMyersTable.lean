import NobleMyersFrame

/-!
Two or more pattern words: 0x192 .. 0x34d. Pattern byte `i` sets bit `i % 64`
of word `i / 64` in its letter's row of the (fully cleared) table, then every
word's planes start at P = all ones, M = 0 after the table (`stbase`).
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic -/

private theorem m_lt {a : Call} (hv : valid layout a = true) : a.m < 2^30 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  omega

private theorem ws_lt {a : Call} (hv : valid layout a = true) : words a < 2^25 := by
  have := m_lt hv; unfold words; omega

private theorem shr_w {n : Nat} (k : Nat) (hk : k < 64) (hn : n < 2^64) :
    evalShiftOp .shr (w n) k = w (n / 2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalShiftOp, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_w hn,
    Nat.mod_eq_of_lt hk]
  rw [toNat_w (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

private theorem and63 {n : Nat} (hn : n < 2^64) :
    evalAluOp .band (w n) ((0x3f#8).signExtend 64) = w (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalAluOp, BitVec.toNat_and, toNat_w hn]
  rw [show ((0x3f#8).signExtend 64).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_w (by omega)]

private theorem one_shl {j : Nat} (hj : j < 64) :
    evalShiftOp .shl ((0x1#32).setWidth 64) (w j).toNat = 1#64 <<< j := by
  rw [toNat_w (by omega)]
  simp [evalShiftOp, Nat.mod_eq_of_lt hj]

private theorem mul_w {c W : Nat} (hc : c < 2^8) (hW : W < 2^25) : w c * w W = w (c * W) := by
  have : c * W ≤ 255 * W := Nat.mul_le_mul_right W (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_w (by omega), toNat_w (by omega), toNat_w (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem index_inj {b c k k0 W : Nat} (hk : k < W) (hk0 : k0 < W)
    (h : b * W + k = c * W + k0) : b = c ∧ k = k0 := by
  have h1 : (b * W + k) / W = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (c * W + k0) / W = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk0, Nat.zero_add]
  have e : b = c := by rw [← h1, ← h2, h]
  subst e
  exact ⟨rfl, by omega⟩

private theorem row_lt {b k W : Nat} (hb : b < 256) (hk : k < W) : b * W + k < 256 * W := by
  have := Nat.mul_le_mul_right W (show b + 1 ≤ 256 by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem addr_cat (x : W) (o k : Nat) : x + w o + w k = x + w (o + k) := by
  rw [BitVec.add_assoc, w_add]

/-! ### Pattern words of a prefix -/

/-- Word `k` of the pattern prefix `x.take i`. -/
private def part (a : Call) (i k : Nat) : Bytes := ((a.x.take i).drop (64 * k)).take 64

private theorem part_step {a : Call} {i k : Nat} {c : UInt8} (hi : i < a.x.length)
    (hc : a.x[i]? = some c) :
    part a (i+1) k = part a i k ++ (if k = i / 64 then [c] else []) := by
  have take : a.x.take (i+1) = a.x.take i ++ [c] := by rw [List.take_add_one, hc]; rfl
  have len : (a.x.take i).length = i := by simp; omega
  unfold part
  rw [take, List.drop_append, List.take_append, len, List.length_drop, len]
  congr 1
  by_cases e : k = i / 64
  · have h1 : 64 * k ≤ i := by subst e; omega
    have h2 : i - 64 * k < 64 := by subst e; omega
    rw [show (if k = i / 64 then [c] else ([] : Bytes)) = [c] by simp [e], show 64 * k - i = 0 by omega, List.drop_zero,
      show 64 - (i - 64 * k) = (63 - (i - 64 * k)) + 1 by omega]
    simp
  · rw [show (if k = i / 64 then [c] else ([] : Bytes)) = [] by simp [e]]
    by_cases lo : 64 * k ≤ i
    · have : 64 ≤ i - 64 * k := by
        rcases Nat.lt_or_ge k (i / 64) with lt | ge
        · omega
        · exact absurd (by omega : k = i / 64) e
      rw [show 64 - (i - 64 * k) = 0 by omega, List.take_zero]
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.take_nil]

private theorem part_len {a : Call} {i : Nat} (hi : i ≤ a.x.length) :
    (part a i (i / 64)).length = i % 64 := by
  unfold part
  simp only [List.length_take, List.length_drop]
  omega

private theorem part_full {a : Call} (hx : a.x.length = a.m) (k : Nat) :
    part a a.m k = block a k := by
  unfold part block
  rw [List.take_of_length_le (l := a.x) (by omega)]

/-! ### The kept part of the state -/

private structure Tb (a : Call) (s : Cpu) : Prop extends Frame a s where
  many : 2 ≤ words a
  m : Has s 16 (w a.m)
  yb : Has s 56 a.yptr
  ws : Has s 32 (w (words a))
  top : Has s 64 (w ((a.m - 1) % 64))
  score : Has s 48 (w a.m)
  base : s.r .r15 = a.base

private theorem Tb.carry {a : Call} {s t : Cpu} (h : Tb a s) (ok : t.ok = true)
    (live : t.returned = s.returned) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (r15 : t.r .r15 = s.r .r15) (stk : t.stack = s.stack) (sz : t.scratch.size = s.scratch.size) :
    Tb a t where
  toFrame := h.toFrame.carry ok live sp bp (fun k _ _ => by rw [stk]) sz
  many := h.many
  m := by unfold Has; rw [stk]; exact h.m
  yb := by unfold Has; rw [stk]; exact h.yb
  ws := by unfold Has; rw [stk]; exact h.ws
  top := by unfold Has; rw [stk]; exact h.top
  score := by unfold Has; rw [stk]; exact h.score
  base := r15.trans h.base

private theorem Tb.compact {a : Call} {s : Cpu} (h : Tb a s) : Tb a (compact layout s) where
  toFrame := h.toFrame.compact
  many := h.many
  m := h.m.compact (by decide) (by decide)
  yb := h.yb.compact (by decide) (by decide)
  ws := h.ws.compact (by decide) (by decide)
  top := h.top.compact (by decide) (by decide)
  score := h.score.compact (by decide) (by decide)
  base := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.base

private theorem Tb.with_pc {a : Call} {s : Cpu} (h : Tb a s) (pc : Nat) : Tb a {s with pc} :=
  h.carry h.ok rfl rfl rfl rfl rfl rfl

/-- The table rows of the prefix `x.take i`, every letter. -/
private def TabM (a : Call) (i : Nat) (buf : Buf) : Prop :=
  ∀ (b : UInt8) (k : Nat), k < words a →
    loadBytes buf (8 * (b.toNat * words a + k)) 8 = some (mask ⟨part a i k, 0, ⟨0, 0⟩⟩ b)

/-- At 0x2c4 after `i` pattern bytes. -/
private structure PopM (a : Call) (i : Nat) (s : Cpu) : Prop extends Tb a s where
  pc : s.pc = 708
  le : i ≤ a.m
  r8 : s.r .r8 = w i
  xb : s.r .r10 = a.xptr
  tab : TabM a i s.scratch

/-! ### 0x192 and 0x2c1 -/

private theorem start192 {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Cleared a s)
    (hw : 2 ≤ words a) : ∃ t, Path layout a 2 s t ∧ PopM a 0 t := by
  have m64 : s.stack 64 = some (w a.m) := h.m
  have w80 : s.stack 80 = some (w (words a)) := h.ws
  have ok1 : (j192 a s).ok = true := by
    rw [j192_eq]
    simp [s192_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide),
      h.inFrame (d := 48) (by decide) (by decide) (by decide),
      h.inFrame (d := 32) (by decide) (by decide) (by decide), m64, w80]
  have t1 := tick192_taken a s (by
    rw [h.ws.val, ne_w (by have := ws_lt hv; omega) (by decide)]; simp; omega)
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have b1 : Tb a (j192 a s) :=
    ⟨h.toFrame.carry ok1 (by rw [j192_eq, s192_returned])
      (by rw [j192_eq, s192_keep a s .rsp (by decide)]) (by rw [j192_eq, s192_keep a s .rbp (by decide)])
      (fun k _ hk => by rw [j192_eq, s192_stack_keep a s k (by omega)]) (by rw [j192_eq, s192_scratch]),
      hw, (by show (j192 a s).stack 64 = _; rw [j192_eq, s192_stack_keep a s 64 (by decide)]; exact h.m),
      (by show (j192 a s).stack 104 = _; rw [j192_eq, s192_stack_keep a s 104 (by decide)]; exact h.yb),
      (by show (j192 a s).stack 80 = _; rw [j192_eq, s192_stack_keep a s 80 (by decide)]; exact h.ws),
      (by show (j192 a s).stack 112 = _; rw [j192_eq, s192_stack_keep a s 112 (by decide)]; exact h.top),
      (by show (j192 a s).stack 96 = _; rw [j192_eq, s192_slot96, h.m.val]),
      (by rw [j192_eq, s192_keep a s .r15 (by decide)]; exact h.base)⟩
  have b1' := b1.with_pc 705
  have p2 := step1 b1'.toFrame rfl (by rw [tick2c1, s2c1_ok]; exact b1'.ok)
  rw [tick2c1] at p2
  have big : 48 ≤ a.n := by
    obtain ⟨-, -, hmn, -⟩ := valid_extent hv
    have := h.two
    unfold words at hw; omega
  refine ⟨_, p1.cat p2, ⟨b1'.carry (by rw [s2c1_ok]; exact b1'.ok) (s2c1_returned a _)
    (s2c1_keep a _ .rsp (by decide)) (s2c1_keep a _ .rbp (by decide))
    (s2c1_keep a _ .r15 (by decide)) (s2c1_stack a _) (by rw [s2c1_scratch]), s2c1_pc a _,
    Nat.zero_le _, by rw [s2c1_r8], ?_, ?_⟩⟩
  · rw [s2c1_keep a _ .r10 (by decide)]
    show (j192 a s).r .r10 = _
    rw [j192_eq, s192_keep a s .r10 (by decide)]; exact h.xb
  · intro b k hk
    rw [s2c1_scratch]
    show loadBytes (j192 a s).scratch _ 8 = _
    rw [j192_eq, s192_scratch, show part a 0 k = [] by simp [part], mask_nil]
    exact h.zero b k hk (.inl big)

/-! ### Populate (0x2c4 .. 0x30f) -/

private theorem ok2c4 {a : Call} {s : Cpu} (h : Tb a s) : (j2c4 a s).ok = true := by
  have m64 : s.stack 64 = some (w a.m) := h.m
  rw [j2c4_eq]
  simp [s2c4_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide), m64]

private theorem tb2c4 {a : Call} {s : Cpu} (h : Tb a s) : Tb a (j2c4 a s) :=
  h.carry (ok2c4 h) (by rw [j2c4_eq, s2c4_returned]) (by rw [j2c4_eq, s2c4_keep a s .rsp (by decide)])
    (by rw [j2c4_eq, s2c4_keep a s .rbp (by decide)]) (by rw [j2c4_eq, s2c4_keep a s .r15 (by decide)])
    (by rw [j2c4_eq, s2c4_stack]) (by rw [j2c4_eq, s2c4_scratch])

private theorem app_yes {l : Bytes} {c : UInt8} {p : Prop} [Decidable p] (h : p) :
    l ++ (if p then [c] else []) = l ++ [c] := by simp [h]

private theorem app_no {l : Bytes} {c : UInt8} {p : Prop} [Decidable p] (h : ¬p) :
    l ++ (if p then [c] else []) = l := by simp [h]

private theorem tab_step {a : Call} {i : Nat} {c : UInt8} {buf : Buf} (hx : a.x.length = a.m)
    (lt : i < a.m) (hc : a.x[i]? = some c) (tab : TabM a i buf)
    (sz : 2048 * words a ≤ buf.size) :
    TabM a (i+1) (writeBytes (8 * (c.toNat * words a + i / 64))
      (mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c ||| 1#64 <<< (i % 64)) 8 buf) := by
  have hk0 : i / 64 < words a := by unfold words; omega
  intro b k hk
  have fits : ∀ d : UInt8, ∀ q, q < words a → 8 * (d.toNat * words a + q) + 8 ≤ buf.size := by
    intro d q hq
    have := row_lt d.toNat_lt hq
    omega
  by_cases e : b = c ∧ k = i / 64
  · obtain ⟨rfl, rfl⟩ := e
    rw [roundtrip8 _ _ _ (fits b _ hk0), part_step (by omega) hc, app_yes rfl, mask_snoc,
      part_len (by omega)]
    simp
  · rw [preserve _ _ _ _ _ _ (by
      have ne : b.toNat * words a + k ≠ c.toNat * words a + i / 64 := fun h' => by
        obtain ⟨h1, h2⟩ := index_inj hk hk0 h'
        exact e ⟨UInt8.toNat_inj.mp h1, h2⟩
      omega), tab b k hk, part_step (by omega) hc]
    by_cases ek : k = i / 64
    · have nb : b ≠ c := fun hb => e ⟨hb, ek⟩
      rw [app_yes ek, mask_snoc]
      simp [show (c == b) = false by simp; exact fun h' => nb h'.symm]
    · rw [app_no ek]

set_option maxHeartbeats 1000000 in
/-- One pattern byte: 0x2c4 .. 0x30f. -/
private theorem pop_step {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : PopM a i s)
    (lt : i < a.m) : ∃ t, Path layout a 4 s t ∧ PopM a (i+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hW := ws_lt hv
  have hm := m_lt hv
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cond : evalCond .uge (flagsOfSub (s.r .r8) (s.slot 16)) = false := by
    rw [h.r8, h.m.val, uge_w (by omega) (by omega)]; simp; omega
  have t1 := tick2c4_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok2c4 h.toTb)
  rw [t1] at p1
  have b1 := tb2c4 h.toTb
  have r8 : (j2c4 a s).r .r8 = w i := by rw [j2c4_eq, s2c4_keep a s .r8 (by decide)]; exact h.r8
  have r10 : (j2c4 a s).r .r10 = a.xptr := by rw [j2c4_eq, s2c4_keep a s .r10 (by decide)]; exact h.xb
  have scr : (j2c4 a s).scratch = s.scratch := by rw [j2c4_eq, s2c4_scratch]
  have w80 : (j2c4 a s).stack 80 = some (w (words a)) := b1.ws
  have hk0 : i / 64 < words a := by unfold words; omega
  have off : 8 * (c.toNat * words a + i / 64) + 8 ≤ 2048 + 40 * a.m := by
    have := row_lt c.toNat_lt hk0
    have := h.many
    have hw : words a = (a.m + 63) / 64 := rfl
    omega
  have byte : loadHeap a (j2c4 a s) ((j2c4 a s).r .r10 + (j2c4 a s).r .r8) true = some (byteW c) := by
    rw [r10, r8]; exact readX hv _ hc
  have idx : evalShiftOp .shl (((loadHeap a (j2c4 a s) ((j2c4 a s).r .r10 + (j2c4 a s).r .r8) true).getD 0)
      * (j2c4 a s).slot 32 + evalShiftOp .shr ((j2c4 a s).r .r8) 6) 3 =
      w (8 * (c.toNat * words a + i / 64)) := by
    rw [byte, Option.getD_some, b1.ws.val, r8, byteW_w, mul_w c.toNat_lt hW,
      shr_w 6 (by decide) (by omega), w_add, shl_w (by decide) (by
        have := row_lt c.toNat_lt hk0; omega)]
    congr 1; omega
  have word : loadHeap a (j2c4 a s) ((j2c4 a s).r .r15 + evalShiftOp .shl
      (((loadHeap a (j2c4 a s) ((j2c4 a s).r .r10 + (j2c4 a s).r .r8) true).getD 0) * (j2c4 a s).slot 32
        + evalShiftOp .shr ((j2c4 a s).r .r8) 6) 3) false =
      some (mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c) := by
    rw [idx, b1.base, readScratch hv _ (by simp; omega), scr]
    exact h.tab c _ hk0
  have ok2 : (s2cd a (j2c4 a s)).ok = true := by
    rw [s2cd_ok, b1.ok, word, byte, b1.inFrame (d := 32) (by decide) (by decide) (by decide), w80]
    rfl
  have p2 := step1 b1.toFrame (show (j2c4 a s).pc = 717 by rw [j2c4_eq, s2c4_pc])
    (by rw [tick2cd]; exact ok2)
  rw [tick2cd] at p2
  have b2 : Tb a (s2cd a (j2c4 a s)) := b1.carry ok2 (s2cd_returned a _)
    (s2cd_keep a _ .rsp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s2cd_keep a _ .rbp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s2cd_keep a _ .r15 (by decide) (by decide) (by decide) (by decide) (by decide))
    (s2cd_stack a _) (by rw [s2cd_scratch])
  have rsi : (s2cd a (j2c4 a s)).r .rsi = 1#64 <<< (i % 64) := by
    rw [s2cd_rsi, r8, and63 (by omega), one_shl (by omega)]
  have rdi : (s2cd a (j2c4 a s)).r .rdi = mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c := by
    rw [s2cd_rdi, word]; rfl
  have r9 : (s2cd a (j2c4 a s)).r .r9 = w (8 * (c.toNat * words a + i / 64)) := by
    rw [s2cd_r9, idx]
  have r8' : (s2cd a (j2c4 a s)).r .r8 = w i := by
    rw [s2cd_keep a _ .r8 (by decide) (by decide) (by decide) (by decide) (by decide), r8]
  have r10' : (s2cd a (j2c4 a s)).r .r10 = a.xptr := by
    rw [s2cd_keep a _ .r10 (by decide) (by decide) (by decide) (by decide) (by decide), r10]
  have scr2 : (s2cd a (j2c4 a s)).scratch = s.scratch := by rw [s2cd_scratch, scr]
  have pc2 : (s2cd a (j2c4 a s)).pc = 776 := s2cd_pc a _
  generalize s2cd a (j2c4 a s) = S2 at b2 rsi rdi r9 r8' r10' scr2 pc2 p2
  -- 0x308: OR the bit in and store
  have eff : effective (s308 a S2) ⟨.r15, some .r9, 0x0#64⟩ = a.base + w (8 * (c.toNat * words a + i / 64)) := by
    show (s308 a S2).r .r15 + (s308 a S2).r .r9 = _
    rw [s308_keep a _ .r15 (by decide), s308_keep a _ .r9 (by decide), b2.base, r9]
  have t3 : tick layout a 776 S2 =
      stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi) :=
    store_tick hv (tick308 a S2) (by decide) eff (by rw [s308_scratch]; exact b2.size) off
      (by rw [s308_pc]; decide)
  have ok3 : (stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi)).ok = true := by
    rw [stored_ok, s308_ok]; exact b2.ok
  have p3 := step1 b2.toFrame pc2 (by rw [t3]; exact ok3)
  rw [t3] at p3
  have b3 : Tb a (stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi)) :=
    b2.carry ok3 (by rw [stored_returned, s308_returned]) (by rw [stored_r, s308_keep a S2 .rsp (by decide)])
      (by rw [stored_r, s308_keep a S2 .rbp (by decide)]) (by rw [stored_r, s308_keep a S2 .r15 (by decide)])
      (by rw [stored_stack, s308_stack]) (by rw [stored_size, s308_scratch])
  have pc3 : (stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi)).pc = 783 := by
    rw [stored_pc, s308_pc]
  have r8₃ : (stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi)).r .r8 = w i := by
    rw [stored_r, s308_keep a _ .r8 (by decide), r8']
  have r10₃ : (stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi)).r .r10 =
      a.xptr := by
    rw [stored_r, s308_keep a _ .r10 (by decide), r10']
  have scr₃ : (stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi)).scratch =
      writeBytes (8 * (c.toNat * words a + i / 64))
        (mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c ||| 1#64 <<< (i % 64)) 8 s.scratch := by
    rw [stored_scratch, s308_rdi, rdi, rsi, s308_scratch, scr2]
    rfl
  generalize stored (s308 a S2) (8 * (c.toNat * words a + i / 64)) ((s308 a S2).r .rdi) = S3
    at b3 p3 pc3 r8₃ r10₃ scr₃
  -- 0x30f
  have t4 := tick30f a S3
  have ok4 : (s30f a S3).ok = true := by rw [s30f_ok]; exact b3.ok
  have p4 := step1 b3.toFrame pc3 (by rw [t4, compact_ok]; exact ok4)
  rw [t4] at p4
  have b4 : Tb a (s30f a S3) := b3.carry ok4 (s30f_returned a S3) (s30f_keep a S3 .rsp (by decide))
    (s30f_keep a S3 .rbp (by decide)) (s30f_keep a S3 .r15 (by decide)) (s30f_stack a S3)
    (by rw [s30f_scratch])
  have rr := (compact_preserves layout {s30f a S3 with pc := 708} 0 (by decide) (by decide)).1
  refine ⟨_, ((p1.cat p2).cat p3).cat p4, ⟨(b4.with_pc 708).compact, rfl, by omega, ?_, ?_, ?_⟩⟩
  · rw [rr]; show (s30f a S3).r .r8 = _; rw [s30f_r8, r8₃, w_succ]
  · rw [rr]; show (s30f a S3).r .r10 = _; rw [s30f_keep a S3 .r10 (by decide), r10₃]
  · show TabM a (i+1) (s30f a S3).scratch
    rw [s30f_scratch, scr₃]
    exact tab_step hx lt hc h.tab (by rw [h.size]; have := h.many; unfold words at this ⊢; omega)

private theorem pop_run {a : Call} (hv : valid layout a = true) :
    ∀ (r i : Nat) (s : Cpu), a.m - i = r → PopM a i s →
      ∃ t, Path layout a (4 * r) s t ∧ PopM a a.m t
  | 0, i, s, hr, h => by
    have : i = a.m := by have := h.le; omega
    subst this
    exact ⟨s, (Path.nil s).mono (by omega), h⟩
  | r+1, i, s, hr, h => by
    obtain ⟨t, p, h'⟩ := pop_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := pop_run hv r (i+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-! ### Initial planes (0x314 .. 0x344) -/

/-- At 0x326 after \`k\` initialised words. -/
private structure Pl (a : Call) (k : Nat) (s : Cpu) : Prop extends Tb a s where
  pc : s.pc = 806
  le : k ≤ words a
  st : s.r .r9 = a.base + w (stbase a)
  r8 : s.r .r8 = w (16 * k)
  r11 : s.r .r11 = w k
  tab : TabM a a.m s.scratch
  init : ∀ q, q < k → loadBytes s.scratch (stbase a + 16 * q) 8 = some (BitVec.allOnes 64) ∧
    loadBytes s.scratch (stbase a + 16 * q + 8) 8 = some 0

private theorem budget (a : Call) :
    stbase a + 16 * words a ≤ 2048 + 40 * a.m := by
  have := (scratch_budget a.m).2
  unfold stbase words at *
  omega

private theorem table_below {a : Call} {b : UInt8} {k : Nat} (hk : k < words a) :
    8 * (b.toNat * words a + k) + 8 ≤ stbase a := by
  have := row_lt b.toNat_lt hk
  unfold stbase
  omega

private theorem pop_end {a : Call} {s : Cpu} (hv : valid layout a = true) (h : PopM a a.m s) :
    ∃ t, Path layout a 2 s t ∧ Pl a 0 t := by
  have hW := ws_lt hv
  have cond : evalCond .uge (flagsOfSub (s.r .r8) (s.slot 16)) = true := by
    have := m_lt hv
    rw [h.r8, h.m.val, uge_w (by omega) (by omega)]; simp
  have t1 := tick2c4_taken a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok2c4 h.toTb)
  rw [t1] at p1
  have b1 := (tb2c4 h.toTb).with_pc 788
  have w80 : ({j2c4 a s with pc := 788} : Cpu).stack 80 = some (w (words a)) := b1.ws
  have ok2 : (s314 a {j2c4 a s with pc := 788}).ok = true := by
    rw [s314_ok, b1.ok, b1.inFrame (d := 32) (by decide) (by decide) (by decide), w80]; rfl
  have p2 := step1 b1.toFrame rfl (by rw [tick314]; exact ok2)
  rw [tick314] at p2
  refine ⟨_, p1.cat p2, ⟨b1.carry ok2 (s314_returned a _)
    (s314_keep a _ .rsp (by decide) (by decide) (by decide))
    (s314_keep a _ .rbp (by decide) (by decide) (by decide))
    (s314_keep a _ .r15 (by decide) (by decide) (by decide)) (s314_stack a _) (by rw [s314_scratch]),
    s314_pc a _, Nat.zero_le _, ?_, by rw [s314_r8], by rw [s314_r11], ?_, by simp⟩⟩
  · rw [s314_r9, b1.base, b1.ws.val, shl_w (by decide) (by omega)]
    unfold stbase
    congr 2
    omega
  · rw [s314_scratch]
    show TabM a a.m (j2c4 a s).scratch
    rw [j2c4_eq, s2c4_scratch]
    exact h.tab

private theorem ok326 {a : Call} {s : Cpu} (h : Tb a s) : (j326 a s).ok = true := by
  have w80 : s.stack 80 = some (w (words a)) := h.ws
  rw [j326_eq, s326_ok, h.ok, h.inFrame (d := 32) (by decide) (by decide) (by decide), w80]; rfl

private theorem tb326 {a : Call} {s : Cpu} (h : Tb a s) : Tb a (j326 a s) :=
  h.carry (ok326 h) (by rw [j326_eq, s326_returned]) (by rw [j326_eq, s326_keep a s .rsp (by decide)])
    (by rw [j326_eq, s326_keep a s .rbp (by decide)]) (by rw [j326_eq, s326_keep a s .r15 (by decide)])
    (by rw [j326_eq, s326_stack]) (by rw [j326_eq, s326_scratch])

private theorem ones32 : (0xffffffff#32).signExtend 64 = BitVec.allOnes 64 := by decide

set_option maxHeartbeats 1000000 in
/-- One word's initial planes: 0x326 .. 0x344. -/
private theorem pl_step {a : Call} {k : Nat} {s : Cpu} (hv : valid layout a = true) (h : Pl a k s)
    (lt : k < words a) : ∃ t, Path layout a 4 s t ∧ Pl a (k+1) t := by
  have hW := ws_lt hv
  have room := budget a
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 32)) = false := by
    rw [h.r11, h.ws.val, uge_w (by omega) (by omega)]; simp; omega
  have t1 := tick326_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok326 h.toTb)
  rw [t1] at p1
  have b1 := tb326 h.toTb
  have r8 : (j326 a s).r .r8 = w (16 * k) := by rw [j326_eq, s326_keep a s .r8 (by decide)]; exact h.r8
  have r9 : (j326 a s).r .r9 = a.base + w (stbase a) := by
    rw [j326_eq, s326_keep a s .r9 (by decide)]; exact h.st
  have r11 : (j326 a s).r .r11 = w k := by rw [j326_eq, s326_keep a s .r11 (by decide)]; exact h.r11
  have scr : (j326 a s).scratch = s.scratch := by rw [j326_eq, s326_scratch]
  have pc1 : (j326 a s).pc = 815 := by rw [j326_eq, s326_pc]
  generalize j326 a s = S1 at b1 r8 r9 r11 scr pc1 p1
  -- 0x32f: P := all ones
  have eff2 : effective (s32f a S1) ⟨.r9, some .r8, 0x0#64⟩ = a.base + w (stbase a + 16 * k) := by
    show (s32f a S1).r .r9 + (s32f a S1).r .r8 = _
    rw [s32f_keep a _ .r9 (by decide), s32f_keep a _ .r8 (by decide), r9, r8, addr_cat]
  have t2 : tick layout a 815 S1 = stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax) :=
    store_tick hv (tick32f a S1) (by decide) eff2 (by rw [s32f_scratch]; exact b1.size) (by omega)
      (by rw [s32f_pc]; decide)
  have ok2 : (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)).ok = true := by
    rw [stored_ok, s32f_ok]; exact b1.ok
  have p2 := step1 b1.toFrame pc1 (by rw [t2]; exact ok2)
  rw [t2] at p2
  have b2 : Tb a (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)) :=
    b1.carry ok2 (by rw [stored_returned, s32f_returned]) (by rw [stored_r, s32f_keep a S1 .rsp (by decide)])
      (by rw [stored_r, s32f_keep a S1 .rbp (by decide)]) (by rw [stored_r, s32f_keep a S1 .r15 (by decide)])
      (by rw [stored_stack, s32f_stack]) (by rw [stored_size, s32f_scratch])
  have pc2 : (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)).pc = 826 := by
    rw [stored_pc, s32f_pc]
  have r8₂ : (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)).r .r8 = w (16 * k) := by
    rw [stored_r, s32f_keep a S1 .r8 (by decide), r8]
  have r9₂ : (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)).r .r9 =
      a.base + w (stbase a) := by rw [stored_r, s32f_keep a S1 .r9 (by decide), r9]
  have r11₂ : (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)).r .r11 = w k := by
    rw [stored_r, s32f_keep a S1 .r11 (by decide), r11]
  have scr₂ : (stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax)).scratch =
      writeBytes (stbase a + 16 * k) (BitVec.allOnes 64) 8 s.scratch := by
    rw [stored_scratch, s32f_rax, ones32, s32f_scratch, scr]
  generalize stored (s32f a S1) (stbase a + 16 * k) ((s32f a S1).r .rax) = S2
    at b2 pc2 r8₂ r9₂ r11₂ scr₂ p2
  -- 0x33a: M := 0
  have eff3 : effective (s33a a S2) ⟨.r9, some .r10, 0x0#64⟩ = a.base + w (stbase a + 16 * k + 8) := by
    show (s33a a S2).r .r9 + (s33a a S2).r .r10 = _
    rw [s33a_keep a _ .r9 (by decide) (by decide), s33a_r10, r9₂, r8₂, show (0x8#64 : W) = w 8 from rfl,
      w_add, addr_cat, Nat.add_assoc]
  have t3 : tick layout a 826 S2 = stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax) :=
    store_tick hv (tick33a a S2) (by decide) eff3 (by rw [s33a_scratch]; exact b2.size) (by omega)
      (by rw [s33a_pc]; decide)
  have ok3 : (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)).ok = true := by
    rw [stored_ok, s33a_ok]; exact b2.ok
  have p3 := step1 b2.toFrame pc2 (by rw [t3]; exact ok3)
  rw [t3] at p3
  have b3 : Tb a (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)) :=
    b2.carry ok3 (by rw [stored_returned, s33a_returned])
      (by rw [stored_r, s33a_keep a S2 .rsp (by decide) (by decide)])
      (by rw [stored_r, s33a_keep a S2 .rbp (by decide) (by decide)])
      (by rw [stored_r, s33a_keep a S2 .r15 (by decide) (by decide)])
      (by rw [stored_stack, s33a_stack]) (by rw [stored_size, s33a_scratch])
  have pc3 : (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)).pc = 836 := by
    rw [stored_pc, s33a_pc]
  have r8₃ : (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)).r .r8 = w (16 * k) := by
    rw [stored_r, s33a_keep a S2 .r8 (by decide) (by decide), r8₂]
  have r9₃ : (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)).r .r9 =
      a.base + w (stbase a) := by rw [stored_r, s33a_keep a S2 .r9 (by decide) (by decide), r9₂]
  have r11₃ : (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)).r .r11 = w k := by
    rw [stored_r, s33a_keep a S2 .r11 (by decide) (by decide), r11₂]
  have scr₃ : (stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax)).scratch =
      writeBytes (stbase a + 16 * k + 8) 0 8 (writeBytes (stbase a + 16 * k) (BitVec.allOnes 64) 8
        s.scratch) := by
    rw [stored_scratch, s33a_rax, s33a_scratch, scr₂]
    rfl
  generalize stored (s33a a S2) (stbase a + 16 * k + 8) ((s33a a S2).r .rax) = S3
    at b3 pc3 r8₃ r9₃ r11₃ scr₃ p3
  -- 0x344: next word
  have t4 := tick344 a S3
  have ok4 : (s344 a S3).ok = true := by rw [s344_ok]; exact b3.ok
  have p4 := step1 b3.toFrame pc3 (by rw [t4, compact_ok]; exact ok4)
  rw [t4] at p4
  have b4 : Tb a (s344 a S3) := b3.carry ok4 (s344_returned a S3)
    (s344_keep a S3 .rsp (by decide) (by decide)) (s344_keep a S3 .rbp (by decide) (by decide))
    (s344_keep a S3 .r15 (by decide) (by decide)) (s344_stack a S3) (by rw [s344_scratch])
  have rr := (compact_preserves layout {s344 a S3 with pc := 806} 0 (by decide) (by decide)).1
  refine ⟨_, ((p1.cat p2).cat p3).cat p4, ⟨(b4.with_pc 806).compact, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [rr]; show (s344 a S3).r .r9 = _
    rw [s344_keep a S3 .r9 (by decide) (by decide), r9₃]
  · rw [rr]; show (s344 a S3).r .r8 = _
    rw [s344_r8, r8₃, show ((0x10#8).signExtend 64 : W) = w 16 from rfl]
    show w (16 * k) + w 16 = _
    rw [w_add, show 16 * k + 16 = 16 * (k + 1) by omega]
  · rw [rr]; show (s344 a S3).r .r11 = _
    rw [s344_r11, r11₃, w_succ]
  · intro b q hq
    rw [compact_scratch]; show loadBytes (s344 a S3).scratch _ 8 = _
    rw [s344_scratch, scr₃, preserve _ _ _ _ _ _ (.inr (by have := table_below (b := b) hq; omega)),
      preserve _ _ _ _ _ _ (.inr (by have := table_below (b := b) hq; omega))]
    exact h.tab b q hq
  · intro q hq
    rw [compact_scratch]; show loadBytes (s344 a S3).scratch _ 8 = _ ∧ loadBytes (s344 a S3).scratch _ 8 = _
    rw [s344_scratch, scr₃]
    have sz : stbase a + 16 * k + 16 ≤ s.scratch.size := by rw [h.size]; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with old | rfl
    · rw [preserve _ _ _ _ _ _ (.inr (by omega)), preserve _ _ _ _ _ _ (.inr (by omega)),
        preserve _ _ _ _ _ _ (.inr (by omega)), preserve _ _ _ _ _ _ (.inr (by omega))]
      exact h.init q old
    · constructor
      · rw [preserve _ _ _ _ _ _ (.inr (by omega)), roundtrip8 _ _ _ (by omega)]
      · rw [roundtrip8 _ _ _ (by simp only [writeBytes_size]; omega)]


private theorem pl_run {a : Call} (hv : valid layout a = true) :
    ∀ (r k : Nat) (s : Cpu), words a - k = r → Pl a k s →
      ∃ t, Path layout a (4 * r) s t ∧ Pl a (words a) t
  | 0, k, s, hr, h => by
    have : k = words a := by have := h.le; omega
    subst this
    exact ⟨s, (Path.nil s).mono (by omega), h⟩
  | r+1, k, s, hr, h => by
    obtain ⟨t, p, h'⟩ := pl_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := pl_run hv r (k+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-- The model's initial blocks for two or more words. -/
private theorem split_get : ∀ (n : Nat) (xs : Bytes) (k : Nat), k < n → 64 * k < xs.length →
    (splitWords n xs)[k]? = some (seed ((xs.drop (64 * k)).take 64) 0)
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n+1, xs, k, hk, hl => by
    have ne : xs.isEmpty = false := by
      cases xs with
      | nil => simp at hl
      | cons _ _ => rfl
    rw [splitWords, ne]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Bool.false_eq_true, ite_false, List.getElem?_cons_succ]
      rw [split_get n (xs.drop 64) k (by omega) (by simp; omega), List.drop_drop]
      congr 4
      omega

private theorem split_len : ∀ (n : Nat) (xs : Bytes), xs.length ≤ 64 * n →
    (splitWords n xs).length = (xs.length + 63) / 64
  | 0, xs, h => by
    have : xs.length = 0 := by omega
    simp [splitWords, this]
  | n+1, xs, h => by
    rw [splitWords]
    cases e : xs.isEmpty
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      rw [split_len n (xs.drop 64) (by simp; omega)]
      have : 0 < xs.length := by
        cases xs with
        | nil => simp at e
        | cons _ _ => simp
      simp only [List.length_drop]
      omega
    · simp only [ite_true, List.length_nil]
      rw [List.isEmpty_iff] at e
      simp [e]

theorem multi_setup {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Cleared a s)
    (hw : 2 ≤ words a) : ∃ t, Path layout a (4 * a.m + 5 * words a + 16) s t ∧ Multi a t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  obtain ⟨s1, p1, h1⟩ := start192 hv h hw
  obtain ⟨s2, p2, h2⟩ := pop_run hv (a.m - 0) 0 s1 rfl h1
  obtain ⟨s3, p3, h3⟩ := pop_end hv h2
  obtain ⟨s4, p4, h4⟩ := pl_run hv (words a - 0) 0 s3 rfl h3
  have cond : evalCond .uge (flagsOfSub (s4.r .r11) (s4.slot 32)) = true := by
    have := ws_lt hv
    rw [h4.r11, h4.ws.val, uge_w (by omega) (by omega)]; simp
  have t5 := tick326_taken a s4 cond
  have p5 := step1 h4.toFrame h4.pc (by rw [t5]; exact ok326 h4.toTb)
  rw [t5] at p5
  have b5 := (tb326 h4.toTb).with_pc 845
  have big : 64 < a.m := by have := h.two; unfold words at hw; omega
  refine ⟨_, ((((p1.cat p2).cat p3).cat p4).cat p5).mono (by omega),
    ⟨b5.toFrame, rfl, b5.ws, b5.top, b5.yb, b5.score, b5.base, ?_, ?_, ?_⟩⟩
  · show (j326 a s4).r .r9 = _
    rw [j326_eq, s326_keep a s4 .r9 (by decide)]; exact h4.st
  · intro b _ k hk
    show loadBytes (j326 a s4).scratch _ 8 = _
    rw [j326_eq, s326_scratch, h4.tab b k hk, part_full hx]
  · have st : start a.x = splitWords (words a) a.x := by
      unfold start words
      rw [hx]
      split
      · omega
      · rfl
    rw [st]
    refine ⟨by rw [split_len _ _ (by unfold words; omega), hx]; rfl, ?_⟩
    intro k r hr
    have hk : k < words a := by
      have := (List.getElem?_eq_some_iff.mp hr).1
      rwa [split_len _ _ (by unfold words; omega), hx] at this
    rw [split_get (words a) a.x k hk (by unfold words at hk; omega)] at hr
    cases hr
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show loadBytes (j326 a s4).scratch _ 8 = _
      rw [j326_eq, s326_scratch]
      exact (h4.init k hk).1
    · show loadBytes (j326 a s4).scratch _ 8 = _
      rw [j326_eq, s326_scratch]
      exact (h4.init k hk).2

end NobleByteLev.Myers.Native
