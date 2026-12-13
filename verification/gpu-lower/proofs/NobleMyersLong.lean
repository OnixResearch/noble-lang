import NobleMyersFrame

/-!
Three or more pattern words (m ≥ 129): 0x501 .. 0x752. For each text byte,
0x542 selects the table row and resets the edge slots; the inner loop
0x57b .. 0x669 runs each word below the top with the add carry and the
shifted-in edge bits in stack slots; the top word 0x681 .. 0x74e also probes
the score at bit \`(m-1) % 64\`; 0x752 counts the byte.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic -/

private theorem n_lt {a : Call} (hv : valid layout a = true) : a.n < 2^30 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

private theorem ws_lt {a : Call} (hv : valid layout a = true) : words a < 2^25 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  unfold words; omega

private theorem three_m {a : Call} (hw : 3 ≤ words a) : 129 ≤ a.m := by
  unfold words at hw; omega

private theorem budget (a : Call) : stbase a + 16 * words a ≤ 2048 + 40 * a.m := by
  have hw : words a = (a.m + 63) / 64 := rfl
  unfold stbase; omega

private theorem or_bits (x y : Bool) :
    evalAluOp .bor (w x.toNat) (w y.toNat) = w (x || y).toNat := by
  cases x <;> cases y <;> rfl

private theorem carry_native (t P : W) (cin : Bool) :
    evalAluOp .bor (w ((t + P).ult t).toNat)
        (w ((evalAluOp .add (t + P) (w cin.toNat)).ult (t + P)).toNat) =
      w (carryOut t P cin).toNat := by
  show evalAluOp .bor (w ((t + P).ult t).toNat) (w ((t + P + w cin.toNat).ult (t + P)).toNat) = _
  rw [or_bits]
  simp only [carryOut, inject_w]

private theorem mul_byte {b W : Nat} (hb : b < 256) (hW : W < 2^25) :
    w b * w (8 * W) = w (8 * (b * W + 0)) := by
  have hbW : b * W ≤ 255 * W := Nat.mul_le_mul_right _ (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_w (by omega), toNat_w (by omega), toNat_w (by omega),
    Nat.mul_left_comm, Nat.mod_eq_of_lt (by omega), Nat.add_zero]

private theorem sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2^64) :
    evalAluOp .sub (w n) ((0x1#8).signExtend 64) = w (n - 1) := by
  rw [show ((0x1#8).signExtend 64 : W) = w 1 by decide]
  apply BitVec.eq_of_toNat_eq
  show (w n - w 1).toNat = _
  rw [BitVec.toNat_sub, toNat_w hn, toNat_w (by decide), toNat_w (by omega)]
  omega

private theorem addr_cat (x : W) (o k : Nat) : x + w o + w k = x + w (o + k) := by
  rw [BitVec.add_assoc, w_add]

private theorem addr_m (x : W) (o k : Nat) : x + w o + (w k + 0x8#64) = x + w (o + k + 8) := by
  rw [show (0x8#64 : W) = w 8 from rfl, w_add, BitVec.add_assoc, w_add, Nat.add_assoc]

/-! ### Words processed so far -/

private theorem advance_snoc (b : UInt8) : ∀ (l : List Block) (r : Block) (c : Edge),
    NobleByteLev.advance b (l ++ [r]) c =
      ((NobleByteLev.advance b l c).1 ++ [(update r (NobleByteLev.advance b l c).2 b).1],
        (update r (NobleByteLev.advance b l c).2 b).2)
  | [], r, c => rfl
  | q :: l, r, c => by
    simp only [List.cons_append, NobleByteLev.advance, advance_snoc b l r]

private theorem advance_length (b : UInt8) : ∀ (l : List Block) (c : Edge),
    (NobleByteLev.advance b l c).1.length = l.length
  | [], _ => rfl
  | q :: l, c => by simp only [NobleByteLev.advance, List.length_cons, advance_length b l]

private theorem mid_get {done post : List Block} {x y : Block} {i : Nat} (hi : i ≠ done.length) :
    (done ++ x :: post)[i]? = (done ++ y :: post)[i]? := by
  rcases Nat.lt_or_ge i done.length with lt | ge
  · rw [List.getElem?_append_left lt, List.getElem?_append_left lt]
  · rw [List.getElem?_append_right ge, List.getElem?_append_right ge]
    obtain ⟨d, hd⟩ : ∃ d, i - done.length = d + 1 := ⟨i - done.length - 1, by omega⟩
    rw [hd, List.getElem?_cons_succ, List.getElem?_cons_succ]

private theorem mid_at {done post : List Block} {x : Block} :
    (done ++ x :: post)[done.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- Storing the next planes of word \`done.length\`. -/
private theorem planes_step {a : Call} {buf : Buf} {done post : List Block} {r r' : Block}
    (h : Planes a buf (done ++ r :: post)) (hx : r'.x = r.x) (hp : r'.pad = r.pad)
    (sz : stbase a + 16 * done.length + 16 ≤ buf.size) :
    Planes a (writeBytes (stbase a + 16 * done.length + 8) r'.v.m 8
      (writeBytes (stbase a + 16 * done.length) r'.v.p 8 buf)) ((done ++ [r']) ++ post) := by
  obtain ⟨len, el⟩ := h
  have s1 := writeBytes_size (stbase a + 16 * done.length) r'.v.p 8 buf
  rw [List.append_assoc, List.singleton_append]
  refine ⟨by rw [← len]; simp, ?_⟩
  intro i q hq
  by_cases hi : i = done.length
  · subst hi
    rw [mid_at] at hq
    cases hq
    obtain ⟨x, pad, -, -⟩ := el done.length r mid_at
    refine ⟨hx.trans x, hp.trans pad, ?_, ?_⟩
    · rw [preserve (stbase a + 16 * done.length + 8) r'.v.m 8 _ (stbase a + 16 * done.length) 8
        (.inr (by omega))]
      exact roundtrip8 _ _ _ (by omega)
    · exact roundtrip8 _ _ _ (by rw [s1]; omega)
  · rw [mid_get (y := r) hi] at hq
    obtain ⟨x, pad, P, M⟩ := el i q hq
    refine ⟨x, pad, ?_, ?_⟩
    · rw [preserve (stbase a + 16 * done.length + 8) r'.v.m 8 _ (stbase a + 16 * i) 8 (by omega),
        preserve (stbase a + 16 * done.length) r'.v.p 8 buf (stbase a + 16 * i) 8 (by omega)]
      exact P
    · rw [preserve (stbase a + 16 * done.length + 8) r'.v.m 8 _ (stbase a + 16 * i + 8) 8
        (by omega), preserve (stbase a + 16 * done.length) r'.v.p 8 buf (stbase a + 16 * i + 8) 8
        (by omega)]
      exact M

/-- The model side of one text byte. -/
private theorem model_end {a : Call} {j : Nat} {b : UInt8} {rs : List Block}
    (rows : Rows (a.y.take j) [] rs a.x) (hb : a.y[j]? = some b) :
    Rows (a.y.take (j+1)) [] (NobleByteLev.advance b rs first).1 a.x ∧
    w (D a.x (a.y.take j)) + w (NobleByteLev.advance b rs first).2.p.toNat -
      w (NobleByteLev.advance b rs first).2.m.toNat = w (D a.x (a.y.take (j+1))) := by
  have take : a.y.take (j+1) = a.y.take j ++ [b] := by rw [List.take_add_one, hb]; rfl
  have first_ok : Delta (D [] (a.y.take j)) (D [] (a.y.take j ++ [b])) first := by
    simp [nil_D, Delta, first]
  obtain ⟨next, delta⟩ := rows_advance b first rows first_ok
  rw [take]
  exact ⟨next, score_step delta⟩

/-! ### The kept part of the state -/

private structure LB (a : Call) (s : Cpu) : Prop extends Frame a s where
  three : 3 ≤ words a
  yb : Has s 56 a.yptr
  top : Has s 64 (w ((a.m - 1) % 64))
  w8 : Has s 104 (w (8 * words a))
  wm : Has s 112 (w (words a - 1))
  base : s.r .r15 = a.base
  st : s.r .r9 = a.base + w (stbase a)

private theorem LB.carry {a : Call} {s t : Cpu} (h : LB a s) (ok : t.ok = true)
    (live : t.returned = s.returned) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (r15 : t.r .r15 = s.r .r15) (r9 : t.r .r9 = s.r .r9)
    (stk : ∀ k, k ≠ 56 → k ≠ 64 → k ≠ 72 → k ≠ 80 → k ≠ 88 → k ≠ 96 → k ≠ 120 → k ≠ 128 →
      t.stack k = s.stack k)
    (sz : t.scratch.size = s.scratch.size) : LB a t where
  toFrame := h.toFrame.carry ok live sp bp
    (fun k _ hk => stk k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) sz
  three := h.three
  yb := by unfold Has; rw [stk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.yb
  top := by unfold Has; rw [stk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.top
  w8 := by unfold Has; rw [stk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.w8
  wm := by unfold Has; rw [stk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.wm
  base := r15.trans h.base
  st := r9.trans h.st

private theorem LB.compact {a : Call} {s : Cpu} (h : LB a s) : LB a (compact layout s) where
  toFrame := h.toFrame.compact
  three := h.three
  yb := h.yb.compact (by decide) (by decide)
  top := h.top.compact (by decide) (by decide)
  w8 := h.w8.compact (by decide) (by decide)
  wm := h.wm.compact (by decide) (by decide)
  base := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.base
  st := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.st

private theorem LB.with_pc {a : Call} {s : Cpu} (h : LB a s) (pc : Nat) : LB a {s with pc} :=
  h.carry h.ok rfl rfl rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl

/-- At 0x531 after \`j\` text bytes. -/
private structure Lng (a : Call) (j : Nat) (s : Cpu) : Prop extends LB a s where
  pc : s.pc = 1329
  le : j ≤ a.n
  ctr : Has s 80 (w j)
  score : Has s 48 (w (D a.x (a.y.take j)))
  masks : Masks a s.scratch
  rows : ∃ rs, Rows (a.y.take j) [] rs a.x ∧ Planes a s.scratch rs

/-- At 0x57b in text byte \`j\` (= \`b\`) before word \`k\`. -/
private structure Inn (a : Call) (j k : Nat) (b : UInt8) (rs : List Block) (s : Cpu) : Prop
    extends LB a s where
  pc : s.pc = 1403
  lt : j < a.n
  hb : a.y[j]? = some b
  kw : k < words a
  len : rs.length = words a
  ctr : Has s 80 (w j)
  score : Has s 48 (w (D a.x (a.y.take j)))
  kc : Has s 72 (w k)
  rsi : s.r .rsi = w (8 * (b.toNat * words a + k))
  r10 : s.r .r10 = w (16 * k)
  cin : Has s 24 (w (NobleByteLev.advance b (rs.take k) first).2.m.toNat)
  cp : Has s 16 (w (NobleByteLev.advance b (rs.take k) first).2.p.toNat)
  cm : Has s 8 (w (NobleByteLev.advance b (rs.take k) first).2.m.toNat)
  masks : Masks a s.scratch
  rows : Rows (a.y.take j) [] rs a.x
  planes : Planes a s.scratch ((NobleByteLev.advance b (rs.take k) first).1 ++ rs.drop k)

/-! ### Entry (0x34d taken, 0x501) and exit (0x531 taken) -/

private theorem start501 {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : 3 ≤ words a) : ∃ t, Path layout a 2 s t ∧ Lng a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hW := ws_lt hv
  have w80 : s.stack 80 = some (w (words a)) := h.ws
  have ok1 : (j34d a s).ok = true := by
    rw [j34d_eq, s34d_ok, h.ok, h.inFrame (d := 32) (by decide) (by decide) (by decide), w80]; rfl
  have t1 := tick34d_taken a s (by
    rw [h.ws.val, ne_w (by omega) (by decide)]; simp only [decide_eq_true_eq]; omega)
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have f1 := with_pc (h.toFrame.carry ok1 (by rw [j34d_eq, s34d_returned])
    (by rw [j34d_eq, s34d_regs]) (by rw [j34d_eq, s34d_regs])
    (fun _ _ _ => by rw [j34d_eq, s34d_stack]) (by rw [j34d_eq, s34d_scratch])) 1281
  have stk1 : ({j34d a s with pc := 1281} : Cpu).stack = s.stack := by
    show (j34d a s).stack = _; rw [j34d_eq, s34d_stack]
  have regs1 : ({j34d a s with pc := 1281} : Cpu).r = s.r := by
    show (j34d a s).r = _; rw [j34d_eq, s34d_regs]
  have scr1 : ({j34d a s with pc := 1281} : Cpu).scratch = s.scratch := by
    show (j34d a s).scratch = _; rw [j34d_eq, s34d_scratch]
  have w80' : ({j34d a s with pc := 1281} : Cpu).stack 80 = some (w (words a)) := by
    rw [stk1]; exact w80
  have ok2 : (s501 a {j34d a s with pc := 1281}).ok = true := by
    rw [s501_ok, f1.ok, f1.inFrame (d := 32) (by decide) (by decide) (by decide), w80', f1.inFrame (d := 112) (by decide) (by decide) (by decide),
      f1.inFrame (d := 104) (by decide) (by decide) (by decide), f1.inFrame (d := 24) (by decide) (by decide) (by decide),
      f1.inFrame (d := 16) (by decide) (by decide) (by decide), f1.inFrame (d := 8) (by decide) (by decide) (by decide),
      f1.inFrame (d := 80) (by decide) (by decide) (by decide)]
    rfl
  have p2 := step1 f1 rfl (by rw [tick501]; exact ok2)
  rw [tick501] at p2
  generalize ({j34d a s with pc := 1281} : Cpu) = S at f1 stk1 regs1 scr1 w80' ok2 p1 p2
  have keep : ∀ k, k ≠ 128 → k ≠ 56 → k ≠ 64 → k ≠ 72 → k ≠ 152 → k ≠ 160 →
      (s501 a S).stack k = s.stack k := fun k h1 h2 h3 h4 h5 h6 => by
    rw [s501_stack_keep a S k h1 h2 h3 h4 h5 h6, stk1]
  have pl := h.planes
  have st := rows_start a.x
  refine ⟨_, p1.cat p2, ⟨⟨f1.carry ok2 (s501_returned a S) (s501_keep a S .rsp (by decide))
    (s501_keep a S .rbp (by decide)) (fun k _ hk => s501_stack_keep a S k (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)) (by rw [s501_scratch]), hw,
    by unfold Has; rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.yb,
    by unfold Has; rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.top,
    ?_, ?_, by rw [s501_keep a S .r15 (by decide), regs1]; exact h.base,
    by rw [s501_keep a S .r9 (by decide), regs1]; exact h.st⟩,
    s501_pc a S, Nat.zero_le _, (s501_slot128 a S).trans rfl, ?_, ?_, ⟨start a.x, st, ?_⟩⟩⟩
  · show (s501 a S).stack 152 = _
    rw [s501_slot152, Has.val (show Has S 32 (w (words a)) from w80'),
      shl_w (by decide) (by omega)]
    congr 2; omega
  · show (s501 a S).stack 160 = _
    rw [s501_slot160, Has.val (show Has S 32 (w (words a)) from w80'), sub_one (by omega) (by omega)]
  · show (s501 a S).stack 96 = _
    rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), show a.y.take 0 = [] from rfl, D_nil, hx]
    exact h.score
  · rw [s501_scratch, scr1]; exact h.masks
  · rw [s501_scratch, scr1]; exact pl

private theorem lng_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Lng a j s)
    (done : a.n ≤ j) : ∃ t, Path layout a 1 s t ∧ Done a t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have nl := n_lt hv
  have c128 : s.stack 128 = some (w j) := h.ctr
  have n144 : s.stack 144 = some (w a.n) := h.n
  have cond : evalCond .uge (flagsOfSub (s.slot 80) (s.slot 96)) = true := by
    rw [h.ctr.val, h.n.val, uge_w (by have := h.le; omega) (by omega)]
    simp [done]
  have ok1 : (j531 a s).ok = true := by
    rw [j531_eq, s531_ok, h.ok, h.inFrame (d := 80) (by decide) (by decide) (by decide), c128,
      h.inFrame (d := 96) (by decide) (by decide) (by decide), n144]
    rfl
  have t1 := tick531_taken a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  refine ⟨_, p1, ⟨with_pc (h.toFrame.carry ok1 (by rw [j531_eq, s531_returned])
    (by rw [j531_eq, s531_keep a s .rsp (by decide) (by decide)])
    (by rw [j531_eq, s531_keep a s .rbp (by decide) (by decide)])
    (fun _ _ _ => by rw [j531_eq, s531_stack]) (by rw [j531_eq, s531_scratch])) 1890, rfl, ?_⟩⟩
  show (j531 a s).stack 96 = _
  rw [j531_eq, s531_stack, ← List.take_of_length_le (show a.y.length ≤ j by omega)]
  exact h.score

/-! ### Row setup: 0x531 (fall through) and 0x542 -/

set_option maxHeartbeats 1000000 in
private theorem row_start {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Lng a j s)
    (lt : j < a.n) : ∃ b rs t, Path layout a 2 s t ∧ Inn a j 0 b rs t := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have nl := n_lt hv
  have hW := ws_lt hv
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨rs, rows, pl⟩ := h.rows
  -- 0x531
  have c128 : s.stack 128 = some (w j) := h.ctr
  have n144 : s.stack 144 = some (w a.n) := h.n
  have cond : evalCond .uge (flagsOfSub (s.slot 80) (s.slot 96)) = false := by
    rw [h.ctr.val, h.n.val, uge_w (by omega) (by omega)]
    simp; omega
  have ok1 : (j531 a s).ok = true := by
    rw [j531_eq, s531_ok, h.ok, h.inFrame (d := 80) (by decide) (by decide) (by decide), c128,
      h.inFrame (d := 96) (by decide) (by decide) (by decide), n144]
    rfl
  have t1 := tick531_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rcx → (j531 a s).r r = s.r r := fun r h1 h2 => by
    rw [j531_eq, s531_keep a s r h1 h2]
  have stk1 : (j531 a s).stack = s.stack := by rw [j531_eq, s531_stack]
  have scr1 : (j531 a s).scratch = s.scratch := by rw [j531_eq, s531_scratch]
  have d1 : LB a (j531 a s) := h.toLB.carry ok1 (by rw [j531_eq, s531_returned])
    (keep1 .rsp (by decide) (by decide)) (keep1 .rbp (by decide) (by decide))
    (keep1 .r15 (by decide) (by decide)) (keep1 .r9 (by decide) (by decide))
    (fun k _ _ _ _ _ _ _ _ => by rw [stk1]) (by rw [scr1])
  have pc1 : (j531 a s).pc = 1346 := by rw [j531_eq, s531_pc]
  generalize j531 a s = S at d1 stk1 scr1 pc1 p1
  -- 0x542
  have s128 : S.stack 128 = some (w j) := by rw [stk1]; exact c128
  have s152 : S.stack 152 = some (w (8 * words a)) := d1.w8
  have byte : loadHeap a S (S.slot 56 + S.slot 80) true = some (byteW b) := by
    rw [d1.yb.val, Has.val (show Has S 80 (w j) from s128)]; exact readY hv S hb
  have ok2 : (s542 a S).ok = true := by
    rw [s542_ok, d1.ok, d1.inFrame (d := 56) (by decide) (by decide) (by decide),
      (show S.stack 104 = some a.yptr from d1.yb), d1.inFrame (d := 80) (by decide) (by decide) (by decide), s128,
      byte, d1.inFrame (d := 104) (by decide) (by decide) (by decide), s152, d1.inFrame (d := 24) (by decide) (by decide) (by decide),
      d1.inFrame (d := 16) (by decide) (by decide) (by decide), d1.inFrame (d := 8) (by decide) (by decide) (by decide),
      d1.inFrame (d := 72) (by decide) (by decide) (by decide)]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick542]; exact ok2)
  rw [tick542] at p2
  have keep2 : ∀ k, k ≠ 120 → k ≠ 56 → k ≠ 64 → k ≠ 72 → (s542 a S).stack k = s.stack k :=
    fun k h1 h2 h3 h4 => by rw [s542_stack_keep a S k h1 h2 h3 h4, stk1]
  have one32 : ((0x1#32).setWidth 64 : W) = w 1 := by decide
  refine ⟨b, rs, _, p1.cat p2, ⟨d1.carry ok2 (s542_returned a S) (s542_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s542_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s542_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s542_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun k h56 h64 h72 _ _ _ h120 _ => s542_stack_keep a S k h120 h56 h64 h72) (by rw [s542_scratch]),
    s542_pc a S, lt, hb, by have := h.three; omega, by rw [pl.1], ?_, ?_,
    (s542_slot120 a S).trans rfl, ?_, s542_r10 a S, (s542_slot72 a S).trans rfl, ?_,
    (s542_slot56 a S).trans rfl, ?_, rows, ?_⟩⟩
  · show (s542 a S).stack 128 = _
    rw [keep2 _ (by decide) (by decide) (by decide) (by decide)]; exact c128
  · show (s542 a S).stack 96 = _
    rw [keep2 _ (by decide) (by decide) (by decide) (by decide)]; exact h.score
  · rw [s542_rsi, byte, Option.getD_some, Has.val (show Has S 104 (w (8 * words a)) from s152),
      byteW_w, mul_byte b.toNat_lt hW]
  · show (s542 a S).stack 64 = _
    rw [s542_slot64, one32]; rfl
  · rw [s542_scratch, scr1]; exact h.masks
  · rw [s542_scratch, scr1]; exact pl

/-! ### One word below the top -/

set_option maxHeartbeats 1000000 in
/-- 0x57b (fall through) and 0x58c: word \`k\`'s mask, planes and add. -/
private theorem in1 {a : Call} {s : Cpu} {k i : Nat} {eq : W} {v : Plane} {cin : Bool}
    (hv : valid layout a = true) (h : LB a s) (pc : s.pc = 1403) (kc : Has s 72 (w k))
    (kl : k + 1 < words a) (rsi : s.r .rsi = w (8 * i)) (r10 : s.r .r10 = w (16 * k))
    (fits : 8 * i + 8 ≤ 2048 + 40 * a.m) (room : stbase a + 16 * k + 16 ≤ 2048 + 40 * a.m)
    (e : loadBytes s.scratch (8 * i) 8 = some eq)
    (lp : loadBytes s.scratch (stbase a + 16 * k) 8 = some v.p)
    (lm : loadBytes s.scratch (stbase a + 16 * k + 8) 8 = some v.m)
    (c24 : Has s 24 (w cin.toNat)) :
    ∃ t, Path layout a 2 s t ∧ LB a t ∧ t.pc = 1475 ∧ t.scratch = s.scratch ∧
      (∀ q, q ≠ 88 → t.stack q = s.stack q) ∧ t.r .rsi = s.r .rsi ∧ t.r .r10 = s.r .r10 ∧
      Has t 40 (w ((evalAluOp .band eq v.p + v.p).ult (evalAluOp .band eq v.p)).toNat) ∧
      t.r .rdi = eq ∧ t.r .r8 = v.p ∧ t.r .r12 = v.m ∧ t.r .r13 = evalAluOp .bor eq v.m ∧
      t.r .r11 = evalAluOp .band eq v.p + v.p ∧
      t.r .rax = evalAluOp .add (evalAluOp .band eq v.p + v.p) (w cin.toNat) ∧
      t.r .r14 = s.r .r10 + 0x8#64 := by
  have hW := ws_lt hv
  -- 0x57b
  have k120 : s.stack 120 = some (w k) := kc
  have m160 : s.stack 160 = some (w (words a - 1)) := h.wm
  have cond : evalCond .uge (flagsOfSub (s.slot 72) (s.slot 112)) = false := by
    rw [kc.val, h.wm.val, uge_w (by omega) (by omega)]
    simp; omega
  have ok1 : (j57b a s).ok = true := by
    rw [j57b_eq, s57b_ok, h.ok, h.inFrame (d := 72) (by decide) (by decide) (by decide), k120,
      h.inFrame (d := 112) (by decide) (by decide) (by decide), m160]
    rfl
  have t1 := tick57b_fall a s cond
  have p1 := step1 h.toFrame pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rcx → (j57b a s).r r = s.r r := fun r h1 h2 => by
    rw [j57b_eq, s57b_keep a s r h1 h2]
  have stk1 : (j57b a s).stack = s.stack := by rw [j57b_eq, s57b_stack]
  have scr1 : (j57b a s).scratch = s.scratch := by rw [j57b_eq, s57b_scratch]
  have d1 : LB a (j57b a s) := h.carry ok1 (by rw [j57b_eq, s57b_returned])
    (keep1 .rsp (by decide) (by decide)) (keep1 .rbp (by decide) (by decide))
    (keep1 .r15 (by decide) (by decide)) (keep1 .r9 (by decide) (by decide))
    (fun q _ _ _ _ _ _ _ _ => by rw [stk1]) (by rw [scr1])
  have pc1 : (j57b a s).pc = 1420 := by rw [j57b_eq, s57b_pc]
  have rsiK : (j57b a s).r .rsi = s.r .rsi := keep1 .rsi (by decide) (by decide)
  have r10K : (j57b a s).r .r10 = s.r .r10 := keep1 .r10 (by decide) (by decide)
  have c72 : (j57b a s).stack 72 = some (w cin.toNat) := by rw [stk1]; exact c24
  generalize j57b a s = S at d1 stk1 scr1 pc1 p1 rsiK r10K c72
  -- 0x58c
  have A0 : S.r .r15 + S.r .rsi = a.base + w (8 * i) := by rw [d1.base, rsiK, rsi]
  have A1 : S.r .r9 + S.r .r10 = a.base + w (stbase a + 16 * k) := by
    rw [d1.st, r10K, r10, addr_cat]
  have A2 : S.r .r9 + (S.r .r10 + 0x8#64) = a.base + w (stbase a + 16 * k + 8) := by
    rw [d1.st, r10K, r10, addr_m]
  have L0 : loadHeap a S (S.r .r15 + S.r .rsi) false = some eq := by
    rw [A0, readScratch hv S (i := 8 * i) (by rw [layout_space]; omega), scr1]; exact e
  have L1 : loadHeap a S (S.r .r9 + S.r .r10) false = some v.p := by
    rw [A1, readScratch hv S (i := stbase a + 16 * k) (by rw [layout_space]; omega), scr1]; exact lp
  have L2 : loadHeap a S (S.r .r9 + (S.r .r10 + 0x8#64)) false = some v.m := by
    rw [A2, readScratch hv S (i := stbase a + 16 * k + 8) (by rw [layout_space]; omega), scr1]
    exact lm
  have ok2 : (s58c a S).ok = true := by
    rw [s58c_ok, d1.ok, L0, L1, L2, d1.inFrame (d := 40) (by decide) (by decide) (by decide),
      d1.inFrame (d := 24) (by decide) (by decide) (by decide), c72]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick58c]; exact ok2)
  rw [tick58c] at p2
  refine ⟨_, p1.cat p2, d1.carry ok2 (s58c_returned a S)
    (s58c_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s58c_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s58c_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s58c_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun q _ _ _ _ h88 _ _ _ => s58c_stack_keep a S q h88) (by rw [s58c_scratch]),
    s58c_pc a S, by rw [s58c_scratch, scr1], fun q h88 => by rw [s58c_stack_keep a S q h88, stk1],
    by rw [s58c_keep a S .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rsiK], by rw [s58c_keep a S .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10K],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (s58c a S).stack 88 = _
    simp only [s58c_slot88, L0, L1, Option.getD_some, setcc_movzx, ult_bit]
  · simp only [s58c_rdi, L0, Option.getD_some]
  · simp only [s58c_r8, L1, Option.getD_some]
  · simp only [s58c_r12, L2, Option.getD_some]
  · simp only [s58c_r13, L0, L2, Option.getD_some]
  · simp only [s58c_r11, L0, L1, Option.getD_some]
  · simp only [s58c_rax, L0, L1, Option.getD_some, Has.val (show Has S 24 (w cin.toNat) from c72)]
  · rw [s58c_r14, r10K]

set_option maxHeartbeats 1000000 in
/-- 0x5c3, 0x5f9 and 0x62c: word \`k\`'s carries, horizontal and next vertical planes. -/
private theorem in2 {a : Call} {s : Cpu} {eq : W} {v : Plane} {cin : Bool} {c : Edge} (h : LB a s)
    (pc : s.pc = 1475) (rdi : s.r .rdi = eq) (r8 : s.r .r8 = v.p) (r12 : s.r .r12 = v.m)
    (r13 : s.r .r13 = evalAluOp .bor eq v.m) (r11 : s.r .r11 = evalAluOp .band eq v.p + v.p)
    (rax : s.r .rax = evalAluOp .add (evalAluOp .band eq v.p + v.p) (w cin.toNat))
    (c40 : Has s 40 (w ((evalAluOp .band eq v.p + v.p).ult (evalAluOp .band eq v.p)).toNat))
    (c16 : Has s 16 (w c.p.toNat)) (c8 : Has s 8 (w c.m.toNat)) :
    ∃ t, Path layout a 3 s t ∧ LB a t ∧ t.pc = 1633 ∧ t.scratch = s.scratch ∧
      (∀ q, q ≠ 56 → q ≠ 64 → q ≠ 72 → q ≠ 80 → t.stack q = s.stack q) ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rbx → r ≠ .rdi → r ≠ .r8 → r ≠ .r11 → r ≠ .r12 →
        t.r r = s.r r) ∧
      Has t 24 (w ((horizontal v eq cin).m.getLsbD 63).toNat) ∧
      Has t 16 (w ((horizontal v eq cin).p.getLsbD 63).toNat) ∧
      Has t 8 (w ((horizontal v eq cin).m.getLsbD 63).toNat) ∧
      t.r .r11 = (vertical v (horizontal v eq cin) eq c 0).p ∧
      t.r .rdi = (vertical v (horizontal v eq cin) eq c 0).m := by
  -- 0x5c3
  have s88 : s.stack 88 = some (w ((evalAluOp .band eq v.p + v.p).ult (evalAluOp .band eq v.p)).toNat) :=
    c40
  have ok1 : (s5c3 a s).ok = true := by
    rw [s5c3_ok, h.ok, h.inFrame (d := 32) (by decide) (by decide) (by decide), h.inFrame (d := 40) (by decide) (by decide) (by decide), s88,
      h.inFrame (d := 24) (by decide) (by decide) (by decide)]
    rfl
  have p1 := step1 h.toFrame pc (by rw [tick5c3]; exact ok1)
  rw [tick5c3] at p1
  have d1 : LB a (s5c3 a s) := h.carry ok1 (s5c3_returned a s)
    (s5c3_keep a s .rsp (by decide) (by decide) (by decide) (by decide) (by decide)) (s5c3_keep a s .rbp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s5c3_keep a s .r15 (by decide) (by decide) (by decide) (by decide) (by decide)) (s5c3_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun q _ _ h72 h80 _ _ _ _ => s5c3_stack_keep a s q h80 h72) (by rw [s5c3_scratch])
  have CY : (s5c3 a s).stack 72 = some (w ((horizontal v eq cin).m.getLsbD 63).toNat) := by
    rw [s5c3_slot72, Has.val c40, setcc_movzx, ult_bit, rax, r11, carry_native,
      show evalAluOp .band eq v.p = eq &&& v.p from rfl, carryOut_eq_mh]
  have XH : (s5c3 a s).r .r11 = (((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq := by
    rw [s5c3_r11, rax, r8, rdi, xh_native]
  have XP : (s5c3 a s).r .rdi =
      evalAluOp .bor ((((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq) v.p := by
    rw [s5c3_rdi, rax, r8, rdi, xh_native]
  have P8 : (s5c3 a s).r .r8 = v.p := by rw [s5c3_keep a s .r8 (by decide) (by decide) (by decide) (by decide) (by decide), r8]
  have M12 : (s5c3 a s).r .r12 = v.m := by rw [s5c3_keep a s .r12 (by decide) (by decide) (by decide) (by decide) (by decide), r12]
  have V13 : (s5c3 a s).r .r13 = evalAluOp .bor eq v.m := by rw [s5c3_keep a s .r13 (by decide) (by decide) (by decide) (by decide) (by decide), r13]
  have stk1 : ∀ q, q ≠ 80 → q ≠ 72 → (s5c3 a s).stack q = s.stack q := s5c3_stack_keep a s
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rbx → r ≠ .rdi → r ≠ .r11 →
      (s5c3 a s).r r = s.r r := s5c3_keep a s
  have scr1 : (s5c3 a s).scratch = s.scratch := s5c3_scratch a s
  have pc1 : (s5c3 a s).pc = 1529 := s5c3_pc a s
  generalize s5c3 a s = S at d1 CY XH XP P8 M12 V13 stk1 keep1 scr1 pc1 p1
  -- 0x5f9
  have s64 : S.stack 64 = some (w c.p.toNat) := by rw [stk1 64 (by decide) (by decide)]; exact c16
  have s56 : S.stack 56 = some (w c.m.toNat) := by rw [stk1 56 (by decide) (by decide)]; exact c8
  have ok2 : (s5f9 a S).ok = true := by
    rw [s5f9_ok, d1.ok, d1.inFrame (d := 16) (by decide) (by decide) (by decide), s64, d1.inFrame (d := 8) (by decide) (by decide) (by decide),
      s56]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick5f9]; exact ok2)
  rw [tick5f9] at p2
  have d2 : LB a (s5f9 a S) := d1.carry ok2 (s5f9_returned a S)
    (s5f9_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s5f9_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s5f9_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s5f9_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun q _ _ _ _ _ _ _ _ => by rw [s5f9_stack]) (by rw [s5f9_scratch])
  have HP : (s5f9 a S).r .rdi = (horizontal v eq cin).p := by
    rw [s5f9_rdi, M12, XP, hp_native] <;> rfl
  have HM : (s5f9 a S).r .rbx = (horizontal v eq cin).m := by
    rw [s5f9_rbx, P8, XH] <;> rfl
  have PH : (s5f9 a S).r .r8 = shiftIn (horizontal v eq cin).p c.p 0 := by
    rw [s5f9_r8, M12, XP, hp_native, Has.val (show Has S 16 (w c.p.toNat) from s64), shift_native]
      <;> rfl
  have MH : (s5f9 a S).r .rax = evalShiftOp .shl (horizontal v eq cin).m 1 := by
    rw [s5f9_rax, P8, XH] <;> rfl
  have CM : (s5f9 a S).r .rcx = w c.m.toNat := by
    rw [s5f9_rcx]; exact Has.val (show Has S 8 (w c.m.toNat) from s56)
  have V13' : (s5f9 a S).r .r13 = evalAluOp .bor eq v.m := by
    rw [s5f9_keep a S .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), V13]
  have stk2 : (s5f9 a S).stack = S.stack := s5f9_stack a S
  have keep2 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rbx → r ≠ .rdi → r ≠ .r8 → r ≠ .r11 →
      (s5f9 a S).r r = S.r r := s5f9_keep a S
  have scr2 : (s5f9 a S).scratch = s.scratch := by rw [s5f9_scratch, scr1]
  have pc2 : (s5f9 a S).pc = 1580 := s5f9_pc a S
  generalize s5f9 a S = T at d2 HP HM PH MH CM V13' stk2 keep2 scr2 pc2 p2
  -- 0x62c
  have ok3 : (s62c a T).ok = true := by
    rw [s62c_ok, d2.ok, d2.inFrame (d := 16) (by decide) (by decide) (by decide), d2.inFrame (d := 8) (by decide) (by decide) (by decide)]
    rfl
  have p3 := step1 d2.toFrame pc2 (by rw [tick62c]; exact ok3)
  rw [tick62c] at p3
  refine ⟨_, (p1.cat p2).cat p3, d2.carry ok3 (s62c_returned a T)
    (s62c_keep a T .rsp (by decide) (by decide) (by decide) (by decide)) (s62c_keep a T .rbp (by decide) (by decide) (by decide) (by decide))
    (s62c_keep a T .r15 (by decide) (by decide) (by decide) (by decide)) (s62c_keep a T .r9 (by decide) (by decide) (by decide) (by decide))
    (fun q h56 h64 _ _ _ _ _ _ => s62c_stack_keep a T q h56 h64) (by rw [s62c_scratch]),
    s62c_pc a T, by rw [s62c_scratch, scr2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q h56 h64 h72 h80
    rw [s62c_stack_keep a T q h56 h64, stk2, stk1 q h80 h72]
  · intro r h1 h2 h3 h4 h5 h6 h7
    rw [s62c_keep a T r h1 h4 h6 h7, keep2 r h1 h2 h3 h4 h5 h6, keep1 r h1 h2 h3 h4 h6]
  · show (s62c a T).stack 72 = _
    rw [s62c_stack_keep a T 72 (by decide) (by decide), stk2]; exact CY
  · show (s62c a T).stack 64 = _
    rw [s62c_slot64, HP, shr63]
  · show (s62c a T).stack 56 = _
    rw [s62c_slot56, HM, shr63]
  · rw [s62c_r11, MH, CM, shift_native, V13', PH, xor_ones8] <;> rfl
  · rw [s62c_rdi, PH, V13'] <;> rfl

set_option maxHeartbeats 1000000 in
/-- 0x661 and 0x665: word \`k\`'s next planes to scratch; 0x669: on to word \`k+1\`. -/
private theorem in3 {a : Call} {s : Cpu} {k i : Nat} {Pn Mn : W} (hv : valid layout a = true)
    (h : LB a s) (pc : s.pc = 1633) (kc : Has s 72 (w k)) (rsi : s.r .rsi = w (8 * i))
    (r10 : s.r .r10 = w (16 * k)) (r14 : s.r .r14 = w (16 * k) + 0x8#64)
    (r11 : s.r .r11 = Pn) (rdi : s.r .rdi = Mn) (room : stbase a + 16 * k + 16 ≤ 2048 + 40 * a.m) :
    ∃ t, Path layout a 3 s t ∧ LB a t ∧ t.pc = 1403 ∧ Has t 72 (w (k+1)) ∧
      t.r .rsi = w (8 * i + 8) ∧ t.r .r10 = w (16 * (k+1)) ∧
      (∀ q, q ≠ 120 → q % 8 = 0 → q ≤ 160 → t.stack q = s.stack q) ∧
      t.scratch = writeBytes (stbase a + 16 * k + 8) Mn 8
        (writeBytes (stbase a + 16 * k) Pn 8 s.scratch) := by
  -- 0x661
  have eff1 : effective (s661 a s) ⟨.r9, some .r10, 0x0#64⟩ = a.base + w (stbase a + 16 * k) := by
    show (s661 a s).r .r9 + (s661 a s).r .r10 = _
    rw [s661_regs, h.st, r10, addr_cat]
  have t1 : tick layout a 1633 s = stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11) :=
    store_tick hv (tick661 a s) (by decide) eff1 (by rw [s661_scratch]; exact h.size) (by omega)
      (by rw [s661_pc]; decide)
  have ok1 : (stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11)).ok = true := by
    rw [stored_ok, s661_ok]; exact h.ok
  have p1 := step1 h.toFrame pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have d1 : LB a (stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11)) := h.carry ok1
    (by rw [stored_returned, s661_returned]) (by rw [stored_r, s661_regs])
    (by rw [stored_r, s661_regs]) (by rw [stored_r, s661_regs]) (by rw [stored_r, s661_regs])
    (fun q _ _ _ _ _ _ _ _ => by rw [stored_stack, s661_stack]) (by rw [stored_size, s661_scratch])
  have r1 : (stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11)).r = s.r := by
    rw [stored_r, s661_regs]
  have scr1 : (stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11)).scratch =
      writeBytes (stbase a + 16 * k) Pn 8 s.scratch := by
    rw [stored_scratch, s661_scratch, s661_regs, r11]
  have stk1 : (stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11)).stack = s.stack := by
    rw [stored_stack, s661_stack]
  have pc1 : (stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11)).pc = 1637 := by
    rw [stored_pc, s661_pc]
  generalize stored (s661 a s) (stbase a + 16 * k) ((s661 a s).r .r11) = T at d1 r1 scr1 stk1 pc1 p1 ok1
  -- 0x665
  have eff2 : effective (s665 a T) ⟨.r9, some .r14, 0x0#64⟩ = a.base + w (stbase a + 16 * k + 8) := by
    show (s665 a T).r .r9 + (s665 a T).r .r14 = _
    rw [s665_regs, r1, h.st, r14, addr_m]
  have t2 : tick layout a 1637 T = stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi) :=
    store_tick hv (tick665 a T) (by decide) eff2
      (by rw [s665_scratch, scr1, writeBytes_size]; exact h.size) (by omega)
      (by rw [s665_pc]; decide)
  have ok2 : (stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi)).ok = true := by
    rw [stored_ok, s665_ok]; exact d1.ok
  have p2 := step1 d1.toFrame pc1 (by rw [t2]; exact ok2)
  rw [t2] at p2
  have d2 : LB a (stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi)) := d1.carry ok2
    (by rw [stored_returned, s665_returned]) (by rw [stored_r, s665_regs])
    (by rw [stored_r, s665_regs]) (by rw [stored_r, s665_regs]) (by rw [stored_r, s665_regs])
    (fun q _ _ _ _ _ _ _ _ => by rw [stored_stack, s665_stack]) (by rw [stored_size, s665_scratch])
  have r2 : (stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi)).r = s.r := by
    rw [stored_r, s665_regs, r1]
  have scr2 : (stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi)).scratch =
      writeBytes (stbase a + 16 * k + 8) Mn 8 (writeBytes (stbase a + 16 * k) Pn 8 s.scratch) := by
    rw [stored_scratch, s665_scratch, s665_regs, r1, rdi, scr1]
  have stk2 : (stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi)).stack = s.stack := by
    rw [stored_stack, s665_stack, stk1]
  have pc2 : (stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi)).pc = 1641 := by
    rw [stored_pc, s665_pc]
  generalize stored (s665 a T) (stbase a + 16 * k + 8) ((s665 a T).r .rdi) = U at d2 r2 scr2 stk2 pc2 p2 ok2
  -- 0x669
  have u120 : U.stack 120 = some (w k) := by rw [stk2]; exact kc
  have ok3 : (s669 a U).ok = true := by
    rw [s669_ok, d2.ok, d2.inFrame (d := 72) (by decide) (by decide) (by decide), u120]; rfl
  have p3 := step1 d2.toFrame pc2 (by rw [tick669, compact_ok]; exact ok3)
  rw [tick669] at p3
  have d3 : LB a (s669 a U) := d2.carry ok3 (s669_returned a U)
    (s669_keep a U .rsp (by decide) (by decide) (by decide))
    (s669_keep a U .rbp (by decide) (by decide) (by decide))
    (s669_keep a U .r15 (by decide) (by decide) (by decide))
    (s669_keep a U .r9 (by decide) (by decide) (by decide))
    (fun q _ _ _ _ _ _ h120 _ => s669_stack_keep a U q h120) (by rw [s669_scratch])
  have rr := (compact_preserves layout {s669 a U with pc := 1403} 0 (by decide) (by decide)).1
  refine ⟨_, (p1.cat p2).cat p3, (d3.with_pc 1403).compact, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · apply Has.compact _ (by decide) (by decide)
    show (s669 a U).stack 120 = _
    rw [s669_slot120, Has.val (show Has U 72 (w k) from u120), w_succ]
  · rw [rr]
    show (s669 a U).r .rsi = _
    rw [s669_rsi, r2, rsi, show ((0x8#8).signExtend 64 : W) = w 8 by decide]
    exact w_add _ _
  · rw [rr]
    show (s669 a U).r .r10 = _
    rw [s669_r10, r2, r10, show ((0x10#8).signExtend 64 : W) = w 16 by decide]
    exact (w_add _ _).trans (by congr 1)
  · intro q h120 al hq
    rw [(compact_preserves layout _ q al (by rw [layout_frame]; exact hq)).2]
    show (s669 a U).stack q = _
    rw [s669_stack_keep a U q h120, stk2]
  · rw [compact_scratch]
    show (s669 a U).scratch = _
    rw [s669_scratch, scr2]

/-- The table row and plane offsets at word \`k\` of text byte \`b\`. -/
private theorem offsets {a : Call} {b : UInt8} {k : Nat} (kl : k + 1 ≤ words a) :
    8 * (b.toNat * words a + k) + 8 ≤ 2048 + 40 * a.m ∧
      stbase a + 16 * k + 16 ≤ 2048 + 40 * a.m := by
  have bud := budget a
  have hbW : b.toNat * words a ≤ 255 * words a :=
    Nat.mul_le_mul_right _ (by have := b.toNat_lt; omega)
  have sb : stbase a = 2048 * words a := rfl
  omega

/-- Table words of letters other than the planes: below \`stbase\`. -/
private theorem below_planes {a : Call} {c : UInt8} {q : Nat} (hq : q < words a) :
    8 * (c.toNat * words a + q) + 8 ≤ stbase a := by
  have hcW : c.toNat * words a ≤ 255 * words a :=
    Nat.mul_le_mul_right _ (by have := c.toNat_lt; omega)
  have sb : stbase a = 2048 * words a := rfl
  omega

private theorem masks_keep {a : Call} {buf : Buf} {o : Nat} {P M : W} (h : Masks a buf)
    (ho : stbase a ≤ o) : Masks a (writeBytes (o + 8) M 8 (writeBytes o P 8 buf)) := by
  intro c cm q hq
  have below := below_planes (c := c) hq
  rw [preserve (o + 8) M 8 _ (8 * (c.toNat * words a + q)) 8 (.inr (by omega)),
    preserve o P 8 buf (8 * (c.toNat * words a + q)) 8 (.inr (by omega))]
  exact h c cm q hq

set_option maxHeartbeats 1000000 in
/-- One word below the top: eight fragments from 0x57b back to 0x57b. -/
private theorem in_step {a : Call} {j k : Nat} {b : UInt8} {rs : List Block} {s : Cpu}
    (hv : valid layout a = true) (h : Inn a j k b rs s) (kl : k + 1 < words a) :
    ∃ t, Path layout a 8 s t ∧ Inn a j (k+1) b rs t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hw : words a = (a.m + 63) / 64 := rfl
  obtain ⟨fits, room⟩ := offsets (b := b) (show k + 1 ≤ words a by omega)
  have mem : b ∈ a.y := List.mem_of_getElem? h.hb
  have rk : k < rs.length := by rw [h.len]; omega
  obtain ⟨done, c, hD⟩ : ∃ done c, NobleByteLev.advance b (rs.take k) first = (done, c) :=
    ⟨_, _, rfl⟩
  have dlen : done.length = k := by
    have := advance_length b (rs.take k) first
    rw [hD, List.length_take] at this
    dsimp only at this
    omega
  obtain ⟨r, hr⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem rk⟩
  have drop : rs.drop k = r :: rs.drop (k+1) := by
    rw [List.drop_eq_getElem_cons rk]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem rk).symm.trans hr)
  have take : rs.take (k+1) = rs.take k ++ [r] := by rw [List.take_add_one, hr]; rfl
  have pl := h.planes
  rw [hD, drop] at pl
  dsimp only at pl
  obtain ⟨x0, pad0, lp, lm⟩ := pl.2 k r (by rw [← dlen]; exact mid_at)
  have e := h.masks b mem k h.kw
  have cin := h.cin
  have cp := h.cp
  have cm := h.cm
  rw [hD] at cin cp cm
  dsimp only at cin cp cm
  -- 0x57b, 0x58c
  obtain ⟨S1, p1, d1, pc1, scr1, stk1, rsi1, r101, c40, rdi1, r81, r121, r131, r111, rax1, r141⟩ :=
    in1 hv h.toLB h.pc h.kc kl h.rsi h.r10 fits room e lp lm cin
  have cp1 : Has S1 16 (w c.p.toNat) := by unfold Has; rw [stk1 _ (by decide)]; exact cp
  have cm1 : Has S1 8 (w c.m.toNat) := by unfold Has; rw [stk1 _ (by decide)]; exact cm
  -- 0x5c3, 0x5f9, 0x62c
  obtain ⟨S2, p2, d2, pc2, scr2, stk2, keep2, cy2, hp2, hm2, P2, M2⟩ :=
    in2 (c := c) d1 pc1 rdi1 r81 r121 r131 r111 rax1 c40 cp1 cm1
  have kc2 : Has S2 72 (w k) := by
    unfold Has; rw [stk2 _ (by decide) (by decide) (by decide) (by decide), stk1 _ (by decide)]; exact h.kc
  have rsi2 : S2.r .rsi = w (8 * (b.toNat * words a + k)) := by
    rw [keep2 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rsi1]; exact h.rsi
  have r102 : S2.r .r10 = w (16 * k) := by
    rw [keep2 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r101]; exact h.r10
  have r142 : S2.r .r14 = w (16 * k) + 0x8#64 := by
    rw [keep2 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r141, h.r10]
  -- 0x661, 0x665, 0x669
  obtain ⟨t, p3, d3, pc3, kc3, rsi3, r103, stk3, scr3⟩ :=
    in3 hv d2 pc2 kc2 rsi2 r102 r142 P2 M2 room
  have mk : mask r b = mask ⟨block a k, 0, ⟨0, 0⟩⟩ b := mask_congr x0 pad0 b
  have l64 : r.x.length = 64 := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have out : (update r c b).2 = bits (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) 63 := by
    rw [update_full r c b l64, mk] <;> rfl
  have hr' : (update r c b).1 = ⟨r.x, 0, vertical r.v (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b)
      c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩ := by
    rw [update_fst, mk, pad0]
  have adv : NobleByteLev.advance b (rs.take (k+1)) first =
      (done ++ [(update r c b).1], (update r c b).2) := by
    rw [take, advance_snoc, hD]
  have sz : stbase a + 16 * done.length + 16 ≤ s.scratch.size := by rw [h.size, dlen]; exact room
  have pl' := planes_step pl (r' := ⟨r.x, 0, vertical r.v (horizontal r.v
    (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩) rfl pad0.symm sz
  rw [dlen] at pl'
  refine ⟨t, ((p1.cat p2).cat p3).mono (by omega), ⟨d3, pc3, h.lt, h.hb, by omega, h.len, ?_, ?_,
    kc3, ?_, r103, ?_, ?_, ?_, ?_, h.rows, ?_⟩⟩
  · unfold Has
    rw [stk3 _ (by decide) (by decide) (by decide), stk2 _ (by decide) (by decide) (by decide) (by decide), stk1 _ (by decide)]
    exact h.ctr
  · unfold Has
    rw [stk3 _ (by decide) (by decide) (by decide), stk2 _ (by decide) (by decide) (by decide) (by decide), stk1 _ (by decide)]
    exact h.score
  · rw [rsi3]; exact congrArg w (by omega)
  · unfold Has
    rw [stk3 _ (by decide) (by decide) (by decide), adv]
    dsimp only
    rw [out]
    exact cy2
  · unfold Has
    rw [stk3 _ (by decide) (by decide) (by decide), adv]
    dsimp only
    rw [out]
    exact hp2
  · unfold Has
    rw [stk3 _ (by decide) (by decide) (by decide), adv]
    dsimp only
    rw [out]
    exact hm2
  · rw [scr3, scr2, scr1]
    exact masks_keep h.masks (by omega)
  · rw [adv]
    dsimp only
    rw [hr', scr3, scr2, scr1]
    exact pl'

private theorem in_run {a : Call} {j : Nat} {b : UInt8} {rs : List Block}
    (hv : valid layout a = true) :
    ∀ (r k : Nat) (s : Cpu), words a - 1 - k = r → Inn a j k b rs s →
      ∃ t, Path layout a (8 * r) s t ∧ Inn a j (words a - 1) b rs t
  | 0, k, s, hr, h => by
    have kw := h.kw
    have e : words a - 1 = k := by omega
    rw [e]
    exact ⟨s, (Path.nil s).mono (by omega), h⟩
  | r+1, k, s, hr, h => by
    obtain ⟨t, p, h'⟩ := in_step hv h (by omega)
    obtain ⟨u, q, d⟩ := in_run hv r (k+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), d⟩

/-! ### The top word -/

set_option maxHeartbeats 1000000 in
/-- 0x57b (taken at the top word) and 0x681: the top word's mask, planes and add. -/
private theorem tp1 {a : Call} {s : Cpu} {k i : Nat} {eq : W} {v : Plane} {cin : Bool}
    (hv : valid layout a = true) (h : LB a s) (pc : s.pc = 1403) (kc : Has s 72 (w k))
    (kl : k + 1 = words a) (rsi : s.r .rsi = w (8 * i)) (r10 : s.r .r10 = w (16 * k))
    (fits : 8 * i + 8 ≤ 2048 + 40 * a.m) (room : stbase a + 16 * k + 16 ≤ 2048 + 40 * a.m)
    (e : loadBytes s.scratch (8 * i) 8 = some eq)
    (lp : loadBytes s.scratch (stbase a + 16 * k) 8 = some v.p)
    (lm : loadBytes s.scratch (stbase a + 16 * k + 8) 8 = some v.m)
    (c24 : Has s 24 (w cin.toNat)) :
    ∃ t, Path layout a 2 s t ∧ LB a t ∧ t.pc = 1719 ∧ t.scratch = s.scratch ∧ t.stack = s.stack ∧
      t.r .r10 = s.r .r10 ∧ t.r .r11 = eq ∧ t.r .r8 = v.p ∧ t.r .rbx = v.m ∧
      t.r .r12 = evalAluOp .bor eq v.m ∧
      t.r .rdi = evalAluOp .bxor (evalAluOp .add (evalAluOp .band eq v.p + v.p) (w cin.toNat)) v.p ∧
      t.r .r13 = s.r .r10 + 0x8#64 := by
  have hW := ws_lt hv
  -- 0x57b
  have k120 : s.stack 120 = some (w k) := kc
  have m160 : s.stack 160 = some (w (words a - 1)) := h.wm
  have cond : evalCond .uge (flagsOfSub (s.slot 72) (s.slot 112)) = true := by
    rw [kc.val, h.wm.val, uge_w (by omega) (by omega)]
    simp only [decide_eq_true_eq]; omega
  have ok1 : (j57b a s).ok = true := by
    rw [j57b_eq, s57b_ok, h.ok, h.inFrame (d := 72) (by decide) (by decide) (by decide), k120,
      h.inFrame (d := 112) (by decide) (by decide) (by decide), m160]
    rfl
  have t1 := tick57b_taken a s cond
  have p1 := step1 h.toFrame pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rcx → (j57b a s).r r = s.r r := fun r h1 h2 => by
    rw [j57b_eq, s57b_keep a s r h1 h2]
  have stk1 : (j57b a s).stack = s.stack := by rw [j57b_eq, s57b_stack]
  have scr1 : (j57b a s).scratch = s.scratch := by rw [j57b_eq, s57b_scratch]
  have d0 : LB a (j57b a s) := h.carry ok1 (by rw [j57b_eq, s57b_returned])
    (keep1 .rsp (by decide) (by decide)) (keep1 .rbp (by decide) (by decide))
    (keep1 .r15 (by decide) (by decide)) (keep1 .r9 (by decide) (by decide))
    (fun q _ _ _ _ _ _ _ _ => by rw [stk1]) (by rw [scr1])
  have d1 := d0.with_pc 1665
  have rsiK : ({j57b a s with pc := 1665} : Cpu).r .rsi = s.r .rsi := keep1 .rsi (by decide) (by decide)
  have r10K : ({j57b a s with pc := 1665} : Cpu).r .r10 = s.r .r10 :=
    keep1 .r10 (by decide) (by decide)
  have stk1' : ({j57b a s with pc := 1665} : Cpu).stack = s.stack := stk1
  have scr1' : ({j57b a s with pc := 1665} : Cpu).scratch = s.scratch := scr1
  have c72 : ({j57b a s with pc := 1665} : Cpu).stack 72 = some (w cin.toNat) := by
    rw [stk1']; exact c24
  have pc1 : ({j57b a s with pc := 1665} : Cpu).pc = 1665 := rfl
  generalize ({j57b a s with pc := 1665} : Cpu) = S at d1 rsiK r10K stk1' scr1' c72 pc1 p1
  -- 0x681
  have A0 : S.r .r15 + S.r .rsi = a.base + w (8 * i) := by rw [d1.base, rsiK, rsi]
  have A1 : S.r .r9 + S.r .r10 = a.base + w (stbase a + 16 * k) := by
    rw [d1.st, r10K, r10, addr_cat]
  have A2 : S.r .r9 + (S.r .r10 + 0x8#64) = a.base + w (stbase a + 16 * k + 8) := by
    rw [d1.st, r10K, r10, addr_m]
  have L0 : loadHeap a S (S.r .r15 + S.r .rsi) false = some eq := by
    rw [A0, readScratch hv S (i := 8 * i) (by rw [layout_space]; omega), scr1']; exact e
  have L1 : loadHeap a S (S.r .r9 + S.r .r10) false = some v.p := by
    rw [A1, readScratch hv S (i := stbase a + 16 * k) (by rw [layout_space]; omega), scr1']; exact lp
  have L2 : loadHeap a S (S.r .r9 + (S.r .r10 + 0x8#64)) false = some v.m := by
    rw [A2, readScratch hv S (i := stbase a + 16 * k + 8) (by rw [layout_space]; omega), scr1']
    exact lm
  have ok2 : (s681 a S).ok = true := by
    rw [s681_ok, d1.ok, L0, L1, L2, d1.inFrame (d := 24) (by decide) (by decide) (by decide), c72]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick681]; exact ok2)
  rw [tick681] at p2
  refine ⟨_, p1.cat p2, d1.carry ok2 (s681_returned a S)
    (s681_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s681_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s681_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s681_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun q _ _ _ _ _ _ _ _ => by rw [s681_stack]) (by rw [s681_scratch]),
    s681_pc a S, by rw [s681_scratch, scr1'], by rw [s681_stack, stk1'],
    by rw [s681_keep a S .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10K], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s681_r11, L0, Option.getD_some]
  · simp only [s681_r8, L1, Option.getD_some]
  · simp only [s681_rbx, L2, Option.getD_some]
  · simp only [s681_r12, L0, L2, Option.getD_some]
  · simp only [s681_rdi, L0, L1, Option.getD_some, Has.val (show Has S 24 (w cin.toNat) from c72)]
  · rw [s681_r13, r10K]

set_option maxHeartbeats 1000000 in
/-- 0x6b7 and 0x6eb: the top word's horizontal planes, the score and the shifted P plane. -/
private theorem tp2 {a : Call} {s : Cpu} {eq d : W} {v : Plane} {cin : Bool} {c : Edge}
    (h : LB a s) (pc : s.pc = 1719) (r11 : s.r .r11 = eq) (r8 : s.r .r8 = v.p)
    (rbx : s.r .rbx = v.m)
    (rdi : s.r .rdi =
      evalAluOp .bxor (evalAluOp .add (evalAluOp .band eq v.p + v.p) (w cin.toNat)) v.p)
    (c16 : Has s 16 (w c.p.toNat)) (sc : Has s 48 d) :
    ∃ t, Path layout a 2 s t ∧ LB a t ∧ t.pc = 1825 ∧ t.scratch = s.scratch ∧
      (∀ q, q ≠ 96 → t.stack q = s.stack q) ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rbx → r ≠ .rdi → r ≠ .r8 → r ≠ .r11 → r ≠ .r14 →
        t.r r = s.r r) ∧
      Has t 48 (d + w ((horizontal v eq cin).p.getLsbD ((a.m - 1) % 64)).toNat -
        w ((horizontal v eq cin).m.getLsbD ((a.m - 1) % 64)).toNat) ∧
      t.r .r8 = shiftIn (horizontal v eq cin).p c.p 0 ∧ t.r .r11 = (horizontal v eq cin).m := by
  -- 0x6b7
  have t112 : s.stack 112 = some (w ((a.m - 1) % 64)) := h.top
  have ok1 : (s6b7 a s).ok = true := by
    rw [s6b7_ok, h.ok, h.inFrame (d := 64) (by decide) (by decide) (by decide), t112]; rfl
  have p1 := step1 h.toFrame pc (by rw [tick6b7]; exact ok1)
  rw [tick6b7] at p1
  have d1 : LB a (s6b7 a s) := h.carry ok1 (s6b7_returned a s)
    (s6b7_keep a s .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s6b7_keep a s .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s6b7_keep a s .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s6b7_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun q _ _ _ _ _ _ _ _ => by rw [s6b7_stack]) (by rw [s6b7_scratch])
  have tl : (a.m - 1) % 64 < 64 := Nat.mod_lt _ (by decide)
  have tp : (s.slot 64).toNat = (a.m - 1) % 64 := by rw [h.top.val, toNat_w (by omega)]
  have HP : (s6b7 a s).r .r11 = (horizontal v eq cin).p := by
    rw [s6b7_r11, rbx, rdi, r11, r8, hp_native, xh_native] <;> rfl
  have HM : (s6b7 a s).r .rbx = (horizontal v eq cin).m := by
    rw [s6b7_rbx, r8, rdi, r11, xh_native] <;> rfl
  have R8 : (s6b7 a s).r .r8 = (horizontal v eq cin).m := by
    rw [s6b7_r8, r8, rdi, r11, xh_native] <;> rfl
  have PB : (s6b7 a s).r .r14 = w ((horizontal v eq cin).p.getLsbD ((a.m - 1) % 64)).toNat := by
    rw [s6b7_r14, rbx, rdi, r11, r8, hp_native, xh_native, tp, shr_bit _ tl] <;> rfl
  have RC : (s6b7 a s).r .rcx = s.slot 64 := s6b7_rcx a s
  have s96 : (s6b7 a s).stack 96 = some d := by rw [s6b7_stack]; exact sc
  have s64 : (s6b7 a s).stack 64 = some (w c.p.toNat) := by rw [s6b7_stack]; exact c16
  have stk1 : (s6b7 a s).stack = s.stack := s6b7_stack a s
  have keep1 : ∀ r, r ≠ .rcx → r ≠ .rbx → r ≠ .rdi → r ≠ .r8 → r ≠ .r11 → r ≠ .r14 →
      (s6b7 a s).r r = s.r r := s6b7_keep a s
  have scr1 : (s6b7 a s).scratch = s.scratch := s6b7_scratch a s
  have pc1 : (s6b7 a s).pc = 1771 := s6b7_pc a s
  generalize s6b7 a s = S at d1 HP HM R8 PB RC s96 s64 stk1 keep1 scr1 pc1 p1
  -- 0x6eb
  have ok2 : (s6eb a S).ok = true := by
    rw [s6eb_ok, d1.ok, d1.inFrame (d := 48) (by decide) (by decide) (by decide), s96, d1.inFrame (d := 16) (by decide) (by decide) (by decide),
      s64]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick6eb]; exact ok2)
  rw [tick6eb] at p2
  refine ⟨_, p1.cat p2, d1.carry ok2 (s6eb_returned a S)
    (s6eb_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide)) (s6eb_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide))
    (s6eb_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide)) (s6eb_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun q _ _ _ _ _ h96 _ _ => s6eb_stack_keep a S q h96) (by rw [s6eb_scratch]),
    s6eb_pc a S, by rw [s6eb_scratch, scr1], ?_, ?_, ?_, ?_, ?_⟩
  · intro q h96
    rw [s6eb_stack_keep a S q h96, stk1]
  · intro r h1 h2 h3 h4 h5 h6 h7
    rw [s6eb_keep a S r h1 h2 h4 h5 h6, keep1 r h2 h3 h4 h5 h6 h7]
  · show (s6eb a S).stack 96 = _
    rw [s6eb_slot96, Has.val (show Has S 48 d from s96), PB, R8, RC, tp, shr_bit _ tl] <;> rfl
  · rw [s6eb_r8, HP, Has.val (show Has S 16 (w c.p.toNat) from s64), shift_native]
  · rw [s6eb_r11, HM]

set_option maxHeartbeats 1000000 in
/-- 0x721 and 0x74e: the top word's next planes to scratch; 0x752: the next text byte. -/
private theorem tp3 {a : Call} {s : Cpu} {j k : Nat} {eq : W} {v hz : Plane} {c : Edge}
    (hv : valid layout a = true) (h : LB a s) (pc : s.pc = 1825) (r11 : s.r .r11 = hz.m)
    (r8 : s.r .r8 = shiftIn hz.p c.p 0) (r12 : s.r .r12 = evalAluOp .bor eq v.m)
    (c8 : Has s 8 (w c.m.toNat)) (r10 : s.r .r10 = w (16 * k))
    (r13 : s.r .r13 = w (16 * k) + 0x8#64) (ctr : Has s 80 (w j))
    (room : stbase a + 16 * k + 16 ≤ 2048 + 40 * a.m) :
    ∃ t, Path layout a 3 s t ∧ LB a t ∧ t.pc = 1329 ∧ Has t 80 (w (j+1)) ∧
      (∀ q, q ≠ 128 → q % 8 = 0 → q ≤ 160 → t.stack q = s.stack q) ∧
      t.scratch = writeBytes (stbase a + 16 * k + 8) (vertical v hz eq c 0).m 8
        (writeBytes (stbase a + 16 * k) (vertical v hz eq c 0).p 8 s.scratch) := by
  -- 0x721
  have s56 : s.stack 56 = some (w c.m.toNat) := c8
  have eff1 : effective (s721 a s) ⟨.r9, some .r10, 0x0#64⟩ = a.base + w (stbase a + 16 * k) := by
    show (s721 a s).r .r9 + (s721 a s).r .r10 = _
    rw [s721_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide), s721_keep a s .r10 (by decide) (by decide) (by decide) (by decide) (by decide), h.st, r10, addr_cat]
  have t1 : tick layout a 1825 s = stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11) :=
    store_tick hv (tick721 a s) (by decide) eff1 (by rw [s721_scratch]; exact h.size) (by omega)
      (by rw [s721_pc]; decide)
  have ok1 : (stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11)).ok = true := by
    rw [stored_ok, s721_ok, h.ok, h.inFrame (d := 8) (by decide) (by decide) (by decide), s56]; rfl
  have p1 := step1 h.toFrame pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have d1 : LB a (stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11)) := h.carry ok1
    (by rw [stored_returned, s721_returned]) (by rw [stored_r, s721_keep a s .rsp (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [stored_r, s721_keep a s .rbp (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [stored_r, s721_keep a s .r15 (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [stored_r, s721_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun q _ _ _ _ _ _ _ _ => by rw [stored_stack, s721_stack]) (by rw [stored_size, s721_scratch])
  have PV : (s721 a s).r .r11 = (vertical v hz eq c 0).p := by
    rw [s721_r11, r11, Has.val c8, shift_native, r12, r8, xor_ones8] <;> rfl
  have MV : (s721 a s).r .rdi = (vertical v hz eq c 0).m := by
    rw [s721_rdi, r8, r12] <;> rfl
  have r1 : (stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11)).r = (s721 a s).r :=
    stored_r _ _ _
  have scr1 : (stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11)).scratch =
      writeBytes (stbase a + 16 * k) (vertical v hz eq c 0).p 8 s.scratch := by
    rw [stored_scratch, s721_scratch, PV]
  have stk1 : (stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11)).stack = s.stack := by
    rw [stored_stack, s721_stack]
  have pc1 : (stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11)).pc = 1870 := by
    rw [stored_pc, s721_pc]
  generalize stored (s721 a s) (stbase a + 16 * k) ((s721 a s).r .r11) = T at d1 r1 scr1 stk1 pc1 p1 ok1
  -- 0x74e
  have eff2 : effective (s74e a T) ⟨.r9, some .r13, 0x0#64⟩ = a.base + w (stbase a + 16 * k + 8) := by
    show (s74e a T).r .r9 + (s74e a T).r .r13 = _
    rw [s74e_regs, r1, s721_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide), s721_keep a s .r13 (by decide) (by decide) (by decide) (by decide) (by decide), h.st, r13,
      addr_m]
  have t2 : tick layout a 1870 T = stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi) :=
    store_tick hv (tick74e a T) (by decide) eff2
      (by rw [s74e_scratch, scr1, writeBytes_size]; exact h.size) (by omega)
      (by rw [s74e_pc]; decide)
  have ok2 : (stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi)).ok = true := by
    rw [stored_ok, s74e_ok]; exact d1.ok
  have p2 := step1 d1.toFrame pc1 (by rw [t2]; exact ok2)
  rw [t2] at p2
  have d2 : LB a (stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi)) := d1.carry ok2
    (by rw [stored_returned, s74e_returned]) (by rw [stored_r, s74e_regs])
    (by rw [stored_r, s74e_regs]) (by rw [stored_r, s74e_regs]) (by rw [stored_r, s74e_regs])
    (fun q _ _ _ _ _ _ _ _ => by rw [stored_stack, s74e_stack]) (by rw [stored_size, s74e_scratch])
  have scr2 : (stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi)).scratch =
      writeBytes (stbase a + 16 * k + 8) (vertical v hz eq c 0).m 8
        (writeBytes (stbase a + 16 * k) (vertical v hz eq c 0).p 8 s.scratch) := by
    rw [stored_scratch, s74e_scratch, s74e_regs, r1, MV, scr1]
  have stk2 : (stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi)).stack = s.stack := by
    rw [stored_stack, s74e_stack, stk1]
  have pc2 : (stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi)).pc = 1874 := by
    rw [stored_pc, s74e_pc]
  generalize stored (s74e a T) (stbase a + 16 * k + 8) ((s74e a T).r .rdi) = U at d2 scr2 stk2 pc2 p2 ok2
  -- 0x752
  have u128 : U.stack 128 = some (w j) := by rw [stk2]; exact ctr
  have ok3 : (s752 a U).ok = true := by
    rw [s752_ok, d2.ok, d2.inFrame (d := 80) (by decide) (by decide) (by decide), u128]; rfl
  have p3 := step1 d2.toFrame pc2 (by rw [tick752, compact_ok]; exact ok3)
  rw [tick752] at p3
  have d3 : LB a (s752 a U) := d2.carry ok3 (s752_returned a U) (s752_keep a U .rsp (by decide))
    (s752_keep a U .rbp (by decide)) (s752_keep a U .r15 (by decide)) (s752_keep a U .r9 (by decide))
    (fun q _ _ _ _ _ _ _ h128 => s752_stack_keep a U q h128) (by rw [s752_scratch])
  refine ⟨_, (p1.cat p2).cat p3, (d3.with_pc 1329).compact, rfl, ?_, ?_, ?_⟩
  · apply Has.compact _ (by decide) (by decide)
    show (s752 a U).stack 128 = _
    rw [s752_slot128, Has.val (show Has U 80 (w j) from u128), w_succ]
  · intro q h128 al hq
    rw [(compact_preserves layout _ q al (by rw [layout_frame]; exact hq)).2]
    show (s752 a U).stack q = _
    rw [s752_stack_keep a U q h128, stk2]
  · rw [compact_scratch]
    show (s752 a U).scratch = _
    rw [s752_scratch, scr2]

set_option maxHeartbeats 1000000 in
/-- The top word: seven fragments from 0x57b to 0x531. -/
private theorem top_step {a : Call} {j k : Nat} {b : UInt8} {rs : List Block} {s : Cpu}
    (hv : valid layout a = true) (h : Inn a j k b rs s) (kl : k + 1 = words a) :
    ∃ t, Path layout a 7 s t ∧ Lng a (j+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hw : words a = (a.m + 63) / 64 := rfl
  have m129 := three_m h.three
  obtain ⟨fits, room⟩ := offsets (b := b) (show k + 1 ≤ words a by omega)
  have mem : b ∈ a.y := List.mem_of_getElem? h.hb
  have len := h.len
  have rk : k < rs.length := by rw [h.len]; omega
  obtain ⟨done, c, hD⟩ : ∃ done c, NobleByteLev.advance b (rs.take k) first = (done, c) :=
    ⟨_, _, rfl⟩
  have dlen : done.length = k := by
    have := advance_length b (rs.take k) first
    rw [hD, List.length_take] at this
    dsimp only at this
    omega
  obtain ⟨r, hr⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem rk⟩
  have drop : rs.drop k = [r] := by
    rw [List.drop_eq_getElem_cons rk, List.drop_eq_nil_of_le (by omega)]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem rk).symm.trans hr)
  have whole : rs = rs.take k ++ [r] := by rw [← drop, List.take_append_drop]
  have pl := h.planes
  rw [hD, drop] at pl
  dsimp only at pl
  obtain ⟨x0, pad0, lp, lm⟩ := pl.2 k r (by rw [← dlen]; exact mid_at)
  have e := h.masks b mem k h.kw
  have cin := h.cin
  have cp := h.cp
  have cm := h.cm
  rw [hD] at cin cp cm
  dsimp only at cin cp cm
  -- 0x57b, 0x681
  obtain ⟨S1, p1, d1, pc1, scr1, stk1, r101, r111, r81, rbx1, r121, rdi1, r131⟩ :=
    tp1 hv h.toLB h.pc h.kc kl h.rsi h.r10 fits room e lp lm cin
  have cp1 : Has S1 16 (w c.p.toNat) := by unfold Has; rw [stk1]; exact cp
  have sc1 : Has S1 48 (w (D a.x (a.y.take j))) := by unfold Has; rw [stk1]; exact h.score
  -- 0x6b7, 0x6eb
  obtain ⟨S2, p2, d2, pc2, scr2, stk2, keep2, sc2, r82, r112⟩ :=
    tp2 (c := c) d1 pc1 r111 r81 rbx1 rdi1 cp1 sc1
  have r122 : S2.r .r12 = evalAluOp .bor (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) r.v.m := by
    rw [keep2 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r121]
  have cm2 : Has S2 8 (w c.m.toNat) := by
    unfold Has; rw [stk2 _ (by decide), stk1]; exact cm
  have r102 : S2.r .r10 = w (16 * k) := by rw [keep2 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r101]; exact h.r10
  have r132 : S2.r .r13 = w (16 * k) + 0x8#64 := by rw [keep2 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r131, h.r10]
  have ctr2 : Has S2 80 (w j) := by unfold Has; rw [stk2 _ (by decide), stk1]; exact h.ctr
  -- 0x721, 0x74e, 0x752
  obtain ⟨t, p3, d3, pc3, ctr3, stk3, scr3⟩ := tp3 (v := r.v) hv d2 pc2 r112 r82 r122 cm2 r102 r132 ctr2 room
  -- the model
  have mk : mask r b = mask ⟨block a k, 0, ⟨0, 0⟩⟩ b := mask_congr x0 pad0 b
  have lk : r.x.length = a.m - 64 * k := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have out : (update r c b).2 =
      bits (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) ((a.m - 1) % 64) := by
    by_cases full : a.m - 64 * k = 64
    · rw [update_full r c b (by omega), mk, show (a.m - 1) % 64 = 63 by omega] <;> rfl
    · rw [update_part r c b (a.m - 64 * k - 1) (by omega) (by omega) pad0, mk,
        show (a.m - 1) % 64 = a.m - 64 * k - 1 by omega] <;> rfl
  have hr' : (update r c b).1 = ⟨r.x, 0, vertical r.v (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b)
      c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩ := by
    rw [update_fst, mk, pad0]
  have adv : NobleByteLev.advance b rs first = (done ++ [(update r c b).1], (update r c b).2) := by
    rw [congrArg (fun l => NobleByteLev.advance b l first) whole, advance_snoc, hD]
  have model := model_end h.rows h.hb
  rw [adv] at model
  dsimp only at model
  rw [out, hr'] at model
  have sz : stbase a + 16 * done.length + 16 ≤ s.scratch.size := by rw [h.size, dlen]; exact room
  have pl' := planes_step pl (r' := ⟨r.x, 0, vertical r.v (horizontal r.v
    (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩) rfl pad0.symm sz
  rw [dlen, List.append_nil] at pl'
  refine ⟨t, ((p1.cat p2).cat p3).mono (by omega), ⟨d3, pc3, h.lt, ctr3, ?_, ?_, ⟨_, model.1, ?_⟩⟩⟩
  · unfold Has
    rw [stk3 _ (by decide) (by decide) (by decide), ← model.2]
    exact sc2
  · rw [scr3, scr2, scr1]
    exact masks_keep h.masks (by omega)
  · rw [scr3, scr2, scr1]
    exact pl'

/-! ### Rows and the region -/

private theorem row_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Lng a j s)
    (lt : j < a.n) : ∃ t, Path layout a (8 * words a + 1) s t ∧ Lng a (j+1) t := by
  have three := h.three
  obtain ⟨b, rs, s1, p1, h1⟩ := row_start hv h lt
  obtain ⟨s2, p2, h2⟩ := in_run hv (words a - 1 - 0) 0 s1 rfl h1
  obtain ⟨t, p3, h3⟩ := top_step hv h2 (by omega)
  exact ⟨t, ((p1.cat p2).cat p3).mono (by omega), h3⟩

private theorem lng_run {a : Call} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Lng a j s →
      ∃ t, Path layout a ((8 * words a + 1) * r + 1) s t ∧ Done a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, d⟩ := lng_end hv h (by omega)
    exact ⟨t, p.mono (by omega), d⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := row_step hv h (by omega)
    obtain ⟨u, q, d⟩ := lng_run hv r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by rw [Nat.mul_add_one]; omega), d⟩

/-- Three or more pattern words: from the plane setup cut to the score handoff. -/
theorem long_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : 3 ≤ words a) : ∃ t, Path layout a ((10 * words a + 10) * a.n + 8) s t ∧ Done a t := by
  obtain ⟨s1, p1, h1⟩ := start501 hv h hw
  obtain ⟨t, p2, d⟩ := lng_run hv (a.n - 0) 0 s1 rfl h1
  have : (8 * words a + 1) * (a.n - 0) ≤ (10 * words a + 10) * a.n :=
    Nat.mul_le_mul (by omega) (by omega)
  exact ⟨t, (p1.cat p2).mono (by omega), d⟩

end NobleByteLev.Myers.Native
