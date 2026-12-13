import NobleMyersFrame

/-!
Two pattern words (65 ≤ m ≤ 128): 0x34d .. 0x4fc. Each text byte runs word 0
with the incoming edge \`first\`, hands the add carry and bit 63 of word 0's
horizontal planes to word 1 through stack slots, probes the score at bit
\`(m-1) % 64\` of word 1, and stores both words' planes back to scratch.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic -/

private theorem n_lt {a : Call} (hv : valid layout a = true) : a.n < 2^30 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

private theorem two_m {a : Call} (hw : words a = 2) : 65 ≤ a.m ∧ a.m ≤ 128 := by
  unfold words at hw; omega

private theorem shl4 (b : UInt8) : evalShiftOp .shl (byteW b) 4 = w (16 * b.toNat) := by
  rw [byteW_w, shl_w (by decide) (by have := b.toNat_lt; omega)]
  congr 1
  omega

/-! ### The Myers word in the operand order of the compiled fragments -/

private theorem xh0 (P eq : W) :
    evalAluOp .bor (evalAluOp .bxor (evalAluOp .band eq P + P) P) eq =
      (((eq &&& P) + P + inject false) ^^^ P) ||| eq := by
  rw [show inject false = 0#64 from rfl, BitVec.add_zero] <;> rfl

private theorem one8 : ((0x1#8).signExtend 64 : W) = inject true <<< 0 := by decide

private theorem shift_one (x : W) :
    evalAluOp .bor (evalShiftOp .shl x 1) ((0x1#8).signExtend 64) = shiftIn x true 0 := by
  unfold shiftIn
  rw [← one8] <;> rfl

private theorem shift_zero (x : W) : evalShiftOp .shl x 1 = shiftIn x false 0 := by
  unfold shiftIn
  rw [show inject false <<< 0 = 0#64 from rfl, BitVec.or_zero] <;> rfl


/-- The equality mask of word \`k\` for text byte \`b\`, as the table holds it. -/
private abbrev eqw (a : Call) (k : Nat) (b : UInt8) : W := mask ⟨block a k, 0, ⟨0, 0⟩⟩ b

/-! ### Four plane stores -/

private theorem put4 {buf : Buf} {o : Nat} {P0 M0 P1 M1 : W} (sz : o + 32 ≤ buf.size) :
    loadBytes (writeBytes (o+24) M1 8 (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8
        (writeBytes o P0 8 buf)))) o 8 = some P0 ∧
    loadBytes (writeBytes (o+24) M1 8 (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8
        (writeBytes o P0 8 buf)))) (o+8) 8 = some M0 ∧
    loadBytes (writeBytes (o+24) M1 8 (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8
        (writeBytes o P0 8 buf)))) (o+16) 8 = some P1 ∧
    loadBytes (writeBytes (o+24) M1 8 (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8
        (writeBytes o P0 8 buf)))) (o+24) 8 = some M1 := by
  have s1 := writeBytes_size o P0 8 buf
  have s2 := writeBytes_size (o+8) M0 8 (writeBytes o P0 8 buf)
  have s3 := writeBytes_size (o+16) P1 8 (writeBytes (o+8) M0 8 (writeBytes o P0 8 buf))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [preserve (o+24) M1 8 _ o 8 (.inr (by omega)), preserve (o+16) P1 8 _ o 8 (.inr (by omega)),
      preserve (o+8) M0 8 _ o 8 (.inr (by omega))]
    exact roundtrip8 o P0 buf (by omega)
  · rw [preserve (o+24) M1 8 _ (o+8) 8 (.inr (by omega)),
      preserve (o+16) P1 8 _ (o+8) 8 (.inr (by omega))]
    exact roundtrip8 (o+8) M0 (writeBytes o P0 8 buf) (by omega)
  · rw [preserve (o+24) M1 8 _ (o+16) 8 (.inr (by omega))]
    exact roundtrip8 (o+16) P1 (writeBytes (o+8) M0 8 (writeBytes o P0 8 buf)) (by omega)
  · exact roundtrip8 (o+24) M1
      (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8 (writeBytes o P0 8 buf))) (by omega)

private theorem below4 {buf : Buf} {o i : Nat} {P0 M0 P1 M1 : W} (hi : i + 8 ≤ o) :
    loadBytes (writeBytes (o+24) M1 8 (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8
        (writeBytes o P0 8 buf)))) i 8 = loadBytes buf i 8 := by
  rw [preserve (o+24) M1 8 _ i 8 (.inr (by omega)), preserve (o+16) P1 8 _ i 8 (.inr (by omega)),
    preserve (o+8) M0 8 _ i 8 (.inr (by omega)), preserve o P0 8 _ i 8 (.inr (by omega))]

/-! ### The model side of one text byte -/

private theorem model2 {a : Call} {j : Nat} {r0 r1 : Block} {b : UInt8}
    (hx : a.x.length = a.m) (lo : 65 ≤ a.m) (hi : a.m ≤ 128)
    (rows : Rows (a.y.take j) [] [r0, r1] a.x) (hb : a.y[j]? = some b)
    (x0 : r0.x = block a 0) (pad0 : r0.pad = 0) (x1 : r1.x = block a 1) (pad1 : r1.pad = 0) :
    Rows (a.y.take (j+1)) []
      [⟨r0.x, 0, vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0⟩,
       ⟨r1.x, 0, vertical r1.v
          (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
          (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0⟩] a.x ∧
    w (D a.x (a.y.take j)) +
        w ((horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63)).p.getLsbD
          ((a.m - 1) % 64)).toNat -
        w ((horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63)).m.getLsbD
          ((a.m - 1) % 64)).toNat =
      w (D a.x (a.y.take (j+1))) := by
  have take : a.y.take (j+1) = a.y.take j ++ [b] := by rw [List.take_add_one, hb]; rfl
  have first_ok : Delta (D [] (a.y.take j)) (D [] (a.y.take j ++ [b])) first := by
    simp [nil_D, Delta, first]
  obtain ⟨next, delta⟩ := rows_advance b first rows first_ok
  have m0 : mask r0 b = eqw a 0 b := mask_congr x0 pad0 b
  have m1 : mask r1 b = eqw a 1 b := mask_congr x1 pad1 b
  have l0 : r0.x.length = 64 := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have l1 : r1.x.length = a.m - 64 := by
    rw [x1]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have c0 : (update r0 first b).2 = bits (horizontal r0.v (eqw a 0 b) false) 63 := by
    rw [update_full r0 first b l0, m0] <;> rfl
  have u0 : (update r0 first b).1 =
      ⟨r0.x, 0, vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0⟩ := by
    rw [update_fst, m0, pad0] <;> rfl
  have u1 : (update r1 (bits (horizontal r0.v (eqw a 0 b) false) 63) b).1 =
      ⟨r1.x, 0, vertical r1.v
          (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
          (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0⟩ := by
    rw [update_fst, m1, pad1] <;> rfl
  have o1 : (update r1 (bits (horizontal r0.v (eqw a 0 b) false) 63) b).2 =
      bits (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        ((a.m - 1) % 64) := by
    by_cases full : a.m = 128
    · rw [update_full _ _ b (by omega), m1, show (a.m - 1) % 64 = 63 by omega] <;> rfl
    · rw [update_part _ _ b (a.m - 65) (by omega) (by omega) pad1, m1,
        show (a.m - 1) % 64 = a.m - 65 by omega] <;> rfl
  have adv : NobleByteLev.advance b [r0, r1] first =
      ([(update r0 first b).1, (update r1 (update r0 first b).2 b).1],
        (update r1 (update r0 first b).2 b).2) := rfl
  rw [adv, c0, u0, u1] at next
  rw [adv, c0, o1] at delta
  rw [take]
  exact ⟨next, score_step delta⟩

/-! ### The kept part of the state -/

private structure DB (a : Call) (s : Cpu) : Prop extends Frame a s where
  two : words a = 2
  yb : Has s 56 a.yptr
  top : Has s 64 (w ((a.m - 1) % 64))
  base : s.r .r15 = a.base
  st : s.r .r9 = a.base + w (stbase a)

private theorem DB.carry {a : Call} {s t : Cpu} (h : DB a s) (ok : t.ok = true)
    (live : t.returned = s.returned) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (r15 : t.r .r15 = s.r .r15) (r9 : t.r .r9 = s.r .r9)
    (stk : ∀ k, k ≠ 56 → k ≠ 64 → k ≠ 72 → k ≠ 88 → k ≠ 96 → t.stack k = s.stack k)
    (sz : t.scratch.size = s.scratch.size) : DB a t where
  toFrame := h.toFrame.carry ok live sp bp
    (fun k _ hk => stk k (by omega) (by omega) (by omega) (by omega) (by omega)) sz
  two := h.two
  yb := by unfold Has; rw [stk _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.yb
  top := by unfold Has; rw [stk _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.top
  base := r15.trans h.base
  st := r9.trans h.st

private theorem DB.compact {a : Call} {s : Cpu} (h : DB a s) : DB a (compact layout s) where
  toFrame := h.toFrame.compact
  two := h.two
  yb := h.yb.compact (by decide) (by decide)
  top := h.top.compact (by decide) (by decide)
  base := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.base
  st := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.st

private theorem DB.with_pc {a : Call} {s : Cpu} (h : DB a s) (pc : Nat) : DB a {s with pc} :=
  h.carry h.ok rfl rfl rfl rfl rfl (fun _ _ _ _ _ _ => rfl) rfl

/-- At 0x35e after \`j\` text bytes. -/
private structure Dbl (a : Call) (j : Nat) (s : Cpu) : Prop extends DB a s where
  pc : s.pc = 862
  le : j ≤ a.n
  ctr : Has s 40 (w j)
  score : Has s 48 (w (D a.x (a.y.take j)))
  masks : Masks a s.scratch
  rows : ∃ r0 r1, Rows (a.y.take j) [] [r0, r1] a.x ∧ Planes a s.scratch [r0, r1]

/-! ### Entry: 0x34d and 0x358 -/

private theorem start34d {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : words a = 2) : ∃ t, Path layout a 2 s t ∧ Dbl a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have w80 : s.stack 80 = some (w (words a)) := h.ws
  have ok1 : (j34d a s).ok = true := by
    rw [j34d_eq, s34d_ok, h.ok, h.inFrame (d := 32) (by decide) (by decide) (by decide), w80]; rfl
  have t1 := tick34d_fall a s (by rw [h.ws.val, hw, ne_w (by decide) (by decide)]; decide)
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have d1 : DB a (j34d a s) :=
    ⟨h.toFrame.carry ok1 (by rw [j34d_eq, s34d_returned]) (by rw [j34d_eq, s34d_regs])
      (by rw [j34d_eq, s34d_regs]) (fun _ _ _ => by rw [j34d_eq, s34d_stack])
      (by rw [j34d_eq, s34d_scratch]),
      hw, (by unfold Has; rw [j34d_eq, s34d_stack]; exact h.yb),
      (by unfold Has; rw [j34d_eq, s34d_stack]; exact h.top),
      (by rw [j34d_eq, s34d_regs]; exact h.base), (by rw [j34d_eq, s34d_regs]; exact h.st)⟩
  have ok2 : (s358 a (j34d a s)).ok = true := by
    rw [s358_ok, d1.ok, d1.inFrame (d := 40) (by decide) (by decide) (by decide)]; rfl
  have p2 := step1 d1.toFrame (by rw [j34d_eq, s34d_pc]) (by rw [tick358]; exact ok2)
  rw [tick358] at p2
  have len : (start a.x).length = 2 := by rw [h.planes.1, hw]
  obtain ⟨r0, r1, hst⟩ : ∃ r0 r1, start a.x = [r0, r1] := by
    revert len
    generalize start a.x = l
    intro len
    match l, len with
    | [r0, r1], _ => exact ⟨r0, r1, rfl⟩
  have pl := h.planes
  rw [hst] at pl
  have st := rows_start a.x
  rw [hst] at st
  refine ⟨_, p1.cat p2, ⟨d1.carry ok2 (s358_returned a _) (s358_keep a _ .rsp (by decide))
    (s358_keep a _ .rbp (by decide)) (s358_keep a _ .r15 (by decide)) (s358_keep a _ .r9 (by decide))
    (fun k _ _ _ h88 _ => s358_stack_keep a _ k h88) (by rw [s358_scratch]),
    s358_pc a _, Nat.zero_le _, (s358_slot88 a _).trans rfl, ?_, ?_, ⟨r0, r1, st, ?_⟩⟩⟩
  · show (s358 a (j34d a s)).stack 96 = _
    rw [s358_stack_keep a _ 96 (by decide), j34d_eq, s34d_stack, show a.y.take 0 = [] from rfl,
      D_nil, hx]
    exact h.score
  · rw [s358_scratch, j34d_eq, s34d_scratch]; exact h.masks
  · rw [s358_scratch, j34d_eq, s34d_scratch]; exact pl

/-! ### Exit: 0x35e taken and 0x4fc -/

private theorem dbl_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Dbl a j s)
    (done : a.n ≤ j) : ∃ t, Path layout a 2 s t ∧ Done a t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have nl := n_lt hv
  have c88 : s.stack 88 = some (w j) := h.ctr
  have n144 : s.stack 144 = some (w a.n) := h.n
  have cond : evalCond .uge (flagsOfSub (s.slot 40) (s.slot 96)) = true := by
    rw [h.ctr.val, h.n.val, uge_w (by have := h.le; omega) (by omega)]
    simp [done]
  have ok1 : (j35e a s).ok = true := by
    rw [j35e_eq, s35e_ok, h.ok, h.inFrame (d := 40) (by decide) (by decide) (by decide), c88,
      h.inFrame (d := 96) (by decide) (by decide) (by decide), n144]
    rfl
  have t1 := tick35e_taken a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have f1 : Frame a (j35e a s) := h.toFrame.carry ok1 (by rw [j35e_eq, s35e_returned])
    (by rw [j35e_eq, s35e_keep a s .rsp (by decide) (by decide)])
    (by rw [j35e_eq, s35e_keep a s .rbp (by decide) (by decide)])
    (fun _ _ _ => by rw [j35e_eq, s35e_stack]) (by rw [j35e_eq, s35e_scratch])
  have f1' := with_pc f1 1276
  have p2 := step1 f1' rfl (by rw [tick4fc, s4fc_ok]; exact f1'.ok)
  rw [tick4fc] at p2
  refine ⟨_, p1.cat p2, ⟨with_pc (f1'.carry (by rw [s4fc_ok]; exact f1'.ok) (s4fc_returned a _)
    (by rw [s4fc_regs]) (by rw [s4fc_regs]) (fun _ _ _ => by rw [s4fc_stack]) (by rw [s4fc_scratch]))
    1890, rfl, ?_⟩⟩
  show (s4fc a {j35e a s with pc := 1276}).stack 96 = _
  rw [s4fc_stack]
  show (j35e a s).stack 96 = _
  rw [j35e_eq, s35e_stack, ← List.take_of_length_le (show a.y.length ≤ j by omega)]
  exact h.score

/-! ### One text byte -/

set_option maxHeartbeats 1000000 in
/-- 0x35e (fall through) and 0x36f: both words' masks and planes. -/
private theorem loadA {a : Call} {j : Nat} {s : Cpu} {b : UInt8} {eq0 eq1 : W} {v0 v1 : Plane}
    (hv : valid layout a = true) (h : Dbl a j s) (lt : j < a.n) (hb : a.y[j]? = some b)
    (e0 : loadBytes s.scratch (16 * b.toNat) 8 = some eq0)
    (e1 : loadBytes s.scratch (16 * b.toNat + 8) 8 = some eq1)
    (lp0 : loadBytes s.scratch (stbase a) 8 = some v0.p)
    (lm0 : loadBytes s.scratch (stbase a + 8) 8 = some v0.m)
    (lp1 : loadBytes s.scratch (stbase a + 16) 8 = some v1.p)
    (lm1 : loadBytes s.scratch (stbase a + 24) 8 = some v1.m) :
    ∃ t, Path layout a 2 s t ∧ DB a t ∧ t.pc = 939 ∧ t.stack = s.stack ∧ t.scratch = s.scratch ∧
      t.r .r11 = eq0 ∧ t.r .rdi = eq1 ∧ t.r .r8 = v0.p ∧ t.r .r12 = v0.m ∧ t.r .r10 = v1.p ∧
      t.r .r14 = v1.m ∧ t.r .r13 = evalAluOp .bor eq0 v0.m ∧ t.r .rsi = evalAluOp .band eq0 v0.p ∧
      t.r .rbx = evalAluOp .band eq0 v0.p + v0.p := by
  obtain ⟨lo, hi⟩ := two_m h.two
  have nl := n_lt hv
  have b256 := b.toNat_lt
  have sb : stbase a = 4096 := by unfold stbase; rw [h.two]
  -- 0x35e
  have c88 : s.stack 88 = some (w j) := h.ctr
  have n144 : s.stack 144 = some (w a.n) := h.n
  have cond : evalCond .uge (flagsOfSub (s.slot 40) (s.slot 96)) = false := by
    rw [h.ctr.val, h.n.val, uge_w (by omega) (by omega)]
    simp; omega
  have ok1 : (j35e a s).ok = true := by
    rw [j35e_eq, s35e_ok, h.ok, h.inFrame (d := 40) (by decide) (by decide) (by decide), c88,
      h.inFrame (d := 96) (by decide) (by decide) (by decide), n144]
    rfl
  have t1 := tick35e_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rcx → (j35e a s).r r = s.r r := fun r h1 h2 => by
    rw [j35e_eq, s35e_keep a s r h1 h2]
  have stk1 : (j35e a s).stack = s.stack := by rw [j35e_eq, s35e_stack]
  have scr1 : (j35e a s).scratch = s.scratch := by rw [j35e_eq, s35e_scratch]
  have d1 : DB a (j35e a s) := h.toDB.carry ok1 (by rw [j35e_eq, s35e_returned])
    (keep1 .rsp (by decide) (by decide)) (keep1 .rbp (by decide) (by decide))
    (keep1 .r15 (by decide) (by decide)) (keep1 .r9 (by decide) (by decide))
    (fun k _ _ _ _ _ => by rw [stk1]) (by rw [scr1])
  have pc1 : (j35e a s).pc = 879 := by rw [j35e_eq, s35e_pc]
  have c88' : (j35e a s).stack 88 = some (w j) := by rw [stk1]; exact c88
  generalize j35e a s = S at d1 stk1 scr1 pc1 p1 c88'
  -- 0x36f
  have sl40 : S.slot 40 = w j := Has.val c88'
  have byte : loadHeap a S (S.slot 56 + S.slot 40) true = some (byteW b) := by
    rw [d1.yb.val, sl40]; exact readY hv S hb
  have L0 : loadHeap a S (S.r .r15 + evalShiftOp .shl (byteW b) 4) false = some eq0 := by
    rw [d1.base, shl4, readScratch hv S (i := 16 * b.toNat) (by rw [layout_space]; omega), scr1]
    exact e0
  have L1 : loadHeap a S (S.r .r15 + evalShiftOp .shl (byteW b) 4 + 0x8#64) false = some eq1 := by
    rw [d1.base, shl4, addr_native,
      readScratch hv S (i := 16 * b.toNat + 8) (by rw [layout_space]; omega), scr1]
    exact e1
  have LP0 : loadHeap a S (S.r .r9) false = some v0.p := by
    rw [d1.st, readScratch hv S (i := stbase a) (by rw [layout_space]; omega), scr1]
    exact lp0
  have LM0 : loadHeap a S (S.r .r9 + 0x8#64) false = some v0.m := by
    rw [d1.st, addr_native, readScratch hv S (i := stbase a + 8) (by rw [layout_space]; omega), scr1]
    exact lm0
  have LP1 : loadHeap a S (S.r .r9 + 0x10#64) false = some v1.p := by
    rw [d1.st, addr_native, readScratch hv S (i := stbase a + 16) (by rw [layout_space]; omega), scr1]
    exact lp1
  have LM1 : loadHeap a S (S.r .r9 + 0x18#64) false = some v1.m := by
    rw [d1.st, addr_native, readScratch hv S (i := stbase a + 24) (by rw [layout_space]; omega), scr1]
    exact lm1
  have y104 : S.stack 104 = some a.yptr := d1.yb
  have ok2 : (s36f a S).ok = true := by
    rw [s36f_ok, d1.ok, d1.inFrame (d := 56) (by decide) (by decide) (by decide), y104,
      d1.inFrame (d := 40) (by decide) (by decide) (by decide), c88', byte, Option.getD_some, L0,
      L1, LP0, LM0, LP1, LM1]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick36f]; exact ok2)
  rw [tick36f] at p2
  have d2 : DB a (s36f a S) := d1.carry ok2 (s36f_returned a S)
    (s36f_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s36f_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s36f_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s36f_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun k _ _ _ _ _ => by rw [s36f_stack]) (by rw [s36f_scratch])
  refine ⟨_, p1.cat p2, d2, s36f_pc a S, by rw [s36f_stack, stk1], by rw [s36f_scratch, scr1],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s36f_r11, byte, Option.getD_some, L0]
  · simp only [s36f_rdi, byte, Option.getD_some, L1]
  · simp only [s36f_r8, LP0, Option.getD_some]
  · simp only [s36f_r12, LM0, Option.getD_some]
  · simp only [s36f_r10, LP1, Option.getD_some]
  · simp only [s36f_r14, LM1, Option.getD_some]
  · simp only [s36f_r13, byte, Option.getD_some, L0, LM0]
  · simp only [s36f_rsi, byte, Option.getD_some, L0, LP0]
  · simp only [s36f_rbx, byte, Option.getD_some, L0, LP0]

set_option maxHeartbeats 1000000 in
/-- Word 0 (0x3ab, 0x3df): horizontal planes, the carries for word 1, the shifted planes. -/
private theorem word0 {a : Call} {s : Cpu} {eq : W} {v : Plane} (h : DB a s) (pc : s.pc = 939)
    (r8 : s.r .r8 = v.p) (r11 : s.r .r11 = eq) (r12 : s.r .r12 = v.m)
    (r13 : s.r .r13 = evalAluOp .bor eq v.m) (rsi : s.r .rsi = evalAluOp .band eq v.p)
    (rbx : s.r .rbx = evalAluOp .band eq v.p + v.p) :
    ∃ t, Path layout a 2 s t ∧ DB a t ∧ t.pc = 1044 ∧ t.scratch = s.scratch ∧
      (∀ k, k ≠ 56 → k ≠ 64 → k ≠ 72 → t.stack k = s.stack k) ∧
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rsi → r ≠ .r8 → r ≠ .r11 → r ≠ .r12 → t.r r = s.r r) ∧
      Has t 8 (w ((horizontal v eq false).p.getLsbD 63).toNat) ∧
      Has t 16 (w ((horizontal v eq false).m.getLsbD 63).toNat) ∧
      Has t 24 (w ((horizontal v eq false).m.getLsbD 63).toNat) ∧
      t.r .r8 = shiftIn (horizontal v eq false).p true 0 ∧
      t.r .r12 = shiftIn (horizontal v eq false).m false 0 ∧
      t.r .rsi = evalAluOp .bor (evalAluOp .bor eq v.m) (shiftIn (horizontal v eq false).p true 0) := by
  -- 0x3ab
  have ok1 : (s3ab a s).ok = true := by
    rw [s3ab_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide),
      h.inFrame (d := 8) (by decide) (by decide) (by decide)]
    rfl
  have p1 := step1 h.toFrame pc (by rw [tick3ab]; exact ok1)
  rw [tick3ab] at p1
  have d1 : DB a (s3ab a s) := h.carry ok1 (s3ab_returned a s)
    (s3ab_keep a s .rsp (by decide) (by decide) (by decide) (by decide)) (s3ab_keep a s .rbp (by decide) (by decide) (by decide) (by decide))
    (s3ab_keep a s .r15 (by decide) (by decide) (by decide) (by decide)) (s3ab_keep a s .r9 (by decide) (by decide) (by decide) (by decide))
    (fun k h56 h64 _ _ _ => s3ab_stack_keep a s k h56 h64) (by rw [s3ab_scratch])
  have XH : (s3ab a s).r .rsi = (((eq &&& v.p) + v.p + inject false) ^^^ v.p) ||| eq := by
    rw [s3ab_rsi, rbx, r8, r11, xh0]
  have HP : (s3ab a s).r .r11 = (horizontal v eq false).p := by
    rw [s3ab_r11, r12, rbx, r8, r11, hp_native, xh0] <;> rfl
  have HB : (s3ab a s).r .rbx = v.p := by rw [s3ab_rbx, r8]
  have C16 : (s3ab a s).stack 64 = some (w ((horizontal v eq false).m.getLsbD 63).toNat) := by
    rw [s3ab_slot64, setcc_movzx, ult_bit, rbx, rsi, carry_ult,
      show evalAluOp .band eq v.p = eq &&& v.p from rfl, carryOut_eq_mh]
  have V13 : (s3ab a s).r .r13 = evalAluOp .bor eq v.m := by
    rw [s3ab_keep a s .r13 (by decide) (by decide) (by decide) (by decide), r13]
  have stk1 : ∀ k, k ≠ 56 → k ≠ 64 → (s3ab a s).stack k = s.stack k := s3ab_stack_keep a s
  have keep1 : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rsi → r ≠ .r11 → (s3ab a s).r r = s.r r :=
    s3ab_keep a s
  have scr1 : (s3ab a s).scratch = s.scratch := s3ab_scratch a s
  have pc1 : (s3ab a s).pc = 991 := s3ab_pc a s
  generalize s3ab a s = S at d1 XH HP HB C16 V13 stk1 keep1 scr1 pc1 p1
  -- 0x3df
  have ok2 : (s3df a S).ok = true := by
    rw [s3df_ok, d1.ok, d1.inFrame (d := 8) (by decide) (by decide) (by decide),
      d1.inFrame (d := 24) (by decide) (by decide) (by decide)]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick3df]; exact ok2)
  rw [tick3df] at p2
  refine ⟨_, p1.cat p2, d1.carry ok2 (s3df_returned a S)
    (s3df_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s3df_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s3df_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s3df_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun k h56 _ h72 _ _ => s3df_stack_keep a S k h72 h56) (by rw [s3df_scratch]),
    s3df_pc a S, by rw [s3df_scratch, scr1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h56 h64 h72
    rw [s3df_stack_keep a S k h72 h56, stk1 k h56 h64]
  · intro r h1 h2 h3 h4 h5 h6
    rw [s3df_keep a S r h1 h2 h3 h4 h5 h6, keep1 r h1 h2 h3 h5]
  · show (s3df a S).stack 56 = _
    rw [s3df_slot56, HP, shr63]
  · show (s3df a S).stack 64 = _
    rw [s3df_stack_keep a S 64 (by decide) (by decide), C16]
  · show (s3df a S).stack 72 = _
    rw [s3df_slot72, HB, XH, shr63] <;> rfl
  · rw [s3df_r8, HP, shift_one]
  · rw [s3df_r12, HB, XH, shift_zero] <;> rfl
  · rw [s3df_rsi, V13, HP, shift_one]

set_option maxHeartbeats 1000000 in
/-- 0x414 and 0x427: word 0's next planes to scratch. -/
private theorem store0 {a : Call} {s : Cpu} {Pn Mn : W} (hv : valid layout a = true) (h : DB a s)
    (pc : s.pc = 1044)
    (hP : evalAluOp .bor (s.r .r12) (evalAluOp .bxor (s.r .rsi) ((0xff#8).signExtend 64)) = Pn)
    (hM : evalAluOp .band (s.r .r8) (s.r .r13) = Mn) :
    ∃ t, Path layout a 2 s t ∧ DB a t ∧ t.pc = 1067 ∧ t.stack = s.stack ∧
      (∀ r, r ≠ .rsi → r ≠ .r11 → t.r r = s.r r) ∧
      t.scratch = writeBytes (stbase a + 8) Mn 8 (writeBytes (stbase a) Pn 8 s.scratch) := by
  obtain ⟨lo, hi⟩ := two_m h.two
  have sb : stbase a = 4096 := by unfold stbase; rw [h.two]
  -- 0x414
  have eff1 : effective (s414 a s) ⟨.r9, none, 0x0#64⟩ = a.base + w (stbase a) := by
    show (s414 a s).r .r9 = _
    rw [s414_keep a s .r9 (by decide) (by decide), h.st]
  have t1 : tick layout a 1044 s = stored (s414 a s) (stbase a) ((s414 a s).r .r11) :=
    store_tick hv (tick414 a s) (by decide) eff1 (by rw [s414_scratch]; exact h.size)
      (by rw [sb]; omega) (by rw [s414_pc]; decide)
  have ok1 : (stored (s414 a s) (stbase a) ((s414 a s).r .r11)).ok = true := by
    rw [stored_ok, s414_ok]; exact h.ok
  have p1 := step1 h.toFrame pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have d1 : DB a (stored (s414 a s) (stbase a) ((s414 a s).r .r11)) := h.carry ok1
    (by rw [stored_returned, s414_returned])
    (by rw [stored_r, s414_keep a s .rsp (by decide) (by decide)])
    (by rw [stored_r, s414_keep a s .rbp (by decide) (by decide)])
    (by rw [stored_r, s414_keep a s .r15 (by decide) (by decide)])
    (by rw [stored_r, s414_keep a s .r9 (by decide) (by decide)])
    (fun k _ _ _ _ _ => by rw [stored_stack, s414_stack]) (by rw [stored_size, s414_scratch])
  have r1 : (stored (s414 a s) (stbase a) ((s414 a s).r .r11)).r = (s414 a s).r := stored_r _ _ _
  have scr1 : (stored (s414 a s) (stbase a) ((s414 a s).r .r11)).scratch =
      writeBytes (stbase a) Pn 8 s.scratch := by
    rw [stored_scratch, s414_scratch, s414_r11, hP]
  have stk1 : (stored (s414 a s) (stbase a) ((s414 a s).r .r11)).stack = s.stack := by
    rw [stored_stack, s414_stack]
  have pc1 : (stored (s414 a s) (stbase a) ((s414 a s).r .r11)).pc = 1063 := by
    rw [stored_pc, s414_pc]
  generalize stored (s414 a s) (stbase a) ((s414 a s).r .r11) = T at d1 r1 scr1 stk1 pc1 p1 ok1
  -- 0x427
  have eff2 : effective (s427 a T) ⟨.r9, none, 0x8#64⟩ = a.base + w (stbase a + 8) := by
    show (s427 a T).r .r9 + 0x8#64 = _
    rw [s427_regs, r1, s414_keep a s .r9 (by decide) (by decide), h.st, addr_native]
  have t2 : tick layout a 1063 T = stored (s427 a T) (stbase a + 8) ((s427 a T).r .rsi) :=
    store_tick hv (tick427 a T) (by decide) eff2
      (by rw [s427_scratch, scr1, writeBytes_size]; exact h.size) (by rw [sb]; omega)
      (by rw [s427_pc]; decide)
  have ok2 : (stored (s427 a T) (stbase a + 8) ((s427 a T).r .rsi)).ok = true := by
    rw [stored_ok, s427_ok]; exact d1.ok
  have p2 := step1 d1.toFrame pc1 (by rw [t2]; exact ok2)
  rw [t2] at p2
  refine ⟨_, p1.cat p2, d1.carry ok2 (by rw [stored_returned, s427_returned])
    (by rw [stored_r, s427_regs]) (by rw [stored_r, s427_regs]) (by rw [stored_r, s427_regs])
    (by rw [stored_r, s427_regs]) (fun k _ _ _ _ _ => by rw [stored_stack, s427_stack])
    (by rw [stored_size, s427_scratch]), by rw [stored_pc, s427_pc],
    by rw [stored_stack, s427_stack, stk1], ?_, ?_⟩
  · intro r h1 h2
    rw [stored_r, s427_regs, r1, s414_keep a s r h1 h2]
  · rw [stored_scratch, s427_scratch, s427_regs, r1, s414_rsi, hM, scr1]

set_option maxHeartbeats 1000000 in
/-- Word 1 (0x42b, 0x45d, 0x493): horizontal planes, the score probe, the shifted planes. -/
private theorem word1 {a : Call} {s : Cpu} {eq d : W} {v : Plane} {cin cp cm : Bool} (h : DB a s)
    (pc : s.pc = 1067) (rdi : s.r .rdi = eq) (r10 : s.r .r10 = v.p) (r14 : s.r .r14 = v.m)
    (c16 : Has s 16 (w cin.toNat)) (c8 : Has s 8 (w cp.toNat)) (c24 : Has s 24 (w cm.toNat))
    (sc : Has s 48 d) :
    ∃ t, Path layout a 3 s t ∧ DB a t ∧ t.pc = 1224 ∧ t.scratch = s.scratch ∧
      (∀ k, k ≠ 96 → t.stack k = s.stack k) ∧
      Has t 48 (d + w ((horizontal v eq cin).p.getLsbD ((a.m - 1) % 64)).toNat -
        w ((horizontal v eq cin).m.getLsbD ((a.m - 1) % 64)).toNat) ∧
      t.r .r8 = shiftIn (horizontal v eq cin).p cp 0 ∧
      t.r .rax = shiftIn (horizontal v eq cin).m cm 0 ∧
      t.r .rsi = evalAluOp .bor eq v.m := by
  -- 0x42b
  have s64 : s.stack 64 = some (w cin.toNat) := c16
  have ok1 : (s42b a s).ok = true := by
    rw [s42b_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide), s64]; rfl
  have p1 := step1 h.toFrame pc (by rw [tick42b]; exact ok1)
  rw [tick42b] at p1
  have d1 : DB a (s42b a s) := h.carry ok1 (s42b_returned a s)
    (s42b_keep a s .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s42b_keep a s .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s42b_keep a s .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s42b_keep a s .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun k _ _ _ _ _ => by rw [s42b_stack]) (by rw [s42b_scratch])
  have X : (s42b a s).r .r8 = (((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq := by
    rw [s42b_r8, rdi, r10, c16.val, xh_native]
  have XP : (s42b a s).r .rdi =
      evalAluOp .bor ((((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq) v.p := by
    rw [s42b_rdi, rdi, r10, c16.val, xh_native]
  have V : (s42b a s).r .rsi = evalAluOp .bor eq v.m := by rw [s42b_rsi, rdi, r14]
  have P10 : (s42b a s).r .r10 = v.p := by rw [s42b_keep a s .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10]
  have M14 : (s42b a s).r .r14 = v.m := by rw [s42b_keep a s .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14]
  have stk1 : (s42b a s).stack = s.stack := s42b_stack a s
  have scr1 : (s42b a s).scratch = s.scratch := s42b_scratch a s
  have pc1 : (s42b a s).pc = 1117 := s42b_pc a s
  generalize s42b a s = S at d1 X XP V P10 M14 stk1 scr1 pc1 p1
  -- 0x45d
  have t112 : S.stack 112 = some (w ((a.m - 1) % 64)) := d1.top
  have s96 : S.stack 96 = some d := by rw [stk1]; exact sc
  have ok2 : (s45d a S).ok = true := by
    rw [s45d_ok, d1.ok, d1.inFrame (d := 64) (by decide) (by decide) (by decide), t112,
      d1.inFrame (d := 48) (by decide) (by decide) (by decide), s96]
    rfl
  have p2 := step1 d1.toFrame pc1 (by rw [tick45d]; exact ok2)
  rw [tick45d] at p2
  have d2 : DB a (s45d a S) := d1.carry ok2 (s45d_returned a S)
    (s45d_keep a S .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s45d_keep a S .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (s45d_keep a S .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (s45d_keep a S .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun k _ _ _ _ _ => by rw [s45d_stack]) (by rw [s45d_scratch])
  have tl : (a.m - 1) % 64 < 64 := Nat.mod_lt _ (by decide)
  have tp : (S.slot 64).toNat = (a.m - 1) % 64 := by
    rw [d1.top.val, toNat_w (by omega)]
  have PB : (s45d a S).r .rbx = w ((horizontal v eq cin).p.getLsbD ((a.m - 1) % 64)).toNat := by
    rw [s45d_rbx, M14, XP, hp_native, tp, shr_bit _ tl] <;> rfl
  have MB : (s45d a S).r .r10 = w ((horizontal v eq cin).m.getLsbD ((a.m - 1) % 64)).toNat := by
    rw [s45d_r10, P10, X, tp, shr_bit _ tl] <;> rfl
  have HP : (s45d a S).r .r11 = (horizontal v eq cin).p := by
    rw [s45d_r11, M14, XP, hp_native] <;> rfl
  have HM : (s45d a S).r .rdi = (horizontal v eq cin).m := by
    rw [s45d_rdi, P10, X] <;> rfl
  have AX : (s45d a S).r .rax = d := by rw [s45d_rax]; exact Has.val s96
  have V2 : (s45d a S).r .rsi = evalAluOp .bor eq v.m := by rw [s45d_keep a S .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), V]
  have stk2 : (s45d a S).stack = s.stack := by rw [s45d_stack, stk1]
  have scr2 : (s45d a S).scratch = s.scratch := by rw [s45d_scratch, scr1]
  have pc2 : (s45d a S).pc = 1171 := s45d_pc a S
  generalize s45d a S = T at d2 PB MB HP HM AX V2 stk2 scr2 pc2 p2
  -- 0x493
  have t56 : T.stack 56 = some (w cp.toNat) := by rw [stk2]; exact c8
  have t72 : T.stack 72 = some (w cm.toNat) := by rw [stk2]; exact c24
  have ok3 : (s493 a T).ok = true := by
    rw [s493_ok, d2.ok, d2.inFrame (d := 48) (by decide) (by decide) (by decide),
      d2.inFrame (d := 8) (by decide) (by decide) (by decide), t56,
      d2.inFrame (d := 24) (by decide) (by decide) (by decide), t72]
    rfl
  have p3 := step1 d2.toFrame pc2 (by rw [tick493]; exact ok3)
  rw [tick493] at p3
  refine ⟨_, (p1.cat p2).cat p3, d2.carry ok3 (s493_returned a T)
    (s493_keep a T .rsp (by decide) (by decide) (by decide) (by decide)) (s493_keep a T .rbp (by decide) (by decide) (by decide) (by decide))
    (s493_keep a T .r15 (by decide) (by decide) (by decide) (by decide)) (s493_keep a T .r9 (by decide) (by decide) (by decide) (by decide))
    (fun k _ _ _ _ h96 => s493_stack_keep a T k h96) (by rw [s493_scratch]),
    s493_pc a T, by rw [s493_scratch, scr2], ?_, ?_, ?_, ?_, ?_⟩
  · intro k h96
    rw [s493_stack_keep a T k h96, stk2]
  · show (s493 a T).stack 96 = _
    rw [s493_slot96, AX, PB, MB] <;> rfl
  · rw [s493_r8, HP, Has.val (show Has T 8 (w cp.toNat) from t56), shift_native]
  · rw [s493_rax, HM, Has.val (show Has T 24 (w cm.toNat) from t72), shift_native]
  · rw [s493_keep a T .rsi (by decide) (by decide) (by decide) (by decide), V2]

set_option maxHeartbeats 1000000 in
/-- 0x4c8 and 0x4e8: word 1's next planes to scratch; 0x4ec: count the byte and loop. -/
private theorem store1 {a : Call} {s : Cpu} {j : Nat} {Pn Mn : W} (hv : valid layout a = true)
    (h : DB a s) (pc : s.pc = 1224)
    (hP : evalAluOp .bor (s.r .rax) (evalAluOp .bxor (evalAluOp .bor (s.r .rsi) (s.r .r8))
      ((0xff#8).signExtend 64)) = Pn)
    (hM : evalAluOp .band (s.r .r8) (s.r .rsi) = Mn) (ctr : Has s 40 (w j)) :
    ∃ t, Path layout a 3 s t ∧ DB a t ∧ t.pc = 862 ∧ Has t 40 (w (j+1)) ∧
      (∀ k, k ≠ 88 → k % 8 = 0 → k ≤ 160 → t.stack k = s.stack k) ∧
      t.scratch = writeBytes (stbase a + 24) Mn 8 (writeBytes (stbase a + 16) Pn 8 s.scratch) := by
  obtain ⟨lo, hi⟩ := two_m h.two
  have sb : stbase a = 4096 := by unfold stbase; rw [h.two]
  -- 0x4c8
  have eff1 : effective (s4c8 a s) ⟨.r9, none, 0x10#64⟩ = a.base + w (stbase a + 16) := by
    show (s4c8 a s).r .r9 + 0x10#64 = _
    rw [s4c8_keep a s .r9 (by decide) (by decide) (by decide), h.st, addr_native]
  have t1 : tick layout a 1224 s = stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10) :=
    store_tick hv (tick4c8 a s) (by decide) eff1 (by rw [s4c8_scratch]; exact h.size)
      (by rw [sb]; omega) (by rw [s4c8_pc]; decide)
  have ok1 : (stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10)).ok = true := by
    rw [stored_ok, s4c8_ok]; exact h.ok
  have p1 := step1 h.toFrame pc (by rw [t1]; exact ok1)
  rw [t1] at p1
  have d1 : DB a (stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10)) := h.carry ok1
    (by rw [stored_returned, s4c8_returned])
    (by rw [stored_r, s4c8_keep a s .rsp (by decide) (by decide) (by decide)])
    (by rw [stored_r, s4c8_keep a s .rbp (by decide) (by decide) (by decide)])
    (by rw [stored_r, s4c8_keep a s .r15 (by decide) (by decide) (by decide)])
    (by rw [stored_r, s4c8_keep a s .r9 (by decide) (by decide) (by decide)])
    (fun k _ _ _ _ _ => by rw [stored_stack, s4c8_stack]) (by rw [stored_size, s4c8_scratch])
  have r1 : (stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10)).r = (s4c8 a s).r :=
    stored_r _ _ _
  have scr1 : (stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10)).scratch =
      writeBytes (stbase a + 16) Pn 8 s.scratch := by
    rw [stored_scratch, s4c8_scratch, s4c8_r10, hP]
  have stk1 : (stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10)).stack = s.stack := by
    rw [stored_stack, s4c8_stack]
  have pc1 : (stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10)).pc = 1256 := by
    rw [stored_pc, s4c8_pc]
  generalize stored (s4c8 a s) (stbase a + 16) ((s4c8 a s).r .r10) = T at d1 r1 scr1 stk1 pc1 p1 ok1
  -- 0x4e8
  have eff2 : effective (s4e8 a T) ⟨.r9, none, 0x18#64⟩ = a.base + w (stbase a + 24) := by
    show (s4e8 a T).r .r9 + 0x18#64 = _
    rw [s4e8_regs, r1, s4c8_keep a s .r9 (by decide) (by decide) (by decide), h.st, addr_native]
  have t2 : tick layout a 1256 T = stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11) :=
    store_tick hv (tick4e8 a T) (by decide) eff2
      (by rw [s4e8_scratch, scr1, writeBytes_size]; exact h.size) (by rw [sb]; omega)
      (by rw [s4e8_pc]; decide)
  have ok2 : (stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11)).ok = true := by
    rw [stored_ok, s4e8_ok]; exact d1.ok
  have p2 := step1 d1.toFrame pc1 (by rw [t2]; exact ok2)
  rw [t2] at p2
  have d2 : DB a (stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11)) := d1.carry ok2
    (by rw [stored_returned, s4e8_returned]) (by rw [stored_r, s4e8_regs])
    (by rw [stored_r, s4e8_regs]) (by rw [stored_r, s4e8_regs]) (by rw [stored_r, s4e8_regs])
    (fun k _ _ _ _ _ => by rw [stored_stack, s4e8_stack]) (by rw [stored_size, s4e8_scratch])
  have scr2 : (stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11)).scratch =
      writeBytes (stbase a + 24) Mn 8 (writeBytes (stbase a + 16) Pn 8 s.scratch) := by
    rw [stored_scratch, s4e8_scratch, s4e8_regs, r1, s4c8_r11, hM, scr1]
  have stk2 : (stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11)).stack = s.stack := by
    rw [stored_stack, s4e8_stack, stk1]
  have pc2 : (stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11)).pc = 1260 := by
    rw [stored_pc, s4e8_pc]
  generalize stored (s4e8 a T) (stbase a + 24) ((s4e8 a T).r .r11) = U at d2 scr2 stk2 pc2 p2 ok2
  -- 0x4ec
  have u88 : U.stack 88 = some (w j) := by rw [stk2]; exact ctr
  have ok3 : (s4ec a U).ok = true := by
    rw [s4ec_ok, d2.ok, d2.inFrame (d := 40) (by decide) (by decide) (by decide), u88]; rfl
  have p3 := step1 d2.toFrame pc2 (by rw [tick4ec, compact_ok]; exact ok3)
  rw [tick4ec] at p3
  have d3 : DB a (s4ec a U) := d2.carry ok3 (s4ec_returned a U) (s4ec_keep a U .rsp (by decide))
    (s4ec_keep a U .rbp (by decide)) (s4ec_keep a U .r15 (by decide)) (s4ec_keep a U .r9 (by decide))
    (fun k _ _ _ h88 _ => s4ec_stack_keep a U k h88) (by rw [s4ec_scratch])
  refine ⟨_, (p1.cat p2).cat p3, (d3.with_pc 862).compact, rfl, ?_, ?_, ?_⟩
  · apply Has.compact _ (by decide) (by decide)
    show (s4ec a U).stack 88 = _
    rw [s4ec_slot88, Has.val (show Has U 40 (w j) from u88), w_succ]
  · intro k h88 al hk
    rw [(compact_preserves layout _ k al (by rw [layout_frame]; exact hk)).2]
    show (s4ec a U).stack k = _
    rw [s4ec_stack_keep a U k h88, stk2]
  · rw [compact_scratch]
    show (s4ec a U).scratch = _
    rw [s4ec_scratch, scr2]

set_option maxHeartbeats 1000000 in
/-- One text byte over both words: twelve fragments from 0x35e back to 0x35e. -/
private theorem dbl_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Dbl a j s)
    (lt : j < a.n) : ∃ t, Path layout a 12 s t ∧ Dbl a (j+1) t := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  obtain ⟨lo, hi⟩ := two_m h.two
  have sb : stbase a = 4096 := by unfold stbase; rw [h.two]
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have mem : b ∈ a.y := List.mem_of_getElem? hb
  have b256 := b.toNat_lt
  obtain ⟨r0, r1, rows, pl⟩ := h.rows
  obtain ⟨x0, pad0, P0, M0⟩ := pl.2 0 r0 rfl
  obtain ⟨x1, pad1, P1, M1⟩ := pl.2 1 r1 rfl
  have e0 : loadBytes s.scratch (16 * b.toNat) 8 = some (eqw a 0 b) := by
    have e := h.masks b mem 0 (by rw [h.two]; omega)
    rw [h.two, show 8 * (b.toNat * 2 + 0) = 16 * b.toNat by omega] at e
    exact e
  have e1 : loadBytes s.scratch (16 * b.toNat + 8) 8 = some (eqw a 1 b) := by
    have e := h.masks b mem 1 (by rw [h.two]; omega)
    rw [h.two, show 8 * (b.toNat * 2 + 1) = 16 * b.toNat + 8 by omega] at e
    exact e
  have M1' : loadBytes s.scratch (stbase a + 24) 8 = some r1.v.m := by
    rw [show stbase a + 24 = stbase a + 16 * 1 + 8 by omega]; exact M1
  -- 0x35e, 0x36f
  obtain ⟨S1, pA, dA, pcA, stkA, scrA, r11A, rdiA, r8A, r12A, r10A, r14A, r13A, rsiA, rbxA⟩ :=
    loadA hv h lt hb e0 e1 P0 M0 P1 M1'
  -- 0x3ab, 0x3df
  obtain ⟨S2, pB, dB, pcB, scrB, stkB, keepB, h8, h16, h24, r8B, r12B, rsiB⟩ :=
    word0 dA pcA r8A r11A r12A r13A rsiA rbxA
  have r13B : S2.r .r13 = evalAluOp .bor (eqw a 0 b) r0.v.m := by
    rw [keepB .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r13A]
  -- 0x414, 0x427
  obtain ⟨S3, pC, dC, pcC, stkC, keepC, scrC⟩ := store0 hv dB pcB
    (Pn := (vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0).p)
    (Mn := (vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0).m)
    (by rw [r12B, rsiB, xor_ones8] <;> rfl) (by rw [r8B, r13B] <;> rfl)
  have c16 : Has S3 16 (w ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63).toNat) := by
    unfold Has; rw [stkC]; exact h16
  have c8 : Has S3 8 (w ((horizontal r0.v (eqw a 0 b) false).p.getLsbD 63).toNat) := by
    unfold Has; rw [stkC]; exact h8
  have c24 : Has S3 24 (w ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63).toNat) := by
    unfold Has; rw [stkC]; exact h24
  have sc3 : Has S3 48 (w (D a.x (a.y.take j))) := by
    unfold Has; rw [stkC, stkB (48+48) (by decide) (by decide) (by decide), stkA]; exact h.score
  have rdi3 : S3.r .rdi = eqw a 1 b := by
    rw [keepC .rdi (by decide) (by decide), keepB .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rdiA]
  have r10_3 : S3.r .r10 = r1.v.p := by
    rw [keepC .r10 (by decide) (by decide), keepB .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10A]
  have r14_3 : S3.r .r14 = r1.v.m := by
    rw [keepC .r14 (by decide) (by decide), keepB .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14A]
  -- 0x42b, 0x45d, 0x493
  obtain ⟨S4, pD, dD, pcD, scrD, stkD, sc4, r8D, raxD, rsiD⟩ :=
    word1 dC pcC rdi3 r10_3 r14_3 c16 c8 c24 sc3
  have ctr4 : Has S4 40 (w j) := by
    unfold Has
    rw [stkD (48+40) (by decide), stkC, stkB (48+40) (by decide) (by decide) (by decide), stkA]
    exact h.ctr
  -- 0x4c8, 0x4e8, 0x4ec
  obtain ⟨t, pE, dE, pcE, ctrE, stkE, scrE⟩ := store1 hv dD pcD
    (Pn := (vertical r1.v
      (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
      (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).p)
    (Mn := (vertical r1.v
      (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
      (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).m)
    (by rw [raxD, rsiD, r8D, xor_ones8] <;> rfl) (by rw [r8D, rsiD] <;> rfl) ctr4
  have model := model2 hx lo hi rows hb x0 pad0 x1 pad1
  have scr : t.scratch = writeBytes (stbase a + 24)
      (vertical r1.v
        (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).m 8
      (writeBytes (stbase a + 16) (vertical r1.v
        (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).p 8
      (writeBytes (stbase a + 8)
        (vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0).m 8
      (writeBytes (stbase a)
        (vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0).p 8 s.scratch))) := by
    rw [scrE, scrD, scrC, scrB, scrA]
  have sz : stbase a + 32 ≤ s.scratch.size := by rw [h.size, sb]; omega
  obtain ⟨q0, q1, q2, q3⟩ := put4 (P0 := (vertical r0.v (horizontal r0.v (eqw a 0 b) false)
      (eqw a 0 b) first 0).p) (M0 := (vertical r0.v (horizontal r0.v (eqw a 0 b) false)
      (eqw a 0 b) first 0).m) (P1 := (vertical r1.v
        (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).p) (M1 := (vertical r1.v
        (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).m) sz
  refine ⟨t, ((((pA.cat pB).cat pC).cat pD).cat pE).mono (by omega),
    ⟨dE, pcE, by omega, ctrE, ?_, ?_, ⟨_, _, model.1, ?_⟩⟩⟩
  · unfold Has
    rw [stkE (48+48) (by decide) (by decide) (by decide), ← model.2]
    exact sc4
  · intro c cm k hk
    have hc := c.toNat_lt
    have e := h.masks c cm k hk
    rw [h.two] at hk e ⊢
    rw [scr, below4 (by rw [sb]; omega)]
    exact e
  · refine ⟨by rw [h.two]; rfl, ?_⟩
    intro k r hk
    rcases k with _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x0, rfl, by rw [scr]; exact q0, by rw [scr]; exact q1⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x1, rfl, by rw [scr]; exact q2, by rw [scr, show stbase a + 16 * 1 + 8 = stbase a + 24 by omega]; exact q3⟩
    · simp at hk

private theorem dbl_run {a : Call} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Dbl a j s →
      ∃ t, Path layout a (12 * r + 2) s t ∧ Done a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, d⟩ := dbl_end hv h (by omega)
    exact ⟨t, p.mono (by omega), d⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := dbl_step hv h (by omega)
    obtain ⟨u, q, d⟩ := dbl_run hv r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), d⟩

/-- Two pattern words: from the plane setup cut to the score handoff. -/
theorem double_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : words a = 2) : ∃ t, Path layout a (14 * a.n + 8) s t ∧ Done a t := by
  obtain ⟨s1, p1, h1⟩ := start34d hv h hw
  obtain ⟨t, p2, d⟩ := dbl_run hv (a.n - 0) 0 s1 rfl h1
  exact ⟨t, (p1.cat p2).mono (by omega), d⟩

end NobleByteLev.Myers.Native
