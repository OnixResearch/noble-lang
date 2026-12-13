import NobleNativeMemory
import NobleByteLevenshtein

/-!
Layout-independent facts shared by the native proofs of
`kernels/search/levenshtein.nssa`: word arithmetic on small values, the
equality masks and planes the lowering keeps in scratch, and the Myers word
operations in the operand order the lowerings emit. Each build fixes its own
frame, stack keys and cut points on top of these.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-- Pattern words of 64 bytes, rounded up. -/
def words (a : Call) : Nat := (a.m + 63) / 64

/-- The state after a qword store into scratch. -/
def stored (t : Cpu) (o : Nat) (v : W) : Cpu := {t with scratch := writeBytes o v 8 t.scratch}

theorem stored_pc (t : Cpu) (o : Nat) (v : W) : (stored t o v).pc = t.pc := by unfold stored; rfl
theorem stored_r (t : Cpu) (o : Nat) (v : W) : (stored t o v).r = t.r := by unfold stored; rfl
theorem stored_stack (t : Cpu) (o : Nat) (v : W) : (stored t o v).stack = t.stack := by
  unfold stored; rfl
theorem stored_ok (t : Cpu) (o : Nat) (v : W) : (stored t o v).ok = t.ok := by unfold stored; rfl
theorem stored_returned (t : Cpu) (o : Nat) (v : W) : (stored t o v).returned = t.returned := by
  unfold stored; rfl
theorem stored_scratch (t : Cpu) (o : Nat) (v : W) :
    (stored t o v).scratch = writeBytes o v 8 t.scratch := by dsimp only [stored]
theorem stored_size (t : Cpu) (o : Nat) (v : W) : (stored t o v).scratch.size = t.scratch.size := by
  rw [stored_scratch, writeBytes_size]

theorem w_succ (j : Nat) : w j + 1#64 = w (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, Nat.add_mod]

theorem w_add (m n : Nat) : w m + w n = w (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, Nat.add_mod]

theorem shl_w {n k : Nat} (hk : k < 64) (h : n * 2^k < 2^64) :
    evalShiftOp .shl (w n) k = w (n * 2^k) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2^64 := by
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    have := Nat.le_mul_of_pos_right n (show 0 < 2^k by omega)
    omega
  simp [evalShiftOp, w, Nat.mod_eq_of_lt hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]

/-! ### Comparisons and bit extraction on small values -/

theorem toNat_w {n : Nat} (h : n < 2^64) : (w n).toNat = n := by
  simp [w, Nat.mod_eq_of_lt h]

theorem uge_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .uge (flagsOfSub (w i) (w n)) = decide (n ≤ i) := by
  rw [Bool.eq_iff_iff]
  simp [evalCond, flagsOfSub, toNat_w hi, toNat_w hn]

theorem eq_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .eq (flagsOfSub (w i) (w n)) = decide (i = n) := by
  simp only [evalCond, flagsOfSub]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_w hi, toNat_w hn]

theorem ne_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .ne (flagsOfSub (w i) (w n)) = decide (i ≠ n) := by
  have h := eq_w hi hn
  simp only [evalCond] at h ⊢
  rw [h]; simp

theorem ult_bit (x y : W) : evalCond .ult (flagsOfSub x y) = x.ult y := by
  simp [evalCond, flagsOfSub, BitVec.ult]

theorem setcc_movzx (x : W) (b : Bool) :
    ((x &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 b.toNat) &&& 255#64 = w b.toNat := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  cases b <;> simp [w]

theorem inject_w (b : Bool) : inject b = w b.toNat := by cases b <;> rfl

theorem shr63 (x : W) : evalShiftOp .shr x 63 = w (x.getLsbD 63).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [evalShiftOp, BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat]
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2^63) with h | h <;> simp [h, Nat.shiftRight_eq_div_pow] <;> omega

theorem shr_bit (x : W) {k : Nat} (hk : k < 64) :
    evalAluOp .band (evalShiftOp .shr x k) ((1#8).signExtend 64) = w (x.getLsbD k).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalAluOp, evalShiftOp, BitVec.toNat_and, BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk]
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, show ((1#8).signExtend 64).toNat = 1 from rfl,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2^k) with h | h <;> simp [h]

/-- The score moves by the outgoing edge of the last word. -/
theorem score_step {d d' : Nat} {e : Edge} (h : Delta d d' e) :
    w d + w e.p.toNat - w e.m.toNat = w d' := by
  obtain ⟨sum, _⟩ := h
  apply BitVec.eq_of_toNat_eq
  rcases e with ⟨p, m⟩
  cases p <;> cases m <;> simp_all [w, BitVec.toNat_add, BitVec.toNat_sub] <;> omega

theorem byteW_w (b : UInt8) : byteW b = w b.toNat := by
  have hb : b.toNat < 2^64 := by have := b.toNat_lt; omega
  apply BitVec.eq_of_toNat_eq
  simp [byteW, w, Nat.mod_eq_of_lt hb]

/-! ### Equality masks built one pattern byte at a time -/

theorem mask_getLsbD (xs : Bytes) (p : Nat) (v : Plane) (b : UInt8) (i : Nat) :
    (mask ⟨xs, p, v⟩ b).getLsbD i =
      (decide (i < 64) && decide (p ≤ i) && (xs[i - p]?.map (· == b)).getD false) := by
  unfold mask
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h64 : i < 64
  · by_cases hp : p ≤ i
    · have : i - p < 64 := by omega
      simp [h64, hp, this, Nat.not_lt.mpr hp]
    · simp [h64, hp, Nat.lt_of_not_le hp]
  · simp [h64]

theorem mask_nil (p : Nat) (v : Plane) (b : UInt8) : mask ⟨[], p, v⟩ b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [mask_getLsbD]

theorem mask_snoc (xs : Bytes) (c : UInt8) (p : Nat) (v : Plane) (b : UInt8) :
    mask ⟨xs ++ [c], p, v⟩ b =
      mask ⟨xs, p, v⟩ b ||| (if c == b then 1#64 <<< (p + xs.length) else (0 : W)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : (if c == b then 1#64 <<< (p + xs.length) else (0 : W)).getLsbD i =
      (c == b && decide (i = p + xs.length)) := by
    by_cases e : c = b
    · subst e
      simp only [beq_self_eq_true, ite_true, Bool.true_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_one, hi, decide_true]
      by_cases lo : i < p + xs.length
      · simp [lo, show i ≠ p + xs.length by omega]
      · simp [lo]; omega
    · simp [e]
  rw [BitVec.getLsbD_or, mask_getLsbD, mask_getLsbD, bit]
  rcases Nat.lt_or_ge i p with lt | ge
  · simp [Nat.not_le.mpr lt, show i ≠ p + xs.length by omega]
  rcases Nat.lt_trichotomy (i - p) xs.length with h | h | h
  · simp [hi, ge, List.getElem?_append_left h, show i ≠ p + xs.length by omega]
  · have e : i = p + xs.length := by omega
    subst e
    simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp [show i ≠ p + xs.length by omega]

/-! ### The Myers word in native operand order -/

theorem xor_ones8 (x : W) : evalAluOp .bxor x ((0xff#8).signExtend 64) = ~~~x := by
  rw [show ((0xff#8).signExtend 64 : W) = BitVec.allOnes 64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalAluOp, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hi,
    decide_true, Bool.xor_true, Bool.true_and]

theorem horizontal_def (v : Plane) (eq : W) (cin : Bool) :
    horizontal v eq cin =
      ⟨v.m ||| ~~~(v.p ||| ((((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq)),
        v.p &&& ((((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq)⟩ := rfl

theorem vertical_def (v h : Plane) (eq : W) (c : Edge) (pad : Nat) :
    vertical v h eq c pad =
      ⟨((h.m <<< 1) ||| (inject c.m <<< pad)) |||
          ~~~((eq ||| v.m) ||| ((h.p <<< 1) ||| (inject c.p <<< pad))),
        ((h.p <<< 1) ||| (inject c.p <<< pad)) &&& (eq ||| v.m)⟩ := rfl

theorem mask_congr {r r' : Block} (hx : r.x = r'.x) (hp : r.pad = r'.pad) (b : UInt8) :
    mask r b = mask r' b := by
  unfold mask; rw [hx, hp]

theorem update_fst (r : Block) (c : Edge) (b : UInt8) :
    (update r c b).1 =
      ⟨r.x, r.pad, vertical r.v (horizontal r.v (mask r b) c.m) (mask r b) c r.pad⟩ := rfl

/-- A full 64-byte word passes bit 63 of the horizontal planes. -/
theorem update_full (r : Block) (c : Edge) (b : UInt8) (hl : r.x.length = 64) :
    (update r c b).2 = ⟨(horizontal r.v (mask r b) c.m).p.getLsbD 63,
      (horizontal r.v (mask r b) c.m).m.getLsbD 63⟩ := by
  unfold update
  dsimp only
  split
  · rw [carryOut_eq_mh]
  · contradiction

/-- A partial word of `k + 1` bytes at the bottom passes bit `k`. -/
theorem update_part (r : Block) (c : Edge) (b : UInt8) (k : Nat) (hl : r.x.length = k + 1)
    (hk : k < 63) (hp : r.pad = 0) :
    (update r c b).2 = ⟨(horizontal r.v (mask r b) c.m).p.getLsbD k,
      (horizontal r.v (mask r b) c.m).m.getLsbD k⟩ := by
  unfold update
  dsimp only
  split
  · omega
  · rw [hl, incoming, hp, Nat.zero_add]
    rfl

/-- The add carry of a word with no incoming carry. -/
theorem carry_ult (t P : W) : (t + P).ult t = carryOut t P false := by
  simp [carryOut, inject, BitVec.ult]

theorem addr_native (x : W) (o k : Nat) : x + w o + BitVec.ofNat 64 k = x + w (o + k) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 k = w k from rfl, w_add]

/-- `xh` of a word with an incoming add carry, in the operand order of the fragments. -/
theorem xh_native (P eq : W) (cin : Bool) :
    evalAluOp .bor (evalAluOp .bxor (evalAluOp .add (evalAluOp .band eq P + P) (w cin.toNat)) P) eq =
      (((eq &&& P) + P + inject cin) ^^^ P) ||| eq := by
  rw [inject_w] <;> rfl

theorem hp_native (P M X : W) :
    evalAluOp .bor M (evalAluOp .bxor (evalAluOp .bor X P) ((0xff#8).signExtend 64)) =
      M ||| ~~~(P ||| X) := by
  rw [xor_ones8]
  show M ||| ~~~(X ||| P) = _
  rw [BitVec.or_comm X P]

theorem shift_native (x : W) (c : Bool) :
    evalAluOp .bor (evalShiftOp .shl x 1) (w c.toNat) = shiftIn x c 0 := by
  unfold shiftIn
  rw [BitVec.shiftLeft_zero, ← inject_w] <;> rfl

/-! ### Table and plane layout -/

/-- Pattern bytes of word `k`. -/
def block (a : Call) (k : Nat) : Bytes := (a.x.drop (64*k)).take 64

/-- Byte offset of the interleaved planes inside scratch. -/
def stbase (a : Call) : Nat := 2048 * words a

/-- The equality table of every letter and word. -/
def Masks (a : Call) (buf : Buf) : Prop :=
  ∀ (b : UInt8), b ∈ a.y → ∀ (k : Nat), k < words a →
    loadBytes buf (8 * (b.toNat * words a + k)) 8 = some (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b)

/-- Scratch holds the planes of each word of `rs`. -/
def Planes (a : Call) (buf : Buf) (rs : List Block) : Prop :=
  rs.length = words a ∧ ∀ (k : Nat) (r : Block), rs[k]? = some r →
    r.x = block a k ∧ r.pad = 0 ∧ loadBytes buf (stbase a + 16*k) 8 = some r.v.p ∧
    loadBytes buf (stbase a + 16*k + 8) 8 = some r.v.m

/-! ### Bounds from the call -/

theorem m_small {L : Layout} {a : Call} (hv : valid L a = true) : a.m < 2^30 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  omega

theorem n_small {L : Layout} {a : Call} (hv : valid L a = true) : a.n < 2^30 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

theorem words_small {L : Layout} {a : Call} (hv : valid L a = true) : words a < 2^25 := by
  have := m_small hv; unfold words; omega

/-! ### Zeroing table words -/

theorem byte_off (b : UInt8) : evalShiftOp .shl (byteW b) 3 = w (8 * b.toNat) := by
  rw [byteW_w, shl_w (by decide) (by have := b.toNat_lt; omega)]
  congr 1
  omega

theorem line_off {l : Nat} (hl : l < 2^30) : evalShiftOp .shl (w l) 6 = w (64 * l) := by
  rw [shl_w (by decide) (by omega)]
  congr 1
  omega

theorem disj {i j : Nat} (h : i ≠ j) : 8*i + 8 ≤ 8*j ∨ 8*j + 8 ≤ 8*i := by omega

theorem fits_byte (b : UInt8) (m : Nat) : 8 * b.toNat + 8 ≤ 2048 + 40 * m := by
  have := b.toNat_lt; omega

/-- Zeroing the word of `c` keeps every other zero word. -/
theorem zero_word (buf : Buf) (c : UInt8) (sz : 8 * c.toNat + 8 ≤ buf.size)
    (b : UInt8) (old : b ≠ c → loadBytes buf (8 * b.toNat) 8 = some 0) :
    loadBytes (writeBytes (8 * c.toNat) 0 8 buf) (8 * b.toNat) 8 = some 0 := by
  by_cases e : b = c
  · subst e; exact roundtrip8 _ _ _ sz
  · rw [preserve _ _ _ _ _ _ (disj (fun h => e (UInt8.toNat_inj.mp (by omega))))]
    exact old e

theorem zero_after (buf : Buf) (o q : Nat) (ho : o % 8 = 0) (sz : o + 8 ≤ buf.size)
    (old : 8 * q ≠ o → loadBytes buf (8 * q) 8 = some 0) :
    loadBytes (writeBytes o 0 8 buf) (8 * q) 8 = some 0 := by
  by_cases e : 8 * q = o
  · subst e; exact roundtrip8 _ _ _ sz
  · rw [preserve _ _ _ _ _ _ (by omega)]
    exact old e

theorem line_zero (buf : Buf) (l : Nat) (sz : 64 * l + 64 ≤ buf.size)
    (old : ∀ q, q < 8 * l → loadBytes buf (8 * q) 8 = some 0) (q : Nat) (hq : q < 8 * (l + 1)) :
    loadBytes (writeBytes (64*l+56) 0 8 (writeBytes (64*l+48) 0 8 (writeBytes (64*l+40) 0 8
      (writeBytes (64*l+32) 0 8 (writeBytes (64*l+24) 0 8 (writeBytes (64*l+16) 0 8
      (writeBytes (64*l+8) 0 8 (writeBytes (64*l) 0 8 buf)))))))) (8 * q) 8 = some 0 := by
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by omega); intro _
  exact old q (by omega)

/-! ### The equality table of a pattern prefix and the initial planes -/

theorem shr_w {n : Nat} (k : Nat) (hk : k < 64) (hn : n < 2^64) :
    evalShiftOp .shr (w n) k = w (n / 2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalShiftOp, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_w hn,
    Nat.mod_eq_of_lt hk]
  rw [toNat_w (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem mul_w {c W : Nat} (hc : c < 2^8) (hW : W < 2^25) : w c * w W = w (c * W) := by
  have : c * W ≤ 255 * W := Nat.mul_le_mul_right W (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_w (by omega), toNat_w (by omega), toNat_w (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem index_inj {b c k k0 W : Nat} (hk : k < W) (hk0 : k0 < W)
    (h : b * W + k = c * W + k0) : b = c ∧ k = k0 := by
  have h1 : (b * W + k) / W = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (c * W + k0) / W = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk0, Nat.zero_add]
  have e : b = c := by rw [← h1, ← h2, h]
  subst e
  exact ⟨rfl, by omega⟩

theorem row_lt {b k W : Nat} (hb : b < 256) (hk : k < W) : b * W + k < 256 * W := by
  have := Nat.mul_le_mul_right W (show b + 1 ≤ 256 by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem addr_cat (x : W) (o k : Nat) : x + w o + w k = x + w (o + k) := by
  rw [BitVec.add_assoc, w_add]

/-! ### Pattern words of a prefix -/

/-- Word `k` of the pattern prefix `x.take i`. -/
def part (a : Call) (i k : Nat) : Bytes := ((a.x.take i).drop (64 * k)).take 64

theorem part_step {a : Call} {i k : Nat} {c : UInt8} (hi : i < a.x.length)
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

theorem part_len {a : Call} {i : Nat} (hi : i ≤ a.x.length) :
    (part a i (i / 64)).length = i % 64 := by
  unfold part
  simp only [List.length_take, List.length_drop]
  omega

theorem part_full {a : Call} (hx : a.x.length = a.m) (k : Nat) :
    part a a.m k = block a k := by
  unfold part block
  rw [List.take_of_length_le (l := a.x) (by omega)]

/-- The table rows of the prefix `x.take i`, every letter. -/
def TabM (a : Call) (i : Nat) (buf : Buf) : Prop :=
  ∀ (b : UInt8) (k : Nat), k < words a →
    loadBytes buf (8 * (b.toNat * words a + k)) 8 = some (mask ⟨part a i k, 0, ⟨0, 0⟩⟩ b)

theorem app_yes {l : Bytes} {c : UInt8} {p : Prop} [Decidable p] (h : p) :
    l ++ (if p then [c] else []) = l ++ [c] := by simp [h]

theorem app_no {l : Bytes} {c : UInt8} {p : Prop} [Decidable p] (h : ¬p) :
    l ++ (if p then [c] else []) = l := by simp [h]

theorem tab_step {a : Call} {i : Nat} {c : UInt8} {buf : Buf} (hx : a.x.length = a.m)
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

theorem budget (a : Call) :
    stbase a + 16 * words a ≤ 2048 + 40 * a.m := by
  have := (scratch_budget a.m).2
  unfold stbase words at *
  omega

theorem table_below {a : Call} {b : UInt8} {k : Nat} (hk : k < words a) :
    8 * (b.toNat * words a + k) + 8 ≤ stbase a := by
  have := row_lt b.toNat_lt hk
  unfold stbase
  omega

/-- The model's initial blocks for two or more words. -/
theorem split_get : ∀ (n : Nat) (xs : Bytes) (k : Nat), k < n → 64 * k < xs.length →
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

theorem split_len : ∀ (n : Nat) (xs : Bytes), xs.length ≤ 64 * n →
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

/-! ### One pattern word: the pattern in the top `m` bits -/

theorem xor_lit (x : W) : x ^^^ 18446744073709551615#64 = ~~~x := by
  rw [show (18446744073709551615#64 : W) = BitVec.allOnes 64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not]
  simp [hi]

/-- The single block with the given planes. -/
def blk (a : Call) (P M : W) : Block := ⟨a.x, 64 - a.m, ⟨P, M⟩⟩

theorem mask_blk (a : Call) (P M : W) (b : UInt8) :
    mask (blk a P M) b = mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b := rfl

/-- The outgoing edge of the single block is bit 63 of the horizontal planes. -/
theorem out63 (a : Call) (P M : W) (b : UInt8) (hm : 2 ≤ a.m) (hx : a.x.length = a.m)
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

/-- The table of the first `i` pattern bytes, for every letter that is read. -/
def Tab (a : Call) (i : Nat) (buf : Buf) : Prop :=
  ∀ b, (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
    loadBytes buf (8 * b.toNat) 8 = some (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ b)

/-- The new mask word of the letter just populated. -/
theorem tab_step1 {a : Call} {i : Nat} {c : UInt8} {buf : Buf} (hx : a.x.length = a.m)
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

/-- The model side of one text byte. -/
theorem model_row {a : Call} {j : Nat} {P M : W} {b : UInt8} (hm : 2 ≤ a.m)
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

/-! ### Two or more pattern words -/

theorem two_m {a : Call} (hw : words a = 2) : 65 ≤ a.m ∧ a.m ≤ 128 := by
  unfold words at hw; omega

theorem shl4 (b : UInt8) : evalShiftOp .shl (byteW b) 4 = w (16 * b.toNat) := by
  rw [byteW_w, shl_w (by decide) (by have := b.toNat_lt; omega)]
  congr 1
  omega

/-- The equality mask of word \`k\` for text byte \`b\`, as the table holds it. -/
abbrev eqw (a : Call) (k : Nat) (b : UInt8) : W := mask ⟨block a k, 0, ⟨0, 0⟩⟩ b

/-! ### Four plane stores -/

theorem put4 {buf : Buf} {o : Nat} {P0 M0 P1 M1 : W} (sz : o + 32 ≤ buf.size) :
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

theorem below4 {buf : Buf} {o i : Nat} {P0 M0 P1 M1 : W} (hi : i + 8 ≤ o) :
    loadBytes (writeBytes (o+24) M1 8 (writeBytes (o+16) P1 8 (writeBytes (o+8) M0 8
        (writeBytes o P0 8 buf)))) i 8 = loadBytes buf i 8 := by
  rw [preserve (o+24) M1 8 _ i 8 (.inr (by omega)), preserve (o+16) P1 8 _ i 8 (.inr (by omega)),
    preserve (o+8) M0 8 _ i 8 (.inr (by omega)), preserve o P0 8 _ i 8 (.inr (by omega))]

/-! ### The model side of one text byte -/

theorem model2 {a : Call} {j : Nat} {r0 r1 : Block} {b : UInt8}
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

theorem three_m {a : Call} (hw : 3 ≤ words a) : 129 ≤ a.m := by
  unfold words at hw; omega

theorem or_bits (x y : Bool) :
    evalAluOp .bor (w x.toNat) (w y.toNat) = w (x || y).toNat := by
  cases x <;> cases y <;> rfl

theorem mul_byte {b W : Nat} (hb : b < 256) (hW : W < 2^25) :
    w b * w (8 * W) = w (8 * (b * W + 0)) := by
  have hbW : b * W ≤ 255 * W := Nat.mul_le_mul_right _ (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_w (by omega), toNat_w (by omega), toNat_w (by omega),
    Nat.mul_left_comm, Nat.mod_eq_of_lt (by omega), Nat.add_zero]

theorem addr_m (x : W) (o k : Nat) : x + w o + (w k + 0x8#64) = x + w (o + k + 8) := by
  rw [show (0x8#64 : W) = w 8 from rfl, w_add, BitVec.add_assoc, w_add, Nat.add_assoc]

/-! ### Words processed so far -/

theorem advance_snoc (b : UInt8) : ∀ (l : List Block) (r : Block) (c : Edge),
    NobleByteLev.advance b (l ++ [r]) c =
      ((NobleByteLev.advance b l c).1 ++ [(update r (NobleByteLev.advance b l c).2 b).1],
        (update r (NobleByteLev.advance b l c).2 b).2)
  | [], r, c => rfl
  | q :: l, r, c => by
    simp only [List.cons_append, NobleByteLev.advance, advance_snoc b l r]

theorem advance_length (b : UInt8) : ∀ (l : List Block) (c : Edge),
    (NobleByteLev.advance b l c).1.length = l.length
  | [], _ => rfl
  | q :: l, c => by simp only [NobleByteLev.advance, List.length_cons, advance_length b l]

theorem mid_get {done post : List Block} {x y : Block} {i : Nat} (hi : i ≠ done.length) :
    (done ++ x :: post)[i]? = (done ++ y :: post)[i]? := by
  rcases Nat.lt_or_ge i done.length with lt | ge
  · rw [List.getElem?_append_left lt, List.getElem?_append_left lt]
  · rw [List.getElem?_append_right ge, List.getElem?_append_right ge]
    obtain ⟨d, hd⟩ : ∃ d, i - done.length = d + 1 := ⟨i - done.length - 1, by omega⟩
    rw [hd, List.getElem?_cons_succ, List.getElem?_cons_succ]

theorem mid_at {done post : List Block} {x : Block} :
    (done ++ x :: post)[done.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- Storing the next planes of word \`done.length\`. -/
theorem planes_step {a : Call} {buf : Buf} {done post : List Block} {r r' : Block}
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
theorem model_end {a : Call} {j : Nat} {b : UInt8} {rs : List Block}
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

/-- The table row and plane offsets at word \`k\` of text byte \`b\`. -/
theorem offsets {a : Call} {b : UInt8} {k : Nat} (kl : k + 1 ≤ words a) :
    8 * (b.toNat * words a + k) + 8 ≤ 2048 + 40 * a.m ∧
      stbase a + 16 * k + 16 ≤ 2048 + 40 * a.m := by
  have bud := budget a
  have hbW : b.toNat * words a ≤ 255 * words a :=
    Nat.mul_le_mul_right _ (by have := b.toNat_lt; omega)
  have sb : stbase a = 2048 * words a := rfl
  omega

/-- Table words of letters other than the planes: below \`stbase\`. -/
theorem below_planes {a : Call} {c : UInt8} {q : Nat} (hq : q < words a) :
    8 * (c.toNat * words a + q) + 8 ≤ stbase a := by
  have hcW : c.toNat * words a ≤ 255 * words a :=
    Nat.mul_le_mul_right _ (by have := c.toNat_lt; omega)
  have sb : stbase a = 2048 * words a := rfl
  omega

theorem masks_keep {a : Call} {buf : Buf} {o : Nat} {P M : W} (h : Masks a buf)
    (ho : stbase a ≤ o) : Masks a (writeBytes (o + 8) M 8 (writeBytes o P 8 buf)) := by
  intro c cm q hq
  have below := below_planes (c := c) hq
  rw [preserve (o + 8) M 8 _ (8 * (c.toNat * words a + q)) 8 (.inr (by omega)),
    preserve o P 8 buf (8 * (c.toNat * words a + q)) 8 (.inr (by omega))]
  exact h c cm q hq

end NobleByteLev.Myers
