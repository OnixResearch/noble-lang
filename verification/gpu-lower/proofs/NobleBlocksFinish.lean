import NobleBlocksCuts

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000


/-! ## Arithmetic helpers -/

private theorem keep_64 : keep 64 = BitVec.allOnes 64 := by
  simp [keep]

private theorem trim_64 (v : Planes) : trim 64 v = v := by
  obtain ⟨lo,hi⟩ := v
  simp only [trim, keep, Nat.sub_self, BitVec.ushiftRight_zero]
  rw [BitVec.and_allOnes, BitVec.and_allOnes]

private theorem w_add (x y : Nat) : w x + w y = w (x + y) := (BitVec.ofNat_add x y).symm

private theorem w_sub {m n : Nat} (hmn : m ≤ n) (hn : n < 2^64) : w n - w m = w (n - m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h1 : n % 2^64 = n := Nat.mod_eq_of_lt hn
  have h2 : m % 2^64 = m := Nat.mod_eq_of_lt (by omega)
  have h3 : (n - m) % 2^64 = n - m := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
  omega

private theorem w_shl4 {k : Nat} (hk : 16 * k < 2^64) : w k <<< 4 = w (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  have hk' : k % 2^64 = k := Nat.mod_eq_of_lt (by omega)
  have h16 : 16 * k % 2^64 = 16 * k := Nat.mod_eq_of_lt hk
  rw [hk', h16]
  have hpow : 2 ^ 4 = (16 : Nat) := by decide
  rw [hpow]
  simpa [Nat.mul_comm] using Nat.mod_eq_of_lt hk

private theorem w_pred_add_one {k : Nat} (hk : 1 ≤ k) : w (k - 1) + 1 = w k := by
  have h1 : (1 : W) = w 1 := rfl
  rw [h1, w_add, show k - 1 + 1 = k by omega]

private theorem blocks_pos {a : Call} (_hm : 0 < a.m) : 1 ≤ a.blocks := by
  unfold Call.blocks
  omega

private theorem blocks_le {a : Call} (hm : 0 < a.m) : a.blocks ≤ a.m := by
  unfold Call.blocks
  have h : (a.m - 1) / 64 ≤ a.m - 1 := Nat.div_le_self _ _
  omega

private theorem blocks_split {a : Call} (_hm : 0 < a.m) : 64 * (a.blocks - 1) ≤ a.m - 1 := by
  unfold Call.blocks
  have h := Nat.div_add_mod (a.m - 1) 64
  have hlt := Nat.mod_lt (a.m - 1) (by decide : 0 < 64)
  omega

private theorem blocks_split' {a : Call} (_hm : 0 < a.m) : a.m - 1 < 64 * a.blocks := by
  unfold Call.blocks
  have h := Nat.div_add_mod (a.m - 1) 64
  have hlt := Nat.mod_lt (a.m - 1) (by decide : 0 < 64)
  omega

private theorem blocks_sub_one {a : Call} (hm : 0 < a.m) : a.blocks - 1 = (a.m - 1) / 64 := by
  unfold Call.blocks
  omega

private theorem lastLen_pos {a : Call} (hm : 0 < a.m) : 1 ≤ a.m - 64 * (a.blocks - 1) := by
  have := blocks_split hm; omega

private theorem lastLen_le {a : Call} (hm : 0 < a.m) : a.m - 64 * (a.blocks - 1) ≤ 64 := by
  have := blocks_split' hm; omega

private theorem lastLen_mod_div {m : Nat} (hm : 0 < m) :
    (m - 1) % 64 = (m - 64 * ((m - 1) / 64)) - 1 := by
  have h := Nat.div_add_mod (m - 1) 64
  have hlt := Nat.mod_lt (m - 1) (by decide : 0 < 64)
  omega

private theorem lastLen_mod {a : Call} (hm : 0 < a.m) :
    (a.m - 1) % 64 = (a.m - 64 * (a.blocks - 1)) - 1 := by
  rw [lastLen_mod_div hm, blocks_sub_one hm]

private theorem column_last_length {a : Call} (hx : a.x.length = a.m) (hm : 0 < a.m) :
    (a.column (a.blocks - 1)).length = a.m - 64 * (a.blocks - 1) := by
  unfold Call.column
  rw [List.length_take, List.length_drop, hx]
  exact Nat.min_eq_right (lastLen_le hm)

private theorem and63_toNat (x : Nat) (hx : x < 2^64) :
    ((w x &&& 0x3f) : W).toNat = x % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hx' : x % 2^64 = x := Nat.mod_eq_of_lt hx
  have h63 : (63 : W).toNat = 63 := by decide
  rw [hx', h63]
  have : (63 : Nat) = 2 ^ 6 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

private theorem sub63_toNat' (y : W) (hy : y.toNat ≤ 63) :
    ((0x3f : W) - y).toNat = 63 - y.toNat := by
  rw [BitVec.toNat_sub]
  have h63 : (63 : W).toNat = 63 := by decide
  rw [h63]
  have hy' := y.isLt
  have : (2^64 - y.toNat + 63) % 2^64 = 63 - y.toNat := by omega
  exact this

private theorem mask_val {a : Call} (hm : 0 < a.m) (hm64 : a.m < 2^64) :
    ((((0x3f : W) - (w (a.m - 1) &&& 0x3f)).toNat) % 64) =
      64 - (a.m - 64 * ((a.m - 1) / 64)) := by
  have hx : a.m - 1 < 2^64 := by omega
  have h1 : ((w (a.m - 1) &&& 0x3f) : W).toNat = (a.m - 1) % 64 := and63_toNat _ hx
  have hx63 : (a.m - 1) % 64 ≤ 63 := by
    have := Nat.mod_lt (a.m - 1) (by decide : 0 < 64); omega
  have h2 : (((0x3f : W) - (w (a.m - 1) &&& 0x3f)) : W).toNat = 63 - ((a.m - 1) % 64) := by
    rw [sub63_toNat' _ (by rw [h1]; exact hx63), h1]
  rw [h2]
  have hlt : 63 - (a.m - 1) % 64 < 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hmod := lastLen_mod_div hm
  omega

private theorem caa_mask {a : Call} (hm : 0 < a.m) (hm64 : a.m < 2^64) :
    (BitVec.allOnes 64) >>> ((((0x3f : W) - (w (a.m - 1) &&& 0x3f)).toNat) % 64) =
      keep (a.m - 64 * ((a.m - 1) / 64)) := by
  rw [mask_val hm hm64]
  rfl

private theorem caa_mask' {a : Call} (hm : 0 < a.m) (hm64 : a.m < 2^64) :
    (BitVec.allOnes 64) >>> ((((0x3f : W) - (w (a.m - 1) &&& 0x3f)).toNat) % 64) =
      keep (a.m - 64 * (a.blocks - 1)) := by
  rw [caa_mask hm hm64, blocks_sub_one hm]

/-! ## Tick projections for the reduction loop -/

private def shrink (s : Cpu) (pc : Nat) : Cpu := if s.pc ≤ pc then compact s else s

private theorem compact_r (s : Cpu) : (compact s).r = s.r :=
  (compact_preserves s 0 (by decide) (by decide)).1

private theorem compact_stack (s : Cpu) {d : Nat} (ha : d % 8 = 0) (hb : d ≤ 272) :
    (compact s).stack d = s.stack d :=
  (compact_preserves s d ha hb).2

-- 0xcaa
private theorem t_caa_pc (a : Call) (s : Cpu) : (tick a 0xcaa s).pc = 0xceb := by rfl
private theorem t_caa_ok (a : Call) (s : Cpu) :
    (tick a 0xcaa s).ok =
      ((s.ok && (inFrame a s 0xd8 && (s.stack (48+0xd8)).isSome)) &&
        (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome) &&
        (inFrame a s 0x98 && (s.stack (48+0x98)).isSome)) := by rfl
private theorem t_caa_rsi (a : Call) (s : Cpu) :
    (tick a 0xcaa s).r .rsi = s.slot 0xb8 - s.slot 0x98 := by rfl
private theorem t_caa_rdi (a : Call) (s : Cpu) : (tick a 0xcaa s).r .rdi = 0 := by rfl
private theorem t_caa_r8 (a : Call) (s : Cpu) : (tick a 0xcaa s).r .r8 = BitVec.allOnes 64 := by rfl
private theorem t_caa_r14 (a : Call) (s : Cpu) :
    (tick a 0xcaa s).r .r14 =
      BitVec.allOnes 64 >>> (((0x3f : W) - (s.slot 0xd8 &&& 0x3f)).toNat % 64) := by rfl
private theorem t_caa_rsp (a : Call) (s : Cpu) : (tick a 0xcaa s).r .rsp = s.r .rsp := by rfl
private theorem t_caa_rbp (a : Call) (s : Cpu) : (tick a 0xcaa s).r .rbp = s.r .rbp := by rfl
private theorem t_caa_stack (a : Call) (s : Cpu) : (tick a 0xcaa s).stack = s.stack := by rfl
private theorem t_caa_scratch (a : Call) (s : Cpu) : (tick a 0xcaa s).scratch = s.scratch := by rfl
private theorem t_caa_returned (a : Call) (s : Cpu) : (tick a 0xcaa s).returned = s.returned := by rfl

-- 0xceb
private def cebState (a : Call) (s : Cpu) (next : Nat) : Cpu :=
  { pc := next
    r := updateReg s.r .rcx (s.slot 0xd0)
    flags := some (flagsOfSub (s.r .rdi) (s.slot 0xd0))
    stack := s.stack
    scratch := s.scratch
    returned := s.returned
    ok := s.ok && (inFrame a s 0xd0 && (s.stack (48+0xd0)).isSome) && true }

private def cebCond (s : Cpu) : Bool :=
  evalCond .uge (flagsOfSub (s.r .rdi) (s.slot 0xd0))

private theorem t_ceb (a : Call) (s : Cpu) :
    tick a 0xceb s =
      shrink (if cebCond s then cebState a s 0xe2c else cebState a s 0xcfb) 0xceb := by
  rfl

private theorem cebCond_eq (s : Cpu) :
    cebCond s = decide ((s.slot 0xd0).toNat ≤ (s.r .rdi).toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [cebCond, evalCond, flagsOfSub, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

private theorem t_ceb_pc (a : Call) (s : Cpu) :
    (tick a 0xceb s).pc = if cebCond s then 0xe2c else 0xcfb := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h]

private theorem t_ceb_ok (a : Call) (s : Cpu) :
    (tick a 0xceb s).ok = (s.ok && (inFrame a s 0xd0 && (s.stack (48+0xd0)).isSome) && true) := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h]

private theorem t_ceb_rsi (a : Call) (s : Cpu) : (tick a 0xceb s).r .rsi = s.r .rsi := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h, updateReg, beq_iff_eq]

private theorem t_ceb_rdi (a : Call) (s : Cpu) : (tick a 0xceb s).r .rdi = s.r .rdi := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h, updateReg, beq_iff_eq]

private theorem t_ceb_r8 (a : Call) (s : Cpu) : (tick a 0xceb s).r .r8 = s.r .r8 := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h, updateReg, beq_iff_eq]

private theorem t_ceb_r14 (a : Call) (s : Cpu) : (tick a 0xceb s).r .r14 = s.r .r14 := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h, updateReg, beq_iff_eq]

private theorem t_ceb_rsp (a : Call) (s : Cpu) : (tick a 0xceb s).r .rsp = s.r .rsp := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h, updateReg, beq_iff_eq]

private theorem t_ceb_rbp (a : Call) (s : Cpu) : (tick a 0xceb s).r .rbp = s.r .rbp := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h, updateReg, beq_iff_eq]

private theorem t_ceb_stack (a : Call) (s : Cpu) : (tick a 0xceb s).stack = s.stack := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h]

private theorem t_ceb_scratch (a : Call) (s : Cpu) : (tick a 0xceb s).scratch = s.scratch := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h]

private theorem t_ceb_returned (a : Call) (s : Cpu) : (tick a 0xceb s).returned = s.returned := by
  rw [t_ceb]; by_cases h : cebCond s <;> simp [shrink, cebState, h]

-- 0xcfb
private def cfbState (a : Call) (s : Cpu) (next : Nat) : Cpu :=
  { pc := next
    r := updateReg s.r .rcx (s.slot 0xa8)
    flags := some (flagsOfSub (s.r .rdi) (s.slot 0xa8))
    stack := s.stack
    scratch := s.scratch
    returned := s.returned
    ok := s.ok && (inFrame a s 0xa8 && (s.stack (48+0xa8)).isSome) && true }

private def cfbCond (s : Cpu) : Bool :=
  evalCond .ne (flagsOfSub (s.r .rdi) (s.slot 0xa8))

private theorem t_cfb (a : Call) (s : Cpu) :
    tick a 0xcfb s =
      shrink (if cfbCond s then cfbState a s 0xd0a else cfbState a s 0xd07) 0xcfb := by
  rfl

private theorem cfbCond_eq (s : Cpu) :
    cfbCond s = decide ((s.r .rdi).toNat ≠ (s.slot 0xa8).toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [cfbCond, evalCond, flagsOfSub, decide_eq_true_eq]
  constructor
  · intro h he
    have hx : (s.r .rdi == s.slot 0xa8) = false := by
      simpa [Bool.not_eq_true'] using h
    have hab : s.r .rdi = s.slot 0xa8 := BitVec.toNat_inj.mp he
    rw [hab] at hx
    simp at hx
  · intro h
    have hx : (s.r .rdi == s.slot 0xa8) = false := by
      cases hb : (s.r .rdi == s.slot 0xa8) with
      | false => rfl
      | true =>
        exact absurd (congrArg BitVec.toNat (beq_iff_eq.mp hb)) h
    simp [hx]

private theorem t_cfb_pc (a : Call) (s : Cpu) :
    (tick a 0xcfb s).pc = if cfbCond s then 0xd0a else 0xd07 := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h]

private theorem t_cfb_ok (a : Call) (s : Cpu) :
    (tick a 0xcfb s).ok = (s.ok && (inFrame a s 0xa8 && (s.stack (48+0xa8)).isSome) && true) := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h]

private theorem t_cfb_rsi (a : Call) (s : Cpu) : (tick a 0xcfb s).r .rsi = s.r .rsi := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h, updateReg, beq_iff_eq]

private theorem t_cfb_rdi (a : Call) (s : Cpu) : (tick a 0xcfb s).r .rdi = s.r .rdi := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h, updateReg, beq_iff_eq]

private theorem t_cfb_r8 (a : Call) (s : Cpu) : (tick a 0xcfb s).r .r8 = s.r .r8 := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h, updateReg, beq_iff_eq]

private theorem t_cfb_r14 (a : Call) (s : Cpu) : (tick a 0xcfb s).r .r14 = s.r .r14 := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h, updateReg, beq_iff_eq]

private theorem t_cfb_rsp (a : Call) (s : Cpu) : (tick a 0xcfb s).r .rsp = s.r .rsp := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h, updateReg, beq_iff_eq]

private theorem t_cfb_rbp (a : Call) (s : Cpu) : (tick a 0xcfb s).r .rbp = s.r .rbp := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h, updateReg, beq_iff_eq]

private theorem t_cfb_stack (a : Call) (s : Cpu) : (tick a 0xcfb s).stack = s.stack := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h]

private theorem t_cfb_scratch (a : Call) (s : Cpu) : (tick a 0xcfb s).scratch = s.scratch := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h]

private theorem t_cfb_returned (a : Call) (s : Cpu) : (tick a 0xcfb s).returned = s.returned := by
  rw [t_cfb]; by_cases h : cfbCond s <;> simp [shrink, cfbState, h]

-- 0xd07
private def d07State (s : Cpu) : Cpu :=
  { pc := 0xd0a
    r := updateReg s.r .r8 (s.r .r14)
    flags := s.flags
    stack := s.stack
    scratch := s.scratch
    returned := s.returned
    ok := s.ok }

private theorem t_d07 (a : Call) (s : Cpu) : tick a 0xd07 s = d07State s := by
  rfl

private theorem t_d07_pc (a : Call) (s : Cpu) : (tick a 0xd07 s).pc = 0xd0a := by
  rw [t_d07]; rfl

private theorem t_d07_r8 (a : Call) (s : Cpu) : (tick a 0xd07 s).r .r8 = s.r .r14 := by
  rw [t_d07]; simp [d07State, updateReg]

private theorem t_d07_rsi (a : Call) (s : Cpu) : (tick a 0xd07 s).r .rsi = s.r .rsi := by
  rw [t_d07]; simp [d07State, updateReg, beq_iff_eq]

private theorem t_d07_rdi (a : Call) (s : Cpu) : (tick a 0xd07 s).r .rdi = s.r .rdi := by
  rw [t_d07]; simp [d07State, updateReg, beq_iff_eq]

private theorem t_d07_r14 (a : Call) (s : Cpu) : (tick a 0xd07 s).r .r14 = s.r .r14 := by
  rw [t_d07]; simp [d07State, updateReg, beq_iff_eq]

private theorem t_d07_ok (a : Call) (s : Cpu) : (tick a 0xd07 s).ok = s.ok := by
  rw [t_d07]; rfl

private theorem t_d07_stack (a : Call) (s : Cpu) : (tick a 0xd07 s).stack = s.stack := by
  rw [t_d07]; rfl

private theorem t_d07_scratch (a : Call) (s : Cpu) : (tick a 0xd07 s).scratch = s.scratch := by
  rw [t_d07]; rfl

private theorem t_d07_returned (a : Call) (s : Cpu) : (tick a 0xd07 s).returned = s.returned := by
  rw [t_d07]; rfl

private theorem t_d07_rsp (a : Call) (s : Cpu) : (tick a 0xd07 s).r .rsp = s.r .rsp := by
  rw [t_d07]; simp [d07State, updateReg, beq_iff_eq]

private theorem t_d07_rbp (a : Call) (s : Cpu) : (tick a 0xd07 s).r .rbp = s.r .rbp := by
  rw [t_d07]; simp [d07State, updateReg, beq_iff_eq]

-- 0xd0a
private theorem t_d0a_pc (a : Call) (s : Cpu) : (tick a 0xd0a s).pc = 0xd2e := by rfl
private theorem t_d0a_r10 (a : Call) (s : Cpu) :
    (tick a 0xd0a s).r .r10 =
      (loadHeap a s (s.slot 0x78 + (s.r .rdi <<< 4)) false).getD 0 &&& s.r .r8 := by rfl
private theorem t_d0a_r11 (a : Call) (s : Cpu) :
    (tick a 0xd0a s).r .r11 =
      (loadHeap a s ((s.slot 0x78 + (s.r .rdi <<< 4)) + 8) false).getD 0 &&& s.r .r8 := by rfl
private theorem t_d0a_ok (a : Call) (s : Cpu) :
    (tick a 0xd0a s).ok =
      (s.ok && (inFrame a s 0x78 && (s.stack (48+0x78)).isSome) &&
        (loadHeap a s (s.slot 0x78 + (s.r .rdi <<< 4)) false).isSome &&
        (inFrame a s 0x78 && (s.stack (48+0x78)).isSome) &&
        (loadHeap a s ((s.slot 0x78 + (s.r .rdi <<< 4)) + 8) false).isSome) := by rfl
private theorem t_d0a_rsi (a : Call) (s : Cpu) : (tick a 0xd0a s).r .rsi = s.r .rsi := by rfl
private theorem t_d0a_rdi (a : Call) (s : Cpu) : (tick a 0xd0a s).r .rdi = s.r .rdi := by rfl
private theorem t_d0a_r8 (a : Call) (s : Cpu) : (tick a 0xd0a s).r .r8 = s.r .r8 := by rfl
private theorem t_d0a_r14 (a : Call) (s : Cpu) : (tick a 0xd0a s).r .r14 = s.r .r14 := by rfl
private theorem t_d0a_rsp (a : Call) (s : Cpu) : (tick a 0xd0a s).r .rsp = s.r .rsp := by rfl
private theorem t_d0a_rbp (a : Call) (s : Cpu) : (tick a 0xd0a s).r .rbp = s.r .rbp := by rfl
private theorem t_d0a_stack (a : Call) (s : Cpu) : (tick a 0xd0a s).stack = s.stack := by rfl
private theorem t_d0a_scratch (a : Call) (s : Cpu) : (tick a 0xd0a s).scratch = s.scratch := by rfl
private theorem t_d0a_returned (a : Call) (s : Cpu) : (tick a 0xd0a s).returned = s.returned := by rfl

-- 0xd2e
private theorem t_d2e_pc (a : Call) (s : Cpu) : (tick a 0xd2e s).pc = 0xe24 := by rfl
private theorem t_d2e_ok (a : Call) (s : Cpu) : (tick a 0xd2e s).ok = s.ok := by rfl
private theorem t_d2e_returned (a : Call) (s : Cpu) : (tick a 0xd2e s).returned = s.returned := by rfl
private theorem t_d2e_scratch (a : Call) (s : Cpu) : (tick a 0xd2e s).scratch = s.scratch := by rfl
private theorem t_d2e_rsi (a : Call) (s : Cpu) :
    (tick a 0xd2e s).r .rsi = s.r .rsi + swar (s.r .r10) (s.r .r11) := reduce_effect a s
private theorem t_d2e_rdi (a : Call) (s : Cpu) : (tick a 0xd2e s).r .rdi = s.r .rdi := by rfl
private theorem t_d2e_r8 (a : Call) (s : Cpu) : (tick a 0xd2e s).r .r8 = s.r .r8 := by rfl
private theorem t_d2e_r14 (a : Call) (s : Cpu) : (tick a 0xd2e s).r .r14 = s.r .r14 := by rfl
private theorem t_d2e_rsp (a : Call) (s : Cpu) : (tick a 0xd2e s).r .rsp = s.r .rsp := by rfl
private theorem t_d2e_rbp (a : Call) (s : Cpu) : (tick a 0xd2e s).r .rbp = s.r .rbp := by rfl
private theorem t_d2e_stack8 (a : Call) (s : Cpu) : (tick a 0xd2e s).stack 8 = s.stack 8 := by rfl
private theorem t_d2e_stack16 (a : Call) (s : Cpu) : (tick a 0xd2e s).stack 16 = s.stack 16 := by rfl
private theorem t_d2e_stack24 (a : Call) (s : Cpu) : (tick a 0xd2e s).stack 24 = s.stack 24 := by rfl
private theorem t_d2e_stack32 (a : Call) (s : Cpu) : (tick a 0xd2e s).stack 32 = s.stack 32 := by rfl
private theorem t_d2e_stack40 (a : Call) (s : Cpu) : (tick a 0xd2e s).stack 40 = s.stack 40 := by rfl
private theorem t_d2e_stack48 (a : Call) (s : Cpu) : (tick a 0xd2e s).stack 48 = s.stack 48 := by rfl
private theorem t_d2e_stackdst (a : Call) (s : Cpu) :
    (tick a 0xd2e s).stack (48+0x78) = s.stack (48+0x78) := by rfl
private theorem t_d2e_stackprev (a : Call) (s : Cpu) :
    (tick a 0xd2e s).stack (48+0xd8) = s.stack (48+0xd8) := by rfl
private theorem t_d2e_stackn (a : Call) (s : Cpu) :
    (tick a 0xd2e s).stack (48+0xb8) = s.stack (48+0xb8) := by rfl
private theorem t_d2e_stackm (a : Call) (s : Cpu) :
    (tick a 0xd2e s).stack (48+0x98) = s.stack (48+0x98) := by rfl
private theorem t_d2e_stackwhole (a : Call) (s : Cpu) :
    (tick a 0xd2e s).stack (48+0xa8) = s.stack (48+0xa8) := by rfl
private theorem t_d2e_stackcount (a : Call) (s : Cpu) :
    (tick a 0xd2e s).stack (48+0xd0) = s.stack (48+0xd0) := by rfl

-- 0xe24
private def e24Raw (s : Cpu) : Cpu :=
  { s with pc := 0xceb, r := updateReg s.r .rdi (s.r .rdi + 1), flags := none }

private theorem t_e24 (a : Call) (s : Cpu) : tick a 0xe24 s = compact (e24Raw s) := by rfl
private theorem t_e24_pc (a : Call) (s : Cpu) : (tick a 0xe24 s).pc = 0xceb := by rfl
private theorem t_e24_ok (a : Call) (s : Cpu) : (tick a 0xe24 s).ok = s.ok := by rfl
private theorem t_e24_returned (a : Call) (s : Cpu) : (tick a 0xe24 s).returned = s.returned := by rfl
private theorem t_e24_scratch (a : Call) (s : Cpu) : (tick a 0xe24 s).scratch = s.scratch := by rfl
private theorem t_e24_stack (a : Call) (s : Cpu) {d : Nat} (ha : d % 8 = 0) (hb : d ≤ 272) :
    (tick a 0xe24 s).stack d = s.stack d := by
  rw [t_e24, compact_stack (e24Raw s) ha hb]
  rfl
private theorem t_e24_rdi (a : Call) (s : Cpu) : (tick a 0xe24 s).r .rdi = s.r .rdi + 1 := by
  rw [t_e24, compact_r]; simp [e24Raw, updateReg]
private theorem t_e24_rsi (a : Call) (s : Cpu) : (tick a 0xe24 s).r .rsi = s.r .rsi := by
  rw [t_e24, compact_r]; simp [e24Raw, updateReg, beq_iff_eq]
private theorem t_e24_r8 (a : Call) (s : Cpu) : (tick a 0xe24 s).r .r8 = s.r .r8 := by
  rw [t_e24, compact_r]; simp [e24Raw, updateReg, beq_iff_eq]
private theorem t_e24_r14 (a : Call) (s : Cpu) : (tick a 0xe24 s).r .r14 = s.r .r14 := by
  rw [t_e24, compact_r]; simp [e24Raw, updateReg, beq_iff_eq]
private theorem t_e24_rsp (a : Call) (s : Cpu) : (tick a 0xe24 s).r .rsp = s.r .rsp := by
  rw [t_e24, compact_r]; simp [e24Raw, updateReg, beq_iff_eq]
private theorem t_e24_rbp (a : Call) (s : Cpu) : (tick a 0xe24 s).r .rbp = s.r .rbp := by
  rw [t_e24, compact_r]; simp [e24Raw, updateReg, beq_iff_eq]

-- 0xe2c
private theorem t_e2c_pc (a : Call) (s : Cpu) : (tick a 0xe2c s).pc = 0xe33 := by rfl
private theorem t_e2c_ok (a : Call) (s : Cpu) :
    (tick a 0xe2c s).ok = (s.ok && inFrame a s 0xb0) := by rfl
private theorem t_e2c_score (a : Call) (s : Cpu) :
    (tick a 0xe2c s).stack (48+0xb0) = some (s.r .rsi) := by rfl
private theorem t_e2c_stack8 (a : Call) (s : Cpu) : (tick a 0xe2c s).stack 8 = s.stack 8 := by rfl
private theorem t_e2c_stack16 (a : Call) (s : Cpu) : (tick a 0xe2c s).stack 16 = s.stack 16 := by rfl
private theorem t_e2c_stack24 (a : Call) (s : Cpu) : (tick a 0xe2c s).stack 24 = s.stack 24 := by rfl
private theorem t_e2c_stack32 (a : Call) (s : Cpu) : (tick a 0xe2c s).stack 32 = s.stack 32 := by rfl
private theorem t_e2c_stack40 (a : Call) (s : Cpu) : (tick a 0xe2c s).stack 40 = s.stack 40 := by rfl
private theorem t_e2c_stack48 (a : Call) (s : Cpu) : (tick a 0xe2c s).stack 48 = s.stack 48 := by rfl
private theorem t_e2c_rsp (a : Call) (s : Cpu) : (tick a 0xe2c s).r .rsp = s.r .rsp := by rfl
private theorem t_e2c_rbp (a : Call) (s : Cpu) : (tick a 0xe2c s).r .rbp = s.r .rbp := by rfl
private theorem t_e2c_rsi (a : Call) (s : Cpu) : (tick a 0xe2c s).r .rsi = s.r .rsi := by rfl
private theorem t_e2c_returned (a : Call) (s : Cpu) : (tick a 0xe2c s).returned = s.returned := by rfl
private theorem t_e2c_scratch (a : Call) (s : Cpu) : (tick a 0xe2c s).scratch = s.scratch := by rfl

/-! ## Loop invariant -/

private structure Red (a : Call) (s : Cpu) (off : Nat) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - 272
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  dst : Has s 0x78 (a.base + w off)
  prev : Has s 0xd8 (w (a.m - 1))
  n : Has s 0xb8 (w a.n)
  m : Has s 0x98 (w a.m)
  whole : Has s 0xa8 (w (a.blocks - 1))
  count : Has s 0xd0 (w a.blocks)

private theorem Has.isSome {s : Cpu} {off : Nat} {v : W} (h : Has s off v) :
    (s.stack (48+off)).isSome = true := by
  unfold Has at h
  rw [h]; rfl

private theorem Has.of_stack {s t : Cpu} (hst : t.stack = s.stack) {off : Nat} {v : W}
    (h : Has s off v) : Has t off v := by
  unfold Has at *
  rw [hst]; exact h

private theorem Has.of_eq {s t : Cpu} {off : Nat} {v : W} (h : Has s off v)
    (e : t.stack (48+off) = s.stack (48+off)) : Has t off v := by
  unfold Has at *
  rw [e]; exact h

private theorem inFrame_of_red {a : Call} {s : Cpu} {off d : Nat} (h : Red a s off)
    (h8 : 8 ≤ d) (h224 : d ≤ 224) (hd : d % 8 = 0) : inFrame a s d = true := by
  unfold inFrame
  simp [h8, h224, hd]
  exact ⟨h.bp, h.sp⟩

private theorem Red.of_same {a : Call} {s t : Cpu} {off : Nat} (h : Red a s off)
    (hok : t.ok = true) (hlive : t.returned = none)
    (hsp : t.r .rsp = s.r .rsp) (hbp : t.r .rbp = s.r .rbp)
    (hstack : t.stack = s.stack) : Red a t off :=
  { ok := hok
    live := hlive
    sp := by rw [hsp, h.sp]
    bp := by rw [hbp, h.bp]
    bx := by rw [hstack]; exact h.bx
    r12 := by rw [hstack]; exact h.r12
    r13 := by rw [hstack]; exact h.r13
    r14 := by rw [hstack]; exact h.r14
    r15 := by rw [hstack]; exact h.r15
    rbp := by rw [hstack]; exact h.rbp
    dst := Has.of_stack hstack h.dst
    prev := Has.of_stack hstack h.prev
    n := Has.of_stack hstack h.n
    m := Has.of_stack hstack h.m
    whole := Has.of_stack hstack h.whole
    count := Has.of_stack hstack h.count }

private theorem Red.ceb {a : Call} {s : Cpu} {off : Nat} (h : Red a s off) :
    Red a (tick a 0xceb s) off := by
  have hf : inFrame a s 0xd0 = true := inFrame_of_red h (by decide) (by decide) (by decide)
  have hok : (tick a 0xceb s).ok = true := by
    rw [t_ceb_ok]
    simp [h.ok, hf, Has.isSome h.count]
  exact Red.of_same h hok (by rw [t_ceb_returned]; exact h.live)
    (t_ceb_rsp a s) (t_ceb_rbp a s) (t_ceb_stack a s)

private theorem Red.cfb {a : Call} {s : Cpu} {off : Nat} (h : Red a s off) :
    Red a (tick a 0xcfb s) off := by
  have hf : inFrame a s 0xa8 = true := inFrame_of_red h (by decide) (by decide) (by decide)
  have hok : (tick a 0xcfb s).ok = true := by
    rw [t_cfb_ok]
    simp [h.ok, hf, Has.isSome h.whole]
  exact Red.of_same h hok (by rw [t_cfb_returned]; exact h.live)
    (t_cfb_rsp a s) (t_cfb_rbp a s) (t_cfb_stack a s)

private theorem Red.d07 {a : Call} {s : Cpu} {off : Nat} (h : Red a s off) :
    Red a (tick a 0xd07 s) off := by
  refine Red.of_same h ?_ ?_ (t_d07_rsp a s) (t_d07_rbp a s) (t_d07_stack a s)
  · rw [t_d07_ok]; exact h.ok
  · rw [t_d07_returned]; exact h.live

private theorem Red.d0a {a : Call} {s : Cpu} {off : Nat} (h : Red a s off)
    (h1 : (loadHeap a s (s.slot 0x78 + (s.r .rdi <<< 4)) false).isSome = true)
    (h2 : (loadHeap a s ((s.slot 0x78 + (s.r .rdi <<< 4)) + 8) false).isSome = true) :
    Red a (tick a 0xd0a s) off := by
  have hf : inFrame a s 0x78 = true := inFrame_of_red h (by decide) (by decide) (by decide)
  have hok : (tick a 0xd0a s).ok = true := by
    rw [t_d0a_ok]
    rw [show (loadHeap a s (s.slot 0x78 + (s.r .rdi <<< 4)) false).isSome = true from h1]
    rw [show (loadHeap a s ((s.slot 0x78 + (s.r .rdi <<< 4)) + 8) false).isSome = true from h2]
    simp [h.ok, hf, Has.isSome h.dst]
  exact Red.of_same h hok (by rw [t_d0a_returned]; exact h.live)
    (t_d0a_rsp a s) (t_d0a_rbp a s) (t_d0a_stack a s)

private theorem Red.d2e {a : Call} {s : Cpu} {off : Nat} (h : Red a s off) :
    Red a (tick a 0xd2e s) off :=
  { ok := by rw [t_d2e_ok]; exact h.ok
    live := by rw [t_d2e_returned]; exact h.live
    sp := by rw [t_d2e_rsp, h.sp]
    bp := by rw [t_d2e_rbp, h.bp]
    bx := by rw [t_d2e_stack8]; exact h.bx
    r12 := by rw [t_d2e_stack16]; exact h.r12
    r13 := by rw [t_d2e_stack24]; exact h.r13
    r14 := by rw [t_d2e_stack32]; exact h.r14
    r15 := by rw [t_d2e_stack40]; exact h.r15
    rbp := by rw [t_d2e_stack48]; exact h.rbp
    dst := Has.of_eq h.dst (t_d2e_stackdst a s)
    prev := Has.of_eq h.prev (t_d2e_stackprev a s)
    n := Has.of_eq h.n (t_d2e_stackn a s)
    m := Has.of_eq h.m (t_d2e_stackm a s)
    whole := Has.of_eq h.whole (t_d2e_stackwhole a s)
    count := Has.of_eq h.count (t_d2e_stackcount a s) }

private theorem Red.e24 {a : Call} {s : Cpu} {off : Nat} (h : Red a s off) :
    Red a (tick a 0xe24 s) off :=
  { ok := by rw [t_e24_ok]; exact h.ok
    live := by rw [t_e24_returned]; exact h.live
    sp := by rw [t_e24_rsp, h.sp]
    bp := by rw [t_e24_rbp, h.bp]
    bx := by rw [t_e24_stack (a := a) (s := s) (d := 8) (by decide) (by decide)]; exact h.bx
    r12 := by rw [t_e24_stack (a := a) (s := s) (d := 16) (by decide) (by decide)]; exact h.r12
    r13 := by rw [t_e24_stack (a := a) (s := s) (d := 24) (by decide) (by decide)]; exact h.r13
    r14 := by rw [t_e24_stack (a := a) (s := s) (d := 32) (by decide) (by decide)]; exact h.r14
    r15 := by rw [t_e24_stack (a := a) (s := s) (d := 40) (by decide) (by decide)]; exact h.r15
    rbp := by rw [t_e24_stack (a := a) (s := s) (d := 48) (by decide) (by decide)]; exact h.rbp
    dst := Has.of_eq h.dst (t_e24_stack (a := a) (s := s) (d := 48+0x78) (by decide) (by decide))
    prev := Has.of_eq h.prev (t_e24_stack (a := a) (s := s) (d := 48+0xd8) (by decide) (by decide))
    n := Has.of_eq h.n (t_e24_stack (a := a) (s := s) (d := 48+0xb8) (by decide) (by decide))
    m := Has.of_eq h.m (t_e24_stack (a := a) (s := s) (d := 48+0x98) (by decide) (by decide))
    whole := Has.of_eq h.whole (t_e24_stack (a := a) (s := s) (d := 48+0xa8) (by decide) (by decide))
    count := Has.of_eq h.count (t_e24_stack (a := a) (s := s) (d := 48+0xd0) (by decide) (by decide)) }


/-! ## Structural facts about stored rows and columns -/

private theorem Stored.head {a : Call} {buf : Buf} {off : Nat} {r : Chunk} {rs : List Chunk}
    (h : Stored a buf off (r :: rs)) : Span a buf off r.v :=
  h 0 r (by simp)

private theorem Stored.tail {a : Call} {buf : Buf} {off : Nat} {r : Chunk} {rs : List Chunk}
    (h : Stored a buf off (r :: rs)) : Stored a buf (off + 16) rs := by
  intro j r' hj
  have hs := h (j+1) r' (by simpa using hj)
  rwa [show off + 16 * (j+1) = (off+16) + 16*j by omega] at hs

private theorem Stored.cast {a : Call} {buf buf' : Buf} {off : Nat} {rs : List Chunk}
    (h : Stored a buf off rs) (he : buf' = buf) : Stored a buf' off rs := by
  rw [he]; exact h

private def ShapeFrom (a : Call) (d : Nat) (rs : List Chunk) : Prop :=
  d + rs.length = a.blocks ∧ ∀ j r, rs[j]? = some r → r.x = a.column (d+j)

private theorem shapeFrom_zero {a : Call} {rs : List Chunk} (h : Shape a rs) :
    ShapeFrom a 0 rs := by
  obtain ⟨hlen, hcol⟩ := h
  constructor
  · simpa using hlen
  · intro j r hj
    simpa using hcol j r hj

private theorem ShapeFrom.head {a : Call} {d : Nat} {r : Chunk} {rs : List Chunk}
    (h : ShapeFrom a d (r :: rs)) : r.x = a.column d := by
  have := h.2 0 r (by simp)
  simpa using this

private theorem ShapeFrom.tail {a : Call} {d : Nat} {r : Chunk} {rs : List Chunk}
    (h : ShapeFrom a d (r :: rs)) : ShapeFrom a (d+1) rs := by
  obtain ⟨hlen, hcol⟩ := h
  constructor
  · simp only [List.length_cons] at hlen; omega
  · intro j r' hj
    have hc := hcol (j+1) r' (by simpa using hj)
    rwa [show d + (j+1) = (d+1) + j by omega] at hc

private theorem column_length {a : Call} (hx : a.x.length = a.m) (j : Nat) :
    (a.column j).length = min 64 (a.m - 64*j) := by
  unfold Call.column
  rw [List.length_take, List.length_drop, hx]

private theorem column_length64 {a : Call} (hx : a.x.length = a.m) (hm : 0 < a.m)
    (j : Nat) (hj : j < a.blocks - 1) : (a.column j).length = 64 := by
  rw [column_length hx]
  have h1 : 64 * (j+1) ≤ 64 * (a.blocks - 1) := Nat.mul_le_mul_left 64 (by omega)
  have h2 := blocks_split hm
  exact Nat.min_eq_left (by omega)

private theorem column_length_le {a : Call} (hx : a.x.length = a.m) (j : Nat) :
    (a.column j).length ≤ 64 := by
  rw [column_length hx]; exact Nat.min_le_left _ _

/-! ## Address arithmetic -/

private theorem addr_shift {a : Call} {s : Cpu} {off k : Nat}
    (hslot : s.slot 0x78 = a.base + w off) (hrdi : s.r .rdi = w k) (hk : 16*k < 2^64) :
    s.slot 0x78 + (s.r .rdi <<< 4) = a.base + w (off + 16*k) := by
  rw [hslot, hrdi, w_shl4 hk, BitVec.add_assoc, w_add]

private theorem addr_shift8 {a : Call} {s : Cpu} {off k : Nat}
    (hslot : s.slot 0x78 = a.base + w off) (hrdi : s.r .rdi = w k) (hk : 16*k < 2^64) :
    (s.slot 0x78 + (s.r .rdi <<< 4)) + 8 = a.base + w (off + 16*k + 8) := by
  rw [addr_shift hslot hrdi hk, show (8 : W) = w 8 from rfl, BitVec.add_assoc, w_add]

/-! ## Advance, steps and seek -/

private theorem advance_none {a : Call} {s t : Cpu} (h : advance a s = some t) :
    s.returned = none := by
  simp only [advance] at h
  split at h
  · rename_i e
    obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨_, hret⟩ := Bool.and_eq_true_iff.mp h1
    exact Option.isNone_iff_eq_none.mp hret
  · cases h

private theorem advance_of {a : Call} {s : Cpu} {pc : Nat} (hpc : s.pc = pc)
    (hok : s.ok = true) (hlive : s.returned = none)
    (ht : (tick a pc s).ok = true) : advance a s = some (tick a pc s) := by
  simp only [advance, hpc]
  have hlive' : s.returned.isNone = true := by rw [hlive]; rfl
  simp [hok, hlive', ht]

private inductive Steps (a : Call) : Nat → Cpu → Cpu → Prop where
  | zero (s) : Steps a 0 s s
  | step {n : Nat} {s t u : Cpu} : advance a s = some t → Steps a n t u → Steps a (n+1) s u

private theorem Steps.cat {a : Call} {n m : Nat} {s t u : Cpu}
    (h1 : Steps a n s t) (h2 : Steps a m t u) : Steps a (n+m) s u := by
  induction h1 generalizing u with
  | zero s => simpa using h2
  | step adv _ ih =>
    have h' := Steps.step adv (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

private theorem runMachine_of_steps {a : Call} {n : Nat} {s t : Cpu}
    (h : Steps a n s t) (done : t.returned.isSome = true) :
    ∀ m, n ≤ m → runMachine a m s = some t := by
  induction h with
  | zero s =>
    intro m _
    cases m with
    | zero => simp [runMachine, done]
    | succ m => simp [runMachine, done]
  | @step k s u t adv rest ih =>
    intro m hm
    have hlive := advance_none adv
    cases m with
    | zero => omega
    | succ m =>
      have hm' : k ≤ m := by omega
      simp only [runMachine, hlive]
      rw [adv]
      exact ih done m hm'

private theorem seek_stop {a : Call} {stop : Nat → Bool} {k : Nat} {s : Cpu}
    (h : stop s.pc = true) : seek a stop (k+1) s = some s := by
  simp only [seek, h, ↓reduceIte]

private theorem seek_step {a : Call} {stop : Nat → Bool} {k : Nat} {s t u : Cpu}
    (h : stop s.pc = false) (adv : advance a s = some t)
    (rest : seek a stop k t = some u) : seek a stop (k+1) s = some u := by
  simp only [seek, h, Bool.false_eq_true, ↓reduceIte, adv, Option.bind_some, rest]

private theorem seek_mono {a : Call} {stop : Nat → Bool} :
    ∀ {k l : Nat} {s t : Cpu}, seek a stop k s = some t → k ≤ l → seek a stop l s = some t
  | 0, l, s, t, h, _ => by simp only [seek] at h; cases h
  | k+1, l, s, t, h, kl => by
      simp only [seek] at h
      split at h
      · rename_i hs
        have hst : s = t := by simpa using h
        subst hst
        cases l with
        | zero => omega
        | succ l' => simp only [seek, hs, ↓reduceIte]
      · rename_i hs
        obtain ⟨u, adv, rest⟩ := Option.bind_eq_some_iff.mp h
        cases l with
        | zero => omega
        | succ l' =>
          have kl' : k ≤ l' := by omega
          have rest' := seek_mono rest kl'
          simp only [seek, hs, Bool.false_eq_true, ↓reduceIte, adv, Option.bind_some, rest']

private theorem event_caa : event 0xcaa = false := by rfl
private theorem event_ceb : event 0xceb = false := by rfl
private theorem event_cfb : event 0xcfb = false := by rfl
private theorem event_d07 : event 0xd07 = false := by rfl
private theorem event_d0a : event 0xd0a = false := by rfl
private theorem event_e24 : event 0xe24 = false := by rfl
private theorem event_d2e : event 0xd2e = true := by rfl
private theorem event_e2c : event 0xe2c = true := by rfl

/-! ## The d0a visit -/

private theorem d0a_visit (laws : MemoryRules) {a : Call} (hv : a.valid = true) (hm : 0 < a.m)
    {s : Cpu} {off k : Nat} {r : Chunk} {rest : List Chunk} {acc : W}
    (hred : Red a s off) (hstored : Stored a s.scratch (off + 16*k) (r :: rest))
    (hpc : s.pc = 0xd0a) (hrdi : s.r .rdi = w k) (hrsi : s.r .rsi = acc)
    (hk : k < a.blocks)
    (hmask : s.r .r8 = keep r.x.length ∨ (s.r .r8 = BitVec.allOnes 64 ∧ r.x.length = 64)) :
    ∃ u t, seek a event 2 s = some u ∧ u.pc = 0xd2e ∧ u.r .rsi = acc ∧
      u.r .r10 = (trim r.x.length r.v).lo ∧ u.r .r11 = (trim r.x.length r.v).hi ∧
      advance a u = some t ∧ Red a t off ∧
      Stored a t.scratch (off + 16*(k+1)) rest ∧
      t.r .rsi = acc + swar (trim r.x.length r.v).lo (trim r.x.length r.v).hi ∧
      t.r .rdi = w k ∧ t.r .r8 = s.r .r8 ∧ t.r .r14 = s.r .r14 ∧
      t.pc = 0xe24 ∧ t.scratch = s.scratch ∧ Steps a 2 s t := by
  have hext := laws.extent hv
  obtain ⟨hxlen, hylen, hmn, hnbound⟩ := hext
  have hk64 : k < 2^64 := by have := blocks_le hm; omega
  have hk16 : 16*k < 2^64 := by have := blocks_le hm; omega
  have hslot : s.slot 0x78 = a.base + w off := hred.dst.val
  have hspan := Stored.head hstored
  obtain ⟨hspace, hlo, hhi⟩ := hspan
  have hspace1 : off + 16*k < a.space := by omega
  have hspace2 : off + 16*k + 8 < a.space := by omega
  have haddr1 := addr_shift (a := a) hslot hrdi hk16
  have haddr2 := addr_shift8 (a := a) hslot hrdi hk16
  have hsome1 : loadHeap a s (s.slot 0x78 + (s.r .rdi <<< 4)) false = some r.v.lo := by
    rw [haddr1, laws.read (a := a) hv s (i := off + 16*k) hspace1 false]
    exact hlo
  have hsome2 : loadHeap a s ((s.slot 0x78 + (s.r .rdi <<< 4)) + 8) false = some r.v.hi := by
    rw [haddr2, laws.read (a := a) hv s (i := off + 16*k + 8) hspace2 false]
    exact hhi
  have hin : inFrame a s 0x78 = true :=
    inFrame_of_red hred (d := 0x78) (by decide) (by decide) (by decide)
  have hd0a_ok : (tick a 0xd0a s).ok = true := by
    rw [t_d0a_ok]
    rw [show (loadHeap a s (s.slot 0x78 + (s.r .rdi <<< 4)) false).isSome = true by rw [hsome1]; rfl]
    rw [show (loadHeap a s ((s.slot 0x78 + (s.r .rdi <<< 4)) + 8) false).isSome = true by rw [hsome2]; rfl]
    simp [hred.ok, hin, Has.isSome hred.dst]
  have hadv0 : advance a s = some (tick a 0xd0a s) := advance_of hpc hred.ok hred.live hd0a_ok
  have hstop0 : event s.pc = false := by rw [hpc]; exact event_d0a
  have hstop1 : event (tick a 0xd0a s).pc = true := by rw [t_d0a_pc]; exact event_d2e
  have hseek2 : seek a event 2 s = some (tick a 0xd0a s) :=
    seek_step (k := 1) hstop0 hadv0 (seek_stop (k := 0) hstop1)
  have hu_pc : (tick a 0xd0a s).pc = 0xd2e := t_d0a_pc a s
  have hu_rsi : (tick a 0xd0a s).r .rsi = acc := by rw [t_d0a_rsi, hrsi]
  have hu10 : (tick a 0xd0a s).r .r10 = (trim r.x.length r.v).lo := by
    rw [t_d0a_r10, hsome1]
    cases hmask with
    | inl hm => rw [hm]; rfl
    | inr hm =>
      obtain ⟨hm, hlen⟩ := hm
      rw [hm, hlen, trim_64, BitVec.and_allOnes]
      rfl
  have hu11 : (tick a 0xd0a s).r .r11 = (trim r.x.length r.v).hi := by
    rw [t_d0a_r11, hsome2]
    cases hmask with
    | inl hm => rw [hm]; rfl
    | inr hm =>
      obtain ⟨hm, hlen⟩ := hm
      rw [hm, hlen, trim_64, BitVec.and_allOnes]
      rfl
  have hulive : (tick a 0xd0a s).returned = none := by rw [t_d0a_returned]; exact hred.live
  have hutok : (tick a 0xd2e (tick a 0xd0a s)).ok = true := by rw [t_d2e_ok]; exact hd0a_ok
  have hadv1 : advance a (tick a 0xd0a s) = some (tick a 0xd2e (tick a 0xd0a s)) :=
    advance_of hu_pc hd0a_ok hulive hutok
  have hred1 : Red a (tick a 0xd0a s) off := by
    apply Red.d0a hred
    · rw [hsome1]; rfl
    · rw [hsome2]; rfl
  have hred2 : Red a (tick a 0xd2e (tick a 0xd0a s)) off := Red.d2e hred1
  have hscratch1 : (tick a 0xd2e (tick a 0xd0a s)).scratch = s.scratch := by
    rw [t_d2e_scratch, t_d0a_scratch]
  have hstored1 : Stored a (tick a 0xd2e (tick a 0xd0a s)).scratch (off + 16*(k+1)) rest := by
    rw [hscratch1]
    have htail := Stored.tail hstored
    rwa [show off + 16*k + 16 = off + 16*(k+1) by omega] at htail
  have ht_rsi : (tick a 0xd2e (tick a 0xd0a s)).r .rsi =
      acc + swar (trim r.x.length r.v).lo (trim r.x.length r.v).hi := by
    rw [t_d2e_rsi, t_d0a_rsi, hrsi, hu10, hu11]
  have ht_rdi : (tick a 0xd2e (tick a 0xd0a s)).r .rdi = w k := by
    rw [t_d2e_rdi, t_d0a_rdi, hrdi]
  have ht_r8 : (tick a 0xd2e (tick a 0xd0a s)).r .r8 = s.r .r8 := by
    rw [t_d2e_r8, t_d0a_r8]
  have ht_r14 : (tick a 0xd2e (tick a 0xd0a s)).r .r14 = s.r .r14 := by
    rw [t_d2e_r14, t_d0a_r14]
  have ht_pc : (tick a 0xd2e (tick a 0xd0a s)).pc = 0xe24 := t_d2e_pc a (tick a 0xd0a s)
  have hsteps1 : Steps a 1 s (tick a 0xd0a s) := Steps.step hadv0 (Steps.zero _)
  have hsteps2 : Steps a 1 (tick a 0xd0a s) (tick a 0xd2e (tick a 0xd0a s)) :=
    Steps.step hadv1 (Steps.zero _)
  have hsteps : Steps a 2 s (tick a 0xd2e (tick a 0xd0a s)) := by
    have := Steps.cat hsteps1 hsteps2
    simpa using this
  exact ⟨_, _, hseek2, hu_pc, hu_rsi, hu10, hu11, hadv1, hred2, hstored1, ht_rsi, ht_rdi,
    ht_r8, ht_r14, ht_pc, hscratch1, hsteps⟩

/-! ## Total-checker reductions -/

private theorem total_cons_eq {a : Call} {f : Nat} {acc : W} {s : Cpu} {r : Chunk} {rest : List Chunk}
    {u t q : Cpu} (hseek : seek a event f s = some u) (hpc : u.pc = 0xd2e)
    (hlen : r.x.length ≤ 64) (hrsi : u.r .rsi = acc)
    (hlo : u.r .r10 = (trim r.x.length r.v).lo)
    (hhi : u.r .r11 = (trim r.x.length r.v).hi)
    (hadv : advance a u = some t)
    (hnext : total a f rest (t.r .rsi) t = some q) :
    total a f (r :: rest) acc s = some q := by
  have h1 : (u.pc == 0xd2e) = true := beq_iff_eq.mpr hpc
  have h2 : decide (r.x.length ≤ 64) = true := decide_eq_true_eq.mpr hlen
  have h3 : (u.r .rsi == acc) = true := beq_iff_eq.mpr hrsi
  have h4 : (u.r .r10 == (trim r.x.length r.v).lo) = true := beq_iff_eq.mpr hlo
  have h5 : (u.r .r11 == (trim r.x.length r.v).hi) = true := beq_iff_eq.mpr hhi
  rw [total]
  simp only [hseek, Option.bind_eq_bind, Option.bind_some]
  split
  · simp only [hadv, Option.bind_some]
    exact hnext
  · rename_i hc
    simp [h1, h2, h3, h4, h5] at hc

private theorem total_nil_eq {a : Call} {f : Nat} {acc : W} {s u q : Cpu}
    (hseek : seek a event f s = some u) (hrsi : u.r .rsi = acc)
    (hfin : finish a u 0xe2c = some q) :
    total a f [] acc s = some q := by
  rw [total]
  simp only [hseek, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left (beq_iff_eq.mpr hrsi)]
  exact hfin

private theorem finish_eq {a : Call} {u t3 t : Cpu}
    (hpc : u.pc = 0xe2c) (hadv1 : advance a u = some t3) (hpc3 : t3.pc = 0xe33)
    (hadv2 : advance a t3 = some t) : finish a u 0xe2c = some t := by
  unfold finish
  rw [ite_eq_left (beq_iff_eq.mpr hpc)]
  rw [hadv1]
  change (Option.bind (some t3) (fun t => if (t.pc == 0xe33) = true then advance a t else none)) = some t
  rw [Option.bind_some]
  rw [hpc3]
  exact hadv2

private theorem restored_live {a : Call} {t : Cpu} (h : restored a t = true) :
    t.returned.isSome = true := by
  unfold restored at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hret⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [hret]; rfl

/-! ## The second ceb visit -/

private structure Ceb (a : Call) (s : Cpu) (off k : Nat) (rs : List Chunk) (acc : W) : Prop where
  red : Red a s off
  stored : Stored a s.scratch (off + 16*k) rs
  pc : s.pc = 0xceb
  rdi : s.r .rdi = w k
  rsi : s.r .rsi = acc
  r8 : s.r .r8 = BitVec.allOnes 64
  r14 : s.r .r14 = keep (a.column (a.blocks-1)).length
  count : k + rs.length = a.blocks
  shape : ShapeFrom a k rs

private theorem ceb_visit (laws : MemoryRules) {a : Call} (hv : a.valid = true) (hm : 0 < a.m)
    {s : Cpu} {off k : Nat} {r : Chunk} {rest : List Chunk} {acc : W}
    (h : Ceb a s off k (r :: rest) acc) :
    ∃ (u t : Cpu) (n : Nat),
      seek a event 5 s = some u ∧ u.pc = 0xd2e ∧
      u.r .rsi = acc ∧
      u.r .r10 = (trim r.x.length r.v).lo ∧
      u.r .r11 = (trim r.x.length r.v).hi ∧
      advance a u = some t ∧ Red a t off ∧
      Stored a t.scratch (off + 16*(k+1)) rest ∧
      t.r .rsi = acc + swar (trim r.x.length r.v).lo (trim r.x.length r.v).hi ∧
      t.r .rdi = w k ∧
      (rest ≠ [] → t.r .r8 = BitVec.allOnes 64) ∧
      t.r .r14 = keep (a.column (a.blocks-1)).length ∧
      t.pc = 0xe24 ∧ n ≤ 5 ∧ Steps a n s t := by
  have hext := laws.extent hv
  obtain ⟨hxlen, hylen, hmn, hnbound⟩ := hext
  have hm64 : a.m < 2^64 := by omega
  have hblocks64 : a.blocks < 2^64 := by have := blocks_le hm; omega
  have hk : k < a.blocks := by
    have := h.count; simp only [List.length_cons] at this; omega
  have hk64 : k < 2^64 := by have := blocks_le hm; omega
  have hf0 : inFrame a s 0xd0 = true :=
    inFrame_of_red h.red (d := 0xd0) (by decide) (by decide) (by decide)
  have hcond1 : cebCond s = false := by
    rw [cebCond_eq, h.red.count.val, h.rdi]
    have hb : (w a.blocks).toNat = a.blocks := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblocks64]
    have hk' : (w k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    rw [hb, hk', decide_eq_false_iff_not]
    omega
  let t1 := tick a 0xceb s
  have ht1def : t1 = tick a 0xceb s := rfl
  have ht1pc : t1.pc = 0xcfb := by rw [ht1def, t_ceb_pc, hcond1]; simp
  have ht1ok : t1.ok = true := by
    rw [ht1def, t_ceb_ok]
    simp [h.red.ok, hf0, Has.isSome h.red.count]
  have hadv1 : advance a s = some t1 := by
    rw [ht1def]; exact advance_of h.pc h.red.ok h.red.live ht1ok
  have ht1live : t1.returned = none := by rw [ht1def, t_ceb_returned]; exact h.red.live
  have ht1rdi : t1.r .rdi = w k := by rw [ht1def, t_ceb_rdi, h.rdi]
  have ht1rsi : t1.r .rsi = acc := by rw [ht1def, t_ceb_rsi, h.rsi]
  have ht1r8 : t1.r .r8 = BitVec.allOnes 64 := by rw [ht1def, t_ceb_r8, h.r8]
  have ht1r14 : t1.r .r14 = keep (a.column (a.blocks-1)).length := by
    rw [ht1def, t_ceb_r14, h.r14]
  have ht1red : Red a t1 off := by rw [ht1def]; exact Red.ceb h.red
  have ht1stored : Stored a t1.scratch (off + 16*k) (r :: rest) := by
    rw [ht1def, t_ceb_scratch]; exact h.stored
  have hshape1 : 1 + rest.length = a.blocks - k := by
    have := h.count; simp only [List.length_cons] at this; omega
  cases rest with
  | nil =>
    let t2 := tick a 0xcfb t1
    have ht2def : t2 = tick a 0xcfb t1 := rfl
    have hk_eq : k = a.blocks - 1 := by
      have := h.count; simp only [List.length_cons, List.length_nil] at this; omega
    have ht2cond : cfbCond t1 = false := by
      rw [cfbCond_eq, ht1rdi, ht1red.whole.val]
      have hb : (w (a.blocks-1)).toNat = a.blocks-1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hk' : (w k).toNat = k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      rw [hb, hk', hk_eq]
      simp
    have ht2pc : t2.pc = 0xd07 := by rw [ht2def, t_cfb_pc, ht2cond]; simp
    have hf8 : inFrame a t1 0xa8 = true :=
      inFrame_of_red ht1red (d := 0xa8) (by decide) (by decide) (by decide)
    have ht2ok : t2.ok = true := by
      rw [ht2def, t_cfb_ok]
      simp [ht1ok, hf8, Has.isSome ht1red.whole]
    have hadv2 : advance a t1 = some t2 := by
      rw [ht2def]; exact advance_of ht1pc ht1ok ht1live ht2ok
    have ht2live : t2.returned = none := by rw [ht2def, t_cfb_returned]; exact ht1live
    have ht2rdi : t2.r .rdi = w k := by rw [ht2def, t_cfb_rdi, ht1rdi]
    have ht2rsi : t2.r .rsi = acc := by rw [ht2def, t_cfb_rsi, ht1rsi]
    have ht2r8 : t2.r .r8 = BitVec.allOnes 64 := by rw [ht2def, t_cfb_r8, ht1r8]
    have ht2r14 : t2.r .r14 = keep (a.column (a.blocks-1)).length := by
      rw [ht2def, t_cfb_r14, ht1r14]
    have ht2red : Red a t2 off := by rw [ht2def]; exact Red.cfb ht1red
    have ht2scratch : t2.scratch = s.scratch := by
      rw [ht2def, t_cfb_scratch, ht1def, t_ceb_scratch]
    have ht2stored : Stored a t2.scratch (off + 16*k) [r] := by
      rw [ht2scratch]; exact h.stored
    let t3 := tick a 0xd07 t2
    have ht3def : t3 = tick a 0xd07 t2 := rfl
    have ht3pc : t3.pc = 0xd0a := by rw [ht3def]; exact t_d07_pc a t2
    have ht3ok : t3.ok = true := by rw [ht3def, t_d07_ok]; exact ht2ok
    have hadv3 : advance a t2 = some t3 := by
      rw [ht3def]; exact advance_of ht2pc ht2ok ht2live ht3ok
    have ht3r8 : t3.r .r8 = keep (a.column (a.blocks-1)).length := by
      rw [ht3def, t_d07_r8, ht2r14]
    have ht3r14 : t3.r .r14 = keep (a.column (a.blocks-1)).length := by
      rw [ht3def, t_d07_r14, ht2r14]
    have ht3rdi : t3.r .rdi = w k := by rw [ht3def, t_d07_rdi, ht2rdi]
    have ht3rsi : t3.r .rsi = acc := by rw [ht3def, t_d07_rsi, ht2rsi]
    have ht3red : Red a t3 off := by rw [ht3def]; exact Red.d07 ht2red
    have ht3stored : Stored a t3.scratch (off + 16*k) [r] := by
      rw [ht3def, t_d07_scratch]; exact ht2stored
    have hhead : r.x = a.column k := ShapeFrom.head h.shape
    have hmask : t3.r .r8 = keep r.x.length := by
      rw [ht3r8, hhead, hk_eq]
    obtain ⟨u, t, hseek, hupc, hursi, hu10, hu11, hadv, hredt, hstoredt, htrsi, htrdi,
      htr8, htr14, htpc, hscratcht, hsteps⟩ :=
      d0a_visit laws hv hm ht3red ht3stored ht3pc ht3rdi ht3rsi hk (Or.inl hmask)
    have hs3 : seek a event 3 t2 = some u :=
      seek_step (k := 2) (by rw [ht2pc]; exact event_d07) hadv3 hseek
    have hs2 : seek a event 4 t1 = some u :=
      seek_step (k := 3) (by rw [ht1pc]; exact event_cfb) hadv2 hs3
    have hs1 : seek a event 5 s = some u :=
      seek_step (k := 4) (by rw [h.pc]; exact event_ceb) hadv1 hs2
    have hp1 : Steps a 1 s t1 := Steps.step hadv1 (Steps.zero _)
    have hp2 : Steps a 1 t1 t2 := Steps.step hadv2 (Steps.zero _)
    have hp3 : Steps a 1 t2 t3 := Steps.step hadv3 (Steps.zero _)
    have hp4 : Steps a 5 s t := by
      have a1 := Steps.cat hp1 hp2
      have a2 := Steps.cat a1 hp3
      have a3 := Steps.cat a2 hsteps
      simpa using a3
    exact ⟨u, t, 5, hs1, hupc, hursi, hu10, hu11, hadv, hredt, hstoredt, htrsi, htrdi,
      (fun hne => (hne rfl).elim), (by rw [htr14, ht3r14]), htpc, by decide, hp4⟩
  | cons r' rest' =>
    let t2 := tick a 0xcfb t1
    have ht2def : t2 = tick a 0xcfb t1 := rfl
    have hk_lt : k < a.blocks - 1 := by
      have := h.count; simp only [List.length_cons] at this; omega
    have ht2cond : cfbCond t1 = true := by
      rw [cfbCond_eq, ht1rdi, ht1red.whole.val]
      have hb : (w (a.blocks-1)).toNat = a.blocks-1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hk' : (w k).toNat = k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      rw [hb, hk', decide_eq_true_eq]
      omega
    have ht2pc : t2.pc = 0xd0a := by rw [ht2def, t_cfb_pc, ht2cond]; simp
    have hf8 : inFrame a t1 0xa8 = true :=
      inFrame_of_red ht1red (d := 0xa8) (by decide) (by decide) (by decide)
    have ht2ok : t2.ok = true := by
      rw [ht2def, t_cfb_ok]
      simp [ht1ok, hf8, Has.isSome ht1red.whole]
    have hadv2 : advance a t1 = some t2 := by
      rw [ht2def]; exact advance_of ht1pc ht1ok ht1live ht2ok
    have ht2rdi : t2.r .rdi = w k := by rw [ht2def, t_cfb_rdi, ht1rdi]
    have ht2rsi : t2.r .rsi = acc := by rw [ht2def, t_cfb_rsi, ht1rsi]
    have ht2r8 : t2.r .r8 = BitVec.allOnes 64 := by rw [ht2def, t_cfb_r8, ht1r8]
    have ht2r14 : t2.r .r14 = keep (a.column (a.blocks-1)).length := by
      rw [ht2def, t_cfb_r14, ht1r14]
    have ht2red : Red a t2 off := by rw [ht2def]; exact Red.cfb ht1red
    have ht2scratch : t2.scratch = s.scratch := by
      rw [ht2def, t_cfb_scratch, ht1def, t_ceb_scratch]
    have ht2stored : Stored a t2.scratch (off + 16*k) (r :: r' :: rest') := by
      rw [ht2scratch]; exact h.stored
    have hhead : r.x = a.column k := ShapeFrom.head h.shape
    have hlen : r.x.length = 64 := by
      rw [hhead]; exact column_length64 hxlen hm k hk_lt
    obtain ⟨u, t, hseek, hupc, hursi, hu10, hu11, hadv, hredt, hstoredt, htrsi, htrdi,
      htr8, htr14, htpc, hscratcht, hsteps⟩ :=
      d0a_visit laws hv hm ht2red ht2stored ht2pc ht2rdi ht2rsi hk (Or.inr ⟨ht2r8, hlen⟩)
    have hs2 : seek a event 3 t1 = some u :=
      seek_step (k := 2) (by rw [ht1pc]; exact event_cfb) hadv2 hseek
    have hs1 : seek a event 4 s = some u :=
      seek_step (k := 3) (by rw [h.pc]; exact event_ceb) hadv1 hs2
    have hs5 : seek a event 5 s = some u := seek_mono hs1 (by decide)
    have hp1 : Steps a 1 s t1 := Steps.step hadv1 (Steps.zero _)
    have hp2 : Steps a 1 t1 t2 := Steps.step hadv2 (Steps.zero _)
    have hp4 : Steps a 4 s t := by
      have a1 := Steps.cat hp1 hp2
      have a2 := Steps.cat a1 hsteps
      simpa using a2
    exact ⟨u, t, 4, hs5, hupc, hursi, hu10, hu11, hadv, hredt, hstoredt, htrsi, htrdi,
      (fun _ => by rw [htr8, ht2r8]), (by rw [htr14, ht2r14]), htpc, by decide, hp4⟩

/-! ## The reduction loop -/

private structure LoopInv (a : Call) (s : Cpu) (off k : Nat) (rs : List Chunk) (acc : W) : Prop where
  red : Red a s off
  stored : Stored a s.scratch (off + 16*k) rs
  pc : s.pc = 0xe24
  kpos : 1 ≤ k
  rdi : s.r .rdi = w (k - 1)
  rsi : s.r .rsi = acc
  r8 : rs ≠ [] → s.r .r8 = BitVec.allOnes 64
  r14 : s.r .r14 = keep (a.column (a.blocks-1)).length
  count : k + rs.length = a.blocks
  shape : ShapeFrom a k rs

private theorem loop_total (laws : MemoryRules) {a : Call} (hv : a.valid = true) (hm : 0 < a.m)
    (exit : ExitLaw a) (f : Nat) (hf : 16 ≤ f) :
    ∀ (rs : List Chunk) (off k : Nat) (acc : W) (s : Cpu), LoopInv a s off k rs acc →
      ∃ t, total a f rs acc s = some t ∧ restored a t = true ∧
        ∃ n, n ≤ 6 * rs.length + 4 ∧ Steps a n s t := by
  intro rs
  induction rs with
  | nil =>
    intro off k acc s h
    have hext := laws.extent hv
    obtain ⟨hxlen, hylen, hmn, hnbound⟩ := hext
    have hblocks64 : a.blocks < 2^64 := by have := blocks_le hm; omega
    have hk_eq : k = a.blocks := by simpa using h.count
    have hk64 : k < 2^64 := by omega
    let t1 := tick a 0xe24 s
    have ht1def : t1 = tick a 0xe24 s := rfl
    have ht1pc : t1.pc = 0xceb := by rw [ht1def]; exact t_e24_pc a s
    have ht1ok : t1.ok = true := by rw [ht1def, t_e24_ok]; exact h.red.ok
    have ht1live : t1.returned = none := by rw [ht1def, t_e24_returned]; exact h.red.live
    have hadv1 : advance a s = some t1 := by
      rw [ht1def]; exact advance_of h.pc h.red.ok h.red.live ht1ok
    have ht1rdi : t1.r .rdi = w k := by
      rw [ht1def, t_e24_rdi, h.rdi, w_pred_add_one h.kpos]
    have ht1rsi : t1.r .rsi = acc := by rw [ht1def, t_e24_rsi, h.rsi]
    have ht1red : Red a t1 off := by rw [ht1def]; exact Red.e24 h.red
    let t2 := tick a 0xceb t1
    have ht2def : t2 = tick a 0xceb t1 := rfl
    have hcond : cebCond t1 = true := by
      rw [cebCond_eq, ht1rdi, ht1red.count.val]
      have hb : (w a.blocks).toNat = a.blocks := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblocks64]
      have hk' : (w k).toNat = k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      rw [hb, hk', hk_eq]
      simp
    have ht2pc : t2.pc = 0xe2c := by rw [ht2def, t_ceb_pc, hcond]; simp
    have hf0 : inFrame a t1 0xd0 = true :=
      inFrame_of_red ht1red (d := 0xd0) (by decide) (by decide) (by decide)
    have ht2ok : t2.ok = true := by
      rw [ht2def, t_ceb_ok]
      simp [ht1ok, hf0, Has.isSome ht1red.count]
    have hadv2 : advance a t1 = some t2 := by
      rw [ht2def]; exact advance_of ht1pc ht1ok ht1live ht2ok
    have ht2live : t2.returned = none := by rw [ht2def, t_ceb_returned]; exact ht1live
    have ht2rsi : t2.r .rsi = acc := by rw [ht2def, t_ceb_rsi, ht1rsi]
    have ht2red : Red a t2 off := by rw [ht2def]; exact Red.ceb ht1red
    have hstop2 : event t2.pc = true := by rw [ht2pc]; exact event_e2c
    have hs_t2 : seek a event 1 t2 = some t2 := seek_stop (k := 0) hstop2
    have hstop_t1 : event t1.pc = false := by rw [ht1pc]; exact event_ceb
    have hs_t1 : seek a event 2 t1 = some t2 := seek_step (k := 1) hstop_t1 hadv2 hs_t2
    have hstop_s : event s.pc = false := by rw [h.pc]; exact event_e24
    have hs_s : seek a event 3 s = some t2 := seek_step (k := 2) hstop_s hadv1 hs_t1
    have hseekf : seek a event f s = some t2 := seek_mono hs_s (by omega)
    have hb0 : inFrame a t2 0xb0 = true :=
      inFrame_of_red ht2red (d := 0xb0) (by decide) (by decide) (by decide)
    have ht3ok : (tick a 0xe2c t2).ok = true := by
      rw [t_e2c_ok]
      simp [ht2ok, hb0]
    have ht3live : (tick a 0xe2c t2).returned = none := by
      rw [t_e2c_returned]; exact ht2live
    let t3 := tick a 0xe2c t2
    have ht3def : t3 = tick a 0xe2c t2 := rfl
    have ht3pc : t3.pc = 0xe33 := by rw [ht3def]; exact t_e2c_pc a t2
    have hadv3 : advance a t2 = some t3 := by
      rw [ht3def]; exact advance_of ht2pc ht2ok ht2live ht3ok
    have hexit : ExitReady a t3 :=
      { ok := by rw [ht3def]; exact ht3ok
        live := by rw [ht3def]; exact ht3live
        sp := by rw [ht3def, t_e2c_rsp]; exact ht2red.sp
        bp := by rw [ht3def, t_e2c_rbp]; exact ht2red.bp
        bx := by rw [ht3def, t_e2c_stack8]; exact ht2red.bx
        r12 := by rw [ht3def, t_e2c_stack16]; exact ht2red.r12
        r13 := by rw [ht3def, t_e2c_stack24]; exact ht2red.r13
        r14 := by rw [ht3def, t_e2c_stack32]; exact ht2red.r14
        r15 := by rw [ht3def, t_e2c_stack40]; exact ht2red.r15
        rbp := by rw [ht3def, t_e2c_stack48]; exact ht2red.rbp
        pc := by rw [ht3def]; exact t_e2c_pc a t2
        score := by rw [ht3def, t_e2c_score]; rfl }
    obtain ⟨t, hadv_exit, hrestored⟩ := exit t3 hexit
    have hfin : finish a t2 0xe2c = some t :=
      finish_eq ht2pc hadv3 ht3pc hadv_exit
    have htotal : total a f [] acc s = some t := total_nil_eq hseekf ht2rsi hfin
    have hp1 : Steps a 1 s t1 := Steps.step hadv1 (Steps.zero _)
    have hp2 : Steps a 1 t1 t2 := Steps.step hadv2 (Steps.zero _)
    have hp3 : Steps a 1 t2 t3 := Steps.step hadv3 (Steps.zero _)
    have hp4 : Steps a 1 t3 t := Steps.step hadv_exit (Steps.zero _)
    have hsteps : Steps a 4 s t := by
      have a1 := Steps.cat hp1 hp2
      have a2 := Steps.cat a1 hp3
      have a3 := Steps.cat a2 hp4
      simpa using a3
    exact ⟨t, htotal, hrestored, 4, by decide, hsteps⟩
  | cons r rest ih =>
    intro off k acc s h
    have hext := laws.extent hv
    obtain ⟨hxlen, hylen, hmn, hnbound⟩ := hext
    have hblocks64 : a.blocks < 2^64 := by have := blocks_le hm; omega
    have hcount : k + (rest.length + 1) = a.blocks := by
      have := h.count; simp only [List.length_cons] at this; omega
    have hk : k < a.blocks := by omega
    have hk64 : k < 2^64 := by have := blocks_le hm; omega
    have hne : (r :: rest) ≠ [] := by simp
    have hr8 : s.r .r8 = BitVec.allOnes 64 := h.r8 hne
    let t1 := tick a 0xe24 s
    have ht1def : t1 = tick a 0xe24 s := rfl
    have ht1pc : t1.pc = 0xceb := by rw [ht1def]; exact t_e24_pc a s
    have ht1ok : t1.ok = true := by rw [ht1def, t_e24_ok]; exact h.red.ok
    have ht1live : t1.returned = none := by rw [ht1def, t_e24_returned]; exact h.red.live
    have hadv1 : advance a s = some t1 := by
      rw [ht1def]; exact advance_of h.pc h.red.ok h.red.live ht1ok
    have ht1rdi : t1.r .rdi = w k := by
      rw [ht1def, t_e24_rdi, h.rdi, w_pred_add_one h.kpos]
    have ht1rsi : t1.r .rsi = acc := by rw [ht1def, t_e24_rsi, h.rsi]
    have ht1r8 : t1.r .r8 = BitVec.allOnes 64 := by rw [ht1def, t_e24_r8, hr8]
    have ht1r14 : t1.r .r14 = keep (a.column (a.blocks-1)).length := by
      rw [ht1def, t_e24_r14, h.r14]
    have ht1red : Red a t1 off := by rw [ht1def]; exact Red.e24 h.red
    have ht1stored : Stored a t1.scratch (off + 16*k) (r :: rest) := by
      rw [ht1def, t_e24_scratch]; exact h.stored
    have hceb : Ceb a t1 off k (r :: rest) acc :=
      { red := ht1red
        stored := ht1stored
        pc := ht1pc
        rdi := ht1rdi
        rsi := ht1rsi
        r8 := ht1r8
        r14 := ht1r14
        count := hcount
        shape := h.shape }
    obtain ⟨u, t, n1, hseek5, hupc, hursi, hu10, hu11, hadv, hredt, hstoredt, htrsi, htrdi,
      htr8, htr14, htpc, hn1, hsteps1⟩ := ceb_visit laws hv hm hceb
    have hinv : LoopInv a t off (k+1) rest (t.r .rsi) :=
      { red := hredt
        stored := hstoredt
        pc := htpc
        kpos := by omega
        rdi := by
          rw [htrdi]
          rw [show (k+1) - 1 = k by omega]
        rsi := rfl
        r8 := htr8
        r14 := htr14
        count := by omega
        shape := ShapeFrom.tail h.shape }
    obtain ⟨q, htotal_rest, hrestored, n2, hn2, hsteps2⟩ :=
      ih off (k+1) (t.r .rsi) t hinv
    have hstop_s : event s.pc = false := by rw [h.pc]; exact event_e24
    have hseek6 : seek a event 6 s = some u := seek_step (k := 5) hstop_s hadv1 hseek5
    have hseekf : seek a event f s = some u := seek_mono hseek6 (by omega)
    have hhead : r.x = a.column k := ShapeFrom.head h.shape
    have hlen : r.x.length ≤ 64 := by
      rw [hhead]; exact column_length_le hxlen k
    have htotal : total a f (r :: rest) acc s = some q :=
      total_cons_eq hseekf hupc hlen hursi hu10 hu11 hadv htotal_rest
    have hp1 : Steps a 1 s t1 := Steps.step hadv1 (Steps.zero _)
    have hcat : Steps a (1 + n1 + n2) s q :=
      Steps.cat (Steps.cat hp1 hsteps1) hsteps2
    have hbound : (1 + n1 + n2) ≤ 6 * (r :: rest).length + 4 := by
      have h1 := hn1; have h2 := hn2
      simp only [List.length_cons] at *
      omega
    exact ⟨q, htotal, hrestored, 1 + n1 + n2, hbound, hcat⟩

/-! ## The initial visit -/

private theorem start_total (laws : MemoryRules) {a : Call} (hv : a.valid = true) (hm : 0 < a.m)
    (exit : ExitLaw a) (f : Nat) (hf : 16 ≤ f) {s : Cpu} {rs : List Chunk} {off : Nat}
    (hred : Red a s off) (hstored : Stored a s.scratch off rs)
    (hpc : s.pc = 0xcaa) (hshape : Shape a rs) :
    ∃ t, total a f rs (w (a.n - a.m)) s = some t ∧ restored a t = true ∧
      ∃ n, n ≤ 6 * rs.length + 4 ∧ Steps a n s t := by
  cases rs with
  | nil =>
    have hlen := hshape.1
    simp only [List.length_nil] at hlen
    have := blocks_pos hm
    omega
  | cons r rest =>
    have hext := laws.extent hv
    obtain ⟨hxlen, hylen, hmn, hnbound⟩ := hext
    have hm64 : a.m < 2^64 := by omega
    have hn64 : a.n < 2^64 := by omega
    have hf8 : inFrame a s 0xd8 = true :=
      inFrame_of_red hred (d := 0xd8) (by decide) (by decide) (by decide)
    have hfB8 : inFrame a s 0xb8 = true :=
      inFrame_of_red hred (d := 0xb8) (by decide) (by decide) (by decide)
    have hf98 : inFrame a s 0x98 = true :=
      inFrame_of_red hred (d := 0x98) (by decide) (by decide) (by decide)
    have hok : (tick a 0xcaa s).ok = true := by
      rw [t_caa_ok]
      simp [hred.ok, hf8, hfB8, hf98, Has.isSome hred.prev, Has.isSome hred.n,
        Has.isSome hred.m]
    let t1 := tick a 0xcaa s
    have ht1def : t1 = tick a 0xcaa s := rfl
    have ht1pc : t1.pc = 0xceb := by rw [ht1def]; exact t_caa_pc a s
    have ht1ok : t1.ok = true := by rw [ht1def]; exact hok
    have ht1live : t1.returned = none := by rw [ht1def, t_caa_returned]; exact hred.live
    have hadv : advance a s = some t1 := by
      rw [ht1def]; exact advance_of hpc hred.ok hred.live hok
    have ht1rdi : t1.r .rdi = w 0 := by rw [ht1def, t_caa_rdi]; rfl
    have ht1rsi : t1.r .rsi = w (a.n - a.m) := by
      rw [ht1def, t_caa_rsi, hred.n.val, hred.m.val, w_sub hmn hn64]
    have ht1r8 : t1.r .r8 = BitVec.allOnes 64 := by rw [ht1def, t_caa_r8]
    have ht1r14 : t1.r .r14 = keep (a.column (a.blocks-1)).length := by
      rw [ht1def, t_caa_r14, hred.prev.val, caa_mask' hm hm64, column_last_length hxlen hm]
    have ht1red : Red a t1 off := by
      rw [ht1def]
      exact Red.of_same hred hok (by rw [t_caa_returned]; exact hred.live)
        (t_caa_rsp a s) (t_caa_rbp a s) (t_caa_stack a s)
    have ht1stored : Stored a t1.scratch (off + 16*0) (r :: rest) := by
      rw [ht1def, t_caa_scratch]; exact hstored
    have hshape0 : ShapeFrom a 0 (r :: rest) := shapeFrom_zero hshape
    have hcount : 0 + (r :: rest).length = a.blocks := by simpa using hshape.1
    have hceb : Ceb a t1 off 0 (r :: rest) (w (a.n - a.m)) :=
      { red := ht1red
        stored := ht1stored
        pc := ht1pc
        rdi := ht1rdi
        rsi := ht1rsi
        r8 := ht1r8
        r14 := ht1r14
        count := hcount
        shape := hshape0 }
    obtain ⟨u, t, n1, hseek5, hupc, hursi, hu10, hu11, hadv2, hredt, hstoredt, htrsi, htrdi,
      htr8, htr14, htpc, hn1, hsteps1⟩ := ceb_visit laws hv hm hceb
    have hshapeCount : 1 + rest.length = a.blocks := by
      have := hshape.1; simp only [List.length_cons] at this; omega
    have hinv : LoopInv a t off 1 rest (t.r .rsi) :=
      { red := hredt
        stored := by simpa using hstoredt
        pc := htpc
        kpos := by decide
        rdi := by simpa using htrdi
        rsi := rfl
        r8 := htr8
        r14 := htr14
        count := hshapeCount
        shape := ShapeFrom.tail hshape0 }
    obtain ⟨q, htotal_rest, hrestored, n2, hn2, hsteps2⟩ :=
      loop_total laws hv hm exit f hf rest off 1 (t.r .rsi) t hinv
    have hstop_s : event s.pc = false := by rw [hpc]; exact event_caa
    have hseek6 : seek a event 6 s = some u := seek_step (k := 5) hstop_s hadv hseek5
    have hseekf : seek a event f s = some u := seek_mono hseek6 (by omega)
    have hhead : r.x = a.column 0 := ShapeFrom.head hshape0
    have hlen : r.x.length ≤ 64 := by
      rw [hhead]; exact column_length_le hxlen 0
    have htotal : total a f (r :: rest) (w (a.n - a.m)) s = some q :=
      total_cons_eq hseekf hupc hlen hursi hu10 hu11 hadv2 htotal_rest
    have hp1 : Steps a 1 s t1 := Steps.step hadv (Steps.zero _)
    have hcat : Steps a (1 + n1 + n2) s q :=
      Steps.cat (Steps.cat hp1 hsteps1) hsteps2
    have hbound : (1 + n1 + n2) ≤ 6 * (r :: rest).length + 4 := by
      have h1 := hn1; have h2 := hn2
      simp only [List.length_cons] at *
      omega
    exact ⟨q, htotal, hrestored, 1 + n1 + n2, hbound, hcat⟩

/-! ## Completeness -/

theorem totalComplete (laws : MemoryRules) {a : Call} {s : Cpu} {rs : List Chunk}
    (hv : a.valid = true) (hm : 0 < a.m) (exit : ExitLaw a) (final : FinalRow a s rs)
    {f : Nat} (hf : 16 ≤ f) :
    ∃ t, total a f rs (w (a.n - a.m)) s = some t ∧ restored a t = true ∧
      runMachine a (16*(a.blocks+1)) s = some t := by
  cases rs with
  | nil =>
    have hlen := final.shape.1
    simp only [List.length_nil] at hlen
    have := blocks_pos hm
    omega
  | cons r rest =>
    obtain ⟨off, hdst, hstored⟩ := final.stored
    have hred : Red a s off :=
      { ok := final.frame.ok
        live := final.frame.live
        sp := final.frame.sp
        bp := final.frame.bp
        bx := final.frame.bx
        r12 := final.frame.r12
        r13 := final.frame.r13
        r14 := final.frame.r14
        r15 := final.frame.r15
        rbp := final.frame.rbp
        dst := hdst
        prev := final.frame.prev
        n := final.frame.n
        m := final.frame.m
        whole := final.frame.whole
        count := final.frame.count }
    obtain ⟨t, htotal, hrest, n, hn, hsteps⟩ :=
      start_total laws hv hm exit f hf hred hstored final.pc final.shape
    have hlive : t.returned.isSome = true := restored_live hrest
    have hlen : (r :: rest).length = a.blocks := final.shape.1
    have hbound : n ≤ 16 * (a.blocks + 1) := by
      have := blocks_pos hm
      omega
    exact ⟨t, htotal, hrest, runMachine_of_steps hsteps hlive (16 * (a.blocks + 1)) hbound⟩
end NobleByteLev.Blocks.Native
