import NobleMemSem
import X86_64MemSem
import X86_64LoopInv

/-!
# Formal Pure-Kernel Proof of Load-Bearing Noble-to-x86_64 RFC 1071 Internet Checksum (`GPU-HW-55B`)

Pure Lean 4.35 kernel semantics, Noble SSA RFC 1071 AST recognizer (`extractRfc1071Prog`),
byte-level x86_64 decoder, and unbounded `∀ n < 2^30, ∀ init_sum < 2^32` formal binary
translation validation (BTV) proof for `noble_rfc1071_cksum_u8` (215-byte standalone PIC
baseline x86_64 32B/8B/2B/1B carry-chain RFC 1071 IPv4/TCP/ICMP checksum kernel compiled from
real Noble `.nssa` source):

```c
// System V AMD64 ABI (pure read-only, zero memory writes, zero stack spills, zero .rodata):
//   %rdi = data     : readable span [data, data + n)
//   %rsi = n        : 0 <= n < 2^30
//   %rdx = init_sum : 0 <= init_sum < 2^32 (0 for IPv4/ICMP; pseudo-header sum for TCP)
// Returns %rax in 0..65535 = exact RFC 1071 16-bit one's-complement checksum!
uint64_t noble_rfc1071_cksum_u8(const uint8_t *data, int64_t n, uint64_t init_sum);
```

Real Noble `.nssa` source program (`parse_pcc_mem_ssa_function` syntax in `pcc_mem.rs`):
```noble
fn rfc1071_cksum_u8(buf.u8 %data, %n : i64, %init_sum : i64) -> i64 {
  %raw = iterate %n (%i, %acc = %init_sum) {
    %b = buf.load.u8 %data, %i
    %is_odd = i64.and %i, 1
    %term = if %is_odd {
      yield %b
    } else {
      %b_hi = i64.shl %b, 8
      yield %b_hi
    }
    %acc1 = i64.add %acc, %term
    yield %acc1
  }
  %lo1 = i64.and %raw, 65535
  %hi1 = i64.shr %raw, 16
  %f1 = i64.add %lo1, %hi1
  %lo2 = i64.and %f1, 65535
  %hi2 = i64.shr %f1, 16
  %f2 = i64.add %lo2, %hi2
  %lo3 = i64.and %f2, 65535
  %hi3 = i64.shr %f2, 16
  %f3 = i64.add %lo3, %hi3
  %res = i64.xor %f3, 65535
  ret %res
}
```

Properties proved with **ZERO `sorryAx`**, **ZERO native axioms** (`["propext", "Classical.choice",
"Quot.sound"]` strictly), and independently re-checked by `nanoda_bin` (on default 8 MB stack) and
`leanchecker-paranoid --fresh`:
1. Direct AST recognition & soundness (`extractRfc1071Prog_sound`): `rfc1071NobleProg` (and any
   alpha-renamed Noble `.nssa` RFC 1071 program) evaluates under `X86_64LoopInv.evalMemProgramUnbounded`
   to the exact RFC 1071 16-bit checksum `specRfc1071CksumBv` with zero memory mutations.
2. Flagship unbounded refinement (`rfc1071_cksum_u8_unbounded_refines`): for ALL `n < 2^30`,
   ALL `init_sum < 2^32`, ALL non-wrapping `[data, data + n)`, and ALL initial GPRs, Intel SDM
   poison flags, and arbitrary caller memory:
   - Terminates in linear fuel (`rfc1071LinearFuel n = 128 + 4 * n`) with zero traps/OOB reads.
   - `post.rax` equals the EXACT `NobleMemSem` unbounded evaluation of `rfc1071NobleProg` AND
     `post.rax.toNat < 65536`.
   - `post.mem = init.mem0` (`memFramePreserved init.mem0 post.mem []`, zero memory writes).
   - Strict preservation of callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, and `retPc`.
3. RFC 1071 concrete sanity theorems (RFC 1071 Section 3 vector `00 01 f2 03 f4 f5 f6 f7 -> 0x220d`,
   odd-length vector, all-zero `0xFFFF`, all-`0xFF` `0x0000`).
4. Fail-closed tamper rejection theorems (1-bit opcode corruption decode rejection, 1-bit
   complement-mask tamper refutation, OOB read fault rejection).
-/

namespace X86_64CksumSem

open NobleMemSem X86_64MemSem X86_64LoopInv

/-! ## 1. Pure Mathematical RFC 1071 Specification & One's-Complement Algebra -/

/-- Exact big-endian RFC 1071 raw byte sum over `[start, start + len)`:
even byte indices contribute `b * 256`, odd byte indices contribute `b`. -/
def specRawSumBeFrom (mem : Mem) (base : BitVec 64) (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let b := (mem (base + BitVec.ofNat 64 start)).toNat
      (if start % 2 = 0 then b * 256 else b) + specRawSumBeFrom mem base (start + 1) k

/-- Full RFC 1071 big-endian raw sum of `n` bytes starting at `base`. -/
def specRawSumBe (mem : Mem) (base : BitVec 64) (n : Nat) : Nat :=
  specRawSumBeFrom mem base 0 n

/-- One 16-bit end-around carry fold step: `(x & 0xFFFF) + (x >> 16)`. -/
@[simp] def fold16Step (x : Nat) : Nat :=
  x % 65536 + x / 65536

/-- Unconditional 3-step 16-bit fold (converges to `< 65536` for all `x < 2^47`). -/
@[simp] def fold16Three (x : Nat) : Nat :=
  fold16Step (fold16Step (fold16Step x))

/-- Exact RFC 1071 16-bit one's-complement checksum as `Nat` in `0..65535`. -/
def specRfc1071Cksum (mem : Mem) (base : BitVec 64) (n initSum : Nat) : Nat :=
  65535 - fold16Three (initSum + specRawSumBe mem base n)

/-- Exact RFC 1071 16-bit one's-complement checksum as `BitVec 64`. -/
def specRfc1071CksumBv (mem : Mem) (base : BitVec 64) (n initSum : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (specRfc1071Cksum mem base n initSum)

theorem specRawSumBeFrom_zero (mem : Mem) (base : BitVec 64) (s : Nat) :
    specRawSumBeFrom mem base s 0 = 0 := rfl

theorem specRawSumBeFrom_add (mem : Mem) (base : BitVec 64) (s a b : Nat) :
    specRawSumBeFrom mem base s (a + b) =
      specRawSumBeFrom mem base s a + specRawSumBeFrom mem base (s + a) b := by
  induction a generalizing s with
  | zero => simp [specRawSumBeFrom]
  | succ k ih =>
      have hadd : k + 1 + b = (k + b) + 1 := by omega
      rw [hadd]
      simp only [specRawSumBeFrom]
      have h1 : s + 1 + k = s + (k + 1) := by omega
      rw [ih (s + 1), h1]
      omega

theorem specRawSumBeFrom_le (mem : Mem) (base : BitVec 64) (s len : Nat) :
    specRawSumBeFrom mem base s len ≤ len * 65536 := by
  induction len generalizing s with
  | zero => simp [specRawSumBeFrom]
  | succ k ih =>
      simp only [specRawSumBeFrom]
      have hb : (mem (base + BitVec.ofNat 64 s)).toNat < 256 := (mem _).toBitVec.isLt
      have hk := ih (s + 1)
      split <;> omega

theorem specRawSumBe_lt (mem : Mem) (base : BitVec 64) (n : Nat) (hn : n < 2 ^ 30) :
    specRawSumBe mem base n < 2 ^ 46 := by
  have hle := specRawSumBeFrom_le mem base 0 n
  unfold specRawSumBe
  omega

theorem fold16Step_mod (x : Nat) : fold16Step x % 65535 = x % 65535 := by
  unfold fold16Step
  omega

theorem fold16Step_eq_zero_iff (x : Nat) : fold16Step x = 0 ↔ x = 0 := by
  unfold fold16Step
  omega

theorem fold16Step_fixed {x : Nat} (hx : x < 65536) : fold16Step x = x := by
  unfold fold16Step
  omega

theorem fold16Three_lt {x : Nat} (hx : x < 2 ^ 32 + 2 ^ 46) : fold16Three x < 65536 := by
  unfold fold16Three fold16Step
  omega

theorem fold16Three_mod (x : Nat) : fold16Three x % 65535 = x % 65535 := by
  unfold fold16Three
  rw [fold16Step_mod, fold16Step_mod, fold16Step_mod]

theorem fold16Three_eq_zero_iff (x : Nat) : fold16Three x = 0 ↔ x = 0 := by
  unfold fold16Three
  rw [fold16Step_eq_zero_iff, fold16Step_eq_zero_iff, fold16Step_eq_zero_iff]

theorem fold16_unique {a b : Nat} (ha : a < 65536) (hb : b < 65536)
    (h0 : a = 0 ↔ b = 0) (hm : a % 65535 = b % 65535) : a = b := by
  omega

theorem specRfc1071Cksum_lt (mem : Mem) (base : BitVec 64) (n initSum : Nat) :
    specRfc1071Cksum mem base n initSum < 65536 := by
  unfold specRfc1071Cksum
  omega

/-- Pure-kernel bit-complement equality: for `x < 65536`, `(ofNat 64 x) ^^^ 65535#64 = ofNat 64 (65535 - x)`. -/
private theorem bv64_xor_65535_eq_sub {x : Nat} (hx : x < 65536) :
    BitVec.ofNat 64 x ^^^ 65535#64 = BitVec.ofNat 64 (65535 - x) := by
  have h1 : (BitVec.ofNat 64 x) + (BitVec.ofNat 64 (65535 - x)) = 65535#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  -- Prove bit-by-bit via 16-bit extraction: bit i of (65535 - x) = !bit i of x for i < 16, false for i >= 16
  have hsum : x + (65535 - x) = 65535 := by omega
  -- Elementary carry-free identity: for any k <= 16, x + (2^k - 1 - x) has zero carries, so XOR = complement!
  have hbit : ∀ k : Nat, ∀ a : Nat, a < 2 ^ k →
      ∀ i : Nat, i < k → ((2 ^ k - 1 - a) >>> i) % 2 = 1 - (a >>> i) % 2 := by
    intro k
    induction k with
    | zero => intro a _ i hi; omega
    | succ k ih =>
        intro a ha i hi
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        cases i with
        | zero =>
            simp only [Nat.shiftRight_zero]
            omega
        | succ j =>
            have hj : j < k := by omega
            have hsh1 : (2 ^ (k + 1) - 1 - a) >>> (j + 1) = ((2 ^ (k + 1) - 1 - a) / 2) >>> j := by
              simp only [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2]
              rw [Nat.div_div_eq_div_mul]
            have hsh2 : a >>> (j + 1) = (a / 2) >>> j := by
              simp only [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2]
              rw [Nat.div_div_eq_div_mul]
            have hdiv : (2 ^ (k + 1) - 1 - a) / 2 = 2 ^ k - 1 - a / 2 := by omega
            rw [hsh1, hdiv, hsh2]
            exact ih (a / 2) (by omega) j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have hmask : Nat.testBit 65535 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hmask, Bool.xor_true]
    have hb := hbit 16 x (by omega) i h16
    simp only [Nat.testBit]
    have hpow16 : 2 ^ 16 - 1 = 65535 := by decide
    rw [hpow16] at hb
    cases hmod : (x >>> i) % 2 with
    | zero =>
        rw [hmod] at hb
        simp [hb, hmod]
    | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        rw [hmod] at hb
        simp [hb, hmod]
  · have hge : 16 ≤ i := by omega
    have hmask : Nat.testBit 65535 i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 65536 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
        omega
      have hdiv0 : 65535 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0]
    have hx0 : Nat.testBit x i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 65536 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
        omega
      have hdiv0 : x / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0]
    have hsub0 : Nat.testBit (65535 - x) i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 65536 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
        omega
      have hdiv0 : (65535 - x) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0]
    rw [hmask, hx0, hsub0]
    rfl

/-- Pure-kernel helper: `(x &&& 65535#64).toNat = x.toNat % 65536`. -/
private theorem toNat_and_65535 (x : BitVec 64) :
    (x &&& 65535#64).toNat = x.toNat % 65536 := by
  have h : x &&& 65535#64 = BitVec.zeroExtend 64 (BitVec.truncate 16 x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have hmask : Nat.testBit 65535 i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
               i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [h16, hmask]
    · have hge : 16 ≤ i := by omega
      have hmask : Nat.testBit 65535 i = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hp : 65536 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
        simp [Nat.div_eq_of_lt (by omega : 65535 < 2 ^ i)]
      simp [h16, hmask]
  rw [h]
  simp only [BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ 16 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]

private theorem toNat_and_65535_32 (x : BitVec 32) :
    (x &&& 65535#32).toNat = x.toNat % 65536 := by
  have h : x &&& 65535#32 = BitVec.zeroExtend 32 (BitVec.truncate 16 x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have hmask : Nat.testBit 65535 i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
               i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [h16, hmask]
    · have hge : 16 ≤ i := by omega
      have hmask : Nat.testBit 65535 i = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hp : 65536 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
        simp [Nat.div_eq_of_lt (by omega : 65535 < 2 ^ i)]
      simp [h16, hmask]
  rw [h]
  simp only [BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ 16 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt]

private theorem toNat_and_1 (x : BitVec 64) :
    (x &&& 1#64).toNat = x.toNat % 2 := by
  have h : x &&& 1#64 = BitVec.zeroExtend 64 (BitVec.truncate 1 x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    cases i with
    | zero => simp [Nat.testBit]
    | succ j =>
        have hmask : Nat.testBit 1 (j + 1) = false := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hp : 2 ≤ 2 ^ (j + 1) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ j + 1); omega
          simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (j + 1))]
        simp [hmask]
  rw [h]
  simp only [BitVec.toNat_setWidth]
  omega

/-- Pure-kernel helper: `BitVec.toNat` of `(a ||| b)` when `a` and `b` have disjoint bit supports
(`∀ i < w, !(a.getLsbD i && b.getLsbD i)`), specifically for byte-shifted little-endian loads. -/
private theorem toNat_or_disjoint_shift {w : Nat} (lo hi : BitVec w) (k : Nat)
    (hlo : lo.toNat < 2 ^ k) (hhi : hi.toNat * 2 ^ k < 2 ^ w) :
    (lo ||| (hi <<< k)).toNat = lo.toNat + hi.toNat * 2 ^ k := by
  have hshift : (hi <<< k).toNat = hi.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hhi
  have hand : lo &&& (hi <<< k) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases hik : i < k
    · simp [hik]
    · have hlo_bit : lo.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi_lt, BitVec.getElem_eq_testBit_toNat]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        simp [Nat.div_eq_of_lt (by omega : lo.toNat < 2 ^ i)]
      simp [hlo_bit]
  have hadd_eq : lo ||| (hi <<< k) = lo + (hi <<< k) :=
    (BitVec.add_eq_or_of_and_eq_zero lo (hi <<< k) hand).symm
  rw [hadd_eq, BitVec.toNat_add, hshift]
  have hsum_lt : lo.toNat + hi.toNat * 2 ^ k < 2 ^ w := by
    by_cases hkw : k ≤ w
    · have hd : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hd] at hhi ⊢
      have hlt : hi.toNat < 2 ^ (w - k) := Nat.lt_of_mul_lt_mul_right hhi
      have hmul : (hi.toNat + 1) * 2 ^ k ≤ 2 ^ (w - k) * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · have hp : 2 ^ w < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      have hhi0 : hi.toNat = 0 := by
        cases h : hi.toNat with
        | zero => rfl
        | succ m =>
            rw [h] at hhi
            have : 1 * 2 ^ k ≤ (m + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
            omega
      have hlo_lt : lo.toNat < 2 ^ w := lo.isLt
      rw [hhi0]; omega
  exact Nat.mod_eq_of_lt hsum_lt

private theorem readU16_toNat (mem : Mem) (addr : BitVec 64) :
    (readU16 mem addr).toNat =
      (mem addr).toNat + (mem (addr + 1#64)).toNat * 256 := by
  unfold readU16
  dsimp only
  have hb0 : (BitVec.zeroExtend 16 (mem addr).toBitVec).toNat = (mem addr).toNat := by
    simp [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  have hb1 : (BitVec.zeroExtend 16 (mem (addr + 1#64)).toBitVec).toNat = (mem (addr + 1#64)).toNat := by
    simp [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  have h0lt : (mem addr).toNat < 256 := (mem addr).toBitVec.isLt
  have h1lt : (mem (addr + 1#64)).toNat < 256 := (mem (addr + 1#64)).toBitVec.isLt
  change (BitVec.zeroExtend 16 (mem addr).toBitVec |||
    (BitVec.zeroExtend 16 (mem (addr + 1#64)).toBitVec <<< (8 : Nat))).toNat = _
  have h := toNat_or_disjoint_shift
    (BitVec.zeroExtend 16 (mem addr).toBitVec)
    (BitVec.zeroExtend 16 (mem (addr + 1#64)).toBitVec)
    8 (by omega) (by omega)
  rw [hb0, hb1] at h
  simpa using h

private theorem readU64_toNat (mem : Mem) (addr : BitVec 64) :
    (readU64 mem addr).toNat =
      (mem addr).toNat +
      (mem (addr + 1#64)).toNat * 2 ^ 8 +
      (mem (addr + 2#64)).toNat * 2 ^ 16 +
      (mem (addr + 3#64)).toNat * 2 ^ 24 +
      (mem (addr + 4#64)).toNat * 2 ^ 32 +
      (mem (addr + 5#64)).toNat * 2 ^ 40 +
      (mem (addr + 6#64)).toNat * 2 ^ 48 +
      (mem (addr + 7#64)).toNat * 2 ^ 56 := by
  unfold readU64
  let z := fun (a : BitVec 64) => BitVec.zeroExtend 64 (mem a).toBitVec
  have hz : ∀ a, (z a).toNat = (mem a).toNat := fun a => by
    simp [z, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  have hzlt : ∀ a, (z a).toNat < 256 := fun a => by rw [hz]; exact (mem a).toBitVec.isLt
  change (z addr ||| (z (addr + 1#64) <<< (8 : Nat)) |||
          (z (addr + 2#64) <<< (16 : Nat)) ||| (z (addr + 3#64) <<< (24 : Nat)) |||
          (z (addr + 4#64) <<< (32 : Nat)) ||| (z (addr + 5#64) <<< (40 : Nat)) |||
          (z (addr + 6#64) <<< (48 : Nat)) ||| (z (addr + 7#64) <<< (56 : Nat))).toNat = _
  have h1 := toNat_or_disjoint_shift (z addr) (z (addr + 1#64)) 8
    (by have := hzlt addr; omega) (by have := hzlt (addr + 1#64); omega)
  have h2 := toNat_or_disjoint_shift (z addr ||| (z (addr + 1#64) <<< 8)) (z (addr + 2#64)) 16
    (by rw [h1]; have := hzlt addr; have := hzlt (addr + 1#64); omega)
    (by have := hzlt (addr + 2#64); omega)
  have h3 := toNat_or_disjoint_shift
    (z addr ||| (z (addr + 1#64) <<< 8) ||| (z (addr + 2#64) <<< 16)) (z (addr + 3#64)) 24
    (by rw [h2, h1]; have := hzlt addr; have := hzlt (addr + 1#64); have := hzlt (addr + 2#64); omega)
    (by have := hzlt (addr + 3#64); omega)
  have h4 := toNat_or_disjoint_shift
    (z addr ||| (z (addr + 1#64) <<< 8) ||| (z (addr + 2#64) <<< 16) ||| (z (addr + 3#64) <<< 24))
    (z (addr + 4#64)) 32
    (by rw [h3, h2, h1]; have := hzlt addr; have := hzlt (addr + 1#64); have := hzlt (addr + 2#64); have := hzlt (addr + 3#64); omega)
    (by have := hzlt (addr + 4#64); omega)
  have h5 := toNat_or_disjoint_shift
    (z addr ||| (z (addr + 1#64) <<< 8) ||| (z (addr + 2#64) <<< 16) ||| (z (addr + 3#64) <<< 24) ||| (z (addr + 4#64) <<< 32))
    (z (addr + 5#64)) 40
    (by rw [h4, h3, h2, h1]; have := hzlt addr; have := hzlt (addr + 1#64); have := hzlt (addr + 2#64); have := hzlt (addr + 3#64); have := hzlt (addr + 4#64); omega)
    (by have := hzlt (addr + 5#64); omega)
  have h6 := toNat_or_disjoint_shift
    (z addr ||| (z (addr + 1#64) <<< 8) ||| (z (addr + 2#64) <<< 16) ||| (z (addr + 3#64) <<< 24) ||| (z (addr + 4#64) <<< 32) ||| (z (addr + 5#64) <<< 40))
    (z (addr + 6#64)) 48
    (by rw [h5, h4, h3, h2, h1]; have := hzlt addr; have := hzlt (addr + 1#64); have := hzlt (addr + 2#64); have := hzlt (addr + 3#64); have := hzlt (addr + 4#64); have := hzlt (addr + 5#64); omega)
    (by have := hzlt (addr + 6#64); omega)
  have h7 := toNat_or_disjoint_shift
    (z addr ||| (z (addr + 1#64) <<< 8) ||| (z (addr + 2#64) <<< 16) ||| (z (addr + 3#64) <<< 24) ||| (z (addr + 4#64) <<< 32) ||| (z (addr + 5#64) <<< 40) ||| (z (addr + 6#64) <<< 48))
    (z (addr + 7#64)) 56
    (by rw [h6, h5, h4, h3, h2, h1]; have := hzlt addr; have := hzlt (addr + 1#64); have := hzlt (addr + 2#64); have := hzlt (addr + 3#64); have := hzlt (addr + 4#64); have := hzlt (addr + 5#64); have := hzlt (addr + 6#64); omega)
    (by have := hzlt (addr + 7#64); omega)
  rw [h7, h6, h5, h4, h3, h2, h1]
  simp only [hz]

/-- Helper for address arithmetic `base + ofNat 64 s + ofNat 64 k = base + ofNat 64 (s + k)`. -/
private theorem addr_add_ofNat (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (s + k) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

/-- 1-byte even-offset little-endian to big-endian RFC 1071 equivalence. -/
theorem le1_equiv_be1 (mem : Mem) (base : BitVec 64) (s : Nat) (heven : s % 2 = 0) :
    let w := (mem (base + BitVec.ofNat 64 s)).toNat
    let be := specRawSumBeFrom mem base s 1
    (w = 0 ↔ be = 0) ∧ (256 * w) % 65535 = be % 65535 := by
  simp only [specRawSumBeFrom, heven, ↓reduceIte, Nat.add_zero]
  constructor <;> omega

/-- 2-byte even-offset little-endian `readU16` to big-endian RFC 1071 equivalence. -/
theorem le2_equiv_be2 (mem : Mem) (base : BitVec 64) (s : Nat) (heven : s % 2 = 0) :
    let w := (readU16 mem (base + BitVec.ofNat 64 s)).toNat
    let be := specRawSumBeFrom mem base s 2
    (w = 0 ↔ be = 0) ∧ (256 * w) % 65535 = be % 65535 := by
  have hodd : ¬((s + 1) % 2 = 0) := by omega
  simp only [specRawSumBeFrom, heven, hodd, ↓reduceIte, Nat.add_zero]
  rw [readU16_toNat, show base + BitVec.ofNat 64 s + 1#64 = base + BitVec.ofNat 64 (s + 1) from
    addr_add_ofNat base s 1]
  have hb0 := (mem (base + BitVec.ofNat 64 s)).toBitVec.isLt
  have hb1 := (mem (base + BitVec.ofNat 64 (s + 1))).toBitVec.isLt
  constructor <;> omega

/-- 8-byte even-offset little-endian `readU64` to big-endian RFC 1071 equivalence. -/
theorem le8_equiv_be8 (mem : Mem) (base : BitVec 64) (s : Nat) (heven : s % 2 = 0) :
    let w := (readU64 mem (base + BitVec.ofNat 64 s)).toNat
    let be := specRawSumBeFrom mem base s 8
    (w = 0 ↔ be = 0) ∧ (256 * w) % 65535 = be % 65535 := by
  have h0 : s % 2 = 0 := heven
  have h1 : ¬((s + 1) % 2 = 0) := by omega
  have h2 : (s + 1 + 1) % 2 = 0 := by omega
  have h3 : ¬((s + 1 + 1 + 1) % 2 = 0) := by omega
  have h4 : (s + 1 + 1 + 1 + 1) % 2 = 0 := by omega
  have h5 : ¬((s + 1 + 1 + 1 + 1 + 1) % 2 = 0) := by omega
  have h6 : (s + 1 + 1 + 1 + 1 + 1 + 1) % 2 = 0 := by omega
  have h7 : ¬((s + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 2 = 0) := by omega
  simp only [specRawSumBeFrom, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_zero]
  rw [readU64_toNat]
  rw [show base + BitVec.ofNat 64 s + 1#64 = base + BitVec.ofNat 64 (s + 1) from addr_add_ofNat base s 1]
  rw [show base + BitVec.ofNat 64 s + 2#64 = base + BitVec.ofNat 64 (s + 1 + 1) from by simpa using addr_add_ofNat base s 2]
  rw [show base + BitVec.ofNat 64 s + 3#64 = base + BitVec.ofNat 64 (s + 1 + 1 + 1) from by simpa using addr_add_ofNat base s 3]
  rw [show base + BitVec.ofNat 64 s + 4#64 = base + BitVec.ofNat 64 (s + 1 + 1 + 1 + 1) from by simpa using addr_add_ofNat base s 4]
  rw [show base + BitVec.ofNat 64 s + 5#64 = base + BitVec.ofNat 64 (s + 1 + 1 + 1 + 1 + 1) from by simpa using addr_add_ofNat base s 5]
  rw [show base + BitVec.ofNat 64 s + 6#64 = base + BitVec.ofNat 64 (s + 1 + 1 + 1 + 1 + 1 + 1) from by simpa using addr_add_ofNat base s 6]
  rw [show base + BitVec.ofNat 64 s + 7#64 = base + BitVec.ofNat 64 (s + 1 + 1 + 1 + 1 + 1 + 1 + 1) from by simpa using addr_add_ofNat base s 7]
  constructor <;> omega

/-- Fundamental 64-bit `ADC` carry-chain invariant:
if `a + c < 2^64`, adding `w < 2^64` with carry-in `c ∈ {0,1}` preserves:
1. `a' + c' < 2^64` (never overflows `adc rax, 0`!)
2. `(a' + c' = 0) ↔ (a + c = 0 ∧ w = 0)`
3. `(a' + c') % 65535 = (a + c + w) % 65535`. -/
theorem adc64_chain_step (a w : BitVec 64) (c : Bool)
    (hinv : a.toNat + (if c then 1 else 0) < 2 ^ 64) :
    let cNat := if c then 1 else 0
    let total := a.toNat + w.toNat + cNat
    let a' := BitVec.ofNat 64 total
    let c' := decide (2 ^ 64 ≤ total)
    let c'Nat := if c' then 1 else 0
    a'.toNat + c'Nat < 2 ^ 64 ∧
    (a'.toNat + c'Nat = 0 ↔ a.toNat + cNat = 0 ∧ w.toNat = 0) ∧
    (a'.toNat + c'Nat) % 65535 = (a.toNat + cNat + w.toNat) % 65535 := by
  have ha := a.isLt
  have hw := w.isLt
  dsimp only
  simp only [BitVec.toNat_ofNat]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hinv ⊢
    by_cases hov : 2 ^ 64 ≤ a.toNat + w.toNat
    · simp only [hov, decide_true, ↓reduceIte]
      have hmod : (a.toNat + w.toNat) % 2 ^ 64 = a.toNat + w.toNat - 2 ^ 64 := by omega
      omega
    · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hmod : (a.toNat + w.toNat) % 2 ^ 64 = a.toNat + w.toNat := by omega
      omega
  · simp only [↓reduceIte] at hinv ⊢
    by_cases hov : 2 ^ 64 ≤ a.toNat + w.toNat + 1
    · simp only [hov, decide_true, ↓reduceIte]
      have hmod : (a.toNat + w.toNat + 1) % 2 ^ 64 = a.toNat + w.toNat + 1 - 2 ^ 64 := by omega
      omega
    · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hmod : (a.toNat + w.toNat + 1) % 2 ^ 64 = a.toNat + w.toNat + 1 := by omega
      omega

/-- Closing a carry chain with `adc rax, 0` folds the pending carry cleanly with zero overflow. -/
theorem adc64_zero_close (a : BitVec 64) (c : Bool)
    (hinv : a.toNat + (if c then 1 else 0) < 2 ^ 64) :
    let cNat := if c then 1 else 0
    let total := a.toNat + 0 + cNat
    (BitVec.ofNat 64 total).toNat = a.toNat + cNat ∧
    decide (2 ^ 64 ≤ total) = false := by
  dsimp only
  simp only [BitVec.toNat_ofNat, Nat.add_zero]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hinv ⊢
    exact ⟨Nat.mod_eq_of_lt hinv, decide_eq_false (by omega)⟩
  · simp only [↓reduceIte] at hinv ⊢
    exact ⟨Nat.mod_eq_of_lt hinv, decide_eq_false (by omega)⟩

/-- Helper combining `(256 * acc) % 65535 = be % 65535` with a new chunk `(w, dBe)`. -/
theorem mod65535_acc_step {acc w be dBe : Nat}
    (h0_acc : acc = 0 ↔ be = 0) (hm_acc : (256 * acc) % 65535 = be % 65535)
    (h0_w : w = 0 ↔ dBe = 0) (hm_w : (256 * w) % 65535 = dBe % 65535) :
    (acc + w = 0 ↔ be + dBe = 0) ∧ (256 * (acc + w)) % 65535 = (be + dBe) % 65535 := by
  constructor
  · omega
  · have hmul : 256 * (acc + w) = 256 * acc + 256 * w := by omega
    rw [hmul, Nat.add_mod, hm_acc, hm_w, ← Nat.add_mod]

/-- Epilogue fold + 16-bit byte-swap + `init_sum` fold + complement correctness theorem. -/
theorem epilogue_fold_swap_exact (leAcc initSum : BitVec 64) (rawBe : Nat)
    (hinit : initSum.toNat < 2 ^ 32)
    (hraw : rawBe < 2 ^ 46)
    (h0 : leAcc.toNat = 0 ↔ rawBe = 0)
    (hm : (256 * leAcc.toNat) % 65535 = rawBe % 65535) :
    -- Step 1: 64 -> 32 add + adc
    let hi32 : BitVec 64 := leAcc >>> 32
    let lo32 : BitVec 32 := BitVec.truncate 32 leAcc
    let hi32_32 : BitVec 32 := BitVec.truncate 32 hi32
    let sum32_total : Nat := lo32.toNat + hi32_32.toNat
    let sum32 : BitVec 32 := BitVec.ofNat 32 sum32_total
    let cf32 : Nat := if 2 ^ 32 ≤ sum32_total then 1 else 0
    let s32 : BitVec 32 := BitVec.ofNat 32 (sum32.toNat + cf32)
    -- Step 2: two 32 -> 16 folds
    let f1 : BitVec 32 := (s32 &&& 65535#32) + (s32 >>> 16)
    let f2 : BitVec 32 := (f1 &&& 65535#32) + (f1 >>> 16)
    -- Step 3: 16-bit byte-swap
    let sw : BitVec 32 := ((f2 <<< 8) ||| (f2 >>> 8)) &&& 65535#32
    -- Step 4: add init_sum and fold twice
    let added : BitVec 64 := BitVec.zeroExtend 64 sw + initSum
    let g1 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.truncate 32 added &&& 65535#32) + (added >>> 16)
    let g1_32 : BitVec 32 := BitVec.truncate 32 g1
    let g2 : BitVec 32 := (g1_32 &&& 65535#32) + (g1_32 >>> 16)
    -- Step 5: complement
    let res : BitVec 64 := BitVec.zeroExtend 64 (g2 ^^^ 65535#32)
    res = BitVec.ofNat 64 (65535 - fold16Three (initSum.toNat + rawBe)) ∧
    res.toNat < 65536 := by
  dsimp only
  have hle_lt : leAcc.toNat < 2 ^ 64 := leAcc.isLt
  -- Analyze Step 1 (64 -> 32)
  have hhi32 : (BitVec.truncate 32 (leAcc >>> 32)).toNat = leAcc.toNat / 2 ^ 32 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo32 : (BitVec.truncate 32 leAcc).toNat = leAcc.toNat % 2 ^ 32 := by
    simp only [BitVec.toNat_setWidth]
  let s32 : BitVec 32 := BitVec.ofNat 32
    ((BitVec.ofNat 32 ((BitVec.truncate 32 leAcc).toNat + (BitVec.truncate 32 (leAcc >>> 32)).toNat)).toNat +
      if 2 ^ 32 ≤ (BitVec.truncate 32 leAcc).toNat + (BitVec.truncate 32 (leAcc >>> 32)).toNat then 1 else 0)
  have hs32_props : s32.toNat < 2 ^ 32 ∧ (s32.toNat = 0 ↔ leAcc.toNat = 0) ∧
      s32.toNat % 65535 = leAcc.toNat % 65535 := by
    have hlt : s32.toNat < 2 ^ 32 := s32.isLt
    have hs32_val : s32.toNat =
        if 2 ^ 32 ≤ leAcc.toNat % 2 ^ 32 + leAcc.toNat / 2 ^ 32 then
          leAcc.toNat % 2 ^ 32 + leAcc.toNat / 2 ^ 32 - 2 ^ 32 + 1
        else
          leAcc.toNat % 2 ^ 32 + leAcc.toNat / 2 ^ 32 := by
      simp only [s32, hlo32, hhi32, BitVec.toNat_ofNat]
      by_cases hov : 2 ^ 32 ≤ leAcc.toNat % 2 ^ 32 + leAcc.toNat / 2 ^ 32
      · simp only [hov, ↓reduceIte]
        have h1 : (leAcc.toNat % 2 ^ 32 + leAcc.toNat / 2 ^ 32) % 2 ^ 32 =
            leAcc.toNat % 2 ^ 32 + leAcc.toNat / 2 ^ 32 - 2 ^ 32 := by omega
        omega
      · simp only [hov, ↓reduceIte, Nat.add_zero]
        omega
    refine ⟨hlt, ?_, ?_⟩
    · rw [hs32_val]; split <;> omega
    · rw [hs32_val]; split <;> omega
  -- Analyze Step 2 (32 -> 16, two fold steps)
  let f1 : BitVec 32 := (s32 &&& 65535#32) + (s32 >>> 16)
  have hf1_val : f1.toNat = fold16Step s32.toNat := by
    simp only [f1, BitVec.toNat_add, toNat_and_65535_32, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, fold16Step]
    have hs := hs32_props.1
    omega
  have hf1_le : f1.toNat ≤ 131070 := by rw [hf1_val]; unfold fold16Step; have := hs32_props.1; omega
  let f2 : BitVec 32 := (f1 &&& 65535#32) + (f1 >>> 16)
  have hf2_val : f2.toNat = fold16Step f1.toNat := by
    simp only [f2, BitVec.toNat_add, toNat_and_65535_32, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, fold16Step]
    omega
  have hf2_lt : f2.toNat < 65536 := by rw [hf2_val]; unfold fold16Step; omega
  have hf2_0 : f2.toNat = 0 ↔ rawBe = 0 := by
    rw [hf2_val, fold16Step_eq_zero_iff, hf1_val, fold16Step_eq_zero_iff, hs32_props.2.1, h0]
  have hf2_mod : (256 * f2.toNat) % 65535 = rawBe % 65535 := by
    have hfm : f2.toNat % 65535 = leAcc.toNat % 65535 := by
      rw [hf2_val, fold16Step_mod, hf1_val, fold16Step_mod, hs32_props.2.2]
    rw [Nat.mul_mod, hfm, ← Nat.mul_mod, hm]
  -- Analyze Step 3 (16-bit byte-swap)
  let sw : BitVec 32 := ((f2 <<< 8) ||| (f2 >>> 8)) &&& 65535#32
  have hsw_val : sw.toNat = (f2.toNat % 256) * 256 + f2.toNat / 256 := by
    have hhi_lt : (f2 >>> 8).toNat < 256 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    have hsh_lt : f2.toNat * 2 ^ 8 < 2 ^ 32 := by omega
    have hor : ((f2 <<< 8) ||| (f2 >>> 8)).toNat = (f2 >>> 8).toNat + f2.toNat * 2 ^ 8 := by
      rw [BitVec.or_comm]
      exact toNat_or_disjoint_shift (f2 >>> 8) f2 8 hhi_lt hsh_lt
    simp only [sw, toNat_and_65535_32, hor, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hsw_lt : sw.toNat < 65536 := by rw [hsw_val]; omega
  have hsw_0 : sw.toNat = 0 ↔ rawBe = 0 := by rw [hsw_val]; omega
  have hsw_mod : sw.toNat % 65535 = rawBe % 65535 := by
    have h1 : sw.toNat % 65535 = (256 * f2.toNat) % 65535 := by rw [hsw_val]; omega
    rw [h1, hf2_mod]
  -- Analyze Step 4 (add init_sum and fold twice)
  let added : BitVec 64 := BitVec.zeroExtend 64 sw + initSum
  have hadded_val : added.toNat = sw.toNat + initSum.toNat := by
    simp only [added, BitVec.toNat_add, BitVec.toNat_setWidth]
    have hsw32 : sw.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hsw32]
    omega
  have hadded_le : added.toNat ≤ 65535 + (2 ^ 32 - 1) := by omega
  let g1 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.truncate 32 added &&& 65535#32) + (added >>> 16)
  have hg1_val : g1.toNat = fold16Step added.toNat := by
    have htr : (BitVec.truncate 32 added &&& 65535#32).toNat = added.toNat % 65536 := by
      rw [toNat_and_65535_32, BitVec.toNat_setWidth]
      omega
    simp only [g1, BitVec.toNat_add, BitVec.toNat_setWidth, htr, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, fold16Step]
    omega
  have hg1_le : g1.toNat ≤ 131070 := by rw [hg1_val]; unfold fold16Step; omega
  let g2 : BitVec 32 := (BitVec.truncate 32 g1 &&& 65535#32) + (BitVec.truncate 32 g1 >>> 16)
  have hg2_val : g2.toNat = fold16Step g1.toNat := by
    have htr : (BitVec.truncate 32 g1).toNat = g1.toNat := by
      simp only [BitVec.toNat_setWidth]; omega
    simp only [g2, BitVec.toNat_add, toNat_and_65535_32, BitVec.toNat_ushiftRight, htr,
      Nat.shiftRight_eq_div_pow, fold16Step]
    omega
  have hg2_lt : g2.toNat < 65536 := by rw [hg2_val]; unfold fold16Step; omega
  have hg2_eq : g2.toNat = fold16Three (initSum.toNat + rawBe) := by
    apply fold16_unique hg2_lt (fold16Three_lt (by omega))
    · rw [hg2_val, fold16Step_eq_zero_iff, hg1_val, fold16Step_eq_zero_iff,
          hadded_val, fold16Three_eq_zero_iff]
      omega
    · rw [hg2_val, fold16Step_mod, hg1_val, fold16Step_mod, hadded_val, fold16Three_mod,
          Nat.add_mod, hsw_mod, Nat.add_comm initSum.toNat rawBe]
      omega
  -- Analyze Step 5 (complement via XOR 0xFFFF)
  have hres_eq : BitVec.zeroExtend 64 (g2 ^^^ 65535#32) =
      BitVec.ofNat 64 g2.toNat ^^^ 65535#64 := by
    have h1 : BitVec.zeroExtend 64 (g2 ^^^ 65535#32) =
        BitVec.zeroExtend 64 g2 ^^^ BitVec.zeroExtend 64 65535#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
        Bool.and_xor_distrib_left]
    rw [h1]
    have hg2_z : BitVec.zeroExtend 64 g2 = BitVec.ofNat 64 g2.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hg2_z]
    rfl
  change BitVec.zeroExtend 64 (g2 ^^^ 65535#32) = _ ∧ (BitVec.zeroExtend 64 (g2 ^^^ 65535#32)).toNat < 65536
  rw [hres_eq, bv64_xor_65535_eq_sub hg2_lt, hg2_eq]
  refine ⟨rfl, ?_⟩
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## 2. Real Noble `.nssa` Source Program, AST & Soundness (`extractRfc1071Prog_sound`) -/

/-- Exact real Noble `.nssa` source string accepted by `pcc_mem.rs::parse_pcc_mem_ssa_function`. -/
def rfc1071NobleSsaSource : String :=
  "fn rfc1071_cksum_u8(buf.u8 %data, %n : i64, %init_sum : i64) -> i64 {\n" ++
  "  %raw = iterate %n (%i, %acc = %init_sum) {\n" ++
  "    %b = buf.load.u8 %data, %i\n" ++
  "    %is_odd = i64.and %i, 1\n" ++
  "    %term = if %is_odd {\n" ++
  "      yield %b\n" ++
  "    } else {\n" ++
  "      %b_hi = i64.shl %b, 8\n" ++
  "      yield %b_hi\n" ++
  "    }\n" ++
  "    %acc1 = i64.add %acc, %term\n" ++
  "    yield %acc1\n" ++
  "  }\n" ++
  "  %lo1 = i64.and %raw, 65535\n" ++
  "  %hi1 = i64.shr %raw, 16\n" ++
  "  %f1 = i64.add %lo1, %hi1\n" ++
  "  %lo2 = i64.and %f1, 65535\n" ++
  "  %hi2 = i64.shr %f1, 16\n" ++
  "  %f2 = i64.add %lo2, %hi2\n" ++
  "  %lo3 = i64.and %f2, 65535\n" ++
  "  %hi3 = i64.shr %f2, 16\n" ++
  "  %f3 = i64.add %lo3, %hi3\n" ++
  "  %res = i64.xor %f3, 65535\n" ++
  "  ret %res\n" ++
  "}\n"

/-- Exact `NobleMemSem.MemProgram` AST produced by `pcc_mem.rs::parse_pcc_mem_ssa_function`
and `emit_lean_mem_program` on `rfc1071NobleSsaSource`.
Positional args: `%data = var 0` (`%rdi`), `%n = var 1` (`%rsi`), `%init_sum = var 2` (`%rdx`). -/
def rfc1071NobleProg : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 1) [(5, .var 2)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .and (.var 4) (.imm 1#64),
        .ite 8 (.var 7) [] (.var 6) [.bin 9 .shl (.var 6) (.imm 8#64)] (.var 9),
        .bin 10 .add (.var 5) (.var 8)
      ] [.var 10] [3] 0,
      .bin 11 .and (.var 3) (.imm 65535#64),
      .bin 12 .shr (.var 3) (.imm 16#64),
      .bin 13 .add (.var 11) (.var 12),
      .bin 14 .and (.var 13) (.imm 65535#64),
      .bin 15 .shr (.var 13) (.imm 16#64),
      .bin 16 .add (.var 14) (.var 15),
      .bin 17 .and (.var 16) (.imm 65535#64),
      .bin 18 .shr (.var 16) (.imm 16#64),
      .bin 19 .add (.var 17) (.var 18),
      .bin 20 .xor (.var 19) (.imm 65535#64)
    ],
    ret := .var 20 }

/-- Witnessed SSA variable IDs for any recognized Noble `.nssa` RFC 1071 checksum program. -/
structure Rfc1071AstIds where
  rawId   : Nat
  iterId  : Nat
  accId   : Nat
  bId     : Nat
  oddId   : Nat
  termId  : Nat
  bHiId   : Nat
  acc1Id  : Nat
  lo1Id   : Nat
  hi1Id   : Nat
  f1Id    : Nat
  lo2Id   : Nat
  hi2Id   : Nat
  f2Id    : Nat
  lo3Id   : Nat
  hi3Id   : Nat
  f3Id    : Nat
  resId   : Nat
  deriving Repr, DecidableEq

private def matchRfc1071Loop (s : MemStmt) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match s with
  | .forLoop iterId (.var 1) [(accId, .var 2)] [s0, s1, s2, s3] [.var acc1Id'] [rawId] _ =>
      match s0, s1, s2, s3 with
      | .bufLoadU8 bId (.var 0) (.var iterId'),
        .bin oddId .and (.var iterId'') (.imm 1#64),
        .ite termId (.var oddId') [] (.var bId') [.bin bHiId .shl (.var bId'') (.imm 8#64)] (.var bHiId'),
        .bin acc1Id .add (.var accId') (.var termId') =>
          if iterId == iterId' && iterId == iterId'' &&
             oddId == oddId' && bId == bId' && bId == bId'' &&
             bHiId == bHiId' && accId == accId' && termId == termId' && acc1Id == acc1Id' &&
             iterId != 0 && accId != 0 && iterId != accId &&
             bId != iterId && bId != accId &&
             oddId != bId && oddId != accId &&
             termId != accId
          then some (rawId, iterId, accId, bId, oddId, termId, bHiId, acc1Id)
          else none
      | _, _, _, _ => none
  | _ => none

private def matchFoldStep (inId : Nat) (sLo sHi sAdd : MemStmt) : Option (Nat × Nat × Nat) :=
  match sLo, sHi, sAdd with
  | .bin loId .and (.var in1) (.imm 65535#64),
    .bin hiId .shr (.var in2) (.imm 16#64),
    .bin outId .add (.var loId') (.var hiId') =>
      if in1 == inId && in2 == inId && loId == loId' && hiId == hiId' &&
         loId != inId && hiId != loId
      then some (loId, hiId, outId)
      else none
  | _, _, _ => none

/-- Pure-kernel AST recognizer for Noble `.nssa` RFC 1071 checksum programs (`extractRfc1071Prog`).
Accepts `rfc1071NobleProg` and any alpha-renamed equivalent while rejecting tampered programs fail-closed. -/
def extractRfc1071Prog (prog : MemProgram) : Option Rfc1071AstIds :=
  match prog.stmts, prog.ret with
  | [sLoop, s1, s2, s3, s4, s5, s6, s7, s8, s9, .bin resId .xor (.var f3Id') (.imm 65535#64)],
    .var resId' =>
      if resId != resId' then none
      else do
        let (rawId, iterId, accId, bId, oddId, termId, bHiId, acc1Id) ← matchRfc1071Loop sLoop
        let (lo1Id, hi1Id, f1Id) ← matchFoldStep rawId s1 s2 s3
        let (lo2Id, hi2Id, f2Id) ← matchFoldStep f1Id s4 s5 s6
        let (lo3Id, hi3Id, f3Id) ← matchFoldStep f2Id s7 s8 s9
        if f3Id == f3Id' then
          some { rawId, iterId, accId, bId, oddId, termId, bHiId, acc1Id,
                 lo1Id, hi1Id, f1Id, lo2Id, hi2Id, f2Id, lo3Id, hi3Id, f3Id, resId }
        else
          none
  | _, _ => none

theorem extractRfc1071Prog_rfc1071NobleProg :
    extractRfc1071Prog rfc1071NobleProg =
      some { rawId := 3, iterId := 4, accId := 5, bId := 6, oddId := 7, termId := 8,
             bHiId := 9, acc1Id := 10, lo1Id := 11, hi1Id := 12, f1Id := 13,
             lo2Id := 14, hi2Id := 15, f2Id := 16, lo3Id := 17, hi3Id := 18,
             f3Id := 19, resId := 20 } := rfl

private theorem lookupMemEnv_ne {env : MemEnv} {k id : Nat} {v : BitVec 64} (hne : k ≠ id) :
    lookupMemEnv ((k, v) :: env) id = lookupMemEnv env id := by
  simp only [lookupMemEnv]
  have hb : Nat.beq k id = false := by
    cases h : Nat.beq k id
    · rfl
    · exact False.elim (hne (Nat.eq_of_beq_eq_true h))
  rw [hb]

private theorem lookupMemEnv_eq {env : MemEnv} {k : Nat} {v : BitVec 64} :
    lookupMemEnv ((k, v) :: env) k = v := by
  simp [lookupMemEnv]

private theorem rfc1071_noble_body_step
    (outerEnv : MemEnv) (ids : Rfc1071AstIds) (data : BitVec 64)
    (hdata : lookupMemEnv outerEnv 0 = data)
    (hi0 : ids.iterId ≠ 0) (ha0 : ids.accId ≠ 0) (hia : ids.iterId ≠ ids.accId)
    (hbi : ids.bId ≠ ids.iterId) (hba : ids.bId ≠ ids.accId)
    (hob : ids.oddId ≠ ids.bId) (hoa : ids.oddId ≠ ids.accId)
    (hta : ids.termId ≠ ids.accId)
    (i : Nat) (hi_lt : i < 2 ^ 30) (acc : BitVec 64) (mem : Mem) :
    let body := [
      MemStmt.bufLoadU8 ids.bId (.var 0) (.var ids.iterId),
      MemStmt.bin ids.oddId .and (.var ids.iterId) (.imm 1#64),
      MemStmt.ite ids.termId (.var ids.oddId) [] (.var ids.bId)
        [.bin ids.bHiId .shl (.var ids.bId) (.imm 8#64)] (.var ids.bHiId),
      MemStmt.bin ids.acc1Id .add (.var ids.accId) (.var ids.termId)
    ]
    evalLoopBodyStep outerEnv ids.iterId [ids.accId] body [.var ids.acc1Id]
      (BitVec.ofNat 64 i) ([acc], mem) =
    ([acc + BitVec.ofNat 64
        (if i % 2 = 0 then (mem (data + BitVec.ofNat 64 i)).toNat * 256
         else (mem (data + BitVec.ofNat 64 i)).toNat)], mem) := by
  dsimp only [evalLoopBodyStep, bindMany, evalMemStmts, evalMemStmt, evalMemOperand,
    evalMemBinOp, evalOperands, NobleMemSem.condMem_same]
  rw [lookupMemEnv_ne hi0, lookupMemEnv_ne ha0, hdata, lookupMemEnv_eq,
      lookupMemEnv_ne hbi, lookupMemEnv_eq, lookupMemEnv_eq,
      lookupMemEnv_ne hob, lookupMemEnv_eq, lookupMemEnv_eq,
      lookupMemEnv_ne hta, lookupMemEnv_ne hoa, lookupMemEnv_ne hba,
      lookupMemEnv_ne hia, lookupMemEnv_eq, lookupMemEnv_eq]
  -- Evaluate `(ofNat 64 i &&& 1#64) != 0#64`
  have hand1 : (BitVec.ofNat 64 i &&& 1#64).toNat = i % 2 := by
    rw [toNat_and_1, BitVec.toNat_ofNat]
    have : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
  have hb_toNat : (readU8Zext64 mem (data + BitVec.ofNat 64 i)).toNat =
      (mem (data + BitVec.ofNat 64 i)).toNat := by
    simp [readU8Zext64, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  have hb_lt : (mem (data + BitVec.ofNat 64 i)).toNat < 256 := (mem _).toBitVec.isLt
  by_cases heven : i % 2 = 0
  · have hcond : (BitVec.ofNat 64 i &&& 1#64 != 0#64) = false := by
      have hz : BitVec.ofNat 64 i &&& 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hand1, heven]; rfl
      rw [hz]; rfl
    simp only [hcond, Bool.cond_false, heven, ↓reduceIte, NobleMemSem.condMem_false]
    have hval : (readU8Zext64 mem (data + BitVec.ofNat 64 i) <<< (8#64 &&& 63#64)) =
        BitVec.ofNat 64 ((mem (data + BitVec.ofNat 64 i)).toNat * 256) := by
      apply BitVec.eq_of_toNat_eq
      change (readU8Zext64 mem (data + BitVec.ofNat 64 i) <<< (8 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb_toNat, BitVec.toNat_ofNat]
    rw [hval]
  · have hodd : i % 2 = 1 := by omega
    have hcond : (BitVec.ofNat 64 i &&& 1#64 != 0#64) = true := by
      have h1 : BitVec.ofNat 64 i &&& 1#64 = 1#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hand1, hodd]; rfl
      rw [h1]; rfl
    simp only [hcond, Bool.cond_true, heven, ↓reduceIte, NobleMemSem.condMem_true]
    have hval : readU8Zext64 mem (data + BitVec.ofNat 64 i) =
        BitVec.ofNat 64 (mem (data + BitVec.ofNat 64 i)).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [hb_toNat, BitVec.toNat_ofNat]
      omega
    rw [hval]

private theorem rfc1071_noble_loop_eval
    (outerEnv : MemEnv) (ids : Rfc1071AstIds) (data : BitVec 64)
    (hdata : lookupMemEnv outerEnv 0 = data)
    (hi0 : ids.iterId ≠ 0) (ha0 : ids.accId ≠ 0) (hia : ids.iterId ≠ ids.accId)
    (hbi : ids.bId ≠ ids.iterId) (hba : ids.bId ≠ ids.accId)
    (hob : ids.oddId ≠ ids.bId) (hoa : ids.oddId ≠ ids.accId)
    (hta : ids.termId ≠ ids.accId)
    (initSum : BitVec 64) (mem : Mem) (k : Nat) (hk : k < 2 ^ 30) :
    let body := [
      MemStmt.bufLoadU8 ids.bId (.var 0) (.var ids.iterId),
      MemStmt.bin ids.oddId .and (.var ids.iterId) (.imm 1#64),
      MemStmt.ite ids.termId (.var ids.oddId) [] (.var ids.bId)
        [.bin ids.bHiId .shl (.var ids.bId) (.imm 8#64)] (.var ids.bHiId),
      MemStmt.bin ids.acc1Id .add (.var ids.accId) (.var ids.termId)
    ]
    evalIterN (evalLoopBodyStep outerEnv ids.iterId [ids.accId] body [.var ids.acc1Id])
      k ([initSum], mem) =
    ([initSum + BitVec.ofNat 64 (specRawSumBe mem data k)], mem) := by
  dsimp only
  induction k with
  | zero =>
      simp [evalIterN, specRawSumBe, specRawSumBeFrom]
  | succ m ih =>
      rw [evalIterN_succ, ih (by omega)]
      have hstep := rfc1071_noble_body_step outerEnv ids data hdata hi0 ha0 hia hbi hba hob hoa hta
        m (by omega) (initSum + BitVec.ofNat 64 (specRawSumBe mem data m)) mem
      dsimp only at hstep
      rw [hstep]
      have hadd := specRawSumBeFrom_add mem data 0 m 1
      unfold specRawSumBe
      rw [hadd]
      simp only [Nat.zero_add, specRawSumBeFrom, Nat.add_zero]
      congr 1; congr 1
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [← Nat.add_mod]

private theorem evalFoldStep_sound {inId loId hiId outId : Nat} {sLo sHi sAdd : MemStmt}
    (h : matchFoldStep inId sLo sHi sAdd = some (loId, hiId, outId))
    (st : MemExecState) :
    let fin := evalMemStmtsUnbounded st [sLo, sHi, sAdd]
    let x := lookupMemEnv st.env inId
    fin.mem = st.mem ∧
    lookupMemEnv fin.env outId = (x &&& 65535#64) + (x >>> (16#64 &&& 63#64)) := by
  unfold matchFoldStep at h
  cases sLo <;> try (simp at h)
  cases sHi <;> try (simp at h)
  cases sAdd <;> try (simp at h)
  rename_i d1 o1 l1 r1 d2 o2 l2 r2 d3 o3 l3 r3
  cases o1 <;> try (simp at h)
  cases l1 <;> try (simp at h)
  cases r1 <;> try (simp at h)
  cases o2 <;> try (simp at h)
  cases l2 <;> try (simp at h)
  cases r2 <;> try (simp at h)
  cases o3 <;> try (simp at h)
  cases l3 <;> try (simp at h)
  cases r3 <;> try (simp at h)
  rename_i in1 v1 in2 v2 lo' hi'
  by_cases hv1 : v1 = 65535#64
  · subst hv1
    by_cases hv2 : v2 = 16#64
    · subst hv2
      split at h
      · rename_i he1 he2 he3
        simp only [MemStmt.bin.injEq, MemOperand.var.injEq, and_true, true_and] at he1 he2 he3
        rcases he1 with ⟨rfl, rfl⟩
        rcases he2 with ⟨rfl, rfl⟩
        rcases he3 with ⟨rfl, rfl, rfl⟩
        split at h
        · rename_i hc
          injection h with hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          rcases hc with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          subst h1 h2 h3 h4
          simp only [evalMemStmtsUnbounded, evalMemStmtUnbounded, evalMemOperand, evalMemBinOp]
          rw [lookupMemEnv_eq, lookupMemEnv_ne h5, lookupMemEnv_ne h6, lookupMemEnv_eq, lookupMemEnv_eq]
          exact ⟨trivial, rfl⟩
        · cases h
      · cases h
    · simp [hv2] at h
  · simp [hv1] at h

private theorem evalRfc1071Loop_sound {sLoop : MemStmt}
    {rawId iterId accId bId oddId termId bHiId acc1Id : Nat}
    (h : matchRfc1071Loop sLoop = some (rawId, iterId, accId, bId, oddId, termId, bHiId, acc1Id))
    (data n initSum rcx r8 r9 : BitVec 64) (mem0 : Mem) (hn : n.toNat < 2 ^ 30) :
    let st0 : MemExecState := { env := initMemEnv [data, n, initSum, rcx, r8, r9], mem := mem0 }
    let st1 := evalMemStmtUnbounded st0 sLoop
    st1.mem = mem0 ∧
    lookupMemEnv st1.env rawId = initSum + BitVec.ofNat 64 (specRawSumBe mem0 data n.toNat) := by
  unfold matchRfc1071Loop at h
  cases sLoop <;> try (simp at h)
  rename_i iv bop inits body yields dsts mu
  cases bop <;> try (simp at h)
  rename_i bp
  by_cases hbp : bp = 1
  · subst hbp
    rcases inits with _ | ⟨⟨ac, aop⟩, _ | _⟩ <;> try (simp at h)
    cases aop <;> try (simp at h)
    rename_i ap
    by_cases hap : ap = 2
    · subst hap
      rcases body with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> try (simp at h)
      rcases yields with _ | ⟨yo, _ | _⟩ <;> try (simp at h)
      cases yo <;> try (simp at h)
      rcases dsts with _ | ⟨rd, _ | _⟩ <;> try (simp at h)
      cases s0 <;> try (simp at h)
      cases s1 <;> try (simp at h)
      cases s2 <;> try (simp at h)
      cases s3 <;> try (simp at h)
      rename_i a1y bId0 bBase bIdx oddId0 oddOp oddL oddR termId0 termCond tStmts tY eStmts eY acc1Id0 accOp accL accR
      cases bBase <;> try (simp at h)
      cases bIdx <;> try (simp at h)
      cases oddOp <;> try (simp at h)
      cases oddL <;> try (simp at h)
      cases oddR <;> try (simp at h)
      cases termCond <;> try (simp at h)
      cases tStmts <;> try (simp at h)
      cases tY <;> try (simp at h)
      rcases eStmts with _ | ⟨es0, _ | _⟩ <;> try (simp at h)
      cases es0 <;> try (simp at h)
      cases eY <;> try (simp at h)
      cases accOp <;> try (simp at h)
      cases accL <;> try (simp at h)
      cases accR <;> try (simp at h)
      rename_i bb bi oi ov oc ty eId eOp eL eR ey al ar
      cases eOp <;> try (simp at h)
      cases eL <;> try (simp at h)
      cases eR <;> try (simp at h)
      rename_i el ev
      by_cases hbb : bb = 0
      · subst hbb
        by_cases hov : ov = 1#64
        · subst hov
          by_cases hev : ev = 8#64
          · subst hev
            split at h
            · rename_i he0 he1 he2 he3
              simp only [MemStmt.bufLoadU8.injEq, MemStmt.bin.injEq, MemStmt.ite.injEq,
                MemOperand.var.injEq, List.cons.injEq, and_true, true_and] at he0 he1 he2 he3
              rcases he0 with ⟨rfl, rfl⟩
              rcases he1 with ⟨rfl, rfl⟩
              rcases he2 with ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
              rcases he3 with ⟨rfl, rfl, rfl⟩
              split at h
              · rename_i hc
                injection h with hEq
                rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
                  hi0⟩, ha0⟩, hia⟩, hbi⟩, hba⟩, hob⟩, hoa⟩, hta⟩
                subst h1 h2 h3 h4 h5 h6 h7 h8 h9
                simp only [evalMemStmtUnbounded, evalMemOperand, initMemEnv, initMemEnvAux,
                  lookupMemEnv, List.map]
                have htrip : (if BitVec.slt 0#64 n then n.toNat else 0) = n.toNat := by
                  by_cases hn0 : n.toNat = 0
                  · split <;> omega
                  · have hslt : BitVec.slt 0#64 n = true := by
                      rw [BitVec.slt, decide_eq_true_iff]
                      have h0i : (0#64 : BitVec 64).toInt = 0 := rfl
                      have hni : n.toInt = (n.toNat : Int) := by
                        rw [BitVec.toInt_eq_toNat_cond]; simp; omega
                      omega
                    simp [hslt]
                rw [htrip]
                have hloop := rfc1071_noble_loop_eval
                  [(0, data), (1, n), (2, initSum), (3, rcx), (4, r8), (5, r9)]
                  { rawId := rawId, iterId := iterId, accId := accId, bId := bId, oddId := oddId,
                    termId := termId, bHiId := bHiId, acc1Id := acc1Id,
                    lo1Id := 0, hi1Id := 0, f1Id := 0, lo2Id := 0, hi2Id := 0, f2Id := 0,
                    lo3Id := 0, hi3Id := 0, f3Id := 0, resId := 0 }
                  data rfl hi0 ha0 hia hbi hba hob hoa hta initSum mem0 n.toNat hn
                dsimp only at hloop
                rw [hloop]
                simp only [bindMany, lookupMemEnv_eq]
                exact ⟨trivial, trivial⟩
              · cases h
            · cases h
          · simp [hev] at h
        · simp [hov] at h
      · simp [hbb] at h
    · simp [hap] at h
  · simp [hbp] at h

/-- Soundness of the pure-kernel Noble `.nssa` RFC 1071 AST recognizer:
any program accepted by `extractRfc1071Prog` evaluates under `evalMemProgramUnbounded` to the
EXACT RFC 1071 16-bit checksum `specRfc1071CksumBv` with zero memory writes (`mem = mem0`). -/
theorem extractRfc1071Prog_sound {prog : MemProgram} {ids : Rfc1071AstIds}
    (hext : extractRfc1071Prog prog = some ids)
    (data n initSum rcx r8 r9 : BitVec 64) (mem0 : Mem)
    (hn : n.toNat < 2 ^ 30) (hinit : initSum.toNat < 2 ^ 32) :
    evalMemProgramUnbounded prog [data, n, initSum, rcx, r8, r9] mem0 =
      { retVal := specRfc1071CksumBv mem0 data n.toNat initSum.toNat, mem := mem0 } := by
  unfold extractRfc1071Prog at hext
  rcases prog with ⟨stmts, retOp⟩
  dsimp only at hext
  rcases stmts with _ | ⟨sLoop, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨s9, _ | ⟨sXor, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hext)
  cases sXor <;> try (simp at hext)
  rename_i resId xop xl xr
  cases xop <;> try (simp at hext)
  cases xl <;> try (simp at hext)
  cases xr <;> try (simp at hext)
  rename_i f3Id' ximm
  cases retOp <;> try (simp at hext)
  rename_i resId'
  by_cases hximm : ximm = 65535#64
  · subst hximm
    by_cases hres : resId = resId'
    · subst hres
      simp only [↓reduceIte, Option.bind] at hext
      cases hL : matchRfc1071Loop sLoop with
      | none => simp [hL] at hext
      | some pL =>
          rcases pL with ⟨rawId, iterId, accId, bId, oddId, termId, bHiId, acc1Id⟩
          simp only [hL] at hext
          cases hF1 : matchFoldStep rawId s1 s2 s3 with
          | none => simp [hF1] at hext
          | some p1 =>
              rcases p1 with ⟨lo1Id, hi1Id, f1Id⟩
              simp only [hF1] at hext
              cases hF2 : matchFoldStep f1Id s4 s5 s6 with
              | none => simp [hF2] at hext
              | some p2 =>
                  rcases p2 with ⟨lo2Id, hi2Id, f2Id⟩
                  simp only [hF2] at hext
                  cases hF3 : matchFoldStep f2Id s7 s8 s9 with
                  | none => simp [hF3] at hext
                  | some p3 =>
                      rcases p3 with ⟨lo3Id, hi3Id, f3Id⟩
                      simp only [hF3] at hext
                      by_cases hf3 : f3Id = f3Id'
                      · subst hf3
                        have hloop := evalRfc1071Loop_sound hL data n initSum rcx r8 r9 mem0 hn
                        dsimp only at hloop
                        let st0 : MemExecState := { env := initMemEnv [data, n, initSum, rcx, r8, r9], mem := mem0 }
                        let st1 := evalMemStmtUnbounded st0 sLoop
                        have hf1 := evalFoldStep_sound hF1 st1
                        let st2 := evalMemStmtsUnbounded st1 [s1, s2, s3]
                        have hf2 := evalFoldStep_sound hF2 st2
                        let st3 := evalMemStmtsUnbounded st2 [s4, s5, s6]
                        have hf3s := evalFoldStep_sound hF3 st3
                        let st4 := evalMemStmtsUnbounded st3 [s7, s8, s9]
                        have hstmts : evalMemStmtsUnbounded st0 [sLoop, s1, s2, s3, s4, s5, s6, s7, s8, s9,
                            .bin resId .xor (.var f3Id) (.imm 65535#64)] =
                            evalMemStmtUnbounded st4 (.bin resId .xor (.var f3Id) (.imm 65535#64)) := rfl
                        simp only [evalMemProgramUnbounded]
                        change ({ retVal := evalMemOperand (evalMemStmtsUnbounded st0 _).env (.var resId),
                                  mem := (evalMemStmtsUnbounded st0 _).mem } : MemEvalResult) = _
                        rw [hstmts]
                        simp only [evalMemStmtUnbounded, evalMemOperand, evalMemBinOp, lookupMemEnv_eq]
                        have hmem_eq : st4.mem = mem0 := by
                          rw [hf3s.1, hf2.1, hf1.1, hloop.1]
                        have hraw_lt : specRawSumBe mem0 data n.toNat < 2 ^ 46 := specRawSumBe_lt mem0 data n.toNat hn
                        let rawBv : BitVec 64 := initSum + BitVec.ofNat 64 (specRawSumBe mem0 data n.toNat)
                        have hraw_nat : rawBv.toNat = initSum.toNat + specRawSumBe mem0 data n.toNat := by
                          simp only [rawBv, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        have hstep_bv : ∀ x : BitVec 64,
                            ((x &&& 65535#64) + (x >>> (16#64 &&& 63#64))).toNat = fold16Step x.toNat := by
                          intro x
                          change ((x &&& 65535#64) + (x >>> (16 : Nat))).toNat = fold16Step x.toNat
                          simp only [BitVec.toNat_add, toNat_and_65535, BitVec.toNat_ushiftRight,
                            Nat.shiftRight_eq_div_pow, fold16Step]
                          have := x.isLt; omega
                        have hf3_val : lookupMemEnv st4.env f3Id =
                            (((rawBv &&& 65535#64) + (rawBv >>> (16#64 &&& 63#64)) &&& 65535#64) +
                             (((rawBv &&& 65535#64) + (rawBv >>> (16#64 &&& 63#64))) >>> (16#64 &&& 63#64)) &&& 65535#64) +
                            ((((rawBv &&& 65535#64) + (rawBv >>> (16#64 &&& 63#64)) &&& 65535#64) +
                              (((rawBv &&& 65535#64) + (rawBv >>> (16#64 &&& 63#64))) >>> (16#64 &&& 63#64))) >>> (16#64 &&& 63#64)) := by
                          rw [hf3s.2, hf2.2, hf1.2, hloop.2]
                        let f3Bv := lookupMemEnv st4.env f3Id
                        have hf3_nat : f3Bv.toNat = fold16Three (initSum.toNat + specRawSumBe mem0 data n.toNat) := by
                          change (lookupMemEnv st4.env f3Id).toNat = _
                          rw [hf3_val, hstep_bv, hstep_bv, hstep_bv, hraw_nat]; rfl
                        have hf3_lt : f3Bv.toNat < 65536 := by
                          rw [hf3_nat]; exact fold16Three_lt (by omega)
                        have hf3_eq : lookupMemEnv st4.env f3Id = BitVec.ofNat 64 f3Bv.toNat := by
                          apply BitVec.eq_of_toNat_eq; simp [f3Bv]
                        rw [hmem_eq]
                        congr 1
                        rw [hf3_eq, bv64_xor_65535_eq_sub hf3_lt, hf3_nat]
                        rfl
                      · simp [hf3] at hext
    · simp [hres] at hext
  · simp [hximm] at hext

/-- Direct specialization: `evalMemProgramUnbounded rfc1071NobleProg` equals `specRfc1071CksumBv`. -/
theorem eval_rfc1071NobleProg_eq
    (data n initSum rcx r8 r9 : BitVec 64) (mem0 : Mem)
    (hn : n.toNat < 2 ^ 30) (hinit : initSum.toNat < 2 ^ 32) :
    evalMemProgramUnbounded rfc1071NobleProg [data, n, initSum, rcx, r8, r9] mem0 =
      { retVal := specRfc1071CksumBv mem0 data n.toNat initSum.toNat, mem := mem0 } :=
  extractRfc1071Prog_sound extractRfc1071Prog_rfc1071NobleProg data n initSum rcx r8 r9 mem0 hn hinit

/-! ## 3. Exact Standalone PIC x86_64 Machine Bytes (`rfc1071CksumBytes`, 215 bytes) -/

/-- Segment 0 (`0x00..0x30`, 49 bytes): prologue + 32-byte carry-chain main loop. -/
private def cksumSeg0 : List UInt8 := [
  0x31, 0xC0,                         -- 0x00: xor eax, eax
  0x45, 0x31, 0xC0,                   -- 0x02: xor r8d, r8d
  0x49, 0x89, 0xF1,                   -- 0x05: mov r9, rsi
  0x49, 0x83, 0xE1, 0xE0,             -- 0x08: and r9, -32
  0x4D, 0x39, 0xC8,                   -- 0x0C: cmp r8, r9
  0x73, 0x20,                         -- 0x0F: jae 0x31
  0x4A, 0x03, 0x04, 0x07,             -- 0x11: add rax, [rdi + r8]
  0x4A, 0x13, 0x44, 0x07, 0x08,       -- 0x15: adc rax, [rdi + r8 + 8]
  0x4A, 0x13, 0x44, 0x07, 0x10,       -- 0x1A: adc rax, [rdi + r8 + 16]
  0x4A, 0x13, 0x44, 0x07, 0x18,       -- 0x1F: adc rax, [rdi + r8 + 24]
  0x48, 0x83, 0xD0, 0x00,             -- 0x24: adc rax, 0
  0x49, 0x83, 0xC0, 0x20,             -- 0x28: add r8, 32
  0x4D, 0x39, 0xC8,                   -- 0x2C: cmp r8, r9
  0x72, 0xE0                          -- 0x2F: jb 0x11
]

/-- Segment 1 (`0x31..0x6E`, 62 bytes): 8-byte and 2-byte tail loops. -/
private def cksumSeg1 : List UInt8 := [
  0x49, 0x89, 0xF1,                   -- 0x31: mov r9, rsi
  0x49, 0x83, 0xE1, 0xF8,             -- 0x34: and r9, -8
  0x4D, 0x39, 0xC8,                   -- 0x38: cmp r8, r9
  0x73, 0x11,                         -- 0x3B: jae 0x4E
  0x4A, 0x03, 0x04, 0x07,             -- 0x3D: add rax, [rdi + r8]
  0x48, 0x83, 0xD0, 0x00,             -- 0x41: adc rax, 0
  0x49, 0x83, 0xC0, 0x08,             -- 0x45: add r8, 8
  0x4D, 0x39, 0xC8,                   -- 0x49: cmp r8, r9
  0x72, 0xEF,                         -- 0x4C: jb 0x3D
  0x49, 0x89, 0xF1,                   -- 0x4E: mov r9, rsi
  0x49, 0x83, 0xE1, 0xFE,             -- 0x51: and r9, -2
  0x4D, 0x39, 0xC8,                   -- 0x55: cmp r8, r9
  0x73, 0x15,                         -- 0x58: jae 0x6F
  0x42, 0x0F, 0xB7, 0x0C, 0x07,       -- 0x5A: movzx ecx, word ptr [rdi + r8]
  0x48, 0x01, 0xC8,                   -- 0x5F: add rax, rcx
  0x48, 0x83, 0xD0, 0x00,             -- 0x62: adc rax, 0
  0x49, 0x83, 0xC0, 0x02,             -- 0x66: add r8, 2
  0x4D, 0x39, 0xC8,                   -- 0x6A: cmp r8, r9
  0x72, 0xEB                          -- 0x6D: jb 0x5A
]

/-- Segment 2 (`0x6F..0xA3`, 53 bytes): 1-byte odd tail + 64->32->16 fold. -/
private def cksumSeg2 : List UInt8 := [
  0x49, 0x39, 0xF0,                   -- 0x6F: cmp r8, rsi
  0x73, 0x0C,                         -- 0x72: jae 0x80
  0x42, 0x0F, 0xB6, 0x0C, 0x07,       -- 0x74: movzx ecx, byte ptr [rdi + r8]
  0x48, 0x01, 0xC8,                   -- 0x79: add rax, rcx
  0x48, 0x83, 0xD0, 0x00,             -- 0x7C: adc rax, 0
  0x48, 0x89, 0xC1,                   -- 0x80: mov rcx, rax
  0x48, 0xC1, 0xE9, 0x20,             -- 0x83: shr rcx, 32
  0x01, 0xC8,                         -- 0x87: add eax, ecx
  0x83, 0xD0, 0x00,                   -- 0x89: adc eax, 0
  0x89, 0xC1,                         -- 0x8C: mov ecx, eax
  0xC1, 0xE9, 0x10,                   -- 0x8E: shr ecx, 16
  0x25, 0xFF, 0xFF, 0x00, 0x00,       -- 0x91: and eax, 0xFFFF
  0x01, 0xC8,                         -- 0x96: add eax, ecx
  0x89, 0xC1,                         -- 0x98: mov ecx, eax
  0xC1, 0xE9, 0x10,                   -- 0x9A: shr ecx, 16
  0x25, 0xFF, 0xFF, 0x00, 0x00,       -- 0x9D: and eax, 0xFFFF
  0x01, 0xC8                          -- 0xA2: add eax, ecx
]

/-- Segment 3 (`0xA4..0xD6`, 51 bytes): 16-bit byte-swap + add `init_sum` + fold + complement + `ret`. -/
private def cksumSeg3 : List UInt8 := [
  0x89, 0xC1,                         -- 0xA4: mov ecx, eax
  0xC1, 0xE9, 0x08,                   -- 0xA6: shr ecx, 8
  0xC1, 0xE0, 0x08,                   -- 0xA9: shl eax, 8
  0x09, 0xC8,                         -- 0xAC: or eax, ecx
  0x25, 0xFF, 0xFF, 0x00, 0x00,       -- 0xAE: and eax, 0xFFFF
  0x48, 0x01, 0xD0,                   -- 0xB3: add rax, rdx
  0x48, 0x89, 0xC1,                   -- 0xB6: mov rcx, rax
  0x48, 0xC1, 0xE9, 0x10,             -- 0xB9: shr rcx, 16
  0x25, 0xFF, 0xFF, 0x00, 0x00,       -- 0xBD: and eax, 0xFFFF
  0x48, 0x01, 0xC8,                   -- 0xC2: add rax, rcx
  0x89, 0xC1,                         -- 0xC5: mov ecx, eax
  0xC1, 0xE9, 0x10,                   -- 0xC7: shr ecx, 16
  0x25, 0xFF, 0xFF, 0x00, 0x00,       -- 0xCA: and eax, 0xFFFF
  0x01, 0xC8,                         -- 0xCF: add eax, ecx
  0x35, 0xFF, 0xFF, 0x00, 0x00,       -- 0xD1: xor eax, 0xFFFF
  0xC3                                -- 0xD6: ret
]

/-- Exact 215-byte standalone PIC x86_64 `.text` machine code of `noble_rfc1071_cksum_u8`
(zero `.rodata`, zero relocations, zero stack spills, zero callee-saved clobbers, zero writes;
32B unrolled 4x8B carry-chain main loop + 8B/2B/1B tails + 64->32->16 fold + 16-bit byte-swap +
`init_sum` fold + complement). Verified by Clang 21.1.8 + `llvm-objdump -d`. -/
def rfc1071CksumBytes : List UInt8 :=
  cksumSeg0 ++ cksumSeg1 ++ cksumSeg2 ++ cksumSeg3

/-! ## 4. Byte-Level x86_64 Decoder & Frame-Checked Execution Semantics -/

/-- Decoded x86_64 scalar instructions used by `noble_rfc1071_cksum_u8`.
Read-only instruction set: zero memory stores, zero stack writes, zero callee-saved touches. -/
inductive CksumInstr where
  | xor32RR     (dst src : Reg)
  | mov64RR     (dst src : Reg)
  | mov32RR     (dst src : Reg)
  | and64RI8    (dst : Reg) (imm : BitVec 64)
  | and32EaxI32 (imm : BitVec 32)
  | xor32EaxI32 (imm : BitVec 32)
  | add64RI8    (dst : Reg) (imm : BitVec 64)
  | adc64RI8    (dst : Reg) (imm : BitVec 64)
  | adc32RI8    (dst : Reg) (imm : BitVec 32)
  | add64RR     (dst src : Reg)
  | add32RR     (dst src : Reg)
  | or32RR      (dst src : Reg)
  | cmp64RR     (lhs rhs : Reg)
  | shr64RI8    (dst : Reg) (cnt : Nat)
  | shr32RI8    (dst : Reg) (cnt : Nat)
  | shl32RI8    (dst : Reg) (cnt : Nat)
  | add64RM     (dst base idx : Reg) (disp : BitVec 64)
  | adc64RM     (dst base idx : Reg) (disp : BitVec 64)
  | movzx32RM16 (dst base idx : Reg) (disp : BitVec 64)
  | movzx32RM8  (dst base idx : Reg) (disp : BitVec 64)
  | jae         (targetPc : Nat)
  | jb          (targetPc : Nat)
  | ret
  deriving Repr, DecidableEq

structure DecodedCksumInstr where
  offset : Nat
  nextPc : Nat
  instr  : CksumInstr
  deriving Repr, DecidableEq

private def getByteAt (bs : Array UInt8) (i : Nat) : Option UInt8 :=
  bs.toList[i]?

private def readU32LeFrom (get : Nat → Option UInt8) (pc : Nat) : Option (BitVec 32) := do
  let b0 ← get pc
  let b1 ← get (pc + 1)
  let b2 ← get (pc + 2)
  let b3 ← get (pc + 3)
  pure (BitVec.zeroExtend 32 b0.toBitVec |||
        (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
        (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
        (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32))

private def regOf4 (hi : Bool) (lo3 : Nat) : Reg :=
  match hi, lo3 with
  | false, 0 => .rax | false, 1 => .rcx | false, 2 => .rdx | false, 3 => .rbx
  | false, 4 => .rsp | false, 5 => .rbp | false, 6 => .rsi | false, _ => .rdi
  | true,  0 => .r8  | true,  1 => .r9  | true,  2 => .r10 | true,  3 => .r11
  | true,  4 => .r12 | true,  5 => .r13 | true,  6 => .r14 | true,  _ => .r15

private def resolveRel8 (nextPc : Nat) (b : UInt8) : Option Nat :=
  let n := b.toNat
  if n < 128 then
    some (nextPc + n)
  else
    let back := 256 - n
    if back ≤ nextPc then some (nextPc - back) else none

/-- Decode SIB `[base + idx + disp]` with `scale = 1` and `mod ∈ {0, 1}`. -/
private def decodeSibMemFrom (get : Nat → Option UInt8) (pos : Nat) (mod rm : Nat)
    (rexX rexB : Bool) : Option (Reg × Reg × BitVec 64 × Nat) := do
  if rm != 4 then none
  let sib ← get pos
  let scale := sib.toNat / 64
  let idx3  := (sib.toNat / 8) % 8
  let base3 := sib.toNat % 8
  if scale != 0 then none
  if !rexX && idx3 == 4 then none
  if mod == 0 then
    if base3 == 5 then none
    pure (regOf4 rexB base3, regOf4 rexX idx3, 0#64, pos + 1)
  else if mod == 1 then
    let d8 ← get (pos + 1)
    pure (regOf4 rexB base3, regOf4 rexX idx3, BitVec.signExtend 64 d8.toBitVec, pos + 2)
  else
    none

/-- Byte-level x86_64 instruction decoder parameterized by byte-reader `get`.
Reads at most `get (pc + k)` for `k ∈ {0..5}` and rejects any unknown encoding fail-closed. -/
def decodeCksumInstrFrom (get : Nat → Option UInt8) (pc : Nat) : Option DecodedCksumInstr := do
  let b0 ← get pc
  let (hasRex, rexW, rexR, rexX, rexB, opPos) :=
    if b0.toNat / 16 == 4 then
      (true, (b0.toNat / 8) % 2 == 1, (b0.toNat / 4) % 2 == 1,
       (b0.toNat / 2) % 2 == 1, b0.toNat % 2 == 1, pc + 1)
    else
      (false, false, false, false, false, pc)
  let op ← get opPos
  if op == 0xC3 && !hasRex then
    pure ⟨pc, opPos + 1, .ret⟩
  else if op == 0x72 && !hasRex then
    let rel ← get (opPos + 1)
    let tgt ← resolveRel8 (opPos + 2) rel
    pure ⟨pc, opPos + 2, .jb tgt⟩
  else if op == 0x73 && !hasRex then
    let rel ← get (opPos + 1)
    let tgt ← resolveRel8 (opPos + 2) rel
    pure ⟨pc, opPos + 2, .jae tgt⟩
  else if op == 0x25 && !hasRex then
    let imm ← readU32LeFrom get (opPos + 1)
    pure ⟨pc, opPos + 5, .and32EaxI32 imm⟩
  else if op == 0x35 && !hasRex then
    let imm ← readU32LeFrom get (opPos + 1)
    pure ⟨pc, opPos + 5, .xor32EaxI32 imm⟩
  else if op == 0x0F then
    let op2 ← get (opPos + 1)
    let modrm ← get (opPos + 2)
    let mod := modrm.toNat / 64
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    if op2 == 0xB6 && !rexW then
      let (base, idx, disp, nextPc) ← decodeSibMemFrom get (opPos + 3) mod rm3 rexX rexB
      pure ⟨pc, nextPc, .movzx32RM8 (regOf4 rexR reg3) base idx disp⟩
    else if op2 == 0xB7 && !rexW then
      let (base, idx, disp, nextPc) ← decodeSibMemFrom get (opPos + 3) mod rm3 rexX rexB
      pure ⟨pc, nextPc, .movzx32RM16 (regOf4 rexR reg3) base idx disp⟩
    else
      none
  else if op == 0x03 && rexW then
    let modrm ← get (opPos + 1)
    let mod := modrm.toNat / 64
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    let (base, idx, disp, nextPc) ← decodeSibMemFrom get (opPos + 2) mod rm3 rexX rexB
    pure ⟨pc, nextPc, .add64RM (regOf4 rexR reg3) base idx disp⟩
  else if op == 0x13 && rexW then
    let modrm ← get (opPos + 1)
    let mod := modrm.toNat / 64
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    let (base, idx, disp, nextPc) ← decodeSibMemFrom get (opPos + 2) mod rm3 rexX rexB
    pure ⟨pc, nextPc, .adc64RM (regOf4 rexR reg3) base idx disp⟩
  else if op == 0x31 && !rexW then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    pure ⟨pc, opPos + 2, .xor32RR (regOf4 rexB rm3) (regOf4 rexR reg3)⟩
  else if op == 0x89 then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    let dst := regOf4 rexB rm3
    let src := regOf4 rexR reg3
    pure ⟨pc, opPos + 2, if rexW then .mov64RR dst src else .mov32RR dst src⟩
  else if op == 0x01 then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    let dst := regOf4 rexB rm3
    let src := regOf4 rexR reg3
    pure ⟨pc, opPos + 2, if rexW then .add64RR dst src else .add32RR dst src⟩
  else if op == 0x09 && !rexW then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    pure ⟨pc, opPos + 2, .or32RR (regOf4 rexB rm3) (regOf4 rexR reg3)⟩
  else if op == 0x39 && rexW then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    pure ⟨pc, opPos + 2, .cmp64RR (regOf4 rexB rm3) (regOf4 rexR reg3)⟩
  else if op == 0x83 then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    let imm8 ← get (opPos + 2)
    let dst := regOf4 rexB rm3
    if reg3 == 0 && rexW then
      pure ⟨pc, opPos + 3, .add64RI8 dst (BitVec.signExtend 64 imm8.toBitVec)⟩
    else if reg3 == 2 && rexW then
      pure ⟨pc, opPos + 3, .adc64RI8 dst (BitVec.signExtend 64 imm8.toBitVec)⟩
    else if reg3 == 2 && !rexW then
      pure ⟨pc, opPos + 3, .adc32RI8 dst (BitVec.signExtend 32 imm8.toBitVec)⟩
    else if reg3 == 4 && rexW then
      pure ⟨pc, opPos + 3, .and64RI8 dst (BitVec.signExtend 64 imm8.toBitVec)⟩
    else
      none
  else if op == 0xC1 then
    let modrm ← get (opPos + 1)
    if modrm.toNat / 64 != 3 then none
    let reg3 := (modrm.toNat / 8) % 8
    let rm3 := modrm.toNat % 8
    let cnt ← get (opPos + 2)
    let dst := regOf4 rexB rm3
    if reg3 == 4 && !rexW then
      pure ⟨pc, opPos + 3, .shl32RI8 dst (cnt.toNat % 32)⟩
    else if reg3 == 5 && rexW then
      pure ⟨pc, opPos + 3, .shr64RI8 dst (cnt.toNat % 64)⟩
    else if reg3 == 5 && !rexW then
      pure ⟨pc, opPos + 3, .shr32RI8 dst (cnt.toNat % 32)⟩
    else
      none
  else
    none

/-- Byte-level x86_64 instruction decoder at `pc` in `bs`. -/
def decodeCksumInstrAtArr (bs : Array UInt8) (pc : Nat) : Option DecodedCksumInstr :=
  decodeCksumInstrFrom (getByteAt bs) pc

def decodeCksumProgLoop (bs : Array UInt8) : Nat → Nat → Option (List DecodedCksumInstr)
  | 0, pc => if pc == bs.size then some [] else none
  | fuel + 1, pc =>
      if pc == bs.size then some []
      else
        match decodeCksumInstrAtArr bs pc with
        | none => none
        | some d =>
            if pc < d.nextPc then
              match decodeCksumProgLoop bs fuel d.nextPc with
              | none => none
              | some rest => some (d :: rest)
            else
              none

/-- Total fail-closed byte-level decoder for standalone PIC checksum binaries. -/
def decodeCksumProgram (bs : List UInt8) : Option (List DecodedCksumInstr) :=
  let arr : Array UInt8 := Array.mk bs
  decodeCksumProgLoop arr arr.size 0

/-- Architectural machine state for pure read-only x86_64 checksum execution. -/
structure CksumState where
  rax      : BitVec 64
  rcx      : BitVec 64
  rdx      : BitVec 64
  rbx      : BitVec 64
  rsp      : BitVec 64
  rbp      : BitVec 64
  rsi      : BitVec 64
  rdi      : BitVec 64
  r8       : BitVec 64
  r9       : BitVec 64
  r10      : BitVec 64
  r11      : BitVec 64
  r12      : BitVec 64
  r13      : BitVec 64
  r14      : BitVec 64
  r15      : BitVec 64
  flags    : Flags
  mem      : Mem
  rsp0     : BitVec 64
  retAddr  : BitVec 64
  readable : List MemRange
  fault    : Bool

@[simp] def CksumState.getReg (st : CksumState) : Reg → BitVec 64
  | .rax => st.rax | .rcx => st.rcx | .rdx => st.rdx | .rbx => st.rbx
  | .rsp => st.rsp | .rbp => st.rbp | .rsi => st.rsi | .rdi => st.rdi
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11
  | .r12 => st.r12 | .r13 => st.r13 | .r14 => st.r14 | .r15 => st.r15

@[simp] def CksumState.setReg (st : CksumState) (r : Reg) (v : BitVec 64) : CksumState :=
  match r with
  | .rax => { st with rax := v } | .rcx => { st with rcx := v }
  | .rdx => { st with rdx := v } | .rbx => { st with rbx := v }
  | .rsp => { st with rsp := v } | .rbp => { st with rbp := v }
  | .rsi => { st with rsi := v } | .rdi => { st with rdi := v }
  | .r8  => { st with r8  := v } | .r9  => { st with r9  := v }
  | .r10 => { st with r10 := v } | .r11 => { st with r11 := v }
  | .r12 => { st with r12 := v } | .r13 => { st with r13 := v }
  | .r14 => { st with r14 := v } | .r15 => { st with r15 := v }

@[simp] def CksumState.setReg32 (st : CksumState) (r : Reg) (v : BitVec 32) : CksumState :=
  st.setReg r (BitVec.zeroExtend 64 v)

@[simp] def initCksumState (init : MemAbiInitState) : CksumState :=
  { rax := init.rax0, rcx := init.rcx, rdx := init.rdx, rbx := init.rbx0,
    rsp := init.rsp0, rbp := init.rbp0, rsi := init.rsi, rdi := init.rdi,
    r8 := init.r8_0, r9 := init.r9_0, r10 := init.r10_0, r11 := init.r11_0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    flags := { zf := init.zf0, sf := init.sf0, of := init.of0, cf := init.cf0 },
    mem := init.mem0, rsp0 := init.rsp0, retAddr := init.retAddr,
    readable := init.readable, fault := false }

@[simp] def cksumFlagsLogic64 (res : BitVec 64) : Flags :=
  { zf := some (res == 0#64), sf := some (res.msb), of := some false, cf := some false }

@[simp] def cksumFlagsLogic32 (res : BitVec 32) : Flags :=
  { zf := some (res == 0#32), sf := some (res.msb), of := some false, cf := some false }

@[simp] def cksumFlagsAdd64 (a b : BitVec 64) (cIn : Nat) : Flags :=
  let total := a.toNat + b.toNat + cIn
  let res := BitVec.ofNat 64 total
  { zf := some (res == 0#64), sf := some (res.msb),
    of := none, cf := some (decide (2 ^ 64 ≤ total)) }

@[simp] def cksumFlagsAdd32 (a b : BitVec 32) (cIn : Nat) : Flags :=
  let total := a.toNat + b.toNat + cIn
  let res := BitVec.ofNat 32 total
  { zf := some (res == 0#32), sf := some (res.msb),
    of := none, cf := some (decide (2 ^ 32 ≤ total)) }

@[simp] def cksumFlagsCmp64 (lhs rhs : BitVec 64) : Flags :=
  let res := lhs - rhs
  { zf := some (res == 0#64), sf := some (res.msb),
    of := none, cf := some (BitVec.ult lhs rhs) }

@[simp] def cksumFlagsShift64 (res : BitVec 64) : Flags :=
  { zf := some (res == 0#64), sf := some (res.msb), of := none, cf := none }

@[simp] def cksumFlagsShift32 (res : BitVec 32) : Flags :=
  { zf := some (res == 0#32), sf := some (res.msb), of := none, cf := none }

/-- Single-instruction architectural transition returning `(nextPc, nextState)`.
Every memory read is strictly checked against `st.readable`; any OOB read or poison-CF use
sets sticky `fault := true`. Zero memory writes exist. -/
@[simp] def execCksumInstr (nextPc : Nat) (st : CksumState) : CksumInstr → Nat × CksumState
  | .xor32RR dst src =>
      let res := BitVec.truncate 32 (st.getReg dst) ^^^ BitVec.truncate 32 (st.getReg src)
      (nextPc, { st.setReg32 dst res with flags := cksumFlagsLogic32 res })
  | .mov64RR dst src =>
      (nextPc, st.setReg dst (st.getReg src))
  | .mov32RR dst src =>
      (nextPc, st.setReg32 dst (BitVec.truncate 32 (st.getReg src)))
  | .and64RI8 dst imm =>
      let res := st.getReg dst &&& imm
      (nextPc, { st.setReg dst res with flags := cksumFlagsLogic64 res })
  | .and32EaxI32 imm =>
      let res := BitVec.truncate 32 st.rax &&& imm
      (nextPc, { st.setReg32 .rax res with flags := cksumFlagsLogic32 res })
  | .xor32EaxI32 imm =>
      let res := BitVec.truncate 32 st.rax ^^^ imm
      (nextPc, { st.setReg32 .rax res with flags := cksumFlagsLogic32 res })
  | .add64RI8 dst imm =>
      let a := st.getReg dst
      let res := a + imm
      (nextPc, { st.setReg dst res with flags := cksumFlagsAdd64 a imm 0 })
  | .adc64RI8 dst imm =>
      match st.flags.cf with
      | none => (nextPc, { st with fault := true })
      | some cf =>
          let cIn := if cf then 1 else 0
          let a := st.getReg dst
          let res := BitVec.ofNat 64 (a.toNat + imm.toNat + cIn)
          (nextPc, { st.setReg dst res with flags := cksumFlagsAdd64 a imm cIn })
  | .adc32RI8 dst imm =>
      match st.flags.cf with
      | none => (nextPc, { st with fault := true })
      | some cf =>
          let cIn := if cf then 1 else 0
          let a := BitVec.truncate 32 (st.getReg dst)
          let res := BitVec.ofNat 32 (a.toNat + imm.toNat + cIn)
          (nextPc, { st.setReg32 dst res with flags := cksumFlagsAdd32 a imm cIn })
  | .add64RR dst src =>
      let a := st.getReg dst
      let b := st.getReg src
      let res := a + b
      (nextPc, { st.setReg dst res with flags := cksumFlagsAdd64 a b 0 })
  | .add32RR dst src =>
      let a := BitVec.truncate 32 (st.getReg dst)
      let b := BitVec.truncate 32 (st.getReg src)
      let res := a + b
      (nextPc, { st.setReg32 dst res with flags := cksumFlagsAdd32 a b 0 })
  | .or32RR dst src =>
      let a := BitVec.truncate 32 (st.getReg dst)
      let b := BitVec.truncate 32 (st.getReg src)
      let res := a ||| b
      (nextPc, { st.setReg32 dst res with flags := cksumFlagsLogic32 res })
  | .cmp64RR lhs rhs =>
      (nextPc, { st with flags := cksumFlagsCmp64 (st.getReg lhs) (st.getReg rhs) })
  | .shr64RI8 dst cnt =>
      let res := st.getReg dst >>> cnt
      (nextPc, { st.setReg dst res with flags := cksumFlagsShift64 res })
  | .shr32RI8 dst cnt =>
      let res := BitVec.truncate 32 (st.getReg dst) >>> cnt
      (nextPc, { st.setReg32 dst res with flags := cksumFlagsShift32 res })
  | .shl32RI8 dst cnt =>
      let res := BitVec.truncate 32 (st.getReg dst) <<< cnt
      (nextPc, { st.setReg32 dst res with flags := cksumFlagsShift32 res })
  | .add64RM dst base idx disp =>
      let addr := st.getReg base + st.getReg idx + disp
      if inAnyRangeSpanB addr 8 st.readable then
        let a := st.getReg dst
        let w := readU64 st.mem addr
        let res := a + w
        (nextPc, { st.setReg dst res with flags := cksumFlagsAdd64 a w 0 })
      else
        (nextPc, { st with fault := true })
  | .adc64RM dst base idx disp =>
      let addr := st.getReg base + st.getReg idx + disp
      match st.flags.cf with
      | none => (nextPc, { st with fault := true })
      | some cf =>
          if inAnyRangeSpanB addr 8 st.readable then
            let cIn := if cf then 1 else 0
            let a := st.getReg dst
            let w := readU64 st.mem addr
            let res := BitVec.ofNat 64 (a.toNat + w.toNat + cIn)
            (nextPc, { st.setReg dst res with flags := cksumFlagsAdd64 a w cIn })
          else
            (nextPc, { st with fault := true })
  | .movzx32RM16 dst base idx disp =>
      let addr := st.getReg base + st.getReg idx + disp
      if inAnyRangeSpanB addr 2 st.readable then
        let v := BitVec.zeroExtend 32 (readU16 st.mem addr)
        (nextPc, st.setReg32 dst v)
      else
        (nextPc, { st with fault := true })
  | .movzx32RM8 dst base idx disp =>
      let addr := st.getReg base + st.getReg idx + disp
      if inAnyRangeSpanB addr 1 st.readable then
        let v := BitVec.zeroExtend 32 (readU8Bv st.mem addr)
        (nextPc, st.setReg32 dst v)
      else
        (nextPc, { st with fault := true })
  | .jae targetPc =>
      match st.flags.cf with
      | none => (nextPc, { st with fault := true })
      | some cf => (if !cf then targetPc else nextPc, st)
  | .jb targetPc =>
      match st.flags.cf with
      | none => (nextPc, { st with fault := true })
      | some cf => (if cf then targetPc else nextPc, st)
  | .ret => (nextPc, st)

def findCksumInstr (pc : Nat) : List DecodedCksumInstr → Option DecodedCksumInstr
  | [] => none
  | d :: rest => if d.offset == pc then some d else findCksumInstr pc rest

/-- Bounded-fuel small-step execution loop for `DecodedCksumInstr` programs. -/
def execCksumLoop : Nat → List DecodedCksumInstr → Nat → CksumState → Option MemAbiPostState
  | 0, _, _, _ => none
  | fuel + 1, prog, pc, st =>
      if st.fault then none
      else
        match findCksumInstr pc prog with
        | none => none
        | some d =>
            match d.instr with
            | .ret =>
                if st.rsp == st.rsp0 then
                  some {
                    rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                    r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                    rsp := st.rsp0 + 8#64, retPc := st.retAddr,
                    flags := st.flags, mem := st.mem
                  }
                else
                  none
            | ins =>
                let (pc', st') := execCksumInstr d.nextPc st ins
                execCksumLoop fuel prog pc' st'

/-- Top-level System V AMD64 execution semantics directly from raw machine code `bytes`. -/
def execCksumAbi (bytes : List UInt8) (fuel : Nat) (init : MemAbiInitState) :
    Option MemAbiPostState :=
  match decodeCksumProgram bytes with
  | none => none
  | some prog => execCksumLoop fuel prog 0 (initCksumState init)

theorem execCksumLoop_fuel_mono {f1 f2 : Nat} {prog : List DecodedCksumInstr}
    {pc : Nat} {st : CksumState} {post : MemAbiPostState}
    (hle : f1 ≤ f2) (h : execCksumLoop f1 prog pc st = some post) :
    execCksumLoop f2 prog pc st = some post := by
  induction f1 generalizing f2 pc st with
  | zero => simp [execCksumLoop] at h
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ m =>
          unfold execCksumLoop at h ⊢
          cases hflt : st.fault
          · simp only [hflt, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hfind : findCksumInstr pc prog with
            | none => rw [hfind] at h; cases h
            | some d =>
                rw [hfind] at h
                dsimp only at h ⊢
                cases hins : d.instr <;> simp only [hins] at h ⊢
                all_goals first | exact h | exact ih (by omega) h
          · simp only [hflt, ↓reduceIte] at h; cases h

/-! ## 5. Per-Instruction Factored Decode Proof (8 MB Stack `nanoda_bin`-Safe) -/

private def decChunk0 : List DecodedCksumInstr := [
  ⟨0x00, 0x02, .xor32RR .rax .rax⟩,
  ⟨0x02, 0x05, .xor32RR .r8 .r8⟩,
  ⟨0x05, 0x08, .mov64RR .r9 .rsi⟩,
  ⟨0x08, 0x0C, .and64RI8 .r9 (BitVec.signExtend 64 0xE0#8)⟩,
  ⟨0x0C, 0x0F, .cmp64RR .r8 .r9⟩,
  ⟨0x0F, 0x11, .jae 0x31⟩
]

private def decChunk1 : List DecodedCksumInstr := [
  ⟨0x11, 0x15, .add64RM .rax .rdi .r8 0#64⟩,
  ⟨0x15, 0x1A, .adc64RM .rax .rdi .r8 8#64⟩,
  ⟨0x1A, 0x1F, .adc64RM .rax .rdi .r8 16#64⟩,
  ⟨0x1F, 0x24, .adc64RM .rax .rdi .r8 24#64⟩,
  ⟨0x24, 0x28, .adc64RI8 .rax 0#64⟩,
  ⟨0x28, 0x2C, .add64RI8 .r8 32#64⟩,
  ⟨0x2C, 0x2F, .cmp64RR .r8 .r9⟩,
  ⟨0x2F, 0x31, .jb 0x11⟩,
  ⟨0x31, 0x34, .mov64RR .r9 .rsi⟩,
  ⟨0x34, 0x38, .and64RI8 .r9 (BitVec.signExtend 64 0xF8#8)⟩,
  ⟨0x38, 0x3B, .cmp64RR .r8 .r9⟩
]

private def decChunk2 : List DecodedCksumInstr := [
  ⟨0x3B, 0x3D, .jae 0x4E⟩,
  ⟨0x3D, 0x41, .add64RM .rax .rdi .r8 0#64⟩,
  ⟨0x41, 0x45, .adc64RI8 .rax 0#64⟩,
  ⟨0x45, 0x49, .add64RI8 .r8 8#64⟩,
  ⟨0x49, 0x4C, .cmp64RR .r8 .r9⟩,
  ⟨0x4C, 0x4E, .jb 0x3D⟩,
  ⟨0x4E, 0x51, .mov64RR .r9 .rsi⟩,
  ⟨0x51, 0x55, .and64RI8 .r9 (BitVec.signExtend 64 0xFE#8)⟩,
  ⟨0x55, 0x58, .cmp64RR .r8 .r9⟩,
  ⟨0x58, 0x5A, .jae 0x6F⟩,
  ⟨0x5A, 0x5F, .movzx32RM16 .rcx .rdi .r8 0#64⟩,
  ⟨0x5F, 0x62, .add64RR .rax .rcx⟩
]

private def decChunk3 : List DecodedCksumInstr := [
  ⟨0x62, 0x66, .adc64RI8 .rax 0#64⟩,
  ⟨0x66, 0x6A, .add64RI8 .r8 2#64⟩,
  ⟨0x6A, 0x6D, .cmp64RR .r8 .r9⟩,
  ⟨0x6D, 0x6F, .jb 0x5A⟩,
  ⟨0x6F, 0x72, .cmp64RR .r8 .rsi⟩,
  ⟨0x72, 0x74, .jae 0x80⟩,
  ⟨0x74, 0x79, .movzx32RM8 .rcx .rdi .r8 0#64⟩,
  ⟨0x79, 0x7C, .add64RR .rax .rcx⟩,
  ⟨0x7C, 0x80, .adc64RI8 .rax 0#64⟩,
  ⟨0x80, 0x83, .mov64RR .rcx .rax⟩,
  ⟨0x83, 0x87, .shr64RI8 .rcx 32⟩,
  ⟨0x87, 0x89, .add32RR .rax .rcx⟩
]

private def decChunk4 : List DecodedCksumInstr := [
  ⟨0x89, 0x8C, .adc32RI8 .rax 0#32⟩,
  ⟨0x8C, 0x8E, .mov32RR .rcx .rax⟩,
  ⟨0x8E, 0x91, .shr32RI8 .rcx 16⟩,
  ⟨0x91, 0x96, .and32EaxI32 0xFFFF#32⟩,
  ⟨0x96, 0x98, .add32RR .rax .rcx⟩,
  ⟨0x98, 0x9A, .mov32RR .rcx .rax⟩,
  ⟨0x9A, 0x9D, .shr32RI8 .rcx 16⟩,
  ⟨0x9D, 0xA2, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xA2, 0xA4, .add32RR .rax .rcx⟩,
  ⟨0xA4, 0xA6, .mov32RR .rcx .rax⟩,
  ⟨0xA6, 0xA9, .shr32RI8 .rcx 8⟩
]

private def decChunk5 : List DecodedCksumInstr := [
  ⟨0xA9, 0xAC, .shl32RI8 .rax 8⟩,
  ⟨0xAC, 0xAE, .or32RR .rax .rcx⟩,
  ⟨0xAE, 0xB3, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xB3, 0xB6, .add64RR .rax .rdx⟩,
  ⟨0xB6, 0xB9, .mov64RR .rcx .rax⟩,
  ⟨0xB9, 0xBD, .shr64RI8 .rcx 16⟩,
  ⟨0xBD, 0xC2, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xC2, 0xC5, .add64RR .rax .rcx⟩,
  ⟨0xC5, 0xC7, .mov32RR .rcx .rax⟩,
  ⟨0xC7, 0xCA, .shr32RI8 .rcx 16⟩,
  ⟨0xCA, 0xCF, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xCF, 0xD1, .add32RR .rax .rcx⟩,
  ⟨0xD1, 0xD6, .xor32EaxI32 0xFFFF#32⟩,
  ⟨0xD6, 0xD7, .ret⟩
]

/-- Exact decoded instruction list for `rfc1071CksumBytes` (66 instructions, 215 bytes). -/
def rfc1071DecodedProg : List DecodedCksumInstr :=
  decChunk0 ++ (decChunk1 ++ (decChunk2 ++ (decChunk3 ++ (decChunk4 ++ decChunk5))))

private def cksumArr : Array UInt8 := Array.mk rfc1071CksumBytes

private theorem seg0_len : cksumSeg0.length = 49 := rfl
private theorem seg1_len : cksumSeg1.length = 62 := rfl
private theorem seg2_len : cksumSeg2.length = 53 := rfl
private theorem seg3_len : cksumSeg3.length = 51 := rfl

private theorem cksumArr_size : cksumArr.size = 215 := by
  change (cksumSeg0 ++ cksumSeg1 ++ cksumSeg2 ++ cksumSeg3).length = 215
  simp only [List.length_append, seg0_len, seg1_len, seg2_len, seg3_len]

/-- Segmented O(1)-depth byte lookup equivalent to `getByteAt cksumArr` (max list depth 62,
keeping `nanoda_bin` stack usage tiny on default 8 MB stack!). -/
private def cksumByte (i : Nat) : Option UInt8 :=
  if i < 49 then cksumSeg0[i]?
  else if i < 111 then cksumSeg1[i - 49]?
  else if i < 164 then cksumSeg2[i - 111]?
  else cksumSeg3[i - 164]?

private theorem getByteAt_cksumArr : getByteAt cksumArr = cksumByte := by
  funext i
  simp only [getByteAt, cksumArr, rfc1071CksumBytes, cksumByte]
  by_cases h0 : i < 49
  · simp only [h0, ↓reduceIte, List.append_assoc]
    exact List.getElem?_append_left (by rw [seg0_len]; exact h0)
  · simp only [h0, ↓reduceIte, List.append_assoc]
    rw [List.getElem?_append_right (by rw [seg0_len]; omega), seg0_len]
    by_cases h1 : i < 111
    · simp only [h1, ↓reduceIte]
      exact List.getElem?_append_left (by rw [seg1_len]; omega)
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [seg1_len]; omega), seg1_len,
          show i - 49 - 62 = i - 111 by omega]
      by_cases h2 : i < 164
      · simp only [h2, ↓reduceIte]
        exact List.getElem?_append_left (by rw [seg2_len]; omega)
      · simp only [h2, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [seg2_len]; omega), seg2_len,
            show i - 111 - 53 = i - 164 by omega]

private theorem decode_ck_at_eq (pc : Nat) :
    decodeCksumInstrAtArr cksumArr pc = decodeCksumInstrFrom cksumByte pc := by
  unfold decodeCksumInstrAtArr
  rw [getByteAt_cksumArr]

private theorem decode_ck_step {fuel pc nextPc : Nat} {ins : CksumInstr}
    {rest : List DecodedCksumInstr}
    (hne : pc ≠ 215) (hlt : pc < nextPc)
    (hdec : decodeCksumInstrAtArr cksumArr pc = some ⟨pc, nextPc, ins⟩)
    (hrest : decodeCksumProgLoop cksumArr fuel nextPc = some rest) :
    decodeCksumProgLoop cksumArr (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) := by
  unfold decodeCksumProgLoop
  have hbeq : (pc == cksumArr.size) = false := by
    rw [cksumArr_size]; exact beq_false_of_ne hne
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec, hlt, hrest]

-- Every per-instruction decode step factored into its own top-level `private theorem`
-- using `decode_ck_at_eq` (max list depth <= 62) so `nanoda_bin` passes easily on 8 MB stack!
private theorem dec_00 : decodeCksumInstrAtArr cksumArr 0x00 = some ⟨0x00, 0x02, .xor32RR .rax .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_02 : decodeCksumInstrAtArr cksumArr 0x02 = some ⟨0x02, 0x05, .xor32RR .r8 .r8⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_05 : decodeCksumInstrAtArr cksumArr 0x05 = some ⟨0x05, 0x08, .mov64RR .r9 .rsi⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_08 : decodeCksumInstrAtArr cksumArr 0x08 = some ⟨0x08, 0x0C, .and64RI8 .r9 (BitVec.signExtend 64 0xE0#8)⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_0c : decodeCksumInstrAtArr cksumArr 0x0C = some ⟨0x0C, 0x0F, .cmp64RR .r8 .r9⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_0f : decodeCksumInstrAtArr cksumArr 0x0F = some ⟨0x0F, 0x11, .jae 0x31⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_11 : decodeCksumInstrAtArr cksumArr 0x11 = some ⟨0x11, 0x15, .add64RM .rax .rdi .r8 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_15 : decodeCksumInstrAtArr cksumArr 0x15 = some ⟨0x15, 0x1A, .adc64RM .rax .rdi .r8 8#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_1a : decodeCksumInstrAtArr cksumArr 0x1A = some ⟨0x1A, 0x1F, .adc64RM .rax .rdi .r8 16#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_1f : decodeCksumInstrAtArr cksumArr 0x1F = some ⟨0x1F, 0x24, .adc64RM .rax .rdi .r8 24#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_24 : decodeCksumInstrAtArr cksumArr 0x24 = some ⟨0x24, 0x28, .adc64RI8 .rax 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_28 : decodeCksumInstrAtArr cksumArr 0x28 = some ⟨0x28, 0x2C, .add64RI8 .r8 32#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_2c : decodeCksumInstrAtArr cksumArr 0x2C = some ⟨0x2C, 0x2F, .cmp64RR .r8 .r9⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_2f : decodeCksumInstrAtArr cksumArr 0x2F = some ⟨0x2F, 0x31, .jb 0x11⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_31 : decodeCksumInstrAtArr cksumArr 0x31 = some ⟨0x31, 0x34, .mov64RR .r9 .rsi⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_34 : decodeCksumInstrAtArr cksumArr 0x34 = some ⟨0x34, 0x38, .and64RI8 .r9 (BitVec.signExtend 64 0xF8#8)⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_38 : decodeCksumInstrAtArr cksumArr 0x38 = some ⟨0x38, 0x3B, .cmp64RR .r8 .r9⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_3b : decodeCksumInstrAtArr cksumArr 0x3B = some ⟨0x3B, 0x3D, .jae 0x4E⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_3d : decodeCksumInstrAtArr cksumArr 0x3D = some ⟨0x3D, 0x41, .add64RM .rax .rdi .r8 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_41 : decodeCksumInstrAtArr cksumArr 0x41 = some ⟨0x41, 0x45, .adc64RI8 .rax 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_45 : decodeCksumInstrAtArr cksumArr 0x45 = some ⟨0x45, 0x49, .add64RI8 .r8 8#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_49 : decodeCksumInstrAtArr cksumArr 0x49 = some ⟨0x49, 0x4C, .cmp64RR .r8 .r9⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_4c : decodeCksumInstrAtArr cksumArr 0x4C = some ⟨0x4C, 0x4E, .jb 0x3D⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_4e : decodeCksumInstrAtArr cksumArr 0x4E = some ⟨0x4E, 0x51, .mov64RR .r9 .rsi⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_51 : decodeCksumInstrAtArr cksumArr 0x51 = some ⟨0x51, 0x55, .and64RI8 .r9 (BitVec.signExtend 64 0xFE#8)⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_55 : decodeCksumInstrAtArr cksumArr 0x55 = some ⟨0x55, 0x58, .cmp64RR .r8 .r9⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_58 : decodeCksumInstrAtArr cksumArr 0x58 = some ⟨0x58, 0x5A, .jae 0x6F⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_5a : decodeCksumInstrAtArr cksumArr 0x5A = some ⟨0x5A, 0x5F, .movzx32RM16 .rcx .rdi .r8 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_5f : decodeCksumInstrAtArr cksumArr 0x5F = some ⟨0x5F, 0x62, .add64RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_62 : decodeCksumInstrAtArr cksumArr 0x62 = some ⟨0x62, 0x66, .adc64RI8 .rax 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_66 : decodeCksumInstrAtArr cksumArr 0x66 = some ⟨0x66, 0x6A, .add64RI8 .r8 2#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_6a : decodeCksumInstrAtArr cksumArr 0x6A = some ⟨0x6A, 0x6D, .cmp64RR .r8 .r9⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_6d : decodeCksumInstrAtArr cksumArr 0x6D = some ⟨0x6D, 0x6F, .jb 0x5A⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_6f : decodeCksumInstrAtArr cksumArr 0x6F = some ⟨0x6F, 0x72, .cmp64RR .r8 .rsi⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_72 : decodeCksumInstrAtArr cksumArr 0x72 = some ⟨0x72, 0x74, .jae 0x80⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_74 : decodeCksumInstrAtArr cksumArr 0x74 = some ⟨0x74, 0x79, .movzx32RM8 .rcx .rdi .r8 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_79 : decodeCksumInstrAtArr cksumArr 0x79 = some ⟨0x79, 0x7C, .add64RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_7c : decodeCksumInstrAtArr cksumArr 0x7C = some ⟨0x7C, 0x80, .adc64RI8 .rax 0#64⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_80 : decodeCksumInstrAtArr cksumArr 0x80 = some ⟨0x80, 0x83, .mov64RR .rcx .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_83 : decodeCksumInstrAtArr cksumArr 0x83 = some ⟨0x83, 0x87, .shr64RI8 .rcx 32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_87 : decodeCksumInstrAtArr cksumArr 0x87 = some ⟨0x87, 0x89, .add32RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_89 : decodeCksumInstrAtArr cksumArr 0x89 = some ⟨0x89, 0x8C, .adc32RI8 .rax 0#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_8c : decodeCksumInstrAtArr cksumArr 0x8C = some ⟨0x8C, 0x8E, .mov32RR .rcx .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_8e : decodeCksumInstrAtArr cksumArr 0x8E = some ⟨0x8E, 0x91, .shr32RI8 .rcx 16⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_91 : decodeCksumInstrAtArr cksumArr 0x91 = some ⟨0x91, 0x96, .and32EaxI32 0xFFFF#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_96 : decodeCksumInstrAtArr cksumArr 0x96 = some ⟨0x96, 0x98, .add32RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_98 : decodeCksumInstrAtArr cksumArr 0x98 = some ⟨0x98, 0x9A, .mov32RR .rcx .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_9a : decodeCksumInstrAtArr cksumArr 0x9A = some ⟨0x9A, 0x9D, .shr32RI8 .rcx 16⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_9d : decodeCksumInstrAtArr cksumArr 0x9D = some ⟨0x9D, 0xA2, .and32EaxI32 0xFFFF#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_a2 : decodeCksumInstrAtArr cksumArr 0xA2 = some ⟨0xA2, 0xA4, .add32RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_a4 : decodeCksumInstrAtArr cksumArr 0xA4 = some ⟨0xA4, 0xA6, .mov32RR .rcx .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_a6 : decodeCksumInstrAtArr cksumArr 0xA6 = some ⟨0xA6, 0xA9, .shr32RI8 .rcx 8⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_a9 : decodeCksumInstrAtArr cksumArr 0xA9 = some ⟨0xA9, 0xAC, .shl32RI8 .rax 8⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_ac : decodeCksumInstrAtArr cksumArr 0xAC = some ⟨0xAC, 0xAE, .or32RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_ae : decodeCksumInstrAtArr cksumArr 0xAE = some ⟨0xAE, 0xB3, .and32EaxI32 0xFFFF#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_b3 : decodeCksumInstrAtArr cksumArr 0xB3 = some ⟨0xB3, 0xB6, .add64RR .rax .rdx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_b6 : decodeCksumInstrAtArr cksumArr 0xB6 = some ⟨0xB6, 0xB9, .mov64RR .rcx .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_b9 : decodeCksumInstrAtArr cksumArr 0xB9 = some ⟨0xB9, 0xBD, .shr64RI8 .rcx 16⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_bd : decodeCksumInstrAtArr cksumArr 0xBD = some ⟨0xBD, 0xC2, .and32EaxI32 0xFFFF#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_c2 : decodeCksumInstrAtArr cksumArr 0xC2 = some ⟨0xC2, 0xC5, .add64RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_c5 : decodeCksumInstrAtArr cksumArr 0xC5 = some ⟨0xC5, 0xC7, .mov32RR .rcx .rax⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_c7 : decodeCksumInstrAtArr cksumArr 0xC7 = some ⟨0xC7, 0xCA, .shr32RI8 .rcx 16⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_ca : decodeCksumInstrAtArr cksumArr 0xCA = some ⟨0xCA, 0xCF, .and32EaxI32 0xFFFF#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_cf : decodeCksumInstrAtArr cksumArr 0xCF = some ⟨0xCF, 0xD1, .add32RR .rax .rcx⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_d1 : decodeCksumInstrAtArr cksumArr 0xD1 = some ⟨0xD1, 0xD6, .xor32EaxI32 0xFFFF#32⟩ := by rw [decode_ck_at_eq]; rfl
private theorem dec_d6 : decodeCksumInstrAtArr cksumArr 0xD6 = some ⟨0xD6, 0xD7, .ret⟩ := by rw [decode_ck_at_eq]; rfl

private theorem decode_chunk_5 :
    decodeCksumProgLoop cksumArr 163 0xA9 = some decChunk5 := by
  unfold decChunk5
  refine decode_ck_step (by decide) (by decide) dec_a9 ?_
  refine decode_ck_step (by decide) (by decide) dec_ac ?_
  refine decode_ck_step (by decide) (by decide) dec_ae ?_
  refine decode_ck_step (by decide) (by decide) dec_b3 ?_
  refine decode_ck_step (by decide) (by decide) dec_b6 ?_
  refine decode_ck_step (by decide) (by decide) dec_b9 ?_
  refine decode_ck_step (by decide) (by decide) dec_bd ?_
  refine decode_ck_step (by decide) (by decide) dec_c2 ?_
  refine decode_ck_step (by decide) (by decide) dec_c5 ?_
  refine decode_ck_step (by decide) (by decide) dec_c7 ?_
  refine decode_ck_step (by decide) (by decide) dec_ca ?_
  refine decode_ck_step (by decide) (by decide) dec_cf ?_
  refine decode_ck_step (by decide) (by decide) dec_d1 ?_
  refine decode_ck_step (by decide) (by decide) dec_d6 ?_
  simp [decodeCksumProgLoop, cksumArr_size]

private theorem decode_chunk_4 :
    decodeCksumProgLoop cksumArr 174 0x89 = some (decChunk4 ++ decChunk5) := by
  unfold decChunk4
  simp only [List.cons_append, List.nil_append]
  refine decode_ck_step (by decide) (by decide) dec_89 ?_
  refine decode_ck_step (by decide) (by decide) dec_8c ?_
  refine decode_ck_step (by decide) (by decide) dec_8e ?_
  refine decode_ck_step (by decide) (by decide) dec_91 ?_
  refine decode_ck_step (by decide) (by decide) dec_96 ?_
  refine decode_ck_step (by decide) (by decide) dec_98 ?_
  refine decode_ck_step (by decide) (by decide) dec_9a ?_
  refine decode_ck_step (by decide) (by decide) dec_9d ?_
  refine decode_ck_step (by decide) (by decide) dec_a2 ?_
  refine decode_ck_step (by decide) (by decide) dec_a4 ?_
  refine decode_ck_step (by decide) (by decide) dec_a6 ?_
  exact decode_chunk_5

private theorem decode_chunk_3 :
    decodeCksumProgLoop cksumArr 186 0x62 = some (decChunk3 ++ (decChunk4 ++ decChunk5)) := by
  unfold decChunk3
  simp only [List.cons_append, List.nil_append]
  refine decode_ck_step (by decide) (by decide) dec_62 ?_
  refine decode_ck_step (by decide) (by decide) dec_66 ?_
  refine decode_ck_step (by decide) (by decide) dec_6a ?_
  refine decode_ck_step (by decide) (by decide) dec_6d ?_
  refine decode_ck_step (by decide) (by decide) dec_6f ?_
  refine decode_ck_step (by decide) (by decide) dec_72 ?_
  refine decode_ck_step (by decide) (by decide) dec_74 ?_
  refine decode_ck_step (by decide) (by decide) dec_79 ?_
  refine decode_ck_step (by decide) (by decide) dec_7c ?_
  refine decode_ck_step (by decide) (by decide) dec_80 ?_
  refine decode_ck_step (by decide) (by decide) dec_83 ?_
  refine decode_ck_step (by decide) (by decide) dec_87 ?_
  exact decode_chunk_4

private theorem decode_chunk_2 :
    decodeCksumProgLoop cksumArr 198 0x3B =
      some (decChunk2 ++ (decChunk3 ++ (decChunk4 ++ decChunk5))) := by
  unfold decChunk2
  simp only [List.cons_append, List.nil_append]
  refine decode_ck_step (by decide) (by decide) dec_3b ?_
  refine decode_ck_step (by decide) (by decide) dec_3d ?_
  refine decode_ck_step (by decide) (by decide) dec_41 ?_
  refine decode_ck_step (by decide) (by decide) dec_45 ?_
  refine decode_ck_step (by decide) (by decide) dec_49 ?_
  refine decode_ck_step (by decide) (by decide) dec_4c ?_
  refine decode_ck_step (by decide) (by decide) dec_4e ?_
  refine decode_ck_step (by decide) (by decide) dec_51 ?_
  refine decode_ck_step (by decide) (by decide) dec_55 ?_
  refine decode_ck_step (by decide) (by decide) dec_58 ?_
  refine decode_ck_step (by decide) (by decide) dec_5a ?_
  refine decode_ck_step (by decide) (by decide) dec_5f ?_
  exact decode_chunk_3

private theorem decode_chunk_1 :
    decodeCksumProgLoop cksumArr 209 0x11 =
      some (decChunk1 ++ (decChunk2 ++ (decChunk3 ++ (decChunk4 ++ decChunk5)))) := by
  unfold decChunk1
  simp only [List.cons_append, List.nil_append]
  refine decode_ck_step (by decide) (by decide) dec_11 ?_
  refine decode_ck_step (by decide) (by decide) dec_15 ?_
  refine decode_ck_step (by decide) (by decide) dec_1a ?_
  refine decode_ck_step (by decide) (by decide) dec_1f ?_
  refine decode_ck_step (by decide) (by decide) dec_24 ?_
  refine decode_ck_step (by decide) (by decide) dec_28 ?_
  refine decode_ck_step (by decide) (by decide) dec_2c ?_
  refine decode_ck_step (by decide) (by decide) dec_2f ?_
  refine decode_ck_step (by decide) (by decide) dec_31 ?_
  refine decode_ck_step (by decide) (by decide) dec_34 ?_
  refine decode_ck_step (by decide) (by decide) dec_38 ?_
  exact decode_chunk_2

/-- Exact byte-level decode soundness for `rfc1071CksumBytes`. -/
theorem decodeCksumProgram_rfc1071CksumBytes :
    decodeCksumProgram rfc1071CksumBytes = some rfc1071DecodedProg := by
  unfold decodeCksumProgram rfc1071DecodedProg
  change decodeCksumProgLoop cksumArr cksumArr.size 0 = _
  rw [cksumArr_size]
  unfold decChunk0
  simp only [List.cons_append, List.nil_append]
  refine decode_ck_step (by decide) (by decide) dec_00 ?_
  refine decode_ck_step (by decide) (by decide) dec_02 ?_
  refine decode_ck_step (by decide) (by decide) dec_05 ?_
  refine decode_ck_step (by decide) (by decide) dec_08 ?_
  refine decode_ck_step (by decide) (by decide) dec_0c ?_
  refine decode_ck_step (by decide) (by decide) dec_0f ?_
  exact decode_chunk_1

/-! ## 6. Symbolic Execution, Bounds Proofs & Inductive Loop Invariants -/

/-- Explicit linear termination fuel: `128 + 4 * n` steps. -/
@[simp] def rfc1071LinearFuel (n : Nat) : Nat := 128 + 4 * n

/-- Read-span authorization lemma: if `idx + width ≤ n` and `n < 2^30`, then
`[data + idx, data + idx + width)` lies strictly inside `[(data, n)]`. -/
private theorem readable_span_ok (data n : BitVec 64) (idx width : Nat)
    (hn : n.toNat < 2 ^ 30) (hbound : idx + width ≤ n.toNat) :
    inAnyRangeSpanB (data + BitVec.ofNat 64 idx) width [(data, n)] = true := by
  simp only [inAnyRangeSpanB, inRangeSpanB, Bool.or_false, Bool.and_eq_true, BitVec.ule,
    decide_eq_true_eq]
  have hsub : (data + BitVec.ofNat 64 idx) - data = BitVec.ofNat 64 idx := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- Bitmask alignment lemma: if `mask` has bits `0..k-1` clear and `k..63` set,
then `n &&& mask = ofNat 64 (n.toNat - n.toNat % 2^k)`. -/
private theorem and_neg_pow2_eq (n : BitVec 64) (k : Nat) (_hk : k ≤ 7) (_hn : n.toNat < 2 ^ 30)
    (imm : BitVec 8)
    (hse_bit : ∀ i, i < 64 → (BitVec.signExtend 64 imm).getLsbD i = decide (k ≤ i)) :
    (n &&& BitVec.signExtend 64 imm) = BitVec.ofNat 64 (n.toNat - n.toNat % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, hse_bit i hi, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  have hmul : n.toNat - n.toNat % 2 ^ k = (n.toNat / 2 ^ k) * 2 ^ k := by
    have hdm := Nat.div_add_mod n.toNat (2 ^ k)
    rw [Nat.mul_comm] at hdm
    omega
  rw [hmul]
  by_cases hki : k ≤ i
  · simp only [hki, decide_true, Bool.and_true]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hd : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    rw [hd, Nat.mul_comm (n.toNat / 2 ^ k) (2 ^ k), Nat.mul_div_mul_left _ _ hpos,
        Nat.div_div_eq_div_mul]
  · simp only [hki, decide_false, Bool.and_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hd : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    rw [hd, ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
    have hev : 2 ^ (k - i) % 2 = 0 := by
      have : k - i = (k - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    rw [Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod, hev]; simp

private theorem se_mask_bits (imm : BitVec 8) (k : Nat) (hk : k ≤ 7)
    (hlo : ∀ j : Fin 8, imm.getLsbD j.val = decide (k ≤ j.val))
    (hmsb : imm.msb = true) :
    ∀ i, i < 64 → (BitVec.signExtend 64 imm).getLsbD i = decide (k ≤ i) := by
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]; exact hlo ⟨i, h8⟩
  · simp only [h8, ↓reduceIte, hmsb]; exact (decide_eq_true (by omega)).symm

/-- Helper for advancing `execCksumLoop` by 1 non-`ret` instruction. -/
private theorem exec_step {fuel pc nextPc : Nat} {st : CksumState} {ins : CksumInstr}
    (hflt : st.fault = false)
    (hfind : findCksumInstr pc rfc1071DecodedProg = some ⟨pc, nextPc, ins⟩)
    (hnotret : ins ≠ .ret) :
    execCksumLoop (fuel + 1) rfc1071DecodedProg pc st =
      execCksumLoop fuel rfc1071DecodedProg (execCksumInstr nextPc st ins).1 (execCksumInstr nextPc st ins).2 := by
  cases ins with
  | ret => exact absurd rfl hnotret
  | _ => rw [execCksumLoop.eq_2]; simp only [hflt, Bool.false_eq_true, ↓reduceIte, hfind]

/-- Helper for `BitVec.ult (ofNat 64 a) (ofNat 64 b)` when `a, b < 2^30`. -/
private theorem ult_ofNat_iff {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]

/-- Helper: `BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b)`. -/
private theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

/-- Shared checksum accumulator invariant after processing the first `idx` bytes of `[data, data + n)`. -/
private def CksumLoopInv (st : CksumState) (init : MemAbiInitState) (n : BitVec 64)
    (idx : Nat) : Prop :=
  st.fault = false ∧
  st.rdi = init.rdi ∧
  st.rsi = n ∧
  st.rdx = init.rdx ∧
  st.rbx = init.rbx0 ∧
  st.rbp = init.rbp0 ∧
  st.r12 = init.r12_0 ∧
  st.r13 = init.r13_0 ∧
  st.r14 = init.r14_0 ∧
  st.r15 = init.r15_0 ∧
  st.rsp = init.rsp0 ∧
  st.rsp0 = init.rsp0 ∧
  st.retAddr = init.retAddr ∧
  st.mem = init.mem0 ∧
  st.readable = [(init.rdi, n)] ∧
  st.r8 = BitVec.ofNat 64 idx ∧
  idx % 2 = 0 ∧
  idx ≤ n.toNat ∧
  (st.rax.toNat = 0 ↔ specRawSumBe init.mem0 init.rdi idx = 0) ∧
  (256 * st.rax.toNat) % 65535 = specRawSumBe init.mem0 init.rdi idx % 65535

/-- Single 32-byte carry-chain iteration (`0x11 -> 0x31` or back to `0x11`). -/
private theorem loop32_iter (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 30)
    (idx lim : Nat) (st : CksumState) (fuel : Nat)
    (hinv : CksumLoopInv st init n idx)
    (hr9 : st.r9 = BitVec.ofNat 64 lim)
    (hlim : lim ≤ n.toNat) (hlt : idx + 32 ≤ lim) :
    ∃ st',
      execCksumLoop (fuel + 8) rfc1071DecodedProg 0x11 st =
        execCksumLoop fuel rfc1071DecodedProg (if idx + 32 < lim then 0x11 else 0x31) st' ∧
      CksumLoopInv st' init n (idx + 32) ∧
      st'.r9 = BitVec.ofNat 64 lim := by
  rcases hinv with ⟨hflt, hrdi, hrsi, hrdx, hrbx, hrbp, hr12, hr13, hr14, hr15,
    hrsp, hrsp0, hret, hmem, hrd, hr8, heven, hle, h0, hmod⟩
  -- Authorized 8-byte spans for +0, +8, +16, +24
  have hs0 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 idx + 0#64) 8 [(init.rdi, n)] = true := by
    rw [BitVec.add_zero]; exact readable_span_ok init.rdi n idx 8 hn (by omega)
  have hs1 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 idx + 8#64) 8 [(init.rdi, n)] = true := by
    rw [show init.rdi + BitVec.ofNat 64 idx + 8#64 = init.rdi + BitVec.ofNat 64 (idx + 8) from addr_add_ofNat _ _ 8]
    exact readable_span_ok init.rdi n (idx + 8) 8 hn (by omega)
  have hs2 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 idx + 16#64) 8 [(init.rdi, n)] = true := by
    rw [show init.rdi + BitVec.ofNat 64 idx + 16#64 = init.rdi + BitVec.ofNat 64 (idx + 16) from addr_add_ofNat _ _ 16]
    exact readable_span_ok init.rdi n (idx + 16) 8 hn (by omega)
  have hs3 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 idx + 24#64) 8 [(init.rdi, n)] = true := by
    rw [show init.rdi + BitVec.ofNat 64 idx + 24#64 = init.rdi + BitVec.ofNat 64 (idx + 24) from addr_add_ofNat _ _ 24]
    exact readable_span_ok init.rdi n (idx + 24) 8 hn (by omega)
  -- Execute 8 instructions: 0x11, 0x15, 0x1A, 0x1F, 0x24, 0x28, 0x2C, 0x2F
  have step1 := exec_step (fuel := fuel + 7) hflt (show findCksumInstr 0x11 rfc1071DecodedProg = some ⟨0x11, 0x15, .add64RM .rax .rdi .r8 0#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at step1
  simp only [hrdi, hr8, hrd, hmem, hs0, ↓reduceIte] at step1
  let w0 := readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx + 0#64)
  let a1 := st.rax + w0
  let cf1 := decide (2 ^ 64 ≤ st.rax.toNat + w0.toNat + 0)
  have step2 := exec_step (fuel := fuel + 6) (st := { st with rax := a1, flags := cksumFlagsAdd64 st.rax w0 0 }) hflt
    (show findCksumInstr 0x15 rfc1071DecodedProg = some ⟨0x15, 0x1A, .adc64RM .rax .rdi .r8 8#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at step2
  simp only [hrdi, hr8, hrd, hmem, hs1, ↓reduceIte] at step2
  let w1 := readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx + 8#64)
  let c1 := if cf1 then 1 else 0
  let a2 := BitVec.ofNat 64 (a1.toNat + w1.toNat + c1)
  let cf2 := decide (2 ^ 64 ≤ a1.toNat + w1.toNat + c1)
  have step3 := exec_step (fuel := fuel + 5) (st := { st with rax := a2, flags := cksumFlagsAdd64 a1 w1 c1 }) hflt
    (show findCksumInstr 0x1A rfc1071DecodedProg = some ⟨0x1A, 0x1F, .adc64RM .rax .rdi .r8 16#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at step3
  simp only [hrdi, hr8, hrd, hmem, hs2, ↓reduceIte] at step3
  let w2 := readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx + 16#64)
  let c2 := if cf2 then 1 else 0
  let a3 := BitVec.ofNat 64 (a2.toNat + w2.toNat + c2)
  let cf3 := decide (2 ^ 64 ≤ a2.toNat + w2.toNat + c2)
  have step4 := exec_step (fuel := fuel + 4) (st := { st with rax := a3, flags := cksumFlagsAdd64 a2 w2 c2 }) hflt
    (show findCksumInstr 0x1F rfc1071DecodedProg = some ⟨0x1F, 0x24, .adc64RM .rax .rdi .r8 24#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at step4
  simp only [hrdi, hr8, hrd, hmem, hs3, ↓reduceIte] at step4
  let w3 := readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx + 24#64)
  let c3 := if cf3 then 1 else 0
  let a4 := BitVec.ofNat 64 (a3.toNat + w3.toNat + c3)
  let cf4 := decide (2 ^ 64 ≤ a3.toNat + w3.toNat + c3)
  have step5 := exec_step (fuel := fuel + 3) (st := { st with rax := a4, flags := cksumFlagsAdd64 a3 w3 c3 }) hflt
    (show findCksumInstr 0x24 rfc1071DecodedProg = some ⟨0x24, 0x28, .adc64RI8 .rax 0#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at step5
  let c4 := if cf4 then 1 else 0
  let a5 := BitVec.ofNat 64 (a4.toNat + (0#64 : BitVec 64).toNat + c4)
  have step6 := exec_step (fuel := fuel + 2) (st := { st with rax := a5, flags := cksumFlagsAdd64 a4 0#64 c4 }) hflt
    (show findCksumInstr 0x28 rfc1071DecodedProg = some ⟨0x28, 0x2C, .add64RI8 .r8 32#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at step6
  rw [hr8, show BitVec.ofNat 64 idx + 32#64 = BitVec.ofNat 64 (idx + 32) from ofNat64_add idx 32] at step6
  have step7 := exec_step (fuel := fuel + 1) (st := { st with rax := a5, r8 := BitVec.ofNat 64 (idx + 32), flags := cksumFlagsAdd64 (BitVec.ofNat 64 idx) 32#64 0 }) hflt
    (show findCksumInstr 0x2C rfc1071DecodedProg = some ⟨0x2C, 0x2F, .cmp64RR .r8 .r9⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg] at step7
  rw [hr9] at step7
  have step8 := exec_step (fuel := fuel) (st := { st with rax := a5, r8 := BitVec.ofNat 64 (idx + 32), flags := cksumFlagsCmp64 (BitVec.ofNat 64 (idx + 32)) (BitVec.ofNat 64 lim) }) hflt
    (show findCksumInstr 0x2F rfc1071DecodedProg = some ⟨0x2F, 0x31, .jb 0x11⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, cksumFlagsCmp64] at step8
  simp only [hrdi, hr8, hrd, hmem, hr9] at step1 step2 step3 step4 step5 step6 step7 step8
  -- Prove carry-chain algebra for a5
  have hchain0 : a1 = BitVec.ofNat 64 (st.rax.toNat + w0.toNat + 0) := by
    apply BitVec.eq_of_toNat_eq; simp [a1, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hc1 := adc64_chain_step st.rax w0 false (by simp [st.rax.isLt])
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1; rw [← hchain0] at hc1
  have hc2 := adc64_chain_step a1 w1 cf1 hc1.1
  dsimp only at hc2
  have hc3 := adc64_chain_step a2 w2 cf2 hc2.1
  dsimp only at hc3
  have hc4 := adc64_chain_step a3 w3 cf3 hc3.1
  dsimp only at hc4
  have hclose := adc64_zero_close a4 cf4 hc4.1
  dsimp only at hclose
  have ha5_nat : a5.toNat = a4.toNat + c4 := by
    simpa [a5] using hclose.1
  -- Connect w0, w1, w2, w3 to specRawSumBeFrom
  have he0 := le8_equiv_be8 init.mem0 init.rdi idx heven
  have hw0_eq : w0 = readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx) := by simp [w0]
  have he1 := le8_equiv_be8 init.mem0 init.rdi (idx + 8) (by omega)
  have hw1_eq : w1 = readU64 init.mem0 (init.rdi + BitVec.ofNat 64 (idx + 8)) := by
    simp only [w1]; rw [addr_add_ofNat]
  have he2 := le8_equiv_be8 init.mem0 init.rdi (idx + 16) (by omega)
  have hw2_eq : w2 = readU64 init.mem0 (init.rdi + BitVec.ofNat 64 (idx + 16)) := by
    simp only [w2]; rw [addr_add_ofNat]
  have he3 := le8_equiv_be8 init.mem0 init.rdi (idx + 24) (by omega)
  have hw3_eq : w3 = readU64 init.mem0 (init.rdi + BitVec.ofNat 64 (idx + 24)) := by
    simp only [w3]; rw [addr_add_ofNat]
  rw [← hw0_eq] at he0; rw [← hw1_eq] at he1; rw [← hw2_eq] at he2; rw [← hw3_eq] at he3
  dsimp only at he0 he1 he2 he3
  -- Combine modular congruences and zero-iff
  have ha5_0 : a5.toNat = 0 ↔ specRawSumBe init.mem0 init.rdi (idx + 32) = 0 := by
    unfold specRawSumBe
    rw [specRawSumBeFrom_add init.mem0 init.rdi 0 idx 32]
    rw [show 0 + idx = idx by omega]
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl]
    rw [specRawSumBeFrom_add init.mem0 init.rdi idx 8 (8 + (8 + 8))]
    rw [specRawSumBeFrom_add init.mem0 init.rdi (idx + 8) 8 (8 + 8)]
    rw [specRawSumBeFrom_add init.mem0 init.rdi (idx + 8 + 8) 8 8]
    rw [show idx + 8 + 8 = idx + 16 by omega, show idx + 16 + 8 = idx + 24 by omega]
    rw [ha5_nat, hc4.2.1, hc3.2.1, hc2.2.1, hc1.2.1]
    simp only [Nat.add_zero]
    unfold specRawSumBe at h0
    omega
  have ha5_mod : (256 * a5.toNat) % 65535 = specRawSumBe init.mem0 init.rdi (idx + 32) % 65535 := by
    have hsum_mod : a5.toNat % 65535 = (st.rax.toNat + w0.toNat + w1.toNat + w2.toNat + w3.toNat) % 65535 := by
      rw [ha5_nat, hc4.2.2]
      rw [Nat.add_mod (a3.toNat + c3) w3.toNat, hc3.2.2]
      rw [Nat.add_mod (a2.toNat + c2) w2.toNat, hc2.2.2]
      rw [Nat.add_mod (a1.toNat + c1) w1.toNat, hc1.2.2]
      simp only [Nat.add_zero]
      omega
    have hmul_mod : (256 * a5.toNat) % 65535 =
        ((256 * st.rax.toNat) % 65535 + (256 * w0.toNat) % 65535 +
         (256 * w1.toNat) % 65535 + (256 * w2.toNat) % 65535 +
         (256 * w3.toNat) % 65535) % 65535 := by
      rw [Nat.mul_mod, hsum_mod, ← Nat.mul_mod]
      omega
    rw [hmul_mod, hmod, he0.2, he1.2, he2.2, he3.2]
    unfold specRawSumBe
    rw [specRawSumBeFrom_add init.mem0 init.rdi 0 idx 32]
    rw [show 0 + idx = idx by omega]
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl]
    rw [specRawSumBeFrom_add init.mem0 init.rdi idx 8 (8 + (8 + 8))]
    rw [specRawSumBeFrom_add init.mem0 init.rdi (idx + 8) 8 (8 + 8)]
    rw [specRawSumBeFrom_add init.mem0 init.rdi (idx + 8 + 8) 8 8]
    rw [show idx + 8 + 8 = idx + 16 by omega, show idx + 16 + 8 = idx + 24 by omega]
    omega
  let stNext : CksumState := { st with rdi := init.rdi, mem := init.mem0, readable := [(init.rdi, n)], r9 := BitVec.ofNat 64 lim, rax := a5, r8 := BitVec.ofNat 64 (idx + 32), flags := cksumFlagsCmp64 (BitVec.ofNat 64 (idx + 32)) (BitVec.ofNat 64 lim) }
  refine ⟨stNext, ?_, ?_, rfl⟩
  · have hchain := step1.trans <| step2.trans <| step3.trans <| step4.trans <| step5.trans <| step6.trans <| step7.trans step8
    rw [hchain]
    by_cases hnext : idx + 32 < lim <;> simp [hnext, stNext, cksumFlagsCmp64, ult_ofNat_iff (by omega : idx + 32 < 2 ^ 30) (by omega : lim < 2 ^ 30)]
  · exact ⟨hflt, rfl, hrsi, hrdx, hrbx, hrbp, hr12, hr13, hr14, hr15,
      hrsp, hrsp0, hret, rfl, rfl, rfl, by omega, by omega, ha5_0, ha5_mod⟩

/-- Inductive 32-byte main loop (`k` remaining 32-byte iterations). -/
private theorem loop32_exec (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 30)
    (k : Nat) :
    ∀ (idx : Nat) (st : CksumState) (fuel : Nat),
      CksumLoopInv st init n idx →
      st.r9 = BitVec.ofNat 64 (idx + 32 * k) →
      idx + 32 * k ≤ n.toNat →
      0 < k →
      ∃ st',
        execCksumLoop (fuel + 8 * k) rfc1071DecodedProg 0x11 st =
          execCksumLoop fuel rfc1071DecodedProg 0x31 st' ∧
        CksumLoopInv st' init n (idx + 32 * k) := by
  induction k with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ m ih =>
      intro idx st fuel hinv hr9 hle _
      have hfuel : fuel + 8 * (m + 1) = (fuel + 8 * m) + 8 := by omega
      rw [hfuel]
      rcases loop32_iter init n hn idx (idx + 32 * (m + 1)) st (fuel + 8 * m)
        hinv hr9 hle (by omega) with ⟨st1, hstep, hinv1, hr91⟩
      rw [hstep]
      cases m with
      | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
          exact ⟨st1, rfl, by simpa using hinv1⟩
      | succ m' =>
          have hlt : idx + 32 < idx + 32 * (m' + 1 + 1) := by omega
          simp only [hlt, ↓reduceIte]
          have hlim_eq : idx + 32 * (m' + 1 + 1) = (idx + 32) + 32 * (m' + 1) := by omega
          rw [hlim_eq] at hr91 hle ⊢
          exact ih (idx + 32) st1 fuel hinv1 hr91 hle (by omega)

/-- Single 8-byte tail loop iteration (`0x3D -> 0x4E` or back to `0x3D`). -/
private theorem loop8_iter (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 30)
    (idx lim : Nat) (st : CksumState) (fuel : Nat)
    (hinv : CksumLoopInv st init n idx)
    (hr9 : st.r9 = BitVec.ofNat 64 lim)
    (hlim : lim ≤ n.toNat) (hlt : idx + 8 ≤ lim) :
    ∃ st',
      execCksumLoop (fuel + 5) rfc1071DecodedProg 0x3D st =
        execCksumLoop fuel rfc1071DecodedProg (if idx + 8 < lim then 0x3D else 0x4E) st' ∧
      CksumLoopInv st' init n (idx + 8) ∧
      st'.r9 = BitVec.ofNat 64 lim := by
  rcases hinv with ⟨hflt, hrdi, hrsi, hrdx, hrbx, hrbp, hr12, hr13, hr14, hr15,
    hrsp, hrsp0, hret, hmem, hrd, hr8, heven, hle, h0, hmod⟩
  have hs0 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 idx + 0#64) 8 [(init.rdi, n)] = true := by
    rw [BitVec.add_zero]; exact readable_span_ok init.rdi n idx 8 hn (by omega)
  have step1 := exec_step (fuel := fuel + 4) hflt (show findCksumInstr 0x3D rfc1071DecodedProg = some ⟨0x3D, 0x41, .add64RM .rax .rdi .r8 0#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at step1
  simp only [hrdi, hr8, hrd, hmem, hs0, ↓reduceIte] at step1
  let w0 := readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx + 0#64)
  let a1 := st.rax + w0
  let cf1 := decide (2 ^ 64 ≤ st.rax.toNat + w0.toNat + 0)
  have step2 := exec_step (fuel := fuel + 3) (st := { st with rax := a1, flags := cksumFlagsAdd64 st.rax w0 0 }) hflt
    (show findCksumInstr 0x41 rfc1071DecodedProg = some ⟨0x41, 0x45, .adc64RI8 .rax 0#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at step2
  let c1 := if cf1 then 1 else 0
  let a2 := BitVec.ofNat 64 (a1.toNat + (0#64 : BitVec 64).toNat + c1)
  have step3 := exec_step (fuel := fuel + 2) (st := { st with rax := a2, flags := cksumFlagsAdd64 a1 0#64 c1 }) hflt
    (show findCksumInstr 0x45 rfc1071DecodedProg = some ⟨0x45, 0x49, .add64RI8 .r8 8#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at step3
  rw [hr8, show BitVec.ofNat 64 idx + 8#64 = BitVec.ofNat 64 (idx + 8) from ofNat64_add idx 8] at step3
  have step4 := exec_step (fuel := fuel + 1) (st := { st with rax := a2, r8 := BitVec.ofNat 64 (idx + 8), flags := cksumFlagsAdd64 (BitVec.ofNat 64 idx) 8#64 0 }) hflt
    (show findCksumInstr 0x49 rfc1071DecodedProg = some ⟨0x49, 0x4C, .cmp64RR .r8 .r9⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg] at step4
  rw [hr9] at step4
  have step5 := exec_step (fuel := fuel) (st := { st with rax := a2, r8 := BitVec.ofNat 64 (idx + 8), flags := cksumFlagsCmp64 (BitVec.ofNat 64 (idx + 8)) (BitVec.ofNat 64 lim) }) hflt
    (show findCksumInstr 0x4C rfc1071DecodedProg = some ⟨0x4C, 0x4E, .jb 0x3D⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, cksumFlagsCmp64] at step5
  simp only [hrdi, hr8, hrd, hmem, hr9] at step1 step2 step3 step4 step5
  have hchain0 : a1 = BitVec.ofNat 64 (st.rax.toNat + w0.toNat + 0) := by
    apply BitVec.eq_of_toNat_eq; simp [a1, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hc1 := adc64_chain_step st.rax w0 false (by simp [st.rax.isLt])
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1; rw [← hchain0] at hc1
  have hclose := adc64_zero_close a1 cf1 hc1.1
  dsimp only at hclose
  have ha2_nat : a2.toNat = a1.toNat + c1 := by simpa [a2] using hclose.1
  have he0 := le8_equiv_be8 init.mem0 init.rdi idx heven
  have hw0_eq : w0 = readU64 init.mem0 (init.rdi + BitVec.ofNat 64 idx) := by simp [w0]
  rw [← hw0_eq] at he0; dsimp only at he0
  have ha2_0 : a2.toNat = 0 ↔ specRawSumBe init.mem0 init.rdi (idx + 8) = 0 := by
    unfold specRawSumBe
    rw [specRawSumBeFrom_add init.mem0 init.rdi 0 idx 8, show 0 + idx = idx by omega]
    rw [ha2_nat, hc1.2.1]; simp only [Nat.add_zero]
    unfold specRawSumBe at h0; omega
  have ha2_mod : (256 * a2.toNat) % 65535 = specRawSumBe init.mem0 init.rdi (idx + 8) % 65535 := by
    have hsum_mod : a2.toNat % 65535 = (st.rax.toNat + w0.toNat) % 65535 := by
      rw [ha2_nat, hc1.2.2]; simp
    have hmul : (256 * a2.toNat) % 65535 = ((256 * st.rax.toNat) % 65535 + (256 * w0.toNat) % 65535) % 65535 := by
      rw [Nat.mul_mod, hsum_mod, ← Nat.mul_mod]; omega
    rw [hmul, hmod, he0.2]
    unfold specRawSumBe
    rw [specRawSumBeFrom_add init.mem0 init.rdi 0 idx 8, show 0 + idx = idx by omega]; omega
  let stNext : CksumState := { st with rdi := init.rdi, mem := init.mem0, readable := [(init.rdi, n)], r9 := BitVec.ofNat 64 lim, rax := a2, r8 := BitVec.ofNat 64 (idx + 8), flags := cksumFlagsCmp64 (BitVec.ofNat 64 (idx + 8)) (BitVec.ofNat 64 lim) }
  refine ⟨stNext, ?_, ?_, rfl⟩
  · have hchain := step1.trans <| step2.trans <| step3.trans <| step4.trans step5
    rw [hchain]
    by_cases hnext : idx + 8 < lim <;> simp [hnext, stNext, cksumFlagsCmp64, ult_ofNat_iff (by omega : idx + 8 < 2 ^ 30) (by omega : lim < 2 ^ 30)]
  · exact ⟨hflt, rfl, hrsi, hrdx, hrbx, hrbp, hr12, hr13, hr14, hr15,
      hrsp, hrsp0, hret, rfl, rfl, rfl, by omega, by omega, ha2_0, ha2_mod⟩

/-- Inductive 8-byte tail loop. -/
private theorem loop8_exec (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 30)
    (k : Nat) :
    ∀ (idx : Nat) (st : CksumState) (fuel : Nat),
      CksumLoopInv st init n idx →
      st.r9 = BitVec.ofNat 64 (idx + 8 * k) →
      idx + 8 * k ≤ n.toNat →
      0 < k →
      ∃ st',
        execCksumLoop (fuel + 5 * k) rfc1071DecodedProg 0x3D st =
          execCksumLoop fuel rfc1071DecodedProg 0x4E st' ∧
        CksumLoopInv st' init n (idx + 8 * k) := by
  induction k with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ m ih =>
      intro idx st fuel hinv hr9 hle _
      have hfuel : fuel + 5 * (m + 1) = (fuel + 5 * m) + 5 := by omega
      rw [hfuel]
      rcases loop8_iter init n hn idx (idx + 8 * (m + 1)) st (fuel + 5 * m)
        hinv hr9 hle (by omega) with ⟨st1, hstep, hinv1, hr91⟩
      rw [hstep]
      cases m with
      | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
          exact ⟨st1, rfl, by simpa using hinv1⟩
      | succ m' =>
          have hlt : idx + 8 < idx + 8 * (m' + 1 + 1) := by omega
          simp only [hlt, ↓reduceIte]
          have hlim_eq : idx + 8 * (m' + 1 + 1) = (idx + 8) + 8 * (m' + 1) := by omega
          rw [hlim_eq] at hr91 hle ⊢
          exact ih (idx + 8) st1 fuel hinv1 hr91 hle (by omega)

/-- Single 2-byte tail loop iteration (`0x5A -> 0x6F` or back to `0x5A`). -/
private theorem loop2_iter (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 30)
    (idx lim : Nat) (st : CksumState) (fuel : Nat)
    (hinv : CksumLoopInv st init n idx)
    (hr9 : st.r9 = BitVec.ofNat 64 lim)
    (hlim : lim ≤ n.toNat) (hlt : idx + 2 ≤ lim) :
    ∃ st',
      execCksumLoop (fuel + 6) rfc1071DecodedProg 0x5A st =
        execCksumLoop fuel rfc1071DecodedProg (if idx + 2 < lim then 0x5A else 0x6F) st' ∧
      CksumLoopInv st' init n (idx + 2) ∧
      st'.r9 = BitVec.ofNat 64 lim := by
  rcases hinv with ⟨hflt, hrdi, hrsi, hrdx, hrbx, hrbp, hr12, hr13, hr14, hr15,
    hrsp, hrsp0, hret, hmem, hrd, hr8, heven, hle, h0, hmod⟩
  have hs0 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 idx + 0#64) 2 [(init.rdi, n)] = true := by
    rw [BitVec.add_zero]; exact readable_span_ok init.rdi n idx 2 hn (by omega)
  have step1 := exec_step (fuel := fuel + 5) hflt (show findCksumInstr 0x5A rfc1071DecodedProg = some ⟨0x5A, 0x5F, .movzx32RM16 .rcx .rdi .r8 0#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg] at step1
  simp only [hrdi, hr8, hrd, hmem, hs0, ↓reduceIte] at step1
  let w0 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (readU16 init.mem0 (init.rdi + BitVec.ofNat 64 idx + 0#64)))
  have hw0_nat : w0.toNat = (readU16 init.mem0 (init.rdi + BitVec.ofNat 64 idx)).toNat := by
    simp only [w0, BitVec.add_zero, BitVec.toNat_setWidth]
    have hlt16 : (readU16 init.mem0 (init.rdi + BitVec.ofNat 64 idx)).toNat < 2 ^ 16 := (readU16 _ _).isLt
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32), Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  have step2 := exec_step (fuel := fuel + 4) (st := { st with rcx := w0 }) hflt
    (show findCksumInstr 0x5F rfc1071DecodedProg = some ⟨0x5F, 0x62, .add64RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at step2
  let a1 := st.rax + w0
  let cf1 := decide (2 ^ 64 ≤ st.rax.toNat + w0.toNat + 0)
  have step3 := exec_step (fuel := fuel + 3) (st := { st with rcx := w0, rax := a1, flags := cksumFlagsAdd64 st.rax w0 0 }) hflt
    (show findCksumInstr 0x62 rfc1071DecodedProg = some ⟨0x62, 0x66, .adc64RI8 .rax 0#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at step3
  let c1 := if cf1 then 1 else 0
  let a2 := BitVec.ofNat 64 (a1.toNat + (0#64 : BitVec 64).toNat + c1)
  have step4 := exec_step (fuel := fuel + 2) (st := { st with rcx := w0, rax := a2, flags := cksumFlagsAdd64 a1 0#64 c1 }) hflt
    (show findCksumInstr 0x66 rfc1071DecodedProg = some ⟨0x66, 0x6A, .add64RI8 .r8 2#64⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at step4
  rw [hr8, show BitVec.ofNat 64 idx + 2#64 = BitVec.ofNat 64 (idx + 2) from ofNat64_add idx 2] at step4
  have step5 := exec_step (fuel := fuel + 1) (st := { st with rcx := w0, rax := a2, r8 := BitVec.ofNat 64 (idx + 2), flags := cksumFlagsAdd64 (BitVec.ofNat 64 idx) 2#64 0 }) hflt
    (show findCksumInstr 0x6A rfc1071DecodedProg = some ⟨0x6A, 0x6D, .cmp64RR .r8 .r9⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg] at step5
  rw [hr9] at step5
  have step6 := exec_step (fuel := fuel) (st := { st with rcx := w0, rax := a2, r8 := BitVec.ofNat 64 (idx + 2), flags := cksumFlagsCmp64 (BitVec.ofNat 64 (idx + 2)) (BitVec.ofNat 64 lim) }) hflt
    (show findCksumInstr 0x6D rfc1071DecodedProg = some ⟨0x6D, 0x6F, .jb 0x5A⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, cksumFlagsCmp64] at step6
  simp only [hrdi, hr8, hrd, hmem, hr9] at step1 step2 step3 step4 step5 step6
  have hchain0 : a1 = BitVec.ofNat 64 (st.rax.toNat + w0.toNat + 0) := by
    apply BitVec.eq_of_toNat_eq; simp [a1, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hc1 := adc64_chain_step st.rax w0 false (by simp [st.rax.isLt])
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1; rw [← hchain0] at hc1
  have hclose := adc64_zero_close a1 cf1 hc1.1
  dsimp only at hclose
  have ha2_nat : a2.toNat = a1.toNat + c1 := by simpa [a2] using hclose.1
  have he0 := le2_equiv_be2 init.mem0 init.rdi idx heven
  dsimp only at he0; rw [← hw0_nat] at he0
  have ha2_0 : a2.toNat = 0 ↔ specRawSumBe init.mem0 init.rdi (idx + 2) = 0 := by
    unfold specRawSumBe
    rw [specRawSumBeFrom_add init.mem0 init.rdi 0 idx 2, show 0 + idx = idx by omega]
    rw [ha2_nat, hc1.2.1]; simp only [Nat.add_zero]
    unfold specRawSumBe at h0; omega
  have ha2_mod : (256 * a2.toNat) % 65535 = specRawSumBe init.mem0 init.rdi (idx + 2) % 65535 := by
    have hsum_mod : a2.toNat % 65535 = (st.rax.toNat + w0.toNat) % 65535 := by
      rw [ha2_nat, hc1.2.2]; simp
    have hmul : (256 * a2.toNat) % 65535 = ((256 * st.rax.toNat) % 65535 + (256 * w0.toNat) % 65535) % 65535 := by
      rw [Nat.mul_mod, hsum_mod, ← Nat.mul_mod]; omega
    rw [hmul, hmod, he0.2]
    unfold specRawSumBe
    rw [specRawSumBeFrom_add init.mem0 init.rdi 0 idx 2, show 0 + idx = idx by omega]; omega
  let stNext : CksumState := { st with rdi := init.rdi, mem := init.mem0, readable := [(init.rdi, n)], r9 := BitVec.ofNat 64 lim, rcx := w0, rax := a2, r8 := BitVec.ofNat 64 (idx + 2), flags := cksumFlagsCmp64 (BitVec.ofNat 64 (idx + 2)) (BitVec.ofNat 64 lim) }
  refine ⟨stNext, ?_, ?_, rfl⟩
  · have hchain := step1.trans <| step2.trans <| step3.trans <| step4.trans <| step5.trans step6
    rw [hchain]
    by_cases hnext : idx + 2 < lim <;> simp [hnext, stNext, cksumFlagsCmp64, ult_ofNat_iff (by omega : idx + 2 < 2 ^ 30) (by omega : lim < 2 ^ 30)]
  · exact ⟨hflt, rfl, hrsi, hrdx, hrbx, hrbp, hr12, hr13, hr14, hr15,
      hrsp, hrsp0, hret, rfl, rfl, rfl, by omega, by omega, ha2_0, ha2_mod⟩

/-- Inductive 2-byte tail loop. -/
private theorem loop2_exec (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 30)
    (k : Nat) :
    ∀ (idx : Nat) (st : CksumState) (fuel : Nat),
      CksumLoopInv st init n idx →
      st.r9 = BitVec.ofNat 64 (idx + 2 * k) →
      idx + 2 * k ≤ n.toNat →
      0 < k →
      ∃ st',
        execCksumLoop (fuel + 6 * k) rfc1071DecodedProg 0x5A st =
          execCksumLoop fuel rfc1071DecodedProg 0x6F st' ∧
        CksumLoopInv st' init n (idx + 2 * k) := by
  induction k with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ m ih =>
      intro idx st fuel hinv hr9 hle _
      have hfuel : fuel + 6 * (m + 1) = (fuel + 6 * m) + 6 := by omega
      rw [hfuel]
      rcases loop2_iter init n hn idx (idx + 2 * (m + 1)) st (fuel + 6 * m)
        hinv hr9 hle (by omega) with ⟨st1, hstep, hinv1, hr91⟩
      rw [hstep]
      cases m with
      | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
          exact ⟨st1, rfl, by simpa using hinv1⟩
      | succ m' =>
          have hlt : idx + 2 < idx + 2 * (m' + 1 + 1) := by omega
          simp only [hlt, ↓reduceIte]
          have hlim_eq : idx + 2 * (m' + 1 + 1) = (idx + 2) + 2 * (m' + 1) := by omega
          rw [hlim_eq] at hr91 hle ⊢
          exact ih (idx + 2) st1 fuel hinv1 hr91 hle (by omega)

private theorem find_ck_eq {pc nextPc : Nat} {ins : CksumInstr}
    (h : findCksumInstr pc rfc1071DecodedProg = some ⟨pc, nextPc, ins⟩) :
    findCksumInstr pc rfc1071DecodedProg = some ⟨pc, nextPc, ins⟩ := h

/-- Epilogue execution (`0x80..0xD6` `ret`): 28 straight-line instructions producing exact
RFC 1071 16-bit checksum in `post.rax`. -/
private theorem epilogue_exec (init : MemAbiInitState) (n initSum : BitVec 64)
    (hn : n.toNat < 2 ^ 30) (hinit : initSum.toNat < 2 ^ 32)
    (st : CksumState)
    (hflt : st.fault = false)
    (hrdx : st.rdx = initSum)
    (hrbx : st.rbx = init.rbx0) (hrbp : st.rbp = init.rbp0)
    (hr12 : st.r12 = init.r12_0) (hr13 : st.r13 = init.r13_0)
    (hr14 : st.r14 = init.r14_0) (hr15 : st.r15 = init.r15_0)
    (hrsp : st.rsp = init.rsp0) (hrsp0 : st.rsp0 = init.rsp0)
    (hret : st.retAddr = init.retAddr) (hmem : st.mem = init.mem0)
    (h0 : st.rax.toNat = 0 ↔ specRawSumBe init.mem0 init.rdi n.toNat = 0)
    (hmod : (256 * st.rax.toNat) % 65535 = specRawSumBe init.mem0 init.rdi n.toNat % 65535) :
    ∃ post,
      execCksumLoop 28 rfc1071DecodedProg 0x80 st = some post ∧
      post.rax = specRfc1071CksumBv init.mem0 init.rdi n.toNat initSum.toNat ∧
      post.rax.toNat < 65536 ∧
      post.mem = init.mem0 ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr := by
  have htrunc_zext : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
    intro x
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have hx := x.isLt
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]
  have hlo_add : ∀ a b : BitVec 32,
      BitVec.ofNat 32 ((a + b).toNat + (0#32 : BitVec 32).toNat +
        if decide (2 ^ 32 ≤ a.toNat + b.toNat + 0) then 1 else 0) =
      BitVec.ofNat 32 ((BitVec.ofNat 32 (a.toNat + b.toNat)).toNat +
        if 2 ^ 32 ≤ a.toNat + b.toNat then 1 else 0) := by
    intro a b
    have hab : a + b = BitVec.ofNat 32 (a.toNat + b.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h0_32 : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [hab, h0_32, Nat.add_zero, Nat.add_zero]
    by_cases h : 2 ^ 32 ≤ a.toNat + b.toNat <;> simp [h]
  -- Named intermediate values matching `epilogue_fold_swap_exact`
  let hi32 : BitVec 64 := st.rax >>> 32
  let lo32 : BitVec 32 := BitVec.truncate 32 st.rax
  let hi32_32 : BitVec 32 := BitVec.truncate 32 hi32
  let sum32_total : Nat := lo32.toNat + hi32_32.toNat
  let sum32 : BitVec 32 := BitVec.ofNat 32 sum32_total
  let cf32 : Nat := if 2 ^ 32 ≤ sum32_total then 1 else 0
  let s32 : BitVec 32 := BitVec.ofNat 32 (sum32.toNat + cf32)
  let f1 : BitVec 32 := (s32 &&& 65535#32) + (s32 >>> 16)
  let f2 : BitVec 32 := (f1 &&& 65535#32) + (f1 >>> 16)
  let sw : BitVec 32 := ((f2 <<< 8) ||| (f2 >>> 8)) &&& 65535#32
  let added : BitVec 64 := BitVec.zeroExtend 64 sw + initSum
  let g1 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.truncate 32 added &&& 65535#32) + (added >>> 16)
  let g1_32 : BitVec 32 := BitVec.truncate 32 g1
  let g2 : BitVec 32 := (g1_32 &&& 65535#32) + (g1_32 >>> 16)
  let res : BitVec 64 := BitVec.zeroExtend 64 (g2 ^^^ 65535#32)
  have hfold := epilogue_fold_swap_exact st.rax initSum (specRawSumBe init.mem0 init.rdi n.toNat)
    hinit (specRawSumBe_lt init.mem0 init.rdi n.toNat hn) h0 hmod
  -- Step through 28 instructions via 28 clean `exec_step` rewrites
  have e01 := exec_step (fuel := 27) (st := st) hflt
    (show findCksumInstr 0x80 rfc1071DecodedProg = some ⟨0x80, 0x83, .mov64RR .rcx .rax⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e01
  have e02 := exec_step (fuel := 26) (st := { st with rcx := st.rax }) hflt
    (show findCksumInstr 0x83 rfc1071DecodedProg = some ⟨0x83, 0x87, .shr64RI8 .rcx 32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e02
  have e03 := exec_step (fuel := 25) (st := { st with rcx := hi32, flags := cksumFlagsShift64 hi32 }) hflt
    (show findCksumInstr 0x87 rfc1071DecodedProg = some ⟨0x87, 0x89, .add32RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg] at e03
  have e04 := exec_step (fuel := 24) (st := { st with rcx := hi32, rax := BitVec.zeroExtend 64 (lo32 + hi32_32), flags := cksumFlagsAdd32 lo32 hi32_32 0 }) hflt
    (show findCksumInstr 0x89 rfc1071DecodedProg = some ⟨0x89, 0x8C, .adc32RI8 .rax 0#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, cksumFlagsAdd32] at e04
  rw [htrunc_zext, hlo_add] at e04
  -- Now rax = zeroExtend 64 s32
  let st4 : CksumState := { st with rcx := hi32, rax := BitVec.zeroExtend 64 s32, flags := cksumFlagsAdd32 (lo32 + hi32_32) 0#32 (if decide (2 ^ 32 ≤ lo32.toNat + hi32_32.toNat + 0) then 1 else 0) }
  have e05 := exec_step (fuel := 23) (st := st4) hflt
    (show findCksumInstr 0x8C rfc1071DecodedProg = some ⟨0x8C, 0x8E, .mov32RR .rcx .rax⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st4] at e05
  rw [htrunc_zext] at e05
  have e06 := exec_step (fuel := 22) (st := { st4 with rcx := BitVec.zeroExtend 64 s32 }) hflt
    (show findCksumInstr 0x8E rfc1071DecodedProg = some ⟨0x8E, 0x91, .shr32RI8 .rcx 16⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st4] at e06
  rw [htrunc_zext] at e06
  have e07 := exec_step (fuel := 21) (st := { st4 with rcx := BitVec.zeroExtend 64 (s32 >>> 16), flags := cksumFlagsShift32 (s32 >>> 16) }) hflt
    (show findCksumInstr 0x91 rfc1071DecodedProg = some ⟨0x91, 0x96, .and32EaxI32 0xFFFF#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st4] at e07
  rw [htrunc_zext] at e07
  have e08 := exec_step (fuel := 20) (st := { st4 with rcx := BitVec.zeroExtend 64 (s32 >>> 16), rax := BitVec.zeroExtend 64 (s32 &&& 0xFFFF#32), flags := cksumFlagsLogic32 (s32 &&& 0xFFFF#32) }) hflt
    (show findCksumInstr 0x96 rfc1071DecodedProg = some ⟨0x96, 0x98, .add32RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st4] at e08
  rw [htrunc_zext, htrunc_zext] at e08
  -- Now rax = zeroExtend 64 f1
  let st8 : CksumState := { st4 with rcx := BitVec.zeroExtend 64 (s32 >>> 16), rax := BitVec.zeroExtend 64 f1, flags := cksumFlagsAdd32 (s32 &&& 65535#32) (s32 >>> 16) 0 }
  have e09 := exec_step (fuel := 19) (st := st8) hflt
    (show findCksumInstr 0x98 rfc1071DecodedProg = some ⟨0x98, 0x9A, .mov32RR .rcx .rax⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st8] at e09
  rw [htrunc_zext] at e09
  have e10 := exec_step (fuel := 18) (st := { st8 with rcx := BitVec.zeroExtend 64 f1 }) hflt
    (show findCksumInstr 0x9A rfc1071DecodedProg = some ⟨0x9A, 0x9D, .shr32RI8 .rcx 16⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st8] at e10
  rw [htrunc_zext] at e10
  have e11 := exec_step (fuel := 17) (st := { st8 with rcx := BitVec.zeroExtend 64 (f1 >>> 16), flags := cksumFlagsShift32 (f1 >>> 16) }) hflt
    (show findCksumInstr 0x9D rfc1071DecodedProg = some ⟨0x9D, 0xA2, .and32EaxI32 0xFFFF#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st8] at e11
  rw [htrunc_zext] at e11
  have e12 := exec_step (fuel := 16) (st := { st8 with rcx := BitVec.zeroExtend 64 (f1 >>> 16), rax := BitVec.zeroExtend 64 (f1 &&& 0xFFFF#32), flags := cksumFlagsLogic32 (f1 &&& 0xFFFF#32) }) hflt
    (show findCksumInstr 0xA2 rfc1071DecodedProg = some ⟨0xA2, 0xA4, .add32RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st8] at e12
  rw [htrunc_zext, htrunc_zext] at e12
  -- Now rax = zeroExtend 64 f2
  let st12 : CksumState := { st8 with rcx := BitVec.zeroExtend 64 (f1 >>> 16), rax := BitVec.zeroExtend 64 f2, flags := cksumFlagsAdd32 (f1 &&& 65535#32) (f1 >>> 16) 0 }
  have e13 := exec_step (fuel := 15) (st := st12) hflt
    (show findCksumInstr 0xA4 rfc1071DecodedProg = some ⟨0xA4, 0xA6, .mov32RR .rcx .rax⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st12] at e13
  rw [htrunc_zext] at e13
  have e14 := exec_step (fuel := 14) (st := { st12 with rcx := BitVec.zeroExtend 64 f2 }) hflt
    (show findCksumInstr 0xA6 rfc1071DecodedProg = some ⟨0xA6, 0xA9, .shr32RI8 .rcx 8⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st12] at e14
  rw [htrunc_zext] at e14
  have e15 := exec_step (fuel := 13) (st := { st12 with rcx := BitVec.zeroExtend 64 (f2 >>> 8), flags := cksumFlagsShift32 (f2 >>> 8) }) hflt
    (show findCksumInstr 0xA9 rfc1071DecodedProg = some ⟨0xA9, 0xAC, .shl32RI8 .rax 8⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st12] at e15
  rw [htrunc_zext] at e15
  have e16 := exec_step (fuel := 12) (st := { st12 with rcx := BitVec.zeroExtend 64 (f2 >>> 8), rax := BitVec.zeroExtend 64 (f2 <<< 8), flags := cksumFlagsShift32 (f2 <<< 8) }) hflt
    (show findCksumInstr 0xAC rfc1071DecodedProg = some ⟨0xAC, 0xAE, .or32RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st12] at e16
  rw [htrunc_zext, htrunc_zext] at e16
  have e17 := exec_step (fuel := 11) (st := { st12 with rcx := BitVec.zeroExtend 64 (f2 >>> 8), rax := BitVec.zeroExtend 64 ((f2 <<< 8) ||| (f2 >>> 8)), flags := cksumFlagsLogic32 ((f2 <<< 8) ||| (f2 >>> 8)) }) hflt
    (show findCksumInstr 0xAE rfc1071DecodedProg = some ⟨0xAE, 0xB3, .and32EaxI32 0xFFFF#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st12] at e17
  rw [htrunc_zext] at e17
  -- Now rax = zeroExtend 64 sw
  let st17 : CksumState := { st12 with rcx := BitVec.zeroExtend 64 (f2 >>> 8), rax := BitVec.zeroExtend 64 sw, flags := cksumFlagsLogic32 sw }
  let st18 : CksumState := { st17 with rax := added, flags := cksumFlagsAdd64 (BitVec.zeroExtend 64 sw) initSum 0 }
  have e18 := exec_step (fuel := 10) (st := st17) hflt
    (show findCksumInstr 0xB3 rfc1071DecodedProg = some ⟨0xB3, 0xB6, .add64RR .rax .rdx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, st17, st12, st8, st4] at e18
  have he18_rhs : ({ st17 with rax := BitVec.zeroExtend 64 sw + st.rdx, flags := cksumFlagsAdd64 (BitVec.zeroExtend 64 sw) st.rdx 0 } : CksumState) = st18 := by
    simp only [st18, st17, st12, st8, st4, added, hrdx]
  rw [he18_rhs] at e18
  -- Now rax = added
  have e19 := exec_step (fuel := 9) (st := st18) hflt
    (show findCksumInstr 0xB6 rfc1071DecodedProg = some ⟨0xB6, 0xB9, .mov64RR .rcx .rax⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, st18] at e19
  have e20 := exec_step (fuel := 8) (st := { st18 with rcx := added }) hflt
    (show findCksumInstr 0xB9 rfc1071DecodedProg = some ⟨0xB9, 0xBD, .shr64RI8 .rcx 16⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, st18] at e20
  have e21 := exec_step (fuel := 7) (st := { st18 with rcx := added >>> 16, flags := cksumFlagsShift64 (added >>> 16) }) hflt
    (show findCksumInstr 0xBD rfc1071DecodedProg = some ⟨0xBD, 0xC2, .and32EaxI32 0xFFFF#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st18] at e21
  have e22 := exec_step (fuel := 6) (st := { st18 with rcx := added >>> 16, rax := BitVec.zeroExtend 64 (BitVec.truncate 32 added &&& 0xFFFF#32), flags := cksumFlagsLogic32 (BitVec.truncate 32 added &&& 0xFFFF#32) }) hflt
    (show findCksumInstr 0xC2 rfc1071DecodedProg = some ⟨0xC2, 0xC5, .add64RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, st18] at e22
  -- Now rax = g1
  let st22 : CksumState := { st18 with rcx := added >>> 16, rax := g1, flags := cksumFlagsAdd64 (BitVec.zeroExtend 64 (BitVec.truncate 32 added &&& 65535#32)) (added >>> 16) 0 }
  have e23 := exec_step (fuel := 5) (st := st22) hflt
    (show findCksumInstr 0xC5 rfc1071DecodedProg = some ⟨0xC5, 0xC7, .mov32RR .rcx .rax⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st22] at e23
  have e24 := exec_step (fuel := 4) (st := { st22 with rcx := BitVec.zeroExtend 64 g1_32 }) hflt
    (show findCksumInstr 0xC7 rfc1071DecodedProg = some ⟨0xC7, 0xCA, .shr32RI8 .rcx 16⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st22] at e24
  rw [htrunc_zext] at e24
  have e25 := exec_step (fuel := 3) (st := { st22 with rcx := BitVec.zeroExtend 64 (g1_32 >>> 16), flags := cksumFlagsShift32 (g1_32 >>> 16) }) hflt
    (show findCksumInstr 0xCA rfc1071DecodedProg = some ⟨0xCA, 0xCF, .and32EaxI32 0xFFFF#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st22] at e25
  have e26 := exec_step (fuel := 2) (st := { st22 with rcx := BitVec.zeroExtend 64 (g1_32 >>> 16), rax := BitVec.zeroExtend 64 (g1_32 &&& 0xFFFF#32), flags := cksumFlagsLogic32 (g1_32 &&& 0xFFFF#32) }) hflt
    (show findCksumInstr 0xCF rfc1071DecodedProg = some ⟨0xCF, 0xD1, .add32RR .rax .rcx⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st22] at e26
  rw [htrunc_zext, htrunc_zext] at e26
  have e27 := exec_step (fuel := 1) (st := { st22 with rcx := BitVec.zeroExtend 64 (g1_32 >>> 16), rax := BitVec.zeroExtend 64 g2, flags := cksumFlagsAdd32 (g1_32 &&& 65535#32) (g1_32 >>> 16) 0 }) hflt
    (show findCksumInstr 0xD1 rfc1071DecodedProg = some ⟨0xD1, 0xD6, .xor32EaxI32 0xFFFF#32⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg, st22] at e27
  rw [htrunc_zext] at e27
  let st27 : CksumState := { st22 with rcx := BitVec.zeroExtend 64 (g1_32 >>> 16), rax := res, flags := cksumFlagsLogic32 (g2 ^^^ 65535#32) }
  have e28 : execCksumLoop 1 rfc1071DecodedProg 0xD6 st27 =
      some { rax := res, rbx := init.rbx0, rbp := init.rbp0,
             r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
             rsp := init.rsp0 + 8#64, retPc := init.retAddr,
             flags := cksumFlagsLogic32 (g2 ^^^ 65535#32), mem := init.mem0 } := by
    unfold execCksumLoop
    have hfind : findCksumInstr 0xD6 rfc1071DecodedProg = some ⟨0xD6, 0xD7, .ret⟩ := rfl
    simp only [st27, st22, st18, st17, st12, st8, st4, hflt, Bool.false_eq_true, ↓reduceIte,
      hfind, hrsp, hrsp0, beq_self_eq_true, hrbx, hrbp, hr12, hr13, hr14, hr15, hret, hmem]
  refine ⟨{ rax := res, rbx := init.rbx0, rbp := init.rbp0,
            r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
            rsp := init.rsp0 + 8#64, retPc := init.retAddr,
            flags := cksumFlagsLogic32 (g2 ^^^ 65535#32), mem := init.mem0 }, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact e01.trans <| e02.trans <| e03.trans <| e04.trans <| e05.trans <| e06.trans <| e07.trans <|
      e08.trans <| e09.trans <| e10.trans <| e11.trans <| e12.trans <| e13.trans <| e14.trans <|
      e15.trans <| e16.trans <| e17.trans <| e18.trans <| e19.trans <| e20.trans <| e21.trans <|
      e22.trans <| e23.trans <| e24.trans <| e25.trans <| e26.trans <| e27.trans e28
  · exact hfold.1
  · exact hfold.2

/-! ## 7. Flagship Unbounded Refinement Theorems (`rfc1071_cksum_u8_unbounded_refines`) -/

/-- Exact System V AMD64 precondition for `noble_rfc1071_cksum_u8(data, n, init_sum)`:
- `%rdi = data`, `%rsi = n` (`0 ≤ n < 2^30`), `%rdx = init_sum` (`0 ≤ init_sum < 2^32`)
- Read-only span `init.readable = [(init.rdi, n)]`, non-wrapping in 64-bit address space. -/
@[simp] def rfc1071Precond (init : MemAbiInitState) (n initSum : BitVec 64) : Prop :=
  init.rsi = n ∧
  init.rdx = initSum ∧
  n.toNat < 2 ^ 30 ∧
  initSum.toNat < 2 ^ 32 ∧
  init.readable = [(init.rdi, n)] ∧
  noWrapB (init.rdi, n) = true

/-- Core unbounded refinement of `rfc1071CksumBytes` against pure mathematical `specRfc1071CksumBv`. -/
theorem rfc1071_cksum_u8_unbounded_spec
    (init : MemAbiInitState) (n initSum : BitVec 64)
    (hpre : rfc1071Precond init n initSum) :
    ∃ post,
      execCksumAbi rfc1071CksumBytes (rfc1071LinearFuel n.toNat) init = some post ∧
      post.rax = specRfc1071CksumBv init.mem0 init.rdi n.toNat initSum.toNat ∧
      post.rax.toNat < 65536 ∧
      post.mem = init.mem0 ∧
      memFramePreserved init.mem0 post.mem [] ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr := by
  rcases hpre with ⟨hrsi, hrdx, hn, hinit, hrd, _hnw⟩
  unfold execCksumAbi
  rw [decodeCksumProgram_rfc1071CksumBytes]
  -- Decompose n.toNat into 32-byte, 8-byte, 2-byte, and 1-byte chunks
  let k32 := n.toNat / 32
  let lim32 := 32 * k32
  let k8 := (n.toNat - lim32) / 8
  let lim8 := lim32 + 8 * k8
  let k2 := (n.toNat - lim8) / 2
  let lim2 := lim8 + 2 * k2
  let rem1 := n.toNat - lim2
  have hlim32_eq : n.toNat - n.toNat % 2 ^ 5 = lim32 := by omega
  have hlim8_eq  : n.toNat - n.toNat % 2 ^ 3 = lim8  := by omega
  have hlim2_eq  : n.toNat - n.toNat % 2 ^ 1 = lim2  := by omega
  have hrem1_le  : rem1 ≤ 1 := by omega
  -- Exact tight fuel needed: 6 + 8*k32 + 4 + 5*k8 + 4 + 6*k2 + 5 + 28 = 47 + 8*k32 + 5*k8 + 6*k2
  let tightFuel := 47 + 8 * k32 + 5 * k8 + 6 * k2
  have hfuel_le : tightFuel ≤ rfc1071LinearFuel n.toNat := by
    unfold rfc1071LinearFuel; omega
  -- Prove execution succeeds at `tightFuel`, then lift via `execCksumLoop_fuel_mono`
  suffices htight : ∃ post,
      execCksumLoop tightFuel rfc1071DecodedProg 0 (initCksumState init) = some post ∧
      post.rax = specRfc1071CksumBv init.mem0 init.rdi n.toNat initSum.toNat ∧
      post.rax.toNat < 65536 ∧
      post.mem = init.mem0 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr by
    rcases htight with ⟨post, hex, hrax, hlt, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    exact ⟨post, execCksumLoop_fuel_mono hfuel_le hex, hrax, hlt, hmem,
      by rw [hmem]; exact memFramePreserved_refl _ _,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  -- Stage 0: Prologue (6 steps: 0x00 -> 0x11 or 0x31)
  have hand32 : n &&& BitVec.signExtend 64 0xE0#8 = BitVec.ofNat 64 lim32 := by
    rw [and_neg_pow2_eq n 5 (by omega) hn 0xE0#8 (se_mask_bits 0xE0#8 5 (by omega) (by decide) rfl), hlim32_eq]
  have hand8 : n &&& BitVec.signExtend 64 0xF8#8 = BitVec.ofNat 64 lim8 := by
    rw [and_neg_pow2_eq n 3 (by omega) hn 0xF8#8 (se_mask_bits 0xF8#8 3 (by omega) (by decide) rfl), hlim8_eq]
  have hand2 : n &&& BitVec.signExtend 64 0xFE#8 = BitVec.ofNat 64 lim2 := by
    rw [and_neg_pow2_eq n 1 (by omega) hn 0xFE#8 (se_mask_bits 0xFE#8 1 (by omega) (by decide) rfl), hlim2_eq]
  let fAfter32 := 41 + 5 * k8 + 6 * k2
  let fAfter8  := 37 + 6 * k2
  let fAfter2  := 33
  -- Execute 6 prologue instructions
  have hpro : ∃ st0,
      execCksumLoop tightFuel rfc1071DecodedProg 0 (initCksumState init) =
        execCksumLoop (fAfter32 + 8 * k32) rfc1071DecodedProg (if 0 < lim32 then 0x11 else 0x31) st0 ∧
      CksumLoopInv st0 init n 0 ∧
      st0.r9 = BitVec.ofNat 64 lim32 := by
    have hf0 : tightFuel = (fAfter32 + 8 * k32) + 6 := by omega
    rw [hf0]
    let s0 := initCksumState init
    have e1 := exec_step (fuel := fAfter32 + 8 * k32 + 5) (st := s0) rfl
      (show findCksumInstr 0x00 rfc1071DecodedProg = some ⟨0x00, 0x02, .xor32RR .rax .rax⟩ from rfl) (by decide)
    simp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg,
      BitVec.xor_self] at e1
    have e2 := exec_step (fuel := fAfter32 + 8 * k32 + 4) (st := { s0 with rax := 0#64, flags := cksumFlagsLogic32 0#32 }) rfl
      (show findCksumInstr 0x02 rfc1071DecodedProg = some ⟨0x02, 0x05, .xor32RR .r8 .r8⟩ from rfl) (by decide)
    simp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg,
      BitVec.xor_self] at e2
    have e3 := exec_step (fuel := fAfter32 + 8 * k32 + 3) (st := { s0 with rax := 0#64, r8 := 0#64, flags := cksumFlagsLogic32 0#32 }) rfl
      (show findCksumInstr 0x05 rfc1071DecodedProg = some ⟨0x05, 0x08, .mov64RR .r9 .rsi⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e3
    have e4 := exec_step (fuel := fAfter32 + 8 * k32 + 2) (st := { s0 with rax := 0#64, r8 := 0#64, r9 := s0.rsi, flags := cksumFlagsLogic32 0#32 }) rfl
      (show findCksumInstr 0x08 rfc1071DecodedProg = some ⟨0x08, 0x0C, .and64RI8 .r9 (BitVec.signExtend 64 0xE0#8)⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e4
    have he4_rhs : ({ s0 with rax := 0#64, r8 := 0#64, r9 := s0.rsi &&& BitVec.signExtend 64 0xE0#8, flags := cksumFlagsLogic64 (s0.rsi &&& BitVec.signExtend 64 0xE0#8) } : CksumState) =
        { s0 with rax := 0#64, r8 := 0#64, r9 := BitVec.ofNat 64 lim32, flags := cksumFlagsLogic64 (BitVec.ofNat 64 lim32) } := by
      have hrsi0 : s0.rsi = n := hrsi
      simp only [hrsi0, hand32]
    rw [he4_rhs] at e4
    have e5 := exec_step (fuel := fAfter32 + 8 * k32 + 1) (st := { s0 with rax := 0#64, r8 := 0#64, r9 := BitVec.ofNat 64 lim32, flags := cksumFlagsLogic64 (BitVec.ofNat 64 lim32) }) rfl
      (show findCksumInstr 0x0C rfc1071DecodedProg = some ⟨0x0C, 0x0F, .cmp64RR .r8 .r9⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg] at e5
    have e6 := exec_step (fuel := fAfter32 + 8 * k32) (st := { s0 with rax := 0#64, r8 := 0#64, r9 := BitVec.ofNat 64 lim32, flags := cksumFlagsCmp64 0#64 (BitVec.ofNat 64 lim32) }) rfl
      (show findCksumInstr 0x0F rfc1071DecodedProg = some ⟨0x0F, 0x11, .jae 0x31⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, cksumFlagsCmp64] at e6
    have he6_pc : (!BitVec.ult 0#64 (BitVec.ofNat 64 lim32)) = !decide (0 < lim32) := by
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ult_ofNat_iff (by omega) (by omega)]
    rw [he6_pc] at e6
    let st0 : CksumState := { s0 with rax := 0#64, r8 := 0#64, r9 := BitVec.ofNat 64 lim32, flags := cksumFlagsCmp64 0#64 (BitVec.ofNat 64 lim32) }
    refine ⟨st0, ?_, ?_, rfl⟩
    · have hchain := e1.trans <| e2.trans <| e3.trans <| e4.trans <| e5.trans e6
      rw [hchain]
      by_cases h : 0 < lim32 <;> simp [h, st0]
    · exact ⟨rfl, rfl, hrsi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrd,
        rfl, by omega, by omega, by simp [st0, specRawSumBe, specRawSumBeFrom],
        by simp [st0, specRawSumBe, specRawSumBeFrom]⟩
  rcases hpro with ⟨st0, hpro_ex, hinv0, hr9_0⟩
  -- Stage 1: 32-byte loop (0x11 -> 0x31)
  have hst1 : ∃ st1,
      execCksumLoop (fAfter32 + 8 * k32) rfc1071DecodedProg (if 0 < lim32 then 0x11 else 0x31) st0 =
        execCksumLoop fAfter32 rfc1071DecodedProg 0x31 st1 ∧
      CksumLoopInv st1 init n lim32 := by
    by_cases hk : 0 < k32
    · have hpos : 0 < lim32 := by omega
      simp only [hpos, ↓reduceIte]
      have hres := loop32_exec init n hn k32 0 st0 fAfter32 hinv0 (by simpa [lim32] using hr9_0) (by omega) hk
      simpa [lim32] using hres
    · have hk0 : k32 = 0 := by omega
      have hl0 : lim32 = 0 := by omega
      simp only [hl0, Nat.lt_irrefl, ↓reduceIte, hk0, Nat.mul_zero, Nat.add_zero]
      exact ⟨st0, rfl, hinv0⟩
  rcases hst1 with ⟨st1, h32_ex, hinv1⟩
  -- Stage 2: 8-byte loop check + loop (0x31 -> 0x4E)
  have hst2 : ∃ st2,
      execCksumLoop fAfter32 rfc1071DecodedProg 0x31 st1 =
        execCksumLoop fAfter8 rfc1071DecodedProg 0x4E st2 ∧
      CksumLoopInv st2 init n lim8 := by
    rcases hinv1 with ⟨hflt, hrdi, hrsi1, hrdx1, hrbx1, hrbp1, hr121, hr131, hr141, hr151,
      hrsp1, hrsp01, hret1, hmem1, hrd1, hr81, hev1, hle1, h01, hmod1⟩
    have hf : fAfter32 = (fAfter8 + 5 * k8) + 4 := by omega
    rw [hf]
    have e1 := exec_step (fuel := fAfter8 + 5 * k8 + 3) hflt
      (show findCksumInstr 0x31 rfc1071DecodedProg = some ⟨0x31, 0x34, .mov64RR .r9 .rsi⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e1
    have he1_rhs : ({ st1 with r9 := st1.rsi } : CksumState) = { st1 with r9 := n } := by simp only [hrsi1]
    rw [he1_rhs] at e1
    have e2 := exec_step (fuel := fAfter8 + 5 * k8 + 2) (st := { st1 with r9 := n }) hflt
      (show findCksumInstr 0x34 rfc1071DecodedProg = some ⟨0x34, 0x38, .and64RI8 .r9 (BitVec.signExtend 64 0xF8#8)⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e2
    rw [hand8] at e2
    have e3 := exec_step (fuel := fAfter8 + 5 * k8 + 1) (st := { st1 with r9 := BitVec.ofNat 64 lim8, flags := cksumFlagsLogic64 (BitVec.ofNat 64 lim8) }) hflt
      (show findCksumInstr 0x38 rfc1071DecodedProg = some ⟨0x38, 0x3B, .cmp64RR .r8 .r9⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg] at e3
    have he3_rhs : ({ st1 with r9 := BitVec.ofNat 64 lim8, flags := cksumFlagsCmp64 st1.r8 (BitVec.ofNat 64 lim8) } : CksumState) =
        { st1 with r9 := BitVec.ofNat 64 lim8, flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim32) (BitVec.ofNat 64 lim8) } := by
      simp only [hr81]
    rw [he3_rhs] at e3
    have e4 := exec_step (fuel := fAfter8 + 5 * k8) (st := { st1 with r9 := BitVec.ofNat 64 lim8, flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim32) (BitVec.ofNat 64 lim8) }) hflt
      (show findCksumInstr 0x3B rfc1071DecodedProg = some ⟨0x3B, 0x3D, .jae 0x4E⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, cksumFlagsCmp64] at e4
    have he4_pc : (!BitVec.ult (BitVec.ofNat 64 lim32) (BitVec.ofNat 64 lim8)) = !decide (lim32 < lim8) := by
      rw [ult_ofNat_iff (by omega) (by omega)]
    rw [he4_pc] at e4
    let st1' : CksumState := { st1 with r9 := BitVec.ofNat 64 lim8, flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim32) (BitVec.ofNat 64 lim8) }
    have hinv1' : CksumLoopInv st1' init n lim32 :=
      ⟨hflt, hrdi, hrsi1, hrdx1, hrbx1, hrbp1, hr121, hr131, hr141, hr151,
       hrsp1, hrsp01, hret1, hmem1, hrd1, hr81, hev1, hle1, h01, hmod1⟩
    rw [e1.trans <| e2.trans <| e3.trans e4]
    by_cases hk : 0 < k8
    · have hlt : lim32 < lim8 := by omega
      simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact loop8_exec init n hn k8 lim32 st1' fAfter8 hinv1' rfl (by omega) hk
    · have hk0 : k8 = 0 := by omega
      have hnl : ¬(lim32 < lim8) := by omega
      simp only [hnl, decide_false, Bool.not_false, ↓reduceIte, hk0, Nat.mul_zero, Nat.add_zero]
      exact ⟨st1', rfl, by simpa [lim8, hk0] using hinv1'⟩
  rcases hst2 with ⟨st2, h8_ex, hinv2⟩
  -- Stage 3: 2-byte loop check + loop (0x4E -> 0x6F)
  have hst3 : ∃ st3,
      execCksumLoop fAfter8 rfc1071DecodedProg 0x4E st2 =
        execCksumLoop fAfter2 rfc1071DecodedProg 0x6F st3 ∧
      CksumLoopInv st3 init n lim2 := by
    rcases hinv2 with ⟨hflt, hrdi, hrsi2, hrdx2, hrbx2, hrbp2, hr122, hr132, hr142, hr152,
      hrsp2, hrsp02, hret2, hmem2, hrd2, hr82, hev2, hle2, h02, hmod2⟩
    have hf : fAfter8 = (fAfter2 + 6 * k2) + 4 := by omega
    rw [hf]
    have e1 := exec_step (fuel := fAfter2 + 6 * k2 + 3) hflt
      (show findCksumInstr 0x4E rfc1071DecodedProg = some ⟨0x4E, 0x51, .mov64RR .r9 .rsi⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e1
    have he1_rhs : ({ st2 with r9 := st2.rsi } : CksumState) = { st2 with r9 := n } := by simp only [hrsi2]
    rw [he1_rhs] at e1
    have e2 := exec_step (fuel := fAfter2 + 6 * k2 + 2) (st := { st2 with r9 := n }) hflt
      (show findCksumInstr 0x51 rfc1071DecodedProg = some ⟨0x51, 0x55, .and64RI8 .r9 (BitVec.signExtend 64 0xFE#8)⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e2
    rw [hand2] at e2
    have e3 := exec_step (fuel := fAfter2 + 6 * k2 + 1) (st := { st2 with r9 := BitVec.ofNat 64 lim2, flags := cksumFlagsLogic64 (BitVec.ofNat 64 lim2) }) hflt
      (show findCksumInstr 0x55 rfc1071DecodedProg = some ⟨0x55, 0x58, .cmp64RR .r8 .r9⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg] at e3
    have he3_rhs : ({ st2 with r9 := BitVec.ofNat 64 lim2, flags := cksumFlagsCmp64 st2.r8 (BitVec.ofNat 64 lim2) } : CksumState) =
        { st2 with r9 := BitVec.ofNat 64 lim2, flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim8) (BitVec.ofNat 64 lim2) } := by
      simp only [hr82]
    rw [he3_rhs] at e3
    have e4 := exec_step (fuel := fAfter2 + 6 * k2) (st := { st2 with r9 := BitVec.ofNat 64 lim2, flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim8) (BitVec.ofNat 64 lim2) }) hflt
      (show findCksumInstr 0x58 rfc1071DecodedProg = some ⟨0x58, 0x5A, .jae 0x6F⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, cksumFlagsCmp64] at e4
    have he4_pc : (!BitVec.ult (BitVec.ofNat 64 lim8) (BitVec.ofNat 64 lim2)) = !decide (lim8 < lim2) := by
      rw [ult_ofNat_iff (by omega) (by omega)]
    rw [he4_pc] at e4
    let st2' : CksumState := { st2 with r9 := BitVec.ofNat 64 lim2, flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim8) (BitVec.ofNat 64 lim2) }
    have hinv2' : CksumLoopInv st2' init n lim8 :=
      ⟨hflt, hrdi, hrsi2, hrdx2, hrbx2, hrbp2, hr122, hr132, hr142, hr152,
       hrsp2, hrsp02, hret2, hmem2, hrd2, hr82, hev2, hle2, h02, hmod2⟩
    rw [e1.trans <| e2.trans <| e3.trans e4]
    by_cases hk : 0 < k2
    · have hlt : lim8 < lim2 := by omega
      simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact loop2_exec init n hn k2 lim8 st2' fAfter2 hinv2' rfl (by omega) hk
    · have hk0 : k2 = 0 := by omega
      have hnl : ¬(lim8 < lim2) := by omega
      simp only [hnl, decide_false, Bool.not_false, ↓reduceIte, hk0, Nat.mul_zero, Nat.add_zero]
      exact ⟨st2', rfl, by simpa [lim2, hk0] using hinv2'⟩
  rcases hst3 with ⟨st3, h2_ex, hinv3⟩
  -- Stage 4: Odd-byte tail (0x6F -> 0x80) + Stage 5: Epilogue (0x80 -> ret)
  rcases hinv3 with ⟨hflt, hrdi, hrsi3, hrdx3, hrbx3, hrbp3, hr123, hr133, hr143, hr153,
    hrsp3, hrsp03, hret3, hmem3, hrd3, hr83, hev3, hle3, h03, hmod3⟩
  let st3f : CksumState := { st3 with flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim2) n }
  have e6f := exec_step (fuel := 32) hflt
    (show findCksumInstr 0x6F rfc1071DecodedProg = some ⟨0x6F, 0x72, .cmp64RR .r8 .rsi⟩ from rfl) (by decide)
  dsimp only [execCksumInstr, CksumState.getReg] at e6f
  have he6f_rhs : ({ st3 with flags := cksumFlagsCmp64 st3.r8 st3.rsi } : CksumState) = st3f := by
    simp only [st3f, hr83, hrsi3]
  rw [he6f_rhs] at e6f
  have e72 := exec_step (fuel := 31) (st := st3f) hflt
    (show findCksumInstr 0x72 rfc1071DecodedProg = some ⟨0x72, 0x74, .jae 0x80⟩ from rfl) (by decide)
  have he72_step : execCksumInstr 0x74 st3f (.jae 0x80) = (if (!decide (lim2 < n.toNat)) then 0x80 else 0x74, st3f) := by
    simp only [execCksumInstr, st3f, cksumFlagsCmp64, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lim2 < 2 ^ 64)]
  rw [he72_step] at e72
  rw [hpro_ex, h32_ex, h8_ex, h2_ex]
  by_cases hodd : lim2 < n.toNat
  · -- Odd length: execute 3 instructions (0x74, 0x79, 0x7C) then epilogue with 28 steps
    have hlim2_succ : lim2 + 1 = n.toNat := by omega
    have hs1 : inAnyRangeSpanB (init.rdi + BitVec.ofNat 64 lim2 + 0#64) 1 [(init.rdi, n)] = true := by
      rw [BitVec.add_zero]; exact readable_span_ok init.rdi n lim2 1 hn (by omega)
    let wb : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 lim2 + 0#64)))
    have e74 := exec_step (fuel := 30) (st := st3f) hflt
      (show findCksumInstr 0x74 rfc1071DecodedProg = some ⟨0x74, 0x79, .movzx32RM8 .rcx .rdi .r8 0#64⟩ from rfl) (by decide)
    have he74_step : execCksumInstr 0x79 st3f (.movzx32RM8 .rcx .rdi .r8 0#64) = (0x79, { st3f with rcx := wb }) := by
      simp only [execCksumInstr, CksumState.getReg, CksumState.setReg32, CksumState.setReg,
        st3f, hrdi, hr83, hrd3, hmem3, hs1, ↓reduceIte, wb]
    rw [he74_step] at e74
    have hwb_nat : wb.toNat = (init.mem0 (init.rdi + BitVec.ofNat 64 lim2)).toNat := by
      simp only [wb, BitVec.add_zero, readU8Bv, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
      have hlt8 := (init.mem0 (init.rdi + BitVec.ofNat 64 lim2)).toNat_lt
      rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32), Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
    have e79 := exec_step (fuel := 29) (st := { st3f with rcx := wb }) hflt
      (show findCksumInstr 0x79 rfc1071DecodedProg = some ⟨0x79, 0x7C, .add64RR .rax .rcx⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg] at e79
    let a1 := st3.rax + wb
    let cf1 := decide (2 ^ 64 ≤ st3.rax.toNat + wb.toNat + 0)
    have e7c := exec_step (fuel := 28) (st := { st3f with rcx := wb, rax := a1, flags := cksumFlagsAdd64 st3.rax wb 0 }) hflt
      (show findCksumInstr 0x7C rfc1071DecodedProg = some ⟨0x7C, 0x80, .adc64RI8 .rax 0#64⟩ from rfl) (by decide)
    dsimp only [execCksumInstr, CksumState.getReg, CksumState.setReg, cksumFlagsAdd64] at e7c
    let c1 := if cf1 then 1 else 0
    let a2 := BitVec.ofNat 64 (a1.toNat + (0#64 : BitVec 64).toNat + c1)
    have hchain0 : a1 = BitVec.ofNat 64 (st3.rax.toNat + wb.toNat + 0) := by
      apply BitVec.eq_of_toNat_eq; simp [a1, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hc1 := adc64_chain_step st3.rax wb false (by simp [st3.rax.isLt])
    simp only [Bool.false_eq_true, ↓reduceIte] at hc1; rw [← hchain0] at hc1
    have hclose := adc64_zero_close a1 cf1 hc1.1
    dsimp only at hclose
    have ha2_nat : a2.toNat = a1.toNat + c1 := by simpa [a2] using hclose.1
    have he1 := le1_equiv_be1 init.mem0 init.rdi lim2 hev3
    dsimp only at he1; rw [← hwb_nat] at he1
    have ha2_0 : a2.toNat = 0 ↔ specRawSumBe init.mem0 init.rdi n.toNat = 0 := by
      rw [← hlim2_succ]; unfold specRawSumBe
      rw [specRawSumBeFrom_add init.mem0 init.rdi 0 lim2 1, show 0 + lim2 = lim2 by omega]
      rw [ha2_nat, hc1.2.1]; simp only [Nat.add_zero]
      unfold specRawSumBe at h03; omega
    have ha2_mod : (256 * a2.toNat) % 65535 = specRawSumBe init.mem0 init.rdi n.toNat % 65535 := by
      have hsum_mod : a2.toNat % 65535 = (st3.rax.toNat + wb.toNat) % 65535 := by
        rw [ha2_nat, hc1.2.2]; simp
      have hmul : (256 * a2.toNat) % 65535 = ((256 * st3.rax.toNat) % 65535 + (256 * wb.toNat) % 65535) % 65535 := by
        rw [Nat.mul_mod, hsum_mod, ← Nat.mul_mod]; omega
      rw [hmul, hmod3, he1.2, ← hlim2_succ]
      unfold specRawSumBe
      rw [specRawSumBeFrom_add init.mem0 init.rdi 0 lim2 1, show 0 + lim2 = lim2 by omega]; omega
    rcases epilogue_exec init n initSum hn hinit
      { st3 with rcx := wb, rax := a2, flags := cksumFlagsAdd64 a1 0#64 c1 }
      hflt (by rw [hrdx3, hrdx]) hrbx3 hrbp3 hr123 hr133 hr143 hr153 hrsp3 hrsp03 hret3 hmem3 ha2_0 ha2_mod with
      ⟨post, hep, hrest⟩
    refine ⟨post, ?_, hrest⟩
    rw [e6f.trans e72]
    simp only [hodd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact e74.trans <| e79.trans <| e7c.trans hep
  · -- Even length: branch directly to 0x80 with 31 >= 28 fuel
    have hlim2_eq_n : lim2 = n.toNat := by omega
    rw [hlim2_eq_n] at h03 hmod3
    rcases epilogue_exec init n initSum hn hinit
      { st3 with flags := cksumFlagsCmp64 (BitVec.ofNat 64 lim2) n }
      hflt (by rw [hrdx3, hrdx]) hrbx3 hrbp3 hr123 hr133 hr143 hr153 hrsp3 hrsp03 hret3 hmem3 h03 hmod3 with
      ⟨post, hep, hrest⟩
    refine ⟨post, ?_, hrest⟩
    rw [e6f.trans e72]
    simp only [hodd, decide_false, Bool.not_false, ↓reduceIte]
    exact execCksumLoop_fuel_mono (by omega : 28 ≤ 31) hep

/-- **FLAGSHIP UNBOUNDED REFINEMENT THEOREM (`GPU-HW-55B`)**:
For ALL `n < 2^30`, ALL `init_sum < 2^32`, ALL non-wrapping `[data, data + n)`, and ALL
universally quantified initial GPRs, Intel SDM poison flags, and arbitrary caller memory:
`rfc1071CksumBytes` terminates cleanly in linear fuel (`128 + 4 * n`) with zero faults/OOB reads,
`post.rax` equals the EXACT `NobleMemSem` unbounded evaluation of `rfc1071NobleProg` AND
`post.rax.toNat < 65536`, `post.mem = init.mem0` (zero memory writes!), and all callee-saved
GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, and `retPc` are strictly preserved! -/
theorem rfc1071_cksum_u8_unbounded_refines
    (init : MemAbiInitState) (n initSum : BitVec 64)
    (hpre : rfc1071Precond init n initSum) :
    ∃ post,
      execCksumAbi rfc1071CksumBytes (rfc1071LinearFuel n.toNat) init = some post ∧
      post.rax = (evalMemProgramUnbounded rfc1071NobleProg
        [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal ∧
      post.rax.toNat < 65536 ∧
      post.mem = init.mem0 ∧
      memFramePreserved init.mem0 post.mem [] ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr := by
  rcases rfc1071_cksum_u8_unbounded_spec init n initSum hpre with
    ⟨post, hex, hrax, hlt, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  have hnoble := eval_rfc1071NobleProg_eq init.rdi n initSum init.rcx init.r8_0 init.r9_0
    init.mem0 hpre.2.2.1 hpre.2.2.2.1
  have hret_eq : (evalMemProgramUnbounded rfc1071NobleProg
      [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal =
      specRfc1071CksumBv init.mem0 init.rdi n.toNat initSum.toNat := by
    rw [hpre.1, hpre.2.1, hnoble]
  exact ⟨post, hex, by rw [hrax, hret_eq], hlt, hmem, hframe,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-- Generic AST-recognizer refinement theorem: holds for ANY Noble `.nssa` program accepted by
`extractRfc1071Prog`. -/
theorem rfc1071_cksum_u8_unbounded_refines_prog
    (prog : MemProgram) (ids : Rfc1071AstIds)
    (hext : extractRfc1071Prog prog = some ids)
    (init : MemAbiInitState) (n initSum : BitVec 64)
    (hpre : rfc1071Precond init n initSum) :
    ∃ post,
      execCksumAbi rfc1071CksumBytes (rfc1071LinearFuel n.toNat) init = some post ∧
      post.rax = (evalMemProgramUnbounded prog
        [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal ∧
      post.rax.toNat < 65536 ∧
      post.mem = init.mem0 ∧
      memFramePreserved init.mem0 post.mem [] := by
  rcases rfc1071_cksum_u8_unbounded_spec init n initSum hpre with
    ⟨post, hex, hrax, hlt, hmem, hframe, _⟩
  have hnoble := extractRfc1071Prog_sound hext init.rdi n initSum init.rcx init.r8_0 init.r9_0
    init.mem0 hpre.2.2.1 hpre.2.2.2.1
  have hret_eq : (evalMemProgramUnbounded prog
      [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal =
      specRfc1071CksumBv init.mem0 init.rdi n.toNat initSum.toNat := by
    rw [hpre.1, hpre.2.1, hnoble]
  exact ⟨post, hex, by rw [hrax, hret_eq], hlt, hmem, hframe⟩

/-! ## 8. RFC 1071 Concrete Sanity Theorems & Fail-Closed Tamper Rejection -/

/-- Helper loading a concrete byte list into memory at `base`. -/
def loadBytesAt (base : BitVec 64) (bs : List UInt8) : Mem :=
  let rec go (idx : Nat) : List UInt8 → Mem
    | [] => emptyMem
    | b :: rest => writeU8 (go (idx + 1) rest) (base + BitVec.ofNat 64 idx) b
  go 0 bs

/-- Classic RFC 1071 Section 3 test vector: `[00, 01, f2, 03, f4, f5, f6, f7]`, `init_sum = 0`.
16-bit big-endian sum: `0x0001 + 0xF203 + 0xF4F5 + 0xF6F7 = 0x2DDF0 -> fold 0xDDF2 -> ~ = 0x220D`. -/
def rfc1071Section3Mem : Mem :=
  loadBytesAt 0x1000#64 [0x00, 0x01, 0xF2, 0x03, 0xF4, 0xF5, 0xF6, 0xF7]

theorem rfc1071_section3_vector_exact :
    specRfc1071CksumBv rfc1071Section3Mem 0x1000#64 8 0 = 0x220D#64 := by
  decide

/-- Machine-code execution on RFC 1071 Section 3 test vector returns exact `0x220D#64`. -/
theorem rfc1071_section3_exec_exact :
    ∃ post,
      execCksumAbi rfc1071CksumBytes (rfc1071LinearFuel 8)
        (defaultMemAbiInit 0x1000#64 8#64 0#64 0#64 rfc1071Section3Mem [(0x1000#64, 8#64)]) = some post ∧
      post.rax = 0x220D#64 := by
  have hpre : rfc1071Precond
      (defaultMemAbiInit 0x1000#64 8#64 0#64 0#64 rfc1071Section3Mem [(0x1000#64, 8#64)])
      8#64 0#64 := by
    refine ⟨rfl, rfl, by decide, by decide, rfl, by decide⟩
  rcases rfc1071_cksum_u8_unbounded_spec _ 8#64 0#64 hpre with ⟨post, hex, hrax, _⟩
  exact ⟨post, hex, by rw [hrax]; exact rfc1071_section3_vector_exact⟩

/-- Odd-length RFC 1071 sanity vector: `[0x45, 0x00, 0x01]`, `init_sum = 0` -> `0x4500 + 0x0100 = 0x4600 -> 0xB9FF`. -/
def rfc1071OddMem : Mem :=
  loadBytesAt 0x2000#64 [0x45, 0x00, 0x01]

theorem rfc1071_odd_vector_exact :
    specRfc1071CksumBv rfc1071OddMem 0x2000#64 3 0 = 0xB9FF#64 := by
  decide

/-- Empty-buffer / all-zero RFC 1071 boundary: `n = 0, init_sum = 0` -> `0xFFFF`. -/
theorem rfc1071_empty_zero_exact :
    specRfc1071CksumBv emptyMem 0x1000#64 0 0 = 0xFFFF#64 := by
  decide

/-- All-`0xFF` 2-byte boundary: `[0xFF, 0xFF], init_sum = 0` -> `0x0000` (preserves nonzero `0xFFFF` fold!). -/
def rfc1071AllFfMem : Mem :=
  loadBytesAt 0x3000#64 [0xFF, 0xFF]

theorem rfc1071_all_ff_exact :
    specRfc1071CksumBv rfc1071AllFfMem 0x3000#64 2 0 = 0x0000#64 := by
  decide

/-- Fail-closed tamper test (1): corrupting the first opcode byte (`0x31 -> 0xF1`) fails closed
at decode time (`decodeCksumProgram = none` and `execCksumAbi = none`). -/
def tamperedOpcodeBytes : List UInt8 :=
  (0xF1 :: cksumSeg0.tail) ++ cksumSeg1 ++ cksumSeg2 ++ cksumSeg3

theorem neg_tampered_opcode_rejected :
    decodeCksumProgram tamperedOpcodeBytes = none ∧
    ∀ fuel init, execCksumAbi tamperedOpcodeBytes fuel init = none := by
  have hlen : (Array.mk tamperedOpcodeBytes).size = 215 := by
    change ((0xF1 :: cksumSeg0.tail) ++ cksumSeg1 ++ cksumSeg2 ++ cksumSeg3).length = 215
    have ht : (0xF1 :: cksumSeg0.tail).length = 49 := rfl
    simp only [List.length_append, ht, seg1_len, seg2_len, seg3_len]
  have hb0 : getByteAt (Array.mk tamperedOpcodeBytes) 0 = some 0xF1 := by
    simp only [getByteAt, tamperedOpcodeBytes, List.append_assoc]
    rfl
  have hdec0 : decodeCksumInstrAtArr (Array.mk tamperedOpcodeBytes) 0 = none := by
    unfold decodeCksumInstrAtArr decodeCksumInstrFrom
    rw [hb0]
    rfl
  have hdec : decodeCksumProgram tamperedOpcodeBytes = none := by
    unfold decodeCksumProgram
    dsimp only
    rw [hlen]
    unfold decodeCksumProgLoop
    simp [hlen, hdec0]
  refine ⟨hdec, fun fuel init => ?_⟩
  unfold execCksumAbi
  rw [hdec]

/-- Fail-closed tamper test (2): 1-bit complement mask tamper (`0xFFFF -> 0xFFFE` at offset `0xD2`,
flipping the LSB of the final `xor eax, 0xFFFF` immediate) is mathematically refuted! -/
private def cksumSeg3Tampered : List UInt8 :=
  cksumSeg3.set (0xD2 - 164) 0xFE

def tamperedMaskBytes : List UInt8 :=
  cksumSeg0 ++ cksumSeg1 ++ cksumSeg2 ++ cksumSeg3Tampered

private def tamperedByte (i : Nat) : Option UInt8 :=
  if i < 49 then cksumSeg0[i]?
  else if i < 111 then cksumSeg1[i - 49]?
  else if i < 164 then cksumSeg2[i - 111]?
  else cksumSeg3Tampered[i - 164]?

private theorem seg3Tampered_len : cksumSeg3Tampered.length = 51 := rfl

private theorem getByteAt_tampered :
    getByteAt (Array.mk tamperedMaskBytes) = tamperedByte := by
  funext i
  simp only [getByteAt, tamperedMaskBytes, tamperedByte]
  by_cases h0 : i < 49
  · simp only [h0, ↓reduceIte, List.append_assoc]
    exact List.getElem?_append_left (by rw [seg0_len]; exact h0)
  · simp only [h0, ↓reduceIte, List.append_assoc]
    rw [List.getElem?_append_right (by rw [seg0_len]; omega), seg0_len]
    by_cases h1 : i < 111
    · simp only [h1, ↓reduceIte]
      exact List.getElem?_append_left (by rw [seg1_len]; omega)
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [seg1_len]; omega), seg1_len,
          show i - 49 - 62 = i - 111 by omega]
      by_cases h2 : i < 164
      · simp only [h2, ↓reduceIte]
        exact List.getElem?_append_left (by rw [seg2_len]; omega)
      · simp only [h2, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [seg2_len]; omega), seg2_len,
            show i - 111 - 53 = i - 164 by omega]

private theorem tampered_size : (Array.mk tamperedMaskBytes).size = 215 := by
  change (cksumSeg0 ++ cksumSeg1 ++ cksumSeg2 ++ cksumSeg3Tampered).length = 215
  simp only [List.length_append, seg0_len, seg1_len, seg2_len, seg3Tampered_len]

private def tamperedChunk5 : List DecodedCksumInstr := [
  ⟨0xA9, 0xAC, .shl32RI8 .rax 8⟩,
  ⟨0xAC, 0xAE, .or32RR .rax .rcx⟩,
  ⟨0xAE, 0xB3, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xB3, 0xB6, .add64RR .rax .rdx⟩,
  ⟨0xB6, 0xB9, .mov64RR .rcx .rax⟩,
  ⟨0xB9, 0xBD, .shr64RI8 .rcx 16⟩,
  ⟨0xBD, 0xC2, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xC2, 0xC5, .add64RR .rax .rcx⟩,
  ⟨0xC5, 0xC7, .mov32RR .rcx .rax⟩,
  ⟨0xC7, 0xCA, .shr32RI8 .rcx 16⟩,
  ⟨0xCA, 0xCF, .and32EaxI32 0xFFFF#32⟩,
  ⟨0xCF, 0xD1, .add32RR .rax .rcx⟩,
  ⟨0xD1, 0xD6, .xor32EaxI32 0xFFFE#32⟩,
  ⟨0xD6, 0xD7, .ret⟩
]

private def tamperedDecodedProg : List DecodedCksumInstr :=
  decChunk0 ++ (decChunk1 ++ (decChunk2 ++ (decChunk3 ++ (decChunk4 ++ tamperedChunk5))))

private theorem decode_tamp_step {fuel pc nextPc : Nat} {ins : CksumInstr}
    {rest : List DecodedCksumInstr}
    (hne : pc ≠ 215) (hlt : pc < nextPc)
    (hdec : decodeCksumInstrFrom tamperedByte pc = some ⟨pc, nextPc, ins⟩)
    (hrest : decodeCksumProgLoop (Array.mk tamperedMaskBytes) fuel nextPc = some rest) :
    decodeCksumProgLoop (Array.mk tamperedMaskBytes) (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) := by
  unfold decodeCksumProgLoop
  have hbeq : (pc == (Array.mk tamperedMaskBytes).size) = false := by
    rw [tampered_size]; exact beq_false_of_ne hne
  have hdec' : decodeCksumInstrAtArr (Array.mk tamperedMaskBytes) pc = some ⟨pc, nextPc, ins⟩ := by
    unfold decodeCksumInstrAtArr; rw [getByteAt_tampered]; exact hdec
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec', hlt, hrest]

private theorem decode_tamp_chunk5 :
    decodeCksumProgLoop (Array.mk tamperedMaskBytes) 163 0xA9 = some tamperedChunk5 := by
  unfold tamperedChunk5
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  unfold decodeCksumProgLoop
  rw [tampered_size]
  simp

private theorem decode_tamp_chunk4 :
    decodeCksumProgLoop (Array.mk tamperedMaskBytes) 174 0x89 = some (decChunk4 ++ tamperedChunk5) := by
  unfold decChunk4; simp only [List.cons_append, List.nil_append]
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  exact decode_tamp_chunk5

private theorem decode_tamp_chunk3 :
    decodeCksumProgLoop (Array.mk tamperedMaskBytes) 186 0x62 =
      some (decChunk3 ++ (decChunk4 ++ tamperedChunk5)) := by
  unfold decChunk3; simp only [List.cons_append, List.nil_append]
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  exact decode_tamp_chunk4

private theorem decode_tamp_chunk2 :
    decodeCksumProgLoop (Array.mk tamperedMaskBytes) 198 0x3B =
      some (decChunk2 ++ (decChunk3 ++ (decChunk4 ++ tamperedChunk5))) := by
  unfold decChunk2; simp only [List.cons_append, List.nil_append]
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  exact decode_tamp_chunk3

private theorem decode_tamp_chunk1 :
    decodeCksumProgLoop (Array.mk tamperedMaskBytes) 209 0x11 =
      some (decChunk1 ++ (decChunk2 ++ (decChunk3 ++ (decChunk4 ++ tamperedChunk5)))) := by
  unfold decChunk1; simp only [List.cons_append, List.nil_append]
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  exact decode_tamp_chunk2

private theorem decode_tamperedMaskBytes :
    decodeCksumProgram tamperedMaskBytes = some tamperedDecodedProg := by
  unfold decodeCksumProgram tamperedDecodedProg
  dsimp only
  rw [tampered_size]
  unfold decChunk0; simp only [List.cons_append, List.nil_append]
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  refine decode_tamp_step (by decide) (by decide) rfl ?_
  exact decode_tamp_chunk1

theorem neg_tampered_mask_refuted :
    ¬ (∀ (init : MemAbiInitState) (n initSum : BitVec 64),
        rfc1071Precond init n initSum →
        ∃ post,
          execCksumAbi tamperedMaskBytes (rfc1071LinearFuel n.toNat) init = some post ∧
          post.rax = (evalMemProgramUnbounded rfc1071NobleProg
            [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal) := by
  intro h
  let init0 := defaultMemAbiInit 0x1000#64 0#64 0#64 0#64 emptyMem [(0x1000#64, 0#64)]
  have hpre : rfc1071Precond init0 0#64 0#64 := ⟨rfl, rfl, by decide, by decide, rfl, by decide⟩
  rcases h init0 0#64 0#64 hpre with ⟨post, hex, hrax⟩
  have hgot : (execCksumAbi tamperedMaskBytes (rfc1071LinearFuel (0#64).toNat) init0).map
      MemAbiPostState.rax = some 0xFFFE#64 := by
    unfold execCksumAbi
    rw [decode_tamperedMaskBytes]
    decide
  have hexp : (evalMemProgramUnbounded rfc1071NobleProg
      [init0.rdi, init0.rsi, init0.rdx, init0.rcx, init0.r8_0, init0.r9_0] init0.mem0).retVal =
      0xFFFF#64 := by
    change (evalMemProgramUnbounded rfc1071NobleProg
      [0x1000#64, 0#64, 0#64, 0#64, 0#64, 0#64] emptyMem).retVal = 0xFFFF#64
    rw [eval_rfc1071NobleProg_eq 0x1000#64 0#64 0#64 0#64 0#64 0#64 emptyMem (by decide) (by decide)]
    exact rfc1071_empty_zero_exact
  rw [hex] at hgot
  simp only [Option.map_some, Option.some.injEq] at hgot
  rw [hrax, hexp] at hgot
  exact absurd hgot (by decide)

/-- Fail-closed tamper test (3): out-of-bounds 1-byte read past `readable = [(0x1000, 8)]`
(`movzx ecx, byte ptr [rdi + r8 + 8]; ret` with `r8 = 0`) faults and returns `none`! -/
def oobReadBytes : List UInt8 :=
  [0x42, 0x0F, 0xB6, 0x4C, 0x07, 0x08, 0xC3]

theorem neg_oob_read_rejected :
    execCksumAbi oobReadBytes 16
      (defaultMemAbiInit 0x1000#64 8#64 0#64 0#64 emptyMem [(0x1000#64, 8#64)]) = none := by
  decide

end X86_64CksumSem

