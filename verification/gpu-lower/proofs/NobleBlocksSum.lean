import NobleBlocksLevenshtein

/-!
Executable proof of the final SWAR digit reduction in `verification/levenshtein/blocks.nssa`
(lines 533-556).  `swar` is the literal 64-bit sequence: pair sums, nibble sums, byte sums,
then the broadcast multiply and top-byte extraction.  `swar_ok` proves that its `toNat` is
the mathematical sum of the two bit planes over all 64 lanes (`sumWord`), with no validity
or range assumptions beyond the digit bounds supplied by the two planes.

The proof uses a small private packed-digit library over `Nat` (no Mathlib, no classical
choice, and no decision procedure beyond the kernel-checked `decide` on closed numerals).
-/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open Packed (Cell Planes Chunk lane eqMask zero)

/-! Generic packed-digit arithmetic on Nat. -/

private def lsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lsum f n + f n

private def pack (s : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d 0 + 2^s * pack s (fun k => d (k+1)) n

private def dig (w s : Nat) (X : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => X % 2^w + 2^s * dig w s (X / 2^s) n

private def maskBits (w s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2^w - 1) + 2^s * maskBits w s n

private theorem pow_split {w s : Nat} (h : w ≤ s) : 2^s = 2^w * 2^(s-w) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

private theorem sub_one_lt_pow {w s : Nat} (h : w ≤ s) : 2^w - 1 < 2^s := by
  have hw : 2^w - 1 < 2^w := Nat.sub_lt (Nat.two_pow_pos w) (by decide : 0 < 1)
  exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem add_lt_mul_pow {a b s m : Nat} (ha : a < 2^s) (hb : b < 2^m) :
    a + 2^s * b < 2^s * 2^m := by
  have hp : 0 < 2^m := Nat.two_pow_pos m
  have hb' : b ≤ 2^m - 1 := by omega
  have hstep : a + 2^s * b < 2^s + 2^s * b := Nat.add_lt_add_right ha _
  have hle : 2^s + 2^s * b ≤ 2^s + 2^s * (2^m - 1) := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb') _
  have heq : 2^s + 2^s * (2^m - 1) = 2^s * 2^m := by
    have h1 : 2^s + 2^s * (2^m - 1) = 2^s * 1 + 2^s * (2^m - 1) := by rw [Nat.mul_one]
    rw [h1, ← Nat.mul_add]
    have h2 : 1 + (2^m - 1) = 2^m := by omega
    rw [h2]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstep hle) (Nat.le_of_eq heq)

private theorem mod_add_shift {a b w s : Nat} (h : w ≤ s) :
    (a + 2^s * b) % 2^w = a % 2^w := by
  have hs : 2^s = 2^w * 2^(s-w) := pow_split h
  rw [hs, Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left a (2^w) (2^(s-w) * b)

private theorem div_add_shift {a b s : Nat} (hpos : 0 < 2^s) :
    (a + 2^s * b) / 2^s = a / 2^s + b :=
  Nat.add_mul_div_left a b hpos

private theorem mod_add_mul_pow {a b s m : Nat} (ha : a < 2^s) :
    (a + 2^s * b) % (2^s * 2^m) = a + 2^s * (b % 2^m) := by
  have hb : b = b % 2^m + 2^m * (b / 2^m) := (Nat.mod_add_div b (2^m)).symm
  conv => lhs; congr; rw [hb]
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  rw [Nat.add_mul_mod_self_left]
  rw [Nat.mod_eq_of_lt]
  exact add_lt_mul_pow ha (Nat.mod_lt _ (Nat.two_pow_pos m))

private theorem lsum_succ (f : Nat → Nat) (n : Nat) : lsum f (n+1) = lsum f n + f n := rfl

private theorem lsum_add (n : Nat) : ∀ (a b : Nat → Nat),
    lsum (fun k => a k + b k) n = lsum a n + lsum b n := by
  induction n with
  | zero => intro a b; simp [lsum]
  | succ n ih =>
    intro a b
    simp only [lsum]
    rw [ih]
    omega

private theorem lsum_scale (n c : Nat) : ∀ (a : Nat → Nat),
    lsum (fun k => c * a k) n = c * lsum a n := by
  induction n with
  | zero => intro a; simp [lsum]
  | succ n ih =>
    intro a
    simp only [lsum]
    rw [ih, Nat.mul_add]

private theorem lsum_congr (n : Nat) : ∀ (a b : Nat → Nat), (∀ k, k < n → a k = b k) →
    lsum a n = lsum b n := by
  induction n with
  | zero => intro a b h; simp [lsum]
  | succ n ih =>
    intro a b h
    simp only [lsum]
    rw [ih a b (fun k hk => h k (by omega)), h n (by omega)]

private theorem lsum_shift (f : Nat → Nat) (m : Nat) : ∀ n,
    lsum f (m+n) = lsum f m + lsum (fun i => f (m+i)) n := by
  intro n
  induction n with
  | zero => simp [lsum]
  | succ n ih =>
    rw [Nat.add_succ, lsum_succ, ih, lsum_succ]
    omega

private theorem lsum_cons (f : Nat → Nat) (n : Nat) :
    lsum f (n+1) = f 0 + lsum (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [lsum]
  | succ n ih =>
    rw [lsum_succ, ih, lsum_succ]
    omega

private theorem lsum_split (f : Nat → Nat) (b : Nat) : ∀ m,
    lsum f (m*b) = lsum (fun k => lsum (fun i => f (k*b+i)) b) m := by
  intro m
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    rw [Nat.succ_mul, lsum_shift, ih, lsum_succ]

private theorem pack_eq_lsum (s n : Nat) : ∀ (d : Nat → Nat),
    pack s d n = lsum (fun k => d k * 2^(s*k)) n := by
  induction n with
  | zero => intro d; simp [pack, lsum]
  | succ n ih =>
    intro d
    have hL : pack s d (n+1) = d 0 + 2^s * pack s (fun k => d (k+1)) n := rfl
    rw [hL, ih (fun k => d (k+1)), lsum_cons]
    have h : 2^s * lsum (fun k => d (k+1) * 2^(s*k)) n =
        lsum (fun k => d (k+1) * 2^(s*(k+1))) n := by
      rw [← lsum_scale]
      apply lsum_congr
      intro k hk
      have hp : 2^s * 2^(s*k) = 2^(s*(k+1)) := by
        rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ, Nat.add_comm]
      calc 2^s * (d (k+1) * 2^(s*k))
          = d (k+1) * (2^s * 2^(s*k)) := by ac_rfl
        _ = d (k+1) * 2^(s*(k+1)) := by rw [hp]
    rw [h]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

private theorem pack_mono (s n : Nat) : ∀ (a b : Nat → Nat), (∀ k, k < n → a k ≤ b k) →
    pack s a n ≤ pack s b n := by
  induction n with
  | zero => intro a b h; simp [pack]
  | succ n ih =>
    intro a b h
    simp only [pack]
    have h0 := h 0 (by omega)
    have hi := ih (fun k => a (k+1)) (fun k => b (k+1)) (fun k hk => h (k+1) (by omega))
    have hm : 2^s * pack s (fun k => a (k+1)) n ≤ 2^s * pack s (fun k => b (k+1)) n :=
      Nat.mul_le_mul_left _ hi
    omega

private theorem pack_sub (s n : Nat) : ∀ (a b : Nat → Nat), (∀ k, k < n → b k ≤ a k) →
    pack s a n - pack s b n = pack s (fun k => a k - b k) n := by
  induction n with
  | zero => intro a b h; simp [pack]
  | succ n ih =>
    intro a b h
    have ih' := ih (fun k => a (k+1)) (fun k => b (k+1)) (fun k hk => h (k+1) (by omega))
    have h0 := h 0 (by omega)
    have hD : pack s (fun k => b (k+1)) n ≤ pack s (fun k => a (k+1)) n :=
      pack_mono s n (fun k => b (k+1)) (fun k => a (k+1)) (fun k hk => h (k+1) (by omega))
    simp only [pack]
    rw [← ih']
    apply Nat.sub_eq_of_eq_add
    have hM : 2^s * (pack s (fun k => a (k+1)) n - pack s (fun k => b (k+1)) n) +
        2^s * pack s (fun k => b (k+1)) n = 2^s * pack s (fun k => a (k+1)) n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hD]
    omega

private theorem pack_add (s n : Nat) : ∀ (a b : Nat → Nat),
    pack s a n + pack s b n = pack s (fun k => a k + b k) n := by
  induction n with
  | zero => intro a b; simp [pack]
  | succ n ih =>
    intro a b
    have ih' := ih (fun k => a (k+1)) (fun k => b (k+1))
    simp only [pack]
    rw [← ih', Nat.mul_add]
    omega

private theorem pack_scale (s n : Nat) : ∀ (c : Nat) (a : Nat → Nat),
    c * pack s a n = pack s (fun k => c * a k) n := by
  induction n with
  | zero => intro c a; simp [pack]
  | succ n ih =>
    intro c a
    have ih' := ih c (fun k => a (k+1))
    simp only [pack]
    rw [← ih', Nat.mul_add, Nat.mul_left_comm]

private theorem pack_lt (s n : Nat) : ∀ (d : Nat → Nat), (∀ k, k < n → d k < 2^s) →
    pack s d n < 2^(s*n) := by
  induction n with
  | zero => intro d hd; simp [pack]
  | succ n ih =>
    intro d hd
    have hd0 := hd 0 (by omega)
    have hR := ih (fun k => d (k+1)) (fun k hk => hd (k+1) (by omega))
    simp only [pack]
    have hgoal : 2^s * pack s (fun k => d (k+1)) n + d 0 < 2^(s*n + s) := by
      rw [Nat.add_comm]
      have h := add_lt_mul_pow hd0 hR
      rw [← Nat.pow_add] at h
      rwa [show s + s*n = s*n + s by omega] at h
    rw [Nat.add_comm, Nat.mul_succ]
    exact hgoal

private theorem pack_last (s n : Nat) : ∀ (d : Nat → Nat), (∀ k, k < n → d k < 2^s) →
    pack s d (n+1) = pack s d n + 2^(s*n) * d n := by
  induction n with
  | zero =>
    intro d hd
    simp [pack]
  | succ n ih =>
    intro d hd
    have ih' := ih (fun k => d (k+1)) (fun k hk => hd (k+1) (by omega))
    have hp1 : 2^s * 2^(s*n) = 2^(s*(n+1)) := by
      rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    have hp : 2^s * (2^(s*n) * d (n+1)) = 2^(s*(n+1)) * d (n+1) := by
      rw [← Nat.mul_assoc, hp1]
    have hL : pack s d (n+1+1) = d 0 + 2^s * pack s (fun k => d (k+1)) (n+1) := rfl
    have hR : pack s d (n+1) = d 0 + 2^s * pack s (fun k => d (k+1)) n := rfl
    rw [hL, hR, ih', Nat.mul_add, ← hp]
    omega

private theorem pack_div_last (s n : Nat) : ∀ (d : Nat → Nat), (∀ k, k < n → d k < 2^s) →
    pack s d (n+1) / 2^(s*n) = d n := by
  intro d hd
  rw [pack_last s n d hd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (s*n)),
    Nat.div_eq_of_lt (pack_lt s n d hd), Nat.zero_add]

private theorem pack_mod_trunc (s n : Nat) : ∀ (d : Nat → Nat), (∀ k, k < n → d k < 2^s) →
    pack s d (n+1) % 2^(s*n) = pack s d n := by
  induction n with
  | zero => intro d hd; simp [pack, Nat.mod_one]
  | succ n ih =>
    intro d hd
    have ih' := ih (fun k => d (k+1)) (fun k hk => hd (k+1) (by omega))
    have hL : pack s d (n+1+1) = d 0 + 2^s * pack s (fun k => d (k+1)) (n+1) := rfl
    rw [hL]
    have hmod : 2^(s*(n+1)) = 2^s * 2^(s*n) := by
      rw [Nat.mul_succ, Nat.add_comm, ← Nat.pow_add]
    rw [hmod, mod_add_mul_pow (s := s) (m := s*n) (hd 0 (by omega)), ih']
    rfl

private theorem mask_mod {w s n : Nat} (h : w ≤ s) :
    maskBits w s (n+1) % 2^s = 2^w - 1 := by
  show ((2^w - 1) + 2^s * maskBits w s n) % 2^s = 2^w - 1
  rw [Nat.add_mul_mod_self_left (2^w - 1) (2^s) (maskBits w s n)]
  exact Nat.mod_eq_of_lt (sub_one_lt_pow h)

private theorem mask_div (w s n : Nat) (h : w ≤ s) :
    maskBits w s (n+1) / 2^s = maskBits w s n := by
  show ((2^w - 1) + 2^s * maskBits w s n) / 2^s = maskBits w s n
  rw [div_add_shift (Nat.two_pow_pos s), Nat.div_eq_of_lt (sub_one_lt_pow h)]
  exact Nat.zero_add _

private theorem testBit_two_pow_sub_one' (w i : Nat) :
    Nat.testBit (2^w - 1) i = decide (i < w) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i < w
  · have hp : 0 < 2^i := Nat.two_pow_pos i
    have hpow : 2^w = 2^i * 2^(w-i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
    have hdiv : (2^w - 1) / 2^i = 2^(w-i) - 1 := by
      apply Nat.div_eq_of_lt_le
      · have hm : 2^i * (2^(w-i) - 1) = 2^i*2^(w-i) - 2^i*1 :=
          Nat.mul_sub_left_distrib _ _ _
        have hone : 2^i*1 = 2^i := Nat.mul_one _
        rw [Nat.mul_comm (2^(w-i)-1) (2^i), hm, hone, ← hpow]
        omega
      · have hlt : 2^w - 1 < 2^w := Nat.sub_lt (Nat.two_pow_pos w) (by decide)
        have hsub : 2^(w-i) - 1 + 1 = 2^(w-i) :=
          Nat.sub_add_cancel (by have := Nat.two_pow_pos (w-i); omega)
        rw [hsub, Nat.mul_comm, ← hpow]
        exact hlt
    rw [hdiv]
    have hmod : (2^(w-i) - 1) % 2 = 1 := by
      have hpos : 0 < w - i := by omega
      have h2 : 2^(w-i) - 1 = 2*(2^(w-i-1) - 1) + 1 := by
        rw [show w-i = (w-i-1)+1 by omega, Nat.pow_succ]
        have hexp : w-i-1+1-1 = w-i-1 := by omega
        rw [hexp]
        have := Nat.two_pow_pos (w-i-1)
        omega
      rw [h2]
      omega
    rw [hmod]
    simp [h]
  · have hlt : 2^w - 1 < 2^i := by
      have h1 : 2^w - 1 < 2^w := Nat.sub_lt (Nat.two_pow_pos w) (by decide)
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt]
    simp [h]

private theorem and_two_pow_sub_one_eq_mod' (x w : Nat) : x &&& (2^w - 1) = x % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_two_pow_sub_one', Nat.testBit_mod_two_pow]
  by_cases h : i < w <;> simp [h]
private theorem land_dig (w s n : Nat) (hws : w ≤ s) (X : Nat) :
    X &&& maskBits w s n = dig w s X n := by
  induction n generalizing X with
  | zero => simp [maskBits, dig]
  | succ n ih =>
    have hY : X &&& maskBits w s (n+1) =
        (X &&& maskBits w s (n+1)) % 2^s + 2^s * ((X &&& maskBits w s (n+1)) / 2^s) := by
      rw [Nat.mod_add_div]
    rw [hY]
    have h1 : (X &&& maskBits w s (n+1)) % 2^s = X % 2^w := by
      rw [Nat.and_mod_two_pow, mask_mod hws, and_two_pow_sub_one_eq_mod']
      have hs : 2^s = 2^w * 2^(s-w) := pow_split hws
      conv => lhs; rw [hs]
      exact Nat.mod_mul_right_mod X (2^w) (2^(s-w))
    have h2 : (X &&& maskBits w s (n+1)) / 2^s = X / 2^s &&& maskBits w s n := by
      rw [Nat.and_div_two_pow, mask_div w s n hws]
    rw [h1, h2, ih (X / 2^s)]
    simp only [dig]

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem pack_mod_low (s w N : Nat) (d : Nat → Nat) (hws : w ≤ s) :
    pack s d (N+1) % 2^w = d 0 % 2^w := by
  have hL : pack s d (N+1) = d 0 + 2^s * pack s (fun k => d (k+1)) N := rfl
  rw [hL]
  exact mod_add_shift hws

private theorem pack_div_one (s n : Nat) (d : Nat → Nat) (hd : d 0 < 2^s) :
    pack s d (n+1) / 2^s = pack s (fun k => d (k+1)) n := by
  have hL : pack s d (n+1) = d 0 + 2^s * pack s (fun k => d (k+1)) n := rfl
  rw [hL, div_add_shift (Nat.two_pow_pos s), Nat.div_eq_of_lt hd, Nat.zero_add]

private theorem pack_div_pow (s : Nat) : ∀ (m n : Nat) (d : Nat → Nat),
    (∀ k, k < m+n → d k < 2^s) →
    pack s d (m+n) / 2^(s*m) = pack s (fun k => d (k+m)) n := by
  intro m
  induction m with
  | zero =>
    intro n d hd
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    congr 1
  | succ m ih =>
    intro n d hd
    have hd0 : d 0 < 2^s := hd 0 (by omega)
    have hdiv1 : pack s d (m+1+n) / 2^s = pack s (fun k => d (k+1)) (m+n) := by
      rw [show m+1+n = (m+n)+1 by omega]
      exact pack_div_one s (m+n) d hd0
    have ih' := ih n (fun k => d (k+1)) (fun k hk => hd (k+1) (by omega))
    have hpow : 2^(s*(m+1)) = 2^s * 2^(s*m) := by
      rw [Nat.mul_succ, Nat.add_comm, ← Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1, ih']
    congr 1

private theorem dig_pack (w s n : Nat) (hws : w ≤ s) :
    ∀ (N : Nat) (d : Nat → Nat), n ≤ N → (∀ k, k < N → d k < 2^s) →
    dig w s (pack s d N) n = pack s (fun k => d k % 2^w) n := by
  induction n with
  | zero => intro N d hn hd; simp [dig, pack]
  | succ n ih =>
    intro N d hn hd
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N-1, by omega⟩
    have hd0 : d 0 < 2^s := hd 0 (by omega)
    have hmod := pack_mod_low s w N' d hws
    have hdiv := pack_div_one s N' d hd0
    have ih' := ih N' (fun k => d (k+1)) (by omega) (fun k hk => hd (k+1) (by omega))
    simp only [dig]
    rw [hmod, hdiv, ih']
    rfl

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem pack_congr (s n : Nat) : ∀ (a b : Nat → Nat), (∀ k, k < n → a k = b k) →
    pack s a n = pack s b n := by
  induction n with
  | zero => intro a b h; simp [pack]
  | succ n ih =>
    intro a b h
    simp only [pack]
    rw [h 0 (by omega), ih (fun k => a (k+1)) (fun k => b (k+1))
      (fun k hk => h (k+1) (by omega))]

private theorem dig_zero (w s n : Nat) : dig w s 0 n = 0 := by
  induction n with
  | zero => simp [dig]
  | succ n ih => simp [dig, ih]

private theorem dig_even (w s n : Nat) (hws : w ≤ s) : ∀ (N : Nat) (d : Nat → Nat),
    2*n - 1 ≤ N → (∀ k, k < N → d k < 2^s) →
    dig w (2*s) (pack s d N) n = pack (2*s) (fun k => d (2*k) % 2^w) n := by
  induction n with
  | zero => intro N d hN hd; simp [dig, pack]
  | succ n ih =>
    intro N d hN hd
    cases n with
    | zero =>
      have hmod : pack s d N % 2^w = d 0 % 2^w := by
        obtain ⟨N', rfl⟩ : ∃ N', N = N'+1 := ⟨N-1, by omega⟩
        exact pack_mod_low s w N' d hws
      have hdig : dig w (2*s) (pack s d N) 1 = pack s d N % 2^w := by
        show pack s d N % 2^w + 2^(2*s) * dig w (2*s) (pack s d N / 2^(2*s)) 0 = _
        simp [dig]
      rw [hdig, hmod]
      rw [show pack (2*s) (fun k => d (2*k) % 2^w) 1 = (fun k => d (2*k) % 2^w) 0 + 2^(2*s) * pack (2*s) (fun k => (fun k => d (2*k) % 2^w) (k+1)) 0 from rfl]
      simp [pack]
    | succ n =>
      have hN2 : 2 ≤ N := by
        have h := hN
        omega
      have hmod : pack s d N % 2^w = d 0 % 2^w := by
        obtain ⟨N', rfl⟩ : ∃ N', N = N'+1 := ⟨N-1, by omega⟩
        exact pack_mod_low s w N' d hws
      have hdiv2 : pack s d N / 2^(s*2) = pack s (fun k => d (k+2)) (N-2) := by
        have hN' : N = 2 + (N - 2) := by
          rw [Nat.add_comm]
          exact (Nat.sub_add_cancel hN2).symm
        conv => lhs; rw [hN']
        exact pack_div_pow s 2 (N-2) d (fun k hk => hd k (by omega))
      have hdiv : pack s d N / 2^(2*s) = pack s (fun k => d (k+2)) (N-2) := by
        rw [Nat.mul_comm 2 s]
        exact hdiv2
      have hle' : 2*(n+1) - 1 ≤ (N-2) := by
        have : 2*(n+2) - 1 ≤ N := hN
        omega
      have ih' := ih (N-2) (fun k => d (k+2)) hle' (fun k hk => hd (k+2) (by omega))
      have hdig : dig w (2*s) (pack s d N) (n+1+1) =
          pack s d N % 2^w + 2^(2*s) * dig w (2*s) (pack s d N / 2^(2*s)) (n+1) := rfl
      rw [hdig, hmod, hdiv, ih']
      rw [show pack (2*s) (fun k => d (2*k) % 2^w) (n+1+1) =
          d 0 % 2^w + 2^(2*s) * pack (2*s) (fun k => d (2*(k+1)) % 2^w) (n+1) from rfl]
      have hpk : pack (2*s) (fun k => d (2*(k+1)) % 2^w) (n+1) =
          pack (2*s) (fun k => d (2*k+2) % 2^w) (n+1) := by
        apply pack_congr
        intro k hk
        rw [Nat.mul_succ]
      rw [hpk]

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private def pref (b : Nat → Nat) : Nat → Nat
  | 0 => b 0
  | n+1 => pref b n + b (n+1)

private def tail (d : Nat → Nat) : Nat → Nat := fun k => d (k+1)

private def cons0 (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => d k

private theorem pref_cons (b : Nat → Nat) (n : Nat) :
    pref b (n+1) = b 0 + pref (tail b) n := by
  induction n with
  | zero => simp [pref, tail]
  | succ n ih => rw [pref, ih, pref]; simp [tail]; omega

private theorem pref_eq_lsum (b : Nat → Nat) (n : Nat) : pref b n = lsum b (n+1) := by
  induction n with
  | zero => simp [pref, lsum]
  | succ n ih =>
    rw [pref, ih, lsum_succ b (n+1)]

private theorem pack_tail (s n : Nat) (d : Nat → Nat) :
    pack s d (n+1) = d 0 + 2^s * pack s (tail d) n := rfl

private theorem pack_shift_mul (s n : Nat) (d : Nat → Nat) :
    2^s * pack s d n = pack s (cons0 d) (n+1) := by
  have h : tail (cons0 d) = d := by funext k; rfl
  rw [pack_tail]
  simp [cons0, h]

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native



private theorem pref_succ (b : Nat → Nat) (n : Nat) : pref b (n+1) = pref b n + b (n+1) := rfl

private theorem pref_tail_succ (b : Nat → Nat) (n : Nat) :
    pref (tail b) (n+1) = pref (tail b) n + b (n+2) := by
  rw [pref_succ]; rfl

private theorem pack_tail_split (b : Nat → Nat) (n : Nat) :
    pack 8 (fun j => b (j+1) + b 0) (n+1) + 256 * pack 8 (pref (tail b)) n
      = pack 8 (tail (pref b)) (n+1) := by
  rw [show (256 : Nat) = 2^8 by decide, pack_shift_mul, pack_add]
  apply pack_congr
  intro j hj
  cases j with
  | zero =>
    show (b (0+1) + b 0) + cons0 (pref (tail b)) 0 = tail (pref b) 0
    simp [cons0, tail, pref]
    omega
  | succ k =>
    show (b (k+1+1) + b 0) + cons0 (pref (tail b)) (k+1) = tail (pref b) (k+1)
    simp only [cons0, tail]
    have h1 : pref b (k+2) = b 0 + pref (tail b) (k+1) := pref_cons b (k+1)
    have h2 : pref (tail b) (k+1) = pref (tail b) k + b (k+2) := pref_tail_succ b k
    show (b (k+2) + b 0) + pref (tail b) k = pref b (k+2)
    omega

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem mul_split (b B C M : Nat) :
    (b + M*B)*(1 + M*C) = b + M*(B + b*C) + (M*M)*(B*C) := by
  calc (b + M*B)*(1 + M*C)
      = (b + M*B)*1 + (b + M*B)*(M*C) := by rw [Nat.mul_add]
    _ = (b + M*B) + (b*(M*C) + (M*B)*(M*C)) := by rw [Nat.mul_one, Nat.add_mul]
    _ = b + M*B + (M*(b*C) + (M*M)*(B*C)) := by
          have h1 : b*(M*C) = M*(b*C) := by ac_rfl
          have h2 : (M*B)*(M*C) = (M*M)*(B*C) := by ac_rfl
          rw [h1, h2]
    _ = b + (M*B + M*(b*C)) + (M*M)*(B*C) := by ac_rfl
    _ = b + M*(B + b*C) + (M*M)*(B*C) := by rw [← Nat.mul_add]

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem pow8_succ (n : Nat) : 2^(8*(n+2)) = 256 * 2^(8*(n+1)) := by
  rw [show 8*(n+2) = 8*(n+1)+8 by omega, Nat.pow_add]
  rw [show 2^8 = 256 by decide]
  rw [Nat.mul_comm]

private theorem pow8_mul (n : Nat) : 256*256*2^(8*(n+1)) = 2^(8*(n+2))*256 := by
  have h1 : (256:Nat) = 2^8 := by decide
  rw [h1]
  conv => lhs; rw [← Nat.pow_add, ← Nat.pow_add]
  conv => rhs; rw [← Nat.pow_add]
  congr 1
  rw [show n+2 = (n+1)+1 by omega, Nat.mul_succ]
  omega

set_option maxHeartbeats 2000000 in
private theorem mul_mod (n : Nat) : ∀ (b : Nat → Nat),
    (∀ k, k < n → b k < 256) → (∀ e, e < n → pref b e < 256) →
    pack 8 b n * pack 8 (fun _ => 1) n % 2^(8*n) = pack 8 (pref b) n := by
  induction n with
  | zero => intro b hb hU; simp [pack]
  | succ n ih =>
    intro b hb hU
    cases n with
    | zero =>
      have hb0 : b 0 < 256 := hb 0 (by omega)
      have hL : pack 8 b 1 * pack 8 (fun _ => 1) 1 = b 0 := by simp [pack]
      rw [show 2^(8*1) = 256 by decide, hL, Nat.mod_eq_of_lt hb0]
      rfl
    | succ n =>
      have hb0 : b 0 < 256 := hb 0 (by omega)
      have hb' : ∀ k, k < n+1 → tail b k < 256 := by
        intro k hk; exact hb (k+1) (by omega)
      have hU' : ∀ e, e < n+1 → pref (tail b) e < 256 := by
        intro e he
        have h := hU (e+1) (by omega)
        have hc := pref_cons b e
        omega
      have ihb := ih (tail b) hb' hU'
      let B := pack 8 (tail b) (n+1)
      let C := pack 8 (fun _ => 1) (n+1)
      let Up := pack 8 (pref (tail b)) (n+1)
      let M := 2^(8*(n+1))
      let Q := B*C / M
      have hBC : B*C = Up + M*Q := by
        have h := (Nat.mod_add_div (B*C) M).symm
        rw [show B*C % M = Up from ihb] at h
        exact h
      have hA : B + b 0 * C = pack 8 (fun j => b (j+1) + b 0) (n+1) := by
        have hs : b 0 * C = pack 8 (fun _ => b 0) (n+1) := by
          have h := pack_scale 8 (n+1) (b 0) (fun _ => 1)
          simpa using h
        rw [hs, ← pack_add]
        rfl
      let A := pack 8 (fun j => b (j+1) + b 0) (n+1)
      have hUp_last : Up = pack 8 (pref (tail b)) n + 2^(8*n) * pref (tail b) n :=
        pack_last 8 n (pref (tail b)) (fun k hk => hU' k (by omega))
      have h256 : 256 * (2^(8*n) * pref (tail b) n) = 2^(8*(n+1)) * pref (tail b) n := by
        rw [← Nat.mul_assoc, show (256:Nat) = 2^8 by decide, ← Nat.pow_add]
        congr 1
        rw [Nat.mul_succ, Nat.add_comm]
      have hsplit : A + 256*Up = (A + 256*pack 8 (pref (tail b)) n) + 2^(8*(n+1))*(pref (tail b) n) := by
        rw [hUp_last, Nat.mul_add, h256]
        ac_rfl
      have hI_lt : pack 8 (tail (pref b)) (n+1) < 2^(8*(n+1)) := by
        apply pack_lt
        intro k hk
        exact hU (k+1) (by omega)
      have htailsplit : A + 256*pack 8 (pref (tail b)) n = pack 8 (tail (pref b)) (n+1) := by
        show pack 8 (fun j => b (j+1) + b 0) (n+1) + 256*pack 8 (pref (tail b)) n = _
        exact pack_tail_split b n
      have hI : (A + 256*Up) % 2^(8*(n+1)) = pack 8 (tail (pref b)) (n+1) := by
        rw [hsplit, Nat.add_mul_mod_self_left, htailsplit, Nat.mod_eq_of_lt hI_lt]
      have hexp : pack 8 b (n+2) * pack 8 (fun _ => 1) (n+2) =
          b 0 + 256*(B + b 0*C) + 256*256*(B*C) := by
        rw [pack_tail 8 (n+1) b, pack_tail 8 (n+1) (fun _ => 1)]
        rw [show (256:Nat) = 2^8 by decide]
        exact mul_split (b 0) B C 256
      have hpowM : 256*256*M = 2^(8*(n+2))*256 := pow8_mul n
      have hP : pack 8 b (n+2) * pack 8 (fun _ => 1) (n+2) =
          b 0 + 256*(B + b 0*C + 256*Up) + 2^(8*(n+2))*(256*Q) := by
        rw [hexp, hBC]
        rw [show 256*256*(Up + M*Q) = 256*256*Up + 256*256*(M*Q) by rw [Nat.mul_add]]
        rw [show 256*256*(M*Q) = (256*256*M)*Q by ac_rfl]
        rw [hpowM]
        rw [show 256*256*Up = 256*(256*Up) by rw [Nat.mul_assoc]]
        rw [Nat.mul_add (256) (B + b 0*C) (256*Up)]
        rw [Nat.mul_assoc (2^(8*(n+2))) 256 Q]
        ac_rfl
      have h1 : pack 8 b (n+2) * pack 8 (fun _ => 1) (n+2) % 2^(8*(n+2)) =
          (b 0 + 256*(B + b 0*C + 256*Up)) % 2^(8*(n+2)) := by
        rw [hP]
        exact Nat.add_mul_mod_self_left _ (2^(8*(n+2))) (256*Q)
      have h2 : (b 0 + 256*(B + b 0*C + 256*Up)) % 2^(8*(n+2)) =
          b 0 + 256*((B + b 0*C + 256*Up) % 2^(8*(n+1))) := by
        rw [pow8_succ]
        exact mod_add_mul_pow (s := 8) (m := 8*(n+1)) hb0
      have h3 : b 0 + 256*((B + b 0*C + 256*Up) % 2^(8*(n+1))) =
          b 0 + 256*(pack 8 (tail (pref b)) (n+1)) := by
        have hI' : (B + b 0*C + 256*Up) % 2^(8*(n+1)) = pack 8 (tail (pref b)) (n+1) := by
          have e : B + b 0*C + 256*Up = A + 256*Up := by rw [show A = B + b 0*C by rw [hA]]
          rw [e]
          exact hI
        rw [hI']
      rw [h1, h2, h3, pack_tail 8 (n+1) (pref b)]
      rfl

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem testBit_toNat (n i : Nat) : (Nat.testBit n i).toNat = n / 2^i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h : n / 2^i % 2 = 0 ∨ n / 2^i % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem getLsbD_toNat {w : Nat} (x : BitVec w) (i : Nat) :
    (x.getLsbD i).toNat = x.toNat / 2^i % 2 := by
  show (x.toNat.testBit i).toNat = _
  exact testBit_toNat x.toNat i


end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native



private def altWord : Word := BitVec.ofNat 64 6148914691236517205
private def pairsWord : Word := BitVec.ofNat 64 3689348814741910323
private def nibblesWord : Word := BitVec.ofNat 64 1085102592571150095
private def bytesWord : Word := BitVec.ofNat 64 72340172838076673

private def zPairsW (z : Word) : Word := z - ((z >>> 1) &&& altWord)
private def uPairsW (u : Word) : Word := u - ((u >>> 1) &&& altWord)
private def zQuadsW (z : Word) : Word := (zPairsW z &&& pairsWord) + ((zPairsW z >>> 2) &&& pairsWord)
private def uQuadsW (u : Word) : Word := (uPairsW u &&& pairsWord) + ((uPairsW u >>> 2) &&& pairsWord)
private def twiceUW (u : Word) : Word := uQuadsW u <<< 1
private def quadValuesW (z u : Word) : Word := zQuadsW z + twiceUW u
private def upperQuadsW (z u : Word) : Word := quadValuesW z u >>> 4
private def lowQuadsW (z u : Word) : Word := quadValuesW z u &&& nibblesWord
private def highQuadsW (z u : Word) : Word := upperQuadsW z u &&& nibblesWord
private def byteValuesW (z u : Word) : Word := lowQuadsW z u + highQuadsW z u
private def horizontalW (z u : Word) : Word := byteValuesW z u * bytesWord

def swar (z u : Word) : Word := horizontalW z u >>> 56

private def bit (x : Word) (j : Nat) : Nat := (x.getLsbD j).toNat

private def pairZ (z : Word) (k : Nat) : Nat := bit z (2*k) + bit z (2*k+1)
private def pairU (u : Word) (k : Nat) : Nat := bit u (2*k) + bit u (2*k+1)
private def quadZ (z : Word) (k : Nat) : Nat := pairZ z (2*k) + pairZ z (2*k+1)
private def quadU (u : Word) (k : Nat) : Nat := pairU u (2*k) + pairU u (2*k+1)
private def quadV (z u : Word) (k : Nat) : Nat := quadZ z k + 2*quadU u k
private def byteV (z u : Word) (m : Nat) : Nat := quadV z u (2*m) + quadV z u (2*m+1)

private theorem bit_lt_two (x : Word) (j : Nat) : bit x j < 2 := by
  unfold bit; rw [getLsbD_toNat]; omega
private theorem bit_eq (x : Word) (j : Nat) : bit x j = x.toNat / 2^j % 2 := by
  unfold bit; exact getLsbD_toNat x j

private theorem pairZ_le (z : Word) (k : Nat) : pairZ z k ≤ 2 := by
  unfold pairZ; have := bit_lt_two z (2*k); have := bit_lt_two z (2*k+1); omega
private theorem pairU_le (u : Word) (k : Nat) : pairU u k ≤ 2 := by
  unfold pairU; have := bit_lt_two u (2*k); have := bit_lt_two u (2*k+1); omega
private theorem quadZ_le (z : Word) (k : Nat) : quadZ z k ≤ 4 := by
  unfold quadZ; have := pairZ_le z (2*k); have := pairZ_le z (2*k+1); omega
private theorem quadU_le (u : Word) (k : Nat) : quadU u k ≤ 4 := by
  unfold quadU; have := pairU_le u (2*k); have := pairU_le u (2*k+1); omega
private theorem quadV_le (z u : Word) (k : Nat) : quadV z u k ≤ 12 := by
  unfold quadV; have := quadZ_le z k; have := quadU_le u k; omega
private theorem byteV_le (z u : Word) (m : Nat) : byteV z u m ≤ 24 := by
  unfold byteV; have := quadV_le z u (2*m); have := quadV_le z u (2*m+1); omega
private theorem byteV_lt (z u : Word) (m : Nat) : byteV z u m < 256 := by
  have := byteV_le z u m; omega


private theorem toNat_shr1 (x : Word) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2^1 = (2:Nat) by decide]
private theorem toNat_shr2 (x : Word) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2^2 = (4:Nat) by decide]
private theorem toNat_shr4 (x : Word) : (x >>> 4).toNat = x.toNat / 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2^4 = (16:Nat) by decide]
private theorem toNat_shr56 (x : Word) : (x >>> 56).toNat = x.toNat / 2^56 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem toNat_sub_of_le (x y : Word) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx : x.toNat < 2^64 := x.isLt
  have hd : x.toNat - y.toNat < 2^64 := by omega
  have hconv : 2^64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2^64 * 1 := by omega
  rw [hconv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private theorem toNat_shl1 (x : Word) (h : x.toNat * 2 < 2^64) :
    (x <<< 1).toNat = x.toNat * 2 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2^1 = (2:Nat) by decide, Nat.mod_eq_of_lt h]

private theorem alt_toNat : altWord.toNat = maskBits 1 2 32 := by decide
private theorem pairs_toNat : pairsWord.toNat = maskBits 2 4 16 := by decide
private theorem nibbles_toNat : nibblesWord.toNat = maskBits 4 8 8 := by decide
private theorem bytes_toNat : bytesWord.toNat = pack 8 (fun _ => 1) 8 := by decide

private theorem dig_pack_form (w s n : Nat) : ∀ (X : Nat),
    dig w s X n = pack s (fun j => X / 2^(s*j) % 2^w) n := by
  induction n with
  | zero => intro X; simp [dig, pack]
  | succ n ih =>
    intro X
    simp only [dig]
    rw [ih]
    rw [pack_tail]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    congr 1
    congr 1
    apply pack_congr
    intro j hj
    simp only [tail]
    have hpow : 2^(s*(j+1)) = 2^s * 2^(s*j) := by
      rw [Nat.mul_succ, Nat.add_comm, ← Nat.pow_add]
    rw [Nat.div_div_eq_div_mul, hpow]

private theorem dig_self (s n : Nat) : ∀ (X : Nat), dig s s X n = X % 2^(s*n) := by
  induction n with
  | zero => intro X; simp [dig, Nat.mod_one]
  | succ n ih =>
    intro X
    rw [dig, ih]
    rw [show 2^(s*(n+1)) = 2^s * 2^(s*n) by rw [Nat.mul_succ, Nat.add_comm, ← Nat.pow_add]]
    conv => rhs; rw [← Nat.mod_add_div X (2^s)]
    exact (mod_add_mul_pow (s := s) (m := s*n) (Nat.mod_lt X (Nat.two_pow_pos s))).symm
private theorem digit4_eq (z : Word) (j : Nat) :
    z.toNat / 2^(2*j) % 4 = bit z (2*j) + 2*bit z (2*j+1) := by
  rw [bit_eq, bit_eq]
  have h : z.toNat / 2^(2*j+1) = (z.toNat / 2^(2*j)) / 2 := by
    rw [show 2^(2*j+1) = 2^(2*j)*2 by rw [Nat.pow_succ], Nat.div_div_eq_div_mul]
  rw [h]; omega

private theorem z_toNat_eq (z : Word) :
    z.toNat = pack 2 (fun j => bit z (2*j) + 2*bit z (2*j+1)) 32 := by
  have h := dig_self 2 32 z.toNat
  rw [show 2^(2*32) = 2^64 by decide, Nat.mod_eq_of_lt z.isLt] at h
  rw [← h]
  rw [dig_pack_form 2 2 32]
  apply pack_congr
  intro j hj
  rw [show (2:Nat)^2 = 4 by decide]
  exact digit4_eq z j

private theorem u_toNat_eq (u : Word) :
    u.toNat = pack 2 (fun j => bit u (2*j) + 2*bit u (2*j+1)) 32 := by
  have h := dig_self 2 32 u.toNat
  rw [show 2^(2*32) = 2^64 by decide, Nat.mod_eq_of_lt u.isLt] at h
  rw [← h]
  rw [dig_pack_form 2 2 32]
  apply pack_congr
  intro j hj
  rw [show (2:Nat)^2 = 4 by decide]
  exact digit4_eq u j

private theorem oddZ_toNat (z : Word) :
    ((z >>> 1) &&& altWord).toNat = pack 2 (fun j => bit z (2*j+1)) 32 := by
  rw [BitVec.toNat_and, alt_toNat, toNat_shr1]
  rw [land_dig 1 2 32 (by decide) (z.toNat / 2)]
  rw [dig_pack_form 1 2 32]
  apply pack_congr
  intro j hj
  rw [bit_eq]
  have h : z.toNat / 2^(2*j+1) = (z.toNat / 2) / 2^(2*j) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^(2*j)) 2, Nat.div_div_eq_div_mul]
  rw [h]

private theorem oddU_toNat (u : Word) :
    ((u >>> 1) &&& altWord).toNat = pack 2 (fun j => bit u (2*j+1)) 32 := by
  rw [BitVec.toNat_and, alt_toNat, toNat_shr1]
  rw [land_dig 1 2 32 (by decide) (u.toNat / 2)]
  rw [dig_pack_form 1 2 32]
  apply pack_congr
  intro j hj
  rw [bit_eq]
  have h : u.toNat / 2^(2*j+1) = (u.toNat / 2) / 2^(2*j) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^(2*j)) 2, Nat.div_div_eq_div_mul]
  rw [h]

private theorem zPairs_toNat (z : Word) : (zPairsW z).toNat = pack 2 (pairZ z) 32 := by
  unfold zPairsW
  have hz := z_toNat_eq z
  have ho := oddZ_toNat z
  have hle : pack 2 (fun j => bit z (2*j+1)) 32 ≤
      pack 2 (fun j => bit z (2*j) + 2*bit z (2*j+1)) 32 := by
    apply pack_mono
    intro k hk
    have := bit_lt_two z (2*k)
    omega
  rw [toNat_sub_of_le _ _ (by rw [hz, ho]; exact hle), hz, ho]
  rw [pack_sub 2 32 _ _ (by
    intro k hk
    have := bit_lt_two z (2*k)
    omega)]
  apply pack_congr
  intro k hk
  have := bit_lt_two z (2*k)
  have := bit_lt_two z (2*k+1)
  simp only [pairZ]
  omega

private theorem uPairs_toNat (u : Word) : (uPairsW u).toNat = pack 2 (pairU u) 32 := by
  unfold uPairsW
  have hz := u_toNat_eq u
  have ho := oddU_toNat u
  have hle : pack 2 (fun j => bit u (2*j+1)) 32 ≤
      pack 2 (fun j => bit u (2*j) + 2*bit u (2*j+1)) 32 := by
    apply pack_mono
    intro k hk
    have := bit_lt_two u (2*k)
    omega
  rw [toNat_sub_of_le _ _ (by rw [hz, ho]; exact hle), hz, ho]
  rw [pack_sub 2 32 _ _ (by
    intro k hk
    have := bit_lt_two u (2*k)
    omega)]
  apply pack_congr
  intro k hk
  have := bit_lt_two u (2*k)
  have := bit_lt_two u (2*k+1)
  simp only [pairU]
  omega

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem zUpper_toNat (z : Word) :
    ((zPairsW z) >>> 2).toNat = pack 2 (fun j => pairZ z (j+1)) 31 := by
  rw [toNat_shr2, zPairs_toNat]
  have hp : 2^(2*1) = (4:Nat) := by decide
  rw [show 32 = 1 + 31 by decide]
  rw [← hp]
  rw [pack_div_pow 2 1 31 (pairZ z) (fun k hk => by
    have := pairZ_le z k
    omega)]

private theorem zLo_toNat (z : Word) :
    (zPairsW z &&& pairsWord).toNat = pack 4 (fun k => pairZ z (2*k)) 16 := by
  rw [BitVec.toNat_and, pairs_toNat, zPairs_toNat]
  rw [land_dig 2 4 16 (by decide)]
  rw [dig_even 2 2 16 (by decide) 32 (pairZ z) (by decide) (fun k hk => by
    have := pairZ_le z k
    omega)]
  apply pack_congr
  intro k hk
  have := pairZ_le z (2*k)
  exact Nat.mod_eq_of_lt (by omega)

private theorem zHi_toNat (z : Word) :
    (((zPairsW z) >>> 2) &&& pairsWord).toNat = pack 4 (fun k => pairZ z (2*k+1)) 16 := by
  rw [BitVec.toNat_and, pairs_toNat, zUpper_toNat]
  rw [land_dig 2 4 16 (by decide)]
  rw [dig_even 2 2 16 (by decide) 31 (fun j => pairZ z (j+1)) (by decide) (fun k hk => by
    have := pairZ_le z (k+1)
    omega)]
  apply pack_congr
  intro k hk
  have := pairZ_le z (2*k+1)
  exact Nat.mod_eq_of_lt (by omega)

private theorem zQuads_toNat (z : Word) : (zQuadsW z).toNat = pack 4 (quadZ z) 16 := by
  change ((zPairsW z &&& pairsWord) + ((zPairsW z) >>> 2 &&& pairsWord)).toNat = _
  rw [BitVec.toNat_add, zLo_toNat, zHi_toNat, pack_add]
  have hlt : pack 4 (fun k => pairZ z (2*k) + pairZ z (2*k+1)) 16 < 2^(4*16) := by
    apply pack_lt
    intro k hk
    have := pairZ_le z (2*k)
    have := pairZ_le z (2*k+1)
    omega
  rw [show 4*16 = 64 by decide] at hlt
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem uUpper_toNat (u : Word) :
    ((uPairsW u) >>> 2).toNat = pack 2 (fun j => pairU u (j+1)) 31 := by
  rw [toNat_shr2, uPairs_toNat]
  have hp : 2^(2*1) = (4:Nat) := by decide
  rw [show 32 = 1 + 31 by decide]
  rw [← hp]
  rw [pack_div_pow 2 1 31 (pairU u) (fun k hk => by
    have := pairU_le u k
    omega)]

private theorem uLo_toNat (u : Word) :
    (uPairsW u &&& pairsWord).toNat = pack 4 (fun k => pairU u (2*k)) 16 := by
  rw [BitVec.toNat_and, pairs_toNat, uPairs_toNat]
  rw [land_dig 2 4 16 (by decide)]
  rw [dig_even 2 2 16 (by decide) 32 (pairU u) (by decide) (fun k hk => by
    have := pairU_le u k
    omega)]
  apply pack_congr
  intro k hk
  have := pairU_le u (2*k)
  exact Nat.mod_eq_of_lt (by omega)

private theorem uHi_toNat (u : Word) :
    (((uPairsW u) >>> 2) &&& pairsWord).toNat = pack 4 (fun k => pairU u (2*k+1)) 16 := by
  rw [BitVec.toNat_and, pairs_toNat, uUpper_toNat]
  rw [land_dig 2 4 16 (by decide)]
  rw [dig_even 2 2 16 (by decide) 31 (fun j => pairU u (j+1)) (by decide) (fun k hk => by
    have := pairU_le u (k+1)
    omega)]
  apply pack_congr
  intro k hk
  have := pairU_le u (2*k+1)
  exact Nat.mod_eq_of_lt (by omega)

private theorem uQuads_toNat (u : Word) : (uQuadsW u).toNat = pack 4 (quadU u) 16 := by
  change ((uPairsW u &&& pairsWord) + ((uPairsW u) >>> 2 &&& pairsWord)).toNat = _
  rw [BitVec.toNat_add, uLo_toNat, uHi_toNat, pack_add]
  have hlt : pack 4 (fun k => pairU u (2*k) + pairU u (2*k+1)) 16 < 2^(4*16) := by
    apply pack_lt
    intro k hk
    have := pairU_le u (2*k)
    have := pairU_le u (2*k+1)
    omega
  rw [show 4*16 = 64 by decide] at hlt
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem twiceU_toNat (u : Word) : (twiceUW u).toNat = pack 4 (fun k => 2*quadU u k) 16 := by
  change (uQuadsW u <<< 1).toNat = _
  have hq := uQuads_toNat u
  have hscale : 2 * pack 4 (quadU u) 16 = pack 4 (fun k => 2*quadU u k) 16 :=
    pack_scale 4 16 2 (quadU u)
  have hlt : pack 4 (fun k => 2*quadU u k) 16 < 2^64 := by
    apply pack_lt
    intro k hk
    have := quadU_le u k
    omega
  rw [toNat_shl1 _ (by rw [hq, Nat.mul_comm, hscale]; exact hlt), hq, Nat.mul_comm, hscale]

private theorem quadValues_toNat (z u : Word) :
    (quadValuesW z u).toNat = pack 4 (quadV z u) 16 := by
  change (zQuadsW z + twiceUW u).toNat = _
  rw [BitVec.toNat_add, zQuads_toNat, twiceU_toNat, pack_add]
  have hlt : pack 4 (fun k => quadZ z k + 2*quadU u k) 16 < 2^(4*16) := by
    apply pack_lt
    intro k hk
    have := quadZ_le z k
    have := quadU_le u k
    omega
  rw [show 4*16 = 64 by decide] at hlt
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem upperQuads_toNat (z u : Word) :
    (upperQuadsW z u).toNat = pack 4 (fun k => quadV z u (k+1)) 15 := by
  change (quadValuesW z u >>> 4).toNat = _
  rw [toNat_shr4, quadValues_toNat]
  have hp : 2^(4*1) = (16:Nat) := by decide
  have hnum : pack 4 (quadV z u) 16 = pack 4 (quadV z u) (1+15) := by
    rw [show (16:Nat) = 1 + 15 by decide]
  rw [hnum, ← hp]
  rw [pack_div_pow 4 1 15 (quadV z u) (fun k hk => by
    have := quadV_le z u k
    omega)]

private theorem lowQuads_toNat (z u : Word) :
    (lowQuadsW z u).toNat = pack 8 (fun m => quadV z u (2*m)) 8 := by
  change (quadValuesW z u &&& nibblesWord).toNat = _
  rw [BitVec.toNat_and, nibbles_toNat, quadValues_toNat]
  rw [land_dig 4 8 8 (by decide)]
  rw [dig_even 4 4 8 (by decide) 16 (quadV z u) (by decide) (fun k hk => by
    have := quadV_le z u k
    omega)]
  apply pack_congr
  intro m hm
  have := quadV_le z u (2*m)
  exact Nat.mod_eq_of_lt (by omega)

private theorem highQuads_toNat (z u : Word) :
    (highQuadsW z u).toNat = pack 8 (fun m => quadV z u (2*m+1)) 8 := by
  change (upperQuadsW z u &&& nibblesWord).toNat = _
  rw [BitVec.toNat_and, nibbles_toNat, upperQuads_toNat]
  rw [land_dig 4 8 8 (by decide)]
  rw [dig_even 4 4 8 (by decide) 15 (fun k => quadV z u (k+1)) (by decide) (fun k hk => by
    have := quadV_le z u (k+1)
    omega)]
  apply pack_congr
  intro m hm
  have := quadV_le z u (2*m+1)
  exact Nat.mod_eq_of_lt (by omega)

end NobleByteLev.Blocks.Native

namespace NobleByteLev.Blocks.Native

private theorem pref_le (b : Nat → Nat) (c : Nat) (h : ∀ k, b k ≤ c) :
    ∀ e, pref b e ≤ c*(e+1) := by
  intro e
  induction e with
  | zero => simpa [pref] using h 0
  | succ e ih =>
    rw [pref]
    have hb := h (e+1)
    have hc : c*(e+1) + c = c*(e+2) := by
      calc c*(e+1) + c = c*(e+1) + c*1 := by rw [Nat.mul_one]
        _ = c*((e+1)+1) := by rw [← Nat.mul_add]
        _ = c*(e+2) := by congr 1
    calc pref b e + b (e+1) ≤ c*(e+1) + c := Nat.add_le_add ih hb
      _ = c*(e+2) := hc

private theorem pref_byteV_lt (z u : Word) (e : Nat) (he : e < 8) :
    pref (byteV z u) e < 256 := by
  have hle : pref (byteV z u) e ≤ 24*(e+1) := pref_le _ 24 (fun k => byteV_le z u k) e
  have h2 : 24*(e+1) ≤ 24*8 := Nat.mul_le_mul_left 24 (by omega)
  omega

private theorem byteValues_toNat (z u : Word) :
    (byteValuesW z u).toNat = pack 8 (byteV z u) 8 := by
  change (lowQuadsW z u + highQuadsW z u).toNat = _
  rw [BitVec.toNat_add, lowQuads_toNat, highQuads_toNat, pack_add]
  have hlt : pack 8 (fun m => quadV z u (2*m) + quadV z u (2*m+1)) 8 < 2^(8*8) := by
    apply pack_lt
    intro m hm
    have := quadV_le z u (2*m)
    have := quadV_le z u (2*m+1)
    omega
  rw [show 8*8 = 64 by decide] at hlt
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem horizontal_toNat (z u : Word) :
    (horizontalW z u).toNat = pack 8 (pref (byteV z u)) 8 := by
  change (byteValuesW z u * bytesWord).toNat = _
  rw [BitVec.toNat_mul, bytes_toNat, byteValues_toNat]
  rw [mul_mod 8 (byteV z u) (fun k hk => byteV_lt z u k)
    (fun e he => pref_byteV_lt z u e he)]

private theorem swar_toNat (z u : Word) :
    (swar z u).toNat = pref (byteV z u) 7 := by
  change (horizontalW z u >>> 56).toNat = _
  rw [toNat_shr56, horizontal_toNat]
  rw [pack_div_last 8 7 (pref (byteV z u)) (fun k hk => pref_byteV_lt z u k (by omega))]

private theorem sumWord_eq_lsum (v : NobleByteLev.Packed.Planes) (n : Nat) :
    sumWord v n = lsum (fun j => (v.lo.getLsbD j).toNat + 2*(v.hi.getLsbD j).toNat) n := by
  induction n with
  | zero => simp [sumWord, lsum]
  | succ n ih =>
    simp only [sumWord, lsum]
    rw [ih]
    simp [value, NobleByteLev.Packed.lane]

private theorem quadZ_lsum (z : Word) (k : Nat) :
    quadZ z k = lsum (fun i => bit z (4*k+i)) 4 := by
  have h1 : 2*(2*k) = 4*k := by rw [← Nat.mul_assoc, show 2*2 = (4:Nat) by decide]
  have h3 : 2*(2*k+1) = 4*k+2 := by rw [Nat.mul_add, Nat.mul_one, h1]
  simp only [quadZ, pairZ, lsum, Nat.add_zero]
  rw [h1, h3, show 4*k+2+1 = 4*k+3 by omega]
  omega

private theorem quadU_lsum (u : Word) (k : Nat) :
    quadU u k = lsum (fun i => bit u (4*k+i)) 4 := by
  have h1 : 2*(2*k) = 4*k := by rw [← Nat.mul_assoc, show 2*2 = (4:Nat) by decide]
  have h3 : 2*(2*k+1) = 4*k+2 := by rw [Nat.mul_add, Nat.mul_one, h1]
  simp only [quadU, pairU, lsum, Nat.add_zero]
  rw [h1, h3, show 4*k+2+1 = 4*k+3 by omega]
  omega

private theorem sumWord_pref (z u : Word) :
    sumWord ⟨z, u⟩ 64 = pref (byteV z u) 7 := by
  have h1 : sumWord ⟨z, u⟩ 64 =
      lsum (fun j => bit z j + 2*bit u j) 64 := by
    rw [sumWord_eq_lsum]
    apply lsum_congr
    intro j hj
    simp [bit]
  rw [h1]
  rw [lsum_split (fun j => bit z j + 2*bit u j) 4 16]
  have h16 : lsum (fun k => lsum (fun i => bit z (k*4+i) + 2*bit u (k*4+i)) 4) 16 =
      lsum (fun k => quadV z u k) 16 := by
    apply lsum_congr
    intro k hk
    rw [Nat.mul_comm k 4, lsum_add, lsum_scale, ← quadZ_lsum, ← quadU_lsum]
    rfl
  rw [h16]
  rw [lsum_split (fun k => quadV z u k) 2 8]
  have h8 : lsum (fun m => lsum (fun i => quadV z u (m*2+i)) 2) 8 =
      lsum (fun m => byteV z u m) 8 := by
    apply lsum_congr
    intro m hm
    rw [Nat.mul_comm m 2]
    simp only [lsum, byteV]
    rw [show 2*m+0 = 2*m by omega, Nat.zero_add]
  rw [h8]
  rw [← pref_eq_lsum (byteV z u) 7]

theorem swar_ok (z u : Word) : (swar z u).toNat = sumWord ⟨z,u⟩ 64 := by
  rw [swar_toNat, sumWord_pref]

end NobleByteLev.Blocks.Native
