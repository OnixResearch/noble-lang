/-
  Noble v3.0 Track 1 (Pillar #3): Formal 128-Bit `Fp2` Field, 2-Limb `mod 2^64`, LogUp,
  Permutation-Sorted RAM & `.nssa` ZK-AIR Semantics
  (`verification/gpu-lower/proofs/NobleZkAirSem.lean`).

  ## Honest Scope & Trust Boundary
  - **Proved inside this Lean 4.35 module (4-kernel verified):**
    1. Primality of the Goldilocks modulus `p = 2^64 - 2^32 + 1` (`goldilocksP_prime`) and
       complete base-field laws (`gfMul_inv`, `gfMul_eq_zero_iff`, `gfBool_iff`).
    2. Quadratic extension field `Fp2 = Fp[u] / (u^2 - 7)`: irreducibility (`seven_is_qnr`,
       `gfPow_seven_half_eq_neg_one`), norm non-vanishing (`fp2Norm_eq_zero_iff`), multiplicative
       inverse (`fp2Mul_inv`), and zero-divisor freedom (`fp2_integral_domain`).
    3. Exact 2-limb 32-bit `mod 2^64` arithmetic equivalence from Goldilocks AIR equations to
       exact 64-bit unsigned machine arithmetic (`twoLimbAdd_eq_u64_add`, `twoLimbSub_eq_u64_sub`,
       `twoLimbMul_eq_u64_mul`).
    4. LogUp fractional-sum finite-sum telescoping (`logup_running_sum_sound`) and cleared-denominator
       polynomial membership soundness (`logup_sum_eq_implies_membership`).
    5. Permutation-sorted Read/Write RAM consistency (`sorted_ram_trace_sound`,
       `ram_grand_product_sound`): every read returns the most recent earlier write at that address,
       or initial `0` if never written.
    6. Finite-row algebraic AIR soundness (`air_valid_implies_exec_matches`), completeness
       (`exec_implies_air_valid`), non-wrapping refinement (`nssa_no_wrap_refines_zk_air`), and
       constructive fail-closed negative counterexamples (forged output, skipped step, corrupted
       transition, forged carry bit, forged RAM stale read, forged lookup entry).
  - **Explicitly OUTSIDE this algebraic semantics module:**
    Polynomial coset LDE (NTT), dual-term batched FRI proximity soundness over `Fp2`, BLAKE3
    Merkle commitment binding, zero-knowledge blinding indistinguishability, and Fiat-Shamir
    random-oracle soundness in `crates/noble-lower/src/zk_air_emit.rs` are NOT mechanized in Lean.

  Pure Lean 4.35 (`Init` only; 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `bv_decide`;
  `#print axioms` ⊆ `["propext", "Classical.choice", "Quot.sound"]`).
  Verified by Lean 4.35 + `nanoda_bin` (strict 8 MiB stack) + `con-ron --verified --jobs=1`
  + `leanchecker-paranoid --fresh`.
-/

namespace NobleZkAirSem

-- ============================================================================
-- Section 1: Elementary Number Theory & Lucas Primality for Goldilocks Prime
-- ============================================================================

/-- 64-bit Goldilocks prime modulus `p = 2^64 - 2^32 + 1`. -/
def goldilocksP : Nat := 18446744069414584321

theorem goldilocksP_formula : goldilocksP = 2 ^ 64 - 2 ^ 32 + 1 := rfl

theorem goldilocksP_pos : 0 < goldilocksP := by decide

theorem goldilocksP_gt_one : 1 < goldilocksP := by decide

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (n : Nat) : Prop :=
  1 < n ∧ ∀ d : Nat, 1 < d → d < n → ¬ (d ∣ n)

/-- Structural-recursion binary modular exponentiation (`O(fuel)` steps, kernel-reducible). -/
def modPowFuel (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      modPowFuel m fuel ((b * b) % m) (e / 2) acc'

/-- Flat 8-step modular squaring `x^(2^8) mod m` (zero recursion depth). -/
def sq8Mod (m x : Nat) : Nat :=
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  (x * x) % m

private theorem sq1Mod_eq (m x : Nat) : (x * x) % m = x ^ 2 % m := by
  rw [Nat.pow_two]

private theorem sq8Mod_eq (m x : Nat) : sq8Mod m x = x ^ 256 % m := by
  unfold sq8Mod
  dsimp only
  simp only [← Nat.pow_two, ← Nat.pow_mod, ← Nat.pow_mul]

/-- Fast 8-bit modular exponentiation (`e < 256`, recursion depth <= 8). -/
def modPow8 (base exp m : Nat) : Nat :=
  modPowFuel m 8 (base % m) exp 1

/-- Flat 8-byte (64-bit) modular exponentiation for exponents `< 2^64` (max recursion depth 8,
    zero `maxRecDepth` pressure and minimal `nanoda_bin` 8 MiB stack footprint). -/
def modPow64 (base exp m : Nat) : Nat :=
  let b := base % m
  let r7 := modPow8 b ((exp / (2 ^ 56)) % 256) m
  let r6 := (sq8Mod m r7 * modPow8 b ((exp / (2 ^ 48)) % 256) m) % m
  let r5 := (sq8Mod m r6 * modPow8 b ((exp / (2 ^ 40)) % 256) m) % m
  let r4 := (sq8Mod m r5 * modPow8 b ((exp / (2 ^ 32)) % 256) m) % m
  let r3 := (sq8Mod m r4 * modPow8 b ((exp / (2 ^ 24)) % 256) m) % m
  let r2 := (sq8Mod m r3 * modPow8 b ((exp / (2 ^ 16)) % 256) m) % m
  let r1 := (sq8Mod m r2 * modPow8 b ((exp / (2 ^ 8)) % 256) m) % m
  (sq8Mod m r1 * modPow8 b (exp % 256) m) % m

private theorem modPowFuel_eq (m : Nat) :
    ∀ fuel b e acc, e < 2 ^ fuel → modPowFuel m fuel b e acc = (acc * b ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowFuel]
  | succ fuel ih =>
    intro b e acc he
    unfold modPowFuel
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      rw [ih ((b * b) % m) (e / 2) _ hhalf]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hpow : b ^ e = b * (b * b) ^ (e / 2) := by
          conv => lhs; rw [hdiv, hodd]
          rw [Nat.pow_add, Nat.pow_one, Nat.pow_mul, Nat.pow_two, Nat.mul_comm]
        rw [hpow, Nat.mul_mod ((acc * b) % m), Nat.mod_mod, ← Nat.pow_mod,
            ← Nat.mul_mod, Nat.mul_assoc]
      · simp only [hodd, ↓reduceIte]
        have heven : e % 2 = 0 := by omega
        have hpow : b ^ e = (b * b) ^ (e / 2) := by
          conv => lhs; rw [hdiv, heven, Nat.add_zero]
          rw [Nat.pow_mul, Nat.pow_two]
        rw [hpow, Nat.mul_mod acc, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem modPow8_eq (b e m : Nat) (he : e < 256) :
    modPow8 b e m = b ^ e % m := by
  unfold modPow8
  rw [modPowFuel_eq m 8 (b % m) e 1 he, Nat.one_mul, ← Nat.pow_mod]

private theorem horner_byte_step (b m hi lo : Nat) :
    (sq8Mod m (b ^ hi % m) * (b ^ lo % m)) % m = b ^ (hi * 256 + lo) % m := by
  rw [sq8Mod_eq, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.mul_mod, ← Nat.pow_add]

theorem modPow64_eq (b e m : Nat) (he : e < 2 ^ 64) :
    modPow64 b e m = b ^ e % m := by
  unfold modPow64
  dsimp only
  rw [modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide)),
      modPow8_eq (b % m) _ m (Nat.mod_lt _ (by decide))]
  rw [horner_byte_step, horner_byte_step, horner_byte_step, horner_byte_step,
      horner_byte_step, horner_byte_step, horner_byte_step]
  have hexp :
      (((((((e / 2 ^ 56 % 256 * 256 + e / 2 ^ 48 % 256) * 256 + e / 2 ^ 40 % 256) * 256 +
           e / 2 ^ 32 % 256) * 256 + e / 2 ^ 24 % 256) * 256 + e / 2 ^ 16 % 256) * 256 +
         e / 2 ^ 8 % 256) * 256 + e % 256) = e := by omega
  rw [hexp, ← Nat.pow_mod]

private theorem pow_mod_pow (b x y m : Nat) :
    b ^ (x * y) % m = (b ^ x % m) ^ y % m := by
  rw [Nat.pow_mul, Nat.pow_mod]

private theorem pow_mod_one_of_dvd (b d n m : Nat) (hm : 1 < m)
    (hd : b ^ d % m = 1) (hdvd : d ∣ n) : b ^ n % m = 1 := by
  rcases hdvd with ⟨q, rfl⟩
  rw [pow_mod_pow, hd, Nat.one_pow, Nat.mod_eq_of_lt hm]

/-- Swap two elements `u` and `v` in a decidable type. -/
private def swapFin {n : Nat} (u v z : Fin n) : Fin n :=
  if z = u then v else if z = v then u else z

private theorem swapFin_involutive {n : Nat} (u v z : Fin n) :
    swapFin u v (swapFin u v z) = z := by
  unfold swapFin
  by_cases h1 : z = u
  · subst h1
    by_cases h2 : v = z
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : z = v
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem swapFin_inj {n : Nat} (u v a b : Fin n)
    (h : swapFin u v a = swapFin u v b) : a = b := by
  have h2 := congrArg (swapFin u v) h
  rw [swapFin_involutive, swapFin_involutive] at h2
  exact h2

/-- Finite pigeonhole / surjectivity on `Fin n`: an injective map `Fin n → Fin n` is surjective. -/
private theorem fin_inj_surj :
    ∀ (n : Nat) (f : Fin n → Fin n), (∀ i j, f i = f j → i = j) → ∀ y, ∃ x, f x = y := by
  intro n
  induction n with
  | zero =>
    intro _ _ y
    exact Fin.elim0 y
  | succ n ih =>
    intro f hinj y
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hy : f last = y
    · exact ⟨last, hy⟩
    · let sw : Fin (n + 1) → Fin (n + 1) := swapFin (f last) last
      have hsw_last : sw (f last) = last := by
        simp [sw, swapFin]
      have hg_lt : ∀ i : Fin n, (sw (f i.castSucc)).val < n := by
        intro i
        have hne : sw (f i.castSucc) ≠ last := by
          intro heq
          rw [← hsw_last] at heq
          have hfi := hinj i.castSucc last (swapFin_inj (f last) last _ _ heq)
          have hval : i.val = n := congrArg Fin.val hfi
          omega
        have hlt := (sw (f i.castSucc)).isLt
        have hvn : (sw (f i.castSucc)).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let g : Fin n → Fin n := fun i => ⟨(sw (f i.castSucc)).val, hg_lt i⟩
      have hg_inj : ∀ i j, g i = g j → i = j := by
        intro i j hij
        have hval : (sw (f i.castSucc)).val = (sw (f j.castSucc)).val := by
          have := congrArg Fin.val hij
          exact this
        have hs : sw (f i.castSucc) = sw (f j.castSucc) := Fin.ext hval
        have hf : f i.castSucc = f j.castSucc := swapFin_inj (f last) last _ _ hs
        have hc : i.castSucc = j.castSucc := hinj i.castSucc j.castSucc hf
        have hiv : i.val = j.val := by
          have := congrArg Fin.val hc
          exact this
        exact Fin.ext hiv
      have hy_lt : (sw y).val < n := by
        have hne : sw y ≠ last := by
          intro heq
          rw [← hsw_last] at heq
          exact hy (swapFin_inj (f last) last _ _ heq).symm
        have hlt := (sw y).isLt
        have hvn : (sw y).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      rcases ih g hg_inj ⟨(sw y).val, hy_lt⟩ with ⟨x, hx⟩
      have hval : (sw (f x.castSucc)).val = (sw y).val := by
        have := congrArg Fin.val hx
        exact this
      have hs : sw (f x.castSucc) = sw y := Fin.ext hval
      exact ⟨x.castSucc, swapFin_inj (f last) last _ _ hs⟩

/-- Bounded search for the smallest positive witness of a decidable predicate. -/
private theorem exists_min_pos (P : Nat → Prop) [DecidablePred P]
    (n : Nat) (hn : 0 < n) (hPn : P n) :
    ∃ d, 0 < d ∧ d ≤ n ∧ P d ∧ ∀ k, 0 < k → k < d → ¬ P k := by
  let rec go (fuel k : Nat) (hk : 0 < k) (hkn : k + fuel = n)
      (hnone : ∀ j, 0 < j → j < k → ¬ P j) :
      ∃ d, 0 < d ∧ d ≤ n ∧ P d ∧ ∀ j, 0 < j → j < d → ¬ P j :=
    match fuel with
    | 0 =>
      have heq : k = n := by omega
      ⟨k, hk, by omega, heq ▸ hPn, hnone⟩
    | fuel' + 1 =>
      if hPk : P k then
        ⟨k, hk, by omega, hPk, hnone⟩
      else
        go fuel' (k + 1) (Nat.succ_pos k) (by omega) (fun j hj hjlt =>
          if hjk : j = k then hjk ▸ hPk else hnone j hj (by omega))
  exact go (n - 1) 1 (by decide) (by omega) (fun _ hj hj1 => by omega)

/-- Every `n > 1` has a prime divisor `q`. -/
private theorem exists_prime_dvd (n : Nat) (hn : 1 < n) : ∃ q, IsPrimeNat q ∧ q ∣ n := by
  refine Nat.strongRecOn (motive := fun m => 1 < m → ∃ q, IsPrimeNat q ∧ q ∣ m) n ?_ hn
  intro m ih hm
  let rec scan (fuel d : Nat) (hd1 : 1 < d) (hdf : d + fuel = m)
      (hno : ∀ k, 1 < k → k < d → ¬ (k ∣ m)) :
      (∃ k, 1 < k ∧ k < m ∧ k ∣ m) ∨ (∀ k, 1 < k → k < m → ¬ (k ∣ m)) :=
    match fuel with
    | 0 => Or.inr (fun k hk1 hkm => hno k hk1 (by omega))
    | fuel' + 1 =>
      if hdvd : d ∣ m then
        Or.inl ⟨d, hd1, by omega, hdvd⟩
      else
        scan fuel' (d + 1) (by omega) (by omega) (fun k hk1 hkd =>
          if hkd' : k = d then hkd' ▸ hdvd else hno k hk1 (by omega))
  match scan (m - 2) 2 (by decide) (by omega) (fun _ hk1 hk2 => by omega) with
  | Or.inr hprim => exact ⟨m, ⟨hm, hprim⟩, Nat.dvd_refl m⟩
  | Or.inl ⟨d, hd1, hdm, hdm_dvd⟩ =>
    rcases ih d hdm hd1 with ⟨q, hqp, hqd⟩
    exact ⟨q, hqp, Nat.dvd_trans hqd hdm_dvd⟩

private theorem pow_sub_eq_one_of_eq (g m n a b : Nat)
    (hgn : g ^ n % m = 1) (hba : b ≤ a) (ha : a ≤ n) (heq : g ^ a % m = g ^ b % m) :
    g ^ (a - b) % m = 1 := by
  have h1 : (g ^ (a - b) * g ^ n) % m = (g ^ (a - b) % m) := by
    rw [Nat.mul_mod, hgn, Nat.mul_one, Nat.mod_mod]
  have h2 : g ^ (a - b) * g ^ n = g ^ a * g ^ (n - b) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have : (a - b) + n = a + (n - b) := by omega
    rw [this]
  have h3 : (g ^ a * g ^ (n - b)) % m = (g ^ b * g ^ (n - b)) % m := by
    rw [Nat.mul_mod, heq, ← Nat.mul_mod]
  have h4 : g ^ b * g ^ (n - b) = g ^ n := by
    rw [← Nat.pow_add]
    have : b + (n - b) = n := by omega
    rw [this]
  rw [← h1, h2, h3, h4, hgn]

/-- Core Lucas Primality Theorem: surjective primitive root from prime-factor checks. -/
theorem lucas_surjective (p g : Nat) (hp : 1 < p)
    (hfull : g ^ (p - 1) % p = 1)
    (hfactors : ∀ q, IsPrimeNat q → q ∣ (p - 1) → g ^ ((p - 1) / q) % p ≠ 1) :
    ∀ x, 0 < x → x < p → ∃ k, k < p - 1 ∧ g ^ k % p = x := by
  have hpm1_pos : 0 < p - 1 := by omega
  rcases exists_min_pos (fun d => g ^ d % p = 1) (p - 1) hpm1_pos hfull with
    ⟨ord, hord_pos, hord_le, hord_one, hord_min⟩
  have hord_dvd : ord ∣ (p - 1) := by
    have hrem_lt : (p - 1) % ord < ord := Nat.mod_lt _ hord_pos
    have hdiv_eq : ord * ((p - 1) / ord) + (p - 1) % ord = p - 1 := Nat.div_add_mod (p - 1) ord
    have hq_one : g ^ (ord * ((p - 1) / ord)) % p = 1 :=
      pow_mod_one_of_dvd g ord _ p hp hord_one ⟨(p - 1) / ord, rfl⟩
    have hrem_one : g ^ ((p - 1) % ord) % p = 1 := by
      have hmul : (g ^ (ord * ((p - 1) / ord)) * g ^ ((p - 1) % ord)) % p = 1 := by
        rw [← Nat.pow_add, hdiv_eq]; exact hfull
      rw [Nat.mul_mod, hq_one, Nat.one_mul, Nat.mod_mod] at hmul
      exact hmul
    by_cases hr0 : (p - 1) % ord = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exact False.elim (hord_min _ (Nat.pos_of_ne_zero hr0) hrem_lt hrem_one)
  have hord_eq : ord = p - 1 := by
    by_cases hlt : ord < p - 1
    · rcases hord_dvd with ⟨m, hm_eq⟩
      have hm_gt1 : 1 < m := by
        cases m with
        | zero => simp at hm_eq; omega
        | succ m' =>
          cases m' with
          | zero => simp at hm_eq; omega
          | succ _ => omega
      rcases exists_prime_dvd m hm_gt1 with ⟨q, hqp, hqm⟩
      have hq_dvd_pm1 : q ∣ (p - 1) := Nat.dvd_trans hqm ⟨ord, by rw [Nat.mul_comm]; exact hm_eq⟩
      have hord_dvd_div : ord ∣ (p - 1) / q := by
        rcases hqm with ⟨r, rfl⟩
        have hq_pos : 0 < q := by have := hqp.1; omega
        refine ⟨r, ?_⟩
        have hpm1_r : p - 1 = (ord * r) * q := by
          rw [hm_eq, Nat.mul_assoc, Nat.mul_comm q r, ← Nat.mul_assoc]
        rw [hpm1_r, Nat.mul_div_cancel _ hq_pos]
      have hbad := pow_mod_one_of_dvd g ord ((p - 1) / q) p hp hord_one hord_dvd_div
      exact False.elim (hfactors q hqp hq_dvd_pm1 hbad)
    · omega
  have hpow_pos : ∀ k, k < p - 1 → 0 < g ^ k % p := by
    intro k hk
    by_cases hz : g ^ k % p = 0
    · have hprod : (g ^ k * g ^ (p - 1 - k)) % p = 0 := by
        rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
      rw [← Nat.pow_add] at hprod
      have hadd : k + (p - 1 - k) = p - 1 := by omega
      rw [hadd, hfull] at hprod
      omega
    · exact Nat.pos_of_ne_zero hz
  let f : Fin (p - 1) → Fin (p - 1) := fun k =>
    ⟨g ^ k.val % p - 1, by
      have hlt : g ^ k.val % p < p := Nat.mod_lt _ (by omega)
      have hpos := hpow_pos k.val k.isLt
      omega⟩
  have hf_inj : ∀ i j, f i = f j → i = j := by
    intro i j hij
    have hval : g ^ i.val % p - 1 = g ^ j.val % p - 1 := congrArg Fin.val hij
    have hi_pos := hpow_pos i.val i.isLt
    have hj_pos := hpow_pos j.val j.isLt
    have heq : g ^ i.val % p = g ^ j.val % p := by omega
    by_cases hlt : i.val < j.val
    · have hsub := pow_sub_eq_one_of_eq g p (p - 1) j.val i.val hfull (by omega) (by omega) heq.symm
      exact False.elim (hord_min _ (by omega) (by omega) hsub)
    · by_cases hgt : j.val < i.val
      · have hsub := pow_sub_eq_one_of_eq g p (p - 1) i.val j.val hfull (by omega) (by omega) heq
        exact False.elim (hord_min _ (by omega) (by omega) hsub)
      · exact Fin.ext (by omega)
  intro x hx_pos hx_lt
  rcases fin_inj_surj (p - 1) f hf_inj ⟨x - 1, by omega⟩ with ⟨k, hk⟩
  have hval : g ^ k.val % p - 1 = x - 1 := congrArg Fin.val hk
  have hk_pos := hpow_pos k.val k.isLt
  exact ⟨k.val, k.isLt, by omega⟩

theorem isPrime_of_surjective_root (p g : Nat) (hp : 1 < p)
    (hfull : g ^ (p - 1) % p = 1)
    (hsurj : ∀ x, 0 < x → x < p → ∃ k, k < p - 1 ∧ g ^ k % p = x) :
    IsPrimeNat p := by
  refine ⟨hp, ?_⟩
  intro d hd1 hdp hdvd
  rcases hdvd with ⟨m, hm_eq⟩
  have hm_pos : 0 < m := by
    cases m with
    | zero => simp at hm_eq; omega
    | succ _ => exact Nat.succ_pos _
  have hm_lt : m < p := by
    have : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd1
    omega
  rcases hsurj d (by omega) hdp with ⟨kd, hkd_lt, hkd_eq⟩
  rcases hsurj m hm_pos hm_lt with ⟨km, hkm_lt, hkm_eq⟩
  have hprod0 : (g ^ kd * g ^ km) % p = 0 := by
    rw [Nat.mul_mod, hkd_eq, hkm_eq, ← hm_eq, Nat.mod_self]
  rw [← Nat.pow_add] at hprod0
  have hrem : (g ^ (kd + km) * g ^ (2 * (p - 1) - (kd + km))) % p = 0 := by
    rw [Nat.mul_mod, hprod0, Nat.zero_mul, Nat.zero_mod]
  rw [← Nat.pow_add] at hrem
  have hsum : kd + km + (2 * (p - 1) - (kd + km)) = (p - 1) * 2 := by omega
  rw [hsum, pow_mod_pow, hfull, Nat.one_pow, Nat.mod_eq_of_lt hp] at hrem
  omega

private theorem dvd_of_prime_dvd_mul_prime (q a b : Nat) (hq : IsPrimeNat q) (ha : IsPrimeNat a)
    (hqa : q ≠ a) (hdvd : q ∣ a * b) : q ∣ b := by
  have hcop : Nat.gcd q a = 1 := by
    let g := Nat.gcd q a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (by have := hq.1; omega)
    have hg_le_q : g ≤ q := Nat.le_of_dvd (by have := hq.1; omega) (Nat.gcd_dvd_left q a)
    have hg_le_a : g ≤ a := Nat.le_of_dvd (by have := ha.1; omega) (Nat.gcd_dvd_right q a)
    by_cases hg1 : g = 1
    · exact hg1
    · have hg_gt1 : 1 < g := by omega
      by_cases hgq : g = q
      · have hqd_a : q ∣ a := hgq ▸ Nat.gcd_dvd_right q a
        have hq_lt_a : q < a := by
          have : q ≤ a := hgq ▸ hg_le_a
          omega
        exact False.elim (ha.2 q hq.1 hq_lt_a hqd_a)
      · exact False.elim (hq.2 g hg_gt1 (by omega) (Nat.gcd_dvd_left q a))
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

private theorem isPrime_2 : IsPrimeNat 2 := ⟨by decide, fun _ h1 h2 => by omega⟩

private theorem prime_dvd_pow2 (q k : Nat) (hq : IsPrimeNat q) (hdvd : q ∣ 2 ^ k) : q = 2 := by
  induction k with
  | zero =>
    simp at hdvd
    have := hq.1; omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at hdvd
    by_cases hq2 : q = 2
    · exact hq2
    · exact ih (dvd_of_prime_dvd_mul_prime q 2 (2 ^ k) hq isPrime_2 hq2 hdvd)

private theorem isPrime_fermat (p g k : Nat) (hp : 1 < p) (hk : 0 < k) (hklt : 2 ^ k < 2 ^ 64)
    (hpm1 : p - 1 = 2 ^ k)
    (hfull : modPow64 g (2 ^ k) p = 1)
    (hhalf : modPow64 g (2 ^ (k - 1)) p ≠ 1) : IsPrimeNat p := by
  have hfull' : g ^ (p - 1) % p = 1 := by
    rw [hpm1, ← modPow64_eq g (2 ^ k) p hklt]; exact hfull
  have hfac : ∀ q, IsPrimeNat q → q ∣ (p - 1) → g ^ ((p - 1) / q) % p ≠ 1 := by
    intro q hq hqdvd
    have hq2 : q = 2 := prime_dvd_pow2 q k hq (hpm1 ▸ hqdvd)
    subst hq2
    have hdiv : (p - 1) / 2 = 2 ^ (k - 1) := by
      rw [hpm1]
      cases k with
      | zero => omega
      | succ k' => simp [Nat.pow_succ]
    have hlt2 : 2 ^ (k - 1) < 2 ^ 64 := by
      have hle : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [hdiv, ← modPow64_eq g (2 ^ (k - 1)) p hlt2]
    exact hhalf
  exact isPrime_of_surjective_root p g hp hfull' (lucas_surjective p g hp hfull' hfac)

private theorem isPrime_3 : IsPrimeNat 3 :=
  isPrime_fermat 3 2 1 (by decide) (by decide) (by decide) rfl rfl (by decide)
private theorem isPrime_5 : IsPrimeNat 5 :=
  isPrime_fermat 5 2 2 (by decide) (by decide) (by decide) rfl rfl (by decide)
private theorem isPrime_17 : IsPrimeNat 17 :=
  isPrime_fermat 17 3 4 (by decide) (by decide) (by decide) rfl rfl (by decide)
private theorem isPrime_257 : IsPrimeNat 257 :=
  isPrime_fermat 257 3 8 (by decide) (by decide) (by decide) rfl rfl (by decide)
private theorem isPrime_65537 : IsPrimeNat 65537 :=
  isPrime_fermat 65537 3 16 (by decide) (by decide) (by decide) rfl rfl (by decide)

private theorem goldilocks_pm1_factor :
    goldilocksP - 1 = 3 * (5 * (17 * (257 * (65537 * 2 ^ 32)))) := rfl

private theorem goldilocks_pm1_lt64 : goldilocksP - 1 < 2 ^ 64 := by decide
private theorem goldilocks_modPow_full : modPow64 7 (goldilocksP - 1) goldilocksP = 1 := rfl
private theorem goldilocks_modPow_div2 : modPow64 7 ((goldilocksP - 1) / 2) goldilocksP ≠ 1 := by decide
private theorem goldilocks_modPow_div3 : modPow64 7 ((goldilocksP - 1) / 3) goldilocksP ≠ 1 := by decide
private theorem goldilocks_modPow_div5 : modPow64 7 ((goldilocksP - 1) / 5) goldilocksP ≠ 1 := by decide
private theorem goldilocks_modPow_div17 : modPow64 7 ((goldilocksP - 1) / 17) goldilocksP ≠ 1 := by decide
private theorem goldilocks_modPow_div257 : modPow64 7 ((goldilocksP - 1) / 257) goldilocksP ≠ 1 := by decide
private theorem goldilocks_modPow_div65537 : modPow64 7 ((goldilocksP - 1) / 65537) goldilocksP ≠ 1 := by decide

/-- Surjectivity of generator `g = 7` modulo `goldilocksP = 2^64 - 2^32 + 1`. -/
theorem goldilocks_primitive_root_surjective :
    ∀ x, 0 < x → x < goldilocksP → ∃ k, k < goldilocksP - 1 ∧ 7 ^ k % goldilocksP = x := by
  have hfull : 7 ^ (goldilocksP - 1) % goldilocksP = 1 := by
    rw [← modPow64_eq 7 (goldilocksP - 1) goldilocksP goldilocks_pm1_lt64]
    exact goldilocks_modPow_full
  refine lucas_surjective goldilocksP 7 goldilocksP_gt_one hfull ?_
  intro q hq hqdvd
  rw [goldilocks_pm1_factor] at hqdvd
  by_cases h3 : q = 3
  · subst h3; rw [← modPow64_eq _ _ _ (by decide)]; exact goldilocks_modPow_div3
  have hd1 := dvd_of_prime_dvd_mul_prime q 3 _ hq isPrime_3 h3 hqdvd
  by_cases h5 : q = 5
  · subst h5; rw [← modPow64_eq _ _ _ (by decide)]; exact goldilocks_modPow_div5
  have hd2 := dvd_of_prime_dvd_mul_prime q 5 _ hq isPrime_5 h5 hd1
  by_cases h17 : q = 17
  · subst h17; rw [← modPow64_eq _ _ _ (by decide)]; exact goldilocks_modPow_div17
  have hd3 := dvd_of_prime_dvd_mul_prime q 17 _ hq isPrime_17 h17 hd2
  by_cases h257 : q = 257
  · subst h257; rw [← modPow64_eq _ _ _ (by decide)]; exact goldilocks_modPow_div257
  have hd4 := dvd_of_prime_dvd_mul_prime q 257 _ hq isPrime_257 h257 hd3
  by_cases h65537 : q = 65537
  · subst h65537; rw [← modPow64_eq _ _ _ (by decide)]; exact goldilocks_modPow_div65537
  have hd5 := dvd_of_prime_dvd_mul_prime q 65537 _ hq isPrime_65537 h65537 hd4
  have h2 := prime_dvd_pow2 q 32 hq hd5
  subst h2
  rw [← modPow64_eq _ _ _ (by decide)]
  exact goldilocks_modPow_div2

/-- Pure-Lean primality of the 64-bit Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
theorem goldilocksP_prime : IsPrimeNat goldilocksP := by
  have hfull : 7 ^ (goldilocksP - 1) % goldilocksP = 1 := by
    rw [← modPow64_eq 7 (goldilocksP - 1) goldilocksP goldilocks_pm1_lt64]
    exact goldilocks_modPow_full
  exact isPrime_of_surjective_root goldilocksP 7 goldilocksP_gt_one hfull
    goldilocks_primitive_root_surjective

-- ============================================================================
-- Section 2: Goldilocks Field Elements & Algebraic Laws
-- ============================================================================

/-- Canonical element of the Goldilocks prime field `F_p`. -/
structure ZkGoldilocks where
  val : Nat
  lt_p : val < goldilocksP
  deriving DecidableEq

theorem ZkGoldilocks.ext {a b : ZkGoldilocks} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

def gfZero : ZkGoldilocks := ⟨0, goldilocksP_pos⟩
def gfOne  : ZkGoldilocks := ⟨1, goldilocksP_gt_one⟩

def gfOfNat (n : Nat) : ZkGoldilocks :=
  ⟨n % goldilocksP, Nat.mod_lt n goldilocksP_pos⟩

def gfAdd (a b : ZkGoldilocks) : ZkGoldilocks :=
  ⟨(a.val + b.val) % goldilocksP, Nat.mod_lt _ goldilocksP_pos⟩

def gfNeg (a : ZkGoldilocks) : ZkGoldilocks :=
  ⟨(goldilocksP - a.val) % goldilocksP, Nat.mod_lt _ goldilocksP_pos⟩

def gfSub (a b : ZkGoldilocks) : ZkGoldilocks :=
  ⟨(a.val + (goldilocksP - b.val)) % goldilocksP, Nat.mod_lt _ goldilocksP_pos⟩

def gfMul (a b : ZkGoldilocks) : ZkGoldilocks :=
  ⟨(a.val * b.val) % goldilocksP, Nat.mod_lt _ goldilocksP_pos⟩

def gfPow64 (a : ZkGoldilocks) (e : Nat) : ZkGoldilocks :=
  ⟨modPow64 a.val e goldilocksP % goldilocksP, Nat.mod_lt _ goldilocksP_pos⟩

/-- Multiplicative inverse `a^(p - 2) mod p` (returns `0` on `0`). -/
def gfInv (a : ZkGoldilocks) : ZkGoldilocks :=
  if a = gfZero then gfZero else gfPow64 a (goldilocksP - 2)

theorem gfOne_ne_zero : gfOne ≠ gfZero := by
  intro h
  have : (1 : Nat) = 0 := congrArg ZkGoldilocks.val h
  omega

theorem gfAdd_comm (a b : ZkGoldilocks) : gfAdd a b = gfAdd b a := by
  apply ZkGoldilocks.ext; simp [gfAdd, Nat.add_comm]

theorem gfAdd_assoc (a b c : ZkGoldilocks) : gfAdd (gfAdd a b) c = gfAdd a (gfAdd b c) := by
  apply ZkGoldilocks.ext
  change ((a.val + b.val) % goldilocksP + c.val) % goldilocksP =
         (a.val + (b.val + c.val) % goldilocksP) % goldilocksP
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem gfAdd_zero (a : ZkGoldilocks) : gfAdd a gfZero = a := by
  apply ZkGoldilocks.ext
  change (a.val + 0) % goldilocksP = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.lt_p]

theorem gfZero_add (a : ZkGoldilocks) : gfAdd gfZero a = a := by
  rw [gfAdd_comm, gfAdd_zero]

theorem gfSub_self (a : ZkGoldilocks) : gfSub a a = gfZero := by
  apply ZkGoldilocks.ext
  change (a.val + (goldilocksP - a.val)) % goldilocksP = 0
  have h : a.val + (goldilocksP - a.val) = goldilocksP := by have := a.lt_p; omega
  rw [h, Nat.mod_self]

theorem gfSub_zero (a : ZkGoldilocks) : gfSub a gfZero = a := by
  apply ZkGoldilocks.ext
  change (a.val + (goldilocksP - 0)) % goldilocksP = a.val
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.lt_p]

theorem gfSub_eq_zero_iff (a b : ZkGoldilocks) : gfSub a b = gfZero ↔ a = b := by
  constructor
  · intro h
    have hv : (a.val + (goldilocksP - b.val)) % goldilocksP = 0 := congrArg ZkGoldilocks.val h
    have ha := a.lt_p
    have hb := b.lt_p
    apply ZkGoldilocks.ext
    by_cases hle : b.val ≤ a.val
    · have heq : a.val + (goldilocksP - b.val) = (a.val - b.val) + goldilocksP := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have hlt : a.val + (goldilocksP - b.val) < goldilocksP := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      omega
  · intro h; subst h; exact gfSub_self a

theorem gfMul_comm (a b : ZkGoldilocks) : gfMul a b = gfMul b a := by
  apply ZkGoldilocks.ext; simp [gfMul, Nat.mul_comm]

theorem gfMul_assoc (a b c : ZkGoldilocks) : gfMul (gfMul a b) c = gfMul a (gfMul b c) := by
  apply ZkGoldilocks.ext
  change ((a.val * b.val) % goldilocksP * c.val) % goldilocksP =
         (a.val * ((b.val * c.val) % goldilocksP)) % goldilocksP
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem gfMul_one (a : ZkGoldilocks) : gfMul a gfOne = a := by
  apply ZkGoldilocks.ext
  change (a.val * 1) % goldilocksP = a.val
  rw [Nat.mul_one, Nat.mod_eq_of_lt a.lt_p]

theorem gfOne_mul (a : ZkGoldilocks) : gfMul gfOne a = a := by
  rw [gfMul_comm, gfMul_one]

theorem gfMul_zero (a : ZkGoldilocks) : gfMul a gfZero = gfZero := by
  apply ZkGoldilocks.ext; simp [gfMul, gfZero]

theorem gfZero_mul (a : ZkGoldilocks) : gfMul gfZero a = gfZero := by
  rw [gfMul_comm, gfMul_zero]

theorem gfLeft_distrib (a b c : ZkGoldilocks) :
    gfMul a (gfAdd b c) = gfAdd (gfMul a b) (gfMul a c) := by
  apply ZkGoldilocks.ext
  change (a.val * ((b.val + c.val) % goldilocksP)) % goldilocksP =
         ((a.val * b.val) % goldilocksP + (a.val * c.val) % goldilocksP) % goldilocksP
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem gfAdd_neg (a : ZkGoldilocks) : gfAdd a (gfNeg a) = gfZero := by
  apply ZkGoldilocks.ext
  change (a.val + (goldilocksP - a.val) % goldilocksP) % goldilocksP = 0
  rw [Nat.add_mod_mod]
  have h : a.val + (goldilocksP - a.val) = goldilocksP := by have := a.lt_p; omega
  rw [h, Nat.mod_self]

theorem gfOfNat_val_lt (n : Nat) (hn : n < goldilocksP) : (gfOfNat n).val = n :=
  Nat.mod_eq_of_lt hn

/-- Fermat's Little Theorem in `ZkGoldilocks`. -/
theorem gfPow_p_sub_one (a : ZkGoldilocks) (ha : a ≠ gfZero) :
    gfPow64 a (goldilocksP - 1) = gfOne := by
  have hapos : 0 < a.val := by
    by_cases hz : a.val = 0
    · exact False.elim (ha (ZkGoldilocks.ext hz))
    · exact Nat.pos_of_ne_zero hz
  rcases goldilocks_primitive_root_surjective a.val hapos a.lt_p with ⟨k, _, hkeq⟩
  have hfull : 7 ^ (goldilocksP - 1) % goldilocksP = 1 := by
    rw [← modPow64_eq 7 (goldilocksP - 1) goldilocksP goldilocks_pm1_lt64]
    exact goldilocks_modPow_full
  apply ZkGoldilocks.ext
  change (modPow64 a.val (goldilocksP - 1) goldilocksP) % goldilocksP = 1
  rw [modPow64_eq a.val (goldilocksP - 1) goldilocksP goldilocks_pm1_lt64, Nat.mod_mod]
  rw [← hkeq, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm k (goldilocksP - 1),
      pow_mod_pow, hfull, Nat.one_pow, Nat.mod_eq_of_lt goldilocksP_gt_one]

/-- Exact multiplicative inverse law `a * a^{-1} = 1` for every nonzero `a : ZkGoldilocks`. -/
theorem gfMul_inv (a : ZkGoldilocks) (ha : a ≠ gfZero) :
    gfMul a (gfInv a) = gfOne := by
  have hflt := gfPow_p_sub_one a ha
  have hflt_v : a.val ^ (goldilocksP - 1) % goldilocksP = 1 := by
    have hv := congrArg ZkGoldilocks.val hflt
    change (modPow64 a.val (goldilocksP - 1) goldilocksP) % goldilocksP = 1 at hv
    rw [modPow64_eq a.val (goldilocksP - 1) goldilocksP goldilocks_pm1_lt64, Nat.mod_mod] at hv
    exact hv
  apply ZkGoldilocks.ext
  simp only [gfInv, ha, ↓reduceIte, gfMul, gfPow64, gfOne]
  have hlt2 : goldilocksP - 2 < 2 ^ 64 := by decide
  rw [modPow64_eq a.val (goldilocksP - 2) goldilocksP hlt2, Nat.mod_mod, Nat.mul_mod_mod]
  have hpow : a.val * a.val ^ (goldilocksP - 2) = a.val ^ (goldilocksP - 1) := by
    have hsplit : goldilocksP - 1 = (goldilocksP - 2) + 1 := by decide
    rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, hflt_v]

/-- Zero-divisor freedom (integral domain property) of the Goldilocks prime field. -/
theorem gfMul_eq_zero_iff (a b : ZkGoldilocks) :
    gfMul a b = gfZero ↔ a = gfZero ∨ b = gfZero := by
  constructor
  · intro hab
    by_cases ha : a = gfZero
    · exact Or.inl ha
    · right
      have h1 : gfMul (gfInv a) (gfMul a b) = gfMul (gfInv a) gfZero := congrArg (gfMul (gfInv a)) hab
      rw [← gfMul_assoc, gfMul_comm (gfInv a) a, gfMul_inv a ha, gfOne_mul, gfMul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => subst ha; exact gfZero_mul b
    | inr hb => subst hb; exact gfMul_zero a

/-- Algebraic boolean constraint soundness: `x * (x - 1) = 0 ↔ x = 0 ∨ x = 1`. -/
theorem gfBool_iff (x : ZkGoldilocks) :
    gfMul x (gfSub x gfOne) = gfZero ↔ x = gfZero ∨ x = gfOne := by
  rw [gfMul_eq_zero_iff, gfSub_eq_zero_iff]

-- ============================================================================
-- Section 3: `.nssa` Step Machine Semantics (1:1 with `zk_air_emit.rs`)
-- ============================================================================

/-- Atomic step-machine instructions lowered from bounded-loop fixed-memory `.nssa` kernels. -/
inductive ZkAirInstr where
  | setConst (dst : Nat) (imm : ZkGoldilocks)
  | copy (dst src : Nat)
  | add (dst lhs rhs : Nat)
  | sub (dst lhs rhs : Nat)
  | mul (dst lhs rhs : Nat)
  | eq (dst lhs rhs : Nat)
  | ne (dst lhs rhs : Nat)
  | memLoad (dst cell : Nat)
  | memStore (cell src : Nat)
  | jumpIfZero (cond targetPc : Nat)
  | jump (targetPc : Nat)
  | halt (retSlot : Nat)
  deriving DecidableEq

/-- Concrete step-machine state: program counter, register file, and fixed memory cells. -/
structure ZkAirMachineState where
  pc : Nat
  regs : List ZkGoldilocks
  mem : List ZkGoldilocks
  deriving DecidableEq

def getSlot (xs : List ZkGoldilocks) (i : Nat) : ZkGoldilocks :=
  xs.getD i gfZero

def setSlot (xs : List ZkGoldilocks) (i : Nat) (v : ZkGoldilocks) : List ZkGoldilocks :=
  xs.set i v

theorem setSlot_length (xs : List ZkGoldilocks) (i : Nat) (v : ZkGoldilocks) :
    (setSlot xs i v).length = xs.length :=
  List.length_set ..

theorem getSlot_setSlot_eq (xs : List ZkGoldilocks) (i : Nat) (v : ZkGoldilocks)
    (hi : i < xs.length) :
    getSlot (setSlot xs i v) i = v := by
  simp only [getSlot, setSlot, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

theorem getSlot_setSlot_ne (xs : List ZkGoldilocks) (i j : Nat) (v : ZkGoldilocks)
    (hne : j ≠ i) :
    getSlot (setSlot xs i v) j = getSlot xs j := by
  simp only [getSlot, setSlot, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem list_eq_of_getSlot_eq (xs ys : List ZkGoldilocks)
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → getSlot xs i = getSlot ys i) :
    xs = ys := by
  apply List.ext_getElem hlen
  intro i hix hiy
  have h := hget i hix
  simp only [getSlot, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hix, List.getElem?_eq_getElem hiy, Option.getD_some] at h
  exact h

/-- Single-step operational semantics of the `.nssa` AIR step machine. -/
def stepExec (prog : List ZkAirInstr) (st : ZkAirMachineState) : Option ZkAirMachineState :=
  match prog[st.pc]? with
  | none => none
  | some ins =>
    match ins with
    | .setConst dst imm =>
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst imm }
    | .copy dst src =>
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst (getSlot st.regs src) }
    | .add dst lhs rhs =>
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst (gfAdd (getSlot st.regs lhs) (getSlot st.regs rhs)) }
    | .sub dst lhs rhs =>
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst (gfSub (getSlot st.regs lhs) (getSlot st.regs rhs)) }
    | .mul dst lhs rhs =>
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst (gfMul (getSlot st.regs lhs) (getSlot st.regs rhs)) }
    | .eq dst lhs rhs =>
      let res := if getSlot st.regs lhs = getSlot st.regs rhs then gfOne else gfZero
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst res }
    | .ne dst lhs rhs =>
      let res := if getSlot st.regs lhs = getSlot st.regs rhs then gfZero else gfOne
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst res }
    | .memLoad dst cell =>
      some { st with pc := st.pc + 1, regs := setSlot st.regs dst (getSlot st.mem cell) }
    | .memStore cell src =>
      some { st with pc := st.pc + 1, mem := setSlot st.mem cell (getSlot st.regs src) }
    | .jumpIfZero cond targetPc =>
      let nextPc := if getSlot st.regs cond = gfZero then targetPc else st.pc + 1
      some { st with pc := nextPc }
    | .jump targetPc =>
      some { st with pc := targetPc }
    | .halt _ =>
      some st

/-- Multi-step operational semantics (`n` transitions). -/
def execSteps (prog : List ZkAirInstr) : Nat → ZkAirMachineState → Option ZkAirMachineState
  | 0, st => some st
  | n + 1, st =>
    match stepExec prog st with
    | none => none
    | some st' => execSteps prog n st'

/-- Well-formedness of program slot/memory indices and PC bounds. -/
def instrWellFormed (progLen numRegs memCells : Nat) (k : Nat) : ZkAirInstr → Prop
  | .setConst dst _       => dst < numRegs ∧ k + 1 < progLen
  | .copy dst src         => dst < numRegs ∧ src < numRegs ∧ k + 1 < progLen
  | .add dst lhs rhs      => dst < numRegs ∧ lhs < numRegs ∧ rhs < numRegs ∧ k + 1 < progLen
  | .sub dst lhs rhs      => dst < numRegs ∧ lhs < numRegs ∧ rhs < numRegs ∧ k + 1 < progLen
  | .mul dst lhs rhs      => dst < numRegs ∧ lhs < numRegs ∧ rhs < numRegs ∧ k + 1 < progLen
  | .eq dst lhs rhs       => dst < numRegs ∧ lhs < numRegs ∧ rhs < numRegs ∧ k + 1 < progLen
  | .ne dst lhs rhs       => dst < numRegs ∧ lhs < numRegs ∧ rhs < numRegs ∧ k + 1 < progLen
  | .memLoad dst cell     => dst < numRegs ∧ cell < memCells ∧ k + 1 < progLen
  | .memStore cell src    => cell < memCells ∧ src < numRegs ∧ k + 1 < progLen
  | .jumpIfZero cond tgt  => cond < numRegs ∧ tgt < progLen ∧ k + 1 < progLen
  | .jump tgt             => tgt < progLen
  | .halt retSlot         => retSlot < numRegs

def progWellFormed (prog : List ZkAirInstr) (numRegs memCells : Nat) : Prop :=
  prog.length < goldilocksP ∧
  ∀ k (hk : k < prog.length), instrWellFormed prog.length numRegs memCells k (prog[k]'hk)

-- ============================================================================
-- Section 4: AIR Trace Rows & Polynomial Constraints
-- ============================================================================

/-- Single row of the committed AIR execution trace over `ZkGoldilocks`. -/
structure ZkAirRow where
  pc : ZkGoldilocks
  stepIdx : ZkGoldilocks
  auxInv : ZkGoldilocks
  branchNz : ZkGoldilocks
  regs : List ZkGoldilocks
  mem : List ZkGoldilocks
  sels : List ZkGoldilocks
  deriving DecidableEq

def gfListSum : List ZkGoldilocks → ZkGoldilocks
  | [] => gfZero
  | x :: xs => gfAdd x (gfListSum xs)

def gfWeightedSumAux (offset : Nat) : List ZkGoldilocks → ZkGoldilocks
  | [] => gfZero
  | x :: xs => gfAdd (gfMul (gfOfNat offset) x) (gfWeightedSumAux (offset + 1) xs)

def gfWeightedSum (xs : List ZkGoldilocks) : ZkGoldilocks :=
  gfWeightedSumAux 0 xs

def mkOneHotSels (progLen pc : Nat) : List ZkGoldilocks :=
  List.ofFn (fun i : Fin progLen => if i.val = pc then gfOne else gfZero)

/-- All-row polynomial selector constraints (booleanity, partition of unity, PC binding). -/
def airSelectorConstraints (progLen : Nat) (row : ZkAirRow) : Prop :=
  row.sels.length = progLen ∧
  (∀ k, k < progLen → gfMul (getSlot row.sels k) (gfSub (getSlot row.sels k) gfOne) = gfZero) ∧
  gfSub (gfListSum row.sels) gfOne = gfZero ∧
  gfSub (gfWeightedSum row.sels) row.pc = gfZero

def airRegFrame (numRegs : Nat) (skipReg : Option Nat) (s : ZkGoldilocks)
    (cur nxt : ZkAirRow) : Prop :=
  ∀ r, r < numRegs → skipReg ≠ some r →
    gfMul s (gfSub (getSlot nxt.regs r) (getSlot cur.regs r)) = gfZero

def airMemFrame (memCells : Nat) (skipCell : Option Nat) (s : ZkGoldilocks)
    (cur nxt : ZkAirRow) : Prop :=
  ∀ m, m < memCells → skipCell ≠ some m →
    gfMul s (gfSub (getSlot nxt.mem m) (getSlot cur.mem m)) = gfZero

/-- Exact polynomial transition constraints for instruction `ins` at PC `k`, gated by `sel[k]`. -/
def airInstrTransition (numRegs memCells k : Nat) (ins : ZkAirInstr)
    (cur nxt : ZkAirRow) : Prop :=
  let s := getSlot cur.sels k
  match ins with
  | .setConst dst imm =>
    gfMul s (gfSub (getSlot nxt.regs dst) imm) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .copy dst src =>
    gfMul s (gfSub (getSlot nxt.regs dst) (getSlot cur.regs src)) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .add dst lhs rhs =>
    gfMul s (gfSub (getSlot nxt.regs dst) (gfAdd (getSlot cur.regs lhs) (getSlot cur.regs rhs))) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .sub dst lhs rhs =>
    gfMul s (gfSub (getSlot nxt.regs dst) (gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs))) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .mul dst lhs rhs =>
    gfMul s (gfSub (getSlot nxt.regs dst) (gfMul (getSlot cur.regs lhs) (getSlot cur.regs rhs))) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .eq dst lhs rhs =>
    let d := gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs)
    let out := getSlot nxt.regs dst
    gfMul s (gfSub (gfMul d cur.auxInv) (gfSub gfOne out)) = gfZero ∧
    gfMul s (gfMul d out) = gfZero ∧
    gfMul s (gfMul out (gfSub out gfOne)) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .ne dst lhs rhs =>
    let d := gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs)
    let out := getSlot nxt.regs dst
    gfMul s (gfSub (gfMul d cur.auxInv) out) = gfZero ∧
    gfMul s (gfMul d (gfSub gfOne out)) = gfZero ∧
    gfMul s (gfMul out (gfSub out gfOne)) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .memLoad dst cell =>
    gfMul s (gfSub (getSlot nxt.regs dst) (getSlot cur.mem cell)) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs (some dst) s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .memStore cell src =>
    gfMul s (gfSub (getSlot nxt.mem cell) (getSlot cur.regs src)) = gfZero ∧
    gfMul s (gfSub nxt.pc (gfOfNat (k + 1))) = gfZero ∧
    airRegFrame numRegs none s cur nxt ∧
    airMemFrame memCells (some cell) s cur nxt
  | .jumpIfZero cond targetPc =>
    let c := getSlot cur.regs cond
    let nz := cur.branchNz
    let tgtExpr := gfAdd (gfMul nz (gfOfNat (k + 1))) (gfMul (gfSub gfOne nz) (gfOfNat targetPc))
    gfMul s (gfSub (gfMul c cur.auxInv) nz) = gfZero ∧
    gfMul s (gfMul c (gfSub gfOne nz)) = gfZero ∧
    gfMul s (gfMul nz (gfSub nz gfOne)) = gfZero ∧
    gfMul s (gfSub nxt.pc tgtExpr) = gfZero ∧
    airRegFrame numRegs none s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .jump targetPc =>
    gfMul s (gfSub nxt.pc (gfOfNat targetPc)) = gfZero ∧
    airRegFrame numRegs none s cur nxt ∧
    airMemFrame memCells none s cur nxt
  | .halt _ =>
    gfMul s (gfSub nxt.pc (gfOfNat k)) = gfZero ∧
    airRegFrame numRegs none s cur nxt ∧
    airMemFrame memCells none s cur nxt

/-- Complete adjacent-row AIR transition validity (step counter + all instruction polynomials). -/
def airTransitionValid (prog : List ZkAirInstr) (numRegs memCells : Nat)
    (cur nxt : ZkAirRow) : Prop :=
  gfSub (gfSub nxt.stepIdx cur.stepIdx) gfOne = gfZero ∧
  nxt.regs.length = numRegs ∧
  nxt.mem.length = memCells ∧
  ∀ k (hk : k < prog.length), airInstrTransition numRegs memCells k (prog[k]'hk) cur nxt

/-- Complete AIR trace validity: halting instruction binding (`prog[haltPc]? = some (.halt retSlot)`),
    non-empty trace, initial `(pc, step, regs, mem)` boundary, selectors, transitions, and final
    `(haltPc, outVal, finalMem)` boundary. -/
def airTraceValid (prog : List ZkAirInstr) (initSt : ZkAirMachineState)
    (outVal : ZkGoldilocks) (finalMem : List ZkGoldilocks) (retSlot haltPc : Nat)
    (trace : List ZkAirRow) : Prop :=
  prog[haltPc]? = some (.halt retSlot) ∧
  ∃ (hne : 0 < trace.length),
    let r0 := trace[0]'hne
    let rLast := trace[trace.length - 1]'(Nat.sub_lt hne (by decide))
    r0.pc = gfOfNat initSt.pc ∧
    r0.stepIdx = gfZero ∧
    r0.regs = initSt.regs ∧
    r0.mem = initSt.mem ∧
    (∀ i (hi : i < trace.length),
      airSelectorConstraints prog.length (trace[i]'hi) ∧
      (trace[i]'hi).regs.length = initSt.regs.length ∧
      (trace[i]'hi).mem.length = initSt.mem.length) ∧
    (∀ i (hi : i + 1 < trace.length),
      airTransitionValid prog initSt.regs.length initSt.mem.length
        (trace[i]'(Nat.lt_of_succ_lt hi)) (trace[i + 1]'hi)) ∧
    rLast.pc = gfOfNat haltPc ∧
    getSlot rLast.regs retSlot = outVal ∧
    rLast.mem = finalMem

-- ============================================================================
-- Section 5: Selector Algebra Lemmas
-- ============================================================================

private theorem getSlot_cons_zero (x : ZkGoldilocks) (xs : List ZkGoldilocks) :
    getSlot (x :: xs) 0 = x := rfl

private theorem gfListSum_eq_countOnes (xs : List ZkGoldilocks)
    (hbool : ∀ k, k < xs.length → getSlot xs k = gfZero ∨ getSlot xs k = gfOne) :
    ∃ c, c ≤ xs.length ∧ gfListSum xs = gfOfNat c ∧
      (c = 0 ↔ ∀ k, k < xs.length → getSlot xs k = gfZero) ∧
      (c = 1 → ∃ k, k < xs.length ∧ getSlot xs k = gfOne ∧
        ∀ j, j < xs.length → j ≠ k → getSlot xs j = gfZero) := by
  induction xs with
  | nil =>
    refine ⟨0, Nat.le_refl 0, rfl,
      Iff.intro (fun _ _ hk => nomatch hk) (fun _ => rfl),
      fun h => by omega⟩
  | cons x xs ih =>
    have hbool_tl : ∀ k, k < xs.length → getSlot xs k = gfZero ∨ getSlot xs k = gfOne :=
      fun k hk => hbool (k + 1) (Nat.succ_lt_succ hk)
    rcases ih hbool_tl with ⟨c, hcle, hsum, hz, hone⟩
    have hx := hbool 0 (Nat.succ_pos _)
    cases hx with
    | inl hx0 =>
      rw [getSlot_cons_zero] at hx0
      refine ⟨c, Nat.le_succ_of_le hcle, ?_, ?_, ?_⟩
      · simp only [gfListSum, hx0, gfZero_add, hsum]
      · constructor
        · intro hc0 k hk
          cases k with
          | zero => exact hx0
          | succ k' => exact hz.mp hc0 k' (Nat.lt_of_succ_lt_succ hk)
        · intro hall
          exact hz.mpr (fun k hk => hall (k + 1) (Nat.succ_lt_succ hk))
      · intro hc1
        rcases hone hc1 with ⟨k, hklt, hk1, hkrest⟩
        refine ⟨k + 1, Nat.succ_lt_succ hklt, hk1, ?_⟩
        intro j hj hne
        cases j with
        | zero => exact hx0
        | succ j' => exact hkrest j' (Nat.lt_of_succ_lt_succ hj) (by omega)
    | inr hx1 =>
      rw [getSlot_cons_zero] at hx1
      refine ⟨c + 1, Nat.succ_le_succ hcle, ?_, ?_, ?_⟩
      · simp only [gfListSum, hx1, hsum]
        apply ZkGoldilocks.ext
        change (1 + c % goldilocksP) % goldilocksP = (c + 1) % goldilocksP
        rw [Nat.add_mod_mod, Nat.add_comm]
      · constructor
        · intro hc; omega
        · intro hall
          have h0 := hall 0 (Nat.succ_pos _)
          rw [getSlot_cons_zero, hx1] at h0
          exact False.elim (gfOne_ne_zero h0)
      · intro hc1
        have hc0 : c = 0 := by omega
        refine ⟨0, Nat.succ_pos _, hx1, ?_⟩
        intro j hj hne
        cases j with
        | zero => omega
        | succ j' => exact hz.mp hc0 j' (Nat.lt_of_succ_lt_succ hj)

private theorem gfListSum_allZero (xs : List ZkGoldilocks)
    (hall : ∀ k, k < xs.length → getSlot xs k = gfZero) :
    gfListSum xs = gfZero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = gfZero := hall 0 (Nat.succ_pos _)
    have htl := ih (fun k hk => hall (k + 1) (Nat.succ_lt_succ hk))
    simp only [gfListSum, hx, htl, gfAdd_zero]

private theorem gfWeightedSumAux_allZero (off : Nat) (xs : List ZkGoldilocks)
    (hall : ∀ k, k < xs.length → getSlot xs k = gfZero) :
    gfWeightedSumAux off xs = gfZero := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = gfZero := hall 0 (Nat.succ_pos _)
    have htl := ih (off + 1) (fun k hk => hall (k + 1) (Nat.succ_lt_succ hk))
    simp only [gfWeightedSumAux, hx, gfMul_zero, htl, gfAdd_zero]

private theorem gfWeightedSumAux_oneHot (off : Nat) (xs : List ZkGoldilocks)
    (k : Nat) (hk : k < xs.length) (hk1 : getSlot xs k = gfOne)
    (hrest : ∀ j, j < xs.length → j ≠ k → getSlot xs j = gfZero) :
    gfWeightedSumAux off xs = gfOfNat (off + k) := by
  induction xs generalizing off k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero =>
      have hx : x = gfOne := hk1
      have htl : gfWeightedSumAux (off + 1) xs = gfZero :=
        gfWeightedSumAux_allZero (off + 1) xs (fun j hj => hrest (j + 1) (Nat.succ_lt_succ hj) (by omega))
      simp only [gfWeightedSumAux, hx, gfMul_one, htl, gfAdd_zero, Nat.add_zero]
    | succ k' =>
      have hx : x = gfZero := hrest 0 (Nat.succ_pos _) (by omega)
      have htl := ih (off + 1) k' (Nat.lt_of_succ_lt_succ hk) hk1
        (fun j hj hne => hrest (j + 1) (Nat.succ_lt_succ hj) (by omega))
      simp only [gfWeightedSumAux, hx, gfMul_zero, gfZero_add, htl]
      have : off + 1 + k' = off + (k' + 1) := by omega
      rw [this]

/-- Soundness of selector polynomial constraints: uniquely binds `pc = gfOfNat k` and `sel[k] = 1`. -/
theorem airSelector_unique_oneHot (progLen : Nat) (hplen : progLen < goldilocksP) (row : ZkAirRow)
    (hsel : airSelectorConstraints progLen row) :
    ∃ k, k < progLen ∧ row.pc = gfOfNat k ∧ getSlot row.sels k = gfOne ∧
      ∀ j, j < progLen → j ≠ k → getSlot row.sels j = gfZero := by
  rcases hsel with ⟨hlen, hbool_poly, hsum1, hpc_bind⟩
  have hbool : ∀ k, k < row.sels.length → getSlot row.sels k = gfZero ∨ getSlot row.sels k = gfOne :=
    fun k hk => (gfBool_iff _).mp (hbool_poly k (hlen ▸ hk))
  rcases gfListSum_eq_countOnes row.sels hbool with ⟨c, hcle, hsum_c, _, hone⟩
  have hsum_eq : gfListSum row.sels = gfOne := (gfSub_eq_zero_iff _ _).mp hsum1
  rw [hsum_c] at hsum_eq
  have hclt : c < goldilocksP := Nat.lt_of_le_of_lt (hlen ▸ hcle) hplen
  have hc1 : c = 1 := by
    have hv := congrArg ZkGoldilocks.val hsum_eq
    rw [gfOfNat_val_lt c hclt] at hv
    exact hv
  rcases hone hc1 with ⟨k, hklt, hk1, hrest⟩
  have hw := gfWeightedSumAux_oneHot 0 row.sels k hklt hk1 hrest
  simp only [Nat.zero_add] at hw
  have hpc_eq : gfWeightedSum row.sels = row.pc := (gfSub_eq_zero_iff _ _).mp hpc_bind
  unfold gfWeightedSum at hpc_eq
  rw [hw] at hpc_eq
  exact ⟨k, hlen ▸ hklt, hpc_eq.symm, hk1, fun j hj => hrest j (hlen.symm ▸ hj)⟩

private theorem getSlot_mkOneHotSels (progLen pc k : Nat) (hk : k < progLen) :
    getSlot (mkOneHotSels progLen pc) k = if k = pc then gfOne else gfZero := by
  simp only [getSlot, mkOneHotSels, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]

private theorem gfListSum_oneHot (xs : List ZkGoldilocks) (p : Nat) (hp : p < xs.length)
    (hp1 : getSlot xs p = gfOne)
    (hrest : ∀ j, j < xs.length → j ≠ p → getSlot xs j = gfZero) :
    gfListSum xs = gfOne := by
  induction xs generalizing p with
  | nil => cases hp
  | cons x xs ih =>
    cases p with
    | zero =>
      have hx : x = gfOne := hp1
      have htl : gfListSum xs = gfZero :=
        gfListSum_allZero xs (fun j hj => hrest (j + 1) (Nat.succ_lt_succ hj) (by omega))
      simp only [gfListSum, hx, htl, gfAdd_zero]
    | succ p' =>
      have hx : x = gfZero := hrest 0 (Nat.succ_pos _) (by omega)
      have htl := ih p' (Nat.lt_of_succ_lt_succ hp) hp1
        (fun j hj hne => hrest (j + 1) (Nat.succ_lt_succ hj) (by omega))
      simp only [gfListSum, hx, gfZero_add, htl]

theorem mkOneHotSels_valid (progLen pc : Nat) (hpc : pc < progLen) (row : ZkAirRow)
    (hsels : row.sels = mkOneHotSels progLen pc) (hrow_pc : row.pc = gfOfNat pc) :
    airSelectorConstraints progLen row := by
  have hlen : row.sels.length = progLen := by rw [hsels]; simp [mkOneHotSels]
  have hlen_oh : (mkOneHotSels progLen pc).length = progLen := by simp [mkOneHotSels]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro k hk
    rw [hsels, getSlot_mkOneHotSels progLen pc k hk]
    by_cases h : k = pc
    · simp [h, gfSub_self, gfMul_zero]
    · simp [h, gfZero_mul]
  · rw [hsels]
    have hsum := gfListSum_oneHot (mkOneHotSels progLen pc) pc (hlen_oh.symm ▸ hpc)
      (by rw [getSlot_mkOneHotSels progLen pc pc hpc]; simp)
      (fun j hj hne => by rw [getSlot_mkOneHotSels progLen pc j (hlen_oh ▸ hj)]; simp [hne])
    rw [hsum, gfSub_self]
  · rw [hsels, hrow_pc]
    have hw := gfWeightedSumAux_oneHot 0 (mkOneHotSels progLen pc) pc (hlen_oh.symm ▸ hpc)
      (by rw [getSlot_mkOneHotSels progLen pc pc hpc]; simp)
      (fun j hj hne => by rw [getSlot_mkOneHotSels progLen pc j (hlen_oh ▸ hj)]; simp [hne])
    simp only [gfWeightedSum, Nat.zero_add] at hw ⊢
    rw [hw, gfSub_self]

-- ============================================================================
-- Section 6: Soundness (`airStep_sound` & `air_valid_implies_exec_matches`)
-- ============================================================================

/-- Relation linking a concrete machine state `st` to a committed AIR row `row`. -/
def rowMatchesState (progLen : Nat) (st : ZkAirMachineState) (row : ZkAirRow) : Prop :=
  st.pc < progLen ∧ row.pc = gfOfNat st.pc ∧ row.regs = st.regs ∧ row.mem = st.mem

private theorem eq_of_one_mul_sub_zero {a b : ZkGoldilocks}
    (h : gfMul gfOne (gfSub a b) = gfZero) : a = b := by
  rw [gfOne_mul] at h
  exact (gfSub_eq_zero_iff a b).mp h

private theorem regs_eq_setSlot_of_frame (cur_regs nxt_regs : List ZkGoldilocks)
    (dst : Nat) (val : ZkGoldilocks)
    (hdst : dst < cur_regs.length)
    (hlen : nxt_regs.length = cur_regs.length)
    (hval : getSlot nxt_regs dst = val)
    (hframe : ∀ r, r < cur_regs.length → some dst ≠ some r → getSlot nxt_regs r = getSlot cur_regs r) :
    nxt_regs = setSlot cur_regs dst val := by
  apply list_eq_of_getSlot_eq
  · rw [hlen, setSlot_length]
  · intro i hi
    have hi_c : i < cur_regs.length := hlen ▸ hi
    by_cases heq : i = dst
    · subst heq; rw [hval, getSlot_setSlot_eq cur_regs i val hi_c]
    · rw [hframe i hi_c (by intro h; cases h; exact heq rfl), getSlot_setSlot_ne cur_regs dst i val heq]

private theorem regs_eq_of_full_frame (cur_regs nxt_regs : List ZkGoldilocks)
    (hlen : nxt_regs.length = cur_regs.length)
    (hframe : ∀ r, r < cur_regs.length → getSlot nxt_regs r = getSlot cur_regs r) :
    nxt_regs = cur_regs :=
  list_eq_of_getSlot_eq nxt_regs cur_regs hlen (fun i hi => hframe i (hlen ▸ hi))

/-- Single-step AIR soundness: ANY adjacent pair `(cur, nxt)` satisfying selector + transition
    polynomial constraints advances `stepExec` identically! -/
theorem airStep_sound (prog : List ZkAirInstr) (st : ZkAirMachineState) (cur nxt : ZkAirRow)
    (hwf : progWellFormed prog st.regs.length st.mem.length)
    (hmatch : rowMatchesState prog.length st cur)
    (hsel : airSelectorConstraints prog.length cur)
    (htrans : airTransitionValid prog st.regs.length st.mem.length cur nxt) :
    ∃ st', stepExec prog st = some st' ∧ rowMatchesState prog.length st' nxt := by
  rcases hwf with ⟨hplen, hiwf⟩
  rcases hmatch with ⟨hst_pc_lt, hcur_pc, hcur_regs, hcur_mem⟩
  rcases airSelector_unique_oneHot prog.length hplen cur hsel with
    ⟨k, hklt, hpc_k, hsel_k, _⟩
  rcases htrans with ⟨_, hnxt_rlen, hnxt_mlen, hall_ins⟩
  -- Deduce `k = st.pc` from `gfOfNat k = gfOfNat st.pc` and both `< goldilocksP`.
  have hk_eq : k = st.pc := by
    have heq_gf : gfOfNat k = gfOfNat st.pc := hpc_k.symm.trans hcur_pc
    have hv := congrArg ZkGoldilocks.val heq_gf
    rw [gfOfNat_val_lt k (Nat.lt_trans hklt hplen),
        gfOfNat_val_lt st.pc (Nat.lt_trans hst_pc_lt hplen)] at hv
    exact hv
  subst hk_eq
  have hins_trans := hall_ins st.pc hklt
  have hins_wf := hiwf st.pc hklt
  unfold airInstrTransition at hins_trans
  rw [hsel_k] at hins_trans
  unfold stepExec
  rw [List.getElem?_eq_getElem hklt]
  -- Extract helper for full mem/reg frame under `s = gfOne`
  cases h_ins : prog[st.pc]'hklt with
  | setConst dst imm =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst imm }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst imm hdst hnxt_rlen
        (eq_of_one_mul_sub_zero hval)
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | copy dst src =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (getSlot st.regs src) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst (getSlot st.regs src) hdst hnxt_rlen
        (by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero hval)
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | add dst lhs rhs =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (gfAdd (getSlot st.regs lhs) (getSlot st.regs rhs)) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst _ hdst hnxt_rlen
        (by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero hval)
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | sub dst lhs rhs =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (gfSub (getSlot st.regs lhs) (getSlot st.regs rhs)) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst _ hdst hnxt_rlen
        (by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero hval)
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | mul dst lhs rhs =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (gfMul (getSlot st.regs lhs) (getSlot st.regs rhs)) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst _ hdst hnxt_rlen
        (by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero hval)
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | eq dst lhs rhs =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    rcases hins_trans with ⟨hinv_eq, hmul_eq, _, hpc', hrframe, hmframe⟩
    have h1 : gfMul (gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs)) cur.auxInv =
        gfSub gfOne (getSlot nxt.regs dst) := eq_of_one_mul_sub_zero hinv_eq
    have h2 : gfMul (gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs)) (getSlot nxt.regs dst) = gfZero := by
      rw [gfOne_mul] at hmul_eq; exact hmul_eq
    have hout : getSlot nxt.regs dst = if getSlot st.regs lhs = getSlot st.regs rhs then gfOne else gfZero := by
      rw [hcur_regs] at h1 h2
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte]
        rw [heq, gfSub_self, gfZero_mul] at h1
        exact ((gfSub_eq_zero_iff gfOne _).mp h1.symm).symm
      · simp only [heq, ↓reduceIte]
        have hdne : gfSub (getSlot st.regs lhs) (getSlot st.regs rhs) ≠ gfZero :=
          fun hz => heq ((gfSub_eq_zero_iff _ _).mp hz)
        rcases (gfMul_eq_zero_iff _ _).mp h2 with hbad | hout0
        · exact False.elim (hdne hbad)
        · exact hout0
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (if getSlot st.regs lhs = getSlot st.regs rhs then gfOne else gfZero) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst _ hdst hnxt_rlen hout
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | ne dst lhs rhs =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    rcases hins_trans with ⟨hinv_eq, hmul_eq, _, hpc', hrframe, hmframe⟩
    have h1 : gfMul (gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs)) cur.auxInv =
        getSlot nxt.regs dst := eq_of_one_mul_sub_zero hinv_eq
    have h2 : gfMul (gfSub (getSlot cur.regs lhs) (getSlot cur.regs rhs)) (gfSub gfOne (getSlot nxt.regs dst)) = gfZero := by
      rw [gfOne_mul] at hmul_eq; exact hmul_eq
    have hout : getSlot nxt.regs dst = if getSlot st.regs lhs = getSlot st.regs rhs then gfZero else gfOne := by
      rw [hcur_regs] at h1 h2
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte]
        rw [heq, gfSub_self, gfZero_mul] at h1
        exact h1.symm
      · simp only [heq, ↓reduceIte]
        have hdne : gfSub (getSlot st.regs lhs) (getSlot st.regs rhs) ≠ gfZero :=
          fun hz => heq ((gfSub_eq_zero_iff _ _).mp hz)
        rcases (gfMul_eq_zero_iff _ _).mp h2 with hbad | h1sub
        · exact False.elim (hdne hbad)
        · exact ((gfSub_eq_zero_iff gfOne _).mp h1sub).symm
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (if getSlot st.regs lhs = getSlot st.regs rhs then gfZero else gfOne) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst _ hdst hnxt_rlen hout
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | memLoad dst cell =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hdst, _, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, regs := setSlot st.regs dst (getSlot st.mem cell) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_setSlot_of_frame st.regs nxt.regs dst _ hdst hnxt_rlen
        (by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero hval)
        (fun r hr hne => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr hne))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | memStore cell src =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨hcell, _, hkp1⟩
    rcases hins_trans with ⟨hval, hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := st.pc + 1, mem := setSlot st.mem cell (getSlot st.regs src) }, rfl, ?_⟩
    refine ⟨hkp1, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_of_full_frame st.regs nxt.regs hnxt_rlen
        (fun r hr => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr (by simp)))
    · exact regs_eq_setSlot_of_frame st.mem nxt.mem cell _ hcell hnxt_mlen
        (by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero hval)
        (fun m hm hne => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm hne))
  | jumpIfZero cond targetPc =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_wf with ⟨_, htgt, hkp1⟩
    rcases hins_trans with ⟨hinv_eq, hmul_eq, _, hpc', hrframe, hmframe⟩
    have h1 : gfMul (getSlot cur.regs cond) cur.auxInv = cur.branchNz := eq_of_one_mul_sub_zero hinv_eq
    have h2 : gfMul (getSlot cur.regs cond) (gfSub gfOne cur.branchNz) = gfZero := by
      rw [gfOne_mul] at hmul_eq; exact hmul_eq
    have hpc_eq := eq_of_one_mul_sub_zero hpc'
    have hnext_pc_lt : (if getSlot st.regs cond = gfZero then targetPc else st.pc + 1) < prog.length := by
      by_cases hc : getSlot st.regs cond = gfZero <;> simp [hc, htgt, hkp1]
    have hnext_pc_eq : nxt.pc = gfOfNat (if getSlot st.regs cond = gfZero then targetPc else st.pc + 1) := by
      rw [hcur_regs] at h1 h2
      by_cases hc : getSlot st.regs cond = gfZero
      · simp only [hc, ↓reduceIte]
        rw [hc, gfZero_mul] at h1
        rw [hpc_eq, ← h1, gfZero_mul, gfSub_zero, gfOne_mul, gfZero_add]
      · simp only [hc, ↓reduceIte]
        rcases (gfMul_eq_zero_iff _ _).mp h2 with hbad | h1sub
        · exact False.elim (hc hbad)
        · have hnz1 : cur.branchNz = gfOne := ((gfSub_eq_zero_iff gfOne _).mp h1sub).symm
          rw [hpc_eq, hnz1, gfOne_mul, gfSub_self, gfZero_mul, gfAdd_zero]
    refine ⟨{ st with pc := if getSlot st.regs cond = gfZero then targetPc else st.pc + 1 }, rfl, ?_⟩
    refine ⟨hnext_pc_lt, hnext_pc_eq, ?_, ?_⟩
    · exact regs_eq_of_full_frame st.regs nxt.regs hnxt_rlen
        (fun r hr => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr (by simp)))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | jump targetPc =>
    rw [h_ins] at hins_trans hins_wf
    rcases hins_trans with ⟨hpc', hrframe, hmframe⟩
    refine ⟨{ st with pc := targetPc }, rfl, ?_⟩
    refine ⟨hins_wf, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_of_full_frame st.regs nxt.regs hnxt_rlen
        (fun r hr => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr (by simp)))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))
  | halt _ =>
    rw [h_ins] at hins_trans
    rcases hins_trans with ⟨hpc', hrframe, hmframe⟩
    refine ⟨st, rfl, ?_⟩
    refine ⟨hklt, eq_of_one_mul_sub_zero hpc', ?_, ?_⟩
    · exact regs_eq_of_full_frame st.regs nxt.regs hnxt_rlen
        (fun r hr => by rw [← hcur_regs]; exact eq_of_one_mul_sub_zero (hrframe r hr (by simp)))
    · exact regs_eq_of_full_frame st.mem nxt.mem hnxt_mlen
        (fun m hm => by rw [← hcur_mem]; exact eq_of_one_mul_sub_zero (hmframe m hm (by simp)))

/-- Multi-step inductive trace soundness helper. -/
private theorem airTrace_prefix_sound (prog : List ZkAirInstr)
    (initSt : ZkAirMachineState) (trace : List ZkAirRow)
    (hwf : progWellFormed prog initSt.regs.length initSt.mem.length)
    (hne : 0 < trace.length)
    (hinit : rowMatchesState prog.length initSt (trace[0]'hne))
    (hsels : ∀ i (hi : i < trace.length),
      airSelectorConstraints prog.length (trace[i]'hi) ∧
      (trace[i]'hi).regs.length = initSt.regs.length ∧
      (trace[i]'hi).mem.length = initSt.mem.length)
    (htrans : ∀ i (hi : i + 1 < trace.length),
      airTransitionValid prog initSt.regs.length initSt.mem.length
        (trace[i]'(Nat.lt_of_succ_lt hi)) (trace[i + 1]'hi)) :
    ∀ steps (hsteps : steps < trace.length),
      ∃ st, execSteps prog steps initSt = some st ∧
        st.regs.length = initSt.regs.length ∧
        st.mem.length = initSt.mem.length ∧
        rowMatchesState prog.length st (trace[steps]'hsteps) := by
  intro steps
  induction steps with
  | zero =>
    intro _
    exact ⟨initSt, rfl, rfl, rfl, hinit⟩
  | succ s ih =>
    intro hs1
    have hs : s < trace.length := Nat.lt_of_succ_lt hs1
    rcases ih hs with ⟨st, hexec_s, hrlen, hmlen, hmatch_s⟩
    have hwf_st : progWellFormed prog st.regs.length st.mem.length := by
      rw [hrlen, hmlen]; exact hwf
    have htr_st : airTransitionValid prog st.regs.length st.mem.length (trace[s]'hs) (trace[s + 1]'hs1) := by
      rw [hrlen, hmlen]; exact htrans s hs1
    rcases airStep_sound prog st (trace[s]'hs) (trace[s + 1]'hs1) hwf_st hmatch_s (hsels s hs).1 htr_st with
      ⟨st', hstep', hmatch'⟩
    have hexec' : execSteps prog (s + 1) initSt = some st' := by
      -- Prove `execSteps prog (s + 1) initSt = (execSteps prog s initSt).bind (stepExec prog)`
      have hbind : ∀ k init,
          execSteps prog (k + 1) init =
          match execSteps prog k init with
          | none => none
          | some mid => stepExec prog mid := by
        intro k
        induction k with
        | zero =>
          intro init
          simp only [execSteps]
          cases stepExec prog init <;> rfl
        | succ k' ihk =>
          intro init
          simp only [execSteps]
          cases stepExec prog init with
          | none => rfl
          | some mid => exact ihk mid
      rw [hbind s initSt, hexec_s]
      exact hstep'
    have hrlen' : st'.regs.length = initSt.regs.length := by
      rw [← hmatch'.2.2.1]; exact (hsels (s + 1) hs1).2.1
    have hmlen' : st'.mem.length = initSt.mem.length := by
      rw [← hmatch'.2.2.2]; exact (hsels (s + 1) hs1).2.2
    exact ⟨st', hexec', hrlen', hmlen', hmatch'⟩

/-- **AIR Soundness Theorem (`air_valid_implies_exec_matches`)**:
    ANY execution trace satisfying the Goldilocks AIR selector, initial/final `(regs, mem)`
    boundary, halting instruction binding (`prog[haltPc]? = some (.halt retSlot)`), and
    polynomial transition constraints computes the exact `.nssa` Goldilocks step-machine
    semantics, terminates at `haltPc`, and produces the exact claimed `outVal` and `finalMem`! -/
theorem air_valid_implies_exec_matches (prog : List ZkAirInstr)
    (initSt : ZkAirMachineState) (outVal : ZkGoldilocks) (finalMem : List ZkGoldilocks)
    (retSlot haltPc : Nat) (trace : List ZkAirRow)
    (hwf : progWellFormed prog initSt.regs.length initSt.mem.length)
    (hinit_pc : initSt.pc < prog.length)
    (hvalid : airTraceValid prog initSt outVal finalMem retSlot haltPc trace) :
    prog[haltPc]? = some (.halt retSlot) ∧
    ∃ finalSt,
      execSteps prog (trace.length - 1) initSt = some finalSt ∧
      finalSt.pc = haltPc ∧
      getSlot finalSt.regs retSlot = outVal ∧
      finalSt.mem = finalMem := by
  rcases hvalid with ⟨hhalt_instr, hne, hr0_pc, _, hr0_regs, hr0_mem, hsels, htrans, hlast_pc, hlast_out, hlast_mem⟩
  have hhalt_lt : haltPc < prog.length := by
    by_cases hlt : haltPc < prog.length
    · exact hlt
    · have hnone : prog[haltPc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      rw [hnone] at hhalt_instr
      cases hhalt_instr
  have hinit_match : rowMatchesState prog.length initSt (trace[0]'hne) :=
    ⟨hinit_pc, hr0_pc, hr0_regs, hr0_mem⟩
  have hlast_idx : trace.length - 1 < trace.length := Nat.sub_lt hne (by decide)
  rcases airTrace_prefix_sound prog initSt trace hwf hne hinit_match hsels htrans
      (trace.length - 1) hlast_idx with
    ⟨finalSt, hexec, _, _, hmatch_last⟩
  have hpc_eq : finalSt.pc = haltPc := by
    have heq_gf : gfOfNat finalSt.pc = gfOfNat haltPc := hmatch_last.2.1.symm.trans hlast_pc
    have hv := congrArg ZkGoldilocks.val heq_gf
    rw [gfOfNat_val_lt finalSt.pc (Nat.lt_trans hmatch_last.1 hwf.1),
        gfOfNat_val_lt haltPc (Nat.lt_trans hhalt_lt hwf.1)] at hv
    exact hv
  have hout_eq : getSlot finalSt.regs retSlot = outVal := by
    rw [← hmatch_last.2.2.1]; exact hlast_out
  have hmem_eq : finalSt.mem = finalMem := by
    rw [← hmatch_last.2.2.2]; exact hlast_mem
  exact ⟨hhalt_instr, finalSt, hexec, hpc_eq, hout_eq, hmem_eq⟩

-- ============================================================================
-- Section 7: Trace Generator & Completeness (`exec_implies_air_valid`)
-- ============================================================================

/-- Compute the auxiliary inverse & branch-nonzero witnesses for a concrete machine state. -/
def mkAirRow (prog : List ZkAirInstr) (step : Nat) (st : ZkAirMachineState) : ZkAirRow :=
  let (auxInv, branchNz) :=
    match prog[st.pc]? with
    | some (.eq _ lhs rhs) =>
      let d := gfSub (getSlot st.regs lhs) (getSlot st.regs rhs)
      (gfInv d, gfZero)
    | some (.ne _ lhs rhs) =>
      let d := gfSub (getSlot st.regs lhs) (getSlot st.regs rhs)
      (gfInv d, gfZero)
    | some (.jumpIfZero cond _) =>
      let c := getSlot st.regs cond
      if c = gfZero then (gfZero, gfZero) else (gfInv c, gfOne)
    | _ => (gfZero, gfZero)
  {
    pc := gfOfNat st.pc
    stepIdx := gfOfNat step
    auxInv := auxInv
    branchNz := branchNz
    regs := st.regs
    mem := st.mem
    sels := mkOneHotSels prog.length st.pc
  }

/-- Deterministically generate the `n + 1`-row AIR trace from `(prog, initSt, n)`. -/
def genAirTraceAux (prog : List ZkAirInstr) : Nat → Nat → ZkAirMachineState → List ZkAirRow
  | 0, step, st => [mkAirRow prog step st]
  | n + 1, step, st =>
    match stepExec prog st with
    | none => [mkAirRow prog step st]
    | some st' => mkAirRow prog step st :: genAirTraceAux prog n (step + 1) st'

def genAirTrace (prog : List ZkAirInstr) (initSt : ZkAirMachineState) (n : Nat) : List ZkAirRow :=
  genAirTraceAux prog n 0 initSt

private theorem airInstrTransition_zero_sel (numRegs memCells k : Nat) (ins : ZkAirInstr)
    (cur nxt : ZkAirRow) (h0 : getSlot cur.sels k = gfZero) :
    airInstrTransition numRegs memCells k ins cur nxt := by
  unfold airInstrTransition
  rw [h0]
  cases ins <;>
    simp only [gfZero_mul, airRegFrame, airMemFrame, and_self, implies_true]

private theorem gfSub_step_succ (step : Nat) :
    gfSub (gfSub (gfOfNat (step + 1)) (gfOfNat step)) gfOne = gfZero := by
  rw [gfSub_eq_zero_iff]
  apply ZkGoldilocks.ext
  change ((step + 1) % goldilocksP + (goldilocksP - step % goldilocksP)) % goldilocksP = 1
  have hlt : step % goldilocksP < goldilocksP := Nat.mod_lt step goldilocksP_pos
  have hmod : (step + 1) % goldilocksP = (step % goldilocksP + 1) % goldilocksP := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt goldilocksP_gt_one]
  rw [hmod, Nat.mod_add_mod]
  have hre : step % goldilocksP + 1 + (goldilocksP - step % goldilocksP) = 1 + goldilocksP := by omega
  rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt goldilocksP_gt_one]

/-- Single-step completeness: `mkAirRow` before and after `stepExec` satisfies `airTransitionValid`! -/
private theorem mkAirRow_step_valid (prog : List ZkAirInstr) (step : Nat)
    (st st' : ZkAirMachineState)
    (hwf : progWellFormed prog st.regs.length st.mem.length)
    (hpc : st.pc < prog.length)
    (hstep : stepExec prog st = some st') :
    st'.pc < prog.length ∧
    st'.regs.length = st.regs.length ∧
    st'.mem.length = st.mem.length ∧
    airTransitionValid prog st.regs.length st.mem.length
      (mkAirRow prog step st) (mkAirRow prog (step + 1) st') := by
  rcases hwf with ⟨_, hiwf⟩
  have hins_wf := hiwf st.pc hpc
  unfold stepExec at hstep
  rw [List.getElem?_eq_getElem hpc] at hstep
  have hsels_eq : ∀ k, k < prog.length →
      getSlot (mkAirRow prog step st).sels k = if k = st.pc then gfOne else gfZero :=
    fun k hk => getSlot_mkOneHotSels prog.length st.pc k hk
  -- Factor the common transition builder
  have build_trans :
      st'.pc < prog.length →
      st'.regs.length = st.regs.length →
      st'.mem.length = st.mem.length →
      airInstrTransition st.regs.length st.mem.length st.pc (prog[st.pc]'hpc)
        (mkAirRow prog step st) (mkAirRow prog (step + 1) st') →
      st'.pc < prog.length ∧ st'.regs.length = st.regs.length ∧ st'.mem.length = st.mem.length ∧
      airTransitionValid prog st.regs.length st.mem.length
        (mkAirRow prog step st) (mkAirRow prog (step + 1) st') := by
    intro hpc' hr' hm' hactive
    refine ⟨hpc', hr', hm', gfSub_step_succ step, hr', hm', ?_⟩
    intro k hk
    by_cases hkeq : k = st.pc
    · subst hkeq; exact hactive
    · apply airInstrTransition_zero_sel
      rw [hsels_eq k hk]; simp [hkeq]
  have hsel_self : getSlot (mkAirRow prog step st).sels st.pc = gfOne := by
    rw [hsels_eq st.pc hpc]; simp
  cases h_ins : prog[st.pc]'hpc with
  | setConst dst imm =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst imm hdst, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r imm hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | copy dst src =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | add dst lhs rhs =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | sub dst lhs rhs =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | mul dst lhs rhs =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | eq dst lhs rhs =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    have haux : (mkAirRow prog step st).auxInv = gfInv (gfSub (getSlot st.regs lhs) (getSlot st.regs rhs)) := by
      simp only [mkAirRow, List.getElem?_eq_getElem hpc, h_ins]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [haux]; simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfOne_mul]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte, gfSub_self, gfZero_mul]
      · simp only [heq, ↓reduceIte, gfSub_zero]
        have hdne : gfSub (getSlot st.regs lhs) (getSlot st.regs rhs) ≠ gfZero :=
          fun hz => heq ((gfSub_eq_zero_iff _ _).mp hz)
        rw [gfMul_inv _ hdne, gfSub_self]
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfOne_mul]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte, gfSub_self, gfZero_mul]
      · simp only [heq, ↓reduceIte, gfMul_zero]
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfOne_mul]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte, gfSub_self, gfMul_zero]
      · simp only [heq, ↓reduceIte, gfZero_mul]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | ne dst lhs rhs =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    have haux : (mkAirRow prog step st).auxInv = gfInv (gfSub (getSlot st.regs lhs) (getSlot st.regs rhs)) := by
      simp only [mkAirRow, List.getElem?_eq_getElem hpc, h_ins]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [haux]; simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfOne_mul]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte, gfSub_self, gfZero_mul]
      · simp only [heq, ↓reduceIte]
        have hdne : gfSub (getSlot st.regs lhs) (getSlot st.regs rhs) ≠ gfZero :=
          fun hz => heq ((gfSub_eq_zero_iff _ _).mp hz)
        rw [gfMul_inv _ hdne, gfSub_self]
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfOne_mul]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte, gfSub_self, gfZero_mul]
      · simp only [heq, ↓reduceIte, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfOne_mul]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte, gfZero_mul]
      · simp only [heq, ↓reduceIte, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | memLoad dst cell =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hdst, _, hkp1⟩
    apply build_trans hkp1 (setSlot_length ..) rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.regs dst _ hdst, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ hne
      have hne' : r ≠ dst := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.regs dst r _ hne', gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | memStore cell src =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨hcell, _, hkp1⟩
    apply build_trans hkp1 rfl (setSlot_length ..)
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mkAirRow, getSlot_setSlot_eq st.mem cell _ hcell, gfSub_self, gfMul_zero]
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro m _ hne
      have hne' : m ≠ cell := fun heq => hne (congrArg some heq.symm)
      simp only [mkAirRow, getSlot_setSlot_ne st.mem cell m _ hne', gfSub_self, gfMul_zero]
  | jumpIfZero cond targetPc =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    rcases hins_wf with ⟨_, htgt, hkp1⟩
    have hpc' : (if getSlot st.regs cond = gfZero then targetPc else st.pc + 1) < prog.length := by
      by_cases hc : getSlot st.regs cond = gfZero <;> simp [hc, htgt, hkp1]
    apply build_trans hpc' rfl rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    have haux_br :
        (mkAirRow prog step st).auxInv = (if getSlot st.regs cond = gfZero then gfZero else gfInv (getSlot st.regs cond)) ∧
        (mkAirRow prog step st).branchNz = (if getSlot st.regs cond = gfZero then gfZero else gfOne) := by
      simp only [mkAirRow, List.getElem?_eq_getElem hpc, h_ins]
      by_cases hc : getSlot st.regs cond = gfZero <;> simp [hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [haux_br.1, haux_br.2]; simp only [gfOne_mul]
      change gfSub (gfMul (getSlot st.regs cond) _) _ = gfZero
      by_cases hc : getSlot st.regs cond = gfZero
      · simp only [hc, ↓reduceIte, gfZero_mul, gfSub_self]
      · simp only [hc, ↓reduceIte, gfMul_inv _ hc, gfSub_self]
    · rw [haux_br.2]; simp only [gfOne_mul]
      change gfMul (getSlot st.regs cond) (gfSub gfOne _) = gfZero
      by_cases hc : getSlot st.regs cond = gfZero
      · simp only [hc, ↓reduceIte, gfZero_mul]
      · simp only [hc, ↓reduceIte, gfSub_self, gfMul_zero]
    · rw [haux_br.2]; simp only [gfOne_mul]
      by_cases hc : getSlot st.regs cond = gfZero
      · simp only [hc, ↓reduceIte, gfZero_mul]
      · simp only [hc, ↓reduceIte, gfSub_self, gfMul_zero]
    · rw [haux_br.2]; simp only [mkAirRow, gfOne_mul]
      by_cases hc : getSlot st.regs cond = gfZero
      · simp only [hc, ↓reduceIte, gfZero_mul, gfSub_zero, gfOne_mul, gfZero_add, gfSub_self]
      · simp only [hc, ↓reduceIte, gfOne_mul, gfSub_self, gfZero_mul, gfAdd_zero, gfSub_self]
    · intro r _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | jump targetPc =>
    rw [h_ins] at hstep hins_wf
    cases hstep
    apply build_trans hins_wf rfl rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_⟩
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
  | halt _ =>
    rw [h_ins] at hstep
    cases hstep
    apply build_trans hpc rfl rfl
    unfold airInstrTransition; rw [h_ins, hsel_self]
    refine ⟨?_, ?_, ?_⟩
    · simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro r _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]
    · intro m _ _; simp only [mkAirRow, gfSub_self, gfMul_zero]

private theorem genAirTraceAux_spec (prog : List ZkAirInstr) :
    ∀ n step st finalSt,
      progWellFormed prog st.regs.length st.mem.length →
      st.pc < prog.length →
      execSteps prog n st = some finalSt →
      let tr := genAirTraceAux prog n step st
      ∃ (hlen : tr.length = n + 1),
        (tr[0]'(by omega)) = mkAirRow prog step st ∧
        (tr[n]'(by omega)) = mkAirRow prog (step + n) finalSt ∧
        (∀ i (hi : i < tr.length),
          airSelectorConstraints prog.length (tr[i]'hi) ∧
          (tr[i]'hi).regs.length = st.regs.length ∧
          (tr[i]'hi).mem.length = st.mem.length) ∧
        (∀ i (hi : i + 1 < tr.length),
          airTransitionValid prog st.regs.length st.mem.length
            (tr[i]'(Nat.lt_of_succ_lt hi)) (tr[i + 1]'hi)) := by
  intro n
  induction n with
  | zero =>
    intro step st finalSt _ hpc hexec
    simp only [execSteps] at hexec
    cases hexec
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp [genAirTraceAux] at hi; omega
      subst hi0
      exact ⟨mkOneHotSels_valid prog.length st.pc hpc (mkAirRow prog step st) rfl rfl, rfl, rfl⟩
    · intro i hi
      simp [genAirTraceAux] at hi
  | succ n ih =>
    intro step st finalSt hwf hpc hexec
    simp only [execSteps] at hexec
    cases hstep : stepExec prog st with
    | none => rw [hstep] at hexec; cases hexec
    | some st' =>
      rw [hstep] at hexec
      rcases mkAirRow_step_valid prog step st st' hwf hpc hstep with
        ⟨hpc', hr', hm', htr0⟩
      have hwf' : progWellFormed prog st'.regs.length st'.mem.length := by
        rw [hr', hm']; exact hwf
      rcases ih (step + 1) st' finalSt hwf' hpc' hexec with
        ⟨hlen_tl, hhead_tl, hlast_tl, hsels_tl, htrans_tl⟩
      have hdef : genAirTraceAux prog (n + 1) step st =
          mkAirRow prog step st :: genAirTraceAux prog n (step + 1) st' := by
        simp [genAirTraceAux, hstep]
      have hlen : (genAirTraceAux prog (n + 1) step st).length = n + 2 := by
        rw [hdef, List.length_cons, hlen_tl]
      refine ⟨hlen, ?_, ?_, ?_, ?_⟩
      · simp only [hdef, List.getElem_cons_zero]
      · simp only [hdef, List.getElem_cons_succ]
        rw [hlast_tl]
        have : step + 1 + n = step + (n + 1) := by omega
        rw [this]
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero]
          exact ⟨mkOneHotSels_valid prog.length st.pc hpc (mkAirRow prog step st) rfl rfl, rfl, rfl⟩
        | succ i' =>
          simp only [hdef, List.getElem_cons_succ]
          have hi' : i' < (genAirTraceAux prog n (step + 1) st').length := by
            rw [hdef, List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
          have hs := hsels_tl i' hi'
          exact ⟨hs.1, hs.2.1.trans hr', hs.2.2.trans hm'⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [hhead_tl]
          exact htr0
        | succ i' =>
          simp only [hdef, List.getElem_cons_succ]
          have hi' : i' + 1 < (genAirTraceAux prog n (step + 1) st').length := by
            rw [hdef, List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
          have ht := htrans_tl i' hi'
          rw [hr', hm'] at ht
          exact ht

/-- **AIR Completeness Theorem (`exec_implies_air_valid`)**:
    Every well-formed `.nssa` step-machine execution producing `finalSt` in `n` steps at a valid
    `halt` instruction generates a valid AIR trace `genAirTrace prog initSt n` satisfying ALL
    selector, initial/final `(regs, mem)` boundary, and polynomial transition constraints! -/
theorem exec_implies_air_valid (prog : List ZkAirInstr)
    (initSt finalSt : ZkAirMachineState) (n retSlot haltPc : Nat)
    (hwf : progWellFormed prog initSt.regs.length initSt.mem.length)
    (hinit_pc : initSt.pc < prog.length)
    (hexec : execSteps prog n initSt = some finalSt)
    (hhalt : finalSt.pc = haltPc)
    (hhalt_instr : prog[haltPc]? = some (.halt retSlot)) :
    airTraceValid prog initSt (getSlot finalSt.regs retSlot) finalSt.mem retSlot haltPc
      (genAirTrace prog initSt n) := by
  unfold genAirTrace
  rcases genAirTraceAux_spec prog n 0 initSt finalSt hwf hinit_pc hexec with
    ⟨hlen, hhead, hlast, hsels, htrans⟩
  have hne : 0 < (genAirTraceAux prog n 0 initSt).length := by
    rw [hlen]; exact Nat.succ_pos n
  have hlast' :
      (genAirTraceAux prog n 0 initSt)[(genAirTraceAux prog n 0 initSt).length - 1]'(Nat.sub_lt hne (by decide)) =
      mkAirRow prog (0 + n) finalSt := by
    have hidx : (genAirTraceAux prog n 0 initSt).length - 1 = n := by
      rw [hlen]; simp
    have hcongr :
        (genAirTraceAux prog n 0 initSt)[(genAirTraceAux prog n 0 initSt).length - 1]'(Nat.sub_lt hne (by decide)) =
        (genAirTraceAux prog n 0 initSt)[n]'(by rw [hlen]; exact Nat.lt_succ_self n) := by
      simp only [hidx]
    rw [hcongr]
    exact hlast
  refine ⟨hhalt_instr, hne, ?_, ?_, ?_, ?_, hsels, htrans, ?_, ?_, ?_⟩
  · rw [hhead]; rfl
  · rw [hhead]; rfl
  · rw [hhead]; rfl
  · rw [hhead]; rfl
  · rw [hlast', ← hhalt]; rfl
  · rw [hlast']; rfl
  · rw [hlast']; rfl

-- ============================================================================
-- Section 7B: Exact `.nssa` (`mod 2^64`) <-> Goldilocks AIR Refinement
--             Under `GoldilocksExactNonWrapping` (`nssa_no_wrap_refines_zk_air`)
-- ============================================================================

/-- 64-bit unsigned machine word modulus `2^64`. -/
def u64Mod : Nat := 2 ^ 64

theorem goldilocksP_lt_u64Mod : goldilocksP < u64Mod := by decide

def u64Add (a b : Nat) : Nat := (a + b) % u64Mod
def u64Sub (a b : Nat) : Nat := (a + (u64Mod - b % u64Mod)) % u64Mod
def u64Mul (a b : Nat) : Nat := (a * b) % u64Mod

/-- Concrete 64-bit unsigned (`mod 2^64`) `.nssa` step-machine state. -/
structure NssaU64State where
  pc : Nat
  regs : List Nat
  mem : List Nat
  deriving DecidableEq

def getU64Slot (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

def setU64Slot (xs : List Nat) (i : Nat) (v : Nat) : List Nat :=
  xs.set i v

/-- Lift a canonical `ZkAirMachineState` (values `< goldilocksP < 2^64`) into `NssaU64State`. -/
def stateToU64 (st : ZkAirMachineState) : NssaU64State :=
  { pc := st.pc, regs := st.regs.map ZkGoldilocks.val, mem := st.mem.map ZkGoldilocks.val }

private theorem getU64Slot_map (xs : List ZkGoldilocks) (i : Nat) :
    getU64Slot (xs.map ZkGoldilocks.val) i = (getSlot xs i).val := by
  unfold getU64Slot getSlot
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some v => rfl

private theorem setU64Slot_map (xs : List ZkGoldilocks) (i : Nat) (v : ZkGoldilocks) :
    setU64Slot (xs.map ZkGoldilocks.val) i v.val = (setSlot xs i v).map ZkGoldilocks.val := by
  unfold setU64Slot setSlot
  rw [List.map_set]

/-- Single-step `.nssa` operational semantics under exact 64-bit wrapping arithmetic (`mod 2^64`). -/
def stepExecU64 (prog : List ZkAirInstr) (st : NssaU64State) : Option NssaU64State :=
  match prog[st.pc]? with
  | none => none
  | some ins =>
    match ins with
    | .setConst dst imm =>
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst imm.val }
    | .copy dst src =>
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst (getU64Slot st.regs src) }
    | .add dst lhs rhs =>
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst (u64Add (getU64Slot st.regs lhs) (getU64Slot st.regs rhs)) }
    | .sub dst lhs rhs =>
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst (u64Sub (getU64Slot st.regs lhs) (getU64Slot st.regs rhs)) }
    | .mul dst lhs rhs =>
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst (u64Mul (getU64Slot st.regs lhs) (getU64Slot st.regs rhs)) }
    | .eq dst lhs rhs =>
      let res := if getU64Slot st.regs lhs = getU64Slot st.regs rhs then 1 else 0
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst res }
    | .ne dst lhs rhs =>
      let res := if getU64Slot st.regs lhs = getU64Slot st.regs rhs then 0 else 1
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst res }
    | .memLoad dst cell =>
      some { st with pc := st.pc + 1, regs := setU64Slot st.regs dst (getU64Slot st.mem cell) }
    | .memStore cell src =>
      some { st with pc := st.pc + 1, mem := setU64Slot st.mem cell (getU64Slot st.regs src) }
    | .jumpIfZero cond targetPc =>
      let nextPc := if getU64Slot st.regs cond = 0 then targetPc else st.pc + 1
      some { st with pc := nextPc }
    | .jump targetPc =>
      some { st with pc := targetPc }
    | .halt _ =>
      some st

/-- Multi-step `.nssa` (`mod 2^64`) operational semantics. -/
def execStepsU64 (prog : List ZkAirInstr) : Nat → NssaU64State → Option NssaU64State
  | 0, st => some st
  | n + 1, st =>
    match stepExecU64 prog st with
    | none => none
    | some st' => execStepsU64 prog n st'

/-- Non-wrapping Goldilocks arithmetic domain precondition on a single step
    (1:1 with `AirArithmeticDomain::GoldilocksExactNonWrapping` in `zk_air_emit.rs`). -/
def stepNoWrap (prog : List ZkAirInstr) (st : ZkAirMachineState) : Prop :=
  match prog[st.pc]? with
  | some (.add _ lhs rhs) => (getSlot st.regs lhs).val + (getSlot st.regs rhs).val < goldilocksP
  | some (.sub _ lhs rhs) => (getSlot st.regs rhs).val ≤ (getSlot st.regs lhs).val
  | some (.mul _ lhs rhs) => (getSlot st.regs lhs).val * (getSlot st.regs rhs).val < goldilocksP
  | _ => True

/-- Multi-step non-wrapping domain predicate across `n` transitions starting from `initSt`. -/
def execNoWrap (prog : List ZkAirInstr) : Nat → ZkAirMachineState → Prop
  | 0, _ => True
  | n + 1, st =>
    stepNoWrap prog st ∧
    match stepExec prog st with
    | none => True
    | some st' => execNoWrap prog n st'

private theorem u64Add_eq_gfAdd_no_wrap (a b : ZkGoldilocks)
    (h : a.val + b.val < goldilocksP) :
    u64Add a.val b.val = (gfAdd a b).val := by
  change (a.val + b.val) % u64Mod = (a.val + b.val) % goldilocksP
  have hlt64 : a.val + b.val < u64Mod := Nat.lt_trans h goldilocksP_lt_u64Mod
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt h]

private theorem u64Sub_eq_gfSub_no_wrap (a b : ZkGoldilocks)
    (h : b.val ≤ a.val) :
    u64Sub a.val b.val = (gfSub a b).val := by
  change (a.val + (u64Mod - b.val % u64Mod)) % u64Mod = (a.val + (goldilocksP - b.val)) % goldilocksP
  have hb64 : b.val < u64Mod := Nat.lt_trans b.lt_p goldilocksP_lt_u64Mod
  have ha64 : a.val < u64Mod := Nat.lt_trans a.lt_p goldilocksP_lt_u64Mod
  have hdiff_p : a.val - b.val < goldilocksP := by have := a.lt_p; omega
  have hdiff_64 : a.val - b.val < u64Mod := Nat.lt_trans hdiff_p goldilocksP_lt_u64Mod
  rw [Nat.mod_eq_of_lt hb64]
  have heq64 : a.val + (u64Mod - b.val) = (a.val - b.val) + u64Mod := by omega
  have heqp : a.val + (goldilocksP - b.val) = (a.val - b.val) + goldilocksP := by have := b.lt_p; omega
  rw [heq64, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_64,
      heqp, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_p]

private theorem u64Mul_eq_gfMul_no_wrap (a b : ZkGoldilocks)
    (h : a.val * b.val < goldilocksP) :
    u64Mul a.val b.val = (gfMul a b).val := by
  change (a.val * b.val) % u64Mod = (a.val * b.val) % goldilocksP
  have hlt64 : a.val * b.val < u64Mod := Nat.lt_trans h goldilocksP_lt_u64Mod
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt h]

/-- Single-step refinement: under `stepNoWrap`, `stepExecU64` (`mod 2^64`) agrees 100% with
    `stepExec` (`mod goldilocksP`). -/
theorem stepExec_no_wrap_eq_u64 (prog : List ZkAirInstr) (st st' : ZkAirMachineState)
    (hnw : stepNoWrap prog st) (hstep : stepExec prog st = some st') :
    stepExecU64 prog (stateToU64 st) = some (stateToU64 st') := by
  unfold stepExec at hstep
  unfold stepExecU64 stateToU64
  unfold stepNoWrap at hnw
  cases hget : prog[st.pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some ins =>
    rw [hget] at hstep hnw
    cases ins with
    | setConst dst imm =>
      cases hstep
      simp only [setU64Slot_map]
    | copy dst src =>
      cases hstep
      simp only [getU64Slot_map, setU64Slot_map]
    | add dst lhs rhs =>
      cases hstep
      simp only [getU64Slot_map, u64Add_eq_gfAdd_no_wrap _ _ hnw, setU64Slot_map]
    | sub dst lhs rhs =>
      cases hstep
      simp only [getU64Slot_map, u64Sub_eq_gfSub_no_wrap _ _ hnw, setU64Slot_map]
    | mul dst lhs rhs =>
      cases hstep
      simp only [getU64Slot_map, u64Mul_eq_gfMul_no_wrap _ _ hnw, setU64Slot_map]
    | eq dst lhs rhs =>
      cases hstep
      simp only [getU64Slot_map]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte]
        have h1 : (1 : Nat) = gfOne.val := rfl
        rw [h1, setU64Slot_map]
      · have hv : (getSlot st.regs lhs).val ≠ (getSlot st.regs rhs).val :=
          fun h => heq (ZkGoldilocks.ext h)
        simp only [heq, hv, ↓reduceIte]
        have h0 : (0 : Nat) = gfZero.val := rfl
        rw [h0, setU64Slot_map]
    | ne dst lhs rhs =>
      cases hstep
      simp only [getU64Slot_map]
      by_cases heq : getSlot st.regs lhs = getSlot st.regs rhs
      · simp only [heq, ↓reduceIte]
        have h0 : (0 : Nat) = gfZero.val := rfl
        rw [h0, setU64Slot_map]
      · have hv : (getSlot st.regs lhs).val ≠ (getSlot st.regs rhs).val :=
          fun h => heq (ZkGoldilocks.ext h)
        simp only [heq, hv, ↓reduceIte]
        have h1 : (1 : Nat) = gfOne.val := rfl
        rw [h1, setU64Slot_map]
    | memLoad dst cell =>
      cases hstep
      simp only [getU64Slot_map, setU64Slot_map]
    | memStore cell src =>
      cases hstep
      simp only [getU64Slot_map, setU64Slot_map]
    | jumpIfZero cond targetPc =>
      cases hstep
      simp only [getU64Slot_map]
      by_cases hc : getSlot st.regs cond = gfZero
      · simp only [hc, gfZero, ↓reduceIte]
      · have hv : (getSlot st.regs cond).val ≠ 0 := fun h => hc (ZkGoldilocks.ext h)
        simp only [hv, hc, ↓reduceIte]
    | jump targetPc =>
      cases hstep; rfl
    | halt _ =>
      cases hstep; rfl

/-- Multi-step refinement: under `execNoWrap`, `execStepsU64` (`mod 2^64`) agrees 100% with
    `execSteps` (`mod goldilocksP`). -/
theorem execSteps_no_wrap_eq_u64 (prog : List ZkAirInstr) :
    ∀ n st finalSt,
      execNoWrap prog n st →
      execSteps prog n st = some finalSt →
      execStepsU64 prog n (stateToU64 st) = some (stateToU64 finalSt) := by
  intro n
  induction n with
  | zero =>
    intro st finalSt _ hexec
    simp only [execSteps] at hexec
    cases hexec
    rfl
  | succ n ih =>
    intro st finalSt hnw hexec
    simp only [execNoWrap] at hnw
    simp only [execSteps] at hexec
    cases hstep : stepExec prog st with
    | none => rw [hstep] at hexec; cases hexec
    | some mid =>
      rw [hstep] at hexec hnw
      have hstep64 := stepExec_no_wrap_eq_u64 prog st mid hnw.1 hstep
      simp only [execStepsU64, hstep64]
      exact ih mid finalSt hnw.2 hexec

/-- **Honest End-to-End Algebraic Row-AIR + Non-Wrapping `.nssa` Refinement Theorem
    (`nssa_no_wrap_refines_zk_air`)**:
    For ANY finite AIR trace satisfying `airTraceValid` (including `finalMem` and
    `prog[haltPc]? = some (.halt retSlot)`) on a well-formed program whose execution stays within
    the `GoldilocksExactNonWrapping` domain (`execNoWrap`), the exact 64-bit unsigned `.nssa`
    semantics (`execStepsU64`, `mod 2^64`) halts at `haltPc` with the EXACT same output value
    `outVal.val` and final memory `finalMem.map ZkGoldilocks.val`.

    Explicit boundary: FRI low-degree testing, Merkle commitments, and Fiat-Shamir challenges
    in `zk_air_emit.rs` are outside this algebraic row-AIR theorem. -/
theorem nssa_no_wrap_refines_zk_air (prog : List ZkAirInstr)
    (initSt : ZkAirMachineState) (outVal : ZkGoldilocks) (finalMem : List ZkGoldilocks)
    (retSlot haltPc : Nat) (trace : List ZkAirRow)
    (hwf : progWellFormed prog initSt.regs.length initSt.mem.length)
    (hinit_pc : initSt.pc < prog.length)
    (hvalid : airTraceValid prog initSt outVal finalMem retSlot haltPc trace)
    (hnw : execNoWrap prog (trace.length - 1) initSt) :
    prog[haltPc]? = some (.halt retSlot) ∧
    ∃ finalSt,
      execSteps prog (trace.length - 1) initSt = some finalSt ∧
      execStepsU64 prog (trace.length - 1) (stateToU64 initSt) = some (stateToU64 finalSt) ∧
      finalSt.pc = haltPc ∧
      getU64Slot (stateToU64 finalSt).regs retSlot = outVal.val ∧
      (stateToU64 finalSt).mem = finalMem.map ZkGoldilocks.val := by
  rcases air_valid_implies_exec_matches prog initSt outVal finalMem retSlot haltPc trace
      hwf hinit_pc hvalid with ⟨hhalt_instr, finalSt, hexec, hpc, hout, hmem⟩
  have hexec64 := execSteps_no_wrap_eq_u64 prog (trace.length - 1) initSt finalSt hnw hexec
  refine ⟨hhalt_instr, finalSt, hexec, hexec64, hpc, ?_, ?_⟩
  · simp only [stateToU64, getU64Slot_map, hout]
  · simp only [stateToU64, hmem]

-- ============================================================================
-- Section 8: Constructive Fail-Closed Negative Counterexamples
-- ============================================================================

/-- Concrete 3-instruction test program:
      PC 0: r0 := 3
      PC 1: r1 := r0 + r2   (with initial r2 = 4 => r1 = 7)
      PC 2: halt r1 -/
def sampleProg : List ZkAirInstr :=
  [ .setConst 0 (gfOfNat 3),
    .add 1 0 2,
    .halt 1 ]

def sampleInitSt : ZkAirMachineState :=
  { pc := 0, regs := [gfZero, gfZero, gfOfNat 4], mem := [] }

theorem sampleProg_wf : progWellFormed sampleProg 3 0 := by
  refine ⟨by decide, ?_⟩
  intro k hk
  match k with
  | 0 => simp [sampleProg, instrWellFormed]
  | 1 => simp [sampleProg, instrWellFormed]
  | 2 => simp [sampleProg, instrWellFormed]
  | k + 3 => simp [sampleProg] at hk; omega

/-- Positive check: honest 2-step execution produces `outVal = 7`, `finalMem = []`, and passes `airTraceValid`. -/
theorem sampleProg_honest_valid :
    airTraceValid sampleProg sampleInitSt (gfOfNat 7) [] 1 2
      (genAirTrace sampleProg sampleInitSt 2) := by
  have hexec : execSteps sampleProg 2 sampleInitSt =
      some { pc := 2, regs := [gfOfNat 3, gfOfNat 7, gfOfNat 4], mem := [] } := by
    rfl
  exact exec_implies_air_valid sampleProg sampleInitSt
    { pc := 2, regs := [gfOfNat 3, gfOfNat 7, gfOfNat 4], mem := [] }
    2 1 2 sampleProg_wf (by decide) hexec rfl rfl

/-- Negative Counterexample #1 (**Forged Output Rejected**):
    NO trace whatsoever (adversarial or otherwise) can satisfy `airTraceValid` for
    `sampleProg` with a forged output `8 ≠ 7` when halting in 2 steps! -/
theorem neg_forged_output_rejected (trace : List ZkAirRow) (hlen : trace.length = 3) :
    ¬ airTraceValid sampleProg sampleInitSt (gfOfNat 8) [] 1 2 trace := by
  intro hvalid
  rcases air_valid_implies_exec_matches sampleProg sampleInitSt (gfOfNat 8) [] 1 2 trace
      sampleProg_wf (by decide) hvalid with
    ⟨_, finalSt, hexec, _, hout, _⟩
  rw [hlen] at hexec
  have hexec_true : execSteps sampleProg 2 sampleInitSt =
      some { pc := 2, regs := [gfOfNat 3, gfOfNat 7, gfOfNat 4], mem := [] } := rfl
  rw [hexec_true] at hexec
  cases hexec
  have hv : (7 : Nat) = 8 := congrArg ZkGoldilocks.val hout
  omega

/-- Negative Counterexample #2 (**Skipped Step Rejected**):
    A trace that skips instruction PC 1 (`r1 := r0 + r2`) by jumping directly from PC 0 to PC 2
    fails closed (`¬ airTraceValid`)! -/
def skippedStepTrace : List ZkAirRow :=
  [ mkAirRow sampleProg 0 sampleInitSt,
    mkAirRow sampleProg 1 { pc := 2, regs := [gfOfNat 3, gfOfNat 7, gfOfNat 4], mem := [] } ]

theorem neg_skipped_step_rejected :
    ¬ airTraceValid sampleProg sampleInitSt (gfOfNat 7) [] 1 2 skippedStepTrace := by
  intro hvalid
  rcases air_valid_implies_exec_matches sampleProg sampleInitSt (gfOfNat 7) [] 1 2 skippedStepTrace
      sampleProg_wf (by decide) hvalid with
    ⟨_, finalSt, hexec, hpc, _, _⟩
  have hexec1 : execSteps sampleProg 1 sampleInitSt =
      some { pc := 1, regs := [gfOfNat 3, gfZero, gfOfNat 4], mem := [] } := rfl
  change execSteps sampleProg 1 sampleInitSt = some finalSt at hexec
  rw [hexec1] at hexec
  cases hexec
  have h12 : (1 : Nat) = 2 := hpc
  omega

/-- Negative Counterexample #3 (**Corrupted State Transition Rejected**):
    Corrupting the transition result of `add 1 0 2` from `7` to `99` violates
    `airTransitionValid` and fails closed! -/
def corruptedRow1 : ZkAirRow :=
  mkAirRow sampleProg 1 { pc := 1, regs := [gfOfNat 3, gfZero, gfOfNat 4], mem := [] }

def corruptedRow2 : ZkAirRow :=
  mkAirRow sampleProg 2 { pc := 2, regs := [gfOfNat 3, gfOfNat 99, gfOfNat 4], mem := [] }

theorem neg_corrupted_state_transition_rejected :
    ¬ airTransitionValid sampleProg 3 0 corruptedRow1 corruptedRow2 := by
  intro htr
  rcases htr with ⟨_, _, _, hall⟩
  have h1 := hall 1 (by decide)
  unfold airInstrTransition at h1
  rcases h1 with ⟨hval, _, _, _⟩
  have hv : ((1 * ((99 + (goldilocksP - 7)) % goldilocksP)) % goldilocksP) = 0 :=
    congrArg ZkGoldilocks.val hval
  revert hv
  decide

/-- Negative Counterexample #4 (**Forged `finalMem` Rejected**):
    Claiming a forged non-empty `finalMem = [gfOne]` for `sampleProg` (whose true final memory is `[]`)
    is rejected for ALL traces! -/
theorem neg_forged_final_mem_rejected (trace : List ZkAirRow) (hlen : trace.length = 3) :
    ¬ airTraceValid sampleProg sampleInitSt (gfOfNat 7) [gfOne] 1 2 trace := by
  intro hvalid
  rcases air_valid_implies_exec_matches sampleProg sampleInitSt (gfOfNat 7) [gfOne] 1 2 trace
      sampleProg_wf (by decide) hvalid with
    ⟨_, finalSt, hexec, _, _, hmem⟩
  rw [hlen] at hexec
  have hexec_true : execSteps sampleProg 2 sampleInitSt =
      some { pc := 2, regs := [gfOfNat 3, gfOfNat 7, gfOfNat 4], mem := [] } := rfl
  rw [hexec_true] at hexec
  cases hexec
  cases hmem

/-- Negative Counterexample #5 (**Non-Halt `haltPc` Rejected**):
    Claiming PC 1 (`add 1 0 2`, NOT `.halt 1`) as `haltPc` is rejected for ALL traces! -/
theorem neg_non_halt_pc_rejected (trace : List ZkAirRow) :
    ¬ airTraceValid sampleProg sampleInitSt (gfOfNat 7) [] 1 1 trace := by
  intro hvalid
  have h := hvalid.1
  simp [sampleProg] at h

/-- Negative Counterexample #6 (**Why `stepNoWrap` is Essential — `sub 0 1` & `mul 2^32 2^32` Diverge**):
    Without `GoldilocksExactNonWrapping`, `u64Sub 0 1 ≠ (gfSub 0 1).val` and
    `u64Mul (2^32) (2^32) ≠ (gfMul (2^32) (2^32)).val`. -/
theorem neg_wrap_sub_and_mul_diverge :
    u64Sub 0 1 ≠ (gfSub gfZero gfOne).val ∧
    u64Mul (2 ^ 32) (2 ^ 32) ≠ (gfMul (gfOfNat (2 ^ 32)) (gfOfNat (2 ^ 32))).val := by
  constructor <;> decide

-- ============================================================================
-- Section 9: Quadratic Extension Field `Fp2 = Fp[u] / (u^2 - 7)`
-- ============================================================================

def gfSeven : ZkGoldilocks := gfOfNat 7

theorem gfSeven_val : gfSeven.val = 7 := rfl

theorem gfSeven_ne_zero : gfSeven ≠ gfZero := by
  intro h
  have : (7 : Nat) = 0 := congrArg ZkGoldilocks.val h
  omega

/-- Euler's criterion witness: `7^((p - 1) / 2) ≡ p - 1 (mod p)`. -/
theorem gfPow_seven_half_eq_neg_one :
    gfPow64 gfSeven ((goldilocksP - 1) / 2) = gfOfNat (goldilocksP - 1) := by
  apply ZkGoldilocks.ext
  rfl

private theorem gfPow64_val_eq (a : ZkGoldilocks) (e : Nat) (he : e < 2 ^ 64) :
    (gfPow64 a e).val = a.val ^ e % goldilocksP := by
  change (modPow64 a.val e goldilocksP) % goldilocksP = a.val ^ e % goldilocksP
  rw [modPow64_eq a.val e goldilocksP he, Nat.mod_mod]

/-- **Irreducibility of `u^2 - 7` over `F_p`**: `7` is a quadratic non-residue modulo `goldilocksP`,
    so no `x : ZkGoldilocks` satisfies `x * x = 7`. -/
theorem seven_is_qnr : ∀ x : ZkGoldilocks, gfMul x x ≠ gfSeven := by
  intro x hsq
  have hx_ne : x ≠ gfZero := by
    intro hx0
    subst hx0
    rw [gfZero_mul] at hsq
    exact gfSeven_ne_zero hsq.symm
  have hflt := gfPow_p_sub_one x hx_ne
  have hflt_v : x.val ^ (goldilocksP - 1) % goldilocksP = 1 := by
    have hv := congrArg ZkGoldilocks.val hflt
    rw [gfPow64_val_eq x (goldilocksP - 1) goldilocks_pm1_lt64] at hv
    exact hv
  have h7_v : 7 ^ ((goldilocksP - 1) / 2) % goldilocksP = goldilocksP - 1 := by
    have hv := congrArg ZkGoldilocks.val gfPow_seven_half_eq_neg_one
    rw [gfPow64_val_eq gfSeven ((goldilocksP - 1) / 2) (by decide), gfSeven_val,
        gfOfNat_val_lt (goldilocksP - 1) (by unfold goldilocksP; omega)] at hv
    exact hv
  have hsq_v : (x.val * x.val) % goldilocksP = 7 := congrArg ZkGoldilocks.val hsq
  have hpow_eq : x.val ^ (goldilocksP - 1) % goldilocksP = 7 ^ ((goldilocksP - 1) / 2) % goldilocksP := by
    have hsplit : goldilocksP - 1 = 2 * ((goldilocksP - 1) / 2) := by decide
    conv => lhs; rw [hsplit, Nat.pow_mul, Nat.pow_two, Nat.pow_mod, hsq_v]
  rw [hflt_v, h7_v] at hpow_eq
  unfold goldilocksP at hpow_eq
  omega

private theorem gfSub_add_cancel (a b : ZkGoldilocks) : gfAdd (gfSub a b) b = a := by
  apply ZkGoldilocks.ext
  change ((a.val + (goldilocksP - b.val)) % goldilocksP + b.val) % goldilocksP = a.val
  rw [Nat.mod_add_mod]
  have hb := b.lt_p
  have hre : a.val + (goldilocksP - b.val) + b.val = a.val + goldilocksP := by omega
  rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt a.lt_p]

private theorem gfSub_eq_add_neg (a b : ZkGoldilocks) : gfSub a b = gfAdd a (gfNeg b) := by
  apply ZkGoldilocks.ext
  change (a.val + (goldilocksP - b.val)) % goldilocksP =
         (a.val + (goldilocksP - b.val) % goldilocksP) % goldilocksP
  rw [Nat.add_mod_mod]

private theorem gfMul_neg (a b : ZkGoldilocks) : gfMul a (gfNeg b) = gfNeg (gfMul a b) := by
  have h0 : gfAdd (gfMul a b) (gfMul a (gfNeg b)) = gfZero := by
    rw [← gfLeft_distrib, gfAdd_neg, gfMul_zero]
  have h1 : gfAdd (gfNeg (gfMul a b)) (gfAdd (gfMul a b) (gfMul a (gfNeg b))) =
      gfAdd (gfNeg (gfMul a b)) gfZero := congrArg (gfAdd (gfNeg (gfMul a b))) h0
  rw [← gfAdd_assoc, gfAdd_comm (gfNeg (gfMul a b)) (gfMul a b), gfAdd_neg, gfZero_add, gfAdd_zero] at h1
  exact h1

private theorem gfRight_distrib (a b c : ZkGoldilocks) :
    gfMul (gfAdd a b) c = gfAdd (gfMul a c) (gfMul b c) := by
  rw [gfMul_comm, gfLeft_distrib, gfMul_comm c a, gfMul_comm c b]

/-- Canonical element of the quadratic extension field `Fp2 = Fp[u] / (u^2 - 7)`. -/
structure ZkFp2 where
  c0 : ZkGoldilocks
  c1 : ZkGoldilocks
  deriving DecidableEq

theorem ZkFp2.ext {a b : ZkFp2} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; simp only at h0 h1; subst h0; subst h1; rfl

def fp2Zero : ZkFp2 := ⟨gfZero, gfZero⟩
def fp2One  : ZkFp2 := ⟨gfOne, gfZero⟩
def fp2OfBase (a : ZkGoldilocks) : ZkFp2 := ⟨a, gfZero⟩

def fp2Add (a b : ZkFp2) : ZkFp2 :=
  ⟨gfAdd a.c0 b.c0, gfAdd a.c1 b.c1⟩

def fp2Neg (a : ZkFp2) : ZkFp2 :=
  ⟨gfNeg a.c0, gfNeg a.c1⟩

def fp2Sub (a b : ZkFp2) : ZkFp2 :=
  ⟨gfSub a.c0 b.c0, gfSub a.c1 b.c1⟩

def fp2Mul (a b : ZkFp2) : ZkFp2 :=
  ⟨gfAdd (gfMul a.c0 b.c0) (gfMul gfSeven (gfMul a.c1 b.c1)),
   gfAdd (gfMul a.c0 b.c1) (gfMul a.c1 b.c0)⟩

def fp2Norm (a : ZkFp2) : ZkGoldilocks :=
  gfSub (gfMul a.c0 a.c0) (gfMul gfSeven (gfMul a.c1 a.c1))

def fp2Inv (a : ZkFp2) : ZkFp2 :=
  if a = fp2Zero then fp2Zero
  else
    let invN := gfInv (fp2Norm a)
    ⟨gfMul a.c0 invN, gfMul (gfNeg a.c1) invN⟩

theorem fp2One_ne_zero : fp2One ≠ fp2Zero := by
  intro h
  exact gfOne_ne_zero (congrArg ZkFp2.c0 h)

theorem fp2Add_comm (a b : ZkFp2) : fp2Add a b = fp2Add b a := by
  apply ZkFp2.ext <;> exact gfAdd_comm ..

theorem fp2Add_assoc (a b c : ZkFp2) : fp2Add (fp2Add a b) c = fp2Add a (fp2Add b c) := by
  apply ZkFp2.ext <;> exact gfAdd_assoc ..

theorem fp2Add_zero (a : ZkFp2) : fp2Add a fp2Zero = a := by
  apply ZkFp2.ext <;> exact gfAdd_zero ..

theorem fp2Zero_add (a : ZkFp2) : fp2Add fp2Zero a = a := by
  rw [fp2Add_comm, fp2Add_zero]

theorem fp2Sub_self (a : ZkFp2) : fp2Sub a a = fp2Zero := by
  apply ZkFp2.ext <;> exact gfSub_self ..

theorem fp2Sub_eq_zero_iff (a b : ZkFp2) : fp2Sub a b = fp2Zero ↔ a = b := by
  constructor
  · intro h
    apply ZkFp2.ext
    · exact (gfSub_eq_zero_iff _ _).mp (congrArg ZkFp2.c0 h)
    · exact (gfSub_eq_zero_iff _ _).mp (congrArg ZkFp2.c1 h)
  · intro h; subst h; exact fp2Sub_self a

theorem fp2Add_sub_cancel (a b : ZkFp2) : fp2Add (fp2Sub a b) b = a := by
  apply ZkFp2.ext <;> exact gfSub_add_cancel ..

theorem fp2Mul_comm (a b : ZkFp2) : fp2Mul a b = fp2Mul b a := by
  apply ZkFp2.ext
  · simp only [fp2Mul, gfMul_comm]
  · simp only [fp2Mul, gfMul_comm, gfAdd_comm]

theorem fp2Mul_one (a : ZkFp2) : fp2Mul a fp2One = a := by
  apply ZkFp2.ext
  · simp only [fp2Mul, fp2One, gfMul_one, gfMul_zero, gfAdd_zero]
  · simp only [fp2Mul, fp2One, gfMul_zero, gfMul_one, gfZero_add]

theorem fp2One_mul (a : ZkFp2) : fp2Mul fp2One a = a := by
  rw [fp2Mul_comm, fp2Mul_one]

theorem fp2Mul_zero (a : ZkFp2) : fp2Mul a fp2Zero = fp2Zero := by
  apply ZkFp2.ext <;> simp only [fp2Mul, fp2Zero, gfMul_zero, gfAdd_zero]

theorem fp2Zero_mul (a : ZkFp2) : fp2Mul fp2Zero a = fp2Zero := by
  rw [fp2Mul_comm, fp2Mul_zero]

theorem fp2Mul_assoc (a b c : ZkFp2) : fp2Mul (fp2Mul a b) c = fp2Mul a (fp2Mul b c) := by
  apply ZkFp2.ext
  · change gfAdd (gfMul (gfAdd (gfMul a.c0 b.c0) (gfMul gfSeven (gfMul a.c1 b.c1))) c.c0)
                 (gfMul gfSeven (gfMul (gfAdd (gfMul a.c0 b.c1) (gfMul a.c1 b.c0)) c.c1)) =
           gfAdd (gfMul a.c0 (gfAdd (gfMul b.c0 c.c0) (gfMul gfSeven (gfMul b.c1 c.c1))))
                 (gfMul gfSeven (gfMul a.c1 (gfAdd (gfMul b.c0 c.c1) (gfMul b.c1 c.c0))))
    simp only [gfRight_distrib, gfLeft_distrib, gfMul_assoc]
    have h2 : gfMul gfSeven (gfMul a.c0 (gfMul b.c1 c.c1)) =
              gfMul a.c0 (gfMul gfSeven (gfMul b.c1 c.c1)) := by
      rw [← gfMul_assoc, gfMul_comm gfSeven a.c0, gfMul_assoc]
    rw [h2]
    rw [gfAdd_assoc, gfAdd_assoc]
    congr 1
    rw [← gfAdd_assoc, gfAdd_comm (gfMul gfSeven (gfMul a.c1 (gfMul b.c1 c.c0))), gfAdd_assoc]
    congr 1
    exact gfAdd_comm ..
  · change gfAdd (gfMul (gfAdd (gfMul a.c0 b.c0) (gfMul gfSeven (gfMul a.c1 b.c1))) c.c1)
                 (gfMul (gfAdd (gfMul a.c0 b.c1) (gfMul a.c1 b.c0)) c.c0) =
           gfAdd (gfMul a.c0 (gfAdd (gfMul b.c0 c.c1) (gfMul b.c1 c.c0)))
                 (gfMul a.c1 (gfAdd (gfMul b.c0 c.c0) (gfMul gfSeven (gfMul b.c1 c.c1))))
    simp only [gfRight_distrib, gfLeft_distrib, gfMul_assoc]
    have h1 : gfMul gfSeven (gfMul a.c1 (gfMul b.c1 c.c1)) =
              gfMul a.c1 (gfMul gfSeven (gfMul b.c1 c.c1)) := by
      rw [← gfMul_assoc, gfMul_comm gfSeven a.c1, gfMul_assoc]
    rw [h1, gfAdd_assoc, gfAdd_assoc]
    congr 1
    rw [← gfAdd_assoc, gfAdd_comm (gfMul a.c1 (gfMul gfSeven (gfMul b.c1 c.c1))), gfAdd_assoc]
    congr 1
    exact gfAdd_comm ..

theorem fp2Left_distrib (a b c : ZkFp2) :
    fp2Mul a (fp2Add b c) = fp2Add (fp2Mul a b) (fp2Mul a c) := by
  apply ZkFp2.ext
  · change gfAdd (gfMul a.c0 (gfAdd b.c0 c.c0)) (gfMul gfSeven (gfMul a.c1 (gfAdd b.c1 c.c1))) =
           gfAdd (gfAdd (gfMul a.c0 b.c0) (gfMul gfSeven (gfMul a.c1 b.c1)))
                 (gfAdd (gfMul a.c0 c.c0) (gfMul gfSeven (gfMul a.c1 c.c1)))
    simp only [gfLeft_distrib]
    rw [gfAdd_assoc, gfAdd_assoc]
    congr 1
    rw [← gfAdd_assoc, gfAdd_comm (gfMul a.c0 c.c0), gfAdd_assoc]
  · change gfAdd (gfMul a.c0 (gfAdd b.c1 c.c1)) (gfMul a.c1 (gfAdd b.c0 c.c0)) =
           gfAdd (gfAdd (gfMul a.c0 b.c1) (gfMul a.c1 b.c0))
                 (gfAdd (gfMul a.c0 c.c1) (gfMul a.c1 c.c0))
    simp only [gfLeft_distrib]
    rw [gfAdd_assoc, gfAdd_assoc]
    congr 1
    rw [← gfAdd_assoc, gfAdd_comm (gfMul a.c0 c.c1), gfAdd_assoc]

theorem fp2Right_distrib (a b c : ZkFp2) :
    fp2Mul (fp2Add a b) c = fp2Add (fp2Mul a c) (fp2Mul b c) := by
  rw [fp2Mul_comm, fp2Left_distrib, fp2Mul_comm c a, fp2Mul_comm c b]

/-- Norm of `a ∈ Fp2` vanishes iff `a = 0` (immediate consequence of `seven_is_qnr`). -/
theorem fp2Norm_eq_zero_iff (a : ZkFp2) : fp2Norm a = gfZero ↔ a = fp2Zero := by
  constructor
  · intro hn
    unfold fp2Norm at hn
    have heq : gfMul a.c0 a.c0 = gfMul gfSeven (gfMul a.c1 a.c1) := (gfSub_eq_zero_iff _ _).mp hn
    by_cases h1 : a.c1 = gfZero
    · rw [h1, gfZero_mul, gfMul_zero] at heq
      have h0 : a.c0 = gfZero := by
        rcases (gfMul_eq_zero_iff a.c0 a.c0).mp heq with hz | hz <;> exact hz
      exact ZkFp2.ext h0 h1
    · let q := gfMul a.c0 (gfInv a.c1)
      have hq : gfMul q q = gfSeven := by
        have hstep : gfMul q q = gfMul (gfMul a.c0 a.c0) (gfMul (gfInv a.c1) (gfInv a.c1)) := by
          simp only [q]
          rw [gfMul_assoc, ← gfMul_assoc (gfInv a.c1) a.c0, gfMul_comm (gfInv a.c1) a.c0,
              gfMul_assoc a.c0 (gfInv a.c1), ← gfMul_assoc]
        rw [hstep, heq, gfMul_assoc]
        have hinv2 : gfMul (gfMul a.c1 a.c1) (gfMul (gfInv a.c1) (gfInv a.c1)) = gfOne := by
          rw [gfMul_assoc, ← gfMul_assoc a.c1 (gfInv a.c1), gfMul_inv a.c1 h1, gfOne_mul,
              gfMul_inv a.c1 h1]
        rw [hinv2, gfMul_one]
      exact False.elim (seven_is_qnr q hq)
  · intro h; subst h; rfl

/-- **Exact `Fp2` multiplicative inverse law**: `a * a^{-1} = 1` for every nonzero `a : ZkFp2`. -/
theorem fp2Mul_inv (a : ZkFp2) (ha : a ≠ fp2Zero) :
    fp2Mul a (fp2Inv a) = fp2One := by
  have hnorm_ne : fp2Norm a ≠ gfZero := fun h => ha ((fp2Norm_eq_zero_iff a).mp h)
  simp only [fp2Inv, ha, ↓reduceIte]
  apply ZkFp2.ext
  · change gfAdd (gfMul a.c0 (gfMul a.c0 (gfInv (fp2Norm a))))
                 (gfMul gfSeven (gfMul a.c1 (gfMul (gfNeg a.c1) (gfInv (fp2Norm a))))) = gfOne
    rw [← gfMul_assoc a.c0 a.c0, ← gfMul_assoc a.c1 (gfNeg a.c1),
        ← gfMul_assoc gfSeven (gfMul a.c1 (gfNeg a.c1)), ← gfRight_distrib]
    have hneg_term : gfMul gfSeven (gfMul a.c1 (gfNeg a.c1)) = gfNeg (gfMul gfSeven (gfMul a.c1 a.c1)) := by
      rw [gfMul_neg, gfMul_neg]
    rw [hneg_term, ← gfSub_eq_add_neg]
    exact gfMul_inv (fp2Norm a) hnorm_ne
  · change gfAdd (gfMul a.c0 (gfMul (gfNeg a.c1) (gfInv (fp2Norm a))))
                 (gfMul a.c1 (gfMul a.c0 (gfInv (fp2Norm a)))) = gfZero
    rw [← gfMul_assoc a.c0 (gfNeg a.c1), ← gfMul_assoc a.c1 a.c0, ← gfRight_distrib,
        gfMul_neg, gfMul_comm a.c1 a.c0, gfAdd_comm, gfAdd_neg, gfZero_mul]

/-- **Zero-divisor freedom (integral domain property) of `Fp2 = Fp[u]/(u^2 - 7)`**. -/
theorem fp2_integral_domain (a b : ZkFp2) :
    fp2Mul a b = fp2Zero ↔ a = fp2Zero ∨ b = fp2Zero := by
  constructor
  · intro hab
    by_cases ha : a = fp2Zero
    · exact Or.inl ha
    · right
      have h1 : fp2Mul (fp2Inv a) (fp2Mul a b) = fp2Mul (fp2Inv a) fp2Zero :=
        congrArg (fp2Mul (fp2Inv a)) hab
      rw [← fp2Mul_assoc, fp2Mul_comm (fp2Inv a) a, fp2Mul_inv a ha, fp2One_mul, fp2Mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => subst ha; exact fp2Zero_mul b
    | inr hb => subst hb; exact fp2Mul_zero a

-- ============================================================================
-- Section 10: 2-Limb 32-Bit `mod 2^64` Arithmetic Equivalence
-- ============================================================================

def u32Mod : Nat := 2 ^ 32
def u16Mod : Nat := 2 ^ 16
def u24Mod : Nat := 2 ^ 24

/-- Canonical 2-limb 32-bit representation `(lo, hi)` of a 64-bit unsigned machine word. -/
structure ZkTwoLimb where
  lo : Nat
  hi : Nat
  lo_lt : lo < u32Mod
  hi_lt : hi < u32Mod
  deriving DecidableEq

def ZkTwoLimb.toU64 (x : ZkTwoLimb) : Nat := x.lo + u32Mod * x.hi

theorem ZkTwoLimb.toU64_lt (x : ZkTwoLimb) : x.toU64 < u64Mod := by
  unfold ZkTwoLimb.toU64 u64Mod u32Mod
  have := x.lo_lt
  have := x.hi_lt
  unfold u32Mod at *
  omega

private theorem gfOfNat_eq_iff_lt (x y : Nat) (hx : x < goldilocksP) (hy : y < goldilocksP) :
    gfOfNat x = gfOfNat y ↔ x = y := by
  constructor
  · intro h
    have hv := congrArg ZkGoldilocks.val h
    rw [gfOfNat_val_lt x hx, gfOfNat_val_lt y hy] at hv
    exact hv
  · intro h; subst h; rfl

private theorem gfAdd_ofNat (x y : Nat) : gfAdd (gfOfNat x) (gfOfNat y) = gfOfNat (x + y) := by
  apply ZkGoldilocks.ext
  change (x % goldilocksP + y % goldilocksP) % goldilocksP = (x + y) % goldilocksP
  rw [← Nat.add_mod]

private theorem gfMul_ofNat (x y : Nat) : gfMul (gfOfNat x) (gfOfNat y) = gfOfNat (x * y) := by
  apply ZkGoldilocks.ext
  change (x % goldilocksP * (y % goldilocksP)) % goldilocksP = (x * y) % goldilocksP
  rw [← Nat.mul_mod]

/-- **2-Limb Addition Equivalence (`twoLimbAdd_eq_u64_add`)**:
    Goldilocks 2-limb carry equations with boolean carries `cLo, cHi ∈ {0, 1}` uniquely imply
    exact 64-bit unsigned wrapping addition `d.toU64 = u64Add a.toU64 b.toU64`. -/
theorem twoLimbAdd_eq_u64_add (a b d : ZkTwoLimb) (cLo cHi : Nat)
    (hcLo : cLo ≤ 1) (hcHi : cHi ≤ 1)
    (hEqLo : gfAdd (gfOfNat a.lo) (gfOfNat b.lo) =
             gfAdd (gfOfNat d.lo) (gfMul (gfOfNat u32Mod) (gfOfNat cLo)))
    (hEqHi : gfAdd (gfAdd (gfOfNat a.hi) (gfOfNat b.hi)) (gfOfNat cLo) =
             gfAdd (gfOfNat d.hi) (gfMul (gfOfNat u32Mod) (gfOfNat cHi))) :
    d.toU64 = u64Add a.toU64 b.toU64 := by
  rw [gfAdd_ofNat, gfMul_ofNat, gfAdd_ofNat] at hEqLo
  rw [gfAdd_ofNat, gfAdd_ofNat, gfMul_ofNat, gfAdd_ofNat] at hEqHi
  have halo := a.lo_lt; have hahi := a.hi_lt
  have hblo := b.lo_lt; have hbhi := b.hi_lt
  have hdlo := d.lo_lt; have hdhi := d.hi_lt
  unfold u32Mod at halo hahi hblo hbhi hdlo hdhi
  have hnatLo : a.lo + b.lo = d.lo + u32Mod * cLo :=
    (gfOfNat_eq_iff_lt _ _ (by unfold goldilocksP; omega) (by unfold goldilocksP u32Mod; omega)).mp hEqLo
  have hnatHi : a.hi + b.hi + cLo = d.hi + u32Mod * cHi :=
    (gfOfNat_eq_iff_lt _ _ (by unfold goldilocksP; omega) (by unfold goldilocksP u32Mod; omega)).mp hEqHi
  unfold u64Add ZkTwoLimb.toU64 u64Mod
  have hcomb : a.lo + u32Mod * a.hi + (b.lo + u32Mod * b.hi) =
      (d.lo + u32Mod * d.hi) + cHi * 2 ^ 64 := by
    unfold u32Mod at hnatLo hnatHi ⊢
    omega
  have hdlt : d.lo + u32Mod * d.hi < 2 ^ 64 := by unfold u32Mod; omega
  rw [hcomb, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt]

/-- **2-Limb Subtraction Equivalence (`twoLimbSub_eq_u64_sub`)**:
    Goldilocks 2-limb borrow equations with boolean borrows `bLo, bHi ∈ {0, 1}` uniquely imply
    exact 64-bit unsigned wrapping subtraction `d.toU64 = u64Sub a.toU64 b.toU64` AND
    unsigned comparison `bHi = 1 ↔ a.toU64 < b.toU64`. -/
theorem twoLimbSub_eq_u64_sub (a b d : ZkTwoLimb) (bLo bHi : Nat)
    (hbLo : bLo ≤ 1) (hbHi : bHi ≤ 1)
    (hEqLo : gfAdd (gfOfNat a.lo) (gfMul (gfOfNat u32Mod) (gfOfNat bLo)) =
             gfAdd (gfOfNat b.lo) (gfOfNat d.lo))
    (hEqHi : gfAdd (gfOfNat a.hi) (gfMul (gfOfNat u32Mod) (gfOfNat bHi)) =
             gfAdd (gfAdd (gfOfNat b.hi) (gfOfNat d.hi)) (gfOfNat bLo)) :
    d.toU64 = u64Sub a.toU64 b.toU64 ∧ (bHi = 1 ↔ a.toU64 < b.toU64) := by
  rw [gfMul_ofNat, gfAdd_ofNat, gfAdd_ofNat] at hEqLo
  rw [gfMul_ofNat, gfAdd_ofNat, gfAdd_ofNat, gfAdd_ofNat] at hEqHi
  have halo := a.lo_lt; have hahi := a.hi_lt
  have hblo := b.lo_lt; have hbhi := b.hi_lt
  have hdlo := d.lo_lt; have hdhi := d.hi_lt
  unfold u32Mod at halo hahi hblo hbhi hdlo hdhi
  have hnatLo : a.lo + u32Mod * bLo = b.lo + d.lo :=
    (gfOfNat_eq_iff_lt _ _ (by unfold goldilocksP u32Mod; omega) (by unfold goldilocksP; omega)).mp hEqLo
  have hnatHi : a.hi + u32Mod * bHi = b.hi + d.hi + bLo :=
    (gfOfNat_eq_iff_lt _ _ (by unfold goldilocksP u32Mod; omega) (by unfold goldilocksP; omega)).mp hEqHi
  have hcomb : a.toU64 + bHi * u64Mod = b.toU64 + d.toU64 := by
    unfold u32Mod at hnatLo hnatHi
    unfold ZkTwoLimb.toU64 u64Mod u32Mod
    omega
  have ha64 := a.toU64_lt
  have hb64 := b.toU64_lt
  have hd64 := d.toU64_lt
  constructor
  · unfold u64Sub
    rw [Nat.mod_eq_of_lt hb64]
    have hre : a.toU64 + (u64Mod - b.toU64) = d.toU64 + (1 - bHi) * u64Mod := by
      unfold u64Mod at ha64 hb64 hd64 hcomb ⊢
      omega
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd64]
  · constructor
    · intro h1; subst h1; unfold u64Mod at ha64 hb64 hd64 hcomb; omega
    · intro hlt; unfold u64Mod at ha64 hb64 hd64 hcomb; omega

/-- **2-Limb Multiplication Equivalence (`twoLimbMul_eq_u64_mul`)**:
    16-bit split Goldilocks AIR equations (with `< 2^56 << goldilocksP` on both sides, matching
    `AirInstr::Mul` in `zk_air_emit.rs`) uniquely imply exact 64-bit wrapping multiplication
    `d.toU64 = u64Mul a.toU64 b.toU64` with ZERO mod-`p` wraparound loophole! -/
theorem twoLimbMul_eq_u64_mul (a b d : ZkTwoLimb)
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 qHi : Nat)
    (ha0 : a0 < u16Mod) (ha1 : a1 < u16Mod) (ha2 : a2 < u16Mod) (ha3 : a3 < u16Mod)
    (hb0 : b0 < u16Mod) (hb1 : b1 < u16Mod) (hb2 : b2 < u16Mod) (hb3 : b3 < u16Mod)
    (hc0 : c0 < u24Mod) (hqHi : qHi < u24Mod)
    (haLo : a.lo = a0 + u16Mod * a1) (haHi : a.hi = a2 + u16Mod * a3)
    (hbLo : b.lo = b0 + u16Mod * b1) (hbHi : b.hi = b2 + u16Mod * b3)
    (hEqLo : gfOfNat (a0 * b0 + u16Mod * (a0 * b1 + a1 * b0)) =
             gfOfNat (d.lo + u32Mod * c0))
    (hEqHi : gfOfNat ((a0 * b2 + a1 * b1 + a2 * b0 + c0) +
                      u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)) =
             gfOfNat (d.hi + u32Mod * qHi)) :
    d.toU64 = u64Mul a.toU64 b.toU64 := by
  have hdlo := d.lo_lt; have hdhi := d.hi_lt
  unfold u16Mod at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  unfold u24Mod at hc0 hqHi
  unfold u32Mod at hdlo hdhi
  have hp_lo_lhs : a0 * b0 + u16Mod * (a0 * b1 + a1 * b0) < goldilocksP := by
    have h00 : a0 * b0 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h01 : a0 * b1 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h10 : a1 * b0 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    unfold u16Mod goldilocksP; omega
  have hp_lo_rhs : d.lo + u32Mod * c0 < goldilocksP := by
    unfold u32Mod goldilocksP; omega
  have hp_hi_lhs : (a0 * b2 + a1 * b1 + a2 * b0 + c0) +
      u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) < goldilocksP := by
    have h02 : a0 * b2 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h11 : a1 * b1 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h20 : a2 * b0 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h03 : a0 * b3 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h12 : a1 * b2 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h21 : a2 * b1 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    have h30 : a3 * b0 ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    unfold u16Mod goldilocksP; omega
  have hp_hi_rhs : d.hi + u32Mod * qHi < goldilocksP := by
    unfold u32Mod goldilocksP; omega
  have hnatLo : a0 * b0 + u16Mod * (a0 * b1 + a1 * b0) = d.lo + u32Mod * c0 :=
    (gfOfNat_eq_iff_lt _ _ hp_lo_lhs hp_lo_rhs).mp hEqLo
  have hnatHi : (a0 * b2 + a1 * b1 + a2 * b0 + c0) +
      u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) = d.hi + u32Mod * qHi :=
    (gfOfNat_eq_iff_lt _ _ hp_hi_lhs hp_hi_rhs).mp hEqHi
  -- Expand `a.toU64 * b.toU64` modulo `2^64` via the exact polynomial identity
  let hiOverflow :=
      a1 * b3 + a2 * b2 + a3 * b1 +
      u16Mod * (a2 * b3 + a3 * b2) +
      u32Mod * (a3 * b3)
  have hexpand :
      a.toU64 * b.toU64 =
        (a0 * b0 + u16Mod * (a0 * b1 + a1 * b0)) +
        u32Mod * ((a0 * b2 + a1 * b1 + a2 * b0) +
                  u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)) +
        u64Mod * hiOverflow := by
    unfold ZkTwoLimb.toU64 hiOverflow
    rw [haLo, haHi, hbLo, hbHi]
    have h16 : u16Mod = 65536 := rfl
    have h32 : u32Mod = 4294967296 := rfl
    have h64 : u64Mod = 18446744073709551616 := rfl
    rw [h16, h32, h64]
    simp only [Nat.add_mul, Nat.mul_add]
    have hc1 : ∀ x y : Nat, x * (65536 * (65536 * y)) = x * (4294967296 * y) := by
      intro x y; rw [← Nat.mul_assoc 65536 65536 y]
    have hc3 : ∀ x y : Nat, x * (4294967296 * (4294967296 * y)) = x * (18446744073709551616 * y) := by
      intro x y; rw [← Nat.mul_assoc 4294967296 4294967296 y]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, hc1, hc3]
    ac_rfl
  have hcomb : a.toU64 * b.toU64 = d.toU64 + (qHi + hiOverflow) * u64Mod := by
    rw [hexpand, hnatLo]
    unfold ZkTwoLimb.toU64
    have hmul_hi : u32Mod * ((a0 * b2 + a1 * b1 + a2 * b0 + c0) +
        u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)) =
        u32Mod * (d.hi + u32Mod * qHi) := congrArg (u32Mod * ·) hnatHi
    have h32_sq : u32Mod * u32Mod = u64Mod := rfl
    have h1 : d.lo + u32Mod * c0 +
        u32Mod * ((a0 * b2 + a1 * b1 + a2 * b0) +
                  u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)) =
        d.lo + u32Mod * ((a0 * b2 + a1 * b1 + a2 * b0 + c0) +
                  u16Mod * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)) := by
      simp only [Nat.mul_add, Nat.add_assoc, Nat.add_comm]
    rw [h1, hmul_hi, Nat.mul_add, ← Nat.mul_assoc, h32_sq]
    rw [Nat.add_mul, Nat.mul_comm u64Mod qHi, Nat.mul_comm u64Mod hiOverflow]
    ac_rfl
  unfold u64Mul
  rw [hcomb, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.toU64_lt]

-- ============================================================================
-- Section 11: LogUp Lookup Finite-Sum & Multiset Membership Soundness (`Fp2`)
-- ============================================================================

def fp2ListSum : List ZkFp2 → ZkFp2
  | [] => fp2Zero
  | x :: xs => fp2Add x (fp2ListSum xs)

def fp2ListProd : List ZkFp2 → ZkFp2
  | [] => fp2One
  | x :: xs => fp2Mul x (fp2ListProd xs)

private theorem fp2ListProd_ne_zero (xs : List ZkFp2) (h : ∀ x ∈ xs, x ≠ fp2Zero) :
    fp2ListProd xs ≠ fp2Zero := by
  induction xs with
  | nil => exact fp2One_ne_zero
  | cons x xs ih =>
    intro hz
    rcases (fp2_integral_domain x (fp2ListProd xs)).mp hz with hx0 | htl0
    · exact h x (List.mem_cons_self ..) hx0
    · exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) htl0

private theorem fp2ListProd_eq_zero_of_mem (xs : List ZkFp2) (h : fp2Zero ∈ xs) :
    fp2ListProd xs = fp2Zero := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact fp2Zero_mul _
    | tail _ hmem => rw [fp2ListProd, ih hmem, fp2Mul_zero]

/-- **LogUp Running-Sum Telescoping Identity (`logup_running_sum_sound`)**:
    Any running sum `S` over `Fp2` with `S[0] = 0`, `S[i+1] - S[i] = q[i] - t[i]`, and
    `S[last] + q[last] - t[last] = 0` enforces exact equality `∑ q[i] = ∑ t[i]`. -/
theorem logup_running_sum_sound :
    ∀ (qs ts ss : List ZkFp2)
      (hqt : qs.length = ts.length)
      (hsq : ss.length = qs.length)
      (hne : 0 < ss.length),
        ss[0]'hne = fp2Zero →
        (∀ i (hi : i + 1 < ss.length),
          fp2Sub (ss[i + 1]'hi) (ss[i]'(Nat.lt_of_succ_lt hi)) =
          fp2Sub (qs[i]'(by omega)) (ts[i]'(by omega))) →
        fp2Add (ss[ss.length - 1]'(Nat.sub_lt hne (by decide)))
          (fp2Sub (qs[ss.length - 1]'(by omega)) (ts[ss.length - 1]'(by omega))) = fp2Zero →
        fp2ListSum qs = fp2ListSum ts := by
  have hgen :
      ∀ (qs ts ss : List ZkFp2) (s0 : ZkFp2)
        (hqt : qs.length = ts.length)
        (hsq : ss.length = qs.length)
        (hne : 0 < ss.length),
          ss[0]'hne = s0 →
          (∀ i (hi : i + 1 < ss.length),
            fp2Sub (ss[i + 1]'hi) (ss[i]'(Nat.lt_of_succ_lt hi)) =
            fp2Sub (qs[i]'(by omega)) (ts[i]'(by omega))) →
          fp2Add (ss[ss.length - 1]'(Nat.sub_lt hne (by decide)))
            (fp2Sub (qs[ss.length - 1]'(by omega)) (ts[ss.length - 1]'(by omega))) = fp2Zero →
          fp2Add s0 (fp2ListSum qs) = fp2ListSum ts := by
    intro qs
    induction qs with
    | nil =>
      intro ts ss s0 _ hsq hne
      rw [List.length_nil] at hsq
      omega
    | cons q qs ih =>
      intro ts ss s0 hqt hsq hne hs0 htr hlast
      cases ts with
      | nil => simp at hqt
      | cons t ts =>
        cases ss with
        | nil => simp at hne
        | cons s ss =>
          simp only [List.getElem_cons_zero] at hs0
          subst hs0
          cases ss with
          | nil =>
            cases qs with
            | cons _ _ => simp at hsq
            | nil =>
              cases ts with
              | cons _ _ => simp at hqt
              | nil =>
                simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hlast
                simp only [fp2ListSum, fp2Add_zero]
                have haddt := congrArg (fp2Add · t) hlast
                rw [fp2Zero_add, fp2Add_assoc, fp2Add_sub_cancel] at haddt
                exact haddt
          | cons s1 ss' =>
            have hstep0 := htr 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep0
            have hs1_eq : fp2Add s1 t = fp2Add s q := by
              have h1 := congrArg (fp2Add · s) hstep0
              rw [fp2Add_sub_cancel] at h1
              have h2 := congrArg (fp2Add · t) h1
              rw [fp2Add_assoc (fp2Sub q t) s t, fp2Add_comm s t, ← fp2Add_assoc,
                  fp2Add_sub_cancel, fp2Add_comm q s] at h2
              exact h2
            have hrec := ih ts (s1 :: ss') s1 (by simp at hqt; omega) (by simp at hsq; omega)
              (Nat.succ_pos _) rfl
              (fun i hi => htr (i + 1) (Nat.succ_lt_succ hi))
              (by simpa [List.length_cons] using hlast)
            simp only [fp2ListSum]
            rw [← fp2Add_assoc, ← hs1_eq, fp2Add_comm s1 t, fp2Add_assoc, hrec]
  intro qs ts ss hqt hsq hne hs0 htr hlast
  have h := hgen qs ts ss fp2Zero hqt hsq hne hs0 htr hlast
  rw [fp2Zero_add] at h
  exact h

/-- Cleared-denominator polynomial product over a deduplicated support `supp` skipping one point `skip`. -/
def logupSkipProd (γ : ZkFp2) (skip : ZkGoldilocks) : List ZkGoldilocks → ZkFp2
  | [] => fp2One
  | v :: vs =>
    if v = skip then logupSkipProd γ skip vs
    else fp2Mul (fp2Sub γ (fp2OfBase v)) (logupSkipProd γ skip vs)

/-- Cleared-denominator LogUp query numerator polynomial `Q_poly(γ) = ∑_{e ∈ qs} ∏_{v ∈ supp \ {e}} (γ - v)`. -/
def logupQueryPoly (supp : List ZkGoldilocks) (γ : ZkFp2) : List ZkGoldilocks → ZkFp2
  | [] => fp2Zero
  | e :: es => fp2Add (logupSkipProd γ e supp) (logupQueryPoly supp γ es)

/-- Cleared-denominator LogUp table numerator polynomial `T_poly(γ) = ∑_{(t,m) ∈ tbl} m * ∏_{v ∈ supp \ {t}} (γ - v)`. -/
def logupTablePoly (supp : List ZkGoldilocks) (γ : ZkFp2) : List (ZkGoldilocks × Nat) → ZkFp2
  | [] => fp2Zero
  | (t, m) :: rest =>
    fp2Add (fp2Mul (fp2OfBase (gfOfNat m)) (logupSkipProd γ t supp))
           (logupTablePoly supp γ rest)

private theorem logupSkipProd_eq_zero_of_ne (bad skip : ZkGoldilocks) (supp : List ZkGoldilocks)
    (hmem : bad ∈ supp) (hne : bad ≠ skip) :
    logupSkipProd (fp2OfBase bad) skip supp = fp2Zero := by
  induction supp with
  | nil => cases hmem
  | cons v vs ih =>
    unfold logupSkipProd
    cases hmem with
    | head =>
      simp only [hne, ↓reduceIte, fp2Sub_self, fp2Zero_mul]
    | tail _ htl =>
      by_cases hv : v = skip
      · simp only [hv, ↓reduceIte]; exact ih htl
      · simp only [hv, ↓reduceIte]; rw [ih htl, fp2Mul_zero]

private theorem logupSkipProd_self_ne_zero (bad : ZkGoldilocks) (supp : List ZkGoldilocks) :
    logupSkipProd (fp2OfBase bad) bad supp ≠ fp2Zero := by
  induction supp with
  | nil => exact fp2One_ne_zero
  | cons v vs ih =>
    unfold logupSkipProd
    by_cases hv : v = bad
    · simp only [hv, ↓reduceIte]; exact ih
    · simp only [hv, ↓reduceIte]
      intro hz
      rcases (fp2_integral_domain _ _).mp hz with hsub | hrest
      · have heq := (fp2Sub_eq_zero_iff _ _).mp hsub
        exact hv (congrArg ZkFp2.c0 heq).symm
      · exact ih hrest

private theorem logupTablePoly_eval_absent (bad : ZkGoldilocks) (supp : List ZkGoldilocks)
    (tbl : List (ZkGoldilocks × Nat)) (hmem : bad ∈ supp)
    (habsent : ∀ p ∈ tbl, p.1 ≠ bad) :
    logupTablePoly supp (fp2OfBase bad) tbl = fp2Zero := by
  induction tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨t, m⟩
    have hne : bad ≠ t := Ne.symm (habsent (t, m) (List.mem_cons_self ..))
    unfold logupTablePoly
    rw [logupSkipProd_eq_zero_of_ne bad t supp hmem hne, fp2Mul_zero,
        ih (fun q hq => habsent q (List.mem_cons_of_mem _ hq)), fp2Add_zero]

private theorem logupQueryPoly_eval_at (bad : ZkGoldilocks) (supp : List ZkGoldilocks)
    (qs : List ZkGoldilocks) (hmem : bad ∈ supp) :
    logupQueryPoly supp (fp2OfBase bad) qs =
      fp2Mul (fp2OfBase (gfOfNat (qs.count bad))) (logupSkipProd (fp2OfBase bad) bad supp) := by
  induction qs with
  | nil =>
    simp only [logupQueryPoly, List.count_nil, fp2OfBase, gfOfNat]
    exact (fp2Zero_mul _).symm
  | cons e es ih =>
    unfold logupQueryPoly
    rw [ih]
    by_cases he : e = bad
    · subst he
      simp only [List.count_cons_self]
      have hsucc : fp2OfBase (gfOfNat (es.count e + 1)) =
          fp2Add fp2One (fp2OfBase (gfOfNat (es.count e))) := by
        apply ZkFp2.ext
        · change gfOfNat (es.count e + 1) = gfAdd gfOne (gfOfNat (es.count e))
          apply ZkGoldilocks.ext
          change (es.count e + 1) % goldilocksP = (1 + es.count e % goldilocksP) % goldilocksP
          rw [Nat.add_mod_mod, Nat.add_comm]
        · rfl
      rw [hsucc, fp2Right_distrib, fp2One_mul]
    · have hcnt : (e :: es).count bad = es.count bad := by
        simp [he]
      rw [hcnt, logupSkipProd_eq_zero_of_ne bad e supp hmem (Ne.symm he), fp2Zero_add]

/-- **LogUp Lookup Multiset Membership Soundness (`logup_sum_eq_implies_membership`)**:
    If the cleared-denominator LogUp identity `logupQueryPoly supp γ qs = logupTablePoly supp γ tbl`
    holds over `Fp2`, then EVERY queried element `e ∈ qs` (with non-zero multiplicity mod `p`)
    MUST belong to the public lookup table `tbl`! -/
theorem logup_sum_eq_implies_membership (supp qs : List ZkGoldilocks)
    (tbl : List (ZkGoldilocks × Nat))
    (hsupp : ∀ e ∈ qs, e ∈ supp)
    (hpoly_eq : ∀ γ : ZkFp2, logupQueryPoly supp γ qs = logupTablePoly supp γ tbl)
    (e : ZkGoldilocks) (he_mem : e ∈ qs) (he_cnt : gfOfNat (qs.count e) ≠ gfZero) :
    ∃ p ∈ tbl, p.1 = e := by
  by_cases hfound : ∃ p ∈ tbl, p.1 = e
  · exact hfound
  · have habsent : ∀ p ∈ tbl, p.1 ≠ e := fun p hp hpe => hfound ⟨p, hp, hpe⟩
    have hspec := hpoly_eq (fp2OfBase e)
    rw [logupQueryPoly_eval_at e supp qs (hsupp e he_mem),
        logupTablePoly_eval_absent e supp tbl (hsupp e he_mem) habsent] at hspec
    rcases (fp2_integral_domain _ _).mp hspec with hcnt0 | hprod0
    · exact False.elim (he_cnt (congrArg ZkFp2.c0 hcnt0))
    · exact False.elim (logupSkipProd_self_ne_zero e supp hprod0)

-- ============================================================================
-- Section 12: Permutation-Sorted Read/Write RAM Consistency
-- ============================================================================

/-- Single Read/Write RAM event `(addr, ts, val, isWrite)`. -/
structure ZkRamEvent where
  addr : Nat
  ts : Nat
  val : Nat
  isWrite : Bool
  deriving DecidableEq

/-- Adjacent sorted-order RAM consistency relation (1:1 with `zk_air_emit.rs` RAM constraints). -/
def sortedRamStep (e1 e2 : ZkRamEvent) : Prop :=
  (e2.addr = e1.addr ∧ e1.ts < e2.ts ∧ (e2.isWrite = false → e2.val = e1.val)) ∨
  (e1.addr < e2.addr ∧ (e2.isWrite = false → e2.val = 0))

/-- Full validity of a sorted RAM trace `sorted`. -/
def sortedRamValid (sorted : List ZkRamEvent) : Prop :=
  (∀ (h0 : 0 < sorted.length), (sorted[0]'h0).isWrite = false → (sorted[0]'h0).val = 0) ∧
  (∀ i (hi : i + 1 < sorted.length),
    sortedRamStep (sorted[i]'(Nat.lt_of_succ_lt hi)) (sorted[i + 1]'hi))

private theorem sortedRam_addr_mono (sorted : List ZkRamEvent) (hval : sortedRamValid sorted) :
    ∀ i j (hi : i < sorted.length) (hj : j < sorted.length),
      i ≤ j → (sorted[i]'hi).addr ≤ (sorted[j]'hj).addr := by
  intro i j hi hj hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hmid : i + k < sorted.length := by omega
    have hj' : i + k + 1 < sorted.length := by omega
    have hstep := hval.2 (i + k) hj'
    have hprev := ih hmid (Nat.le_add_right i k)
    have hidx : sorted[i + (k + 1)]'hj = sorted[i + k + 1]'hj' := by
      congr 1
    rw [hidx]
    cases hstep with
    | inl hsame => omega
    | inr hnew => omega

private theorem sortedRam_same_addr_ts_lt (sorted : List ZkRamEvent) (hval : sortedRamValid sorted) :
    ∀ i j (hi : i < sorted.length) (hj : j < sorted.length),
      i < j → (sorted[i]'hi).addr = (sorted[j]'hj).addr → (sorted[i]'hi).ts < (sorted[j]'hj).ts := by
  intro i j hi hj hlt haddr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hj_eq : j = i + 1 + k := by omega
  subst hj_eq
  clear hlt hk
  induction k with
  | zero =>
    have hj' : i + 1 < sorted.length := by omega
    have hidx : sorted[i + 1 + 0]'hj = sorted[i + 1]'hj' := by congr 1
    rw [hidx] at haddr ⊢
    have hstep := hval.2 i hj'
    cases hstep with
    | inl hsame => exact hsame.2.1
    | inr hnew => have := hnew.1; omega
  | succ k ih =>
    have hmid : i + 1 + k < sorted.length := by omega
    have hj' : i + 1 + k + 1 < sorted.length := by omega
    have hidx : sorted[i + 1 + (k + 1)]'hj = sorted[i + 1 + k + 1]'hj' := by congr 1
    rw [hidx] at haddr ⊢
    have hmono1 := sortedRam_addr_mono sorted hval i (i + 1 + k) hi hmid (by omega)
    have hmono2 := sortedRam_addr_mono sorted hval (i + 1 + k) (i + 1 + k + 1) hmid hj' (by omega)
    have hmid_addr : (sorted[i + 1 + k]'hmid).addr = (sorted[i]'hi).addr := by omega
    have hlt1 := ih hmid hmid_addr.symm
    have hstep := hval.2 (i + 1 + k) hj'
    cases hstep with
    | inl hsame => exact Nat.lt_trans hlt1 hsame.2.1
    | inr hnew => have := hnew.1; omega

/-- Value of the last write to `addr` strictly before index `idx` in `sorted` (or `0` if none). -/
def lastWriteBefore (sorted : List ZkRamEvent) (addr : Nat) : Nat → Nat
  | 0 => 0
  | idx + 1 =>
    match sorted[idx]? with
    | some e => if e.addr = addr ∧ e.isWrite = true then e.val else lastWriteBefore sorted addr idx
    | none => lastWriteBefore sorted addr idx

private theorem lastWriteBefore_eq_zero_of_all_lt (sorted : List ZkRamEvent) (addr : Nat) :
    ∀ idx, (∀ k, k < idx → ∀ (hkl : k < sorted.length), (sorted[k]'hkl).addr < addr) →
      lastWriteBefore sorted addr idx = 0 := by
  intro idx
  induction idx with
  | zero => intro _; rfl
  | succ idx ih =>
    intro hall
    unfold lastWriteBefore
    cases hget : sorted[idx]? with
    | none => exact ih (fun k hk hkl => hall k (Nat.lt_succ_of_lt hk) hkl)
    | some e =>
      have hlt_len : idx < sorted.length := by
        by_cases h : idx < sorted.length
        · exact h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      have he_eq : sorted[idx]'hlt_len = e := by
        rw [List.getElem?_eq_getElem hlt_len] at hget; cases hget; rfl
      have haddr_lt : e.addr < addr := he_eq ▸ hall idx (Nat.lt_succ_self idx) hlt_len
      have hne : ¬ (e.addr = addr ∧ e.isWrite = true) := fun h => by omega
      simp only [hne, ↓reduceIte]
      exact ih (fun k hk hkl => hall k (Nat.lt_succ_of_lt hk) hkl)

/-- **Permutation-Sorted RAM Consistency Theorem (`sorted_ram_trace_sound`)**:
    In ANY sorted RAM trace satisfying `sortedRamValid`, EVERY read event (`isWrite = false`)
    returns the EXACT value of the most recent preceding write at the same address (or `0` if no
    earlier write exists), AND timestamps within each address are strictly increasing! -/
theorem sorted_ram_trace_sound (sorted : List ZkRamEvent) (hval : sortedRamValid sorted) :
    (∀ i (hi : i < sorted.length),
      (sorted[i]'hi).isWrite = false →
      (sorted[i]'hi).val = lastWriteBefore sorted (sorted[i]'hi).addr i) ∧
    (∀ i j (hi : i < sorted.length) (hj : j < sorted.length),
      i < j → (sorted[i]'hi).addr = (sorted[j]'hj).addr → (sorted[i]'hi).ts < (sorted[j]'hj).ts) := by
  refine ⟨?_, sortedRam_same_addr_ts_lt sorted hval⟩
  have hinv : ∀ i (hi : i < sorted.length),
      (sorted[i]'hi).val =
        if (sorted[i]'hi).isWrite = true then (sorted[i]'hi).val
        else lastWriteBefore sorted (sorted[i]'hi).addr i := by
    intro i
    induction i with
    | zero =>
      intro h0
      by_cases hw : (sorted[0]'h0).isWrite = true
      · simp [hw]
      · have hf : (sorted[0]'h0).isWrite = false := by cases h : (sorted[0]'h0).isWrite <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte, lastWriteBefore]
        exact hval.1 h0 hf
    | succ i ih =>
      intro hi1
      by_cases hw : (sorted[i + 1]'hi1).isWrite = true
      · simp [hw]
      · have hf : (sorted[i + 1]'hi1).isWrite = false := by
          cases h : (sorted[i + 1]'hi1).isWrite <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hi : i < sorted.length := Nat.lt_of_succ_lt hi1
        have hstep := hval.2 i hi1
        cases hstep with
        | inl hsame =>
          rcases hsame with ⟨haddr_eq, _, hread_eq⟩
          rw [hread_eq hf, haddr_eq]
          unfold lastWriteBefore
          rw [List.getElem?_eq_getElem hi]
          by_cases hwi : (sorted[i]'hi).isWrite = true
          · simp [hwi]
          · have hfi : (sorted[i]'hi).isWrite = false := by
              cases h : (sorted[i]'hi).isWrite <;> simp_all
            simp only [hfi, Bool.false_eq_true, and_false, ↓reduceIte]
            have hprev := ih hi
            simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hprev
            exact hprev
        | inr hnew =>
          rcases hnew with ⟨haddr_lt, hread0⟩
          rw [hread0 hf]
          have hall_lt : ∀ k (hk : k < i + 1), ∀ (hkl : k < sorted.length),
              (sorted[k]'hkl).addr < (sorted[i + 1]'hi1).addr := by
            intro k hk hkl
            have hle : k ≤ i := Nat.le_of_lt_succ hk
            have hm := sortedRam_addr_mono sorted hval k i hkl hi hle
            exact Nat.lt_of_le_of_lt hm haddr_lt
          exact (lastWriteBefore_eq_zero_of_all_lt sorted (sorted[i + 1]'hi1).addr (i + 1) hall_lt).symm
  intro i hi hread
  have h := hinv i hi
  simp only [hread, Bool.false_eq_true, ↓reduceIte] at h
  exact h

/-- **RAM Grand-Product Permutation Telescoping Soundness (`ram_grand_product_sound`)**:
    Any running grand product `Z` over `Fp2` with `Z[0] = initProd`,
    `Z[i+1] * fS[i] = Z[i] * fE[i]`, and `fS[last] = Z[last] * fE[last]` enforces exact
    multiset product equality `∏ fS[i] = initProd * ∏ fE[i]`. -/
theorem ram_grand_product_sound :
    ∀ (fE fS Z : List ZkFp2) (initProd : ZkFp2)
      (hes : fE.length = fS.length)
      (hze : Z.length = fE.length)
      (hne : 0 < Z.length),
        Z[0]'hne = initProd →
        (∀ i (hi : i + 1 < Z.length),
          fp2Mul (Z[i + 1]'hi) (fS[i]'(by omega)) =
          fp2Mul (Z[i]'(Nat.lt_of_succ_lt hi)) (fE[i]'(by omega))) →
        fS[Z.length - 1]'(by omega) =
          fp2Mul (Z[Z.length - 1]'(Nat.sub_lt hne (by decide))) (fE[Z.length - 1]'(by omega)) →
        fp2ListProd fS = fp2Mul initProd (fp2ListProd fE) := by
  intro fE
  induction fE with
  | nil =>
    intro fS Z _ _ hze hne
    rw [List.length_nil] at hze
    omega
  | cons e es ih =>
    intro fS Z initProd hes hze hne hz0 htr hlast
    cases fS with
    | nil => simp at hes
    | cons s ss =>
      cases Z with
      | nil => simp at hne
      | cons z zs =>
        simp only [List.getElem_cons_zero] at hz0
        subst hz0
        cases zs with
        | nil =>
          cases es with
          | cons _ _ => simp at hze
          | nil =>
            cases ss with
            | cons _ _ => simp at hes
            | nil =>
              simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hlast
              simp only [fp2ListProd, fp2Mul_one, hlast]
        | cons z1 zs' =>
          have hstep0 := htr 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep0
          have hrec := ih ss (z1 :: zs') z1 (by simp at hes; omega) (by simp at hze; omega)
            (Nat.succ_pos _) rfl
            (fun i hi => htr (i + 1) (Nat.succ_lt_succ hi))
            (by simpa [List.length_cons] using hlast)
          simp only [fp2ListProd]
          rw [hrec, ← fp2Mul_assoc s z1, fp2Mul_comm s z1, hstep0, fp2Mul_assoc]

-- ============================================================================
-- Section 13: v3.0 Constructive Fail-Closed Negative Counterexamples
-- ============================================================================

/-- Negative Counterexample #7 (**Forged 2-Limb Carry Bit Rejected**):
    On `(2^32 - 1, 0) + (1, 0)`, forging `cLo = 0` with `d.lo = 0` violates the Goldilocks AIR
    low-limb carry equation! -/
theorem neg_forged_carry_bit_rejected :
    gfAdd (gfOfNat (u32Mod - 1)) (gfOfNat 1) ≠
    gfAdd (gfOfNat 0) (gfMul (gfOfNat u32Mod) (gfOfNat 0)) := by
  intro h
  have hv := congrArg ZkGoldilocks.val h
  revert hv
  decide

/-- Negative Counterexample #8 (**Forged RAM Stale Read Rejected**):
    Writing `42` at `(addr=8, ts=1)`, overwriting with `99` at `(addr=8, ts=2)`, and forging a
    stale read returning `42` at `(addr=8, ts=3)` fails `sortedRamValid` closed! -/
def staleRamTrace : List ZkRamEvent :=
  [ { addr := 8, ts := 1, val := 42, isWrite := true },
    { addr := 8, ts := 2, val := 99, isWrite := true },
    { addr := 8, ts := 3, val := 42, isWrite := false } ]

theorem neg_forged_ram_stale_read_rejected : ¬ sortedRamValid staleRamTrace := by
  intro hval
  have hsound := (sorted_ram_trace_sound staleRamTrace hval).1 2 (by decide) rfl
  revert hsound
  decide

/-- Negative Counterexample #9 (**Forged LogUp XOR Lookup Entry Rejected**):
    Querying forged XOR triple `(5, 3, 99)` (encoded as `2 * 65536 + 5 * 256 + 3 * 16 + 99`)
    against a valid XOR table containing `(5, 3, 6)` violates the LogUp polynomial identity! -/
def validXorSampleTable : List (ZkGoldilocks × Nat) :=
  [ (gfOfNat (2 * 65536 + 5 * 256 + 3 * 16 + 6), 1) ]

def forgedXorQuery : ZkGoldilocks :=
  gfOfNat (2 * 65536 + 5 * 256 + 3 * 16 + 99)

theorem neg_forged_lookup_entry_rejected :
    ¬ (∀ γ : ZkFp2,
        logupQueryPoly [forgedXorQuery, gfOfNat (2 * 65536 + 5 * 256 + 3 * 16 + 6)] γ [forgedXorQuery] =
        logupTablePoly [forgedXorQuery, gfOfNat (2 * 65536 + 5 * 256 + 3 * 16 + 6)] γ validXorSampleTable) := by
  intro hpoly
  have hmem := logup_sum_eq_implies_membership
    [forgedXorQuery, gfOfNat (2 * 65536 + 5 * 256 + 3 * 16 + 6)]
    [forgedXorQuery]
    validXorSampleTable
    (fun e he => by simp at he; subst he; simp)
    hpoly
    forgedXorQuery
    (List.mem_cons_self ..)
    (by decide)
  rcases hmem with ⟨p, hp, hpe⟩
  simp [validXorSampleTable] at hp
  subst hp
  have hv := congrArg ZkGoldilocks.val hpe
  revert hv
  decide

end NobleZkAirSem
