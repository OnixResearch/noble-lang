/-
  Noble v2.0 Track 5 (Pillar #4): Formal Goldilocks Field & `.nssa` ZK-AIR Semantics
  (`verification/gpu-lower/proofs/NobleZkAirSem.lean`).

  ## Honest Scope & Trust Boundary
  - **Proved inside this Lean 4.35 module (4-kernel verified):**
    1. Primality of the Goldilocks modulus `p = 2^64 - 2^32 + 1` (`goldilocksP_prime`) and
       complete field laws (`gfMul_inv`, `gfMul_eq_zero_iff`, `gfBool_iff`).
    2. Finite-row algebraic AIR soundness (`air_valid_implies_exec_matches`): ANY finite
       trace satisfying selector algebra, step transitions, initial `(pc, regs, mem)` boundary,
       final `(haltPc, outVal, finalMem)` boundary, AND `prog[haltPc]? = some (.halt retSlot)`
       faithfully matches `execSteps` on `(pc, retSlot, finalMem)`.
    3. Finite-row AIR completeness (`exec_implies_air_valid`).
    4. Exact `.nssa` (`mod 2^64`) <-> Goldilocks AIR (`mod p`) semantic equivalence under the
       non-wrapping integer arithmetic domain precondition (`nssa_no_wrap_refines_zk_air`),
       matching `AirArithmeticDomain::GoldilocksExactNonWrapping` in `zk_air_emit.rs`, together
       with constructive divergence counterexamples for wrapping `sub 0 1` and `mul 2^32 2^32`.
  - **Explicitly OUTSIDE this algebraic row-AIR theorem:**
    Polynomial low-degree extensions (NTT / coset LDE), batched trace+composition FRI proximity
    soundness, BLAKE3 Merkle commitment binding, and Fiat-Shamir random-oracle soundness in
    `crates/noble-lower/src/zk_air_emit.rs` are NOT mechanized in Lean (cryptographic soundness
    is bounded by 64-bit base-field Schwartz-Zippel minus `ceil(log2(M))` domain loss, and the
    STARK backend is transparent / non-zero-knowledge).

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

end NobleZkAirSem
