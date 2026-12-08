/-
  NobleMlDsa87Sem.lean
  ====================
  Pure Lean 4.35 Formalization & Machine-Code Certification for CNSA 2.0
  NIST FIPS 204 ML-DSA-87 (Security Category 5:
  `q = 8380417 = 2^23 - 2^13 + 1`, `n = 256`, `k = 8`, `l = 7`, `d = 13`,
  `tau = 60`, `beta = 120`, `gamma1 = 524288`, `gamma2 = 261888`, `omega = 75`, `zeta = 1753`):
    1. Prime-modulus `q = 8380417` properties, primitive 512th root `ζ = 1753`
       (`zeta_256_eq_neg_one`), exact INTT scaling inverse (`inv256_mul_256_mod_q`),
       exact unsigned Montgomery (`R = 2^32`, `montReduce_mod_eq`) & Barrett
       (`M54 = 2149582593`, `barrettReduce_mod_eq`) reductions, and outer-stage
       NTT butterfly inversion (`nttButterfly_stage1_inv`).
    2. Exact FIPS 204 Algorithm 35 `Power2Round` (`d = 13`): exact reconstruction
       (`power2Round_reconstruct`) and centered remainder bounds (`power2Round_r0_bounds`).
    3. Exact FIPS 204 Algorithms 36–40 `Decompose`, `HighBits`, `LowBits`, `MakeHint`,
       `UseHint` (`gamma2 = 261888`): division-free reciprocal equivalence
       (`decomposeFast_eq_exact`), exact modular reconstruction including the
       `r - r0 == q - 1` wraparound (`decompose_reconstruct`, `decompose_wrap_q_minus_1`),
       and exact hint recovery (`makeHint_useHint_exact`).
    4. Constant-time 64-byte (8 x u64) commitment challenge hash equality
       (`ctChallengeEq_iff_eq`) and ML-DSA-87 final verification gate soundness
       (`verifyGate_rejects_norm_or_hint_or_ctilde_tamper`).
    5. Zero-gap `X86_64StoreWorldSem` machine-code certification of compiled
       `kernels/crypto/ml_dsa87_verify_gate.nssa` (exact 1536-byte
       `noble-lower compile-store-world` output, 520 B static stack):
       `mlDsa87VerifyGate_x86_bytes_sound` and `mlDsa87VerifyGate_non_vacuous`.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Passes `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and
      `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NobleMlDsa87Sem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: q = 8380417 Modulus, Root of Unity, Montgomery & Barrett Reduction
    ============================================================================ -/

def q : Nat := 8380417
def zeta : Nat := 1753
def inv256 : Nat := 8347681
def gamma1 : Nat := 524288
def beta : Nat := 120
def normBound : Nat := 524168
def gamma2 : Nat := 261888
def twoGamma2 : Nat := 523776
def omegaBound : Nat := 75
def montQInv : Nat := 4236238847
def barrettM54 : Nat := 2149582593
def decompM44 : Nat := 33587233

/-- **Theorem (`q_eq_mersenne_form`)**:
ML-DSA modulus `q = 8380417 = 2^23 - 2^13 + 1` and `q - 1 = 32 * gamma2`. -/
theorem q_eq_mersenne_form : q = 2 ^ 23 - 2 ^ 13 + 1 ∧ q - 1 = 32 * gamma2 := by decide

def powModQ (b : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (powModQ b e * b) % q

/-- **Theorem (`zeta_256_eq_neg_one`)**:
`ζ = 1753` satisfies `1753^256 ≡ -1 ≡ 8380416 (mod 8380417)` (primitive 512th root of unity). -/
theorem zeta_256_eq_neg_one : powModQ zeta 256 = q - 1 := by decide

/-- **Theorem (`inv256_mul_256_mod_q`)**:
`256 * 8347681 ≡ 1 (mod 8380417)` (exact FIPS 204 INTT scaling inverse). -/
theorem inv256_mul_256_mod_q : (256 * inv256) % q = 1 := by decide

/-- Branchless unsigned Montgomery reduction mod `q = 8380417` (`R = 2^32`, `(-q)^{-1} mod 2^32 = 4236238847`). -/
def montReduce (a : Nat) : Nat :=
  let m := (a * montQInv) % (2 ^ 32)
  let t := (a + m * q) / (2 ^ 32)
  if t ≥ q then t - q else t

/-- Branchless unsigned Barrett reduction mod `q = 8380417` (`M54 = floor(2^54 / q) = 2149582593`). -/
def barrettReduce (x : Nat) : Nat :=
  let t := (x * barrettM54) / (2 ^ 54)
  let r := x - t * q
  if r ≥ q then r - q else r

/-- **Theorem (`montReduce_lt_q`)**:
Unsigned Montgomery reduction yields a canonical representative `< 8380417` for all `a < q * 2^32`. -/
theorem montReduce_lt_q (a : Nat) (ha : a < q * (2 ^ 32)) : montReduce a < q := by
  unfold montReduce montQInv q at *
  dsimp only
  split <;> omega

/-- **Theorem (`montReduce_mod_eq`)**:
Unsigned Montgomery reduction satisfies `montReduce a * 2^32 ≡ a (mod 8380417)` for all `a < q * 2^32`. -/
theorem montReduce_mod_eq (a : Nat) (_ha : a < q * (2 ^ 32)) :
    (montReduce a * (2 ^ 32)) % q = a % q := by
  unfold montReduce montQInv q at *
  dsimp only
  have hdiv : (a + ((a * 4236238847) % (2 ^ 32)) * 8380417) % (2 ^ 32) = 0 := by omega
  have hmul : ((a + ((a * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32)) * (2 ^ 32) =
      a + ((a * 4236238847) % (2 ^ 32)) * 8380417 := by omega
  split
  · omega
  · omega

/-- **Theorem (`barrettReduce_lt_q`)**:
Unsigned Barrett reduction yields a canonical representative `< 8380417` for all `x < 2^32`. -/
theorem barrettReduce_lt_q (x : Nat) (hx : x < 2 ^ 32) : barrettReduce x < q := by
  unfold barrettReduce barrettM54 q
  dsimp only
  split <;> omega

/-- **Theorem (`barrettReduce_mod_eq`)**:
Unsigned Barrett reduction equals exact `x % 8380417` for all `x < 2^32`. -/
theorem barrettReduce_mod_eq (x : Nat) (hx : x < 2 ^ 32) : barrettReduce x = x % q := by
  unfold barrettReduce barrettM54 q
  dsimp only
  split <;> omega

/-- Forward Cooley-Tukey NTT butterfly step mod `q = 8380417`. -/
def nttFwdButterfly (a b z : Nat) : Nat × Nat :=
  let t := (z * b) % q
  ((a + t) % q, (a + q - t) % q)

/-- Inverse Gentleman-Sande INTT butterfly step mod `q = 8380417`. -/
def nttInvButterfly (a' b' z : Nat) : Nat × Nat :=
  ((a' + b') % q, (z * ((b' + q - a') % q)) % q)

/-- **Theorem (`nttButterfly_stage1_inv`)**:
At the outer stage (`z = ζ^{128} = 4808194`, where `z^2 ≡ -1 (mod 8380417)`),
`nttInvButterfly` inverts `nttFwdButterfly` up to the exact factor `2` (later cancelled by `256^{-1}`). -/
theorem nttButterfly_stage1_inv (a b : Nat) (ha : a < q) (_hb : b < q) :
    let z := powModQ zeta 128
    let (a', b') := nttFwdButterfly a b z
    nttInvButterfly a' b' z = ((2 * a) % q, (2 * b) % q) := by
  have hz : powModQ zeta 128 = 4808194 := by decide
  dsimp only
  rw [hz]
  unfold nttFwdButterfly nttInvButterfly q at *
  dsimp only
  congr 1 <;> omega

/-! ============================================================================
    SECTION 2: FIPS 204 Algorithm 35 Power2Round (d = 13)
    ============================================================================ -/

/-- Branchless FIPS 204 Algorithm 35 `Power2Round(r)` for `d = 13` (`2^13 = 8192`). -/
def power2Round (r : Nat) : Nat × Int :=
  let r1 := (r + 4095) / 8192
  let r0 : Int := (r : Int) - (r1 : Int) * 8192
  (r1, r0)

/-- **Theorem (`power2Round_reconstruct`)**:
Exact reconstruction: `r1 * 2^13 + r0 = r` for all `r < 8380417`. -/
theorem power2Round_reconstruct (r : Nat) (_hr : r < q) :
    let (r1, r0) := power2Round r
    (r1 : Int) * 8192 + r0 = (r : Int) := by
  unfold power2Round
  dsimp only
  omega

/-- **Theorem (`power2Round_r0_bounds`)**:
Centered remainder bounds: `-4096 < r0 ≤ 4096` and `r1 < 1024` for all `r < 8380417`. -/
theorem power2Round_r0_bounds (r : Nat) (hr : r < q) :
    let (r1, r0) := power2Round r
    (-4096 : Int) < r0 ∧ r0 ≤ 4096 ∧ r1 < 1024 := by
  unfold power2Round q at *
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-! ============================================================================
    SECTION 3: FIPS 204 Algorithms 36–40 Decompose, HighBits, LowBits, MakeHint, UseHint
    ============================================================================ -/

/-- Exact FIPS 204 Algorithm 36 `Decompose(r)` for `γ₂ = 261888` (`2γ₂ = 523776`),
returning `(r1, r0ModQ)` in canonical `Z_q` (`r0ModQ = r0 mod q ∈ [0, q)`),
including the exact `r - r0 == q - 1` wraparound (`r1 = 0, r0 = r - q ≡ r (mod q)`). -/
def decomposeExact (r : Nat) : Nat × Nat :=
  let k : Nat := (261887 + r) / 523776
  if k = 16 then
    (0, r % q)
  else
    (k, (q + r - k * 523776) % q)

/-- Division-free 64-bit reciprocal `Decompose(r)` implemented in `ml_dsa87_poly.nssa`
(`M44 = 33587233`, shift `44`). -/
def decomposeFast (r : Nat) : Nat × Nat :=
  let k : Nat := (decompM44 * (261887 + r)) / (2 ^ 44)
  if k = 16 then
    (0, r % q)
  else
    (k, (q + r - k * 523776) % q)

/-- FIPS 204 Algorithm 37 `HighBits(r)`. -/
def highBits (r : Nat) : Nat := (decomposeExact r).1

/-- FIPS 204 Algorithm 38 `LowBits(r)` (canonical `Z_q` residue `r0 mod q`). -/
def lowBits (r : Nat) : Nat := (decomposeExact r).2

/-- FIPS 204 Algorithm 39 `MakeHint(z, r)` (for `z, r ∈ Z_q`). -/
def makeHint (z r : Nat) : Bool :=
  highBits r != highBits ((r + z) % q)

/-- FIPS 204 Algorithm 40 `UseHint(h, r)`:
in canonical `Z_q`, centered `r0 > 0` iff `0 < r0ModQ ∧ r0ModQ ≤ γ₂`. -/
def useHint (h : Bool) (r : Nat) : Nat :=
  let (r1, r0) := decomposeExact r
  if h then
    if 0 < r0 ∧ r0 ≤ gamma2 then (r1 + 1) % 16 else (r1 + 15) % 16
  else
    r1

/-- **Theorem (`decomposeFast_eq_exact`)**:
The division-free `M44 = 33587233` `Decompose` in `ml_dsa87_poly.nssa` is bit-for-bit
identical to exact FIPS 204 Algorithm 36 `Decompose` for ALL `r < 8380417`! -/
theorem decomposeFast_eq_exact (r : Nat) (hr : r < q) :
    decomposeFast r = decomposeExact r := by
  unfold decomposeFast decomposeExact decompM44 q at *
  dsimp only
  have hk : (33587233 * (261887 + r)) / (2 ^ 44) = (261887 + r) / 523776 := by omega
  rw [hk]

/-- **Theorem (`decompose_wrap_q_minus_1`)**:
At the exact `q - 1 = 8380416` wraparound boundary, `Decompose(q - 1) = (0, q - 1)`
(i.e. `r1 = 0`, `r0 ≡ -1 (mod q)`). -/
theorem decompose_wrap_q_minus_1 : decomposeExact (q - 1) = (0, q - 1) := by decide

private theorem div_523776_hi (r : Nat) :
    r ≤ 261888 + ((261887 + r) / 523776) * 523776 := by
  have hdm := Nat.div_add_mod (261887 + r) 523776
  have hlt : (261887 + r) % 523776 < 523776 := Nat.mod_lt _ (by decide)
  rw [Nat.mul_comm] at hdm
  generalize ((261887 + r) / 523776) * 523776 = m at hdm ⊢
  generalize (261887 + r) % 523776 = rem at hdm hlt
  omega

private theorem div_523776_eq16_lo (r : Nat) (h : (261887 + r) / 523776 = 16) :
    8380417 - 261888 ≤ r := by
  have hle := Nat.div_mul_le_self (261887 + r) 523776
  rw [h] at hle
  omega

private theorem div_523776_le16 (r : Nat) (hr : r < 8380417) :
    (261887 + r) / 523776 ≤ 16 := by
  have hlt : (261887 + r) / 523776 < 17 :=
    Nat.div_lt_of_lt_mul (by omega : 261887 + r < 17 * 523776)
  omega

private theorem mod_sub_bounds (r m : Nat) (_hr : r < 8380417)
    (hlo : m ≤ 261887 + r) (hhi : r ≤ 261888 + m) :
    (8380417 + r - m) % 8380417 ≤ 261888 ∨
      (8380417 - 261888 ≤ (8380417 + r - m) % 8380417 ∧ (8380417 + r - m) % 8380417 < 8380417) := by
  by_cases hmr : m ≤ r
  · left
    have heq : (8380417 + r - m) % 8380417 = r - m := by omega
    omega
  · right
    have heq : (8380417 + r - m) % 8380417 = 8380417 + r - m := by omega
    omega

private theorem mod_sub_reconstruct (r m : Nat) (_hr : r < 8380417)
    (hlo : m ≤ 261887 + r) (hhi : r ≤ 261888 + m) :
    (m + (8380417 + r - m) % 8380417) % 8380417 = r % 8380417 := by
  by_cases hmr : m ≤ r
  · have heq : (8380417 + r - m) % 8380417 = r - m := by omega
    rw [heq]; omega
  · have heq : (8380417 + r - m) % 8380417 = 8380417 + r - m := by omega
    rw [heq]; omega

/-- **Theorem (`decompose_bounds`)**:
For all `r < 8380417`, `r1 < 16` and centered `|r0| ≤ γ₂` (`r0ModQ ≤ γ₂ ∨ q - γ₂ ≤ r0ModQ`). -/
theorem decompose_bounds (r : Nat) (hr : r < q) :
    let (r1, r0) := decomposeExact r
    r1 < 16 ∧ (r0 ≤ gamma2 ∨ (q - gamma2 ≤ r0 ∧ r0 < q)) := by
  unfold decomposeExact gamma2 q at *
  dsimp only
  by_cases h : (261887 + r) / 523776 = 16
  · simp only [h, ↓reduceIte]
    have hrmod : r % 8380417 = r := Nat.mod_eq_of_lt hr
    rw [hrmod]
    exact ⟨by decide, Or.inr ⟨div_523776_eq16_lo r h, hr⟩⟩
  · simp only [h, ↓reduceIte]
    have hle16 := div_523776_le16 r hr
    have hlt : (261887 + r) / 523776 < 16 := Nat.lt_of_le_of_ne hle16 h
    have hlo : ((261887 + r) / 523776) * 523776 ≤ 261887 + r := Nat.div_mul_le_self _ _
    have hhi : r ≤ 261888 + ((261887 + r) / 523776) * 523776 := div_523776_hi r
    exact ⟨hlt, mod_sub_bounds r (((261887 + r) / 523776) * 523776) hr hlo hhi⟩

/-- **Theorem (`decompose_reconstruct`)**:
Exact FIPS 204 modular reconstruction: `(r1 * 2γ₂ + r0) mod q = r mod q` for ALL `r < 8380417`,
including the `r - r0 == q - 1` wraparound branch! -/
theorem decompose_reconstruct (r : Nat) (hr : r < q) :
    let (r1, r0) := decomposeExact r
    (r1 * twoGamma2 + r0) % q = r % q := by
  unfold decomposeExact twoGamma2 q at *
  dsimp only
  by_cases h : (261887 + r) / 523776 = 16
  · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.mod_mod]
  · simp only [h, ↓reduceIte]
    have hlo : ((261887 + r) / 523776) * 523776 ≤ 261887 + r := Nat.div_mul_le_self _ _
    have hhi : r ≤ 261888 + ((261887 + r) / 523776) * 523776 := div_523776_hi r
    exact mod_sub_reconstruct r (((261887 + r) / 523776) * 523776) hr hlo hhi

private theorem decomposeExact_eq_of_eq16 (r : Nat) (h : (261887 + r) / 523776 = 16) :
    decomposeExact r = (0, r % q) := by
  unfold decomposeExact; dsimp only; rw [h]; rfl

private theorem decomposeExact_eq_of_ne16 (r : Nat) (h : (261887 + r) / 523776 ≠ 16) :
    decomposeExact r = ((261887 + r) / 523776, (q + r - ((261887 + r) / 523776) * 523776) % q) := by
  unfold decomposeExact; dsimp only; simp [h]

private theorem mod_sub_pos_iff (r m : Nat) (_hr : r < 8380417)
    (hlo : m ≤ 261887 + r) (hhi : r ≤ 261888 + m) :
    (0 < (8380417 + r - m) % 8380417 ∧ (8380417 + r - m) % 8380417 ≤ 261888) ↔ m < r := by
  by_cases hmr : m ≤ r
  · have heq : (8380417 + r - m) % 8380417 = r - m := by omega
    rw [heq]; omega
  · have heq : (8380417 + r - m) % 8380417 = 8380417 + r - m := by omega
    rw [heq]; omega

/-- **Theorem (`makeHint_useHint_exact`)**:
Exact FIPS 204 Lemma 3 / Algorithm 39–40 Hint Recovery:
For ALL `r < 8380417` and ALL small perturbations `z ∈ Z_q` with `|z^±| ≤ γ₂ = 261888`,
`UseHint(MakeHint(z, r), r) = HighBits((r + z) mod q)`! -/
theorem makeHint_useHint_exact (r z : Nat) (hr : r < q)
    (hz : z ≤ gamma2 ∨ (q - gamma2 ≤ z ∧ z < q)) :
    useHint (makeHint z r) r = highBits ((r + z) % q) := by
  unfold useHint makeHint highBits gamma2 q at *
  dsimp only
  let rz : Nat := (r + z) % 8380417
  change (let (r1, r0) := decomposeExact r;
          if (decomposeExact r).1 != (decomposeExact rz).1 then
            if 0 < r0 ∧ r0 ≤ 261888 then (r1 + 1) % 16 else (r1 + 15) % 16
          else r1) = (decomposeExact rz).1
  have hrz_lt : rz < 8380417 := Nat.mod_lt _ (by decide)
  have hrz_cases : rz = r + z ∨ 8380417 + rz = r + z := by omega
  have hkr_le16 := div_523776_le16 r hr
  have hkz_le16 := div_523776_le16 rz hrz_lt
  have hkr_lo : ((261887 + r) / 523776) * 523776 ≤ 261887 + r := Nat.div_mul_le_self _ _
  have hkr_hi : r ≤ 261888 + ((261887 + r) / 523776) * 523776 := div_523776_hi r
  have hkz_lo : ((261887 + rz) / 523776) * 523776 ≤ 261887 + rz := Nat.div_mul_le_self _ _
  have hkz_hi : rz ≤ 261888 + ((261887 + rz) / 523776) * 523776 := div_523776_hi rz
  by_cases hkr : (261887 + r) / 523776 = 16
  · rw [decomposeExact_eq_of_eq16 r hkr]
    dsimp only [q]
    by_cases hkz : (261887 + rz) / 523776 = 16
    · rw [decomposeExact_eq_of_eq16 rz hkz]; rfl
    · rw [decomposeExact_eq_of_ne16 rz hkz]; dsimp only
      by_cases hne : (0 != (261887 + rz) / 523776) = true
      · rw [hne]; simp only [↓reduceIte]
        have hrmod : r % 8380417 = r := Nat.mod_eq_of_lt hr
        rw [hrmod]
        have hr_lo16 := div_523776_eq16_lo r hkr
        have hnotpos : ¬ (0 < r ∧ r ≤ 261888) := by omega
        simp only [hnotpos, ↓reduceIte]
        have hnz : (261887 + rz) / 523776 ≠ 0 := by
          intro h0; rw [h0] at hne; exact Bool.noConfusion hne
        generalize (261887 + rz) / 523776 = kz at hkz hkz_le16 hkz_lo hkz_hi hnz ⊢
        rcases hz with hz1 | ⟨hz2, hz3⟩ <;> rcases hrz_cases with hrz | hrz <;> omega
      · have hf : (0 != (261887 + rz) / 523776) = false := Bool.eq_false_iff.mpr hne
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases h : (0 == (261887 + rz) / 523776)
        · exfalso; apply hne; simp [bne, h]
        · exact beq_iff_eq.mp h
  · rw [decomposeExact_eq_of_ne16 r hkr]
    dsimp only [q]
    have hpos := mod_sub_pos_iff r (((261887 + r) / 523776) * 523776) hr hkr_lo hkr_hi
    by_cases hkz : (261887 + rz) / 523776 = 16
    · rw [decomposeExact_eq_of_eq16 rz hkz]; dsimp only
      by_cases hne : ((261887 + r) / 523776 != 0) = true
      · rw [hne]; simp only [↓reduceIte, hpos]
        have hnz : (261887 + r) / 523776 ≠ 0 := by
          intro h0; rw [h0] at hne; exact Bool.noConfusion hne
        have hrz_lo16 := div_523776_eq16_lo rz hkz
        generalize (261887 + r) / 523776 = kr at hkr hkr_le16 hkr_lo hkr_hi hnz ⊢
        split <;> (rcases hz with hz1 | ⟨hz2, hz3⟩ <;> rcases hrz_cases with hrz | hrz <;> omega)
      · have hf : ((261887 + r) / 523776 != 0) = false := Bool.eq_false_iff.mpr hne
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases h : ((261887 + r) / 523776 == 0)
        · exfalso; apply hne; simp [bne, h]
        · exact beq_iff_eq.mp h
    · rw [decomposeExact_eq_of_ne16 rz hkz]; dsimp only
      by_cases hne : ((261887 + r) / 523776 != (261887 + rz) / 523776) = true
      · rw [hne]; simp only [↓reduceIte, hpos]
        have hneq : (261887 + r) / 523776 ≠ (261887 + rz) / 523776 := by
          intro heq; rw [heq] at hne; simp at hne
        generalize (261887 + r) / 523776 = kr at hkr hkr_le16 hkr_lo hkr_hi hneq ⊢
        generalize (261887 + rz) / 523776 = kz at hkz hkz_le16 hkz_lo hkz_hi hneq ⊢
        split <;> (rcases hz with hz1 | ⟨hz2, hz3⟩ <;> rcases hrz_cases with hrz | hrz <;> omega)
      · have hf : ((261887 + r) / 523776 != (261887 + rz) / 523776) = false := Bool.eq_false_iff.mpr hne
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases h : ((261887 + r) / 523776 == (261887 + rz) / 523776)
        · exfalso; apply hne; simp [bne, h]
        · exact beq_iff_eq.mp h

/-! ============================================================================
    SECTION 4: Constant-Time 64-Byte Challenge Hash Equality & Verify Gate Spec
    ============================================================================ -/

/-- 64-byte (512-bit) ML-DSA-87 commitment challenge hash `c_tilde` (8 x u64 LE). -/
abbrev Challenge64 :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- Constant-time 8 x u64 XOR-OR accumulator for `c_tilde` vs `c_tilde'`. -/
def ctChallengeDiff (a b : Challenge64) : BitVec 64 :=
  let (a0, a1, a2, a3, a4, a5, a6, a7) := a
  let (b0, b1, b2, b3, b4, b5, b6, b7) := b
  (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) |||
  (((a4 ^^^ b4) ||| (a5 ^^^ b5)) ||| ((a6 ^^^ b6) ||| (a7 ^^^ b7)))

private theorem bv64_or_eq_zero (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbit ⊢
      cases hx : x.getLsbD i <;> simp_all
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbit ⊢
      cases hy : y.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bv64_xor_eq_zero (x y : BitVec 64) :
    (x ^^^ y) = 0#64 ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hbit
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · rintro rfl
    exact BitVec.xor_self

/-- **Theorem (`ctChallengeEq_iff_eq`)**:
The constant-time 8 x u64 XOR-OR accumulator equals `0` iff all 64 bytes of
`c_tilde` and `c_tilde'` are identical. -/
theorem ctChallengeEq_iff_eq (a b : Challenge64) :
    ctChallengeDiff a b = 0#64 ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold ctChallengeDiff
  simp only [bv64_or_eq_zero, bv64_xor_eq_zero, Prod.mk.injEq, and_assoc]

/-- Pure specification of `ml_dsa87_verify_gate_exec`:
returns `(rc, flag)` where `rc = 0, flag = 1` iff `z_norm < 524168 ∧ hint_cnt ≤ 75 ∧ c_tilde = c_tilde'`,
else fail-closed `rc = -55, flag = 0`. -/
def verifyGateSpec (a b : Challenge64) (zNorm hintCnt : BitVec 64) : BitVec 64 × BitVec 64 :=
  let zOk : BitVec 64 := if zNorm.ult 524168#64 then 1#64 else 0#64
  let hOk : BitVec 64 := if hintCnt.ule 75#64 then 1#64 else 0#64
  let cOk : BitVec 64 := if ctChallengeDiff a b == 0#64 then 1#64 else 0#64
  let allOk : BitVec 64 := (zOk &&& hOk) &&& cOk
  let fail : BitVec 64 := 1#64 - allOk
  let rc : BitVec 64 := 0#64 - (fail * 55#64)
  (rc, allOk)

/-- **Theorem (`verifyGate_accept_iff`)**:
`verifyGateSpec` accepts (`rc = 0, flag = 1`) iff `zNorm.ult 524168#64`, `hintCnt.ule 75#64`, and `a = b`. -/
theorem verifyGate_accept_iff (a b : Challenge64) (zNorm hintCnt : BitVec 64) :
    verifyGateSpec a b zNorm hintCnt = (0#64, 1#64) ↔
      (zNorm.ult 524168#64 = true ∧ hintCnt.ule 75#64 = true ∧ a = b) := by
  unfold verifyGateSpec
  dsimp only
  cases hz : zNorm.ult 524168#64 <;>
  cases hh : hintCnt.ule 75#64 <;>
  by_cases hc : ctChallengeDiff a b = 0#64
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · have hbeq : (ctChallengeDiff a b == 0#64) = true := beq_iff_eq.mpr hc
    have hab : a = b := (ctChallengeEq_iff_eq a b).mp hc
    rw [hbeq]; simp [hab]
  · have hbeq : (ctChallengeDiff a b == 0#64) = false := beq_false_of_ne hc
    have hne : a ≠ b := fun h => hc ((ctChallengeEq_iff_eq a b).mpr h)
    rw [hbeq]; simp [hne]

/-- **Theorem (`verifyGate_rejects_norm_or_hint_or_ctilde_tamper`)**:
Any norm violation (`zNorm ≥ 524168`), hint-weight overflow (`hintCnt > 75`), or
1-bit tamper in any of the 64 bytes of `c_tilde` deterministically returns `-55` and `flag = 0`. -/
theorem verifyGate_rejects_norm_or_hint_or_ctilde_tamper
    (a b : Challenge64) (zNorm hintCnt : BitVec 64)
    (hbad : zNorm.ult 524168#64 = false ∨ hintCnt.ule 75#64 = false ∨ a ≠ b) :
    verifyGateSpec a b zNorm hintCnt = (0#64 - 55#64, 0#64) := by
  unfold verifyGateSpec
  dsimp only
  rcases hbad with hz | hh | hne
  · simp [hz]
  · cases zNorm.ult 524168#64 <;> simp [hh]
  · have hdiff : ctChallengeDiff a b ≠ 0#64 := fun h => hne ((ctChallengeEq_iff_eq a b).mp h)
    have hbeq : (ctChallengeDiff a b == 0#64) = false := beq_false_of_ne hdiff
    cases zNorm.ult 524168#64 <;> cases hintCnt.ule 75#64 <;> simp [hbeq]

/-! ============================================================================
    SECTION 5: Zero-Gap X86_64StoreWorldSem Machine-Code Certification for
               `kernels/crypto/ml_dsa87_verify_gate.nssa` (1536 bytes, 520 B stack)
    ============================================================================ -/

private def gateConsts0 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 1#64))
      (.pair (.setConst 6 8#64) (.setConst 7 16#64)))
    (.pair
      (.pair (.setConst 8 24#64) (.setConst 9 32#64))
      (.pair (.setConst 10 40#64) (.setConst 11 48#64)))

private def gateConsts1 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 12 56#64) (.setConst 13 64#64))
      (.pair (.setConst 14 72#64) (.setConst 15 80#64)))
    (.pair
      (.pair (.setConst 16 88#64) (.setConst 17 96#64))
      (.pair (.setConst 18 104#64) (.setConst 19 112#64)))

private def gateConsts2 : StoreWorldStmt :=
  .pair
    (.pair (.setConst 20 120#64) (.setConst 21 524168#64))
    (.pair (.setConst 22 75#64) (.setConst 23 55#64))

private def gateNormHint : StoreWorldStmt :=
  .pair
    (.pair (.binOp .ult 24 2 21) (.binOp .ule 25 3 22))
    (.binOp .band 26 24 25)

private def gateWord01 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 27 0 4) (.load .ram .u64 28 0 13)) (.binOp .bxor 29 27 28))
    (.pair (.pair (.load .ram .u64 30 0 6) (.load .ram .u64 31 0 14)) (.binOp .bxor 32 30 31))

private def gateWord23 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 33 0 7) (.load .ram .u64 34 0 15)) (.binOp .bxor 35 33 34))
    (.pair (.pair (.load .ram .u64 36 0 8) (.load .ram .u64 37 0 16)) (.binOp .bxor 38 36 37))

private def gateWord45 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 39 0 9) (.load .ram .u64 40 0 17)) (.binOp .bxor 41 39 40))
    (.pair (.pair (.load .ram .u64 42 0 10) (.load .ram .u64 43 0 18)) (.binOp .bxor 44 42 43))

private def gateWord67 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 45 0 11) (.load .ram .u64 46 0 19)) (.binOp .bxor 47 45 46))
    (.pair (.pair (.load .ram .u64 48 0 12) (.load .ram .u64 49 0 20)) (.binOp .bxor 50 48 49))

private def gateReduce : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .bor 51 29 32) (.binOp .bor 52 35 38))
      (.pair (.binOp .bor 53 41 44) (.binOp .bor 54 47 50)))
    (.pair
      (.pair (.binOp .bor 55 51 52) (.binOp .bor 56 53 54))
      (.binOp .bor 57 55 56))

private def gateFinalize : StoreWorldStmt :=
  .pair
    (.pair (.binOp .eq 58 57 4) (.binOp .band 59 26 58))
    (.pair
      (.pair (.store .ram .u64 1 4 59) (.binOp .sub 60 5 59))
      (.pair (.binOp .mul 61 60 23) (.binOp .sub 62 4 61)))

/-- Exact `StoreWorldProg` AST matching `kernels/crypto/ml_dsa87_verify_gate.nssa`
(`ssa_blake3 = 2da0694e96e6ef6ec25715bc4c52134d3040a44b9aa20ab3ac15a2a9c221ac02`, 63 slots). -/
def mlDsa87VerifyGateProg : StoreWorldProg where
  numSlots := 63
  frameBytes := 512
  retSlot := 62
  body :=
    .pair
      (.pair (.pair gateConsts0 gateConsts1) (.pair gateConsts2 gateNormHint))
      (.pair
        (.pair (.pair gateWord01 gateWord23) (.pair gateWord45 gateWord67))
        (.pair gateReduce gateFinalize))

/-- Exact 1536-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `kernels/crypto/ml_dsa87_verify_gate.nssa`. -/
def mlDsa87VerifyGateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x88, 0xff, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x4b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x37, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40],
  [0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x00, 0x02, 0x00, 0x00, 0x5b, 0xc3]
]

def mlDsa87VerifyGateEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 128), (1, 64)]
  hasWorldToken := true

theorem mlDsa87VerifyGateProg_validated :
    validateStoreWorldLinked mlDsa87VerifyGateProg [] mlDsa87VerifyGateChunks mlDsa87VerifyGateChunks = true := rfl

theorem mlDsa87VerifyGateProg_safe :
    checkStoreWorldSafe mlDsa87VerifyGateProg [] mlDsa87VerifyGateEntryPre = true := rfl

theorem mlDsa87VerifyGateProg_static_stack_bound :
    swStaticStackBound mlDsa87VerifyGateProg [] = 520 := rfl

def readChallenge64 (mem : Mem) (base : BitVec 64) : Challenge64 :=
  (readU64 mem base,
   readU64 mem (base + 8#64),
   readU64 mem (base + 16#64),
   readU64 mem (base + 24#64),
   readU64 mem (base + 32#64),
   readU64 mem (base + 40#64),
   readU64 mem (base + 48#64),
   readU64 mem (base + 56#64))

private theorem evalSW_pair (lt : List LinkEntry) (s1 s2 : StoreWorldStmt) (env : SlotEnv) (w : World)
    {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem mlDsa87VerifyGateProg_ast_exact (ctilde out zNorm hintCnt : BitVec 64) (mem : Mem) :
    let a := readChallenge64 mem ctilde
    let b := readChallenge64 mem (ctilde + 64#64)
    let (rc, flag) := verifyGateSpec a b zNorm hintCnt
    evalStoreWorldProg mlDsa87VerifyGateProg [] ctilde out zNorm hintCnt mem =
      (rc, writeU64 mem out flag) := by
  dsimp only
  let e0 := initSlotEnv ctilde out zNorm hintCnt
  let eC0 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot (updateSlot e0 4 0#64) 5 1#64) 6 8#64) 7 16#64)
               8 24#64) 9 32#64) 10 40#64) 11 48#64
  let eC1 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot (updateSlot eC0 12 56#64) 13 64#64) 14 72#64) 15 80#64)
               16 88#64) 17 96#64) 18 104#64) 19 112#64
  let eC2 := updateSlot (updateSlot (updateSlot (updateSlot eC1
               20 120#64) 21 524168#64) 22 75#64) 23 55#64
  let zOk : BitVec 64 := if zNorm.ult 524168#64 then 1#64 else 0#64
  let hOk : BitVec 64 := if hintCnt.ule 75#64 then 1#64 else 0#64
  let zhOk : BitVec 64 := zOk &&& hOk
  let eNH := updateSlot (updateSlot (updateSlot eC2 24 zOk) 25 hOk) 26 zhOk
  let w0 : World := { mem := mem }
  have hC0 : evalStoreWorldStmt [] gateConsts0 e0 w0 = (eC0, w0) := rfl
  have hC1 : evalStoreWorldStmt [] gateConsts1 eC0 w0 = (eC1, w0) := rfl
  have hC2 : evalStoreWorldStmt [] gateConsts2 eC1 w0 = (eC2, w0) := rfl
  have hNH : evalStoreWorldStmt [] gateNormHint eC2 w0 = (eNH, w0) := rfl

  let a0 := readU64 mem ctilde
  let b0 := readU64 mem (ctilde + 64#64)
  let x0 := a0 ^^^ b0
  let a1 := readU64 mem (ctilde + 8#64)
  let b1 := readU64 mem (ctilde + 72#64)
  let x1 := a1 ^^^ b1
  let e01 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eNH
               27 a0) 28 b0) 29 x0) 30 a1) 31 b1) 32 x1
  have h01 : evalStoreWorldStmt [] gateWord01 eNH w0 = (e01, w0) := by
    have hk0 : ctilde + 0#64 = ctilde := BitVec.add_zero ctilde
    change (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eNH
              27 (readU64 mem (ctilde + 0#64))) 28 b0)
              29 (readU64 mem (ctilde + 0#64) ^^^ b0))
              30 a1) 31 b1) 32 x1, w0) = (e01, w0)
    rw [hk0]

  let a2 := readU64 mem (ctilde + 16#64)
  let b2 := readU64 mem (ctilde + 80#64)
  let x2 := a2 ^^^ b2
  let a3 := readU64 mem (ctilde + 24#64)
  let b3 := readU64 mem (ctilde + 88#64)
  let x3 := a3 ^^^ b3
  let e23 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e01
               33 a2) 34 b2) 35 x2) 36 a3) 37 b3) 38 x3
  have h23 : evalStoreWorldStmt [] gateWord23 e01 w0 = (e23, w0) := rfl

  let a4 := readU64 mem (ctilde + 32#64)
  let b4 := readU64 mem (ctilde + 96#64)
  let x4 := a4 ^^^ b4
  let a5 := readU64 mem (ctilde + 40#64)
  let b5 := readU64 mem (ctilde + 104#64)
  let x5 := a5 ^^^ b5
  let e45 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e23
               39 a4) 40 b4) 41 x4) 42 a5) 43 b5) 44 x5
  have h45 : evalStoreWorldStmt [] gateWord45 e23 w0 = (e45, w0) := rfl

  let a6 := readU64 mem (ctilde + 48#64)
  let b6 := readU64 mem (ctilde + 112#64)
  let x6 := a6 ^^^ b6
  let a7 := readU64 mem (ctilde + 56#64)
  let b7 := readU64 mem (ctilde + 120#64)
  let x7 := a7 ^^^ b7
  let e67 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e45
               45 a6) 46 b6) 47 x6) 48 a7) 49 b7) 50 x7
  have h67 : evalStoreWorldStmt [] gateWord67 e45 w0 = (e67, w0) := rfl

  let d01 := x0 ||| x1
  let d23 := x2 ||| x3
  let d45 := x4 ||| x5
  let d67 := x6 ||| x7
  let d03 := d01 ||| d23
  let d47 := d45 ||| d67
  let diff := d03 ||| d47
  let eRed := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
                (updateSlot e67 51 d01) 52 d23) 53 d45) 54 d67) 55 d03) 56 d47) 57 diff
  have hRed : evalStoreWorldStmt [] gateReduce e67 w0 = (eRed, w0) := rfl

  let cOk : BitVec 64 := if diff == 0#64 then 1#64 else 0#64
  let allOk : BitVec 64 := zhOk &&& cOk
  let fail : BitVec 64 := 1#64 - allOk
  let failMag : BitVec 64 := fail * 55#64
  let rc : BitVec 64 := 0#64 - failMag
  let eFin := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eRed
                58 cOk) 59 allOk) 60 fail) 61 failMag) 62 rc
  let wFin : World := { mem := writeU64 mem out allOk }
  have hFin : evalStoreWorldStmt [] gateFinalize eRed w0 = (eFin, wFin) := by
    have ho0 : out + 0#64 = out := BitVec.add_zero out
    change (eFin, { mem := writeU64 mem (out + 0#64) allOk }) = (eFin, wFin)
    rw [ho0]

  have hbody : evalStoreWorldStmt [] mlDsa87VerifyGateProg.body e0 w0 = (eFin, wFin) :=
    evalSW_pair [] _ _ e0 w0
      (evalSW_pair [] _ _ e0 w0 (evalSW_pair [] _ _ e0 w0 hC0 hC1) (evalSW_pair [] _ _ eC1 w0 hC2 hNH))
      (evalSW_pair [] _ _ eNH w0
        (evalSW_pair [] _ _ eNH w0 (evalSW_pair [] _ _ eNH w0 h01 h23) (evalSW_pair [] _ _ e23 w0 h45 h67))
        (evalSW_pair [] _ _ e67 w0 hRed hFin))

  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] mlDsa87VerifyGateProg.body (initSlotEnv ctilde out zNorm hintCnt) { mem := mem } =
        (eFin, wFin) from hbody]
  have hb1 : (ctilde + 64#64) + 8#64 = ctilde + 72#64 := by bv_omega
  have hb2 : (ctilde + 64#64) + 16#64 = ctilde + 80#64 := by bv_omega
  have hb3 : (ctilde + 64#64) + 24#64 = ctilde + 88#64 := by bv_omega
  have hb4 : (ctilde + 64#64) + 32#64 = ctilde + 96#64 := by bv_omega
  have hb5 : (ctilde + 64#64) + 40#64 = ctilde + 104#64 := by bv_omega
  have hb6 : (ctilde + 64#64) + 48#64 = ctilde + 112#64 := by bv_omega
  have hb7 : (ctilde + 64#64) + 56#64 = ctilde + 120#64 := by bv_omega
  unfold verifyGateSpec readChallenge64 ctChallengeDiff
  dsimp only
  rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  rfl

/-- **Theorem (`mlDsa87VerifyGate_x86_bytes_sound`)**:
ZERO-GAP End-to-End Machine-Code Certification for `kernels/crypto/ml_dsa87_verify_gate.nssa`!
Composes `mlDsa87VerifyGateProg_validated`, `mlDsa87VerifyGateProg_safe`,
`checkStoreWorldSafe_sound`, and `validateStoreWorldLinked_sound` on the actual
1536-byte `noble-lower compile-store-world` x86-64 binary under arbitrary `havoc`
and arbitrary `stackMem0`:
  - Halts within `swStepBound` with full System V AMD64 ABI & `maxStackUsed ≤ 520`
  - Returns `0` and writes `1` to `out[0..8)` iff `||z||_inf < 524168 ∧ hint_cnt ≤ 75 ∧ c_tilde = c_tilde'`
  - Fail-closed returns `-55` and writes `0` to `out[0..8)` on ANY norm, hint, or 1-bit `c_tilde` tamper! -/
theorem mlDsa87VerifyGate_x86_bytes_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 520 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87VerifyGateEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87VerifyGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound mlDsa87VerifyGateProg [] init ∧
      post.halted = true ∧
      let a := readChallenge64 init.mem0 init.rdi
      let b := readChallenge64 init.mem0 (init.rdi + 64#64)
      let (rc, flag) := verifyGateSpec a b init.rdx init.rcx
      post.rax = rc ∧
      post.mem = writeU64 init.mem0 init.rsi flag ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 520 := by
  intro havoc
  have hsafe := checkStoreWorldSafe_sound mlDsa87VerifyGateProg [] mlDsa87VerifyGateEntryPre
    mlDsa87VerifyGateProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound mlDsa87VerifyGateProg []
    mlDsa87VerifyGateChunks mlDsa87VerifyGateChunks
    mlDsa87VerifyGateProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound mlDsa87VerifyGateProg [] ≤ stackLimit
        rw [mlDsa87VerifyGateProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87VerifyGateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := mlDsa87VerifyGateProg_ast_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  rw [hast] at hrax hmemEq
  rw [mlDsa87VerifyGateProg_static_stack_bound] at hstk
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemEq, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-- **Theorem (`mlDsa87VerifyGate_non_vacuous`)**:
Constructive non-vacuity witness showing all preconditions of
`mlDsa87VerifyGate_x86_bytes_sound` are jointly satisfiable. -/
theorem mlDsa87VerifyGate_non_vacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 ∧
      520 ≤ stackLimit ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      SWEntryPreSat mlDsa87VerifyGateEntryPre init writable := by
  let r0 : MemRange := ⟨0x10000#64, 128⟩
  let r1 : MemRange := ⟨0x20000#64, 64⟩
  let init : MemAbiInitState :=
    { rdi := 0x10000#64, rsi := 0x20000#64, rdx := 0#64, rcx := 0#64
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64
      zf0 := false, sf0 := false, of0 := false, cf0 := false
      rsp0 := 0x800008#64, retAddr := 0x400000#64
      mem0 := fun _ => 0, readable := [r0, r1] }
  refine ⟨init, [r0, r1], 1024, fun _ => 0, by decide, by omega, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [init, r0, r1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [r0, r1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp [mlDsa87VerifyGateEntryPre] at hp
    · intro p hp
      simp only [mlDsa87VerifyGateEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro p hp; simp [mlDsa87VerifyGateEntryPre] at hp
    · intro t ht; simp [mlDsa87VerifyGateEntryPre] at ht
    · intro b hb; simp [mlDsa87VerifyGateEntryPre] at hb

end NobleMlDsa87Sem
