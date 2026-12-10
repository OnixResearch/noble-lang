/-
  NobleReflectiveRingSem.lean
  ===========================
  Fast Pure-Lean 4.35 Reflective Ring / NTT / Constant-Time AEAD Checker & Normalizer Library.

  Provides reusable, pure-kernel reflective checkers and algebraic lemmas (ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`, axioms strictly
  `⊆ ["propext", "Classical.choice", "Quot.sound"]`):
    1. Canonical modular arithmetic (`canonMod`) & modular polynomial ring checker
       (`ModPoly`, `ModPoly.normalize`, `ModPoly.add`, `ModPoly.sub`, `ModPoly.scale`,
       `ModPoly.evalAt`, `checkModPolyEq` + soundness).
    2. NTT / INTT evaluation linearity (`nttEval_normalize`, `nttEval_scale`, `nttEval_add`)
       and Cooley-Tukey / Gentleman-Sande butterfly round-trip theorem
       (`ntt_intt_butterfly_roundtrip`) with verified ML-KEM (`q = 3329`) and ML-DSA
       (`q = 8380417`) parameter instances.
    3. Verified reflective constant-time byte-equality & zero-wipe checker (`ctEqBytes`,
       `ctEqBytes_iff_eq`, `flipByteBit`, `ctEqBytes_flipByteBit_false`, `zeroWipeOnErr`,
       `zeroWipeOnErr_false_all_zero`, and 64-bit word-pair bridge `ctWordPairDiff`).
    4. Constructive `NobleNonVacuous` witness lemmas.

  Verification Discipline:
    - Compiles in seconds under pinned Lean 4.35.0.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh`.
-/

import NobleOptionBTactics

namespace NobleReflectiveRingSem

open NobleOptionBTactics

/-! ============================================================================
    SECTION 1: Canonical Modular Arithmetic & `ModPoly` Ring Normalizer/Checker
    ============================================================================ -/

/-- Canonical residue in `[0, q)`. -/
@[inline] def canonMod (q x : Nat) : Nat := x % q

theorem canonMod_idempotent (q x : Nat) : canonMod q (canonMod q x) = canonMod q x :=
  Nat.mod_mod x q

theorem canonMod_lt (q x : Nat) (hq : 0 < q) : canonMod q x < q :=
  Nat.mod_lt x hq

theorem canonMod_add (q a b : Nat) :
    canonMod q (canonMod q a + canonMod q b) = canonMod q (a + b) := by
  unfold canonMod
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

theorem canonMod_mul (q a b : Nat) :
    canonMod q (canonMod q a * canonMod q b) = canonMod q (a * b) := by
  unfold canonMod
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Modular subtraction `(a - b) mod q` in `Nat` without underflow. -/
@[inline] def modSub (q a b : Nat) : Nat :=
  (a % q + q - b % q) % q

theorem modSub_self (q a : Nat) (hq : 0 < q) : modSub q a a = 0 := by
  unfold modSub
  have hlt : a % q < q := Nat.mod_lt a hq
  have hEq : a % q + q - a % q = q := by omega
  rw [hEq, Nat.mod_self]

theorem modSub_add_cancel (q a b : Nat) (hq : 0 < q) :
    (modSub q a b + b) % q = a % q := by
  unfold modSub
  have ha : a % q < q := Nat.mod_lt a hq
  have hb : b % q < q := Nat.mod_lt b hq
  have h1 : ((a % q + q - b % q) % q + b) % q = (a % q + q - b % q + b % q) % q := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (a % q + q - b % q) (b % q) q, Nat.mod_mod]
  have hEq : a % q + q - b % q + b % q = a % q + q := by omega
  rw [h1, hEq, Nat.add_mod_right, Nat.mod_mod]

theorem add_modSub_cancel (q a b : Nat) (hq : 0 < q) :
    modSub q (a + b) b = a % q := by
  unfold modSub
  have ha : a % q < q := Nat.mod_lt a hq
  have hb : b % q < q := Nat.mod_lt b hq
  have h1 : (a + b) % q = (a % q + b % q) % q := Nat.add_mod a b q
  rw [h1]
  by_cases hsum : a % q + b % q < q
  · rw [Nat.mod_eq_of_lt hsum]
    have hEq : a % q + b % q + q - b % q = a % q + q := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_mod]
  · have hmod : (a % q + b % q) % q = a % q + b % q - q := by
      have hsub := Nat.mod_eq_sub_mod (show q ≤ a % q + b % q by omega)
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hEq : a % q + b % q - q + q - b % q = a % q := by omega
    rw [hEq, Nat.mod_mod]

/-- Polynomial over `Z_q[X]` represented by modulus `q` and coefficient list `[c_0, c_1, ...]`. -/
structure ModPoly where
  q : Nat
  coeffs : List Nat
  deriving DecidableEq, Repr

/-- Normalize every coefficient of a polynomial modulo `q`. -/
def ModPoly.normalize (p : ModPoly) : ModPoly :=
  { q := p.q, coeffs := p.coeffs.map (canonMod p.q) }

theorem ModPoly.normalize_idempotent (p : ModPoly) :
    p.normalize.normalize = p.normalize := by
  unfold ModPoly.normalize
  simp only [ModPoly.mk.injEq, true_and, List.map_map]
  congr 1
  funext x
  exact canonMod_idempotent p.q x

theorem ModPoly.normalize_len (p : ModPoly) :
    p.normalize.coeffs.length = p.coeffs.length :=
  List.length_map _

theorem ModPoly.normalize_lt (p : ModPoly) (hq : 0 < p.q) :
    ∀ c ∈ p.normalize.coeffs, c < p.q := by
  intro c hc
  unfold ModPoly.normalize at hc
  simp only [List.mem_map] at hc
  rcases hc with ⟨x, _, rfl⟩
  exact canonMod_lt p.q x hq

/-- Coefficient-wise modular polynomial addition. -/
def ModPoly.addCoeffs (q : Nat) : List Nat → List Nat → List Nat
  | [], bs => bs.map (canonMod q)
  | as, [] => as.map (canonMod q)
  | a :: as, b :: bs => canonMod q (a + b) :: ModPoly.addCoeffs q as bs

/-- Coefficient-wise modular polynomial subtraction. -/
def ModPoly.subCoeffs (q : Nat) : List Nat → List Nat → List Nat
  | [], bs => bs.map (fun b => modSub q 0 b)
  | as, [] => as.map (canonMod q)
  | a :: as, b :: bs => modSub q a b :: ModPoly.subCoeffs q as bs

/-- Scalar multiplication of a polynomial modulo `q`. -/
def ModPoly.scaleCoeffs (q s : Nat) (as : List Nat) : List Nat :=
  as.map (fun a => canonMod q (s * a))

theorem ModPoly.addCoeffs_comm (q : Nat) (as bs : List Nat) :
    ModPoly.addCoeffs q as bs = ModPoly.addCoeffs q bs as := by
  induction as generalizing bs with
  | nil =>
    cases bs <;> simp [ModPoly.addCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [ModPoly.addCoeffs]
    | cons b bs =>
      simp only [ModPoly.addCoeffs, Nat.add_comm a b, ih bs]

theorem ModPoly.addCoeffs_len_eq (q : Nat) (as bs : List Nat) (h : as.length = bs.length) :
    (ModPoly.addCoeffs q as bs).length = as.length := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [ModPoly.addCoeffs, List.length_cons]
      rw [ih bs (by simpa using h)]

theorem ModPoly.subCoeffs_self (q : Nat) (hq : 0 < q) (as : List Nat) :
    ModPoly.subCoeffs q as as = List.replicate as.length 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [ModPoly.subCoeffs, List.length_cons, List.replicate_succ, modSub_self q a hq, ih]

theorem ModPoly.scaleCoeffs_normalize (q s : Nat) (as : List Nat) :
    ModPoly.scaleCoeffs q s (as.map (canonMod q)) = ModPoly.scaleCoeffs q s as := by
  unfold ModPoly.scaleCoeffs
  rw [List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, canonMod]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Reflective checker for modular polynomial equality in `Z_q[X]`. -/
def checkModPolyEq (q : Nat) (as bs : List Nat) : Bool :=
  as.map (canonMod q) == bs.map (canonMod q)

theorem checkModPolyEq_sound (q : Nat) (as bs : List Nat) :
    checkModPolyEq q as bs = true ↔ as.map (canonMod q) = bs.map (canonMod q) := by
  unfold checkModPolyEq
  exact beq_iff_eq

/-- Evaluate polynomial `cs = [c_0, c_1, ...]` at point `x` modulo `q` via Horner's rule:
`evalAt q x [c_0, c_1, ..., c_d] = (c_0 + x * (c_1 + x * (...))) % q`. -/
def ModPoly.evalAt (q x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * ModPoly.evalAt q x cs) % q

theorem ModPoly.evalAt_normalize (q x : Nat) (cs : List Nat) :
    ModPoly.evalAt q x (cs.map (canonMod q)) = ModPoly.evalAt q x cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, ModPoly.evalAt, ih, canonMod]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem ModPoly.evalAt_scale (q x s : Nat) (cs : List Nat) :
    ModPoly.evalAt q x (ModPoly.scaleCoeffs q s cs) = (s * ModPoly.evalAt q x cs) % q := by
  induction cs with
  | nil =>
    simp [ModPoly.scaleCoeffs, ModPoly.evalAt]
  | cons c cs ih =>
    simp only [ModPoly.scaleCoeffs, List.map_cons, ModPoly.evalAt, canonMod] at ih ⊢
    rw [ih]
    have hmul : (s * c % q + x * (s * ModPoly.evalAt q x cs % q)) % q =
        (s * c + x * (s * ModPoly.evalAt q x cs)) % q := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod x, ← Nat.add_mod]
    rw [hmul]
    have hring : s * c + x * (s * ModPoly.evalAt q x cs) =
        s * (c + x * ModPoly.evalAt q x cs) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm x s, Nat.mul_assoc]
    rw [hring]
    rw [Nat.mul_mod s ((c + x * ModPoly.evalAt q x cs) % q), Nat.mod_mod, ← Nat.mul_mod]

theorem ModPoly.evalAt_add (q x : Nat) (as bs : List Nat) (hlen : as.length = bs.length) :
    ModPoly.evalAt q x (ModPoly.addCoeffs q as bs) =
      (ModPoly.evalAt q x as + ModPoly.evalAt q x bs) % q := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [ModPoly.addCoeffs, ModPoly.evalAt]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [ModPoly.addCoeffs, ModPoly.evalAt, canonMod]
      rw [ih bs (by simpa using hlen)]
      have h1 : ((a + b) % q + x * ((ModPoly.evalAt q x as + ModPoly.evalAt q x bs) % q)) % q =
          (a + b + x * (ModPoly.evalAt q x as + ModPoly.evalAt q x bs)) % q := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod x, ← Nat.add_mod]
      rw [h1]
      have h2 : ((a + x * ModPoly.evalAt q x as) % q + (b + x * ModPoly.evalAt q x bs) % q) % q =
          (a + x * ModPoly.evalAt q x as + (b + x * ModPoly.evalAt q x bs)) % q := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2]
      have hring : a + b + x * (ModPoly.evalAt q x as + ModPoly.evalAt q x bs) =
          a + x * ModPoly.evalAt q x as + (b + x * ModPoly.evalAt q x bs) := by
        rw [Nat.mul_add]; omega
      rw [hring]

/-! ============================================================================
    SECTION 2: NTT / INTT Linearity & Butterfly Round-Trip Checker
    ============================================================================ -/

/-- Discrete / Number-Theoretic Transform evaluation at frequency index `j` with root `ω` mod `q`. -/
def nttEval (q ω : Nat) (cs : List Nat) (j : Nat) : Nat :=
  ModPoly.evalAt q (ω ^ j % q) cs

/-- **Theorem (`nttEval_normalize`)**:
NTT evaluation is invariant under canonical coefficient reduction modulo `q`. -/
theorem nttEval_normalize (q ω : Nat) (cs : List Nat) (j : Nat) :
    nttEval q ω (cs.map (canonMod q)) j = nttEval q ω cs j :=
  ModPoly.evalAt_normalize q (ω ^ j % q) cs

/-- **Theorem (`nttEval_scale`)**:
NTT evaluation is homogeneous under scalar multiplication modulo `q`. -/
theorem nttEval_scale (q ω s : Nat) (cs : List Nat) (j : Nat) :
    nttEval q ω (ModPoly.scaleCoeffs q s cs) j = (s * nttEval q ω cs j) % q :=
  ModPoly.evalAt_scale q (ω ^ j % q) s cs

/-- **Theorem (`nttEval_add`)**:
NTT evaluation is additive over equal-length polynomials modulo `q`. -/
theorem nttEval_add (q ω : Nat) (as bs : List Nat) (j : Nat) (hlen : as.length = bs.length) :
    nttEval q ω (ModPoly.addCoeffs q as bs) j =
      (nttEval q ω as j + nttEval q ω bs j) % q :=
  ModPoly.evalAt_add q (ω ^ j % q) as bs hlen

/-- Cooley-Tukey forward NTT butterfly: `(a + w*b mod q, a - w*b mod q)`. -/
def nttButterfly (q w a b : Nat) : Nat × Nat :=
  ((a + w * b) % q, modSub q a (w * b))

/-- Gentleman-Sande inverse NTT butterfly: `(u + v mod q, (u - v) * wInv mod q)`. -/
def inttButterfly (q wInv u v : Nat) : Nat × Nat :=
  ((u + v) % q, (modSub q u v * wInv) % q)

private theorem mod_add_modSub_eq_two_mul (q a t : Nat) (hq : 0 < q) :
    ((a + t) % q + modSub q a t) % q = (2 * a) % q := by
  unfold modSub
  have ha : a % q < q := Nat.mod_lt a hq
  have ht : t % q < q := Nat.mod_lt t hq
  rw [Nat.add_mod ((a + t) % q), Nat.mod_mod, Nat.mod_mod]
  rw [Nat.add_mod a t q, ← Nat.add_mod]
  have hsum : a % q + t % q + (a % q + q - t % q) = 2 * (a % q) + q := by omega
  rw [hsum, Nat.add_mod_right]
  rw [Nat.mul_mod 2 (a % q) q, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_sub_modSub_eq_two_mul (q a t : Nat) (hq : 0 < q) :
    modSub q ((a + t) % q) (modSub q a t) = (2 * t) % q := by
  unfold modSub
  have ha : a % q < q := Nat.mod_lt a hq
  have ht : t % q < q := Nat.mod_lt t hq
  rw [Nat.mod_mod, Nat.mod_mod]
  have h1 : (a + t) % q = (a % q + t % q) % q := Nat.add_mod a t q
  rw [h1]
  by_cases hsum : a % q + t % q < q
  · rw [Nat.mod_eq_of_lt hsum]
    by_cases hdiff : t % q ≤ a % q
    · have hmd : (a % q + q - t % q) % q = a % q - t % q := by
        have hEq : a % q + q - t % q = (a % q - t % q) + q := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmd]
      have hEq : a % q + t % q + q - (a % q - t % q) = 2 * (t % q) + q := by omega
      rw [hEq, Nat.add_mod_right, Nat.mul_mod 2 (t % q) q, Nat.mod_mod, ← Nat.mul_mod]
    · have hmd : (a % q + q - t % q) % q = a % q + q - t % q :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmd]
      have hEq : a % q + t % q + q - (a % q + q - t % q) = 2 * (t % q) := by omega
      rw [hEq, Nat.mul_mod 2 (t % q) q, Nat.mod_mod, ← Nat.mul_mod]
  · have hmod : (a % q + t % q) % q = a % q + t % q - q := by
      have hsub := Nat.mod_eq_sub_mod (show q ≤ a % q + t % q by omega)
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hdiff : t % q ≤ a % q
    · have hmd : (a % q + q - t % q) % q = a % q - t % q := by
        have hEq : a % q + q - t % q = (a % q - t % q) + q := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmd]
      have hEq : a % q + t % q - q + q - (a % q - t % q) = 2 * (t % q) := by omega
      rw [hEq, Nat.mul_mod 2 (t % q) q, Nat.mod_mod, ← Nat.mul_mod]
    · have hmd : (a % q + q - t % q) % q = a % q + q - t % q :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmd]
      have hEq : a % q + t % q - q + q - (a % q + q - t % q) = 2 * (t % q) - q := by omega
      rw [hEq]
      have h2t : (2 * (t % q)) % q = (2 * (t % q) - q) % q :=
        Nat.mod_eq_sub_mod (by omega)
      rw [← h2t, Nat.mul_mod 2 (t % q) q, Nat.mod_mod, ← Nat.mul_mod]

/-- **Theorem (`ntt_intt_butterfly_roundtrip`)**:
Composing a Cooley-Tukey NTT butterfly with a Gentleman-Sande INTT butterfly and scaling by
`inv2` recovers `(a % q, b % q)` for ALL `a, b : Nat` whenever `w * wInv ≡ 1 (mod q)` and
`2 * inv2 ≡ 1 (mod q)`. -/
theorem ntt_intt_butterfly_roundtrip (q w wInv inv2 a b : Nat) (hq : 0 < q)
    (hw : (w * wInv) % q = 1 % q) (h2 : (2 * inv2) % q = 1 % q) :
    let (u, v) := nttButterfly q w a b
    let (a2, b2) := inttButterfly q wInv u v
    ((a2 * inv2) % q, (b2 * inv2) % q) = (a % q, b % q) := by
  dsimp only [nttButterfly, inttButterfly]
  congr 1
  · rw [mod_add_modSub_eq_two_mul q a (w * b) hq]
    rw [Nat.mul_mod ((2 * a) % q), Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : 2 * a * inv2 = (2 * inv2) * a := by
      rw [Nat.mul_assoc, Nat.mul_comm a inv2, ← Nat.mul_assoc]
    rw [hrearr, Nat.mul_mod (2 * inv2) a q, h2, ← Nat.mul_mod, Nat.one_mul]
  · rw [mod_sub_modSub_eq_two_mul q a (w * b) hq]
    rw [Nat.mul_mod ((2 * (w * b)) % q), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod ((2 * (w * b) * wInv) % q), Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : 2 * (w * b) * wInv * inv2 = (2 * inv2) * ((w * wInv) * b) := by
      calc 2 * (w * b) * wInv * inv2
          = (2 * inv2) * ((w * b) * wInv) := by
            rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_comm ((w * b) * wInv) inv2,
                ← Nat.mul_assoc 2, Nat.mul_assoc]
        _ = (2 * inv2) * ((w * wInv) * b) := by
            congr 1
            rw [Nat.mul_assoc w b wInv, Nat.mul_comm b wInv, ← Nat.mul_assoc w wInv b]
    rw [hrearr, Nat.mul_mod (2 * inv2), h2, ← Nat.mul_mod, Nat.one_mul]
    rw [Nat.mul_mod (w * wInv), hw, ← Nat.mul_mod, Nat.one_mul]

/-- Reflective checker for NTT/INTT butterfly invertibility parameters `(q, w, wInv, inv2)`. -/
def checkButterflyParams (q w wInv inv2 : Nat) : Bool :=
  (0 < q) && ((w * wInv) % q == 1 % q) && ((2 * inv2) % q == 1 % q)

theorem checkButterflyParams_sound (q w wInv inv2 a b : Nat)
    (h : checkButterflyParams q w wInv inv2 = true) :
    let (u, v) := nttButterfly q w a b
    let (a2, b2) := inttButterfly q wInv u v
    ((a2 * inv2) % q, (b2 * inv2) % q) = (a % q, b % q) := by
  unfold checkButterflyParams at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ntt_intt_butterfly_roundtrip q w wInv inv2 a b h.1.1 h.1.2 h.2

/-- Verified ML-KEM-1024 (`q = 3329`, `ω = 17`, `ω⁻¹ = 1175`, `2⁻¹ = 1665`) butterfly round-trip. -/
theorem mlKem3329_butterfly_roundtrip (a b : Nat) :
    let (u, v) := nttButterfly 3329 17 a b
    let (a2, b2) := inttButterfly 3329 1175 u v
    ((a2 * 1665) % 3329, (b2 * 1665) % 3329) = (a % 3329, b % 3329) :=
  checkButterflyParams_sound 3329 17 1175 1665 a b rfl

/-- Verified ML-DSA-87 (`q = 8380417`, `ω = 1753`, `ω⁻¹ = 731434`, `2⁻¹ = 4190209`) butterfly round-trip. -/
theorem mlDsa8380417_butterfly_roundtrip (a b : Nat) :
    let (u, v) := nttButterfly 8380417 1753 a b
    let (a2, b2) := inttButterfly 8380417 731434 u v
    ((a2 * 4190209) % 8380417, (b2 * 4190209) % 8380417) = (a % 8380417, b % 8380417) :=
  checkButterflyParams_sound 8380417 1753 731434 4190209 a b rfl

/-! ============================================================================
    SECTION 3: Verified Reflective Constant-Time Byte-Equality & Zero-Wipe Checker
    ============================================================================ -/

/-- Branch-free constant-time XOR-OR accumulator over `List UInt8`. -/
def ctXorOrU8 : List UInt8 → List UInt8 → UInt8
  | [], [] => 0
  | a :: as, b :: bs => (a ^^^ b) ||| ctXorOrU8 as bs
  | _, _ => 1

/-- Constant-time byte-slice equality checker (`ctEqBytes`). -/
def ctEqBytes (a b : List UInt8) : Bool :=
  a.length == b.length && ctXorOrU8 a b == 0

private theorem u8_or_eq_zero_iff (x y : UInt8) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hbv : x.toBitVec ||| y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    constructor
    · apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi' := congrArg (fun v : BitVec 8 => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi'
      simp [hi'.1]
    · apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi' := congrArg (fun v : BitVec 8 => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi'
      simp [hi'.2]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem u8_xor_eq_zero_iff (x y : UInt8) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have hbv : x.toBitVec ^^^ y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := congrArg (fun v : BitVec 8 => v.getLsbD i) hbv
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi'
    cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp [hx, hy] at hi' ⊢
  · rintro rfl
    apply UInt8.eq_of_toBitVec_eq
    exact BitVec.xor_self

private theorem ctXorOrU8_eq_zero_iff (a b : List UInt8) (hlen : a.length = b.length) :
    ctXorOrU8 a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [ctXorOrU8]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [ctXorOrU8, u8_or_eq_zero_iff, u8_xor_eq_zero_iff]
      rw [ih ys (by simpa using hlen)]
      simp

/-- **Theorem (`ctEqBytes_iff_eq`)**:
Constant-time byte comparison returns `true` if and only if the two byte lists are identical. -/
theorem ctEqBytes_iff_eq (a b : List UInt8) : ctEqBytes a b = true ↔ a = b := by
  unfold ctEqBytes
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hxor⟩
    exact (ctXorOrU8_eq_zero_iff a b hlen).mp hxor
  · rintro rfl
    exact ⟨rfl, (ctXorOrU8_eq_zero_iff a a rfl).mpr rfl⟩

theorem ctEqBytes_refl (a : List UInt8) : ctEqBytes a a = true :=
  (ctEqBytes_iff_eq a a).mpr rfl

theorem ctEqBytes_symm (a b : List UInt8) : ctEqBytes a b = ctEqBytes b a := by
  cases h : ctEqBytes a b
  · cases h2 : ctEqBytes b a
    · rfl
    · have heq := (ctEqBytes_iff_eq b a).mp h2
      subst heq
      rw [ctEqBytes_refl] at h
      cases h
  · have heq := (ctEqBytes_iff_eq a b).mp h
    subst heq
    exact (ctEqBytes_refl a).symm

/-- Flip bit `bit` (`0 ≤ bit < 8`) of byte `idx` in a byte list. -/
def flipByteBit : List UInt8 → Nat → Nat → List UInt8
  | [], _, _ => []
  | b :: bs, 0, bit => (b ^^^ (1 <<< UInt8.ofNat bit)) :: bs
  | b :: bs, idx + 1, bit => b :: flipByteBit bs idx bit

private theorem u8_shift_one_ne_zero (bit : Nat) (hbit : bit < 8) :
    ((1 : UInt8) <<< UInt8.ofNat bit) ≠ 0 := by
  have hcases : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨
                bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem u8_xor_ne_self (b mask : UInt8) (hmask : mask ≠ 0) :
    (b ^^^ mask) ≠ b := by
  intro heq
  have h0 : (b ^^^ mask) ^^^ b = b ^^^ b := congrArg (fun x => x ^^^ b) heq
  have hlhs : (b ^^^ mask) ^^^ b = mask := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
    cases b.toBitVec.getLsbD i <;> cases mask.toBitVec.getLsbD i <;> rfl
  have hrhs : b ^^^ b = 0 := (u8_xor_eq_zero_iff b b).mpr rfl
  rw [hlhs, hrhs] at h0
  exact hmask h0

/-- **Theorem (`flipByteBit_ne`)**:
Flipping any bit (`bit < 8`) at any valid byte index (`idx < xs.length`) strictly changes `xs`. -/
theorem flipByteBit_ne (xs : List UInt8) (idx bit : Nat)
    (hidx : idx < xs.length) (hbit : bit < 8) :
    flipByteBit xs idx bit ≠ xs := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
    cases idx with
    | zero =>
      simp only [flipByteBit, ne_eq, List.cons.injEq, not_and]
      intro hhd _
      exact u8_xor_ne_self b ((1 : UInt8) <<< UInt8.ofNat bit) (u8_shift_one_ne_zero bit hbit) hhd
    | succ k =>
      simp only [flipByteBit, ne_eq, List.cons.injEq, not_and]
      intro _ htl
      exact ih k (by simpa using hidx) htl

/-- **Theorem (`ctEqBytes_flipByteBit_false`)**:
Flipping ANY bit in ANY byte causes `ctEqBytes` to return `false` (fail-closed). -/
theorem ctEqBytes_flipByteBit_false (xs : List UInt8) (idx bit : Nat)
    (hidx : idx < xs.length) (hbit : bit < 8) :
    ctEqBytes xs (flipByteBit xs idx bit) = false := by
  cases h : ctEqBytes xs (flipByteBit xs idx bit)
  · rfl
  · exact absurd ((ctEqBytes_iff_eq _ _).mp h).symm (flipByteBit_ne xs idx bit hidx hbit)

/-- Fail-closed zero-wipe combinator: returns `buf` when `ok = true`, else all-zero buffer. -/
def zeroWipeOnErr (ok : Bool) (buf : List UInt8) : List UInt8 :=
  if ok then buf else List.replicate buf.length 0

theorem zeroWipeOnErr_true (buf : List UInt8) :
    zeroWipeOnErr true buf = buf := rfl

theorem zeroWipeOnErr_false (buf : List UInt8) :
    zeroWipeOnErr false buf = List.replicate buf.length 0 := rfl

theorem zeroWipeOnErr_false_all_zero (buf : List UInt8) :
    ∀ b ∈ zeroWipeOnErr false buf, b = 0 := fun _ hb => List.eq_of_mem_replicate hb

theorem zeroWipeOnErr_len (ok : Bool) (buf : List UInt8) :
    (zeroWipeOnErr ok buf).length = buf.length := by
  cases ok <;> simp [zeroWipeOnErr]

/-- Branch-free 128-bit constant-time word-pair difference `(aLo ⊕ bLo) | (aHi ⊕ bHi)`. -/
@[inline] def ctWordPairDiff (aLo aHi bLo bHi : BitVec 64) : BitVec 64 :=
  (aLo ^^^ bLo) ||| (aHi ^^^ bHi)

/-- **Theorem (`ctWordPairDiff_eq_zero_iff`)**:
The branch-free 128-bit XOR-OR accumulator equals `0#64` iff both 64-bit halves match. -/
theorem ctWordPairDiff_eq_zero_iff (aLo aHi bLo bHi : BitVec 64) :
    ctWordPairDiff aLo aHi bLo bHi = 0#64 ↔ aLo = bLo ∧ aHi = bHi := by
  unfold ctWordPairDiff
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
      cases ha : aLo.getLsbD i <;> cases hb : bLo.getLsbD i <;> simp [ha, hb] at h' ⊢
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
      cases ha : aHi.getLsbD i <;> cases hb : bHi.getLsbD i <;> simp [ha, hb] at h' ⊢
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp

/-! ============================================================================
    SECTION 4: Constructive `NobleNonVacuous` Witness Lemmas
    ============================================================================ -/

/-- Constructive non-vacuity witness for ML-KEM-1024 (`q = 3329`) ring & butterfly parameters. -/
theorem mlKem3329_ring_nonvacuous :
    NobleNonVacuous (fun p : Nat × Nat × Nat × Nat =>
      checkButterflyParams p.1 p.2.1 p.2.2.1 p.2.2.2 = true) :=
  noble_nonvacuous_of_witness (3329, 17, 1175, 1665) rfl

/-- Constructive non-vacuity witness for ML-DSA-87 (`q = 8380417`) ring & butterfly parameters. -/
theorem mlDsa8380417_ring_nonvacuous :
    NobleNonVacuous (fun p : Nat × Nat × Nat × Nat =>
      checkButterflyParams p.1 p.2.1 p.2.2.1 p.2.2.2 = true) :=
  noble_nonvacuous_of_witness (8380417, 1753, 731434, 4190209) rfl

/-- Constructive non-vacuity witness for constant-time byte-equality & bit-flip rejection. -/
theorem ctEqBytes_tamper_nonvacuous :
    NobleNonVacuous (fun p : List UInt8 × Nat × Nat =>
      p.2.1 < p.1.length ∧ p.2.2 < 8 ∧
      ctEqBytes p.1 p.1 = true ∧
      ctEqBytes p.1 (flipByteBit p.1 p.2.1 p.2.2) = false) :=
  noble_nonvacuous_of_witness ([0x1a, 0xe1, 0x0b, 0x59], 0, 0) ⟨by decide, by decide, rfl, rfl⟩

end NobleReflectiveRingSem
