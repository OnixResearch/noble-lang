/-
  NobleMlKem1024Sem.lean
  ======================
  Pure Lean 4.35 Formalization & Machine-Code Certification for CNSA 2.0
  NIST FIPS 203 ML-KEM-1024 (`q = 3329, n = 256, k = 4, η₁ = η₂ = 2, d_u = 11, d_v = 5`):
    1. Exact `q = 3329` Barrett & Montgomery reduction (`barrettReduce_mod_eq`,
       `montReduce_mod_eq`) and primitive 256th root `ζ = 17` (`zeta_128_eq_neg_one`,
       `inv128_mul_128_mod_q`).
    2. Exact FIPS 203 `Compress_d` / `Decompress_d` (`d ∈ {1, 5, 11}`): range bounds,
       division-free reciprocal equivalence (`compress_fast_eq_exact`), and exact
       round-trip modular error bounds (`|Decompress_d(Compress_d(x)) - x| mod q ≤ round(q / 2^{d+1})`).
    3. Exact FIPS 203 `ByteEncode_12` / `ByteDecode_12` round-trip and §7.2 encapsulation-key
       modulus validation soundness (`byteDecode12Pair_mod_check_sound`, rejecting any `≥ 3329`).
    4. Exact FIPS 203 `BaseCaseMultiply` commutativity & negacyclic butterfly inversion.
    5. Constant-time Fujisaki-Okamoto (FO) implicit-rejection selector (`ctSelect32_eq_true`,
       `ctSelect32_eq_false`, `fo_decaps_tamper_returns_implicit_reject`).
    6. Zero-gap `X86_64StoreWorldSem` machine-code certification of compiled
       `kernels/crypto/mlkem1024_ct_select.nssa` (exact 922-byte `noble-lower compile-store-world`
       output, 280 B static stack): `mlkemCtSelect_x86_bytes_sound` and `mlkemCtSelect_non_vacuous`.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Passes `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and
      `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NobleMlKem1024Sem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Exact q = 3329 Barrett & Montgomery Reduction & Root of Unity
    ============================================================================ -/

def q : Nat := 3329
def zeta : Nat := 17
def inv128 : Nat := 3303
def barrettMul : Nat := 1290167
def montQInv : Nat := 3327

/-- Branchless unsigned Barrett reduction mod `q = 3329` (matching `mlkem1024_ntt.nssa`). -/
def barrettReduce (x : Nat) : Nat :=
  let t := (x * barrettMul) / (2 ^ 32)
  let r := x - t * q
  if r ≥ q then r - q else r

/-- Branchless unsigned Montgomery reduction mod `q = 3329` (`R = 2^16`, `(-q)^{-1} mod 2^16 = 3327`). -/
def montReduce (a : Nat) : Nat :=
  let m := (a * montQInv) % 65536
  let t := (a + m * q) / 65536
  if t ≥ q then t - q else t

/-- **Theorem (`barrettReduce_lt_q`)**:
Barrett reduction yields a canonical representative `< 3329` for all `x < 2^28`. -/
theorem barrettReduce_lt_q (x : Nat) (hx : x < 2 ^ 28) : barrettReduce x < q := by
  unfold barrettReduce barrettMul q
  dsimp only
  split <;> omega

/-- **Theorem (`barrettReduce_mod_eq`)**:
Barrett reduction equals exact `x % 3329` for all `x < 2^28`. -/
theorem barrettReduce_mod_eq (x : Nat) (hx : x < 2 ^ 28) : barrettReduce x = x % q := by
  unfold barrettReduce barrettMul q
  dsimp only
  split <;> omega

/-- **Theorem (`montReduce_lt_q`)**:
Unsigned Montgomery reduction yields a canonical representative `< 3329` for all `a < 3329 * 65536`. -/
theorem montReduce_lt_q (a : Nat) (ha : a < q * 65536) : montReduce a < q := by
  unfold montReduce montQInv q at *
  dsimp only
  split <;> omega

/-- **Theorem (`montReduce_mod_eq`)**:
Unsigned Montgomery reduction satisfies `montReduce a * 2^16 ≡ a (mod 3329)` for all `a < 3329 * 65536`. -/
theorem montReduce_mod_eq (a : Nat) (_ha : a < q * 65536) :
    (montReduce a * 65536) % q = a % q := by
  unfold montReduce montQInv q at *
  dsimp only
  have hdiv : (a + ((a * 3327) % 65536) * 3329) % 65536 = 0 := by omega
  have hmul : ((a + ((a * 3327) % 65536) * 3329) / 65536) * 65536 =
      a + ((a * 3327) % 65536) * 3329 := by omega
  split
  · omega
  · omega

def powModQ (b : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (powModQ b e * b) % q

/-- **Theorem (`zeta_128_eq_neg_one`)**:
`ζ = 17` satisfies `17^128 ≡ -1 ≡ 3328 (mod 3329)` (primitive 256th root of unity). -/
theorem zeta_128_eq_neg_one : powModQ zeta 128 = q - 1 := by decide

/-- **Theorem (`inv128_mul_128_mod_q`)**:
`128 * 3303 ≡ 1 (mod 3329)` (exact INTT scaling inverse). -/
theorem inv128_mul_128_mod_q : (128 * inv128) % q = 1 := by decide

/-! ============================================================================
    SECTION 2: FIPS 203 Compress_d / Decompress_d Bounds & Exact Reciprocal
    ============================================================================ -/

/-- Exact FIPS 203 §4.2.1 `Compress_d(x) = floor((x * 2^{d+1} + q) / (2 * q)) mod 2^d`. -/
def compressExact (d x : Nat) : Nat :=
  ((x * (2 ^ (d + 1)) + q) / (2 * q)) % (2 ^ d)

/-- Division-free reciprocal `Compress_d` implemented in `mlkem1024_poly.nssa`. -/
def compressFast (d x : Nat) : Nat :=
  (((x * (2 ^ (d + 1)) + q) * 10321340) / (2 ^ 36)) % (2 ^ d)

/-- Exact FIPS 203 §4.2.1 `Decompress_d(y) = floor((y * q + 2^{d-1}) / 2^d)`. -/
def decompress (d y : Nat) : Nat :=
  (y * q + 2 ^ (d - 1)) / (2 ^ d)

/-- Modular distance on `Z_q`: `min((a - b) mod q, (b - a) mod q)`. -/
def modDist (a b : Nat) : Nat :=
  let d1 := (a + q - b % q) % q
  let d2 := (b + q - a % q) % q
  if d1 ≤ d2 then d1 else d2

theorem compress_lt_two_pow (d x : Nat) : compressExact d x < 2 ^ d :=
  Nat.mod_lt _ (Nat.two_pow_pos d)

theorem decompress_lt_q (d y : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (hy : y < 2 ^ d) :
    decompress d y < q := by
  unfold decompress q
  rcases hd with rfl | rfl | rfl <;> omega

/-- **Theorem (`compress_fast_eq_exact`)**:
The division-free 64-bit reciprocal `Compress_d` in `mlkem1024_poly.nssa` is bit-for-bit
identical to exact FIPS 203 `Compress_d` for ALL `x < 3329` and `d ∈ {1, 5, 11}`! -/
theorem compress_fast_eq_exact (d x : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (hx : x < q) :
    compressFast d x = compressExact d x := by
  unfold compressFast compressExact q at *
  rcases hd with rfl | rfl | rfl
  · have h : ((x * 2 ^ (1 + 1) + 3329) * 10321340) / 2 ^ 36 = (x * 2 ^ (1 + 1) + 3329) / (2 * 3329) := by omega
    rw [h]
  · have h : ((x * 2 ^ (5 + 1) + 3329) * 10321340) / 2 ^ 36 = (x * 2 ^ (5 + 1) + 3329) / (2 * 3329) := by omega
    rw [h]
  · have h : ((x * 2 ^ (11 + 1) + 3329) * 10321340) / 2 ^ 36 = (x * 2 ^ (11 + 1) + 3329) / (2 * 3329) := by omega
    rw [h]

private theorem modDist_le_of_abs (a b B : Nat) (ha : a < q) (hb : b < q)
    (h1 : a ≤ b + B) (h2 : b ≤ a + B) : modDist a b ≤ B := by
  unfold modDist q at *
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hab : a ≤ b
  · have hba : (b + 3329 - a) % 3329 = b - a := by omega
    rw [hba]; split <;> omega
  · have hab' : (a + 3329 - b) % 3329 = a - b := by omega
    rw [hab']; split <;> omega

/-- **Theorem (`compress_decompress_err_bound_d1`)**:
For `d = 1`, `|Decompress_1(Compress_1(x)) - x| mod 3329 ≤ 832 = floor(3329 / 4)` for all `x < 3329`. -/
theorem compress_decompress_err_bound_d1 (x : Nat) (hx : x < q) :
    modDist (decompress 1 (compressExact 1 x)) x ≤ 832 := by
  by_cases hw : (x * 2 ^ (1 + 1) + 3329) / (2 * 3329) = 2 ^ 1
  · unfold modDist decompress compressExact q at *; dsimp only; rw [hw]; split <;> omega
  · have hlt : (x * 2 ^ (1 + 1) + 3329) / (2 * 3329) < 2 ^ 1 := by unfold q at hx; omega
    apply modDist_le_of_abs _ _ _ (decompress_lt_q 1 _ (Or.inl rfl) (compress_lt_two_pow 1 x)) hx
    · unfold decompress compressExact q at *; rw [Nat.mod_eq_of_lt hlt]; omega
    · unfold decompress compressExact q at *; rw [Nat.mod_eq_of_lt hlt]; omega

/-- **Theorem (`compress_decompress_err_bound_d5`)**:
For `d = 5` (ML-KEM-1024 `d_v`), `|Decompress_5(Compress_5(x)) - x| mod 3329 ≤ 52 = round(3329 / 64)`. -/
theorem compress_decompress_err_bound_d5 (x : Nat) (hx : x < q) :
    modDist (decompress 5 (compressExact 5 x)) x ≤ 52 := by
  by_cases hw : (x * 2 ^ (5 + 1) + 3329) / (2 * 3329) = 2 ^ 5
  · unfold modDist decompress compressExact q at *; dsimp only; rw [hw]; split <;> omega
  · have hlt : (x * 2 ^ (5 + 1) + 3329) / (2 * 3329) < 2 ^ 5 := by unfold q at hx; omega
    apply modDist_le_of_abs _ _ _ (decompress_lt_q 5 _ (Or.inr (Or.inl rfl)) (compress_lt_two_pow 5 x)) hx
    · unfold decompress compressExact q at *; rw [Nat.mod_eq_of_lt hlt]; omega
    · unfold decompress compressExact q at *; rw [Nat.mod_eq_of_lt hlt]; omega

/-- **Theorem (`compress_decompress_err_bound_d11`)**:
For `d = 11` (ML-KEM-1024 `d_u`), `|Decompress_11(Compress_11(x)) - x| mod 3329 ≤ 1 = round(3329 / 4096)`. -/
theorem compress_decompress_err_bound_d11 (x : Nat) (hx : x < q) :
    modDist (decompress 11 (compressExact 11 x)) x ≤ 1 := by
  by_cases hw : (x * 2 ^ (11 + 1) + 3329) / (2 * 3329) = 2 ^ 11
  · unfold modDist decompress compressExact q at *; dsimp only; rw [hw]; split <;> omega
  · have hlt : (x * 2 ^ (11 + 1) + 3329) / (2 * 3329) < 2 ^ 11 := by unfold q at hx; omega
    apply modDist_le_of_abs _ _ _ (decompress_lt_q 11 _ (Or.inr (Or.inr rfl)) (compress_lt_two_pow 11 x)) hx
    · unfold decompress compressExact q at *; rw [Nat.mod_eq_of_lt hlt]; omega
    · unfold decompress compressExact q at *; rw [Nat.mod_eq_of_lt hlt]; omega

/-! ============================================================================
    SECTION 3: FIPS 203 ByteEncode_12 / ByteDecode_12 & §7.2 Modulus Validation
    ============================================================================ -/

def byteEncode12Pair (a b : Nat) : Nat × Nat × Nat :=
  (a % 256, ((a / 256) % 16) + (b % 16) * 16, (b / 16) % 256)

def byteDecode12Pair (b0 b1 b2 : Nat) : Nat × Nat :=
  ((b0 % 256) + (b1 % 16) * 256, (b1 / 16) % 16 + (b2 % 256) * 16)

/-- FIPS 203 §7.2 encapsulation-key modulus validation on a decoded pair:
returns `true` iff both 12-bit coefficients are strictly `< 3329`. -/
def byteDecode12PairChecked (b0 b1 b2 : Nat) : Option (Nat × Nat) :=
  let (a, b) := byteDecode12Pair b0 b1 b2
  if a < q ∧ b < q then some (a, b) else none

/-- **Theorem (`byteEncodeDecode12Pair_roundtrip`)**:
Exact 12-bit pair round-trip for all canonical coefficients `a < 3329, b < 3329`. -/
theorem byteEncodeDecode12Pair_roundtrip (a b : Nat) (ha : a < q) (hb : b < q) :
    let (b0, b1, b2) := byteEncode12Pair a b
    byteDecode12PairChecked b0 b1 b2 = some (a, b) := by
  unfold byteEncode12Pair byteDecode12PairChecked byteDecode12Pair q at *
  dsimp only
  simp only [Nat.mod_mod]
  have h1 : a % 256 + (a / 256 % 16 + b % 16 * 16) % 16 * 256 = a := by omega
  have h2 : (a / 256 % 16 + b % 16 * 16) / 16 % 16 + b / 16 % 256 * 16 = b := by omega
  rw [h1, h2]
  simp [ha, hb]

/-- **Theorem (`byteDecode12Pair_mod_check_sound`)**:
FIPS 203 §7.2 modulus check rejects every non-canonical encoding where either
decoded 12-bit coefficient is `≥ 3329`. -/
theorem byteDecode12Pair_mod_check_sound (b0 b1 b2 : Nat) :
    (byteDecode12PairChecked b0 b1 b2).isSome = true ↔
      (byteDecode12Pair b0 b1 b2).1 < q ∧ (byteDecode12Pair b0 b1 b2).2 < q := by
  unfold byteDecode12PairChecked
  dsimp only
  split <;> simp_all

/-! ============================================================================
    SECTION 4: FIPS 203 BaseCaseMultiply & NTT Butterfly Algebra
    ============================================================================ -/

/-- FIPS 203 Algorithm 12 `BaseCaseMultiply` in `Z_q[X]/(X^2 - γ)`. -/
def baseCaseMultiply (a0 a1 b0 b1 gamma : Nat) : Nat × Nat :=
  ((a0 * b0 + ((a1 * b1) % q) * gamma) % q, (a0 * b1 + a1 * b0) % q)

/-- **Theorem (`baseCaseMultiply_comm`)**:
`BaseCaseMultiply` is commutative on all inputs. -/
theorem baseCaseMultiply_comm (a0 a1 b0 b1 gamma : Nat) :
    baseCaseMultiply a0 a1 b0 b1 gamma = baseCaseMultiply b0 b1 a0 a1 gamma := by
  unfold baseCaseMultiply
  congr 1
  · rw [Nat.mul_comm a0 b0, Nat.mul_comm a1 b1]
  · rw [Nat.mul_comm a0 b1, Nat.mul_comm a1 b0, Nat.add_comm]

/-- Forward Cooley-Tukey NTT butterfly step mod `q`. -/
def nttFwdButterfly (a b z : Nat) : Nat × Nat :=
  let t := (z * b) % q
  ((a + t) % q, (a + q - t) % q)

/-- Inverse Gentleman-Sande INTT butterfly step mod `q`. -/
def nttInvButterfly (a' b' z : Nat) : Nat × Nat :=
  ((a' + b') % q, (z * ((b' + q - a') % q)) % q)

/-- **Theorem (`nttButterfly_stage1_inv`)**:
At the outer stage (`z = ζ^{64} = 1729`, where `z^2 ≡ -1 (mod 3329)`),
`nttInvButterfly` inverts `nttFwdButterfly` up to the exact factor `2` (later cancelled by `128^{-1}`). -/
theorem nttButterfly_stage1_inv (a b : Nat) (ha : a < q) (_hb : b < q) :
    let z := powModQ zeta 64
    let (a', b') := nttFwdButterfly a b z
    nttInvButterfly a' b' z = ((2 * a) % q, (2 * b) % q) := by
  have hz : powModQ zeta 64 = 1729 := by decide
  dsimp only
  rw [hz]
  unfold nttFwdButterfly nttInvButterfly q at *
  dsimp only
  congr 1 <;> omega

/-! ============================================================================
    SECTION 5: Constant-Time FO Implicit-Rejection Selector Specification
    ============================================================================ -/

/-- Branchless 64-bit word selector: `rej ^ ((real ^ rej) & mask)` where
`mask = if ctEq == 0 then 0xffffffffffffffff else 0`. -/
def ctSelectWord (real rej ctEq : BitVec 64) : BitVec 64 :=
  let isEq : BitVec 64 := if ctEq == 0#64 then 1#64 else 0#64
  let mask : BitVec 64 := 0#64 - isEq
  rej ^^^ ((real ^^^ rej) &&& mask)

private theorem ctSelectWord_eq_zero (real rej : BitVec 64) :
    ctSelectWord real rej 0#64 = real := by
  unfold ctSelectWord
  simp only [beq_self_eq_true, ↓reduceIte]
  have hm : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [hm, BitVec.and_allOnes]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases real.getLsbD i <;> cases rej.getLsbD i <;> rfl

private theorem ctSelectWord_ne_zero (real rej ctEq : BitVec 64) (hne : ctEq ≠ 0#64) :
    ctSelectWord real rej ctEq = rej := by
  unfold ctSelectWord
  have hbeq : (ctEq == 0#64) = false := beq_false_of_ne hne
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.and_zero, BitVec.xor_zero]

/-- 32-byte (4 x u64) constant-time shared-secret selector for ML-KEM.Decaps. -/
def ctSelect32 (kReal kRej : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (ctEq : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (ctSelectWord kReal.1 kRej.1 ctEq,
   ctSelectWord kReal.2.1 kRej.2.1 ctEq,
   ctSelectWord kReal.2.2.1 kRej.2.2.1 ctEq,
   ctSelectWord kReal.2.2.2 kRej.2.2.2 ctEq)

/-- **Theorem (`ctSelect32_eq_true`)**:
When `ctEq = 0` (ciphertext re-encryption matches), `ctSelect32` returns `K'`. -/
theorem ctSelect32_eq_true (kReal kRej : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    ctSelect32 kReal kRej 0#64 = kReal := by
  rcases kReal with ⟨r0, r1, r2, r3⟩
  rcases kRej with ⟨j0, j1, j2, j3⟩
  unfold ctSelect32
  simp only [ctSelectWord_eq_zero]

/-- **Theorem (`ctSelect32_eq_false`)**:
When `ctEq ≠ 0` (any ciphertext tamper), `ctSelect32` returns `K_bar` (implicit rejection). -/
theorem ctSelect32_eq_false (kReal kRej : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (ctEq : BitVec 64) (hne : ctEq ≠ 0#64) :
    ctSelect32 kReal kRej ctEq = kRej := by
  rcases kReal with ⟨r0, r1, r2, r3⟩
  rcases kRej with ⟨j0, j1, j2, j3⟩
  unfold ctSelect32
  simp only [ctSelectWord_ne_zero _ _ ctEq hne]

/-- **Theorem (`fo_decaps_tamper_returns_implicit_reject`)**:
In the Fujisaki-Okamoto transform (FIPS 203 Algorithm 18), any non-zero ciphertext
difference `ctDiff ≠ 0` deterministically yields the implicit-rejection key `K_bar`. -/
theorem fo_decaps_tamper_returns_implicit_reject
    (kPrime kBar : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (ctDiff : BitVec 64) (htamper : ctDiff ≠ 0#64) :
    ctSelect32 kPrime kBar ctDiff = kBar :=
  ctSelect32_eq_false kPrime kBar ctDiff htamper

/-! ============================================================================
    SECTION 6: Zero-Gap X86_64StoreWorldSem Machine-Code Certification for
               `kernels/crypto/mlkem1024_ct_select.nssa` (922 bytes, 280 B stack)
    ============================================================================ -/

private def mlkemCtSelectConsts : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 8#64))
      (.pair (.setConst 6 16#64) (.setConst 7 24#64)))
    (.pair
      (.pair (.setConst 8 32#64) (.setConst 9 40#64))
      (.pair (.setConst 10 48#64) (.setConst 11 56#64)))

private def mlkemCtSelectMask : StoreWorldStmt :=
  .pair (.binOp .eq 12 2 4) (.binOp .sub 13 4 12)

private def mlkemCtSelectLoads : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.load .ram .u64 14 0 4) (.load .ram .u64 15 0 5))
      (.pair (.load .ram .u64 16 0 6) (.load .ram .u64 17 0 7)))
    (.pair
      (.pair (.load .ram .u64 18 0 8) (.load .ram .u64 19 0 9))
      (.pair (.load .ram .u64 20 0 10) (.load .ram .u64 21 0 11)))

private def mlkemCtSelectWord0 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 22 14 18) (.binOp .band 23 22 13))
    (.pair (.binOp .bxor 24 18 23) (.store .ram .u64 1 4 24))

private def mlkemCtSelectWord1 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 25 15 19) (.binOp .band 26 25 13))
    (.pair (.binOp .bxor 27 19 26) (.store .ram .u64 1 5 27))

private def mlkemCtSelectWord2 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 28 16 20) (.binOp .band 29 28 13))
    (.pair (.binOp .bxor 30 20 29) (.store .ram .u64 1 6 30))

private def mlkemCtSelectWord3 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 31 17 21) (.binOp .band 32 31 13))
    (.pair (.binOp .bxor 33 21 32) (.store .ram .u64 1 7 33))

/-- Exact `StoreWorldProg` AST matching `kernels/crypto/mlkem1024_ct_select.nssa`
(`ssa_blake3 = cfd0d8c39eafb97b3a013ea7b4c37bbc98da0a8002cf9bb128cb38983dfbf262`, 34 slots).
Loads all 8 input `u64` words before any store to `%out` for 100% aliasing safety. -/
def mlkemCtSelectProg : StoreWorldProg where
  numSlots := 34
  frameBytes := 272
  retSlot := 12
  body :=
    .pair
      (.pair (.pair mlkemCtSelectConsts mlkemCtSelectMask) mlkemCtSelectLoads)
      (.pair
        (.pair mlkemCtSelectWord0 mlkemCtSelectWord1)
        (.pair mlkemCtSelectWord2 mlkemCtSelectWord3))

/-- Exact 922-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for aliasing-safe `kernels/crypto/mlkem1024_ct_select.nssa`. -/
def mlkemCtSelectChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x10, 0x01, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48],
  [0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x10, 0x01, 0x00, 0x00, 0x5b, 0xc3]
]

def mlkemCtSelectEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 128), (1, 64)]
  hasWorldToken := true

theorem mlkemCtSelectProg_validated :
    validateStoreWorldLinked mlkemCtSelectProg [] mlkemCtSelectChunks mlkemCtSelectChunks = true := rfl

theorem mlkemCtSelectProg_safe :
    checkStoreWorldSafe mlkemCtSelectProg [] mlkemCtSelectEntryPre = true := rfl

theorem mlkemCtSelectProg_static_stack_bound :
    swStaticStackBound mlkemCtSelectProg [] = 280 := rfl

private theorem evalSW_pair (lt : List LinkEntry) (s1 s2 : StoreWorldStmt) (env : SlotEnv) (w : World)
    {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

/-- Write the 32-byte (4 x u64) selected shared secret to `out[0..32)`. -/
def writeSelected32 (mem : Mem) (out : BitVec 64)
    (sel : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : Mem :=
  writeU64
    (writeU64
      (writeU64
        (writeU64 mem out sel.1)
        (out + 8#64) sel.2.1)
      (out + 16#64) sel.2.2.1)
    (out + 24#64) sel.2.2.2

private theorem mlkemCtSelectProg_ast_exact (keys out ctEq arg : BitVec 64) (mem : Mem) :
    let isEq : BitVec 64 := if ctEq == 0#64 then 1#64 else 0#64
    let kPrime :=
      (readU64 mem keys,
       readU64 mem (keys + 8#64),
       readU64 mem (keys + 16#64),
       readU64 mem (keys + 24#64))
    let kBar :=
      (readU64 mem (keys + 32#64),
       readU64 mem (keys + 40#64),
       readU64 mem (keys + 48#64),
       readU64 mem (keys + 56#64))
    evalStoreWorldProg mlkemCtSelectProg [] keys out ctEq arg mem =
      (isEq, writeSelected32 mem out (ctSelect32 kPrime kBar ctEq)) := by
  dsimp only
  let isEq : BitVec 64 := if ctEq == 0#64 then 1#64 else 0#64
  let mask : BitVec 64 := 0#64 - isEq
  let e0 := initSlotEnv keys out ctEq arg
  let eC := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot e0 4 0#64) 5 8#64) 6 16#64) 7 24#64)
              8 32#64) 9 40#64) 10 48#64) 11 56#64
  let eM := updateSlot (updateSlot eC 12 isEq) 13 mask
  let r0 := readU64 mem keys
  let r1 := readU64 mem (keys + 8#64)
  let r2 := readU64 mem (keys + 16#64)
  let r3 := readU64 mem (keys + 24#64)
  let j0 := readU64 mem (keys + 32#64)
  let j1 := readU64 mem (keys + 40#64)
  let j2 := readU64 mem (keys + 48#64)
  let j3 := readU64 mem (keys + 56#64)
  let eL := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot eM 14 r0) 15 r1) 16 r2) 17 r3)
              18 j0) 19 j1) 20 j2) 21 j3
  let w0 : World := { mem := mem }
  have hC : evalStoreWorldStmt [] mlkemCtSelectConsts e0 w0 = (eC, w0) := rfl
  have hM : evalStoreWorldStmt [] mlkemCtSelectMask eC w0 = (eM, w0) := rfl
  have hL : evalStoreWorldStmt [] mlkemCtSelectLoads eM w0 = (eL, w0) := by
    have hk0 : keys + 0#64 = keys := BitVec.add_zero keys
    change (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot eM 14 (readU64 mem (keys + 0#64)))
                15 (readU64 mem (keys + 8#64)))
                16 (readU64 mem (keys + 16#64)))
                17 (readU64 mem (keys + 24#64)))
                18 (readU64 mem (keys + 32#64)))
                19 (readU64 mem (keys + 40#64)))
                20 (readU64 mem (keys + 48#64)))
                21 (readU64 mem (keys + 56#64)), w0) = (eL, w0)
    rw [hk0]
  let o0 := ctSelectWord r0 j0 ctEq
  let eW0 := updateSlot (updateSlot (updateSlot eL 22 (r0 ^^^ j0)) 23 ((r0 ^^^ j0) &&& mask)) 24 o0
  let m1 := writeU64 mem out o0
  let w1 : World := { mem := m1 }
  have hW0 : evalStoreWorldStmt [] mlkemCtSelectWord0 eL w0 = (eW0, w1) := by
    have ho0 : out + 0#64 = out := BitVec.add_zero out
    change (eW0, { mem := writeU64 mem (out + 0#64) o0 }) = (eW0, w1)
    rw [ho0]
  let o1 := ctSelectWord r1 j1 ctEq
  let eW1 := updateSlot (updateSlot (updateSlot eW0 25 (r1 ^^^ j1)) 26 ((r1 ^^^ j1) &&& mask)) 27 o1
  let m2 := writeU64 m1 (out + 8#64) o1
  let w2 : World := { mem := m2 }
  have hW1 : evalStoreWorldStmt [] mlkemCtSelectWord1 eW0 w1 = (eW1, w2) := rfl
  let o2 := ctSelectWord r2 j2 ctEq
  let eW2 := updateSlot (updateSlot (updateSlot eW1 28 (r2 ^^^ j2)) 29 ((r2 ^^^ j2) &&& mask)) 30 o2
  let m3 := writeU64 m2 (out + 16#64) o2
  let w3 : World := { mem := m3 }
  have hW2 : evalStoreWorldStmt [] mlkemCtSelectWord2 eW1 w2 = (eW2, w3) := rfl
  let o3 := ctSelectWord r3 j3 ctEq
  let eW3 := updateSlot (updateSlot (updateSlot eW2 31 (r3 ^^^ j3)) 32 ((r3 ^^^ j3) &&& mask)) 33 o3
  let m4 := writeU64 m3 (out + 24#64) o3
  let w4 : World := { mem := m4 }
  have hW3 : evalStoreWorldStmt [] mlkemCtSelectWord3 eW2 w3 = (eW3, w4) := rfl
  have hbody : evalStoreWorldStmt [] mlkemCtSelectProg.body e0 w0 = (eW3, w4) :=
    evalSW_pair [] _ _ e0 w0
      (evalSW_pair [] _ _ e0 w0 (evalSW_pair [] _ _ e0 w0 hC hM) hL)
      (evalSW_pair [] _ _ eL w0 (evalSW_pair [] _ _ eL w0 hW0 hW1) (evalSW_pair [] _ _ eW1 w2 hW2 hW3))
  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] mlkemCtSelectProg.body (initSlotEnv keys out ctEq arg) { mem := mem } =
        (eW3, w4) from hbody]
  rfl

/-- **Theorem (`mlkemCtSelect_x86_bytes_sound`)**:
ZERO-GAP End-to-End Machine-Code Certification for aliasing-safe `kernels/crypto/mlkem1024_ct_select.nssa`!
Composes `mlkemCtSelectProg_validated`, `mlkemCtSelectProg_safe`, `checkStoreWorldSafe_sound`,
and `validateStoreWorldLinked_sound` on the actual 922-byte `noble-lower compile-store-world`
x86-64 binary under arbitrary `havoc`, arbitrary `stackMem0`, and arbitrary `keys`/`out` overlap:
  - Halts within `swStepBound` with full System V AMD64 ABI & `maxStackUsed ≤ 280`
  - Explicitly proves `post.mem = writeSelected32 init.mem0 init.rsi (ctSelect32 kPrime kBar init.rdx)`
    (all 4 `u64` words match `K'` when `ct_eq = 0` or `K_bar` when `ct_eq ≠ 0`, even when `%out` overlaps `%keys`)! -/
theorem mlkemCtSelect_x86_bytes_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 280 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkemCtSelectEntryPre init writable) :
    let kPrime :=
      (readU64 init.mem0 init.rdi,
       readU64 init.mem0 (init.rdi + 8#64),
       readU64 init.mem0 (init.rdi + 16#64),
       readU64 init.mem0 (init.rdi + 24#64))
    let kBar :=
      (readU64 init.mem0 (init.rdi + 32#64),
       readU64 init.mem0 (init.rdi + 40#64),
       readU64 init.mem0 (init.rdi + 48#64),
       readU64 init.mem0 (init.rdi + 56#64))
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlkemCtSelectChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound mlkemCtSelectProg [] init ∧
      post.halted = true ∧
      (init.rdx = 0#64 → post.rax = 1#64) ∧
      (init.rdx ≠ 0#64 → post.rax = 0#64) ∧
      post.mem = writeSelected32 init.mem0 init.rsi (ctSelect32 kPrime kBar init.rdx) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 280 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound mlkemCtSelectProg [] mlkemCtSelectEntryPre
    mlkemCtSelectProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound mlkemCtSelectProg []
    mlkemCtSelectChunks mlkemCtSelectChunks
    mlkemCtSelectProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound mlkemCtSelectProg [] ≤ stackLimit
        rw [mlkemCtSelectProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hast := mlkemCtSelectProg_ast_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  have hmemEq : post.mem =
      writeSelected32 init.mem0 init.rsi
        (ctSelect32
          (readU64 init.mem0 init.rdi,
           readU64 init.mem0 (init.rdi + 8#64),
           readU64 init.mem0 (init.rdi + 16#64),
           readU64 init.mem0 (init.rdi + 24#64))
          (readU64 init.mem0 (init.rdi + 32#64),
           readU64 init.mem0 (init.rdi + 40#64),
           readU64 init.mem0 (init.rdi + 48#64),
           readU64 init.mem0 (init.rdi + 56#64))
          init.rdx) := by
    have h0 := funext hmemPt
    rw [hast] at h0
    exact h0
  rw [mlkemCtSelectProg_static_stack_bound] at hstk
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hmemEq, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · intro heq
    rw [hast] at hrax
    simp only [heq, beq_self_eq_true, ↓reduceIte] at hrax
    exact hrax
  · intro hne
    rw [hast] at hrax
    have hbf : (init.rdx == 0#64) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hrax
    exact hrax

/-- **Theorem (`mlkemCtSelect_non_vacuous`)**:
Constructive non-vacuity witness showing all preconditions of
`mlkemCtSelect_x86_bytes_sound` are jointly satisfiable. -/
theorem mlkemCtSelect_non_vacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 ∧
      280 ≤ stackLimit ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      SWEntryPreSat mlkemCtSelectEntryPre init writable := by
  let r0 : MemRange := ⟨0x10000#64, 128⟩
  let r1 : MemRange := ⟨0x20000#64, 64⟩
  let init : MemAbiInitState :=
    { rdi := 0x10000#64, rsi := 0x20000#64, rdx := 0#64, rcx := 0#64
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64
      zf0 := false, sf0 := false, of0 := false, cf0 := false
      rsp0 := 0x800008#64, retAddr := 0x400000#64
      mem0 := fun _ => 0, readable := [r0, r1] }
  refine ⟨init, [r0, r1], 512, fun _ => 0, by decide, by omega, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [init, r0, r1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [r0, r1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp [mlkemCtSelectEntryPre] at hp
    · intro p hp
      simp only [mlkemCtSelectEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro p hp; simp [mlkemCtSelectEntryPre] at hp
    · intro t ht; simp [mlkemCtSelectEntryPre] at ht
    · intro b hb; simp [mlkemCtSelectEntryPre] at hb

end NobleMlKem1024Sem
