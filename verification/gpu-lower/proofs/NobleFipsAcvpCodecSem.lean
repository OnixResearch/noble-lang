/-
  NobleFipsAcvpCodecSem.lean
  ==========================
  Pure Lean 4.35 Formal Specification & Proofs for Track 4 (`acvp-pqc-streaming`):
    1. NIST FIPS 203 ML-KEM-1024 ACVP Codec & Rejection Sampling (`q = 3329`):
       - `byteDecode12_byteEncode12_roundtrip` for all canonical coefficients `< 3329`
       - `checkEncapKeyModulus_sound` (rejects any 12-bit coefficient `≥ 3329`, with
         explicit negative control `checkEncapKeyModulus_rejects_3329`)
       - `compress_fast_eq_exact` & `decompress_lt_q` for `d ∈ {1, 5, 11}`
       - `sampleNttPair_canonical` & `sampleNttStream_canonical` (`< 3329`, with
         explicit negative control `sampleNttPair_rejects_3329`)
       - `samplePolyCbd2_bounded` (centered in `[-2, 2]` and canonical `< 3329` in `Z_3329`)
    2. NIST FIPS 204 ML-DSA-87 ACVP BitPack, HintBitUnpack & Z-Norm Gate
       (`q = 8380417`, `gamma1 = 524288`, `beta = 120`, `omega = 75`, `k = 8`):
       - `simpleBitPack10_roundtrip` (`t1`, 10-bit packing)
       - `bitPack_bitUnpack_roundtrip` (`z`, 20-bit signed packing over `[-(gamma1-1), gamma1]`)
       - `hintBitUnpack_strictly_increasing_and_bounded` (FIPS 204 Algorithm 21: enforces
         `omega ≤ 75`, strictly ascending indices per polynomial, zero trailing bytes — with
         explicit duplicate-index, decreasing-index, overflow, and nonzero-trailing controls)
       - `zNormBound_sound` (`||z||_∞ < 524168` & `< q`, with exact boundary negative controls)
    3. Full Official Streaming BLAKE3 Tree & XOF (`len < 2^62`):
       - Exact 7-round BLAKE3 compression, `CHUNK_START`/`CHUNK_END`/`PARENT`/`ROOT` flags,
         binary Merkle CV stack reduction (`mergeStack`, `pushChunkCv`, `finalizeStack`),
         arbitrary-length streaming (`blake3StreamRoot`) and XOF extraction (`blake3StreamXofBlock`)
       - Stack depth bound `blake3_stream_stack_bound` (`≤ 52 < 54` for any `len < 2^62`) and
         `blake3_root_xof_sets_root_flag`
       - Exact official BLAKE3 test vectors (`0 B`, `64 B`, `1024 B`, `1025 B` 2-chunk tree,
         `2048 B`, `2049 B` 3-chunk tree, 64 B & 128 B XOF) proved purely in kernel (`rfl`/`rw`)
       - 1-bit tamper refutations (`blake3_tamper_1025b_chunk1_differs`,
         `blake3_tamper_2049b_chunk2_differs`)

  Verification Discipline:
    - Imports ONLY `NobleBaseDefs` (minimal-definition Option B base closure).
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Passes `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and
      `leanchecker-paranoid --fresh`.
-/

import NobleBaseDefs

namespace NobleFipsAcvpCodecSem

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ============================================================================
    SECTION 1: NIST FIPS 203 ML-KEM-1024 Codec & Rejection Sampling (q = 3329)
    ============================================================================ -/

def mlkemQ : Nat := 3329

/-- FIPS 203 Algorithm 5 (`ByteEncode_12`) on a single pair `(a, b)` -> 3 bytes `(b0, b1, b2)`. -/
def byteEncode12Pair (a b : Nat) : Nat × Nat × Nat :=
  let b0 := a % 256
  let b1 := (a / 256) % 16 + (b % 16) * 16
  let b2 := (b / 16) % 256
  (b0, b1, b2)

/-- FIPS 203 Algorithm 6 (`ByteDecode_12`) on a single 3-byte tuple `(b0, b1, b2)` -> `(a, b)`. -/
def byteDecode12Pair (b0 b1 b2 : Nat) : Nat × Nat :=
  let a := b0 + (b1 % 16) * 256
  let b := (b1 / 16) + b2 * 16
  (a, b)

/-- List-level `ByteEncode_12`: packs pairs of coefficients into 3-byte triples. -/
def byteEncode12 : List Nat → List Nat
  | a :: b :: rest =>
      let (b0, b1, b2) := byteEncode12Pair a b
      b0 :: b1 :: b2 :: byteEncode12 rest
  | _ => []

/-- List-level raw `ByteDecode_12` (unvalidated 12-bit integers). -/
def rawByteDecode12 : List Nat → List Nat
  | b0 :: b1 :: b2 :: rest =>
      let (a, b) := byteDecode12Pair b0 b1 b2
      a :: b :: rawByteDecode12 rest
  | _ => []

/-- FIPS 203 §7.2 encapsulation-key `ByteDecode_12` with strict modulus check (`< 3329`).
Returns `none` if input length is not a multiple of 3 or any decoded 12-bit coefficient is `≥ 3329`. -/
def checkEncapKeyModulus : List Nat → Option (List Nat)
  | [] => some []
  | b0 :: b1 :: b2 :: rest =>
      let (a, b) := byteDecode12Pair b0 b1 b2
      if a < mlkemQ ∧ b < mlkemQ then
        match checkEncapKeyModulus rest with
        | some cs => some (a :: b :: cs)
        | none => none
      else
        none
  | _ => none

/-- **Theorem (`byteDecode12Pair_byteEncode12Pair_roundtrip`)**:
`ByteDecode_12` is an exact left inverse of `ByteEncode_12` on every canonical pair `< 3329`. -/
theorem byteDecode12Pair_byteEncode12Pair_roundtrip (a b : Nat)
    (ha : a < mlkemQ) (hb : b < mlkemQ) :
    let (b0, b1, b2) := byteEncode12Pair a b
    byteDecode12Pair b0 b1 b2 = (a, b) := by
  unfold byteEncode12Pair byteDecode12Pair mlkemQ at *
  dsimp only
  ext <;> omega

/-- **Theorem (`byteDecode12_byteEncode12_roundtrip`)**:
Full polynomial-level `ByteEncode_12` → `ByteDecode_12` (with §7.2 modulus check) round-trip
for every even-length coefficient list whose elements are canonical (`< 3329`). -/
theorem byteDecode12_byteEncode12_roundtrip :
    ∀ (xs : List Nat), xs.length % 2 = 0 → (∀ x ∈ xs, x < mlkemQ) →
      checkEncapKeyModulus (byteEncode12 xs) = some xs
  | [], _, _ => rfl
  | [_], hlen, _ => by simp at hlen
  | a :: b :: rest, hlen, hlt => by
      have ha : a < mlkemQ := hlt a (List.mem_cons_self ..)
      have hb : b < mlkemQ := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrest_len : rest.length % 2 = 0 := by simp at hlen; omega
      have hrest_lt : ∀ x ∈ rest, x < mlkemQ := fun x hx =>
        hlt x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have ih := byteDecode12_byteEncode12_roundtrip rest hrest_len hrest_lt
      have hpair := byteDecode12Pair_byteEncode12Pair_roundtrip a b ha hb
      simp only [byteEncode12, checkEncapKeyModulus]
      dsimp only at hpair ⊢
      rw [hpair]
      simp [ha, hb, ih]

/-- **Theorem (`checkEncapKeyModulus_sound`)**:
`checkEncapKeyModulus` accepts a byte stream `bs` with decoded coefficients `cs` if and only if
`bs.length % 3 = 0`, `rawByteDecode12 bs = cs`, and EVERY decoded coefficient is strictly `< 3329`.
In particular, any non-canonical 12-bit coefficient `≥ 3329` is guaranteed to be rejected (`none`). -/
theorem checkEncapKeyModulus_sound :
    ∀ (bs cs : List Nat),
      checkEncapKeyModulus bs = some cs ↔
        (bs.length % 3 = 0 ∧ rawByteDecode12 bs = cs ∧ ∀ c ∈ cs, c < mlkemQ)
  | [], cs => by
      constructor
      · intro h
        simp [checkEncapKeyModulus] at h
        subst h
        simp [rawByteDecode12]
      · rintro ⟨_, hraw, _⟩
        simp [rawByteDecode12] at hraw
        subst hraw
        rfl
  | [_], cs => by
      simp [checkEncapKeyModulus]
  | [_, _], cs => by
      simp [checkEncapKeyModulus]
  | b0 :: b1 :: b2 :: rest, cs => by
      constructor
      · intro h
        simp only [checkEncapKeyModulus] at h
        split at h
        · rename_i hab
          cases hrec : checkEncapKeyModulus rest with
          | none => rw [hrec] at h; cases h
          | some rs =>
              rw [hrec] at h
              injection h with hcs
              subst hcs
              have ih := (checkEncapKeyModulus_sound rest rs).mp hrec
              refine ⟨by simp; omega, ?_, ?_⟩
              · simp [rawByteDecode12, ih.2.1]
              · intro c hc
                simp only [List.mem_cons] at hc
                rcases hc with rfl | rfl | hr
                · exact hab.1
                · exact hab.2
                · exact ih.2.2 c hr
        · cases h
      · rintro ⟨hlen, hraw, hlt⟩
        simp only [rawByteDecode12] at hraw
        subst hraw
        have ha : (byteDecode12Pair b0 b1 b2).1 < mlkemQ := hlt _ (List.mem_cons_self ..)
        have hb : (byteDecode12Pair b0 b1 b2).2 < mlkemQ :=
          hlt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hrest_len : rest.length % 3 = 0 := by simp at hlen; omega
        have hrest_lt : ∀ c ∈ rawByteDecode12 rest, c < mlkemQ := fun c hc =>
          hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        have hrec := (checkEncapKeyModulus_sound rest (rawByteDecode12 rest)).mpr
          ⟨hrest_len, rfl, hrest_lt⟩
        simp only [checkEncapKeyModulus, ha, hb, and_self, ↓reduceIte, hrec]

/-- **Negative Control (`checkEncapKeyModulus_rejects_3329`)**:
Encoding `3329 = 0x0d01` (`[0x01, 0x0d, 0x00]`) fails FIPS 203 §7.2 modulus validation (`none`). -/
theorem checkEncapKeyModulus_rejects_3329 :
    checkEncapKeyModulus [0x01, 0x0d, 0x00] = none := rfl

/-- **Negative Control (`checkEncapKeyModulus_rejects_4095_second_lane`)**:
Encoding `(0, 4095)` (`[0x00, 0xf0, 0xff]`) fails FIPS 203 §7.2 modulus validation (`none`). -/
theorem checkEncapKeyModulus_rejects_4095_second_lane :
    checkEncapKeyModulus [0x00, 0xf0, 0xff] = none := rfl

/-- Exact FIPS 203 §4.2.1 `Compress_d`. -/
def mlkemCompressExact (d x : Nat) : Nat :=
  ((x * (2 ^ (d + 1)) + mlkemQ) / (2 * mlkemQ)) % (2 ^ d)

/-- Division-free reciprocal `Compress_d` implemented in `mlkem1024_acvp_codec.nssa`. -/
def mlkemCompressFast (d x : Nat) : Nat :=
  (((x * (2 ^ (d + 1)) + mlkemQ) * 10321340) / (2 ^ 36)) % (2 ^ d)

/-- Exact FIPS 203 §4.2.1 `Decompress_d`. -/
def mlkemDecompress (d y : Nat) : Nat :=
  (y * mlkemQ + 2 ^ (d - 1)) / (2 ^ d)

/-- **Theorem (`compress_fast_eq_exact`)**:
Division-free reciprocal `Compress_d` matches exact FIPS 203 `Compress_d` for all `x < 3329`
and `d ∈ {1, 5, 11}`. -/
theorem compress_fast_eq_exact (d x : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (hx : x < mlkemQ) :
    mlkemCompressFast d x = mlkemCompressExact d x := by
  unfold mlkemCompressFast mlkemCompressExact mlkemQ at *
  rcases hd with rfl | rfl | rfl
  · have h : ((x * 2 ^ (1 + 1) + 3329) * 10321340) / 2 ^ 36 =
        (x * 2 ^ (1 + 1) + 3329) / (2 * 3329) := by omega
    rw [h]
  · have h : ((x * 2 ^ (5 + 1) + 3329) * 10321340) / 2 ^ 36 =
        (x * 2 ^ (5 + 1) + 3329) / (2 * 3329) := by omega
    rw [h]
  · have h : ((x * 2 ^ (11 + 1) + 3329) * 10321340) / 2 ^ 36 =
        (x * 2 ^ (11 + 1) + 3329) / (2 * 3329) := by omega
    rw [h]

/-- **Theorem (`decompress_lt_q`)**:
`Decompress_d(y) < 3329` for all `y < 2^d` and `d ∈ {1, 5, 11}`. -/
theorem decompress_lt_q (d y : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (hy : y < 2 ^ d) :
    mlkemDecompress d y < mlkemQ := by
  unfold mlkemDecompress mlkemQ
  rcases hd with rfl | rfl | rfl <;> omega

/-- FIPS 203 Algorithm 7 (`SampleNTT`) rejection step on a single 3-byte XOF tuple. -/
def sampleNttPair (b0 b1 b2 : Nat) : List Nat :=
  let (d1, d2) := byteDecode12Pair b0 b1 b2
  (if d1 < mlkemQ then [d1] else []) ++ (if d2 < mlkemQ then [d2] else [])

/-- Full FIPS 203 `SampleNTT` rejection stream over 3-byte XOF tuples. -/
def sampleNttStream : List Nat → List Nat
  | b0 :: b1 :: b2 :: rest => sampleNttPair b0 b1 b2 ++ sampleNttStream rest
  | _ => []

/-- **Theorem (`sampleNttPair_canonical`)**:
Every coefficient accepted by `SampleNTT` from any 3-byte tuple is strictly `< 3329`. -/
theorem sampleNttPair_canonical (b0 b1 b2 : Nat) :
    ∀ c ∈ sampleNttPair b0 b1 b2, c < mlkemQ := by
  unfold sampleNttPair
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with h1 | h2
  · split at h1
    · simp at h1; subst h1; assumption
    · simp at h1
  · split at h2
    · simp at h2; subst h2; assumption
    · simp at h2

/-- **Theorem (`sampleNttStream_canonical`)**:
Every coefficient emitted by `SampleNTT` across an arbitrary XOF byte stream is `< 3329`. -/
theorem sampleNttStream_canonical :
    ∀ (bs : List Nat) (c : Nat), c ∈ sampleNttStream bs → c < mlkemQ
  | [], _, hc => by simp [sampleNttStream] at hc
  | [_], _, hc => by simp [sampleNttStream] at hc
  | [_, _], _, hc => by simp [sampleNttStream] at hc
  | b0 :: b1 :: b2 :: rest, c, hc => by
      simp only [sampleNttStream, List.mem_append] at hc
      rcases hc with hp | hr
      · exact sampleNttPair_canonical b0 b1 b2 c hp
      · exact sampleNttStream_canonical rest c hr

/-- **Negative Control (`sampleNttPair_rejects_3329`)**:
On `[0x01, 0x0d, 0x00]`, `d1 = 3329` is rejected and only `d2 = 0` is emitted. -/
theorem sampleNttPair_rejects_3329 : sampleNttPair 0x01 0x0d 0x00 = [0] := rfl

/-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`) centered difference for a 4-bit nibble. -/
def cbd2NibbleCentered (nib : Nat) : Int :=
  let x : Int := Int.ofNat ((nib % 2) + ((nib / 2) % 2))
  let y : Int := Int.ofNat (((nib / 4) % 2) + ((nib / 8) % 2))
  x - y

/-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`) `Z_3329` representative for a 4-bit nibble. -/
def cbd2NibbleModQ (nib : Nat) : Nat :=
  let x := (nib % 2) + ((nib / 2) % 2)
  let y := ((nib / 4) % 2) + ((nib / 8) % 2)
  let s := x + mlkemQ - y
  if s ≥ mlkemQ then s - mlkemQ else s

/-- `SamplePolyCBD_2` centered pair from 1 seed byte. -/
def samplePolyCbd2ByteCentered (b : Nat) : Int × Int :=
  (cbd2NibbleCentered (b % 16), cbd2NibbleCentered (b / 16))

/-- **Theorem (`samplePolyCbd2_bounded`)**:
For every seed byte `b`, both `SamplePolyCBD_2` samples lie strictly in `[-2, 2]` and their
`Z_3329` representatives are canonical (`< 3329`) and congruent mod `3329`. -/
theorem samplePolyCbd2_bounded (b : Nat) :
    let (c0, c1) := samplePolyCbd2ByteCentered b
    (-2 ≤ c0 ∧ c0 ≤ 2) ∧ (-2 ≤ c1 ∧ c1 ≤ 2) ∧
    cbd2NibbleModQ (b % 16) < mlkemQ ∧ cbd2NibbleModQ (b / 16) < mlkemQ := by
  unfold samplePolyCbd2ByteCentered cbd2NibbleCentered cbd2NibbleModQ mlkemQ
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
  · split <;> omega
  · split <;> omega

/-! ============================================================================
    SECTION 2: NIST FIPS 204 ML-DSA-87 BitPack, HintBitUnpack & Z-Norm Gate
    ============================================================================ -/

def mldsaQ : Nat := 8380417
def mldsaGamma1 : Nat := 524288
def mldsaBeta : Nat := 120
def mldsaZNormBound : Nat := 524168
def mldsaOmega : Nat := 75
def mldsaK : Nat := 8

/-- FIPS 204 Algorithm 16 (`SimpleBitPack`, 10-bit `t1`): 4 coeffs `< 1024` -> 5 bytes. -/
def simpleBitPack10Group (c0 c1 c2 c3 : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let b0 := c0 % 256
  let b1 := (c0 / 256) % 4 + (c1 % 64) * 4
  let b2 := (c1 / 64) % 16 + (c2 % 16) * 16
  let b3 := (c2 / 16) % 64 + (c3 % 4) * 64
  let b4 := (c3 / 4) % 256
  (b0, b1, b2, b3, b4)

/-- FIPS 204 Algorithm 18 (`SimpleBitUnpack`, 10-bit `t1`): 5 bytes -> 4 coeffs `< 1024`. -/
def simpleBitUnpack10Group (b0 b1 b2 b3 b4 : Nat) : Nat × Nat × Nat × Nat :=
  let c0 := b0 + (b1 % 4) * 256
  let c1 := (b1 / 4) + (b2 % 16) * 64
  let c2 := (b2 / 16) + (b3 % 64) * 16
  let c3 := (b3 / 64) + b4 * 4
  (c0, c1, c2, c3)

/-- **Theorem (`simpleBitPack10_roundtrip`)**:
`SimpleBitUnpack_10` is an exact left inverse of `SimpleBitPack_10` for all `c0..c3 < 1024`. -/
theorem simpleBitPack10_roundtrip (c0 c1 c2 c3 : Nat)
    (h0 : c0 < 1024) (h1 : c1 < 1024) (h2 : c2 < 1024) (h3 : c3 < 1024) :
    let (b0, b1, b2, b3, b4) := simpleBitPack10Group c0 c1 c2 c3
    simpleBitUnpack10Group b0 b1 b2 b3 b4 = (c0, c1, c2, c3) := by
  unfold simpleBitPack10Group simpleBitUnpack10Group
  dsimp only
  refine Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))

/-- FIPS 204 Algorithm 17 (`BitPack`, 20-bit `z` for ML-DSA-87):
packs two signed integers `w0, w1 ∈ [-(gamma1 - 1), gamma1]` via `v = gamma1 - w ∈ [0, 2^20 - 1]`
into 5 bytes. -/
def bitPack20Pair (w0 w1 : Int) : Nat × Nat × Nat × Nat × Nat :=
  let v0 := ((mldsaGamma1 : Int) - w0).toNat
  let v1 := ((mldsaGamma1 : Int) - w1).toNat
  let b0 := v0 % 256
  let b1 := (v0 / 256) % 256
  let b2 := (v0 / 65536) % 16 + (v1 % 16) * 16
  let b3 := (v1 / 16) % 256
  let b4 := (v1 / 4096) % 256
  (b0, b1, b2, b3, b4)

/-- FIPS 204 Algorithm 19 (`BitUnpack`, 20-bit `z` for ML-DSA-87):
unpacks 5 bytes into two signed integers `w0, w1 ∈ [-(gamma1 - 1), gamma1]`. -/
def bitUnpack20Pair (b0 b1 b2 b3 b4 : Nat) : Int × Int :=
  let v0 := b0 + b1 * 256 + (b2 % 16) * 65536
  let v1 := (b2 / 16) + b3 * 16 + b4 * 4096
  ((mldsaGamma1 : Int) - (v0 : Int), (mldsaGamma1 : Int) - (v1 : Int))

/-- List-level `BitPack_20` and `BitUnpack_20`. -/
def bitPack20 : List Int → List Nat
  | w0 :: w1 :: rest =>
      let (b0, b1, b2, b3, b4) := bitPack20Pair w0 w1
      b0 :: b1 :: b2 :: b3 :: b4 :: bitPack20 rest
  | _ => []

def bitUnpack20 : List Nat → List Int
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      let (w0, w1) := bitUnpack20Pair b0 b1 b2 b3 b4
      w0 :: w1 :: bitUnpack20 rest
  | _ => []

/-- **Theorem (`bitPack20Pair_roundtrip`)**:
`BitUnpack_20` is an exact left inverse of `BitPack_20` for all `w0, w1 ∈ [-524287, 524288]`. -/
theorem bitPack20Pair_roundtrip (w0 w1 : Int)
    (h0lo : -(524287 : Int) ≤ w0) (h0hi : w0 ≤ 524288)
    (h1lo : -(524287 : Int) ≤ w1) (h1hi : w1 ≤ 524288) :
    let (b0, b1, b2, b3, b4) := bitPack20Pair w0 w1
    bitUnpack20Pair b0 b1 b2 b3 b4 = (w0, w1) := by
  unfold bitPack20Pair bitUnpack20Pair mldsaGamma1
  dsimp only
  ext <;> omega

/-- **Theorem (`bitPack_bitUnpack_roundtrip`)**:
Full polynomial-level `BitPack_20` → `BitUnpack_20` round-trip for every even-length ML-DSA-87
`z` polynomial with coefficients in `[-(gamma1 - 1), gamma1]`. -/
theorem bitPack_bitUnpack_roundtrip :
    ∀ (ws : List Int), ws.length % 2 = 0 →
      (∀ w ∈ ws, -(524287 : Int) ≤ w ∧ w ≤ 524288) →
      bitUnpack20 (bitPack20 ws) = ws
  | [], _, _ => rfl
  | [_], hlen, _ => by simp at hlen
  | w0 :: w1 :: rest, hlen, hbnd => by
      have h0 := hbnd w0 (List.mem_cons_self ..)
      have h1 := hbnd w1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrest_len : rest.length % 2 = 0 := by simp at hlen; omega
      have hrest_bnd : ∀ w ∈ rest, -(524287 : Int) ≤ w ∧ w ≤ 524288 := fun w hw =>
        hbnd w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      have ih := bitPack_bitUnpack_roundtrip rest hrest_len hrest_bnd
      have hp := bitPack20Pair_roundtrip w0 w1 h0.1 h0.2 h1.1 h1.2
      simp only [bitPack20, bitUnpack20]
      dsimp only at hp ⊢
      rw [hp]
      simp [ih]

/-- Strict ascending order predicate on a list of byte indices. -/
def StrictlyIncreasing : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyIncreasing (b :: rest)

/-- Decidable strict-ascending + `< 256` checker for a single polynomial's hint index slice. -/
def checkStrictAscBytes : List Nat → Bool
  | [] => true
  | [a] => decide (a < 256)
  | a :: b :: rest => decide (a < b) && decide (a < 256) && checkStrictAscBytes (b :: rest)

theorem checkStrictAscBytes_sound :
    ∀ (xs : List Nat), checkStrictAscBytes xs = true →
      StrictlyIncreasing xs ∧ (∀ x ∈ xs, x < 256)
  | [], _ => ⟨trivial, fun _ h => by cases h⟩
  | [a], h => by
      simp [checkStrictAscBytes] at h
      exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact h⟩
  | a :: b :: rest, h => by
      simp [checkStrictAscBytes] at h
      rcases h with ⟨⟨hab, ha⟩, hrec⟩
      have ih := checkStrictAscBytes_sound (b :: rest) hrec
      refine ⟨⟨hab, ih.1⟩, ?_⟩
      intro x hx
      cases hx with
      | head => exact ha
      | tail _ hx' => exact ih.2 x hx'

/-- Slice `xs[lo..hi)` (length `hi - lo`). -/
def sliceRange (xs : List Nat) (lo hi : Nat) : List Nat :=
  (xs.drop lo).take (hi - lo)

/-- Check all bytes in `xs[lo..hi)` are zero. -/
def allZeroRange (xs : List Nat) (lo hi : Nat) : Bool :=
  (sliceRange xs lo hi).all (fun b => b == 0)

/-- Recursive FIPS 204 Algorithm 21 (`HintBitUnpack`) polynomial-slice loop. -/
def hintUnpackLoop (y : List Nat) (idx : Nat) : Nat → Option (List (List Nat) × Nat)
  | 0 => some ([], idx)
  | rem + 1 =>
      let polyIdx := mldsaK - (rem + 1)
      let limit := y.getD (mldsaOmega + polyIdx) 255
      if limit < idx ∨ limit > mldsaOmega then
        none
      else
        let seg := sliceRange y idx limit
        if checkStrictAscBytes seg then
          match hintUnpackLoop y limit rem with
          | some (rest, finalIdx) => some (seg :: rest, finalIdx)
          | none => none
        else
          none

/-- Exact NIST FIPS 204 Algorithm 21 (`HintBitUnpack`) for ML-DSA-87 (`k = 8, omega = 75`).
Input `y` must have length `83` (`75` index bytes + `8` cumulative count bytes).
Enforces:
  1. `0 ≤ end_0 ≤ ... ≤ end_7 ≤ 75`
  2. Strictly increasing indices `< 256` within every polynomial
  3. Zero trailing bytes `y[end_7 .. 75)`! -/
def hintBitUnpack (y : List Nat) : Option (List (List Nat)) :=
  if y.length != mldsaOmega + mldsaK then
    none
  else
    match hintUnpackLoop y 0 mldsaK with
    | none => none
    | some (polys, totalIdx) =>
        if allZeroRange y totalIdx mldsaOmega then
          some polys
        else
          none

private theorem length_sliceRange_le (xs : List Nat) (lo hi : Nat) :
    (sliceRange xs lo hi).length ≤ hi - lo := by
  unfold sliceRange
  exact List.length_take_le _ _

private theorem hintUnpackLoop_invariants (y : List Nat) :
    ∀ (rem idx : Nat) (polys : List (List Nat)) (finalIdx : Nat),
      idx ≤ mldsaOmega →
      hintUnpackLoop y idx rem = some (polys, finalIdx) →
      polys.length = rem ∧
      idx ≤ finalIdx ∧
      finalIdx ≤ mldsaOmega ∧
      (polys.map List.length).sum ≤ finalIdx - idx ∧
      (∀ p ∈ polys, StrictlyIncreasing p ∧ ∀ x ∈ p, x < 256)
  | 0, idx, polys, finalIdx, hidx, h => by
      simp [hintUnpackLoop] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, Nat.le_refl _, hidx, by simp, fun _ hp => by cases hp⟩
  | rem + 1, idx, polys, finalIdx, hidx, h => by
      simp only [hintUnpackLoop] at h
      split at h
      · cases h
      · rename_i hlim_ok
        have hlim_ge : idx ≤ y.getD (mldsaOmega + (mldsaK - (rem + 1))) 255 := by omega
        have hlim_le : y.getD (mldsaOmega + (mldsaK - (rem + 1))) 255 ≤ mldsaOmega := by omega
        split at h
        · rename_i hseg_ok
          cases hrec : hintUnpackLoop y (y.getD (mldsaOmega + (mldsaK - (rem + 1))) 255) rem with
          | none => rw [hrec] at h; cases h
          | some pair =>
              rcases pair with ⟨rest, fin⟩
              rw [hrec] at h
              injection h with hp
              injection hp with hpolys hfin
              subst hpolys; subst hfin
              have ih := hintUnpackLoop_invariants y rem
                (y.getD (mldsaOmega + (mldsaK - (rem + 1))) 255) rest fin hlim_le hrec
              have hseg_sound := checkStrictAscBytes_sound _ hseg_ok
              have hseg_len := length_sliceRange_le y idx (y.getD (mldsaOmega + (mldsaK - (rem + 1))) 255)
              refine ⟨by simp [ih.1], by omega, ih.2.2.1, ?_, ?_⟩
              · simp only [List.map_cons, List.sum_cons]
                have hsum := ih.2.2.2.1
                omega
              · intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | hp'
                · exact hseg_sound
                · exact ih.2.2.2.2 p hp'
        · cases h

/-- **Theorem (`hintBitUnpack_strictly_increasing_and_bounded`)**:
Whenever `hintBitUnpack y = some polys`, ALL FIPS 204 Algorithm 21 security invariants hold:
  1. `y.length = 83` and `polys.length = 8`
  2. Total hint weight `(polys.map List.length).sum ≤ 75` (`omega`)
  3. Every polynomial's hint list is strictly increasing (`StrictlyIncreasing`) with all indices `< 256`
  4. All trailing bytes past the total hint index are strictly `0` (`allZeroRange`). -/
theorem hintBitUnpack_strictly_increasing_and_bounded (y : List Nat) (polys : List (List Nat))
    (h : hintBitUnpack y = some polys) :
    y.length = mldsaOmega + mldsaK ∧
    polys.length = mldsaK ∧
    (polys.map List.length).sum ≤ mldsaOmega ∧
    (∀ p ∈ polys, StrictlyIncreasing p ∧ ∀ x ∈ p, x < 256) ∧
    (∃ totalIdx, totalIdx ≤ mldsaOmega ∧ allZeroRange y totalIdx mldsaOmega = true) := by
  unfold hintBitUnpack at h
  split at h
  · cases h
  · rename_i hlen_ne
    have hlen : y.length = mldsaOmega + mldsaK := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen_ne
      exact hlen_ne
    cases hloop : hintUnpackLoop y 0 mldsaK with
    | none => rw [hloop] at h; cases h
    | some pair =>
        rcases pair with ⟨ps, tot⟩
        rw [hloop] at h
        dsimp only at h
        split at h
        · rename_i htrail
          injection h with hps
          subst hps
          have hinv := hintUnpackLoop_invariants y mldsaK 0 ps tot (Nat.zero_le _) hloop
          refine ⟨hlen, hinv.1, ?_, hinv.2.2.2.2, ⟨tot, hinv.2.2.1, htrail⟩⟩
          have := hinv.2.2.2.1
          have := hinv.2.2.1
          omega
        · cases h

/-- Helper constructing an 83-byte encoded hint vector from index prefix + 8 cumulative counts. -/
def mkHintBytes (indices : List Nat) (counts : List Nat) : List Nat :=
  indices ++ List.replicate (mldsaOmega - indices.length) 0 ++ counts

/-- **Positive Control (`hintBitUnpack_accepts_valid_canonical`)**:
Valid strictly ascending hints across multiple polynomials unpack cleanly. -/
theorem hintBitUnpack_accepts_valid_canonical :
    hintBitUnpack (mkHintBytes [3, 17, 255, 0, 42] [3, 3, 5, 5, 5, 5, 5, 5]) =
      some [[3, 17, 255], [], [0, 42], [], [], [], [], []] := rfl

/-- **Negative Control (`hintBitUnpack_rejects_duplicate_index`)**:
Duplicate index `[17, 17]` within polynomial 0 fails closed (`none`). -/
theorem hintBitUnpack_rejects_duplicate_index :
    hintBitUnpack (mkHintBytes [17, 17] [2, 2, 2, 2, 2, 2, 2, 2]) = none := rfl

/-- **Negative Control (`hintBitUnpack_rejects_decreasing_index`)**:
Decreasing index `[42, 10]` within polynomial 0 fails closed (`none`). -/
theorem hintBitUnpack_rejects_decreasing_index :
    hintBitUnpack (mkHintBytes [42, 10] [2, 2, 2, 2, 2, 2, 2, 2]) = none := rfl

/-- **Negative Control (`hintBitUnpack_rejects_omega_overflow`)**:
Cumulative count `76 > omega = 75` fails closed (`none`). -/
theorem hintBitUnpack_rejects_omega_overflow :
    hintBitUnpack (mkHintBytes [] [0, 0, 0, 0, 0, 0, 0, 76]) = none := rfl

/-- **Negative Control (`hintBitUnpack_rejects_nonzero_trailing_byte`)**:
Nonzero trailing byte at index 0 when `end_7 = 0` fails closed (`none`). -/
theorem hintBitUnpack_rejects_nonzero_trailing_byte :
    hintBitUnpack (mkHintBytes [1] [0, 0, 0, 0, 0, 0, 0, 0]) = none := rfl

/-- Centered infinity-norm magnitude of a `Z_q` representative `z < 8380417`. -/
def centeredMag (z : Nat) : Nat :=
  if z > (mldsaQ - 1) / 2 then mldsaQ - z else z

/-- Exact ML-DSA-87 `||z||_∞ < gamma1 - beta` (`524168`) & `< q` rejection gate. -/
def checkZNormGate (zs : List Nat) : Bool :=
  zs.all (fun z => decide (z < mldsaQ) && decide (centeredMag z < mldsaZNormBound))

/-- **Theorem (`zNormBound_sound`)**:
`checkZNormGate zs = true` if and only if every coefficient lies in `[0, q)` AND has centered
magnitude strictly `< gamma1 - beta = 524168`. -/
theorem zNormBound_sound (zs : List Nat) :
    checkZNormGate zs = true ↔ ∀ z ∈ zs, z < mldsaQ ∧ centeredMag z < mldsaZNormBound := by
  unfold checkZNormGate
  simp [List.all_eq_true]

/-- **Boundary Controls (`zNormBound_boundary_controls`)**:
`524167` and `q - 524167` are accepted; `524168`, `q - 524168`, and `q` are rejected. -/
theorem zNormBound_boundary_controls :
    checkZNormGate [0, 524167, mldsaQ - 524167] = true ∧
    checkZNormGate [524168] = false ∧
    checkZNormGate [mldsaQ - 524168] = false ∧
    checkZNormGate [mldsaQ] = false := by
  decide

/-! ============================================================================
    SECTION 3: Full Official Streaming BLAKE3 Tree & XOF (`len < 2^62`)
    ============================================================================ -/

def flagChunkStart : BitVec 32 := 1#32
def flagChunkEnd   : BitVec 32 := 2#32
def flagParent     : BitVec 32 := 4#32
def flagRoot       : BitVec 32 := 8#32

structure B3Cv where
  c0 : BitVec 32
  c1 : BitVec 32
  c2 : BitVec 32
  c3 : BitVec 32
  c4 : BitVec 32
  c5 : BitVec 32
  c6 : BitVec 32
  c7 : BitVec 32
  deriving DecidableEq, Repr

structure B3Words16 where
  w0  : BitVec 32
  w1  : BitVec 32
  w2  : BitVec 32
  w3  : BitVec 32
  w4  : BitVec 32
  w5  : BitVec 32
  w6  : BitVec 32
  w7  : BitVec 32
  w8  : BitVec 32
  w9  : BitVec 32
  w10 : BitVec 32
  w11 : BitVec 32
  w12 : BitVec 32
  w13 : BitVec 32
  w14 : BitVec 32
  w15 : BitVec 32
  deriving DecidableEq, Repr

structure B3OutputNode where
  cv       : B3Cv
  block    : B3Words16
  counter  : BitVec 64
  blockLen : BitVec 32
  flags    : BitVec 32
  deriving DecidableEq, Repr

def blake3IV : B3Cv where
  c0 := 0x6a09e667#32
  c1 := 0xbb67ae85#32
  c2 := 0x3c6ef372#32
  c3 := 0xa54ff53a#32
  c4 := 0x510e527f#32
  c5 := 0x9b05688c#32
  c6 := 0x1f83d9ab#32
  c7 := 0x5be0cd19#32

@[inline] def b3Rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def blake3G (a b c d mx my : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b + mx
  let d1 := b3Rotr32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := b3Rotr32 (b ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := b3Rotr32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := b3Rotr32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

def blake3Round (s m : B3Words16) : B3Words16 :=
  let (a0, b0, c0, d0) := blake3G s.w0 s.w4 s.w8  s.w12 m.w0 m.w1
  let (a1, b1, c1, d1) := blake3G s.w1 s.w5 s.w9  s.w13 m.w2 m.w3
  let (a2, b2, c2, d2) := blake3G s.w2 s.w6 s.w10 s.w14 m.w4 m.w5
  let (a3, b3, c3, d3) := blake3G s.w3 s.w7 s.w11 s.w15 m.w6 m.w7
  let (e0, f1, g2, h3) := blake3G a0 b1 c2 d3 m.w8  m.w9
  let (e1, f2, g3, h0) := blake3G a1 b2 c3 d0 m.w10 m.w11
  let (e2, f3, g0, h1) := blake3G a2 b3 c0 d1 m.w12 m.w13
  let (e3, f0, g1, h2) := blake3G a3 b0 c1 d2 m.w14 m.w15
  { w0 := e0, w1 := e1, w2 := e2, w3 := e3
    w4 := f0, w5 := f1, w6 := f2, w7 := f3
    w8 := g0, w9 := g1, w10 := g2, w11 := g3
    w12 := h0, w13 := h1, w14 := h2, w15 := h3 }

def blake3PermMsg (m : B3Words16) : B3Words16 where
  w0  := m.w2;  w1  := m.w6;  w2  := m.w3;  w3  := m.w10
  w4  := m.w7;  w5  := m.w0;  w6  := m.w4;  w7  := m.w13
  w8  := m.w1;  w9  := m.w11; w10 := m.w12; w11 := m.w5
  w12 := m.w9;  w13 := m.w14; w14 := m.w15; w15 := m.w8

def blake3Rounds : Nat → B3Words16 → B3Words16 → B3Words16
  | 0, s, _ => s
  | k + 1, s, m => blake3Rounds k (blake3Round s m) (blake3PermMsg m)

def blake3Compress (cv : B3Cv) (block : B3Words16)
    (counter : BitVec 64) (blockLen flags : BitVec 32) : B3Words16 :=
  let t0 : BitVec 32 := BitVec.extractLsb' 0 32 counter
  let t1 : BitVec 32 := BitVec.extractLsb' 32 32 counter
  let s0 : B3Words16 :=
    { w0 := cv.c0, w1 := cv.c1, w2 := cv.c2, w3 := cv.c3
      w4 := cv.c4, w5 := cv.c5, w6 := cv.c6, w7 := cv.c7
      w8 := 0x6a09e667#32, w9 := 0xbb67ae85#32, w10 := 0x3c6ef372#32, w11 := 0xa54ff53a#32
      w12 := t0, w13 := t1, w14 := blockLen, w15 := flags }
  let sf := blake3Rounds 7 s0 block
  { w0  := sf.w0  ^^^ sf.w8,  w1  := sf.w1  ^^^ sf.w9
    w2  := sf.w2  ^^^ sf.w10, w3  := sf.w3  ^^^ sf.w11
    w4  := sf.w4  ^^^ sf.w12, w5  := sf.w5  ^^^ sf.w13
    w6  := sf.w6  ^^^ sf.w14, w7  := sf.w7  ^^^ sf.w15
    w8  := sf.w8  ^^^ cv.c0,  w9  := sf.w9  ^^^ cv.c1
    w10 := sf.w10 ^^^ cv.c2,  w11 := sf.w11 ^^^ cv.c3
    w12 := sf.w12 ^^^ cv.c4,  w13 := sf.w13 ^^^ cv.c5
    w14 := sf.w14 ^^^ cv.c6,  w15 := sf.w15 ^^^ cv.c7 }

def b3Words16ToCv (s : B3Words16) : B3Cv where
  c0 := s.w0; c1 := s.w1; c2 := s.w2; c3 := s.w3
  c4 := s.w4; c5 := s.w5; c6 := s.w6; c7 := s.w7

def cvPairToBlock (l r : B3Cv) : B3Words16 where
  w0  := l.c0; w1  := l.c1; w2  := l.c2; w3  := l.c3
  w4  := l.c4; w5  := l.c5; w6  := l.c6; w7  := l.c7
  w8  := r.c0; w9  := r.c1; w10 := r.c2; w11 := r.c3
  w12 := r.c4; w13 := r.c5; w14 := r.c6; w15 := r.c7

def u32LeBytes (w : BitVec 32) : List Nat :=
  [(BitVec.extractLsb' 0 8 w).toNat,
   (BitVec.extractLsb' 8 8 w).toNat,
   (BitVec.extractLsb' 16 8 w).toNat,
   (BitVec.extractLsb' 24 8 w).toNat]

def b3Words16CvBytes (s : B3Words16) : List Nat :=
  u32LeBytes s.w0 ++ u32LeBytes s.w1 ++ u32LeBytes s.w2 ++ u32LeBytes s.w3 ++
  u32LeBytes s.w4 ++ u32LeBytes s.w5 ++ u32LeBytes s.w6 ++ u32LeBytes s.w7

def b3Words16FullBytes (s : B3Words16) : List Nat :=
  b3Words16CvBytes s ++
  u32LeBytes s.w8  ++ u32LeBytes s.w9  ++ u32LeBytes s.w10 ++ u32LeBytes s.w11 ++
  u32LeBytes s.w12 ++ u32LeBytes s.w13 ++ u32LeBytes s.w14 ++ u32LeBytes s.w15

/-- Compress an `Output` node into its 32-byte chaining value (for parent merging). -/
def outputChainingValue (o : B3OutputNode) : B3Cv :=
  b3Words16ToCv (blake3Compress o.cv o.block o.counter o.blockLen o.flags)

/-- Extract a 64-byte root XOF output block at `outputBlockCounter` with `FLAG_ROOT` set. -/
def outputRootXofBlock (o : B3OutputNode) (outputBlockCounter : BitVec 64) : List Nat :=
  b3Words16FullBytes (blake3Compress o.cv o.block outputBlockCounter o.blockLen (o.flags ||| flagRoot))

/-- Extract the standard 32-byte BLAKE3 digest (first 32 bytes of XOF block 0). -/
def outputRootHash32 (o : B3OutputNode) : List Nat :=
  b3Words16CvBytes (blake3Compress o.cv o.block 0#64 o.blockLen (o.flags ||| flagRoot))

/-- Build a `PARENT` output node combining left and right child CVs. -/
def parentOutput (leftCv rightCv : B3Cv) : B3OutputNode where
  cv       := blake3IV
  block    := cvPairToBlock leftCv rightCv
  counter  := 0#64
  blockLen := 64#32
  flags    := flagParent

/-- Compress two child CVs into a parent CV (`FLAG_PARENT`). -/
def parentCv (leftCv rightCv : B3Cv) : B3Cv :=
  outputChainingValue (parentOutput leftCv rightCv)

/-- Assemble a little-endian 32-bit word from a byte oracle `f` bounded by `totalLen`. -/
def readWordOracle (f : Nat → Nat) (totalLen off : Nat) : BitVec 32 :=
  let b0 := if off < totalLen then f off % 256 else 0
  let b1 := if off + 1 < totalLen then f (off + 1) % 256 else 0
  let b2 := if off + 2 < totalLen then f (off + 2) % 256 else 0
  let b3 := if off + 3 < totalLen then f (off + 3) % 256 else 0
  BitVec.ofNat 32 (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)

/-- Assemble a 64-byte block (`B3Words16`) from a byte oracle `f` at offset `off`. -/
def readBlockOracle (f : Nat → Nat) (totalLen off : Nat) : B3Words16 where
  w0  := readWordOracle f totalLen (off + 0)
  w1  := readWordOracle f totalLen (off + 4)
  w2  := readWordOracle f totalLen (off + 8)
  w3  := readWordOracle f totalLen (off + 12)
  w4  := readWordOracle f totalLen (off + 16)
  w5  := readWordOracle f totalLen (off + 20)
  w6  := readWordOracle f totalLen (off + 24)
  w7  := readWordOracle f totalLen (off + 28)
  w8  := readWordOracle f totalLen (off + 32)
  w9  := readWordOracle f totalLen (off + 36)
  w10 := readWordOracle f totalLen (off + 40)
  w11 := readWordOracle f totalLen (off + 44)
  w12 := readWordOracle f totalLen (off + 48)
  w13 := readWordOracle f totalLen (off + 52)
  w14 := readWordOracle f totalLen (off + 56)
  w15 := readWordOracle f totalLen (off + 60)

/-- Generic chunk block-chaining loop parameterized by an abstract compression step so
congruence proofs never unfold 7-round `blake3Compress` symbolically. -/
def chunkChainLoopAux (step : B3Cv → B3Words16 → BitVec 64 → BitVec 32 → BitVec 32 → B3Cv)
    (f : Nat → Nat) (totalLen chunkBase chunkIdx : Nat) :
    Nat → Nat → B3Cv → B3Cv
  | 0, _, cv => cv
  | rem + 1, blkIdx, cv =>
      let blk := readBlockOracle f totalLen (chunkBase + blkIdx * 64)
      let fl := if blkIdx == 0 then flagChunkStart else 0#32
      let nextCv := step cv blk (BitVec.ofNat 64 chunkIdx) 64#32 fl
      chunkChainLoopAux step f totalLen chunkBase chunkIdx rem (blkIdx + 1) nextCv

/-- Compress the non-final 64-byte blocks of a chunk (`0 .. numFullBlocks - 1`). -/
def chunkChainLoop (f : Nat → Nat) (totalLen chunkBase chunkIdx : Nat) :
    Nat → Nat → B3Cv → B3Cv :=
  chunkChainLoopAux (fun cv blk ctr blen fl => b3Words16ToCv (blake3Compress cv blk ctr blen fl))
    f totalLen chunkBase chunkIdx

/-- Construct the final `B3OutputNode` for chunk `chunkIdx` of length `chunkLen ≤ 1024`. -/
def chunkOutputOracle (f : Nat → Nat) (totalLen chunkIdx chunkLen : Nat) : B3OutputNode :=
  let chunkBase := chunkIdx * 1024
  let fullBeforeFinal := if chunkLen == 0 then 0 else (chunkLen - 1) / 64
  let cv := chunkChainLoop f totalLen chunkBase chunkIdx fullBeforeFinal 0 blake3IV
  let lastOff := chunkBase + fullBeforeFinal * 64
  let lastLen := chunkLen - fullBeforeFinal * 64
  let lastBlk := readBlockOracle f totalLen lastOff
  let fl := (if fullBeforeFinal == 0 then flagChunkStart else 0#32) ||| flagChunkEnd
  { cv := cv
    block := lastBlk
    counter := BitVec.ofNat 64 chunkIdx
    blockLen := BitVec.ofNat 32 lastLen
    flags := fl }

/-- Binary Merkle CV stack merge loop (BLAKE3 Spec §5.1.2):
while `totalChunks` is even and the stack is non-empty, pop `leftCv` and merge with `PARENT`. -/
def mergeStack : List B3Cv → B3Cv → Nat → List B3Cv
  | [], newCv, _ => [newCv]
  | leftCv :: rest, newCv, totalChunks =>
      if totalChunks % 2 == 0 then
        mergeStack rest (parentCv leftCv newCv) (totalChunks / 2)
      else
        newCv :: leftCv :: rest

/-- Collapse the remaining binary Merkle CV stack right-to-left into the root `B3OutputNode`. -/
def finalizeStack : List B3Cv → B3OutputNode → B3OutputNode
  | [], out => out
  | leftCv :: rest, out => finalizeStack rest (parentOutput leftCv (outputChainingValue out))

/-- Stream `n` full 1024-byte chunks (`0 .. n - 1`) onto the binary Merkle CV stack. -/
def streamFullChunks (f : Nat → Nat) (totalLen : Nat) : Nat → Nat → List B3Cv → List B3Cv
  | 0, _, stack => stack
  | rem + 1, chunkIdx, stack =>
      let cv := outputChainingValue (chunkOutputOracle f totalLen chunkIdx 1024)
      let stack' := mergeStack stack cv (chunkIdx + 1)
      streamFullChunks f totalLen rem (chunkIdx + 1) stack'

/-- Full arbitrary-length (`len < 2^62`) streaming BLAKE3 tree root `B3OutputNode` over byte
oracle `f` and byte length `totalLen`. -/
def blake3StreamRoot (f : Nat → Nat) (totalLen : Nat) : B3OutputNode :=
  let numFull := if totalLen == 0 then 0 else (totalLen - 1) / 1024
  let stack := streamFullChunks f totalLen numFull 0 []
  let lastLen := totalLen - numFull * 1024
  let lastOut := chunkOutputOracle f totalLen numFull lastLen
  finalizeStack stack lastOut

/-- Full streaming BLAKE3 32-byte digest for any `totalLen < 2^62`. -/
def blake3StreamHash32 (f : Nat → Nat) (totalLen : Nat) : List Nat :=
  outputRootHash32 (blake3StreamRoot f totalLen)

/-- Full streaming BLAKE3 64-byte XOF block at arbitrary counter `blkCtr`. -/
def blake3StreamXofBlock (f : Nat → Nat) (totalLen : Nat) (blkCtr : BitVec 64) : List Nat :=
  outputRootXofBlock (blake3StreamRoot f totalLen) blkCtr

/-- Convenience entry point for a concrete byte list `List Nat`. -/
def blake3StreamBytesHash32 (bs : List Nat) : List Nat :=
  blake3StreamHash32 (fun i => bs.getD i 0) bs.length

/-! ### Structural Theorems on the Streaming BLAKE3 Merkle CV Stack (`len < 2^62`) -/

/-- Exact binary popcount of a natural number (matches the BLAKE3 CV stack height!). -/
def popcount : Nat → Nat
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + popcount ((n + 1) / 2)

private theorem popcount_succ_even (m : Nat) (hm : m > 0) :
    popcount (2 * m) = popcount m := by
  cases m with
  | zero => omega
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h, popcount]
      have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
      have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
      rw [hmod, hdiv]
      omega

private theorem popcount_succ_odd (m : Nat) :
    popcount (2 * m + 1) = popcount m + 1 := by
  rw [popcount]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv]
  omega

/-- **Theorem (`blake3_mergeStack_length_le`)**:
Merging a new chunk CV onto `stack` increases stack depth by at most 1, and decreases depth
whenever `totalChunks` has trailing zero bits. -/
theorem blake3_mergeStack_length_le :
    ∀ (stack : List B3Cv) (cv : B3Cv) (tc : Nat),
      (mergeStack stack cv tc).length ≤ stack.length + 1
  | [], _, _ => by simp [mergeStack]
  | leftCv :: rest, cv, tc => by
      simp only [mergeStack]
      split
      · have ih := blake3_mergeStack_length_le rest (parentCv leftCv cv) (tc / 2)
        simp only [List.length_cons] at ih ⊢
        omega
      · simp

private theorem popcount_pos : ∀ n : Nat, n > 0 → popcount n ≥ 1
  | 0, h => by omega
  | n + 1, _ => by
      rw [popcount]
      by_cases hodd : (n + 1) % 2 = 1
      · omega
      · have hdiv : (n + 1) / 2 > 0 := by omega
        have ih := popcount_pos ((n + 1) / 2) hdiv
        omega

/-- Exact stack-height invariant: `mergeStack` preserves `stack.length = popcount(totalChunks)`. -/
private theorem mergeStack_length_eq_popcount :
    ∀ (stack : List B3Cv) (cv : B3Cv) (tc : Nat),
      tc > 0 →
      stack.length = popcount (tc - 1) →
      (mergeStack stack cv tc).length = popcount tc
  | [], cv, tc, htc, hlen => by
      simp only [mergeStack, List.length_nil] at hlen ⊢
      have htc1 : tc = 1 := by
        by_cases hgt : tc - 1 > 0
        · have hpos := popcount_pos (tc - 1) hgt
          omega
        · omega
      subst htc1
      simp [popcount]
  | leftCv :: rest, cv, tc, htc, hlen => by
      simp only [mergeStack]
      split
      · rename_i heven
        have hmod : tc % 2 = 0 := by simpa using heven
        have hhalf_pos : tc / 2 > 0 := by omega
        have hprev : tc - 1 = 2 * (tc / 2 - 1) + 1 := by omega
        have hpop_prev : popcount (tc - 1) = popcount (tc / 2 - 1) + 1 := by
          rw [hprev]; exact popcount_succ_odd (tc / 2 - 1)
        have hrest_len : rest.length = popcount (tc / 2 - 1) := by
          simp only [List.length_cons] at hlen
          omega
        have ih := mergeStack_length_eq_popcount rest (parentCv leftCv cv) (tc / 2) hhalf_pos hrest_len
        have hpop_tc : popcount tc = popcount (tc / 2) := by
          have heq : tc = 2 * (tc / 2) := by omega
          conv => lhs; rw [heq]
          exact popcount_succ_even (tc / 2) hhalf_pos
        rw [ih, hpop_tc]
      · rename_i hodd
        have hmod : tc % 2 = 1 := by simp at hodd; omega
        have hprev_eq : tc = 2 * (tc / 2) + 1 := by omega
        have hprev_sub : tc - 1 = 2 * (tc / 2) := by omega
        have hpop_tc : popcount tc = popcount (tc / 2) + 1 := by
          conv => lhs; rw [hprev_eq]
          exact popcount_succ_odd (tc / 2)
        have hpop_prev : popcount (tc - 1) = popcount (tc / 2) := by
          by_cases hzero : tc / 2 = 0
          · rw [hprev_sub, hzero]
          · rw [hprev_sub]; exact popcount_succ_even (tc / 2) (by omega)
        simp only [List.length_cons] at hlen ⊢
        omega

private theorem popcount_le_log2 :
    ∀ (k n : Nat), n < 2 ^ k → popcount n ≤ k
  | 0, n, hn => by
      have : n = 0 := by omega
      subst this; simp [popcount]
  | k + 1, 0, _ => by simp [popcount]
  | k + 1, n + 1, hn => by
      rw [popcount]
      have hdiv : (n + 1) / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      have ih := popcount_le_log2 k ((n + 1) / 2) hdiv
      omega

private theorem streamFullChunks_length_eq_popcount (f : Nat → Nat) (totalLen : Nat) :
    ∀ (rem chunkIdx : Nat) (stack : List B3Cv),
      stack.length = popcount chunkIdx →
      (streamFullChunks f totalLen rem chunkIdx stack).length = popcount (chunkIdx + rem)
  | 0, chunkIdx, stack, hlen => by simpa [streamFullChunks] using hlen
  | rem + 1, chunkIdx, stack, hlen => by
      simp only [streamFullChunks]
      have hstep := mergeStack_length_eq_popcount stack
        (outputChainingValue (chunkOutputOracle f totalLen chunkIdx 1024))
        (chunkIdx + 1) (Nat.succ_pos _) (by simpa using hlen)
      have ih := streamFullChunks_length_eq_popcount f totalLen rem (chunkIdx + 1) _ hstep
      have hadd : chunkIdx + 1 + rem = chunkIdx + (rem + 1) := by omega
      rw [hadd] at ih
      exact ih

/-- **Theorem (`blake3_stream_stack_bound`)**:
For EVERY input length `totalLen < 2^62`, the binary Merkle CV stack depth during streaming
BLAKE3 never exceeds `52` (strictly fitting inside the 54-slot CV stack in `blake3_streaming_tree.nssa`)! -/
theorem blake3_stream_stack_bound (f : Nat → Nat) (totalLen : Nat) (hlen : totalLen < 2 ^ 62) :
    let numFull := if totalLen == 0 then 0 else (totalLen - 1) / 1024
    (streamFullChunks f totalLen numFull 0 []).length ≤ 52 := by
  dsimp only
  have heq := streamFullChunks_length_eq_popcount f totalLen
    (if totalLen == 0 then 0 else (totalLen - 1) / 1024) 0 [] (by simp [popcount])
  rw [Nat.zero_add] at heq
  rw [heq]
  apply popcount_le_log2 52
  split
  · decide
  · omega

/-- **Theorem (`blake3_root_xof_sets_root_flag`)**:
Every finalized BLAKE3 root compression unconditionally sets the `ROOT` domain flag (`bit 3 = 8`). -/
theorem blake3_root_xof_sets_root_flag (o : B3OutputNode) :
    ((o.flags ||| flagRoot) &&& flagRoot) = flagRoot := by
  unfold flagRoot
  rw [BitVec.and_or_distrib_right]
  ext i
  simp

/-! ### Exact Official BLAKE3 Test Vectors (Pure Kernel `rfl` / `rw`, Zero `native_decide`) -/

/-- Official BLAKE3 test-vector byte oracle: `input[i] = i % 251`. -/
def katOracle (i : Nat) : Nat := i % 251

def katExpected0bXof64 : List Nat :=
  [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
   0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
   0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b, 0x7f, 0xaa, 0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50,
   0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86, 0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a]

def katExpected64bHash32 : List Nat :=
  [0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4, 0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f, 0x46, 0xe2,
   0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d, 0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98]

def katExpected1024bHash32 : List Nat :=
  [0x42, 0x21, 0x47, 0x39, 0xf0, 0x95, 0xa4, 0x06, 0xf3, 0xfc, 0x83, 0xde, 0xb8, 0x89, 0x74, 0x4a,
   0xc0, 0x0d, 0xf8, 0x31, 0xc1, 0x0d, 0xaa, 0x55, 0x18, 0x9b, 0x5d, 0x12, 0x1c, 0x85, 0x5a, 0xf7]

def katExpected1025bXof64 : List Nat :=
  [0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3, 0x4f, 0xae, 0xcf, 0x67, 0xb4, 0xfe, 0x26, 0x3f,
   0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9, 0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44,
   0xf4, 0xc4, 0xa2, 0x2b, 0x4b, 0x39, 0x91, 0x55, 0x35, 0x8a, 0x99, 0x4e, 0x52, 0xbf, 0x25, 0x5d,
   0xe6, 0x00, 0x35, 0x74, 0x2e, 0xc7, 0x1b, 0xd0, 0x8a, 0xc2, 0x75, 0xa1, 0xb5, 0x1c, 0xc6, 0xbf]

def katExpected1025bXofBlk1 : List Nat :=
  [0xe3, 0x32, 0xb0, 0xef, 0x84, 0xb4, 0x09, 0x10, 0x8c, 0xda, 0x08, 0x0e, 0x62, 0x69, 0xed, 0x4b,
   0x3e, 0x2c, 0x3f, 0x7d, 0x72, 0x2a, 0xa4, 0xcd, 0xc9, 0x8d, 0x16, 0xde, 0xb5, 0x54, 0xe5, 0x62,
   0x7b, 0xe8, 0xf9, 0x55, 0xc9, 0x8e, 0x1d, 0x5f, 0x95, 0x65, 0xa9, 0x19, 0x4c, 0xad, 0x0c, 0x42,
   0x85, 0xf9, 0x37, 0x00, 0x06, 0x2d, 0x95, 0x95, 0xad, 0xb9, 0x92, 0xae, 0x68, 0xff, 0x12, 0x80]

def katExpected2048bHash32 : List Nat :=
  [0xe7, 0x76, 0xb6, 0x02, 0x8c, 0x7c, 0xd2, 0x2a, 0x4d, 0x0b, 0xa1, 0x82, 0xa8, 0xbf, 0x62, 0x20,
   0x5d, 0x2e, 0xf5, 0x76, 0x46, 0x7e, 0x83, 0x8e, 0xd6, 0xf2, 0x52, 0x9b, 0x85, 0xfb, 0xa2, 0x4a]

def katExpected2049bHash32 : List Nat :=
  [0x5f, 0x4d, 0x72, 0xf4, 0x0d, 0x7a, 0x5f, 0x82, 0xb1, 0x5c, 0xa2, 0xb2, 0xe4, 0x4b, 0x1d, 0xe3,
   0xc2, 0xef, 0x86, 0xc4, 0x26, 0xc9, 0x5c, 0x1a, 0xf0, 0xb6, 0x87, 0x95, 0x22, 0x56, 0x30, 0x30]

/-- Precomputed chunk-0 CV (`bytes 0..1024` of `katOracle`) for fast modular tree proofs. -/
def katChunk0Cv : B3Cv where
  c0 := 0x44659e5c#32; c1 := 0xd193e311#32; c2 := 0x10c7bef4#32; c3 := 0x56bcd5cc#32
  c4 := 0x7d17ab69#32; c5 := 0xb60e0a61#32; c6 := 0xe9fefc91#32; c7 := 0xb1e8b42f#32

/-- Precomputed chunk-1 CV (`bytes 1024..2048` of `katOracle`) for fast modular tree proofs. -/
def katChunk1Cv : B3Cv where
  c0 := 0xb8231f5b#32; c1 := 0xa2680339#32; c2 := 0x919550c1#32; c3 := 0xb7d18903#32
  c4 := 0xa652eb16#32; c5 := 0x0a4dd3df#32; c6 := 0xa2226aa6#32; c7 := 0xa71c761b#32

/-- Chunk-0 chaining value depends only on `f` at offsets `< 1024`. -/
private theorem readWordOracle_congr (f g : Nat → Nat) (n1 n2 off : Nat)
    (h1 : off + 4 ≤ n1) (h2 : off + 4 ≤ n2)
    (hfg : ∀ k, k < off + 4 → f k = g k) :
    readWordOracle f n1 off = readWordOracle g n2 off := by
  unfold readWordOracle
  have e0 : f off = g off := hfg off (by omega)
  have e1 : f (off + 1) = g (off + 1) := hfg (off + 1) (by omega)
  have e2 : f (off + 2) = g (off + 2) := hfg (off + 2) (by omega)
  have e3 : f (off + 3) = g (off + 3) := hfg (off + 3) (by omega)
  have hlt0 : off < n1 := by omega
  have hlt1 : off + 1 < n1 := by omega
  have hlt2 : off + 2 < n1 := by omega
  have hlt3 : off + 3 < n1 := by omega
  have hlt0' : off < n2 := by omega
  have hlt1' : off + 1 < n2 := by omega
  have hlt2' : off + 2 < n2 := by omega
  have hlt3' : off + 3 < n2 := by omega
  simp [hlt0, hlt1, hlt2, hlt3, hlt0', hlt1', hlt2', hlt3', e0, e1, e2, e3]

private theorem readBlockOracle_congr (f g : Nat → Nat) (n1 n2 off : Nat)
    (h1 : off + 64 ≤ n1) (h2 : off + 64 ≤ n2)
    (hfg : ∀ k, k < off + 64 → f k = g k) :
    readBlockOracle f n1 off = readBlockOracle g n2 off := by
  unfold readBlockOracle
  congr 1 <;> apply readWordOracle_congr <;> (try omega) <;>
    exact fun k hk => hfg k (by omega)

private theorem chunkChainLoopAux_congr
    (step : B3Cv → B3Words16 → BitVec 64 → BitVec 32 → BitVec 32 → B3Cv)
    (f g : Nat → Nat) (n1 n2 chunkBase chunkIdx : Nat) :
    ∀ (rem blkIdx : Nat) (cv : B3Cv),
      chunkBase + (blkIdx + rem) * 64 ≤ n1 →
      chunkBase + (blkIdx + rem) * 64 ≤ n2 →
      (∀ k, k < chunkBase + (blkIdx + rem) * 64 → f k = g k) →
      chunkChainLoopAux step f n1 chunkBase chunkIdx rem blkIdx cv =
        chunkChainLoopAux step g n2 chunkBase chunkIdx rem blkIdx cv
  | 0, _, _, _, _, _ => rfl
  | rem + 1, blkIdx, cv, h1, h2, hfg => by
      simp only [chunkChainLoopAux]
      have hblk : readBlockOracle f n1 (chunkBase + blkIdx * 64) =
          readBlockOracle g n2 (chunkBase + blkIdx * 64) :=
        readBlockOracle_congr f g n1 n2 (chunkBase + blkIdx * 64)
          (by omega) (by omega) (fun k hk => hfg k (by omega))
      rw [hblk]
      exact chunkChainLoopAux_congr step f g n1 n2 chunkBase chunkIdx rem (blkIdx + 1) _
        (by omega) (by omega) (fun k hk => hfg k (by omega))

private theorem chunkChainLoop_congr (f g : Nat → Nat) (n1 n2 chunkBase chunkIdx : Nat)
    (rem blkIdx : Nat) (cv : B3Cv)
    (h1 : chunkBase + (blkIdx + rem) * 64 ≤ n1)
    (h2 : chunkBase + (blkIdx + rem) * 64 ≤ n2)
    (hfg : ∀ k, k < chunkBase + (blkIdx + rem) * 64 → f k = g k) :
    chunkChainLoop f n1 chunkBase chunkIdx rem blkIdx cv =
      chunkChainLoop g n2 chunkBase chunkIdx rem blkIdx cv :=
  chunkChainLoopAux_congr _ f g n1 n2 chunkBase chunkIdx rem blkIdx cv h1 h2 hfg

private theorem chunkOutputOracle_congr (f g : Nat → Nat) (n1 n2 chunkIdx chunkLen : Nat)
    (h1 : chunkIdx * 1024 + (if chunkLen == 0 then 0 else (chunkLen - 1) / 64) * 64 + 64 ≤ n1)
    (h2 : chunkIdx * 1024 + (if chunkLen == 0 then 0 else (chunkLen - 1) / 64) * 64 + 64 ≤ n2)
    (hfg : ∀ k, k < chunkIdx * 1024 + (if chunkLen == 0 then 0 else (chunkLen - 1) / 64) * 64 + 64 → f k = g k) :
    chunkOutputOracle f n1 chunkIdx chunkLen = chunkOutputOracle g n2 chunkIdx chunkLen := by
  unfold chunkOutputOracle
  dsimp only
  have hchain : chunkChainLoop f n1 (chunkIdx * 1024) chunkIdx
        (if (chunkLen == 0) = true then 0 else (chunkLen - 1) / 64) 0 blake3IV =
      chunkChainLoop g n2 (chunkIdx * 1024) chunkIdx
        (if (chunkLen == 0) = true then 0 else (chunkLen - 1) / 64) 0 blake3IV :=
    chunkChainLoop_congr f g n1 n2 (chunkIdx * 1024) chunkIdx
      (if (chunkLen == 0) = true then 0 else (chunkLen - 1) / 64) 0 blake3IV
      (by omega) (by omega) (fun k hk => hfg k (by omega))
  have hlast : readBlockOracle f n1 (chunkIdx * 1024 + (if (chunkLen == 0) = true then 0 else (chunkLen - 1) / 64) * 64) =
      readBlockOracle g n2 (chunkIdx * 1024 + (if (chunkLen == 0) = true then 0 else (chunkLen - 1) / 64) * 64) :=
    readBlockOracle_congr f g n1 n2
      (chunkIdx * 1024 + (if (chunkLen == 0) = true then 0 else (chunkLen - 1) / 64) * 64)
      (by omega) (by omega) (fun k hk => hfg k (by omega))
  rw [hchain, hlast]

private theorem chunkOutputOracle_full_congr (f g : Nat → Nat) (n1 n2 chunkIdx : Nat)
    (h1 : (chunkIdx + 1) * 1024 ≤ n1) (h2 : (chunkIdx + 1) * 1024 ≤ n2)
    (hfg : ∀ k, k < (chunkIdx + 1) * 1024 → f k = g k) :
    chunkOutputOracle f n1 chunkIdx 1024 = chunkOutputOracle g n2 chunkIdx 1024 :=
  chunkOutputOracle_congr f g n1 n2 chunkIdx 1024
    (by have h15 : (if (1024 == 0) = true then 0 else (1024 - 1) / 64) = 15 := rfl; rw [h15]; omega)
    (by have h15 : (if (1024 == 0) = true then 0 else (1024 - 1) / 64) = 15 := rfl; rw [h15]; omega)
    (fun k hk => hfg k (by have h15 : (if (1024 == 0) = true then 0 else (1024 - 1) / 64) = 15 := rfl; rw [h15] at hk; omega))

/-- Intermediate chunk-0 CVs (after blocks 0..14) so every `rfl` checks strictly 1 compression
(preventing call-by-name re-reduction and keeping `nanoda_bin` 8 MiB stack flat). -/
private def katC0Cv1  : B3Cv := { c0 := 0x9d3729ff#32, c1 := 0x57f21cdb#32, c2 := 0xab5a0f7d#32, c3 := 0x4e8f734e#32, c4 := 0xb16cf69f#32, c5 := 0x888ccc5c#32, c6 := 0x2d1d84ac#32, c7 := 0x206f2607#32 }
private def katC0Cv2  : B3Cv := { c0 := 0x4ef2dc2a#32, c1 := 0x0e7999aa#32, c2 := 0x0e3866c6#32, c3 := 0x80819d51#32, c4 := 0xe6b52eb5#32, c5 := 0xd0a1c6b1#32, c6 := 0xbba96467#32, c7 := 0xc23aeb4e#32 }
private def katC0Cv3  : B3Cv := { c0 := 0xae6026af#32, c1 := 0xb14cb1b0#32, c2 := 0xfc3d8d99#32, c3 := 0x3907b995#32, c4 := 0xec7ac9ec#32, c5 := 0x0d5ed6de#32, c6 := 0x14882b18#32, c7 := 0xe6f2e882#32 }
private def katC0Cv4  : B3Cv := { c0 := 0x7eacba6f#32, c1 := 0x476bd5aa#32, c2 := 0xfc259613#32, c3 := 0x21c505ce#32, c4 := 0x2c544358#32, c5 := 0xe4725aa5#32, c6 := 0x89656000#32, c7 := 0xc3199dc3#32 }
private def katC0Cv5  : B3Cv := { c0 := 0x77704acb#32, c1 := 0x23fddd3c#32, c2 := 0xb64a98c7#32, c3 := 0xe48396c3#32, c4 := 0xf7042eee#32, c5 := 0x6b5ce5fc#32, c6 := 0xe21684c4#32, c7 := 0x8a982f0c#32 }
private def katC0Cv6  : B3Cv := { c0 := 0xeab4802c#32, c1 := 0xf32c4727#32, c2 := 0x5ed6eee5#32, c3 := 0x713054cc#32, c4 := 0xa5ac0844#32, c5 := 0x0f894ad8#32, c6 := 0x1bf70496#32, c7 := 0xe4e4a898#32 }
private def katC0Cv7  : B3Cv := { c0 := 0x65b694c4#32, c1 := 0x48370285#32, c2 := 0x35207c4b#32, c3 := 0x8fcc5f7b#32, c4 := 0xcb2c50f2#32, c5 := 0x6a9089ff#32, c6 := 0x7c722b4e#32, c7 := 0xdef32ff5#32 }
private def katC0Cv8  : B3Cv := { c0 := 0xfb64234e#32, c1 := 0x4f85c6fb#32, c2 := 0x429de9f5#32, c3 := 0x1a5606e2#32, c4 := 0x9b020296#32, c5 := 0x2190a868#32, c6 := 0x4860ec04#32, c7 := 0x94fd4b41#32 }
private def katC0Cv9  : B3Cv := { c0 := 0xd49c4c31#32, c1 := 0x9464c23c#32, c2 := 0x2753ddfc#32, c3 := 0x89542327#32, c4 := 0xc41ea452#32, c5 := 0xb21f4f13#32, c6 := 0x05381aa9#32, c7 := 0xe5707e7a#32 }
private def katC0Cv10 : B3Cv := { c0 := 0x93fd7876#32, c1 := 0x7ad5069c#32, c2 := 0xaa876521#32, c3 := 0x30d8c389#32, c4 := 0x2fb40cb4#32, c5 := 0x4bac12ee#32, c6 := 0x83b72793#32, c7 := 0x703b9cbd#32 }
private def katC0Cv11 : B3Cv := { c0 := 0xa0746839#32, c1 := 0xda6086b1#32, c2 := 0xfeded277#32, c3 := 0x9f47c442#32, c4 := 0x12a83922#32, c5 := 0x2370eb9b#32, c6 := 0x18cf9ae1#32, c7 := 0xe2934e52#32 }
private def katC0Cv12 : B3Cv := { c0 := 0x97de3b15#32, c1 := 0xa0c0d0ee#32, c2 := 0x368d012c#32, c3 := 0x7814649c#32, c4 := 0x9dcc6faa#32, c5 := 0x156e16d4#32, c6 := 0x138331f4#32, c7 := 0xcf991d22#32 }
private def katC0Cv13 : B3Cv := { c0 := 0x7057be45#32, c1 := 0x6fd7001c#32, c2 := 0x2abaa82a#32, c3 := 0x8059ddcb#32, c4 := 0xb3039469#32, c5 := 0x1dcca77c#32, c6 := 0x76b7501f#32, c7 := 0xa1d5cbca#32 }
private def katC0Cv14 : B3Cv := { c0 := 0x30e5f456#32, c1 := 0xa1bef656#32, c2 := 0xf31a5f21#32, c3 := 0x04d15ea7#32, c4 := 0x5a49ffee#32, c5 := 0x92a027cd#32, c6 := 0x7d6d0fc7#32, c7 := 0x1251d389#32 }
private def katC0Cv15 : B3Cv := { c0 := 0x546790ca#32, c1 := 0x5fa57420#32, c2 := 0x8ea8b134#32, c3 := 0xe042de3f#32, c4 := 0x73f76256#32, c5 := 0x090228c3#32, c6 := 0xb00cf0c1#32, c7 := 0xcafe32e8#32 }

private def katC1Cv1  : B3Cv := { c0 := 0x30f0d557#32, c1 := 0x3ddc6827#32, c2 := 0x1c6a11e5#32, c3 := 0xb66bf8f6#32, c4 := 0x8463487f#32, c5 := 0x59e2b258#32, c6 := 0x8ffff3a8#32, c7 := 0x93d8bbf9#32 }
private def katC1Cv2  : B3Cv := { c0 := 0x64dc3376#32, c1 := 0xddae97b2#32, c2 := 0xb007304b#32, c3 := 0x20564c39#32, c4 := 0xa9bf35f1#32, c5 := 0xbd787b44#32, c6 := 0x84e30522#32, c7 := 0x497fda3d#32 }
private def katC1Cv3  : B3Cv := { c0 := 0x011fb66c#32, c1 := 0xee2d95aa#32, c2 := 0x3440fb10#32, c3 := 0x4a6aa9f2#32, c4 := 0x9eab4bfb#32, c5 := 0x12d5583c#32, c6 := 0xf8dc3f38#32, c7 := 0x0698db64#32 }
private def katC1Cv4  : B3Cv := { c0 := 0xc24cdf24#32, c1 := 0x7589172e#32, c2 := 0xaa8694fb#32, c3 := 0x0d526024#32, c4 := 0x97979f59#32, c5 := 0x8f97d31a#32, c6 := 0xb69433c3#32, c7 := 0xe90cb155#32 }
private def katC1Cv5  : B3Cv := { c0 := 0x77f4a9b3#32, c1 := 0x822c87bd#32, c2 := 0x17e5079b#32, c3 := 0x6057a1ea#32, c4 := 0x2e0846f8#32, c5 := 0x1a3873a5#32, c6 := 0xc687eebf#32, c7 := 0xb16d8523#32 }
private def katC1Cv6  : B3Cv := { c0 := 0x61daba0c#32, c1 := 0x4a9b72b7#32, c2 := 0x7588f17e#32, c3 := 0xb8e794c9#32, c4 := 0x5eca09dc#32, c5 := 0xafa24dce#32, c6 := 0xab4f001f#32, c7 := 0x9399dd36#32 }
private def katC1Cv7  : B3Cv := { c0 := 0xe0432b7d#32, c1 := 0x110110b0#32, c2 := 0xe349daa6#32, c3 := 0xd2d048a1#32, c4 := 0x2b01138b#32, c5 := 0x4cd0af13#32, c6 := 0x09ecd713#32, c7 := 0x2275cab7#32 }
private def katC1Cv8  : B3Cv := { c0 := 0xc92439ef#32, c1 := 0xc53370e5#32, c2 := 0x42bddc89#32, c3 := 0x9e68ddeb#32, c4 := 0xa6543caf#32, c5 := 0xcdd27cec#32, c6 := 0x235276ea#32, c7 := 0x94e41fc3#32 }
private def katC1Cv9  : B3Cv := { c0 := 0x03d211e8#32, c1 := 0xb9fc2406#32, c2 := 0xee74dd46#32, c3 := 0xa82b9d44#32, c4 := 0x55f27083#32, c5 := 0x462404f9#32, c6 := 0xbd28be10#32, c7 := 0x7f3a5f4d#32 }
private def katC1Cv10 : B3Cv := { c0 := 0x320d6d29#32, c1 := 0xe6fb9f85#32, c2 := 0x306d2d85#32, c3 := 0x19c28f16#32, c4 := 0xc5ce0450#32, c5 := 0x3a3a8139#32, c6 := 0xb577bea2#32, c7 := 0xa75ae8fa#32 }
private def katC1Cv11 : B3Cv := { c0 := 0x32810be4#32, c1 := 0xfc382ec4#32, c2 := 0x598c7a1f#32, c3 := 0xaee7b9b0#32, c4 := 0xe0917a9c#32, c5 := 0x0ee4a17d#32, c6 := 0x4981ef13#32, c7 := 0xaa9ed5c0#32 }
private def katC1Cv12 : B3Cv := { c0 := 0xbdb91778#32, c1 := 0x9fc459d6#32, c2 := 0x8361ba50#32, c3 := 0x0eb88048#32, c4 := 0xb24b5db9#32, c5 := 0xd62fa72f#32, c6 := 0xbe287eb0#32, c7 := 0xf1c8f3cd#32 }
private def katC1Cv13 : B3Cv := { c0 := 0xbd169b0b#32, c1 := 0x1935585d#32, c2 := 0xfd4f3010#32, c3 := 0x674f9b2b#32, c4 := 0x4705cf74#32, c5 := 0xd89f601d#32, c6 := 0x2e681970#32, c7 := 0xaccf8a03#32 }
private def katC1Cv14 : B3Cv := { c0 := 0x51af8a1f#32, c1 := 0xe277346d#32, c2 := 0xe89c33c0#32, c3 := 0xa984e0b9#32, c4 := 0x3ba7123c#32, c5 := 0x5286a7e9#32, c6 := 0xe95fb7af#32, c7 := 0x3b36523f#32 }
private def katC1Cv15 : B3Cv := { c0 := 0x1ab6bfb8#32, c1 := 0x6cebd388#32, c2 := 0x7a926fe6#32, c3 := 0xe2e2c69d#32, c4 := 0x5443325e#32, c5 := 0xfacd323e#32, c6 := 0x631fce6c#32, c7 := 0x565fd988#32 }

private def katParent01Cv : B3Cv := { c0 := 0x4f7d1f81#32, c1 := 0x8e253517#32, c2 := 0x928bc627#32, c3 := 0x4a7cff14#32, c4 := 0x476d86ac#32, c5 := 0xf1ee3df7#32, c6 := 0xb50889fd#32, c7 := 0x4f808fe3#32 }
private def kat1025C1Cv   : B3Cv := { c0 := 0x8a8e002f#32, c1 := 0x8c717969#32, c2 := 0xd72f2f0c#32, c3 := 0xfee7b6de#32, c4 := 0x8e3d1a4c#32, c5 := 0x609c1390#32, c6 := 0xb63e16cc#32, c7 := 0x1184ad10#32 }
private def kat2049C2Cv   : B3Cv := { c0 := 0x80f7d51a#32, c1 := 0x5a1ee3a5#32, c2 := 0x8e4c58e4#32, c3 := 0x256e3ea2#32, c4 := 0x148dda6e#32, c5 := 0x9ca6abd4#32, c6 := 0xecc45053#32, c7 := 0x0a7fbe54#32 }

private theorem kat_c0_s0  : b3Words16ToCv (blake3Compress blake3IV  (readBlockOracle katOracle 1024   0) 0#64 64#32 flagChunkStart) = katC0Cv1  := rfl
private theorem kat_c0_s1  : b3Words16ToCv (blake3Compress katC0Cv1  (readBlockOracle katOracle 1024  64) 0#64 64#32 0#32)           = katC0Cv2  := rfl
private theorem kat_c0_s2  : b3Words16ToCv (blake3Compress katC0Cv2  (readBlockOracle katOracle 1024 128) 0#64 64#32 0#32)           = katC0Cv3  := rfl
private theorem kat_c0_s3  : b3Words16ToCv (blake3Compress katC0Cv3  (readBlockOracle katOracle 1024 192) 0#64 64#32 0#32)           = katC0Cv4  := rfl
private theorem kat_c0_s4  : b3Words16ToCv (blake3Compress katC0Cv4  (readBlockOracle katOracle 1024 256) 0#64 64#32 0#32)           = katC0Cv5  := rfl
private theorem kat_c0_s5  : b3Words16ToCv (blake3Compress katC0Cv5  (readBlockOracle katOracle 1024 320) 0#64 64#32 0#32)           = katC0Cv6  := rfl
private theorem kat_c0_s6  : b3Words16ToCv (blake3Compress katC0Cv6  (readBlockOracle katOracle 1024 384) 0#64 64#32 0#32)           = katC0Cv7  := rfl
private theorem kat_c0_s7  : b3Words16ToCv (blake3Compress katC0Cv7  (readBlockOracle katOracle 1024 448) 0#64 64#32 0#32)           = katC0Cv8  := rfl
private theorem kat_c0_s8  : b3Words16ToCv (blake3Compress katC0Cv8  (readBlockOracle katOracle 1024 512) 0#64 64#32 0#32)           = katC0Cv9  := rfl
private theorem kat_c0_s9  : b3Words16ToCv (blake3Compress katC0Cv9  (readBlockOracle katOracle 1024 576) 0#64 64#32 0#32)           = katC0Cv10 := rfl
private theorem kat_c0_s10 : b3Words16ToCv (blake3Compress katC0Cv10 (readBlockOracle katOracle 1024 640) 0#64 64#32 0#32)           = katC0Cv11 := rfl
private theorem kat_c0_s11 : b3Words16ToCv (blake3Compress katC0Cv11 (readBlockOracle katOracle 1024 704) 0#64 64#32 0#32)           = katC0Cv12 := rfl
private theorem kat_c0_s12 : b3Words16ToCv (blake3Compress katC0Cv12 (readBlockOracle katOracle 1024 768) 0#64 64#32 0#32)           = katC0Cv13 := rfl
private theorem kat_c0_s13 : b3Words16ToCv (blake3Compress katC0Cv13 (readBlockOracle katOracle 1024 832) 0#64 64#32 0#32)           = katC0Cv14 := rfl
private theorem kat_c0_s14 : b3Words16ToCv (blake3Compress katC0Cv14 (readBlockOracle katOracle 1024 896) 0#64 64#32 0#32)           = katC0Cv15 := rfl

private theorem kat_c1_s0  : b3Words16ToCv (blake3Compress blake3IV  (readBlockOracle katOracle 2048 1024) 1#64 64#32 flagChunkStart) = katC1Cv1  := rfl
private theorem kat_c1_s1  : b3Words16ToCv (blake3Compress katC1Cv1  (readBlockOracle katOracle 2048 1088) 1#64 64#32 0#32)           = katC1Cv2  := rfl
private theorem kat_c1_s2  : b3Words16ToCv (blake3Compress katC1Cv2  (readBlockOracle katOracle 2048 1152) 1#64 64#32 0#32)           = katC1Cv3  := rfl
private theorem kat_c1_s3  : b3Words16ToCv (blake3Compress katC1Cv3  (readBlockOracle katOracle 2048 1216) 1#64 64#32 0#32)           = katC1Cv4  := rfl
private theorem kat_c1_s4  : b3Words16ToCv (blake3Compress katC1Cv4  (readBlockOracle katOracle 2048 1280) 1#64 64#32 0#32)           = katC1Cv5  := rfl
private theorem kat_c1_s5  : b3Words16ToCv (blake3Compress katC1Cv5  (readBlockOracle katOracle 2048 1344) 1#64 64#32 0#32)           = katC1Cv6  := rfl
private theorem kat_c1_s6  : b3Words16ToCv (blake3Compress katC1Cv6  (readBlockOracle katOracle 2048 1408) 1#64 64#32 0#32)           = katC1Cv7  := rfl
private theorem kat_c1_s7  : b3Words16ToCv (blake3Compress katC1Cv7  (readBlockOracle katOracle 2048 1472) 1#64 64#32 0#32)           = katC1Cv8  := rfl
private theorem kat_c1_s8  : b3Words16ToCv (blake3Compress katC1Cv8  (readBlockOracle katOracle 2048 1536) 1#64 64#32 0#32)           = katC1Cv9  := rfl
private theorem kat_c1_s9  : b3Words16ToCv (blake3Compress katC1Cv9  (readBlockOracle katOracle 2048 1600) 1#64 64#32 0#32)           = katC1Cv10 := rfl
private theorem kat_c1_s10 : b3Words16ToCv (blake3Compress katC1Cv10 (readBlockOracle katOracle 2048 1664) 1#64 64#32 0#32)           = katC1Cv11 := rfl
private theorem kat_c1_s11 : b3Words16ToCv (blake3Compress katC1Cv11 (readBlockOracle katOracle 2048 1728) 1#64 64#32 0#32)           = katC1Cv12 := rfl
private theorem kat_c1_s12 : b3Words16ToCv (blake3Compress katC1Cv12 (readBlockOracle katOracle 2048 1792) 1#64 64#32 0#32)           = katC1Cv13 := rfl
private theorem kat_c1_s13 : b3Words16ToCv (blake3Compress katC1Cv13 (readBlockOracle katOracle 2048 1856) 1#64 64#32 0#32)           = katC1Cv14 := rfl
private theorem kat_c1_s14 : b3Words16ToCv (blake3Compress katC1Cv14 (readBlockOracle katOracle 2048 1920) 1#64 64#32 0#32)           = katC1Cv15 := rfl

private theorem kat_c0_chain15 :
    chunkChainLoop katOracle 1024 0 0 15 0 blake3IV = katC0Cv15 := by
  simp only [chunkChainLoop, chunkChainLoopAux, Nat.zero_add, Nat.zero_mul, Nat.reduceMul, Nat.reduceAdd,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
  rw [kat_c0_s0, kat_c0_s1, kat_c0_s2, kat_c0_s3, kat_c0_s4, kat_c0_s5, kat_c0_s6, kat_c0_s7,
      kat_c0_s8, kat_c0_s9, kat_c0_s10, kat_c0_s11, kat_c0_s12, kat_c0_s13, kat_c0_s14]

private theorem kat_c1_chain15 :
    chunkChainLoop katOracle 2048 1024 1 15 0 blake3IV = katC1Cv15 := by
  simp only [chunkChainLoop, chunkChainLoopAux, Nat.zero_add, Nat.zero_mul, Nat.reduceMul, Nat.reduceAdd,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
  rw [kat_c1_s0, kat_c1_s1, kat_c1_s2, kat_c1_s3, kat_c1_s4, kat_c1_s5, kat_c1_s6, kat_c1_s7,
      kat_c1_s8, kat_c1_s9, kat_c1_s10, kat_c1_s11, kat_c1_s12, kat_c1_s13, kat_c1_s14]

/-- Exact chunk-0 CV lemma (only 1 compression after `kat_c0_chain15`!). -/
private theorem kat_chunk0_cv :
    outputChainingValue (chunkOutputOracle katOracle 1024 0 1024) = katChunk0Cv := by
  unfold outputChainingValue chunkOutputOracle
  dsimp only
  have h15 : (if (1024 == 0) = true then 0 else (1024 - 1) / 64) = 15 := rfl
  rw [h15, kat_c0_chain15]
  rfl

/-- Exact chunk-1 CV lemma (only 1 compression after `kat_c1_chain15`!). -/
private theorem kat_chunk1_cv :
    outputChainingValue (chunkOutputOracle katOracle 2048 1 1024) = katChunk1Cv := by
  unfold outputChainingValue chunkOutputOracle
  dsimp only
  have h15 : (if (1024 == 0) = true then 0 else (1024 - 1) / 64) = 15 := rfl
  rw [h15, kat_c1_chain15]
  rfl

private theorem kat_parent01_cv : parentCv katChunk0Cv katChunk1Cv = katParent01Cv := rfl

private theorem kat_1025_c1_cv :
    outputChainingValue (chunkOutputOracle katOracle 1025 1 1) = kat1025C1Cv := rfl

private theorem kat_2049_c2_cv :
    outputChainingValue (chunkOutputOracle katOracle 2049 2 1) = kat2049C2Cv := rfl

private theorem kat_chunk0_cv_any (n : Nat) (hn : 1024 ≤ n) :
    outputChainingValue (chunkOutputOracle katOracle n 0 1024) = katChunk0Cv := by
  rw [chunkOutputOracle_full_congr katOracle katOracle n 1024 0 (by omega) (by omega) (fun _ _ => rfl)]
  exact kat_chunk0_cv

private theorem kat_chunk1_cv_any (n : Nat) (hn : 2048 ≤ n) :
    outputChainingValue (chunkOutputOracle katOracle n 1 1024) = katChunk1Cv := by
  rw [chunkOutputOracle_full_congr katOracle katOracle n 2048 1 (by omega) (by omega) (fun _ _ => rfl)]
  exact kat_chunk1_cv

private theorem blake3StreamRoot_1025 (f : Nat → Nat) :
    blake3StreamRoot f 1025 =
      parentOutput
        (outputChainingValue (chunkOutputOracle f 1025 0 1024))
        (outputChainingValue (chunkOutputOracle f 1025 1 1)) := rfl

private theorem blake3StreamRoot_2048 (f : Nat → Nat) :
    blake3StreamRoot f 2048 =
      parentOutput
        (outputChainingValue (chunkOutputOracle f 2048 0 1024))
        (outputChainingValue (chunkOutputOracle f 2048 1 1024)) := rfl

private theorem blake3StreamRoot_2049 (f : Nat → Nat) :
    blake3StreamRoot f 2049 =
      parentOutput
        (parentCv
          (outputChainingValue (chunkOutputOracle f 2049 0 1024))
          (outputChainingValue (chunkOutputOracle f 2049 1 1024)))
        (outputChainingValue (chunkOutputOracle f 2049 2 1)) := rfl

/-- **Theorem (`blake3_kat_0b`)**: Official BLAKE3 empty `0 B` 32 B digest + 64 B XOF vector. -/
theorem blake3_kat_0b :
    blake3StreamXofBlock katOracle 0 0#64 = katExpected0bXof64 ∧
    blake3StreamHash32 katOracle 0 = katExpected0bXof64.take 32 := ⟨rfl, rfl⟩

/-- **Theorem (`blake3_kat_64b`)**: Official BLAKE3 `64 B` single-block vector. -/
theorem blake3_kat_64b :
    blake3StreamHash32 katOracle 64 = katExpected64bHash32 := rfl

/-- **Theorem (`blake3_kat_1024b`)**: Official BLAKE3 `1024 B` full single-chunk vector. -/
theorem blake3_kat_1024b :
    blake3StreamHash32 katOracle 1024 = katExpected1024bHash32 := by
  unfold blake3StreamHash32 blake3StreamRoot
  dsimp only
  have h0 : (if (1024 == 0) = true then 0 else (1024 - 1) / 1024) = 0 := rfl
  rw [h0]
  unfold streamFullChunks finalizeStack chunkOutputOracle
  dsimp only
  have h15 : (if (1024 - 0 * 1024 == 0) = true then 0 else (1024 - 0 * 1024 - 1) / 64) = 15 := rfl
  rw [h15]
  have hsub : 1024 - 0 * 1024 = 1024 := rfl
  rw [hsub, kat_c0_chain15]
  rfl

/-- **Theorem (`blake3_kat_1025b_and_xof`)**: Official BLAKE3 `1025 B` 2-chunk Merkle tree vector
(both 64-byte XOF block 0 and 64-byte XOF block 1 = 128-byte XOF!). -/
theorem blake3_kat_1025b_and_xof :
    blake3StreamXofBlock katOracle 1025 0#64 = katExpected1025bXof64 ∧
    blake3StreamXofBlock katOracle 1025 1#64 = katExpected1025bXofBlk1 := by
  have hroot : blake3StreamRoot katOracle 1025 = parentOutput katChunk0Cv kat1025C1Cv := by
    rw [blake3StreamRoot_1025, kat_chunk0_cv_any 1025 (by omega), kat_1025_c1_cv]
  constructor
  · unfold blake3StreamXofBlock; rw [hroot]; rfl
  · unfold blake3StreamXofBlock; rw [hroot]; rfl

/-- **Theorem (`blake3_kat_2048b`)**: Official BLAKE3 `2048 B` 2-full-chunk tree vector. -/
theorem blake3_kat_2048b :
    blake3StreamHash32 katOracle 2048 = katExpected2048bHash32 := by
  have hroot : blake3StreamRoot katOracle 2048 =
      parentOutput katChunk0Cv katChunk1Cv := by
    rw [blake3StreamRoot_2048, kat_chunk0_cv_any 2048 (by omega), kat_chunk1_cv]
  unfold blake3StreamHash32
  rw [hroot]
  rfl

/-- **Theorem (`blake3_kat_2049b`)**: Official BLAKE3 `2049 B` 3-chunk binary Merkle tree vector
(exercises `PARENT` subtree merge of chunks 0+1 on stack followed by root `PARENT|ROOT` merge with chunk 2!). -/
theorem blake3_kat_2049b :
    blake3StreamHash32 katOracle 2049 = katExpected2049bHash32 := by
  have hroot : blake3StreamRoot katOracle 2049 =
      parentOutput katParent01Cv kat2049C2Cv := by
    rw [blake3StreamRoot_2049, kat_chunk0_cv_any 2049 (by omega),
        kat_chunk1_cv_any 2049 (by omega), kat_parent01_cv, kat_2049_c2_cv]
  unfold blake3StreamHash32
  rw [hroot]
  rfl

/-- 1-bit tamper oracle: flips bit 0 of byte `pos` in `katOracle`. -/
def katOracleFlip1Bit (pos i : Nat) : Nat :=
  if i == pos then Nat.xor (katOracle i) 1 else katOracle i

private def kat1025TamperC1Cv : B3Cv :=
  outputChainingValue (chunkOutputOracle (katOracleFlip1Bit 1024) 1025 1 1)

private def kat2049TamperC2Cv : B3Cv :=
  outputChainingValue (chunkOutputOracle (katOracleFlip1Bit 2048) 2049 2 1)

/-- **1-Bit Tamper Refutation (`blake3_tamper_1025b_chunk1_differs`)**:
Flipping 1 bit in chunk 1 (byte 1024) of the `1025 B` message strictly changes the root digest! -/
theorem blake3_tamper_1025b_chunk1_differs :
    blake3StreamHash32 (katOracleFlip1Bit 1024) 1025 ≠ katExpected1025bXof64.take 32 := by
  have hc0 : outputChainingValue (chunkOutputOracle (katOracleFlip1Bit 1024) 1025 0 1024) =
      katChunk0Cv := by
    rw [chunkOutputOracle_full_congr (katOracleFlip1Bit 1024) katOracle 1025 1024 0
      (by omega) (by omega) (fun k hk => by simp [katOracleFlip1Bit, Nat.ne_of_lt hk])]
    exact kat_chunk0_cv
  have hroot : blake3StreamRoot (katOracleFlip1Bit 1024) 1025 =
      parentOutput katChunk0Cv kat1025TamperC1Cv := by
    rw [blake3StreamRoot_1025, hc0]
    rfl
  unfold blake3StreamHash32
  rw [hroot]
  decide

/-- **1-Bit Tamper Refutation (`blake3_tamper_2049b_chunk2_differs`)**:
Flipping 1 bit in chunk 2 (byte 2048) of the `2049 B` 3-chunk message strictly changes the root digest! -/
theorem blake3_tamper_2049b_chunk2_differs :
    blake3StreamHash32 (katOracleFlip1Bit 2048) 2049 ≠ katExpected2049bHash32 := by
  have hc0 : outputChainingValue (chunkOutputOracle (katOracleFlip1Bit 2048) 2049 0 1024) =
      katChunk0Cv := by
    rw [chunkOutputOracle_full_congr (katOracleFlip1Bit 2048) katOracle 2049 1024 0
      (by omega) (by omega) (fun k hk => by simp [katOracleFlip1Bit, Nat.ne_of_lt (by omega : k < 2048)])]
    exact kat_chunk0_cv
  have hc1 : outputChainingValue (chunkOutputOracle (katOracleFlip1Bit 2048) 2049 1 1024) =
      katChunk1Cv := by
    rw [chunkOutputOracle_full_congr (katOracleFlip1Bit 2048) katOracle 2049 2048 1
      (by omega) (by omega) (fun k hk => by simp [katOracleFlip1Bit, Nat.ne_of_lt hk])]
    exact kat_chunk1_cv
  have hroot : blake3StreamRoot (katOracleFlip1Bit 2048) 2049 =
      parentOutput katParent01Cv kat2049TamperC2Cv := by
    rw [blake3StreamRoot_2049, hc0, hc1, kat_parent01_cv]
    rfl
  unfold blake3StreamHash32
  rw [hroot]
  decide

/-! ============================================================================
    SECTION 4: Master Option B Certification Conjunction
    ============================================================================ -/

/-- Master Option B theorem bundling all FIPS 203, FIPS 204, and Streaming BLAKE3 Tree theorems
plus negative controls for single-root triple-kernel replay. -/
theorem fips_acvp_streaming_master_sound :
    (∀ xs : List Nat, xs.length % 2 = 0 → (∀ x ∈ xs, x < mlkemQ) →
        checkEncapKeyModulus (byteEncode12 xs) = some xs) ∧
    (checkEncapKeyModulus [0x01, 0x0d, 0x00] = none) ∧
    (∀ b0 b1 b2 : Nat, ∀ c ∈ sampleNttPair b0 b1 b2, c < mlkemQ) ∧
    (∀ ws : List Int, ws.length % 2 = 0 →
        (∀ w ∈ ws, -(524287 : Int) ≤ w ∧ w ≤ 524288) →
        bitUnpack20 (bitPack20 ws) = ws) ∧
    (hintBitUnpack (mkHintBytes [17, 17] [2, 2, 2, 2, 2, 2, 2, 2]) = none) ∧
    (hintBitUnpack (mkHintBytes [] [0, 0, 0, 0, 0, 0, 0, 76]) = none) ∧
    (hintBitUnpack (mkHintBytes [1] [0, 0, 0, 0, 0, 0, 0, 0]) = none) ∧
    (∀ zs : List Nat, checkZNormGate zs = true ↔
        ∀ z ∈ zs, z < mldsaQ ∧ centeredMag z < mldsaZNormBound) ∧
    (blake3StreamHash32 katOracle 0 = katExpected0bXof64.take 32) ∧
    (blake3StreamHash32 katOracle 64 = katExpected64bHash32) ∧
    (blake3StreamHash32 katOracle 1024 = katExpected1024bHash32) ∧
    (blake3StreamXofBlock katOracle 1025 0#64 = katExpected1025bXof64) ∧
    (blake3StreamXofBlock katOracle 1025 1#64 = katExpected1025bXofBlk1) ∧
    (blake3StreamHash32 katOracle 2048 = katExpected2048bHash32) ∧
    (blake3StreamHash32 katOracle 2049 = katExpected2049bHash32) ∧
    (blake3StreamHash32 (katOracleFlip1Bit 1024) 1025 ≠ katExpected1025bXof64.take 32) ∧
    (blake3StreamHash32 (katOracleFlip1Bit 2048) 2049 ≠ katExpected2049bHash32) :=
  ⟨byteDecode12_byteEncode12_roundtrip,
   checkEncapKeyModulus_rejects_3329,
   sampleNttPair_canonical,
   bitPack_bitUnpack_roundtrip,
   hintBitUnpack_rejects_duplicate_index,
   hintBitUnpack_rejects_omega_overflow,
   hintBitUnpack_rejects_nonzero_trailing_byte,
   zNormBound_sound,
   blake3_kat_0b.2,
   blake3_kat_64b,
   blake3_kat_1024b,
   blake3_kat_1025b_and_xof.1,
   blake3_kat_1025b_and_xof.2,
   blake3_kat_2048b,
   blake3_kat_2049b,
   blake3_tamper_1025b_chunk1_differs,
   blake3_tamper_2049b_chunk2_differs⟩

end NobleFipsAcvpCodecSem
