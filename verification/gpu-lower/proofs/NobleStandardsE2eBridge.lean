/-
  NobleStandardsE2eBridge.lean
  ============================
  End-to-End Universal Refinement Bridge (`Noble v3.0`) connecting the canonical
  RFC / FIPS / SP-800 / ITU-T reference specifications in `NobleStandardsSpecLib`
  to concrete `.nssa`-style bounded-word (`BitVec 8` / `BitVec 32` / `BitVec 64`)
  and bounded-loop lowering models across Noble's shipped cryptographic and
  hostile-input parser standards, plus explicit fail-closed mutant counterexamples.

  Covered Universal (`∀`) Refinement Bridges:
    1. BLAKE3            — `nssa_blake3_g_refines_spec` & `nssa_blake3_round_refines_spec`
    2. RFC 8439 ChaCha20 — `nssa_chacha_qr_refines_spec`
    3. RFC 3629 UTF-8    — `nssa_utf8_step_refines_standard_spec` & `nssa_utf8_validate_list_refines_standard_spec`
    4. RFC 8259 JSON     — `nssa_json_structural_refines_standard_spec` (+ UTF-8 ASCII validity bridge)
    5. ITU-T X.690 DER   — `nssa_asn1_der_length_refines_standard_spec` & `nssa_asn1_der_tlv_refines_standard_spec`
    6. RFC 1035 DNS      — `nssa_dns_label_refines_standard_spec`
    7. RFC 8949 CBOR     — `nssa_cbor_head_refines_standard_spec`
    8. SP 800-208 LMS    — `nssa_lms_chain_refines_spec` & `nssa_lms_chain_monotone_compose`

  Explicit Fail-Closed Mutant Counterexamples:
    - Wrong BLAKE3 rotation constant (`15` vs `16`)
    - Wrong ChaCha20 shift constant (`15` vs `16`)
    - Non-minimal ASN.1 DER long-form length (`< 128`)
    - Overlong UTF-8 lead byte (`0xC0 0xAF`)

  Verification Discipline:
    - Pure Lean 4.35 (`0 sorry`, `0 axiom`, `0 native_decide`, `0 bv_decide`).
    - `#print axioms` strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`.
    - Passes 4-kernel check: `lean` 4.35.0, `nanoda_bin` (strict 8 MiB stack),
      `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
    - ZERO duplicate `inductive`/`structure` type names across `verification/gpu-lower/proofs/`.
-/

import NobleStandardsSpecLib

namespace NobleStandardsE2eBridge

open NobleStandardsSpecLib

/-! ============================================================================
    SECTION 1: BLAKE3 Quarter-Round `G` & 32-Bit Shift/OR Rotation Refinement
    ============================================================================ -/

/-- `.nssa`-style 32-bit right rotation lowered via unsigned shifts and bitwise OR. -/
@[inline] def nssaRotr32 (x : BitVec 32) (r : Nat) : BitVec 32 :=
  (x >>> r) ||| (x <<< (32 - r))

private theorem nssaRotr32_eq_rotateRight (x : BitVec 32) (r : Nat) (hr1 : 0 < r) (hr2 : r < 32) :
    nssaRotr32 x r = BitVec.rotateRight x r := by
  ext i hi
  simp only [nssaRotr32, BitVec.getElem_or, BitVec.getElem_ushiftRight,
             BitVec.getElem_shiftLeft, BitVec.getElem_rotateRight, Nat.mod_eq_of_lt hr2]
  by_cases h : i < 32 - r
  · have hlt : r + i < 32 := by omega
    simp [h, BitVec.getLsbD_eq_getElem hlt]
  · have hge : 32 ≤ r + i := by omega
    have hlsb : x.getLsbD (r + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) hge))
    simp [h, hlsb]

theorem nssa_blake3_rotr16_eq (x : BitVec 32) : nssaRotr32 x 16 = BitVec.rotateRight x 16 :=
  nssaRotr32_eq_rotateRight x 16 (by omega) (by omega)

theorem nssa_blake3_rotr12_eq (x : BitVec 32) : nssaRotr32 x 12 = BitVec.rotateRight x 12 :=
  nssaRotr32_eq_rotateRight x 12 (by omega) (by omega)

theorem nssa_blake3_rotr8_eq (x : BitVec 32) : nssaRotr32 x 8 = BitVec.rotateRight x 8 :=
  nssaRotr32_eq_rotateRight x 8 (by omega) (by omega)

theorem nssa_blake3_rotr7_eq (x : BitVec 32) : nssaRotr32 x 7 = BitVec.rotateRight x 7 :=
  nssaRotr32_eq_rotateRight x 7 (by omega) (by omega)

/-- Concrete `.nssa`-lowered BLAKE3 quarter-round `G` using shift/OR rotations. -/
@[inline] def nssaBlake3G (a b c d mx my : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := (a + b) + mx
  let d1 := nssaRotr32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := nssaRotr32 (b ^^^ c1) 12
  let a2 := (a1 + b1) + my
  let d2 := nssaRotr32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := nssaRotr32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Universal BLAKE3 quarter-round `G` refinement bridging `.nssa` shift/OR lowering to
    `NobleStandardsSpecLib.blake3G`. -/
theorem nssa_blake3_g_refines_spec (a b c d mx my : BitVec 32) :
    nssaBlake3G a b c d mx my = blake3G a b c d mx my := by
  unfold nssaBlake3G blake3G
  simp only [nssa_blake3_rotr16_eq, nssa_blake3_rotr12_eq, nssa_blake3_rotr8_eq, nssa_blake3_rotr7_eq]

/-- Concrete `.nssa`-lowered BLAKE3 full round using `nssaBlake3G`. -/
def nssaBlake3Round (s m : StdBlake3Words16) : StdBlake3Words16 :=
  let (a0, b0, c0, d0) := nssaBlake3G s.w0 s.w4 s.w8  s.w12 m.w0 m.w1
  let (a1, b1, c1, d1) := nssaBlake3G s.w1 s.w5 s.w9  s.w13 m.w2 m.w3
  let (a2, b2, c2, d2) := nssaBlake3G s.w2 s.w6 s.w10 s.w14 m.w4 m.w5
  let (a3, b3, c3, d3) := nssaBlake3G s.w3 s.w7 s.w11 s.w15 m.w6 m.w7
  let (e0, f1, g2, h3) := nssaBlake3G a0 b1 c2 d3 m.w8  m.w9
  let (e1, f2, g3, h0) := nssaBlake3G a1 b2 c3 d0 m.w10 m.w11
  let (e2, f3, g0, h1) := nssaBlake3G a2 b3 c0 d1 m.w12 m.w13
  let (e3, f0, g1, h2) := nssaBlake3G a3 b0 c1 d2 m.w14 m.w15
  { w0 := e0, w1 := e1, w2 := e2, w3 := e3
    w4 := f0, w5 := f1, w6 := f2, w7 := f3
    w8 := g0, w9 := g1, w10 := g2, w11 := g3
    w12 := h0, w13 := h1, w14 := h2, w15 := h3 }

/-- Universal BLAKE3 round refinement bridging `nssaBlake3Round` to `blake3Round`. -/
theorem nssa_blake3_round_refines_spec (s m : StdBlake3Words16) :
    nssaBlake3Round s m = blake3Round s m := by
  unfold nssaBlake3Round blake3Round
  simp only [nssa_blake3_g_refines_spec]

/-! ============================================================================
    SECTION 2: RFC 8439 ChaCha20 Quarter-Round Refinement (`BitVec 32` → `Nat`)
    ============================================================================ -/

/-- `.nssa`-style 32-bit left rotation lowered via unsigned shifts and bitwise OR. -/
@[inline] def nssaRotl32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x <<< n) ||| (x >>> (32 - n))

private theorem nssaAdd32_toNat (a b : BitVec 32) :
    (a + b).toNat = add32 a.toNat b.toNat := by
  unfold add32 mask32
  exact BitVec.toNat_add a b

private theorem nssaXor32_toNat (a b : BitVec 32) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat :=
  BitVec.toNat_xor a b

private theorem nssaRotl32_toNat (x : BitVec 32) (n : Nat) :
    (nssaRotl32 x n).toNat = rotl32 x.toNat n := by
  unfold nssaRotl32 rotl32 mask32
  have hlt : x.toNat < 4294967296 := x.isLt
  have hmod : x.toNat % 4294967296 = x.toNat := Nat.mod_eq_of_lt hlt
  rw [hmod, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]

/-- Concrete `.nssa`-lowered RFC 8439 §2.1 ChaCha20 quarter-round over `BitVec 32` registers. -/
@[inline] def nssaChaChaQr (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b
  let d1 := nssaRotl32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := nssaRotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := nssaRotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := nssaRotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Universal RFC 8439 ChaCha20 quarter-round refinement bridging `.nssa` `BitVec 32` registers
    to `NobleStandardsSpecLib.chachaQuarterRound`. -/
theorem nssa_chacha_qr_refines_spec (a b c d : BitVec 32) :
    let (a', b', c', d') := nssaChaChaQr a b c d
    (a'.toNat, b'.toNat, c'.toNat, d'.toNat) =
      chachaQuarterRound a.toNat b.toNat c.toNat d.toNat := by
  unfold nssaChaChaQr chachaQuarterRound
  simp only [nssaAdd32_toNat, nssaXor32_toNat, nssaRotl32_toNat]

/-! ============================================================================
    SECTION 3: RFC 3629 UTF-8 Byte-Step & Validator Refinement
    ============================================================================ -/

/-- `.nssa`-style unsigned-subtraction range check lowering for `lo ≤ b && b < lo + span`. -/
@[inline] def nssaInByteSpan (b lo span : Nat) : Bool :=
  decide (lo ≤ b) && decide (b - lo < span)

private theorem nssaInByteSpan_eq (b lo span : Nat) :
    nssaInByteSpan b lo span = inByteSpan b lo span := by
  unfold nssaInByteSpan inByteSpan
  by_cases h1 : lo ≤ b
  · by_cases h2 : b < lo + span
    · have h3 : b - lo < span := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(b - lo < span) := by omega
      simp [h1, h2, h3]
  · simp [h1]

/-- Concrete `.nssa`-lowered RFC 3629 UTF-8 single-character step decoder. -/
def nssaUtf8StepAt (rd : Nat → Nat) (len off : Nat) : Option Nat :=
  let b0 := rd off
  if b0 < 0x80 then some (off + 1)
  else if b0 < 0xC2 then none
  else if b0 < 0xE0 then
    if off + 2 ≤ len then
      let b1 := rd (off + 1)
      if nssaInByteSpan b1 0x80 0x40 then some (off + 2) else none
    else none
  else if b0 < 0xF0 then
    if off + 3 ≤ len then
      let b1 := rd (off + 1)
      let b2 := rd (off + 2)
      if !nssaInByteSpan b2 0x80 0x40 then none
      else if b0 == 0xE0 then
        if nssaInByteSpan b1 0xA0 0x20 then some (off + 3) else none
      else if b0 == 0xED then
        if nssaInByteSpan b1 0x80 0x20 then some (off + 3) else none
      else
        if nssaInByteSpan b1 0x80 0x40 then some (off + 3) else none
    else none
  else if b0 ≤ 0xF4 then
    if off + 4 ≤ len then
      let b1 := rd (off + 1)
      let b2 := rd (off + 2)
      let b3 := rd (off + 3)
      if !nssaInByteSpan b2 0x80 0x40 then none
      else if !nssaInByteSpan b3 0x80 0x40 then none
      else if b0 == 0xF0 then
        if nssaInByteSpan b1 0x90 0x30 then some (off + 4) else none
      else if b0 == 0xF4 then
        if nssaInByteSpan b1 0x80 0x10 then some (off + 4) else none
      else
        if nssaInByteSpan b1 0x80 0x40 then some (off + 4) else none
    else none
  else none

/-- Universal RFC 3629 UTF-8 single-step refinement theorem. -/
theorem nssa_utf8_step_refines_standard_spec (rd : Nat → Nat) (len off : Nat) :
    nssaUtf8StepAt rd len off = utf8StepAt rd len off := by
  unfold nssaUtf8StepAt utf8StepAt
  simp only [nssaInByteSpan_eq]

/-- Concrete `.nssa` bounded-fuel UTF-8 validation loop. -/
def nssaUtf8ValidateFuel (rd : Nat → Nat) (len : Nat) : Nat → Nat → Bool
  | 0, off => off ≥ len
  | fuel + 1, off =>
    if off ≥ len then true
    else
      match nssaUtf8StepAt rd len off with
      | some nextOff => nssaUtf8ValidateFuel rd len fuel nextOff
      | none => false

def nssaUtf8ValidateList (bs : List Nat) : Bool :=
  let rd := fun i => bs.getD i 0
  nssaUtf8ValidateFuel rd bs.length bs.length 0

theorem nssa_utf8_validate_fuel_refines_standard_spec (rd : Nat → Nat) (len fuel off : Nat) :
    nssaUtf8ValidateFuel rd len fuel off = utf8ValidateFuel rd len fuel off := by
  induction fuel generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold nssaUtf8ValidateFuel utf8ValidateFuel
    rw [nssa_utf8_step_refines_standard_spec]
    by_cases hdone : off ≥ len
    · simp [hdone]
    · simp only [hdone, ↓reduceIte]
      cases hstep : utf8StepAt rd len off with
      | none => rfl
      | some nextOff => exact ih nextOff

theorem nssa_utf8_validate_list_refines_standard_spec (bs : List Nat) :
    nssaUtf8ValidateList bs = utf8ValidateList bs :=
  nssa_utf8_validate_fuel_refines_standard_spec (fun i => bs.getD i 0) bs.length bs.length 0

/-! ============================================================================
    SECTION 4: RFC 8259 JSON Structural Byte Classifier Refinement
    ============================================================================ -/

/-- Canonical RFC 8259 §2 JSON structural-character predicate (`{ } [ ] : ,`). -/
def jsonStructuralSpec (b : Nat) : Bool :=
  b == 0x7B || b == 0x7D || b == 0x5B || b == 0x5D || b == 0x3A || b == 0x2C

/-- Concrete `.nssa`-lowered branchless `BitVec 8` structural byte classifier:
    folds `{`/`[` (`0x7B`/`0x5B`) and `}`/`]` (`0x7D`/`0x5D`) via bit-5 mask `0xDF#8`
    before checking `:` (`0x3A`) and `,` (`0x2C`). -/
@[inline] def nssaJsonStructuralByte (b : BitVec 8) : Bool :=
  let folded := b &&& 0xDF#8
  let isBracket := (folded == 0x5B#8) || (folded == 0x5D#8)
  isBracket || (b == 0x3A#8) || (b == 0x2C#8)

private theorem bv8_mask_df_iff (b target : BitVec 8) (ht5 : target[5] = false) :
    b &&& 0xDF#8 = target ↔ b = target ∨ b = (target ||| 0x20#8) := by
  constructor
  · intro h
    cases hb5 : b[5]
    · left
      ext i hi
      have hi_eq := congrArg (fun v : BitVec 8 => v[i]) h
      simp only [BitVec.getElem_and] at hi_eq
      match i with
      | 5 => simp [hb5, ht5]
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 => simpa using hi_eq
    · right
      ext i hi
      have hi_eq := congrArg (fun v : BitVec 8 => v[i]) h
      simp only [BitVec.getElem_and] at hi_eq
      simp only [BitVec.getElem_or]
      match i with
      | 5 => simp [hb5]
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 => simpa using hi_eq
  · intro h
    rcases h with rfl | rfl
    · ext i hi
      simp only [BitVec.getElem_and]
      match i with
      | 5 => simp [ht5]
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 => simp
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or]
      match i with
      | 5 => simp [ht5]
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 => simp

private theorem bv8_eq_ofNat_iff (b : BitVec 8) (c : Nat) (hc : c < 256) :
    (b == BitVec.ofNat 8 c) = (b.toNat == c) := by
  by_cases h : b.toNat = c
  · have hbv : b = BitVec.ofNat 8 c := BitVec.eq_of_toNat_eq (by simp [h, Nat.mod_eq_of_lt hc])
    simp [hbv, Nat.mod_eq_of_lt hc]
  · have hbv : b ≠ BitVec.ofNat 8 c := by
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt hc] at htn
      exact h htn
    simp [beq_false_of_ne h, beq_false_of_ne hbv]

/-- Universal RFC 8259 JSON structural byte classifier refinement (`∀ b : BitVec 8`). -/
theorem nssa_json_structural_refines_standard_spec (b : BitVec 8) :
    nssaJsonStructuralByte b = jsonStructuralSpec b.toNat := by
  unfold nssaJsonStructuralByte jsonStructuralSpec
  have h5b : (b &&& 0xDF#8 == 0x5B#8) = ((b == 0x5B#8) || (b == 0x7B#8)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq]
    simpa using bv8_mask_df_iff b 0x5B#8 rfl
  have h5d : (b &&& 0xDF#8 == 0x5D#8) = ((b == 0x5D#8) || (b == 0x7D#8)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq]
    simpa using bv8_mask_df_iff b 0x5D#8 rfl
  dsimp only
  rw [h5b, h5d]
  rw [bv8_eq_ofNat_iff b 0x5B (by omega), bv8_eq_ofNat_iff b 0x7B (by omega),
      bv8_eq_ofNat_iff b 0x5D (by omega), bv8_eq_ofNat_iff b 0x7D (by omega),
      bv8_eq_ofNat_iff b 0x3A (by omega), bv8_eq_ofNat_iff b 0x2C (by omega)]
  cases (b.toNat == 0x7B) <;> cases (b.toNat == 0x7D) <;> cases (b.toNat == 0x5B) <;>
    cases (b.toNat == 0x5D) <;> cases (b.toNat == 0x3A) <;> cases (b.toNat == 0x2C) <;> rfl

/-- Every JSON structural byte is strictly ASCII (`< 0x80`) and therefore valid 1-byte RFC 3629 UTF-8. -/
theorem nssa_json_structural_implies_valid_utf8 (b : BitVec 8)
    (hstruct : nssaJsonStructuralByte b = true) :
    utf8ValidateList [b.toNat] = true := by
  rw [nssa_json_structural_refines_standard_spec] at hstruct
  have hascii : b.toNat < 0x80 := by
    unfold jsonStructuralSpec at hstruct
    simp only [Bool.or_eq_true, beq_iff_eq] at hstruct
    omega
  exact rfc3629_ascii_always_valid [b.toNat] (fun x hx => by
    simp only [List.mem_singleton] at hx
    omega)

/-! ============================================================================
    SECTION 5: ITU-T X.690 ASN.1 DER Short-vs-Long Length & TLV Refinement
    ============================================================================ -/

/-- `.nssa`-style 64-bit shift-by-7 canonical DER length-form check (matching `asn1DerGateSpec`). -/
@[inline] def nssaDerLengthFormCanonical (isLong : Bool) (contentLen : BitVec 64) : Bool :=
  let hi := contentLen >>> 7
  if isLong then hi != 0#64 else hi == 0#64

private theorem bv64_ushiftRight7_eq_zero_iff (x : BitVec 64) :
    (x >>> 7 == 0#64) = decide (x.toNat < 128) := by
  have hdiv : (x >>> 7).toNat = x.toNat / 128 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : x.toNat < 128
  · have hq : (x >>> 7).toNat = 0 := by omega
    have hbv : x >>> 7 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hq)
    simp [h, hbv]
  · have hq : (x >>> 7).toNat ≠ 0 := by omega
    have hbv : x >>> 7 ≠ 0#64 := fun heq => hq (by simp [heq])
    simp [h, hbv]

/-- Universal ITU-T X.690 DER short-vs-long length canonicality refinement (`∀ isLong, contentLen : BitVec 64`). -/
theorem nssa_asn1_der_length_refines_standard_spec (isLong : Bool) (contentLen : BitVec 64) :
    nssaDerLengthFormCanonical isLong contentLen =
      derLengthFormCanonical isLong contentLen.toNat := by
  unfold nssaDerLengthFormCanonical derLengthFormCanonical
  cases isLong with
  | false =>
    simpa using bv64_ushiftRight7_eq_zero_iff contentLen
  | true =>
    have h := bv64_ushiftRight7_eq_zero_iff contentLen
    by_cases hlt : contentLen.toNat < 128
    · have h0 : (contentLen >>> 7 == 0#64) = true := by simpa [hlt] using h
      have hne : (contentLen >>> 7 != 0#64) = false := by simp [bne, h0]
      have hge : ¬(contentLen.toNat ≥ 128) := by omega
      simp [hne, hge]
    · have h0 : (contentLen >>> 7 == 0#64) = false := by simpa [hlt] using h
      have hne : (contentLen >>> 7 != 0#64) = true := by simp [bne, h0]
      have hge : contentLen.toNat ≥ 128 := by omega
      simp [hne, hge]

/-- `.nssa`-style byte-level ASN.1 DER TLV decoder using `BitVec 8` tag/length shifts & bitmasks
    (`tag8 &&& 0x1F#8 == 0x1F#8`, `len8 >>> 7 == 0#8`, `len8 &&& 0x7F#8`). -/
def nssaDerDecodeByteTlv (bs : List Nat) (off : Nat) : Option StdDerDecodedTlv :=
  if off + 2 > bs.length then none
  else
    let tag := bs.getD off 0
    let lenByte := bs.getD (off + 1) 0
    if tag ≥ 256 || lenByte ≥ 256 then none
    else
      let tag8 := BitVec.ofNat 8 tag
      let len8 := BitVec.ofNat 8 lenByte
      if (tag8 &&& 0x1F#8) == 0x1F#8 then none
      else if (len8 >>> 7) == 0#8 then
        if off + 2 + lenByte ≤ bs.length then
          some { tag, isLong := false, hdrLen := 2, contentLen := lenByte }
        else none
      else if len8 == 0x80#8 || len8 == 0xFF#8 then none
      else
        let numOctets := (len8 &&& 0x7F#8).toNat
        if numOctets == 0 || numOctets > 8 then none
        else if off + 2 + numOctets > bs.length then none
        else if bs.getD (off + 2) 0 % 256 == 0 then none
        else
          let contentLen := stdReadBeNat bs (off + 2) numOctets
          if contentLen < 128 then none
          else if off + 2 + numOctets + contentLen ≤ bs.length then
            some { tag, isLong := true, hdrLen := 2 + numOctets, contentLen }
          else none

private theorem bv8_and_mask_toNat (n k : Nat) (hn : n < 256) (hk : k ≤ 8) :
    (BitVec.ofNat 8 n &&& BitVec.ofNat 8 (2 ^ k - 1)).toNat = n % 2 ^ k := by
  have hm : 2 ^ k - 1 < 256 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]
  exact Nat.and_two_pow_sub_one_eq_mod n k

private theorem bv8_ushiftRight_toNat (n k : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n >>> k).toNat = n / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

private theorem bv8_and_1f_eq_mod32 (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 8 n &&& 0x1F#8) == 0x1F#8) = (n % 32 == 31) := by
  have htn : (BitVec.ofNat 8 n &&& 0x1F#8).toNat = n % 32 := by
    simpa using bv8_and_mask_toNat n 5 hn (by omega)
  rw [bv8_eq_ofNat_iff (BitVec.ofNat 8 n &&& 0x1F#8) 31 (by omega), htn]

private theorem bv8_shr7_eq_zero_iff_lt128 (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 8 n >>> 7) == 0#8) = decide (n < 128) := by
  have htn : (BitVec.ofNat 8 n >>> 7).toNat = n / 128 := by
    simpa using bv8_ushiftRight_toNat n 7 hn
  rw [bv8_eq_ofNat_iff (BitVec.ofNat 8 n >>> 7) 0 (by omega), htn]
  by_cases h : n < 128
  · have hq : n / 128 = 0 := by omega
    simp [h, hq]
  · have hq : n / 128 ≠ 0 := by omega
    simp [h, beq_false_of_ne hq]

private theorem bv8_eq_const_iff (n c : Nat) (hn : n < 256) (hc : c < 256) :
    (BitVec.ofNat 8 n == BitVec.ofNat 8 c) = (n == c) := by
  rw [bv8_eq_ofNat_iff (BitVec.ofNat 8 n) c hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv8_and_7f_eq_sub128 (n : Nat) (hn1 : 128 ≤ n) (hn2 : n < 256) :
    (BitVec.ofNat 8 n &&& 0x7F#8).toNat = n - 128 := by
  have htn : (BitVec.ofNat 8 n &&& 0x7F#8).toNat = n % 128 := by
    simpa using bv8_and_mask_toNat n 7 hn2 (by omega)
  omega

/-- Universal ITU-T X.690 byte-level ASN.1 DER TLV decoder refinement. -/
theorem nssa_asn1_der_tlv_refines_standard_spec (bs : List Nat) (off : Nat) :
    nssaDerDecodeByteTlv bs off = derDecodeByteTlv bs off := by
  unfold nssaDerDecodeByteTlv derDecodeByteTlv
  by_cases hlen : off + 2 > bs.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte]
    generalize htag : bs.getD off 0 = tag
    generalize hlb : bs.getD (off + 1) 0 = lenByte
    by_cases hbounds : tag ≥ 256 || lenByte ≥ 256
    · simp [hbounds]
    · have htag_lt : tag < 256 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbounds; omega
      have hlb_lt : lenByte < 256 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbounds; omega
      simp only [hbounds, Bool.false_eq_true, ↓reduceIte]
      rw [bv8_and_1f_eq_mod32 tag htag_lt]
      by_cases htag31 : (tag % 32 == 31) = true
      · simp [htag31]
      · simp only [htag31]
        rw [bv8_shr7_eq_zero_iff_lt128 lenByte hlb_lt]
        by_cases hshort : lenByte < 128
        · simp [hshort]
        · have hlb_ge : 128 ≤ lenByte := by omega
          have h80 : (BitVec.ofNat 8 lenByte == 0x80#8) = (lenByte == 0x80) :=
            bv8_eq_const_iff lenByte 0x80 hlb_lt (by omega)
          have hff : (BitVec.ofNat 8 lenByte == 0xFF#8) = (lenByte == 0xFF) :=
            bv8_eq_const_iff lenByte 0xFF hlb_lt (by omega)
          have h7f : (BitVec.ofNat 8 lenByte &&& 0x7F#8).toNat = lenByte - 0x80 :=
            bv8_and_7f_eq_sub128 lenByte hlb_ge hlb_lt
          simp [hshort, h80, hff, h7f]

/-! ============================================================================
    SECTION 6: RFC 1035 DNS Label Length & Compression Pointer Refinement
    ============================================================================ -/

/-- `.nssa`-style `BitVec 8` DNS tag bit-classification and 14-bit pointer calculation. -/
def nssaDnsNameStep (pkt : List Nat) (st : StdDnsNameState) : StdDnsNameState :=
  if st.err != 0 || st.done then st
  else if st.cur ≥ pkt.length then { st with err := -2 }
  else
    let tag := pkt.getD st.cur 0
    if tag < 256 then
      let tag8 := BitVec.ofNat 8 tag
      let cls := tag8 >>> 6
      if tag8 == 0#8 then
        let nl := st.nameLen + 1
        if nl > 255 then { st with err := -5 }
        else
          { st with
            nameLen := nl
            wireEnd := if st.jumped then st.wireEnd else st.cur + 1
            done := true }
      else if cls == 3#8 then
        if st.cur + 1 ≥ pkt.length then { st with err := -2 }
        else
          let lo := pkt.getD (st.cur + 1) 0
          let ptr := ((tag8 &&& 0x3F#8).toNat <<< 8) ||| lo
          if 12 ≤ ptr && ptr < st.cur then
            { st with
              cur := ptr
              jumped := true
              wireEnd := if st.jumped then st.wireEnd else st.cur + 2 }
          else { st with err := -3 }
      else if cls == 0#8 then
        let adv := tag + 1
        let nextCur := st.cur + adv
        if nextCur > pkt.length then { st with err := -2 }
        else
          let nl := st.nameLen + adv
          if nl > 255 then { st with err := -5 }
          else { st with cur := nextCur, nameLen := nl }
      else { st with err := -4 }
    else dnsNameStep pkt st

private theorem nat_and_c0_eq (n : Nat) (hn : n < 256) :
    n &&& 0xC0 = (n / 64) * 64 := by
  have h1 : n &&& 0xC0 = ((n >>> 6) &&& 3) <<< 6 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    match i with
    | 0 => simp
    | 1 => have h192 : Nat.testBit 192 1 = false := rfl; simp [h192]
    | 2 => have h192 : Nat.testBit 192 2 = false := rfl; simp [h192]
    | 3 => have h192 : Nat.testBit 192 3 = false := rfl; simp [h192]
    | 4 => have h192 : Nat.testBit 192 4 = false := rfl; simp [h192]
    | 5 => have h192 : Nat.testBit 192 5 = false := rfl; simp [h192]
    | 6 => have h192 : Nat.testBit 192 6 = true := rfl; simp [h192]
    | 7 =>
      have h192 : Nat.testBit 192 7 = true := rfl
      have h3 : Nat.testBit 3 1 = true := rfl
      simp [h192, h3]
    | k + 8 =>
      have hhi : n.testBit (k + 8) = false :=
        Nat.testBit_lt_two_pow (by
          have : 256 ≤ 2 ^ (k + 8) := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ k + 8)
            simpa using this
          omega)
      have hhi2 : n.testBit (6 + (k + 2)) = false := by
        have : 6 + (k + 2) = k + 8 := by omega
        rw [this]; exact hhi
      simp [hhi, hhi2]
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hq : n / 64 < 4 := by omega
  have hmod : (n / 2 ^ 6) &&& 3 = n / 64 := by
    have : (n / 64) &&& (2 ^ 2 - 1) = (n / 64) % 2 ^ 2 :=
      Nat.and_two_pow_sub_one_eq_mod (n / 64) 2
    simpa [Nat.mod_eq_of_lt hq] using this
  rw [hmod]

private theorem bv8_dns_cls3_iff (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 8 n >>> 6) == 3#8) = ((n &&& 0xC0) == 0xC0) := by
  have htn : (BitVec.ofNat 8 n >>> 6).toNat = n / 64 := by
    simpa using bv8_ushiftRight_toNat n 6 hn
  rw [bv8_eq_ofNat_iff (BitVec.ofNat 8 n >>> 6) 3 (by omega), htn, nat_and_c0_eq n hn]
  by_cases h : n / 64 = 3
  · simp [h]
  · have hne : n / 64 * 64 ≠ 0xC0 := by omega
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem bv8_dns_cls0_iff (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 8 n >>> 6) == 0#8) = ((n &&& 0xC0) == 0) := by
  have htn : (BitVec.ofNat 8 n >>> 6).toNat = n / 64 := by
    simpa using bv8_ushiftRight_toNat n 6 hn
  rw [bv8_eq_ofNat_iff (BitVec.ofNat 8 n >>> 6) 0 (by omega), htn, nat_and_c0_eq n hn]
  by_cases h : n / 64 = 0
  · simp [h]
  · have hne : n / 64 * 64 ≠ 0 := by omega
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem bv8_dns_and3f_eq (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n &&& 0x3F#8).toNat = n &&& 0x3F := by
  have h1 : (BitVec.ofNat 8 n &&& 0x3F#8).toNat = n % 64 := by
    simpa using bv8_and_mask_toNat n 6 hn (by omega)
  have h2 : n &&& 0x3F = n % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 6
  rw [h1, h2]

/-- Universal RFC 1035 DNS label-length & backward-pointer refinement (`∀ pkt st`). -/
theorem nssa_dns_label_refines_standard_spec (pkt : List Nat) (st : StdDnsNameState) :
    nssaDnsNameStep pkt st = dnsNameStep pkt st := by
  unfold nssaDnsNameStep
  by_cases hskip : st.err != 0 || st.done
  · unfold dnsNameStep; simp [hskip]
  · by_cases hcur : st.cur ≥ pkt.length
    · unfold dnsNameStep; simp [hskip, hcur]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hcur]
      by_cases hlt : pkt.getD st.cur 0 < 256
      · simp only [hlt, ↓reduceIte]
        unfold dnsNameStep
        simp only [hskip, Bool.false_eq_true, ↓reduceIte, hcur]
        generalize htag : pkt.getD st.cur 0 = tag at hlt ⊢
        have hz : (BitVec.ofNat 8 tag == 0#8) = (tag == 0) :=
          bv8_eq_const_iff tag 0 hlt (by omega)
        have hc3 := bv8_dns_cls3_iff tag hlt
        have hc0 := bv8_dns_cls0_iff tag hlt
        have h3f := bv8_dns_and3f_eq tag hlt
        simp only [hz, hc3, hc0, h3f]
      · simp only [hlt, ↓reduceIte]

/-! ============================================================================
    SECTION 7: RFC 8949 §4.2 CBOR Major-Type & Canonical Head Decoder Refinement
    ============================================================================ -/

/-- `.nssa`-style `BitVec 8` CBOR major-type extraction (`b0 >>> 5`). -/
@[inline] def nssaCborMajor (b0 : BitVec 8) : Nat := (b0 >>> 5).toNat

/-- `.nssa`-style `BitVec 8` CBOR additional-info extraction (`b0 &&& 0x1F#8`). -/
@[inline] def nssaCborAi (b0 : BitVec 8) : Nat := (b0 &&& 0x1F#8).toNat

private theorem nssaCborMajor_eq_div32 (n : Nat) (hn : n < 256) :
    nssaCborMajor (BitVec.ofNat 8 n) = n / 32 := by
  simpa [nssaCborMajor] using bv8_ushiftRight_toNat n 5 hn

private theorem nssaCborAi_eq_mod32 (n : Nat) (hn : n < 256) :
    nssaCborAi (BitVec.ofNat 8 n) = n % 32 := by
  simpa [nssaCborAi] using bv8_and_mask_toNat n 5 hn (by omega)

/-- Universal CBOR initial-byte shift/mask decomposition theorem (`∀ b0 : BitVec 8`). -/
theorem nssa_cbor_initial_byte_decomp (b0 : BitVec 8) :
    nssaCborMajor b0 = b0.toNat / 32 ∧ nssaCborAi b0 = b0.toNat % 32 := by
  constructor
  · have h := nssaCborMajor_eq_div32 b0.toNat b0.isLt
    simpa [BitVec.ofNat_toNat] using h
  · have h := nssaCborAi_eq_mod32 b0.toNat b0.isLt
    simpa [BitVec.ofNat_toNat] using h

/-- Concrete `.nssa`-lowered RFC 8949 §4.2.1 canonical CBOR header decoder using
    `BitVec 8` shift/mask extraction for `major` and `ai`. -/
def nssaCborDecodeByteHead (bs : List Nat) (off : Nat) : Option StdCborDecodedHead :=
  if off ≥ bs.length then none
  else
    let b0 := bs.getD off 0
    if b0 ≥ 256 then none
    else
      let b0_8 := BitVec.ofNat 8 b0
      let major := nssaCborMajor b0_8
      let ai := nssaCborAi b0_8
      if ai < 24 then
        some { major, ai, hdrLen := 1, argVal := ai }
      else if ai == 24 then
        if off + 2 ≤ bs.length then
          let v := stdReadBeNat bs (off + 1) 1
          if v ≥ 24 then some { major, ai, hdrLen := 2, argVal := v } else none
        else none
      else if ai == 25 then
        if off + 3 ≤ bs.length then
          let v := stdReadBeNat bs (off + 1) 2
          if v ≥ 256 then some { major, ai, hdrLen := 3, argVal := v } else none
        else none
      else if ai == 26 then
        if off + 5 ≤ bs.length then
          let v := stdReadBeNat bs (off + 1) 4
          if v ≥ 65536 then some { major, ai, hdrLen := 5, argVal := v } else none
        else none
      else if ai == 27 then
        if off + 9 ≤ bs.length then
          let v := stdReadBeNat bs (off + 1) 8
          if v ≥ 4294967296 then some { major, ai, hdrLen := 9, argVal := v } else none
        else none
      else none

/-- Universal RFC 8949 §4.2 CBOR canonical head decoder refinement (`∀ bs off`). -/
theorem nssa_cbor_head_refines_standard_spec (bs : List Nat) (off : Nat) :
    nssaCborDecodeByteHead bs off = cborDecodeByteHead bs off := by
  unfold nssaCborDecodeByteHead cborDecodeByteHead
  by_cases hlen : off ≥ bs.length
  · simp [hlen]
  · simp only [hlen, ↓reduceIte]
    generalize hb : bs.getD off 0 = b0
    by_cases hge : b0 ≥ 256
    · simp [hge]
    · have hlt : b0 < 256 := by omega
      simp only [hge, ↓reduceIte, nssaCborMajor_eq_div32 b0 hlt, nssaCborAi_eq_mod32 b0 hlt]

/-! ============================================================================
    SECTION 8: NIST SP 800-208 LMS / LM-OTS WOTS+ Chain Refinement & Monotonicity
    ============================================================================ -/

/-- `.nssa`-style bounded-loop LM-OTS WOTS+ hash chain accumulator (tracks explicit
    monotonic step index `j` and remaining iteration counter `rem`). -/
def nssaLmotsChainIter (I : List Nat) (q i : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, acc => acc
  | j, rem + 1, acc =>
    let next := lmotsChainStep I q i j acc
    nssaLmotsChainIter I q i (j + 1) rem next

/-- Universal SP 800-208 LM-OTS WOTS+ chain step-correspondence refinement theorem. -/
theorem nssa_lms_chain_refines_spec (I : List Nat) (q i j steps : Nat) (x : List Nat) :
    nssaLmotsChainIter I q i j steps x = lmotsChain I q i j steps x := by
  induction steps generalizing j x with
  | zero => rfl
  | succ k ih =>
    unfold nssaLmotsChainIter lmotsChain
    exact ih (j + 1) (lmotsChainStep I q i j x)

/-- Universal SP 800-208 LM-OTS WOTS+ chain monotonicity & sign/verify split composition:
    running `a` signing chain steps from `j` followed by `b` verification recovery steps
    from `j + a` yields the exact canonical `a + b` public chain endpoint. -/
theorem nssa_lms_chain_monotone_compose (I : List Nat) (q i j a b : Nat) (x : List Nat) :
    nssaLmotsChainIter I q i (j + a) b (nssaLmotsChainIter I q i j a x) =
      lmotsChain I q i j (a + b) x := by
  rw [nssa_lms_chain_refines_spec, nssa_lms_chain_refines_spec]
  exact sp800208_lmotsChain_add I q i j a b x

/-! ============================================================================
    SECTION 9: Explicit Fail-Closed Mutant Counterexamples
    ============================================================================ -/

/-- Mutant #1: BLAKE3 `G` with corrupted first rotation constant (`15` instead of `16`). -/
def mutantBlake3GWrongRot (a b c d mx my : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := (a + b) + mx
  let d1 := nssaRotr32 (d ^^^ a1) 15
  let c1 := c + d1
  let b1 := nssaRotr32 (b ^^^ c1) 12
  let a2 := (a1 + b1) + my
  let d2 := nssaRotr32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := nssaRotr32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

theorem mutant_blake3_wrong_rot_rejected :
    ∃ a b c d mx my : BitVec 32,
      mutantBlake3GWrongRot a b c d mx my ≠ blake3G a b c d mx my :=
  ⟨0#32, 0#32, 0#32, 1#32, 0#32, 0#32, by decide⟩

/-- Mutant #2: ChaCha20 quarter-round with corrupted first shift (`15` instead of `16`). -/
def mutantChaChaQrWrongShift (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b
  let d1 := nssaRotl32 (d ^^^ a1) 15
  let c1 := c + d1
  let b1 := nssaRotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := nssaRotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := nssaRotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

theorem mutant_chacha_wrong_shift_rejected :
    ∃ a b c d : BitVec 32,
      let (a', b', c', d') := mutantChaChaQrWrongShift a b c d
      (a'.toNat, b'.toNat, c'.toNat, d'.toNat) ≠
        chachaQuarterRound a.toNat b.toNat c.toNat d.toNat :=
  ⟨0#32, 0#32, 0#32, 1#32, by decide⟩

/-- Mutant #3: Non-minimal ASN.1 DER long-form length (`0x81 0x7F`, i.e., `127` in long form)
    rejected by both `derLengthFormCanonical` and `nssaDerDecodeByteTlv`. -/
def mutantDerAcceptsNonMinimal (isLong : Bool) (_contentLen : BitVec 64) : Bool :=
  if isLong then true else true

theorem mutant_der_nonminimal_length_rejected :
    nssaDerLengthFormCanonical true 127#64 = false ∧
    (∀ payload : List Nat, nssaDerDecodeByteTlv (0x04 :: 0x81 :: 0x7F :: payload) 0 = none) ∧
    mutantDerAcceptsNonMinimal true 127#64 ≠ derLengthFormCanonical true 127 := by
  refine ⟨by decide, ?_, by decide⟩
  intro payload
  simp [nssaDerDecodeByteTlv, stdReadBeNat]

/-- Mutant #4: Overlong UTF-8 2-byte sequence (`0xC0 0xAF`, encoding `'/'`) rejected by
    both `nssaUtf8StepAt` and `nssaUtf8ValidateList`. -/
def mutantUtf8AllowsOverlongC0 (b0 : Nat) : Bool :=
  b0 < 0xE0

theorem mutant_utf8_overlong_rejected :
    nssaUtf8StepAt (fun i => ([0xC0, 0xAF]).getD i 0) 2 0 = none ∧
    nssaUtf8ValidateList [0xC0, 0xAF] = false ∧
    mutantUtf8AllowsOverlongC0 0xC0 = true :=
  ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    SECTION 10: Master Composed End-to-End Standards Refinement Bridge Theorem
    ============================================================================ -/

/-- Master universal refinement theorem unifying all 8 canonical `.nssa` ↔ RFC/FIPS/SP-800
    standard-spec bridges plus all 4 explicit fail-closed mutant counterexamples. -/
theorem standards_e2e_bridge_complete :
    (∀ a b c d mx my, nssaBlake3G a b c d mx my = blake3G a b c d mx my) ∧
    (∀ a b c d,
      let (a', b', c', d') := nssaChaChaQr a b c d
      (a'.toNat, b'.toNat, c'.toNat, d'.toNat) =
        chachaQuarterRound a.toNat b.toNat c.toNat d.toNat) ∧
    (∀ rd len off, nssaUtf8StepAt rd len off = utf8StepAt rd len off) ∧
    (∀ b, nssaJsonStructuralByte b = jsonStructuralSpec b.toNat) ∧
    (∀ isLong contentLen,
      nssaDerLengthFormCanonical isLong contentLen =
        derLengthFormCanonical isLong contentLen.toNat) ∧
    (∀ pkt st, nssaDnsNameStep pkt st = dnsNameStep pkt st) ∧
    (∀ bs off, nssaCborDecodeByteHead bs off = cborDecodeByteHead bs off) ∧
    (∀ I q i j steps x, nssaLmotsChainIter I q i j steps x = lmotsChain I q i j steps x) ∧
    (∃ a b c d mx my, mutantBlake3GWrongRot a b c d mx my ≠ blake3G a b c d mx my) ∧
    (∃ a b c d,
      let (a', b', c', d') := mutantChaChaQrWrongShift a b c d
      (a'.toNat, b'.toNat, c'.toNat, d'.toNat) ≠
        chachaQuarterRound a.toNat b.toNat c.toNat d.toNat) ∧
    (nssaDerLengthFormCanonical true 127#64 = false) ∧
    (nssaUtf8ValidateList [0xC0, 0xAF] = false) :=
  ⟨nssa_blake3_g_refines_spec,
   nssa_chacha_qr_refines_spec,
   nssa_utf8_step_refines_standard_spec,
   nssa_json_structural_refines_standard_spec,
   nssa_asn1_der_length_refines_standard_spec,
   nssa_dns_label_refines_standard_spec,
   nssa_cbor_head_refines_standard_spec,
   nssa_lms_chain_refines_spec,
   mutant_blake3_wrong_rot_rejected,
   mutant_chacha_wrong_shift_rejected,
   mutant_der_nonminimal_length_rejected.1,
   mutant_utf8_overlong_rejected.2.1⟩

end NobleStandardsE2eBridge
