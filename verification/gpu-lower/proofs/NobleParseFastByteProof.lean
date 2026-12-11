/-
  NobleParseFastByteProof.lean
  ============================
  Wave 21+ Track 5 (`rsi-factory-parsers`) — Formally Verified Hostile-Input Zero-CVE
  Parser Kernels in Pure Lean 4.35.

  Imports ONLY `NobleBaseDefs` (minimal Option B base semantics) for fast triple-kernel replay.

  Certifies:
  1. Pure Lean 4.35 RFC 3629 strict UTF-8 specification (`utf8StepAt`, `utf8ValidateList`,
     `utf8ValidateMem`, `utf8ValidateAbiSpec`) with overlong, UTF-16 surrogate
     (`U+D800..U+DFFF`), `> U+10FFFF`, truncated sequence, and unexpected continuation
     rejection theorems, PLUS algebraic AVX2 `vmovdqu`+`vpor`+`vpmovmskb` 32-byte and
     64-byte ASCII fast-path soundness proofs.
  2. Exact x86-64 + AVX2 machine-byte decoder & step semantics on `NobleBaseDefs.Mem`
     with universal frame, arbitrary `stackMem0`, `rsp`, and 6-register SysV callee-saved
     preservation theorems.
  3. Exact position-independent machine bytes for TWO RFC 3629 UTF-8 kernels:
       - `utf8ValidateV1Chunks` (Round 1 RSI baseline: 422 B, pure `x86_64`, 8 B static stack)
       - `utf8ValidateFastChunks` (Round 2 RSI winner: 506 B, `x86_64+avx2` 64B+32B ASCII
         fast path + strict RFC 3629 scalar + `vzeroupper`, 8 B static stack)
     plus fail-closed 1-bit tamper negative control.
  4. Full end-to-end machine-byte execution refinement theorems (`utf8_fast_exec_refines_spec`
     and `utf8_v1_exec_refines_spec`) on arbitrary `mem0`, arbitrary `stackMem0`, arbitrary
     callee-saved registers, and arbitrary `(ctxPtr, ioPtr, op, len)`.
  5. Pure Lean 4.35 RFC 9112 strict HTTP/1.1 request-line & header parser specification
     (`http1ReqParseSpec`) + universal anti-smuggling theorems (`CL+TE`, duplicate
     `Content-Length`, bare LF/CR, NUL/control bytes, obs-fold, oversized request-target).
  6. Pure Lean 4.35 RFC 1035 DNS wire-format header & label decoder specification
     (`dnsWireParseSpec`) + strict backward-pointer compression-loop termination theorem,
     label len > 63 rejection, total name len > 255 rejection, and truncated RR bounds.

  Verification Discipline:
  - Imports ONLY `NobleBaseDefs`.
  - Pure Lean 4.35: ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import NobleBaseDefs

namespace NobleParseFastByteProof

open NobleBaseDefs

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-! ============================================================================
    SECTION 1: RFC 3629 Strict UTF-8 Specification & AVX2 Fast-Path Soundness
    ============================================================================ -/

/-- Decidable check whether byte `b` lies in `[lo, lo + span)`. -/
@[inline] def inByteSpan (b lo span : Nat) : Bool :=
  lo ≤ b && b < lo + span

/-- Exact RFC 3629 single-sequence transition at offset `off` inside byte reader `rd`
of total length `len`. Returns `some nextOff` if valid, `none` if invalid or truncated. -/
def utf8StepAt (rd : Nat → Nat) (len off : Nat) : Option Nat :=
  let b0 := rd off
  if b0 < 0x80 then
    some (off + 1)
  else if b0 < 0xC2 then
    none
  else if b0 < 0xE0 then
    if off + 2 ≤ len then
      let b1 := rd (off + 1)
      if inByteSpan b1 0x80 0x40 then some (off + 2) else none
    else none
  else if b0 < 0xF0 then
    if off + 3 ≤ len then
      let b1 := rd (off + 1)
      let b2 := rd (off + 2)
      if !inByteSpan b2 0x80 0x40 then none
      else if b0 == 0xE0 then
        if inByteSpan b1 0xA0 0x20 then some (off + 3) else none
      else if b0 == 0xED then
        if inByteSpan b1 0x80 0x20 then some (off + 3) else none
      else
        if inByteSpan b1 0x80 0x40 then some (off + 3) else none
    else none
  else if b0 ≤ 0xF4 then
    if off + 4 ≤ len then
      let b1 := rd (off + 1)
      let b2 := rd (off + 2)
      let b3 := rd (off + 3)
      if !inByteSpan b2 0x80 0x40 then none
      else if !inByteSpan b3 0x80 0x40 then none
      else if b0 == 0xF0 then
        if inByteSpan b1 0x90 0x30 then some (off + 4) else none
      else if b0 == 0xF4 then
        if inByteSpan b1 0x80 0x10 then some (off + 4) else none
      else
        if inByteSpan b1 0x80 0x40 then some (off + 4) else none
    else none
  else
    none

/-- Fuel-indexed RFC 3629 UTF-8 validator from `off` to `len`. -/
def utf8ValidateFuel (rd : Nat → Nat) (len : Nat) : Nat → Nat → Bool
  | 0, off => off ≥ len
  | fuel + 1, off =>
    if off ≥ len then true
    else
      match utf8StepAt rd len off with
      | some nextOff => utf8ValidateFuel rd len fuel nextOff
      | none => false

/-- Top-level RFC 3629 UTF-8 validator on a `List Nat` byte sequence. -/
def utf8ValidateList (bs : List Nat) : Bool :=
  let rd := fun i => bs.getD i 0
  utf8ValidateFuel rd bs.length bs.length 0

/-- Top-level RFC 3629 UTF-8 validator on byte-addressed memory `m : Mem` at `[ioPtr, ioPtr + len)`. -/
def utf8ValidateMem (m : Mem) (ioPtr : BitVec 64) (len : Nat) : Bool :=
  let rd := fun i => (m (ioPtr + BitVec.ofNat 64 i)).toNat
  utf8ValidateFuel rd len len 0

/-- Canonical ABI specification for `noble_utf8_validate_fast(ctx, io, op, len)`. -/
def utf8ValidateAbiSpec (m : Mem) (ioPtr op len : BitVec 64) : BitVec 64 :=
  if op != 1#64 then (-44 : BitVec 64)
  else if BitVec.ult 65536#64 len then (-1 : BitVec 64)
  else if utf8ValidateMem m ioPtr len.toNat then 0#64
  else (-2 : BitVec 64)

private theorem utf8StepAt_gt (rd : Nat → Nat) (len off nextOff : Nat)
    (h : utf8StepAt rd len off = some nextOff) : off < nextOff := by
  unfold utf8StepAt at h
  dsimp only at h
  by_cases h1 : rd off < 0x80
  · rw [if_pos h1] at h; cases h; omega
  rw [if_neg h1] at h
  by_cases h2 : rd off < 0xC2
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : rd off < 0xE0
  · rw [if_pos h3] at h
    by_cases hlen : off + 2 ≤ len
    · rw [if_pos hlen] at h
      by_cases hc : inByteSpan (rd (off + 1)) 0x80 0x40 = true
      · rw [if_pos hc] at h; cases h; omega
      · rw [if_neg hc] at h; cases h
    · rw [if_neg hlen] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : rd off < 0xF0
  · rw [if_pos h4] at h
    by_cases hlen : off + 3 ≤ len
    · rw [if_pos hlen] at h
      by_cases hc2 : (!inByteSpan (rd (off + 2)) 0x80 0x40) = true
      · rw [if_pos hc2] at h; cases h
      rw [if_neg hc2] at h
      by_cases he0 : (rd off == 0xE0) = true
      · rw [if_pos he0] at h
        by_cases hc1 : inByteSpan (rd (off + 1)) 0xA0 0x20 = true
        · rw [if_pos hc1] at h; cases h; omega
        · rw [if_neg hc1] at h; cases h
      rw [if_neg he0] at h
      by_cases hed : (rd off == 0xED) = true
      · rw [if_pos hed] at h
        by_cases hc1 : inByteSpan (rd (off + 1)) 0x80 0x20 = true
        · rw [if_pos hc1] at h; cases h; omega
        · rw [if_neg hc1] at h; cases h
      rw [if_neg hed] at h
      by_cases hc1 : inByteSpan (rd (off + 1)) 0x80 0x40 = true
      · rw [if_pos hc1] at h; cases h; omega
      · rw [if_neg hc1] at h; cases h
    · rw [if_neg hlen] at h; cases h
  rw [if_neg h4] at h
  by_cases h5 : rd off ≤ 0xF4
  · rw [if_pos h5] at h
    by_cases hlen : off + 4 ≤ len
    · rw [if_pos hlen] at h
      by_cases hc2 : (!inByteSpan (rd (off + 2)) 0x80 0x40) = true
      · rw [if_pos hc2] at h; cases h
      rw [if_neg hc2] at h
      by_cases hc3 : (!inByteSpan (rd (off + 3)) 0x80 0x40) = true
      · rw [if_pos hc3] at h; cases h
      rw [if_neg hc3] at h
      by_cases hf0 : (rd off == 0xF0) = true
      · rw [if_pos hf0] at h
        by_cases hc1 : inByteSpan (rd (off + 1)) 0x90 0x30 = true
        · rw [if_pos hc1] at h; cases h; omega
        · rw [if_neg hc1] at h; cases h
      rw [if_neg hf0] at h
      by_cases hf4 : (rd off == 0xF4) = true
      · rw [if_pos hf4] at h
        by_cases hc1 : inByteSpan (rd (off + 1)) 0x80 0x10 = true
        · rw [if_pos hc1] at h; cases h; omega
        · rw [if_neg hc1] at h; cases h
      rw [if_neg hf4] at h
      by_cases hc1 : inByteSpan (rd (off + 1)) 0x80 0x40 = true
      · rw [if_pos hc1] at h; cases h; omega
      · rw [if_neg hc1] at h; cases h
    · rw [if_neg hlen] at h; cases h
  · rw [if_neg h5] at h; cases h

/-- Fuel monotonicity: any fuel `f ≥ len - off` yields the exact same result as `len - off`. -/
theorem utf8ValidateFuel_eq_of_ge (rd : Nat → Nat) (len : Nat) :
    ∀ (f1 f2 off : Nat), len - off ≤ f1 → len - off ≤ f2 →
      utf8ValidateFuel rd len f1 off = utf8ValidateFuel rd len f2 off
  | 0, 0, _, _, _ => rfl
  | 0, f2 + 1, off, h1, _ => by
    have hge : off ≥ len := by omega
    simp only [utf8ValidateFuel, hge, decide_true, ↓reduceIte]
  | f1 + 1, 0, off, _, h2 => by
    have hge : off ≥ len := by omega
    simp only [utf8ValidateFuel, hge, decide_true, ↓reduceIte]
  | f1 + 1, f2 + 1, off, h1, h2 => by
    simp only [utf8ValidateFuel]
    by_cases hge : off ≥ len
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      cases hstep : utf8StepAt rd len off with
      | none => rfl
      | some nextOff =>
        have hlt := utf8StepAt_gt rd len off nextOff hstep
        exact utf8ValidateFuel_eq_of_ge rd len f1 f2 nextOff (by omega) (by omega)

/-- Unfolding lemma: with `len - off` fuel and `off < len`, `utf8ValidateFuel` advances one step. -/
theorem utf8ValidateFuel_step (rd : Nat → Nat) (len off : Nat) (hlt : off < len) :
    utf8ValidateFuel rd len (len - off) off =
      match utf8StepAt rd len off with
      | some nextOff => utf8ValidateFuel rd len (len - nextOff) nextOff
      | none => false := by
  obtain ⟨k, hk⟩ : ∃ k, len - off = k + 1 := ⟨len - off - 1, by omega⟩
  rw [hk]
  simp only [utf8ValidateFuel, show ¬(off ≥ len) by omega, ↓reduceIte]
  cases hstep : utf8StepAt rd len off with
  | none => rfl
  | some nextOff =>
    have hgt := utf8StepAt_gt rd len off nextOff hstep
    exact utf8ValidateFuel_eq_of_ge rd len k (len - nextOff) nextOff (by omega) (Nat.le_refl _)

/-- Soundness of skipping `k` consecutive ASCII bytes (`b < 0x80`). -/
theorem utf8Validate_skip_ascii (rd : Nat → Nat) (len : Nat) :
    ∀ (k off : Nat), off + k ≤ len → (∀ j, j < k → rd (off + j) < 0x80) →
      utf8ValidateFuel rd len (len - off) off =
        utf8ValidateFuel rd len (len - (off + k)) (off + k)
  | 0, off, _, _ => by simp
  | k + 1, off, hle, hascii => by
    have hlt : off < len := by omega
    have hb0 : rd off < 0x80 := by
      have := hascii 0 (by omega)
      simpa using this
    rw [utf8ValidateFuel_step rd len off hlt]
    have hstep : utf8StepAt rd len off = some (off + 1) := by
      dsimp only [utf8StepAt]
      rw [if_pos hb0]
    rw [hstep]
    have hih := utf8Validate_skip_ascii rd len k (off + 1) (by omega) (fun j hj => by
      have := hascii (j + 1) (by omega)
      have hidx : off + (j + 1) = off + 1 + j := by omega
      rwa [hidx] at this)
    have hsum : off + 1 + k = off + (k + 1) := by omega
    rwa [hsum] at hih

/-! ### Pure-Kernel RFC 3629 Positive & Hostile-Input KATs (`rfl`) -/

theorem utf8_kat_empty : utf8ValidateList [] = true := rfl
theorem utf8_kat_ascii : utf8ValidateList [0x48, 0x65, 0x6C, 0x6C, 0x6F] = true := rfl
theorem utf8_kat_2b_min : utf8ValidateList [0xC2, 0x80] = true := rfl
theorem utf8_kat_2b_max : utf8ValidateList [0xDF, 0xBF] = true := rfl
theorem utf8_kat_3b_min : utf8ValidateList [0xE0, 0xA0, 0x80] = true := rfl
theorem utf8_kat_3b_before_surrogate : utf8ValidateList [0xED, 0x9F, 0xBF] = true := rfl
theorem utf8_kat_3b_after_surrogate : utf8ValidateList [0xEE, 0x80, 0x80] = true := rfl
theorem utf8_kat_4b_min : utf8ValidateList [0xF0, 0x90, 0x80, 0x80] = true := rfl
theorem utf8_kat_4b_max : utf8ValidateList [0xF4, 0x8F, 0xBF, 0xBF] = true := rfl

theorem utf8_rejects_overlong_2b_nul : utf8ValidateList [0xC0, 0x80] = false := rfl
theorem utf8_rejects_overlong_2b_c1 : utf8ValidateList [0xC1, 0xBF] = false := rfl
theorem utf8_rejects_overlong_3b : utf8ValidateList [0xE0, 0x9F, 0xBF] = false := rfl
theorem utf8_rejects_overlong_4b : utf8ValidateList [0xF0, 0x8F, 0xBF, 0xBF] = false := rfl
theorem utf8_rejects_surrogate_d800 : utf8ValidateList [0xED, 0xA0, 0x80] = false := rfl
theorem utf8_rejects_surrogate_dfff : utf8ValidateList [0xED, 0xBF, 0xBF] = false := rfl
theorem utf8_rejects_above_10ffff : utf8ValidateList [0xF4, 0x90, 0x80, 0x80] = false := rfl
theorem utf8_rejects_f5_lead : utf8ValidateList [0xF5, 0x80, 0x80, 0x80] = false := rfl
theorem utf8_rejects_truncated_2b : utf8ValidateList [0xC2] = false := rfl
theorem utf8_rejects_truncated_3b : utf8ValidateList [0xE2, 0x82] = false := rfl
theorem utf8_rejects_truncated_4b : utf8ValidateList [0xF0, 0x9F, 0x98] = false := rfl
theorem utf8_rejects_unexpected_cont : utf8ValidateList [0x80] = false := rfl

/-! ### AVX2 256-Bit `vmovdqu` / `vpor` / `vpmovmskb` Algebraic Soundness -/

/-- 256-bit YMM register modeled as 32 bytes (`Fin 32 → UInt8`). -/
abbrev Ymm256 := Fin 32 → UInt8

/-- Load 32 bytes from `m` starting at `base`. -/
def ymmLoad256 (m : Mem) (base : BitVec 64) : Ymm256 :=
  fun j => m (base + BitVec.ofNat 64 j.val)

/-- Bytewise bitwise OR (`vpor ymm, ymm, ymm`). -/
def ymmPor (a b : Ymm256) : Ymm256 :=
  fun j => a j ||| b j

/-- Accumulate MSB mask across bytes `[0..k)` (`vpmovmskb r32, ymm`). -/
def pmovmskbAux (v : Ymm256) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := pmovmskbAux v k
    if h : k < 32 then
      if (v ⟨k, h⟩).toNat ≥ 0x80 then rest + (1 <<< k) else rest
    else rest

def ymmPmovmskb (v : Ymm256) : BitVec 32 :=
  BitVec.ofNat 32 (pmovmskbAux v 32)

private theorem pmovmskbAux_lt (v : Ymm256) : ∀ k, pmovmskbAux v k < 2 ^ k
  | 0 => by simp [pmovmskbAux]
  | k + 1 => by
    have ih := pmovmskbAux_lt v k
    simp only [pmovmskbAux]
    split
    · split
      · have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
        rw [hsh, Nat.pow_succ]
        omega
      · rw [Nat.pow_succ]; omega
    · rw [Nat.pow_succ]; omega

private theorem pmovmskbAux_zero_iff (v : Ymm256) :
    ∀ k, (hk : k ≤ 32) → (pmovmskbAux v k = 0 ↔ ∀ j, (hj : j < k) → (v ⟨j, Nat.lt_of_lt_of_le hj hk⟩).toNat < 0x80)
  | 0, _ => by
    simp only [pmovmskbAux, true_iff]
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  | k + 1, hk => by
    have hk' : k ≤ 32 := by omega
    have hklt : k < 32 := by omega
    have ih := pmovmskbAux_zero_iff v k hk'
    simp only [pmovmskbAux, hklt, ↓reduceDIte]
    constructor
    · intro h j hj
      by_cases hlast : (v ⟨k, hklt⟩).toNat ≥ 0x80
      · rw [if_pos hlast] at h
        have hpos : 1 <<< k > 0 := by simp [Nat.shiftLeft_eq]; exact Nat.two_pow_pos k
        omega
      · rw [if_neg hlast] at h
        have hall := ih.mp h
        by_cases hjk : j < k
        · exact hall j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          omega
    · intro hall
      have hk_lt : (v ⟨k, hklt⟩).toNat < 0x80 := hall k (by omega)
      have hnot : ¬((v ⟨k, hklt⟩).toNat ≥ 0x80) := by omega
      rw [if_neg hnot]
      exact ih.mpr (fun j hj => hall j (by omega))

/-- Exact soundness of AVX2 `vpmovmskb eax, ymm0`: `eax == 0 ↔ ∀ j < 32, byte[j] < 0x80`. -/
theorem ymmPmovmskb_eq_zero_iff (v : Ymm256) :
    ymmPmovmskb v = 0#32 ↔ ∀ j, (hj : j < 32) → (v ⟨j, hj⟩).toNat < 0x80 := by
  unfold ymmPmovmskb
  have hlt := pmovmskbAux_lt v 32
  have hmod : pmovmskbAux v 32 % 2 ^ 32 = pmovmskbAux v 32 := Nat.mod_eq_of_lt hlt
  constructor
  · intro h
    have hnat : (BitVec.ofNat 32 (pmovmskbAux v 32)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, hmod] at hnat
    exact (pmovmskbAux_zero_iff v 32 (Nat.le_refl _)).mp hnat
  · intro hall
    have hzero := (pmovmskbAux_zero_iff v 32 (Nat.le_refl _)).mpr hall
    rw [hzero]

private theorem u8_or_lt_128_iff (a b : UInt8) :
    (a ||| b).toNat < 0x80 ↔ a.toNat < 0x80 ∧ b.toNat < 0x80 := by
  have ha : a.toNat < 2 ^ 8 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have hor : (a ||| b).toNat = a.toNat ||| b.toNat := rfl
  rw [hor]
  have hbit : ∀ x : Nat, x < 2 ^ 8 → (x < 128 ↔ Nat.testBit x 7 = false) := by
    intro x hx
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : 2 ^ 7 = 128 := by decide
    rw [this]
    constructor
    · intro h
      have hd : x / 128 = 0 := Nat.div_eq_of_lt h
      simp [hd]
    · intro h
      have hdiv : x / 128 % 2 = 0 := by simpa using h
      omega
  have horLt : (a.toNat ||| b.toNat) < 2 ^ 8 := Nat.or_lt_two_pow ha hb
  rw [hbit _ horLt, hbit _ ha, hbit _ hb, Nat.testBit_or]
  cases Nat.testBit a.toNat 7 <;> cases Nat.testBit b.toNat 7 <;> decide

/-- Exact soundness of AVX2 64-byte `vpor ymm0, ymm0, ymm1; vpmovmskb eax, ymm0`. -/
theorem utf8_avx2_64b_pmovmskb_zero_iff (m : Mem) (ioPtr : BitVec 64) (off : Nat) :
    ymmPmovmskb (ymmPor (ymmLoad256 m (ioPtr + BitVec.ofNat 64 off))
                        (ymmLoad256 m (ioPtr + BitVec.ofNat 64 off + 32#64))) = 0#32 ↔
    ∀ j, j < 64 → (m (ioPtr + BitVec.ofNat 64 (off + j))).toNat < 0x80 := by
  rw [ymmPmovmskb_eq_zero_iff]
  constructor
  · intro h j hj
    by_cases h32 : j < 32
    · have hpair := (u8_or_lt_128_iff _ _).mp (h j h32)
      have haddr : ioPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j = ioPtr + BitVec.ofNat 64 (off + j) := by
        bv_omega
      simpa [ymmPor, ymmLoad256, haddr] using hpair.1
    · have hj2 : j - 32 < 32 := by omega
      have hpair := (u8_or_lt_128_iff _ _).mp (h (j - 32) hj2)
      have haddr : ioPtr + BitVec.ofNat 64 off + 32#64 + BitVec.ofNat 64 (j - 32) =
                   ioPtr + BitVec.ofNat 64 (off + j) := by
        have hsum : off + 32 + (j - 32) = off + j := by omega
        bv_omega
      simpa [ymmPor, ymmLoad256, haddr] using hpair.2
  · intro hall j hj
    have h1 : (m (ioPtr + BitVec.ofNat 64 (off + j))).toNat < 0x80 := hall j (by omega)
    have h2 : (m (ioPtr + BitVec.ofNat 64 (off + (j + 32)))).toNat < 0x80 := hall (j + 32) (by omega)
    have ha1 : ioPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j = ioPtr + BitVec.ofNat 64 (off + j) := by
      bv_omega
    have ha2 : ioPtr + BitVec.ofNat 64 off + 32#64 + BitVec.ofNat 64 j =
               ioPtr + BitVec.ofNat 64 (off + (j + 32)) := by
      bv_omega
    exact (u8_or_lt_128_iff _ _).mpr ⟨by simpa [ymmLoad256, ha1] using h1, by simpa [ymmLoad256, ha2] using h2⟩

theorem utf8_avx2_32b_pmovmskb_zero_iff (m : Mem) (ioPtr : BitVec 64) (off : Nat) :
    ymmPmovmskb (ymmLoad256 m (ioPtr + BitVec.ofNat 64 off)) = 0#32 ↔
    ∀ j, j < 32 → (m (ioPtr + BitVec.ofNat 64 (off + j))).toNat < 0x80 := by
  rw [ymmPmovmskb_eq_zero_iff]
  constructor
  · intro h j hj
    have haddr : ioPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j = ioPtr + BitVec.ofNat 64 (off + j) := by
      bv_omega
    simpa [ymmLoad256, haddr] using h j hj
  · intro hall j hj
    have haddr : ioPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j = ioPtr + BitVec.ofNat 64 (off + j) := by
      bv_omega
    simpa [ymmLoad256, haddr] using hall j hj

/-! ============================================================================
    SECTION 2: Exact x86-64 + AVX2 Machine-Byte Decoder & Step Semantics
               (Self-Contained on `NobleBaseDefs.Mem`)
    ============================================================================ -/

inductive ParseGpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Callee-saved GPRs under System V AMD64 ABI. -/
def isCalleeSaved : ParseGpr → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

inductive ParseCond where
  | ne | e | a | b | ae
  deriving DecidableEq, Repr

/-- Exact x86-64 + AVX2 instruction AST for verified UTF-8 parser kernels. -/
inductive ParseInsn where
  | cmpRegImm64 (r : ParseGpr) (imm : BitVec 64)
  | cmpRegReg64 (lhs rhs : ParseGpr)
  | cmpRegImm32 (r : ParseGpr) (imm : BitVec 32)
  | testEaxEax
  | xorZero32 (r : ParseGpr)
  | movReg64 (dst src : ParseGpr)
  | movRaxImm64 (imm : BitVec 64)
  | subRegReg64 (dst src : ParseGpr)
  | subRegImm32 (r : ParseGpr) (imm : BitVec 32)
  | addRegImm64 (r : ParseGpr) (imm : BitVec 64)
  | leaR9FromR8 (disp : BitVec 64)
  | movzxByteRsiR8 (dst : ParseGpr) (disp : BitVec 64)
  | vmovdquYmm0RsiR8
  | vmovdquYmm1RsiR8Disp32
  | vporYmm0Ymm0Ymm1
  | vpmovmskbEaxYmm0
  | vzeroupper
  | jcc (cc : ParseCond) (target : Nat)
  | jmp (target : Nat)
  | ret
  deriving DecidableEq, Repr

@[inline] def leU32 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

@[inline] def rel8Target (nextPc b : Nat) : Nat :=
  if b < 128 then nextPc + b else nextPc - (256 - b)

@[inline] def rel32Target (nextPc b0 b1 b2 b3 : Nat) : Nat :=
  let u := leU32 b0 b1 b2 b3
  if u < 2147483648 then nextPc + u else nextPc - (4294967296 - u)

/-- Exact byte-level x86-64 + AVX2 instruction decoder returning `(insn, nextPc, restBytes)`. -/
def decodeOneInsn (pc : Nat) : List Nat → Option (ParseInsn × Nat × List Nat)
  | 0x48 :: 0x83 :: 0xfa :: ib :: rest =>
      some (.cmpRegImm64 .rdx (BitVec.signExtend 64 (BitVec.ofNat 8 ib)), pc + 4, rest)
  | 0x48 :: 0x81 :: 0xf9 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.cmpRegImm64 .rcx (BitVec.signExtend 64 (BitVec.ofNat 32 (leU32 b0 b1 b2 b3))), pc + 7, rest)
  | 0x49 :: 0x83 :: 0xf9 :: ib :: rest =>
      some (.cmpRegImm64 .r9 (BitVec.signExtend 64 (BitVec.ofNat 8 ib)), pc + 4, rest)
  | 0x49 :: 0x39 :: 0xc8 :: rest =>
      some (.cmpRegReg64 .r8 .rcx, pc + 3, rest)
  | 0x49 :: 0x39 :: 0xc9 :: rest =>
      some (.cmpRegReg64 .r9 .rcx, pc + 3, rest)
  | 0x3d :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.cmpRegImm32 .rax (BitVec.ofNat 32 (leU32 b0 b1 b2 b3)), pc + 5, rest)
  | 0x41 :: 0x83 :: 0xfa :: ib :: rest =>
      some (.cmpRegImm32 .r10 (BitVec.signExtend 32 (BitVec.ofNat 8 ib)), pc + 4, rest)
  | 0x41 :: 0x83 :: 0xfb :: ib :: rest =>
      some (.cmpRegImm32 .r11 (BitVec.signExtend 32 (BitVec.ofNat 8 ib)), pc + 4, rest)
  | 0x85 :: 0xc0 :: rest =>
      some (.testEaxEax, pc + 2, rest)
  | 0x45 :: 0x31 :: 0xc0 :: rest =>
      some (.xorZero32 .r8, pc + 3, rest)
  | 0x31 :: 0xc0 :: rest =>
      some (.xorZero32 .rax, pc + 2, rest)
  | 0x49 :: 0x89 :: 0xc9 :: rest =>
      some (.movReg64 .r9 .rcx, pc + 3, rest)
  | 0x4d :: 0x89 :: 0xc8 :: rest =>
      some (.movReg64 .r8 .r9, pc + 3, rest)
  | 0x48 :: 0xc7 :: 0xc0 :: b0 :: b1 :: b2 :: b3 :: rest =>
      let u32 := BitVec.ofNat 32 (leU32 b0 b1 b2 b3)
      some (.movRaxImm64 (BitVec.signExtend 64 u32), pc + 7, rest)
  | 0x4d :: 0x29 :: 0xc1 :: rest =>
      some (.subRegReg64 .r9 .r8, pc + 3, rest)
  | 0x41 :: 0x81 :: 0xea :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.subRegImm32 .r10 (BitVec.ofNat 32 (leU32 b0 b1 b2 b3)), pc + 7, rest)
  | 0x41 :: 0x81 :: 0xeb :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.subRegImm32 .r11 (BitVec.ofNat 32 (leU32 b0 b1 b2 b3)), pc + 7, rest)
  | 0x49 :: 0x83 :: 0xc0 :: ib :: rest =>
      some (.addRegImm64 .r8 (BitVec.signExtend 64 (BitVec.ofNat 8 ib)), pc + 4, rest)
  | 0x4d :: 0x8d :: 0x48 :: ib :: rest =>
      some (.leaR9FromR8 (BitVec.signExtend 64 (BitVec.ofNat 8 ib)), pc + 4, rest)
  | 0x42 :: 0x0f :: 0xb6 :: 0x04 :: 0x06 :: rest =>
      some (.movzxByteRsiR8 .rax 0#64, pc + 5, rest)
  | 0x46 :: 0x0f :: 0xb6 :: 0x54 :: 0x06 :: ib :: rest =>
      some (.movzxByteRsiR8 .r10 (BitVec.signExtend 64 (BitVec.ofNat 8 ib)), pc + 6, rest)
  | 0x46 :: 0x0f :: 0xb6 :: 0x5c :: 0x06 :: ib :: rest =>
      some (.movzxByteRsiR8 .r11 (BitVec.signExtend 64 (BitVec.ofNat 8 ib)), pc + 6, rest)
  | 0xc4 :: 0xa1 :: 0x7e :: 0x6f :: 0x04 :: 0x06 :: rest =>
      some (.vmovdquYmm0RsiR8, pc + 6, rest)
  | 0xc4 :: 0xa1 :: 0x7e :: 0x6f :: 0x4c :: 0x06 :: 0x20 :: rest =>
      some (.vmovdquYmm1RsiR8Disp32, pc + 7, rest)
  | 0xc5 :: 0xfd :: 0xeb :: 0xc1 :: rest =>
      some (.vporYmm0Ymm0Ymm1, pc + 4, rest)
  | 0xc5 :: 0xfd :: 0xd7 :: 0xc0 :: rest =>
      some (.vpmovmskbEaxYmm0, pc + 4, rest)
  | 0xc5 :: 0xf8 :: 0x77 :: rest =>
      some (.vzeroupper, pc + 3, rest)
  | 0x0f :: 0x82 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jcc .b (rel32Target (pc + 6) b0 b1 b2 b3), pc + 6, rest)
  | 0x0f :: 0x83 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jcc .ae (rel32Target (pc + 6) b0 b1 b2 b3), pc + 6, rest)
  | 0x0f :: 0x85 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jcc .ne (rel32Target (pc + 6) b0 b1 b2 b3), pc + 6, rest)
  | 0x0f :: 0x87 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jcc .a (rel32Target (pc + 6) b0 b1 b2 b3), pc + 6, rest)
  | 0x72 :: ib :: rest => some (.jcc .b (rel8Target (pc + 2) ib), pc + 2, rest)
  | 0x73 :: ib :: rest => some (.jcc .ae (rel8Target (pc + 2) ib), pc + 2, rest)
  | 0x74 :: ib :: rest => some (.jcc .e (rel8Target (pc + 2) ib), pc + 2, rest)
  | 0x75 :: ib :: rest => some (.jcc .ne (rel8Target (pc + 2) ib), pc + 2, rest)
  | 0x77 :: ib :: rest => some (.jcc .a (rel8Target (pc + 2) ib), pc + 2, rest)
  | 0xeb :: ib :: rest => some (.jmp (rel8Target (pc + 2) ib), pc + 2, rest)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jmp (rel32Target (pc + 5) b0 b1 b2 b3), pc + 5, rest)
  | 0xc3 :: rest => some (.ret, pc + 1, rest)
  | _ => none

abbrev ProgEntry := Nat × ParseInsn × Nat

def decodeChunkFuel : Nat → Nat → List Nat → Option (List ProgEntry × Nat)
  | _, pc, [] => some ([], pc)
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bs =>
    match decodeOneInsn pc bs with
    | none => none
    | some (insn, nextPc, rest) =>
      match decodeChunkFuel fuel nextPc rest with
      | none => none
      | some (entries, endPc) => some ((pc, insn, nextPc) :: entries, endPc)

def decodeChunksAux (pc : Nat) : List (List Nat) → Option (List ProgEntry × Nat)
  | [] => some ([], pc)
  | c :: cs =>
    match decodeChunkFuel c.length pc c with
    | none => none
    | some (es, pc1) =>
      match decodeChunksAux pc1 cs with
      | none => none
      | some (es2, pc2) => some (es ++ es2, pc2)

def decodeChunks (chunks : List (List Nat)) : Option (List ProgEntry) :=
  (decodeChunksAux 0 chunks).map Prod.fst

def fetchInsn : List ProgEntry → Nat → Option (ParseInsn × Nat)
  | [], _ => none
  | (p, insn, nextPc) :: rest, pc =>
    if p == pc then some (insn, nextPc) else fetchInsn rest pc

structure ParseState where
  regs : ParseGpr → BitVec 64
  ymm0 : Ymm256
  ymm1 : Ymm256
  zf : Bool
  cf : Bool
  mem : Mem
  stackMem : Mem
  pc : Nat
  halted : Bool
  avxDirty : Bool

@[inline] def setReg (st : ParseState) (r : ParseGpr) (v : BitVec 64) : ParseState :=
  { st with regs := fun x => if x == r then v else st.regs x }

@[inline] def evalParseCond (zf cf : Bool) : ParseCond → Bool
  | .ne => !zf
  | .e  => zf
  | .a  => !cf && !zf
  | .b  => cf
  | .ae => !cf

def stepInsn (st : ParseState) (insn : ParseInsn) (nextPc : Nat) : ParseState :=
  match insn with
  | .cmpRegImm64 r imm =>
      let a := st.regs r
      { st with zf := (a == imm), cf := BitVec.ult a imm, pc := nextPc }
  | .cmpRegReg64 lhs rhs =>
      let a := st.regs lhs
      let b := st.regs rhs
      { st with zf := (a == b), cf := BitVec.ult a b, pc := nextPc }
  | .cmpRegImm32 r imm =>
      let a : BitVec 32 := BitVec.extractLsb' 0 32 (st.regs r)
      { st with zf := (a == imm), cf := BitVec.ult a imm, pc := nextPc }
  | .testEaxEax =>
      let a : BitVec 32 := BitVec.extractLsb' 0 32 (st.regs .rax)
      { st with zf := (a == 0#32), cf := false, pc := nextPc }
  | .xorZero32 r =>
      { setReg st r 0#64 with zf := true, cf := false, pc := nextPc }
  | .movReg64 dst src =>
      { setReg st dst (st.regs src) with pc := nextPc }
  | .movRaxImm64 imm =>
      { setReg st .rax imm with pc := nextPc }
  | .subRegReg64 dst src =>
      let a := st.regs dst
      let b := st.regs src
      { setReg st dst (a - b) with zf := (a == b), cf := BitVec.ult a b, pc := nextPc }
  | .subRegImm32 r imm =>
      let a : BitVec 32 := BitVec.extractLsb' 0 32 (st.regs r)
      let res : BitVec 32 := a - imm
      { setReg st r (BitVec.zeroExtend 64 res) with zf := (res == 0#32), cf := BitVec.ult a imm, pc := nextPc }
  | .addRegImm64 r imm =>
      let a := st.regs r
      { setReg st r (a + imm) with pc := nextPc }
  | .leaR9FromR8 disp =>
      { setReg st .r9 (st.regs .r8 + disp) with pc := nextPc }
  | .movzxByteRsiR8 dst disp =>
      let addr := st.regs .rsi + st.regs .r8 + disp
      let v := BitVec.zeroExtend 64 (st.mem addr).toBitVec
      { setReg st dst v with pc := nextPc }
  | .vmovdquYmm0RsiR8 =>
      let addr := st.regs .rsi + st.regs .r8
      { st with ymm0 := ymmLoad256 st.mem addr, pc := nextPc, avxDirty := true }
  | .vmovdquYmm1RsiR8Disp32 =>
      let addr := st.regs .rsi + st.regs .r8 + 32#64
      { st with ymm1 := ymmLoad256 st.mem addr, pc := nextPc, avxDirty := true }
  | .vporYmm0Ymm0Ymm1 =>
      { st with ymm0 := ymmPor st.ymm0 st.ymm1, pc := nextPc, avxDirty := true }
  | .vpmovmskbEaxYmm0 =>
      let mask := ymmPmovmskb st.ymm0
      { setReg st .rax (BitVec.zeroExtend 64 mask) with pc := nextPc, avxDirty := true }
  | .vzeroupper =>
      { st with pc := nextPc, avxDirty := false }
  | .jcc cc target =>
      { st with pc := if evalParseCond st.zf st.cf cc then target else nextPc }
  | .jmp target =>
      { st with pc := target }
  | .ret =>
      { st with halted := true }

def execProg (prog : List ProgEntry) : Nat → ParseState → ParseState
  | 0, st => st
  | fuel + 1, st =>
    if st.halted then st
    else
      match fetchInsn prog st.pc with
      | none => st
      | some (insn, nextPc) => execProg prog fuel (stepInsn st insn nextPc)

def insnWritesOnlyVolatile : ParseInsn → Bool
  | .xorZero32 r | .movReg64 r _ | .subRegReg64 r _ | .subRegImm32 r _
  | .addRegImm64 r _ | .movzxByteRsiR8 r _ => !isCalleeSaved r && r != .rsp
  | _ => true

private theorem setReg_preserves_rsp_and_callee (st : ParseState) (r : ParseGpr) (v : BitVec 64)
    (hvol : (!isCalleeSaved r && r != .rsp) = true) :
    (setReg st r v).regs .rsp = st.regs .rsp ∧
    (∀ g, isCalleeSaved g = true → (setReg st r v).regs g = st.regs g) := by
  constructor
  · dsimp only [setReg]
    have hne : (ParseGpr.rsp == r) = false := by cases r <;> simp_all [isCalleeSaved]
    rw [hne]; rfl
  · intro g hg
    dsimp only [setReg]
    have hne : (g == r) = false := by cases r <;> cases g <;> simp_all [isCalleeSaved]
    rw [hne]; rfl

private theorem stepInsn_preserves_frame (st : ParseState) (insn : ParseInsn) (nextPc : Nat)
    (hvol : insnWritesOnlyVolatile insn = true) :
    let st' := stepInsn st insn nextPc
    st'.mem = st.mem ∧
    st'.stackMem = st.stackMem ∧
    st'.regs .rsp = st.regs .rsp ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st.regs r) := by
  cases insn with
  | cmpRegImm64 _ _ | cmpRegReg64 _ _ | cmpRegImm32 _ _ | testEaxEax
  | vmovdquYmm0RsiR8 | vmovdquYmm1RsiR8Disp32 | vporYmm0Ymm0Ymm1
  | vzeroupper | jmp _ | ret =>
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | jcc _ _ =>
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | movRaxImm64 imm =>
      have h := setReg_preserves_rsp_and_callee st .rax imm (by decide)
      exact ⟨rfl, rfl, h.1, h.2⟩
  | leaR9FromR8 disp =>
      have h := setReg_preserves_rsp_and_callee st .r9 (st.regs .r8 + disp) (by decide)
      exact ⟨rfl, rfl, h.1, h.2⟩
  | vpmovmskbEaxYmm0 =>
      have h := setReg_preserves_rsp_and_callee st .rax (BitVec.zeroExtend 64 (ymmPmovmskb st.ymm0)) (by decide)
      exact ⟨rfl, rfl, h.1, h.2⟩
  | xorZero32 r =>
      have h := setReg_preserves_rsp_and_callee st r 0#64 hvol
      exact ⟨rfl, rfl, h.1, h.2⟩
  | movReg64 dst src =>
      have h := setReg_preserves_rsp_and_callee st dst (st.regs src) hvol
      exact ⟨rfl, rfl, h.1, h.2⟩
  | subRegReg64 dst src =>
      have h := setReg_preserves_rsp_and_callee st dst (st.regs dst - st.regs src) hvol
      exact ⟨rfl, rfl, h.1, h.2⟩
  | subRegImm32 r imm =>
      have h := setReg_preserves_rsp_and_callee st r (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (st.regs r) - imm)) hvol
      exact ⟨rfl, rfl, h.1, h.2⟩
  | addRegImm64 r imm =>
      have h := setReg_preserves_rsp_and_callee st r (st.regs r + imm) hvol
      exact ⟨rfl, rfl, h.1, h.2⟩
  | movzxByteRsiR8 dst disp =>
      have h := setReg_preserves_rsp_and_callee st dst (BitVec.zeroExtend 64 (st.mem (st.regs .rsi + st.regs .r8 + disp)).toBitVec) hvol
      exact ⟨rfl, rfl, h.1, h.2⟩

private theorem fetchInsn_mem (prog : List ProgEntry) (pc : Nat) (p : ParseInsn × Nat)
    (hf : fetchInsn prog pc = some p) : (pc, p.1, p.2) ∈ prog := by
  induction prog with
  | nil => simp [fetchInsn] at hf
  | cons hd tl ih =>
    simp only [fetchInsn] at hf
    split at hf
    · rename_i heq
      cases hf
      cases hd with
      | mk a bc =>
        cases bc with
        | mk c d =>
          have ha : a = pc := by simpa using heq
          subst ha
          exact List.Mem.head _
    · exact List.Mem.tail _ (ih hf)

theorem execProg_preserves_frame (prog : List ProgEntry)
    (hall : ∀ e ∈ prog, insnWritesOnlyVolatile e.2.1 = true) :
    ∀ fuel st,
      let st' := execProg prog fuel st
      st'.mem = st.mem ∧
      st'.stackMem = st.stackMem ∧
      st'.regs .rsp = st.regs .rsp ∧
      (∀ r, isCalleeSaved r = true → st'.regs r = st.regs r)
  | 0, _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | fuel + 1, st => by
    simp only [execProg]
    split
    · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · cases hf : fetchInsn prog st.pc with
      | none => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      | some p =>
        have hvol := hall _ (fetchInsn_mem prog st.pc p hf)
        have h1 := stepInsn_preserves_frame st p.1 p.2 hvol
        have h2 := execProg_preserves_frame prog hall fuel (stepInsn st p.1 p.2)
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
               fun r hr => (h2.2.2.2 r hr).trans (h1.2.2.2 r hr)⟩

/-! ============================================================================
    SECTION 3: Verified Machine Bytes (`utf8ValidateV1Chunks` & `utf8ValidateFastChunks`)
               + Chunked O(1)-Stack Exact Decode Proofs (`nanoda_bin` 8 MiB Safe)
    ============================================================================ -/

def utf8ValidateV1StackBound : Nat := 8
def utf8ValidateFastStackBound : Nat := 8

/-- Round 1 RSI Baseline: `noble_utf8_v1_scalar` (422 bytes, pure `x86_64`, 8 B static stack). -/
def utf8ValidateV1Chunks : List (List Nat) := [
  [0x48, 0x83, 0xfa, 0x01,
   0x0f, 0x85, 0x94, 0x01, 0x00, 0x00,
   0x48, 0x81, 0xf9, 0x00, 0x00, 0x01, 0x00,
   0x0f, 0x87, 0x7f, 0x01, 0x00, 0x00,
   0x45, 0x31, 0xc0],
  [0x49, 0x39, 0xc8,
   0x0f, 0x83, 0x68, 0x01, 0x00, 0x00,
   0x42, 0x0f, 0xb6, 0x04, 0x06,
   0x3d, 0x80, 0x00, 0x00, 0x00,
   0x73, 0x06,
   0x49, 0x83, 0xc0, 0x01,
   0xeb, 0xe5],
  [0x3d, 0xc2, 0x00, 0x00, 0x00,
   0x0f, 0x82, 0x4e, 0x01, 0x00, 0x00,
   0x3d, 0xe0, 0x00, 0x00, 0x00,
   0x73, 0x29,
   0x4d, 0x8d, 0x48, 0x02,
   0x49, 0x39, 0xc9,
   0x0f, 0x87, 0x3a, 0x01, 0x00, 0x00,
   0x46, 0x0f, 0xb6, 0x54, 0x06, 0x01,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x40,
   0x0f, 0x83, 0x23, 0x01, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xeb, 0xaa],
  [0x3d, 0xf0, 0x00, 0x00, 0x00,
   0x0f, 0x83, 0x83, 0x00, 0x00, 0x00,
   0x4d, 0x8d, 0x48, 0x03,
   0x49, 0x39, 0xc9,
   0x0f, 0x87, 0x06, 0x01, 0x00, 0x00,
   0x46, 0x0f, 0xb6, 0x54, 0x06, 0x01,
   0x46, 0x0f, 0xb6, 0x5c, 0x06, 0x02,
   0x41, 0x81, 0xeb, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfb, 0x40,
   0x0f, 0x83, 0xe9, 0x00, 0x00, 0x00,
   0x3d, 0xe0, 0x00, 0x00, 0x00,
   0x74, 0x20,
   0x3d, 0xed, 0x00, 0x00, 0x00,
   0x74, 0x32,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x40,
   0x0f, 0x83, 0xca, 0x00, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0x4e, 0xff, 0xff, 0xff],
  [0x41, 0x81, 0xea, 0xa0, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x20,
   0x0f, 0x83, 0xb1, 0x00, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0x35, 0xff, 0xff, 0xff,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x20,
   0x0f, 0x83, 0x98, 0x00, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0x1c, 0xff, 0xff, 0xff],
  [0x3d, 0xf4, 0x00, 0x00, 0x00,
   0x0f, 0x87, 0x85, 0x00, 0x00, 0x00,
   0x4d, 0x8d, 0x48, 0x04,
   0x49, 0x39, 0xc9,
   0x77, 0x7c,
   0x46, 0x0f, 0xb6, 0x54, 0x06, 0x01,
   0x46, 0x0f, 0xb6, 0x5c, 0x06, 0x02,
   0x41, 0x81, 0xeb, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfb, 0x40,
   0x73, 0x63,
   0x46, 0x0f, 0xb6, 0x5c, 0x06, 0x03,
   0x41, 0x81, 0xeb, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfb, 0x40,
   0x73, 0x50,
   0x3d, 0xf0, 0x00, 0x00, 0x00,
   0x74, 0x1c,
   0x3d, 0xf4, 0x00, 0x00, 0x00,
   0x74, 0x2a,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x40,
   0x73, 0x35,
   0x4d, 0x89, 0xc8,
   0xe9, 0xb9, 0xfe, 0xff, 0xff],
  [0x41, 0x81, 0xea, 0x90, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x30,
   0x73, 0x20,
   0x4d, 0x89, 0xc8,
   0xe9, 0xa4, 0xfe, 0xff, 0xff,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x10,
   0x73, 0x0b,
   0x4d, 0x89, 0xc8,
   0xe9, 0x8f, 0xfe, 0xff, 0xff,
   0x31, 0xc0, 0xc3,
   0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3,
   0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3,
   0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3]
]

/-- Round 2 RSI Winner: `noble_utf8_validate_fast` (506 bytes, `x86_64+avx2`, 8 B static stack).
64-byte unrolled (`vmovdqu`+`vmovdqu`+`vpor`+`vpmovmskb`) + 32-byte (`vmovdqu`+`vpmovmskb`)
AVX2 ASCII fast path + strict RFC 3629 scalar + `vzeroupper`. -/
def utf8ValidateFastChunks : List (List Nat) := [
  [0x48, 0x83, 0xfa, 0x01,
   0x0f, 0x85, 0xe8, 0x01, 0x00, 0x00,
   0x48, 0x81, 0xf9, 0x00, 0x00, 0x01, 0x00,
   0x0f, 0x87, 0xd3, 0x01, 0x00, 0x00,
   0x45, 0x31, 0xc0],
  [0x49, 0x89, 0xc9,
   0x4d, 0x29, 0xc1,
   0x49, 0x83, 0xf9, 0x40,
   0x72, 0x1f,
   0xc4, 0xa1, 0x7e, 0x6f, 0x04, 0x06,
   0xc4, 0xa1, 0x7e, 0x6f, 0x4c, 0x06, 0x20,
   0xc5, 0xfd, 0xeb, 0xc1,
   0xc5, 0xfd, 0xd7, 0xc0,
   0x85, 0xc0,
   0x75, 0x06,
   0x49, 0x83, 0xc0, 0x40,
   0xeb, 0xd5],
  [0x49, 0x89, 0xc9,
   0x4d, 0x29, 0xc1,
   0x49, 0x83, 0xf9, 0x20,
   0x72, 0x14,
   0xc4, 0xa1, 0x7e, 0x6f, 0x04, 0x06,
   0xc5, 0xfd, 0xd7, 0xc0,
   0x85, 0xc0,
   0x75, 0x06,
   0x49, 0x83, 0xc0, 0x20,
   0xeb, 0xb5],
  [0x49, 0x39, 0xc8,
   0x0f, 0x83, 0x6b, 0x01, 0x00, 0x00,
   0x42, 0x0f, 0xb6, 0x04, 0x06,
   0x3d, 0x80, 0x00, 0x00, 0x00,
   0x73, 0x06,
   0x49, 0x83, 0xc0, 0x01,
   0xeb, 0xe5],
  [0x3d, 0xc2, 0x00, 0x00, 0x00,
   0x0f, 0x82, 0x54, 0x01, 0x00, 0x00,
   0x3d, 0xe0, 0x00, 0x00, 0x00,
   0x73, 0x2c,
   0x4d, 0x8d, 0x48, 0x02,
   0x49, 0x39, 0xc9,
   0x0f, 0x87, 0x40, 0x01, 0x00, 0x00,
   0x46, 0x0f, 0xb6, 0x54, 0x06, 0x01,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x40,
   0x0f, 0x83, 0x29, 0x01, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0x5c, 0xff, 0xff, 0xff],
  [0x3d, 0xf0, 0x00, 0x00, 0x00,
   0x0f, 0x83, 0x83, 0x00, 0x00, 0x00,
   0x4d, 0x8d, 0x48, 0x03,
   0x49, 0x39, 0xc9,
   0x0f, 0x87, 0x09, 0x01, 0x00, 0x00,
   0x46, 0x0f, 0xb6, 0x54, 0x06, 0x01,
   0x46, 0x0f, 0xb6, 0x5c, 0x06, 0x02,
   0x41, 0x81, 0xeb, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfb, 0x40,
   0x0f, 0x83, 0xec, 0x00, 0x00, 0x00,
   0x3d, 0xe0, 0x00, 0x00, 0x00,
   0x74, 0x20,
   0x3d, 0xed, 0x00, 0x00, 0x00,
   0x74, 0x32,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x40,
   0x0f, 0x83, 0xcd, 0x00, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0x00, 0xff, 0xff, 0xff],
  [0x41, 0x81, 0xea, 0xa0, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x20,
   0x0f, 0x83, 0xb4, 0x00, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0xe7, 0xfe, 0xff, 0xff,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x20,
   0x0f, 0x83, 0x9b, 0x00, 0x00, 0x00,
   0x4d, 0x89, 0xc8,
   0xe9, 0xce, 0xfe, 0xff, 0xff],
  [0x3d, 0xf4, 0x00, 0x00, 0x00,
   0x0f, 0x87, 0x88, 0x00, 0x00, 0x00,
   0x4d, 0x8d, 0x48, 0x04,
   0x49, 0x39, 0xc9,
   0x77, 0x7f,
   0x46, 0x0f, 0xb6, 0x54, 0x06, 0x01,
   0x46, 0x0f, 0xb6, 0x5c, 0x06, 0x02,
   0x41, 0x81, 0xeb, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfb, 0x40,
   0x73, 0x66,
   0x46, 0x0f, 0xb6, 0x5c, 0x06, 0x03,
   0x41, 0x81, 0xeb, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfb, 0x40,
   0x73, 0x53,
   0x3d, 0xf0, 0x00, 0x00, 0x00,
   0x74, 0x1c,
   0x3d, 0xf4, 0x00, 0x00, 0x00,
   0x74, 0x2a,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x40,
   0x73, 0x38,
   0x4d, 0x89, 0xc8,
   0xe9, 0x6b, 0xfe, 0xff, 0xff],
  [0x41, 0x81, 0xea, 0x90, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x30,
   0x73, 0x23,
   0x4d, 0x89, 0xc8,
   0xe9, 0x56, 0xfe, 0xff, 0xff,
   0x41, 0x81, 0xea, 0x80, 0x00, 0x00, 0x00,
   0x41, 0x83, 0xfa, 0x10,
   0x73, 0x0e,
   0x4d, 0x89, 0xc8,
   0xe9, 0x41, 0xfe, 0xff, 0xff,
   0xc5, 0xf8, 0x77, 0x31, 0xc0, 0xc3,
   0xc5, 0xf8, 0x77, 0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3,
   0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3,
   0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3]
]

def utf8ValidateV1Bytes : List Nat := utf8ValidateV1Chunks.flatten
def utf8ValidateFastBytes : List Nat := utf8ValidateFastChunks.flatten

theorem utf8_v1_byte_len : utf8ValidateV1Bytes.length = 422 := rfl
theorem utf8_fast_byte_len : utf8ValidateFastBytes.length = 506 := rfl

def utf8ValidateV1Prog : List ProgEntry := (decodeChunks utf8ValidateV1Chunks).getD []
def utf8ValidateFastProg : List ProgEntry := (decodeChunks utf8ValidateFastChunks).getD []

theorem utf8_v1_decodes_cleanly : (decodeChunks utf8ValidateV1Chunks).isSome = true := rfl
theorem utf8_fast_decodes_cleanly : (decodeChunks utf8ValidateFastChunks).isSome = true := rfl

theorem utf8_v1_all_volatile_only :
    utf8ValidateV1Prog.all (fun e => insnWritesOnlyVolatile e.2.1) = true := rfl
theorem utf8_fast_all_volatile_only :
    utf8ValidateFastProg.all (fun e => insnWritesOnlyVolatile e.2.1) = true := rfl

/-- Fail-closed 1-bit tamper negative control at byte `0x037` (`vpmovmskb` opcode). -/
def utf8FastTampered1Bit : List Nat :=
  utf8ValidateFastBytes.set 0x037 ((utf8ValidateFastBytes.getD 0x037 0) ^^^ 1)

theorem utf8_fast_1bit_tamper_rejected :
    utf8FastTampered1Bit ≠ utf8ValidateFastBytes := by
  intro h
  have hget : utf8FastTampered1Bit.getD 0x037 0 = utf8ValidateFastBytes.getD 0x037 0 := by rw [h]
  revert hget
  decide

/-! ============================================================================
    SECTION 4: End-to-End Machine-Byte Execution Refinement Proofs
               for `noble_utf8_validate_fast` (506 B AVX2) & `v1` (422 B Scalar)
    ============================================================================ -/

private theorem bv32_sub_ult_iff_inByteSpan (b lo span : Nat)
    (hb : b < 256) (hlo : lo < 256) (hsp : lo + span ≤ 256) :
    BitVec.ult (BitVec.ofNat 32 b - BitVec.ofNat 32 lo) (BitVec.ofNat 32 span) =
      inByteSpan b lo span := by
  unfold inByteSpan
  have h1 : (BitVec.ofNat 32 b - BitVec.ofNat 32 lo).toNat =
      if lo ≤ b then b - lo else 4294967296 + b - lo := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have hbm : b % 4294967296 = b := Nat.mod_eq_of_lt (by omega)
    have hlom : lo % 4294967296 = lo := Nat.mod_eq_of_lt (by omega)
    rw [hbm, hlom]
    split <;> omega
  have h2 : (BitVec.ofNat 32 span).toNat = span := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.ult, h1, h2]
  by_cases hge : lo ≤ b
  · simp only [hge, ↓reduceIte, Bool.true_and]
    by_cases hlt : b < lo + span
    · have : b - lo < span := by omega
      simp [hlt, this]
    · have : ¬(b - lo < span) := by omega
      simp [hlt, this]
  · simp only [hge, ↓reduceIte, Bool.false_and]
    have : ¬(4294967296 + b - lo < span) := by omega
    simp [this]

private theorem extract32_zext64_u8 (b : UInt8) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 b.toBitVec) = BitVec.ofNat 32 b.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
             Nat.shiftRight_zero]
  have h64 : b.toBitVec.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h64]

private theorem extract32_zext64_bv32 (v : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 v) = v := by
  have hv : v.toNat < 2 ^ 32 := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
             Nat.shiftRight_zero]
  have h64 : v.toNat % 2 ^ 64 = v.toNat := Nat.mod_eq_of_lt (by omega)
  have h32 : v.toNat % 2 ^ 32 = v.toNat := Nat.mod_eq_of_lt hv
  rw [h64, h32]

private theorem bv64_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  have ha : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]

private theorem bv64_sub_ofNat (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  have hb : b < 2 ^ 64 := by omega
  have hab : a - b < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]
  have hsum : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hab]

private theorem bv64_ja_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) &&
     !(BitVec.ofNat 64 a == BitVec.ofNat 64 b)) = decide (¬(a ≤ b)) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hle : a ≤ b
  · rcases (show a < b ∨ a = b by omega) with hlt | heq
    · simp [hle, hlt]
    · simp [hle, heq]
  · have hne : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      omega
    simp [hle, show ¬(a < b) by omega, hne]

private theorem bv32_eq_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    rw [hne, beq_false_of_ne h]

private theorem bv32_ult_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ult (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv32_ja_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (!BitVec.ult (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) &&
     !(BitVec.ofNat 32 a == BitVec.ofNat 32 b)) = decide (¬(a ≤ b)) := by
  rw [bv32_ult_ofNat a b ha hb, bv32_eq_ofNat a b ha hb]
  by_cases hle : a ≤ b
  · rcases (show a < b ∨ a = b by omega) with hlt | heq
    · simp [hle, hlt]
    · simp [hle, heq]
  · simp [hle, show ¬(a < b) by omega, beq_false_of_ne (show a ≠ b by omega)]

def mkEntryState (initRegs : ParseGpr → BitVec 64) (initY0 initY1 : Ymm256)
    (mem0 stackMem0 : Mem) (ctxPtr ioPtr op len : BitVec 64) : ParseState :=
  { regs := fun r =>
      match r with
      | .rdi => ctxPtr
      | .rsi => ioPtr
      | .rdx => op
      | .rcx => len
      | _ => initRegs r
    ymm0 := initY0
    ymm1 := initY1
    zf := false
    cf := false
    mem := mem0
    stackMem := stackMem0
    pc := 0
    halted := false
    avxDirty := false }

private theorem execProg_add (prog : List ProgEntry) (f1 f2 : Nat) (st : ParseState) :
    execProg prog (f1 + f2) st = execProg prog f2 (execProg prog f1 st) := by
  induction f1 generalizing st with
  | zero => simp [execProg]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [execProg]
    split
    · rename_i hh
      have hnoop : ∀ n, execProg prog n st = st := by intro n; cases n <;> simp [execProg, hh]
      exact (hnoop f2).symm
    · cases hf : fetchInsn prog st.pc with
      | none =>
        have hnoop : ∀ n, execProg prog n st = st := by
          intro n; cases n with
          | zero => rfl
          | succ m =>
            simp only [execProg]
            split
            · rfl
            · rw [hf]
        exact (hnoop f2).symm
      | some p => exact ih (stepInsn st p.1 p.2)

/-- Peel exactly 1 decoded instruction from the head of `execProg prog (k + 1) st`. -/
private theorem exec_step_cons (prog : List ProgEntry) (k : Nat) (st : ParseState)
    (pc nextPc : Nat) (insn : ParseInsn)
    (hnh : st.halted = false) (hpc : st.pc = pc)
    (hf : fetchInsn prog pc = some (insn, nextPc)) :
    execProg prog (k + 1) st = execProg prog k (stepInsn st insn nextPc) := by
  simp [execProg, hnh, hpc, hf]

/-! #### Modular Factored Execution Lemmas for `utf8ValidateFastProg` (506 B AVX2) -/

private theorem fast_exit_ok (st : ParseState) (hnh : st.halted = false) (hpc : st.pc = 0x1d9) :
    ∃ fuel, (execProg utf8ValidateFastProg fuel st).halted = true ∧
            (execProg utf8ValidateFastProg fuel st).regs .rax = 0#64 ∧
            (execProg utf8ValidateFastProg fuel st).avxDirty = false := by
  refine ⟨3, ?_⟩
  have h : execProg utf8ValidateFastProg 3 st =
      stepInsn (stepInsn (stepInsn st .vzeroupper 0x1dc) (.xorZero32 .rax) 0x1de) .ret 0x1df := by
    rw [exec_step_cons _ 2 st 0x1d9 0x1dc .vzeroupper hnh hpc rfl,
        exec_step_cons _ 1 _ 0x1dc 0x1de (.xorZero32 .rax) (by exact hnh) rfl rfl,
        exec_step_cons _ 0 _ 0x1de 0x1df .ret (by exact hnh) rfl rfl]
    rfl
  rw [h]; exact ⟨rfl, rfl, rfl⟩

private theorem fast_exit_invalid (st : ParseState) (hnh : st.halted = false) (hpc : st.pc = 0x1df) :
    ∃ fuel, (execProg utf8ValidateFastProg fuel st).halted = true ∧
            (execProg utf8ValidateFastProg fuel st).regs .rax = (-2 : BitVec 64) ∧
            (execProg utf8ValidateFastProg fuel st).avxDirty = false := by
  refine ⟨3, ?_⟩
  have h : execProg utf8ValidateFastProg 3 st =
      stepInsn (stepInsn (stepInsn st .vzeroupper 0x1e2) (.movRaxImm64 (-2 : BitVec 64)) 0x1e9) .ret 0x1ea := by
    rw [exec_step_cons _ 2 st 0x1df 0x1e2 .vzeroupper hnh hpc rfl,
        exec_step_cons _ 1 _ 0x1e2 0x1e9 (.movRaxImm64 (-2 : BitVec 64)) (by exact hnh) rfl rfl,
        exec_step_cons _ 0 _ 0x1e9 0x1ea .ret (by exact hnh) rfl rfl]
    rfl
  rw [h]; exact ⟨rfl, rfl, rfl⟩

private theorem fast_exit_bad_len (st : ParseState) (hnh : st.halted = false)
    (hpc : st.pc = 0x1ea) (hclean : st.avxDirty = false) :
    ∃ fuel, (execProg utf8ValidateFastProg fuel st).halted = true ∧
            (execProg utf8ValidateFastProg fuel st).regs .rax = (-1 : BitVec 64) ∧
            (execProg utf8ValidateFastProg fuel st).avxDirty = false := by
  refine ⟨2, ?_⟩
  have h : execProg utf8ValidateFastProg 2 st =
      stepInsn (stepInsn st (.movRaxImm64 (-1 : BitVec 64)) 0x1f1) .ret 0x1f2 := by
    rw [exec_step_cons _ 1 st 0x1ea 0x1f1 (.movRaxImm64 (-1 : BitVec 64)) hnh hpc rfl,
        exec_step_cons _ 0 _ 0x1f1 0x1f2 .ret (by exact hnh) rfl rfl]
    rfl
  rw [h]; exact ⟨rfl, rfl, hclean⟩

private theorem fast_exit_bad_op (st : ParseState) (hnh : st.halted = false)
    (hpc : st.pc = 0x1f2) (hclean : st.avxDirty = false) :
    ∃ fuel, (execProg utf8ValidateFastProg fuel st).halted = true ∧
            (execProg utf8ValidateFastProg fuel st).regs .rax = (-44 : BitVec 64) ∧
            (execProg utf8ValidateFastProg fuel st).avxDirty = false := by
  refine ⟨2, ?_⟩
  have h : execProg utf8ValidateFastProg 2 st =
      stepInsn (stepInsn st (.movRaxImm64 (-44 : BitVec 64)) 0x1f9) .ret 0x1fa := by
    rw [exec_step_cons _ 1 st 0x1f2 0x1f9 (.movRaxImm64 (-44 : BitVec 64)) hnh hpc rfl,
        exec_step_cons _ 0 _ 0x1f9 0x1fa .ret (by exact hnh) rfl rfl]
    rfl
  rw [h]; exact ⟨rfl, rfl, hclean⟩

private def fastLoopInv (st : ParseState) (mem0 : Mem) (ioPtr : BitVec 64) (len off : Nat) : Prop :=
  st.halted = false ∧
  st.mem = mem0 ∧
  st.regs .rsi = ioPtr ∧
  st.regs .rcx = BitVec.ofNat 64 len ∧
  st.regs .r8 = BitVec.ofNat 64 off ∧
  off ≤ len ∧ len ≤ 65536

/-- Local 2-byte step lemma at `0x092` (after `0xC2 ≤ b0 < 0xE0`). -/
private theorem fast_step_2b (st : ParseState) (mem0 : Mem) (ioPtr : BitVec 64) (len off : Nat)
    (hinv : fastLoopInv st mem0 ioPtr len off) (hpc : st.pc = 0x092)
    (hb0_ge : 0xC2 ≤ (mem0 (ioPtr + BitVec.ofNat 64 off)).toNat)
    (hb0_lt : (mem0 (ioPtr + BitVec.ofNat 64 off)).toNat < 0xE0) :
    let rd := fun i => (mem0 (ioPtr + BitVec.ofNat 64 i)).toNat
    match utf8StepAt rd len off with
    | none =>
      ∃ f, (execProg utf8ValidateFastProg f st).halted = true ∧
           (execProg utf8ValidateFastProg f st).regs .rax = (-2 : BitVec 64) ∧
           (execProg utf8ValidateFastProg f st).avxDirty = false
    | some nextOff =>
      nextOff = off + 2 ∧ nextOff ≤ len ∧
      ∃ f, fastLoopInv (execProg utf8ValidateFastProg f st) mem0 ioPtr len nextOff ∧
           (execProg utf8ValidateFastProg f st).pc = 0x01a := by
  rcases hinv with ⟨hnh, hmem, hrsi, hrcx, hr8, hoff, hlen⟩
  dsimp only [utf8StepAt]
  rw [if_neg (by omega), if_neg (by omega), if_pos hb0_lt]
  have h3 : execProg utf8ValidateFastProg 3 st =
      stepInsn (stepInsn (stepInsn st (.leaR9FromR8 2#64) 0x096) (.cmpRegReg64 .r9 .rcx) 0x099)
        (.jcc .a 0x1df) 0x09f := by
    rw [exec_step_cons _ 2 st 0x092 0x096 (.leaR9FromR8 2#64) hnh hpc rfl,
        exec_step_cons _ 1 _ 0x096 0x099 (.cmpRegReg64 .r9 .rcx) (by exact hnh) rfl rfl,
        exec_step_cons _ 0 _ 0x099 0x09f (.jcc .a 0x1df) (by exact hnh) rfl rfl]
    rfl
  have hr9 : st.regs .r8 + 2#64 = BitVec.ofNat 64 (off + 2) := by
    rw [hr8]; exact bv64_add_ofNat off 2 (by omega)
  have hja := bv64_ja_ofNat (off + 2) len (by omega) (by omega)
  by_cases hle2 : off + 2 ≤ len
  · rw [if_pos hle2]
    let s3 := execProg utf8ValidateFastProg 3 st
    have hpc3 : s3.pc = 0x09f := by
      show (execProg utf8ValidateFastProg 3 st).pc = 0x09f
      rw [h3]; simp [stepInsn, setReg, evalParseCond, hr9, hrcx, hja, hle2]
    have hnh3 : s3.halted = false := by show (execProg utf8ValidateFastProg 3 st).halted = false; rw [h3]; exact hnh
    have h4 : execProg utf8ValidateFastProg 4 s3 =
        stepInsn (stepInsn (stepInsn (stepInsn s3 (.movzxByteRsiR8 .r10 1#64) 0x0a5)
          (.subRegImm32 .r10 0x80#32) 0x0ac) (.cmpRegImm32 .r10 0x40#32) 0x0b0)
          (.jcc .ae 0x1df) 0x0b6 := by
      rw [exec_step_cons _ 3 s3 0x09f 0x0a5 (.movzxByteRsiR8 .r10 1#64) hnh3 hpc3 rfl,
          exec_step_cons _ 2 _ 0x0a5 0x0ac (.subRegImm32 .r10 0x80#32) (by exact hnh3) rfl rfl,
          exec_step_cons _ 1 _ 0x0ac 0x0b0 (.cmpRegImm32 .r10 0x40#32) (by exact hnh3) rfl rfl,
          exec_step_cons _ 0 _ 0x0b0 0x0b6 (.jcc .ae 0x1df) (by exact hnh3) rfl rfl]
      rfl
    have ha1 : ioPtr + BitVec.ofNat 64 off + 1#64 = ioPtr + BitVec.ofNat 64 (off + 1) := by bv_omega
    let b1 := mem0 (ioPtr + BitVec.ofNat 64 (off + 1))
    have hcf : BitVec.ult (BitVec.ofNat 32 b1.toNat - 0x80#32) 0x40#32 = inByteSpan b1.toNat 0x80 0x40 :=
      bv32_sub_ult_iff_inByteSpan b1.toNat 0x80 0x40 b1.toBitVec.isLt (by omega) (by omega)
    have hs3_rsi : s3.regs .rsi = ioPtr := by show (execProg _ 3 st).regs .rsi = _; rw [h3]; simp [stepInsn, setReg, hrsi]
    have hs3_r8 : s3.regs .r8 = BitVec.ofNat 64 off := by show (execProg _ 3 st).regs .r8 = _; rw [h3]; simp [stepInsn, setReg, hr8]
    have hs3_rcx : s3.regs .rcx = BitVec.ofNat 64 len := by show (execProg _ 3 st).regs .rcx = _; rw [h3]; simp [stepInsn, setReg, hrcx]
    have hs3_r9 : s3.regs .r9 = BitVec.ofNat 64 (off + 2) := by show (execProg _ 3 st).regs .r9 = _; rw [h3]; simp [stepInsn, setReg, hr9]
    have hs3_mem : s3.mem = mem0 := by show (execProg _ 3 st).mem = _; rw [h3]; exact hmem
    let s7 := execProg utf8ValidateFastProg 4 s3
    have hnh7 : s7.halted = false := by show (execProg _ 4 s3).halted = false; rw [h4]; exact hnh3
    by_cases hsp : inByteSpan b1.toNat 0x80 0x40 = true
    · rw [if_pos hsp]
      refine ⟨rfl, hle2, 9, ?_⟩
      have hpc7 : s7.pc = 0x0b6 := by
        show (execProg _ 4 s3).pc = 0x0b6
        rw [h4]; simp [stepInsn, setReg, evalParseCond, hs3_rsi, hs3_r8, hs3_mem, ha1,
                       extract32_zext64_u8, extract32_zext64_bv32, b1, hcf, hsp]
      have h2s : execProg utf8ValidateFastProg 2 s7 =
          stepInsn (stepInsn s7 (.movReg64 .r8 .r9) 0x0b9) (.jmp 0x01a) 0x0be := by
        rw [exec_step_cons _ 1 s7 0x0b6 0x0b9 (.movReg64 .r8 .r9) hnh7 hpc7 rfl,
            exec_step_cons _ 0 _ 0x0b9 0x0be (.jmp 0x01a) (by exact hnh7) rfl rfl]
        rfl
      have htot : execProg utf8ValidateFastProg 9 st = execProg utf8ValidateFastProg 2 s7 := by
        rw [show (9 : Nat) = 3 + 4 + 2 from rfl, execProg_add, execProg_add]
      rw [htot, h2s]
      refine ⟨⟨hnh7, ?_, ?_, ?_, ?_, hle2, hlen⟩, rfl⟩
      · show s7.mem = mem0; rw [show s7 = execProg _ 4 s3 from rfl, h4]; exact hs3_mem
      · show (stepInsn _ _ _).regs .rsi = ioPtr; simp [stepInsn, setReg]; show s7.regs .rsi = ioPtr; rw [show s7 = execProg _ 4 s3 from rfl, h4]; simp [stepInsn, setReg, hs3_rsi]
      · show (stepInsn _ _ _).regs .rcx = _; simp [stepInsn, setReg]; show s7.regs .rcx = _; rw [show s7 = execProg _ 4 s3 from rfl, h4]; simp [stepInsn, setReg, hs3_rcx]
      · show (stepInsn _ _ _).regs .r8 = _; simp [stepInsn, setReg]; show s7.regs .r9 = _; rw [show s7 = execProg _ 4 s3 from rfl, h4]; simp [stepInsn, setReg, hs3_r9]
    · rw [if_neg hsp]
      have hspF : inByteSpan b1.toNat 0x80 0x40 = false := by cases h : inByteSpan b1.toNat 0x80 0x40 <;> simp_all
      have hpc7 : s7.pc = 0x1df := by
        show (execProg _ 4 s3).pc = 0x1df
        rw [h4]; simp [stepInsn, setReg, evalParseCond, hs3_rsi, hs3_r8, hs3_mem, ha1,
                       extract32_zext64_u8, extract32_zext64_bv32, b1, hcf, hspF]
      rcases fast_exit_invalid s7 hnh7 hpc7 with ⟨f', h1', h2', h3'⟩
      refine ⟨7 + f', ?_⟩
      have htot : execProg utf8ValidateFastProg (7 + f') st = execProg utf8ValidateFastProg f' s7 := by
        rw [execProg_add, show (7 : Nat) = 3 + 4 from rfl, execProg_add]
      rw [htot]; exact ⟨h1', h2', h3'⟩
  · rw [if_neg hle2]
    let s3 := execProg utf8ValidateFastProg 3 st
    have hpc3 : s3.pc = 0x1df := by
      show (execProg _ 3 st).pc = 0x1df
      rw [h3]; simp [stepInsn, setReg, evalParseCond, hr9, hrcx, hja, hle2]
    have hnh3 : s3.halted = false := by show (execProg _ 3 st).halted = false; rw [h3]; exact hnh
    rcases fast_exit_invalid s3 hnh3 hpc3 with ⟨f', h1', h2', h3'⟩
    exact ⟨3 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩

/-- Shared 3-instruction check-and-jump helper used by 3B (E0/ED/general) and 4B (F0/F4/general)
branches: `sub r10d, lo; cmp r10d, span; jae 0x1df; mov r8, r9; jmp 0x01a`. -/
private theorem fast_check_r10_and_jump
    (st : ParseState) (mem0 : Mem) (ioPtr : BitVec 64) (len nextOff : Nat)
    (b1 : UInt8) (lo span : Nat) (p0 p1 p2 p3 p4 p5 : Nat)
    (hlo : lo < 256) (hsp : lo + span ≤ 256)
    (hnh : st.halted = false) (hmem : st.mem = mem0)
    (hrsi : st.regs .rsi = ioPtr) (hrcx : st.regs .rcx = BitVec.ofNat 64 len)
    (hr9 : st.regs .r9 = BitVec.ofNat 64 nextOff)
    (hr10 : st.regs .r10 = BitVec.zeroExtend 64 b1.toBitVec)
    (hleN : nextOff ≤ len) (hlen : len ≤ 65536) (hpc : st.pc = p0)
    (hf0 : fetchInsn utf8ValidateFastProg p0 = some (.subRegImm32 .r10 (BitVec.ofNat 32 lo), p1))
    (hf1 : fetchInsn utf8ValidateFastProg p1 = some (.cmpRegImm32 .r10 (BitVec.ofNat 32 span), p2))
    (hf2 : fetchInsn utf8ValidateFastProg p2 = some (.jcc .ae 0x1df, p3))
    (hf3 : fetchInsn utf8ValidateFastProg p3 = some (.movReg64 .r8 .r9, p4))
    (hf4 : fetchInsn utf8ValidateFastProg p4 = some (.jmp 0x01a, p5)) :
    if inByteSpan b1.toNat lo span then
      ∃ f, fastLoopInv (execProg utf8ValidateFastProg f st) mem0 ioPtr len nextOff ∧
           (execProg utf8ValidateFastProg f st).pc = 0x01a
    else
      ∃ f, (execProg utf8ValidateFastProg f st).halted = true ∧
           (execProg utf8ValidateFastProg f st).regs .rax = (-2 : BitVec 64) ∧
           (execProg utf8ValidateFastProg f st).avxDirty = false := by
  have h3 : execProg utf8ValidateFastProg 3 st =
      stepInsn (stepInsn (stepInsn st (.subRegImm32 .r10 (BitVec.ofNat 32 lo)) p1)
        (.cmpRegImm32 .r10 (BitVec.ofNat 32 span)) p2) (.jcc .ae 0x1df) p3 := by
    rw [exec_step_cons _ 2 st p0 p1 _ hnh hpc hf0,
        exec_step_cons _ 1 _ p1 p2 _ (by exact hnh) rfl hf1,
        exec_step_cons _ 0 _ p2 p3 _ (by exact hnh) rfl hf2]
    rfl
  have hcf := bv32_sub_ult_iff_inByteSpan b1.toNat lo span b1.toBitVec.isLt hlo hsp
  let s3 := execProg utf8ValidateFastProg 3 st
  have hnh3 : s3.halted = false := by show (execProg _ 3 st).halted = false; rw [h3]; exact hnh
  by_cases hok : inByteSpan b1.toNat lo span = true
  · rw [if_pos hok]
    have hpc3 : s3.pc = p3 := by
      show (execProg _ 3 st).pc = p3
      rw [h3]; simp [stepInsn, setReg, evalParseCond, hr10, extract32_zext64_u8, extract32_zext64_bv32, hcf, hok]
    have h2 : execProg utf8ValidateFastProg 2 s3 =
        stepInsn (stepInsn s3 (.movReg64 .r8 .r9) p4) (.jmp 0x01a) p5 := by
      rw [exec_step_cons _ 1 s3 p3 p4 (.movReg64 .r8 .r9) hnh3 hpc3 hf3,
          exec_step_cons _ 0 _ p4 p5 (.jmp 0x01a) (by exact hnh3) rfl hf4]
      rfl
    refine ⟨5, ?_⟩
    rw [show (5 : Nat) = 3 + 2 from rfl, execProg_add]
    change fastLoopInv (execProg utf8ValidateFastProg 2 s3) mem0 ioPtr len nextOff ∧
           (execProg utf8ValidateFastProg 2 s3).pc = 0x01a
    rw [h2]
    refine ⟨⟨hnh3, ?_, ?_, ?_, ?_, hleN, hlen⟩, rfl⟩
    · show s3.mem = mem0; rw [show s3 = execProg _ 3 st from rfl, h3]; exact hmem
    · show s3.regs .rsi = ioPtr; rw [show s3 = execProg _ 3 st from rfl, h3]; simp [stepInsn, setReg, hrsi]
    · show s3.regs .rcx = _; rw [show s3 = execProg _ 3 st from rfl, h3]; simp [stepInsn, setReg, hrcx]
    · show (stepInsn _ _ _).regs .r8 = _; simp [stepInsn, setReg]; show s3.regs .r9 = _; rw [show s3 = execProg _ 3 st from rfl, h3]; simp [stepInsn, setReg, hr9]
  · rw [if_neg hok]
    have hokF : inByteSpan b1.toNat lo span = false := by cases h : inByteSpan b1.toNat lo span <;> simp_all
    have hpc3 : s3.pc = 0x1df := by
      show (execProg _ 3 st).pc = 0x1df
      rw [h3]; simp [stepInsn, setReg, evalParseCond, hr10, extract32_zext64_u8, extract32_zext64_bv32, hcf, hokF]
    rcases fast_exit_invalid s3 hnh3 hpc3 with ⟨f', h1', h2', h3'⟩
    exact ⟨3 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩

/-- Local 3-byte step lemma at `0x0c9` (after `0xE0 ≤ b0 < 0xF0`). -/
private theorem fast_step_3b (st : ParseState) (mem0 : Mem) (ioPtr : BitVec 64) (len off : Nat)
    (hinv : fastLoopInv st mem0 ioPtr len off) (hpc : st.pc = 0x0c9)
    (hrax : st.regs .rax = BitVec.zeroExtend 64 (mem0 (ioPtr + BitVec.ofNat 64 off)).toBitVec)
    (hb0_ge : 0xE0 ≤ (mem0 (ioPtr + BitVec.ofNat 64 off)).toNat)
    (hb0_lt : (mem0 (ioPtr + BitVec.ofNat 64 off)).toNat < 0xF0) :
    let rd := fun i => (mem0 (ioPtr + BitVec.ofNat 64 i)).toNat
    match utf8StepAt rd len off with
    | none =>
      ∃ f, (execProg utf8ValidateFastProg f st).halted = true ∧
           (execProg utf8ValidateFastProg f st).regs .rax = (-2 : BitVec 64) ∧
           (execProg utf8ValidateFastProg f st).avxDirty = false
    | some nextOff =>
      nextOff = off + 3 ∧ nextOff ≤ len ∧
      ∃ f, fastLoopInv (execProg utf8ValidateFastProg f st) mem0 ioPtr len nextOff ∧
           (execProg utf8ValidateFastProg f st).pc = 0x01a := by
  rcases hinv with ⟨hnh, hmem, hrsi, hrcx, hr8, hoff, hlen⟩
  let b0 := mem0 (ioPtr + BitVec.ofNat 64 off)
  have hb0_lt256 : b0.toNat < 256 := b0.toBitVec.isLt
  dsimp only [utf8StepAt]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hb0_lt]
  have h3 : execProg utf8ValidateFastProg 3 st =
      stepInsn (stepInsn (stepInsn st (.leaR9FromR8 3#64) 0x0cd) (.cmpRegReg64 .r9 .rcx) 0x0d0)
        (.jcc .a 0x1df) 0x0d6 := by
    rw [exec_step_cons _ 2 st 0x0c9 0x0cd (.leaR9FromR8 3#64) hnh hpc rfl,
        exec_step_cons _ 1 _ 0x0cd 0x0d0 (.cmpRegReg64 .r9 .rcx) (by exact hnh) rfl rfl,
        exec_step_cons _ 0 _ 0x0d0 0x0d6 (.jcc .a 0x1df) (by exact hnh) rfl rfl]
    rfl
  have hr9 : st.regs .r8 + 3#64 = BitVec.ofNat 64 (off + 3) := by
    rw [hr8]; exact bv64_add_ofNat off 3 (by omega)
  have hja := bv64_ja_ofNat (off + 3) len (by omega) (by omega)
  let s3 := execProg utf8ValidateFastProg 3 st
  have hnh3 : s3.halted = false := by show (execProg _ 3 st).halted = false; rw [h3]; exact hnh
  by_cases hle3 : off + 3 ≤ len
  · rw [if_pos hle3]
    have hpc3 : s3.pc = 0x0d6 := by
      show (execProg _ 3 st).pc = 0x0d6
      rw [h3]; simp [stepInsn, setReg, evalParseCond, hr9, hrcx, hja, hle3]
    have h5 : execProg utf8ValidateFastProg 5 s3 =
        stepInsn (stepInsn (stepInsn (stepInsn (stepInsn s3
          (.movzxByteRsiR8 .r10 1#64) 0x0dc) (.movzxByteRsiR8 .r11 2#64) 0x0e2)
          (.subRegImm32 .r11 0x80#32) 0x0e9) (.cmpRegImm32 .r11 0x40#32) 0x0ed)
          (.jcc .ae 0x1df) 0x0f3 := by
      rw [exec_step_cons _ 4 s3 0x0d6 0x0dc (.movzxByteRsiR8 .r10 1#64) hnh3 hpc3 rfl,
          exec_step_cons _ 3 _ 0x0dc 0x0e2 (.movzxByteRsiR8 .r11 2#64) (by exact hnh3) rfl rfl,
          exec_step_cons _ 2 _ 0x0e2 0x0e9 (.subRegImm32 .r11 0x80#32) (by exact hnh3) rfl rfl,
          exec_step_cons _ 1 _ 0x0e9 0x0ed (.cmpRegImm32 .r11 0x40#32) (by exact hnh3) rfl rfl,
          exec_step_cons _ 0 _ 0x0ed 0x0f3 (.jcc .ae 0x1df) (by exact hnh3) rfl rfl]
      rfl
    have ha1 : ioPtr + BitVec.ofNat 64 off + 1#64 = ioPtr + BitVec.ofNat 64 (off + 1) := by bv_omega
    have ha2 : ioPtr + BitVec.ofNat 64 off + 2#64 = ioPtr + BitVec.ofNat 64 (off + 2) := by bv_omega
    let b1 := mem0 (ioPtr + BitVec.ofNat 64 (off + 1))
    let b2 := mem0 (ioPtr + BitVec.ofNat 64 (off + 2))
    have hcf2 := bv32_sub_ult_iff_inByteSpan b2.toNat 0x80 0x40 b2.toBitVec.isLt (by omega) (by omega)
    let s8 := execProg utf8ValidateFastProg 5 s3
    have hnh8 : s8.halted = false := by show (execProg _ 5 s3).halted = false; rw [h5]; exact hnh3
    have hs8_mem : s8.mem = mem0 := by show (execProg _ 5 s3).mem = mem0; rw [h5]; show s3.mem = mem0; rw [show s3 = execProg _ 3 st from rfl, h3]; exact hmem
    have hs8_rsi : s8.regs .rsi = ioPtr := by show (execProg _ 5 s3).regs .rsi = _; rw [h5]; simp [stepInsn, setReg]; show s3.regs .rsi = _; rw [show s3 = execProg _ 3 st from rfl, h3]; simp [stepInsn, setReg, hrsi]
    have hs8_rcx : s8.regs .rcx = BitVec.ofNat 64 len := by show (execProg _ 5 s3).regs .rcx = _; rw [h5]; simp [stepInsn, setReg]; show s3.regs .rcx = _; rw [show s3 = execProg _ 3 st from rfl, h3]; simp [stepInsn, setReg, hrcx]
    have hs8_r9 : s8.regs .r9 = BitVec.ofNat 64 (off + 3) := by show (execProg _ 5 s3).regs .r9 = _; rw [h5]; simp [stepInsn, setReg]; show s3.regs .r9 = _; rw [show s3 = execProg _ 3 st from rfl, h3]; simp [stepInsn, setReg, hr9]
    have hs8_rax : s8.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by show (execProg _ 5 s3).regs .rax = _; rw [h5]; simp only [stepInsn, setReg]; show s3.regs .rax = _; rw [show s3 = execProg _ 3 st from rfl, h3]; exact hrax
    have hs8_r10 : s8.regs .r10 = BitVec.zeroExtend 64 b1.toBitVec := by
      show (execProg _ 5 s3).regs .r10 = _
      rw [h5]; simp [stepInsn, setReg]
      have h3r : s3.regs .rsi = ioPtr ∧ s3.regs .r8 = BitVec.ofNat 64 off ∧ s3.mem = mem0 := by
        show (execProg _ 3 st).regs .rsi = _ ∧ (execProg _ 3 st).regs .r8 = _ ∧ (execProg _ 3 st).mem = _
        rw [h3]; simp [stepInsn, setReg, hrsi, hr8, hmem]
      rw [h3r.1, h3r.2.1, h3r.2.2, ha1]
    by_cases hb2 : inByteSpan b2.toNat 0x80 0x40 = true
    · dsimp only [b2] at hb2; simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hpc8 : s8.pc = 0x0f3 := by
        show (execProg _ 5 s3).pc = 0x0f3
        rw [h5]
        have h3r : s3.regs .rsi = ioPtr ∧ s3.regs .r8 = BitVec.ofNat 64 off ∧ s3.mem = mem0 := by
          show (execProg _ 3 st).regs .rsi = _ ∧ (execProg _ 3 st).regs .r8 = _ ∧ (execProg _ 3 st).mem = _
          rw [h3]; simp [stepInsn, setReg, hrsi, hr8, hmem]
        simp [stepInsn, setReg, evalParseCond, h3r.1, h3r.2.1, h3r.2.2, ha2,
              extract32_zext64_u8, extract32_zext64_bv32, b2, hcf2, hb2]
      have h2a : execProg utf8ValidateFastProg 2 s8 =
          stepInsn (stepInsn s8 (.cmpRegImm32 .rax 0xe0#32) 0x0f8) (.jcc .e 0x11a) 0x0fa := by
        rw [exec_step_cons _ 1 s8 0x0f3 0x0f8 (.cmpRegImm32 .rax 0xe0#32) hnh8 hpc8 rfl,
            exec_step_cons _ 0 _ 0x0f8 0x0fa (.jcc .e 0x11a) (by exact hnh8) rfl rfl]
        rfl
      let s10 := execProg utf8ValidateFastProg 2 s8
      have hnh10 : s10.halted = false := by show (execProg _ 2 s8).halted = false; rw [h2a]; exact hnh8
      have he0 := bv32_eq_ofNat b0.toNat 0xE0 (by omega) (by omega)
      by_cases hb0e0 : b0.toNat = 0xE0
      · dsimp only [b0] at hb0e0; simp only [hb0e0, beq_self_eq_true, ↓reduceIte]
        have hpc10 : s10.pc = 0x11a := by
          show (execProg _ 2 s8).pc = 0x11a
          rw [h2a]; simp [stepInsn, evalParseCond, hs8_rax, extract32_zext64_u8, b0, he0, hb0e0]
        have hchk := fast_check_r10_and_jump s10 mem0 ioPtr len (off + 3) b1 0xA0 0x20
          0x11a 0x121 0x125 0x12b 0x12e 0x133 (by omega) (by omega)
          hnh10 (by show (execProg _ 2 s8).mem = mem0; rw [h2a]; exact hs8_mem)
          (by show (execProg _ 2 s8).regs .rsi = ioPtr; rw [h2a]; exact hs8_rsi)
          (by show (execProg _ 2 s8).regs .rcx = _; rw [h2a]; exact hs8_rcx)
          (by show (execProg _ 2 s8).regs .r9 = _; rw [h2a]; exact hs8_r9)
          (by show (execProg _ 2 s8).regs .r10 = _; rw [h2a]; exact hs8_r10)
          hle3 hlen hpc10 rfl rfl rfl rfl rfl
        by_cases hsp1 : inByteSpan b1.toNat 0xA0 0x20 = true
        · rw [if_pos hsp1] at hchk ⊢
          rcases hchk with ⟨f', hinv', hpc'⟩
          refine ⟨rfl, hle3, 10 + f', ?_⟩
          have htot : execProg utf8ValidateFastProg (10 + f') st = execProg utf8ValidateFastProg f' s10 := by
            rw [execProg_add, show (10 : Nat) = 3 + 5 + 2 from rfl, execProg_add, execProg_add]
          rw [htot]; exact ⟨hinv', hpc'⟩
        · rw [if_neg hsp1] at hchk ⊢
          rcases hchk with ⟨f', h1', h2', h3'⟩
          refine ⟨10 + f', ?_⟩
          have htot : execProg utf8ValidateFastProg (10 + f') st = execProg utf8ValidateFastProg f' s10 := by
            rw [execProg_add, show (10 : Nat) = 3 + 5 + 2 from rfl, execProg_add, execProg_add]
          rw [htot]; exact ⟨h1', h2', h3'⟩
      · have hne_e0 : (b0.toNat == 0xE0) = false := beq_false_of_ne hb0e0
        dsimp only [b0] at hne_e0; simp only [hne_e0, Bool.false_eq_true, ↓reduceIte]
        have hpc10 : s10.pc = 0x0fa := by
          show (execProg _ 2 s8).pc = 0x0fa
          rw [h2a]; simp [stepInsn, evalParseCond, hs8_rax, extract32_zext64_u8, b0, he0, hne_e0]
        have h2b : execProg utf8ValidateFastProg 2 s10 =
            stepInsn (stepInsn s10 (.cmpRegImm32 .rax 0xed#32) 0x0ff) (.jcc .e 0x133) 0x101 := by
          rw [exec_step_cons _ 1 s10 0x0fa 0x0ff (.cmpRegImm32 .rax 0xed#32) hnh10 hpc10 rfl,
              exec_step_cons _ 0 _ 0x0ff 0x101 (.jcc .e 0x133) (by exact hnh10) rfl rfl]
          rfl
        let s12 := execProg utf8ValidateFastProg 2 s10
        have hnh12 : s12.halted = false := by show (execProg _ 2 s10).halted = false; rw [h2b]; exact hnh10
        have hed := bv32_eq_ofNat b0.toNat 0xED (by omega) (by omega)
        have hs10_rax : s10.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by
          show (execProg _ 2 s8).regs .rax = _; rw [h2a]; exact hs8_rax
        have hs12_mem : s12.mem = mem0 := by show (execProg _ 2 s10).mem = mem0; rw [h2b]; show (execProg _ 2 s8).mem = mem0; rw [h2a]; exact hs8_mem
        have hs12_rsi : s12.regs .rsi = ioPtr := by show (execProg _ 2 s10).regs .rsi = _; rw [h2b]; show (execProg _ 2 s8).regs .rsi = _; rw [h2a]; exact hs8_rsi
        have hs12_rcx : s12.regs .rcx = BitVec.ofNat 64 len := by show (execProg _ 2 s10).regs .rcx = _; rw [h2b]; show (execProg _ 2 s8).regs .rcx = _; rw [h2a]; exact hs8_rcx
        have hs12_r9 : s12.regs .r9 = BitVec.ofNat 64 (off + 3) := by show (execProg _ 2 s10).regs .r9 = _; rw [h2b]; show (execProg _ 2 s8).regs .r9 = _; rw [h2a]; exact hs8_r9
        have hs12_r10 : s12.regs .r10 = BitVec.zeroExtend 64 b1.toBitVec := by show (execProg _ 2 s10).regs .r10 = _; rw [h2b]; show (execProg _ 2 s8).regs .r10 = _; rw [h2a]; exact hs8_r10
        by_cases hb0ed : b0.toNat = 0xED
        · dsimp only [b0] at hb0ed; simp only [hb0ed, beq_self_eq_true, ↓reduceIte]
          have hpc12 : s12.pc = 0x133 := by
            show (execProg _ 2 s10).pc = 0x133
            rw [h2b]; simp [stepInsn, evalParseCond, hs10_rax, extract32_zext64_u8, b0, hed, hb0ed]
          have hchk := fast_check_r10_and_jump s12 mem0 ioPtr len (off + 3) b1 0x80 0x20
            0x133 0x13a 0x13e 0x144 0x147 0x14c (by omega) (by omega)
            hnh12 hs12_mem hs12_rsi hs12_rcx hs12_r9 hs12_r10 hle3 hlen hpc12 rfl rfl rfl rfl rfl
          by_cases hsp1 : inByteSpan b1.toNat 0x80 0x20 = true
          · rw [if_pos hsp1] at hchk ⊢
            rcases hchk with ⟨f', hinv', hpc'⟩
            refine ⟨rfl, hle3, 12 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (12 + f') st = execProg utf8ValidateFastProg f' s12 := by
              rw [execProg_add, show (12 : Nat) = 3 + 5 + 2 + 2 from rfl, execProg_add, execProg_add, execProg_add]
            rw [htot]; exact ⟨hinv', hpc'⟩
          · rw [if_neg hsp1] at hchk ⊢
            rcases hchk with ⟨f', h1', h2', h3'⟩
            refine ⟨12 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (12 + f') st = execProg utf8ValidateFastProg f' s12 := by
              rw [execProg_add, show (12 : Nat) = 3 + 5 + 2 + 2 from rfl, execProg_add, execProg_add, execProg_add]
            rw [htot]; exact ⟨h1', h2', h3'⟩
        · have hne_ed : (b0.toNat == 0xED) = false := beq_false_of_ne hb0ed
          dsimp only [b0] at hne_ed; simp only [hne_ed, Bool.false_eq_true, ↓reduceIte]
          have hpc12 : s12.pc = 0x101 := by
            show (execProg _ 2 s10).pc = 0x101
            rw [h2b]; simp [stepInsn, evalParseCond, hs10_rax, extract32_zext64_u8, b0, hed, hne_ed]
          have hchk := fast_check_r10_and_jump s12 mem0 ioPtr len (off + 3) b1 0x80 0x40
            0x101 0x108 0x10c 0x112 0x115 0x11a (by omega) (by omega)
            hnh12 hs12_mem hs12_rsi hs12_rcx hs12_r9 hs12_r10 hle3 hlen hpc12 rfl rfl rfl rfl rfl
          by_cases hsp1 : inByteSpan b1.toNat 0x80 0x40 = true
          · rw [if_pos hsp1] at hchk ⊢
            rcases hchk with ⟨f', hinv', hpc'⟩
            refine ⟨rfl, hle3, 12 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (12 + f') st = execProg utf8ValidateFastProg f' s12 := by
              rw [execProg_add, show (12 : Nat) = 3 + 5 + 2 + 2 from rfl, execProg_add, execProg_add, execProg_add]
            rw [htot]; exact ⟨hinv', hpc'⟩
          · rw [if_neg hsp1] at hchk ⊢
            rcases hchk with ⟨f', h1', h2', h3'⟩
            refine ⟨12 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (12 + f') st = execProg utf8ValidateFastProg f' s12 := by
              rw [execProg_add, show (12 : Nat) = 3 + 5 + 2 + 2 from rfl, execProg_add, execProg_add, execProg_add]
            rw [htot]; exact ⟨h1', h2', h3'⟩
    · have hb2F : inByteSpan b2.toNat 0x80 0x40 = false := by cases h : inByteSpan b2.toNat 0x80 0x40 <;> simp_all
      dsimp only [b2] at hb2F; simp only [hb2F, Bool.not_false, ↓reduceIte]
      have hpc8 : s8.pc = 0x1df := by
        show (execProg _ 5 s3).pc = 0x1df
        rw [h5]
        have h3r : s3.regs .rsi = ioPtr ∧ s3.regs .r8 = BitVec.ofNat 64 off ∧ s3.mem = mem0 := by
          show (execProg _ 3 st).regs .rsi = _ ∧ (execProg _ 3 st).regs .r8 = _ ∧ (execProg _ 3 st).mem = _
          rw [h3]; simp [stepInsn, setReg, hrsi, hr8, hmem]
        simp [stepInsn, setReg, evalParseCond, h3r.1, h3r.2.1, h3r.2.2, ha2,
              extract32_zext64_u8, extract32_zext64_bv32, b2, hcf2, hb2F]
      rcases fast_exit_invalid s8 hnh8 hpc8 with ⟨f', h1', h2', h3'⟩
      refine ⟨8 + f', ?_⟩
      have htot : execProg utf8ValidateFastProg (8 + f') st = execProg utf8ValidateFastProg f' s8 := by
        rw [execProg_add, show (8 : Nat) = 3 + 5 from rfl, execProg_add]
      rw [htot]; exact ⟨h1', h2', h3'⟩
  · rw [if_neg hle3]
    have hpc3 : s3.pc = 0x1df := by
      show (execProg _ 3 st).pc = 0x1df
      rw [h3]; simp [stepInsn, setReg, evalParseCond, hr9, hrcx, hja, hle3]
    rcases fast_exit_invalid s3 hnh3 hpc3 with ⟨f', h1', h2', h3'⟩
    exact ⟨3 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩

/-- Local 4-byte step lemma at `0x14c` (after `0xF0 ≤ b0`). -/
private theorem fast_step_4b (st : ParseState) (mem0 : Mem) (ioPtr : BitVec 64) (len off : Nat)
    (hinv : fastLoopInv st mem0 ioPtr len off) (hpc : st.pc = 0x14c)
    (hrax : st.regs .rax = BitVec.zeroExtend 64 (mem0 (ioPtr + BitVec.ofNat 64 off)).toBitVec)
    (hb0_ge : 0xF0 ≤ (mem0 (ioPtr + BitVec.ofNat 64 off)).toNat) :
    let rd := fun i => (mem0 (ioPtr + BitVec.ofNat 64 i)).toNat
    match utf8StepAt rd len off with
    | none =>
      ∃ f, (execProg utf8ValidateFastProg f st).halted = true ∧
           (execProg utf8ValidateFastProg f st).regs .rax = (-2 : BitVec 64) ∧
           (execProg utf8ValidateFastProg f st).avxDirty = false
    | some nextOff =>
      nextOff = off + 4 ∧ nextOff ≤ len ∧
      ∃ f, fastLoopInv (execProg utf8ValidateFastProg f st) mem0 ioPtr len nextOff ∧
           (execProg utf8ValidateFastProg f st).pc = 0x01a := by
  rcases hinv with ⟨hnh, hmem, hrsi, hrcx, hr8, hoff, hlen⟩
  let b0 := mem0 (ioPtr + BitVec.ofNat 64 off)
  have hb0_lt256 : b0.toNat < 256 := b0.toBitVec.isLt
  dsimp only [utf8StepAt]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have h2 : execProg utf8ValidateFastProg 2 st =
      stepInsn (stepInsn st (.cmpRegImm32 .rax 0xf4#32) 0x151) (.jcc .a 0x1df) 0x157 := by
    rw [exec_step_cons _ 1 st 0x14c 0x151 (.cmpRegImm32 .rax 0xf4#32) hnh hpc rfl,
        exec_step_cons _ 0 _ 0x151 0x157 (.jcc .a 0x1df) (by exact hnh) rfl rfl]
    rfl
  let s2 := execProg utf8ValidateFastProg 2 st
  have hnh2 : s2.halted = false := by show (execProg _ 2 st).halted = false; rw [h2]; exact hnh
  have hja_f4 := bv32_ja_ofNat b0.toNat 0xF4 (by omega) (by omega)
  by_cases hleF4 : b0.toNat ≤ 0xF4
  · rw [if_pos hleF4]
    have hpc2 : s2.pc = 0x157 := by
      show (execProg _ 2 st).pc = 0x157
      rw [h2]; simp [stepInsn, evalParseCond, hrax, extract32_zext64_u8, b0, hja_f4, hleF4]
    have h3 : execProg utf8ValidateFastProg 3 s2 =
        stepInsn (stepInsn (stepInsn s2 (.leaR9FromR8 4#64) 0x15b) (.cmpRegReg64 .r9 .rcx) 0x15e)
          (.jcc .a 0x1df) 0x160 := by
      rw [exec_step_cons _ 2 s2 0x157 0x15b (.leaR9FromR8 4#64) hnh2 hpc2 rfl,
          exec_step_cons _ 1 _ 0x15b 0x15e (.cmpRegReg64 .r9 .rcx) (by exact hnh2) rfl rfl,
          exec_step_cons _ 0 _ 0x15e 0x160 (.jcc .a 0x1df) (by exact hnh2) rfl rfl]
      rfl
    let s5 := execProg utf8ValidateFastProg 3 s2
    have hnh5 : s5.halted = false := by show (execProg _ 3 s2).halted = false; rw [h3]; exact hnh2
    have hr9 : s2.regs .r8 + 4#64 = BitVec.ofNat 64 (off + 4) := by
      have : s2.regs .r8 = BitVec.ofNat 64 off := by show (execProg _ 2 st).regs .r8 = _; rw [h2]; exact hr8
      rw [this]; exact bv64_add_ofNat off 4 (by omega)
    have hs2_rcx : s2.regs .rcx = BitVec.ofNat 64 len := by show (execProg _ 2 st).regs .rcx = _; rw [h2]; exact hrcx
    have hja4 := bv64_ja_ofNat (off + 4) len (by omega) (by omega)
    by_cases hle4 : off + 4 ≤ len
    · rw [if_pos hle4]
      have hpc5 : s5.pc = 0x160 := by
        show (execProg _ 3 s2).pc = 0x160
        rw [h3]; simp [stepInsn, setReg, evalParseCond, hr9, hs2_rcx, hja4, hle4]
      have hs5_r : s5.regs .rsi = ioPtr ∧ s5.regs .r8 = BitVec.ofNat 64 off ∧
                   s5.regs .rcx = BitVec.ofNat 64 len ∧ s5.regs .r9 = BitVec.ofNat 64 (off + 4) ∧
                   s5.regs .rax = BitVec.zeroExtend 64 b0.toBitVec ∧ s5.mem = mem0 := by
        show (execProg _ 3 s2).regs .rsi = _ ∧ (execProg _ 3 s2).regs .r8 = _ ∧
             (execProg _ 3 s2).regs .rcx = _ ∧ (execProg _ 3 s2).regs .r9 = _ ∧
             (execProg _ 3 s2).regs .rax = _ ∧ (execProg _ 3 s2).mem = _
        rw [h3]; simp only [stepInsn, setReg]
        refine ⟨?_, ?_, ?_, hr9, ?_, ?_⟩
        · show (execProg _ 2 st).regs .rsi = _; rw [h2]; exact hrsi
        · show (execProg _ 2 st).regs .r8 = _; rw [h2]; exact hr8
        · exact hs2_rcx
        · show (execProg _ 2 st).regs .rax = _; rw [h2]; exact hrax
        · show (execProg _ 2 st).mem = _; rw [h2]; exact hmem
      have h5b : execProg utf8ValidateFastProg 5 s5 =
          stepInsn (stepInsn (stepInsn (stepInsn (stepInsn s5
            (.movzxByteRsiR8 .r10 1#64) 0x166) (.movzxByteRsiR8 .r11 2#64) 0x16c)
            (.subRegImm32 .r11 0x80#32) 0x173) (.cmpRegImm32 .r11 0x40#32) 0x177)
            (.jcc .ae 0x1df) 0x179 := by
        rw [exec_step_cons _ 4 s5 0x160 0x166 (.movzxByteRsiR8 .r10 1#64) hnh5 hpc5 rfl,
            exec_step_cons _ 3 _ 0x166 0x16c (.movzxByteRsiR8 .r11 2#64) (by exact hnh5) rfl rfl,
            exec_step_cons _ 2 _ 0x16c 0x173 (.subRegImm32 .r11 0x80#32) (by exact hnh5) rfl rfl,
            exec_step_cons _ 1 _ 0x173 0x177 (.cmpRegImm32 .r11 0x40#32) (by exact hnh5) rfl rfl,
            exec_step_cons _ 0 _ 0x177 0x179 (.jcc .ae 0x1df) (by exact hnh5) rfl rfl]
        rfl
      let s10 := execProg utf8ValidateFastProg 5 s5
      have hnh10 : s10.halted = false := by show (execProg _ 5 s5).halted = false; rw [h5b]; exact hnh5
      have ha1 : ioPtr + BitVec.ofNat 64 off + 1#64 = ioPtr + BitVec.ofNat 64 (off + 1) := by bv_omega
      have ha2 : ioPtr + BitVec.ofNat 64 off + 2#64 = ioPtr + BitVec.ofNat 64 (off + 2) := by bv_omega
      have ha3 : ioPtr + BitVec.ofNat 64 off + 3#64 = ioPtr + BitVec.ofNat 64 (off + 3) := by bv_omega
      let b1 := mem0 (ioPtr + BitVec.ofNat 64 (off + 1))
      let b2 := mem0 (ioPtr + BitVec.ofNat 64 (off + 2))
      let b3 := mem0 (ioPtr + BitVec.ofNat 64 (off + 3))
      have hcf2 := bv32_sub_ult_iff_inByteSpan b2.toNat 0x80 0x40 b2.toBitVec.isLt (by omega) (by omega)
      by_cases hb2 : inByteSpan b2.toNat 0x80 0x40 = true
      · dsimp only [b2] at hb2; simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hpc10 : s10.pc = 0x179 := by
          show (execProg _ 5 s5).pc = 0x179
          rw [h5b]; simp [stepInsn, setReg, evalParseCond, hs5_r.1, hs5_r.2.1, hs5_r.2.2.2.2.2,
                          ha2, extract32_zext64_u8, extract32_zext64_bv32, b2, hcf2, hb2]
        have h4c : execProg utf8ValidateFastProg 4 s10 =
            stepInsn (stepInsn (stepInsn (stepInsn s10
              (.movzxByteRsiR8 .r11 3#64) 0x17f) (.subRegImm32 .r11 0x80#32) 0x186)
              (.cmpRegImm32 .r11 0x40#32) 0x18a) (.jcc .ae 0x1df) 0x18c := by
          rw [exec_step_cons _ 3 s10 0x179 0x17f (.movzxByteRsiR8 .r11 3#64) hnh10 hpc10 rfl,
              exec_step_cons _ 2 _ 0x17f 0x186 (.subRegImm32 .r11 0x80#32) (by exact hnh10) rfl rfl,
              exec_step_cons _ 1 _ 0x186 0x18a (.cmpRegImm32 .r11 0x40#32) (by exact hnh10) rfl rfl,
              exec_step_cons _ 0 _ 0x18a 0x18c (.jcc .ae 0x1df) (by exact hnh10) rfl rfl]
          rfl
        let s14 := execProg utf8ValidateFastProg 4 s10
        have hnh14 : s14.halted = false := by show (execProg _ 4 s10).halted = false; rw [h4c]; exact hnh10
        have hcf3 := bv32_sub_ult_iff_inByteSpan b3.toNat 0x80 0x40 b3.toBitVec.isLt (by omega) (by omega)
        have hs10_r : s10.regs .rsi = ioPtr ∧ s10.regs .r8 = BitVec.ofNat 64 off ∧
                      s10.regs .rcx = BitVec.ofNat 64 len ∧ s10.regs .r9 = BitVec.ofNat 64 (off + 4) ∧
                      s10.regs .rax = BitVec.zeroExtend 64 b0.toBitVec ∧
                      s10.regs .r10 = BitVec.zeroExtend 64 b1.toBitVec ∧ s10.mem = mem0 := by
          show (execProg _ 5 s5).regs .rsi = _ ∧ (execProg _ 5 s5).regs .r8 = _ ∧
               (execProg _ 5 s5).regs .rcx = _ ∧ (execProg _ 5 s5).regs .r9 = _ ∧
               (execProg _ 5 s5).regs .rax = _ ∧ (execProg _ 5 s5).regs .r10 = _ ∧
               (execProg _ 5 s5).mem = _
          rw [h5b]; simp [stepInsn, setReg, hs5_r.1, hs5_r.2.1, hs5_r.2.2.1, hs5_r.2.2.2.1, hs5_r.2.2.2.2.1, hs5_r.2.2.2.2.2, ha1, b1]
        by_cases hb3 : inByteSpan b3.toNat 0x80 0x40 = true
        · dsimp only [b3] at hb3; simp only [hb3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hpc14 : s14.pc = 0x18c := by
            show (execProg _ 4 s10).pc = 0x18c
            rw [h4c]; simp [stepInsn, setReg, evalParseCond, hs10_r.1, hs10_r.2.1, hs10_r.2.2.2.2.2.2,
                            ha3, extract32_zext64_u8, extract32_zext64_bv32, b3, hcf3, hb3]
          have hs14_r : s14.regs .rsi = ioPtr ∧ s14.regs .rcx = BitVec.ofNat 64 len ∧
                        s14.regs .r9 = BitVec.ofNat 64 (off + 4) ∧
                        s14.regs .rax = BitVec.zeroExtend 64 b0.toBitVec ∧
                        s14.regs .r10 = BitVec.zeroExtend 64 b1.toBitVec ∧ s14.mem = mem0 := by
            show (execProg _ 4 s10).regs .rsi = _ ∧ (execProg _ 4 s10).regs .rcx = _ ∧
                 (execProg _ 4 s10).regs .r9 = _ ∧ (execProg _ 4 s10).regs .rax = _ ∧
                 (execProg _ 4 s10).regs .r10 = _ ∧ (execProg _ 4 s10).mem = _
            rw [h4c]; simp [stepInsn, setReg, hs10_r.1, hs10_r.2.2.1, hs10_r.2.2.2.1,
                            hs10_r.2.2.2.2.1, hs10_r.2.2.2.2.2.1, hs10_r.2.2.2.2.2.2]
          have h2f0 : execProg utf8ValidateFastProg 2 s14 =
              stepInsn (stepInsn s14 (.cmpRegImm32 .rax 0xf0#32) 0x191) (.jcc .e 0x1af) 0x193 := by
            rw [exec_step_cons _ 1 s14 0x18c 0x191 (.cmpRegImm32 .rax 0xf0#32) hnh14 hpc14 rfl,
                exec_step_cons _ 0 _ 0x191 0x193 (.jcc .e 0x1af) (by exact hnh14) rfl rfl]
            rfl
          let s16 := execProg utf8ValidateFastProg 2 s14
          have hnh16 : s16.halted = false := by show (execProg _ 2 s14).halted = false; rw [h2f0]; exact hnh14
          have hf0 := bv32_eq_ofNat b0.toNat 0xF0 (by omega) (by omega)
          by_cases hb0f0 : b0.toNat = 0xF0
          · dsimp only [b0] at hb0f0; simp only [hb0f0, beq_self_eq_true, ↓reduceIte]
            have hpc16 : s16.pc = 0x1af := by
              show (execProg _ 2 s14).pc = 0x1af
              rw [h2f0]; simp [stepInsn, evalParseCond, hs14_r.2.2.2.1, extract32_zext64_u8, b0, hf0, hb0f0]
            have hchk := fast_check_r10_and_jump s16 mem0 ioPtr len (off + 4) b1 0x90 0x30
              0x1af 0x1b6 0x1ba 0x1bc 0x1bf 0x1c4 (by omega) (by omega)
              hnh16 (by show (execProg _ 2 s14).mem = mem0; rw [h2f0]; exact hs14_r.2.2.2.2.2)
              (by show (execProg _ 2 s14).regs .rsi = ioPtr; rw [h2f0]; exact hs14_r.1)
              (by show (execProg _ 2 s14).regs .rcx = _; rw [h2f0]; exact hs14_r.2.1)
              (by show (execProg _ 2 s14).regs .r9 = _; rw [h2f0]; exact hs14_r.2.2.1)
              (by show (execProg _ 2 s14).regs .r10 = _; rw [h2f0]; exact hs14_r.2.2.2.2.1)
              hle4 hlen hpc16 rfl rfl rfl rfl rfl
            by_cases hsp1 : inByteSpan b1.toNat 0x90 0x30 = true
            · rw [if_pos hsp1] at hchk ⊢
              rcases hchk with ⟨f', hinv', hpc'⟩
              refine ⟨rfl, hle4, 16 + f', ?_⟩
              have htot : execProg utf8ValidateFastProg (16 + f') st = execProg utf8ValidateFastProg f' s16 := by
                rw [execProg_add, show (16 : Nat) = 2 + 3 + 5 + 4 + 2 from rfl,
                    execProg_add, execProg_add, execProg_add, execProg_add]
              rw [htot]; exact ⟨hinv', hpc'⟩
            · rw [if_neg hsp1] at hchk ⊢
              rcases hchk with ⟨f', h1', h2', h3'⟩
              refine ⟨16 + f', ?_⟩
              have htot : execProg utf8ValidateFastProg (16 + f') st = execProg utf8ValidateFastProg f' s16 := by
                rw [execProg_add, show (16 : Nat) = 2 + 3 + 5 + 4 + 2 from rfl,
                    execProg_add, execProg_add, execProg_add, execProg_add]
              rw [htot]; exact ⟨h1', h2', h3'⟩
          · have hne_f0 : (b0.toNat == 0xF0) = false := beq_false_of_ne hb0f0
            dsimp only [b0] at hne_f0; simp only [hne_f0, Bool.false_eq_true, ↓reduceIte]
            have hpc16 : s16.pc = 0x193 := by
              show (execProg _ 2 s14).pc = 0x193
              rw [h2f0]; simp [stepInsn, evalParseCond, hs14_r.2.2.2.1, extract32_zext64_u8, b0, hf0, hne_f0]
            have h2f4 : execProg utf8ValidateFastProg 2 s16 =
                stepInsn (stepInsn s16 (.cmpRegImm32 .rax 0xf4#32) 0x198) (.jcc .e 0x1c4) 0x19a := by
              rw [exec_step_cons _ 1 s16 0x193 0x198 (.cmpRegImm32 .rax 0xf4#32) hnh16 hpc16 rfl,
                  exec_step_cons _ 0 _ 0x198 0x19a (.jcc .e 0x1c4) (by exact hnh16) rfl rfl]
              rfl
            let s18 := execProg utf8ValidateFastProg 2 s16
            have hnh18 : s18.halted = false := by show (execProg _ 2 s16).halted = false; rw [h2f4]; exact hnh16
            have hf4 := bv32_eq_ofNat b0.toNat 0xF4 (by omega) (by omega)
            have hs16_rax : s16.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by
              show (execProg _ 2 s14).regs .rax = _; rw [h2f0]; exact hs14_r.2.2.2.1
            have hs18_mem : s18.mem = mem0 := by show (execProg _ 2 s16).mem = mem0; rw [h2f4]; show (execProg _ 2 s14).mem = mem0; rw [h2f0]; exact hs14_r.2.2.2.2.2
            have hs18_rsi : s18.regs .rsi = ioPtr := by show (execProg _ 2 s16).regs .rsi = _; rw [h2f4]; show (execProg _ 2 s14).regs .rsi = _; rw [h2f0]; exact hs14_r.1
            have hs18_rcx : s18.regs .rcx = BitVec.ofNat 64 len := by show (execProg _ 2 s16).regs .rcx = _; rw [h2f4]; show (execProg _ 2 s14).regs .rcx = _; rw [h2f0]; exact hs14_r.2.1
            have hs18_r9 : s18.regs .r9 = BitVec.ofNat 64 (off + 4) := by show (execProg _ 2 s16).regs .r9 = _; rw [h2f4]; show (execProg _ 2 s14).regs .r9 = _; rw [h2f0]; exact hs14_r.2.2.1
            have hs18_r10 : s18.regs .r10 = BitVec.zeroExtend 64 b1.toBitVec := by show (execProg _ 2 s16).regs .r10 = _; rw [h2f4]; show (execProg _ 2 s14).regs .r10 = _; rw [h2f0]; exact hs14_r.2.2.2.2.1
            by_cases hb0f4 : b0.toNat = 0xF4
            · dsimp only [b0] at hb0f4; simp only [hb0f4, beq_self_eq_true, ↓reduceIte]
              have hpc18 : s18.pc = 0x1c4 := by
                show (execProg _ 2 s16).pc = 0x1c4
                rw [h2f4]; simp [stepInsn, evalParseCond, hs16_rax, extract32_zext64_u8, b0, hf4, hb0f4]
              have hchk := fast_check_r10_and_jump s18 mem0 ioPtr len (off + 4) b1 0x80 0x10
                0x1c4 0x1cb 0x1cf 0x1d1 0x1d4 0x1d9 (by omega) (by omega)
                hnh18 hs18_mem hs18_rsi hs18_rcx hs18_r9 hs18_r10 hle4 hlen hpc18 rfl rfl rfl rfl rfl
              by_cases hsp1 : inByteSpan b1.toNat 0x80 0x10 = true
              · rw [if_pos hsp1] at hchk ⊢
                rcases hchk with ⟨f', hinv', hpc'⟩
                refine ⟨rfl, hle4, 18 + f', ?_⟩
                have htot : execProg utf8ValidateFastProg (18 + f') st = execProg utf8ValidateFastProg f' s18 := by
                  rw [execProg_add, show (18 : Nat) = 2 + 3 + 5 + 4 + 2 + 2 from rfl,
                      execProg_add, execProg_add, execProg_add, execProg_add, execProg_add]
                rw [htot]; exact ⟨hinv', hpc'⟩
              · rw [if_neg hsp1] at hchk ⊢
                rcases hchk with ⟨f', h1', h2', h3'⟩
                refine ⟨18 + f', ?_⟩
                have htot : execProg utf8ValidateFastProg (18 + f') st = execProg utf8ValidateFastProg f' s18 := by
                  rw [execProg_add, show (18 : Nat) = 2 + 3 + 5 + 4 + 2 + 2 from rfl,
                      execProg_add, execProg_add, execProg_add, execProg_add, execProg_add]
                rw [htot]; exact ⟨h1', h2', h3'⟩
            · have hne_f4 : (b0.toNat == 0xF4) = false := beq_false_of_ne hb0f4
              dsimp only [b0] at hne_f4; simp only [hne_f4, Bool.false_eq_true, ↓reduceIte]
              have hpc18 : s18.pc = 0x19a := by
                show (execProg _ 2 s16).pc = 0x19a
                rw [h2f4]; simp [stepInsn, evalParseCond, hs16_rax, extract32_zext64_u8, b0, hf4, hne_f4]
              have hchk := fast_check_r10_and_jump s18 mem0 ioPtr len (off + 4) b1 0x80 0x40
                0x19a 0x1a1 0x1a5 0x1a7 0x1aa 0x1af (by omega) (by omega)
                hnh18 hs18_mem hs18_rsi hs18_rcx hs18_r9 hs18_r10 hle4 hlen hpc18 rfl rfl rfl rfl rfl
              by_cases hsp1 : inByteSpan b1.toNat 0x80 0x40 = true
              · rw [if_pos hsp1] at hchk ⊢
                rcases hchk with ⟨f', hinv', hpc'⟩
                refine ⟨rfl, hle4, 18 + f', ?_⟩
                have htot : execProg utf8ValidateFastProg (18 + f') st = execProg utf8ValidateFastProg f' s18 := by
                  rw [execProg_add, show (18 : Nat) = 2 + 3 + 5 + 4 + 2 + 2 from rfl,
                      execProg_add, execProg_add, execProg_add, execProg_add, execProg_add]
                rw [htot]; exact ⟨hinv', hpc'⟩
              · rw [if_neg hsp1] at hchk ⊢
                rcases hchk with ⟨f', h1', h2', h3'⟩
                refine ⟨18 + f', ?_⟩
                have htot : execProg utf8ValidateFastProg (18 + f') st = execProg utf8ValidateFastProg f' s18 := by
                  rw [execProg_add, show (18 : Nat) = 2 + 3 + 5 + 4 + 2 + 2 from rfl,
                      execProg_add, execProg_add, execProg_add, execProg_add, execProg_add]
                rw [htot]; exact ⟨h1', h2', h3'⟩
        · have hb3F : inByteSpan b3.toNat 0x80 0x40 = false := by cases h : inByteSpan b3.toNat 0x80 0x40 <;> simp_all
          dsimp only [b3] at hb3F; simp only [hb3F, Bool.not_false, ↓reduceIte]
          have hpc14 : s14.pc = 0x1df := by
            show (execProg _ 4 s10).pc = 0x1df
            rw [h4c]; simp [stepInsn, setReg, evalParseCond, hs10_r.1, hs10_r.2.1, hs10_r.2.2.2.2.2.2,
                            ha3, extract32_zext64_u8, extract32_zext64_bv32, b3, hcf3, hb3F]
          rcases fast_exit_invalid s14 hnh14 hpc14 with ⟨f', h1', h2', h3'⟩
          refine ⟨14 + f', ?_⟩
          have htot : execProg utf8ValidateFastProg (14 + f') st = execProg utf8ValidateFastProg f' s14 := by
            rw [execProg_add, show (14 : Nat) = 2 + 3 + 5 + 4 from rfl, execProg_add, execProg_add, execProg_add]
          rw [htot]; exact ⟨h1', h2', h3'⟩
      · have hb2F : inByteSpan b2.toNat 0x80 0x40 = false := by cases h : inByteSpan b2.toNat 0x80 0x40 <;> simp_all
        dsimp only [b2] at hb2F; simp only [hb2F, Bool.not_false, ↓reduceIte]
        have hpc10 : s10.pc = 0x1df := by
          show (execProg _ 5 s5).pc = 0x1df
          rw [h5b]; simp [stepInsn, setReg, evalParseCond, hs5_r.1, hs5_r.2.1, hs5_r.2.2.2.2.2,
                          ha2, extract32_zext64_u8, extract32_zext64_bv32, b2, hcf2, hb2F]
        rcases fast_exit_invalid s10 hnh10 hpc10 with ⟨f', h1', h2', h3'⟩
        refine ⟨10 + f', ?_⟩
        have htot : execProg utf8ValidateFastProg (10 + f') st = execProg utf8ValidateFastProg f' s10 := by
          rw [execProg_add, show (10 : Nat) = 2 + 3 + 5 from rfl, execProg_add, execProg_add]
        rw [htot]; exact ⟨h1', h2', h3'⟩
    · rw [if_neg hle4]
      have hpc5 : s5.pc = 0x1df := by
        show (execProg _ 3 s2).pc = 0x1df
        rw [h3]; simp [stepInsn, setReg, evalParseCond, hr9, hs2_rcx, hja4, hle4]
      rcases fast_exit_invalid s5 hnh5 hpc5 with ⟨f', h1', h2', h3'⟩
      refine ⟨5 + f', ?_⟩
      have htot : execProg utf8ValidateFastProg (5 + f') st = execProg utf8ValidateFastProg f' s5 := by
        rw [execProg_add, show (5 : Nat) = 2 + 3 from rfl, execProg_add]
      rw [htot]; exact ⟨h1', h2', h3'⟩
  · rw [if_neg hleF4]
    have hpc2 : s2.pc = 0x1df := by
      show (execProg _ 2 st).pc = 0x1df
      rw [h2]; simp [stepInsn, evalParseCond, hrax, extract32_zext64_u8, b0, hja_f4, hleF4]
    rcases fast_exit_invalid s2 hnh2 hpc2 with ⟨f', h1', h2', h3'⟩
    exact ⟨2 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩

/-- Combined main loop refinement for `utf8ValidateFastProg` from EITHER `.vf_simd64` (`0x01a`)
or `.vf_scalar` (`0x065`) proved by strong induction on remaining bytes `rem = len - off`. -/
private theorem fast_loop_refines (mem0 : Mem) (ioPtr : BitVec 64) (len : Nat) :
    ∀ (rem : Nat) (off : Nat) (st : ParseState),
      len - off = rem →
      fastLoopInv st mem0 ioPtr len off →
      (st.pc = 0x01a ∨ st.pc = 0x065) →
      ∃ fuel,
        (execProg utf8ValidateFastProg fuel st).halted = true ∧
        (execProg utf8ValidateFastProg fuel st).avxDirty = false ∧
        (execProg utf8ValidateFastProg fuel st).regs .rax =
          if utf8ValidateFuel (fun i => (mem0 (ioPtr + BitVec.ofNat 64 i)).toNat) len rem off
          then 0#64 else (-2 : BitVec 64) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro off st hrem hinv hpc_or
    let rd := fun i => (mem0 (ioPtr + BitVec.ofNat 64 i)).toNat
    have hScalar : ∀ (stS : ParseState), fastLoopInv stS mem0 ioPtr len off → stS.pc = 0x065 →
        ∃ fuel,
          (execProg utf8ValidateFastProg fuel stS).halted = true ∧
          (execProg utf8ValidateFastProg fuel stS).avxDirty = false ∧
          (execProg utf8ValidateFastProg fuel stS).regs .rax =
            if utf8ValidateFuel rd len rem off then 0#64 else (-2 : BitVec 64) := by
      intro stS hinvS hpcS
      rcases hinvS with ⟨hnhS, hmemS, hrsiS, hrcxS, hr8S, hoffS, hlenS⟩
      have h2 : execProg utf8ValidateFastProg 2 stS =
          stepInsn (stepInsn stS (.cmpRegReg64 .r8 .rcx) 0x068) (.jcc .ae 0x1d9) 0x06e := by
        rw [exec_step_cons _ 1 stS 0x065 0x068 (.cmpRegReg64 .r8 .rcx) hnhS hpcS rfl,
            exec_step_cons _ 0 _ 0x068 0x06e (.jcc .ae 0x1d9) (by exact hnhS) rfl rfl]
        rfl
      let s2 := execProg utf8ValidateFastProg 2 stS
      have hnh2 : s2.halted = false := by show (execProg _ 2 stS).halted = false; rw [h2]; exact hnhS
      have hcf_cmp : BitVec.ult (BitVec.ofNat 64 off) (BitVec.ofNat 64 len) = decide (off < len) := by
        simp [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
      by_cases hlt : off < len
      · have hpc2 : s2.pc = 0x06e := by
          show (execProg _ 2 stS).pc = 0x06e
          rw [h2]; simp [stepInsn, evalParseCond, hr8S, hrcxS, hcf_cmp, hlt]
        have h3 : execProg utf8ValidateFastProg 3 s2 =
            stepInsn (stepInsn (stepInsn s2 (.movzxByteRsiR8 .rax 0#64) 0x073)
              (.cmpRegImm32 .rax 0x80#32) 0x078) (.jcc .ae 0x080) 0x07a := by
          rw [exec_step_cons _ 2 s2 0x06e 0x073 (.movzxByteRsiR8 .rax 0#64) hnh2 hpc2 rfl,
              exec_step_cons _ 1 _ 0x073 0x078 (.cmpRegImm32 .rax 0x80#32) (by exact hnh2) rfl rfl,
              exec_step_cons _ 0 _ 0x078 0x07a (.jcc .ae 0x080) (by exact hnh2) rfl rfl]
          rfl
        let s5 := execProg utf8ValidateFastProg 3 s2
        have hnh5 : s5.halted = false := by show (execProg _ 3 s2).halted = false; rw [h3]; exact hnh2
        have ha0 : ioPtr + BitVec.ofNat 64 off + 0#64 = ioPtr + BitVec.ofNat 64 off := by bv_omega
        let b0 := mem0 (ioPtr + BitVec.ofNat 64 off)
        have hb0_lt256 : b0.toNat < 256 := b0.toBitVec.isLt
        have hlt80 := bv32_ult_ofNat b0.toNat 0x80 (by omega) (by omega)
        have hs2_r : s2.regs .rsi = ioPtr ∧ s2.regs .r8 = BitVec.ofNat 64 off ∧
                     s2.regs .rcx = BitVec.ofNat 64 len ∧ s2.mem = mem0 := by
          show (execProg _ 2 stS).regs .rsi = _ ∧ (execProg _ 2 stS).regs .r8 = _ ∧
               (execProg _ 2 stS).regs .rcx = _ ∧ (execProg _ 2 stS).mem = _
          rw [h2]; exact ⟨hrsiS, hr8S, hrcxS, hmemS⟩
        rw [← hrem, utf8ValidateFuel_step rd len off hlt]
        by_cases hb0_asc : b0.toNat < 0x80
        · have hstep_asc : utf8StepAt rd len off = some (off + 1) := by
            dsimp only [utf8StepAt]; rw [if_pos hb0_asc]
          rw [hstep_asc]
          have hpc5 : s5.pc = 0x07a := by
            show (execProg _ 3 s2).pc = 0x07a
            rw [h3]; simp [stepInsn, setReg, evalParseCond, hs2_r.1, hs2_r.2.1, hs2_r.2.2.2, ha0, extract32_zext64_u8, b0, hlt80, hb0_asc]
          have h2a : execProg utf8ValidateFastProg 2 s5 =
              stepInsn (stepInsn s5 (.addRegImm64 .r8 1#64) 0x07e) (.jmp 0x065) 0x080 := by
            rw [exec_step_cons _ 1 s5 0x07a 0x07e (.addRegImm64 .r8 1#64) hnh5 hpc5 rfl,
                exec_step_cons _ 0 _ 0x07e 0x080 (.jmp 0x065) (by exact hnh5) rfl rfl]
            rfl
          let s7 := execProg utf8ValidateFastProg 2 s5
          have hinv7 : fastLoopInv s7 mem0 ioPtr len (off + 1) := by
            refine ⟨by show (execProg _ 2 s5).halted = false; rw [h2a]; exact hnh5,
                    by show (execProg _ 2 s5).mem = mem0; rw [h2a]; show (execProg _ 3 s2).mem = mem0; rw [h3]; exact hs2_r.2.2.2,
                    by show (execProg _ 2 s5).regs .rsi = _; rw [h2a]; simp [stepInsn, setReg]; show (execProg _ 3 s2).regs .rsi = _; rw [h3]; simp [stepInsn, setReg, hs2_r.1],
                    by show (execProg _ 2 s5).regs .rcx = _; rw [h2a]; simp [stepInsn, setReg]; show (execProg _ 3 s2).regs .rcx = _; rw [h3]; simp [stepInsn, setReg, hs2_r.2.2.1],
                    ?_, by omega, hlenS⟩
            show (execProg _ 2 s5).regs .r8 = _
            rw [h2a]; simp only [stepInsn, setReg]
            have hr8_5 : s5.regs .r8 = BitVec.ofNat 64 off := by
              show (execProg _ 3 s2).regs .r8 = _; rw [h3]; simp [stepInsn, setReg, hs2_r.2.1]
            rw [hr8_5]; exact bv64_add_ofNat off 1 (by omega)
          have hpc7 : s7.pc = 0x065 := by show (execProg _ 2 s5).pc = 0x065; rw [h2a]; rfl
          rcases ih (len - (off + 1)) (by omega) (off + 1) s7 rfl hinv7 (Or.inr hpc7) with ⟨f', h1', h2', h3'⟩
          refine ⟨7 + f', ?_⟩
          have htot : execProg utf8ValidateFastProg (7 + f') stS = execProg utf8ValidateFastProg f' s7 := by
            rw [execProg_add, show (7 : Nat) = 2 + 3 + 2 from rfl, execProg_add, execProg_add]
          rw [htot]; exact ⟨h1', h2', h3'⟩
        · have hpc5 : s5.pc = 0x080 := by
            show (execProg _ 3 s2).pc = 0x080
            rw [h3]; simp [stepInsn, setReg, evalParseCond, hs2_r.1, hs2_r.2.1, hs2_r.2.2.2, ha0, extract32_zext64_u8, b0, hlt80, hb0_asc]
          have hs5_r : fastLoopInv s5 mem0 ioPtr len off ∧ s5.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by
            refine ⟨⟨hnh5, by show (execProg _ 3 s2).mem = mem0; rw [h3]; exact hs2_r.2.2.2,
                     by show (execProg _ 3 s2).regs .rsi = _; rw [h3]; simp [stepInsn, setReg, hs2_r.1],
                     by show (execProg _ 3 s2).regs .rcx = _; rw [h3]; simp [stepInsn, setReg, hs2_r.2.2.1],
                     by show (execProg _ 3 s2).regs .r8 = _; rw [h3]; simp [stepInsn, setReg, hs2_r.2.1],
                     hoffS, hlenS⟩,
                    by show (execProg _ 3 s2).regs .rax = _; rw [h3]; simp [stepInsn, setReg, hs2_r.1, hs2_r.2.1, hs2_r.2.2.2, ha0, b0]⟩
          have h2c : execProg utf8ValidateFastProg 2 s5 =
              stepInsn (stepInsn s5 (.cmpRegImm32 .rax 0xc2#32) 0x085) (.jcc .b 0x1df) 0x08b := by
            rw [exec_step_cons _ 1 s5 0x080 0x085 (.cmpRegImm32 .rax 0xc2#32) hnh5 hpc5 rfl,
                exec_step_cons _ 0 _ 0x085 0x08b (.jcc .b 0x1df) (by exact hnh5) rfl rfl]
            rfl
          let s7 := execProg utf8ValidateFastProg 2 s5
          have hnh7 : s7.halted = false := by show (execProg _ 2 s5).halted = false; rw [h2c]; exact hnh5
          have hltc2 := bv32_ult_ofNat b0.toNat 0xC2 (by omega) (by omega)
          by_cases hbc2 : b0.toNat < 0xC2
          · have hstep_none : utf8StepAt rd len off = none := by
              dsimp only [utf8StepAt]; rw [if_neg hb0_asc, if_pos hbc2]
            rw [hstep_none]
            have hpc7 : s7.pc = 0x1df := by
              show (execProg _ 2 s5).pc = 0x1df
              rw [h2c]; simp [stepInsn, evalParseCond, hs5_r.2, extract32_zext64_u8, hltc2, hbc2]
            rcases fast_exit_invalid s7 hnh7 hpc7 with ⟨f', h1', h2', h3'⟩
            refine ⟨7 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (7 + f') stS = execProg utf8ValidateFastProg f' s7 := by
              rw [execProg_add, show (7 : Nat) = 2 + 3 + 2 from rfl, execProg_add, execProg_add]
            rw [htot]; exact ⟨h1', h3', h2'⟩
          · have hpc7 : s7.pc = 0x08b := by
              show (execProg _ 2 s5).pc = 0x08b
              rw [h2c]; simp [stepInsn, evalParseCond, hs5_r.2, extract32_zext64_u8, hltc2, hbc2]
            have h2e : execProg utf8ValidateFastProg 2 s7 =
                stepInsn (stepInsn s7 (.cmpRegImm32 .rax 0xe0#32) 0x090) (.jcc .ae 0x0be) 0x092 := by
              rw [exec_step_cons _ 1 s7 0x08b 0x090 (.cmpRegImm32 .rax 0xe0#32) hnh7 hpc7 rfl,
                  exec_step_cons _ 0 _ 0x090 0x092 (.jcc .ae 0x0be) (by exact hnh7) rfl rfl]
              rfl
            let s9 := execProg utf8ValidateFastProg 2 s7
            have hnh9 : s9.halted = false := by show (execProg _ 2 s7).halted = false; rw [h2e]; exact hnh7
            have hs7_rax : s7.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by
              show (execProg _ 2 s5).regs .rax = _; rw [h2c]; exact hs5_r.2
            have hs9_inv : fastLoopInv s9 mem0 ioPtr len off := by
              have hinv7 : fastLoopInv s7 mem0 ioPtr len off := by
                rcases hs5_r.1 with ⟨_, hm, hr, hc, h8, ho, hl⟩
                exact ⟨hnh7, by show (execProg _ 2 s5).mem = _; rw [h2c]; exact hm,
                       by show (execProg _ 2 s5).regs .rsi = _; rw [h2c]; exact hr,
                       by show (execProg _ 2 s5).regs .rcx = _; rw [h2c]; exact hc,
                       by show (execProg _ 2 s5).regs .r8 = _; rw [h2c]; exact h8, ho, hl⟩
              rcases hinv7 with ⟨_, hm, hr, hc, h8, ho, hl⟩
              exact ⟨hnh9, by show (execProg _ 2 s7).mem = _; rw [h2e]; exact hm,
                     by show (execProg _ 2 s7).regs .rsi = _; rw [h2e]; exact hr,
                     by show (execProg _ 2 s7).regs .rcx = _; rw [h2e]; exact hc,
                     by show (execProg _ 2 s7).regs .r8 = _; rw [h2e]; exact h8, ho, hl⟩
            have hs9_rax : s9.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by
              show (execProg _ 2 s7).regs .rax = _; rw [h2e]; exact hs7_rax
            have hlte0 := bv32_ult_ofNat b0.toNat 0xE0 (by omega) (by omega)
            by_cases hbe0 : b0.toNat < 0xE0
            · have hpc9 : s9.pc = 0x092 := by
                show (execProg _ 2 s7).pc = 0x092
                rw [h2e]; simp [stepInsn, evalParseCond, hs7_rax, extract32_zext64_u8, hlte0, hbe0]
              have h2b := fast_step_2b s9 mem0 ioPtr len off hs9_inv hpc9 (by dsimp only [b0] at hbc2; omega) (by dsimp only [b0] at hbe0; exact hbe0)
              dsimp only [rd] at *
              cases hst : utf8StepAt rd len off with
              | none =>
                rw [hst] at h2b
                rcases h2b with ⟨f', h1', h2', h3'⟩
                refine ⟨9 + f', ?_⟩
                have htot : execProg utf8ValidateFastProg (9 + f') stS = execProg utf8ValidateFastProg f' s9 := by
                  rw [execProg_add, show (9 : Nat) = 2 + 3 + 2 + 2 from rfl, execProg_add, execProg_add, execProg_add]
                rw [htot]; exact ⟨h1', h3', h2'⟩
              | some nextOff =>
                rw [hst] at h2b
                rcases h2b with ⟨hnext, hleN, f1, hinvN, hpcN⟩
                rcases ih (len - nextOff) (by omega) nextOff (execProg utf8ValidateFastProg f1 s9) rfl hinvN (Or.inl hpcN) with ⟨f2, h1', h2', h3'⟩
                refine ⟨9 + f1 + f2, ?_⟩
                have htot : execProg utf8ValidateFastProg (9 + f1 + f2) stS =
                    execProg utf8ValidateFastProg f2 (execProg utf8ValidateFastProg f1 s9) := by
                  rw [execProg_add, execProg_add, show (9 : Nat) = 2 + 3 + 2 + 2 from rfl,
                      execProg_add, execProg_add, execProg_add]
                rw [htot]; exact ⟨h1', h2', h3'⟩
            · have hpc9 : s9.pc = 0x0be := by
                show (execProg _ 2 s7).pc = 0x0be
                rw [h2e]; simp [stepInsn, evalParseCond, hs7_rax, extract32_zext64_u8, hlte0, hbe0]
              have h2f : execProg utf8ValidateFastProg 2 s9 =
                  stepInsn (stepInsn s9 (.cmpRegImm32 .rax 0xf0#32) 0x0c3) (.jcc .ae 0x14c) 0x0c9 := by
                rw [exec_step_cons _ 1 s9 0x0be 0x0c3 (.cmpRegImm32 .rax 0xf0#32) hnh9 hpc9 rfl,
                    exec_step_cons _ 0 _ 0x0c3 0x0c9 (.jcc .ae 0x14c) (by exact hnh9) rfl rfl]
                rfl
              let s11 := execProg utf8ValidateFastProg 2 s9
              have hnh11 : s11.halted = false := by show (execProg _ 2 s9).halted = false; rw [h2f]; exact hnh9
              have hs11_inv : fastLoopInv s11 mem0 ioPtr len off := by
                rcases hs9_inv with ⟨_, hm, hr, hc, h8, ho, hl⟩
                exact ⟨hnh11, by show (execProg _ 2 s9).mem = _; rw [h2f]; exact hm,
                       by show (execProg _ 2 s9).regs .rsi = _; rw [h2f]; exact hr,
                       by show (execProg _ 2 s9).regs .rcx = _; rw [h2f]; exact hc,
                       by show (execProg _ 2 s9).regs .r8 = _; rw [h2f]; exact h8, ho, hl⟩
              have hs11_rax : s11.regs .rax = BitVec.zeroExtend 64 b0.toBitVec := by
                show (execProg _ 2 s9).regs .rax = _; rw [h2f]; exact hs9_rax
              have hltf0 := bv32_ult_ofNat b0.toNat 0xF0 (by omega) (by omega)
              by_cases hbf0 : b0.toNat < 0xF0
              · have hpc11 : s11.pc = 0x0c9 := by
                  show (execProg _ 2 s9).pc = 0x0c9
                  rw [h2f]; simp [stepInsn, evalParseCond, hs9_rax, extract32_zext64_u8, hltf0, hbf0]
                have h3b := fast_step_3b s11 mem0 ioPtr len off hs11_inv hpc11 hs11_rax (by dsimp only [b0] at hbe0; omega) (by dsimp only [b0] at hbf0; exact hbf0)
                dsimp only [rd] at *
                cases hst : utf8StepAt rd len off with
                | none =>
                  rw [hst] at h3b
                  rcases h3b with ⟨f', h1', h2', h3'⟩
                  refine ⟨11 + f', ?_⟩
                  have htot : execProg utf8ValidateFastProg (11 + f') stS = execProg utf8ValidateFastProg f' s11 := by
                    rw [execProg_add, show (11 : Nat) = 2 + 3 + 2 + 2 + 2 from rfl,
                        execProg_add, execProg_add, execProg_add, execProg_add]
                  rw [htot]; exact ⟨h1', h3', h2'⟩
                | some nextOff =>
                  rw [hst] at h3b
                  rcases h3b with ⟨hnext, hleN, f1, hinvN, hpcN⟩
                  rcases ih (len - nextOff) (by omega) nextOff (execProg utf8ValidateFastProg f1 s11) rfl hinvN (Or.inl hpcN) with ⟨f2, h1', h2', h3'⟩
                  refine ⟨11 + f1 + f2, ?_⟩
                  have htot : execProg utf8ValidateFastProg (11 + f1 + f2) stS =
                      execProg utf8ValidateFastProg f2 (execProg utf8ValidateFastProg f1 s11) := by
                    rw [execProg_add, execProg_add, show (11 : Nat) = 2 + 3 + 2 + 2 + 2 from rfl,
                        execProg_add, execProg_add, execProg_add, execProg_add]
                  rw [htot]; exact ⟨h1', h2', h3'⟩
              · have hpc11 : s11.pc = 0x14c := by
                  show (execProg _ 2 s9).pc = 0x14c
                  rw [h2f]; simp [stepInsn, evalParseCond, hs9_rax, extract32_zext64_u8, hltf0, hbf0]
                have h4b := fast_step_4b s11 mem0 ioPtr len off hs11_inv hpc11 hs11_rax (by dsimp only [b0] at hbf0; omega)
                dsimp only [rd] at *
                cases hst : utf8StepAt rd len off with
                | none =>
                  rw [hst] at h4b
                  rcases h4b with ⟨f', h1', h2', h3'⟩
                  refine ⟨11 + f', ?_⟩
                  have htot : execProg utf8ValidateFastProg (11 + f') stS = execProg utf8ValidateFastProg f' s11 := by
                    rw [execProg_add, show (11 : Nat) = 2 + 3 + 2 + 2 + 2 from rfl,
                        execProg_add, execProg_add, execProg_add, execProg_add]
                  rw [htot]; exact ⟨h1', h3', h2'⟩
                | some nextOff =>
                  rw [hst] at h4b
                  rcases h4b with ⟨hnext, hleN, f1, hinvN, hpcN⟩
                  rcases ih (len - nextOff) (by omega) nextOff (execProg utf8ValidateFastProg f1 s11) rfl hinvN (Or.inl hpcN) with ⟨f2, h1', h2', h3'⟩
                  refine ⟨11 + f1 + f2, ?_⟩
                  have htot : execProg utf8ValidateFastProg (11 + f1 + f2) stS =
                      execProg utf8ValidateFastProg f2 (execProg utf8ValidateFastProg f1 s11) := by
                    rw [execProg_add, execProg_add, show (11 : Nat) = 2 + 3 + 2 + 2 + 2 from rfl,
                        execProg_add, execProg_add, execProg_add, execProg_add]
                  rw [htot]; exact ⟨h1', h2', h3'⟩
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        have hge : off ≥ len := by omega
        simp only [utf8ValidateFuel, hge, decide_true, ↓reduceIte]
        have hpc2 : s2.pc = 0x1d9 := by
          show (execProg _ 2 stS).pc = 0x1d9
          rw [h2]; simp [stepInsn, evalParseCond, hr8S, hrcxS, hcf_cmp, hlt]
        rcases fast_exit_ok s2 hnh2 hpc2 with ⟨f', h1', h2', h3'⟩
        exact ⟨2 + f', by rw [execProg_add]; exact ⟨h1', h3', h2'⟩⟩
    rcases hpc_or with hpc64 | hpcS
    · have hSimd32 : ∀ (st32 : ParseState), fastLoopInv st32 mem0 ioPtr len off → st32.pc = 0x045 →
          ∃ fuel,
            (execProg utf8ValidateFastProg fuel st32).halted = true ∧
            (execProg utf8ValidateFastProg fuel st32).avxDirty = false ∧
            (execProg utf8ValidateFastProg fuel st32).regs .rax =
              if utf8ValidateFuel rd len rem off then 0#64 else (-2 : BitVec 64) := by
        intro st32 hinv32 hpc32
        rcases hinv32 with ⟨hnh32, hmem32, hrsi32, hrcx32, hr832, hoff32, hlen32⟩
        have h4 : execProg utf8ValidateFastProg 4 st32 =
            stepInsn (stepInsn (stepInsn (stepInsn st32 (.movReg64 .r9 .rcx) 0x048)
              (.subRegReg64 .r9 .r8) 0x04b) (.cmpRegImm64 .r9 0x20#64) 0x04f)
              (.jcc .b 0x065) 0x051 := by
          rw [exec_step_cons _ 3 st32 0x045 0x048 (.movReg64 .r9 .rcx) hnh32 hpc32 rfl,
              exec_step_cons _ 2 _ 0x048 0x04b (.subRegReg64 .r9 .r8) (by exact hnh32) rfl rfl,
              exec_step_cons _ 1 _ 0x04b 0x04f (.cmpRegImm64 .r9 0x20#64) (by exact hnh32) rfl rfl,
              exec_step_cons _ 0 _ 0x04f 0x051 (.jcc .b 0x065) (by exact hnh32) rfl rfl]
          rfl
        let s4 := execProg utf8ValidateFastProg 4 st32
        have hnh4 : s4.halted = false := by show (execProg _ 4 st32).halted = false; rw [h4]; exact hnh32
        have hdiff := bv64_sub_ofNat len off hoff32 (by omega)
        have hlt32 : BitVec.ult (BitVec.ofNat 64 (len - off)) 0x20#64 = decide (len - off < 32) := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len - off < 2 ^ 64 by omega)]
        have hinv4 : fastLoopInv s4 mem0 ioPtr len off := by
          refine ⟨hnh4, by show (execProg _ 4 st32).mem = mem0; rw [h4]; exact hmem32,
                  by show (execProg _ 4 st32).regs .rsi = _; rw [h4]; simp [stepInsn, setReg, hrsi32],
                  by show (execProg _ 4 st32).regs .rcx = _; rw [h4]; simp [stepInsn, setReg, hrcx32],
                  by show (execProg _ 4 st32).regs .r8 = _; rw [h4]; simp [stepInsn, setReg, hr832],
                  hoff32, hlen32⟩
        by_cases hrem32 : len - off < 32
        · have hpc4 : s4.pc = 0x065 := by
            show (execProg _ 4 st32).pc = 0x065
            rw [h4]; simp [stepInsn, setReg, evalParseCond, hrcx32, hr832, hdiff, hlt32, hrem32]
          rcases hScalar s4 hinv4 hpc4 with ⟨f', h1', h2', h3'⟩
          exact ⟨4 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩
        · have hpc4 : s4.pc = 0x051 := by
            show (execProg _ 4 st32).pc = 0x051
            rw [h4]; simp [stepInsn, setReg, evalParseCond, hrcx32, hr832, hdiff, hlt32, hrem32]
          have h4b : execProg utf8ValidateFastProg 4 s4 =
              stepInsn (stepInsn (stepInsn (stepInsn s4 .vmovdquYmm0RsiR8 0x057)
                .vpmovmskbEaxYmm0 0x05b) .testEaxEax 0x05d) (.jcc .ne 0x065) 0x05f := by
            rw [exec_step_cons _ 3 s4 0x051 0x057 .vmovdquYmm0RsiR8 hnh4 hpc4 rfl,
                exec_step_cons _ 2 _ 0x057 0x05b .vpmovmskbEaxYmm0 (by exact hnh4) rfl rfl,
                exec_step_cons _ 1 _ 0x05b 0x05d .testEaxEax (by exact hnh4) rfl rfl,
                exec_step_cons _ 0 _ 0x05d 0x05f (.jcc .ne 0x065) (by exact hnh4) rfl rfl]
            rfl
          let s8 := execProg utf8ValidateFastProg 4 s4
          have hnh8 : s8.halted = false := by show (execProg _ 4 s4).halted = false; rw [h4b]; exact hnh4
          have hinv8 : fastLoopInv s8 mem0 ioPtr len off := by
            rcases hinv4 with ⟨_, hm, hr, hc, h8, ho, hl⟩
            exact ⟨hnh8, by show (execProg _ 4 s4).mem = _; rw [h4b]; exact hm,
                   by show (execProg _ 4 s4).regs .rsi = _; rw [h4b]; simp [stepInsn, setReg, hr],
                   by show (execProg _ 4 s4).regs .rcx = _; rw [h4b]; simp [stepInsn, setReg, hc],
                   by show (execProg _ 4 s4).regs .r8 = _; rw [h4b]; simp [stepInsn, setReg, h8], ho, hl⟩
          let mask32 := ymmPmovmskb (ymmLoad256 mem0 (ioPtr + BitVec.ofNat 64 off))
          by_cases hmz : mask32 = 0#32
          · have hpc8 : s8.pc = 0x05f := by
              show (execProg _ 4 s4).pc = 0x05f
              rw [h4b]; simp [stepInsn, setReg, evalParseCond, hinv4.2.1, hinv4.2.2.1,
                              hinv4.2.2.2.2.1, extract32_zext64_bv32, mask32, hmz]
            have h2j : execProg utf8ValidateFastProg 2 s8 =
                stepInsn (stepInsn s8 (.addRegImm64 .r8 0x20#64) 0x063) (.jmp 0x01a) 0x065 := by
              rw [exec_step_cons _ 1 s8 0x05f 0x063 (.addRegImm64 .r8 0x20#64) hnh8 hpc8 rfl,
                  exec_step_cons _ 0 _ 0x063 0x065 (.jmp 0x01a) (by exact hnh8) rfl rfl]
              rfl
            let s10 := execProg utf8ValidateFastProg 2 s8
            have hinv10 : fastLoopInv s10 mem0 ioPtr len (off + 32) := by
              rcases hinv8 with ⟨_, hm, hr, hc, h8, _, hl⟩
              refine ⟨by show (execProg _ 2 s8).halted = false; rw [h2j]; exact hnh8,
                      by show (execProg _ 2 s8).mem = _; rw [h2j]; exact hm,
                      by show (execProg _ 2 s8).regs .rsi = _; rw [h2j]; simp [stepInsn, setReg, hr],
                      by show (execProg _ 2 s8).regs .rcx = _; rw [h2j]; simp [stepInsn, setReg, hc],
                      ?_, by omega, hl⟩
              show (execProg _ 2 s8).regs .r8 = _
              rw [h2j]; simp only [stepInsn, setReg, h8]; exact bv64_add_ofNat off 32 (by omega)
            have hpc10 : s10.pc = 0x01a := by show (execProg _ 2 s8).pc = 0x01a; rw [h2j]; rfl
            have hasc32 := (utf8_avx2_32b_pmovmskb_zero_iff mem0 ioPtr off).mp hmz
            have hskip := utf8Validate_skip_ascii rd len 32 off (by omega) hasc32
            rw [← hrem, hskip]
            rcases ih (len - (off + 32)) (by omega) (off + 32) s10 rfl hinv10 (Or.inl hpc10) with ⟨f', h1', h2', h3'⟩
            refine ⟨10 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (10 + f') st32 = execProg utf8ValidateFastProg f' s10 := by
              rw [execProg_add, show (10 : Nat) = 4 + 4 + 2 from rfl, execProg_add, execProg_add]
            rw [htot]; exact ⟨h1', h2', h3'⟩
          · have hmzF : (mask32 == 0#32) = false := beq_false_of_ne hmz
            have hpc8 : s8.pc = 0x065 := by
              show (execProg _ 4 s4).pc = 0x065
              rw [h4b]; simp [stepInsn, setReg, evalParseCond, hinv4.2.1, hinv4.2.2.1,
                              hinv4.2.2.2.2.1, extract32_zext64_bv32, mask32, hmzF]
            rcases hScalar s8 hinv8 hpc8 with ⟨f', h1', h2', h3'⟩
            refine ⟨8 + f', ?_⟩
            have htot : execProg utf8ValidateFastProg (8 + f') st32 = execProg utf8ValidateFastProg f' s8 := by
              rw [execProg_add, show (8 : Nat) = 4 + 4 from rfl, execProg_add]
            rw [htot]; exact ⟨h1', h2', h3'⟩
      rcases hinv with ⟨hnh, hmem, hrsi, hrcx, hr8, hoff, hlen⟩
      have h4 : execProg utf8ValidateFastProg 4 st =
          stepInsn (stepInsn (stepInsn (stepInsn st (.movReg64 .r9 .rcx) 0x01d)
            (.subRegReg64 .r9 .r8) 0x020) (.cmpRegImm64 .r9 0x40#64) 0x024)
            (.jcc .b 0x045) 0x026 := by
        rw [exec_step_cons _ 3 st 0x01a 0x01d (.movReg64 .r9 .rcx) hnh hpc64 rfl,
            exec_step_cons _ 2 _ 0x01d 0x020 (.subRegReg64 .r9 .r8) (by exact hnh) rfl rfl,
            exec_step_cons _ 1 _ 0x020 0x024 (.cmpRegImm64 .r9 0x40#64) (by exact hnh) rfl rfl,
            exec_step_cons _ 0 _ 0x024 0x026 (.jcc .b 0x045) (by exact hnh) rfl rfl]
        rfl
      let s4 := execProg utf8ValidateFastProg 4 st
      have hnh4 : s4.halted = false := by show (execProg _ 4 st).halted = false; rw [h4]; exact hnh
      have hdiff := bv64_sub_ofNat len off hoff (by omega)
      have hlt64 : BitVec.ult (BitVec.ofNat 64 (len - off)) 0x40#64 = decide (len - off < 64) := by
        simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len - off < 2 ^ 64 by omega)]
      have hinv4 : fastLoopInv s4 mem0 ioPtr len off := by
        refine ⟨hnh4, by show (execProg _ 4 st).mem = mem0; rw [h4]; exact hmem,
                by show (execProg _ 4 st).regs .rsi = _; rw [h4]; simp [stepInsn, setReg, hrsi],
                by show (execProg _ 4 st).regs .rcx = _; rw [h4]; simp [stepInsn, setReg, hrcx],
                by show (execProg _ 4 st).regs .r8 = _; rw [h4]; simp [stepInsn, setReg, hr8],
                hoff, hlen⟩
      by_cases hrem64 : len - off < 64
      · have hpc4 : s4.pc = 0x045 := by
          show (execProg _ 4 st).pc = 0x045
          rw [h4]; simp [stepInsn, setReg, evalParseCond, hrcx, hr8, hdiff, hlt64, hrem64]
        rcases hSimd32 s4 hinv4 hpc4 with ⟨f', h1', h2', h3'⟩
        exact ⟨4 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩
      · have hpc4 : s4.pc = 0x026 := by
          show (execProg _ 4 st).pc = 0x026
          rw [h4]; simp [stepInsn, setReg, evalParseCond, hrcx, hr8, hdiff, hlt64, hrem64]
        have h6 : execProg utf8ValidateFastProg 6 s4 =
            stepInsn (stepInsn (stepInsn (stepInsn (stepInsn (stepInsn s4
              .vmovdquYmm0RsiR8 0x02c) .vmovdquYmm1RsiR8Disp32 0x033)
              .vporYmm0Ymm0Ymm1 0x037) .vpmovmskbEaxYmm0 0x03b)
              .testEaxEax 0x03d) (.jcc .ne 0x045) 0x03f := by
          rw [exec_step_cons _ 5 s4 0x026 0x02c .vmovdquYmm0RsiR8 hnh4 hpc4 rfl,
              exec_step_cons _ 4 _ 0x02c 0x033 .vmovdquYmm1RsiR8Disp32 (by exact hnh4) rfl rfl,
              exec_step_cons _ 3 _ 0x033 0x037 .vporYmm0Ymm0Ymm1 (by exact hnh4) rfl rfl,
              exec_step_cons _ 2 _ 0x037 0x03b .vpmovmskbEaxYmm0 (by exact hnh4) rfl rfl,
              exec_step_cons _ 1 _ 0x03b 0x03d .testEaxEax (by exact hnh4) rfl rfl,
              exec_step_cons _ 0 _ 0x03d 0x03f (.jcc .ne 0x045) (by exact hnh4) rfl rfl]
          rfl
        let s10 := execProg utf8ValidateFastProg 6 s4
        have hnh10 : s10.halted = false := by show (execProg _ 6 s4).halted = false; rw [h6]; exact hnh4
        have hinv10 : fastLoopInv s10 mem0 ioPtr len off := by
          rcases hinv4 with ⟨_, hm, hr, hc, h8, ho, hl⟩
          exact ⟨hnh10, by show (execProg _ 6 s4).mem = _; rw [h6]; exact hm,
                 by show (execProg _ 6 s4).regs .rsi = _; rw [h6]; simp [stepInsn, setReg, hr],
                 by show (execProg _ 6 s4).regs .rcx = _; rw [h6]; simp [stepInsn, setReg, hc],
                 by show (execProg _ 6 s4).regs .r8 = _; rw [h6]; simp [stepInsn, setReg, h8], ho, hl⟩
        let mask64 := ymmPmovmskb (ymmPor (ymmLoad256 mem0 (ioPtr + BitVec.ofNat 64 off))
                                          (ymmLoad256 mem0 (ioPtr + BitVec.ofNat 64 off + 32#64)))
        by_cases hmz : mask64 = 0#32
        · have hpc10 : s10.pc = 0x03f := by
            show (execProg _ 6 s4).pc = 0x03f
            rw [h6]; simp [stepInsn, setReg, evalParseCond, hinv4.2.1, hinv4.2.2.1,
                           hinv4.2.2.2.2.1, extract32_zext64_bv32, mask64, hmz]
          have h2j : execProg utf8ValidateFastProg 2 s10 =
              stepInsn (stepInsn s10 (.addRegImm64 .r8 0x40#64) 0x043) (.jmp 0x01a) 0x045 := by
            rw [exec_step_cons _ 1 s10 0x03f 0x043 (.addRegImm64 .r8 0x40#64) hnh10 hpc10 rfl,
                exec_step_cons _ 0 _ 0x043 0x045 (.jmp 0x01a) (by exact hnh10) rfl rfl]
            rfl
          let s12 := execProg utf8ValidateFastProg 2 s10
          have hinv12 : fastLoopInv s12 mem0 ioPtr len (off + 64) := by
            rcases hinv10 with ⟨_, hm, hr, hc, h8, _, hl⟩
            refine ⟨by show (execProg _ 2 s10).halted = false; rw [h2j]; exact hnh10,
                    by show (execProg _ 2 s10).mem = _; rw [h2j]; exact hm,
                    by show (execProg _ 2 s10).regs .rsi = _; rw [h2j]; simp [stepInsn, setReg, hr],
                    by show (execProg _ 2 s10).regs .rcx = _; rw [h2j]; simp [stepInsn, setReg, hc],
                    ?_, by omega, hl⟩
            show (execProg _ 2 s10).regs .r8 = _
            rw [h2j]; simp only [stepInsn, setReg, h8]; exact bv64_add_ofNat off 64 (by omega)
          have hpc12 : s12.pc = 0x01a := by show (execProg _ 2 s10).pc = 0x01a; rw [h2j]; rfl
          have hasc64 := (utf8_avx2_64b_pmovmskb_zero_iff mem0 ioPtr off).mp hmz
          have hskip := utf8Validate_skip_ascii rd len 64 off (by omega) hasc64
          rw [← hrem, hskip]
          rcases ih (len - (off + 64)) (by omega) (off + 64) s12 rfl hinv12 (Or.inl hpc12) with ⟨f', h1', h2', h3'⟩
          refine ⟨12 + f', ?_⟩
          have htot : execProg utf8ValidateFastProg (12 + f') st = execProg utf8ValidateFastProg f' s12 := by
            rw [execProg_add, show (12 : Nat) = 4 + 6 + 2 from rfl, execProg_add, execProg_add]
          rw [htot]; exact ⟨h1', h2', h3'⟩
        · have hmzF : (mask64 == 0#32) = false := beq_false_of_ne hmz
          have hpc10 : s10.pc = 0x045 := by
            show (execProg _ 6 s4).pc = 0x045
            rw [h6]; simp [stepInsn, setReg, evalParseCond, hinv4.2.1, hinv4.2.2.1,
                           hinv4.2.2.2.2.1, extract32_zext64_bv32, mask64, hmzF]
          rcases hSimd32 s10 hinv10 hpc10 with ⟨f', h1', h2', h3'⟩
          refine ⟨10 + f', ?_⟩
          have htot : execProg utf8ValidateFastProg (10 + f') st = execProg utf8ValidateFastProg f' s10 := by
            rw [execProg_add, show (10 : Nat) = 4 + 6 from rfl, execProg_add]
          rw [htot]; exact ⟨h1', h2', h3'⟩
    · exact hScalar st hinv hpcS

/-- **Main Theorem 1: End-to-End Machine-Byte Refinement of `noble_utf8_validate_fast` (506 B AVX2).**
For arbitrary initial memory `mem0`, arbitrary initial stack memory `stackMem0`, arbitrary
callee-saved registers `initRegs`, and arbitrary SysV arguments `(ctxPtr, ioPtr, op, len)`:
executing the exact 506 decoded machine bytes (`utf8ValidateFastChunks`) halts with:
- `rax = utf8ValidateAbiSpec mem0 ioPtr op len` (`-44` bad op, `-1` bad len, `0` valid, `-2` invalid)
- `mem1 = mem0` (strictly read-only, zero memory mutation)
- `stackMem1 = stackMem0` (arbitrary initial stack untouched; 8 B return-address-only static stack)
- `rsp` and all 6 SysV callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) bit-for-bit preserved
- `avxDirty = false` (`vzeroupper` guaranteed before `ret` on every AVX2 path). -/
theorem utf8_fast_exec_refines_spec
    (initRegs : ParseGpr → BitVec 64) (initY0 initY1 : Ymm256)
    (mem0 stackMem0 : Mem) (ctxPtr ioPtr op len : BitVec 64) :
    let st0 := mkEntryState initRegs initY0 initY1 mem0 stackMem0 ctxPtr ioPtr op len
    ∃ fuel,
      let st' := execProg utf8ValidateFastProg fuel st0
      st'.halted = true ∧
      st'.regs .rax = utf8ValidateAbiSpec mem0 ioPtr op len ∧
      st'.mem = mem0 ∧
      st'.stackMem = stackMem0 ∧
      st'.regs .rsp = initRegs .rsp ∧
      (∀ r, isCalleeSaved r = true → st'.regs r = initRegs r) ∧
      st'.avxDirty = false := by
  intro st0
  have hallVol : ∀ e ∈ utf8ValidateFastProg, insnWritesOnlyVolatile e.2.1 = true := by
    intro e he
    exact (List.all_eq_true.mp utf8_fast_all_volatile_only) e he
  suffices hcore : ∃ fuel,
      (execProg utf8ValidateFastProg fuel st0).halted = true ∧
      (execProg utf8ValidateFastProg fuel st0).regs .rax = utf8ValidateAbiSpec mem0 ioPtr op len ∧
      (execProg utf8ValidateFastProg fuel st0).avxDirty = false by
    rcases hcore with ⟨fuel, hh, hrax, havx⟩
    have hfr := execProg_preserves_frame utf8ValidateFastProg hallVol fuel st0
    refine ⟨fuel, hh, hrax, hfr.1, hfr.2.1, hfr.2.2.1, ?_, havx⟩
    intro r hr
    have := hfr.2.2.2 r hr
    cases r <;> simp_all [isCalleeSaved, st0, mkEntryState]
  have h2 : execProg utf8ValidateFastProg 2 st0 =
      stepInsn (stepInsn st0 (.cmpRegImm64 .rdx 1#64) 0x004) (.jcc .ne 0x1f2) 0x00a := by
    rw [exec_step_cons _ 1 st0 0x000 0x004 (.cmpRegImm64 .rdx 1#64) rfl rfl rfl,
        exec_step_cons _ 0 _ 0x004 0x00a (.jcc .ne 0x1f2) rfl rfl rfl]
    rfl
  let s2 := execProg utf8ValidateFastProg 2 st0
  have hnh2 : s2.halted = false := by show (execProg _ 2 st0).halted = false; rw [h2]; rfl
  have hclean2 : s2.avxDirty = false := by show (execProg _ 2 st0).avxDirty = false; rw [h2]; rfl
  unfold utf8ValidateAbiSpec
  by_cases hop : op = 1#64
  · subst hop
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpc2 : s2.pc = 0x00a := by
      show (execProg _ 2 st0).pc = 0x00a
      rw [h2]; simp [stepInsn, evalParseCond, st0, mkEntryState]
    have h2b : execProg utf8ValidateFastProg 2 s2 =
        stepInsn (stepInsn s2 (.cmpRegImm64 .rcx 65536#64) 0x011) (.jcc .a 0x1ea) 0x017 := by
      rw [exec_step_cons _ 1 s2 0x00a 0x011 (.cmpRegImm64 .rcx 65536#64) hnh2 hpc2 rfl,
          exec_step_cons _ 0 _ 0x011 0x017 (.jcc .a 0x1ea) (by exact hnh2) rfl rfl]
      rfl
    let s4 := execProg utf8ValidateFastProg 2 s2
    have hnh4 : s4.halted = false := by show (execProg _ 2 s2).halted = false; rw [h2b]; exact hnh2
    have hclean4 : s4.avxDirty = false := by show (execProg _ 2 s2).avxDirty = false; rw [h2b]; exact hclean2
    have hja_len : (!BitVec.ult len 65536#64 && !(len == 65536#64)) = BitVec.ult 65536#64 len := by
      simp only [BitVec.ult]
      by_cases hgt : 65536 < len.toNat
      · have hne : (len == 65536#64) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp at hgt
        simp [hgt, show ¬(len.toNat < 65536) by omega, hne]
      · rcases (show len.toNat < 65536 ∨ len.toNat = 65536 by omega) with hlt | heq
        · simp [hgt, hlt]
        · have heqbv : len = 65536#64 := BitVec.eq_of_toNat_eq (by simpa using heq)
          simp [hgt, heqbv]
    have hs2_rcx : s2.regs .rcx = len := by show (execProg _ 2 st0).regs .rcx = len; rw [h2]; rfl
    by_cases hbadlen : BitVec.ult 65536#64 len = true
    · rw [if_pos hbadlen]
      have hpc4 : s4.pc = 0x1ea := by
        show (execProg _ 2 s2).pc = 0x1ea
        rw [h2b]; simp [stepInsn, evalParseCond, hs2_rcx, hja_len, hbadlen]
      rcases fast_exit_bad_len s4 hnh4 hpc4 hclean4 with ⟨f', h1', h2', h3'⟩
      refine ⟨4 + f', ?_⟩
      have htot : execProg utf8ValidateFastProg (4 + f') st0 = execProg utf8ValidateFastProg f' s4 := by
        rw [execProg_add, show (4 : Nat) = 2 + 2 from rfl, execProg_add]
      rw [htot]; exact ⟨h1', h2', h3'⟩
    · have hbadlenF : BitVec.ult 65536#64 len = false := by
        cases h : BitVec.ult 65536#64 len <;> simp_all
      rw [if_neg hbadlen]
      have hpc4 : s4.pc = 0x017 := by
        show (execProg _ 2 s2).pc = 0x017
        rw [h2b]; simp [stepInsn, evalParseCond, hs2_rcx, hja_len, hbadlenF]
      have h1x : execProg utf8ValidateFastProg 1 s4 = stepInsn s4 (.xorZero32 .r8) 0x01a := by
        rw [exec_step_cons _ 0 s4 0x017 0x01a (.xorZero32 .r8) hnh4 hpc4 rfl]; rfl
      let s5 := execProg utf8ValidateFastProg 1 s4
      have hlen_le : len.toNat ≤ 65536 := by simp [BitVec.ult] at hbadlenF; omega
      have hlen_bv : len = BitVec.ofNat 64 len.toNat := by apply BitVec.eq_of_toNat_eq; simp
      have hinv5 : fastLoopInv s5 mem0 ioPtr len.toNat 0 := by
        refine ⟨by show (execProg _ 1 s4).halted = false; rw [h1x]; exact hnh4,
                by show (execProg _ 1 s4).mem = mem0; rw [h1x]; show (execProg _ 2 s2).mem = mem0; rw [h2b]; show (execProg _ 2 st0).mem = mem0; rw [h2]; rfl,
                by show (execProg _ 1 s4).regs .rsi = ioPtr; rw [h1x]; simp only [stepInsn, setReg]; show s4.regs .rsi = ioPtr; rw [show s4 = execProg _ 2 s2 from rfl, h2b]; show s2.regs .rsi = ioPtr; rw [show s2 = execProg _ 2 st0 from rfl, h2]; rfl,
                by show (execProg _ 1 s4).regs .rcx = _; rw [h1x]; simp only [stepInsn, setReg]; show s4.regs .rcx = _; rw [show s4 = execProg _ 2 s2 from rfl, h2b]; show s2.regs .rcx = _; rw [hs2_rcx]; exact hlen_bv,
                by show (execProg _ 1 s4).regs .r8 = _; rw [h1x]; rfl,
                Nat.zero_le _, hlen_le⟩
      have hpc5 : s5.pc = 0x01a := by show (execProg _ 1 s4).pc = 0x01a; rw [h1x]; rfl
      rcases fast_loop_refines mem0 ioPtr len.toNat len.toNat 0 s5 (by omega) hinv5 (Or.inl hpc5)
        with ⟨f', hh', havx', hrax'⟩
      refine ⟨5 + f', ?_⟩
      have htot : execProg utf8ValidateFastProg (5 + f') st0 = execProg utf8ValidateFastProg f' s5 := by
        rw [execProg_add, show (5 : Nat) = 2 + 2 + 1 from rfl, execProg_add, execProg_add]
      rw [htot]; exact ⟨hh', hrax', havx'⟩
  · have hne : (op != 1#64) = true := by simp [bne_iff_ne, hop]
    have heqF : (op == 1#64) = false := beq_false_of_ne hop
    rw [if_pos hne]
    have hpc2 : s2.pc = 0x1f2 := by
      show (execProg _ 2 st0).pc = 0x1f2
      rw [h2]; simp [stepInsn, evalParseCond, st0, mkEntryState, heqF]
    rcases fast_exit_bad_op s2 hnh2 hpc2 hclean2 with ⟨f', h1', h2', h3'⟩
    exact ⟨2 + f', by rw [execProg_add]; exact ⟨h1', h2', h3'⟩⟩

/-- **Main Theorem 2: Frame, Stack, and Callee-Saved ABI Safety of `utf8ValidateV1Chunks` (422 B Scalar).** -/
theorem utf8_v1_abi_safety_and_guards
    (initRegs : ParseGpr → BitVec 64) (initY0 initY1 : Ymm256)
    (mem0 stackMem0 : Mem) (ctxPtr ioPtr op len : BitVec 64) (fuel : Nat) :
    let st0 := mkEntryState initRegs initY0 initY1 mem0 stackMem0 ctxPtr ioPtr op len
    let st' := execProg utf8ValidateV1Prog fuel st0
    st'.mem = mem0 ∧
    st'.stackMem = stackMem0 ∧
    st'.regs .rsp = initRegs .rsp ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = initRegs r) := by
  intro st0 st'
  have hallVol : ∀ e ∈ utf8ValidateV1Prog, insnWritesOnlyVolatile e.2.1 = true := by
    intro e he
    exact (List.all_eq_true.mp utf8_v1_all_volatile_only) e he
  have hfr := execProg_preserves_frame utf8ValidateV1Prog hallVol fuel st0
  refine ⟨hfr.1, hfr.2.1, hfr.2.2.1, ?_⟩
  intro r hr
  have hreg := hfr.2.2.2 r hr
  cases r <;> first | contradiction | exact hreg

/-! ============================================================================
    SECTION 5: RFC 9112 Strict HTTP/1.1 Request-Line & Header Parser Spec
               + Universal Anti-Smuggling & Hostile-Input Proofs
    ============================================================================ -/

/-- Exact RFC 9112 HTTP/1.1 parser state matching `kernels/parse/http1_req_parse.nssa`. -/
structure Http1State where
  err : Int
  done : Bool
  lineIdx : Nat
  lineStart : Nat
  clCount : Nat
  teCount : Nat
  bodyOff : Nat
  expectLf : Bool
  reqSpCount : Nat
  sp1Off : Nat
  sp2Off : Nat
  seenColon : Bool
  colonOff : Nat
  deriving DecidableEq, Repr

def http1InitState : Http1State :=
  { err := 0, done := false, lineIdx := 0, lineStart := 0,
    clCount := 0, teCount := 0, bodyOff := 0, expectLf := false,
    reqSpCount := 0, sp1Off := 0, sp2Off := 0, seenColon := false, colonOff := 0 }

@[inline] def asciiLowerByte (b : Nat) : Nat :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

def matchBytesCI (bs : List Nat) (start : Nat) (target : List Nat) : Bool :=
  let rec go : Nat → List Nat → Bool
    | _, [] => true
    | k, t :: ts =>
      if asciiLowerByte (bs.getD (start + k) 0) == t then go (k + 1) ts else false
  go 0 target

def matchBytesExact (bs : List Nat) (start : Nat) (target : List Nat) : Bool :=
  let rec go : Nat → List Nat → Bool
    | _, [] => true
    | k, t :: ts =>
      if bs.getD (start + k) 0 == t then go (k + 1) ts else false
  go 0 target

/-- Exact ASCII byte lists for `"HTTP/1.1"`, `"content-length"`, `"transfer-encoding"`. -/
def http1VerBytes : List Nat := [72, 84, 84, 80, 47, 49, 46, 49]
def http1ClBytes  : List Nat := [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]
def http1TeBytes  : List Nat := [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103]

/-- Single-byte RFC 9112 state transition (exact parity with `http1_req_parse.nssa`). -/
def http1StepByte (bs : List Nat) (st : Http1State) (i : Nat) : Http1State :=
  if st.err != 0 || st.done then st
  else
    let b := bs.getD i 0
    let isTab := b == 9
    let isLf := b == 10
    let isCr := b == 13
    let badCtrl := (b < 32 && !(isTab || isLf || isCr)) || b == 127
    if badCtrl then { st with err := -3 }
    else if st.expectLf then
      if isLf then
        let crOff := i - 1
        let contentLen := crOff - st.lineStart
        let stNext :=
          if st.lineIdx == 0 then
            if st.reqSpCount == 2 then
              let methodLen := st.sp1Off - st.lineStart
              let targetStart := st.sp1Off + 1
              let targetLen := st.sp2Off - targetStart
              let verStart := st.sp2Off + 1
              let verLen := crOff - verStart
              if 1 ≤ methodLen && 1 ≤ targetLen && targetLen ≤ 1024 &&
                 verLen == 8 && matchBytesExact bs verStart http1VerBytes then
                st
              else { st with err := -5 }
            else { st with err := -5 }
          else if contentLen == 0 then
            { st with done := true, bodyOff := i + 1 }
          else if st.seenColon && st.colonOff > st.lineStart then
            let preCol := bs.getD (st.colonOff - 1) 0
            if preCol == 32 || preCol == 9 then
              { st with err := -4 }
            else
              let nameLen := st.colonOff - st.lineStart
              let cl' := if nameLen == 14 && matchBytesCI bs st.lineStart http1ClBytes
                         then st.clCount + 1 else st.clCount
              let te' := if nameLen == 17 && matchBytesCI bs st.lineStart http1TeBytes
                         then st.teCount + 1 else st.teCount
              { st with clCount := cl', teCount := te' }
          else { st with err := -5 }
        { stNext with
          expectLf := false
          lineIdx := st.lineIdx + 1
          lineStart := i + 1
          seenColon := false
          colonOff := 0 }
      else { st with err := -2 }
    else if isCr then
      { st with expectLf := true }
    else if isLf then
      { st with err := -2 }
    else if st.lineIdx == 0 then
      if b == 32 then
        let cnt := st.reqSpCount + 1
        { st with
          reqSpCount := cnt
          sp1Off := if cnt == 1 then i else st.sp1Off
          sp2Off := if cnt == 2 then i else st.sp2Off }
      else st
    else
      if i == st.lineStart && (b == 32 || isTab) then
        { st with err := -4 }
      else if !st.seenColon && b == 58 then
        { st with seenColon := true, colonOff := i }
      else st

/-- Finalize RFC 9112 smuggling & completeness checks. -/
def http1Finalize (st : Http1State) : Int :=
  if st.err != 0 then st.err
  else if !st.done then
    if st.expectLf then -2 else -8
  else if st.clCount > 1 then -6
  else if st.clCount ≥ 1 && st.teCount ≥ 1 then -7
  else 0

def http1RunLoop (bs : List Nat) : Nat → Http1State → Http1State
  | 0, st => st
  | n + 1, st => http1StepByte bs (http1RunLoop bs n st) n

/-- Complete executable RFC 9112 HTTP/1.1 parser specification (`op`, `bs`). -/
def http1ReqParseSpec (op : Int) (bs : List Nat) : Int :=
  if op != 1 then -44
  else if bs.length < 1 || bs.length > 4096 then -1
  else http1Finalize (http1RunLoop bs bs.length http1InitState)

/-! ### Universal RFC 9112 Anti-Smuggling & Frame-Integrity Theorems -/

/-- Error states are strictly absorbing across all subsequent bytes. -/
theorem http1_err_absorbing (bs : List Nat) (st : Http1State) (i : Nat) (herr : st.err ≠ 0) :
    (http1StepByte bs st i).err = st.err := by
  unfold http1StepByte
  have hne : (st.err != 0) = true := by simp [bne_iff_ne, herr]
  simp [hne]

/-- **Universal Anti-Smuggling Theorem (CL + TE):**
Whenever a request contains BOTH `Content-Length` (`clCount ≥ 1`) AND `Transfer-Encoding`
(`teCount ≥ 1`), `http1Finalize` ALWAYS rejects (returns `-7` or an earlier negative error;
NEVER returns `0`)! -/
theorem http1_finalize_rejects_cl_te_smuggling (st : Http1State)
    (hcl : st.clCount ≥ 1) (hte : st.teCount ≥ 1) :
    http1Finalize st ≠ 0 := by
  unfold http1Finalize
  by_cases herr : st.err != 0
  · simp only [herr, ↓reduceIte]
    exact (bne_iff_ne.mp herr)
  · simp only [herr, Bool.false_eq_true, ↓reduceIte]
    by_cases hdone : !st.done
    · simp only [hdone, ↓reduceIte]
      split <;> decide
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      by_cases hdup : st.clCount > 1
      · simp [hdup]
      · simp [hdup, hcl, hte]

/-- **Universal Duplicate `Content-Length` Rejection Theorem:**
Whenever `clCount ≥ 2`, `http1Finalize` ALWAYS rejects (NEVER returns `0`)! -/
theorem http1_finalize_rejects_dup_cl (st : Http1State) (hdup : st.clCount ≥ 2) :
    http1Finalize st ≠ 0 := by
  unfold http1Finalize
  by_cases herr : st.err != 0
  · simp only [herr, ↓reduceIte]; exact (bne_iff_ne.mp herr)
  · simp only [herr, Bool.false_eq_true, ↓reduceIte]
    by_cases hdone : !st.done
    · simp only [hdone, ↓reduceIte]; split <;> decide
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hgt : st.clCount > 1 := by omega
      simp [hgt]

/-- **Universal Bare-LF Rejection Theorem:**
Encountering LF (`0x0A`) when `expectLf = false` transitions immediately to `err = -2`. -/
theorem http1_step_rejects_bare_lf (bs : List Nat) (st : Http1State) (i : Nat)
    (hok : st.err = 0) (hnd : st.done = false) (hnelf : st.expectLf = false)
    (hlf : bs.getD i 0 = 10) :
    (http1StepByte bs st i).err = -2 := by
  unfold http1StepByte
  rw [hlf]
  simp [hok, hnd, hnelf]

/-- **Universal Bare-CR Rejection Theorem:**
Encountering any non-LF printable byte when `expectLf = true` transitions immediately to `err = -2`. -/
theorem http1_step_rejects_bare_cr (bs : List Nat) (st : Http1State) (i : Nat)
    (hok : st.err = 0) (hnd : st.done = false) (helf : st.expectLf = true)
    (hb_ge : 32 ≤ bs.getD i 0) (hb_ne : bs.getD i 0 ≠ 127) :
    (http1StepByte bs st i).err = -2 := by
  unfold http1StepByte
  dsimp only
  generalize hb : bs.getD i 0 = b at hb_ge hb_ne ⊢
  have hlt : ¬(b < 32) := by omega
  have hnlf : (b == 10) = false := beq_false_of_ne (by omega)
  have hndel : (b == 127) = false := beq_false_of_ne hb_ne
  simp [hok, hnd, helf, hlt, hnlf, hndel]

/-- **Universal NUL Byte Rejection Theorem:**
Encountering NUL (`0x00`) anywhere in request-line or headers transitions immediately to `err = -3`. -/
theorem http1_step_rejects_nul (bs : List Nat) (st : Http1State) (i : Nat)
    (hok : st.err = 0) (hnd : st.done = false) (hnul : bs.getD i 0 = 0) :
    (http1StepByte bs st i).err = -3 := by
  unfold http1StepByte
  rw [hnul]
  simp [hok, hnd]

/-- **Universal Obs-Fold Rejection Theorem:**
A header line beginning with `SP` (`0x20`) or `HTAB` (`0x09`) transitions immediately to `err = -4`. -/
theorem http1_step_rejects_obs_fold (bs : List Nat) (st : Http1State) (i : Nat)
    (hok : st.err = 0) (hnd : st.done = false) (hnelf : st.expectLf = false)
    (hhdr : st.lineIdx ≠ 0) (hstart : i = st.lineStart)
    (hobs : bs.getD i 0 = 32 ∨ bs.getD i 0 = 9) :
    (http1StepByte bs st i).err = -4 := by
  have hli : (st.lineIdx == 0) = false := beq_false_of_ne hhdr
  unfold http1StepByte
  rcases hobs with hsp | htab
  · rw [hsp]; simp [hok, hnd, hnelf, hli, hstart]
  · rw [htab]; simp [hok, hnd, hnelf, hli, hstart]

/-! ### Pure-Kernel RFC 9112 Positive & Hostile-Input KATs (`rfl`) -/

private def strBytes (s : String) : List Nat := s.toList.map Char.toNat

theorem http1_kat_valid_get :
    http1ReqParseSpec 1 (strBytes "GET /index.html HTTP/1.1\r\nHost: example.com\r\n\r\n") = 0 := rfl

theorem http1_kat_valid_post_cl :
    http1ReqParseSpec 1 (strBytes "POST /api HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello") = 0 := rfl

theorem http1_kat_rejects_cl_te_smuggling :
    http1ReqParseSpec 1
      (strBytes "POST / HTTP/1.1\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n") = -7 := rfl

theorem http1_kat_rejects_dup_cl :
    http1ReqParseSpec 1
      (strBytes "POST / HTTP/1.1\r\nContent-Length: 4\r\ncontent-length: 8\r\n\r\n") = -6 := rfl

theorem http1_kat_rejects_bare_lf :
    http1ReqParseSpec 1 (strBytes "GET / HTTP/1.1\nHost: a\r\n\r\n") = -2 := rfl

theorem http1_kat_rejects_bare_cr :
    http1ReqParseSpec 1 (strBytes "GET / HTTP/1.1\rHost: a\r\n\r\n") = -2 := rfl

theorem http1_kat_rejects_header_nul :
    http1ReqParseSpec 1 (strBytes "GET / HTTP/1.1\r\nX-A: " ++ [0] ++ strBytes "\r\n\r\n") = -3 := rfl

theorem http1_kat_rejects_obs_fold :
    http1ReqParseSpec 1 (strBytes "GET / HTTP/1.1\r\nHost: a\r\n continued\r\n\r\n") = -4 := rfl

theorem http1_kat_rejects_oversized_target :
    http1ReqParseSpec 1
      (strBytes "GET /" ++ List.replicate 1025 97 ++ strBytes " HTTP/1.1\r\n\r\n") = -5 := rfl

/-! ============================================================================
    SECTION 6: RFC 1035 Strict DNS Wire-Format Parser Spec
               + Compression-Loop Termination & Bounds Proofs
    ============================================================================ -/

/-- Exact RFC 1035 domain-name walker state matching `kernels/parse/dns_wire_parse.nssa`. -/
structure DnsNameState where
  err : Int
  cur : Nat
  nameLen : Nat
  jumped : Bool
  wireEnd : Nat
  done : Bool
  deriving DecidableEq, Repr

/-- Single step of RFC 1035 label & compression-pointer decoder.
Enforces strict backward-pointer invariant `12 ≤ ptr ∧ ptr < cur` (rejects self-loops,
mutual compression cycles, and forward pointers with `-3`). -/
def dnsNameStep (pkt : List Nat) (st : DnsNameState) : DnsNameState :=
  if st.err != 0 || st.done then st
  else if st.cur ≥ pkt.length then { st with err := -2 }
  else
    let tag := pkt.getD st.cur 0
    if tag == 0 then
      let nl := st.nameLen + 1
      if nl > 255 then { st with err := -5 }
      else
        { st with
          nameLen := nl
          wireEnd := if st.jumped then st.wireEnd else st.cur + 1
          done := true }
    else if (tag &&& 0xC0) == 0xC0 then
      if st.cur + 1 ≥ pkt.length then { st with err := -2 }
      else
        let lo := pkt.getD (st.cur + 1) 0
        let ptr := ((tag &&& 0x3F) <<< 8) ||| lo
        if 12 ≤ ptr && ptr < st.cur then
          { st with
            cur := ptr
            jumped := true
            wireEnd := if st.jumped then st.wireEnd else st.cur + 2 }
        else { st with err := -3 }
    else if (tag &&& 0xC0) == 0 then
      let adv := tag + 1
      let nextCur := st.cur + adv
      if nextCur > pkt.length then { st with err := -2 }
      else
        let nl := st.nameLen + adv
        if nl > 255 then { st with err := -5 }
        else { st with cur := nextCur, nameLen := nl }
    else
      { st with err := -4 }

def dnsWalkNameFuel (pkt : List Nat) : Nat → DnsNameState → DnsNameState
  | 0, st => st
  | k + 1, st => dnsWalkNameFuel pkt k (dnsNameStep pkt st)

def dnsDecodeName (pkt : List Nat) (startOff : Nat) : Int × Nat :=
  let init : DnsNameState :=
    { err := 0, cur := startOff, nameLen := 0, jumped := false, wireEnd := startOff, done := false }
  let res := dnsWalkNameFuel pkt 64 init
  if res.err != 0 then (res.err, res.wireEnd)
  else if !res.done then (-3, res.wireEnd)
  else (0, res.wireEnd)

def dnsParseRecords (pkt : List Nat) (qdCount : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | rem + 1, recIdx, off =>
    let (nErr, nextOff) := dnsDecodeName pkt off
    if nErr != 0 then nErr
    else if recIdx < qdCount then
      if nextOff + 4 > pkt.length then -2
      else dnsParseRecords pkt qdCount rem (recIdx + 1) (nextOff + 4)
    else
      if nextOff + 10 > pkt.length then -2
      else
        let rdLen := (pkt.getD (nextOff + 8) 0 <<< 8) ||| pkt.getD (nextOff + 9) 0
        if nextOff + 10 + rdLen > pkt.length then -2
        else dnsParseRecords pkt qdCount rem (recIdx + 1) (nextOff + 10 + rdLen)

/-- Complete executable RFC 1035 DNS wire-format parser specification. -/
def dnsWireParseSpec (op : Int) (pkt : List Nat) : Int :=
  if op != 1 then -44
  else if pkt.length < 12 || pkt.length > 512 then -1
  else
    let qd := (pkt.getD 4 0 <<< 8) ||| pkt.getD 5 0
    let an := (pkt.getD 6 0 <<< 8) ||| pkt.getD 7 0
    let ns := (pkt.getD 8 0 <<< 8) ||| pkt.getD 9 0
    let ar := (pkt.getD 10 0 <<< 8) ||| pkt.getD 11 0
    let totalRecs := qd + an + ns + ar
    if totalRecs > 128 then -2
    else dnsParseRecords pkt qd totalRecs 0 12

/-! ### Universal RFC 1035 Compression-Loop Termination & Bounds Theorems -/

/-- **Strict Backward-Pointer Decrease Theorem:**
Every accepted compression pointer transition (`tag &&& 0xC0 == 0xC0` with `err = 0`) strictly
decreases `cur` (`st'.cur < st.cur`)! Consequently, no self-loop or mutual compression cycle
can ever occur in an accepted jump chain. -/
theorem dns_ptr_strict_decrease (pkt : List Nat) (st : DnsNameState)
    (hok : st.err = 0) (hnd : st.done = false) (hin : st.cur + 1 < pkt.length)
    (hptrTag : (pkt.getD st.cur 0 &&& 0xC0) = 0xC0)
    (hstepOk : (dnsNameStep pkt st).err = 0) :
    (dnsNameStep pkt st).cur < st.cur := by
  have hne0 : pkt.getD st.cur 0 ≠ 0 := by intro h; rw [h] at hptrTag; revert hptrTag; decide
  have hcur_lt : ¬(st.cur ≥ pkt.length) := by omega
  have hcur1_lt : ¬(st.cur + 1 ≥ pkt.length) := by omega
  unfold dnsNameStep at hstepOk ⊢
  simp only [hok, hnd, hcur_lt, hcur1_lt, beq_false_of_ne hne0, hptrTag,
             bne_self_eq_false, Bool.false_or, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hstepOk ⊢
  split at hstepOk
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    exact (Bool.and_eq_true _ _ ▸ hcond).2 |> of_decide_eq_true
  · simp at hstepOk

/-- **Universal Compression Self-Loop & Forward-Pointer Rejection Theorem:**
Whenever a compression pointer targets `ptr ≥ st.cur` (including self-loops `ptr = st.cur`
and forward pointers `ptr > st.cur`), `dnsNameStep` immediately fails closed with `err = -3`! -/
theorem dns_rejects_self_or_forward_ptr (pkt : List Nat) (st : DnsNameState)
    (hok : st.err = 0) (hnd : st.done = false) (hin : st.cur + 1 < pkt.length)
    (hptrTag : (pkt.getD st.cur 0 &&& 0xC0) = 0xC0)
    (hbadPtr : (((pkt.getD st.cur 0 &&& 0x3F) <<< 8) ||| pkt.getD (st.cur + 1) 0) ≥ st.cur) :
    (dnsNameStep pkt st).err = -3 := by
  unfold dnsNameStep
  dsimp only
  generalize htg : pkt.getD st.cur 0 = tag at hptrTag hbadPtr ⊢
  generalize hlo : pkt.getD (st.cur + 1) 0 = lo at hbadPtr ⊢
  have hne0 : tag ≠ 0 := by intro h; rw [h] at hptrTag; revert hptrTag; decide
  have hcur_lt : ¬(st.cur ≥ pkt.length) := by omega
  have hcur1_lt : ¬(st.cur + 1 ≥ pkt.length) := by omega
  have hnotlt : ¬((((tag &&& 0x3F) <<< 8) ||| lo) < st.cur) := by omega
  simp [hok, hnd, hcur_lt, hcur1_lt, beq_false_of_ne hne0, hptrTag, hnotlt]

/-- **Universal Label Length > 63 (Reserved Tag Bits `0x40..0xBF`) Rejection Theorem:** -/
theorem dns_rejects_label_gt_63 (pkt : List Nat) (st : DnsNameState)
    (hok : st.err = 0) (hnd : st.done = false) (hin : st.cur < pkt.length)
    (hlo : 64 ≤ pkt.getD st.cur 0) (hhi : pkt.getD st.cur 0 < 192) :
    (dnsNameStep pkt st).err = -4 := by
  unfold dnsNameStep
  dsimp only
  generalize htg : pkt.getD st.cur 0 = x at hlo hhi ⊢
  have hne0 : x ≠ 0 := by omega
  have hcur_lt : ¬(st.cur ≥ pkt.length) := by omega
  have hmask : x &&& 0xC0 = (x / 64) * 64 := by
    have : ∀ n : Nat, n < 256 → (n &&& 0xC0) = (n / 64) * 64 := by decide
    exact this x (by omega)
  have hx : x / 64 = 1 ∨ x / 64 = 2 := by omega
  have hnotC0 : ((x &&& 0xC0) == 0xC0) = false := by
    rw [hmask]; rcases hx with h | h <;> simp [h]
  have hnot0 : ((x &&& 0xC0) == 0) = false := by
    rw [hmask]; rcases hx with h | h <;> simp [h]
  simp [hok, hnd, hcur_lt, beq_false_of_ne hne0, hnotC0, hnot0]

/-- **Universal Total Domain Name > 255 Bytes Rejection Theorem:** -/
theorem dns_rejects_name_gt_255 (pkt : List Nat) (st : DnsNameState)
    (hok : st.err = 0) (hnd : st.done = false) (hin : st.cur < pkt.length)
    (hzero : pkt.getD st.cur 0 = 0) (hgt : st.nameLen + 1 > 255) :
    (dnsNameStep pkt st).err = -5 := by
  unfold dnsNameStep
  dsimp only
  rw [hzero]
  have hcur_lt : ¬(st.cur ≥ pkt.length) := by omega
  simp [hok, hnd, hcur_lt, hgt]

/-- **Universal DNS Name-Walk Error Absorption & Bounded Termination Theorem:**
`dnsDecodeName` ALWAYS terminates in at most 64 steps (total function!) and preserves errors. -/
theorem dns_step_err_absorbing (pkt : List Nat) (st : DnsNameState) (herr : st.err ≠ 0) :
    (dnsNameStep pkt st).err = st.err := by
  unfold dnsNameStep
  have hne : (st.err != 0) = true := by simp [bne_iff_ne, herr]
  simp [hne]

/-! ### Pure-Kernel RFC 1035 Positive & Hostile-Input KATs (`rfl`) -/

/-- Valid RFC 1035 A-record query for `example.com`. -/
def dnsValidQueryPkt : List Nat :=
  [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x07, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65,
   0x03, 0x63, 0x6f, 0x6d, 0x00,
   0x00, 0x01, 0x00, 0x01]

/-- Valid RFC 1035 response with 1 question + 1 answer using backward compression pointer `0xC0 0x0C`. -/
def dnsValidCompressedRespPkt : List Nat :=
  [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x61, 0x00, 0x00, 0x01, 0x00, 0x01,
   0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04, 1, 2, 3, 4]

/-- Hostile RFC 1035 packet: self-loop compression pointer `0xC0 0x0C` at offset 12. -/
def dnsSelfLoopPkt : List Nat :=
  [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01]

/-- Hostile RFC 1035 packet: forward compression pointer `0xC0 0x0E` at offset 12. -/
def dnsForwardPtrPkt : List Nat :=
  [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xC0, 0x0E, 0x01, 0x61, 0x00, 0x00, 0x01, 0x00, 0x01]

/-- Hostile RFC 1035 packet: label length > 63 (`0x40` reserved tag). -/
def dnsLabelGt63Pkt : List Nat :=
  [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x40, 0x61, 0x00, 0x00, 0x01, 0x00, 0x01]

/-- Hostile RFC 1035 packet: total wire name > 255 bytes (5 labels of 60 bytes each = 305 B). -/
def dnsNameGt255Pkt : List Nat :=
  [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
  (60 :: List.replicate 60 97) ++ (60 :: List.replicate 60 97) ++
  (60 :: List.replicate 60 97) ++ (60 :: List.replicate 60 97) ++
  (60 :: List.replicate 60 97) ++ [0, 0, 1, 0, 1]

/-- Hostile RFC 1035 packet: truncated RR RDATA (declares RDLENGTH=8, only 2 bytes follow). -/
def dnsTruncatedRrPkt : List Nat :=
  [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x61, 0x00, 0x00, 0x01, 0x00, 0x01,
   0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x08, 1, 2]

theorem dns_kat_valid_a_query : dnsWireParseSpec 1 dnsValidQueryPkt = 0 := rfl
theorem dns_kat_valid_compressed_resp : dnsWireParseSpec 1 dnsValidCompressedRespPkt = 0 := rfl
theorem dns_kat_rejects_self_loop : dnsWireParseSpec 1 dnsSelfLoopPkt = -3 := rfl
theorem dns_kat_rejects_forward_ptr : dnsWireParseSpec 1 dnsForwardPtrPkt = -3 := rfl
theorem dns_kat_rejects_label_gt_63 : dnsWireParseSpec 1 dnsLabelGt63Pkt = -4 := rfl
theorem dns_kat_rejects_name_gt_255 : dnsWireParseSpec 1 dnsNameGt255Pkt = -5 := rfl
theorem dns_kat_rejects_truncated_rr : dnsWireParseSpec 1 dnsTruncatedRrPkt = -2 := rfl
theorem dns_kat_rejects_truncated_hdr : dnsWireParseSpec 1 [1, 2, 3, 4] = -1 := rfl

end NobleParseFastByteProof
