import NobleCoreWasmT2Sem

/-!
# Full WebAssembly 1.0 Module Binary Semantics, Linear-Memory Bounds & 64-to-32 Wrap Guard

Pure Lean 4.35 formalization (`0 sorryAx`, `0 native_decide`, `0 bv_decide`, axioms strictly
`⊆ ["propext", "Classical.choice", "Quot.sound"]`) extending `NobleCoreWasmT2Sem` without
duplicating any core types:

1. **Exact 5th-Byte ULEB128 Enforcement & Roundtrip**:
   Reuses `NobleCoreWasmT2Sem.decodeUleb128`, proves canonical `encodeUleb128`/`decodeUleb128`
   roundtrip for all `v < 2^32`, AND universally proves that any 5th byte `≥ 0x10` is rejected
   fail-closed with `none`.
2. **Linear-Memory Bounds Model (`WasmLinearMem`)**:
   64 KiB pages (`pageSize = 65536`), 4 GiB WASM32 ceiling (`maxPages ≤ 65536`), pre-wrap
   mathematical bounds predicate `inBounds addr width memPages`, proving every checked 32-bit
   and 64-bit load/store satisfies `addr + width ≤ memPages * 65536` and traps fail-closed
   out-of-bounds (`none`), plus load-after-store and disjoint-frame preservation theorems.
3. **64-to-32 Index-Wrap Guard (`i32.wrap_i64`, Opcode `0xA7`)**:
   Models guarded vs unguarded 64-bit-to-32-bit index narrowing (`i64Upper32Zero`,
   `checkedWrapI64Index`, bytecode `checkI64IndexWrapSafe`), proving guarded indices never
   truncate or alias across `2^32` while unguarded `i32.wrap_i64` (`0xA7`) is rejected
   fail-closed by the module validator.
4. **Full `.wasm` 1.0 Binary Header & Ordered Section Encoder/Decoder**:
   Magic `00 61 73 6D`, version `01 00 00 00`, strictly increasing non-duplicate sections:
   Type (`id = 1`), Import (`id = 2`, gated by `WasmCapabilityPolicy`), Function (`id = 3`),
   Memory (`id = 5`, `minPages ≤ maxPages ≤ 65536`), Export (`id = 7`, bounds-checked),
   Code (`id = 10`, size-prefixed locals + body), with universal roundtrip theorem
   `decodeWasmModule_encodeWasmModule`.
5. **End-to-End Soundness (`validateWasmModule_sound`) & Certified Full `.wasm` Binaries**:
   Connects full `.wasm` binary bytes directly to `NobleCoreWasmT2Sem.validateCoreToWasmT2_sound`,
   stamps `canonicalWasmT2Boundary` (`T2_WASM_BYTECODE`, `hostWasmJitOutsideLeanTcb = true`),
   certifies full `.wasm` binaries wrapping `wasmMod_vec_push_status_u32` and
   `wasmMod_frame_step_status`, and proves all 6 fail-closed negative controls.
-/

namespace NobleCoreWasmModuleSem

open NobleCoreWasmT2Sem

/-! ## 1. Exact 5th-Byte ULEB128 Encoder, Roundtrip & Overflow Rejection -/

/-- Exact 32-bit unsigned ceiling (`2^32 = 4294967296`). -/
def WASM_U32_LIMIT : Nat := 4294967296

/-- Canonical unsigned 32-bit LEB128 encoder (1 to 5 bytes, 5th byte strictly `≤ 0x0f`). -/
def encodeUleb128 (v : Nat) : List UInt8 :=
  if v < 128 then
    [UInt8.ofNat v]
  else if v < 16384 then
    [UInt8.ofNat ((v % 128) + 128),
     UInt8.ofNat (v / 128)]
  else if v < 2097152 then
    [UInt8.ofNat ((v % 128) + 128),
     UInt8.ofNat (((v / 128) % 128) + 128),
     UInt8.ofNat (v / 16384)]
  else if v < 268435456 then
    [UInt8.ofNat ((v % 128) + 128),
     UInt8.ofNat (((v / 128) % 128) + 128),
     UInt8.ofNat (((v / 16384) % 128) + 128),
     UInt8.ofNat (v / 2097152)]
  else
    [UInt8.ofNat ((v % 128) + 128),
     UInt8.ofNat (((v / 128) % 128) + 128),
     UInt8.ofNat (((v / 16384) % 128) + 128),
     UInt8.ofNat (((v / 2097152) % 128) + 128),
     UInt8.ofNat ((v / 268435456) % 16)]

theorem encodeUleb128_length_le_5 (v : Nat) : (encodeUleb128 v).length ≤ 5 := by
  unfold encodeUleb128
  by_cases h1 : v < 128
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v < 16384
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v < 2097152
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v < 268435456
        · simp [h4]
        · simp [h4]

private theorem nat_lor_shift_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hComm : a + b * 2 ^ k = 2 ^ k * b + a := by rw [Nat.add_comm, Nat.mul_comm]
  rw [hComm, Nat.testBit_two_pow_mul_add b ha i]
  by_cases hi : i < k
  · have hNotGe : ¬ (i ≥ k) := by omega
    simp [hi, hNotGe]
  · have hGe : i ≥ k := by omega
    have haLt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hGe)
    have haBit : a.testBit i = false := Nat.testBit_lt_two_pow haLt
    simp [hi, hGe, haBit]

private theorem nat_land_7f_eq_mod (x : Nat) : (x &&& 0x7F) = x % 128 := by
  have h : (0x7F : Nat) = 2 ^ 7 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_land_80_lt_128 (x : Nat) (hx : x < 128) : (x &&& 0x80) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 7
  · have h80 : (0x80 : Nat).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [h80]
  · have hPow : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
    have hxBit : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hPow)
    simp [hxBit]

private theorem nat_land_80_add_128 (x : Nat) (hx : x < 128) : ((x + 128) &&& 0x80) = 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hAdd : x + 128 = 2 ^ 7 * 1 + x := by omega
  rw [hAdd, Nat.testBit_two_pow_mul_add 1 hx i]
  by_cases h7 : i = 7
  · subst h7; rfl
  · have h80 : (0x80 : Nat).testBit i = false := by
      by_cases hlt : i < 8
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x80 : Nat) < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
    simp [h80]

private theorem nat_land_f0_lt_16 (x : Nat) (hx : x < 16) : (x &&& 0xF0) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 4
  · have hf0 : (0xF0 : Nat).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    simp [hf0]
  · have hPow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)
    have hxBit : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hPow)
    simp [hxBit]

private theorem nat_land_f0_ne_zero_of_ge_16 (x : Nat) (hLo : 16 ≤ x) (hHi : x < 128) :
    (x &&& 0xF0) ≠ 0 := by
  intro hZero
  have hQPos : 1 ≤ x / 16 := by omega
  have hQLt : x / 16 < 8 := by omega
  have hBit : ∃ k, k < 3 ∧ (x / 16).testBit k = true := by
    have : x / 16 = 1 ∨ x / 16 = 2 ∨ x / 16 = 3 ∨ x / 16 = 4 ∨
           x / 16 = 5 ∨ x / 16 = 6 ∨ x / 16 = 7 := by omega
    rcases this with h | h | h | h | h | h | h
    · exact ⟨0, by omega, by rw [h]; rfl⟩
    · exact ⟨1, by omega, by rw [h]; rfl⟩
    · exact ⟨0, by omega, by rw [h]; rfl⟩
    · exact ⟨2, by omega, by rw [h]; rfl⟩
    · exact ⟨0, by omega, by rw [h]; rfl⟩
    · exact ⟨1, by omega, by rw [h]; rfl⟩
    · exact ⟨0, by omega, by rw [h]; rfl⟩
  rcases hBit with ⟨k, hk, htk⟩
  have hTest := congrArg (fun n => n.testBit (k + 4)) hZero
  rw [Nat.testBit_and, Nat.zero_testBit] at hTest
  have hXBit : x.testBit (k + 4) = true := by
    rw [Nat.testBit_add]; exact htk
  have hF0Bit : (0xF0 : Nat).testBit (k + 4) = true := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  rw [hXBit, hF0Bit] at hTest
  exact absurd hTest (by decide)

private theorem uint8_ofNat_toNat_lt (n : Nat) (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

/-- **Universal 5th-Byte ULEB128 Overflow Rejection (`decodeUleb128_fifth_byte_overflow_rejected`)**:
    For ANY 4 continuation bytes `b0..b3` and ANY 5th byte `b4 ≥ 0x10` (whether bit 7 is set
    for >5 bytes OR bits 4..6 are non-zero for 33-bit overflow), `NobleCoreWasmT2Sem.decodeUleb128`
    rejects fail-closed with `none`. -/
theorem decodeUleb128_fifth_byte_overflow_rejected
    (b0 b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (h0 : (b0.toNat &&& 0x80) ≠ 0)
    (h1 : (b1.toNat &&& 0x80) ≠ 0)
    (h2 : (b2.toNat &&& 0x80) ≠ 0)
    (h3 : (b3.toNat &&& 0x80) ≠ 0)
    (h4 : 0x10 ≤ b4.toNat) :
    decodeUleb128 (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = none := by
  have hb0 : ((b0.toNat &&& 0x80) == 0) = false := beq_false_of_ne h0
  have hb1 : ((b1.toNat &&& 0x80) == 0) = false := beq_false_of_ne h1
  have hb2 : ((b2.toNat &&& 0x80) == 0) = false := beq_false_of_ne h2
  have hb3 : ((b3.toNat &&& 0x80) == 0) = false := beq_false_of_ne h3
  unfold decodeUleb128
  simp only [decodeUleb128Aux, hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
  by_cases hCont : (b4.toNat &&& 0x80) = 0
  · have hLt128 : b4.toNat < 128 := by
      have hLt256 : b4.toNat < 256 := b4.toNat_lt
      by_cases hLt : b4.toNat < 128
      · exact hLt
      · exfalso
        have hSub : b4.toNat = (b4.toNat - 128) + 128 := by omega
        have hLow : b4.toNat - 128 < 128 := by omega
        rw [hSub, nat_land_80_add_128 (b4.toNat - 128) hLow] at hCont
        omega
    have hF0Ne : (b4.toNat &&& 0xF0) ≠ 0 := nat_land_f0_ne_zero_of_ge_16 b4.toNat h4 hLt128
    have hContT : ((b4.toNat &&& 0x80) == 0) = true := beq_iff_eq.mpr hCont
    have hF0T : ((b4.toNat &&& 0xF0) != 0) = true := by
      simp [bne, beq_false_of_ne hF0Ne]
    simp [hContT, hF0T]
  · have hContF : ((b4.toNat &&& 0x80) == 0) = false := beq_false_of_ne hCont
    simp [hContF]

/-- Every accepted 5-byte ULEB128 sequence MUST have 5th byte `≤ 0x0f` and value `< 2^32`. -/
theorem decodeUleb128_five_byte_valid_upper_bound
    (b0 b1 b2 b3 b4 : UInt8) (rest rest' : List UInt8) (v : Nat)
    (h0 : (b0.toNat &&& 0x80) ≠ 0)
    (h1 : (b1.toNat &&& 0x80) ≠ 0)
    (h2 : (b2.toNat &&& 0x80) ≠ 0)
    (h3 : (b3.toNat &&& 0x80) ≠ 0)
    (hDec : decodeUleb128 (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = some (v, rest')) :
    b4.toNat ≤ 0x0f ∧ v < WASM_U32_LIMIT := by
  have hLt : v < WASM_U32_LIMIT := decodeUleb128_lt_u32 _ v rest' hDec
  refine ⟨?_, hLt⟩
  by_cases hLe : b4.toNat ≤ 0x0f
  · exact hLe
  · exfalso
    have hGe : 0x10 ≤ b4.toNat := by omega
    have hNone := decodeUleb128_fifth_byte_overflow_rejected b0 b1 b2 b3 b4 rest h0 h1 h2 h3 hGe
    rw [hNone] at hDec
    cases hDec

/-- **Universal ULEB128 Encode/Decode Roundtrip (`decodeUleb128_encodeUleb128`)**:
    For EVERY `v < 2^32` and EVERY trailing byte stream `rest`, encoding then decoding recovers
    exact `(v, rest)`. -/
theorem decodeUleb128_encodeUleb128 (v : Nat) (hv : v < WASM_U32_LIMIT) (rest : List UInt8) :
    decodeUleb128 (encodeUleb128 v ++ rest) = some (v, rest) := by
  unfold WASM_U32_LIMIT at hv
  unfold encodeUleb128 decodeUleb128
  by_cases h1 : v < 128
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, decodeUleb128Aux]
    have hByte : (UInt8.ofNat v).toNat = v := uint8_ofNat_toNat_lt v (by omega)
    have hLow : (v &&& 0x7F) = v := by rw [nat_land_7f_eq_mod, Nat.mod_eq_of_lt h1]
    have h80 : ((v &&& 0x80) == 0) = true := by rw [nat_land_80_lt_128 v h1]; rfl
    have hAcc : (0 ||| (v <<< 0)) = v := by simp
    simp only [hByte, hLow, h80, hAcc, hv, ↓reduceIte,
      show ((4 == 0) && ((v &&& 0xF0) != 0)) = false from rfl, Bool.false_eq_true]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v < 16384
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      let d0 := v % 128
      let d1 := v / 128
      have hd0 : d0 < 128 := Nat.mod_lt v (by decide)
      have hd1 : d1 < 128 := by omega
      have hB0 : (UInt8.ofNat (d0 + 128)).toNat = d0 + 128 := uint8_ofNat_toNat_lt _ (by omega)
      have hB1 : (UInt8.ofNat d1).toNat = d1 := uint8_ofNat_toNat_lt _ (by omega)
      have hLow0 : ((d0 + 128) &&& 0x7F) = d0 := by rw [nat_land_7f_eq_mod]; omega
      have h80_0 : (((d0 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d0 hd0]; rfl
      have hLow1 : (d1 &&& 0x7F) = d1 := by rw [nat_land_7f_eq_mod, Nat.mod_eq_of_lt hd1]
      have h80_1 : ((d1 &&& 0x80) == 0) = true := by rw [nat_land_80_lt_128 d1 hd1]; rfl
      have hAcc0 : (0 ||| (d0 <<< 0)) = d0 := by simp
      have hAcc1 : (d0 ||| (d1 <<< 7)) = v := by
        rw [nat_lor_shift_eq_add d0 d1 7 hd0]; omega
      unfold decodeUleb128Aux
      dsimp only
      rw [hB0, hLow0, h80_0, hAcc0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold decodeUleb128Aux
      dsimp only
      rw [hB1, hLow1, h80_1, hAcc1]
      simp only [↓reduceIte, hv, show ((3 == 0) && ((d1 &&& 0xF0) != 0)) = false from rfl,
        Bool.false_eq_true]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v < 2097152
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        let d0 := v % 128
        let d1 := (v / 128) % 128
        let d2 := v / 16384
        have hd0 : d0 < 128 := Nat.mod_lt _ (by decide)
        have hd1 : d1 < 128 := Nat.mod_lt _ (by decide)
        have hd2 : d2 < 128 := by omega
        have hB0 : (UInt8.ofNat (d0 + 128)).toNat = d0 + 128 := uint8_ofNat_toNat_lt _ (by omega)
        have hB1 : (UInt8.ofNat (d1 + 128)).toNat = d1 + 128 := uint8_ofNat_toNat_lt _ (by omega)
        have hB2 : (UInt8.ofNat d2).toNat = d2 := uint8_ofNat_toNat_lt _ (by omega)
        have hLow0 : ((d0 + 128) &&& 0x7F) = d0 := by rw [nat_land_7f_eq_mod]; omega
        have h80_0 : (((d0 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d0 hd0]; rfl
        have hLow1 : ((d1 + 128) &&& 0x7F) = d1 := by rw [nat_land_7f_eq_mod]; omega
        have h80_1 : (((d1 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d1 hd1]; rfl
        have hLow2 : (d2 &&& 0x7F) = d2 := by rw [nat_land_7f_eq_mod, Nat.mod_eq_of_lt hd2]
        have h80_2 : ((d2 &&& 0x80) == 0) = true := by rw [nat_land_80_lt_128 d2 hd2]; rfl
        have hAcc0 : (0 ||| (d0 <<< 0)) = d0 := by simp
        have hAcc1 : (d0 ||| (d1 <<< 7)) = d0 + d1 * 128 := by
          simpa using nat_lor_shift_eq_add d0 d1 7 hd0
        have hAcc2 : ((d0 + d1 * 128) ||| (d2 <<< 14)) = v := by
          rw [nat_lor_shift_eq_add (d0 + d1 * 128) d2 14 (by omega)]; omega
        unfold decodeUleb128Aux; dsimp only; rw [hB0, hLow0, h80_0, hAcc0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold decodeUleb128Aux; dsimp only; rw [hB1, hLow1, h80_1, hAcc1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold decodeUleb128Aux; dsimp only; rw [hB2, hLow2, h80_2, hAcc2]
        simp only [↓reduceIte, hv, show ((2 == 0) && ((d2 &&& 0xF0) != 0)) = false from rfl,
          Bool.false_eq_true]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v < 268435456
        · simp only [h4, ↓reduceIte, List.cons_append, List.nil_append]
          let d0 := v % 128
          let d1 := (v / 128) % 128
          let d2 := (v / 16384) % 128
          let d3 := v / 2097152
          have hd0 : d0 < 128 := Nat.mod_lt _ (by decide)
          have hd1 : d1 < 128 := Nat.mod_lt _ (by decide)
          have hd2 : d2 < 128 := Nat.mod_lt _ (by decide)
          have hd3 : d3 < 128 := by omega
          have hB0 : (UInt8.ofNat (d0 + 128)).toNat = d0 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB1 : (UInt8.ofNat (d1 + 128)).toNat = d1 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB2 : (UInt8.ofNat (d2 + 128)).toNat = d2 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB3 : (UInt8.ofNat d3).toNat = d3 := uint8_ofNat_toNat_lt _ (by omega)
          have hLow0 : ((d0 + 128) &&& 0x7F) = d0 := by rw [nat_land_7f_eq_mod]; omega
          have h80_0 : (((d0 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d0 hd0]; rfl
          have hLow1 : ((d1 + 128) &&& 0x7F) = d1 := by rw [nat_land_7f_eq_mod]; omega
          have h80_1 : (((d1 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d1 hd1]; rfl
          have hLow2 : ((d2 + 128) &&& 0x7F) = d2 := by rw [nat_land_7f_eq_mod]; omega
          have h80_2 : (((d2 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d2 hd2]; rfl
          have hLow3 : (d3 &&& 0x7F) = d3 := by rw [nat_land_7f_eq_mod, Nat.mod_eq_of_lt hd3]
          have h80_3 : ((d3 &&& 0x80) == 0) = true := by rw [nat_land_80_lt_128 d3 hd3]; rfl
          have hAcc0 : (0 ||| (d0 <<< 0)) = d0 := by simp
          have hAcc1 : (d0 ||| (d1 <<< 7)) = d0 + d1 * 128 := by
            simpa using nat_lor_shift_eq_add d0 d1 7 hd0
          have hAcc2 : ((d0 + d1 * 128) ||| (d2 <<< 14)) = d0 + d1 * 128 + d2 * 16384 := by
            simpa using nat_lor_shift_eq_add (d0 + d1 * 128) d2 14 (by omega)
          have hAcc3 : ((d0 + d1 * 128 + d2 * 16384) ||| (d3 <<< 21)) = v := by
            rw [nat_lor_shift_eq_add (d0 + d1 * 128 + d2 * 16384) d3 21 (by omega)]; omega
          unfold decodeUleb128Aux; dsimp only; rw [hB0, hLow0, h80_0, hAcc0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB1, hLow1, h80_1, hAcc1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB2, hLow2, h80_2, hAcc2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB3, hLow3, h80_3, hAcc3]
          simp only [↓reduceIte, hv, show ((1 == 0) && ((d3 &&& 0xF0) != 0)) = false from rfl,
            Bool.false_eq_true]
        · simp only [h4, ↓reduceIte, List.cons_append, List.nil_append]
          let d0 := v % 128
          let d1 := (v / 128) % 128
          let d2 := (v / 16384) % 128
          let d3 := (v / 2097152) % 128
          let d4 := (v / 268435456) % 16
          have hd0 : d0 < 128 := Nat.mod_lt _ (by decide)
          have hd1 : d1 < 128 := Nat.mod_lt _ (by decide)
          have hd2 : d2 < 128 := Nat.mod_lt _ (by decide)
          have hd3 : d3 < 128 := Nat.mod_lt _ (by decide)
          have hd4 : d4 < 16 := Nat.mod_lt _ (by decide)
          have hd4Eq : d4 = v / 268435456 := Nat.mod_eq_of_lt (by omega)
          have hB0 : (UInt8.ofNat (d0 + 128)).toNat = d0 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB1 : (UInt8.ofNat (d1 + 128)).toNat = d1 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB2 : (UInt8.ofNat (d2 + 128)).toNat = d2 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB3 : (UInt8.ofNat (d3 + 128)).toNat = d3 + 128 := uint8_ofNat_toNat_lt _ (by omega)
          have hB4 : (UInt8.ofNat d4).toNat = d4 := uint8_ofNat_toNat_lt _ (by omega)
          have hLow0 : ((d0 + 128) &&& 0x7F) = d0 := by rw [nat_land_7f_eq_mod]; omega
          have h80_0 : (((d0 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d0 hd0]; rfl
          have hLow1 : ((d1 + 128) &&& 0x7F) = d1 := by rw [nat_land_7f_eq_mod]; omega
          have h80_1 : (((d1 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d1 hd1]; rfl
          have hLow2 : ((d2 + 128) &&& 0x7F) = d2 := by rw [nat_land_7f_eq_mod]; omega
          have h80_2 : (((d2 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d2 hd2]; rfl
          have hLow3 : ((d3 + 128) &&& 0x7F) = d3 := by rw [nat_land_7f_eq_mod]; omega
          have h80_3 : (((d3 + 128) &&& 0x80) == 0) = false := by rw [nat_land_80_add_128 d3 hd3]; rfl
          have hLow4 : (d4 &&& 0x7F) = d4 := by rw [nat_land_7f_eq_mod, Nat.mod_eq_of_lt (by omega)]
          have h80_4 : ((d4 &&& 0x80) == 0) = true := by rw [nat_land_80_lt_128 d4 (by omega)]; rfl
          have hF0_4 : ((d4 &&& 0xF0) != 0) = false := by rw [nat_land_f0_lt_16 d4 hd4]; rfl
          have hAcc0 : (0 ||| (d0 <<< 0)) = d0 := by simp
          have hAcc1 : (d0 ||| (d1 <<< 7)) = d0 + d1 * 128 := by
            simpa using nat_lor_shift_eq_add d0 d1 7 hd0
          have hAcc2 : ((d0 + d1 * 128) ||| (d2 <<< 14)) = d0 + d1 * 128 + d2 * 16384 := by
            simpa using nat_lor_shift_eq_add (d0 + d1 * 128) d2 14 (by omega)
          have hAcc3 : ((d0 + d1 * 128 + d2 * 16384) ||| (d3 <<< 21)) =
              d0 + d1 * 128 + d2 * 16384 + d3 * 2097152 := by
            simpa using nat_lor_shift_eq_add (d0 + d1 * 128 + d2 * 16384) d3 21 (by omega)
          have hAcc4 : ((d0 + d1 * 128 + d2 * 16384 + d3 * 2097152) ||| (d4 <<< 28)) = v := by
            rw [nat_lor_shift_eq_add (d0 + d1 * 128 + d2 * 16384 + d3 * 2097152) d4 28 (by omega)]
            omega
          unfold decodeUleb128Aux; dsimp only; rw [hB0, hLow0, h80_0, hAcc0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB1, hLow1, h80_1, hAcc1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB2, hLow2, h80_2, hAcc2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB3, hLow3, h80_3, hAcc3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold decodeUleb128Aux; dsimp only; rw [hB4, hLow4, h80_4, hF0_4, hAcc4]
          simp only [↓reduceIte, hv, Bool.and_false, Bool.false_eq_true]

/-! ## 2. Linear-Memory Bounds Model (`WasmLinearMem`, 64 KiB Pages, 4 GiB Ceiling) -/

/-- WebAssembly 1.0 linear-memory page size: 64 KiB (`65536` bytes). -/
def WASM_PAGE_SIZE : Nat := 65536

/-- WebAssembly 1.0 `wasm32` page ceiling: `65536` pages = 4 GiB (`2^32` bytes). -/
def WASM_MAX_PAGES : Nat := 65536

/-- Linear memory limits descriptor (`minPages` and optional `maxPages`). -/
structure WasmMemLimits where
  minPages : Nat
  maxPages : Option Nat
  deriving DecidableEq, Repr

/-- Enforce WASM 1.0 memory limit invariants: `minPages ≤ maxPages ≤ 65536` (4 GiB ceiling). -/
def WasmMemLimits.valid (lim : WasmMemLimits) : Bool :=
  decide (lim.minPages ≤ WASM_MAX_PAGES) &&
  match lim.maxPages with
  | none => true
  | some mx => decide (lim.minPages ≤ mx && mx ≤ WASM_MAX_PAGES)

theorem wasmMemLimits_valid_4gib_ceiling (lim : WasmMemLimits) (hValid : lim.valid = true) :
    lim.minPages ≤ WASM_MAX_PAGES ∧
    lim.minPages * WASM_PAGE_SIZE ≤ WASM_U32_LIMIT ∧
    (∀ mx, lim.maxPages = some mx →
      lim.minPages ≤ mx ∧ mx ≤ WASM_MAX_PAGES ∧ mx * WASM_PAGE_SIZE ≤ WASM_U32_LIMIT) := by
  unfold WasmMemLimits.valid at hValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
  rcases hValid with ⟨hMin, hMax⟩
  refine ⟨hMin, ?_, ?_⟩
  · unfold WASM_MAX_PAGES WASM_PAGE_SIZE WASM_U32_LIMIT at *; omega
  · intro mx hEq
    rw [hEq] at hMax
    simp only [decide_eq_true_eq] at hMax
    rcases hMax with ⟨hLe, hMx⟩
    refine ⟨hLe, hMx, ?_⟩
    unfold WASM_MAX_PAGES WASM_PAGE_SIZE WASM_U32_LIMIT at *; omega

/-- Byte-addressed WebAssembly 1.0 linear memory model. -/
structure WasmLinearMem where
  pages : Nat
  maxPages : Option Nat
  bytes : Nat → UInt8

/-- Total byte capacity of a linear memory (`pages * 65536`). -/
def WasmLinearMem.byteSize (m : WasmLinearMem) : Nat :=
  m.pages * WASM_PAGE_SIZE

/-- Pre-wrap mathematical linear-memory bounds check: `addr + width ≤ memPages * 65536`. -/
def inBounds (addr width memPages : Nat) : Bool :=
  decide (addr + width ≤ memPages * WASM_PAGE_SIZE)

/-- Total checked effective-address gate: returns `some (base + offset)` iff strictly in bounds,
    else `none` (fail-closed trap). -/
def wasmMemAccessCheck (base offset width : Nat) (mem : WasmLinearMem) : Option Nat :=
  let ea := base + offset
  if inBounds ea width mem.pages then some ea else none

/-- Little-endian 32-bit decode from 4 bytes. -/
def leBytesToU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

/-- Little-endian 64-bit decode from 8 bytes. -/
def leBytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat
    (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
     b4.toNat * 4294967296 + b5.toNat * 1099511627776 +
     b6.toNat * 281474976710656 + b7.toNat * 72057594037927936)

/-- Update a single byte in linear memory. -/
def updateByte (f : Nat → UInt8) (addr : Nat) (b : UInt8) : Nat → UInt8 :=
  fun i => if i == addr then b else f i

/-- Checked 32-bit little-endian linear-memory load (`i32.load`): traps (`none`) out-of-bounds. -/
def wasmMemLoad32 (mem : WasmLinearMem) (base offset : Nat) : Option UInt32 :=
  match wasmMemAccessCheck base offset 4 mem with
  | none => none
  | some ea =>
      some (leBytesToU32 (mem.bytes ea) (mem.bytes (ea + 1))
        (mem.bytes (ea + 2)) (mem.bytes (ea + 3)))

/-- Checked 32-bit little-endian linear-memory store (`i32.store`): traps (`none`) out-of-bounds. -/
def wasmMemStore32 (mem : WasmLinearMem) (base offset : Nat) (val : UInt32) :
    Option WasmLinearMem :=
  match wasmMemAccessCheck base offset 4 mem with
  | none => none
  | some ea =>
      let n := val.toNat
      let f1 := updateByte mem.bytes ea (UInt8.ofNat (n % 256))
      let f2 := updateByte f1 (ea + 1) (UInt8.ofNat ((n / 256) % 256))
      let f3 := updateByte f2 (ea + 2) (UInt8.ofNat ((n / 65536) % 256))
      let f4 := updateByte f3 (ea + 3) (UInt8.ofNat ((n / 16777216) % 256))
      some { mem with bytes := f4 }

/-- Checked 64-bit little-endian linear-memory load (`i64.load`): traps (`none`) out-of-bounds. -/
def wasmMemLoad64 (mem : WasmLinearMem) (base offset : Nat) : Option UInt64 :=
  match wasmMemAccessCheck base offset 8 mem with
  | none => none
  | some ea =>
      some (leBytesToU64 (mem.bytes ea) (mem.bytes (ea + 1))
        (mem.bytes (ea + 2)) (mem.bytes (ea + 3))
        (mem.bytes (ea + 4)) (mem.bytes (ea + 5))
        (mem.bytes (ea + 6)) (mem.bytes (ea + 7)))

/-- Checked 64-bit little-endian linear-memory store (`i64.store`): traps (`none`) out-of-bounds. -/
def wasmMemStore64 (mem : WasmLinearMem) (base offset : Nat) (val : UInt64) :
    Option WasmLinearMem :=
  match wasmMemAccessCheck base offset 8 mem with
  | none => none
  | some ea =>
      let n := val.toNat
      let f1 := updateByte mem.bytes ea (UInt8.ofNat (n % 256))
      let f2 := updateByte f1 (ea + 1) (UInt8.ofNat ((n / 256) % 256))
      let f3 := updateByte f2 (ea + 2) (UInt8.ofNat ((n / 65536) % 256))
      let f4 := updateByte f3 (ea + 3) (UInt8.ofNat ((n / 16777216) % 256))
      let f5 := updateByte f4 (ea + 4) (UInt8.ofNat ((n / 4294967296) % 256))
      let f6 := updateByte f5 (ea + 5) (UInt8.ofNat ((n / 1099511627776) % 256))
      let f7 := updateByte f6 (ea + 6) (UInt8.ofNat ((n / 281474976710656) % 256))
      let f8 := updateByte f7 (ea + 7) (UInt8.ofNat ((n / 72057594037927936) % 256))
      some { mem with bytes := f8 }

theorem wasmMemLoad32_inBounds (mem : WasmLinearMem) (base offset : Nat) (v : UInt32)
    (h : wasmMemLoad32 mem base offset = some v) :
    base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE := by
  unfold wasmMemLoad32 wasmMemAccessCheck inBounds at h
  dsimp only at h
  by_cases hB : base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE
  · exact hB
  · simp [decide_eq_false hB] at h

theorem wasmMemLoad32_oob_traps (mem : WasmLinearMem) (base offset : Nat)
    (hOob : mem.pages * WASM_PAGE_SIZE < base + offset + 4) :
    wasmMemLoad32 mem base offset = none := by
  unfold wasmMemLoad32 wasmMemAccessCheck inBounds
  have hFalse : decide (base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE) = false :=
    decide_eq_false (by omega)
  simp [hFalse]

theorem wasmMemStore32_inBounds (mem mem' : WasmLinearMem) (base offset : Nat) (v : UInt32)
    (h : wasmMemStore32 mem base offset v = some mem') :
    base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE ∧ mem'.pages = mem.pages := by
  unfold wasmMemStore32 wasmMemAccessCheck inBounds at h
  dsimp only at h
  by_cases hB : base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE
  · simp only [decide_eq_true hB, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hB, rfl⟩
  · simp [decide_eq_false hB] at h

theorem wasmMemStore32_oob_traps (mem : WasmLinearMem) (base offset : Nat) (v : UInt32)
    (hOob : mem.pages * WASM_PAGE_SIZE < base + offset + 4) :
    wasmMemStore32 mem base offset v = none := by
  unfold wasmMemStore32 wasmMemAccessCheck inBounds
  have hFalse : decide (base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE) = false :=
    decide_eq_false (by omega)
  simp [hFalse]

theorem wasmMemLoad64_inBounds (mem : WasmLinearMem) (base offset : Nat) (v : UInt64)
    (h : wasmMemLoad64 mem base offset = some v) :
    base + offset + 8 ≤ mem.pages * WASM_PAGE_SIZE := by
  unfold wasmMemLoad64 wasmMemAccessCheck inBounds at h
  dsimp only at h
  by_cases hB : base + offset + 8 ≤ mem.pages * WASM_PAGE_SIZE
  · exact hB
  · simp [decide_eq_false hB] at h

theorem wasmMemLoad64_oob_traps (mem : WasmLinearMem) (base offset : Nat)
    (hOob : mem.pages * WASM_PAGE_SIZE < base + offset + 8) :
    wasmMemLoad64 mem base offset = none := by
  unfold wasmMemLoad64 wasmMemAccessCheck inBounds
  have hFalse : decide (base + offset + 8 ≤ mem.pages * WASM_PAGE_SIZE) = false :=
    decide_eq_false (by omega)
  simp [hFalse]

theorem wasmMemStore64_inBounds (mem mem' : WasmLinearMem) (base offset : Nat) (v : UInt64)
    (h : wasmMemStore64 mem base offset v = some mem') :
    base + offset + 8 ≤ mem.pages * WASM_PAGE_SIZE ∧ mem'.pages = mem.pages := by
  unfold wasmMemStore64 wasmMemAccessCheck inBounds at h
  dsimp only at h
  by_cases hB : base + offset + 8 ≤ mem.pages * WASM_PAGE_SIZE
  · simp only [decide_eq_true hB, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hB, rfl⟩
  · simp [decide_eq_false hB] at h

theorem wasmMemStore64_oob_traps (mem : WasmLinearMem) (base offset : Nat) (v : UInt64)
    (hOob : mem.pages * WASM_PAGE_SIZE < base + offset + 8) :
    wasmMemStore64 mem base offset v = none := by
  unfold wasmMemStore64 wasmMemAccessCheck inBounds
  have hFalse : decide (base + offset + 8 ≤ mem.pages * WASM_PAGE_SIZE) = false :=
    decide_eq_false (by omega)
  simp [hFalse]

theorem wasmMemLoad32_store32_same (mem mem' : WasmLinearMem) (base offset : Nat) (v : UInt32)
    (hStore : wasmMemStore32 mem base offset v = some mem') :
    wasmMemLoad32 mem' base offset = some v := by
  have ⟨hBounds, hPages⟩ := wasmMemStore32_inBounds mem mem' base offset v hStore
  unfold wasmMemStore32 wasmMemAccessCheck inBounds at hStore
  have hTrue : decide (base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE) = true :=
    decide_eq_true hBounds
  simp only [hTrue, ↓reduceIte, Option.some.injEq] at hStore
  subst hStore
  unfold wasmMemLoad32 wasmMemAccessCheck inBounds
  simp only [hTrue, ↓reduceIte, Option.some.injEq, leBytesToU32, updateByte]
  have hNe01 : (base + offset == base + offset + 1) = false := beq_false_of_ne (by omega)
  have hNe02 : (base + offset == base + offset + 2) = false := beq_false_of_ne (by omega)
  have hNe03 : (base + offset == base + offset + 3) = false := beq_false_of_ne (by omega)
  have hNe12 : (base + offset + 1 == base + offset + 2) = false := beq_false_of_ne (by omega)
  have hNe13 : (base + offset + 1 == base + offset + 3) = false := beq_false_of_ne (by omega)
  have hNe23 : (base + offset + 2 == base + offset + 3) = false := beq_false_of_ne (by omega)
  simp only [beq_self_eq_true, ↓reduceIte, hNe01, hNe02, hNe03, hNe12, hNe13, hNe23,
    Bool.false_eq_true]
  have hb0 : (UInt8.ofNat (v.toNat % 256)).toNat = v.toNat % 256 :=
    uint8_ofNat_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb1 : (UInt8.ofNat ((v.toNat / 256) % 256)).toNat = (v.toNat / 256) % 256 :=
    uint8_ofNat_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb2 : (UInt8.ofNat ((v.toNat / 65536) % 256)).toNat = (v.toNat / 65536) % 256 :=
    uint8_ofNat_toNat_lt _ (Nat.mod_lt _ (by decide))
  have hb3 : (UInt8.ofNat ((v.toNat / 16777216) % 256)).toNat = (v.toNat / 16777216) % 256 :=
    uint8_ofNat_toNat_lt _ (Nat.mod_lt _ (by decide))
  rw [hb0, hb1, hb2, hb3]
  have hVlt : v.toNat < 4294967296 := v.toNat_lt
  have hRecon : v.toNat % 256 + (v.toNat / 256) % 256 * 256 +
      (v.toNat / 65536) % 256 * 65536 + (v.toNat / 16777216) % 256 * 16777216 = v.toNat := by
    omega
  rw [hRecon]
  exact UInt32.ofNat_toNat

theorem wasmMemStore32_disjoint_preserves (mem mem' : WasmLinearMem)
    (b1 o1 b2 o2 : Nat) (v : UInt32)
    (hStore : wasmMemStore32 mem b1 o1 v = some mem')
    (hDisj : b1 + o1 + 4 ≤ b2 + o2 ∨ b2 + o2 + 4 ≤ b1 + o1) :
    wasmMemLoad32 mem' b2 o2 = wasmMemLoad32 mem b2 o2 := by
  have ⟨hBounds, _⟩ := wasmMemStore32_inBounds mem mem' b1 o1 v hStore
  unfold wasmMemStore32 wasmMemAccessCheck inBounds at hStore
  have hTrue : decide (b1 + o1 + 4 ≤ mem.pages * WASM_PAGE_SIZE) = true :=
    decide_eq_true hBounds
  simp only [hTrue, ↓reduceIte, Option.some.injEq] at hStore
  subst hStore
  unfold wasmMemLoad32 wasmMemAccessCheck inBounds
  dsimp only
  by_cases hB2 : b2 + o2 + 4 ≤ mem.pages * WASM_PAGE_SIZE
  · simp only [decide_eq_true hB2, ↓reduceIte, Option.some.injEq]
    have hByte : ∀ k, k < 4 →
        (updateByte
          (updateByte
            (updateByte
              (updateByte mem.bytes (b1 + o1) (UInt8.ofNat (v.toNat % 256)))
              (b1 + o1 + 1) (UInt8.ofNat ((v.toNat / 256) % 256)))
            (b1 + o1 + 2) (UInt8.ofNat ((v.toNat / 65536) % 256)))
          (b1 + o1 + 3) (UInt8.ofNat ((v.toNat / 16777216) % 256))) (b2 + o2 + k) =
        mem.bytes (b2 + o2 + k) := by
      intro k hk
      unfold updateByte
      have h0 : (b2 + o2 + k == b1 + o1) = false := beq_false_of_ne (by omega)
      have h1 : (b2 + o2 + k == b1 + o1 + 1) = false := beq_false_of_ne (by omega)
      have h2 : (b2 + o2 + k == b1 + o1 + 2) = false := beq_false_of_ne (by omega)
      have h3 : (b2 + o2 + k == b1 + o1 + 3) = false := beq_false_of_ne (by omega)
      simp [h0, h1, h2, h3]
    have e0 := hByte 0 (by omega)
    have e1 := hByte 1 (by omega)
    have e2 := hByte 2 (by omega)
    have e3 := hByte 3 (by omega)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, e3]
  · simp only [decide_eq_false hB2, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. 64-to-32 Index-Wrap Guard (`i32.wrap_i64` Opcode `0xA7`) & Extended Body Decoder -/

/-- Raw WebAssembly `i32.wrap_i64` (`0xA7`) narrowing semantics (`idx64 mod 2^32`). -/
def wrapI64ToI32 (idx64 : UInt64) : UInt32 :=
  idx64.toUInt32

/-- Explicit upper-32-bit zero guard (`(idx64 >>> 32) == 0`). -/
def i64Upper32Zero (idx64 : UInt64) : Bool :=
  (idx64 >>> 32) == 0

/-- Guarded 64-to-32 index narrowing: succeeds iff upper 32 bits are zero (`idx64 < 2^32`). -/
def checkedWrapI64Index (idx64 : UInt64) : Option UInt32 :=
  if i64Upper32Zero idx64 then some (wrapI64ToI32 idx64) else none

/-- Guarded 64-bit linear-memory load: narrows via `checkedWrapI64Index` before `wasmMemLoad32`. -/
def guardedMemLoad32FromI64 (mem : WasmLinearMem) (idx64 : UInt64) (offset : Nat) :
    Option UInt32 :=
  match checkedWrapI64Index idx64 with
  | none => none
  | some idx32 => wasmMemLoad32 mem idx32.toNat offset

theorem i64Upper32Zero_iff_lt_u32 (idx64 : UInt64) :
    i64Upper32Zero idx64 = true ↔ idx64.toNat < WASM_U32_LIMIT := by
  unfold i64Upper32Zero WASM_U32_LIMIT
  constructor
  · intro h
    have hEq : (idx64 >>> 32) = 0 := beq_iff_eq.mp h
    have hNat : (idx64 >>> 32).toNat = 0 := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_shiftRight] at hNat
    have hDiv : idx64.toNat / 2 ^ 32 = 0 := by
      simpa [Nat.shiftRight_eq_div_pow] using hNat
    omega
  · intro hLt
    apply beq_iff_eq.mpr
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (idx64 >>> 32).toNat = 0
    rw [UInt64.toNat_shiftRight]
    have hDiv : idx64.toNat / 2 ^ 32 = 0 := Nat.div_eq_of_lt hLt
    simpa [Nat.shiftRight_eq_div_pow] using hDiv

/-- Guarded narrowing NEVER truncates: `idx32.toNat = idx64.toNat`. -/
theorem guarded_wrap_no_truncation (idx64 : UInt64) (idx32 : UInt32)
    (h : checkedWrapI64Index idx64 = some idx32) :
    idx32.toNat = idx64.toNat ∧ idx64.toNat < WASM_U32_LIMIT := by
  unfold checkedWrapI64Index at h
  cases hGuard : i64Upper32Zero idx64 with
  | false => simp [hGuard] at h
  | true =>
      simp only [hGuard, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hLt : idx64.toNat < WASM_U32_LIMIT := (i64Upper32Zero_iff_lt_u32 idx64).mp hGuard
      refine ⟨?_, hLt⟩
      unfold wrapI64ToI32
      rw [UInt64.toNat_toUInt32]
      exact Nat.mod_eq_of_lt hLt

/-- Guarded narrowing NEVER aliases across `2^32` (strict injectivity). -/
theorem guarded_wrap_no_aliasing (a b : UInt64) (wa wb : UInt32)
    (ha : checkedWrapI64Index a = some wa)
    (hb : checkedWrapI64Index b = some wb)
    (hEq : wa = wb) : a = b := by
  have ⟨haNat, _⟩ := guarded_wrap_no_truncation a wa ha
  have ⟨hbNat, _⟩ := guarded_wrap_no_truncation b wb hb
  have hW : wa.toNat = wb.toNat := congrArg UInt32.toNat hEq
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change a.toNat = b.toNat
  omega

/-- Any `idx64 ≥ 2^32` is rejected fail-closed (`none`) by `checkedWrapI64Index`. -/
theorem guarded_wrap_rejects_ge_u32 (idx64 : UInt64) (hGe : WASM_U32_LIMIT ≤ idx64.toNat) :
    checkedWrapI64Index idx64 = none := by
  unfold checkedWrapI64Index
  have hFalse : i64Upper32Zero idx64 = false := by
    cases h : i64Upper32Zero idx64 with
    | false => rfl
    | true =>
        have hLt := (i64Upper32Zero_iff_lt_u32 idx64).mp h
        omega
  simp [hFalse]

/-- Witness that UNGUARDED `i32.wrap_i64` aliases distinct 64-bit indices across 4 GiB. -/
theorem unguarded_wrap_aliases_across_4gib :
    wrapI64ToI32 0 = wrapI64ToI32 (UInt64.ofNat WASM_U32_LIMIT) ∧
    (0 : UInt64) ≠ UInt64.ofNat WASM_U32_LIMIT := by
  decide

/-- End-to-end guarded 64-bit memory load soundness: no 64-to-32 wrap AND strictly in-bounds. -/
theorem guardedMemLoad32FromI64_sound (mem : WasmLinearMem) (idx64 : UInt64)
    (offset : Nat) (v : UInt32)
    (h : guardedMemLoad32FromI64 mem idx64 offset = some v) :
    idx64.toNat < WASM_U32_LIMIT ∧ idx64.toNat + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE := by
  unfold guardedMemLoad32FromI64 at h
  cases hW : checkedWrapI64Index idx64 with
  | none => simp [hW] at h
  | some idx32 =>
      simp only [hW] at h
      have ⟨hNat, hLt⟩ := guarded_wrap_no_truncation idx64 idx32 hW
      have hMem := wasmMemLoad32_inBounds mem idx32.toNat offset v h
      rw [hNat] at hMem
      exact ⟨hLt, hMem⟩

/-- Decode canonical signed 64-bit LEB128 (`s64`, up to 10 bytes, WASM 1.0 §5.2.2). -/
def decodeSleb128_i64Aux : Nat → Nat → Nat → List UInt8 → Option (UInt64 × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, acc, shift, b :: rest =>
      let low := b.toNat &&& 0x7F
      let acc' := acc ||| (low <<< shift)
      let shift' := shift + 7
      if (b.toNat &&& 0x80) == 0 then
        if fuel == 0 then
          let signTop := b.toNat &&& 0x7E
          if signTop == 0x00 || signTop == 0x7E then
            some (UInt64.ofNat (acc' % 18446744073709551616), rest)
          else
            none
        else
          let finalNat :=
            if shift' < 64 && (b.toNat &&& 0x40) != 0 then
              acc' ||| (((1 <<< (64 - shift')) - 1) <<< shift')
            else
              acc'
          some (UInt64.ofNat (finalNat % 18446744073709551616), rest)
      else
        decodeSleb128_i64Aux fuel acc' shift' rest

def decodeSleb128_i64 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  decodeSleb128_i64Aux 10 0 0 bs

/-- Extended WASM 1.0 instruction set wrapping `NobleCoreWasmT2Sem.WasmInstr` (ZERO duplicate
    core constructors) plus linear-memory loads/stores, `i64` guard ops, and `i32.wrap_i64` (`0xA7`). -/
inductive ExtWasmInstr where
  | core (ins : WasmInstr)
  | unreachable
  | ifVoid
  | i64Const (v : UInt64)
  | i64Eqz
  | i64LtU
  | i64GeU
  | i64ShrU
  | i32WrapI64
  | i32Load (align offset : Nat)
  | i32Store (align offset : Nat)
  deriving DecidableEq, Repr

/-- Block-depth-aware extended WASM 1.0 function body decoder (recognizes `0xA7` `i32.wrap_i64`,
    `0x28` `i32.load`, `0x36` `i32.store`, `i64` guard ops, and every `NobleCoreWasmT2Sem.WasmInstr`). -/
def decodeExtWasmBytesAux : Nat → Nat → List UInt8 → Option (List ExtWasmInstr)
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, depth, op :: rest =>
      if op == 0x20 then
        match decodeUleb128 rest with
        | some (idx, rest') =>
            match decodeExtWasmBytesAux fuel depth rest' with
            | some ins => some (.core (.localGet idx) :: ins)
            | none => none
        | none => none
      else if op == 0x41 then
        match decodeSleb128_i32 rest with
        | some (v, rest') =>
            match decodeExtWasmBytesAux fuel depth rest' with
            | some ins => some (.core (.i32Const v) :: ins)
            | none => none
        | none => none
      else if op == 0x42 then
        match decodeSleb128_i64 rest with
        | some (v, rest') =>
            match decodeExtWasmBytesAux fuel depth rest' with
            | some ins => some (.i64Const v :: ins)
            | none => none
        | none => none
      else if op == 0x6A then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .add :: ·)
      else if op == 0x6B then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .sub :: ·)
      else if op == 0x6C then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .mul :: ·)
      else if op == 0x71 then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .band :: ·)
      else if op == 0x73 then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .xor :: ·)
      else if op == 0x46 then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .eq :: ·)
      else if op == 0x49 then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .ltU :: ·)
      else if op == 0x4F then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .geU :: ·)
      else if op == 0x1B then
        (decodeExtWasmBytesAux fuel depth rest).map (.core .select :: ·)
      else if op == 0x00 then
        (decodeExtWasmBytesAux fuel depth rest).map (.unreachable :: ·)
      else if op == 0x04 then
        match rest with
        | 0x40 :: rest' =>
            (decodeExtWasmBytesAux fuel (depth + 1) rest').map (.ifVoid :: ·)
        | _ => none
      else if op == 0x50 then
        (decodeExtWasmBytesAux fuel depth rest).map (.i64Eqz :: ·)
      else if op == 0x53 then
        (decodeExtWasmBytesAux fuel depth rest).map (.i64LtU :: ·)
      else if op == 0x59 then
        (decodeExtWasmBytesAux fuel depth rest).map (.i64GeU :: ·)
      else if op == 0x88 then
        (decodeExtWasmBytesAux fuel depth rest).map (.i64ShrU :: ·)
      else if op == 0xA7 then
        (decodeExtWasmBytesAux fuel depth rest).map (.i32WrapI64 :: ·)
      else if op == 0x28 then
        match decodeUleb128 rest with
        | some (align, rest1) =>
            match decodeUleb128 rest1 with
            | some (offset, rest2) =>
                (decodeExtWasmBytesAux fuel depth rest2).map (.i32Load align offset :: ·)
            | none => none
        | none => none
      else if op == 0x36 then
        match decodeUleb128 rest with
        | some (align, rest1) =>
            match decodeUleb128 rest1 with
            | some (offset, rest2) =>
                (decodeExtWasmBytesAux fuel depth rest2).map (.i32Store align offset :: ·)
            | none => none
        | none => none
      else if op == 0x0B then
        match depth with
        | 0 =>
            match rest with
            | [] => some [.core .endOp]
            | _ => none
        | d + 1 =>
            (decodeExtWasmBytesAux fuel d rest).map (.core .endOp :: ·)
      else
        none

def decodeExtWasmBytes (bs : List UInt8) : Option (List ExtWasmInstr) :=
  decodeExtWasmBytesAux (bs.length + 1) 0 bs

/-- Bytecode-level 64-to-32 index-wrap guard verifier (`checkI64IndexWrapSafe`):
    Permits `i32.wrap_i64` (`0xA7`) ONLY when immediately preceded by the explicit upper-32-bit
    zero trap guard:
      `local.get idx; i64.const 32; i64.shr_u; if (void) unreachable end; local.get idx; i32.wrap_i64`
    Any unguarded `i32.wrap_i64` (`0xA7`) is rejected fail-closed (`false`). -/
def checkI64IndexWrapSafe : List ExtWasmInstr → Bool
  | [] => true
  | .core (.localGet idx) :: .i64Const 32 :: .i64ShrU :: .ifVoid :: .unreachable ::
      .core .endOp :: .core (.localGet idx') :: .i32WrapI64 :: rest =>
      (idx == idx') && checkI64IndexWrapSafe rest
  | .i32WrapI64 :: _ => false
  | _ :: rest => checkI64IndexWrapSafe rest

/-- Every pure `NobleCoreWasmT2Sem.WasmInstr` stream contains no `0xA7` and passes wrap safety. -/
theorem checkI64IndexWrapSafe_pure_core (instrs : List WasmInstr) :
    checkI64IndexWrapSafe (instrs.map .core) = true := by
  induction instrs with
  | nil => rfl
  | cons ins rest ih =>
      cases ins with
      | localGet idx =>
          cases rest with
          | nil => rfl
          | cons ins2 rest2 =>
              simp only [List.map_cons, checkI64IndexWrapSafe]
              exact ih
      | _ =>
          simp only [List.map_cons, checkI64IndexWrapSafe]
          exact ih

/-- Concrete guarded-wrap sequence execution matches `checkedWrapI64Index` exactly. -/
def execGuardedI64WrapBody (idx64 : UInt64) : Option UInt32 :=
  let hi := idx64 >>> 32
  if hi != 0 then none else some (wrapI64ToI32 idx64)

theorem execGuardedI64WrapBody_eq_checked (idx64 : UInt64) :
    execGuardedI64WrapBody idx64 = checkedWrapI64Index idx64 := by
  unfold execGuardedI64WrapBody checkedWrapI64Index i64Upper32Zero
  cases h : ((idx64 >>> 32) == 0) <;> simp [bne, h]

/-- Positive control: canonical guarded `i32.wrap_i64` bytecode decodes and passes
    `checkI64IndexWrapSafe`. -/
def guardedI64WrapBodyBytes : List UInt8 :=
  [0x20, 0x00, 0x42, 0x20, 0x88, 0x04, 0x40, 0x00, 0x0B, 0x20, 0x00, 0xA7, 0x0B]

theorem pos_guarded_i32_wrap_i64_accepted :
    ∃ instrs,
      decodeExtWasmBytes guardedI64WrapBodyBytes = some instrs ∧
      checkI64IndexWrapSafe instrs = true := by
  refine ⟨[
    .core (.localGet 0), .i64Const 32, .i64ShrU, .ifVoid, .unreachable,
    .core .endOp, .core (.localGet 0), .i32WrapI64, .core .endOp
  ], by decide, by decide⟩

/-! ## 4. Full `.wasm` 1.0 Module Binary Format (Encoder, Decoder & Universal Roundtrip) -/

/-- Standard WebAssembly 1.0 magic header `\0asm` (`0x00 0x61 0x73 0x6D`). -/
def WASM_MAGIC : List UInt8 := [0x00, 0x61, 0x73, 0x6D]

/-- Standard WebAssembly 1.0 binary version (`0x01 0x00 0x00 0x00`). -/
def WASM_VERSION : List UInt8 := [0x01, 0x00, 0x00, 0x00]

/-- Standard 8-byte WebAssembly 1.0 binary module preamble. -/
def WASM_HEADER : List UInt8 := WASM_MAGIC ++ WASM_VERSION

/-- Canonical WebAssembly 1.0 section IDs (must appear strictly increasing). -/
def SEC_TYPE : Nat := 1
def SEC_IMPORT : Nat := 2
def SEC_FUNCTION : Nat := 3
def SEC_MEMORY : Nat := 5
def SEC_EXPORT : Nat := 7
def SEC_CODE : Nat := 10

/-- WebAssembly 1.0 integer value types (`i32 = 0x7F`, `i64 = 0x7E`). -/
inductive WasmValType where
  | i32
  | i64
  deriving DecidableEq, Repr

def encodeValType : WasmValType → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E

def decodeValType : List UInt8 → Option (WasmValType × List UInt8)
  | 0x7F :: rest => some (.i32, rest)
  | 0x7E :: rest => some (.i64, rest)
  | _ => none

/-- Function signature (`0x60 paramVec resultVec`). -/
structure WasmFuncType where
  params : List WasmValType
  results : List WasmValType
  deriving DecidableEq, Repr

/-- Import descriptor (`0x00 = func typeIdx`, `0x02 = memory limits`). -/
inductive WasmImportDesc where
  | func (typeIdx : Nat)
  | memory (limits : WasmMemLimits)
  deriving DecidableEq, Repr

def WasmImportDesc.kindByte : WasmImportDesc → UInt8
  | .func _ => 0x00
  | .memory _ => 0x02

/-- Full binary import section entry (UTF-8 module/field bytes + import descriptor). -/
structure WasmImportEntry where
  modName : List UInt8
  fieldName : List UInt8
  desc : WasmImportDesc
  deriving DecidableEq, Repr

/-- Export kind (`0x00 = func`, `0x02 = memory`). -/
inductive WasmExportKind where
  | func
  | memory
  deriving DecidableEq, Repr

def encodeExportKind : WasmExportKind → UInt8
  | .func => 0x00
  | .memory => 0x02

def decodeExportKind : List UInt8 → Option (WasmExportKind × List UInt8)
  | 0x00 :: rest => some (.func, rest)
  | 0x02 :: rest => some (.memory, rest)
  | _ => none

/-- Export section entry (`name`, `kind`, `index`). -/
structure WasmExport where
  name : List UInt8
  kind : WasmExportKind
  index : Nat
  deriving DecidableEq, Repr

/-- Local declaration group (`count` locals of type `valType`). -/
structure WasmLocalDecl where
  count : Nat
  valType : WasmValType
  deriving DecidableEq, Repr

/-- Function code body (`locals` declarations + raw expression bytes). -/
structure WasmCodeBody where
  locals : List WasmLocalDecl
  exprBytes : List UInt8
  deriving DecidableEq, Repr

/-- Complete structured WebAssembly 1.0 module covering sections 1, 2, 3, 5, 7, 10. -/
structure WasmBinaryModule where
  types : List WasmFuncType
  imports : List WasmImportEntry
  funcs : List Nat
  memories : List WasmMemLimits
  exports : List WasmExport
  codes : List WasmCodeBody
  deriving DecidableEq, Repr

def emptyWasmBinaryModule : WasmBinaryModule :=
  { types := [], imports := [], funcs := [], memories := [], exports := [], codes := [] }

/-- Pure RFC 3629 UTF-8 byte sequence decoder to `List Char` (rejects overlongs & surrogates). -/
def decodeUtf8CharsAux : Nat → List UInt8 → Option (List Char)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, b0 :: rest =>
      let n0 := b0.toNat
      if n0 < 0x80 then
        (decodeUtf8CharsAux fuel rest).map (Char.ofNat n0 :: ·)
      else if 0xC2 ≤ n0 && n0 ≤ 0xDF then
        match rest with
        | b1 :: rest' =>
            let n1 := b1.toNat
            if (n1 &&& 0xC0) == 0x80 then
              let cp := ((n0 &&& 0x1F) <<< 6) ||| (n1 &&& 0x3F)
              (decodeUtf8CharsAux fuel rest').map (Char.ofNat cp :: ·)
            else none
        | _ => none
      else if 0xE0 ≤ n0 && n0 ≤ 0xEF then
        match rest with
        | b1 :: b2 :: rest' =>
            let n1 := b1.toNat; let n2 := b2.toNat
            if (n1 &&& 0xC0) == 0x80 && (n2 &&& 0xC0) == 0x80 then
              let cp := ((n0 &&& 0x0F) <<< 12) ||| ((n1 &&& 0x3F) <<< 6) ||| (n2 &&& 0x3F)
              if cp ≥ 0x800 && (cp < 0xD800 || cp > 0xDFFF) then
                (decodeUtf8CharsAux fuel rest').map (Char.ofNat cp :: ·)
              else none
            else none
        | _ => none
      else if 0xF0 ≤ n0 && n0 ≤ 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            let n1 := b1.toNat; let n2 := b2.toNat; let n3 := b3.toNat
            if (n1 &&& 0xC0) == 0x80 && (n2 &&& 0xC0) == 0x80 && (n3 &&& 0xC0) == 0x80 then
              let cp :=
                ((n0 &&& 0x07) <<< 18) ||| ((n1 &&& 0x3F) <<< 12) |||
                ((n2 &&& 0x3F) <<< 6) ||| (n3 &&& 0x3F)
              if cp ≥ 0x10000 && cp ≤ 0x10FFFF then
                (decodeUtf8CharsAux fuel rest').map (Char.ofNat cp :: ·)
              else none
            else none
        | _ => none
      else none

def decodeUtf8String (bs : List UInt8) : Option String :=
  (decodeUtf8CharsAux bs.length bs).map String.ofList

def isValidUtf8Bytes (bs : List UInt8) : Bool :=
  (decodeUtf8CharsAux bs.length bs).isSome

/-- Pure ASCII/UTF-8 string to byte list helper for constructing module names. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Consume exactly `n` bytes from a byte stream (fail-closed on truncation). -/
def takeExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | n + 1, b :: bs =>
      match takeExact n bs with
      | some (taken, rest) => some (b :: taken, rest)
      | none => none

private theorem takeExact_append (xs rest : List UInt8) :
    takeExact xs.length (xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [takeExact, ih]

/-- Length-prefixed byte slice encoder/decoder (`uleb128 len ++ bytes`). -/
def encodeBytesWithLen (bs : List UInt8) : List UInt8 :=
  encodeUleb128 bs.length ++ bs

def decodeBytesWithLen (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match decodeUleb128 bs with
  | none => none
  | some (len, rest) => takeExact len rest

private theorem decodeBytesWithLen_encodeBytesWithLen (xs rest : List UInt8)
    (hLen : xs.length < WASM_U32_LIMIT) :
    decodeBytesWithLen (encodeBytesWithLen xs ++ rest) = some (xs, rest) := by
  unfold decodeBytesWithLen encodeBytesWithLen
  rw [List.append_assoc, decodeUleb128_encodeUleb128 xs.length hLen (xs ++ rest)]
  exact takeExact_append xs rest

/-- Validated UTF-8 name encoder/decoder (`uleb128 len ++ utf8Bytes`). -/
def encodeName (bs : List UInt8) : List UInt8 :=
  encodeBytesWithLen bs

def decodeName (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match decodeBytesWithLen bs with
  | none => none
  | some (nameBytes, rest) =>
      if isValidUtf8Bytes nameBytes then some (nameBytes, rest) else none

private theorem decodeName_encodeName (xs rest : List UInt8)
    (hLen : xs.length < WASM_U32_LIMIT) (hUtf8 : isValidUtf8Bytes xs = true) :
    decodeName (encodeName xs ++ rest) = some (xs, rest) := by
  unfold decodeName encodeName
  rw [decodeBytesWithLen_encodeBytesWithLen xs rest hLen]
  simp [hUtf8]

/-- Generic WASM vector (`vec(T)`) encoder/decoder (`uleb128 count ++ concat(enc x)`). -/
def encodeListRaw {α : Type} (enc : α → List UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => enc x ++ encodeListRaw enc xs

def encodeVec {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeUleb128 xs.length ++ encodeListRaw enc xs

def decodeN {α : Type} (dec : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
      match dec bs with
      | none => none
      | some (x, rest1) =>
          match decodeN dec n rest1 with
          | none => none
          | some (xs, rest2) => some (x :: xs, rest2)

def decodeVec {α : Type} (dec : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match decodeUleb128 bs with
  | none => none
  | some (count, rest) => decodeN dec count rest

private theorem decodeN_encodeListRaw {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (xs : List α) (rest : List UInt8)
    (hElem : ∀ x ∈ xs, ∀ r, dec (enc x ++ r) = some (x, r)) :
    decodeN dec xs.length (encodeListRaw enc xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
      simp only [List.length_cons, encodeListRaw, List.append_assoc, decodeN]
      have hx := hElem x (by simp) (encodeListRaw enc tail ++ rest)
      rw [hx]
      dsimp only
      have hTail := ih (fun y hy => hElem y (by simp [hy]))
      rw [hTail]

private theorem decodeVec_encodeVec {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (xs : List α) (rest : List UInt8)
    (hLen : xs.length < WASM_U32_LIMIT)
    (hElem : ∀ x ∈ xs, ∀ r, dec (enc x ++ r) = some (x, r)) :
    decodeVec dec (encodeVec enc xs ++ rest) = some (xs, rest) := by
  unfold decodeVec encodeVec
  rw [List.append_assoc, decodeUleb128_encodeUleb128 xs.length hLen (encodeListRaw enc xs ++ rest)]
  exact decodeN_encodeListRaw enc dec xs rest hElem

/-- Require whole-section payload exhaustion (zero trailing garbage inside a section). -/
def requireExhausted {α : Type} (res : Option (α × List UInt8)) : Option α :=
  match res with
  | some (v, []) => some v
  | _ => none

-- Section 1: Type section (`id = 1`)
def encodeFuncType (ft : WasmFuncType) : List UInt8 :=
  0x60 :: (encodeVec (fun t => [encodeValType t]) ft.params ++
           encodeVec (fun t => [encodeValType t]) ft.results)

def decodeFuncType : List UInt8 → Option (WasmFuncType × List UInt8)
  | 0x60 :: rest =>
      match decodeVec decodeValType rest with
      | none => none
      | some (ps, rest1) =>
          match decodeVec decodeValType rest1 with
          | none => none
          | some (rs, rest2) => some ({ params := ps, results := rs }, rest2)
  | _ => none

def encodeTypeSection (ts : List WasmFuncType) : List UInt8 :=
  encodeVec encodeFuncType ts

def decodeTypeSection (payload : List UInt8) : Option (List WasmFuncType) :=
  requireExhausted (decodeVec decodeFuncType payload)

-- Memory limits (`0x00 min` or `0x01 min max`)
def encodeMemLimits (lim : WasmMemLimits) : List UInt8 :=
  match lim.maxPages with
  | none => 0x00 :: encodeUleb128 lim.minPages
  | some mx => 0x01 :: (encodeUleb128 lim.minPages ++ encodeUleb128 mx)

def decodeMemLimits : List UInt8 → Option (WasmMemLimits × List UInt8)
  | 0x00 :: rest =>
      match decodeUleb128 rest with
      | some (mn, rest1) => some ({ minPages := mn, maxPages := none }, rest1)
      | none => none
  | 0x01 :: rest =>
      match decodeUleb128 rest with
      | some (mn, rest1) =>
          match decodeUleb128 rest1 with
          | some (mx, rest2) => some ({ minPages := mn, maxPages := some mx }, rest2)
          | none => none
      | none => none
  | _ => none

-- Section 2: Import section (`id = 2`)
def encodeImportDesc : WasmImportDesc → List UInt8
  | .func tidx => 0x00 :: encodeUleb128 tidx
  | .memory lim => 0x02 :: encodeMemLimits lim

def decodeImportDesc : List UInt8 → Option (WasmImportDesc × List UInt8)
  | 0x00 :: rest =>
      match decodeUleb128 rest with
      | some (tidx, rest1) => some (.func tidx, rest1)
      | none => none
  | 0x02 :: rest =>
      match decodeMemLimits rest with
      | some (lim, rest1) => some (.memory lim, rest1)
      | none => none
  | _ => none

def encodeImportEntry (imp : WasmImportEntry) : List UInt8 :=
  encodeName imp.modName ++ encodeName imp.fieldName ++ encodeImportDesc imp.desc

def decodeImportEntry (bs : List UInt8) : Option (WasmImportEntry × List UInt8) :=
  match decodeName bs with
  | none => none
  | some (modN, rest1) =>
      match decodeName rest1 with
      | none => none
      | some (fieldN, rest2) =>
          match decodeImportDesc rest2 with
          | none => none
          | some (d, rest3) =>
              some ({ modName := modN, fieldName := fieldN, desc := d }, rest3)

def encodeImportSection (imps : List WasmImportEntry) : List UInt8 :=
  encodeVec encodeImportEntry imps

def decodeImportSection (payload : List UInt8) : Option (List WasmImportEntry) :=
  requireExhausted (decodeVec decodeImportEntry payload)

-- Section 3: Function section (`id = 3`)
def encodeFuncSection (fs : List Nat) : List UInt8 :=
  encodeVec encodeUleb128 fs

def decodeFuncSection (payload : List UInt8) : Option (List Nat) :=
  requireExhausted (decodeVec decodeUleb128 payload)

-- Section 5: Memory section (`id = 5`)
def encodeMemorySection (ms : List WasmMemLimits) : List UInt8 :=
  encodeVec encodeMemLimits ms

def decodeMemorySection (payload : List UInt8) : Option (List WasmMemLimits) :=
  requireExhausted (decodeVec decodeMemLimits payload)

-- Section 7: Export section (`id = 7`)
def encodeExport (ex : WasmExport) : List UInt8 :=
  encodeName ex.name ++ [encodeExportKind ex.kind] ++ encodeUleb128 ex.index

def decodeExport (bs : List UInt8) : Option (WasmExport × List UInt8) :=
  match decodeName bs with
  | none => none
  | some (nm, rest1) =>
      match decodeExportKind rest1 with
      | none => none
      | some (k, rest2) =>
          match decodeUleb128 rest2 with
          | none => none
          | some (idx, rest3) => some ({ name := nm, kind := k, index := idx }, rest3)

def encodeExportSection (exs : List WasmExport) : List UInt8 :=
  encodeVec encodeExport exs

def decodeExportSection (payload : List UInt8) : Option (List WasmExport) :=
  requireExhausted (decodeVec decodeExport payload)

-- Section 10: Code section (`id = 10`)
def encodeLocalDecl (ld : WasmLocalDecl) : List UInt8 :=
  encodeUleb128 ld.count ++ [encodeValType ld.valType]

def decodeLocalDecl (bs : List UInt8) : Option (WasmLocalDecl × List UInt8) :=
  match decodeUleb128 bs with
  | none => none
  | some (cnt, rest1) =>
      match decodeValType rest1 with
      | none => none
      | some (vt, rest2) => some ({ count := cnt, valType := vt }, rest2)

def encodeCodeBodyPayload (cb : WasmCodeBody) : List UInt8 :=
  encodeVec encodeLocalDecl cb.locals ++ cb.exprBytes

def encodeCodeBody (cb : WasmCodeBody) : List UInt8 :=
  encodeBytesWithLen (encodeCodeBodyPayload cb)

def decodeCodeBody (bs : List UInt8) : Option (WasmCodeBody × List UInt8) :=
  match decodeBytesWithLen bs with
  | none => none
  | some (bodyBytes, rest) =>
      match decodeVec decodeLocalDecl bodyBytes with
      | none => none
      | some (locs, exprBs) => some ({ locals := locs, exprBytes := exprBs }, rest)

def encodeCodeSection (cs : List WasmCodeBody) : List UInt8 :=
  encodeVec encodeCodeBody cs

def decodeCodeSection (payload : List UInt8) : Option (List WasmCodeBody) :=
  requireExhausted (decodeVec decodeCodeBody payload)

-- Section framing (`secId :: uleb128 payload.length ++ payload`)
def encodeSection (secId : Nat) (payload : List UInt8) : List UInt8 :=
  UInt8.ofNat secId :: encodeBytesWithLen payload

/-- Encode a full WebAssembly 1.0 binary module in canonical ascending section order. -/
def encodeWasmModule (m : WasmBinaryModule) : List UInt8 :=
  WASM_HEADER ++
  (if m.types.isEmpty then [] else encodeSection SEC_TYPE (encodeTypeSection m.types)) ++
  (if m.imports.isEmpty then [] else encodeSection SEC_IMPORT (encodeImportSection m.imports)) ++
  (if m.funcs.isEmpty then [] else encodeSection SEC_FUNCTION (encodeFuncSection m.funcs)) ++
  (if m.memories.isEmpty then [] else encodeSection SEC_MEMORY (encodeMemorySection m.memories)) ++
  (if m.exports.isEmpty then [] else encodeSection SEC_EXPORT (encodeExportSection m.exports)) ++
  (if m.codes.isEmpty then [] else encodeSection SEC_CODE (encodeCodeSection m.codes))

/-- Strictly ordered section decoder: rejects out-of-order sections, duplicate section IDs,
    unknown section IDs, truncated payloads, and trailing garbage inside any section. -/
def decodeSectionsAux : Nat → Nat → WasmBinaryModule → List UInt8 → Option WasmBinaryModule
  | _, _, acc, [] => some acc
  | 0, _, _, _ => none
  | fuel + 1, prevId, acc, secIdByte :: rest =>
      let secId := secIdByte.toNat
      if !(prevId < secId) then
        none
      else
        match decodeBytesWithLen rest with
        | none => none
        | some (payload, rest') =>
            if secId == SEC_TYPE then
              match decodeTypeSection payload with
              | some ts => decodeSectionsAux fuel secId { acc with types := ts } rest'
              | none => none
            else if secId == SEC_IMPORT then
              match decodeImportSection payload with
              | some imps => decodeSectionsAux fuel secId { acc with imports := imps } rest'
              | none => none
            else if secId == SEC_FUNCTION then
              match decodeFuncSection payload with
              | some fs => decodeSectionsAux fuel secId { acc with funcs := fs } rest'
              | none => none
            else if secId == SEC_MEMORY then
              match decodeMemorySection payload with
              | some ms => decodeSectionsAux fuel secId { acc with memories := ms } rest'
              | none => none
            else if secId == SEC_EXPORT then
              match decodeExportSection payload with
              | some exs => decodeSectionsAux fuel secId { acc with exports := exs } rest'
              | none => none
            else if secId == SEC_CODE then
              match decodeCodeSection payload with
              | some cs => decodeSectionsAux fuel secId { acc with codes := cs } rest'
              | none => none
            else
              none

/-- Full WebAssembly 1.0 binary module decoder:
    checks exact 8-byte header (`\0asm` + version `1`), parses strictly ascending sections,
    and requires whole-input exhaustion. -/
def decodeWasmModule (bytes : List UInt8) : Option WasmBinaryModule :=
  match bytes with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest =>
      decodeSectionsAux 6 0 emptyWasmBinaryModule rest
  | _ => none

/-- Decidable encodability predicate ensuring every ULEB128 count/index/length fits in `u32`
    and every name is valid UTF-8. -/
def funcTypeEncodable (ft : WasmFuncType) : Bool :=
  decide (ft.params.length < WASM_U32_LIMIT && ft.results.length < WASM_U32_LIMIT)

def memLimitsEncodable (lim : WasmMemLimits) : Bool :=
  decide (lim.minPages < WASM_U32_LIMIT) &&
  match lim.maxPages with
  | none => true
  | some mx => decide (mx < WASM_U32_LIMIT)

def importEntryEncodable (imp : WasmImportEntry) : Bool :=
  decide (imp.modName.length < WASM_U32_LIMIT && imp.fieldName.length < WASM_U32_LIMIT) &&
  isValidUtf8Bytes imp.modName && isValidUtf8Bytes imp.fieldName &&
  match imp.desc with
  | .func tidx => decide (tidx < WASM_U32_LIMIT)
  | .memory lim => memLimitsEncodable lim

def exportEncodable (ex : WasmExport) : Bool :=
  decide (ex.name.length < WASM_U32_LIMIT && ex.index < WASM_U32_LIMIT) &&
  isValidUtf8Bytes ex.name

def localDeclEncodable (ld : WasmLocalDecl) : Bool :=
  decide (ld.count < WASM_U32_LIMIT)

def codeBodyEncodable (cb : WasmCodeBody) : Bool :=
  decide (cb.locals.length < WASM_U32_LIMIT &&
          (encodeCodeBodyPayload cb).length < WASM_U32_LIMIT) &&
  cb.locals.all localDeclEncodable

def wasmModuleEncodable (m : WasmBinaryModule) : Bool :=
  decide (m.types.length < WASM_U32_LIMIT &&
          m.imports.length < WASM_U32_LIMIT &&
          m.funcs.length < WASM_U32_LIMIT &&
          m.memories.length < WASM_U32_LIMIT &&
          m.exports.length < WASM_U32_LIMIT &&
          m.codes.length < WASM_U32_LIMIT &&
          (encodeTypeSection m.types).length < WASM_U32_LIMIT &&
          (encodeImportSection m.imports).length < WASM_U32_LIMIT &&
          (encodeFuncSection m.funcs).length < WASM_U32_LIMIT &&
          (encodeMemorySection m.memories).length < WASM_U32_LIMIT &&
          (encodeExportSection m.exports).length < WASM_U32_LIMIT &&
          (encodeCodeSection m.codes).length < WASM_U32_LIMIT) &&
  m.types.all funcTypeEncodable &&
  m.imports.all importEntryEncodable &&
  m.funcs.all (fun tidx => decide (tidx < WASM_U32_LIMIT)) &&
  m.memories.all memLimitsEncodable &&
  m.exports.all exportEncodable &&
  m.codes.all codeBodyEncodable

private theorem decodeValType_encodeValType (vt : WasmValType) (rest : List UInt8) :
    decodeValType ([encodeValType vt] ++ rest) = some (vt, rest) := by
  cases vt <;> rfl

private theorem decodeFuncType_encodeFuncType (ft : WasmFuncType) (rest : List UInt8)
    (hEnc : funcTypeEncodable ft = true) :
    decodeFuncType (encodeFuncType ft ++ rest) = some (ft, rest) := by
  unfold funcTypeEncodable at hEnc
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hEnc
  rcases hEnc with ⟨hP, hR⟩
  unfold decodeFuncType encodeFuncType
  simp only [List.cons_append, List.append_assoc]
  rw [decodeVec_encodeVec (fun t => [encodeValType t]) decodeValType ft.params _ hP
    (fun t _ r => decodeValType_encodeValType t r)]
  dsimp only
  rw [decodeVec_encodeVec (fun t => [encodeValType t]) decodeValType ft.results rest hR
    (fun t _ r => decodeValType_encodeValType t r)]

private theorem decodeMemLimits_encodeMemLimits (lim : WasmMemLimits) (rest : List UInt8)
    (hEnc : memLimitsEncodable lim = true) :
    decodeMemLimits (encodeMemLimits lim ++ rest) = some (lim, rest) := by
  cases lim with
  | mk mn mx =>
      unfold memLimitsEncodable at hEnc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnc
      rcases hEnc with ⟨hMin, hMax⟩
      cases mx with
      | none =>
          unfold encodeMemLimits decodeMemLimits
          simp only [List.cons_append]
          rw [decodeUleb128_encodeUleb128 mn hMin rest]
      | some m =>
          simp only [decide_eq_true_eq] at hMax
          unfold encodeMemLimits decodeMemLimits
          simp only [List.cons_append, List.append_assoc]
          rw [decodeUleb128_encodeUleb128 mn hMin (encodeUleb128 m ++ rest)]
          dsimp only
          rw [decodeUleb128_encodeUleb128 m hMax rest]

private theorem decodeImportDesc_encodeImportDesc (d : WasmImportDesc) (rest : List UInt8)
    (hEnc : (match d with | .func tidx => decide (tidx < WASM_U32_LIMIT) | .memory lim => memLimitsEncodable lim) = true) :
    decodeImportDesc (encodeImportDesc d ++ rest) = some (d, rest) := by
  cases d with
  | func tidx =>
      simp only [decide_eq_true_eq] at hEnc
      unfold encodeImportDesc decodeImportDesc
      simp only [List.cons_append]
      rw [decodeUleb128_encodeUleb128 tidx hEnc rest]
  | memory lim =>
      unfold encodeImportDesc decodeImportDesc
      simp only [List.cons_append]
      rw [decodeMemLimits_encodeMemLimits lim rest hEnc]

private theorem decodeImportEntry_encodeImportEntry (imp : WasmImportEntry) (rest : List UInt8)
    (hEnc : importEntryEncodable imp = true) :
    decodeImportEntry (encodeImportEntry imp ++ rest) = some (imp, rest) := by
  unfold importEntryEncodable at hEnc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnc
  rcases hEnc with ⟨⟨⟨⟨hMLen, hFLen⟩, hMUtf⟩, hFUtf⟩, hDesc⟩
  unfold encodeImportEntry decodeImportEntry
  simp only [List.append_assoc]
  rw [decodeName_encodeName imp.modName _ hMLen hMUtf]
  dsimp only
  rw [decodeName_encodeName imp.fieldName _ hFLen hFUtf]
  dsimp only
  rw [decodeImportDesc_encodeImportDesc imp.desc rest hDesc]

private theorem decodeExportKind_encodeExportKind (k : WasmExportKind) (rest : List UInt8) :
    decodeExportKind ([encodeExportKind k] ++ rest) = some (k, rest) := by
  cases k <;> rfl

private theorem decodeExport_encodeExport (ex : WasmExport) (rest : List UInt8)
    (hEnc : exportEncodable ex = true) :
    decodeExport (encodeExport ex ++ rest) = some (ex, rest) := by
  unfold exportEncodable at hEnc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnc
  rcases hEnc with ⟨⟨hLen, hIdx⟩, hUtf⟩
  unfold encodeExport decodeExport
  simp only [List.append_assoc]
  rw [decodeName_encodeName ex.name _ hLen hUtf]
  dsimp only
  rw [decodeExportKind_encodeExportKind ex.kind (encodeUleb128 ex.index ++ rest)]
  dsimp only
  rw [decodeUleb128_encodeUleb128 ex.index hIdx rest]

private theorem decodeLocalDecl_encodeLocalDecl (ld : WasmLocalDecl) (rest : List UInt8)
    (hEnc : localDeclEncodable ld = true) :
    decodeLocalDecl (encodeLocalDecl ld ++ rest) = some (ld, rest) := by
  unfold localDeclEncodable at hEnc
  simp only [decide_eq_true_eq] at hEnc
  unfold encodeLocalDecl decodeLocalDecl
  rw [List.append_assoc, decodeUleb128_encodeUleb128 ld.count hEnc ([encodeValType ld.valType] ++ rest)]
  dsimp only
  rw [decodeValType_encodeValType ld.valType rest]

private theorem decodeCodeBody_encodeCodeBody (cb : WasmCodeBody) (rest : List UInt8)
    (hEnc : codeBodyEncodable cb = true) :
    decodeCodeBody (encodeCodeBody cb ++ rest) = some (cb, rest) := by
  unfold codeBodyEncodable at hEnc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hEnc
  rcases hEnc with ⟨⟨hLocLen, hPayLen⟩, hLocs⟩
  unfold encodeCodeBody decodeCodeBody
  rw [decodeBytesWithLen_encodeBytesWithLen (encodeCodeBodyPayload cb) rest hPayLen]
  dsimp only
  unfold encodeCodeBodyPayload
  rw [decodeVec_encodeVec encodeLocalDecl decodeLocalDecl cb.locals cb.exprBytes hLocLen
    (fun ld hMem r => decodeLocalDecl_encodeLocalDecl ld r (hLocs ld hMem))]

private theorem decodeTypeSection_encodeTypeSection (ts : List WasmFuncType)
    (hLen : ts.length < WASM_U32_LIMIT) (hAll : ts.all funcTypeEncodable = true) :
    decodeTypeSection (encodeTypeSection ts) = some ts := by
  unfold decodeTypeSection encodeTypeSection requireExhausted
  have h := decodeVec_encodeVec encodeFuncType decodeFuncType ts [] hLen
    (fun ft hMem r => decodeFuncType_encodeFuncType ft r (List.all_eq_true.mp hAll ft hMem))
  simp only [List.append_nil] at h
  rw [h]

private theorem decodeImportSection_encodeImportSection (imps : List WasmImportEntry)
    (hLen : imps.length < WASM_U32_LIMIT) (hAll : imps.all importEntryEncodable = true) :
    decodeImportSection (encodeImportSection imps) = some imps := by
  unfold decodeImportSection encodeImportSection requireExhausted
  have h := decodeVec_encodeVec encodeImportEntry decodeImportEntry imps [] hLen
    (fun imp hMem r => decodeImportEntry_encodeImportEntry imp r (List.all_eq_true.mp hAll imp hMem))
  simp only [List.append_nil] at h
  rw [h]

private theorem decodeFuncSection_encodeFuncSection (fs : List Nat)
    (hLen : fs.length < WASM_U32_LIMIT)
    (hAll : fs.all (fun tidx => decide (tidx < WASM_U32_LIMIT)) = true) :
    decodeFuncSection (encodeFuncSection fs) = some fs := by
  unfold decodeFuncSection encodeFuncSection requireExhausted
  have h := decodeVec_encodeVec encodeUleb128 decodeUleb128 fs [] hLen
    (fun tidx hMem r => decodeUleb128_encodeUleb128 tidx
      (of_decide_eq_true (List.all_eq_true.mp hAll tidx hMem)) r)
  simp only [List.append_nil] at h
  rw [h]

private theorem decodeMemorySection_encodeMemorySection (ms : List WasmMemLimits)
    (hLen : ms.length < WASM_U32_LIMIT) (hAll : ms.all memLimitsEncodable = true) :
    decodeMemorySection (encodeMemorySection ms) = some ms := by
  unfold decodeMemorySection encodeMemorySection requireExhausted
  have h := decodeVec_encodeVec encodeMemLimits decodeMemLimits ms [] hLen
    (fun lim hMem r => decodeMemLimits_encodeMemLimits lim r (List.all_eq_true.mp hAll lim hMem))
  simp only [List.append_nil] at h
  rw [h]

private theorem decodeExportSection_encodeExportSection (exs : List WasmExport)
    (hLen : exs.length < WASM_U32_LIMIT) (hAll : exs.all exportEncodable = true) :
    decodeExportSection (encodeExportSection exs) = some exs := by
  unfold decodeExportSection encodeExportSection requireExhausted
  have h := decodeVec_encodeVec encodeExport decodeExport exs [] hLen
    (fun ex hMem r => decodeExport_encodeExport ex r (List.all_eq_true.mp hAll ex hMem))
  simp only [List.append_nil] at h
  rw [h]

private theorem decodeCodeSection_encodeCodeSection (cs : List WasmCodeBody)
    (hLen : cs.length < WASM_U32_LIMIT) (hAll : cs.all codeBodyEncodable = true) :
    decodeCodeSection (encodeCodeSection cs) = some cs := by
  unfold decodeCodeSection encodeCodeSection requireExhausted
  have h := decodeVec_encodeVec encodeCodeBody decodeCodeBody cs [] hLen
    (fun cb hMem r => decodeCodeBody_encodeCodeBody cb r (List.all_eq_true.mp hAll cb hMem))
  simp only [List.append_nil] at h
  rw [h]

/-- **Universal Full `.wasm` Module Roundtrip Theorem (`decodeWasmModule_encodeWasmModule`)**:
    For EVERY encodable `WasmBinaryModule`, encoding to `.wasm` 1.0 binary bytes and decoding
    recovers the exact module `m`! -/
theorem decodeWasmModule_encodeWasmModule (m : WasmBinaryModule)
    (hEnc : wasmModuleEncodable m = true) :
    decodeWasmModule (encodeWasmModule m) = some m := by
  unfold wasmModuleEncodable at hEnc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnc
  rcases hEnc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTLen, hILen⟩, hFLen⟩, hMLen⟩, hELen⟩, hCLen⟩,
      hTPay⟩, hIPay⟩, hFPay⟩, hMPay⟩, hEPay⟩, hCPay⟩,
      hTAll⟩, hIAll⟩, hFAll⟩, hMAll⟩, hEAll⟩, hCAll⟩
  have hDecT := decodeTypeSection_encodeTypeSection m.types hTLen hTAll
  have hDecI := decodeImportSection_encodeImportSection m.imports hILen hIAll
  have hDecF := decodeFuncSection_encodeFuncSection m.funcs hFLen hFAll
  have hDecM := decodeMemorySection_encodeMemorySection m.memories hMLen hMAll
  have hDecE := decodeExportSection_encodeExportSection m.exports hELen hEAll
  have hDecC := decodeCodeSection_encodeCodeSection m.codes hCLen hCAll
  -- Step-by-step from last section (Code=10) backwards to first (Type=1)
  have hStep6 : ∀ (fuel prev : Nat) (acc : WasmBinaryModule),
      1 ≤ fuel → prev < SEC_CODE → acc.codes = [] →
      decodeSectionsAux fuel prev acc
        (if m.codes.isEmpty then [] else encodeSection SEC_CODE (encodeCodeSection m.codes)) =
        some { acc with codes := m.codes } := by
    intro fuel prev acc hFuel hPrev hEmpty
    cases hC : m.codes with
    | nil =>
        cases acc; simp only [List.isEmpty_nil, ↓reduceIte, decodeSectionsAux]
        simp only at hEmpty; rw [hEmpty]
    | cons c cs =>
        cases fuel with
        | zero => omega
        | succ f =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, encodeSection,
              decodeSectionsAux]
            have hId : (UInt8.ofNat SEC_CODE).toNat = SEC_CODE := rfl
            rw [hId]
            have hLt : ¬ !(prev < SEC_CODE) := by simp [hPrev]
            simp only [hPrev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hPay : decodeBytesWithLen (encodeBytesWithLen (encodeCodeSection (c :: cs))) =
                some (encodeCodeSection (c :: cs), []) := by
              have h := decodeBytesWithLen_encodeBytesWithLen (encodeCodeSection (c :: cs)) []
                (by simpa [hC] using hCPay)
              simpa using h
            rw [hPay]
            simp only [SEC_CODE, SEC_TYPE, SEC_IMPORT, SEC_FUNCTION, SEC_MEMORY, SEC_EXPORT]
            rw [← hC, hDecC]
            simp [decodeSectionsAux]
  have hStep5 : ∀ (fuel prev : Nat) (acc : WasmBinaryModule),
      2 ≤ fuel → prev < SEC_EXPORT → acc.exports = [] → acc.codes = [] →
      decodeSectionsAux fuel prev acc
        ((if m.exports.isEmpty then [] else encodeSection SEC_EXPORT (encodeExportSection m.exports)) ++
         (if m.codes.isEmpty then [] else encodeSection SEC_CODE (encodeCodeSection m.codes))) =
        some { acc with exports := m.exports, codes := m.codes } := by
    intro fuel prev acc hFuel hPrev hEE hEC
    cases hE : m.exports with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
        have h := hStep6 fuel prev acc (by omega) (by unfold SEC_EXPORT SEC_CODE at *; omega) hEC
        cases acc; simp only at hEE; rw [h, hEE]
    | cons e es =>
        cases fuel with
        | zero => omega
        | succ f =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, encodeSection,
              List.cons_append, decodeSectionsAux]
            have hId : (UInt8.ofNat SEC_EXPORT).toNat = SEC_EXPORT := rfl
            rw [hId]
            simp only [hPrev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [decodeBytesWithLen_encodeBytesWithLen (encodeExportSection (e :: es)) _
              (by simpa [hE] using hEPay)]
            simp only [SEC_EXPORT, SEC_TYPE, SEC_IMPORT, SEC_FUNCTION, SEC_MEMORY]
            rw [← hE, hDecE]
            exact hStep6 f SEC_EXPORT { acc with exports := m.exports }
              (by omega) (by decide) hEC
  have hStep4 : ∀ (fuel prev : Nat) (acc : WasmBinaryModule),
      3 ≤ fuel → prev < SEC_MEMORY → acc.memories = [] → acc.exports = [] → acc.codes = [] →
      decodeSectionsAux fuel prev acc
        ((if m.memories.isEmpty then [] else encodeSection SEC_MEMORY (encodeMemorySection m.memories)) ++
         (if m.exports.isEmpty then [] else encodeSection SEC_EXPORT (encodeExportSection m.exports)) ++
         (if m.codes.isEmpty then [] else encodeSection SEC_CODE (encodeCodeSection m.codes))) =
        some { acc with memories := m.memories, exports := m.exports, codes := m.codes } := by
    intro fuel prev acc hFuel hPrev hEM hEE hEC
    rw [List.append_assoc]
    cases hM : m.memories with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
        have h := hStep5 fuel prev acc (by omega) (by unfold SEC_MEMORY SEC_EXPORT at *; omega) hEE hEC
        cases acc; simp only at hEM; rw [h, hEM]
    | cons x xs =>
        cases fuel with
        | zero => omega
        | succ f =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, encodeSection,
              List.cons_append, decodeSectionsAux]
            have hId : (UInt8.ofNat SEC_MEMORY).toNat = SEC_MEMORY := rfl
            rw [hId]
            simp only [hPrev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [decodeBytesWithLen_encodeBytesWithLen (encodeMemorySection (x :: xs)) _
              (by simpa [hM] using hMPay)]
            simp only [SEC_MEMORY, SEC_TYPE, SEC_IMPORT, SEC_FUNCTION]
            rw [← hM, hDecM]
            exact hStep5 f SEC_MEMORY { acc with memories := m.memories }
              (by omega) (by decide) hEE hEC
  have hStep3 : ∀ (fuel prev : Nat) (acc : WasmBinaryModule),
      4 ≤ fuel → prev < SEC_FUNCTION → acc.funcs = [] → acc.memories = [] → acc.exports = [] → acc.codes = [] →
      decodeSectionsAux fuel prev acc
        ((if m.funcs.isEmpty then [] else encodeSection SEC_FUNCTION (encodeFuncSection m.funcs)) ++
         (if m.memories.isEmpty then [] else encodeSection SEC_MEMORY (encodeMemorySection m.memories)) ++
         (if m.exports.isEmpty then [] else encodeSection SEC_EXPORT (encodeExportSection m.exports)) ++
         (if m.codes.isEmpty then [] else encodeSection SEC_CODE (encodeCodeSection m.codes))) =
        some { acc with funcs := m.funcs, memories := m.memories, exports := m.exports, codes := m.codes } := by
    intro fuel prev acc hFuel hPrev hEF hEM hEE hEC
    simp only [List.append_assoc]
    cases hF : m.funcs with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
        have h := hStep4 fuel prev acc (by omega) (by unfold SEC_FUNCTION SEC_MEMORY at *; omega) hEM hEE hEC
        simp only [List.append_assoc] at h
        cases acc; simp only at hEF; rw [h, hEF]
    | cons x xs =>
        cases fuel with
        | zero => omega
        | succ f =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [show encodeSection SEC_FUNCTION (encodeFuncSection (x :: xs)) =
              UInt8.ofNat SEC_FUNCTION :: encodeBytesWithLen (encodeFuncSection (x :: xs)) from rfl]
            simp only [List.cons_append, decodeSectionsAux]
            have hId : (UInt8.ofNat SEC_FUNCTION).toNat = SEC_FUNCTION := rfl
            rw [hId]
            simp only [hPrev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [decodeBytesWithLen_encodeBytesWithLen (encodeFuncSection (x :: xs)) _
              (by simpa [hF] using hFPay)]
            dsimp only
            simp only [show (SEC_FUNCTION == SEC_TYPE) = false from rfl,
              show (SEC_FUNCTION == SEC_IMPORT) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            rw [← hF, hDecF]
            dsimp only
            have h := hStep4 f SEC_FUNCTION { acc with funcs := m.funcs }
              (by omega) (by decide) hEM hEE hEC
            simpa [List.append_assoc] using h
  have hStep2 : ∀ (fuel prev : Nat) (acc : WasmBinaryModule),
      5 ≤ fuel → prev < SEC_IMPORT → acc.imports = [] → acc.funcs = [] → acc.memories = [] → acc.exports = [] → acc.codes = [] →
      decodeSectionsAux fuel prev acc
        ((if m.imports.isEmpty then [] else encodeSection SEC_IMPORT (encodeImportSection m.imports)) ++
         (if m.funcs.isEmpty then [] else encodeSection SEC_FUNCTION (encodeFuncSection m.funcs)) ++
         (if m.memories.isEmpty then [] else encodeSection SEC_MEMORY (encodeMemorySection m.memories)) ++
         (if m.exports.isEmpty then [] else encodeSection SEC_EXPORT (encodeExportSection m.exports)) ++
         (if m.codes.isEmpty then [] else encodeSection SEC_CODE (encodeCodeSection m.codes))) =
        some { acc with imports := m.imports, funcs := m.funcs, memories := m.memories, exports := m.exports, codes := m.codes } := by
    intro fuel prev acc hFuel hPrev hEI hEF hEM hEE hEC
    simp only [List.append_assoc]
    cases hI : m.imports with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
        have h := hStep3 fuel prev acc (by omega) (by unfold SEC_IMPORT SEC_FUNCTION at *; omega) hEF hEM hEE hEC
        simp only [List.append_assoc] at h
        cases acc; simp only at hEI; rw [h, hEI]
    | cons x xs =>
        cases fuel with
        | zero => omega
        | succ f =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [show encodeSection SEC_IMPORT (encodeImportSection (x :: xs)) =
              UInt8.ofNat SEC_IMPORT :: encodeBytesWithLen (encodeImportSection (x :: xs)) from rfl]
            simp only [List.cons_append, decodeSectionsAux]
            have hId : (UInt8.ofNat SEC_IMPORT).toNat = SEC_IMPORT := rfl
            rw [hId]
            simp only [hPrev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [decodeBytesWithLen_encodeBytesWithLen (encodeImportSection (x :: xs)) _
              (by simpa [hI] using hIPay)]
            dsimp only
            simp only [show (SEC_IMPORT == SEC_TYPE) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            rw [← hI, hDecI]
            dsimp only
            have h := hStep3 f SEC_IMPORT { acc with imports := m.imports }
              (by omega) (by decide) hEF hEM hEE hEC
            simpa [List.append_assoc] using h
  unfold encodeWasmModule decodeWasmModule WASM_HEADER WASM_MAGIC WASM_VERSION
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  cases hT : m.types with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
      have h := hStep2 6 0 emptyWasmBinaryModule (by decide) (by decide) rfl rfl rfl rfl rfl
      simp only [List.append_assoc] at h
      rw [h]
      cases m; simp only at hT; simp [emptyWasmBinaryModule, hT]
  | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [show encodeSection SEC_TYPE (encodeTypeSection (x :: xs)) =
        UInt8.ofNat SEC_TYPE :: encodeBytesWithLen (encodeTypeSection (x :: xs)) from rfl]
      simp only [List.cons_append, decodeSectionsAux]
      have hId : (UInt8.ofNat SEC_TYPE).toNat = SEC_TYPE := rfl
      rw [hId]
      have hZeroLt : 0 < SEC_TYPE := by decide
      simp only [hZeroLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [decodeBytesWithLen_encodeBytesWithLen (encodeTypeSection (x :: xs)) _
        (by simpa [hT] using hTPay)]
      dsimp only
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [← hT, hDecT]
      dsimp only
      have h := hStep2 5 SEC_TYPE { emptyWasmBinaryModule with types := m.types }
        (by decide) (by decide) rfl rfl rfl rfl rfl
      simp only [List.append_assoc] at h
      rw [h]

/-! ## 5. Module Structural Validation, Capability Gating & End-to-End `validateWasmModule_sound` -/

/-- Count imported functions (`desc = .func _`). -/
def WasmBinaryModule.importedFuncCount (m : WasmBinaryModule) : Nat :=
  (m.imports.filter (fun i => match i.desc with | .func _ => true | .memory _ => false)).length

/-- Count imported memories (`desc = .memory _`). -/
def WasmBinaryModule.importedMemCount (m : WasmBinaryModule) : Nat :=
  (m.imports.filter (fun i => match i.desc with | .memory _ => true | .func _ => false)).length

def WasmBinaryModule.totalFuncCount (m : WasmBinaryModule) : Nat :=
  m.importedFuncCount + m.funcs.length

def WasmBinaryModule.totalMemCount (m : WasmBinaryModule) : Nat :=
  m.importedMemCount + m.memories.length

/-- Convert a binary import entry into `NobleCoreWasmT2Sem.WasmImportDecl` for policy gating. -/
def WasmImportEntry.toImportDecl (e : WasmImportEntry) : Option WasmImportDecl :=
  match decodeUtf8String e.modName, decodeUtf8String e.fieldName with
  | some mn, some fn => some { modName := mn, fieldName := fn, kind := e.desc.kindByte }
  | _, _ => none

def mapMOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
      match f x, mapMOption f xs with
      | some y, some ys => some (y :: ys)
      | _, _ => none

/-- Convert all binary import entries to `NobleCoreWasmT2Sem.WasmImportDecl`s. -/
def WasmBinaryModule.importDecls (m : WasmBinaryModule) : Option (List WasmImportDecl) :=
  mapMOption WasmImportEntry.toImportDecl m.imports

/-- Sum total local variable declarations in a code body. -/
def totalLocalsCount (locs : List WasmLocalDecl) : Nat :=
  locs.foldl (fun acc ld => acc + ld.count) 0

/-- Full structural & safety validation of a decoded `.wasm` 1.0 module:
    - All import func type indices in bounds; all import/defined memory limits `min ≤ max ≤ 65536`
    - At most 1 linear memory (WASM 1.0 rule)
    - All function section type indices in bounds
    - `codes.length == funcs.length`
    - All export indices in bounds
    - All code bodies have `< 2^32` locals, decode cleanly under `decodeExtWasmBytes`, and pass
      `checkI64IndexWrapSafe` (rejecting any unguarded `0xA7` `i32.wrap_i64` fail-closed!) -/
def wasmModuleWellFormed (m : WasmBinaryModule) : Bool :=
  let numTypes := m.types.length
  let numFuncs := m.totalFuncCount
  let numMems := m.totalMemCount
  let importsOk := m.imports.all (fun imp =>
    isValidUtf8Bytes imp.modName && isValidUtf8Bytes imp.fieldName &&
    match imp.desc with
    | .func tidx => decide (tidx < numTypes)
    | .memory lim => lim.valid)
  let funcsOk := m.funcs.all (fun tidx => decide (tidx < numTypes))
  let memsOk := m.memories.all WasmMemLimits.valid && decide (numMems ≤ 1)
  let exportsOk := m.exports.all (fun ex =>
    isValidUtf8Bytes ex.name &&
    match ex.kind with
    | .func => decide (ex.index < numFuncs)
    | .memory => decide (ex.index < numMems))
  let codesOk := decide (m.codes.length == m.funcs.length) &&
    m.codes.all (fun cb =>
      decide (totalLocalsCount cb.locals < WASM_U32_LIMIT) &&
      match decodeExtWasmBytes cb.exprBytes with
      | none => false
      | some instrs => checkI64IndexWrapSafe instrs)
  importsOk && funcsOk && memsOk && exportsOk && codesOk

/-- Resolve an exported defined function by UTF-8 export name to its `WasmCodeBody`. -/
def lookupExportedFuncBody (m : WasmBinaryModule) (exportName : String) : Option WasmCodeBody :=
  match m.exports.find? (fun ex =>
      ex.kind == .func && decodeUtf8String ex.name == some exportName) with
  | none => none
  | some ex =>
      let impCnt := m.importedFuncCount
      if impCnt ≤ ex.index then
        m.codes[ex.index - impCnt]?
      else
        none

/-- **End-to-End Full `.wasm` 1.0 Module Binary Validator (`validateWasmModule`)**:
    1. Decodes exact `.wasm` binary bytes (magic, version, ordered non-duplicate sections,
       5th-byte ULEB128 `≤ 0x0f`, whole-input exhaustion).
    2. Enforces full structural & wrap-guard well-formedness (`wasmModuleWellFormed`).
    3. Gates every import against `WasmCapabilityPolicy`.
    4. Resolves the exported function body `exportName` and validates its raw bytecode against
       `elaborateCoreExpr core` via `NobleCoreWasmT2Sem.validateWasmT2`. -/
def validateWasmModule (policy : WasmCapabilityPolicy) (rawBytes : List UInt8)
    (exportName : String) (core : CoreExpr) : Bool :=
  match decodeWasmModule rawBytes with
  | none => false
  | some m =>
      if !wasmModuleWellFormed m then
        false
      else
        match m.importDecls with
        | none => false
        | some decls =>
            match lookupExportedFuncBody m exportName with
            | none => false
            | some codeBody =>
                codeBody.locals.isEmpty &&
                validateWasmT2 policy
                  { imports := decls, funcBodyBytes := codeBody.exprBytes }
                  (elaborateCoreExpr core)

/-- **Universal Full `.wasm` Module End-to-End Soundness Theorem (`validateWasmModule_sound`)**:
    Connects raw `.wasm` 1.0 module binary bytes directly to
    `NobleCoreWasmT2Sem.validateCoreToWasmT2_sound`, stamping `canonicalWasmT2Boundary`
    (`VerificationTier.T2_WASM_BYTECODE`, `hostWasmJitOutsideLeanTcb = true`). -/
theorem validateWasmModule_sound
    (policy : WasmCapabilityPolicy) (rawBytes : List UInt8)
    (exportName : String) (core : CoreExpr)
    (hValid : validateWasmModule policy rawBytes exportName core = true) :
    canonicalWasmT2Boundary.tier = .T2_WASM_BYTECODE ∧
    canonicalWasmT2Boundary.hostWasmJitOutsideLeanTcb = true ∧
    ∃ (m : WasmBinaryModule) (decls : List WasmImportDecl) (codeBody : WasmCodeBody),
      decodeWasmModule rawBytes = some m ∧
      wasmModuleWellFormed m = true ∧
      m.importDecls = some decls ∧
      importsAllowed policy decls = true ∧
      lookupExportedFuncBody m exportName = some codeBody ∧
      (∀ locals, execWasmBody locals codeBody.exprBytes = some (evalCoreExpr locals core)) := by
  unfold validateWasmModule at hValid
  cases hDec : decodeWasmModule rawBytes with
  | none => simp [hDec] at hValid
  | some m =>
      simp only [hDec] at hValid
      cases hWf : wasmModuleWellFormed m with
      | false => simp [hWf] at hValid
      | true =>
          simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValid
          cases hImps : m.importDecls with
          | none => simp [hImps] at hValid
          | some decls =>
              simp only [hImps] at hValid
              cases hBody : lookupExportedFuncBody m exportName with
              | none => simp [hBody] at hValid
              | some codeBody =>
                  simp only [hBody, Bool.and_eq_true] at hValid
                  rcases hValid with ⟨_, hT2⟩
                  refine ⟨rfl, rfl, m, decls, codeBody, rfl, hWf, hImps, ?_, hBody, ?_⟩
                  · exact (validateCoreToWasmT2_sound policy
                      { imports := decls, funcBodyBytes := codeBody.exprBytes }
                      core hT2 (fun _ => 0)).1
                  · intro locals
                    exact (validateCoreToWasmT2_sound policy
                      { imports := decls, funcBodyBytes := codeBody.exprBytes }
                      core hT2 locals).2

/-! ## 6. Concrete Certified Full `.wasm` 1.0 Module Binaries -/

/-- Shared 5-argument `i32` function signature `(i32, i32, i32, i32, i32) -> i32`. -/
def fnType5I32ToI32 : WasmFuncType :=
  { params := [.i32, .i32, .i32, .i32, .i32], results := [.i32] }

/-- Full `.wasm` 1.0 module wrapping `NobleCoreWasmT2Sem.wasmMod_vec_push_status_u32`
    with bounded 1..16 page linear memory (`64 KiB .. 1 MiB`) and named exports. -/
def wasmBinMod_vec_push_status_u32 : WasmBinaryModule :=
  { types := [fnType5I32ToI32]
    imports := []
    funcs := [0]
    memories := [{ minPages := 1, maxPages := some 16 }]
    exports := [
      { name := asciiBytes "vec_push_status_u32", kind := .func, index := 0 },
      { name := asciiBytes "memory", kind := .memory, index := 0 }
    ]
    codes := [{ locals := [], exprBytes := wasmMod_vec_push_status_u32.funcBodyBytes }] }

/-- Exact encoded `.wasm` 1.0 binary bytes for `vec_push_status_u32`. -/
def fullWasmBytes_vec_push_status_u32 : List UInt8 :=
  encodeWasmModule wasmBinMod_vec_push_status_u32

/-- Full `.wasm` 1.0 module wrapping `NobleCoreWasmT2Sem.wasmMod_frame_step_status`
    with bounded 1..16 page linear memory and named exports. -/
def wasmBinMod_frame_step_status : WasmBinaryModule :=
  { types := [fnType5I32ToI32]
    imports := []
    funcs := [0]
    memories := [{ minPages := 1, maxPages := some 16 }]
    exports := [
      { name := asciiBytes "frame_step_status", kind := .func, index := 0 },
      { name := asciiBytes "memory", kind := .memory, index := 0 }
    ]
    codes := [{ locals := [], exprBytes := wasmMod_frame_step_status.funcBodyBytes }] }

/-- Exact encoded `.wasm` 1.0 binary bytes for `frame_step_status`. -/
def fullWasmBytes_frame_step_status : List UInt8 :=
  encodeWasmModule wasmBinMod_frame_step_status

theorem cert_full_wasm_vec_push_status_u32_roundtrip :
    decodeWasmModule fullWasmBytes_vec_push_status_u32 = some wasmBinMod_vec_push_status_u32 :=
  decodeWasmModule_encodeWasmModule wasmBinMod_vec_push_status_u32 (by decide)

theorem cert_full_wasm_vec_push_status_u32_valid :
    validateWasmModule pureNoImportPolicy fullWasmBytes_vec_push_status_u32
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = true := by
  unfold validateWasmModule
  rw [cert_full_wasm_vec_push_status_u32_roundtrip]
  decide

/-- **Certified Full `.wasm` Binary Theorem for `vec_push_status_u32`**:
    Full binary module decodes cleanly, passes structural + wrap + import checks, and executes
    to the exact `Noble Core` semantics for ALL inputs, stamped `T2_WASM_BYTECODE`. -/
theorem cert_full_wasm_vec_push_status_u32 :
    canonicalWasmT2Boundary.tier = .T2_WASM_BYTECODE ∧
    canonicalWasmT2Boundary.hostWasmJitOutsideLeanTcb = true ∧
    ∃ (m : WasmBinaryModule) (decls : List WasmImportDecl) (codeBody : WasmCodeBody),
      decodeWasmModule fullWasmBytes_vec_push_status_u32 = some m ∧
      wasmModuleWellFormed m = true ∧
      m.importDecls = some decls ∧
      importsAllowed pureNoImportPolicy decls = true ∧
      lookupExportedFuncBody m "vec_push_status_u32" = some codeBody ∧
      (∀ locals, execWasmBody locals codeBody.exprBytes =
        some (evalCoreExpr locals (coreVecPushStatus layoutU32))) :=
  validateWasmModule_sound pureNoImportPolicy fullWasmBytes_vec_push_status_u32
    "vec_push_status_u32" (coreVecPushStatus layoutU32) cert_full_wasm_vec_push_status_u32_valid

theorem cert_full_wasm_frame_step_status_roundtrip :
    decodeWasmModule fullWasmBytes_frame_step_status = some wasmBinMod_frame_step_status :=
  decodeWasmModule_encodeWasmModule wasmBinMod_frame_step_status (by decide)

theorem cert_full_wasm_frame_step_status_valid :
    validateWasmModule pureNoImportPolicy fullWasmBytes_frame_step_status
      "frame_step_status" coreFrameStepStatus = true := by
  unfold validateWasmModule
  rw [cert_full_wasm_frame_step_status_roundtrip]
  decide

/-- **Certified Full `.wasm` Binary Theorem for `frame_step_status`**:
    Full binary module decodes cleanly, passes structural + wrap + import checks, and executes
    to the exact `Noble Core` `frame_step_status` semantics for ALL inputs. -/
theorem cert_full_wasm_frame_step_status :
    canonicalWasmT2Boundary.tier = .T2_WASM_BYTECODE ∧
    canonicalWasmT2Boundary.hostWasmJitOutsideLeanTcb = true ∧
    ∃ (m : WasmBinaryModule) (decls : List WasmImportDecl) (codeBody : WasmCodeBody),
      decodeWasmModule fullWasmBytes_frame_step_status = some m ∧
      wasmModuleWellFormed m = true ∧
      m.importDecls = some decls ∧
      importsAllowed pureNoImportPolicy decls = true ∧
      lookupExportedFuncBody m "frame_step_status" = some codeBody ∧
      (∀ locals, execWasmBody locals codeBody.exprBytes =
        some (evalCoreExpr locals coreFrameStepStatus)) :=
  validateWasmModule_sound pureNoImportPolicy fullWasmBytes_frame_step_status
    "frame_step_status" coreFrameStepStatus cert_full_wasm_frame_step_status_valid

/-! ## 7. Fail-Closed Negative Controls (All 6 Categories Proved in Lean) -/

/-- Negative Control 1a: Bad magic bytes (`\0asn` instead of `\0asm`) rejected fail-closed. -/
def badWasm_badMagic : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6E, 0x01, 0x00, 0x00, 0x00]

theorem neg_bad_magic_rejected :
    decodeWasmModule badWasm_badMagic = none ∧
    validateWasmModule pureNoImportPolicy badWasm_badMagic
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 1b: Unsupported binary version (`2` instead of `1`) rejected fail-closed. -/
def badWasm_badVersion : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x02, 0x00, 0x00, 0x00]

theorem neg_bad_version_rejected :
    decodeWasmModule badWasm_badVersion = none ∧
    validateWasmModule pureNoImportPolicy badWasm_badVersion
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 2a: Out-of-order sections (Function `id=3` before Type `id=1`) rejected. -/
def badWasm_outOfOrderSections : List UInt8 :=
  WASM_HEADER ++
  encodeSection SEC_FUNCTION (encodeFuncSection [0]) ++
  encodeSection SEC_TYPE (encodeTypeSection [fnType5I32ToI32])

theorem neg_out_of_order_sections_rejected :
    decodeWasmModule badWasm_outOfOrderSections = none ∧
    validateWasmModule pureNoImportPolicy badWasm_outOfOrderSections
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false :=
  ⟨by decide, by decide⟩

/-- Negative Control 2b: Duplicate section (`id=1` repeated twice) rejected fail-closed. -/
def badWasm_duplicateSection : List UInt8 :=
  WASM_HEADER ++
  encodeSection SEC_TYPE (encodeTypeSection [fnType5I32ToI32]) ++
  encodeSection SEC_TYPE (encodeTypeSection [fnType5I32ToI32])

theorem neg_duplicate_section_rejected :
    decodeWasmModule badWasm_duplicateSection = none ∧
    validateWasmModule pureNoImportPolicy badWasm_duplicateSection
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false :=
  ⟨by decide, by decide⟩

/-- Negative Control 3: Unauthorized host import (`env.host_exec_shell`) in full `.wasm` binary
    rejected fail-closed against `pureNoImportPolicy`. -/
def badMod_unauthorizedImportBin : WasmBinaryModule :=
  { types := [fnType5I32ToI32]
    imports := [{
      modName := asciiBytes "env"
      fieldName := asciiBytes "host_exec_shell"
      desc := .func 0
    }]
    funcs := [0]
    memories := []
    exports := [{ name := asciiBytes "vec_push_status_u32", kind := .func, index := 1 }]
    codes := [{ locals := [], exprBytes := wasmMod_vec_push_status_u32.funcBodyBytes }] }

def badWasm_unauthorizedImport : List UInt8 :=
  encodeWasmModule badMod_unauthorizedImportBin

theorem neg_unauthorized_import_module_rejected :
    validateWasmModule pureNoImportPolicy badWasm_unauthorizedImport
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false := by
  unfold validateWasmModule badWasm_unauthorizedImport
  rw [decodeWasmModule_encodeWasmModule badMod_unauthorizedImportBin (by decide)]
  decide

/-- Negative Control 4: 5th-byte ULEB128 overflow (`0x80 0x80 0x80 0x80 0x10`) rejected both
    directly by `decodeUleb128` AND inside a `.wasm` binary section header. -/
def badWasm_uleb5thByteOverflow : List UInt8 :=
  WASM_HEADER ++ [0x01, 0x80, 0x80, 0x80, 0x80, 0x10]

theorem neg_uleb128_5th_byte_overflow_rejected :
    decodeUleb128 [0x80, 0x80, 0x80, 0x80, 0x10] = none ∧
    decodeWasmModule badWasm_uleb5thByteOverflow = none ∧
    validateWasmModule pureNoImportPolicy badWasm_uleb5thByteOverflow
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 5: Out-of-bounds linear memory access (`addr + width > pages * 65536`)
    traps fail-closed (`none`), AND a memory section exceeding 65536 pages (4 GiB) is rejected
    by the module validator. -/
def onePageZeroMem : WasmLinearMem :=
  { pages := 1, maxPages := some 1, bytes := fun _ => 0 }

def badMod_memExceeds4GiB : WasmBinaryModule :=
  { types := [fnType5I32ToI32]
    imports := []
    funcs := [0]
    memories := [{ minPages := 65537, maxPages := none }]
    exports := [{ name := asciiBytes "vec_push_status_u32", kind := .func, index := 0 }]
    codes := [{ locals := [], exprBytes := wasmMod_vec_push_status_u32.funcBodyBytes }] }

theorem neg_oob_linear_mem_rejected :
    inBounds 65534 4 1 = false ∧
    wasmMemLoad32 onePageZeroMem 65534 0 = none ∧
    wasmMemStore32 onePageZeroMem 65534 0 0x12345678 = none ∧
    wasmModuleWellFormed badMod_memExceeds4GiB = false ∧
    validateWasmModule pureNoImportPolicy (encodeWasmModule badMod_memExceeds4GiB)
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false := by
  refine ⟨by decide, ?_, ?_, by decide, ?_⟩
  · exact wasmMemLoad32_oob_traps onePageZeroMem 65534 0 (by decide)
  · exact wasmMemStore32_oob_traps onePageZeroMem 65534 0 0x12345678 (by decide)
  · unfold validateWasmModule
    rw [decodeWasmModule_encodeWasmModule badMod_memExceeds4GiB (by decide)]
    decide

/-- Negative Control 6: Unguarded `i32.wrap_i64` (`0xA7`) rejected fail-closed both by
    `checkI64IndexWrapSafe` AND by the full `.wasm` module validator. -/
def unguardedI64WrapBodyBytes : List UInt8 :=
  [0x20, 0x00, 0xA7, 0x0B]

def badMod_unguardedWrapI64 : WasmBinaryModule :=
  { types := [{ params := [.i64], results := [.i32] }, fnType5I32ToI32]
    imports := []
    funcs := [0, 1]
    memories := [{ minPages := 1, maxPages := some 16 }]
    exports := [{ name := asciiBytes "vec_push_status_u32", kind := .func, index := 1 }]
    codes := [
      { locals := [], exprBytes := unguardedI64WrapBodyBytes },
      { locals := [], exprBytes := wasmMod_vec_push_status_u32.funcBodyBytes }
    ] }

theorem neg_unguarded_i32_wrap_i64_rejected :
    (∃ instrs, decodeExtWasmBytes unguardedI64WrapBodyBytes = some instrs ∧
      checkI64IndexWrapSafe instrs = false) ∧
    wasmModuleWellFormed badMod_unguardedWrapI64 = false ∧
    validateWasmModule pureNoImportPolicy (encodeWasmModule badMod_unguardedWrapI64)
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false := by
  refine ⟨⟨[.core (.localGet 0), .i32WrapI64, .core .endOp], by decide, by decide⟩,
    by decide, ?_⟩
  unfold validateWasmModule
  rw [decodeWasmModule_encodeWasmModule badMod_unguardedWrapI64 (by decide)]
  decide

/-! ## 8. Master Certificate Closure (Single-Pass Triple-Kernel Verification) -/

/-- Master certificate bundling the full `.wasm` 1.0 module binary semantics, exact 5th-byte
    ULEB128 enforcement, linear-memory bounds safety, 64-to-32 wrap-guard non-aliasing,
    universal encode/decode roundtrip, `validateWasmModule_sound`, certified full `.wasm`
    binaries, and all 6 fail-closed negative controls. -/
theorem noble_core_wasm_module_master_certificate :
    canonicalWasmT2Boundary.tier = .T2_WASM_BYTECODE ∧
    canonicalWasmT2Boundary.hostWasmJitOutsideLeanTcb = true ∧
    (∀ v, v < WASM_U32_LIMIT → ∀ rest, decodeUleb128 (encodeUleb128 v ++ rest) = some (v, rest)) ∧
    (∀ b0 b1 b2 b3 b4 rest,
      (b0.toNat &&& 0x80) ≠ 0 → (b1.toNat &&& 0x80) ≠ 0 →
      (b2.toNat &&& 0x80) ≠ 0 → (b3.toNat &&& 0x80) ≠ 0 →
      0x10 ≤ b4.toNat → decodeUleb128 (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = none) ∧
    (∀ mem base offset v, wasmMemLoad32 mem base offset = some v →
      base + offset + 4 ≤ mem.pages * WASM_PAGE_SIZE) ∧
    (∀ mem base offset, mem.pages * WASM_PAGE_SIZE < base + offset + 4 →
      wasmMemLoad32 mem base offset = none) ∧
    (∀ mem mem' base offset v, wasmMemStore32 mem base offset v = some mem' →
      wasmMemLoad32 mem' base offset = some v) ∧
    (∀ a b wa wb, checkedWrapI64Index a = some wa → checkedWrapI64Index b = some wb →
      wa = wb → a = b) ∧
    (∀ idx64, WASM_U32_LIMIT ≤ idx64.toNat → checkedWrapI64Index idx64 = none) ∧
    (∀ m, wasmModuleEncodable m = true → decodeWasmModule (encodeWasmModule m) = some m) ∧
    (decodeWasmModule fullWasmBytes_vec_push_status_u32 = some wasmBinMod_vec_push_status_u32) ∧
    (validateWasmModule pureNoImportPolicy fullWasmBytes_vec_push_status_u32
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = true) ∧
    (decodeWasmModule fullWasmBytes_frame_step_status = some wasmBinMod_frame_step_status) ∧
    (validateWasmModule pureNoImportPolicy fullWasmBytes_frame_step_status
      "frame_step_status" coreFrameStepStatus = true) ∧
    (decodeWasmModule badWasm_badMagic = none ∧ decodeWasmModule badWasm_badVersion = none) ∧
    (decodeWasmModule badWasm_outOfOrderSections = none ∧
      decodeWasmModule badWasm_duplicateSection = none) ∧
    (validateWasmModule pureNoImportPolicy badWasm_unauthorizedImport
      "vec_push_status_u32" (coreVecPushStatus layoutU32) = false) ∧
    (decodeUleb128 [0x80, 0x80, 0x80, 0x80, 0x10] = none ∧
      decodeWasmModule badWasm_uleb5thByteOverflow = none) ∧
    (inBounds 65534 4 1 = false ∧ wasmMemLoad32 onePageZeroMem 65534 0 = none ∧
      wasmModuleWellFormed badMod_memExceeds4GiB = false) ∧
    (wasmModuleWellFormed badMod_unguardedWrapI64 = false ∧
      validateWasmModule pureNoImportPolicy (encodeWasmModule badMod_unguardedWrapI64)
        "vec_push_status_u32" (coreVecPushStatus layoutU32) = false) :=
  ⟨rfl, rfl,
   decodeUleb128_encodeUleb128,
   decodeUleb128_fifth_byte_overflow_rejected,
   wasmMemLoad32_inBounds,
   wasmMemLoad32_oob_traps,
   wasmMemLoad32_store32_same,
   guarded_wrap_no_aliasing,
   guarded_wrap_rejects_ge_u32,
   decodeWasmModule_encodeWasmModule,
   cert_full_wasm_vec_push_status_u32_roundtrip,
   cert_full_wasm_vec_push_status_u32_valid,
   cert_full_wasm_frame_step_status_roundtrip,
   cert_full_wasm_frame_step_status_valid,
   ⟨neg_bad_magic_rejected.1, neg_bad_version_rejected.1⟩,
   ⟨neg_out_of_order_sections_rejected.1, neg_duplicate_section_rejected.1⟩,
   neg_unauthorized_import_module_rejected,
   ⟨neg_uleb128_5th_byte_overflow_rejected.1, neg_uleb128_5th_byte_overflow_rejected.2.1⟩,
   ⟨neg_oob_linear_mem_rejected.1, neg_oob_linear_mem_rejected.2.1,
    neg_oob_linear_mem_rejected.2.2.2.1⟩,
   ⟨neg_unguarded_i32_wrap_i64_rejected.2.1, neg_unguarded_i32_wrap_i64_rejected.2.2⟩⟩

#print axioms decodeUleb128_encodeUleb128
#print axioms decodeUleb128_fifth_byte_overflow_rejected
#print axioms wasmMemLoad32_inBounds
#print axioms wasmMemLoad32_oob_traps
#print axioms wasmMemLoad32_store32_same
#print axioms guarded_wrap_no_aliasing
#print axioms decodeWasmModule_encodeWasmModule
#print axioms validateWasmModule_sound
#print axioms cert_full_wasm_vec_push_status_u32
#print axioms cert_full_wasm_frame_step_status
#print axioms noble_core_wasm_module_master_certificate

end NobleCoreWasmModuleSem
