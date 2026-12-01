import NobleMemSem
import X86_64MemSem
import X86_64LoopInv
import X86_64Avx2Sem

/-!
# Formal Pure-Kernel Proof of Load-Bearing AVX-512BW + BMI1/BMI2 RESP Offset Indexer (`GPU-HW-54A`)

Pure Lean 4.35 kernel semantics, byte-level x86_64/VEX/EVEX decoder, Noble SSA delimiter-indexer
recognizer (`extractDelimiterIndexerProg`), and unbounded `∀ n < 2^62, ∀ max_offsets < 2^59`
formal binary translation validation (BTV) proof for `resp_index_lf_avx512` (191-byte standalone PIC
AVX-512BW + BMI1 + BMI2 delimiter/offset indexer compiled from real Noble `.nssa` source):

```c
int64_t resp_index_lf_avx512(
    const uint8_t *input,     // %rdi : readable span [input, input + n)
    uint64_t *out_offsets,    // %rsi : writable span [out_offsets, out_offsets + 8 * max_offsets)
    int64_t n,                // %rdx : 0 <= n < 2^62
    int64_t max_offsets       // %rcx : 0 <= max_offsets < 2^59
);
```

Properties proved with **ZERO `sorryAx`**, **ZERO native axioms** (`["propext", "Classical.choice",
"Quot.sound"]` strictly), and independently re-checked by `nanoda_bin` (on default 8 MB stack) and
`leanchecker-paranoid --fresh`:
1. Direct refinement against parsed `NobleMemSem.MemProgram` (`memAbiRefinesRespIndexUnboundedProg`):
   any Noble `.nssa` delimiter-indexer program (`\n`, `\r`, `:`, etc.) is recognized purely in-kernel
   by `extractDelimiterIndexerProg` and automatically proved by `resp_index_avx512_btv_prove`.
2. Linear-fuel termination (`respIndexLinearFuel n = 600 + 10 * n`) with zero faults/traps/OOB
   reads/OOB writes — including fault-suppressing masked EVEX `vmovdqu8 zmm1 {k2}{z}, [rdi + r9]`
   tail that never touches bytes at `>= n`.
3. Exact return count: `post.rax.toNat = min (specIndexByte mem input n delim).length max_offsets.toNat`.
4. Exact little-endian `u64` offset array: for every `j < post.rax.toNat`,
   `readU64 post.mem (out_offsets + 8 * j) = BitVec.ofNat 64 ((specIndexByte mem input n delim)[j]!)`,
   strictly ascending, `< n`, and every indexed input byte equals `delim` (`0x0A` for LF).
5. Exact caller-memory frame preservation (`memFramePreserved`): every byte outside
   `[out_offsets, out_offsets + 8 * max_offsets)` AND every unused output byte in
   `[out_offsets + 8 * post.rax, out_offsets + 8 * max_offsets)` is bit-for-bit untouched.
6. Strict preservation of callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, and `retPc`.
7. Fail-closed negative theorems: 1-bit delimiter tamper (`0x0A -> 0x0B`) rejected by
   `validateRespIndexBtvMatch` AND mathematically refuted, plus mutated EVEX opcode rejection.
-/

namespace X86_64RespIndexSem

open NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem

/-! ## 1. Pure Functional Specification (`specIndexByte` & `writeOffsetsU64`) -/

/-- Exact ascending list of all byte offsets `i ∈ [start, start + len)` with `mem[base + i] = delim`. -/
def specIndexByteAux (mem : Mem) (base : BitVec 64) (delim : BitVec 8) (start : Nat) :
    Nat → List Nat
  | 0 => []
  | k + 1 =>
      if readU8Bv mem (base + BitVec.ofNat 64 start) == delim then
        start :: specIndexByteAux mem base delim (start + 1) k
      else
        specIndexByteAux mem base delim (start + 1) k

/-- Pure functional specification: exact ascending list of all `i < n` with `mem[base + i] = delim`. -/
def specIndexByte (mem : Mem) (base : BitVec 64) (n : Nat) (delim : BitVec 8) : List Nat :=
  specIndexByteAux mem base delim 0 n

theorem specIndexByteAux_zero (mem : Mem) (base : BitVec 64) (delim : BitVec 8) (s : Nat) :
    specIndexByteAux mem base delim s 0 = [] := rfl

theorem specIndexByteAux_add (mem : Mem) (base : BitVec 64) (delim : BitVec 8) (s a b : Nat) :
    specIndexByteAux mem base delim s (a + b) =
      specIndexByteAux mem base delim s a ++ specIndexByteAux mem base delim (s + a) b := by
  induction a generalizing s with
  | zero => simp [specIndexByteAux]
  | succ k ih =>
      have hadd : k + 1 + b = (k + b) + 1 := by omega
      rw [hadd]
      simp only [specIndexByteAux]
      have h1 : s + 1 + k = s + (k + 1) := by omega
      cases h : (readU8Bv mem (base + BitVec.ofNat 64 s) == delim)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (s + 1), h1]
      · simp only [↓reduceIte, List.cons_append]
        rw [ih (s + 1), h1]

theorem specIndexByteAux_length_le (mem : Mem) (base : BitVec 64) (delim : BitVec 8)
    (s len : Nat) : (specIndexByteAux mem base delim s len).length ≤ len := by
  induction len generalizing s with
  | zero => simp [specIndexByteAux]
  | succ k ih =>
      simp only [specIndexByteAux]
      split
      · simp only [List.length_cons]
        have := ih (s + 1); omega
      · have := ih (s + 1); omega

theorem specIndexByteAux_mem_props {mem : Mem} {base : BitVec 64} {delim : BitVec 8}
    {s len i : Nat} (hi : i ∈ specIndexByteAux mem base delim s len) :
    s ≤ i ∧ i < s + len ∧ readU8Bv mem (base + BitVec.ofNat 64 i) = delim := by
  induction len generalizing s with
  | zero => simp [specIndexByteAux] at hi
  | succ k ih =>
      simp only [specIndexByteAux] at hi
      cases h : (readU8Bv mem (base + BitVec.ofNat 64 s) == delim)
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hi
        rcases ih hi with ⟨h1, h2, h3⟩
        exact ⟨by omega, by omega, h3⟩
      · simp only [h, ↓reduceIte, List.mem_cons] at hi
        rcases hi with rfl | htail
        · exact ⟨Nat.le_refl _, by omega, beq_iff_eq.mp h⟩
        · rcases ih htail with ⟨h1, h2, h3⟩
          exact ⟨by omega, by omega, h3⟩

theorem specIndexByteAux_pairwise_lt (mem : Mem) (base : BitVec 64) (delim : BitVec 8)
    (s len : Nat) : List.Pairwise (· < ·) (specIndexByteAux mem base delim s len) := by
  induction len generalizing s with
  | zero => simp [specIndexByteAux]
  | succ k ih =>
      simp only [specIndexByteAux]
      split
      · refine List.pairwise_cons.mpr ⟨?_, ih (s + 1)⟩
        intro y hy
        have ⟨hge, _, _⟩ := specIndexByteAux_mem_props hy
        omega
      · exact ih (s + 1)

theorem specIndexByte_pairwise_lt (mem : Mem) (base : BitVec 64) (n : Nat) (delim : BitVec 8) :
    List.Pairwise (· < ·) (specIndexByte mem base n delim) :=
  specIndexByteAux_pairwise_lt mem base delim 0 n

theorem specIndexByteAux_congr {m1 m2 : Mem} {base : BitVec 64} {delim : BitVec 8}
    {s len : Nat}
    (h : ∀ k, s ≤ k → k < s + len → m1 (base + BitVec.ofNat 64 k) = m2 (base + BitVec.ofNat 64 k)) :
    specIndexByteAux m1 base delim s len = specIndexByteAux m2 base delim s len := by
  induction len generalizing s with
  | zero => rfl
  | succ k ih =>
      have hs : m1 (base + BitVec.ofNat 64 s) = m2 (base + BitVec.ofNat 64 s) :=
        h s (Nat.le_refl _) (by omega)
      have htail : specIndexByteAux m1 base delim (s + 1) k = specIndexByteAux m2 base delim (s + 1) k :=
        ih fun j h1 h2 => h j (by omega) (by omega)
      simp only [specIndexByteAux, readU8Bv, hs, htail]
      rfl

/-- Pure functional little-endian `u64` writer for an offset list starting at slot `idx`. -/
def writeOffsetsU64Aux (m : Mem) (base : BitVec 64) (idx : Nat) : List Nat → Mem
  | [] => m
  | off :: rest =>
      writeOffsetsU64Aux
        (writeU64 m (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 64 off))
        base (idx + 1) rest

/-- Pure functional post-memory specification for `resp_index_lf_avx512`. -/
def specRespIndexMem (m : Mem) (input outBase : BitVec 64) (n maxOff : Nat) (delim : BitVec 8) :
    Mem :=
  writeOffsetsU64Aux m outBase 0 ((specIndexByte m input n delim).take maxOff)

theorem writeOffsetsU64Aux_append (m : Mem) (base : BitVec 64) (idx : Nat) (xs ys : List Nat) :
    writeOffsetsU64Aux m base idx (xs ++ ys) =
      writeOffsetsU64Aux (writeOffsetsU64Aux m base idx xs) base (idx + xs.length) ys := by
  induction xs generalizing m idx with
  | nil => simp [writeOffsetsU64Aux]
  | cons x xs ih =>
      simp only [List.cons_append, writeOffsetsU64Aux, List.length_cons]
      rw [ih]
      have h : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
      rw [h]

private theorem addr_add_ne_of_lt {addr : BitVec 64} {a b : Nat} (ha : a < 8) (hb : b < 8)
    (hne : a ≠ b) : addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b := by
  intro h
  have hsub : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (fun z => z - addr) h
    simpa [BitVec.add_comm] using this
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  omega

private theorem writeU64_preserves_outside_slot (m : Mem) (base : BitVec 64) (idx : Nat)
    (v : BitVec 64) (addr : BitVec 64)
    (hdiff : ∀ b < 8, addr ≠ base + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 b) :
    writeU64 m (base + BitVec.ofNat 64 (8 * idx)) v addr = m addr := by
  have h0 : addr ≠ base + BitVec.ofNat 64 (8 * idx) := by
    have := hdiff 0 (by omega); simpa using this
  have h1 := hdiff 1 (by omega)
  have h2 := hdiff 2 (by omega)
  have h3 := hdiff 3 (by omega)
  have h4 := hdiff 4 (by omega)
  have h5 := hdiff 5 (by omega)
  have h6 := hdiff 6 (by omega)
  have h7 := hdiff 7 (by omega)
  simp [writeU64, writeU8Bv, writeU8,
    beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7]

private theorem writeU64_byte_at (m : Mem) (addr : BitVec 64) (v : BitVec 64) (k : Nat) (hk : k < 8) :
    (writeU64 m addr v (addr + BitVec.ofNat 64 k)).toBitVec = BitVec.extractLsb' (8 * k) 8 v := by
  have hne : ∀ a b, a < 8 → b < 8 → a ≠ b →
      (addr + BitVec.ofNat 64 a == addr + BitVec.ofNat 64 b) = false :=
    fun a b ha hb h => beq_false_of_ne (addr_add_ne_of_lt ha hb h)
  have h0b : ∀ b, 0 < b → b < 8 → (addr == addr + BitVec.ofNat 64 b) = false := by
    intro b hb1 hb2
    have h := hne 0 b (by omega) hb2 (by omega)
    simpa using h
  match k, hk with
  | 0, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        h0b 1 (by omega) (by omega), h0b 2 (by omega) (by omega), h0b 3 (by omega) (by omega),
        h0b 4 (by omega) (by omega), h0b 5 (by omega) (by omega), h0b 6 (by omega) (by omega),
        h0b 7 (by omega) (by omega)]
  | 1, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        show (addr + 1#64 == addr + 2#64) = false from hne 1 2 (by omega) (by omega) (by omega),
        show (addr + 1#64 == addr + 3#64) = false from hne 1 3 (by omega) (by omega) (by omega),
        show (addr + 1#64 == addr + 4#64) = false from hne 1 4 (by omega) (by omega) (by omega),
        show (addr + 1#64 == addr + 5#64) = false from hne 1 5 (by omega) (by omega) (by omega),
        show (addr + 1#64 == addr + 6#64) = false from hne 1 6 (by omega) (by omega) (by omega),
        show (addr + 1#64 == addr + 7#64) = false from hne 1 7 (by omega) (by omega) (by omega)]
  | 2, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        show (addr + 2#64 == addr + 3#64) = false from hne 2 3 (by omega) (by omega) (by omega),
        show (addr + 2#64 == addr + 4#64) = false from hne 2 4 (by omega) (by omega) (by omega),
        show (addr + 2#64 == addr + 5#64) = false from hne 2 5 (by omega) (by omega) (by omega),
        show (addr + 2#64 == addr + 6#64) = false from hne 2 6 (by omega) (by omega) (by omega),
        show (addr + 2#64 == addr + 7#64) = false from hne 2 7 (by omega) (by omega) (by omega)]
  | 3, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        show (addr + 3#64 == addr + 4#64) = false from hne 3 4 (by omega) (by omega) (by omega),
        show (addr + 3#64 == addr + 5#64) = false from hne 3 5 (by omega) (by omega) (by omega),
        show (addr + 3#64 == addr + 6#64) = false from hne 3 6 (by omega) (by omega) (by omega),
        show (addr + 3#64 == addr + 7#64) = false from hne 3 7 (by omega) (by omega) (by omega)]
  | 4, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        show (addr + 4#64 == addr + 5#64) = false from hne 4 5 (by omega) (by omega) (by omega),
        show (addr + 4#64 == addr + 6#64) = false from hne 4 6 (by omega) (by omega) (by omega),
        show (addr + 4#64 == addr + 7#64) = false from hne 4 7 (by omega) (by omega) (by omega)]
  | 5, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        show (addr + 5#64 == addr + 6#64) = false from hne 5 6 (by omega) (by omega) (by omega),
        show (addr + 5#64 == addr + 7#64) = false from hne 5 7 (by omega) (by omega) (by omega)]
  | 6, _ =>
      simp [writeU64, writeU8Bv, writeU8,
        show (addr + 6#64 == addr + 7#64) = false from hne 6 7 (by omega) (by omega) (by omega)]
  | 7, _ =>
      simp [writeU64, writeU8Bv, writeU8]

private theorem bit_shifted_extract8 (v : BitVec 64) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    (BitVec.zeroExtend 64 (BitVec.extractLsb' s 8 v) <<< (BitVec.ofNat 64 s)).getLsbD i =
      if s ≤ i ∧ i < s + 8 then v.getLsbD i else false := by
  have hsh : (BitVec.zeroExtend 64 (BitVec.extractLsb' s 8 v) <<< (BitVec.ofNat 64 s)) =
      BitVec.zeroExtend 64 (BitVec.extractLsb' s 8 v) <<< s := by
    change BitVec.zeroExtend 64 (BitVec.extractLsb' s 8 v) <<< (BitVec.ofNat 64 s).toNat = _
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hsh, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h1 : s ≤ i
  · by_cases h2 : i < s + 8
    · simp [hi, h1, h2, show ¬(i < s) by omega, show i - s < 64 by omega,
        show i - s < 8 by omega, show s + (i - s) = i by omega]
    · simp [hi, h1, h2, show ¬(i < s) by omega, show ¬(i - s < 8) by omega]
  · simp [hi, h1, show i < s by omega]

private theorem readU64_writeU64_self (m : Mem) (addr : BitVec 64) (v : BitVec 64) :
    readU64 (writeU64 m addr v) addr = v := by
  unfold readU64
  have hb0 : (writeU64 m addr v addr).toBitVec = BitVec.extractLsb' 0 8 v := by
    have := writeU64_byte_at m addr v 0 (by omega)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.mul_zero] using this
  have hb1 := writeU64_byte_at m addr v 1 (by omega)
  have hb2 := writeU64_byte_at m addr v 2 (by omega)
  have hb3 := writeU64_byte_at m addr v 3 (by omega)
  have hb4 := writeU64_byte_at m addr v 4 (by omega)
  have hb5 := writeU64_byte_at m addr v 5 (by omega)
  have hb6 := writeU64_byte_at m addr v 6 (by omega)
  have hb7 := writeU64_byte_at m addr v 7 (by omega)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or]
  have h0 : (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)).getLsbD i =
      if i < 8 then v.getLsbD i else false := by
    simp [BitVec.getLsbD_extractLsb', hi]
  rw [h0,
    bit_shifted_extract8 v 8 i (by omega) hi, bit_shifted_extract8 v 16 i (by omega) hi,
    bit_shifted_extract8 v 24 i (by omega) hi, bit_shifted_extract8 v 32 i (by omega) hi,
    bit_shifted_extract8 v 40 i (by omega) hi, bit_shifted_extract8 v 48 i (by omega) hi,
    bit_shifted_extract8 v 56 i (by omega) hi]
  by_cases c0 : i < 8
  · simp [c0, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
      show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
      show ¬(56 ≤ i) by omega]
  · by_cases c1 : i < 16
    · simp [c0, c1, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
        show ¬(56 ≤ i) by omega]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega]
      · by_cases c3 : i < 32
        · simp [c0, c1, c2, c3, show 24 ≤ i by omega,
            show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
            show ¬(56 ≤ i) by omega]
        · by_cases c4 : i < 40
          · simp [c0, c1, c2, c3, c4, show 32 ≤ i by omega,
              show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases c5 : i < 48
            · simp [c0, c1, c2, c3, c4, c5, show 40 ≤ i by omega,
                show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
            · by_cases c6 : i < 56
              · simp [c0, c1, c2, c3, c4, c5, c6, show 48 ≤ i by omega,
                  show ¬(56 ≤ i) by omega]
              · simp [c0, c1, c2, c3, c4, c5, c6, show 56 ≤ i by omega, show i < 64 by omega]

theorem writeOffsetsU64Aux_preserves_outside (m : Mem) (base : BitVec 64) (idx : Nat)
    (xs : List Nat) (addr : BitVec 64)
    (hbound : 8 * (idx + xs.length) < 2 ^ 64)
    (hout : ∀ k, 8 * idx ≤ k → k < 8 * (idx + xs.length) → addr ≠ base + BitVec.ofNat 64 k) :
    writeOffsetsU64Aux m base idx xs addr = m addr := by
  induction xs generalizing m idx with
  | nil => rfl
  | cons x xs ih =>
      simp only [writeOffsetsU64Aux]
      rw [ih _ (idx + 1) (by simp only [List.length_cons] at hbound; omega)
        (fun k h1 h2 => hout k (by omega) (by simp only [List.length_cons]; omega))]
      apply writeU64_preserves_outside_slot
      intro b hb
      have heq : base + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 b =
          base + BitVec.ofNat 64 (8 * idx + b) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [List.length_cons] at hbound
        omega
      rw [heq]
      exact hout (8 * idx + b) (by omega) (by simp only [List.length_cons]; omega)

theorem readU64_writeOffsetsU64Aux (m : Mem) (base : BitVec 64) (idx : Nat)
    (xs : List Nat) (j : Nat) (hj : j < xs.length)
    (hbound : 8 * (idx + xs.length) < 2 ^ 64) :
    readU64 (writeOffsetsU64Aux m base idx xs) (base + BitVec.ofNat 64 (8 * (idx + j))) =
      BitVec.ofNat 64 (xs[j]) := by
  induction xs generalizing m idx j with
  | nil => simp at hj
  | cons x xs ih =>
      cases j with
      | zero =>
          simp only [Nat.add_zero, writeOffsetsU64Aux, List.getElem_cons_zero]
          have hpres : ∀ b < 8,
              writeOffsetsU64Aux
                (writeU64 m (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 64 x))
                base (idx + 1) xs (base + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 b) =
              writeU64 m (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 64 x)
                (base + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 b) := by
            intro b hb
            apply writeOffsetsU64Aux_preserves_outside
            · simp only [List.length_cons] at hbound; omega
            · intro k hk1 hk2 heq
              have heq' : base + BitVec.ofNat 64 (8 * idx + b) = base + BitVec.ofNat 64 k := by
                rw [← heq, BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                simp only [List.length_cons] at hbound; omega
              have hsub : BitVec.ofNat 64 (8 * idx + b) = BitVec.ofNat 64 k := by
                have := congrArg (fun z => z - base) heq'
                simpa using this
              have hnat := congrArg BitVec.toNat hsub
              simp only [BitVec.toNat_ofNat] at hnat
              simp only [List.length_cons] at hbound
              omega
          have h0 := hpres 0 (by omega); simp only [BitVec.add_zero] at h0
          have h1 := hpres 1 (by omega)
          have h2 := hpres 2 (by omega)
          have h3 := hpres 3 (by omega)
          have h4 := hpres 4 (by omega)
          have h5 := hpres 5 (by omega)
          have h6 := hpres 6 (by omega)
          have h7 := hpres 7 (by omega)
          unfold readU64
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
          exact readU64_writeU64_self m (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 64 x)
      | succ j' =>
          simp only [writeOffsetsU64Aux, List.getElem_cons_succ]
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq]
          exact ih _ (idx + 1) j' (by simp only [List.length_cons] at hj; omega)
            (by simp only [List.length_cons] at hbound; omega)

theorem writeOffsetsU64Aux_frame_preserved (m : Mem) (base : BitVec 64) (xs : List Nat)
    (hbound : 8 * xs.length < 2 ^ 64) :
    memFramePreserved m (writeOffsetsU64Aux m base 0 xs)
      [(base, BitVec.ofNat 64 (8 * xs.length))] := by
  intro addr hout
  have hnotin : ¬ inRange addr (base, BitVec.ofNat 64 (8 * xs.length)) := hout _ (List.Mem.head _)
  apply writeOffsetsU64Aux_preserves_outside m base 0 xs addr (by omega)
  intro k _ hk heq
  apply hnotin
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
  rw [heq]
  have hsub : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## 2. BMI1/BMI2 Bit-Mask Extraction Algebra (`tzcnt`, `blsr`, `shrx`, `maskBitOffsets`) -/

/-- Lowest set bit index in `[lo, lo + fuel)`, or `64` if none is set. -/
def firstSetBitFrom (x : BitVec 64) (lo : Nat) : Nat → Nat
  | 0 => 64
  | fuel + 1 => if x.getLsbD lo then lo else firstSetBitFrom x (lo + 1) fuel

/-- Exact 64-bit `TZCNT` result as `Nat` (`0..63` for nonzero `x`, `64` for `0`). -/
def tzcnt64Nat (x : BitVec 64) : Nat := firstSetBitFrom x 0 64

/-- Exact 64-bit `TZCNT` result as `BitVec 64`. -/
@[simp] def tzcnt64Bv (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (tzcnt64Nat x)

/-- Exact 64-bit `BLSR` (`(x - 1) & x`): resets the lowest set bit. -/
@[simp] def blsr64Val (x : BitVec 64) : BitVec 64 := (x - 1#64) &&& x

/-- Exact 64-bit `SHRX` (`src >>> (cnt & 63)`): flagless logical right shift. -/
@[simp] def shrx64Val (src cnt : BitVec 64) : BitVec 64 := src >>> (cnt &&& 63#64).toNat

/-- Ascending list of `base + j` for all `j ∈ [lo, lo + fuel)` with bit `j` set in `x`. -/
def maskBitOffsetsFrom (x : BitVec 64) (base lo : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
      if x.getLsbD lo then (base + lo) :: maskBitOffsetsFrom x base (lo + 1) fuel
      else maskBitOffsetsFrom x base (lo + 1) fuel

/-- Ascending list of `base + j` for all set bits `j < 64` in 64-bit mask `x`. -/
def maskBitOffsets (x : BitVec 64) (base : Nat) : List Nat :=
  maskBitOffsetsFrom x base 0 64

theorem firstSetBitFrom_props (x : BitVec 64) (lo fuel : Nat) (hbound : lo + fuel ≤ 64) :
    (firstSetBitFrom x lo fuel = 64 ∧ ∀ j, lo ≤ j → j < lo + fuel → x.getLsbD j = false) ∨
    (lo ≤ firstSetBitFrom x lo fuel ∧ firstSetBitFrom x lo fuel < lo + fuel ∧
      x.getLsbD (firstSetBitFrom x lo fuel) = true ∧
      ∀ j, lo ≤ j → j < firstSetBitFrom x lo fuel → x.getLsbD j = false) := by
  induction fuel generalizing lo with
  | zero =>
      left; exact ⟨rfl, fun _ h1 h2 => by omega⟩
  | succ k ih =>
      unfold firstSetBitFrom
      cases hbit : x.getLsbD lo
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases ih (lo + 1) (by omega) with ⟨h64, hall⟩ | ⟨hge, hlt, hset, hpre⟩
        · left
          refine ⟨h64, fun j hj1 hj2 => ?_⟩
          by_cases heq : j = lo
          · subst heq; exact hbit
          · exact hall j (by omega) (by omega)
        · right
          refine ⟨by omega, by omega, hset, fun j hj1 hj2 => ?_⟩
          by_cases heq : j = lo
          · subst heq; exact hbit
          · exact hpre j (by omega) hj2
      · simp only [↓reduceIte]
        right
        exact ⟨Nat.le_refl _, by omega, hbit, fun _ h1 h2 => by omega⟩

theorem tzcnt64Nat_zero : tzcnt64Nat 0#64 = 64 := by decide

theorem tzcnt64Nat_ne_zero {x : BitVec 64} (hx : x ≠ 0#64) :
    tzcnt64Nat x < 64 ∧ x.getLsbD (tzcnt64Nat x) = true ∧
      ∀ j < tzcnt64Nat x, x.getLsbD j = false := by
  rcases firstSetBitFrom_props x 0 64 (by omega) with ⟨_, hall⟩ | ⟨_, hlt, hset, hpre⟩
  · exfalso; apply hx
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa using hall j (Nat.zero_le _) hj
  · exact ⟨hlt, hset, fun j hj => hpre j (Nat.zero_le _) hj⟩

private theorem nat_testBit_eq_mod2 (n k : Nat) :
    Nat.testBit n k = decide ((n / 2 ^ k) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (n / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl

private theorem mod_pow_of_lowest_bit (n t : Nat)
    (hlo : ∀ j < t, Nat.testBit n j = false)
    (ht : Nat.testBit n t = true) :
    n % 2 ^ (t + 1) = 2 ^ t := by
  have hmod : n % 2 ^ t = 0 := by
    clear ht
    induction t with
    | zero => exact Nat.mod_one n
    | succ k ih =>
        have hprev : n % 2 ^ k = 0 := ih fun j hj => hlo j (by omega)
        have hk : Nat.testBit n k = false := hlo k (by omega)
        rw [nat_testBit_eq_mod2] at hk
        have hlt2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hk0 : (n / 2 ^ k) % 2 = 0 := by
          cases h : (n / 2 ^ k) % 2 with
          | zero => rfl
          | succ m =>
              have hm : m = 0 := by omega
              subst hm; rw [h] at hk; cases hk
        have hdiv : n = 2 ^ k * (n / 2 ^ k) := by
          have := Nat.div_add_mod n (2 ^ k); omega
        have h2 : n / 2 ^ k = 2 * ((n / 2 ^ k) / 2) := by
          have := Nat.div_add_mod (n / 2 ^ k) 2; omega
        rw [Nat.pow_succ]
        have hmul : n = (2 ^ k * 2) * ((n / 2 ^ k) / 2) := by
          have hstep : 2 ^ k * (n / 2 ^ k) = 2 ^ k * (2 * ((n / 2 ^ k) / 2)) := congrArg (2 ^ k * ·) h2
          exact hdiv.trans (hstep.trans (Nat.mul_assoc _ _ _).symm)
        rw [hmul, Nat.mul_mod_right]
  rw [nat_testBit_eq_mod2] at ht
  have ht1 : (n / 2 ^ t) % 2 = 1 := of_decide_eq_true ht
  have hdiv : n = 2 ^ t * (n / 2 ^ t) := by
    have := Nat.div_add_mod n (2 ^ t); omega
  have h2 : n / 2 ^ t = 2 * ((n / 2 ^ t) / 2) + 1 := by
    have := Nat.div_add_mod (n / 2 ^ t) 2; omega
  rw [Nat.pow_succ]
  have hdecomp : n = (2 ^ t * 2) * ((n / 2 ^ t) / 2) + 2 ^ t := by
    have hstep : 2 ^ t * (n / 2 ^ t) = 2 ^ t * (2 * ((n / 2 ^ t) / 2) + 1) := congrArg (2 ^ t * ·) h2
    have hstep2 : 2 ^ t * (2 * ((n / 2 ^ t) / 2) + 1) = (2 ^ t * 2) * ((n / 2 ^ t) / 2) + 2 ^ t := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    exact hdiv.trans (hstep.trans hstep2)
  rw [hdecomp, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos t; omega)

theorem getLsbD_blsr64Val {x : BitVec 64} (hx : x ≠ 0#64) (j : Nat) (_hj : j < 64) :
    (blsr64Val x).getLsbD j = if j == tzcnt64Nat x then false else x.getLsbD j := by
  have ⟨htlt, htset, htlo⟩ := tzcnt64Nat_ne_zero hx
  let t := tzcnt64Nat x
  have hmod : x.toNat % 2 ^ (t + 1) = 2 ^ t :=
    mod_pow_of_lowest_bit x.toNat t
      (fun i hi => by simpa [BitVec.getLsbD] using htlo i hi)
      (by simpa [BitVec.getLsbD] using htset)
  have hxpos : 1 ≤ x.toNat := by
    have h2p : 0 < 2 ^ t := Nat.two_pow_pos t
    have := Nat.div_add_mod x.toNat (2 ^ (t + 1))
    omega
  have hsubNat : (x - 1#64).toNat = x.toNat - 1 := by
    have hlt := x.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  simp only [blsr64Val, BitVec.getLsbD_and]
  by_cases hjlt : j < t
  · have hne : (j == tzcnt64Nat x) = false := beq_false_of_ne (by omega)
    rw [hne, htlo j hjlt]; simp
  · by_cases hjeq : j = t
    · have hbeq : (j == tzcnt64Nat x) = true := beq_iff_eq.mpr hjeq
      rw [hbeq]; simp only [↓reduceIte]
      have hbit0 : (x - 1#64).getLsbD j = false := by
        simp only [BitVec.getLsbD, hsubNat, nat_testBit_eq_mod2]
        have hq : x.toNat = 2 ^ (j + 1) * (x.toNat / 2 ^ (j + 1)) + 2 ^ j := by
          have := Nat.div_add_mod x.toNat (2 ^ (j + 1))
          rw [hjeq]; rw [hjeq] at this; omega
        have h2p : 0 < 2 ^ j := Nat.two_pow_pos j
        have hmul_eq : 2 ^ (j + 1) * (x.toNat / 2 ^ (j + 1)) = 2 ^ j * (2 * (x.toNat / 2 ^ (j + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        have hxm1 : x.toNat - 1 = 2 ^ j * (2 * (x.toNat / 2 ^ (j + 1))) + (2 ^ j - 1) := by
          rw [hmul_eq] at hq; omega
        have hdiv : (x.toNat - 1) / 2 ^ j = 2 * (x.toNat / 2 ^ (j + 1)) := by
          rw [hxm1, Nat.mul_add_div h2p]
          have : (2 ^ j - 1) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
          omega
        rw [hdiv, Nat.mul_mod_right]; rfl
      rw [hbit0]; rfl
    · have hne : (j == tzcnt64Nat x) = false := beq_false_of_ne hjeq
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hjgt : t + 1 ≤ j := by omega
      have hdvd : 2 ^ (t + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 hjgt
      rcases hdvd with ⟨c, hc⟩
      have hdiv_eq : (x.toNat - 1) / 2 ^ j = x.toNat / 2 ^ j := by
        have h2t : 0 < 2 ^ t := Nat.two_pow_pos t
        have h2j : 0 < 2 ^ j := Nat.two_pow_pos j
        have hmod_j : 1 ≤ x.toNat % 2 ^ j := by
          have h1 : (x.toNat % 2 ^ j) % 2 ^ (t + 1) = x.toNat % 2 ^ (t + 1) := by
            rw [hc]; exact Nat.mod_mul_right_mod _ _ _
          have hle : (x.toNat % 2 ^ j) % 2 ^ (t + 1) ≤ x.toNat % 2 ^ j := Nat.mod_le _ _
          omega
        have hdecomp : x.toNat = 2 ^ j * (x.toNat / 2 ^ j) + x.toNat % 2 ^ j :=
          (Nat.div_add_mod x.toNat (2 ^ j)).symm
        have hxm1 : x.toNat - 1 = 2 ^ j * (x.toNat / 2 ^ j) + (x.toNat % 2 ^ j - 1) := by omega
        rw [hxm1, Nat.mul_add_div h2j]
        have hrem_lt : x.toNat % 2 ^ j - 1 < 2 ^ j := by
          have := Nat.mod_lt x.toNat h2j; omega
        have : (x.toNat % 2 ^ j - 1) / 2 ^ j = 0 := Nat.div_eq_of_lt hrem_lt
        omega
      have hsame : (x - 1#64).getLsbD j = x.getLsbD j := by
        simp only [BitVec.getLsbD, hsubNat, nat_testBit_eq_mod2, hdiv_eq]
      rw [hsame, Bool.and_self]

theorem maskBitOffsetsFrom_congr {x y : BitVec 64} {base lo fuel : Nat}
    (h : ∀ j, lo ≤ j → j < lo + fuel → x.getLsbD j = y.getLsbD j) :
    maskBitOffsetsFrom x base lo fuel = maskBitOffsetsFrom y base lo fuel := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ k ih =>
      simp only [maskBitOffsetsFrom, h lo (Nat.le_refl _) (by omega)]
      split <;>
        (try apply congrArg (List.cons (base + lo))) <;>
        exact ih fun j h1 h2 => h j (by omega) (by omega)

theorem maskBitOffsetsFrom_zero (base lo fuel : Nat) :
    maskBitOffsetsFrom 0#64 base lo fuel = [] := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ k ih => simp [maskBitOffsetsFrom, ih]

theorem maskBitOffsets_zero (base : Nat) : maskBitOffsets 0#64 base = [] :=
  maskBitOffsetsFrom_zero base 0 64

private theorem maskBitOffsetsFrom_split (x : BitVec 64) (base lo a b : Nat) :
    maskBitOffsetsFrom x base lo (a + b) =
      maskBitOffsetsFrom x base lo a ++ maskBitOffsetsFrom x base (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [maskBitOffsetsFrom]
  | succ k ih =>
      have hadd : k + 1 + b = (k + b) + 1 := by omega
      rw [hadd]
      simp only [maskBitOffsetsFrom]
      have h1 : lo + 1 + k = lo + (k + 1) := by omega
      split
      · simp only [List.cons_append]; rw [ih (lo + 1), h1]
      · rw [ih (lo + 1), h1]

theorem maskBitOffsets_ne_zero {x : BitVec 64} (hx : x ≠ 0#64) (base : Nat) :
    maskBitOffsets x base = (base + tzcnt64Nat x) :: maskBitOffsets (blsr64Val x) base := by
  have ⟨htlt, htset, htlo⟩ := tzcnt64Nat_ne_zero hx
  unfold maskBitOffsets
  have h64 : 64 = tzcnt64Nat x + (1 + (63 - tzcnt64Nat x)) := by omega
  rw [h64]
  rw [maskBitOffsetsFrom_split x base 0 (tzcnt64Nat x) (1 + (63 - tzcnt64Nat x))]
  rw [maskBitOffsetsFrom_split (blsr64Val x) base 0 (tzcnt64Nat x) (1 + (63 - tzcnt64Nat x))]
  have hpre_x : maskBitOffsetsFrom x base 0 (tzcnt64Nat x) = [] := by
    rw [maskBitOffsetsFrom_congr (y := 0#64) (fun j _ hj => by simpa using htlo j (by omega))]
    exact maskBitOffsetsFrom_zero base 0 (tzcnt64Nat x)
  have hpre_b : maskBitOffsetsFrom (blsr64Val x) base 0 (tzcnt64Nat x) = [] := by
    rw [maskBitOffsetsFrom_congr (y := 0#64) fun j _ hj => by
      rw [getLsbD_blsr64Val hx j (by omega)]
      have hne : (j == tzcnt64Nat x) = false := beq_false_of_ne (by omega)
      rw [hne]; simpa using htlo j (by omega)]
    exact maskBitOffsetsFrom_zero base 0 (tzcnt64Nat x)
  rw [hpre_x, hpre_b, List.nil_append, List.nil_append, Nat.zero_add]
  have h1 : 1 + (63 - tzcnt64Nat x) = (63 - tzcnt64Nat x) + 1 := by omega
  rw [h1]
  simp only [maskBitOffsetsFrom, htset, ↓reduceIte]
  have hbt : (blsr64Val x).getLsbD (tzcnt64Nat x) = false := by
    rw [getLsbD_blsr64Val hx (tzcnt64Nat x) htlt]; simp
  rw [hbt]; simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply maskBitOffsetsFrom_congr
  intro j hj1 hj2
  rw [getLsbD_blsr64Val hx j (by omega)]
  have hne : (j == tzcnt64Nat x) = false := beq_false_of_ne (by omega)
  rw [hne]; rfl

theorem maskBitOffsets_length_le (x : BitVec 64) (base : Nat) :
    (maskBitOffsets x base).length ≤ 64 := by
  have haux : ∀ lo fuel, (maskBitOffsetsFrom x base lo fuel).length ≤ fuel := by
    intro lo fuel
    induction fuel generalizing lo with
    | zero => simp [maskBitOffsetsFrom]
    | succ k ih =>
        simp only [maskBitOffsetsFrom]
        split
        · simp only [List.length_cons]; have := ih (lo + 1); omega
        · have := ih (lo + 1); omega
  exact haux 0 64

theorem getLsbD_tailMask (rem : Nat) (h1 : 1 ≤ rem) (h64 : rem < 64) (j : Nat) (_hj : j < 64) :
    (shrx64Val (-1#64) (BitVec.ofNat 64 (64 - rem))).getLsbD j = decide (j < rem) := by
  have hcnt : (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat = 64 - rem := by
    have heq : BitVec.ofNat 64 (64 - rem) &&& 63#64 = BitVec.ofNat 64 (64 - rem) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases hi6 : i < 6
      · have hbit : (63#64 : BitVec 64).getLsbD i = true := by
          have : ∀ k : Fin 6, (63#64 : BitVec 64).getLsbD k.val = true := by decide
          exact this ⟨i, hi6⟩
        rw [hbit, Bool.and_true]
      · have hzero : (BitVec.ofNat 64 (64 - rem)).getLsbD i = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, nat_testBit_eq_mod2]
          have hpow : 64 ≤ 2 ^ i := by
            calc 64 = 2 ^ 6 := by decide
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have hmod : (64 - rem) % 2 ^ 64 = 64 - rem := Nat.mod_eq_of_lt (by omega)
          rw [hmod, Nat.div_eq_of_lt (by omega)]; rfl
        rw [hzero, Bool.false_and]
    rw [heq]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [shrx64Val, hcnt, BitVec.getLsbD_ushiftRight]
  by_cases hjr : j < rem
  · have hlt : (64 - rem) + j < 64 := by omega
    have hff : (-1#64 : BitVec 64).getLsbD ((64 - rem) + j) = true := by
      have : ∀ k : Fin 64, (-1#64 : BitVec 64).getLsbD k.val = true := by decide
      exact this ⟨(64 - rem) + j, hlt⟩
    simpa [hjr] using hff
  · have hge : 64 ≤ (64 - rem) + j := by omega
    have h0 : (-1#64 : BitVec 64).getLsbD ((64 - rem) + j) = false :=
      BitVec.getLsbD_of_ge _ _ hge
    simpa [hjr] using h0

theorem maskBitOffsets_vpcmpeqb_full (mem : Mem) (input : BitVec 64) (off : Nat) (delim : BitVec 8) :
    maskBitOffsets
      (avx512PcmpeqbK (readU512 mem (input + BitVec.ofNat 64 off)) (avx512BroadcastB delim) none)
      off =
    specIndexByteAux mem input delim off 64 := by
  have haux : ∀ lo fuel, lo + fuel = 64 →
      maskBitOffsetsFrom
        (avx512PcmpeqbK (readU512 mem (input + BitVec.ofNat 64 off)) (avx512BroadcastB delim) none)
        off lo fuel =
      specIndexByteAux mem input delim (off + lo) fuel := by
    intro lo fuel hsum
    induction fuel generalizing lo with
    | zero => rfl
    | succ k ih =>
        have hlt64 : lo < 64 := by omega
        have hbit :
            (avx512PcmpeqbK (readU512 mem (input + BitVec.ofNat 64 off))
              (avx512BroadcastB delim) none).getLsbD lo =
            (readU8Bv mem (input + BitVec.ofNat 64 (off + lo)) == delim) := by
          rw [avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ lo hlt64]
          simp only [Bool.true_and]
          rw [getLane8Z_readU512 _ _ lo hlt64, avx512BroadcastB, getLane8Z_ofLaneFnZ _ lo hlt64]
          have haddr : input + BitVec.ofNat 64 off + BitVec.ofNat 64 lo =
              input + BitVec.ofNat 64 (off + lo) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
          rw [haddr]
        have htail := ih (lo + 1) (by omega)
        have hstep : off + lo + 1 = off + (lo + 1) := by omega
        rw [← hstep] at htail
        simp only [maskBitOffsetsFrom, specIndexByteAux, hbit, htail]
  have h := haux 0 64 rfl
  simpa [maskBitOffsets] using h

theorem maskBitOffsets_vpcmpeqb_tail (mem : Mem) (input : BitVec 64) (off rem : Nat)
    (h1 : 1 ≤ rem) (h64 : rem < 64) (delim : BitVec 8) (zOld : Zmm) :
    let k2 := shrx64Val (-1#64) (BitVec.ofNat 64 (64 - rem))
    maskBitOffsets
      (avx512PcmpeqbK
        (readU512Masked mem (input + BitVec.ofNat 64 off) k2 true zOld)
        (avx512BroadcastB delim) (some k2))
      off =
    specIndexByteAux mem input delim off rem := by
  intro k2
  let k1 := avx512PcmpeqbK
    (readU512Masked mem (input + BitVec.ofNat 64 off) k2 true zOld)
    (avx512BroadcastB delim) (some k2)
  change maskBitOffsets k1 off = specIndexByteAux mem input delim off rem
  unfold maskBitOffsets
  have hsplit : 64 = rem + (64 - rem) := by omega
  rw [hsplit, maskBitOffsetsFrom_split k1 off 0 rem (64 - rem)]
  have hhi : maskBitOffsetsFrom k1 off (0 + rem) (64 - rem) = [] := by
    rw [maskBitOffsetsFrom_congr (y := 0#64) fun j hj1 hj2 => by
      have hj64 : j < 64 := by omega
      simp only [k1, avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ j hj64]
      have hk2 : k2.getLsbD j = false := by
        rw [getLsbD_tailMask rem h1 h64 j hj64]
        simp [show ¬(j < rem) by omega]
      simp [hk2]]
    exact maskBitOffsetsFrom_zero off (0 + rem) (64 - rem)
  rw [hhi, List.append_nil]
  have hlo : ∀ lo fuel, lo + fuel = rem →
      maskBitOffsetsFrom k1 off lo fuel = specIndexByteAux mem input delim (off + lo) fuel := by
    intro lo fuel hsum
    induction fuel generalizing lo with
    | zero => rfl
    | succ k ih =>
        have hltRem : lo < rem := by omega
        have hlt64 : lo < 64 := by omega
        have hk2 : k2.getLsbD lo = true := by
          rw [getLsbD_tailMask rem h1 h64 lo hlt64]
          simp [hltRem]
        have hbit : k1.getLsbD lo = (readU8Bv mem (input + BitVec.ofNat 64 (off + lo)) == delim) := by
          simp only [k1, avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ lo hlt64, hk2, Bool.true_and]
          rw [getLane8Z_readU512Masked _ _ _ _ _ lo hlt64, hk2, avx512BroadcastB,
            getLane8Z_ofLaneFnZ _ lo hlt64]
          simp only [↓reduceIte]
          have haddr : input + BitVec.ofNat 64 off + BitVec.ofNat 64 lo =
              input + BitVec.ofNat 64 (off + lo) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
          rw [haddr]
        have htail := ih (lo + 1) (by omega)
        have hstep : off + lo + 1 = off + (lo + 1) := by omega
        rw [← hstep] at htail
        simp only [maskBitOffsetsFrom, specIndexByteAux, hbit, htail]
  have h := hlo 0 rem (Nat.zero_add rem)
  simpa using h

/-! ## 3. Exact Byte-Level Instruction Set, Factored Decoder & Frame-Checked Execution Semantics -/

/-- Decoded x86_64 + AVX-512BW + BMI1/BMI2 instruction set for `resp_index_lf_avx512`. -/
inductive RespIndexInstr where
  | xor32RR  (dst src : Reg)
  | test64RR (lhs rhs : Reg)
  | cmp64RR  (lhs rhs : Reg)
  | mov32RI  (dst : Reg) (imm : BitVec 32)
  | mov64RI  (dst : Reg) (imm : BitVec 64)
  | mov64RR  (dst src : Reg)
  | and64RI  (dst : Reg) (imm : BitVec 64)
  | add64RR  (dst src : Reg)
  | add64RI  (dst : Reg) (imm : BitVec 64)
  | sub64RR  (dst src : Reg)
  | inc64R   (dst : Reg)
  | store64  (ea : Avx2MemAddr) (src : Reg)
  | tzcnt64  (dst src : Reg)
  | blsr64   (dst src : Reg)
  | shrx64   (dst src cnt : Reg)
  | kmovqToR64   (dst : Reg) (src : KReg)
  | kmovqFromR64 (dst : KReg) (src : Reg)
  | evexVpbroadcastbGpr (dst : YmmReg) (src : Reg)
  | evexVmovdqu8Load    (dst : YmmReg) (ea : Avx2MemAddr) (kMask : Option KReg) (zeroing : Bool)
  | evexVpcmpeqbK       (dst : KReg) (src1 src2 : YmmReg) (kMask : Option KReg)
  | jcc      (cc : CondCode) (targetPc : Nat)
  | vzeroupper
  | ret
  deriving DecidableEq, Repr

structure DecodedRespIndexInstr where
  offset : Nat
  nextPc : Nat
  instr  : RespIndexInstr
  deriving DecidableEq, Repr

private def regOfNat4 (n : Nat) : Reg :=
  match n % 16 with
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

private def ccOfNibble (n : Nat) : Option CondCode :=
  match n with
  | 0x0 => some .o  | 0x1 => some .no | 0x2 => some .b  | 0x3 => some .ae
  | 0x4 => some .e  | 0x5 => some .ne | 0x6 => some .be | 0x7 => some .a
  | 0x8 => some .s  | 0x9 => some .ns | 0xC => some .l  | 0xD => some .ge
  | 0xE => some .le | 0xF => some .g  | _   => none

private def getByteAt (bs : Array UInt8) (pos : Nat) : Option UInt8 := bs[pos]?

private def signExtend8To64 (b : UInt8) : BitVec 64 :=
  if b.toNat < 128 then BitVec.ofNat 64 b.toNat
  else BitVec.ofNat 64 (b.toNat + 0xFFFFFFFFFFFFFF00)

private def signExtend32To64 (v : BitVec 32) : BitVec 64 :=
  if v.toNat < 0x80000000 then BitVec.ofNat 64 v.toNat
  else BitVec.ofNat 64 (v.toNat + 0xFFFFFFFF00000000)

private def readS8With (getB : Nat → Option UInt8) (pos : Nat) : Option (BitVec 64 × Nat) :=
  match getB pos with
  | some b => some (signExtend8To64 b, pos + 1)
  | none => none

private def readU32With (getB : Nat → Option UInt8) (pos : Nat) : Option (BitVec 32 × Nat) := do
  let b0 ← getB pos
  let b1 ← getB (pos + 1)
  let b2 ← getB (pos + 2)
  let b3 ← getB (pos + 3)
  let v : BitVec 32 :=
    BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
  pure (v, pos + 4)

private def resolveTargetPc (nextPc : Nat) (rel : BitVec 64) : Option Nat :=
  let t : BitVec 64 := BitVec.ofNat 64 nextPc + rel
  if t.toNat < 2 ^ 31 then some t.toNat else none

/-- Decode ModRM + optional SIB + disp8/disp32 memory addressing mode (non-RIP-relative). -/
private def decodeMemOperandWith (getB : Nat → Option UInt8) (pos : Nat) (rexX rexB : Bool)
    (mod rm : Nat) : Option (Avx2MemAddr × Nat) := do
  let bx := if rexB then 8 else 0
  let xx := if rexX then 8 else 0
  let (baseOpt, idxOpt, scale, p1) ←
    if rm == 4 then do
      let sib ← getB pos
      let sc := 1 <<< (sib.toNat / 64)
      let idxCode := (sib.toNat / 8) % 8
      let baseCode := sib.toNat % 8
      let idxO := if idxCode == 4 && !rexX then none else some (regOfNat4 (xx + idxCode))
      if mod == 0 && baseCode == 5 then none
      else pure (some (regOfNat4 (bx + baseCode)), idxO, sc, pos + 1)
    else if mod == 0 && rm == 5 then none
    else pure (some (regOfNat4 (bx + rm)), none, 1, pos)
  match mod with
  | 0 => pure ({ base := baseOpt, index := idxOpt, scale := scale, disp := 0#64 }, p1)
  | 1 => do
      let (d8, p2) ← readS8With getB p1
      pure ({ base := baseOpt, index := idxOpt, scale := scale, disp := d8 }, p2)
  | 2 => do
      let (d32, p2) ← readU32With getB p1
      pure ({ base := baseOpt, index := idxOpt, scale := scale, disp := signExtend32To64 d32 }, p2)
  | _ => none

private def decodeVex3With (getB : Nat → Option UInt8) (pc : Nat) : Option DecodedRespIndexInstr := do
  let b1 ← getB (pc + 1)
  let b2 ← getB (pc + 2)
  let op ← getB (pc + 3)
  let modrm ← getB (pc + 4)
  let vexR := (b1.toNat / 128) % 2 == 0
  let vexX := (b1.toNat / 64) % 2 == 0
  let vexB := (b1.toNat / 32) % 2 == 0
  let mmmmm := b1.toNat % 32
  let vexW := (b2.toNat / 128) % 2 == 1
  let vvvv := 15 - ((b2.toNat / 8) % 16)
  let vexL := (b2.toNat / 4) % 2 == 1
  let pp := b2.toNat % 4
  let mod := modrm.toNat / 64
  let regF := (modrm.toNat / 8) % 8
  let rmF := modrm.toNat % 8
  if mod != 3 || vexL || vexX || !vexW then none
  else if mmmmm == 1 && pp == 3 && vvvv == 0 && op == 0x93 then
    pure ⟨pc, pc + 5, .kmovqToR64 (regOfNat4 ((if vexR then 8 else 0) + regF)) (KReg.fromNat rmF)⟩
  else if mmmmm == 1 && pp == 3 && vvvv == 0 && op == 0x92 then
    if vexR then none
    else pure ⟨pc, pc + 5, .kmovqFromR64 (KReg.fromNat regF) (regOfNat4 ((if vexB then 8 else 0) + rmF))⟩
  else if mmmmm == 2 && pp == 0 && op == 0xF3 && regF == 1 then
    if vexR then none
    else pure ⟨pc, pc + 5, .blsr64 (regOfNat4 vvvv) (regOfNat4 ((if vexB then 8 else 0) + rmF))⟩
  else if mmmmm == 2 && pp == 3 && op == 0xF7 then
    pure ⟨pc, pc + 5,
      .shrx64 (regOfNat4 ((if vexR then 8 else 0) + regF))
              (regOfNat4 ((if vexB then 8 else 0) + rmF))
              (regOfNat4 vvvv)⟩
  else none

private def decodeEvexWith (getB : Nat → Option UInt8) (pc : Nat) : Option DecodedRespIndexInstr := do
  let p0 ← getB (pc + 1)
  let p1 ← getB (pc + 2)
  let p2 ← getB (pc + 3)
  let op ← getB (pc + 4)
  let modrm ← getB (pc + 5)
  let evR  := (p0.toNat / 128) % 2 == 0
  let evX  := (p0.toNat / 64) % 2 == 0
  let evB  := (p0.toNat / 32) % 2 == 0
  let evRp := (p0.toNat / 16) % 2 == 0
  let rsv0 := (p0.toNat / 4) % 4
  let mm   := p0.toNat % 4
  let evW  := (p1.toNat / 128) % 2 == 1
  let vvvv := 15 - ((p1.toNat / 8) % 16)
  let fixed1 := (p1.toNat / 4) % 2 == 1
  let pp   := p1.toNat % 4
  let evZ  := (p2.toNat / 128) % 2 == 1
  let ll   := (p2.toNat / 32) % 4
  let evb  := (p2.toNat / 16) % 2 == 1
  let evVp := (p2.toNat / 8) % 2 == 0
  let aaa  := p2.toNat % 8
  let mod  := modrm.toNat / 64
  let regF := (modrm.toNat / 8) % 8
  let rmF  := modrm.toNat % 8
  if !fixed1 || rsv0 != 0 || ll != 2 || evb || evRp || evVp then none
  else if mm == 2 && pp == 1 && !evW && op == 0x7A && mod == 3 && vvvv == 0 && aaa == 0 && !evZ && !evX then
    pure ⟨pc, pc + 6,
      .evexVpbroadcastbGpr (YmmReg.fromNat ((if evR then 8 else 0) + regF))
                           (regOfNat4 ((if evB then 8 else 0) + rmF))⟩
  else if mm == 1 && pp == 3 && !evW && op == 0x6F && mod != 3 && vvvv == 0 then
    if aaa == 0 && evZ then none
    else do
      let (ea, nextPc) ← decodeMemOperandWith getB (pc + 6) evX evB mod rmF
      let km := if aaa == 0 then none else some (KReg.fromNat aaa)
      pure ⟨pc, nextPc,
        .evexVmovdqu8Load (YmmReg.fromNat ((if evR then 8 else 0) + regF)) ea km evZ⟩
  else if mm == 1 && pp == 1 && !evW && op == 0x74 && mod == 3 && !evZ && !evR && !evX then
    let km := if aaa == 0 then none else some (KReg.fromNat aaa)
    pure ⟨pc, pc + 6,
      .evexVpcmpeqbK (KReg.fromNat regF)
                     (YmmReg.fromNat vvvv)
                     (YmmReg.fromNat ((if evB then 8 else 0) + rmF))
                     km⟩
  else none

private def decodeTzcntWith (getB : Nat → Option UInt8) (pc : Nat) : Option DecodedRespIndexInstr := do
  let rex ← getB (pc + 1)
  if rex.toNat / 16 != 4 then none
  else do
    let rexW := (rex.toNat / 8) % 2 == 1
    let rexR := (rex.toNat / 4) % 2 == 1
    let rexX := (rex.toNat / 2) % 2 == 1
    let rexB := rex.toNat % 2 == 1
    let op0 ← getB (pc + 2)
    let op1 ← getB (pc + 3)
    let modrm ← getB (pc + 4)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if !rexW || rexX || op0 != 0x0F || op1 != 0xBC || mod != 3 then none
    else pure ⟨pc, pc + 5,
      .tzcnt64 (regOfNat4 ((if rexR then 8 else 0) + regF))
               (regOfNat4 ((if rexB then 8 else 0) + rmF))⟩

private def decodeLegacyWith (getB : Nat → Option UInt8) (pc : Nat) (b0 : UInt8) :
    Option DecodedRespIndexInstr := do
  let hasRex := b0.toNat / 16 == 4
  let rexW := hasRex && (b0.toNat / 8) % 2 == 1
  let rexR := hasRex && (b0.toNat / 4) % 2 == 1
  let rexX := hasRex && (b0.toNat / 2) % 2 == 1
  let rexB := hasRex && b0.toNat % 2 == 1
  let opPos := if hasRex then pc + 1 else pc
  let op ← getB opPos
  if op.toNat / 8 == 23 && !rexW && !rexR && !rexX then do
    let (imm32, nextPc) ← readU32With getB (opPos + 1)
    let dst := regOfNat4 ((if rexB then 8 else 0) + (op.toNat % 8))
    pure ⟨pc, nextPc, .mov32RI dst imm32⟩
  else if op == 0x31 && !rexW && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .xor32RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x85 && rexW && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .test64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
                (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x89 && rexW then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    let src := regOfNat4 ((if rexR then 8 else 0) + regF)
    if mod == 3 && !rexX then
      pure ⟨pc, opPos + 2, .mov64RR (regOfNat4 ((if rexB then 8 else 0) + rmF)) src⟩
    else if mod != 3 then do
      let (ea, nextPc) ← decodeMemOperandWith getB (opPos + 2) rexX rexB mod rmF
      pure ⟨pc, nextPc, .store64 ea src⟩
    else none
  else if op == 0x01 && rexW && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .add64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x29 && rexW && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .sub64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x39 && rexW && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .cmp64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x83 && rexW && !rexR && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else do
      let (imm8, nextPc) ← readS8With getB (opPos + 2)
      let dst := regOfNat4 ((if rexB then 8 else 0) + rmF)
      if regF == 0 then pure ⟨pc, nextPc, .add64RI dst imm8⟩
      else if regF == 4 then pure ⟨pc, nextPc, .and64RI dst imm8⟩
      else none
  else if op == 0xC7 && rexW && !rexR && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 || regF != 0 then none
    else do
      let (imm32, nextPc) ← readU32With getB (opPos + 2)
      let dst := regOfNat4 ((if rexB then 8 else 0) + rmF)
      pure ⟨pc, nextPc, .mov64RI dst (signExtend32To64 imm32)⟩
  else if op == 0xFF && rexW && !rexR && !rexX then do
    let modrm ← getB (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 || regF != 0 then none
    else pure ⟨pc, opPos + 2, .inc64R (regOfNat4 ((if rexB then 8 else 0) + rmF))⟩
  else none

private def decodeRespIndexInstrWith (getB : Nat → Option UInt8) (pc : Nat) :
    Option DecodedRespIndexInstr := do
  let b0 ← getB pc
  if b0 == 0xC3 then
    pure ⟨pc, pc + 1, .ret⟩
  else if b0 == 0xC5 then do
    let b1 ← getB (pc + 1)
    let b2 ← getB (pc + 2)
    if b1 == 0xF8 && b2 == 0x77 then pure ⟨pc, pc + 3, .vzeroupper⟩ else none
  else if b0 == 0xC4 then decodeVex3With getB pc
  else if b0 == 0x62 then decodeEvexWith getB pc
  else if b0 == 0xF3 then decodeTzcntWith getB pc
  else if b0.toNat / 16 == 7 then do
    let cc ← ccOfNibble (b0.toNat % 16)
    let (rel8, nextPc) ← readS8With getB (pc + 1)
    let tgt ← resolveTargetPc nextPc rel8
    pure ⟨pc, nextPc, .jcc cc tgt⟩
  else if b0 == 0x0F then do
    let b1 ← getB (pc + 1)
    if b1.toNat / 16 == 8 then do
      let cc ← ccOfNibble (b1.toNat % 16)
      let (rel32, nextPc) ← readU32With getB (pc + 2)
      let tgt ← resolveTargetPc nextPc (signExtend32To64 rel32)
      pure ⟨pc, nextPc, .jcc cc tgt⟩
    else none
  else decodeLegacyWith getB pc b0

/-- Decode a single x86_64 / VEX / EVEX instruction starting at `pc` in `bs` (fail-closed). -/
def decodeRespIndexInstrAtArr (bs : Array UInt8) (pc : Nat) : Option DecodedRespIndexInstr :=
  decodeRespIndexInstrWith (getByteAt bs) pc

/-- Fuel-based total program decoder over `Array UInt8`. -/
def decodeRespIndexProgLoop (bs : Array UInt8) : Nat → Nat → Option (List DecodedRespIndexInstr)
  | 0, pc => if pc == bs.size then some [] else none
  | fuel + 1, pc =>
      if pc == bs.size then some []
      else
        match decodeRespIndexInstrAtArr bs pc with
        | none => none
        | some d =>
            if pc < d.nextPc then
              match decodeRespIndexProgLoop bs fuel d.nextPc with
              | none => none
              | some rest => some (d :: rest)
            else none

/-- Decode an entire x86_64 machine-byte stream into decoded instructions (fail-closed). -/
def decodeRespIndexProgram (bs : List UInt8) : Option (List DecodedRespIndexInstr) :=
  let arr := bs.toArray
  decodeRespIndexProgLoop arr arr.size 0

/-- Look up the decoded instruction at `pc`. -/
@[simp] def findRespIndexInstr : List DecodedRespIndexInstr → Nat → Option DecodedRespIndexInstr
  | [], _ => none
  | d :: rest, pc => if d.offset == pc then some d else findRespIndexInstr rest pc

/-- Execute one non-branch, non-ret instruction on `Avx2State` with strict read/write span checks. -/
@[simp] def execRespIndexInstr (st : Avx2State) : RespIndexInstr → Option Avx2State
  | .xor32RR dst src =>
      let res := getGpr32 st dst ^^^ getGpr32 st src
      some { setGpr32 st dst res with flags := logicFlags32 res }
  | .test64RR lhs rhs =>
      let res := getGpr64 st lhs &&& getGpr64 st rhs
      some { st with flags := logicFlags64 res }
  | .cmp64RR lhs rhs =>
      let a := getGpr64 st lhs
      let b := getGpr64 st rhs
      some { st with flags := subFlags64 a b }
  | .mov32RI dst imm =>
      some (setGpr32 st dst imm)
  | .mov64RI dst imm =>
      some (setGpr64 st dst imm)
  | .mov64RR dst src =>
      some (setGpr64 st dst (getGpr64 st src))
  | .and64RI dst imm =>
      let res := getGpr64 st dst &&& imm
      some { setGpr64 st dst res with flags := logicFlags64 res }
  | .add64RR dst src =>
      let a := getGpr64 st dst
      let b := getGpr64 st src
      some { setGpr64 st dst (a + b) with flags := addFlags64 a b }
  | .add64RI dst imm =>
      let a := getGpr64 st dst
      some { setGpr64 st dst (a + imm) with flags := addFlags64 a imm }
  | .sub64RR dst src =>
      let a := getGpr64 st dst
      let b := getGpr64 st src
      some { setGpr64 st dst (a - b) with flags := subFlags64 a b }
  | .inc64R dst =>
      let a := getGpr64 st dst
      some { setGpr64 st dst (a + 1#64) with flags := incFlags64 a st.flags.cf }
  | .store64 ea src =>
      let addr := evalAvx2Addr st ea
      let ok := inAnyRangeSpanB addr 8 st.writable
      let v64 := getGpr64 st src
      some { st with
        mem := writeU64Cond ok st.mem addr v64
        fault := st.fault || !ok }
  | .tzcnt64 dst src =>
      let a := getGpr64 st src
      let res := tzcnt64Bv a
      some { setGpr64 st dst res with
        flags := { zf := some (res == 0#64), sf := none, of := none, cf := some (a == 0#64) } }
  | .blsr64 dst src =>
      let a := getGpr64 st src
      let res := blsr64Val a
      some { setGpr64 st dst res with
        flags := { zf := some (res == 0#64), sf := some (res.getLsbD 63),
                   of := some false, cf := some (a == 0#64) } }
  | .shrx64 dst src cnt =>
      let res := shrx64Val (getGpr64 st src) (getGpr64 st cnt)
      some (setGpr64 st dst res)
  | .kmovqToR64 dst src =>
      some (setGpr64 st dst (getKreg st src))
  | .kmovqFromR64 dst src =>
      some (setKreg st dst (getGpr64 st src))
  | .evexVpbroadcastbGpr dst src =>
      let b := BitVec.extractLsb' 0 8 (getGpr64 st src)
      some (setZmm st dst (avx512BroadcastB b))
  | .evexVmovdqu8Load dst ea kMask zeroing =>
      let addr := evalAvx2Addr st ea
      let allowed := st.readable ++ st.writable
      match kMask with
      | none =>
          let ok := inAnyRangeSpanB addr 64 allowed
          if ok then some (setZmm st dst (readU512 st.mem addr))
          else some { st with fault := true }
      | some kr =>
          let mask := getKreg st kr
          let ok := allMaskedLanesReadable addr mask allowed
          if ok then
            some (setZmm st dst (readU512Masked st.mem addr mask zeroing (getZmm st dst)))
          else some { st with fault := true }
  | .evexVpcmpeqbK dst src1 src2 kMask =>
      let km := kMask.map (getKreg st)
      let res := avx512PcmpeqbK (getZmm st src1) (getZmm st src2) km
      some (setKreg st dst res)
  | .vzeroupper =>
      some { st with
        ymms := fun r => clearUpper128 (st.ymms r)
        zmmHi := fun _ => 0#256 }
  | .jcc _ _ => none
  | .ret => none

/-- Fuel-bounded execution loop over decoded instructions. -/
def execRespIndexLoop : Nat → List DecodedRespIndexInstr → Nat → BitVec 64 → Avx2State →
    Option Avx2AbiPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findRespIndexInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret =>
              if st.fault then none
              else some {
                rax := st.rax, mem := st.mem,
                rbx := st.rbx, rbp := st.rbp,
                r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                rsp := st.rsp + 8#64, retPc := retAddr,
                ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs }
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execRespIndexLoop fuel prog (if taken then targetPc else d.nextPc) retAddr st
          | ins =>
              match execRespIndexInstr st ins with
              | none => none
              | some st' => execRespIndexLoop fuel prog d.nextPc retAddr st'

/-- Top-level fail-closed System V AMD64 ABI entry point for `resp_index_lf_avx512`. -/
def execRespIndexAbi (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : Avx2AbiInitState) : Option Avx2AbiPostState :=
  match decodeRespIndexProgram bytes with
  | none => none
  | some prog => execRespIndexLoop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi writable init)

theorem execRespIndexAbi_of_decode {bytes : List UInt8} {prog : List DecodedRespIndexInstr}
    (hdec : decodeRespIndexProgram bytes = some prog)
    (writable : List MemRange) (fuel : Nat) (init : Avx2AbiInitState) :
    execRespIndexAbi bytes writable fuel init =
    execRespIndexLoop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi writable init) := by
  unfold execRespIndexAbi
  rw [hdec]

/-! ### Universal Caller-Memory Frame Preservation & Fuel Monotonicity -/

private theorem writeU64Cond_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 64)
    (ranges : List MemRange) :
    memFramePreserved m (writeU64Cond (inAnyRangeSpanB addr 8 ranges) m addr v) ranges := by
  cases h : inAnyRangeSpanB addr 8 ranges
  · simp [writeU64Cond, writeU8BvCond, writeU8Cond_false]
    exact memFramePreserved_refl _ _
  · rcases inAnyRangeSpanB_exists h with ⟨r, hrmem, hspan⟩
    simp only [writeU64Cond, writeU8BvCond, writeU8Cond_true]
    have h0 := span_byte_inRange_offset addr 8 0 r (by omega) (by omega) hspan
    have h1 := span_byte_inRange_offset addr 8 1 r (by omega) (by omega) hspan
    have h2 := span_byte_inRange_offset addr 8 2 r (by omega) (by omega) hspan
    have h3 := span_byte_inRange_offset addr 8 3 r (by omega) (by omega) hspan
    have h4 := span_byte_inRange_offset addr 8 4 r (by omega) (by omega) hspan
    have h5 := span_byte_inRange_offset addr 8 5 r (by omega) (by omega) hspan
    have h6 := span_byte_inRange_offset addr 8 6 r (by omega) (by omega) hspan
    have h7 := span_byte_inRange_offset addr 8 7 r (by omega) (by omega) hspan
    simp only [BitVec.add_zero] at h0
    apply writeU8_preserves_frame _ ⟨r, hrmem, h7⟩
    apply writeU8_preserves_frame _ ⟨r, hrmem, h6⟩
    apply writeU8_preserves_frame _ ⟨r, hrmem, h5⟩
    apply writeU8_preserves_frame _ ⟨r, hrmem, h4⟩
    apply writeU8_preserves_frame _ ⟨r, hrmem, h3⟩
    apply writeU8_preserves_frame _ ⟨r, hrmem, h2⟩
    apply writeU8_preserves_frame _ ⟨r, hrmem, h1⟩
    exact writeU8_preserves_frame (memFramePreserved_refl m ranges) ⟨r, hrmem, h0⟩

private theorem setGpr64_mem_writable (st : Avx2State) (r : Reg) (v : BitVec 64) :
    (setGpr64 st r v).mem = st.mem ∧ (setGpr64 st r v).writable = st.writable := by
  cases r <;> exact ⟨rfl, rfl⟩

private theorem setGpr32_mem_writable (st : Avx2State) (r : Reg) (v : BitVec 32) :
    (setGpr32 st r v).mem = st.mem ∧ (setGpr32 st r v).writable = st.writable :=
  setGpr64_mem_writable st r _

theorem execRespIndexInstr_frame_preserved {st st' : Avx2State} {ins : RespIndexInstr}
    (h : execRespIndexInstr st ins = some st') :
    st'.writable = st.writable ∧ memFramePreserved st.mem st'.mem st.writable := by
  cases ins with
  | store64 ea src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      exact ⟨rfl, writeU64Cond_preserves_frame st.mem (evalAvx2Addr st ea) (getGpr64 st src) st.writable⟩
  | evexVmovdqu8Load dst ea km z =>
      simp only [execRespIndexInstr] at h
      cases km with
      | none =>
          simp only at h
          split at h <;> (injection h with h'; subst h'; exact ⟨rfl, memFramePreserved_refl _ _⟩)
      | some kr =>
          simp only at h
          split at h <;> (injection h with h'; subst h'; exact ⟨rfl, memFramePreserved_refl _ _⟩)
  | xor32RR dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr32_mem_writable st dst (getGpr32 st dst ^^^ getGpr32 st src)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | mov32RI dst imm =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr32_mem_writable st dst imm
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | mov64RI dst imm =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst imm
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | mov64RR dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getGpr64 st src)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | and64RI dst imm =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getGpr64 st dst &&& imm)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | add64RR dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getGpr64 st dst + getGpr64 st src)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | add64RI dst imm =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getGpr64 st dst + imm)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | sub64RR dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getGpr64 st dst - getGpr64 st src)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | inc64R dst =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getGpr64 st dst + 1#64)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | tzcnt64 dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (tzcnt64Bv (getGpr64 st src))
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | blsr64 dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (blsr64Val (getGpr64 st src))
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | shrx64 dst src cnt =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (shrx64Val (getGpr64 st src) (getGpr64 st cnt))
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | kmovqToR64 dst src =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      have ⟨hm, hw⟩ := setGpr64_mem_writable st dst (getKreg st src)
      exact ⟨hw, by rw [hm]; exact memFramePreserved_refl _ _⟩
  | test64RR _ _ | cmp64RR _ _ | kmovqFromR64 _ _ | evexVpbroadcastbGpr _ _
  | evexVpcmpeqbK _ _ _ _ | vzeroupper =>
      simp only [execRespIndexInstr, Option.some.injEq] at h
      subst h
      exact ⟨rfl, memFramePreserved_refl _ _⟩
  | jcc _ _ | ret => simp [execRespIndexInstr] at h

theorem execRespIndexLoop_frame_preserved {fuel : Nat} {prog : List DecodedRespIndexInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (h : execRespIndexLoop fuel prog pc retAddr st = some post) :
    memFramePreserved st.mem post.mem st.writable := by
  induction fuel generalizing pc st with
  | zero => simp [execRespIndexLoop] at h
  | succ f ih =>
      simp only [execRespIndexLoop] at h
      cases hfind : findRespIndexInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some d =>
          rw [hfind] at h; dsimp only at h
          cases hins : d.instr with
          | ret =>
              rw [hins] at h; dsimp only at h
              split at h
              · cases h
              · injection h with h'; subst h'; exact memFramePreserved_refl _ _
          | jcc cc tgt =>
              rw [hins] at h; dsimp only at h
              cases hcc : evalCond cc st.flags with
              | none => rw [hcc] at h; cases h
              | some taken =>
                  rw [hcc] at h; dsimp only at h
                  exact ih h
          | _ =>
              rw [hins] at h; dsimp only at h
              cases hstep : execRespIndexInstr st d.instr with
              | none => rw [hins] at hstep; rw [hstep] at h; cases h
              | some st' =>
                  rw [hins] at hstep
                  rw [hstep] at h; dsimp only at h
                  have ⟨hw, hfr1⟩ := execRespIndexInstr_frame_preserved hstep
                  have hfr2 := ih h
                  rw [hw] at hfr2
                  exact memFramePreserved_trans hfr1 hfr2

theorem execRespIndexAbi_frame_preserved {bytes : List UInt8} {writable : List MemRange}
    {fuel : Nat} {init : Avx2AbiInitState} {post : Avx2AbiPostState}
    (h : execRespIndexAbi bytes writable fuel init = some post) :
    memFramePreserved init.base.mem0 post.mem writable := by
  unfold execRespIndexAbi at h
  cases hdec : decodeRespIndexProgram bytes with
  | none => rw [hdec] at h; cases h
  | some prog =>
      rw [hdec] at h; dsimp only at h
      exact execRespIndexLoop_frame_preserved h

theorem execRespIndexLoop_fuel_mono {f1 f2 : Nat} {prog : List DecodedRespIndexInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (hle : f1 ≤ f2) (h : execRespIndexLoop f1 prog pc retAddr st = some post) :
    execRespIndexLoop f2 prog pc retAddr st = some post := by
  induction f1 generalizing f2 pc st with
  | zero => simp [execRespIndexLoop] at h
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ k2 =>
          simp only [execRespIndexLoop] at h ⊢
          cases hfind : findRespIndexInstr prog pc with
          | none => rw [hfind] at h; cases h
          | some d =>
              rw [hfind] at h; simp only at h ⊢
              cases hins : d.instr with
              | ret => rw [hins] at h; exact h
              | jcc cc tgt =>
                  rw [hins] at h; simp only at h ⊢
                  cases hcc : evalCond cc st.flags with
                  | none => rw [hcc] at h; cases h
                  | some taken =>
                      rw [hcc] at h; simp only at h ⊢
                      exact ih (by omega) h
              | _ =>
                  rw [hins] at h; simp only at h ⊢
                  cases hstep : execRespIndexInstr st d.instr with
                  | none => rw [hins] at hstep; rw [hstep] at h; cases h
                  | some st' =>
                      rw [hins] at hstep; rw [hstep] at h ⊢; simp only at h ⊢
                      exact ih (by omega) h

/-! ## 4. Parameterized 191-Byte Standalone PIC AVX-512BW + BMI1/BMI2 Binary & Decode Proof -/

/-- Parameterized delimiter byte for the 191-byte standalone PIC AVX-512BW RESP offset indexer. -/
structure RespIndexParams where
  delim : BitVec 8
  deriving DecidableEq, Repr

private def respIndexSeg0 : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xB3, 0x00, 0x00, 0x00,
   0x48, 0x85, 0xC9, 0x0F, 0x8E, 0xAA, 0x00, 0x00, 0x00,
   0x41, 0xB8]

private def seg1_0 : List UInt8 :=
  [0x00, 0x00, 0x00, 0x62, 0xD2, 0x7D, 0x48, 0x7A, 0xC0,
   0x45, 0x31, 0xC9, 0x49, 0x89, 0xD0, 0x49, 0x83, 0xE0, 0xC0, 0x74, 0x3B,
   0x62, 0xB1, 0x7F, 0x48, 0x6F, 0x0C, 0x0F]

private def seg1_1 : List UInt8 :=
  [0x62, 0xF1, 0x75, 0x48, 0x74, 0xC8,
   0xC4, 0x61, 0xFB, 0x93, 0xD1,
   0x4D, 0x85, 0xD2, 0x74, 0x1B,
   0xF3, 0x4D, 0x0F, 0xBC, 0xDA,
   0x4D, 0x01, 0xCB,
   0x4C, 0x89, 0x1C, 0xC6]

private def seg1_2 : List UInt8 :=
  [0x48, 0xFF, 0xC0,
   0x48, 0x39, 0xC8, 0x74, 0x64,
   0xC4, 0xC2, 0xA8, 0xF3, 0xCA, 0x75, 0xE5,
   0x49, 0x83, 0xC1, 0x40, 0x4D, 0x39, 0xC1, 0x72, 0xC5,
   0x49, 0x89, 0xD0, 0x4D]

private def seg1_3 : List UInt8 :=
  [0x29, 0xC8, 0x74, 0x4C,
   0x49, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF,
   0x41, 0xBB, 0x40, 0x00, 0x00, 0x00,
   0x4D, 0x29, 0xC3,
   0xC4, 0x42, 0xA3, 0xF7, 0xD2,
   0xC4, 0xC1, 0xFB]

private def seg1_4 : List UInt8 :=
  [0x92, 0xD2,
   0x62, 0xB1, 0x7F, 0xCA, 0x6F, 0x0C, 0x0F,
   0x62, 0xF1, 0x75, 0x4A, 0x74, 0xC8,
   0xC4, 0x61, 0xFB, 0x93, 0xD1,
   0x4D, 0x85, 0xD2, 0x74, 0x1B,
   0xF3, 0x4D, 0x0F]

private def seg1_5 : List UInt8 :=
  [0xBC, 0xDA,
   0x4D, 0x01, 0xCB,
   0x4C, 0x89, 0x1C, 0xC6,
   0x48, 0xFF, 0xC0,
   0x48, 0x39, 0xC8, 0x74, 0x07,
   0xC4, 0xC2, 0xA8, 0xF3, 0xCA, 0x75, 0xE5,
   0xC5, 0xF8, 0x77, 0xC3]

private def respIndexSeg1 : List UInt8 :=
  seg1_0 ++ seg1_1 ++ seg1_2 ++ seg1_3 ++ seg1_4 ++ seg1_5

/-- Exact 191-byte standalone PIC AVX-512BW + BMI1/BMI2 delimiter indexer machine bytes
parameterized by delimiter byte `p.delim` (at offset `0x16` = decimal `22`).
Uses 64-bit `uint64_t *out_offsets` (`mov qword ptr [rsi + 8*rax], r11`, `4C 89 1C C6`). -/
def buildRespIndexBytes (p : RespIndexParams) : List UInt8 :=
  respIndexSeg0 ++ [UInt8.ofBitVec p.delim] ++ respIndexSeg1

/-- Canonical LF (`0x0A`) RESP offset indexer parameters and 191-byte machine code. -/
def respIndexLfParams : RespIndexParams := { delim := 0x0A#8 }
def respIndexLfAvx512Bytes : List UInt8 := buildRespIndexBytes respIndexLfParams

/-- Canonical CR (`0x0D`) RESP offset indexer parameters and 191-byte machine code. -/
def respIndexCrParams : RespIndexParams := { delim := 0x0D#8 }
def respIndexCrAvx512Bytes : List UInt8 := buildRespIndexBytes respIndexCrParams

private def stripPrefixBytes8 : List UInt8 → List UInt8 → Option (List UInt8)
  | [], bs => some bs
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: ps,
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs =>
      if p0 == b0 && p1 == b1 && p2 == b2 && p3 == b3 &&
         p4 == b4 && p5 == b5 && p6 == b6 && p7 == b7 then
        stripPrefixBytes8 ps bs
      else none
  | p :: ps, b :: bs =>
      if p == b then stripPrefixBytes8 ps bs else none
  | _ :: _, [] => none

private theorem stripPrefixBytes8_sound :
    ∀ (pre bs rest : List UInt8), stripPrefixBytes8 pre bs = some rest → bs = pre ++ rest
  | [], bs, rest, h => by simp [stripPrefixBytes8] at h; exact h
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: ps,
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        have ih := stripPrefixBytes8_sound ps bs rest h
        simp [ih]
      · cases h
  | [p], b :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [] bs rest h
        simpa using congrArg (List.cons p) ih
      · cases h
  | [p0, p1], b0 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [p1] bs rest h
        simpa using congrArg (List.cons p0) ih
      · cases h
  | [p0, p1, p2], b0 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [p1, p2] bs rest h
        simpa using congrArg (List.cons p0) ih
      · cases h
  | [p0, p1, p2, p3], b0 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [p1, p2, p3] bs rest h
        simpa using congrArg (List.cons p0) ih
      · cases h
  | [p0, p1, p2, p3, p4], b0 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [p1, p2, p3, p4] bs rest h
        simpa using congrArg (List.cons p0) ih
      · cases h
  | [p0, p1, p2, p3, p4, p5], b0 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [p1, p2, p3, p4, p5] bs rest h
        simpa using congrArg (List.cons p0) ih
      · cases h
  | [p0, p1, p2, p3, p4, p5, p6], b0 :: bs, rest, h => by
      simp only [stripPrefixBytes8] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have ih := stripPrefixBytes8_sound [p1, p2, p3, p4, p5, p6] bs rest h
        simpa using congrArg (List.cons p0) ih
      · cases h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _, _], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _, _, _], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _, _, _, _], _, h => by
      simp [stripPrefixBytes8] at h
  | _ :: _, [], _, h => by simp [stripPrefixBytes8] at h

/-- Fail-closed structural validator & delimiter extractor for `buildRespIndexBytes`.
Checks EVERY single one of the 191 bytes; returns `none` if even 1 bit outside byte `0x16` deviates! -/
def extractRespIndexParams (bytes : List UInt8) : Option RespIndexParams :=
  match stripPrefixBytes8 respIndexSeg0 bytes with
  | none => none
  | some (d :: r1) =>
      match stripPrefixBytes8 respIndexSeg1 r1 with
      | some [] => some { delim := d.toBitVec }
      | _ => none
  | some [] => none

theorem extractRespIndexParams_sound {bytes : List UInt8} {p : RespIndexParams}
    (h : extractRespIndexParams bytes = some p) :
    bytes = buildRespIndexBytes p := by
  unfold extractRespIndexParams at h
  cases h0 : stripPrefixBytes8 respIndexSeg0 bytes with
  | none => rw [h0] at h; cases h
  | some r0 =>
      cases r0 with
      | nil => rw [h0] at h; cases h
      | cons d r1 =>
          rw [h0] at h; simp only at h
          cases h1 : stripPrefixBytes8 respIndexSeg1 r1 with
          | none => rw [h1] at h; cases h
          | some r2 =>
              cases r2 with
              | cons _ _ => rw [h1] at h; cases h
              | nil =>
                  rw [h1] at h
                  injection h with hp; subst hp
                  have e0 := stripPrefixBytes8_sound _ _ _ h0
                  have e1 := stripPrefixBytes8_sound _ _ _ h1
                  rw [e0, e1, buildRespIndexBytes]
                  simp [UInt8.ofBitVec_toBitVec]

/-- Decidable validator verifying that raw machine bytes match the exact 191-byte AVX-512BW
indexer template for target delimiter `delim`. -/
def validateRespIndexMatch (bytes : List UInt8) (delim : BitVec 8) : Bool :=
  match extractRespIndexParams bytes with
  | some p => p.delim == delim
  | none => false

theorem validateRespIndexMatch_sound {bytes : List UInt8} {delim : BitVec 8}
    (h : validateRespIndexMatch bytes delim = true) :
    bytes = buildRespIndexBytes { delim := delim } := by
  unfold validateRespIndexMatch at h
  cases he : extractRespIndexParams bytes with
  | none => rw [he] at h; cases h
  | some p =>
      rw [he] at h; simp only [beq_iff_eq] at h
      have hbytes := extractRespIndexParams_sound he
      cases p; simp only at h; subst h; exact hbytes

/-- Exact 50-instruction decoded program of `buildRespIndexBytes p`. -/
def respIndexProgDecoded (p : RespIndexParams) : List DecodedRespIndexInstr := [
  ⟨0x00, 0x02, .xor32RR .rax .rax⟩,
  ⟨0x02, 0x05, .test64RR .rdx .rdx⟩,
  ⟨0x05, 0x0B, .jcc .le 0xBE⟩,
  ⟨0x0B, 0x0E, .test64RR .rcx .rcx⟩,
  ⟨0x0E, 0x14, .jcc .le 0xBE⟩,
  ⟨0x14, 0x1A, .mov32RI .r8 (BitVec.zeroExtend 32 p.delim)⟩,
  ⟨0x1A, 0x20, .evexVpbroadcastbGpr .ymm0 .r8⟩,
  ⟨0x20, 0x23, .xor32RR .r9 .r9⟩,
  ⟨0x23, 0x26, .mov64RR .r8 .rdx⟩,
  ⟨0x26, 0x2A, .and64RI .r8 (-64#64)⟩,
  ⟨0x2A, 0x2C, .jcc .e 0x67⟩,
  ⟨0x2C, 0x33, .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ none false⟩,
  ⟨0x33, 0x39, .evexVpcmpeqbK .k1 .ymm1 .ymm0 none⟩,
  ⟨0x39, 0x3E, .kmovqToR64 .r10 .k1⟩,
  ⟨0x3E, 0x41, .test64RR .r10 .r10⟩,
  ⟨0x41, 0x43, .jcc .e 0x5E⟩,
  ⟨0x43, 0x48, .tzcnt64 .r11 .r10⟩,
  ⟨0x48, 0x4B, .add64RR .r11 .r9⟩,
  ⟨0x4B, 0x4F, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
  ⟨0x4F, 0x52, .inc64R .rax⟩,
  ⟨0x52, 0x55, .cmp64RR .rax .rcx⟩,
  ⟨0x55, 0x57, .jcc .e 0xBB⟩,
  ⟨0x57, 0x5C, .blsr64 .r10 .r10⟩,
  ⟨0x5C, 0x5E, .jcc .ne 0x43⟩,
  ⟨0x5E, 0x62, .add64RI .r9 64#64⟩,
  ⟨0x62, 0x65, .cmp64RR .r9 .r8⟩,
  ⟨0x65, 0x67, .jcc .b 0x2C⟩,
  ⟨0x67, 0x6A, .mov64RR .r8 .rdx⟩,
  ⟨0x6A, 0x6D, .sub64RR .r8 .r9⟩,
  ⟨0x6D, 0x6F, .jcc .e 0xBB⟩,
  ⟨0x6F, 0x76, .mov64RI .r10 (-1#64)⟩,
  ⟨0x76, 0x7C, .mov32RI .r11 64#32⟩,
  ⟨0x7C, 0x7F, .sub64RR .r11 .r8⟩,
  ⟨0x7F, 0x84, .shrx64 .r10 .r10 .r11⟩,
  ⟨0x84, 0x89, .kmovqFromR64 .k2 .r10⟩,
  ⟨0x89, 0x90, .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ (some .k2) true⟩,
  ⟨0x90, 0x96, .evexVpcmpeqbK .k1 .ymm1 .ymm0 (some .k2)⟩,
  ⟨0x96, 0x9B, .kmovqToR64 .r10 .k1⟩,
  ⟨0x9B, 0x9E, .test64RR .r10 .r10⟩,
  ⟨0x9E, 0xA0, .jcc .e 0xBB⟩,
  ⟨0xA0, 0xA5, .tzcnt64 .r11 .r10⟩,
  ⟨0xA5, 0xA8, .add64RR .r11 .r9⟩,
  ⟨0xA8, 0xAC, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
  ⟨0xAC, 0xAF, .inc64R .rax⟩,
  ⟨0xAF, 0xB2, .cmp64RR .rax .rcx⟩,
  ⟨0xB2, 0xB4, .jcc .e 0xBB⟩,
  ⟨0xB4, 0xB9, .blsr64 .r10 .r10⟩,
  ⟨0xB9, 0xBB, .jcc .ne 0xA0⟩,
  ⟨0xBB, 0xBE, .vzeroupper⟩,
  ⟨0xBE, 0xBF, .ret⟩
]

/-! ### Factored Low-Depth Decode Soundness (`≤ 28`-byte chunked lookup for `nanoda_bin` 8 MB Stack) -/

private theorem respIndexSeg1_eq_chunks :
    respIndexSeg1 = seg1_0 ++ seg1_1 ++ seg1_2 ++ seg1_3 ++ seg1_4 ++ seg1_5 := rfl

/-- O(1)-depth byte oracle for all fixed positions (`i ≠ 22`) of `buildRespIndexBytes p`.
Every list lookup has length ≤ 28 so Lean & `nanoda_bin` check every instruction with tiny stack! -/
private def respIndexFixedByte (i : Nat) : Option UInt8 :=
  if i < 22 then respIndexSeg0[i]?
  else if i == 22 then none
  else if i < 51 then seg1_0[i - 23]?
  else if i < 79 then seg1_1[i - 51]?
  else if i < 107 then seg1_2[i - 79]?
  else if i < 135 then seg1_3[i - 107]?
  else if i < 163 then seg1_4[i - 135]?
  else seg1_5[i - 163]?

private def respIndexArr (p : RespIndexParams) : Array UInt8 :=
  (buildRespIndexBytes p).toArray

private theorem respIndexArr_size (p : RespIndexParams) :
    (respIndexArr p).size = 191 := by
  have h0 : respIndexSeg0.length = 22 := rfl
  have h1 : seg1_0.length = 28 := rfl
  have h2 : seg1_1.length = 28 := rfl
  have h3 : seg1_2.length = 28 := rfl
  have h4 : seg1_3.length = 28 := rfl
  have h5 : seg1_4.length = 28 := rfl
  have h6 : seg1_5.length = 28 := rfl
  simp only [respIndexArr, buildRespIndexBytes, respIndexSeg1_eq_chunks, List.size_toArray,
    List.length_append, List.length_singleton, h0, h1, h2, h3, h4, h5, h6]

private theorem getByteAt_respIndexArr_eq22 (p : RespIndexParams) :
    getByteAt (respIndexArr p) 22 = some (UInt8.ofBitVec p.delim) := by
  simp only [getByteAt, respIndexArr, buildRespIndexBytes, List.getElem?_toArray, List.append_assoc]
  have h0 : respIndexSeg0.length = 22 := rfl
  rw [List.getElem?_append_right (by omega)]
  simp [h0]

private theorem getByteAt_respIndexArr_fixed (p : RespIndexParams) (i : Nat) (hne : i ≠ 22) :
    getByteAt (respIndexArr p) i = respIndexFixedByte i := by
  simp only [getByteAt, respIndexArr, buildRespIndexBytes, respIndexSeg1_eq_chunks,
    List.getElem?_toArray, List.append_assoc]
  have h0 : respIndexSeg0.length = 22 := rfl
  have hd : ([UInt8.ofBitVec p.delim]).length = 1 := rfl
  have ha : seg1_0.length = 28 := rfl
  have hb : seg1_1.length = 28 := rfl
  have hc : seg1_2.length = 28 := rfl
  have he : seg1_3.length = 28 := rfl
  have hf : seg1_4.length = 28 := rfl
  unfold respIndexFixedByte
  by_cases c0 : i < 22
  · rw [List.getElem?_append_left (by omega)]; simp [c0]
  · have hne22 : (i == 22) = false := beq_false_of_ne hne
    rw [List.getElem?_append_right (by omega), h0,
        List.getElem?_append_right (by rw [hd]; omega), hd]
    have hsub1 : i - 22 - 1 = i - 23 := by omega
    rw [hsub1]
    by_cases c1 : i < 51
    · rw [List.getElem?_append_left (by omega)]
      simp [c0, hne22, c1]
    · rw [List.getElem?_append_right (by omega), ha]
      have hsub2 : i - 23 - 28 = i - 51 := by omega
      rw [hsub2]
      by_cases c2 : i < 79
      · rw [List.getElem?_append_left (by omega)]
        simp [c0, hne22, c1, c2]
      · rw [List.getElem?_append_right (by omega), hb]
        have hsub3 : i - 51 - 28 = i - 79 := by omega
        rw [hsub3]
        by_cases c3 : i < 107
        · rw [List.getElem?_append_left (by omega)]
          simp [c0, hne22, c1, c2, c3]
        · rw [List.getElem?_append_right (by omega), hc]
          have hsub4 : i - 79 - 28 = i - 107 := by omega
          rw [hsub4]
          by_cases c4 : i < 135
          · rw [List.getElem?_append_left (by omega)]
            simp [c0, hne22, c1, c2, c3, c4]
          · rw [List.getElem?_append_right (by omega), he]
            have hsub5 : i - 107 - 28 = i - 135 := by omega
            rw [hsub5]
            by_cases c5 : i < 163
            · rw [List.getElem?_append_left (by omega)]
              simp [c0, hne22, c1, c2, c3, c4, c5]
            · rw [List.getElem?_append_right (by omega), hf]
              have hsub6 : i - 135 - 28 = i - 163 := by omega
              rw [hsub6]
              simp [c0, hne22, c1, c2, c3, c4, c5]

private theorem decodeMemOperandWith_congr {f g : Nat → Option UInt8} {pos : Nat}
    {rx rb : Bool} {mod rm : Nat}
    (h : ∀ k < 6, f (pos + k) = g (pos + k)) :
    decodeMemOperandWith f pos rx rb mod rm = decodeMemOperandWith g pos rx rb mod rm := by
  have h0 : f pos = g pos := by simpa using h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have hr1 : readS8With f pos = readS8With g pos := by unfold readS8With; rw [h0]
  have hr2 : readS8With f (pos + 1) = readS8With g (pos + 1) := by unfold readS8With; rw [h1]
  have hu1 : readU32With f pos = readU32With g pos := by unfold readU32With; rw [h0, h1, h2, h3]
  have hu2 : readU32With f (pos + 1) = readU32With g (pos + 1) := by unfold readU32With; rw [h1, h2, h3, h4]
  unfold decodeMemOperandWith
  by_cases hrm4 : (rm == 4) = true
  · simp only [hrm4, ↓reduceIte, h0, bind, Option.bind]
    cases g pos with
    | none => rfl
    | some sib =>
        by_cases hm0 : (mod == 0 && sib.toNat % 8 == 5) = true
        · simp [hm0]
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte, pure]
          cases mod with
          | zero => rfl
          | succ m1 =>
              cases m1 with
              | zero => simp [hr2]
              | succ m2 =>
                  cases m2 with
                  | zero => simp [hu2]
                  | succ _ => rfl
  · simp only [hrm4, Bool.false_eq_true, ↓reduceIte]
    by_cases hm5 : (mod == 0 && rm == 5) = true
    · simp [hm5]
    · simp only [hm5, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
      cases mod with
      | zero => rfl
      | succ m1 =>
          cases m1 with
          | zero => simp [hr1]
          | succ m2 =>
              cases m2 with
              | zero => simp [hu1]
              | succ _ => rfl

private theorem decodeVex3With_congr {f g : Nat → Option UInt8} {pc : Nat}
    (h : ∀ k < 5, f (pc + k) = g (pc + k)) :
    decodeVex3With f pc = decodeVex3With g pc := by
  unfold decodeVex3With
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

private theorem decodeEvexWith_congr {f g : Nat → Option UInt8} {pc : Nat}
    (h : ∀ k < 12, f (pc + k) = g (pc + k)) :
    decodeEvexWith f pc = decodeEvexWith g pc := by
  unfold decodeEvexWith
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega)]
  have hm : ∀ rx rb mod rm,
      decodeMemOperandWith f (pc + 6) rx rb mod rm = decodeMemOperandWith g (pc + 6) rx rb mod rm :=
    fun rx rb mod rm => decodeMemOperandWith_congr fun k hk => by
      have := h (6 + k) (by omega)
      simpa [Nat.add_assoc] using this
  simp only [hm]

private theorem decodeTzcntWith_congr {f g : Nat → Option UInt8} {pc : Nat}
    (h : ∀ k < 5, f (pc + k) = g (pc + k)) :
    decodeTzcntWith f pc = decodeTzcntWith g pc := by
  unfold decodeTzcntWith
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

private theorem decodeLegacyWith_congr {f g : Nat → Option UInt8} {pc : Nat} {b0 : UInt8}
    (h : ∀ k < 10, f (pc + k) = g (pc + k)) :
    decodeLegacyWith f pc b0 = decodeLegacyWith g pc b0 := by
  have hop : ∀ j < 6,
      f ((if b0.toNat / 16 == 4 then pc + 1 else pc) + j) =
      g ((if b0.toNat / 16 == 4 then pc + 1 else pc) + j) := by
    intro j hj
    cases hb : (b0.toNat / 16 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h j (by omega)
    · simp only [↓reduceIte]
      have := h (1 + j) (by omega); simpa [Nat.add_assoc] using this
  have h0 : f (if b0.toNat / 16 == 4 then pc + 1 else pc) =
      g (if b0.toNat / 16 == 4 then pc + 1 else pc) := by simpa using hop 0 (by omega)
  have h1 := hop 1 (by omega)
  have h2 := hop 2 (by omega)
  have h3 := hop 3 (by omega)
  have h4 := hop 4 (by omega)
  have h5 := hop 5 (by omega)
  have hu1 : readU32With f ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 1) =
      readU32With g ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 1) := by
    unfold readU32With; rw [h1, h2, h3, h4]
  have hu2 : readU32With f ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 2) =
      readU32With g ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 2) := by
    unfold readU32With; rw [h2, h3, h4, h5]
  have hs2 : readS8With f ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 2) =
      readS8With g ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 2) := by
    unfold readS8With; rw [h2]
  have hm : ∀ rx rb mod rm,
      decodeMemOperandWith f ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 2) rx rb mod rm =
      decodeMemOperandWith g ((if b0.toNat / 16 == 4 then pc + 1 else pc) + 2) rx rb mod rm := by
    intro rx rb mod rm
    apply decodeMemOperandWith_congr
    intro k hk
    cases hb : (b0.toNat / 16 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := h (2 + k) (by omega); simpa [Nat.add_assoc] using this
    · simp only [↓reduceIte]
      have := h (3 + k) (by omega); simpa [Nat.add_assoc] using this
  unfold decodeLegacyWith
  dsimp only
  rw [h0, h1, hu1, hu2, hs2]
  simp only [hm]

private theorem decodeRespIndexInstrWith_congr {f g : Nat → Option UInt8} {pc : Nat}
    (h : ∀ k < 12, f (pc + k) = g (pc + k)) :
    decodeRespIndexInstrWith f pc = decodeRespIndexInstrWith g pc := by
  have h0 : f pc = g pc := by simpa using h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have hs1 : readS8With f (pc + 1) = readS8With g (pc + 1) := by unfold readS8With; rw [h1]
  have hu2 : readU32With f (pc + 2) = readU32With g (pc + 2) := by
    unfold readU32With; rw [h2, h 3 (by omega), h 4 (by omega), h 5 (by omega)]
  unfold decodeRespIndexInstrWith
  rw [h0]
  cases g pc with
  | none => rfl
  | some b0 =>
      simp only [bind, Option.bind, h1, h2, hs1, hu2,
        decodeVex3With_congr (fun k hk => h k (by omega)),
        decodeEvexWith_congr h,
        decodeTzcntWith_congr (fun k hk => h k (by omega)),
        decodeLegacyWith_congr (b0 := b0) (fun k hk => h k (by omega))]

private theorem decode_ri_fixed (p : RespIndexParams) {pc nextPc : Nat} {ins : RespIndexInstr}
    (hno22 : ∀ k < 12, pc + k ≠ 22)
    (h0 : decodeRespIndexInstrWith respIndexFixedByte pc = some ⟨pc, nextPc, ins⟩) :
    decodeRespIndexInstrAtArr (respIndexArr p) pc = some ⟨pc, nextPc, ins⟩ := by
  unfold decodeRespIndexInstrAtArr
  rw [decodeRespIndexInstrWith_congr (g := respIndexFixedByte)
    (fun k hk => getByteAt_respIndexArr_fixed p (pc + k) (hno22 k hk))]
  exact h0

/-- Single parameterized instruction decode lemma at `0x14`: `mov r8d, delim` (`41 B8 <delim> 00 00 00`). -/
private theorem decode_ri_14 (p : RespIndexParams) :
    decodeRespIndexInstrAtArr (respIndexArr p) 0x14 =
      some ⟨0x14, 0x1A, .mov32RI .r8 (BitVec.zeroExtend 32 p.delim)⟩ := by
  have h20 : getByteAt (respIndexArr p) 20 = some 0x41 := by
    rw [getByteAt_respIndexArr_fixed p 20 (by omega)]; rfl
  have h21 : getByteAt (respIndexArr p) 21 = some 0xB8 := by
    rw [getByteAt_respIndexArr_fixed p 21 (by omega)]; rfl
  have h22 : getByteAt (respIndexArr p) 22 = some (UInt8.ofBitVec p.delim) :=
    getByteAt_respIndexArr_eq22 p
  have h23 : getByteAt (respIndexArr p) 23 = some 0x00 := by
    rw [getByteAt_respIndexArr_fixed p 23 (by omega)]; rfl
  have h24 : getByteAt (respIndexArr p) 24 = some 0x00 := by
    rw [getByteAt_respIndexArr_fixed p 24 (by omega)]; rfl
  have h25 : getByteAt (respIndexArr p) 25 = some 0x00 := by
    rw [getByteAt_respIndexArr_fixed p 25 (by omega)]; rfl
  have hleg : decodeLegacyWith (getByteAt (respIndexArr p)) 20 0x41 =
      some ⟨20, 26, .mov32RI .r8 (BitVec.zeroExtend 32 p.delim)⟩ := by
    unfold decodeLegacyWith
    dsimp only
    have h41 : ((0x41 : UInt8).toNat / 16 == 4) = true := rfl
    have h21' : getByteAt (respIndexArr p) (if ((0x41 : UInt8).toNat / 16 == 4) = true then 20 + 1 else 20) = some 0xB8 := by
      simpa [h41] using h21
    rw [h21']
    simp only [bind, Option.bind, h41, ↓reduceIte,
      show ((0xB8 : UInt8).toNat / 8 == 23 &&
        !(true && (0x41 : UInt8).toNat / 8 % 2 == 1) &&
        !(true && (0x41 : UInt8).toNat / 4 % 2 == 1) &&
        !(true && (0x41 : UInt8).toNat / 2 % 2 == 1)) = true from rfl,
      readU32With, h22, h23, h24, h25, pure]
    have hv : BitVec.ofNat 32 ((UInt8.ofBitVec p.delim).toNat + (0 : UInt8).toNat * 256 +
        (0 : UInt8).toNat * 65536 + (0 : UInt8).toNat * 16777216) =
        BitVec.zeroExtend 32 p.delim := by
      apply BitVec.eq_of_toNat_eq
      have hlt : p.delim.toNat < 256 := p.delim.isLt
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_ofBitVec]
      change (p.delim.toNat + 0 * 256 + 0 * 65536 + 0 * 16777216) % 2 ^ 32 = p.delim.toNat % 2 ^ 32
      omega
    have hreg : regOfNat4 ((if (true && (0x41 : UInt8).toNat % 2 == 1) = true then 8 else 0) +
        ((0xB8 : UInt8).toNat % 8)) = .r8 := rfl
    rw [hreg, hv]
  unfold decodeRespIndexInstrAtArr decodeRespIndexInstrWith
  rw [show (0x14 : Nat) = 20 from rfl, h20]
  exact hleg

private theorem decode_loop_step (p : RespIndexParams) {fuel pc nextPc : Nat}
    {ins : RespIndexInstr} {rest : List DecodedRespIndexInstr}
    (hne : pc ≠ 191) (hlt : pc < nextPc)
    (hdec : decodeRespIndexInstrAtArr (respIndexArr p) pc = some ⟨pc, nextPc, ins⟩)
    (hrest : decodeRespIndexProgLoop (respIndexArr p) fuel nextPc = some rest) :
    decodeRespIndexProgLoop (respIndexArr p) (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) := by
  unfold decodeRespIndexProgLoop
  have hbeq : (pc == (respIndexArr p).size) = false := by
    rw [respIndexArr_size]; exact beq_false_of_ne hne
  rw [hbeq, ite_eq_right (fun h => by cases h), hdec]
  simp [hlt, hrest]

private theorem decode_loop_fixed_step (p : RespIndexParams) {fuel pc nextPc : Nat}
    {ins : RespIndexInstr} {rest : List DecodedRespIndexInstr}
    (hne : pc ≠ 191) (hlt : pc < nextPc)
    (hno22 : ∀ k < 12, pc + k ≠ 22)
    (h0 : decodeRespIndexInstrWith respIndexFixedByte pc = some ⟨pc, nextPc, ins⟩)
    (hrest : decodeRespIndexProgLoop (respIndexArr p) fuel nextPc = some rest) :
    decodeRespIndexProgLoop (respIndexArr p) (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) :=
  decode_loop_step p hne hlt (decode_ri_fixed p hno22 h0) hrest

private theorem decode_ri_fixed_0b (p : RespIndexParams) :
    decodeRespIndexInstrAtArr (respIndexArr p) 0x0B = some ⟨0x0B, 0x0E, .test64RR .rcx .rcx⟩ := by
  have h11 : getByteAt (respIndexArr p) 11 = some 0x48 := by
    rw [getByteAt_respIndexArr_fixed p 11 (by omega)]; rfl
  have h12 : getByteAt (respIndexArr p) 12 = some 0x85 := by
    rw [getByteAt_respIndexArr_fixed p 12 (by omega)]; rfl
  have h13 : getByteAt (respIndexArr p) 13 = some 0xC9 := by
    rw [getByteAt_respIndexArr_fixed p 13 (by omega)]; rfl
  unfold decodeRespIndexInstrAtArr decodeRespIndexInstrWith
  rw [show (0x0B : Nat) = 11 from rfl, h11]
  change decodeLegacyWith (getByteAt (respIndexArr p)) 11 0x48 = _
  unfold decodeLegacyWith
  simp [h12, h13, regOfNat4]

private theorem decode_ri_fixed_0e (p : RespIndexParams) :
    decodeRespIndexInstrAtArr (respIndexArr p) 0x0E = some ⟨0x0E, 0x14, .jcc .le 0xBE⟩ := by
  have h14 : getByteAt (respIndexArr p) 14 = some 0x0F := by
    rw [getByteAt_respIndexArr_fixed p 14 (by omega)]; rfl
  have h15 : getByteAt (respIndexArr p) 15 = some 0x8E := by
    rw [getByteAt_respIndexArr_fixed p 15 (by omega)]; rfl
  have h16 : getByteAt (respIndexArr p) 16 = some 0xAA := by
    rw [getByteAt_respIndexArr_fixed p 16 (by omega)]; rfl
  have h17 : getByteAt (respIndexArr p) 17 = some 0x00 := by
    rw [getByteAt_respIndexArr_fixed p 17 (by omega)]; rfl
  have h18 : getByteAt (respIndexArr p) 18 = some 0x00 := by
    rw [getByteAt_respIndexArr_fixed p 18 (by omega)]; rfl
  have h19 : getByteAt (respIndexArr p) 19 = some 0x00 := by
    rw [getByteAt_respIndexArr_fixed p 19 (by omega)]; rfl
  unfold decodeRespIndexInstrAtArr decodeRespIndexInstrWith
  rw [show (0x0E : Nat) = 14 from rfl, h14]
  simp [h15, h16, h17, h18, h19, ccOfNibble, readU32With, resolveTargetPc, signExtend32To64]

-- Factored in 5 small chunks of 10 instructions each so `nanoda_bin` stays well under 8 MB stack!
private theorem decode_chunk_4 (p : RespIndexParams) :
    decodeRespIndexProgLoop (respIndexArr p) 151 0xA0 = some [
      ⟨0xA0, 0xA5, .tzcnt64 .r11 .r10⟩,
      ⟨0xA5, 0xA8, .add64RR .r11 .r9⟩,
      ⟨0xA8, 0xAC, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
      ⟨0xAC, 0xAF, .inc64R .rax⟩,
      ⟨0xAF, 0xB2, .cmp64RR .rax .rcx⟩,
      ⟨0xB2, 0xB4, .jcc .e 0xBB⟩,
      ⟨0xB4, 0xB9, .blsr64 .r10 .r10⟩,
      ⟨0xB9, 0xBB, .jcc .ne 0xA0⟩,
      ⟨0xBB, 0xBE, .vzeroupper⟩,
      ⟨0xBE, 0xBF, .ret⟩
    ] := by
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  simp [decodeRespIndexProgLoop, respIndexArr_size]

private theorem decode_chunk_3 (p : RespIndexParams) :
    decodeRespIndexProgLoop (respIndexArr p) 161 0x6F = some (
      [ ⟨0x6F, 0x76, .mov64RI .r10 (-1#64)⟩,
        ⟨0x76, 0x7C, .mov32RI .r11 64#32⟩,
        ⟨0x7C, 0x7F, .sub64RR .r11 .r8⟩,
        ⟨0x7F, 0x84, .shrx64 .r10 .r10 .r11⟩,
        ⟨0x84, 0x89, .kmovqFromR64 .k2 .r10⟩,
        ⟨0x89, 0x90, .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x90, 0x96, .evexVpcmpeqbK .k1 .ymm1 .ymm0 (some .k2)⟩,
        ⟨0x96, 0x9B, .kmovqToR64 .r10 .k1⟩,
        ⟨0x9B, 0x9E, .test64RR .r10 .r10⟩,
        ⟨0x9E, 0xA0, .jcc .e 0xBB⟩ ] ++
      [ ⟨0xA0, 0xA5, .tzcnt64 .r11 .r10⟩,
        ⟨0xA5, 0xA8, .add64RR .r11 .r9⟩,
        ⟨0xA8, 0xAC, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
        ⟨0xAC, 0xAF, .inc64R .rax⟩,
        ⟨0xAF, 0xB2, .cmp64RR .rax .rcx⟩,
        ⟨0xB2, 0xB4, .jcc .e 0xBB⟩,
        ⟨0xB4, 0xB9, .blsr64 .r10 .r10⟩,
        ⟨0xB9, 0xBB, .jcc .ne 0xA0⟩,
        ⟨0xBB, 0xBE, .vzeroupper⟩,
        ⟨0xBE, 0xBF, .ret⟩ ]
    ) := by
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  exact decode_chunk_4 p

private theorem decode_chunk_2 (p : RespIndexParams) :
    decodeRespIndexProgLoop (respIndexArr p) 171 0x52 = some (
      [ ⟨0x52, 0x55, .cmp64RR .rax .rcx⟩,
        ⟨0x55, 0x57, .jcc .e 0xBB⟩,
        ⟨0x57, 0x5C, .blsr64 .r10 .r10⟩,
        ⟨0x5C, 0x5E, .jcc .ne 0x43⟩,
        ⟨0x5E, 0x62, .add64RI .r9 64#64⟩,
        ⟨0x62, 0x65, .cmp64RR .r9 .r8⟩,
        ⟨0x65, 0x67, .jcc .b 0x2C⟩,
        ⟨0x67, 0x6A, .mov64RR .r8 .rdx⟩,
        ⟨0x6A, 0x6D, .sub64RR .r8 .r9⟩,
        ⟨0x6D, 0x6F, .jcc .e 0xBB⟩ ] ++
      [ ⟨0x6F, 0x76, .mov64RI .r10 (-1#64)⟩,
        ⟨0x76, 0x7C, .mov32RI .r11 64#32⟩,
        ⟨0x7C, 0x7F, .sub64RR .r11 .r8⟩,
        ⟨0x7F, 0x84, .shrx64 .r10 .r10 .r11⟩,
        ⟨0x84, 0x89, .kmovqFromR64 .k2 .r10⟩,
        ⟨0x89, 0x90, .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x90, 0x96, .evexVpcmpeqbK .k1 .ymm1 .ymm0 (some .k2)⟩,
        ⟨0x96, 0x9B, .kmovqToR64 .r10 .k1⟩,
        ⟨0x9B, 0x9E, .test64RR .r10 .r10⟩,
        ⟨0x9E, 0xA0, .jcc .e 0xBB⟩,
        ⟨0xA0, 0xA5, .tzcnt64 .r11 .r10⟩,
        ⟨0xA5, 0xA8, .add64RR .r11 .r9⟩,
        ⟨0xA8, 0xAC, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
        ⟨0xAC, 0xAF, .inc64R .rax⟩,
        ⟨0xAF, 0xB2, .cmp64RR .rax .rcx⟩,
        ⟨0xB2, 0xB4, .jcc .e 0xBB⟩,
        ⟨0xB4, 0xB9, .blsr64 .r10 .r10⟩,
        ⟨0xB9, 0xBB, .jcc .ne 0xA0⟩,
        ⟨0xBB, 0xBE, .vzeroupper⟩,
        ⟨0xBE, 0xBF, .ret⟩ ]
    ) := by
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  exact decode_chunk_3 p

private theorem decode_chunk_1 (p : RespIndexParams) :
    decodeRespIndexProgLoop (respIndexArr p) 181 0x2A = some (
      [ ⟨0x2A, 0x2C, .jcc .e 0x67⟩,
        ⟨0x2C, 0x33, .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ none false⟩,
        ⟨0x33, 0x39, .evexVpcmpeqbK .k1 .ymm1 .ymm0 none⟩,
        ⟨0x39, 0x3E, .kmovqToR64 .r10 .k1⟩,
        ⟨0x3E, 0x41, .test64RR .r10 .r10⟩,
        ⟨0x41, 0x43, .jcc .e 0x5E⟩,
        ⟨0x43, 0x48, .tzcnt64 .r11 .r10⟩,
        ⟨0x48, 0x4B, .add64RR .r11 .r9⟩,
        ⟨0x4B, 0x4F, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
        ⟨0x4F, 0x52, .inc64R .rax⟩ ] ++
      [ ⟨0x52, 0x55, .cmp64RR .rax .rcx⟩,
        ⟨0x55, 0x57, .jcc .e 0xBB⟩,
        ⟨0x57, 0x5C, .blsr64 .r10 .r10⟩,
        ⟨0x5C, 0x5E, .jcc .ne 0x43⟩,
        ⟨0x5E, 0x62, .add64RI .r9 64#64⟩,
        ⟨0x62, 0x65, .cmp64RR .r9 .r8⟩,
        ⟨0x65, 0x67, .jcc .b 0x2C⟩,
        ⟨0x67, 0x6A, .mov64RR .r8 .rdx⟩,
        ⟨0x6A, 0x6D, .sub64RR .r8 .r9⟩,
        ⟨0x6D, 0x6F, .jcc .e 0xBB⟩,
        ⟨0x6F, 0x76, .mov64RI .r10 (-1#64)⟩,
        ⟨0x76, 0x7C, .mov32RI .r11 64#32⟩,
        ⟨0x7C, 0x7F, .sub64RR .r11 .r8⟩,
        ⟨0x7F, 0x84, .shrx64 .r10 .r10 .r11⟩,
        ⟨0x84, 0x89, .kmovqFromR64 .k2 .r10⟩,
        ⟨0x89, 0x90, .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x90, 0x96, .evexVpcmpeqbK .k1 .ymm1 .ymm0 (some .k2)⟩,
        ⟨0x96, 0x9B, .kmovqToR64 .r10 .k1⟩,
        ⟨0x9B, 0x9E, .test64RR .r10 .r10⟩,
        ⟨0x9E, 0xA0, .jcc .e 0xBB⟩,
        ⟨0xA0, 0xA5, .tzcnt64 .r11 .r10⟩,
        ⟨0xA5, 0xA8, .add64RR .r11 .r9⟩,
        ⟨0xA8, 0xAC, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩,
        ⟨0xAC, 0xAF, .inc64R .rax⟩,
        ⟨0xAF, 0xB2, .cmp64RR .rax .rcx⟩,
        ⟨0xB2, 0xB4, .jcc .e 0xBB⟩,
        ⟨0xB4, 0xB9, .blsr64 .r10 .r10⟩,
        ⟨0xB9, 0xBB, .jcc .ne 0xA0⟩,
        ⟨0xBB, 0xBE, .vzeroupper⟩,
        ⟨0xBE, 0xBF, .ret⟩ ]
    ) := by
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_
  exact decode_chunk_2 p

/-- Universal symbolic byte-level decode soundness for `buildRespIndexBytes p`:
for ANY delimiter byte `p.delim`, `decodeRespIndexProgram (buildRespIndexBytes p)` decodes
to `some (respIndexProgDecoded p)`. -/
theorem decodeRespIndexProgram_buildRespIndexBytes (p : RespIndexParams) :
    decodeRespIndexProgram (buildRespIndexBytes p) = some (respIndexProgDecoded p) := by
  unfold decodeRespIndexProgram
  change decodeRespIndexProgLoop (respIndexArr p) (respIndexArr p).size 0 =
    some (respIndexProgDecoded p)
  rw [respIndexArr_size]
  unfold respIndexProgDecoded
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x00
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x02
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x05
  refine decode_loop_step p (by decide) (by decide) (decode_ri_fixed_0b p) ?_           -- 0x0B
  refine decode_loop_step p (by decide) (by decide) (decode_ri_fixed_0e p) ?_           -- 0x0E
  refine decode_loop_step p (by decide) (by decide) (decode_ri_14 p) ?_                 -- 0x14
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x1A
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x20
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x23
  refine decode_loop_fixed_step p (by decide) (by decide) (fun _ _ => by omega) rfl ?_ -- 0x26
  exact decode_chunk_1 p

/-! ## 5. Symbolic Execution & Unbounded `∀ n < 2^62, ∀ max_offsets < 2^59` Correctness -/

/-- Explicit linear fuel budget (`600 + 10 * n`) for `resp_index_lf_avx512`. -/
@[simp] def respIndexLinearFuel (n : Nat) : Nat := 600 + 10 * n

/-- Precondition for unbounded `resp_index_lf_avx512` following System V AMD64 ABI:
`(rdi = input, rsi = out_offsets, rdx = n, rcx = max_offsets)`:
- `0 ≤ n < 2^62`, `0 ≤ max_offsets < 2^59` (so `8 * max_offsets < 2^62` never wraps!)
- `init.readable = [(init.rdi, n)]`
- Non-wrapping, mutually disjoint input `[rdi, rdi + n)` and output `[rsi, rsi + 8 * max_offsets)`. -/
@[simp] def respIndexPrecond (init : MemAbiInitState) (n maxOff : BitVec 64) : Prop :=
  init.rdx = n ∧
  init.rcx = maxOff ∧
  n.toNat < 2 ^ 62 ∧
  maxOff.toNat < 2 ^ 59 ∧
  init.readable = [(init.rdi, n)] ∧
  noWrapB (init.rdi, n) = true ∧
  noWrapB (init.rsi, maxOff <<< 3#64) = true ∧
  rangesDisjointB (init.rdi, n) (init.rsi, maxOff <<< 3#64) = true

/-! ### Auxiliary Arithmetic, Span Authorization & Memory Disjointness Lemmas -/

private theorem shl3_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 59) :
    (x <<< 3#64).toNat = 8 * x.toNat := by
  change (x <<< (3#64 : BitVec 64).toNat).toNat = 8 * x.toNat
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (x.toNat * 8) % 2 ^ 64 = 8 * x.toNat
  omega

private theorem shl3_eq_ofNat {x : BitVec 64} (hx : x.toNat < 2 ^ 59) :
    x <<< 3#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [shl3_toNat hx]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem inSpan_single_range (base : BitVec 64) (len : BitVec 64) (off w : Nat)
    (hw : w ≤ len.toNat) (hoff : off + w ≤ len.toNat) :
    inRangeSpanB (base + BitVec.ofNat 64 off) w (base, len) = true := by
  have hlen : len.toNat < 2 ^ 64 := len.isLt
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  have hsub : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]
  constructor <;> omega

private theorem inAnySpan_head (addr : BitVec 64) (w : Nat) (r : MemRange) (rs : List MemRange)
    (h : inRangeSpanB addr w r = true) :
    inAnyRangeSpanB addr w (r :: rs) = true := by
  simp only [inAnyRangeSpanB, h, Bool.true_or]

private theorem allMaskedLanesReadable_tail (input : BitVec 64) (n : BitVec 64)
    (off rem : Nat) (extra : List MemRange)
    (h1 : 1 ≤ rem) (h64 : rem < 64) (hsum : off + rem = n.toNat) (hn : n.toNat < 2 ^ 62) :
    let k2 := shrx64Val (-1#64) (BitVec.ofNat 64 (64 - rem))
    allMaskedLanesReadable (input + BitVec.ofNat 64 off) k2 ((input, n) :: extra) = true := by
  intro k2
  unfold allMaskedLanesReadable
  suffices ∀ m, m ≤ 64 →
      allMaskedLanesReadableAux (input + BitVec.ofNat 64 off) k2 ((input, n) :: extra) m = true from
    this 64 (Nat.le_refl _)
  intro m hm
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [allMaskedLanesReadableAux, ih (by omega), Bool.true_and, Bool.or_eq_true]
      have hk64 : k < 64 := by omega
      rw [getLsbD_tailMask rem h1 h64 k hk64]
      by_cases hkr : k < rem
      · right
        have haddr : input + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
            input + BitVec.ofNat 64 (off + k) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr]
        exact inAnySpan_head _ 1 (input, n) extra
          (inSpan_single_range input n (off + k) 1 (by omega) (by omega))
      · left; simp [hkr]

private theorem writeOffsetsU64Aux_preserves_input
    (m : Mem) (input outBase n maxOff : BitVec 64) (xs : List Nat)
    (hn : n.toNat < 2 ^ 62) (hmax : maxOff.toNat < 2 ^ 59)
    (hwIn : noWrapB (input, n) = true)
    (hwOut : noWrapB (outBase, maxOff <<< 3#64) = true)
    (hdisj : rangesDisjointB (input, n) (outBase, maxOff <<< 3#64) = true)
    (hxs : xs.length ≤ maxOff.toNat)
    (k : Nat) (hk : k < n.toNat) :
    writeOffsetsU64Aux m outBase 0 xs (input + BitVec.ofNat 64 k) =
      m (input + BitVec.ofNat 64 k) := by
  have hfr := writeOffsetsU64Aux_frame_preserved m outBase xs (by omega)
  apply hfr
  intro r hr
  simp only [List.mem_singleton] at hr; subst hr
  have hinIn : inRange (input + BitVec.ofNat 64 k) (input, n) := by
    simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
    have hsub : input + BitVec.ofNat 64 k - input = BitVec.ofNat 64 k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hsub]; simp only [BitVec.toNat_ofNat]; omega
  have hnotOut := rangesDisjointB_sound (input, n) (outBase, maxOff <<< 3#64)
    (input + BitVec.ofNat 64 k) hwIn hwOut hdisj hinIn
  intro hinSub
  apply hnotOut
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at hinSub ⊢
  rw [shl3_toNat hmax]
  simp only [BitVec.toNat_ofNat] at hinSub
  omega

private theorem ofLaneFnZ_congr {f g : Nat → BitVec 8} (h : ∀ j < 64, f j = g j) :
    ofLaneFnZ f = ofLaneFnZ g := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  unfold ofLaneFnZ
  rw [getLsbD_ofLaneFnZAux f 64 bit (by omega) hbit,
      getLsbD_ofLaneFnZAux g 64 bit (by omega) hbit]
  have hlt : bit < 8 * 64 := by omega
  simp only [hlt, ↓reduceIte]
  rw [h (bit / 8) (by omega)]

private theorem readU512_writeOffsetsU64Aux_eq
    (m : Mem) (input outBase n maxOff : BitVec 64) (xs : List Nat) (off : Nat)
    (hn : n.toNat < 2 ^ 62) (hmax : maxOff.toNat < 2 ^ 59)
    (hwIn : noWrapB (input, n) = true)
    (hwOut : noWrapB (outBase, maxOff <<< 3#64) = true)
    (hdisj : rangesDisjointB (input, n) (outBase, maxOff <<< 3#64) = true)
    (hxs : xs.length ≤ maxOff.toNat)
    (hoff : off + 64 ≤ n.toNat) :
    readU512 (writeOffsetsU64Aux m outBase 0 xs) (input + BitVec.ofNat 64 off) =
      readU512 m (input + BitVec.ofNat 64 off) := by
  unfold readU512
  apply ofLaneFnZ_congr
  intro j hj
  simp only [readU8Bv]
  have haddr : input + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      input + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr, writeOffsetsU64Aux_preserves_input m input outBase n maxOff xs
    hn hmax hwIn hwOut hdisj hxs (off + j) (by omega)]

private theorem readU512Masked_writeOffsetsU64Aux_eq
    (m : Mem) (input outBase n maxOff : BitVec 64) (xs : List Nat) (off rem : Nat) (zOld : Zmm)
    (hn : n.toNat < 2 ^ 62) (hmax : maxOff.toNat < 2 ^ 59)
    (hwIn : noWrapB (input, n) = true)
    (hwOut : noWrapB (outBase, maxOff <<< 3#64) = true)
    (hdisj : rangesDisjointB (input, n) (outBase, maxOff <<< 3#64) = true)
    (hxs : xs.length ≤ maxOff.toNat)
    (h1 : 1 ≤ rem) (h64 : rem < 64) (hsum : off + rem = n.toNat) :
    let k2 := shrx64Val (-1#64) (BitVec.ofNat 64 (64 - rem))
    readU512Masked (writeOffsetsU64Aux m outBase 0 xs) (input + BitVec.ofNat 64 off) k2 true zOld =
      readU512Masked m (input + BitVec.ofNat 64 off) k2 true zOld := by
  intro k2
  unfold readU512Masked
  apply ofLaneFnZ_congr
  intro j hj
  rw [getLsbD_tailMask rem h1 h64 j hj]
  by_cases hjr : j < rem
  · simp only [hjr, decide_true, ↓reduceIte, readU8Bv]
    have haddr : input + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        input + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr, writeOffsetsU64Aux_preserves_input m input outBase n maxOff xs
      hn hmax hwIn hwOut hdisj hxs (off + j) (by omega)]
  · simp [hjr]

/-! ### Clean Small-Step Execution Lemmas for `execRespIndexLoop` -/

private theorem execLoop_step_instr {f : Nat} {prog : List DecodedRespIndexInstr}
    {pc nextPc : Nat} {ins : RespIndexInstr} {retAddr : BitVec 64} {st st' : Avx2State}
    (hfind : findRespIndexInstr prog pc = some ⟨pc, nextPc, ins⟩)
    (hnotRet : ins ≠ .ret) (hnotJcc : ∀ cc tgt, ins ≠ .jcc cc tgt)
    (hstep : execRespIndexInstr st ins = some st') :
    execRespIndexLoop (f + 1) prog pc retAddr st =
      execRespIndexLoop f prog nextPc retAddr st' := by
  simp only [execRespIndexLoop, hfind]
  cases ins with
  | ret => exact absurd rfl hnotRet
  | jcc cc tgt => exact absurd rfl (hnotJcc cc tgt)
  | _ => simp only [hstep]

private theorem execLoop_step_jcc {f : Nat} {prog : List DecodedRespIndexInstr}
    {pc nextPc tgt : Nat} {cc : CondCode} {retAddr : BitVec 64} {st : Avx2State} {taken : Bool}
    (hfind : findRespIndexInstr prog pc = some ⟨pc, nextPc, .jcc cc tgt⟩)
    (heval : evalCond cc st.flags = some taken) :
    execRespIndexLoop (f + 1) prog pc retAddr st =
      execRespIndexLoop f prog (if taken then tgt else nextPc) retAddr st := by
  simp only [execRespIndexLoop, hfind, heval]

private theorem execLoop_step_ret {f : Nat} {prog : List DecodedRespIndexInstr}
    {pc nextPc : Nat} {retAddr : BitVec 64} {st : Avx2State}
    (hfind : findRespIndexInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hnofault : st.fault = false) :
    execRespIndexLoop (f + 1) prog pc retAddr st = some {
      rax := st.rax, mem := st.mem,
      rbx := st.rbx, rbp := st.rbp,
      r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
      rsp := st.rsp + 8#64, retPc := retAddr,
      ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs } := by
  simp [execRespIndexLoop, hfind, hnofault]

/-! ### Reusable Epilogue, Inner Bit-Extract Loop, Main 64B Loop & Masked Tail Proofs -/

private theorem exec_done_vzu (p : RespIndexParams) {f : Nat} {retAddr : BitVec 64}
    {st : Avx2State} (hf : 2 ≤ f) (hnofault : st.fault = false) :
    execRespIndexLoop f (respIndexProgDecoded p) 0xBB retAddr st = some {
      rax := st.rax, mem := st.mem,
      rbx := st.rbx, rbp := st.rbp,
      r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
      rsp := st.rsp + 8#64, retPc := retAddr,
      ymms := fun r => clearUpper128 (st.ymms r),
      zmmHi := fun _ => 0#256,
      kregs := st.kregs } := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
  rw [execLoop_step_instr (nextPc := 0xBE) (ins := .vzeroupper) rfl
    (fun h => by cases h) (fun _ _ h => by cases h) rfl]
  exact execLoop_step_ret (nextPc := 0xBF) rfl hnofault

private theorem evalCond_le_logic64 (x : BitVec 64) (hx : x.toNat < 2 ^ 62) :
    evalCond .le (logicFlags64 x) = some (x == 0#64) := by
  simp only [evalCond, logicFlags64]
  have hsign : x.getLsbD 63 = false := by
    simp only [BitVec.getLsbD, nat_testBit_eq_mod2]
    have hdiv : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]; rfl
  have hsign' : x[63] = false := hsign
  simp [hsign']

private theorem evalCond_b_sub64 (a b : BitVec 64) :
    evalCond .b (subFlags64 a b) = some (BitVec.ult a b) := rfl

private theorem evalCond_e_sub64 (a b : BitVec 64) :
    evalCond .e (subFlags64 a b) = some (a == b) := by
  simp only [evalCond, subFlags64]
  have h : (a - b == 0#64) = (a == b) := by
    cases h1 : (a == b)
    · have hne : a ≠ b := fun heq => by rw [heq] at h1; simp at h1
      apply beq_false_of_ne; intro hsub
      apply hne
      have := congrArg (· + b) hsub
      simpa [BitVec.sub_add_cancel] using this
    · have heq : a = b := beq_iff_eq.mp h1
      subst heq; simp
  rw [h]

private theorem and_neg64_toNat (n : BitVec 64) (hn : n.toNat < 2 ^ 62) :
    (n &&& (-64#64)).toNat = (n.toNat / 64) * 64 := by
  have heq : n &&& (-64#64) = BitVec.ofNat 64 ((n.toNat / 64) * 64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases hi6 : i < 6
    · have hm : (-64#64 : BitVec 64).getLsbD i = false := by
        have : ∀ k : Fin 6, (-64#64 : BitVec 64).getLsbD k.val = false := by decide
        exact this ⟨i, hi6⟩
      rw [hm, Bool.and_false]
      symm
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, nat_testBit_eq_mod2]
      have hlt64 : (n.toNat / 64) * 64 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]
      have hdvd : 2 ^ (i + 1) ∣ 64 := by
        have : 64 = 2 ^ 6 := rfl
        rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨c, hc⟩
      have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
      have hmul : (n.toNat / 64) * 64 = 2 ^ i * (2 * ((n.toNat / 64) * c)) := by
        have hstep : (n.toNat / 64) * 64 = (n.toNat / 64) * (2 ^ (i + 1) * c) :=
          congrArg ((n.toNat / 64) * ·) hc
        rw [hstep, Nat.pow_succ]
        ac_rfl
      rw [hmul, Nat.mul_div_cancel_left _ hpow, Nat.mul_mod_right]; rfl
    · have hm : (-64#64 : BitVec 64).getLsbD i = true := by
        have : ∀ k : Fin 64, 6 ≤ k.val → (-64#64 : BitVec 64).getLsbD k.val = true := by decide
        exact this ⟨i, hi⟩ (by dsimp only; omega)
      rw [hm, Bool.and_true]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, nat_testBit_eq_mod2]
      have hlt64 : (n.toNat / 64) * 64 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]
      have hdvd : 64 ∣ 2 ^ i := by
        have : 64 = 2 ^ 6 := rfl
        rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨c, hc⟩
      have hdiv : ((n.toNat / 64) * 64) / 2 ^ i = n.toNat / 2 ^ i := by
        rw [hc, Nat.mul_comm 64 c]
        have hmul64 : ((n.toNat / 64) * 64) / (c * 64) = (n.toNat / 64) / c :=
          Nat.mul_div_mul_right (n.toNat / 64) c (by omega)
        rw [hmul64, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [hdiv]
  rw [heq]; simp only [BitVec.toNat_ofNat]; omega

/-- Generic inner bit-extract loop lemma, shared between BOTH the main 64B loop (`loopPc = 0x43`,
`nextPc = 0x5E`) and the masked tail (`loopPc = 0xA0`, `nextPc = 0xBB`)! -/
private theorem exec_inner_loop (p : RespIndexParams)
    (loopPc nextPc : Nat)
    (h_tz  : findRespIndexInstr (respIndexProgDecoded p) loopPc =
              some ⟨loopPc, loopPc + 5, .tzcnt64 .r11 .r10⟩)
    (h_add : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 5) =
              some ⟨loopPc + 5, loopPc + 8, .add64RR .r11 .r9⟩)
    (h_st  : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 8) =
              some ⟨loopPc + 8, loopPc + 12, .store64 ⟨some .rsi, some .rax, 8, 0#64⟩ .r11⟩)
    (h_inc : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 12) =
              some ⟨loopPc + 12, loopPc + 15, .inc64R .rax⟩)
    (h_cmp : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 15) =
              some ⟨loopPc + 15, loopPc + 18, .cmp64RR .rax .rcx⟩)
    (h_je  : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 18) =
              some ⟨loopPc + 18, loopPc + 20, .jcc .e 0xBB⟩)
    (h_bl  : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 20) =
              some ⟨loopPc + 20, loopPc + 25, .blsr64 .r10 .r10⟩)
    (h_jne : findRespIndexInstr (respIndexProgDecoded p) (loopPc + 25) =
              some ⟨loopPc + 25, nextPc, .jcc .ne loopPc⟩)
    {off cnt : Nat} {mask : BitVec 64} {maxOff : BitVec 64}
    (hmax : maxOff.toNat < 2 ^ 59) (_hoff : off + 64 < 2 ^ 64)
    (hcnt : cnt < maxOff.toNat) (hmask : mask ≠ 0#64)
    {f : Nat} {retAddr : BitVec 64} {st : Avx2State}
    (hf : 8 * (maskBitOffsets mask off).length ≤ f)
    (hrax : st.rax = BitVec.ofNat 64 cnt)
    (hrcx : st.rcx = maxOff)
    (hr9  : st.r9 = BitVec.ofNat 64 off)
    (hr10 : st.r10 = mask)
    (hwr  : st.writable = [(st.rsi, maxOff <<< 3#64)])
    (hnf  : st.fault = false) :
    let offs := maskBitOffsets mask off
    let remCap := maxOff.toNat - cnt
    if remCap ≤ offs.length then
      ∃ stEnd fRem,
        fRem ≥ f - 8 * remCap ∧
        execRespIndexLoop f (respIndexProgDecoded p) loopPc retAddr st =
          execRespIndexLoop fRem (respIndexProgDecoded p) 0xBB retAddr stEnd ∧
        stEnd.rax = maxOff ∧
        stEnd.mem = writeOffsetsU64Aux st.mem st.rsi cnt (offs.take remCap) ∧
        stEnd.fault = false ∧
        stEnd.rbx = st.rbx ∧ stEnd.rbp = st.rbp ∧
        stEnd.r12 = st.r12 ∧ stEnd.r13 = st.r13 ∧ stEnd.r14 = st.r14 ∧ stEnd.r15 = st.r15 ∧
        stEnd.rsp = st.rsp
    else
      ∃ stEnd fRem,
        fRem = f - 8 * offs.length ∧
        execRespIndexLoop f (respIndexProgDecoded p) loopPc retAddr st =
          execRespIndexLoop fRem (respIndexProgDecoded p) nextPc retAddr stEnd ∧
        stEnd.rax = BitVec.ofNat 64 (cnt + offs.length) ∧
        stEnd.rcx = st.rcx ∧ stEnd.rdx = st.rdx ∧ stEnd.rsi = st.rsi ∧ stEnd.rdi = st.rdi ∧
        stEnd.r8 = st.r8 ∧ stEnd.r9 = st.r9 ∧
        stEnd.ymms = st.ymms ∧ stEnd.zmmHi = st.zmmHi ∧ stEnd.kregs = st.kregs ∧
        stEnd.readable = st.readable ∧ stEnd.writable = st.writable ∧
        stEnd.mem = writeOffsetsU64Aux st.mem st.rsi cnt offs ∧
        stEnd.fault = false ∧
        stEnd.rbx = st.rbx ∧ stEnd.rbp = st.rbp ∧
        stEnd.r12 = st.r12 ∧ stEnd.r13 = st.r13 ∧ stEnd.r14 = st.r14 ∧ stEnd.r15 = st.r15 ∧
        stEnd.rsp = st.rsp := by
  -- Induct on `k = (maskBitOffsets mask off).length`
  generalize hk_eq : (maskBitOffsets mask off).length = k
  induction k generalizing cnt mask f st with
  | zero =>
      exfalso
      rw [maskBitOffsets_ne_zero hmask off] at hk_eq
      simp at hk_eq
  | succ k' ih =>
      have hdecomp := maskBitOffsets_ne_zero hmask off
      have hlen_tail : (maskBitOffsets (blsr64Val mask) off).length = k' := by
        rw [hdecomp, List.length_cons] at hk_eq; omega
      have htzlt := (tzcnt64Nat_ne_zero hmask).1
      -- Execute the first 6 instructions: tzcnt, add, store64, inc, cmp, je
      obtain ⟨f6, hf6⟩ : ∃ f6, f = f6 + 6 := ⟨f - 6, by omega⟩
      have haddr_eq :
          evalAvx2Addr
            { setGpr64 (setGpr64 st .r11 (tzcnt64Bv mask)) .r11 (tzcnt64Bv mask + BitVec.ofNat 64 off) with
              flags := addFlags64 (tzcnt64Bv mask) (BitVec.ofNat 64 off) }
            ⟨some .rsi, some .rax, 8, 0#64⟩ =
          st.rsi + BitVec.ofNat 64 (8 * cnt) := by
        simp only [evalAvx2Addr, getGpr64, setGpr64, hrax]
        have hm : BitVec.ofNat 64 cnt * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * cnt) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        rw [hm, BitVec.add_zero]
      have hval_eq : tzcnt64Bv mask + BitVec.ofNat 64 off = BitVec.ofNat 64 (off + tzcnt64Nat mask) := by
        apply BitVec.eq_of_toNat_eq
        simp only [tzcnt64Bv, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hspan_ok : inAnyRangeSpanB (st.rsi + BitVec.ofNat 64 (8 * cnt)) 8 st.writable = true := by
        rw [hwr]
        exact inAnySpan_head _ 8 (st.rsi, maxOff <<< 3#64) []
          (inSpan_single_range st.rsi (maxOff <<< 3#64) (8 * cnt) 8
            (by rw [shl3_toNat hmax]; omega)
            (by rw [shl3_toNat hmax]; omega))
      have hinc_eq : BitVec.ofNat 64 cnt + 1#64 = BitVec.ofNat 64 (cnt + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hcmp_eq : (BitVec.ofNat 64 (cnt + 1) == maxOff) = decide (cnt + 1 = maxOff.toNat) := by
        cases h : decide (cnt + 1 = maxOff.toNat)
        · have hne : cnt + 1 ≠ maxOff.toNat := of_decide_eq_false h
          apply beq_false_of_ne; intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this; omega
        · have heq : cnt + 1 = maxOff.toNat := of_decide_eq_true h
          apply beq_iff_eq.mpr
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]; omega
      -- Step through tzcnt, add, store64, inc, cmp, je!
      let st1 : Avx2State :=
        { setGpr64 st .r11 (tzcnt64Bv mask) with
          flags := { zf := some (tzcnt64Bv mask == 0#64), sf := none, of := none,
                     cf := some (mask == 0#64) } }
      let st2 : Avx2State :=
        { setGpr64 st1 .r11 (tzcnt64Bv mask + BitVec.ofNat 64 off) with
          flags := addFlags64 (tzcnt64Bv mask) (BitVec.ofNat 64 off) }
      let mem1 : Mem := writeU64 st.mem (st.rsi + BitVec.ofNat 64 (8 * cnt))
        (BitVec.ofNat 64 (off + tzcnt64Nat mask))
      let st3 : Avx2State := { st2 with mem := mem1, fault := false }
      let st4 : Avx2State :=
        { setGpr64 st3 .rax (BitVec.ofNat 64 (cnt + 1)) with
          flags := incFlags64 (BitVec.ofNat 64 cnt) st3.flags.cf }
      let st5 : Avx2State :=
        { st4 with flags := subFlags64 (BitVec.ofNat 64 (cnt + 1)) maxOff }
      have hsteps6 :
          execRespIndexLoop f (respIndexProgDecoded p) loopPc retAddr st =
          execRespIndexLoop f6 (respIndexProgDecoded p)
            (if decide (cnt + 1 = maxOff.toNat) then 0xBB else loopPc + 20) retAddr st5 := by
        rw [hf6]
        rw [execLoop_step_instr (st' := st1) h_tz (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, getGpr64, hr10, st1])]
        rw [execLoop_step_instr (st' := st2) h_add (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, getGpr64, st1, setGpr64, hr9, st2])]
        rw [execLoop_step_instr (st' := st3) h_st (fun h => by cases h) (fun _ _ h => by cases h)
          (by
            simp only [execRespIndexInstr, st2, st1, setGpr64, getGpr64]
            have hst_addr : evalAvx2Addr st2 ⟨some .rsi, some .rax, 8, 0#64⟩ =
                st.rsi + BitVec.ofNat 64 (8 * cnt) := by
              simpa [st2, st1, setGpr64] using haddr_eq
            change some { st2 with
              mem := writeU64Cond (inAnyRangeSpanB (evalAvx2Addr st2 ⟨some .rsi, some .rax, 8, 0#64⟩) 8 st.writable)
                st.mem (evalAvx2Addr st2 ⟨some .rsi, some .rax, 8, 0#64⟩) (tzcnt64Bv mask + BitVec.ofNat 64 off)
              fault := st.fault || !inAnyRangeSpanB (evalAvx2Addr st2 ⟨some .rsi, some .rax, 8, 0#64⟩) 8 st.writable } = some st3
            rw [hst_addr, hspan_ok, hval_eq, hnf]
            simp only [Bool.not_true, Bool.or_false, writeU64Cond, writeU8BvCond, writeU8Cond_true]
            rfl)]
        rw [execLoop_step_instr (st' := st4) h_inc (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st3, st2, st1, setGpr64, getGpr64, hrax, hinc_eq, st4])]
        rw [execLoop_step_instr (st' := st5) h_cmp (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st4, st3, st2, st1, setGpr64, getGpr64, hrcx, st5])]
        rw [execLoop_step_jcc (taken := decide (cnt + 1 = maxOff.toNat)) h_je
          (by simp only [st5, evalCond_e_sub64, hcmp_eq])]
      -- Case split: did `cnt + 1 == maxOff.toNat`?
      by_cases hhit : cnt + 1 = maxOff.toNat
      · have hrem1 : maxOff.toNat - cnt = 1 := by omega
        have hle_cap : maxOff.toNat - cnt ≤ (maskBitOffsets mask off).length := by omega
        simp only [hle_cap, ↓reduceIte]
        have hdecT : decide (cnt + 1 = maxOff.toNat) = true := decide_eq_true hhit
        simp only [hdecT, ↓reduceIte] at hsteps6
        refine ⟨st5, f6, by omega, hsteps6, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [st5, st4, setGpr64]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        · rw [hrem1, hdecomp]; simp [List.take, writeOffsetsU64Aux, st5, st4, st3, mem1]
      · -- Not yet at cap (`cnt + 1 < maxOff.toNat`). Execute `blsr` and `jne`!
        have hdecF : decide (cnt + 1 = maxOff.toNat) = false := decide_eq_false hhit
        simp only [hdecF, Bool.false_eq_true, ↓reduceIte] at hsteps6
        obtain ⟨f8, hf8⟩ : ∃ f8, f6 = f8 + 2 := ⟨f6 - 2, by omega⟩
        let nextMask := blsr64Val mask
        let st6 : Avx2State :=
          { setGpr64 st5 .r10 nextMask with
            flags := { zf := some (nextMask == 0#64), sf := some (nextMask.getLsbD 63),
                       of := some false, cf := some (mask == 0#64) } }
        have hsteps8 :
            execRespIndexLoop f (respIndexProgDecoded p) loopPc retAddr st =
            execRespIndexLoop f8 (respIndexProgDecoded p)
              (if !(nextMask == 0#64) then loopPc else nextPc) retAddr st6 := by
          rw [hsteps6, hf8]
          rw [execLoop_step_instr (st' := st6) h_bl (fun h => by cases h) (fun _ _ h => by cases h)
            (by simp only [execRespIndexInstr, st5, st4, st3, st2, st1, setGpr64, getGpr64, hr10, st6, nextMask])]
          rw [execLoop_step_jcc (taken := !(nextMask == 0#64)) h_jne (by simp only [evalCond, st6])]
        -- Case split: is `nextMask == 0#64`?
        by_cases hnm0 : nextMask = 0#64
        · have htail_nil : maskBitOffsets nextMask off = [] := by rw [hnm0]; exact maskBitOffsets_zero off
          have hoffs1 : maskBitOffsets mask off = [off + tzcnt64Nat mask] := by
            rw [hdecomp]; exact congrArg _ htail_nil
          have hnotcap : ¬(maxOff.toNat - cnt ≤ (maskBitOffsets mask off).length) := by
            rw [hoffs1]; simp; omega
          simp only [hnotcap, ↓reduceIte]
          have hbeq : (nextMask == 0#64) = true := beq_iff_eq.mpr hnm0
          simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsteps8
          refine ⟨st6, f8, by rw [hoffs1]; simp; omega, hsteps8, ?_,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · rw [hoffs1]; simp [st6, st5, st4, setGpr64]
          · rw [hoffs1]; simp [writeOffsetsU64Aux, st6, st5, st4, st3, mem1]
        · -- `nextMask ≠ 0#64`: recurse via `ih`!
          have hbeq : (nextMask == 0#64) = false := beq_false_of_ne hnm0
          simp only [hbeq, Bool.not_false, ↓reduceIte] at hsteps8
          have hlen_nm : (maskBitOffsets nextMask off).length = k' := hlen_tail
          have hrec := ih (cnt := cnt + 1) (mask := nextMask) (f := f8) (st := st6)
            (by omega) hnm0 (by rw [hlen_nm]; omega) rfl (by simp [st6, st5, st4, st3, st2, st1, setGpr64, hrcx])
            (by simp [st6, st5, st4, st3, st2, st1, setGpr64, hr9]) rfl
            (by simp [st6, st5, st4, st3, st2, st1, setGpr64, hwr]) rfl hlen_nm
          by_cases hcap : maxOff.toNat - cnt ≤ (maskBitOffsets mask off).length
          · have hcap' : maxOff.toNat - (cnt + 1) ≤ (maskBitOffsets nextMask off).length := by
              rw [hlen_nm]; omega
            simp only [hcap, ↓reduceIte]
            simp only [hcap', ↓reduceIte] at hrec
            rcases hrec with ⟨stEnd, fRem, hfRem, hexec, hraxE, hmemE, hnfE,
              hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
            refine ⟨stEnd, fRem, by omega, hsteps8.trans hexec, hraxE, ?_, hnfE,
              hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
            rw [hmemE, hdecomp]
            have htake : ((off + tzcnt64Nat mask) :: maskBitOffsets (blsr64Val mask) off).take (maxOff.toNat - cnt) =
                (off + tzcnt64Nat mask) :: (maskBitOffsets (blsr64Val mask) off).take (maxOff.toNat - (cnt + 1)) := by
              cases hrc : maxOff.toNat - cnt with
              | zero => omega
              | succ m =>
                  have hm : m = maxOff.toNat - (cnt + 1) := by omega
                  rw [List.take_succ_cons, hm]
            rw [htake]; rfl
          · have hcap' : ¬(maxOff.toNat - (cnt + 1) ≤ (maskBitOffsets nextMask off).length) := by
              rw [hlen_nm]; omega
            simp only [hcap, ↓reduceIte]
            simp only [hcap', ↓reduceIte] at hrec
            rcases hrec with ⟨stEnd, fRem, hfRem, hexec, hraxE, hrcxE, hrdxE, hrsiE, hrdiE,
              hr8E, hr9E, hymmE, hzmmE, hkE, hreadE, hwrE, hmemE, hnfE,
              hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
            refine ⟨stEnd, fRem, by rw [hlen_nm] at hfRem; omega, hsteps8.trans hexec, ?_,
              hrcxE, hrdxE, hrsiE, hrdiE, hr8E, hr9E, hymmE, hzmmE, hkE, hreadE, hwrE, ?_, hnfE,
              hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
            · rw [hraxE, hlen_nm, hk_eq]; congr 1; omega
            · rw [hmemE, hdecomp]; rfl

private theorem take_append_of_le {α : Type} {xs ys : List α} {k : Nat} (h : k ≤ xs.length) :
    (xs ++ ys).take k = xs.take k := by
  rw [List.take_append, show k - xs.length = 0 by omega, List.take_zero, List.append_nil]

private theorem take_append_of_gt {α : Type} {xs ys : List α} {k : Nat} (h : xs.length < k) :
    (xs ++ ys).take k = xs ++ ys.take (k - xs.length) := by
  rw [List.take_append, List.take_of_length_le (by omega)]

/-- Fault-suppressing opmask tail execution lemma (`0x67 -> 0xBB -> ret`): handles `rem = n - nAligned ∈ [0, 63]`! -/
private theorem exec_tail (p : RespIndexParams)
    {initMem : Mem} {input outBase n maxOff : BitVec 64}
    {f : Nat} {retAddr : BitVec 64} {st : Avx2State}
    (hn : n.toNat < 2 ^ 62) (hmax : maxOff.toNat < 2 ^ 59)
    (hwIn : noWrapB (input, n) = true)
    (hwOut : noWrapB (outBase, maxOff <<< 3#64) = true)
    (hdisj : rangesDisjointB (input, n) (outBase, maxOff <<< 3#64) = true)
    (hf : 530 ≤ f)
    (hrdi : st.rdi = input) (hrsi : st.rsi = outBase)
    (hrdx : st.rdx = n) (hrcx : st.rcx = maxOff)
    (hr9  : st.r9 = BitVec.ofNat 64 ((n.toNat / 64) * 64))
    (hz0  : getZmm st .ymm0 = avx512BroadcastB p.delim)
    (hread : st.readable = [(input, n)])
    (hwr   : st.writable = [(outBase, maxOff <<< 3#64)])
    (hnf   : st.fault = false)
    (hcnt  : (specIndexByteAux initMem input p.delim 0 ((n.toNat / 64) * 64)).length < maxOff.toNat)
    (hrax  : st.rax = BitVec.ofNat 64 (specIndexByteAux initMem input p.delim 0 ((n.toNat / 64) * 64)).length)
    (hmem  : st.mem = writeOffsetsU64Aux initMem outBase 0
                (specIndexByteAux initMem input p.delim 0 ((n.toNat / 64) * 64))) :
    ∃ post,
      execRespIndexLoop f (respIndexProgDecoded p) 0x67 retAddr st = some post ∧
      post.rax = BitVec.ofNat 64 (Nat.min (specIndexByte initMem input n.toNat p.delim).length maxOff.toNat) ∧
      post.mem = specRespIndexMem initMem input outBase n.toNat maxOff.toNat p.delim ∧
      post.rbx = st.rbx ∧ post.rbp = st.rbp ∧
      post.r12 = st.r12 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
      post.rsp = st.rsp + 8#64 ∧ post.retPc = retAddr := by
  let nAl := (n.toNat / 64) * 64
  let rem := n.toNat - nAl
  have hsplit : n.toNat = nAl + rem := by omega
  have hfull_eq : specIndexByte initMem input n.toNat p.delim =
      specIndexByteAux initMem input p.delim 0 nAl ++ specIndexByteAux initMem input p.delim nAl rem := by
    unfold specIndexByte
    rw [hsplit, specIndexByteAux_add, Nat.zero_add]
  let soFar := specIndexByteAux initMem input p.delim 0 nAl
  have hsub_eq : n - BitVec.ofNat 64 nAl = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨f3, hf3⟩ : ∃ f3, f = f3 + 3 := ⟨f - 3, by omega⟩
  let st1 : Avx2State := setGpr64 st .r8 n
  let st2 : Avx2State :=
    { setGpr64 st1 .r8 (BitVec.ofNat 64 rem) with flags := subFlags64 n (BitVec.ofNat 64 nAl) }
  have hsub_zero : (n - BitVec.ofNat 64 nAl == 0#64) = decide (rem = 0) := by
    rw [hsub_eq]
    cases h : decide (rem = 0)
    · have hne : rem ≠ 0 := of_decide_eq_false h
      apply beq_false_of_ne; intro heq
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
    · have heq : rem = 0 := of_decide_eq_true h
      rw [heq]; rfl
  have hpre3 :
      execRespIndexLoop f (respIndexProgDecoded p) 0x67 retAddr st =
      execRespIndexLoop f3 (respIndexProgDecoded p) (if decide (rem = 0) then 0xBB else 0x6F) retAddr st2 := by
    rw [hf3]
    rw [execLoop_step_instr (st' := st1) (nextPc := 0x6A) (ins := .mov64RR .r8 .rdx) rfl
      (fun h => by cases h) (fun _ _ h => by cases h)
      (by simp only [execRespIndexInstr, getGpr64, hrdx, st1])]
    rw [execLoop_step_instr (st' := st2) (nextPc := 0x6D) (ins := .sub64RR .r8 .r9) rfl
      (fun h => by cases h) (fun _ _ h => by cases h)
      (by
        simp only [execRespIndexInstr, st1, setGpr64, getGpr64, st2]
        rw [hr9]
        have hsub' : n - BitVec.ofNat 64 (n.toNat / 64 * 64) = BitVec.ofNat 64 rem := hsub_eq
        rw [hsub'])]
    rw [execLoop_step_jcc (taken := decide (rem = 0)) (nextPc := 0x6F) (tgt := 0xBB) (cc := .e) rfl
      (by simp only [evalCond, st2, subFlags64, hsub_zero])]
  by_cases hrem0 : rem = 0
  · have hdecT : decide (rem = 0) = true := decide_eq_true hrem0
    simp only [hdecT, ↓reduceIte] at hpre3
    rw [hpre3, exec_done_vzu p (st := st2) (by omega) hnf]
    refine ⟨_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hfull_eq, hrem0, specIndexByteAux_zero, List.append_nil]
      have hle : soFar.length ≤ maxOff.toNat := by
        have : soFar.length < maxOff.toNat := hcnt; omega
      have hmin : Nat.min soFar.length maxOff.toNat = soFar.length := Nat.min_eq_left hle
      change st.rax = BitVec.ofNat 64 (Nat.min soFar.length maxOff.toNat)
      rw [hmin, hrax]
    · unfold specRespIndexMem
      have hle : soFar.length ≤ maxOff.toNat := by
        have : soFar.length < maxOff.toNat := hcnt; omega
      rw [hfull_eq, hrem0, specIndexByteAux_zero, List.append_nil, List.take_of_length_le hle]
      exact hmem
  · have hrem1 : 1 ≤ rem := by omega
    have hrem64 : rem < 64 := by omega
    have hdecF : decide (rem = 0) = false := decide_eq_false hrem0
    simp only [hdecF, Bool.false_eq_true, ↓reduceIte] at hpre3
    obtain ⟨f13, hf13⟩ : ∃ f13, f3 = f13 + 10 := ⟨f3 - 10, by omega⟩
    let k2 : BitVec 64 := shrx64Val (-1#64) (BitVec.ofNat 64 (64 - rem))
    let zLoaded : Zmm := readU512Masked initMem (input + BitVec.ofNat 64 nAl) k2 true (getZmm st .ymm1)
    let k1 : BitVec 64 := avx512PcmpeqbK zLoaded (avx512BroadcastB p.delim) (some k2)
    have h64_sub : BitVec.zeroExtend 64 64#32 - BitVec.ofNat 64 rem = BitVec.ofNat 64 (64 - rem) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have haddr_tail : input + BitVec.ofNat 64 nAl * BitVec.ofNat 64 1 + 0#64 =
        input + BitVec.ofNat 64 nAl := by simp
    have hmask_ok : allMaskedLanesReadable (input + BitVec.ofNat 64 nAl) k2
        ([(input, n)] ++ [(outBase, maxOff <<< 3#64)]) = true :=
      allMaskedLanesReadable_tail input n nAl rem [(outBase, maxOff <<< 3#64)] hrem1 hrem64 (by omega) hn
    have hsoFar_le : soFar.length ≤ maxOff.toNat := by
      have : soFar.length < maxOff.toNat := hcnt; omega
    have hread_eq :
        readU512Masked st.mem (input + BitVec.ofNat 64 nAl) k2 true (getZmm st .ymm1) = zLoaded := by
      rw [hmem]
      exact readU512Masked_writeOffsetsU64Aux_eq initMem input outBase n maxOff soFar nAl rem
        (getZmm st .ymm1) hn hmax hwIn hwOut hdisj hsoFar_le hrem1 hrem64 (by omega)
    let st3 : Avx2State := { st2 with r10 := -1#64 }
    let st4 : Avx2State := { st3 with r11 := BitVec.zeroExtend 64 64#32 }
    let st5 : Avx2State :=
      { st4 with r11 := BitVec.ofNat 64 (64 - rem),
                 flags := subFlags64 (BitVec.zeroExtend 64 64#32) (BitVec.ofNat 64 rem) }
    let st6 : Avx2State := { st5 with r10 := k2 }
    let st7 : Avx2State := { st6 with kregs := fun r => if r == .k2 then k2 else st.kregs r }
    let st8 : Avx2State :=
      { st7 with ymms := fun r => if r == .ymm1 then BitVec.extractLsb' 0 256 zLoaded else st.ymms r,
                 zmmHi := fun r => if r == .ymm1 then BitVec.extractLsb' 256 256 zLoaded else st.zmmHi r }
    let st9 : Avx2State := { st8 with kregs := fun r => if r == .k1 then k1 else st7.kregs r }
    let st10 : Avx2State := { st9 with r10 := k1 }
    let st11 : Avx2State :=
      { st with r8 := BitVec.ofNat 64 rem, r10 := k1, r11 := BitVec.ofNat 64 (64 - rem),
                ymms := st8.ymms, zmmHi := st8.zmmHi, kregs := st9.kregs,
                flags := logicFlags64 (k1 &&& k1) }
    have hst8_z0 : getZmm st8 .ymm0 = avx512BroadcastB p.delim := by
      have hne : (YmmReg.ymm0 == YmmReg.ymm1) = false := rfl
      simpa [st8, getZmm, hne] using hz0
    have hst8_z1 : getZmm st8 .ymm1 = zLoaded := by
      simp only [st8, getZmm, beq_self_eq_true, ↓reduceIte, zmmOfHalves_extract]
    have hst8_k2 : getKreg st8 .k2 = k2 := by
      simp [st8, st7, getKreg]
    have hsteps10 :
        execRespIndexLoop f3 (respIndexProgDecoded p) 0x6F retAddr st2 =
        execRespIndexLoop f13 (respIndexProgDecoded p)
          (if (k1 == 0#64) then 0xBB else 0xA0) retAddr st11 := by
      rw [hf13]
      rw [execLoop_step_instr (st' := st3) (nextPc := 0x76) (ins := .mov64RI .r10 (-1#64)) rfl
        (fun h => by cases h) (fun _ _ h => by cases h) rfl]
      rw [execLoop_step_instr (st' := st4) (nextPc := 0x7C) (ins := .mov32RI .r11 64#32) rfl
        (fun h => by cases h) (fun _ _ h => by cases h) rfl]
      rw [execLoop_step_instr (st' := st5) (nextPc := 0x7F) (ins := .sub64RR .r11 .r8) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by simp only [execRespIndexInstr, st4, st3, st2, st1, setGpr64, getGpr64, h64_sub, st5])]
      rw [execLoop_step_instr (st' := st6) (nextPc := 0x84) (ins := .shrx64 .r10 .r10 .r11) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by simp only [execRespIndexInstr, st5, st4, st3, setGpr64, getGpr64, st6, k2])]
      rw [execLoop_step_instr (st' := st7) (nextPc := 0x89) (ins := .kmovqFromR64 .k2 .r10) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by simp only [execRespIndexInstr, st6, st5, st4, st3, st2, st1, setKreg, setGpr64, getGpr64, st7])]
      rw [execLoop_step_instr (st' := st8) (nextPc := 0x90)
        (ins := .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ (some .k2) true) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by
          have heval : evalAvx2Addr st7 ⟨some .rdi, some .r9, 1, 0#64⟩ = input + BitVec.ofNat 64 nAl := by
            simp only [evalAvx2Addr, st7, st6, st5, st4, st3, st2, st1, getGpr64, setGpr64, hrdi, hr9]
            exact haddr_tail
          have hk7 : getKreg st7 .k2 = k2 := by simp [st7, getKreg]
          have hallow : st7.readable ++ st7.writable = [(input, n)] ++ [(outBase, maxOff <<< 3#64)] := by
            simp only [st7, st6, st5, st4, st3, st2, st1, setGpr64, hread, hwr]
          simp only [execRespIndexInstr, heval, hk7, hallow, hmask_ok, ↓reduceIte]
          change some (setZmm st7 .ymm1 (readU512Masked st.mem (input + BitVec.ofNat 64 nAl) k2 true (getZmm st .ymm1))) = some st8
          rw [hread_eq]; rfl)]
      rw [execLoop_step_instr (st' := st9) (nextPc := 0x96)
        (ins := .evexVpcmpeqbK .k1 .ymm1 .ymm0 (some .k2)) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by
          simp only [execRespIndexInstr, Option.map, hst8_z1, hst8_z0, hst8_k2]
          rfl)]
      rw [execLoop_step_instr (st' := st10) (nextPc := 0x9B) (ins := .kmovqToR64 .r10 .k1) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by simp only [execRespIndexInstr, st9, getKreg, beq_self_eq_true, ↓reduceIte, setGpr64, st10])]
      rw [execLoop_step_instr (st' := st11) (nextPc := 0x9E) (ins := .test64RR .r10 .r10) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by simp only [execRespIndexInstr, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
          setGpr64, getGpr64, st11])]
      rw [execLoop_step_jcc (taken := k1 == 0#64) (nextPc := 0xA0) (tgt := 0xBB) (cc := .e) rfl
        (by simp only [evalCond, st11, logicFlags64, BitVec.and_self])]
    have htail_offs : maskBitOffsets k1 nAl = specIndexByteAux initMem input p.delim nAl rem :=
      maskBitOffsets_vpcmpeqb_tail initMem input nAl rem hrem1 hrem64 p.delim (getZmm st .ymm1)
    by_cases hk10 : k1 = 0#64
    · have hbeq : (k1 == 0#64) = true := beq_iff_eq.mpr hk10
      simp only [hbeq, ↓reduceIte] at hsteps10
      rw [hpre3, hsteps10, exec_done_vzu p (st := st11) (by omega) hnf]
      have htail_nil : specIndexByteAux initMem input p.delim nAl rem = [] := by
        rw [← htail_offs, hk10]; exact maskBitOffsets_zero nAl
      refine ⟨_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hfull_eq, htail_nil, List.append_nil]
        have hmin : Nat.min soFar.length maxOff.toNat = soFar.length := Nat.min_eq_left hsoFar_le
        change st.rax = BitVec.ofNat 64 (Nat.min soFar.length maxOff.toNat)
        rw [hmin, hrax]
      · unfold specRespIndexMem
        rw [hfull_eq, htail_nil, List.append_nil, List.take_of_length_le hsoFar_le]
        exact hmem
    · have hbeq : (k1 == 0#64) = false := beq_false_of_ne hk10
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsteps10
      have hlen_le64 : (maskBitOffsets k1 nAl).length ≤ 64 := maskBitOffsets_length_le k1 nAl
      have hinner := exec_inner_loop p 0xA0 0xBB rfl rfl rfl rfl rfl rfl rfl rfl
        hmax (by omega : nAl + 64 < 2 ^ 64) hcnt hk10
        (f := f13) (retAddr := retAddr) (st := st11)
        (by omega) hrax hrcx hr9 rfl (by simp only [st11, hrsi, hwr]) hnf
      dsimp only at hinner
      by_cases hcap : maxOff.toNat - (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)).length ≤
          (maskBitOffsets k1 nAl).length
      · simp only [hcap, ↓reduceIte] at hinner
        rcases hinner with ⟨stEnd, fRem, hfRem, hexec, hraxE, hmemE, hnfE,
          hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
        have hfRem2 : 2 ≤ fRem := by omega
        rw [hpre3, hsteps10, hexec, exec_done_vzu p hfRem2 hnfE]
        refine ⟨_, rfl, ?_, ?_, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, by rw [hrspE], rfl⟩
        · rw [hraxE, hfull_eq, ← htail_offs, List.length_append]
          have hge : maxOff.toNat ≤ soFar.length + (maskBitOffsets k1 nAl).length := by
            change maxOff.toNat ≤ (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)).length + _; omega
          have hmin : Nat.min (soFar.length + (maskBitOffsets k1 nAl).length) maxOff.toNat = maxOff.toNat :=
            Nat.min_eq_right hge
          change maxOff = BitVec.ofNat 64 (Nat.min (soFar.length + (maskBitOffsets k1 nAl).length) maxOff.toNat)
          rw [hmin]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        · unfold specRespIndexMem
          rw [hmemE, hfull_eq, ← htail_offs, take_append_of_gt hcnt, writeOffsetsU64Aux_append]
          change writeOffsetsU64Aux st.mem st.rsi soFar.length _ = _
          rw [hmem, hrsi, Nat.zero_add]
      · simp only [hcap, ↓reduceIte] at hinner
        rcases hinner with ⟨stEnd, fRem, hfRem, hexec, hraxE, _, _, _, _, _, _, _, _, _, _, _,
          hmemE, hnfE, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
        have hfRem2 : 2 ≤ fRem := by omega
        rw [hpre3, hsteps10, hexec, exec_done_vzu p hfRem2 hnfE]
        refine ⟨_, rfl, ?_, ?_, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, by rw [hrspE], rfl⟩
        · rw [hraxE, hfull_eq, ← htail_offs, List.length_append]
          have hle : soFar.length + (maskBitOffsets k1 nAl).length ≤ maxOff.toNat := by
            change (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)).length + _ ≤ _; omega
          have hmin : Nat.min (soFar.length + (maskBitOffsets k1 nAl).length) maxOff.toNat =
              soFar.length + (maskBitOffsets k1 nAl).length := Nat.min_eq_left hle
          change BitVec.ofNat 64 _ = BitVec.ofNat 64 (Nat.min (soFar.length + (maskBitOffsets k1 nAl).length) maxOff.toNat)
          rw [hmin]
        · unfold specRespIndexMem
          have hleAll : (soFar ++ maskBitOffsets k1 nAl).length ≤ maxOff.toNat := by
            rw [List.length_append]
            change (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)).length + _ ≤ _; omega
          rw [hmemE, hfull_eq, ← htail_offs, List.take_of_length_le hleAll,
            writeOffsetsU64Aux_append]
          change writeOffsetsU64Aux st.mem st.rsi soFar.length _ = _
          rw [hmem, hrsi, Nat.zero_add]

/-- Main 64-byte/iteration AVX-512BW loop execution lemma (`0x2C -> 0x67` or early exit `0xBB`),
proved by induction on remaining 64-byte chunks `q`. -/
private theorem exec_main_loop (p : RespIndexParams)
    {initMem : Mem} {input outBase n maxOff : BitVec 64}
    (hn : n.toNat < 2 ^ 62) (hmax : maxOff.toNat < 2 ^ 59)
    (hwIn : noWrapB (input, n) = true)
    (hwOut : noWrapB (outBase, maxOff <<< 3#64) = true)
    (hdisj : rangesDisjointB (input, n) (outBase, maxOff <<< 3#64) = true)
    (q : Nat) :
    ∀ {off f : Nat} {retAddr : BitVec 64} {st : Avx2State},
      1 ≤ q →
      off + 64 * q = (n.toNat / 64) * 64 →
      530 + 600 * q ≤ f →
      st.rdi = input → st.rsi = outBase → st.rdx = n → st.rcx = maxOff →
      st.r8 = BitVec.ofNat 64 ((n.toNat / 64) * 64) →
      st.r9 = BitVec.ofNat 64 off →
      getZmm st .ymm0 = avx512BroadcastB p.delim →
      st.readable = [(input, n)] →
      st.writable = [(outBase, maxOff <<< 3#64)] →
      st.fault = false →
      (specIndexByteAux initMem input p.delim 0 off).length < maxOff.toNat →
      st.rax = BitVec.ofNat 64 (specIndexByteAux initMem input p.delim 0 off).length →
      st.mem = writeOffsetsU64Aux initMem outBase 0 (specIndexByteAux initMem input p.delim 0 off) →
      ∃ post,
        execRespIndexLoop f (respIndexProgDecoded p) 0x2C retAddr st = some post ∧
        post.rax = BitVec.ofNat 64 (Nat.min (specIndexByte initMem input n.toNat p.delim).length maxOff.toNat) ∧
        post.mem = specRespIndexMem initMem input outBase n.toNat maxOff.toNat p.delim ∧
        post.rbx = st.rbx ∧ post.rbp = st.rbp ∧
        post.r12 = st.r12 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
        post.rsp = st.rsp + 8#64 ∧ post.retPc = retAddr := by
  induction q with
  | zero => intro _ _ _ _ h1; omega
  | succ q' ih =>
      intro off f retAddr st _ hsum hf hrdi hrsi hrdx hrcx hr8 hr9 hz0 hread hwr hnf hcnt hrax hmem
      let nAl := (n.toNat / 64) * 64
      let soFar := specIndexByteAux initMem input p.delim 0 off
      let chunk := specIndexByteAux initMem input p.delim off 64
      have hfull_off : specIndexByte initMem input n.toNat p.delim =
          soFar ++ chunk ++ specIndexByteAux initMem input p.delim (off + 64) (n.toNat - (off + 64)) := by
        unfold specIndexByte
        have h1 : specIndexByteAux initMem input p.delim 0 n.toNat =
            specIndexByteAux initMem input p.delim 0 ((off + 64) + (n.toNat - (off + 64))) := by
          congr 1; omega
        rw [h1, specIndexByteAux_add initMem input p.delim 0 (off + 64) (n.toNat - (off + 64)),
            Nat.zero_add, specIndexByteAux_add initMem input p.delim 0 off 64, Nat.zero_add]
      have hspan64 : inAnyRangeSpanB (input + BitVec.ofNat 64 off) 64
          ([(input, n)] ++ [(outBase, maxOff <<< 3#64)]) = true :=
        inAnySpan_head _ 64 (input, n) [(outBase, maxOff <<< 3#64)]
          (inSpan_single_range input n off 64 (by omega) (by omega))
      have haddr_eq : input + BitVec.ofNat 64 off * BitVec.ofNat 64 1 + 0#64 =
          input + BitVec.ofNat 64 off := by simp
      let zLoaded : Zmm := readU512 initMem (input + BitVec.ofNat 64 off)
      let k1 : BitVec 64 := avx512PcmpeqbK zLoaded (avx512BroadcastB p.delim) none
      have hsoFar_le : soFar.length ≤ maxOff.toNat := by
        have : soFar.length < maxOff.toNat := hcnt; omega
      have hread_eq : readU512 st.mem (input + BitVec.ofNat 64 off) = zLoaded := by
        rw [hmem]
        exact readU512_writeOffsetsU64Aux_eq initMem input outBase n maxOff soFar off
          hn hmax hwIn hwOut hdisj hsoFar_le (by omega)
      have hchunk_eq : maskBitOffsets k1 off = chunk :=
        maskBitOffsets_vpcmpeqb_full initMem input off p.delim
      -- Step 5 instructions: `vmovdqu8`, `vpcmpeqb`, `kmovq`, `test`, `je 0x5E`
      obtain ⟨f5, hf5⟩ : ∃ f5, f = f5 + 5 := ⟨f - 5, by omega⟩
      let st1 : Avx2State :=
        { st with ymms := fun r => if r == .ymm1 then BitVec.extractLsb' 0 256 zLoaded else st.ymms r,
                  zmmHi := fun r => if r == .ymm1 then BitVec.extractLsb' 256 256 zLoaded else st.zmmHi r }
      let st2 : Avx2State := { st1 with kregs := fun r => if r == .k1 then k1 else st.kregs r }
      let st3 : Avx2State := { st2 with r10 := k1 }
      let st4 : Avx2State :=
        { st with r10 := k1, ymms := st1.ymms, zmmHi := st1.zmmHi, kregs := st2.kregs,
                  flags := logicFlags64 (k1 &&& k1) }
      have hst1_z0 : getZmm st1 .ymm0 = avx512BroadcastB p.delim := by
        have hne : (YmmReg.ymm0 == YmmReg.ymm1) = false := rfl
        simpa [st1, getZmm, hne] using hz0
      have hst1_z1 : getZmm st1 .ymm1 = zLoaded := by
        simp only [st1, getZmm, beq_self_eq_true, ↓reduceIte, zmmOfHalves_extract]
      have hsteps5 :
          execRespIndexLoop f (respIndexProgDecoded p) 0x2C retAddr st =
          execRespIndexLoop f5 (respIndexProgDecoded p)
            (if (k1 == 0#64) then 0x5E else 0x43) retAddr st4 := by
        rw [hf5]
        rw [execLoop_step_instr (st' := st1) (nextPc := 0x33)
          (ins := .evexVmovdqu8Load .ymm1 ⟨some .rdi, some .r9, 1, 0#64⟩ none false) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by
            simp only [execRespIndexInstr, evalAvx2Addr, getGpr64, hrdi, hr9, hread, hwr,
              haddr_eq, hspan64, ↓reduceIte]
            change some (setZmm st .ymm1 (readU512 st.mem (input + BitVec.ofNat 64 off))) = some st1
            rw [hread_eq]; rfl)]
        rw [execLoop_step_instr (st' := st2) (nextPc := 0x39)
          (ins := .evexVpcmpeqbK .k1 .ymm1 .ymm0 none) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, Option.map, hst1_z1, hst1_z0]; rfl)]
        rw [execLoop_step_instr (st' := st3) (nextPc := 0x3E) (ins := .kmovqToR64 .r10 .k1) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st2, getKreg, beq_self_eq_true, ↓reduceIte, setGpr64, st3])]
        rw [execLoop_step_instr (st' := st4) (nextPc := 0x41) (ins := .test64RR .r10 .r10) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st3, st2, st1, getGpr64, st4])]
        rw [execLoop_step_jcc (taken := k1 == 0#64) (nextPc := 0x43) (tgt := 0x5E) (cc := .e) rfl
          (by simp only [evalCond, st4, logicFlags64, BitVec.and_self])]
      -- Helper to continue from `0x5E` (`add r9, 64; cmp r9, r8; jb 0x2C` -> next chunk or `exec_tail`)!
      have hcont5e : ∀ (stA : Avx2State) (fA : Nat),
          530 + 600 * q' + 3 ≤ fA →
          stA.rdi = input → stA.rsi = outBase → stA.rdx = n → stA.rcx = maxOff →
          stA.r8 = BitVec.ofNat 64 nAl →
          stA.r9 = BitVec.ofNat 64 off →
          getZmm stA .ymm0 = avx512BroadcastB p.delim →
          stA.readable = [(input, n)] →
          stA.writable = [(outBase, maxOff <<< 3#64)] →
          stA.fault = false →
          (soFar ++ chunk).length < maxOff.toNat →
          stA.rax = BitVec.ofNat 64 (soFar ++ chunk).length →
          stA.mem = writeOffsetsU64Aux initMem outBase 0 (soFar ++ chunk) →
          stA.rbx = st.rbx → stA.rbp = st.rbp →
          stA.r12 = st.r12 → stA.r13 = st.r13 → stA.r14 = st.r14 → stA.r15 = st.r15 →
          stA.rsp = st.rsp →
          ∃ post,
            execRespIndexLoop fA (respIndexProgDecoded p) 0x5E retAddr stA = some post ∧
            post.rax = BitVec.ofNat 64 (Nat.min (specIndexByte initMem input n.toNat p.delim).length maxOff.toNat) ∧
            post.mem = specRespIndexMem initMem input outBase n.toNat maxOff.toNat p.delim ∧
            post.rbx = st.rbx ∧ post.rbp = st.rbp ∧
            post.r12 = st.r12 ∧ post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
            post.rsp = st.rsp + 8#64 ∧ post.retPc = retAddr := by
        intro stA fA hfA hrdiA hrsiA hrdxA hrcxA hr8A hr9A hz0A hreadA hwrA hnfA hcntA hraxA hmemA
          hrbxA hrbpA hr12A hr13A hr14A hr15A hrspA
        obtain ⟨fA3, hfA3⟩ : ∃ fA3, fA = fA3 + 3 := ⟨fA - 3, by omega⟩
        have hadd64 : BitVec.ofNat 64 off + 64#64 = BitVec.ofNat 64 (off + 64) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hult : BitVec.ult (BitVec.ofNat 64 (off + 64)) (BitVec.ofNat 64 nAl) = decide (0 < q') := by
          simp only [BitVec.ult, BitVec.toNat_ofNat]
          have h1 : (off + 64) % 2 ^ 64 = off + 64 := Nat.mod_eq_of_lt (by omega)
          have h2 : nAl % 2 ^ 64 = nAl := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2]
          by_cases hq0 : 0 < q'
          · simp [hq0, show off + 64 < nAl by omega]
          · simp [hq0, show ¬(off + 64 < nAl) by omega]
        let stB1 : Avx2State :=
          { stA with r9 := BitVec.ofNat 64 (off + 64), flags := addFlags64 (BitVec.ofNat 64 off) 64#64 }
        let stB2 : Avx2State :=
          { stA with r9 := BitVec.ofNat 64 (off + 64), flags := subFlags64 (BitVec.ofNat 64 (off + 64)) (BitVec.ofNat 64 nAl) }
        have hstep3 :
            execRespIndexLoop fA (respIndexProgDecoded p) 0x5E retAddr stA =
            execRespIndexLoop fA3 (respIndexProgDecoded p)
              (if decide (0 < q') then 0x2C else 0x67) retAddr stB2 := by
          rw [hfA3]
          rw [execLoop_step_instr (st' := stB1) (nextPc := 0x62) (ins := .add64RI .r9 64#64) rfl
            (fun h => by cases h) (fun _ _ h => by cases h)
            (by simp only [execRespIndexInstr, setGpr64, getGpr64, hr9A, hadd64, stB1])]
          rw [execLoop_step_instr (st' := stB2) (nextPc := 0x65) (ins := .cmp64RR .r9 .r8) rfl
            (fun h => by cases h) (fun _ _ h => by cases h)
            (by simp only [execRespIndexInstr, stB1, getGpr64, hr8A, stB2])]
          rw [execLoop_step_jcc (taken := decide (0 < q')) (nextPc := 0x67) (tgt := 0x2C) (cc := .b) rfl
            (by simp only [stB2, evalCond_b_sub64, hult])]
        have hsoFar_next : soFar ++ chunk = specIndexByteAux initMem input p.delim 0 (off + 64) := by
          rw [specIndexByteAux_add, Nat.zero_add]
        rw [hsoFar_next] at hcntA hraxA hmemA
        by_cases hq0 : 0 < q'
        · have hdecT : decide (0 < q') = true := decide_eq_true hq0
          simp only [hdecT, ↓reduceIte] at hstep3
          rw [hstep3]
          have hrec := ih (off := off + 64) (f := fA3) (retAddr := retAddr) (st := stB2)
            hq0 (by omega) (by omega) hrdiA hrsiA hrdxA hrcxA hr8A rfl hz0A hreadA hwrA hnfA
            hcntA hraxA hmemA
          rcases hrec with ⟨post, hexec, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
          have hrspB : stB2.rsp = st.rsp := hrspA
          exact ⟨post, hexec, h1, h2, h3.trans hrbxA, h4.trans hrbpA, h5.trans hr12A,
            h6.trans hr13A, h7.trans hr14A, h8.trans hr15A, by rw [h9, hrspB], h10⟩
        · have hoff_eq : off + 64 = n.toNat / 64 * 64 := by omega
          have hdecF : decide (0 < q') = false := decide_eq_false hq0
          simp only [hdecF, Bool.false_eq_true, ↓reduceIte] at hstep3
          rw [hstep3]
          have hr9B : stB2.r9 = BitVec.ofNat 64 (n.toNat / 64 * 64) := by
            change BitVec.ofNat 64 (off + 64) = _; rw [hoff_eq]
          have hcntB : (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)).length < maxOff.toNat := by
            rw [← hoff_eq]; exact hcntA
          have hraxB : stB2.rax = BitVec.ofNat 64 (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)).length := by
            rw [← hoff_eq]; exact hraxA
          have hmemB : stB2.mem = writeOffsetsU64Aux initMem outBase 0 (specIndexByteAux initMem input p.delim 0 (n.toNat / 64 * 64)) := by
            rw [← hoff_eq]; exact hmemA
          have hrdiB : stB2.rdi = input := hrdiA
          have hrsiB : stB2.rsi = outBase := hrsiA
          have hrdxB : stB2.rdx = n := hrdxA
          have hrcxB : stB2.rcx = maxOff := hrcxA
          have hz0B : getZmm stB2 .ymm0 = avx512BroadcastB p.delim := hz0A
          have hreadB : stB2.readable = [(input, n)] := hreadA
          have hwrB : stB2.writable = [(outBase, maxOff <<< 3#64)] := hwrA
          have hnfB : stB2.fault = false := hnfA
          have hfTail : 530 ≤ fA3 :=
            Nat.le_of_add_le_add_right (b := 3) (by
              rw [← hfA3]
              exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right 530 (600 * q')) 3) hfA)
          have htail := exec_tail p (initMem := initMem) hn hmax hwIn hwOut hdisj (f := fA3) (retAddr := retAddr) (st := stB2)
            hfTail hrdiB hrsiB hrdxB hrcxB hr9B hz0B hreadB hwrB hnfB hcntB hraxB hmemB
          rcases htail with ⟨post, hexec, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
          have hrspB : stB2.rsp = st.rsp := hrspA
          exact ⟨post, hexec, h1, h2, h3.trans hrbxA, h4.trans hrbpA, h5.trans hr12A,
            h6.trans hr13A, h7.trans hr14A, h8.trans hr15A, by rw [h9, hrspB], h10⟩
      -- Now branch on whether `k1 = 0#64`!
      by_cases hk10 : k1 = 0#64
      · have hbeq : (k1 == 0#64) = true := beq_iff_eq.mpr hk10
        simp only [hbeq, ↓reduceIte] at hsteps5
        have hchunk_nil : chunk = [] := by rw [← hchunk_eq, hk10]; exact maskBitOffsets_zero off
        rw [hsteps5]
        exact hcont5e st4 f5 (by omega) hrdi hrsi hrdx hrcx hr8 hr9 hst1_z0 hread hwr hnf
          (by rw [hchunk_nil, List.append_nil]; exact hcnt)
          (by rw [hchunk_nil, List.append_nil]; exact hrax)
          (by rw [hchunk_nil, List.append_nil]; exact hmem)
          rfl rfl rfl rfl rfl rfl rfl
      · have hbeq : (k1 == 0#64) = false := beq_false_of_ne hk10
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsteps5
        have hlen_le64 : (maskBitOffsets k1 off).length ≤ 64 := maskBitOffsets_length_le k1 off
        have hinner := exec_inner_loop p 0x43 0x5E rfl rfl rfl rfl rfl rfl rfl rfl
          hmax (by omega : off + 64 < 2 ^ 64) hcnt hk10
          (f := f5) (retAddr := retAddr) (st := st4)
          (by omega) hrax hrcx hr9 rfl (by simp only [st4, hrsi, hwr]) hnf
        dsimp only at hinner
        by_cases hcap : maxOff.toNat - (specIndexByteAux initMem input p.delim 0 off).length ≤
            (maskBitOffsets k1 off).length
        · simp only [hcap, ↓reduceIte] at hinner
          rcases hinner with ⟨stEnd, fRem, hfRem, hexec, hraxE, hmemE, hnfE,
            hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
          have hfRem2 : 2 ≤ fRem := by omega
          rw [hsteps5, hexec, exec_done_vzu p hfRem2 hnfE]
          refine ⟨_, rfl, ?_, ?_, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, by rw [hrspE], rfl⟩
          · rw [hraxE, hfull_off, List.length_append, List.length_append, ← hchunk_eq]
            have hge : maxOff.toNat ≤ soFar.length + (maskBitOffsets k1 off).length +
                (specIndexByteAux initMem input p.delim (off + 64) (n.toNat - (off + 64))).length := by
              change maxOff.toNat ≤ (specIndexByteAux initMem input p.delim 0 off).length + _ + _; omega
            have hmin : Nat.min (soFar.length + (maskBitOffsets k1 off).length +
                (specIndexByteAux initMem input p.delim (off + 64) (n.toNat - (off + 64))).length) maxOff.toNat =
                maxOff.toNat := Nat.min_eq_right hge
            change maxOff = BitVec.ofNat 64 (Nat.min (soFar.length + (maskBitOffsets k1 off).length + _) maxOff.toNat)
            rw [hmin]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
          · unfold specRespIndexMem
            have hle1 : maxOff.toNat ≤ (soFar ++ chunk).length := by
              rw [List.length_append, ← hchunk_eq]
              change maxOff.toNat ≤ (specIndexByteAux initMem input p.delim 0 off).length + _; omega
            rw [hmemE, hfull_off, take_append_of_le hle1,
              take_append_of_gt hcnt, writeOffsetsU64Aux_append, ← hchunk_eq]
            change writeOffsetsU64Aux st.mem st.rsi soFar.length _ = _
            rw [hmem, hrsi, Nat.zero_add]
        · simp only [hcap, ↓reduceIte] at hinner
          rcases hinner with ⟨stEnd, fRem, hfRem, hexec, hraxE, hrcxE, hrdxE, hrsiE, hrdiE,
            hr8E, hr9E, hymmE, hzmmE, _, hreadE, hwrE, hmemE, hnfE,
            hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
          rw [hsteps5, hexec]
          have hz0E : getZmm stEnd .ymm0 = avx512BroadcastB p.delim := by
            unfold getZmm; rw [hymmE, hzmmE]; exact hst1_z0
          have hltCap : (soFar ++ chunk).length < maxOff.toNat := by
            rw [List.length_append, ← hchunk_eq]
            change (specIndexByteAux initMem input p.delim 0 off).length + _ < _; omega
          exact hcont5e stEnd fRem (by omega)
            (hrdiE.trans hrdi) (hrsiE.trans hrsi) (hrdxE.trans hrdx) (hrcxE.trans hrcx)
            (hr8E.trans hr8) (hr9E.trans hr9) hz0E (hreadE.trans hread) (hwrE.trans hwr) hnfE
            hltCap
            (by rw [hraxE, List.length_append, ← hchunk_eq])
            (by
              rw [hmemE, writeOffsetsU64Aux_append, ← hchunk_eq]
              change writeOffsetsU64Aux st.mem st.rsi soFar.length _ = _
              rw [hmem, hrsi, Nat.zero_add])
            hrbxE hrbpE hr12E hr13E hr14E hr15E hrspE

/-- Master unbounded `∀ n < 2^62, ∀ max_offsets < 2^59` execution correctness theorem for
`buildRespIndexBytes p` (for ANY delimiter byte `p.delim`)! -/
theorem resp_index_avx512_exec_correct (p : RespIndexParams)
    (init : MemAbiInitState) (zmmInit : YmmReg → Zmm) (kInit : KReg → BitVec 64)
    (n maxOff : BitVec 64) (hpre : respIndexPrecond init n maxOff) :
    ∃ post,
      execRespIndexAbi (buildRespIndexBytes p) [(init.rsi, maxOff <<< 3#64)]
        (respIndexLinearFuel n.toNat)
        { base := init,
          ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r),
          zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r),
          kInit := kInit } = some post ∧
      post.rax = BitVec.ofNat 64 (Nat.min (specIndexByte init.mem0 init.rdi n.toNat p.delim).length maxOff.toNat) ∧
      post.mem = specRespIndexMem init.mem0 init.rdi init.rsi n.toNat maxOff.toNat p.delim ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, maxOff <<< 3#64)] ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr := by
  rcases hpre with ⟨hrdx, hrcx, hn, hmax, hread, hwIn, hwOut, hdisj⟩
  rw [execRespIndexAbi_of_decode (decodeRespIndexProgram_buildRespIndexBytes p)]
  let abiInit : Avx2AbiInitState :=
    { base := init,
      ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r),
      zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r),
      kInit := kInit }
  let st0 := initAvx2StateFromAbi [(init.rsi, maxOff <<< 3#64)] abiInit
  -- Step 1..3: `xor eax, eax; test rdx, rdx; jle 0xBE`
  let f0 := respIndexLinearFuel n.toNat
  obtain ⟨f3, hf3⟩ : ∃ f3, f0 = f3 + 3 := ⟨f0 - 3, by simp [f0, respIndexLinearFuel]; omega⟩
  have hxor_eax : getGpr32 st0 .rax ^^^ getGpr32 st0 .rax = 0#32 := BitVec.xor_self
  let st1 : Avx2State := { st0 with rax := 0#64, flags := logicFlags32 0#32 }
  let st2 : Avx2State := { st0 with rax := 0#64, flags := logicFlags64 (n &&& n) }
  have hstep3' :
      execRespIndexLoop f0 (respIndexProgDecoded p) 0 init.retAddr st0 =
      execRespIndexLoop f3 (respIndexProgDecoded p) (if (n == 0#64) then 0xBE else 0x0B) init.retAddr st2 := by
    rw [hf3]
    rw [execLoop_step_instr (st' := st1) (nextPc := 0x02) (ins := .xor32RR .rax .rax) rfl
      (fun h => by cases h) (fun _ _ h => by cases h)
      (by simp only [execRespIndexInstr, hxor_eax, setGpr32, setGpr64, st1]; rfl)]
    rw [execLoop_step_instr (st' := st2) (nextPc := 0x05) (ins := .test64RR .rdx .rdx) rfl
      (fun h => by cases h) (fun _ _ h => by cases h)
      (by simp only [execRespIndexInstr, st1, st0, initAvx2StateFromAbi, abiInit, getGpr64, hrdx, st2])]
    rw [execLoop_step_jcc (taken := n == 0#64) (nextPc := 0x0B) (tgt := 0xBE) (cc := .le) rfl
      (by simp only [st2, BitVec.and_self, evalCond_le_logic64 n hn])]
  by_cases hn0 : n = 0#64
  · have hbeq : (n == 0#64) = true := beq_iff_eq.mpr hn0
    simp only [hbeq, ↓reduceIte] at hstep3'
    obtain ⟨f3', hf3'⟩ : ∃ f3', f3 = f3' + 1 := ⟨f3 - 1, by simp [f0, respIndexLinearFuel] at hf3; omega⟩
    rw [show respIndexLinearFuel n.toNat = f0 from rfl, hstep3', hf3',
      execLoop_step_ret (nextPc := 0xBF) rfl rfl]
    refine ⟨_, rfl, ?_, ?_, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hn0]; simp [specIndexByte, specIndexByteAux, st2]
    · unfold specRespIndexMem; rw [hn0]; simp [specIndexByte, specIndexByteAux, writeOffsetsU64Aux,
        st2, st0, initAvx2StateFromAbi, abiInit]
  · have hbeq : (n == 0#64) = false := beq_false_of_ne hn0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep3'
    -- Step 4..5: `test rcx, rcx; jle 0xBE`
    obtain ⟨f5, hf5⟩ : ∃ f5, f3 = f5 + 2 := ⟨f3 - 2, by simp [f0, respIndexLinearFuel] at hf3; omega⟩
    let st3 : Avx2State := { st0 with rax := 0#64, flags := logicFlags64 (maxOff &&& maxOff) }
    have hstep5 :
        execRespIndexLoop f3 (respIndexProgDecoded p) 0x0B init.retAddr st2 =
        execRespIndexLoop f5 (respIndexProgDecoded p) (if (maxOff == 0#64) then 0xBE else 0x14) init.retAddr st3 := by
      rw [hf5]
      rw [execLoop_step_instr (st' := st3) (nextPc := 0x0E) (ins := .test64RR .rcx .rcx) rfl
        (fun h => by cases h) (fun _ _ h => by cases h)
        (by simp only [execRespIndexInstr, st2, st0, initAvx2StateFromAbi, abiInit, getGpr64, hrcx, st3])]
      rw [execLoop_step_jcc (taken := maxOff == 0#64) (nextPc := 0x14) (tgt := 0xBE) (cc := .le) rfl
        (by simp only [st3, BitVec.and_self, evalCond_le_logic64 maxOff (by omega)])]
    by_cases hm0 : maxOff = 0#64
    · have hbeqm : (maxOff == 0#64) = true := beq_iff_eq.mpr hm0
      simp only [hbeqm, ↓reduceIte] at hstep5
      obtain ⟨f5', hf5'⟩ : ∃ f5', f5 = f5' + 1 := ⟨f5 - 1, by simp [f0, respIndexLinearFuel] at hf3; omega⟩
      rw [show respIndexLinearFuel n.toNat = f0 from rfl, hstep3', hstep5, hf5',
        execLoop_step_ret (nextPc := 0xBF) rfl rfl]
      refine ⟨_, rfl, ?_, ?_, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hm0]; simp [st3]
      · unfold specRespIndexMem; rw [hm0]; simp [writeOffsetsU64Aux, st3, st0, initAvx2StateFromAbi, abiInit]
    · have hbeqm : (maxOff == 0#64) = false := beq_false_of_ne hm0
      simp only [hbeqm, Bool.false_eq_true, ↓reduceIte] at hstep5
      have hmax_pos : 0 < maxOff.toNat := by
        cases h : maxOff.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hm0
        | succ _ => omega
      -- Step 6..11: `mov r8d, delim; vpbroadcastb zmm0, r8d; xor r9d, r9d; mov r8, rdx; and r8, -64; jz 0x67`
      obtain ⟨f11, hf11⟩ : ∃ f11, f5 = f11 + 6 := ⟨f5 - 6, by simp [f0, respIndexLinearFuel] at hf3; omega⟩
      let nAl := (n.toNat / 64) * 64
      have hand_eq : n &&& (-64#64) = BitVec.ofNat 64 nAl := by
        apply BitVec.eq_of_toNat_eq
        rw [and_neg64_toNat n hn]; simp only [BitVec.toNat_ofNat]; omega
      have hdelim_ext : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p.delim)) = p.delim := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi, show i < 64 by omega]
      let ymms1 : YmmReg → Ymm := fun r => if r == .ymm0 then BitVec.extractLsb' 0 256 (avx512BroadcastB p.delim) else st0.ymms r
      let zhi1 : YmmReg → Ymm := fun r => if r == .ymm0 then BitVec.extractLsb' 256 256 (avx512BroadcastB p.delim) else st0.zmmHi r
      let st4 : Avx2State := { st0 with rax := 0#64, r8 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p.delim), flags := logicFlags64 (maxOff &&& maxOff) }
      let st5 : Avx2State := { st0 with rax := 0#64, r8 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p.delim), ymms := ymms1, zmmHi := zhi1, flags := logicFlags64 (maxOff &&& maxOff) }
      let st6 : Avx2State := { st0 with rax := 0#64, r8 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p.delim), r9 := 0#64, ymms := ymms1, zmmHi := zhi1, flags := logicFlags32 0#32 }
      let st7 : Avx2State := { st0 with rax := 0#64, r8 := n, r9 := 0#64, ymms := ymms1, zmmHi := zhi1, flags := logicFlags32 0#32 }
      let st8 : Avx2State := { st0 with rax := 0#64, r8 := BitVec.ofNat 64 nAl, r9 := 0#64, ymms := ymms1, zmmHi := zhi1, flags := logicFlags64 (BitVec.ofNat 64 nAl) }
      have hstep11 :
          execRespIndexLoop f5 (respIndexProgDecoded p) 0x14 init.retAddr st3 =
          execRespIndexLoop f11 (respIndexProgDecoded p)
            (if (BitVec.ofNat 64 nAl == 0#64) then 0x67 else 0x2C) init.retAddr st8 := by
        rw [hf11]
        rw [execLoop_step_instr (st' := st4) (nextPc := 0x1A)
          (ins := .mov32RI .r8 (BitVec.zeroExtend 32 p.delim)) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, setGpr32, setGpr64, st3, st4])]
        rw [execLoop_step_instr (st' := st5) (nextPc := 0x20)
          (ins := .evexVpbroadcastbGpr .ymm0 .r8) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st4, setZmm, getGpr64, hdelim_ext, st5, ymms1, zhi1])]
        rw [execLoop_step_instr (st' := st6) (nextPc := 0x23) (ins := .xor32RR .r9 .r9) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, BitVec.xor_self, setGpr32, setGpr64, st5, st6]; rfl)]
        rw [execLoop_step_instr (st' := st7) (nextPc := 0x26) (ins := .mov64RR .r8 .rdx) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st6, st0, initAvx2StateFromAbi, abiInit, setGpr64, getGpr64, hrdx, st7])]
        rw [execLoop_step_instr (st' := st8) (nextPc := 0x2A) (ins := .and64RI .r8 (-64#64)) rfl
          (fun h => by cases h) (fun _ _ h => by cases h)
          (by simp only [execRespIndexInstr, st7, setGpr64, getGpr64, hand_eq, st8])]
        rw [execLoop_step_jcc (taken := BitVec.ofNat 64 nAl == 0#64) (nextPc := 0x2C) (tgt := 0x67) (cc := .e) rfl
          (by simp only [evalCond, st8, logicFlags64])]
      have hst8_z0 : getZmm st8 .ymm0 = avx512BroadcastB p.delim := by
        simp only [st8, ymms1, zhi1, getZmm, beq_self_eq_true, ↓reduceIte, zmmOfHalves_extract]
      by_cases hq0 : n.toNat / 64 = 0
      · have hnal0 : nAl = 0 := by omega
        have hbeq : (BitVec.ofNat 64 nAl == 0#64) = true := by rw [hnal0]; rfl
        simp only [hbeq, ↓reduceIte] at hstep11
        have htail := exec_tail p (initMem := init.mem0) hn hmax hwIn hwOut hdisj
          (f := f11) (retAddr := init.retAddr) (st := st8)
          (by simp [f0, respIndexLinearFuel] at hf3; omega)
          rfl rfl hrdx hrcx (by simp [st8, hq0])
          hst8_z0 hread rfl rfl
          (by simp [hq0, specIndexByteAux]; omega)
          (by simp [hq0, specIndexByteAux, st8])
          (by simp [hq0, specIndexByteAux, writeOffsetsU64Aux, st8, st0, initAvx2StateFromAbi, abiInit])
        rcases htail with ⟨post, hexec, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        have hfinal : execRespIndexLoop (respIndexLinearFuel n.toNat) (respIndexProgDecoded p) 0 init.retAddr st0 = some post := by
          rw [show respIndexLinearFuel n.toNat = f0 from rfl, hstep3', hstep5, hstep11, hexec]
        exact ⟨post, hfinal, h1, h2,
          execRespIndexLoop_frame_preserved hfinal, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · have hqpos : 1 ≤ n.toNat / 64 := by omega
        have hnal_ne : BitVec.ofNat 64 nAl ≠ 0#64 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hbeq : (BitVec.ofNat 64 nAl == 0#64) = false := beq_false_of_ne hnal_ne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep11
        have hf_main : 530 + 600 * (n.toNat / 64) ≤ f11 := by
          have : 64 * (n.toNat / 64) ≤ n.toNat := Nat.mul_div_le n.toNat 64
          simp [f0, respIndexLinearFuel] at hf3
          omega
        have hmain := exec_main_loop p (initMem := init.mem0) hn hmax hwIn hwOut hdisj (n.toNat / 64)
          (off := 0) (f := f11) (retAddr := init.retAddr) (st := st8)
          hqpos (by omega) hf_main rfl rfl hrdx hrcx rfl rfl hst8_z0 hread rfl rfl
          (by simp [specIndexByteAux]; omega)
          (by simp [specIndexByteAux, st8])
          (by simp [specIndexByteAux, writeOffsetsU64Aux, st8, st0, initAvx2StateFromAbi, abiInit])
        rcases hmain with ⟨post, hexec, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        have hfinal : execRespIndexLoop (respIndexLinearFuel n.toNat) (respIndexProgDecoded p) 0 init.retAddr st0 = some post := by
          rw [show respIndexLinearFuel n.toNat = f0 from rfl, hstep3', hstep5, hstep11, hexec]
        exact ⟨post, hfinal, h1, h2,
          execRespIndexLoop_frame_preserved hfinal, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ## 6. Pure-Kernel Noble SSA Recognizer (`extractDelimiterIndexerProg`) & Automated BTV Tactic -/

/-- Recognizes `i64.eq %b, <delim>` (or `i64.eq <delim>, %b`) with `0 ≤ delim < 256`. -/
private def extractEqDelim (bId : Nat) (lhs rhs : MemOperand) : Option (BitVec 8) :=
  if lhs == .var bId then
    match rhs with
    | .imm d => if decide (d.toNat < 256) then some (BitVec.extractLsb' 0 8 d) else none
    | _ => none
  else if rhs == .var bId then
    match lhs with
    | .imm d => if decide (d.toNat < 256) then some (BitVec.extractLsb' 0 8 d) else none
    | _ => none
  else none

private def checkAddOne (accId : Nat) (lhs rhs : MemOperand) : Bool :=
  ((lhs == .var accId) && (rhs == .imm 1#64)) ||
  ((lhs == .imm 1#64) && (rhs == .var accId))

private def checkThenBranch (accId iterVar thenY : Nat) (thenStmts : List MemStmt) : Bool :=
  match thenStmts with
  | [.bufStore (.var 1) (.var a1) (.var i1), .bin acc1Id .add addL addR] =>
      decide (a1 = accId) && decide (i1 = iterVar) && decide (acc1Id = thenY) &&
      checkAddOne accId addL addR
  | [.bin acc1Id .add addL addR, .bufStore (.var 1) (.var a1) (.var i1)] =>
      decide (a1 = accId) && decide (i1 = iterVar) && decide (acc1Id = thenY) &&
      decide (4 ≤ acc1Id) && decide (acc1Id ≠ accId) && decide (acc1Id ≠ iterVar) &&
      checkAddOne accId addL addR
  | _ => false

private def checkIndexerIds (iterVar accId bId eqId ltId andId : Nat) : Bool :=
  decide (4 ≤ iterVar) && decide (4 ≤ accId) && decide (4 ≤ bId) &&
  decide (4 ≤ eqId) && decide (4 ≤ ltId) && decide (4 ≤ andId) &&
  decide (iterVar ≠ accId) &&
  decide (bId ≠ iterVar) && decide (bId ≠ accId) &&
  decide (eqId ≠ iterVar) && decide (eqId ≠ accId) && decide (eqId ≠ bId) &&
  decide (ltId ≠ iterVar) && decide (ltId ≠ accId) && decide (ltId ≠ bId) && decide (ltId ≠ eqId) &&
  decide (andId ≠ iterVar) && decide (andId ≠ accId) && decide (andId ≠ bId) &&
  decide (andId ≠ eqId) && decide (andId ≠ ltId)

/-- Recognizes the 5-statement loop body of the canonical Noble `.nssa` delimiter indexer. -/
private def extractIndexerBody (iterVar accId : Nat) (body : List MemStmt) (yieldId : Nat) :
    Option (BitVec 8) :=
  match body with
  | [.bufLoadU8 bId (.var 0) (.var iterVar'),
     .bin eqId .eq eqL eqR,
     .bin ltId .lt (.var accId') (.var 3),
     .bin andId .and andL andR,
     .ite nextId (.var andId') thenStmts (.var thenY) [] (.var elseY)] =>
    if decide (iterVar' = iterVar) && decide (accId' = accId) &&
       decide (andId' = andId) && decide (nextId = yieldId) && decide (elseY = accId) &&
       checkIndexerIds iterVar accId bId eqId ltId andId &&
       (((andL == .var eqId) && (andR == .var ltId)) ||
        ((andL == .var ltId) && (andR == .var eqId))) &&
       checkThenBranch accId iterVar thenY thenStmts then
      extractEqDelim bId eqL eqR
    else none
  | _ => none

/-- Recognizes any parsed `NobleMemSem.MemProgram` matching the canonical Noble `.nssa`
delimiter/offset indexer:
```noble
fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 {
  %count = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_lf = i64.eq %b, <delim>
    %has_room = i64.lt %acc, %max_offsets
    %do_write = i64.and %is_lf, %has_room
    %next_acc = if %do_write {
      buf.store %out_offsets, %acc, %i
      %acc1 = i64.add %acc, 1
      yield %acc1
    } else {
      yield %acc
    }
    yield %next_acc
  }
  ret %count
}
```
Accepts arbitrary fresh SSA variable IDs (`≥ 4`, pairwise distinct), arbitrary `maxUnroll`,
and commutative operand orders on `i64.eq`, `i64.and`, `i64.add`, and `then`-branch statements.
Returns `some delim` (`0 ≤ delim < 256`) on match, or `none` (fail-closed). -/
def extractDelimiterIndexerProg (prog : MemProgram) : Option (BitVec 8) :=
  match prog.stmts, prog.ret with
  | [.forLoop iterVar (.var 2) [(accId, .imm 0#64)] body [.var nextId] [countId] _maxUnroll],
    .var countId' =>
    if decide (countId' = countId) then
      extractIndexerBody iterVar accId body nextId
    else none
  | _, _ => none

private theorem slt_small_nat_iff (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    BitVec.slt a b = decide (a.toNat < b.toNat) := by
  have ha_i : a.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * a.toNat < 2 ^ 64 by omega]
  have hb_i : b.toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * b.toNat < 2 ^ 64 by omega]
  rw [BitVec.slt, ha_i, hb_i]
  by_cases h : a.toNat < b.toNat
  · simp [h]
  · simp [h]

private theorem zext8_eq_imm_iff (b : BitVec 8) (d : BitVec 64) (hd : d.toNat < 256) :
    (BitVec.zeroExtend 64 b == d) = (b == BitVec.extractLsb' 0 8 d) := by
  have h1 : (BitVec.zeroExtend 64 b).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by have := b.isLt; omega)
  have h2 : (BitVec.extractLsb' 0 8 d).toNat = d.toNat := by
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hd
  by_cases h : b = BitVec.extractLsb' 0 8 d
  · have hEq : BitVec.zeroExtend 64 b = d := BitVec.eq_of_toNat_eq (by rw [h1, h, h2])
    rw [hEq, h]; simp
  · have hNe : BitVec.zeroExtend 64 b ≠ d := fun heq => by
      apply h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat heq
      rw [h1] at this; rw [h2]; exact this
    rw [beq_false_of_ne h, beq_false_of_ne hNe]

private theorem readU8Bv_writeOffsetsU64Aux_disjoint
    (initMem : Mem) (input outBase n maxOff : BitVec 64)
    (hwIn : noWrapB (input, n) = true)
    (hwOut : noWrapB (outBase, maxOff <<< 3#64) = true)
    (hdisj : rangesDisjointB (input, n) (outBase, maxOff <<< 3#64) = true)
    (hmax : maxOff.toNat < 2 ^ 59)
    (xs : List Nat) (hlen : xs.length ≤ maxOff.toNat)
    (k : Nat) (hk : k < n.toNat) :
    readU8Bv (writeOffsetsU64Aux initMem outBase 0 xs) (input + BitVec.ofNat 64 k) =
    readU8Bv initMem (input + BitVec.ofNat 64 k) := by
  have hfr : memFramePreserved initMem (writeOffsetsU64Aux initMem outBase 0 xs)
      [(outBase, BitVec.ofNat 64 (8 * xs.length))] :=
    writeOffsetsU64Aux_frame_preserved initMem outBase xs (by omega)
  have hIn : inRange (input + BitVec.ofNat 64 k) (input, n) := by
    have hk64 : k < 2 ^ 64 := Nat.lt_trans hk n.isLt
    simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
    have hsub : (input + BitVec.ofNat 64 k) - input = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := input.isLt; omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hk
  have hNotOut : ¬ inRange (input + BitVec.ofNat 64 k) (outBase, maxOff <<< 3#64) :=
    rangesDisjointB_sound (input, n) (outBase, maxOff <<< 3#64) (input + BitVec.ofNat 64 k)
      hwIn hwOut hdisj hIn
  have hshl : (maxOff <<< 3#64).toNat = 8 * maxOff.toNat := by
    have h1 : (maxOff <<< 3#64).toNat = (maxOff.toNat <<< 3) % 2 ^ 64 := rfl
    rw [h1, Nat.shiftLeft_eq]
    have hmul : maxOff.toNat * 2 ^ 3 = 8 * maxOff.toNat := by omega
    rw [hmul]
    exact Nat.mod_eq_of_lt (by omega)
  have hNotSub : ∀ r ∈ [(outBase, BitVec.ofNat 64 (8 * xs.length))],
      ¬ inRange (input + BitVec.ofNat 64 k) r := by
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    intro hin
    apply hNotOut
    simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hin ⊢
    rw [hshl]
    have hmod : (8 * xs.length) % 2 ^ 64 = 8 * xs.length := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hin; omega
  unfold readU8Bv
  rw [hfr _ hNotSub]

private theorem extractEqDelim_sound {bId : Nat} {lhs rhs : MemOperand} {delim : BitVec 8}
    (h : extractEqDelim bId lhs rhs = some delim) (env : MemEnv) (b : BitVec 8)
    (hb : lookupMemEnv env bId = BitVec.zeroExtend 64 b) :
    evalMemBinOp .eq (evalMemOperand env lhs) (evalMemOperand env rhs) =
      cond (b == delim) 1#64 0#64 := by
  unfold extractEqDelim at h
  by_cases hl : lhs == .var bId
  · simp only [hl, ↓reduceIte] at h
    have hl' : lhs = .var bId := eq_of_beq hl; subst hl'
    cases rhs with
    | var _ => cases h
    | imm d =>
      by_cases hd : d.toNat < 256
      · simp only [hd, decide_true, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [evalMemBinOp, evalMemOperand, hb, zext8_eq_imm_iff b d hd]
      · simp [hd] at h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr : rhs == .var bId
    · simp only [hr, ↓reduceIte] at h
      have hr' : rhs = .var bId := eq_of_beq hr; subst hr'
      cases lhs with
      | var _ => cases h
      | imm d =>
        by_cases hd : d.toNat < 256
        · simp only [hd, decide_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have hcomm : (d == BitVec.zeroExtend 64 b) = (BitVec.zeroExtend 64 b == d) := by
            by_cases he : d = BitVec.zeroExtend 64 b
            · subst he; simp
            · rw [beq_false_of_ne he, beq_false_of_ne (Ne.symm he)]
          simp only [evalMemBinOp, evalMemOperand, hb, hcomm, zext8_eq_imm_iff b d hd]
        · simp [hd] at h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem checkAddOne_sound {accId : Nat} {lhs rhs : MemOperand}
    (h : checkAddOne accId lhs rhs = true) (env : MemEnv) (accVal : BitVec 64)
    (hacc : lookupMemEnv env accId = accVal) :
    evalMemBinOp .add (evalMemOperand env lhs) (evalMemOperand env rhs) = accVal + 1#64 := by
  unfold checkAddOne at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [evalMemBinOp, evalMemOperand, hacc]
  · simp only [evalMemBinOp, evalMemOperand, hacc, BitVec.add_comm]

private theorem nat_beq_self (x : Nat) : x.beq x = true := Nat.beq_refl x

private theorem nat_beq_ne {x y : Nat} (h : x ≠ y) : x.beq y = false := by
  cases hb : x.beq y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem checkThenBranch_sound {accId iterVar thenY : Nat} {thenStmts : List MemStmt}
    (h : checkThenBranch accId iterVar thenY thenStmts = true)
    (st : MemExecState) (outBase accVal iVal : BitVec 64)
    (h1 : lookupMemEnv st.env 1 = outBase)
    (ha : lookupMemEnv st.env accId = accVal)
    (hi : lookupMemEnv st.env iterVar = iVal) :
    let stT := evalMemStmts st thenStmts
    evalMemOperand stT.env (.var thenY) = accVal + 1#64 ∧
    stT.mem = writeU64 st.mem (outBase + (accVal <<< 3#64)) iVal := by
  unfold checkThenBranch at h
  split at h
  · rename_i a1 i1 acc1Id addL addR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨ha1, hi1⟩, hty⟩, hadd⟩
    subst ha1; subst hi1; subst hty
    have hadd_eq := checkAddOne_sound hadd st.env accVal ha
    dsimp only
    simp only [evalMemStmts, evalMemStmt, evalMemOperand, h1, ha, hi, lookupMemEnv, nat_beq_self]
    exact ⟨by simpa [evalMemOperand] using hadd_eq, trivial⟩
  · rename_i acc1Id addL addR a1 i1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨ha1, hi1⟩, hty⟩, h4⟩, hneA⟩, hneI⟩, hadd⟩
    subst ha1; subst hi1; subst hty
    have hadd_eq := checkAddOne_sound hadd st.env accVal ha
    have h1ne : acc1Id.beq 1 = false := nat_beq_ne (by omega)
    have hAne : acc1Id.beq a1 = false := nat_beq_ne hneA
    have hIne : acc1Id.beq i1 = false := nat_beq_ne hneI
    dsimp only
    simp only [evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
      nat_beq_self, h1ne, hAne, hIne, h1, ha, hi]
    exact ⟨by simpa [evalMemOperand] using hadd_eq, trivial⟩
  · cases h

private theorem checkIndexerIds_spec {iterVar accId bId eqId ltId andId : Nat}
    (h : checkIndexerIds iterVar accId bId eqId ltId andId = true) :
    4 ≤ iterVar ∧ 4 ≤ accId ∧ 4 ≤ bId ∧ 4 ≤ eqId ∧ 4 ≤ ltId ∧ 4 ≤ andId ∧
    iterVar ≠ accId ∧ bId ≠ iterVar ∧ bId ≠ accId ∧
    eqId ≠ iterVar ∧ eqId ≠ accId ∧ eqId ≠ bId ∧
    ltId ≠ iterVar ∧ ltId ≠ accId ∧ ltId ≠ bId ∧ ltId ≠ eqId ∧
    andId ≠ iterVar ∧ andId ≠ accId ∧ andId ≠ bId ∧ andId ≠ eqId ∧ andId ≠ ltId := by
  unfold checkIndexerIds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem extractIndexerBody_step_sound
    {iterVar accId yieldId : Nat} {body : List MemStmt} {delim : BitVec 8}
    (h : extractIndexerBody iterVar accId body yieldId = some delim)
    (outerEnv : MemEnv) (input outBase maxOff : BitVec 64)
    (h0 : lookupMemEnv outerEnv 0 = input)
    (h1 : lookupMemEnv outerEnv 1 = outBase)
    (h3 : lookupMemEnv outerEnv 3 = maxOff)
    (hmax : maxOff.toNat < 2 ^ 59)
    (iBv accVal : BitVec 64) (hacc : accVal.toNat ≤ maxOff.toNat) (curMem : Mem) :
    let step := evalLoopBodyStep outerEnv iterVar [accId] body [.var yieldId] iBv ([accVal], curMem)
    let hit := (readU8Bv curMem (input + iBv) == delim) && decide (accVal.toNat < maxOff.toNat)
    step.1 = [if hit then accVal + 1#64 else accVal] ∧
    step.2 = if hit then writeU64 curMem (outBase + (accVal <<< 3#64)) iBv else curMem := by
  unfold extractIndexerBody at h
  split at h
  · rename_i bId iterVar' eqId eqL eqR ltId accId' andId andL andR nextId andId' thenStmts thenY elseY
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hIV, hAC⟩, hAN⟩, hNY⟩, hEY⟩, hIds⟩, hAnd⟩, hThen⟩
      have h4I : 4 ≤ iterVar := (checkIndexerIds_spec hIds).1
      have h4A : 4 ≤ accId := (checkIndexerIds_spec hIds).2.1
      have h4B : 4 ≤ bId := (checkIndexerIds_spec hIds).2.2.1
      have h4E : 4 ≤ eqId := (checkIndexerIds_spec hIds).2.2.2.1
      have h4L : 4 ≤ ltId := (checkIndexerIds_spec hIds).2.2.2.2.1
      have h4N : 4 ≤ andId := (checkIndexerIds_spec hIds).2.2.2.2.2.1
      have hIA : iterVar ≠ accId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.1
      have hBI : bId ≠ iterVar := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.1
      have hBA : bId ≠ accId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.1
      have hEI : eqId ≠ iterVar := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.1
      have hEA : eqId ≠ accId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.1
      have hEB : eqId ≠ bId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.1
      have hLI : ltId ≠ iterVar := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLA : ltId ≠ accId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLB : ltId ≠ bId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLE : ltId ≠ eqId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hNI : andId ≠ iterVar := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hNA : andId ≠ accId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hNB : andId ≠ bId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hNE : andId ≠ eqId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hNL : andId ≠ ltId := (checkIndexerIds_spec hIds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      -- Helper lookups on `bodyEnv = (iterVar, iBv) :: (accId, accVal) :: outerEnv`
      let env0 : MemEnv := (iterVar, iBv) :: (accId, accVal) :: outerEnv
      have hL0 : lookupMemEnv env0 0 = input := by
        simp only [env0, lookupMemEnv, nat_beq_ne (show iterVar ≠ 0 by omega),
          nat_beq_ne (show accId ≠ 0 by omega), h0]
      have hL1 : lookupMemEnv env0 1 = outBase := by
        simp only [env0, lookupMemEnv, nat_beq_ne (show iterVar ≠ 1 by omega),
          nat_beq_ne (show accId ≠ 1 by omega), h1]
      have hL3 : lookupMemEnv env0 3 = maxOff := by
        simp only [env0, lookupMemEnv, nat_beq_ne (show iterVar ≠ 3 by omega),
          nat_beq_ne (show accId ≠ 3 by omega), h3]
      have hLIv : lookupMemEnv env0 iterVar = iBv := by
        simp only [env0, lookupMemEnv, nat_beq_self]
      have hLAc : lookupMemEnv env0 accId = accVal := by
        simp only [env0, lookupMemEnv, nat_beq_ne hIA, nat_beq_self]
      -- Step 1: bufLoadU8
      let b8 : BitVec 8 := readU8Bv curMem (input + iBv)
      let b64 : BitVec 64 := BitVec.zeroExtend 64 b8
      let env1 : MemEnv := (bId, b64) :: env0
      have hE1_b : lookupMemEnv env1 bId = b64 := by
        simp only [env1, lookupMemEnv, nat_beq_self]
      -- Step 2: eq
      have heqVal : evalMemBinOp .eq (evalMemOperand env1 eqL) (evalMemOperand env1 eqR) =
          cond (b8 == delim) 1#64 0#64 :=
        extractEqDelim_sound h env1 b8 hE1_b
      let vEq : BitVec 64 := cond (b8 == delim) 1#64 0#64
      let env2 : MemEnv := (eqId, vEq) :: env1
      -- Step 3: lt
      have hE2_acc : lookupMemEnv env2 accId = accVal := by
        simp only [env2, env1, lookupMemEnv, nat_beq_ne hEA, nat_beq_ne hBA, hLAc]
      have hE2_3 : lookupMemEnv env2 3 = maxOff := by
        simp only [env2, env1, lookupMemEnv, nat_beq_ne (show eqId ≠ 3 by omega),
          nat_beq_ne (show bId ≠ 3 by omega), hL3]
      have hslt : BitVec.slt accVal maxOff = decide (accVal.toNat < maxOff.toNat) :=
        slt_small_nat_iff accVal maxOff (by omega) (by omega)
      let vLt : BitVec 64 := cond (decide (accVal.toNat < maxOff.toNat)) 1#64 0#64
      let env3 : MemEnv := (ltId, vLt) :: env2
      -- Step 4: and
      have hE3_eq : lookupMemEnv env3 eqId = vEq := by
        simp only [env3, env2, lookupMemEnv, nat_beq_ne hLE, nat_beq_self]
      have hE3_lt : lookupMemEnv env3 ltId = vLt := by
        simp only [env3, lookupMemEnv, nat_beq_self]
      have handVal : evalMemBinOp .and (evalMemOperand env3 andL) (evalMemOperand env3 andR) =
          cond ((b8 == delim) && decide (accVal.toNat < maxOff.toNat)) 1#64 0#64 := by
        rcases hAnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [evalMemBinOp, evalMemOperand, hE3_eq, hE3_lt, vEq, vLt]
          cases (b8 == delim) <;> cases (decide (accVal.toNat < maxOff.toNat)) <;> rfl
        · simp only [evalMemBinOp, evalMemOperand, hE3_eq, hE3_lt, vEq, vLt]
          cases (b8 == delim) <;> cases (decide (accVal.toNat < maxOff.toNat)) <;> rfl
      let hit : Bool := (b8 == delim) && decide (accVal.toNat < maxOff.toNat)
      let vAnd : BitVec 64 := cond hit 1#64 0#64
      let env4 : MemEnv := (andId, vAnd) :: env3
      have hE4_and : lookupMemEnv env4 andId = vAnd := by
        simp only [env4, lookupMemEnv, nat_beq_self]
      have hE4_1 : lookupMemEnv env4 1 = outBase := by
        simp only [env4, env3, env2, env1, lookupMemEnv,
          nat_beq_ne (show andId ≠ 1 by omega),
          nat_beq_ne (show ltId ≠ 1 by omega),
          nat_beq_ne (show eqId ≠ 1 by omega),
          nat_beq_ne (show bId ≠ 1 by omega), hL1]
      have hE4_acc : lookupMemEnv env4 accId = accVal := by
        simp only [env4, env3, env2, env1, lookupMemEnv,
          nat_beq_ne hNA, nat_beq_ne hLA, nat_beq_ne hEA, nat_beq_ne hBA, hLAc]
      have hE4_iv : lookupMemEnv env4 iterVar = iBv := by
        simp only [env4, env3, env2, env1, lookupMemEnv,
          nat_beq_ne hNI, nat_beq_ne hLI, nat_beq_ne hEI, nat_beq_ne hBI, hLIv]
      -- Step 5: ite
      have hThenRes := checkThenBranch_sound hThen { env := env4, mem := curMem }
        outBase accVal iBv hE4_1 hE4_acc hE4_iv
      rcases hThenRes with ⟨hThenVal, hThenMem⟩
      simp only [evalMemOperand] at hThenVal
      have hcondNe : (vAnd != 0#64) = hit := by
        simp only [vAnd]; cases hit <;> rfl
      have hst1 : evalMemStmt { env := env0, mem := curMem } (.bufLoadU8 bId (.var 0) (.var iterVar')) =
          { env := env1, mem := curMem } := by
        rw [hIV]; simp only [evalMemStmt, evalMemOperand, hL0, hLIv, readU8Zext64, readU8Bv, b8, b64, env1]
      have hst2 : evalMemStmt { env := env1, mem := curMem } (.bin eqId .eq eqL eqR) =
          { env := env2, mem := curMem } := by
        simp only [evalMemStmt, heqVal, vEq, env2]
      have hst3 : evalMemStmt { env := env2, mem := curMem } (.bin ltId .lt (.var accId') (.var 3)) =
          { env := env3, mem := curMem } := by
        rw [hAC]; simp only [evalMemStmt, evalMemOperand, evalMemBinOp, hE2_acc, hE2_3, hslt, vLt, env3]
      have hst4 : evalMemStmt { env := env3, mem := curMem } (.bin andId .and andL andR) =
          { env := env4, mem := curMem } := by
        simp only [evalMemStmt, handVal, hit, vAnd, env4]
      have hstep : evalLoopBodyStep outerEnv iterVar [accId]
          [.bufLoadU8 bId (.var 0) (.var iterVar'),
           .bin eqId .eq eqL eqR,
           .bin ltId .lt (.var accId') (.var 3),
           .bin andId .and andL andR,
           .ite nextId (.var andId') thenStmts (.var thenY) [] (.var elseY)]
          [.var yieldId] iBv ([accVal], curMem) =
          ([cond hit (accVal + 1#64) accVal],
           condMem hit (writeU64 curMem (outBase + (accVal <<< 3#64)) iBv) curMem) := by
        simp only [evalLoopBodyStep, bindMany]
        change (evalOperands (evalMemStmts { env := env0, mem := curMem } _).env [.var yieldId],
          (evalMemStmts { env := env0, mem := curMem } _).mem) = _
        simp only [evalMemStmts, hst1, hst2, hst3, hst4]
        rw [hAN, hEY, ← hNY]
        simp only [evalMemStmt, evalMemStmts, evalMemOperand, evalOperands,
          hE4_and, hcondNe, hThenVal, hE4_acc, hThenMem, lookupMemEnv, nat_beq_self]
      dsimp only
      rw [hstep]
      have hhit_def : (readU8Bv curMem (input + iBv) == delim && decide (accVal.toNat < maxOff.toNat)) = hit := rfl
      rw [hhit_def]
      cases hit
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · cases h
  · cases h

private theorem writeOffsetsU64Aux_append_one_gen (outBase : BitVec 64) (xs : List Nat) (k : Nat) :
    ∀ (slot : Nat) (m0 : Mem),
      writeU64 (writeOffsetsU64Aux m0 outBase slot xs)
        (outBase + BitVec.ofNat 64 (8 * (slot + xs.length))) (BitVec.ofNat 64 k) =
      writeOffsetsU64Aux m0 outBase slot (xs ++ [k]) := by
  induction xs with
  | nil =>
    intro slot m0; simp [writeOffsetsU64Aux]
  | cons x rest ih =>
    intro slot m0
    simp only [List.cons_append, writeOffsetsU64Aux, List.length_cons]
    have hidx : slot + (rest.length + 1) = (slot + 1) + rest.length := by omega
    rw [hidx]
    exact ih (slot + 1) (writeU64 m0 (outBase + BitVec.ofNat 64 (8 * slot)) (BitVec.ofNat 64 x))

private theorem writeOffsetsU64Aux_append_one (m : Mem) (outBase : BitVec 64)
    (xs : List Nat) (k : Nat) (hxs : xs.length < 2 ^ 59) :
    writeU64 (writeOffsetsU64Aux m outBase 0 xs)
      (outBase + (BitVec.ofNat 64 xs.length <<< 3#64)) (BitVec.ofNat 64 k) =
    writeOffsetsU64Aux m outBase 0 (xs ++ [k]) := by
  have hshl : BitVec.ofNat 64 xs.length <<< 3#64 = BitVec.ofNat 64 (8 * xs.length) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 xs.length <<< 3#64).toNat = ((BitVec.ofNat 64 xs.length).toNat <<< 3) % 2 ^ 64 := rfl
    rw [h1, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hshl]
  simpa using writeOffsetsU64Aux_append_one_gen outBase xs k 0 m

/-- **Pure-Kernel Soundness of `extractDelimiterIndexerProg`**:
Any `NobleMemSem.MemProgram` accepted by `extractDelimiterIndexerProg` with delimiter `delim`
evaluates under `X86_64LoopInv.evalMemProgramUnbounded` (for ALL `n < 2^62` and ALL `maxOff < 2^59`
satisfying `respIndexPrecond`) to the EXACT functional specification:
- `retVal = BitVec.ofNat 64 (min (specIndexByte init.mem0 init.rdi n.toNat delim).length maxOff.toNat)`
- `mem = specRespIndexMem init.mem0 init.rdi init.rsi n.toNat maxOff.toNat delim`. -/
theorem extractDelimiterIndexerProg_sound
    {prog : MemProgram} {delim : BitVec 8}
    (h : extractDelimiterIndexerProg prog = some delim)
    (init : MemAbiInitState) (n maxOff : BitVec 64)
    (hpre : respIndexPrecond init n maxOff) :
    let res := evalMemProgramUnbounded prog
      [init.rdi, init.rsi, n, maxOff, init.r8_0, init.r9_0] init.mem0
    res.retVal = BitVec.ofNat 64 (Nat.min (specIndexByte init.mem0 init.rdi n.toNat delim).length maxOff.toNat) ∧
    res.mem = specRespIndexMem init.mem0 init.rdi init.rsi n.toNat maxOff.toNat delim := by
  rcases hpre with ⟨_, _, hn, hmax, _, hwIn, hwOut, hdisj⟩
  rcases prog with ⟨stmts, ret⟩
  unfold extractDelimiterIndexerProg at h
  dsimp only at h
  split at h
  · rename_i iterVar accId body nextId countId maxUnroll countId'
    split at h
    · rename_i hcntEq
      have hcnt : countId' = countId := of_decide_eq_true hcntEq
      subst hcnt
      let outerEnv : MemEnv := initMemEnv [init.rdi, init.rsi, n, maxOff, init.r8_0, init.r9_0]
      have h0 : lookupMemEnv outerEnv 0 = init.rdi := rfl
      have h1 : lookupMemEnv outerEnv 1 = init.rsi := rfl
      have h2 : lookupMemEnv outerEnv 2 = n := rfl
      have h3 : lookupMemEnv outerEnv 3 = maxOff := rfl
      have htrip : (if BitVec.slt 0#64 n then n.toNat else 0) = n.toNat := by
        rw [slt_small_nat_iff 0#64 n (by decide) (by omega)]
        simp only [BitVec.toNat_ofNat]
        by_cases hnpos : 0 < n.toNat
        · simp [hnpos]
        · have hz : n.toNat = 0 := by omega
          simp [hz]
      -- Main inductive invariant over `k ≤ n.toNat`:
      have hloop : ∀ k, k ≤ n.toNat →
          let xs := specIndexByteAux init.mem0 init.rdi delim 0 k
          evalIterN (evalLoopBodyStep outerEnv iterVar [accId] body [.var nextId]) k ([0#64], init.mem0) =
            ([BitVec.ofNat 64 (Nat.min xs.length maxOff.toNat)],
             writeOffsetsU64Aux init.mem0 init.rsi 0 (xs.take maxOff.toNat)) := by
        intro k hk
        induction k with
        | zero =>
          simp [evalIterN, specIndexByteAux, writeOffsetsU64Aux]
        | succ k ih =>
          have ih' := ih (by omega)
          let xs := specIndexByteAux init.mem0 init.rdi delim 0 k
          have hxs_succ : specIndexByteAux init.mem0 init.rdi delim 0 (k + 1) =
              xs ++ (if readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k) == delim then [k] else []) := by
            have hadd := specIndexByteAux_add init.mem0 init.rdi delim 0 k 1
            simpa [xs, specIndexByteAux, Nat.zero_add] using hadd
          have htake_le : (xs.take maxOff.toNat).length ≤ maxOff.toNat := by
            simp [List.length_take]; exact Nat.min_le_left _ _
          have hacc_le : (BitVec.ofNat 64 (Nat.min xs.length maxOff.toNat)).toNat ≤ maxOff.toNat := by
            simp only [BitVec.toNat_ofNat]
            have hle : Nat.min xs.length maxOff.toNat ≤ maxOff.toNat := Nat.min_le_right _ _
            rw [Nat.mod_eq_of_lt (by omega)]; exact hle
          have hstep := extractIndexerBody_step_sound h outerEnv init.rdi init.rsi maxOff
            h0 h1 h3 hmax (BitVec.ofNat 64 k) (BitVec.ofNat 64 (Nat.min xs.length maxOff.toNat))
            hacc_le (writeOffsetsU64Aux init.mem0 init.rsi 0 (xs.take maxOff.toNat))
          have hread_eq : readU8Bv (writeOffsetsU64Aux init.mem0 init.rsi 0 (xs.take maxOff.toNat))
              (init.rdi + BitVec.ofNat 64 k) = readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k) :=
            readU8Bv_writeOffsetsU64Aux_disjoint init.mem0 init.rdi init.rsi n maxOff
              hwIn hwOut hdisj hmax (xs.take maxOff.toNat) htake_le k (by omega)
          have hacc_toNat : (BitVec.ofNat 64 (Nat.min xs.length maxOff.toNat)).toNat =
              Nat.min xs.length maxOff.toNat := by
            simp only [BitVec.toNat_ofNat]
            have hle : Nat.min xs.length maxOff.toNat ≤ maxOff.toNat := Nat.min_le_right _ _
            exact Nat.mod_eq_of_lt (by omega)
          simp only [evalIterN, ih']
          apply Prod.ext
          · rw [hstep.1, hread_eq, hacc_toNat, hxs_succ]
            by_cases hmatch : (readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k) == delim) = true
            · simp only [hmatch, ↓reduceIte, Bool.true_and, List.length_append, List.length_singleton]
              by_cases hroom : xs.length < maxOff.toNat
              · have hmin1 : Nat.min xs.length maxOff.toNat = xs.length := Nat.min_eq_left (by omega)
                have hmin2 : Nat.min (xs.length + 1) maxOff.toNat = xs.length + 1 := Nat.min_eq_left (by omega)
                rw [hmin1, hmin2]
                simp only [hroom, decide_true, ↓reduceIte, List.cons.injEq, and_true]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              · have hmin1 : Nat.min xs.length maxOff.toNat = maxOff.toNat := Nat.min_eq_right (by omega)
                have hmin2 : Nat.min (xs.length + 1) maxOff.toNat = maxOff.toNat := Nat.min_eq_right (by omega)
                rw [hmin1, hmin2]; simp
            · have hmf : (readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k) == delim) = false :=
                Bool.eq_false_iff.mpr hmatch
              simp only [hmf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          · rw [hstep.2, hread_eq, hacc_toNat, hxs_succ]
            by_cases hmatch : (readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k) == delim) = true
            · simp only [hmatch, ↓reduceIte, Bool.true_and]
              by_cases hroom : xs.length < maxOff.toNat
              · have hmin1 : Nat.min xs.length maxOff.toNat = xs.length := Nat.min_eq_left (by omega)
                have htake1 : xs.take maxOff.toNat = xs := List.take_of_length_le (by omega)
                have htake2 : (xs ++ [k]).take maxOff.toNat = xs ++ [k] :=
                  List.take_of_length_le (by simp; omega)
                rw [hmin1, htake1, htake2]
                simp only [hroom, decide_true, ↓reduceIte]
                exact writeOffsetsU64Aux_append_one init.mem0 init.rsi xs k (by omega)
              · have hmin1 : Nat.min xs.length maxOff.toNat = maxOff.toNat := Nat.min_eq_right (by omega)
                have htake2 : (xs ++ [k]).take maxOff.toNat = xs.take maxOff.toNat := by
                  rw [List.take_append_of_le_length (by omega)]
                rw [hmin1, htake2]; simp
            · have hmf : (readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k) == delim) = false :=
                Bool.eq_false_iff.mpr hmatch
              simp only [hmf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hfin := hloop n.toNat (Nat.le_refl _)
      have h2' : lookupMemEnv (initMemEnv [init.rdi, init.rsi, n, maxOff, init.r8_0, init.r9_0]) 2 = n := rfl
      simp only [evalMemProgramUnbounded, evalMemStmtsUnbounded, evalMemStmtUnbounded,
        evalMemOperand, List.map, h2', htrip]
      change (lookupMemEnv (bindMany outerEnv [countId']
          (evalIterN (evalLoopBodyStep outerEnv iterVar [accId] body [.var nextId]) n.toNat ([0#64], init.mem0)).1)
          countId' = _ ∧
        (evalIterN (evalLoopBodyStep outerEnv iterVar [accId] body [.var nextId]) n.toNat ([0#64], init.mem0)).2 = _)
      rw [hfin]
      simp only [bindMany, lookupMemEnv, nat_beq_self, specIndexByte, specRespIndexMem]
      exact ⟨trivial, trivial⟩
    · cases h
  · cases h

/-- Canonical specification adapter turning any parsed `NobleMemSem.MemProgram` into a
`MemAbiInitState → BitVec 64 → BitVec 64 → (BitVec 64 × Mem)` spec for `resp_index_lf_avx512`. -/
@[simp] def evalMemProgramUnboundedRespSpec (prog : MemProgram)
    (init : MemAbiInitState) (n maxOff : BitVec 64) : BitVec 64 × Mem :=
  let r := evalMemProgramUnbounded prog
    [init.rdi, init.rsi, n, maxOff, init.r8_0, init.r9_0] init.mem0
  (r.retVal, r.mem)

/-- Unbounded arbitrary-`n`, arbitrary-`max_offsets` AVX-512BW + BMI1/BMI2 refinement relation
for the System V AMD64 `resp_index_lf_avx512(input, out_offsets, n, max_offsets)` ABI:
- Universally quantified over ALL System V AMD64 initial states `init`, ALL initial `zmm0..zmm31`,
  ALL initial opmasks `k0..k7`, ALL `n < 2^62`, and ALL `maxOff < 2^59` with disjoint non-wrapping
  input `[rdi, rdi + n)` and output `[rsi, rsi + 8 * maxOff)`.
- Constructive linear-fuel termination (`fuelFn n.toNat`) with zero traps/OOB accesses.
- Exact `rax` and byte-for-byte memory equivalence with `spec`.
- Caller-memory frame preservation on `[(init.rsi, maxOff <<< 3#64)]`.
- All 6 callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, and `retPc = retAddr` preserved. -/
def memAbiRefinesRespIndexUnbounded
    (bytes : List UInt8)
    (spec : MemAbiInitState → BitVec 64 → BitVec 64 → BitVec 64 × Mem)
    (fuelFn : Nat → Nat) : Prop :=
  ∀ (init : MemAbiInitState) (zmmInit : YmmReg → BitVec 512) (kInit : KReg → BitVec 64)
    (n maxOff : BitVec 64),
    respIndexPrecond init n maxOff →
    ∃ post,
      execRespIndexAbi bytes [(init.rsi, maxOff <<< 3#64)] (fuelFn n.toNat)
        { base := init,
          ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r),
          zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r),
          kInit := kInit } = some post ∧
      post.rax = (spec init n maxOff).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (spec init n maxOff).2 addr) ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, maxOff <<< 3#64)] ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

/-- Primary consumer theorem proposition for `pcc_mem.rs --proof-mode resp-index-avx512`:
takes ONLY raw `.text` bytes, parsed `NobleMemSem.MemProgram`, and `fuelFn` —
ZERO hand-coded per-kernel Lean specifications! -/
abbrev memAbiRefinesRespIndexUnboundedProg
    (bytes : List UInt8) (prog : MemProgram) (fuelFn : Nat → Nat) : Prop :=
  memAbiRefinesRespIndexUnbounded bytes (evalMemProgramUnboundedRespSpec prog) fuelFn

/-- Single unified decidable AVX-512BW + BMI1/BMI2 RESP delimiter indexer BTV validator:
1. `bytes` matches the exact verified 191-byte standalone PIC EVEX/VEX template (fail-closed on
   ANY 1-bit deviation outside the 1-byte delimiter immediate at offset `0x16`),
2. `prog` is a valid Noble SSA delimiter/offset indexer (`extractDelimiterIndexerProg`),
3. The machine delimiter byte equals the Noble SSA delimiter byte. -/
def validateRespIndexBtvMatch (bytes : List UInt8) (prog : MemProgram) : Bool :=
  match extractRespIndexParams bytes, extractDelimiterIndexerProg prog with
  | some p, some d => p.delim == d
  | _, _ => false

/-- **Master Parameterized Pure-Kernel Translation Validation Theorem
(`resp_index_avx512_general_unbounded_refines`)**:
Discharges `memAbiRefinesRespIndexUnboundedProg bytes prog fuelFn` for ANY matching 191-byte
standalone PIC AVX-512BW + BMI1/BMI2 binary `bytes` and ANY matching Noble SSA delimiter/offset
indexer `prog`, for ALL `n < 2^62`, ALL `maxOff < 2^59`, ALL `init`, ALL `zmmInit`, ALL `kInit`,
with **ZERO `sorryAx` and ZERO native axioms** (`[propext, Classical.choice, Quot.sound]` ONLY). -/
theorem resp_index_avx512_general_unbounded_refines
    (bytes : List UInt8) (prog : MemProgram) (fuelFn : Nat → Nat)
    (hvalid : validateRespIndexBtvMatch bytes prog = true)
    (hfuel : ∀ n : Nat, respIndexLinearFuel n ≤ fuelFn n) :
    memAbiRefinesRespIndexUnboundedProg bytes prog fuelFn := by
  unfold validateRespIndexBtvMatch at hvalid
  cases hexp : extractRespIndexParams bytes with
  | none => rw [hexp] at hvalid; cases hvalid
  | some p =>
    cases hexs : extractDelimiterIndexerProg prog with
    | none => rw [hexp, hexs] at hvalid; cases hvalid
    | some d =>
      rw [hexp, hexs] at hvalid; dsimp only at hvalid
      have hdelim : p.delim = d := eq_of_beq hvalid
      have hbytes_eq := extractRespIndexParams_sound hexp
      intro init zmmInit kInit n maxOff hpre
      have hspec := extractDelimiterIndexerProg_sound hexs init n maxOff hpre
      rcases resp_index_avx512_exec_correct p init zmmInit kInit n maxOff hpre with
        ⟨post, hex, hrax, hmem, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
      have hex_mono : execRespIndexAbi bytes [(init.rsi, maxOff <<< 3#64)] (fuelFn n.toNat)
          { base := init,
            ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r),
            zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r),
            kInit := kInit } = some post := by
        rw [hbytes_eq]
        rw [execRespIndexAbi_of_decode (decodeRespIndexProgram_buildRespIndexBytes p)] at hex ⊢
        exact execRespIndexLoop_fuel_mono (hfuel n.toNat) hex
      refine ⟨post, hex_mono, ?_, ?_, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
      · simp only [evalMemProgramUnboundedRespSpec]
        rw [hspec.1, ← hdelim]; exact hrax
      · intro addr
        simp only [evalMemProgramUnboundedRespSpec]
        rw [hspec.2, ← hdelim, hmem]

/-- **Single Reusable Pure-Kernel Automated BTV Tactic (`resp_index_avx512_btv_prove`)**:
Discharges `X86_64RespIndexSem.memAbiRefinesRespIndexUnboundedProg <bytes> <prog> <fuelFn>`
directly from raw `.text` bytes and parsed `NobleMemSem.MemProgram` with ZERO `sorryAx` and
ZERO native axioms (`[propext, Classical.choice, Quot.sound]` ONLY). -/
macro "resp_index_avx512_btv_prove" : tactic =>
  `(tactic| (
      refine X86_64RespIndexSem.resp_index_avx512_general_unbounded_refines _ _ _ ?_ ?_
      · decide
      · intro n; simp only [X86_64RespIndexSem.respIndexLinearFuel, X86_64LoopInv.linearFuel]; omega))

/-! ## 7. Canonical Noble `.nssa` Programs, Flagship Theorem & Fail-Closed Negative Refutations -/

/-- Exact `NobleMemSem.MemProgram` AST produced by `parse_pcc_mem_ssa_function` for
`resp_index_lf.nssa` (delimiter `10` = `0x0A` = `'\n'`). -/
def respIndexLfProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts :=
      [.forLoop 5 (.var 2) [(6, .imm 0#64)]
        [.bufLoadU8 7 (.var 0) (.var 5),
         .bin 8 .eq (.var 7) (.imm 10#64),
         .bin 9 .lt (.var 6) (.var 3),
         .bin 10 .and (.var 8) (.var 9),
         .ite 11 (.var 10)
           [.bufStore (.var 1) (.var 6) (.var 5),
            .bin 12 .add (.var 6) (.imm 1#64)]
           (.var 12) [] (.var 6)]
        [.var 11] [4] maxUnroll],
    ret := .var 4 }

/-- Exact `NobleMemSem.MemProgram` AST for `resp_index_cr.nssa` (delimiter `13` = `0x0D` = `'\r'`). -/
def respIndexCrProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts :=
      [.forLoop 5 (.var 2) [(6, .imm 0#64)]
        [.bufLoadU8 7 (.var 0) (.var 5),
         .bin 8 .eq (.var 7) (.imm 13#64),
         .bin 9 .lt (.var 6) (.var 3),
         .bin 10 .and (.var 8) (.var 9),
         .ite 11 (.var 10)
           [.bufStore (.var 1) (.var 6) (.var 5),
            .bin 12 .add (.var 6) (.imm 1#64)]
           (.var 12) [] (.var 6)]
        [.var 11] [4] maxUnroll],
    ret := .var 4 }

/-- Automatic 1-line pure-kernel BTV proof for `resp_index_lf_avx512` (`'\n'`, `0x0A`)
against the parsed Noble `.nssa` AST `respIndexLfProg`. -/
theorem resp_index_lf_avx512_prog_refines :
    memAbiRefinesRespIndexUnboundedProg respIndexLfAvx512Bytes (respIndexLfProg 0) respIndexLinearFuel := by
  resp_index_avx512_btv_prove

/-- Automatic 1-line pure-kernel BTV proof for `resp_index_cr_avx512` (`'\r'`, `0x0D`)
against the parsed Noble `.nssa` AST `respIndexCrProg`. -/
theorem resp_index_cr_avx512_prog_refines :
    memAbiRefinesRespIndexUnboundedProg respIndexCrAvx512Bytes (respIndexCrProg 0) respIndexLinearFuel := by
  resp_index_avx512_btv_prove

/-- **Flagship Unbounded Pure-Kernel Theorem (`resp_index_lf_avx512_unbounded_refines`)**:
For ALL `n < 2^62`, ALL `max_offsets < 2^59`, ALL non-wrapping disjoint `[input, input + n)` and
`[out_offsets, out_offsets + 8 * max_offsets)` spans, and ALL initial GPRs/ZMMs/opmasks/memory,
the 191-byte standalone PIC AVX-512BW + BMI1/BMI2 machine code `respIndexLfAvx512Bytes`:
1. Terminates within constructive linear fuel `respIndexLinearFuel n.toNat` with ZERO traps/OOB accesses.
2. Returns `post.rax.toNat = min (specIndexByte mem0 input n 0x0A).length max_offsets.toNat`.
3. Writes for EVERY `j < post.rax.toNat` the exact `j`-th ascending byte offset `< n` with
   `mem0[input + offset] = 0x0A` as little-endian `u64` at `out_offsets + 8 * j`, with
   `specIndexByte` strictly ascending (`List.Pairwise (· < ·)`).
4. Preserves BOTH caller memory outside `[out_offsets, out_offsets + 8 * max_offsets)` AND the
   unused output tail `[out_offsets + 8 * post.rax, ...)`.
5. Agrees identically (`rax` and byte-for-byte `mem`) with `evalMemProgramUnbounded (respIndexLfProg 0)`,
   and strictly preserves all 6 callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, and `retPc`. -/
theorem resp_index_lf_avx512_unbounded_refines
    (init : MemAbiInitState) (zmmInit : YmmReg → BitVec 512) (kInit : KReg → BitVec 64)
    (n maxOff : BitVec 64)
    (hpre : respIndexPrecond init n maxOff) :
    ∃ post,
      execRespIndexAbi respIndexLfAvx512Bytes [(init.rsi, maxOff <<< 3#64)] (respIndexLinearFuel n.toNat)
        { base := init,
          ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r),
          zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r),
          kInit := kInit } = some post ∧
      post.rax.toNat = Nat.min (specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).length maxOff.toNat ∧
      (∀ (j : Nat), j < post.rax.toNat →
        ∃ (hlt : j < (specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).length),
          let off := (specIndexByte init.mem0 init.rdi n.toNat 0x0A#8)[j]'hlt
          readU64 post.mem (init.rsi + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 off ∧
          off < n.toNat ∧
          readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 off) = 0x0A#8) ∧
      (specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).Pairwise (· < ·) ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, maxOff <<< 3#64)] ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, post.rax <<< 3#64)] ∧
      post.rax = (evalMemProgramUnbounded (respIndexLfProg 0)
        [init.rdi, init.rsi, n, maxOff, init.r8_0, init.r9_0] init.mem0).retVal ∧
      (∀ addr : BitVec 64, post.mem addr = (evalMemProgramUnbounded (respIndexLfProg 0)
        [init.rdi, init.rsi, n, maxOff, init.r8_0, init.r9_0] init.mem0).mem addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr := by
  have hmax : maxOff.toNat < 2 ^ 59 := hpre.2.2.2.1
  rcases resp_index_avx512_exec_correct { delim := 0x0A#8 } init zmmInit kInit n maxOff hpre with
    ⟨post, hex, hrax, hmem, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  dsimp only at hrax hmem
  have hex_abi : execRespIndexAbi respIndexLfAvx512Bytes [(init.rsi, maxOff <<< 3#64)]
      (respIndexLinearFuel n.toNat)
      { base := init,
        ymmInit := fun r => BitVec.extractLsb' 0 256 (zmmInit r),
        zmmHiInit := fun r => BitVec.extractLsb' 256 256 (zmmInit r),
        kInit := kInit } = some post := hex
  have hrax_toNat : post.rax.toNat =
      Nat.min (specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).length maxOff.toNat := by
    rw [hrax, BitVec.toNat_ofNat]
    have hle : Nat.min (specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).length maxOff.toNat ≤ maxOff.toNat :=
      Nat.min_le_right _ _
    exact Nat.mod_eq_of_lt (by omega)
  have hprog := extractDelimiterIndexerProg_sound (prog := respIndexLfProg 0) (delim := 0x0A#8)
    rfl init n maxOff hpre
  refine ⟨post, hex_abi, hrax_toNat, ?_, specIndexByte_pairwise_lt init.mem0 init.rdi n.toNat 0x0A#8,
    hfr, ?_, ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · intro j hj
    let xs := specIndexByte init.mem0 init.rdi n.toNat 0x0A#8
    have htake_len : (xs.take maxOff.toNat).length = post.rax.toNat := by
      rw [List.length_take, Nat.min_comm, hrax_toNat]
    have hj_take : j < (xs.take maxOff.toNat).length := by omega
    have hj_xs : j < xs.length := by
      have : post.rax.toNat ≤ xs.length := by rw [hrax_toNat]; exact Nat.min_le_left _ _
      omega
    have hget_take : (xs.take maxOff.toNat)[j]'hj_take = xs[j]'hj_xs := List.getElem_take
    have hru64 : readU64 post.mem (init.rsi + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (xs[j]'hj_xs) := by
      rw [hmem, specRespIndexMem, ← hget_take]
      have hlen_lt : (xs.take maxOff.toNat).length < 2 ^ 61 := by
        rw [List.length_take]; have := Nat.min_le_left maxOff.toNat xs.length; omega
      have hread := readU64_writeOffsetsU64Aux init.mem0 init.rsi 0 (xs.take maxOff.toNat) j hj_take (by omega)
      simpa using hread
    have hmem_elem : xs[j]'hj_xs ∈ xs := List.getElem_mem hj_xs
    have hprops := specIndexByteAux_mem_props hmem_elem
    exact ⟨hj_xs, hru64, by simpa [xs] using hprops.2.1, hprops.2.2⟩
  · -- Unused-tail frame preservation: bytes outside `[init.rsi, init.rsi + 8 * post.rax)` are untouched!
    rw [hmem, specRespIndexMem]
    have hlen_eq : ((specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).take maxOff.toNat).length = post.rax.toNat := by
      rw [List.length_take, Nat.min_comm, hrax_toNat]
    have hrax_lt : post.rax.toNat < 2 ^ 59 := by
      rw [hrax_toNat]
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hmax
    have hshl_eq : post.rax <<< 3#64 = BitVec.ofNat 64 (8 * ((specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).take maxOff.toNat).length) := by
      rw [hlen_eq]
      apply BitVec.eq_of_toNat_eq
      have h1 : (post.rax <<< 3#64).toNat = (post.rax.toNat <<< 3) % 2 ^ 64 := rfl
      rw [h1, Nat.shiftLeft_eq]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hshl_eq]
    have htake_le : ((specIndexByte init.mem0 init.rdi n.toNat 0x0A#8).take maxOff.toNat).length ≤ maxOff.toNat := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    exact writeOffsetsU64Aux_frame_preserved init.mem0 init.rsi _ (by omega)
  · rw [hprog.1, hrax]
  · intro addr; rw [hprog.2, hmem]

/-! ### Fail-Closed Negative & Tamper-Refutation Theorems -/

/-- 1-bit delimiter tamper (`0x0A -> 0x0B`) is rejected fail-closed by `validateRespIndexMatch`. -/
theorem resp_index_tamper_delim_rejected :
    validateRespIndexMatch (buildRespIndexBytes { delim := 0x0B#8 }) 0x0A#8 = false := by
  decide

/-- 1-bit delimiter tamper (`0x0A -> 0x0B`) is rejected fail-closed by `validateRespIndexBtvMatch`
against `respIndexLfProg 0`. -/
theorem resp_index_btv_tamper_delim_rejected :
    validateRespIndexBtvMatch (buildRespIndexBytes { delim := 0x0B#8 }) (respIndexLfProg 0) = false := by
  decide

/-- **Mathematical Refutation of 1-bit Delimiter Tamper (`0x0A -> 0x0B`)**:
For EVERY fuel function `fuelFn : Nat → Nat`, the tampered `0x0B` binary does NOT satisfy
`memAbiRefinesRespIndexUnboundedProg` against `respIndexLfProg 0` (witnessed on `n = 1`,
`max_offsets = 1`, `mem0 = const 0x0A`: the `0x0B` binary returns `0` while `respIndexLfProg 0`
returns `1`). -/
theorem resp_index_tamper_delim_mathematically_refuted :
    ∀ fuelFn : Nat → Nat,
      ¬ memAbiRefinesRespIndexUnboundedProg (buildRespIndexBytes { delim := 0x0B#8 }) (respIndexLfProg 0) fuelFn := by
  intro fuelFn href
  let init : MemAbiInitState :=
    { rdi := 0x1000#64, rsi := 0x2000#64, rdx := 1#64, rcx := 1#64,
      r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      rsp0 := 0x8000#64, rax0 := 0#64, retAddr := 0xDEAD#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      readable := [(0x1000#64, 1#64)],
      mem0 := fun _ => 0x0A }
  have hpre : respIndexPrecond init 1#64 1#64 := by
    refine ⟨rfl, rfl, by decide, by decide, rfl, by decide, by decide, by decide⟩
  rcases href init (fun _ => 0#512) (fun _ => 0#64) 1#64 1#64 hpre with ⟨post1, hex1, hrax1, _⟩
  rcases resp_index_avx512_exec_correct { delim := 0x0B#8 } init (fun _ => 0#512) (fun _ => 0#64) 1#64 1#64 hpre with
    ⟨post2, hex2, hrax2, _⟩
  rw [execRespIndexAbi_of_decode (decodeRespIndexProgram_buildRespIndexBytes { delim := 0x0B#8 })] at hex1 hex2
  have h1n : (1#64).toNat = 1 := rfl
  rw [h1n] at hex1 hex2
  have hdet : post1 = post2 := by
    by_cases hle : fuelFn 1 ≤ respIndexLinearFuel 1
    · have h1' := execRespIndexLoop_fuel_mono hle hex1
      rw [h1'] at hex2; exact Option.some.inj hex2
    · have h2' := execRespIndexLoop_fuel_mono (Nat.le_of_not_ge hle) hex2
      rw [hex1] at h2'; exact Option.some.inj h2'
  subst hdet
  have hspec_lf := extractDelimiterIndexerProg_sound (prog := respIndexLfProg 0) (delim := 0x0A#8)
    rfl init 1#64 1#64 hpre
  have hval1 : post1.rax = 1#64 := by
    rw [hrax1]; simp only [evalMemProgramUnboundedRespSpec, hspec_lf.1]
    decide
  have hval2 : post1.rax = 0#64 := by
    rw [hrax2]; decide
  rw [hval1] at hval2
  exact absurd hval2 (by decide)

/-- First 35 bytes of the EVEX-mutated binary (byte `0x1A` flipped `0x62 -> 0x63`). -/
def mutatedEvexPrefix35 : List UInt8 :=
  respIndexSeg0 ++ [0x0A, 0x00, 0x00, 0x00, 0x63, 0xD2, 0x7D, 0x48, 0x7A, 0xC0, 0x45, 0x31, 0xC9]

/-- Mutated EVEX prefix byte (`0x62 -> 0x63` at offset `0x1A`) is rejected fail-closed by BOTH
`extractRespIndexParams` AND `decodeRespIndexProgram`. -/
def mutatedEvexRespIndexBytes : List UInt8 :=
  mutatedEvexPrefix35 ++ respIndexSeg1.drop 12

theorem resp_index_mutated_evex_extract_rejected :
    extractRespIndexParams mutatedEvexRespIndexBytes = none := by
  decide

private theorem mutatedEvex_len : mutatedEvexRespIndexBytes.length = 191 := by
  unfold mutatedEvexRespIndexBytes
  rw [List.length_append, List.length_drop]
  have h35 : mutatedEvexPrefix35.length = 35 := by decide
  have h1 : respIndexSeg1.length = 168 := by
    unfold respIndexSeg1
    simp only [List.length_append]
    decide
  omega

private theorem mutatedEvex_getByteAt_lt35 (i : Nat) (hi : i < 35) :
    getByteAt mutatedEvexRespIndexBytes.toArray i = mutatedEvexPrefix35[i]? := by
  have h35 : mutatedEvexPrefix35.length = 35 := by decide
  unfold getByteAt
  rw [List.getElem?_toArray]
  unfold mutatedEvexRespIndexBytes
  rw [List.getElem?_append_left (by omega)]

private theorem mutatedEvex_dec0 :
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) 0 = some ⟨0, 2, .xor32RR .rax .rax⟩ := rfl
private theorem mutatedEvex_dec1 :
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) 2 = some ⟨2, 5, .test64RR .rdx .rdx⟩ := rfl
private theorem mutatedEvex_dec2 :
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) 5 = some ⟨5, 11, .jcc .le 0xBE⟩ := rfl
private theorem mutatedEvex_dec3 :
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) 11 = some ⟨11, 14, .test64RR .rcx .rcx⟩ := rfl
private theorem mutatedEvex_dec4 :
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) 14 = some ⟨14, 20, .jcc .le 0xBE⟩ := rfl
private theorem mutatedEvex_dec5 :
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) 20 = some ⟨20, 26, .mov32RI .r8 10#32⟩ := rfl

private theorem decode_at_0x63_none (g : Nat → Option UInt8) (pc : Nat) (h : g pc = some 0x63) :
    decodeRespIndexInstrWith g pc = none := by
  unfold decodeRespIndexInstrWith
  rw [h]
  simp only [Bind.bind, Option.bind, decodeLegacyWith]
  have hf : (UInt8.toNat 99 / 16 == 4) = false := rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte, h]
  rfl

private theorem mutatedEvex_decodeAt_eq (pc : Nat) (hpc : pc + 12 ≤ 35) :
    decodeRespIndexInstrAtArr mutatedEvexRespIndexBytes.toArray pc =
    decodeRespIndexInstrWith (fun i => mutatedEvexPrefix35[i]?) pc := by
  unfold decodeRespIndexInstrAtArr
  exact decodeRespIndexInstrWith_congr (fun k hk => mutatedEvex_getByteAt_lt35 (pc + k) (by omega))

private theorem mutatedEvex_decodeAt26_none :
    decodeRespIndexInstrAtArr mutatedEvexRespIndexBytes.toArray 26 = none := by
  unfold decodeRespIndexInstrAtArr
  apply decode_at_0x63_none
  rw [mutatedEvex_getByteAt_lt35 26 (by omega)]
  rfl

private theorem decodeLoop_mutated_aux (arr : Array UInt8) (hsz : arr.size = 191)
    (h0 : decodeRespIndexInstrAtArr arr 0 = some ⟨0, 2, .xor32RR .rax .rax⟩)
    (h1 : decodeRespIndexInstrAtArr arr 2 = some ⟨2, 5, .test64RR .rdx .rdx⟩)
    (h2 : decodeRespIndexInstrAtArr arr 5 = some ⟨5, 11, .jcc .le 0xBE⟩)
    (h3 : decodeRespIndexInstrAtArr arr 11 = some ⟨11, 14, .test64RR .rcx .rcx⟩)
    (h4 : decodeRespIndexInstrAtArr arr 14 = some ⟨14, 20, .jcc .le 0xBE⟩)
    (h5 : decodeRespIndexInstrAtArr arr 20 = some ⟨20, 26, .mov32RI .r8 10#32⟩)
    (h6 : decodeRespIndexInstrAtArr arr 26 = none) :
    decodeRespIndexProgLoop arr arr.size 0 = none := by
  rw [hsz]
  simp only [decodeRespIndexProgLoop, hsz, h0, h1, h2, h3, h4, h5, h6]
  decide

theorem resp_index_mutated_evex_decode_rejected :
    decodeRespIndexProgram mutatedEvexRespIndexBytes = none := by
  unfold decodeRespIndexProgram
  apply decodeLoop_mutated_aux mutatedEvexRespIndexBytes.toArray
  · rw [List.size_toArray]; exact mutatedEvex_len
  · rw [mutatedEvex_decodeAt_eq 0 (by omega)]; exact mutatedEvex_dec0
  · rw [mutatedEvex_decodeAt_eq 2 (by omega)]; exact mutatedEvex_dec1
  · rw [mutatedEvex_decodeAt_eq 5 (by omega)]; exact mutatedEvex_dec2
  · rw [mutatedEvex_decodeAt_eq 11 (by omega)]; exact mutatedEvex_dec3
  · rw [mutatedEvex_decodeAt_eq 14 (by omega)]; exact mutatedEvex_dec4
  · rw [mutatedEvex_decodeAt_eq 20 (by omega)]; exact mutatedEvex_dec5
  · exact mutatedEvex_decodeAt26_none

/-- Direct fail-closed memory-safety theorem: masked `vmovdqu8 zmm1 {k2}{z}, [rdi + r9]`
with an active opmask lane past the authorized readable span `[input, input + n)` faults
(`fault = true`)! -/
theorem resp_index_oob_masked_load_faults (st : Avx2State)
    (hrdi : st.rdi = 0x1000#64) (hr9 : st.r9 = 0#64)
    (hk2 : getKreg st .k2 = 0x03#64)
    (hread : st.readable = [(0x1000#64, 1#64)])
    (hwr : st.writable = []) :
    ∃ st', execRespIndexInstr st
      (.evexVmovdqu8Load .ymm1 { base := some .rdi, index := some .r9, scale := 1, disp := 0#64 } (some .k2) true) =
      some st' ∧ st'.fault = true := by
  have hfa : allMaskedLanesReadable (0x1000#64 + 0#64 * 1#64 + 0#64) 0x03#64 [(0x1000#64, 1#64)] = false := by
    decide
  refine ⟨{ st with fault := true }, ?_, rfl⟩
  simp only [execRespIndexInstr, evalAvx2Addr, getGpr64, hrdi, hr9, hk2, hread, hwr,
    List.append_nil, hfa, Bool.false_eq_true, ↓reduceIte]

/-- Direct fail-closed memory-safety theorem: `mov [rsi + 8*rax], r11` past the authorized
writable span `[out_offsets, out_offsets + 8 * max_offsets)` faults (`fault = true`)! -/
theorem resp_index_oob_store64_faults (st : Avx2State)
    (hrsi : st.rsi = 0x2000#64) (hrax : st.rax = 1#64)
    (hwr : st.writable = [(0x2000#64, 8#64)]) :
    ∃ st', execRespIndexInstr st
      (.store64 { base := some .rsi, index := some .rax, scale := 8, disp := 0#64 } .r11) =
      some st' ∧ st'.fault = true := by
  have hfa : inAnyRangeSpanB (0x2000#64 + 1#64 * 8#64 + 0#64) 8 [(0x2000#64, 8#64)] = false := by
    decide
  refine ⟨_, rfl, ?_⟩
  simp only [evalAvx2Addr, getGpr64, hrsi, hrax, hwr, hfa]
  simp

end X86_64RespIndexSem

