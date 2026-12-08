/-
  NobleRfc8439FullAlgByteProof.lean
  =================================
  Breaking the Full Algebraic + Machine-Byte Loop Proof Wall:
  Pure Lean 4.35 end-to-end mathematical equivalence connecting the REAL 4,226-byte
  x86-64 machine code of `kernels/crypto/chacha20_block.nssa` (`chacha20BlockChunks.flatten`)
  directly to IETF RFC 8439 `NobleRfc8439Sem.chacha20Block` across all 20 rounds (10 double-rounds,
  quarter-round bit-vector algebra, initial-state addition, and little-endian byte serialization),
  PLUS a concrete RFC 8439 §2.3.2 64-byte vector theorem directly on x86-64 machine execution!

  Verification Discipline:
  - Imports `X86_64StoreWorldSem`, `NobleRfc8439Sem`, `NobleOptionBTactics`, and
    `NobleRfc8439LoopByteProof` strictly read-only.
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem
import NobleRfc8439Sem
import NobleOptionBTactics
import NobleRfc8439LoopByteProof

namespace NobleRfc8439FullAlgByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleRfc8439Sem
open NobleOptionBTactics
open NobleRfc8439LoopByteProof

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Memory-to-Spec Bridges (`readWordNat`, `readStateFromMem`,
               `readKeyBytes`, `readNonceBytes`, `readBlockBytes`, `DisjointSpan`)
    ============================================================================ -/

/-- Pairwise address disjointness between two contiguous byte spans `[b1..b1+n1)` and `[b2..b2+n2)`. -/
def DisjointSpan (b1 : BitVec 64) (n1 : Nat) (b2 : BitVec 64) (n2 : Nat) : Prop :=
  ∀ i j : Nat, i < n1 → j < n2 → b1 + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 j

/-- Read the `idx`-th little-endian `u32` word from memory starting at `base` as a `Nat`. -/
def readWordNat (m : Mem) (base : BitVec 64) (idx : Nat) : Nat :=
  (readU32 m (base + BitVec.ofNat 64 (4 * idx))).toNat

/-- Read a 16-word ChaCha20 state matrix from 64 consecutive little-endian bytes at `base`. -/
def readStateFromMem (m : Mem) (base : BitVec 64) : ChaChaState where
  s0  := readWordNat m base 0
  s1  := readWordNat m base 1
  s2  := readWordNat m base 2
  s3  := readWordNat m base 3
  s4  := readWordNat m base 4
  s5  := readWordNat m base 5
  s6  := readWordNat m base 6
  s7  := readWordNat m base 7
  s8  := readWordNat m base 8
  s9  := readWordNat m base 9
  s10 := readWordNat m base 10
  s11 := readWordNat m base 11
  s12 := readWordNat m base 12
  s13 := readWordNat m base 13
  s14 := readWordNat m base 14
  s15 := readWordNat m base 15

/-- Read `n` consecutive bytes starting at `base` as a `List Nat` (each element `< 256`). -/
def readBytesNatAux (m : Mem) (base : BitVec 64) (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (m (base + BitVec.ofNat 64 start)).toNat :: readBytesNatAux m base (start + 1) k

/-- Read 32-byte ChaCha20 key from `ctx[0..32)`. -/
def readKeyBytes (m : Mem) (ctx : BitVec 64) : List Nat :=
  readBytesNatAux m ctx 0 32

/-- Read 12-byte ChaCha20 nonce from `ctx[32..44)`. -/
def readNonceBytes (m : Mem) (ctx : BitVec 64) : List Nat :=
  readBytesNatAux m ctx 32 12

/-- Read 64-byte ChaCha20 output block from `base[0..64)`. -/
def readBlockBytes (m : Mem) (base : BitVec 64) : List Nat :=
  readBytesNatAux m base 0 64

/-! ### Fundamental `BitVec 64` Offset & `readU32`/`writeU32` Lemmas -/

private theorem bv64_add_ofNat_assoc (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv64_add_ne_of_lt {base : BitVec 64} {i j : Nat}
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hnat
  have hlt := base.isLt
  omega

private theorem writeU8Bv_eq (m : Mem) (addr : BitVec 64) (v : BitVec 8) :
    writeU8Bv m addr v addr = UInt8.ofBitVec v := by
  simp [writeU8Bv, writeU8]

private theorem writeU8Bv_ne (m : Mem) {a1 a2 : BitVec 64} (v : BitVec 8) (hne : a1 ≠ a2) :
    writeU8Bv m a2 v a1 = m a1 := by
  simp [writeU8Bv, writeU8, beq_false_of_ne hne]

private theorem writeU32_outside (m : Mem) (a1 a2 : BitVec 64) (v : BitVec 32)
    (h : ∀ j : Nat, j < 4 → a1 ≠ a2 + BitVec.ofNat 64 j) :
    writeU32 m a2 v a1 = m a1 := by
  have h0 : a1 ≠ a2 := by simpa [BitVec.add_zero] using h 0 (by decide)
  have h1 : a1 ≠ a2 + 1#64 := h 1 (by decide)
  have h2 : a1 ≠ a2 + 2#64 := h 2 (by decide)
  have h3 : a1 ≠ a2 + 3#64 := h 3 (by decide)
  unfold writeU32
  rw [writeU8Bv_ne _ _ h3, writeU8Bv_ne _ _ h2, writeU8Bv_ne _ _ h1, writeU8Bv_ne _ _ h0]

private theorem writeU32_byte0 (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    writeU32 m addr v addr = UInt8.ofBitVec (BitVec.extractLsb' 0 8 v) := by
  have h1 : addr ≠ addr + 1#64 := by
    have h := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 1) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h; exact h
  have h2 : addr ≠ addr + 2#64 := by
    have h := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 2) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h; exact h
  have h3 : addr ≠ addr + 3#64 := by
    have h := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 3) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h; exact h
  unfold writeU32
  rw [writeU8Bv_ne _ _ h3, writeU8Bv_ne _ _ h2, writeU8Bv_ne _ _ h1, writeU8Bv_eq]

private theorem writeU32_byte1 (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    writeU32 m addr v (addr + 1#64) = UInt8.ofBitVec (BitVec.extractLsb' 8 8 v) := by
  have h2 : addr + 1#64 ≠ addr + 2#64 :=
    bv64_add_ne_of_lt (base := addr) (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have h3 : addr + 1#64 ≠ addr + 3#64 :=
    bv64_add_ne_of_lt (base := addr) (i := 1) (j := 3) (by decide) (by decide) (by decide)
  unfold writeU32
  rw [writeU8Bv_ne _ _ h3, writeU8Bv_ne _ _ h2, writeU8Bv_eq]

private theorem writeU32_byte2 (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    writeU32 m addr v (addr + 2#64) = UInt8.ofBitVec (BitVec.extractLsb' 16 8 v) := by
  have h3 : addr + 2#64 ≠ addr + 3#64 :=
    bv64_add_ne_of_lt (base := addr) (i := 2) (j := 3) (by decide) (by decide) (by decide)
  unfold writeU32
  rw [writeU8Bv_ne _ _ h3, writeU8Bv_eq]

private theorem writeU32_byte3 (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    writeU32 m addr v (addr + 3#64) = UInt8.ofBitVec (BitVec.extractLsb' 24 8 v) := by
  unfold writeU32
  rw [writeU8Bv_eq]

private theorem getLsbD_zext32_shl (b : BitVec 8) (k bit : Nat) (hk : k < 32) (hbit : bit < 32) :
    (BitVec.zeroExtend 32 b <<< BitVec.ofNat 32 k).getLsbD bit =
      if k ≤ bit ∧ bit < k + 8 then b.getLsbD (bit - k) else false := by
  simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]
  by_cases h : k ≤ bit ∧ bit < k + 8
  · have h1 : decide (bit < k) = false := decide_eq_false (by omega)
    simp [h, hbit, h1]
  · simp only [h, ↓reduceIte]
    by_cases hlt : bit < k
    · simp [decide_eq_true hlt]
    · have hge : 8 ≤ bit - k := by omega
      simp [hbit, show ¬(bit < k) by omega, BitVec.getLsbD_of_ge b (bit - k) hge]

private theorem readU32_writeU32_same (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    readU32 (writeU32 m addr v) addr = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simp only [readU32, writeU32_byte0, writeU32_byte1, writeU32_byte2, writeU32_byte3,
    UInt8.toBitVec_ofBitVec, BitVec.getLsbD_or]
  rw [getLsbD_zext32_shl _ 8 bit (by omega) hbit,
      getLsbD_zext32_shl _ 16 bit (by omega) hbit,
      getLsbD_zext32_shl _ 24 bit (by omega) hbit]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  have hsplit : bit < 8 ∨ (8 ≤ bit ∧ bit < 16) ∨ (16 ≤ bit ∧ bit < 24) ∨ (24 ≤ bit ∧ bit < 32) := by omega
  rcases hsplit with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h0, hbit, show ¬(8 ≤ bit ∧ bit < 16) by omega, show ¬(16 ≤ bit ∧ bit < 24) by omega,
          show ¬(24 ≤ bit) by omega]
  · simp [h1, h2, hbit, show ¬(bit < 8) by omega, show ¬(16 ≤ bit ∧ bit < 24) by omega,
          show ¬(24 ≤ bit) by omega, show bit - 8 < 8 by omega,
          show 8 + (bit - 8) = bit by omega]
  · simp [h1, h2, hbit, show ¬(bit < 8) by omega, show ¬(8 ≤ bit ∧ bit < 16) by omega,
          show ¬(24 ≤ bit) by omega, show bit - 16 < 8 by omega,
          show 16 + (bit - 16) = bit by omega]
  · simp [h1, h2, show ¬(bit < 8) by omega, show ¬(8 ≤ bit ∧ bit < 16) by omega,
          show ¬(16 ≤ bit ∧ bit < 24) by omega, show bit - 24 < 8 by omega,
          show 24 + (bit - 24) = bit by omega]

private theorem readU32_writeU32_disjoint (m : Mem) (a1 a2 : BitVec 64) (v : BitVec 32)
    (h : ∀ i j : Nat, i < 4 → j < 4 → a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j) :
    readU32 (writeU32 m a2 v) a1 = readU32 m a1 := by
  have hb0 : writeU32 m a2 v a1 = m a1 :=
    writeU32_outside m a1 a2 v (fun j hj => by simpa [BitVec.add_zero] using h 0 j (by decide) hj)
  have hb1 : writeU32 m a2 v (a1 + 1#64) = m (a1 + 1#64) :=
    writeU32_outside m (a1 + 1#64) a2 v (fun j hj => h 1 j (by decide) hj)
  have hb2 : writeU32 m a2 v (a1 + 2#64) = m (a1 + 2#64) :=
    writeU32_outside m (a1 + 2#64) a2 v (fun j hj => h 2 j (by decide) hj)
  have hb3 : writeU32 m a2 v (a1 + 3#64) = m (a1 + 3#64) :=
    writeU32_outside m (a1 + 3#64) a2 v (fun j hj => h 3 j (by decide) hj)
  unfold readU32
  rw [hb0, hb1, hb2, hb3]

private theorem readWordNat_writeU32_same (m : Mem) (base : BitVec 64) (idx : Nat) (v : BitVec 32) :
    readWordNat (writeU32 m (base + BitVec.ofNat 64 (4 * idx)) v) base idx = v.toNat := by
  unfold readWordNat
  rw [readU32_writeU32_same]

private theorem readWordNat_writeU32_other_word (m : Mem) (base : BitVec 64)
    {i j : Nat} (hi : i < 64) (hj : j < 64) (hne : i ≠ j) (v : BitVec 32) :
    readWordNat (writeU32 m (base + BitVec.ofNat 64 (4 * j)) v) base i = readWordNat m base i := by
  unfold readWordNat
  rw [readU32_writeU32_disjoint]
  intro a b ha hb
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)

private theorem nat_or_mul2_eq_add (x y : Nat) :
    (2 * x + 1) ||| (2 * y) = 2 * (x ||| y) + 1 ∧
    (2 * x) ||| (2 * y) = 2 * (x ||| y) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      simp only [Nat.testBit_succ]
      rw [show (2 * x + 1) / 2 = x by omega,
          show (2 * y) / 2 = y by omega,
          show (2 * (x ||| y) + 1) / 2 = x ||| y by omega,
          Nat.testBit_or]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      simp only [Nat.testBit_succ]
      rw [show (2 * x) / 2 = x by omega,
          show (2 * y) / 2 = y by omega,
          show (2 * (x ||| y)) / 2 = x ||| y by omega,
          Nat.testBit_or]

private theorem nat_or_shift_eq_add (k : Nat) :
    ∀ a b : Nat, a < 2 ^ k → a ||| (b <<< k) = a + (b <<< k) := by
  induction k with
  | zero =>
    intro a b ha
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    intro a b ha
    have hsh : b <<< (k + 1) = 2 * (b <<< k) := by
      simp only [Nat.shiftLeft_eq, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
    rw [hsh]
    have hdiv : a / 2 < 2 ^ k := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    by_cases hodd : a % 2 = 0
    · have haEq : a = 2 * (a / 2) := by omega
      rw [haEq, (nat_or_mul2_eq_add (a / 2) (b <<< k)).2, ih (a / 2) b hdiv]
      omega
    · have haEq : a = 2 * (a / 2) + 1 := by omega
      rw [haEq, (nat_or_mul2_eq_add (a / 2) (b <<< k)).1, ih (a / 2) b hdiv]
      omega

private theorem readU32_toNat_eq_le (m : Mem) (addr : BitVec 64) :
    (readU32 m addr).toNat =
      (m addr).toNat + ((m (addr + 1#64)).toNat <<< 8)
        + ((m (addr + 2#64)).toNat <<< 16) + ((m (addr + 3#64)).toNat <<< 24) := by
  have hb0 := (m addr).toNat_lt
  have hb1 := (m (addr + 1#64)).toNat_lt
  have hb2 := (m (addr + 2#64)).toNat_lt
  have hb3 := (m (addr + 3#64)).toNat_lt
  have hz : ∀ x : UInt8, (BitVec.zeroExtend 32 x.toBitVec).toNat = x.toNat := by
    intro x
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.toNat_lt; omega)
  have hs8 : (BitVec.zeroExtend 32 (m (addr + 1#64)).toBitVec <<< 8#32).toNat =
      (m (addr + 1#64)).toNat <<< 8 := by
    change (BitVec.zeroExtend 32 (m (addr + 1#64)).toBitVec <<< (8#32 : BitVec 32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, hz]
    change (m (addr + 1#64)).toNat <<< 8 % 2 ^ 32 = (m (addr + 1#64)).toNat <<< 8
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have hs16 : (BitVec.zeroExtend 32 (m (addr + 2#64)).toBitVec <<< 16#32).toNat =
      (m (addr + 2#64)).toNat <<< 16 := by
    change (BitVec.zeroExtend 32 (m (addr + 2#64)).toBitVec <<< (16#32 : BitVec 32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, hz]
    change (m (addr + 2#64)).toNat <<< 16 % 2 ^ 32 = (m (addr + 2#64)).toNat <<< 16
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have hs24 : (BitVec.zeroExtend 32 (m (addr + 3#64)).toBitVec <<< 24#32).toNat =
      (m (addr + 3#64)).toNat <<< 24 := by
    change (BitVec.zeroExtend 32 (m (addr + 3#64)).toBitVec <<< (24#32 : BitVec 32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, hz]
    change (m (addr + 3#64)).toNat <<< 24 % 2 ^ 32 = (m (addr + 3#64)).toNat <<< 24
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  unfold readU32
  simp only [BitVec.toNat_or, hz, hs8, hs16, hs24]
  rw [nat_or_shift_eq_add 8 _ _ hb0,
      nat_or_shift_eq_add 16 _ _ (by simp only [Nat.shiftLeft_eq]; omega),
      nat_or_shift_eq_add 24 _ _ (by simp only [Nat.shiftLeft_eq]; omega)]

private theorem readBytesNatAux_getD (m : Mem) (base : BitVec 64) (start len idx : Nat)
    (hidx : idx < len) :
    (readBytesNatAux m base start len).getD idx 0 = (m (base + BitVec.ofNat 64 (start + idx))).toNat := by
  induction len generalizing start idx with
  | zero => omega
  | succ k ih =>
    cases idx with
    | zero =>
      simp [readBytesNatAux]
    | succ j =>
      simp only [readBytesNatAux, List.getD_cons_succ]
      rw [ih (start + 1) j (by omega)]
      rw [show start + 1 + j = start + (j + 1) by omega]

private theorem byteAt_readBytesNatAux (m : Mem) (base : BitVec 64) (start len idx : Nat)
    (hidx : idx < len) :
    byteAt (readBytesNatAux m base start len) idx = (m (base + BitVec.ofNat 64 (start + idx))).toNat := by
  unfold byteAt
  rw [readBytesNatAux_getD m base start len idx hidx]
  exact Nat.mod_eq_of_lt (m _).toNat_lt

private theorem readLe32_readKeyBytes (m : Mem) (ctx : BitVec 64) (i : Nat) (hi : i < 8) :
    readLe32 (readKeyBytes m ctx) (4 * i) = readWordNat m ctx i := by
  unfold readLe32 readKeyBytes readWordNat
  rw [byteAt_readBytesNatAux m ctx 0 32 (4 * i) (by omega),
      byteAt_readBytesNatAux m ctx 0 32 (4 * i + 1) (by omega),
      byteAt_readBytesNatAux m ctx 0 32 (4 * i + 2) (by omega),
      byteAt_readBytesNatAux m ctx 0 32 (4 * i + 3) (by omega),
      readU32_toNat_eq_le]
  simp only [Nat.zero_add, bv64_add_ofNat_assoc]

private theorem readLe32_readNonceBytes (m : Mem) (ctx : BitVec 64) (i : Nat) (hi : i < 3) :
    readLe32 (readNonceBytes m ctx) (4 * i) = readWordNat m ctx (8 + i) := by
  unfold readLe32 readNonceBytes readWordNat
  rw [byteAt_readBytesNatAux m ctx 32 12 (4 * i) (by omega),
      byteAt_readBytesNatAux m ctx 32 12 (4 * i + 1) (by omega),
      byteAt_readBytesNatAux m ctx 32 12 (4 * i + 2) (by omega),
      byteAt_readBytesNatAux m ctx 32 12 (4 * i + 3) (by omega),
      readU32_toNat_eq_le]
  simp only [bv64_add_ofNat_assoc]
  rw [show 32 + 4 * i = 4 * (8 + i) by omega,
      show 32 + (4 * i + 1) = 4 * (8 + i) + 1 by omega,
      show 32 + (4 * i + 2) = 4 * (8 + i) + 2 by omega,
      show 32 + (4 * i + 3) = 4 * (8 + i) + 3 by omega]

private theorem readBytesNatAux_append (m : Mem) (base : BitVec 64) (start a b : Nat) :
    readBytesNatAux m base start (a + b) =
      readBytesNatAux m base start a ++ readBytesNatAux m base (start + a) b := by
  induction a generalizing start with
  | zero => simp [readBytesNatAux]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]
    simp only [readBytesNatAux, List.cons_append]
    congr 1
    rw [ih (start + 1)]
    rw [show start + 1 + k = start + (k + 1) by omega]

private theorem readBytesNatAux_four_eq_writeLe32 (m : Mem) (base : BitVec 64) (idx : Nat) :
    readBytesNatAux m base (4 * idx) 4 = writeLe32 (readWordNat m base idx) := by
  have hb0 := (m (base + BitVec.ofNat 64 (4 * idx))).toNat_lt
  have hb1 := (m (base + BitVec.ofNat 64 (4 * idx + 1))).toNat_lt
  have hb2 := (m (base + BitVec.ofNat 64 (4 * idx + 2))).toNat_lt
  have hb3 := (m (base + BitVec.ofNat 64 (4 * idx + 3))).toNat_lt
  unfold writeLe32 readWordNat
  rw [readU32_toNat_eq_le]
  simp only [readBytesNatAux, bv64_add_ofNat_assoc, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h0 : (m (base + BitVec.ofNat 64 (4 * idx))).toNat =
      ((m (base + BitVec.ofNat 64 (4 * idx))).toNat +
       (m (base + BitVec.ofNat 64 (4 * idx + 1))).toNat * 2 ^ 8 +
       (m (base + BitVec.ofNat 64 (4 * idx + 2))).toNat * 2 ^ 16 +
       (m (base + BitVec.ofNat 64 (4 * idx + 3))).toNat * 2 ^ 24) % 256 := by omega
  have h1 : (m (base + BitVec.ofNat 64 (4 * idx + 1))).toNat =
      (((m (base + BitVec.ofNat 64 (4 * idx))).toNat +
       (m (base + BitVec.ofNat 64 (4 * idx + 1))).toNat * 2 ^ 8 +
       (m (base + BitVec.ofNat 64 (4 * idx + 2))).toNat * 2 ^ 16 +
       (m (base + BitVec.ofNat 64 (4 * idx + 3))).toNat * 2 ^ 24) / 2 ^ 8) % 256 := by omega
  have h2 : (m (base + BitVec.ofNat 64 (4 * idx + 2))).toNat =
      (((m (base + BitVec.ofNat 64 (4 * idx))).toNat +
       (m (base + BitVec.ofNat 64 (4 * idx + 1))).toNat * 2 ^ 8 +
       (m (base + BitVec.ofNat 64 (4 * idx + 2))).toNat * 2 ^ 16 +
       (m (base + BitVec.ofNat 64 (4 * idx + 3))).toNat * 2 ^ 24) / 2 ^ 16) % 256 := by omega
  have h3 : (m (base + BitVec.ofNat 64 (4 * idx + 3))).toNat =
      (((m (base + BitVec.ofNat 64 (4 * idx))).toNat +
       (m (base + BitVec.ofNat 64 (4 * idx + 1))).toNat * 2 ^ 8 +
       (m (base + BitVec.ofNat 64 (4 * idx + 2))).toNat * 2 ^ 16 +
       (m (base + BitVec.ofNat 64 (4 * idx + 3))).toNat * 2 ^ 24) / 2 ^ 24) % 256 := by omega
  rw [show 4 * idx + 1 + 1 = 4 * idx + 2 by omega,
      show 4 * idx + 2 + 1 = 4 * idx + 3 by omega]
  simp only [List.cons.injEq, and_true]
  exact ⟨h0, h1, h2, h3⟩

private theorem readBlockBytes_eq_chachaSerialize (m : Mem) (base : BitVec 64) :
    readBlockBytes m base = chachaSerialize (readStateFromMem m base) := by
  unfold readBlockBytes chachaSerialize readStateFromMem
  dsimp only
  have hsplit : ∀ k : Nat, readBytesNatAux m base (4 * k) (4 + (64 - 4 * (k + 1))) =
      readBytesNatAux m base (4 * k) 4 ++ readBytesNatAux m base (4 * (k + 1)) (64 - 4 * (k + 1)) := by
    intro k
    rw [readBytesNatAux_append, show 4 * k + 4 = 4 * (k + 1) by omega]
  have h64 : readBytesNatAux m base 0 64 =
      readBytesNatAux m base 0 4 ++ readBytesNatAux m base 4 4 ++
      readBytesNatAux m base 8 4 ++ readBytesNatAux m base 12 4 ++
      readBytesNatAux m base 16 4 ++ readBytesNatAux m base 20 4 ++
      readBytesNatAux m base 24 4 ++ readBytesNatAux m base 28 4 ++
      readBytesNatAux m base 32 4 ++ readBytesNatAux m base 36 4 ++
      readBytesNatAux m base 40 4 ++ readBytesNatAux m base 44 4 ++
      readBytesNatAux m base 48 4 ++ readBytesNatAux m base 52 4 ++
      readBytesNatAux m base 56 4 ++ readBytesNatAux m base 60 4 := by
    rw [show (64 : Nat) = 4 + 60 by decide, readBytesNatAux_append,
        show (60 : Nat) = 4 + 56 by decide, readBytesNatAux_append,
        show (56 : Nat) = 4 + 52 by decide, readBytesNatAux_append,
        show (52 : Nat) = 4 + 48 by decide, readBytesNatAux_append,
        show (48 : Nat) = 4 + 44 by decide, readBytesNatAux_append,
        show (44 : Nat) = 4 + 40 by decide, readBytesNatAux_append,
        show (40 : Nat) = 4 + 36 by decide, readBytesNatAux_append,
        show (36 : Nat) = 4 + 32 by decide, readBytesNatAux_append,
        show (32 : Nat) = 4 + 28 by decide, readBytesNatAux_append,
        show (28 : Nat) = 4 + 24 by decide, readBytesNatAux_append,
        show (24 : Nat) = 4 + 20 by decide, readBytesNatAux_append,
        show (20 : Nat) = 4 + 16 by decide, readBytesNatAux_append,
        show (16 : Nat) = 4 + 12 by decide, readBytesNatAux_append,
        show (12 : Nat) = 4 + 8 by decide, readBytesNatAux_append,
        show (8 : Nat) = 4 + 4 by decide, readBytesNatAux_append]
    simp [List.append_assoc]
  rw [h64]
  change
    readBytesNatAux m base (4 * 0) 4 ++ readBytesNatAux m base (4 * 1) 4 ++
    readBytesNatAux m base (4 * 2) 4 ++ readBytesNatAux m base (4 * 3) 4 ++
    readBytesNatAux m base (4 * 4) 4 ++ readBytesNatAux m base (4 * 5) 4 ++
    readBytesNatAux m base (4 * 6) 4 ++ readBytesNatAux m base (4 * 7) 4 ++
    readBytesNatAux m base (4 * 8) 4 ++ readBytesNatAux m base (4 * 9) 4 ++
    readBytesNatAux m base (4 * 10) 4 ++ readBytesNatAux m base (4 * 11) 4 ++
    readBytesNatAux m base (4 * 12) 4 ++ readBytesNatAux m base (4 * 13) 4 ++
    readBytesNatAux m base (4 * 14) 4 ++ readBytesNatAux m base (4 * 15) 4 = _
  simp only [readBytesNatAux_four_eq_writeLe32]

/-! ============================================================================
    SECTION 2: 64-Bit BitVec to RFC 8439 32-Bit Quarter-Round Algebra
    ============================================================================ -/

private def bvAdd32 (a b : BitVec 64) : BitVec 64 :=
  (a + b) &&& 0xffffffff#64

private def bvRotl32 (x : BitVec 64) (n : Nat) : BitVec 64 :=
  ((x <<< n) &&& 0xffffffff#64) ||| (x >>> (32 - n))

private def bvQuarterRound (a b c d : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let a := bvAdd32 a b
  let d := bvRotl32 (d ^^^ a) 16
  let c := bvAdd32 c d
  let b := bvRotl32 (b ^^^ c) 12
  let a := bvAdd32 a b
  let d := bvRotl32 (d ^^^ a) 8
  let c := bvAdd32 c d
  let b := bvRotl32 (b ^^^ c) 7
  (a, b, c, d)

private theorem bv64_and_m32_toNat (x : BitVec 64) :
    (x &&& 0xffffffff#64).toNat = x.toNat % mask32 := by
  rw [BitVec.toNat_and]
  have hm : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem bvAdd32_lt (a b : BitVec 64) : (bvAdd32 a b).toNat < mask32 := by
  unfold bvAdd32
  rw [bv64_and_m32_toNat]
  exact Nat.mod_lt _ (by decide)

private theorem bvAdd32_toNat (a b : BitVec 64) (ha : a.toNat < mask32) (hb : b.toNat < mask32) :
    (bvAdd32 a b).toNat = add32 a.toNat b.toNat := by
  unfold bvAdd32 add32
  rw [bv64_and_m32_toNat, BitVec.toNat_add]
  have hsum : a.toNat + b.toNat < 2 ^ 64 := by unfold mask32 at ha hb; omega
  rw [Nat.mod_eq_of_lt hsum]

private theorem bvXor32_lt (a b : BitVec 64) (ha : a.toNat < mask32) (hb : b.toNat < mask32) :
    (a ^^^ b).toNat < mask32 := by
  rw [BitVec.toNat_xor]
  have ha' : a.toNat < 2 ^ 32 := ha
  have hb' : b.toNat < 2 ^ 32 := hb
  exact Nat.xor_lt_two_pow ha' hb'

private theorem bvRotl32_lt (x : BitVec 64) (n : Nat) (hx : x.toNat < mask32) :
    (bvRotl32 x n).toNat < mask32 := by
  unfold bvRotl32
  rw [BitVec.toNat_or, bv64_and_m32_toNat, BitVec.toNat_ushiftRight]
  have h1 : (x <<< n).toNat % mask32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : x.toNat >>> (32 - n) < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  exact Nat.or_lt_two_pow h1 h2

private theorem bvRotl32_toNat (x : BitVec 64) (n : Nat)
    (hx : x.toNat < mask32) (hn : n ≤ 32) :
    (bvRotl32 x n).toNat = rotl32 x.toNat n := by
  unfold bvRotl32 rotl32
  rw [BitVec.toNat_or, bv64_and_m32_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hmod : x.toNat % mask32 = x.toNat := Nat.mod_eq_of_lt hx
  rw [hmod]
  congr 1
  have hpow : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn
  have hlt64 : x.toNat <<< n < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have h1 : x.toNat < 2 ^ 32 := hx
    have h2 : x.toNat * 2 ^ n < 2 ^ 32 * 2 ^ 32 := by
      calc x.toNat * 2 ^ n < 2 ^ 32 * 2 ^ n := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos n)
        _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ hpow
    exact h2
  rw [Nat.mod_eq_of_lt hlt64]

private theorem bvQuarterRound_eq_nat (a b c d : BitVec 64)
    (ha : a.toNat < mask32) (hb : b.toNat < mask32)
    (hc : c.toNat < mask32) (hd : d.toNat < mask32) :
    let r := bvQuarterRound a b c d
    (r.1.toNat, r.2.1.toNat, r.2.2.1.toNat, r.2.2.2.toNat) =
      chachaQuarterRound a.toNat b.toNat c.toNat d.toNat ∧
    r.1.toNat < mask32 ∧ r.2.1.toNat < mask32 ∧
    r.2.2.1.toNat < mask32 ∧ r.2.2.2.toNat < mask32 := by
  unfold bvQuarterRound chachaQuarterRound
  dsimp only
  let a1 := bvAdd32 a b
  let d1 := bvRotl32 (d ^^^ a1) 16
  let c1 := bvAdd32 c d1
  let b1 := bvRotl32 (b ^^^ c1) 12
  let a2 := bvAdd32 a1 b1
  let d2 := bvRotl32 (d1 ^^^ a2) 8
  let c2 := bvAdd32 c1 d2
  let b2 := bvRotl32 (b1 ^^^ c2) 7
  have ha1_lt : a1.toNat < mask32 := bvAdd32_lt a b
  have ha1_eq : a1.toNat = add32 a.toNat b.toNat := bvAdd32_toNat a b ha hb
  have hd1_lt : d1.toNat < mask32 := bvRotl32_lt (d ^^^ a1) 16 (bvXor32_lt d a1 hd ha1_lt)
  have hd1_eq : d1.toNat = rotl32 (d.toNat ^^^ add32 a.toNat b.toNat) 16 := by
    dsimp only [d1]; rw [bvRotl32_toNat (d ^^^ a1) 16 (bvXor32_lt d a1 hd ha1_lt) (by decide), BitVec.toNat_xor, ha1_eq]
  have hc1_lt : c1.toNat < mask32 := bvAdd32_lt c d1
  have hc1_eq : c1.toNat = add32 c.toNat (rotl32 (d.toNat ^^^ add32 a.toNat b.toNat) 16) := by
    dsimp only [c1]; rw [bvAdd32_toNat c d1 hc hd1_lt, hd1_eq]
  have hb1_lt : b1.toNat < mask32 := bvRotl32_lt (b ^^^ c1) 12 (bvXor32_lt b c1 hb hc1_lt)
  have hb1_eq : b1.toNat = rotl32 (b.toNat ^^^ add32 c.toNat (rotl32 (d.toNat ^^^ add32 a.toNat b.toNat) 16)) 12 := by
    dsimp only [b1]; rw [bvRotl32_toNat (b ^^^ c1) 12 (bvXor32_lt b c1 hb hc1_lt) (by decide), BitVec.toNat_xor, hc1_eq]
  have ha2_lt : a2.toNat < mask32 := bvAdd32_lt a1 b1
  have ha2_eq : a2.toNat = add32 a1.toNat b1.toNat := bvAdd32_toNat a1 b1 ha1_lt hb1_lt
  have hd2_lt : d2.toNat < mask32 := bvRotl32_lt (d1 ^^^ a2) 8 (bvXor32_lt d1 a2 hd1_lt ha2_lt)
  have hd2_eq : d2.toNat = rotl32 (d1.toNat ^^^ a2.toNat) 8 := by
    dsimp only [d2]; rw [bvRotl32_toNat (d1 ^^^ a2) 8 (bvXor32_lt d1 a2 hd1_lt ha2_lt) (by decide), BitVec.toNat_xor]
  have hc2_lt : c2.toNat < mask32 := bvAdd32_lt c1 d2
  have hc2_eq : c2.toNat = add32 c1.toNat d2.toNat := bvAdd32_toNat c1 d2 hc1_lt hd2_lt
  have hb2_lt : b2.toNat < mask32 := bvRotl32_lt (b1 ^^^ c2) 7 (bvXor32_lt b1 c2 hb1_lt hc2_lt)
  have hb2_eq : b2.toNat = rotl32 (b1.toNat ^^^ c2.toNat) 7 := by
    dsimp only [b2]; rw [bvRotl32_toNat (b1 ^^^ c2) 7 (bvXor32_lt b1 c2 hb1_lt hc2_lt) (by decide), BitVec.toNat_xor]
  refine ⟨?_, ha2_lt, hb2_lt, hc2_lt, hd2_lt⟩
  change (a2.toNat, b2.toNat, c2.toNat, d2.toNat) = _
  rw [hb2_eq, hc2_eq, hd2_eq, ha2_eq, ha1_eq, hd1_eq, hc1_eq, hb1_eq]

private theorem extract32_toNat_of_lt (x : BitVec 64) (hx : x.toNat < mask32) :
    (BitVec.extractLsb' 0 32 x).toNat = x.toNat := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt hx

/-! ============================================================================
    SECTION 3: Structural Decomposition of `chacha20BlockProg` & Slot Invariant
    ============================================================================ -/

private def algPrefix1 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair
          (.setConst 4 (0x0000000000000000#64))
          (.pair
            (.setConst 5 (0x0000000000000001#64))
            (.setConst 6 (0x0000000000000002#64))))
        (.pair
          (.setConst 7 (0x0000000000000003#64))
          (.pair
            (.setConst 8 (0x0000000000000004#64))
            (.setConst 9 (0x0000000000000006#64)))))
      (.pair
        (.pair
          (.setConst 10 (0x0000000000000007#64))
          (.pair
            (.setConst 11 (0x0000000000000008#64))
            (.setConst 12 (0x000000000000000c#64))))
        (.pair
          (.setConst 13 (0x0000000000000010#64))
          (.pair
            (.setConst 14 (0x0000000000000014#64))
            (.setConst 15 (0x0000000000000018#64))))))
    (.pair
      (.pair
        (.pair
          (.setConst 16 (0x0000000000000019#64))
          (.pair
            (.setConst 17 (0x000000000000001c#64))
            (.setConst 18 (0x0000000000000020#64))))
        (.pair
          (.setConst 19 (0x0000000000000024#64))
          (.pair
            (.setConst 20 (0x0000000000000028#64))
            (.setConst 21 (0x000000000000002c#64)))))
      (.pair
        (.pair
          (.setConst 22 (0x0000000000000030#64))
          (.pair
            (.setConst 23 (0x0000000000000034#64))
            (.setConst 24 (0x0000000000000038#64))))
        (.pair
          (.setConst 25 (0x000000000000003c#64))
          (.pair
            (.setConst 26 (0x000000000000003f#64))
            (.setConst 27 (0x0000000000000040#64))))))

private def algPrefix2 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.setConst 28 (0x0000000000000080#64))
        (.pair
          (.setConst 29 (0x00000000000000c0#64))
          (.setConst 30 (0x0000000000000400#64))))
      (.pair
        (.setConst 31 (0x00000000000003ff#64))
        (.pair
          (.setConst 32 (0x00000000ffffffff#64))
          (.setConst 33 (0x0000000061707865#64)))))
    (.pair
      (.pair
        (.setConst 34 (0x000000003320646e#64))
        (.pair
          (.setConst 35 (0x0000000079622d32#64))
          (.setConst 36 (0x000000006b206574#64))))
      (.pair
        (.binOp .add 37 0 27)
        (.pair
          (.binOp .add 38 0 28)
          (.binOp .add 39 0 29))))

private def algPrefix3 : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .add 40 1 30)
      (.pair
        (.setConst 41 (0xffffffffffffffd4#64))
        (.setConst 42 (0x0000000000000000#64))))
    (.pair
      (.setConst 43 (0x0000000000000000#64))
      (.pair
        (.binOp .eq 44 2 5)
        (.binOp .eq 45 2 6)))

private def algOpDispatch : StoreWorldStmt :=
  .ifNz 44
    (.pair
      (.copy 42 5)
      (.copy 41 27))
    (.ifNz 45
      (.pair
        (.binOp .ule 46 3 30)
        (.ifNz 46
          (.pair
            (.pair
              (.copy 43 3)
              (.binOp .add 47 3 26))
            (.pair
              (.binOp .shr 42 47 9)
              (.copy 41 3)))
          (.setConst 41 (0xffffffffffffffff#64))))
      (.nop))

private def algKeyLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 54 53 6)
      (.pair
        (.binOp .band 55 54 17)
        (.load .ram .u32 56 0 55)))
    (.pair
      (.binOp .add 57 55 13)
      (.pair
        (.binOp .band 58 57 25)
        (.store .ram .u32 38 58 56)))

private def algCopyLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 62 61 6)
      (.binOp .band 63 62 25))
    (.pair
      (.load .ram .u32 64 38 63)
      (.store .ram .u32 37 63 64))

private def algColComputeIdx : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .add 70 69 66)
        (.pair (.binOp .band 71 70 7) (.binOp .add 72 8 71)))
      (.pair
        (.binOp .add 73 69 67)
        (.pair (.binOp .band 74 73 7) (.binOp .add 75 11 74))))
    (.pair
      (.pair
        (.binOp .add 76 69 68)
        (.pair (.binOp .band 77 76 7) (.binOp .add 78 12 77)))
      (.pair
        (.pair (.binOp .shl 79 69 6) (.binOp .band 80 79 25))
        (.pair (.binOp .shl 81 72 6) (.binOp .band 82 81 25))))

private def algColLoadA : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 83 75 6) (.pair (.binOp .band 84 83 25) (.binOp .shl 85 78 6)))
    (.pair (.binOp .band 86 85 25) (.pair (.load .ram .u32 87 37 80) (.load .ram .u32 88 37 82)))

private def algColLoadB : StoreWorldStmt :=
  .pair
    (.pair (.load .ram .u32 89 37 84) (.pair (.load .ram .u32 90 37 86) (.binOp .add 91 87 88)))
    (.pair (.pair (.binOp .band 87 91 32) (.binOp .bxor 92 90 87))
      (.pair (.binOp .shl 93 92 13) (.binOp .band 94 93 32)))

private def algColLoadAndQr1 : StoreWorldStmt :=
  .pair algColLoadA algColLoadB

private def algColQr2A : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 95 92 13) (.pair (.binOp .bor 90 94 95) (.binOp .add 96 89 90)))
    (.pair (.binOp .band 89 96 32) (.pair (.binOp .bxor 97 88 89) (.binOp .shl 98 97 12)))

private def algColQr2B1 : StoreWorldStmt :=
  .pair (.binOp .band 99 98 32) (.pair (.binOp .shr 100 97 14) (.binOp .bor 88 99 100))

private def algColQr2B2 : StoreWorldStmt :=
  .pair (.pair (.binOp .add 101 87 88) (.binOp .band 87 101 32))
    (.pair (.binOp .bxor 102 90 87) (.binOp .shl 103 102 11))

private def algColQr2B : StoreWorldStmt :=
  .pair algColQr2B1 algColQr2B2

private def algColQr2And3 : StoreWorldStmt :=
  .pair algColQr2A algColQr2B

private def algColQr4a1 : StoreWorldStmt :=
  .pair (.binOp .band 104 103 32) (.pair (.binOp .shr 105 102 15) (.binOp .bor 90 104 105))

private def algColQr4a2 : StoreWorldStmt :=
  .pair (.pair (.binOp .add 106 89 90) (.binOp .band 89 106 32))
    (.pair (.binOp .bxor 107 88 89) (.binOp .shl 108 107 10))

private def algColQr4a : StoreWorldStmt :=
  .pair algColQr4a1 algColQr4a2

private def algColQr4b : StoreWorldStmt :=
  .pair (.binOp .band 109 108 32) (.pair (.binOp .shr 110 107 16) (.binOp .bor 88 109 110))

private def algColStores : StoreWorldStmt :=
  .pair
    (.pair (.store .ram .u32 37 80 87) (.store .ram .u32 37 82 88))
    (.pair (.store .ram .u32 37 84 89) (.store .ram .u32 37 86 90))

private def algColLoopBody : StoreWorldStmt :=
  .pair (.pair algColComputeIdx algColLoadAndQr1)
    (.pair algColQr2And3
      (.pair algColQr4a (.pair algColQr4b algColStores)))

private def algHalfLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .band 66 65 5)
      (.binOp .shl 67 66 5))
    (.pair
      (.binOp .add 68 66 67)
      (.forLoop 8 69 algColLoopBody))

private def algFinLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .shl 112 111 6)
        (.binOp .band 113 112 25))
      (.pair
        (.load .ram .u32 114 37 113)
        (.load .ram .u32 115 38 113)))
    (.pair
      (.pair
        (.binOp .add 116 114 115)
        (.binOp .band 117 116 32))
      (.pair
        (.store .ram .u32 39 113 117)
        (.ifNz 44
          (.store .ram .u32 1 113 117)
          (.nop))))

private def algXorLoopBody : StoreWorldStmt :=
  .pair
    (.binOp .add 120 118 119)
    (.pair
      (.binOp .ult 121 120 43)
      (.ifNz 121
        (.pair
          (.pair
            (.binOp .band 122 120 31)
            (.pair
              (.binOp .band 123 119 26)
              (.load .ram .u8 124 39 123)))
          (.pair
            (.load .ram .u8 125 1 122)
            (.pair
              (.binOp .bxor 126 125 124)
              (.store .ram .u8 40 122 126))))
        (.nop)))

private def algOuterInitPart : StoreWorldStmt :=
  .pair
    (.pair
      (.store .ram .u32 38 4 33)
      (.pair
        (.store .ram .u32 38 8 34)
        (.store .ram .u32 38 11 35)))
    (.pair
      (.pair
        (.store .ram .u32 38 12 36)
        (.forLoop 11 53 algKeyLoopBody))
      (.pair
        (.binOp .add 59 48 52)
        (.binOp .band 60 59 32)))

private def algOuterCtrNoncePart : StoreWorldStmt :=
  .pair
    (.pair (.store .ram .u32 38 22 60) (.store .ram .u32 38 23 49))
    (.pair (.store .ram .u32 38 24 50) (.store .ram .u32 38 25 51))

private def algOuterLoopBody : StoreWorldStmt :=
  .pair algOuterInitPart
    (.pair algOuterCtrNoncePart
      (.pair
        (.pair (.forLoop 13 61 algCopyLoopBody) (.forLoop 14 65 algHalfLoopBody))
        (.pair (.forLoop 13 111 algFinLoopBody)
          (.ifNz 45
            (.pair (.binOp .shl 118 52 9) (.forLoop 27 119 algXorLoopBody))
            (.nop)))))

private def algTailLoadsAndLoop : StoreWorldStmt :=
  .pair
    (.pair algOpDispatch (.pair (.load .ram .u32 48 0 21) (.load .ram .u32 49 0 18)))
    (.pair (.load .ram .u32 50 0 19)
      (.pair (.load .ram .u32 51 0 20) (.forLoop 42 52 algOuterLoopBody)))

private theorem algProg_body_eq :
    chacha20BlockProg.body =
      .pair algPrefix1 (.pair algPrefix2 (.pair algPrefix3 algTailLoadsAndLoop)) := rfl

private theorem evalSW_pair_eq (a b : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a b) e w =
      evalStoreWorldStmt [] b (evalStoreWorldStmt [] a e w).1 (evalStoreWorldStmt [] a e w).2 := rfl

private theorem sw_eval_forIter_preserves_unwritten (iterSlot s : Nat) (body : StoreWorldStmt)
    (hne : s ≠ iterSlot)
    (hstep : ∀ e w, (evalStoreWorldStmt [] body e w).1 s = e s) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] body e0 w0
        (updateSlot e1 iterSlot (i + 1#64), w1)) base k e w).1 s = e s := by
  intro base k
  induction k generalizing base with
  | zero => intro e w; rfl
  | succ k ih =>
    intro e w
    simp only [evalSWForIter]
    rw [ih (base + 1)]
    simp only [updateSlot, beq_iff_eq, hne, ↓reduceIte]
    exact hstep e w

private theorem evalSW_preserves_unwritten (s : Nat) (stmt : StoreWorldStmt)
    (h : swSlotNotWritten s stmt = true) :
    ∀ (e : SlotEnv) (w : World), (evalStoreWorldStmt [] stmt e w).1 s = e s := by
  induction stmt with
  | nop => intro e w; rfl
  | setConst dst imm =>
    intro e w; simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | copy dst src =>
    intro e w; simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | binOp op dst lhs rhs =>
    intro e w; simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | load rc lw dst base idx =>
    intro e w; simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | loadBE rc lw dst base idx =>
    intro e w; simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | store _ _ _ _ _ => intro e w; rfl
  | storeBE _ _ _ _ _ => intro e w; rfl
  | call dst calleeIdx calleeHash args =>
    intro e w; simp only [evalStoreWorldStmt]; rfl
  | callSW dst calleeIdx calleeHash args =>
    intro e w; simp only [evalStoreWorldStmt]; rfl
  | ifNz cond t eBody ihT ihE =>
    intro e w; simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]; split
    · exact ihT h.1 e w
    · exact ihE h.2 e w
  | forLoop countSlot iterSlot body ihB =>
    intro e w; simp only [swSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    rw [sw_eval_forIter_preserves_unwritten iterSlot s body (Ne.symm h.1) (ihB h.2)]
    simp only [updateSlot, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
  | pair s1 s2 ih1 ih2 =>
    intro e w; simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]; rw [ih2 h.2, ih1 h.1]

/-- Complete read-only slot invariant for `op = 1` (BLOCK) across all inner loops. -/
private structure AlgEnv (ctx io : BitVec 64) (e : SlotEnv) : Prop where
  s0  : e 0 = ctx
  s1  : e 1 = io
  s4  : e 4 = 0#64
  s5  : e 5 = 1#64
  s6  : e 6 = 2#64
  s7  : e 7 = 3#64
  s8  : e 8 = 4#64
  s10 : e 10 = 7#64
  s11 : e 11 = 8#64
  s12 : e 12 = 12#64
  s13 : e 13 = 16#64
  s14 : e 14 = 20#64
  s15 : e 15 = 24#64
  s16 : e 16 = 25#64
  s17 : e 17 = 28#64
  s22 : e 22 = 48#64
  s23 : e 23 = 52#64
  s24 : e 24 = 56#64
  s25 : e 25 = 60#64
  s32 : e 32 = 0xffffffff#64
  s33 : e 33 = 0x61707865#64
  s34 : e 34 = 0x3320646e#64
  s35 : e 35 = 0x79622d32#64
  s36 : e 36 = 0x6b206574#64
  s37 : e 37 = ctx + 64#64
  s38 : e 38 = ctx + 128#64
  s39 : e 39 = ctx + 192#64
  s44 : e 44 = 1#64
  s45 : e 45 = 0#64

private def algEnvSlots : List Nat :=
  [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45]

private theorem updateSlot_ne {e : SlotEnv} {k s : Nat} {v : BitVec 64} (hne : k ≠ s) :
    updateSlot e s v k = e k := by
  simp only [updateSlot, beq_iff_eq, hne, ↓reduceIte]

private theorem algEnv_update_fresh {ctx io : BitVec 64} {e : SlotEnv} {s : Nat} {v : BitVec 64}
    (hinv : AlgEnv ctx io e) (hnot : algEnvSlots.contains s = false) :
    AlgEnv ctx io (updateSlot e s v) := by
  have hne : ∀ k ∈ algEnvSlots, k ≠ s := by
    intro k hk heq; subst heq
    have hm : algEnvSlots.contains k = true := List.contains_iff_mem.mpr hk
    rw [hnot] at hm; cases hm
  exact {
    s0  := (updateSlot_ne (hne 0 (by decide))).trans hinv.s0
    s1  := (updateSlot_ne (hne 1 (by decide))).trans hinv.s1
    s4  := (updateSlot_ne (hne 4 (by decide))).trans hinv.s4
    s5  := (updateSlot_ne (hne 5 (by decide))).trans hinv.s5
    s6  := (updateSlot_ne (hne 6 (by decide))).trans hinv.s6
    s7  := (updateSlot_ne (hne 7 (by decide))).trans hinv.s7
    s8  := (updateSlot_ne (hne 8 (by decide))).trans hinv.s8
    s10 := (updateSlot_ne (hne 10 (by decide))).trans hinv.s10
    s11 := (updateSlot_ne (hne 11 (by decide))).trans hinv.s11
    s12 := (updateSlot_ne (hne 12 (by decide))).trans hinv.s12
    s13 := (updateSlot_ne (hne 13 (by decide))).trans hinv.s13
    s14 := (updateSlot_ne (hne 14 (by decide))).trans hinv.s14
    s15 := (updateSlot_ne (hne 15 (by decide))).trans hinv.s15
    s16 := (updateSlot_ne (hne 16 (by decide))).trans hinv.s16
    s17 := (updateSlot_ne (hne 17 (by decide))).trans hinv.s17
    s22 := (updateSlot_ne (hne 22 (by decide))).trans hinv.s22
    s23 := (updateSlot_ne (hne 23 (by decide))).trans hinv.s23
    s24 := (updateSlot_ne (hne 24 (by decide))).trans hinv.s24
    s25 := (updateSlot_ne (hne 25 (by decide))).trans hinv.s25
    s32 := (updateSlot_ne (hne 32 (by decide))).trans hinv.s32
    s33 := (updateSlot_ne (hne 33 (by decide))).trans hinv.s33
    s34 := (updateSlot_ne (hne 34 (by decide))).trans hinv.s34
    s35 := (updateSlot_ne (hne 35 (by decide))).trans hinv.s35
    s36 := (updateSlot_ne (hne 36 (by decide))).trans hinv.s36
    s37 := (updateSlot_ne (hne 37 (by decide))).trans hinv.s37
    s38 := (updateSlot_ne (hne 38 (by decide))).trans hinv.s38
    s39 := (updateSlot_ne (hne 39 (by decide))).trans hinv.s39
    s44 := (updateSlot_ne (hne 44 (by decide))).trans hinv.s44
    s45 := (updateSlot_ne (hne 45 (by decide))).trans hinv.s45
  }

private theorem algEnv_preserved {ctx io : BitVec 64} (stmt : StoreWorldStmt)
    (hall : algEnvSlots.all (fun s => swSlotNotWritten s stmt) = true) :
    ∀ (e : SlotEnv) (w : World), AlgEnv ctx io e →
      AlgEnv ctx io (evalStoreWorldStmt [] stmt e w).1 := by
  intro e w hinv
  have hnw : ∀ k ∈ algEnvSlots, swSlotNotWritten k stmt = true :=
    fun k hk => (List.all_eq_true.mp hall) k hk
  exact {
    s0  := (evalSW_preserves_unwritten 0 stmt (hnw 0 (by decide)) e w).trans hinv.s0
    s1  := (evalSW_preserves_unwritten 1 stmt (hnw 1 (by decide)) e w).trans hinv.s1
    s4  := (evalSW_preserves_unwritten 4 stmt (hnw 4 (by decide)) e w).trans hinv.s4
    s5  := (evalSW_preserves_unwritten 5 stmt (hnw 5 (by decide)) e w).trans hinv.s5
    s6  := (evalSW_preserves_unwritten 6 stmt (hnw 6 (by decide)) e w).trans hinv.s6
    s7  := (evalSW_preserves_unwritten 7 stmt (hnw 7 (by decide)) e w).trans hinv.s7
    s8  := (evalSW_preserves_unwritten 8 stmt (hnw 8 (by decide)) e w).trans hinv.s8
    s10 := (evalSW_preserves_unwritten 10 stmt (hnw 10 (by decide)) e w).trans hinv.s10
    s11 := (evalSW_preserves_unwritten 11 stmt (hnw 11 (by decide)) e w).trans hinv.s11
    s12 := (evalSW_preserves_unwritten 12 stmt (hnw 12 (by decide)) e w).trans hinv.s12
    s13 := (evalSW_preserves_unwritten 13 stmt (hnw 13 (by decide)) e w).trans hinv.s13
    s14 := (evalSW_preserves_unwritten 14 stmt (hnw 14 (by decide)) e w).trans hinv.s14
    s15 := (evalSW_preserves_unwritten 15 stmt (hnw 15 (by decide)) e w).trans hinv.s15
    s16 := (evalSW_preserves_unwritten 16 stmt (hnw 16 (by decide)) e w).trans hinv.s16
    s17 := (evalSW_preserves_unwritten 17 stmt (hnw 17 (by decide)) e w).trans hinv.s17
    s22 := (evalSW_preserves_unwritten 22 stmt (hnw 22 (by decide)) e w).trans hinv.s22
    s23 := (evalSW_preserves_unwritten 23 stmt (hnw 23 (by decide)) e w).trans hinv.s23
    s24 := (evalSW_preserves_unwritten 24 stmt (hnw 24 (by decide)) e w).trans hinv.s24
    s25 := (evalSW_preserves_unwritten 25 stmt (hnw 25 (by decide)) e w).trans hinv.s25
    s32 := (evalSW_preserves_unwritten 32 stmt (hnw 32 (by decide)) e w).trans hinv.s32
    s33 := (evalSW_preserves_unwritten 33 stmt (hnw 33 (by decide)) e w).trans hinv.s33
    s34 := (evalSW_preserves_unwritten 34 stmt (hnw 34 (by decide)) e w).trans hinv.s34
    s35 := (evalSW_preserves_unwritten 35 stmt (hnw 35 (by decide)) e w).trans hinv.s35
    s36 := (evalSW_preserves_unwritten 36 stmt (hnw 36 (by decide)) e w).trans hinv.s36
    s37 := (evalSW_preserves_unwritten 37 stmt (hnw 37 (by decide)) e w).trans hinv.s37
    s38 := (evalSW_preserves_unwritten 38 stmt (hnw 38 (by decide)) e w).trans hinv.s38
    s39 := (evalSW_preserves_unwritten 39 stmt (hnw 39 (by decide)) e w).trans hinv.s39
    s44 := (evalSW_preserves_unwritten 44 stmt (hnw 44 (by decide)) e w).trans hinv.s44
    s45 := (evalSW_preserves_unwritten 45 stmt (hnw 45 (by decide)) e w).trans hinv.s45
  }

/-! ============================================================================
    SECTION 4: Exact Algebraic Semantics of Each Inner Loop
    ============================================================================ -/

/-- Helper: memory update of 4 distinct 32-bit words in `base[0..64)` by `bvQuarterRound`. -/
private def memApplyQR (m : Mem) (base : BitVec 64) (i0 i1 i2 i3 : Nat) : Mem :=
  let a0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i0)))
  let b0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i1)))
  let c0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i2)))
  let d0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i3)))
  let (a, b, c, d) := bvQuarterRound a0 b0 c0 d0
  let m1 := writeU32 m  (base + BitVec.ofNat 64 (4 * i0)) (BitVec.extractLsb' 0 32 a)
  let m2 := writeU32 m1 (base + BitVec.ofNat 64 (4 * i1)) (BitVec.extractLsb' 0 32 b)
  let m3 := writeU32 m2 (base + BitVec.ofNat 64 (4 * i2)) (BitVec.extractLsb' 0 32 c)
  writeU32 m3 (base + BitVec.ofNat 64 (4 * i3)) (BitVec.extractLsb' 0 32 d)

private theorem memApplyQR_preserves_outside (m : Mem) (base : BitVec 64)
    {i0 i1 i2 i3 : Nat} (hi0 : i0 < 16) (hi1 : i1 < 16) (hi2 : i2 < 16) (hi3 : i3 < 16)
    (addr : BitVec 64) (hout : ∀ k : Nat, k < 64 → addr ≠ base + BitVec.ofNat 64 k) :
    memApplyQR m base i0 i1 i2 i3 addr = m addr := by
  unfold memApplyQR
  dsimp only
  rw [writeU32_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (4 * i3 + j) (by omega)),
      writeU32_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (4 * i2 + j) (by omega)),
      writeU32_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (4 * i1 + j) (by omega)),
      writeU32_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (4 * i0 + j) (by omega))]

private theorem memApplyQR_readWords (m : Mem) (base : BitVec 64)
    {i0 i1 i2 i3 : Nat}
    (hi0 : i0 < 4) (hi1 : 4 ≤ i1 ∧ i1 < 8) (hi2 : 8 ≤ i2 ∧ i2 < 12) (hi3 : 12 ≤ i3 ∧ i3 < 16) :
    let m' := memApplyQR m base i0 i1 i2 i3
    let qr := chachaQuarterRound (readWordNat m base i0) (readWordNat m base i1)
                                 (readWordNat m base i2) (readWordNat m base i3)
    readWordNat m' base i0 = qr.1 ∧
    readWordNat m' base i1 = qr.2.1 ∧
    readWordNat m' base i2 = qr.2.2.1 ∧
    readWordNat m' base i3 = qr.2.2.2 ∧
    (∀ k : Nat, k < 16 → k ≠ i0 → k ≠ i1 → k ≠ i2 → k ≠ i3 →
      readWordNat m' base k = readWordNat m base k) := by
  dsimp only
  let a0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i0)))
  let b0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i1)))
  let c0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i2)))
  let d0 := BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * i3)))
  have hz64 : ∀ v : BitVec 32, (BitVec.zeroExtend 64 v).toNat = v.toNat := by
    intro v; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
  have ha0 : a0.toNat = readWordNat m base i0 := hz64 _
  have hb0 : b0.toNat = readWordNat m base i1 := hz64 _
  have hc0 : c0.toNat = readWordNat m base i2 := hz64 _
  have hd0 : d0.toNat = readWordNat m base i3 := hz64 _
  have hltA : a0.toNat < mask32 := by rw [ha0]; exact (readU32 m _).isLt
  have hltB : b0.toNat < mask32 := by rw [hb0]; exact (readU32 m _).isLt
  have hltC : c0.toNat < mask32 := by rw [hc0]; exact (readU32 m _).isLt
  have hltD : d0.toNat < mask32 := by rw [hd0]; exact (readU32 m _).isLt
  have hqr := bvQuarterRound_eq_nat a0 b0 c0 d0 hltA hltB hltC hltD
  rw [ha0, hb0, hc0, hd0] at hqr
  rcases hqr with ⟨hEq, hlt1, hlt2, hlt3, hlt4⟩
  have h1 : (bvQuarterRound a0 b0 c0 d0).1.toNat =
      (chachaQuarterRound (readWordNat m base i0) (readWordNat m base i1)
        (readWordNat m base i2) (readWordNat m base i3)).1 := congrArg Prod.fst hEq
  have h2 : (bvQuarterRound a0 b0 c0 d0).2.1.toNat =
      (chachaQuarterRound (readWordNat m base i0) (readWordNat m base i1)
        (readWordNat m base i2) (readWordNat m base i3)).2.1 :=
    congrArg (fun p => p.2.1) hEq
  have h3 : (bvQuarterRound a0 b0 c0 d0).2.2.1.toNat =
      (chachaQuarterRound (readWordNat m base i0) (readWordNat m base i1)
        (readWordNat m base i2) (readWordNat m base i3)).2.2.1 :=
    congrArg (fun p => p.2.2.1) hEq
  have h4 : (bvQuarterRound a0 b0 c0 d0).2.2.2.toNat =
      (chachaQuarterRound (readWordNat m base i0) (readWordNat m base i1)
        (readWordNat m base i2) (readWordNat m base i3)).2.2.2 :=
    congrArg (fun p => p.2.2.2) hEq
  unfold memApplyQR
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readWordNat_writeU32_other_word _ _ (by omega) (by omega) (by omega),
        readWordNat_writeU32_other_word _ _ (by omega) (by omega) (by omega),
        readWordNat_writeU32_other_word _ _ (by omega) (by omega) (by omega),
        readWordNat_writeU32_same, extract32_toNat_of_lt _ hlt1, h1]
  · rw [readWordNat_writeU32_other_word _ _ (by omega) (by omega) (by omega),
        readWordNat_writeU32_other_word _ _ (by omega) (by omega) (by omega),
        readWordNat_writeU32_same, extract32_toNat_of_lt _ hlt2, h2]
  · rw [readWordNat_writeU32_other_word _ _ (by omega) (by omega) (by omega),
        readWordNat_writeU32_same, extract32_toNat_of_lt _ hlt3, h3]
  · rw [readWordNat_writeU32_same, extract32_toNat_of_lt _ hlt4, h4]
  · intro k hk hne0 hne1 hne2 hne3
    rw [readWordNat_writeU32_other_word _ _ (by omega) (by omega) hne3,
        readWordNat_writeU32_other_word _ _ (by omega) (by omega) hne2,
        readWordNat_writeU32_other_word _ _ (by omega) (by omega) hne1,
        readWordNat_writeU32_other_word _ _ (by omega) (by omega) hne0]

private theorem bv64_sh_7  : (7#64 : BitVec 64).toNat % 64 = 7 := rfl
private theorem bv64_sh_8  : (8#64 : BitVec 64).toNat % 64 = 8 := rfl
private theorem bv64_sh_12 : (12#64 : BitVec 64).toNat % 64 = 12 := rfl
private theorem bv64_sh_16 : (16#64 : BitVec 64).toNat % 64 = 16 := rfl
private theorem bv64_sh_20 : (20#64 : BitVec 64).toNat % 64 = 20 := rfl
private theorem bv64_sh_24 : (24#64 : BitVec 64).toNat % 64 = 24 := rfl
private theorem bv64_sh_25 : (25#64 : BitVec 64).toNat % 64 = 25 := rfl

/-- Step 1+2 of `algColLoopBody`: compute indices and load `(a0,b0,c0,d0)` + first quarter-round half. -/
private theorem algColStep_idx_load {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : AlgEnv ctx io e)
    (diag col : Nat) (hdiag : diag ≤ 1) (hcol : col < 4)
    (h66 : e 66 = BitVec.ofNat 64 diag)
    (h67 : e 67 = BitVec.ofNat 64 (2 * diag))
    (h68 : e 68 = BitVec.ofNat 64 (3 * diag))
    (h69 : e 69 = BitVec.ofNat 64 col) :
    let i1 := 4 + (col + diag) % 4
    let i2 := 8 + (col + 2 * diag) % 4
    let i3 := 12 + (col + 3 * diag) % 4
    let a0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * col)))
    let b0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * i1)))
    let c0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * i2)))
    let d0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * i3)))
    let a1 := bvAdd32 a0 b0
    let dx1 := d0 ^^^ a1
    let p := evalStoreWorldStmt [] (.pair algColComputeIdx algColLoadAndQr1) e w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = BitVec.ofNat 64 (4 * col) ∧ p.1 82 = BitVec.ofNat 64 (4 * i1) ∧
    p.1 84 = BitVec.ofNat 64 (4 * i2) ∧ p.1 86 = BitVec.ofNat 64 (4 * i3) ∧
    p.1 87 = a1 ∧ p.1 88 = b0 ∧ p.1 89 = c0 ∧ p.1 92 = dx1 ∧
    p.1 94 = (dx1 <<< 16) &&& 0xffffffff#64 := by
  have hi1 : (4#64 + ((BitVec.ofNat 64 col + BitVec.ofNat 64 diag) &&& 3#64)) =
      BitVec.ofNat 64 (4 + (col + diag) % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
    rw [Nat.mod_eq_of_lt (show col < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show diag < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show col + diag < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide),
        h3, Nat.and_two_pow_sub_one_eq_mod]
  have hi2 : (8#64 + ((BitVec.ofNat 64 col + BitVec.ofNat 64 (2 * diag)) &&& 3#64)) =
      BitVec.ofNat 64 (8 + (col + 2 * diag) % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
    rw [Nat.mod_eq_of_lt (show col < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 2 * diag < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show col + 2 * diag < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
        h3, Nat.and_two_pow_sub_one_eq_mod]
  have hi3 : (12#64 + ((BitVec.ofNat 64 col + BitVec.ofNat 64 (3 * diag)) &&& 3#64)) =
      BitVec.ofNat 64 (12 + (col + 3 * diag) % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
    rw [Nat.mod_eq_of_lt (show col < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 3 * diag < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show col + 3 * diag < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show 12 < 2 ^ 64 by decide),
        h3, Nat.and_two_pow_sub_one_eq_mod]
  have hshlMask : ∀ k : Nat, k < 16 →
      ((BitVec.ofNat 64 k <<< ((2#64 : BitVec 64).toNat % 64)) &&& 60#64) =
      BitVec.ofNat 64 (4 * k) := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  dsimp only
  let i1 := 4 + (col + diag) % 4
  let i2 := 8 + (col + 2 * diag) % 4
  let i3 := 12 + (col + 3 * diag) % 4
  have h1lt : i1 < 16 := by dsimp [i1]; omega
  have h2lt : i2 < 16 := by dsimp [i2]; omega
  have h3lt : i3 < 16 := by dsimp [i3]; omega
  have hmem0 : (evalStoreWorldStmt [] algColComputeIdx e w).2 = w := rfl
  have h75 : (evalStoreWorldStmt [] algColComputeIdx e w).1 75 = BitVec.ofNat 64 i2 := by
    simp only [algColComputeIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s7, hinv.s11, h67, h69]
    exact hi2
  have h78 : (evalStoreWorldStmt [] algColComputeIdx e w).1 78 = BitVec.ofNat 64 i3 := by
    simp only [algColComputeIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s7, hinv.s12, h68, h69]
    exact hi3
  have h80_1 : (evalStoreWorldStmt [] algColComputeIdx e w).1 80 = BitVec.ofNat 64 (4 * col) := by
    simp only [algColComputeIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s25, h69]
    exact hshlMask col (by omega)
  have h82_1 : (evalStoreWorldStmt [] algColComputeIdx e w).1 82 = BitVec.ofNat 64 (4 * i1) := by
    simp only [algColComputeIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s7, hinv.s8, hinv.s25, h66, h69]
    rw [hi1]; exact hshlMask i1 h1lt
  have hinv1 := algEnv_preserved algColComputeIdx (by decide) e w hinv
  rw [evalSW_pair_eq]
  generalize hp1 : evalStoreWorldStmt [] algColComputeIdx e w = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hmem0 h75 h78 h80_1 h82_1 hinv1
  dsimp only at hmem0 h75 h78 h80_1 h82_1 hinv1
  subst w1
  let a0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * col)))
  let b0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * i1)))
  let c0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * i2)))
  let d0 := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * i3)))
  let a1 := bvAdd32 a0 b0
  let dx1 := d0 ^^^ a1
  rw [show algColLoadAndQr1 = .pair algColLoadA algColLoadB from rfl, evalSW_pair_eq]
  have hmem2a : (evalStoreWorldStmt [] algColLoadA e1 w).2 = w := rfl
  have h80_2a : (evalStoreWorldStmt [] algColLoadA e1 w).1 80 = BitVec.ofNat 64 (4 * col) :=
    (evalSW_preserves_unwritten 80 algColLoadA (by decide) e1 w).trans h80_1
  have h82_2a : (evalStoreWorldStmt [] algColLoadA e1 w).1 82 = BitVec.ofNat 64 (4 * i1) :=
    (evalSW_preserves_unwritten 82 algColLoadA (by decide) e1 w).trans h82_1
  have h84_2a : (evalStoreWorldStmt [] algColLoadA e1 w).1 84 = BitVec.ofNat 64 (4 * i2) := by
    simp only [algColLoadA, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s6, hinv1.s25, h75]
    exact hshlMask i2 h2lt
  have h86_2a : (evalStoreWorldStmt [] algColLoadA e1 w).1 86 = BitVec.ofNat 64 (4 * i3) := by
    simp only [algColLoadA, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s6, hinv1.s25, h78]
    exact hshlMask i3 h3lt
  have h87_2a : (evalStoreWorldStmt [] algColLoadA e1 w).1 87 = a0 := by
    simp only [algColLoadA, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s37, h80_1]; rfl
  have h88_2a : (evalStoreWorldStmt [] algColLoadA e1 w).1 88 = b0 := by
    simp only [algColLoadA, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s37, h82_1]; rfl
  have hinv2a := algEnv_preserved algColLoadA (by decide) e1 w hinv1
  generalize hp2a : evalStoreWorldStmt [] algColLoadA e1 w = p2a
  rcases p2a with ⟨e2a, w2a⟩
  rw [hp2a] at hmem2a h80_2a h82_2a h84_2a h86_2a h87_2a h88_2a hinv2a
  dsimp only at hmem2a h80_2a h82_2a h84_2a h86_2a h87_2a h88_2a hinv2a
  subst w2a
  refine ⟨algEnv_preserved algColLoadB (by decide) e2a w hinv2a, rfl,
    (evalSW_preserves_unwritten 80 algColLoadB (by decide) e2a w).trans h80_2a,
    (evalSW_preserves_unwritten 82 algColLoadB (by decide) e2a w).trans h82_2a,
    (evalSW_preserves_unwritten 84 algColLoadB (by decide) e2a w).trans h84_2a,
    (evalSW_preserves_unwritten 86 algColLoadB (by decide) e2a w).trans h86_2a,
    ?_,
    (evalSW_preserves_unwritten 88 algColLoadB (by decide) e2a w).trans h88_2a,
    ?_, ?_, ?_⟩
  · simp only [algColLoadB, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2a.s32, h87_2a, h88_2a, bvAdd32]; rfl
  · simp only [algColLoadB, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2a.s37, h84_2a]; rfl
  · simp only [algColLoadB, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2a.s37, hinv2a.s32, h86_2a, h87_2a, h88_2a, bvAdd32]; rfl
  · simp only [algColLoadB, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2a.s13, hinv2a.s37, hinv2a.s32, h86_2a, h87_2a, h88_2a,
      bv64_sh_16, bvAdd32]; rfl

/-- Step 3a of `algColLoopBody`: `algColQr2A` with opaque inputs `(a1, b0, c0, dx1)`. -/
private theorem algColStep_qr2a {ctx io : BitVec 64} {e2 : SlotEnv} {w : World}
    {o0 o1 o2 o3 a1 b0 c0 dx1 : BitVec 64}
    (hinv2 : AlgEnv ctx io e2)
    (h80_2 : e2 80 = o0) (h82_2 : e2 82 = o1) (h84_2 : e2 84 = o2) (h86_2 : e2 86 = o3)
    (h87_2 : e2 87 = a1) (h88_2 : e2 88 = b0) (h89_2 : e2 89 = c0)
    (h92_2 : e2 92 = dx1) (h94_2 : e2 94 = (dx1 <<< 16) &&& 0xffffffff#64) :
    let p := evalStoreWorldStmt [] algColQr2A e2 w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = a1 ∧
    p.1 89 = bvAdd32 c0 (bvRotl32 dx1 16) ∧
    p.1 90 = bvRotl32 dx1 16 ∧
    p.1 97 = (b0 ^^^ bvAdd32 c0 (bvRotl32 dx1 16)) ∧
    p.1 98 = (b0 ^^^ bvAdd32 c0 (bvRotl32 dx1 16)) <<< 12 := by
  refine ⟨algEnv_preserved algColQr2A (by decide) e2 w hinv2, rfl,
    (evalSW_preserves_unwritten 80 algColQr2A (by decide) e2 w).trans h80_2,
    (evalSW_preserves_unwritten 82 algColQr2A (by decide) e2 w).trans h82_2,
    (evalSW_preserves_unwritten 84 algColQr2A (by decide) e2 w).trans h84_2,
    (evalSW_preserves_unwritten 86 algColQr2A (by decide) e2 w).trans h86_2,
    (evalSW_preserves_unwritten 87 algColQr2A (by decide) e2 w).trans h87_2,
    ?_, ?_, ?_, ?_⟩
  · simp only [algColQr2A, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2.s13, hinv2.s32, h89_2, h92_2, h94_2,
      bv64_sh_16, bvAdd32, bvRotl32, Nat.reduceSub]
  · simp only [algColQr2A, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2.s13, h92_2, h94_2,
      bv64_sh_16, bvRotl32, Nat.reduceSub]
  · simp only [algColQr2A, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2.s13, hinv2.s32, h88_2, h89_2, h92_2, h94_2,
      bv64_sh_16, bvAdd32, bvRotl32, Nat.reduceSub]
  · simp only [algColQr2A, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2.s12, hinv2.s13, hinv2.s32, h88_2, h89_2, h92_2, h94_2,
      bv64_sh_12, bv64_sh_16, bvAdd32, bvRotl32, Nat.reduceSub]

/-- Step 3b1: `algColQr2B1` (3 stmts) computes `b1 = bvRotl32 bx1 12`. -/
private theorem algColStep_qr2b1 {ctx io : BitVec 64} {e3a : SlotEnv} {w : World}
    {o0 o1 o2 o3 a1 c1 d1 bx1 : BitVec 64}
    (hinv3a : AlgEnv ctx io e3a)
    (h80 : e3a 80 = o0) (h82 : e3a 82 = o1) (h84 : e3a 84 = o2) (h86 : e3a 86 = o3)
    (h87 : e3a 87 = a1) (h89 : e3a 89 = c1) (h90 : e3a 90 = d1)
    (h97 : e3a 97 = bx1) (h98 : e3a 98 = bx1 <<< 12) :
    let p := evalStoreWorldStmt [] algColQr2B1 e3a w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = a1 ∧ p.1 88 = bvRotl32 bx1 12 ∧ p.1 89 = c1 ∧ p.1 90 = d1 := by
  refine ⟨algEnv_preserved algColQr2B1 (by decide) e3a w hinv3a, rfl,
    (evalSW_preserves_unwritten 80 algColQr2B1 (by decide) e3a w).trans h80,
    (evalSW_preserves_unwritten 82 algColQr2B1 (by decide) e3a w).trans h82,
    (evalSW_preserves_unwritten 84 algColQr2B1 (by decide) e3a w).trans h84,
    (evalSW_preserves_unwritten 86 algColQr2B1 (by decide) e3a w).trans h86,
    (evalSW_preserves_unwritten 87 algColQr2B1 (by decide) e3a w).trans h87,
    ?_,
    (evalSW_preserves_unwritten 89 algColQr2B1 (by decide) e3a w).trans h89,
    (evalSW_preserves_unwritten 90 algColQr2B1 (by decide) e3a w).trans h90⟩
  simp only [algColQr2B1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv3a.s14, hinv3a.s32, h97, h98,
    bv64_sh_20, bvRotl32, Nat.reduceSub]

/-- Step 3b2: `algColQr2B2` (4 stmts) computes `a2`, `dx2`, `dx2 <<< 8` with opaque `b1`. -/
private theorem algColStep_qr2b2 {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    {o0 o1 o2 o3 a1 b1 c1 d1 : BitVec 64}
    (hinv : AlgEnv ctx io e)
    (h80 : e 80 = o0) (h82 : e 82 = o1) (h84 : e 84 = o2) (h86 : e 86 = o3)
    (h87 : e 87 = a1) (h88 : e 88 = b1) (h89 : e 89 = c1) (h90 : e 90 = d1) :
    let p := evalStoreWorldStmt [] algColQr2B2 e w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = bvAdd32 a1 b1 ∧ p.1 88 = b1 ∧ p.1 89 = c1 ∧
    p.1 102 = (d1 ^^^ bvAdd32 a1 b1) ∧ p.1 103 = (d1 ^^^ bvAdd32 a1 b1) <<< 8 := by
  refine ⟨algEnv_preserved algColQr2B2 (by decide) e w hinv, rfl,
    (evalSW_preserves_unwritten 80 algColQr2B2 (by decide) e w).trans h80,
    (evalSW_preserves_unwritten 82 algColQr2B2 (by decide) e w).trans h82,
    (evalSW_preserves_unwritten 84 algColQr2B2 (by decide) e w).trans h84,
    (evalSW_preserves_unwritten 86 algColQr2B2 (by decide) e w).trans h86,
    ?_,
    (evalSW_preserves_unwritten 88 algColQr2B2 (by decide) e w).trans h88,
    (evalSW_preserves_unwritten 89 algColQr2B2 (by decide) e w).trans h89,
    ?_, ?_⟩
  · simp only [algColQr2B2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s32, h87, h88, bvAdd32]
  · simp only [algColQr2B2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s32, h87, h88, h90, bvAdd32]
  · simp only [algColQr2B2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s11, hinv.s32, h87, h88, h90,
      bv64_sh_8, bvAdd32]

/-- Step 3b of `algColLoopBody`: `algColQr2B` composed from `algColQr2B1` + `algColQr2B2`. -/
private theorem algColStep_qr2b {ctx io : BitVec 64} {e3a : SlotEnv} {w : World}
    {o0 o1 o2 o3 a1 c1 d1 bx1 : BitVec 64}
    (hinv3a : AlgEnv ctx io e3a)
    (h80 : e3a 80 = o0) (h82 : e3a 82 = o1) (h84 : e3a 84 = o2) (h86 : e3a 86 = o3)
    (h87 : e3a 87 = a1) (h89 : e3a 89 = c1) (h90 : e3a 90 = d1)
    (h97 : e3a 97 = bx1) (h98 : e3a 98 = bx1 <<< 12) :
    let p := evalStoreWorldStmt [] algColQr2B e3a w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = bvAdd32 a1 (bvRotl32 bx1 12) ∧
    p.1 88 = bvRotl32 bx1 12 ∧
    p.1 89 = c1 ∧
    p.1 102 = (d1 ^^^ bvAdd32 a1 (bvRotl32 bx1 12)) ∧
    p.1 103 = (d1 ^^^ bvAdd32 a1 (bvRotl32 bx1 12)) <<< 8 := by
  dsimp only
  rw [show algColQr2B = .pair algColQr2B1 algColQr2B2 from rfl, evalSW_pair_eq]
  have h1 := algColStep_qr2b1 (w := w) hinv3a h80 h82 h84 h86 h87 h89 h90 h97 h98
  dsimp only at h1
  rcases h1 with ⟨hi1, hw1, h80', h82', h84', h86', h87', h88', h89', h90'⟩
  rw [hw1]
  exact algColStep_qr2b2 (w := w) hi1 h80' h82' h84' h86' h87' h88' h89' h90'

/-- Step 4a1: `algColQr4a1` (3 stmts) computes `d2 = bvRotl32 dx2 8`. -/
private theorem algColStep_qr4a1 {ctx io : BitVec 64} {e3 : SlotEnv} {w : World}
    {o0 o1 o2 o3 a2 b1 c1 dx2 : BitVec 64}
    (hinv3 : AlgEnv ctx io e3)
    (h80 : e3 80 = o0) (h82 : e3 82 = o1) (h84 : e3 84 = o2) (h86 : e3 86 = o3)
    (h87 : e3 87 = a2) (h88 : e3 88 = b1) (h89 : e3 89 = c1)
    (h102 : e3 102 = dx2) (h103 : e3 103 = dx2 <<< 8) :
    let p := evalStoreWorldStmt [] algColQr4a1 e3 w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = a2 ∧ p.1 88 = b1 ∧ p.1 89 = c1 ∧ p.1 90 = bvRotl32 dx2 8 := by
  refine ⟨algEnv_preserved algColQr4a1 (by decide) e3 w hinv3, rfl,
    (evalSW_preserves_unwritten 80 algColQr4a1 (by decide) e3 w).trans h80,
    (evalSW_preserves_unwritten 82 algColQr4a1 (by decide) e3 w).trans h82,
    (evalSW_preserves_unwritten 84 algColQr4a1 (by decide) e3 w).trans h84,
    (evalSW_preserves_unwritten 86 algColQr4a1 (by decide) e3 w).trans h86,
    (evalSW_preserves_unwritten 87 algColQr4a1 (by decide) e3 w).trans h87,
    (evalSW_preserves_unwritten 88 algColQr4a1 (by decide) e3 w).trans h88,
    (evalSW_preserves_unwritten 89 algColQr4a1 (by decide) e3 w).trans h89,
    ?_⟩
  simp only [algColQr4a1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv3.s15, hinv3.s32, h102, h103,
    bv64_sh_24, bvRotl32, Nat.reduceSub]

/-- Step 4a2: `algColQr4a2` (4 stmts) computes `c2`, `bx2`, `bx2 <<< 7` with opaque `d2`. -/
private theorem algColStep_qr4a2 {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    {o0 o1 o2 o3 a2 b1 c1 d2 : BitVec 64}
    (hinv : AlgEnv ctx io e)
    (h80 : e 80 = o0) (h82 : e 82 = o1) (h84 : e 84 = o2) (h86 : e 86 = o3)
    (h87 : e 87 = a2) (h88 : e 88 = b1) (h89 : e 89 = c1) (h90 : e 90 = d2) :
    let p := evalStoreWorldStmt [] algColQr4a2 e w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = a2 ∧ p.1 89 = bvAdd32 c1 d2 ∧ p.1 90 = d2 ∧
    p.1 107 = (b1 ^^^ bvAdd32 c1 d2) ∧ p.1 108 = (b1 ^^^ bvAdd32 c1 d2) <<< 7 := by
  refine ⟨algEnv_preserved algColQr4a2 (by decide) e w hinv, rfl,
    (evalSW_preserves_unwritten 80 algColQr4a2 (by decide) e w).trans h80,
    (evalSW_preserves_unwritten 82 algColQr4a2 (by decide) e w).trans h82,
    (evalSW_preserves_unwritten 84 algColQr4a2 (by decide) e w).trans h84,
    (evalSW_preserves_unwritten 86 algColQr4a2 (by decide) e w).trans h86,
    (evalSW_preserves_unwritten 87 algColQr4a2 (by decide) e w).trans h87,
    ?_,
    (evalSW_preserves_unwritten 90 algColQr4a2 (by decide) e w).trans h90,
    ?_, ?_⟩
  · simp only [algColQr4a2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s32, h89, h90, bvAdd32]
  · simp only [algColQr4a2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s32, h88, h89, h90, bvAdd32]
  · simp only [algColQr4a2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s10, hinv.s32, h88, h89, h90,
      bv64_sh_7, bvAdd32]

/-- Step 4 of `algColLoopBody`: `algColQr4a` composed from `algColQr4a1` + `algColQr4a2`. -/
private theorem algColStep_qr4a {ctx io : BitVec 64} {e3 : SlotEnv} {w : World}
    {o0 o1 o2 o3 a2 b1 c1 dx2 : BitVec 64}
    (hinv3 : AlgEnv ctx io e3)
    (h80 : e3 80 = o0) (h82 : e3 82 = o1) (h84 : e3 84 = o2) (h86 : e3 86 = o3)
    (h87 : e3 87 = a2) (h88 : e3 88 = b1) (h89 : e3 89 = c1)
    (h102 : e3 102 = dx2) (h103 : e3 103 = dx2 <<< 8) :
    let p := evalStoreWorldStmt [] algColQr4a e3 w
    AlgEnv ctx io p.1 ∧ p.2 = w ∧
    p.1 80 = o0 ∧ p.1 82 = o1 ∧ p.1 84 = o2 ∧ p.1 86 = o3 ∧
    p.1 87 = a2 ∧
    p.1 89 = bvAdd32 c1 (bvRotl32 dx2 8) ∧
    p.1 90 = bvRotl32 dx2 8 ∧
    p.1 107 = (b1 ^^^ bvAdd32 c1 (bvRotl32 dx2 8)) ∧
    p.1 108 = (b1 ^^^ bvAdd32 c1 (bvRotl32 dx2 8)) <<< 7 := by
  dsimp only
  rw [show algColQr4a = .pair algColQr4a1 algColQr4a2 from rfl, evalSW_pair_eq]
  have h1 := algColStep_qr4a1 (w := w) hinv3 h80 h82 h84 h86 h87 h88 h89 h102 h103
  dsimp only at h1
  rcases h1 with ⟨hi1, hw1, h80', h82', h84', h86', h87', h88', h89', h90'⟩
  rw [hw1]
  exact algColStep_qr4a2 (w := w) hi1 h80' h82' h84' h86' h87' h88' h89' h90'

/-- Step 5+6 of `algColLoopBody`: `algColQr4b` + `algColStores` with opaque inputs `(a2, c2, d2, bx2)`. -/
private theorem algColStep_qr4b_store {ctx io : BitVec 64} {e4 : SlotEnv} {w : World}
    {o0 o1 o2 o3 a2 c2 d2 bx2 : BitVec 64}
    (hinv4 : AlgEnv ctx io e4)
    (h80 : e4 80 = o0) (h82 : e4 82 = o1) (h84 : e4 84 = o2) (h86 : e4 86 = o3)
    (h87 : e4 87 = a2) (h89 : e4 89 = c2) (h90 : e4 90 = d2)
    (h107 : e4 107 = bx2) (h108 : e4 108 = bx2 <<< 7) :
    (evalStoreWorldStmt [] (.pair algColQr4b algColStores) e4 w).2.mem =
      writeU32
        (writeU32
          (writeU32
            (writeU32 w.mem ((ctx + 64#64) + o0) (BitVec.extractLsb' 0 32 a2))
            ((ctx + 64#64) + o1) (BitVec.extractLsb' 0 32 (bvRotl32 bx2 7)))
          ((ctx + 64#64) + o2) (BitVec.extractLsb' 0 32 c2))
        ((ctx + 64#64) + o3) (BitVec.extractLsb' 0 32 d2) := by
  rw [evalSW_pair_eq]
  have hmem5 : (evalStoreWorldStmt [] algColQr4b e4 w).2 = w := rfl
  have h80_5 := (evalSW_preserves_unwritten 80 algColQr4b (by decide) e4 w).trans h80
  have h82_5 := (evalSW_preserves_unwritten 82 algColQr4b (by decide) e4 w).trans h82
  have h84_5 := (evalSW_preserves_unwritten 84 algColQr4b (by decide) e4 w).trans h84
  have h86_5 := (evalSW_preserves_unwritten 86 algColQr4b (by decide) e4 w).trans h86
  have h87_5 := (evalSW_preserves_unwritten 87 algColQr4b (by decide) e4 w).trans h87
  have h88_5 : (evalStoreWorldStmt [] algColQr4b e4 w).1 88 = bvRotl32 bx2 7 := by
    simp only [algColQr4b, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv4.s16, hinv4.s32, h107, h108,
      bv64_sh_25, bvRotl32, Nat.reduceSub]
  have h89_5 := (evalSW_preserves_unwritten 89 algColQr4b (by decide) e4 w).trans h89
  have h90_5 := (evalSW_preserves_unwritten 90 algColQr4b (by decide) e4 w).trans h90
  have hinv5 := algEnv_preserved algColQr4b (by decide) e4 w hinv4
  rw [hmem5]
  simp only [algColStores, evalStoreWorldStmt, writeStoreWidth,
    hinv5.s37, h80_5, h82_5, h84_5, h86_5, h87_5, h88_5, h89_5, h90_5]

/-- Exact memory effect of `algColLoopBody` for any `diag ∈ {0, 1}` and `col ∈ {0, 1, 2, 3}`. -/
private theorem algColLoopBody_mem {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : AlgEnv ctx io e)
    (diag col : Nat) (hdiag : diag ≤ 1) (hcol : col < 4)
    (h66 : e 66 = BitVec.ofNat 64 diag)
    (h67 : e 67 = BitVec.ofNat 64 (2 * diag))
    (h68 : e 68 = BitVec.ofNat 64 (3 * diag))
    (h69 : e 69 = BitVec.ofNat 64 col) :
    (evalStoreWorldStmt [] algColLoopBody e w).2.mem =
      memApplyQR w.mem (ctx + 64#64)
        col (4 + (col + diag) % 4) (8 + (col + 2 * diag) % 4) (12 + (col + 3 * diag) % 4) := by
  unfold algColLoopBody
  rw [evalSW_pair_eq]
  have hs1 := algColStep_idx_load (w := w) hinv diag col hdiag hcol h66 h67 h68 h69
  dsimp only at hs1
  rcases hs1 with ⟨hinv2, hw2, h80_2, h82_2, h84_2, h86_2, h87_2, h88_2, h89_2, h92_2, h94_2⟩
  rw [hw2, evalSW_pair_eq, evalSW_pair_eq,
      show algColQr2And3 = .pair algColQr2A algColQr2B from rfl,
      evalSW_pair_eq (a := algColQr2A) (b := algColQr2B)]
  have hs2a := algColStep_qr2a (w := w) hinv2 h80_2 h82_2 h84_2 h86_2 h87_2 h88_2 h89_2 h92_2 h94_2
  dsimp only at hs2a
  rcases hs2a with ⟨hinv3a, hw3a, h80_3a, h82_3a, h84_3a, h86_3a, h87_3a, h89_3a, h90_3a, h97_3a, h98_3a⟩
  rw [hw3a]
  have hs2b := algColStep_qr2b (w := w) hinv3a h80_3a h82_3a h84_3a h86_3a h87_3a h89_3a h90_3a h97_3a h98_3a
  dsimp only at hs2b
  rcases hs2b with ⟨hinv3, hw3, h80_3, h82_3, h84_3, h86_3, h87_3, h88_3, h89_3, h102_3, h103_3⟩
  rw [hw3]
  have hs4a := algColStep_qr4a (w := w) hinv3 h80_3 h82_3 h84_3 h86_3 h87_3 h88_3 h89_3 h102_3 h103_3
  dsimp only at hs4a
  rcases hs4a with ⟨hinv4, hw4, h80_4, h82_4, h84_4, h86_4, h87_4, h89_4, h90_4, h107_4, h108_4⟩
  rw [hw4]
  exact algColStep_qr4b_store (w := w) hinv4 h80_4 h82_4 h84_4 h86_4 h87_4 h89_4 h90_4 h107_4 h108_4

/-- Column half-round (`diag = 0`) on `ChaChaState`. -/
private def chachaColumnRound (st : ChaChaState) : ChaChaState :=
  { s0  := (chachaQuarterRound st.s0 st.s4 st.s8 st.s12).1
    s1  := (chachaQuarterRound st.s1 st.s5 st.s9 st.s13).1
    s2  := (chachaQuarterRound st.s2 st.s6 st.s10 st.s14).1
    s3  := (chachaQuarterRound st.s3 st.s7 st.s11 st.s15).1
    s4  := (chachaQuarterRound st.s0 st.s4 st.s8 st.s12).2.1
    s5  := (chachaQuarterRound st.s1 st.s5 st.s9 st.s13).2.1
    s6  := (chachaQuarterRound st.s2 st.s6 st.s10 st.s14).2.1
    s7  := (chachaQuarterRound st.s3 st.s7 st.s11 st.s15).2.1
    s8  := (chachaQuarterRound st.s0 st.s4 st.s8 st.s12).2.2.1
    s9  := (chachaQuarterRound st.s1 st.s5 st.s9 st.s13).2.2.1
    s10 := (chachaQuarterRound st.s2 st.s6 st.s10 st.s14).2.2.1
    s11 := (chachaQuarterRound st.s3 st.s7 st.s11 st.s15).2.2.1
    s12 := (chachaQuarterRound st.s0 st.s4 st.s8 st.s12).2.2.2
    s13 := (chachaQuarterRound st.s1 st.s5 st.s9 st.s13).2.2.2
    s14 := (chachaQuarterRound st.s2 st.s6 st.s10 st.s14).2.2.2
    s15 := (chachaQuarterRound st.s3 st.s7 st.s11 st.s15).2.2.2 }

/-- Diagonal half-round (`diag = 1`) on `ChaChaState`. -/
private def chachaDiagonalRound (st : ChaChaState) : ChaChaState :=
  { s0  := (chachaQuarterRound st.s0 st.s5 st.s10 st.s15).1
    s1  := (chachaQuarterRound st.s1 st.s6 st.s11 st.s12).1
    s2  := (chachaQuarterRound st.s2 st.s7 st.s8 st.s13).1
    s3  := (chachaQuarterRound st.s3 st.s4 st.s9 st.s14).1
    s4  := (chachaQuarterRound st.s3 st.s4 st.s9 st.s14).2.1
    s5  := (chachaQuarterRound st.s0 st.s5 st.s10 st.s15).2.1
    s6  := (chachaQuarterRound st.s1 st.s6 st.s11 st.s12).2.1
    s7  := (chachaQuarterRound st.s2 st.s7 st.s8 st.s13).2.1
    s8  := (chachaQuarterRound st.s2 st.s7 st.s8 st.s13).2.2.1
    s9  := (chachaQuarterRound st.s3 st.s4 st.s9 st.s14).2.2.1
    s10 := (chachaQuarterRound st.s0 st.s5 st.s10 st.s15).2.2.1
    s11 := (chachaQuarterRound st.s1 st.s6 st.s11 st.s12).2.2.1
    s12 := (chachaQuarterRound st.s1 st.s6 st.s11 st.s12).2.2.2
    s13 := (chachaQuarterRound st.s2 st.s7 st.s8 st.s13).2.2.2
    s14 := (chachaQuarterRound st.s3 st.s4 st.s9 st.s14).2.2.2
    s15 := (chachaQuarterRound st.s0 st.s5 st.s10 st.s15).2.2.2 }

private theorem chachaDoubleRound_eq_comp (st : ChaChaState) :
    chachaDoubleRound st = chachaDiagonalRound (chachaColumnRound st) := rfl

private theorem evalSWForIter_succ (step : BitVec 64 → SlotEnv → World → SlotEnv × World)
    (base n : Nat) (e : SlotEnv) (w : World) :
    evalSWForIter step base (n + 1) e w =
      let p := step (BitVec.ofNat 64 base) e w
      evalSWForIter step (base + 1) n p.1 p.2 := rfl

private theorem algColLoopBody_preserves_env {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : AlgEnv ctx io e) : AlgEnv ctx io (evalStoreWorldStmt [] algColLoopBody e w).1 :=
  algEnv_preserved algColLoopBody (by decide) e w hinv

private theorem algColLoopBody_preserves_66 (e : SlotEnv) (w : World) :
    (evalStoreWorldStmt [] algColLoopBody e w).1 66 = e 66 :=
  evalSW_preserves_unwritten 66 algColLoopBody (by decide) e w

private theorem algColLoopBody_preserves_67 (e : SlotEnv) (w : World) :
    (evalStoreWorldStmt [] algColLoopBody e w).1 67 = e 67 :=
  evalSW_preserves_unwritten 67 algColLoopBody (by decide) e w

private theorem algColLoopBody_preserves_68 (e : SlotEnv) (w : World) :
    (evalStoreWorldStmt [] algColLoopBody e w).1 68 = e 68 :=
  evalSW_preserves_unwritten 68 algColLoopBody (by decide) e w

/-- Step-by-step unrolling of the 4-iteration inner column/diagonal loop (`col = 0, 1, 2, 3`). -/
private theorem algColLoop_4_mem {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : AlgEnv ctx io e) (diag : Nat) (hdiag : diag ≤ 1)
    (h66 : e 66 = BitVec.ofNat 64 diag)
    (h67 : e 67 = BitVec.ofNat 64 (2 * diag))
    (h68 : e 68 = BitVec.ofNat 64 (3 * diag)) :
    let base := ctx + 64#64
    let m1 := memApplyQR w.mem base 0 (4 + (0 + diag) % 4) (8 + (0 + 2 * diag) % 4) (12 + (0 + 3 * diag) % 4)
    let m2 := memApplyQR m1    base 1 (4 + (1 + diag) % 4) (8 + (1 + 2 * diag) % 4) (12 + (1 + 3 * diag) % 4)
    let m3 := memApplyQR m2    base 2 (4 + (2 + diag) % 4) (8 + (2 + 2 * diag) % 4) (12 + (2 + 3 * diag) % 4)
    let m4 := memApplyQR m3    base 3 (4 + (3 + diag) % 4) (8 + (3 + 2 * diag) % 4) (12 + (3 + 3 * diag) % 4)
    (evalStoreWorldStmt [] (.forLoop 8 69 algColLoopBody) e w).2.mem = m4 := by
  dsimp only
  simp only [evalStoreWorldStmt, hinv.s8]
  rw [show (4#64 : BitVec 64).toNat = 4 from rfl]
  -- Step 0 (col = 0)
  rw [evalSWForIter_succ]; dsimp only
  have ha0_inv := algEnv_update_fresh hinv (by decide : algEnvSlots.contains 69 = false) (v := 0#64)
  have ha0_66 : updateSlot e 69 0#64 66 = BitVec.ofNat 64 diag := (updateSlot_ne (by decide)).trans h66
  have ha0_67 : updateSlot e 69 0#64 67 = BitVec.ofNat 64 (2 * diag) := (updateSlot_ne (by decide)).trans h67
  have ha0_68 : updateSlot e 69 0#64 68 = BitVec.ofNat 64 (3 * diag) := (updateSlot_ne (by decide)).trans h68
  have hm1 := algColLoopBody_mem (w := w) ha0_inv diag 0 hdiag (by decide) ha0_66 ha0_67 ha0_68 rfl
  have hs1_inv := algColLoopBody_preserves_env (w := w) ha0_inv
  have hs1_66 := (algColLoopBody_preserves_66 _ w).trans ha0_66
  have hs1_67 := (algColLoopBody_preserves_67 _ w).trans ha0_67
  have hs1_68 := (algColLoopBody_preserves_68 _ w).trans ha0_68
  generalize hst1 : evalStoreWorldStmt [] algColLoopBody (updateSlot e 69 0#64) w = st1
  rcases st1 with ⟨s1e, s1w⟩
  rw [hst1] at hm1 hs1_inv hs1_66 hs1_67 hs1_68
  dsimp only at hm1 hs1_inv hs1_66 hs1_67 hs1_68
  -- Step 1 (col = 1)
  rw [evalSWForIter_succ]; dsimp only
  have ha1_inv := algEnv_update_fresh hs1_inv (by decide : algEnvSlots.contains 69 = false) (v := BitVec.ofNat 64 0 + 1#64)
  have ha1_66 : updateSlot s1e 69 (BitVec.ofNat 64 0 + 1#64) 66 = BitVec.ofNat 64 diag := (updateSlot_ne (by decide)).trans hs1_66
  have ha1_67 : updateSlot s1e 69 (BitVec.ofNat 64 0 + 1#64) 67 = BitVec.ofNat 64 (2 * diag) := (updateSlot_ne (by decide)).trans hs1_67
  have ha1_68 : updateSlot s1e 69 (BitVec.ofNat 64 0 + 1#64) 68 = BitVec.ofNat 64 (3 * diag) := (updateSlot_ne (by decide)).trans hs1_68
  have hm2 := algColLoopBody_mem (w := s1w) ha1_inv diag 1 hdiag (by decide) ha1_66 ha1_67 ha1_68 rfl
  have hs2_inv := algColLoopBody_preserves_env (w := s1w) ha1_inv
  have hs2_66 := (algColLoopBody_preserves_66 _ s1w).trans ha1_66
  have hs2_67 := (algColLoopBody_preserves_67 _ s1w).trans ha1_67
  have hs2_68 := (algColLoopBody_preserves_68 _ s1w).trans ha1_68
  generalize hst2 : evalStoreWorldStmt [] algColLoopBody (updateSlot s1e 69 (BitVec.ofNat 64 0 + 1#64)) s1w = st2
  rcases st2 with ⟨s2e, s2w⟩
  rw [hst2] at hm2 hs2_inv hs2_66 hs2_67 hs2_68
  dsimp only at hm2 hs2_inv hs2_66 hs2_67 hs2_68
  -- Step 2 (col = 2)
  rw [evalSWForIter_succ]; dsimp only
  have ha2_inv := algEnv_update_fresh hs2_inv (by decide : algEnvSlots.contains 69 = false) (v := BitVec.ofNat 64 (0 + 1) + 1#64)
  have ha2_66 : updateSlot s2e 69 (BitVec.ofNat 64 (0 + 1) + 1#64) 66 = BitVec.ofNat 64 diag := (updateSlot_ne (by decide)).trans hs2_66
  have ha2_67 : updateSlot s2e 69 (BitVec.ofNat 64 (0 + 1) + 1#64) 67 = BitVec.ofNat 64 (2 * diag) := (updateSlot_ne (by decide)).trans hs2_67
  have ha2_68 : updateSlot s2e 69 (BitVec.ofNat 64 (0 + 1) + 1#64) 68 = BitVec.ofNat 64 (3 * diag) := (updateSlot_ne (by decide)).trans hs2_68
  have hm3 := algColLoopBody_mem (w := s2w) ha2_inv diag 2 hdiag (by decide) ha2_66 ha2_67 ha2_68 rfl
  have hs3_inv := algColLoopBody_preserves_env (w := s2w) ha2_inv
  have hs3_66 := (algColLoopBody_preserves_66 _ s2w).trans ha2_66
  have hs3_67 := (algColLoopBody_preserves_67 _ s2w).trans ha2_67
  have hs3_68 := (algColLoopBody_preserves_68 _ s2w).trans ha2_68
  generalize hst3 : evalStoreWorldStmt [] algColLoopBody (updateSlot s2e 69 (BitVec.ofNat 64 (0 + 1) + 1#64)) s2w = st3
  rcases st3 with ⟨s3e, s3w⟩
  rw [hst3] at hm3 hs3_inv hs3_66 hs3_67 hs3_68
  dsimp only at hm3 hs3_inv hs3_66 hs3_67 hs3_68
  -- Step 3 (col = 3)
  rw [evalSWForIter_succ]; dsimp only
  have ha3_inv := algEnv_update_fresh hs3_inv (by decide : algEnvSlots.contains 69 = false) (v := BitVec.ofNat 64 (0 + 1 + 1) + 1#64)
  have ha3_66 : updateSlot s3e 69 (BitVec.ofNat 64 (0 + 1 + 1) + 1#64) 66 = BitVec.ofNat 64 diag := (updateSlot_ne (by decide)).trans hs3_66
  have ha3_67 : updateSlot s3e 69 (BitVec.ofNat 64 (0 + 1 + 1) + 1#64) 67 = BitVec.ofNat 64 (2 * diag) := (updateSlot_ne (by decide)).trans hs3_67
  have ha3_68 : updateSlot s3e 69 (BitVec.ofNat 64 (0 + 1 + 1) + 1#64) 68 = BitVec.ofNat 64 (3 * diag) := (updateSlot_ne (by decide)).trans hs3_68
  have hm4 := algColLoopBody_mem (w := s3w) ha3_inv diag 3 hdiag (by decide) ha3_66 ha3_67 ha3_68 rfl
  generalize hst4 : evalStoreWorldStmt [] algColLoopBody (updateSlot s3e 69 (BitVec.ofNat 64 (0 + 1 + 1) + 1#64)) s3w = st4
  rcases st4 with ⟨s4e, s4w⟩
  rw [hst4] at hm4
  dsimp only at hm4
  simp only [evalSWForIter]
  rw [hm4, hm3, hm2, hm1]

private theorem readState_columnRound (m : Mem) (base : BitVec 64) :
    readStateFromMem
      (memApplyQR (memApplyQR (memApplyQR (memApplyQR m base 0 4 8 12) base 1 5 9 13) base 2 6 10 14) base 3 7 11 15)
      base = chachaColumnRound (readStateFromMem m base) := by
  generalize hm1 : memApplyQR m base 0 4 8 12 = m1
  generalize hm2 : memApplyQR m1 base 1 5 9 13 = m2
  generalize hm3 : memApplyQR m2 base 2 6 10 14 = m3
  generalize hm4 : memApplyQR m3 base 3 7 11 15 = m4
  have hq0 := memApplyQR_readWords m base (i0 := 0) (i1 := 4) (i2 := 8) (i3 := 12) (by decide) (by decide) (by decide) (by decide)
  have hq1 := memApplyQR_readWords m1 base (i0 := 1) (i1 := 5) (i2 := 9) (i3 := 13) (by decide) (by decide) (by decide) (by decide)
  have hq2 := memApplyQR_readWords m2 base (i0 := 2) (i1 := 6) (i2 := 10) (i3 := 14) (by decide) (by decide) (by decide) (by decide)
  have hq3 := memApplyQR_readWords m3 base (i0 := 3) (i1 := 7) (i2 := 11) (i3 := 15) (by decide) (by decide) (by decide) (by decide)
  rw [hm1] at hq0; rw [hm2] at hq1; rw [hm3] at hq2; rw [hm4] at hq3
  rcases hq0 with ⟨c0_0, c0_4, c0_8, c0_12, rw1⟩
  rcases hq1 with ⟨c1_1, c1_5, c1_9, c1_13, rw2⟩
  rcases hq2 with ⟨c2_2, c2_6, c2_10, c2_14, rw3⟩
  rcases hq3 with ⟨c3_3, c3_7, c3_11, c3_15, rw4⟩
  have w1_1 := rw1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1_5 := rw1 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1_9 := rw1 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1_13 := rw1 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2_2 := (rw2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w2_6 := (rw2 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w2_10 := (rw2 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 10 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w2_14 := (rw2 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w3_3 := (rw3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 3 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have w3_7 := (rw3 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 7 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have w3_11 := (rw3 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 11 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have w3_15 := (rw3 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 15 (by decide) (by decide) (by decide) (by decide) (by decide)))
  rw [w1_1, w1_5, w1_9, w1_13] at c1_1 c1_5 c1_9 c1_13
  rw [w2_2, w2_6, w2_10, w2_14] at c2_2 c2_6 c2_10 c2_14
  rw [w3_3, w3_7, w3_11, w3_15] at c3_3 c3_7 c3_11 c3_15
  unfold readStateFromMem chachaColumnRound
  dsimp only
  rw [rw4 0 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 0 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 0 (by decide) (by decide) (by decide) (by decide) (by decide), c0_0,
      rw4 1 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 1 (by decide) (by decide) (by decide) (by decide) (by decide), c1_1,
      rw4 2 (by decide) (by decide) (by decide) (by decide) (by decide), c2_2, c3_3,
      rw4 4 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 4 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 4 (by decide) (by decide) (by decide) (by decide) (by decide), c0_4,
      rw4 5 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 5 (by decide) (by decide) (by decide) (by decide) (by decide), c1_5,
      rw4 6 (by decide) (by decide) (by decide) (by decide) (by decide), c2_6, c3_7,
      rw4 8 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 8 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 8 (by decide) (by decide) (by decide) (by decide) (by decide), c0_8,
      rw4 9 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 9 (by decide) (by decide) (by decide) (by decide) (by decide), c1_9,
      rw4 10 (by decide) (by decide) (by decide) (by decide) (by decide), c2_10, c3_11,
      rw4 12 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 12 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 12 (by decide) (by decide) (by decide) (by decide) (by decide), c0_12,
      rw4 13 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 13 (by decide) (by decide) (by decide) (by decide) (by decide), c1_13,
      rw4 14 (by decide) (by decide) (by decide) (by decide) (by decide), c2_14, c3_15]

private theorem readState_diagonalRound (m : Mem) (base : BitVec 64) :
    readStateFromMem
      (memApplyQR (memApplyQR (memApplyQR (memApplyQR m base 0 5 10 15) base 1 6 11 12) base 2 7 8 13) base 3 4 9 14)
      base = chachaDiagonalRound (readStateFromMem m base) := by
  generalize hm1 : memApplyQR m base 0 5 10 15 = m1
  generalize hm2 : memApplyQR m1 base 1 6 11 12 = m2
  generalize hm3 : memApplyQR m2 base 2 7 8 13 = m3
  generalize hm4 : memApplyQR m3 base 3 4 9 14 = m4
  have hq0 := memApplyQR_readWords m base (i0 := 0) (i1 := 5) (i2 := 10) (i3 := 15) (by decide) (by decide) (by decide) (by decide)
  have hq1 := memApplyQR_readWords m1 base (i0 := 1) (i1 := 6) (i2 := 11) (i3 := 12) (by decide) (by decide) (by decide) (by decide)
  have hq2 := memApplyQR_readWords m2 base (i0 := 2) (i1 := 7) (i2 := 8) (i3 := 13) (by decide) (by decide) (by decide) (by decide)
  have hq3 := memApplyQR_readWords m3 base (i0 := 3) (i1 := 4) (i2 := 9) (i3 := 14) (by decide) (by decide) (by decide) (by decide)
  rw [hm1] at hq0; rw [hm2] at hq1; rw [hm3] at hq2; rw [hm4] at hq3
  rcases hq0 with ⟨d0_0, d0_5, d0_10, d0_15, rw1⟩
  rcases hq1 with ⟨d1_1, d1_6, d1_11, d1_12, rw2⟩
  rcases hq2 with ⟨d2_2, d2_7, d2_8, d2_13, rw3⟩
  rcases hq3 with ⟨d3_3, d3_4, d3_9, d3_14, rw4⟩
  have w1_1 := rw1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1_6 := rw1 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1_11 := rw1 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w1_12 := rw1 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2_2 := (rw2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w2_7 := (rw2 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w2_8 := (rw2 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 8 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w2_13 := (rw2 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 13 (by decide) (by decide) (by decide) (by decide) (by decide))
  have w3_3 := (rw3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 3 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have w3_4 := (rw3 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 4 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have w3_9 := (rw3 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 9 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have w3_14 := (rw3 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((rw2 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (rw1 14 (by decide) (by decide) (by decide) (by decide) (by decide)))
  rw [w1_1, w1_6, w1_11, w1_12] at d1_1 d1_6 d1_11 d1_12
  rw [w2_2, w2_7, w2_8, w2_13] at d2_2 d2_7 d2_8 d2_13
  rw [w3_3, w3_4, w3_9, w3_14] at d3_3 d3_4 d3_9 d3_14
  unfold readStateFromMem chachaDiagonalRound
  dsimp only
  rw [rw4 0 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 0 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 0 (by decide) (by decide) (by decide) (by decide) (by decide), d0_0,
      rw4 1 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 1 (by decide) (by decide) (by decide) (by decide) (by decide), d1_1,
      rw4 2 (by decide) (by decide) (by decide) (by decide) (by decide), d2_2, d3_3, d3_4,
      rw4 5 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 5 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 5 (by decide) (by decide) (by decide) (by decide) (by decide), d0_5,
      rw4 6 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 6 (by decide) (by decide) (by decide) (by decide) (by decide), d1_6,
      rw4 7 (by decide) (by decide) (by decide) (by decide) (by decide), d2_7,
      rw4 8 (by decide) (by decide) (by decide) (by decide) (by decide), d2_8, d3_9,
      rw4 10 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 10 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 10 (by decide) (by decide) (by decide) (by decide) (by decide), d0_10,
      rw4 11 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 11 (by decide) (by decide) (by decide) (by decide) (by decide), d1_11,
      rw4 12 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 12 (by decide) (by decide) (by decide) (by decide) (by decide), d1_12,
      rw4 13 (by decide) (by decide) (by decide) (by decide) (by decide), d2_13, d3_14,
      rw4 15 (by decide) (by decide) (by decide) (by decide) (by decide), rw3 15 (by decide) (by decide) (by decide) (by decide) (by decide), rw2 15 (by decide) (by decide) (by decide) (by decide) (by decide), d0_15]

/-- Executing the 4-iteration inner column loop with `diag = 0` computes `chachaColumnRound`. -/
private theorem algHalfLoopBody_even {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : AlgEnv ctx io e) (k : Nat) (h65 : e 65 = BitVec.ofNat 64 (2 * k)) :
    let res := evalStoreWorldStmt [] algHalfLoopBody e w
    AlgEnv ctx io res.1 ∧
    readStateFromMem res.2.mem (ctx + 64#64) = chachaColumnRound (readStateFromMem w.mem (ctx + 64#64)) ∧
    (∀ addr : BitVec 64, (∀ j : Nat, j < 64 → addr ≠ (ctx + 64#64) + BitVec.ofNat 64 j) →
      res.2.mem addr = w.mem addr) := by
  have hdiag0 : (BitVec.ofNat 64 (2 * k) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [h1, h0, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 2 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdvd]; omega
  refine ⟨algEnv_preserved algHalfLoopBody (by decide) e w hinv, ?_, ?_⟩
  all_goals
    let e0 := (evalStoreWorldStmt [] (.pair (.binOp .band 66 65 5) (.binOp .shl 67 66 5)) e w).1
    let e1 := updateSlot e0 68 (evalScalarBinOp .add (e0 66) (e0 67))
    have he1_inv : AlgEnv ctx io e1 :=
      algEnv_update_fresh (algEnv_preserved (.pair (.binOp .band 66 65 5) (.binOp .shl 67 66 5)) (by decide) e w hinv) (by decide)
    have he1_66 : e1 66 = 0#64 := by
      simp only [e1, e0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h65, hdiag0]
    have he1_67 : e1 67 = 0#64 := by
      simp only [e1, e0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h65, hdiag0]; rfl
    have he1_68 : e1 68 = 0#64 := by
      simp only [e1, e0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h65, hdiag0]; rfl
    have hsplit : evalStoreWorldStmt [] algHalfLoopBody e w =
        evalStoreWorldStmt [] (.forLoop 8 69 algColLoopBody) e1 w := by
      unfold algHalfLoopBody; rw [evalSW_pair_eq, evalSW_pair_eq]; rfl
    have hmemEq : (evalStoreWorldStmt [] algHalfLoopBody e w).2.mem =
        memApplyQR (memApplyQR (memApplyQR (memApplyQR w.mem (ctx + 64#64) 0 4 8 12) (ctx + 64#64) 1 5 9 13) (ctx + 64#64) 2 6 10 14) (ctx + 64#64) 3 7 11 15 := by
      rw [hsplit]
      have h := algColLoop_4_mem (w := w) he1_inv 0 (by decide) he1_66 he1_67 he1_68
      simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_mod, Nat.reduceAdd, Nat.reduceMod] at h
      exact h
    rw [hmemEq]
  · exact readState_columnRound w.mem (ctx + 64#64)
  · intro addr hout
    rw [memApplyQR_preserves_outside _ (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout,
        memApplyQR_preserves_outside _ (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout,
        memApplyQR_preserves_outside _ (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout,
        memApplyQR_preserves_outside w.mem (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout]

/-- Executing the 4-iteration inner diagonal loop with `diag = 1` computes `chachaDiagonalRound`. -/
private theorem algHalfLoopBody_odd {ctx io : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : AlgEnv ctx io e) (k : Nat) (h65 : e 65 = BitVec.ofNat 64 (2 * k + 1)) :
    let res := evalStoreWorldStmt [] algHalfLoopBody e w
    AlgEnv ctx io res.1 ∧
    readStateFromMem res.2.mem (ctx + 64#64) = chachaDiagonalRound (readStateFromMem w.mem (ctx + 64#64)) ∧
    (∀ addr : BitVec 64, (∀ j : Nat, j < 64 → addr ≠ (ctx + 64#64) + BitVec.ofNat 64 j) →
      res.2.mem addr = w.mem addr) := by
  have hdiag1 : (BitVec.ofNat 64 (2 * k + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
    have h1' : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 2 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdvd]
    omega
  refine ⟨algEnv_preserved algHalfLoopBody (by decide) e w hinv, ?_, ?_⟩
  all_goals
    let e0 := (evalStoreWorldStmt [] (.pair (.binOp .band 66 65 5) (.binOp .shl 67 66 5)) e w).1
    let e1 := updateSlot e0 68 (evalScalarBinOp .add (e0 66) (e0 67))
    have he1_inv : AlgEnv ctx io e1 :=
      algEnv_update_fresh (algEnv_preserved (.pair (.binOp .band 66 65 5) (.binOp .shl 67 66 5)) (by decide) e w hinv) (by decide)
    have he1_66 : e1 66 = 1#64 := by
      simp only [e1, e0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h65, hdiag1]
    have he1_67 : e1 67 = 2#64 := by
      simp only [e1, e0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h65, hdiag1]; rfl
    have he1_68 : e1 68 = 3#64 := by
      simp only [e1, e0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h65, hdiag1]; rfl
    have hsplit : evalStoreWorldStmt [] algHalfLoopBody e w =
        evalStoreWorldStmt [] (.forLoop 8 69 algColLoopBody) e1 w := by
      unfold algHalfLoopBody; rw [evalSW_pair_eq, evalSW_pair_eq]; rfl
    have hmemEq : (evalStoreWorldStmt [] algHalfLoopBody e w).2.mem =
        memApplyQR (memApplyQR (memApplyQR (memApplyQR w.mem (ctx + 64#64) 0 5 10 15) (ctx + 64#64) 1 6 11 12) (ctx + 64#64) 2 7 8 13) (ctx + 64#64) 3 4 9 14 := by
      rw [hsplit]
      have h := algColLoop_4_mem (w := w) he1_inv 1 (by decide) he1_66 he1_67 he1_68
      simp only [Nat.add_zero, Nat.mul_one, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod] at h
      exact h
    rw [hmemEq]
  · exact readState_diagonalRound w.mem (ctx + 64#64)
  · intro addr hout
    rw [memApplyQR_preserves_outside _ (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout,
        memApplyQR_preserves_outside _ (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout,
        memApplyQR_preserves_outside _ (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout,
        memApplyQR_preserves_outside w.mem (ctx + 64#64) (by decide) (by decide) (by decide) (by decide) addr hout]

/-- **Inductive 2n-Half-Round Theorem**:
`2 * n` iterations of `algHalfLoopBody` starting at even index `2 * k` compute
EXACTLY `chacha20Rounds n` on `ctx[64..128)` while preserving all memory outside `ctx[64..128)`!
Zero 20-round unrolling in proof terms (O(1) proof size, shallow stack in `nanoda_bin`). -/
private theorem algHalfLoop_doubleRounds {ctx io : BitVec 64} (n : Nat) :
    ∀ (k : Nat) (e : SlotEnv) (w : World),
      AlgEnv ctx io e →
      e 65 = BitVec.ofNat 64 (2 * k) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] algHalfLoopBody e0 w0
        (updateSlot e1 65 (i + 1#64), w1)) (2 * k) (2 * n) e w
      AlgEnv ctx io res.1 ∧
      readStateFromMem res.2.mem (ctx + 64#64) =
        chacha20Rounds n (readStateFromMem w.mem (ctx + 64#64)) ∧
      (∀ addr : BitVec 64, (∀ j : Nat, j < 64 → addr ≠ (ctx + 64#64) + BitVec.ofNat 64 j) →
        res.2.mem addr = w.mem addr) := by
  induction n with
  | zero =>
    intro k e w hinv _
    exact ⟨hinv, rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro k e w hinv h65
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    dsimp only
    rw [h2]
    simp only [evalSWForIter]
    have heven := algHalfLoopBody_even (w := w) hinv k h65
    generalize hr1 : evalStoreWorldStmt [] algHalfLoopBody e w = r1
    rcases r1 with ⟨e1, w1⟩
    rw [hr1] at heven
    rcases heven with ⟨hinv1, hst1, hout1⟩
    have h65_1 : updateSlot e1 65 (BitVec.ofNat 64 (2 * k) + 1#64) 65 =
        BitVec.ofNat 64 (2 * k + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hinv1' := algEnv_update_fresh hinv1 (by decide : algEnvSlots.contains 65 = false)
      (v := BitVec.ofNat 64 (2 * k) + 1#64)
    have hodd := algHalfLoopBody_odd (w := w1) hinv1' k h65_1
    generalize hr2 : evalStoreWorldStmt [] algHalfLoopBody (updateSlot e1 65 (BitVec.ofNat 64 (2 * k) + 1#64)) w1 = r2
    rcases r2 with ⟨e2, w2⟩
    rw [hr2] at hodd
    rcases hodd with ⟨hinv2, hst2, hout2⟩
    have h65_2 : updateSlot e2 65 (BitVec.ofNat 64 (2 * k + 1) + 1#64) 65 =
        BitVec.ofNat 64 (2 * (k + 1)) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp [Nat.add_mod]
    have hinv2' := algEnv_update_fresh hinv2 (by decide : algEnvSlots.contains 65 = false)
      (v := BitVec.ofNat 64 (2 * k + 1) + 1#64)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have htail := ih (k + 1) (updateSlot e2 65 (BitVec.ofNat 64 (2 * k + 1) + 1#64)) w2 hinv2' h65_2
    rcases htail with ⟨hinvF, hstF, houtF⟩
    refine ⟨hinvF, ?_, ?_⟩
    · rw [hstF, hst2, hst1, ← chachaDoubleRound_eq_comp]
      rfl
    · intro addr hout
      rw [houtF addr hout, hout2 addr hout, hout1 addr hout]

/-- Key-copy loop (`for ki in 0..8`) copies `ctx[0..32)` words into `ctx[144..176)` (`p_init[16..48)`). -/
private theorem algKeyLoop_iter {ctx io : BitVec 64} :
    ∀ (base k : Nat) (_hbk : base + k ≤ 8) (e : SlotEnv) (w : World),
      AlgEnv ctx io e →
      e 53 = BitVec.ofNat 64 base →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] algKeyLoopBody e0 w0
        (updateSlot e1 53 (i + 1#64), w1)) base k e w
      AlgEnv ctx io res.1 ∧
      (∀ i : Nat, base ≤ i → i < base + k →
        readWordNat res.2.mem (ctx + 128#64) (4 + i) = readWordNat w.mem ctx i) ∧
      (∀ addr : BitVec 64,
        (∀ i : Nat, base ≤ i → i < base + k → ∀ j : Nat, j < 4 →
          addr ≠ (ctx + 128#64) + BitVec.ofNat 64 (4 * (4 + i) + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hbk e w hinv h53
    dsimp only
    simp only [evalSWForIter]
    have hsh1 : ((BitVec.ofNat 64 base <<< ((2#64 : BitVec 64).toNat % 64)) &&& 28#64) =
        BitVec.ofNat 64 (4 * base) := by
      have hb : base = 0 ∨ base = 1 ∨ base = 2 ∨ base = 3 ∨ base = 4 ∨ base = 5 ∨ base = 6 ∨ base = 7 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hsh2 : ((BitVec.ofNat 64 (4 * base) + 16#64) &&& 60#64) =
        BitVec.ofNat 64 (4 * (4 + base)) := by
      have hb : base = 0 ∨ base = 1 ∨ base = 2 ∨ base = 3 ∨ base = 4 ∨ base = 5 ∨ base = 6 ∨ base = 7 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstepMem : (evalStoreWorldStmt [] algKeyLoopBody e w).2.mem =
        writeU32 w.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * (4 + base)))
          (readU32 w.mem (ctx + BitVec.ofNat 64 (4 * base))) := by
      simp only [algKeyLoopBody, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth,
        writeStoreWidth, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s0, hinv.s6, hinv.s13, hinv.s17, hinv.s25, hinv.s38, h53]
      rw [hsh1, hsh2]
      have hext : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (readU32 w.mem (ctx + BitVec.ofNat 64 (4 * base)))) =
          readU32 w.mem (ctx + BitVec.ofNat 64 (4 * base)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
        have hlt := (readU32 w.mem (ctx + BitVec.ofNat 64 (4 * base))).isLt
        rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt hlt]
      rw [hext]
    have hinv1 := algEnv_update_fresh (algEnv_preserved algKeyLoopBody (by decide) e w hinv)
      (by decide : algEnvSlots.contains 53 = false) (v := BitVec.ofNat 64 base + 1#64)
    have h53_1 : updateSlot (evalStoreWorldStmt [] algKeyLoopBody e w).1 53 (BitVec.ofNat 64 base + 1#64) 53 =
        BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    generalize hr1 : evalStoreWorldStmt [] algKeyLoopBody e w = r1
    rcases r1 with ⟨e1, w1⟩
    rw [hr1] at hstepMem hinv1 h53_1
    dsimp only at hstepMem hinv1 h53_1
    have htail := ih (base + 1) (by omega) (updateSlot e1 53 (BitVec.ofNat 64 base + 1#64)) w1 hinv1 h53_1
    rcases htail with ⟨hinvF, hwordsF, houtF⟩
    refine ⟨hinvF, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases heq : i = base
      · subst i
        unfold readWordNat
        have hpres : ∀ j : Nat, j < 4 →
            ((evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algKeyLoopBody e0 w0
              (updateSlot e1 53 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 53 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * (4 + base)) + BitVec.ofNat 64 j)) =
            w1.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * (4 + base)) + BitVec.ofNat 64 j) := by
          intro j hj
          apply houtF
          intro i' hi'1 hi'2 j' hj'
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have h0 := by simpa [BitVec.add_zero] using hpres 0 (by decide)
        have h1 := hpres 1 (by decide)
        have h2 := hpres 2 (by decide)
        have h3 := hpres 3 (by decide)
        have hru : readU32 (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algKeyLoopBody e0 w0
              (updateSlot e1 53 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 53 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * (4 + base))) =
            readU32 w1.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * (4 + base))) := by
          unfold readU32; rw [h0, h1, h2, h3]
        rw [hru, hstepMem, readU32_writeU32_same]
      · rw [hwordsF i (by omega) (by omega)]
        unfold readWordNat
        rw [hstepMem, readU32_writeU32_disjoint]
        intro a b ha hb
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    · intro addr hout
      rw [houtF addr (fun i' hi'1 hi'2 j' hj' => hout i' (by omega) (by omega) j' hj'), hstepMem]
      exact writeU32_outside w.mem addr _ _ (fun j hj => by
        rw [bv64_add_ofNat_assoc]; exact hout base (by omega) (by omega) j hj)

/-- Copy loop (`for wi in 0..16`) copies all 16 words from `ctx[128..192)` to `ctx[64..128)`. -/
private theorem algCopyLoop_iter {ctx io : BitVec 64} :
    ∀ (base k : Nat) (_hbk : base + k ≤ 16) (e : SlotEnv) (w : World),
      AlgEnv ctx io e →
      e 61 = BitVec.ofNat 64 base →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] algCopyLoopBody e0 w0
        (updateSlot e1 61 (i + 1#64), w1)) base k e w
      AlgEnv ctx io res.1 ∧
      (∀ i : Nat, base ≤ i → i < base + k →
        readWordNat res.2.mem (ctx + 64#64) i = readWordNat w.mem (ctx + 128#64) i) ∧
      (∀ addr : BitVec 64,
        (∀ i : Nat, base ≤ i → i < base + k → ∀ j : Nat, j < 4 →
          addr ≠ (ctx + 64#64) + BitVec.ofNat 64 (4 * i + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hbk e w hinv h61
    dsimp only
    simp only [evalSWForIter]
    have hsh : ((BitVec.ofNat 64 base <<< ((2#64 : BitVec 64).toNat % 64)) &&& 60#64) =
        BitVec.ofNat 64 (4 * base) := by
      have hb : base = 0 ∨ base = 1 ∨ base = 2 ∨ base = 3 ∨ base = 4 ∨ base = 5 ∨ base = 6 ∨ base = 7 ∨
          base = 8 ∨ base = 9 ∨ base = 10 ∨ base = 11 ∨ base = 12 ∨ base = 13 ∨ base = 14 ∨ base = 15 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstepMem : (evalStoreWorldStmt [] algCopyLoopBody e w).2.mem =
        writeU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * base))
          (readU32 w.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * base))) := by
      simp only [algCopyLoopBody, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth,
        writeStoreWidth, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s6, hinv.s25, hinv.s37, hinv.s38, h61]
      rw [hsh]
      have hext : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * base)))) =
          readU32 w.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * base)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
        have hlt := (readU32 w.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * base))).isLt
        rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt hlt]
      rw [hext]
    have hinv1 := algEnv_update_fresh (algEnv_preserved algCopyLoopBody (by decide) e w hinv)
      (by decide : algEnvSlots.contains 61 = false) (v := BitVec.ofNat 64 base + 1#64)
    have h61_1 : updateSlot (evalStoreWorldStmt [] algCopyLoopBody e w).1 61 (BitVec.ofNat 64 base + 1#64) 61 =
        BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    generalize hr1 : evalStoreWorldStmt [] algCopyLoopBody e w = r1
    rcases r1 with ⟨e1, w1⟩
    rw [hr1] at hstepMem hinv1 h61_1
    dsimp only at hstepMem hinv1 h61_1
    have htail := ih (base + 1) (by omega) (updateSlot e1 61 (BitVec.ofNat 64 base + 1#64)) w1 hinv1 h61_1
    rcases htail with ⟨hinvF, hwordsF, houtF⟩
    refine ⟨hinvF, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases heq : i = base
      · subst i
        unfold readWordNat
        have hpres : ∀ j : Nat, j < 4 →
            ((evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algCopyLoopBody e0 w0
              (updateSlot e1 61 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 61 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              ((ctx + 64#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j)) =
            w1.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) := by
          intro j hj
          apply houtF
          intro i' hi'1 hi'2 j' hj'
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have h0 := by simpa [BitVec.add_zero] using hpres 0 (by decide)
        have h1 := hpres 1 (by decide)
        have h2 := hpres 2 (by decide)
        have h3 := hpres 3 (by decide)
        have hru : readU32 (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algCopyLoopBody e0 w0
              (updateSlot e1 61 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 61 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              ((ctx + 64#64) + BitVec.ofNat 64 (4 * base)) =
            readU32 w1.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * base)) := by
          unfold readU32; rw [h0, h1, h2, h3]
        rw [hru, hstepMem, readU32_writeU32_same]
      · rw [hwordsF i (by omega) (by omega)]
        unfold readWordNat
        rw [hstepMem, readU32_writeU32_disjoint]
        intro a b ha hb
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    · intro addr hout
      rw [houtF addr (fun i' hi'1 hi'2 j' hj' => hout i' (by omega) (by omega) j' hj'), hstepMem]
      exact writeU32_outside w.mem addr _ _ (fun j hj => by
        rw [bv64_add_ofNat_assoc]; exact hout base (by omega) (by omega) j hj)

/-- Final state-addition loop (`for fi in 0..16`, `op = 1`): adds `ctx[64..128)` + `ctx[128..192)`
mod `2^32` and writes every word to BOTH `ctx[192..256)` AND `io[0..64)`. -/
private theorem algFinLoop_iter {ctx io : BitVec 64}
    (hdisj : DisjointSpan ctx 256 io 64) :
    ∀ (base k : Nat) (_hbk : base + k ≤ 16) (e : SlotEnv) (w : World),
      AlgEnv ctx io e →
      e 111 = BitVec.ofNat 64 base →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] algFinLoopBody e0 w0
        (updateSlot e1 111 (i + 1#64), w1)) base k e w
      AlgEnv ctx io res.1 ∧
      (∀ i : Nat, base ≤ i → i < base + k →
        readWordNat res.2.mem io i =
          add32 (readWordNat w.mem (ctx + 64#64) i) (readWordNat w.mem (ctx + 128#64) i) ∧
        readWordNat res.2.mem (ctx + 192#64) i =
          add32 (readWordNat w.mem (ctx + 64#64) i) (readWordNat w.mem (ctx + 128#64) i)) ∧
      (∀ addr : BitVec 64,
        (∀ i : Nat, base ≤ i → i < base + k → ∀ j : Nat, j < 4 →
          addr ≠ (ctx + 192#64) + BitVec.ofNat 64 (4 * i + j) ∧
          addr ≠ io + BitVec.ofNat 64 (4 * i + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hbk e w hinv h111
    dsimp only
    simp only [evalSWForIter]
    have hsh : ((BitVec.ofNat 64 base <<< ((2#64 : BitVec 64).toNat % 64)) &&& 60#64) =
        BitVec.ofNat 64 (4 * base) := by
      have hb : base = 0 ∨ base = 1 ∨ base = 2 ∨ base = 3 ∨ base = 4 ∨ base = 5 ∨ base = 6 ∨ base = 7 ∨
          base = 8 ∨ base = 9 ∨ base = 10 ∨ base = 11 ∨ base = 12 ∨ base = 13 ∨ base = 14 ∨ base = 15 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    let sw := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 64#64) + BitVec.ofNat 64 (4 * base)))
    let iw := BitVec.zeroExtend 64 (readU32 w.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * base)))
    let outW := bvAdd32 sw iw
    let out32 := BitVec.extractLsb' 0 32 outW
    have hout32_toNat : out32.toNat =
        add32 (readWordNat w.mem (ctx + 64#64) base) (readWordNat w.mem (ctx + 128#64) base) := by
      have hz : ∀ v : BitVec 32, (BitVec.zeroExtend 64 v).toNat = v.toNat := by
        intro v; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
      have hswEq : sw.toNat = readWordNat w.mem (ctx + 64#64) base := hz _
      have hiwEq : iw.toNat = readWordNat w.mem (ctx + 128#64) base := hz _
      have hswLt : sw.toNat < mask32 := by rw [hswEq]; exact (readU32 w.mem _).isLt
      have hiwLt : iw.toNat < mask32 := by rw [hiwEq]; exact (readU32 w.mem _).isLt
      rw [extract32_toNat_of_lt _ (bvAdd32_lt sw iw), bvAdd32_toNat sw iw hswLt hiwLt, hswEq, hiwEq]
    have hstepMem : (evalStoreWorldStmt [] algFinLoopBody e w).2.mem =
        writeU32 (writeU32 w.mem ((ctx + 192#64) + BitVec.ofNat 64 (4 * base)) out32)
          (io + BitVec.ofNat 64 (4 * base)) out32 := by
      simp only [algFinLoopBody, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth,
        writeStoreWidth, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s1, hinv.s6, hinv.s25, hinv.s32, hinv.s37, hinv.s38, hinv.s39, hinv.s44, h111]
      rw [hsh]
      rfl
    have hinv1 := algEnv_update_fresh (algEnv_preserved algFinLoopBody (by decide) e w hinv)
      (by decide : algEnvSlots.contains 111 = false) (v := BitVec.ofNat 64 base + 1#64)
    have h111_1 : updateSlot (evalStoreWorldStmt [] algFinLoopBody e w).1 111 (BitVec.ofNat 64 base + 1#64) 111 =
        BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    generalize hr1 : evalStoreWorldStmt [] algFinLoopBody e w = r1
    rcases r1 with ⟨e1, w1⟩
    rw [hr1] at hstepMem hinv1 h111_1
    dsimp only at hstepMem hinv1 h111_1
    have htail := ih (base + 1) (by omega) (updateSlot e1 111 (BitVec.ofNat 64 base + 1#64)) w1 hinv1 h111_1
    rcases htail with ⟨hinvF, hwordsF, houtF⟩
    refine ⟨hinvF, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases heq : i = base
      · subst i
        constructor
        · unfold readWordNat
          have hpres : ∀ j : Nat, j < 4 →
              ((evalSWForIter (fun i e0 w0 =>
                let (e1, w1) := evalStoreWorldStmt [] algFinLoopBody e0 w0
                (updateSlot e1 111 (i + 1#64), w1)) (base + 1) k
                (updateSlot e1 111 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
                (io + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j)) =
              w1.mem (io + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) := by
            intro j hj
            apply houtF
            intro i' hi'1 hi'2 j' hj'
            constructor
            · rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
              exact (hdisj (192 + (4 * i' + j')) (4 * base + j) (by omega) (by omega)).symm
            · rw [bv64_add_ofNat_assoc]
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
          have h0 := by simpa [BitVec.add_zero] using hpres 0 (by decide)
          have h1 := hpres 1 (by decide)
          have h2 := hpres 2 (by decide)
          have h3 := hpres 3 (by decide)
          have hru : readU32 (evalSWForIter (fun i e0 w0 =>
                let (e1, w1) := evalStoreWorldStmt [] algFinLoopBody e0 w0
                (updateSlot e1 111 (i + 1#64), w1)) (base + 1) k
                (updateSlot e1 111 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
                (io + BitVec.ofNat 64 (4 * base)) =
              readU32 w1.mem (io + BitVec.ofNat 64 (4 * base)) := by
            unfold readU32; rw [h0, h1, h2, h3]
          rw [hru, hstepMem, readU32_writeU32_same, hout32_toNat]; rfl
        · unfold readWordNat
          have hpres : ∀ j : Nat, j < 4 →
              ((evalSWForIter (fun i e0 w0 =>
                let (e1, w1) := evalStoreWorldStmt [] algFinLoopBody e0 w0
                (updateSlot e1 111 (i + 1#64), w1)) (base + 1) k
                (updateSlot e1 111 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
                ((ctx + 192#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j)) =
              w1.mem ((ctx + 192#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) := by
            intro j hj
            apply houtF
            intro i' hi'1 hi'2 j' hj'
            constructor
            · rw [bv64_add_ofNat_assoc]
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
            · rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
              exact hdisj (192 + (4 * base + j)) (4 * i' + j') (by omega) (by omega)
          have h0 := by simpa [BitVec.add_zero] using hpres 0 (by decide)
          have h1 := hpres 1 (by decide)
          have h2 := hpres 2 (by decide)
          have h3 := hpres 3 (by decide)
          have hru : readU32 (evalSWForIter (fun i e0 w0 =>
                let (e1, w1) := evalStoreWorldStmt [] algFinLoopBody e0 w0
                (updateSlot e1 111 (i + 1#64), w1)) (base + 1) k
                (updateSlot e1 111 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
                ((ctx + 192#64) + BitVec.ofNat 64 (4 * base)) =
              readU32 w1.mem ((ctx + 192#64) + BitVec.ofNat 64 (4 * base)) := by
            unfold readU32; rw [h0, h1, h2, h3]
          rw [hru, hstepMem, readU32_writeU32_disjoint, readU32_writeU32_same, hout32_toNat]
          · rfl
          · intro a b ha hb
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact hdisj (192 + (4 * base + a)) (4 * base + b) (by omega) (by omega)
      · have hw1_st : readWordNat w1.mem (ctx + 64#64) i = readWordNat w.mem (ctx + 64#64) i := by
          unfold readWordNat
          rw [hstepMem, readU32_writeU32_disjoint, readU32_writeU32_disjoint]
          · intro a b ha hb
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
          · intro a b ha hb
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact hdisj (64 + (4 * i + a)) (4 * base + b) (by omega) (by omega)
        have hw1_in : readWordNat w1.mem (ctx + 128#64) i = readWordNat w.mem (ctx + 128#64) i := by
          unfold readWordNat
          rw [hstepMem, readU32_writeU32_disjoint, readU32_writeU32_disjoint]
          · intro a b ha hb
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
          · intro a b ha hb
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact hdisj (128 + (4 * i + a)) (4 * base + b) (by omega) (by omega)
        rcases hwordsF i (by omega) (by omega) with ⟨hioEq, hksEq⟩
        rw [hw1_st, hw1_in] at hioEq hksEq
        exact ⟨hioEq, hksEq⟩
    · intro addr hout
      rw [houtF addr (fun i' hi'1 hi'2 j' hj' => hout i' (by omega) (by omega) j' hj'), hstepMem]
      rw [writeU32_outside _ addr _ _ (fun j hj => by
            rw [bv64_add_ofNat_assoc]; exact (hout base (by omega) (by omega) j hj).2),
          writeU32_outside w.mem addr _ _ (fun j hj => by
            rw [bv64_add_ofNat_assoc]; exact (hout base (by omega) (by omega) j hj).1)]

/-! ============================================================================
    SECTION 5: Full 20-Round Algebraic Equivalence (`evalStoreWorldProg` = RFC 8439)
               & Zero-Gap x86-64 Machine-Bytes Composition!
    ============================================================================ -/

private def algAllPreLoads : StoreWorldStmt :=
  .pair (.pair (.pair algPrefix1 algPrefix2) algPrefix3)
    (.pair
      (.pair algOpDispatch (.pair (.load .ram .u32 48 0 21) (.load .ram .u32 49 0 18)))
      (.pair (.load .ram .u32 50 0 19) (.load .ram .u32 51 0 20)))

private theorem evalSW_pair_assoc (a b c : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a (.pair b c)) e w =
      evalStoreWorldStmt [] (.pair (.pair a b) c) e w := rfl

private theorem evalSW_pair_congr_right (a b1 b2 : StoreWorldStmt)
    (h : ∀ e w, evalStoreWorldStmt [] b1 e w = evalStoreWorldStmt [] b2 e w)
    (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a b1) e w = evalStoreWorldStmt [] (.pair a b2) e w := by
  rw [evalSW_pair_eq, evalSW_pair_eq, h]

private theorem algProg_split_outer (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] chacha20BlockProg.body e w =
      evalStoreWorldStmt [] (.pair algAllPreLoads (.forLoop 42 52 algOuterLoopBody)) e w := by
  rw [algProg_body_eq]
  unfold algTailLoadsAndLoop algAllPreLoads
  rw [evalSW_pair_assoc, evalSW_pair_assoc]
  have hinner : ∀ e' w',
      evalStoreWorldStmt []
        (.pair (.pair algOpDispatch (.pair (.load .ram .u32 48 0 21) (.load .ram .u32 49 0 18)))
          (.pair (.load .ram .u32 50 0 19) (.pair (.load .ram .u32 51 0 20) (.forLoop 42 52 algOuterLoopBody)))) e' w' =
      evalStoreWorldStmt []
        (.pair
          (.pair (.pair algOpDispatch (.pair (.load .ram .u32 48 0 21) (.load .ram .u32 49 0 18)))
            (.pair (.load .ram .u32 50 0 19) (.load .ram .u32 51 0 20)))
          (.forLoop 42 52 algOuterLoopBody)) e' w' := by
    intro e' w'
    rw [evalSW_pair_congr_right _ _ _ (fun e'' w'' => evalSW_pair_assoc _ _ _ e'' w''),
        evalSW_pair_assoc]
  rw [evalSW_pair_congr_right _ _ _ hinner, evalSW_pair_assoc]

private theorem evalSW_forLoop_eq (countSlot iterSlot : Nat) (body : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.forLoop countSlot iterSlot body) e w =
      evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] body e0 w0
        (updateSlot e1 iterSlot (i + 1#64), w1)) 0 (e countSlot).toNat (updateSlot e iterSlot 0#64) w := rfl

private theorem algAllPreLoads_spec (ctx io len : BitVec 64) (mem : Mem) :
    let res := evalStoreWorldStmt [] algAllPreLoads (initSlotEnv ctx io 1#64 len) { mem := mem }
    AlgEnv ctx io res.1 ∧
    res.1 42 = 1#64 ∧
    res.1 48 = BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64)) ∧
    res.1 49 = BitVec.zeroExtend 64 (readU32 mem (ctx + 32#64)) ∧
    res.1 50 = BitVec.zeroExtend 64 (readU32 mem (ctx + 36#64)) ∧
    res.1 51 = BitVec.zeroExtend 64 (readU32 mem (ctx + 40#64)) ∧
    res.2 = { mem := mem } := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem (`chacha20BlockProg_op1_eq_rfc8439`)**:
Universal 20-round algebraic equivalence for `kernels/crypto/chacha20_block.nssa` (`op = 1`, BLOCK):
For ANY `ctx`, `io`, `len` and ANY initial memory `mem` with `DisjointSpan ctx 256 io 64`,
evaluating `chacha20BlockProg` returns `64#64` and writes the EXACT 64-byte mathematical
IETF RFC 8439 `NobleRfc8439Sem.chacha20Block` output to BOTH `io[0..64)` AND `ctx[192..256)`! -/
theorem chacha20BlockProg_op1_eq_rfc8439
    (ctx io len : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan ctx 256 io 64) :
    let res := evalStoreWorldProg chacha20BlockProg [] ctx io 1#64 len mem
    let expected := chacha20Block (readKeyBytes mem ctx) (readWordNat mem ctx 11) (readNonceBytes mem ctx)
    res.1 = 64#64 ∧
    readBlockBytes res.2 io = expected ∧
    readBlockBytes res.2 (ctx + 192#64) = expected := by
  dsimp only
  refine ⟨chacha20Block_op1_returns_64 ctx io len mem, ?_⟩
  unfold evalStoreWorldProg
  rw [algProg_split_outer, evalSW_pair_eq]
  have hpre := algAllPreLoads_spec ctx io len mem
  generalize hrPre : evalStoreWorldStmt [] algAllPreLoads (initSlotEnv ctx io 1#64 len) { mem := mem } = rPre
  rcases rPre with ⟨ePreLoads, wPreLoads⟩
  rw [hrPre] at hpre
  rcases hpre with ⟨hePre_inv, hePre_42, hePre_48, hePre_49, hePre_50, hePre_51, hmemPre⟩
  dsimp only at hePre_inv hePre_42 hePre_48 hePre_49 hePre_50 hePre_51 hmemPre
  subst hmemPre
  dsimp only
  have houter1 :
      (evalStoreWorldStmt [] (.forLoop 42 52 algOuterLoopBody) ePreLoads { mem := mem }).2 =
      (evalStoreWorldStmt [] algOuterLoopBody (updateSlot ePreLoads 52 0#64) { mem := mem }).2 := by
    rw [evalSW_forLoop_eq, hePre_42, show (1#64 : BitVec 64).toNat = 1 from rfl, evalSWForIter_succ]
    simp only [evalSWForIter]
  rw [houter1]
  -- Now trace `algOuterLoopBody` from `eBlk0 = updateSlot ePreLoads 52 0#64` and `w0 = { mem := mem }`
  let eBlk0 := updateSlot ePreLoads 52 0#64
  have heBlk0_inv : AlgEnv ctx io eBlk0 :=
    algEnv_update_fresh hePre_inv (by decide : algEnvSlots.contains 52 = false)
  have heBlk0_48 : eBlk0 48 = BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64)) :=
    (updateSlot_ne (by decide)).trans hePre_48
  have heBlk0_49 : eBlk0 49 = BitVec.zeroExtend 64 (readU32 mem (ctx + 32#64)) :=
    (updateSlot_ne (by decide)).trans hePre_49
  have heBlk0_50 : eBlk0 50 = BitVec.zeroExtend 64 (readU32 mem (ctx + 36#64)) :=
    (updateSlot_ne (by decide)).trans hePre_50
  have heBlk0_51 : eBlk0 51 = BitVec.zeroExtend 64 (readU32 mem (ctx + 40#64)) :=
    (updateSlot_ne (by decide)).trans hePre_51
  have heBlk0_52 : eBlk0 52 = 0#64 := rfl
  -- Stage A: `algOuterInitPart` + `algOuterCtrNoncePart` populates `ctx[128..192)` with `chachaInitState`!
  let initSt := chachaInitState (readKeyBytes mem ctx) (readWordNat mem ctx 11) (readNonceBytes mem ctx)
  have hStageA :
      let rA := evalStoreWorldStmt [] (.pair algOuterInitPart algOuterCtrNoncePart) eBlk0 { mem := mem }
      AlgEnv ctx io rA.1 ∧
      readStateFromMem rA.2.mem (ctx + 128#64) = initSt := by
    dsimp only
    rw [evalSW_pair_eq]
    -- Trace algOuterInitPart
    have hInit :
        let r1 := evalStoreWorldStmt [] algOuterInitPart eBlk0 { mem := mem }
        AlgEnv ctx io r1.1 ∧
        r1.1 60 = BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64)) ∧
        r1.1 49 = BitVec.zeroExtend 64 (readU32 mem (ctx + 32#64)) ∧
        r1.1 50 = BitVec.zeroExtend 64 (readU32 mem (ctx + 36#64)) ∧
        r1.1 51 = BitVec.zeroExtend 64 (readU32 mem (ctx + 40#64)) ∧
        readWordNat r1.2.mem (ctx + 128#64) 0 = 0x61707865 ∧
        readWordNat r1.2.mem (ctx + 128#64) 1 = 0x3320646e ∧
        readWordNat r1.2.mem (ctx + 128#64) 2 = 0x79622d32 ∧
        readWordNat r1.2.mem (ctx + 128#64) 3 = 0x6b206574 ∧
        (∀ i : Nat, i < 8 → readWordNat r1.2.mem (ctx + 128#64) (4 + i) = readWordNat mem ctx i) := by
      dsimp only
      have hinv1 := algEnv_preserved algOuterInitPart (by decide) eBlk0 { mem := mem } heBlk0_inv
      have h49_1 := (evalSW_preserves_unwritten 49 algOuterInitPart (by decide) eBlk0 { mem := mem }).trans heBlk0_49
      have h50_1 := (evalSW_preserves_unwritten 50 algOuterInitPart (by decide) eBlk0 { mem := mem }).trans heBlk0_50
      have h51_1 := (evalSW_preserves_unwritten 51 algOuterInitPart (by decide) eBlk0 { mem := mem }).trans heBlk0_51
      -- First 4 stores: exp0..3 at p_init + {0,4,8,12}
      let mExp :=
        writeU32
          (writeU32
            (writeU32
              (writeU32 mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * 0)) (0x61707865#32))
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * 1)) (0x3320646e#32))
            ((ctx + 128#64) + BitVec.ofNat 64 (4 * 2)) (0x79622d32#32))
          ((ctx + 128#64) + BitVec.ofNat 64 (4 * 3)) (0x6b206574#32)
      -- Key loop from mExp
      have hkl := algKeyLoop_iter (ctx := ctx) (io := io) 0 8 (by decide)
        (updateSlot eBlk0 53 0#64) { mem := mExp }
        (algEnv_update_fresh heBlk0_inv (by decide : algEnvSlots.contains 53 = false)) rfl
      rcases hkl with ⟨hklInv, hklWords, hklOut⟩
      have hExp4 :
          evalStoreWorldStmt [] (.store .ram .u32 38 12 36)
            (evalStoreWorldStmt []
              (.pair (.store .ram .u32 38 4 33) (.pair (.store .ram .u32 38 8 34) (.store .ram .u32 38 11 35)))
              eBlk0 { mem := mem }).1
            (evalStoreWorldStmt []
              (.pair (.store .ram .u32 38 4 33) (.pair (.store .ram .u32 38 8 34) (.store .ram .u32 38 11 35)))
              eBlk0 { mem := mem }).2 = (eBlk0, { mem := mExp }) := by
        simp only [evalStoreWorldStmt, writeStoreWidth,
          heBlk0_inv.s4, heBlk0_inv.s8, heBlk0_inv.s11, heBlk0_inv.s12,
          heBlk0_inv.s33, heBlk0_inv.s34, heBlk0_inv.s35, heBlk0_inv.s36, heBlk0_inv.s38]
        rfl
      have hInitSplit :
          evalStoreWorldStmt [] algOuterInitPart eBlk0 { mem := mem } =
          evalStoreWorldStmt [] (.pair (.binOp .add 59 48 52) (.binOp .band 60 59 32))
            (evalStoreWorldStmt [] (.forLoop 11 53 algKeyLoopBody) eBlk0 { mem := mExp }).1
            (evalStoreWorldStmt [] (.forLoop 11 53 algKeyLoopBody) eBlk0 { mem := mExp }).2 := by
        unfold algOuterInitPart
        rw [evalSW_pair_eq, evalSW_pair_eq]
        have hstep4 := evalSW_pair_eq (.store .ram .u32 38 12 36) (.forLoop 11 53 algKeyLoopBody)
          (evalStoreWorldStmt []
            (.pair (.store .ram .u32 38 4 33) (.pair (.store .ram .u32 38 8 34) (.store .ram .u32 38 11 35)))
            eBlk0 { mem := mem }).1
          (evalStoreWorldStmt []
            (.pair (.store .ram .u32 38 4 33) (.pair (.store .ram .u32 38 8 34) (.store .ram .u32 38 11 35)))
            eBlk0 { mem := mem }).2
        rw [hstep4, hExp4]
      have hbodyMem : (evalStoreWorldStmt [] algOuterInitPart eBlk0 { mem := mem }).2.mem =
          (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] algKeyLoopBody e0 w0
            (updateSlot e1 53 (i + 1#64), w1)) 0 8 (updateSlot eBlk0 53 0#64) { mem := mExp }).2.mem := by
        rw [hInitSplit]
        have hpair2 : ∀ e' w', (evalStoreWorldStmt [] (.pair (.binOp .add 59 48 52) (.binOp .band 60 59 32)) e' w').2 = w' := fun _ _ => rfl
        rw [hpair2, evalSW_forLoop_eq, heBlk0_inv.s11, show (8#64 : BitVec 64).toNat = 8 from rfl]
      have h60_1 : (evalStoreWorldStmt [] algOuterInitPart eBlk0 { mem := mem }).1 60 =
          BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64)) := by
        rw [hInitSplit]
        have h48_e : (evalStoreWorldStmt [] (.forLoop 11 53 algKeyLoopBody) eBlk0 { mem := mExp }).1 48 =
            BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64)) :=
          (evalSW_preserves_unwritten 48 (.forLoop 11 53 algKeyLoopBody) (by decide) eBlk0 { mem := mExp }).trans heBlk0_48
        have h52_e : (evalStoreWorldStmt [] (.forLoop 11 53 algKeyLoopBody) eBlk0 { mem := mExp }).1 52 = 0#64 :=
          (evalSW_preserves_unwritten 52 (.forLoop 11 53 algKeyLoopBody) (by decide) eBlk0 { mem := mExp }).trans heBlk0_52
        have h32_e : (evalStoreWorldStmt [] (.forLoop 11 53 algKeyLoopBody) eBlk0 { mem := mExp }).1 32 = 0xffffffff#64 :=
          (evalSW_preserves_unwritten 32 (.forLoop 11 53 algKeyLoopBody) (by decide) eBlk0 { mem := mExp }).trans heBlk0_inv.s32
        generalize hklr : evalStoreWorldStmt [] (.forLoop 11 53 algKeyLoopBody) eBlk0 { mem := mExp } = klr
        rcases klr with ⟨kle, klw⟩
        rw [hklr] at h48_e h52_e h32_e
        dsimp only at h48_e h52_e h32_e ⊢
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, h48_e, h52_e, h32_e, BitVec.add_zero]
        apply BitVec.eq_of_toNat_eq
        rw [bv64_and_m32_toNat]
        have hlt : (BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64))).toNat < mask32 := by
          rw [BitVec.toNat_setWidth]
          have h := (readU32 mem (ctx + 44#64)).isLt
          rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; exact h
        exact Nat.mod_eq_of_lt hlt
      -- Helper: words 0..3 of mExp survive algKeyLoop
      have hConstKeep : ∀ idx : Nat, idx < 4 →
          readWordNat (evalStoreWorldStmt [] algOuterInitPart eBlk0 { mem := mem }).2.mem (ctx + 128#64) idx =
            readWordNat mExp (ctx + 128#64) idx := by
        intro idx hidx
        rw [hbodyMem]
        unfold readWordNat
        have hb : ∀ j : Nat, j < 4 →
            (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algKeyLoopBody e0 w0
              (updateSlot e1 53 (i + 1#64), w1)) 0 8 (updateSlot eBlk0 53 0#64) { mem := mExp }).2.mem
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) =
            mExp ((ctx + 128#64) + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) := by
          intro j hj
          apply hklOut
          intro i' hi'1 hi'2 j' hj'
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb0 := by simpa [BitVec.add_zero] using hb 0 (by decide)
        unfold readU32
        rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
      refine ⟨hinv1, h60_1, h49_1, h50_1, h51_1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hConstKeep 0 (by decide)]
        dsimp only [mExp]
        rw [readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide),
            readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide),
            readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide),
            readWordNat_writeU32_same]; rfl
      · rw [hConstKeep 1 (by decide)]
        dsimp only [mExp]
        rw [readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide),
            readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide),
            readWordNat_writeU32_same]; rfl
      · rw [hConstKeep 2 (by decide)]
        dsimp only [mExp]
        rw [readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide),
            readWordNat_writeU32_same]; rfl
      · rw [hConstKeep 3 (by decide)]
        dsimp only [mExp]
        rw [readWordNat_writeU32_same]; rfl
      · intro i hi
        rw [hbodyMem, hklWords i (by omega) (by omega)]
        -- mExp equals mem on ctx[0..32)
        unfold readWordNat
        dsimp only [mExp]
        have hd : ∀ (off : Nat) (v : BitVec 32) (m' : Mem), off < 16 →
            readU32 (writeU32 m' ((ctx + 128#64) + BitVec.ofNat 64 off) v) (ctx + BitVec.ofNat 64 (4 * i)) =
              readU32 m' (ctx + BitVec.ofNat 64 (4 * i)) := by
          intro off v m' hoff
          apply readU32_writeU32_disjoint
          intro a b ha hb
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        rw [hd 12 _ _ (by decide), hd 8 _ _ (by decide), hd 4 _ _ (by decide), hd 0 _ _ (by decide)]
    have hstMk : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
        b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat),
        a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → a4 = b4 → a5 = b5 → a6 = b6 → a7 = b7 →
        a8 = b8 → a9 = b9 → a10 = b10 → a11 = b11 → a12 = b12 → a13 = b13 → a14 = b14 → a15 = b15 →
        ChaChaState.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =
        ChaChaState.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
      intros; subst_vars; rfl
    have hCtrNonce : ∀ (e1 : SlotEnv) (w1 : World),
        (AlgEnv ctx io e1 ∧
         e1 60 = BitVec.zeroExtend 64 (readU32 mem (ctx + 44#64)) ∧
         e1 49 = BitVec.zeroExtend 64 (readU32 mem (ctx + 32#64)) ∧
         e1 50 = BitVec.zeroExtend 64 (readU32 mem (ctx + 36#64)) ∧
         e1 51 = BitVec.zeroExtend 64 (readU32 mem (ctx + 40#64)) ∧
         readWordNat w1.mem (ctx + 128#64) 0 = 0x61707865 ∧
         readWordNat w1.mem (ctx + 128#64) 1 = 0x3320646e ∧
         readWordNat w1.mem (ctx + 128#64) 2 = 0x79622d32 ∧
         readWordNat w1.mem (ctx + 128#64) 3 = 0x6b206574 ∧
         (∀ i : Nat, i < 8 → readWordNat w1.mem (ctx + 128#64) (4 + i) = readWordNat mem ctx i)) →
        AlgEnv ctx io (evalStoreWorldStmt [] algOuterCtrNoncePart e1 w1).1 ∧
        readStateFromMem (evalStoreWorldStmt [] algOuterCtrNoncePart e1 w1).2.mem (ctx + 128#64) = initSt := by
      intro e1 w1 ⟨hinv1, h60_1, h49_1, h50_1, h51_1, hw0, hw1, hw2, hw3, hwKey⟩
      have hinvA : AlgEnv ctx io (evalStoreWorldStmt [] algOuterCtrNoncePart e1 w1).1 :=
        algEnv_preserved algOuterCtrNoncePart (by decide) e1 w1 hinv1
      have hextU32 : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 v) = v := by
        intro v; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (by have := v.isLt; omega : _ < 2 ^ 64), Nat.mod_eq_of_lt v.isLt]
      have hmemA : (evalStoreWorldStmt [] algOuterCtrNoncePart e1 w1).2.mem =
          writeU32
            (writeU32
              (writeU32
                (writeU32 w1.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * 12)) (readU32 mem (ctx + 44#64)))
                ((ctx + 128#64) + BitVec.ofNat 64 (4 * 13)) (readU32 mem (ctx + 32#64)))
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * 14)) (readU32 mem (ctx + 36#64)))
            ((ctx + 128#64) + BitVec.ofNat 64 (4 * 15)) (readU32 mem (ctx + 40#64)) := by
        simp only [algOuterCtrNoncePart, evalStoreWorldStmt, writeStoreWidth,
          hinv1.s22, hinv1.s23, hinv1.s24, hinv1.s25, hinv1.s38,
          h60_1, h49_1, h50_1, h51_1, hextU32]
      refine ⟨hinvA, ?_⟩
      rw [hmemA]
      have hkeepLow : ∀ idx : Nat, idx < 12 →
          readWordNat
            (writeU32 (writeU32 (writeU32 (writeU32 w1.mem
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * 12)) (readU32 mem (ctx + 44#64)))
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * 13)) (readU32 mem (ctx + 32#64)))
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * 14)) (readU32 mem (ctx + 36#64)))
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * 15)) (readU32 mem (ctx + 40#64)))
            (ctx + 128#64) idx = readWordNat w1.mem (ctx + 128#64) idx := by
        intro idx hidx
        rw [readWordNat_writeU32_other_word _ _ (by omega) (by decide) (by omega : idx ≠ 15),
            readWordNat_writeU32_other_word _ _ (by omega) (by decide) (by omega : idx ≠ 14),
            readWordNat_writeU32_other_word _ _ (by omega) (by decide) (by omega : idx ≠ 13),
            readWordNat_writeU32_other_word _ _ (by omega) (by decide) (by omega : idx ≠ 12)]
      unfold readStateFromMem initSt chachaInitState
      have hctrMod : readWordNat mem ctx 11 % mask32 = readWordNat mem ctx 11 :=
        Nat.mod_eq_of_lt (readU32 mem _).isLt
      apply hstMk
      · rw [hkeepLow 0 (by decide), hw0]
      · rw [hkeepLow 1 (by decide), hw1]
      · rw [hkeepLow 2 (by decide), hw2]
      · rw [hkeepLow 3 (by decide), hw3]
      · rw [hkeepLow 4 (by decide), hwKey 0 (by decide), readLe32_readKeyBytes mem ctx 0 (by decide)]
      · rw [hkeepLow 5 (by decide), hwKey 1 (by decide), readLe32_readKeyBytes mem ctx 1 (by decide)]
      · rw [hkeepLow 6 (by decide), hwKey 2 (by decide), readLe32_readKeyBytes mem ctx 2 (by decide)]
      · rw [hkeepLow 7 (by decide), hwKey 3 (by decide), readLe32_readKeyBytes mem ctx 3 (by decide)]
      · rw [hkeepLow 8 (by decide), hwKey 4 (by decide), readLe32_readKeyBytes mem ctx 4 (by decide)]
      · rw [hkeepLow 9 (by decide), hwKey 5 (by decide), readLe32_readKeyBytes mem ctx 5 (by decide)]
      · rw [hkeepLow 10 (by decide), hwKey 6 (by decide), readLe32_readKeyBytes mem ctx 6 (by decide)]
      · rw [hkeepLow 11 (by decide), hwKey 7 (by decide), readLe32_readKeyBytes mem ctx 7 (by decide)]
      · rw [readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide : 12 ≠ 15),
            readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide : 12 ≠ 14),
            readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide : 12 ≠ 13),
            readWordNat_writeU32_same, hctrMod]; rfl
      · rw [readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide : 13 ≠ 15),
            readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide : 13 ≠ 14),
            readWordNat_writeU32_same, readLe32_readNonceBytes mem ctx 0 (by decide)]; rfl
      · rw [readWordNat_writeU32_other_word _ _ (by decide) (by decide) (by decide : 14 ≠ 15),
            readWordNat_writeU32_same, readLe32_readNonceBytes mem ctx 1 (by decide)]; rfl
      · rw [readWordNat_writeU32_same, readLe32_readNonceBytes mem ctx 2 (by decide)]; rfl
    exact hCtrNonce _ _ hInit
  -- Now compose Stage A -> Copy -> 20-Round Loop -> Final Add Loop -> Op2 Skip!
  have houterDecomp :
      evalStoreWorldStmt [] algOuterLoopBody eBlk0 { mem := mem } =
      evalStoreWorldStmt []
        (.pair
          (.pair (.forLoop 13 61 algCopyLoopBody) (.forLoop 14 65 algHalfLoopBody))
          (.pair (.forLoop 13 111 algFinLoopBody)
            (.ifNz 45 (.pair (.binOp .shl 118 52 9) (.forLoop 27 119 algXorLoopBody)) .nop)))
        (evalStoreWorldStmt [] (.pair algOuterInitPart algOuterCtrNoncePart) eBlk0 { mem := mem }).1
        (evalStoreWorldStmt [] (.pair algOuterInitPart algOuterCtrNoncePart) eBlk0 { mem := mem }).2 := by
    unfold algOuterLoopBody
    rw [evalSW_pair_assoc, evalSW_pair_eq]
  rw [houterDecomp]
  have hstMkAll : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat),
      a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → a4 = b4 → a5 = b5 → a6 = b6 → a7 = b7 →
      a8 = b8 → a9 = b9 → a10 = b10 → a11 = b11 → a12 = b12 → a13 = b13 → a14 = b14 → a15 = b15 →
      ChaChaState.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =
      ChaChaState.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    intros; subst_vars; rfl
  -- Stage B: Copy loop (`for wi in 0..16`) copies `ctx[128..192)` -> `ctx[64..128)`
  have hStageB : ∀ (eA : SlotEnv) (wA : World),
      AlgEnv ctx io eA → readStateFromMem wA.mem (ctx + 128#64) = initSt →
      AlgEnv ctx io (evalStoreWorldStmt [] (.forLoop 13 61 algCopyLoopBody) eA wA).1 ∧
      readStateFromMem (evalStoreWorldStmt [] (.forLoop 13 61 algCopyLoopBody) eA wA).2.mem (ctx + 64#64) = initSt ∧
      readStateFromMem (evalStoreWorldStmt [] (.forLoop 13 61 algCopyLoopBody) eA wA).2.mem (ctx + 128#64) = initSt := by
    intro eA wA hinvA hstInitA
    rw [evalSW_forLoop_eq, hinvA.s13, show (16#64 : BitVec 64).toNat = 16 from rfl]
    have hcl := algCopyLoop_iter (ctx := ctx) (io := io) 0 16 (by decide)
      (updateSlot eA 61 0#64) wA (algEnv_update_fresh hinvA (by decide : algEnvSlots.contains 61 = false)) rfl
    rcases hcl with ⟨hinvB, hwordsB, houtB⟩
    refine ⟨hinvB, ?_, ?_⟩
    · rw [← hstInitA]
      unfold readStateFromMem
      apply hstMkAll <;> exact hwordsB _ (by decide) (by decide)
    · rw [← hstInitA]
      have hpresInit : ∀ idx : Nat, idx < 16 →
          readWordNat (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] algCopyLoopBody e0 w0
            (updateSlot e1 61 (i + 1#64), w1)) 0 16 (updateSlot eA 61 0#64) wA).2.mem (ctx + 128#64) idx =
          readWordNat wA.mem (ctx + 128#64) idx := by
        intro idx hidx
        unfold readWordNat
        have hb : ∀ j : Nat, j < 4 →
            (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algCopyLoopBody e0 w0
              (updateSlot e1 61 (i + 1#64), w1)) 0 16 (updateSlot eA 61 0#64) wA).2.mem
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) =
            wA.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) := by
          intro j hj
          apply houtB
          intro i' hi'1 hi'2 j' hj'
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb0 := by simpa [BitVec.add_zero] using hb 0 (by decide)
        unfold readU32
        rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
      unfold readStateFromMem
      apply hstMkAll <;> exact hpresInit _ (by decide)
  -- Stage C: 20-round loop (`for half in 0..20` = 10 double rounds!)
  have hStageC : ∀ (eB : SlotEnv) (wB : World),
      AlgEnv ctx io eB →
      readStateFromMem wB.mem (ctx + 64#64) = initSt →
      readStateFromMem wB.mem (ctx + 128#64) = initSt →
      AlgEnv ctx io (evalStoreWorldStmt [] (.forLoop 14 65 algHalfLoopBody) eB wB).1 ∧
      readStateFromMem (evalStoreWorldStmt [] (.forLoop 14 65 algHalfLoopBody) eB wB).2.mem (ctx + 64#64) =
        chacha20Rounds 10 initSt ∧
      readStateFromMem (evalStoreWorldStmt [] (.forLoop 14 65 algHalfLoopBody) eB wB).2.mem (ctx + 128#64) =
        initSt := by
    intro eB wB hinvB hstWorkB hstInitB
    rw [evalSW_forLoop_eq, hinvB.s14, show (20#64 : BitVec 64).toNat = 20 from rfl]
    have hdr := algHalfLoop_doubleRounds (ctx := ctx) (io := io) 10 0
      (updateSlot eB 65 0#64) wB (algEnv_update_fresh hinvB (by decide : algEnvSlots.contains 65 = false)) rfl
    rcases hdr with ⟨hinvC, hstWorkC, houtC⟩
    refine ⟨hinvC, ?_, ?_⟩
    · rw [hstWorkC, hstWorkB]
    · rw [← hstInitB]
      have hpresInit : ∀ idx : Nat, idx < 16 →
          readWordNat (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] algHalfLoopBody e0 w0
            (updateSlot e1 65 (i + 1#64), w1)) 0 20 (updateSlot eB 65 0#64) wB).2.mem (ctx + 128#64) idx =
          readWordNat wB.mem (ctx + 128#64) idx := by
        intro idx hidx
        unfold readWordNat
        have hb : ∀ j : Nat, j < 4 →
            (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] algHalfLoopBody e0 w0
              (updateSlot e1 65 (i + 1#64), w1)) 0 20 (updateSlot eB 65 0#64) wB).2.mem
              ((ctx + 128#64) + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) =
            wB.mem ((ctx + 128#64) + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) := by
          intro j hj
          apply houtC
          intro j' hj'
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb0 := by simpa [BitVec.add_zero] using hb 0 (by decide)
        unfold readU32
        rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
      unfold readStateFromMem
      apply hstMkAll <;> exact hpresInit _ (by decide)
  -- Stage D: Final state-addition loop (`for fi in 0..16`) + Op-2 skip (`eD 45 = 0#64`)
  have hStageD : ∀ (eC : SlotEnv) (wC : World),
      AlgEnv ctx io eC →
      readStateFromMem wC.mem (ctx + 64#64) = chacha20Rounds 10 initSt →
      readStateFromMem wC.mem (ctx + 128#64) = initSt →
      let rFin := evalStoreWorldStmt []
        (.pair (.forLoop 13 111 algFinLoopBody)
          (.ifNz 45 (.pair (.binOp .shl 118 52 9) (.forLoop 27 119 algXorLoopBody)) .nop)) eC wC
      readBlockBytes rFin.2.mem io = chachaSerialize (chachaAddState (chacha20Rounds 10 initSt) initSt) ∧
      readBlockBytes rFin.2.mem (ctx + 192#64) = chachaSerialize (chachaAddState (chacha20Rounds 10 initSt) initSt) := by
    intro eC wC hinvC hstWorkC hstInitC
    dsimp only
    rw [evalSW_pair_eq]
    have hFin :
        AlgEnv ctx io (evalStoreWorldStmt [] (.forLoop 13 111 algFinLoopBody) eC wC).1 ∧
        readStateFromMem (evalStoreWorldStmt [] (.forLoop 13 111 algFinLoopBody) eC wC).2.mem io =
          chachaAddState (chacha20Rounds 10 initSt) initSt ∧
        readStateFromMem (evalStoreWorldStmt [] (.forLoop 13 111 algFinLoopBody) eC wC).2.mem (ctx + 192#64) =
          chachaAddState (chacha20Rounds 10 initSt) initSt := by
      rw [evalSW_forLoop_eq, hinvC.s13, show (16#64 : BitVec 64).toNat = 16 from rfl]
      have hfl := algFinLoop_iter (ctx := ctx) (io := io) hdisj 0 16 (by decide)
        (updateSlot eC 111 0#64) wC (algEnv_update_fresh hinvC (by decide : algEnvSlots.contains 111 = false)) rfl
      rcases hfl with ⟨hinvD, hwordsD, _⟩
      refine ⟨hinvD, ?_, ?_⟩
      · rw [← hstWorkC, ← hstInitC]
        unfold readStateFromMem chachaAddState
        apply hstMkAll <;> exact (hwordsD _ (by decide) (by decide)).1
      · rw [← hstWorkC, ← hstInitC]
        unfold readStateFromMem chachaAddState
        apply hstMkAll <;> exact (hwordsD _ (by decide) (by decide)).2
    have hSkip : ∀ (eD : SlotEnv) (wD : World), AlgEnv ctx io eD →
        (evalStoreWorldStmt []
          (.ifNz 45 (.pair (.binOp .shl 118 52 9) (.forLoop 27 119 algXorLoopBody)) .nop) eD wD).2.mem =
        wD.mem := by
      intro eD wD hinvD
      simp only [evalStoreWorldStmt, hinvD.s45, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hSkip _ _ hFin.1, readBlockBytes_eq_chachaSerialize, readBlockBytes_eq_chachaSerialize,
        hFin.2.1, hFin.2.2]
    exact ⟨rfl, rfl⟩
  rw [evalSW_pair_eq, evalSW_pair_eq]
  have hB := hStageB _ _ hStageA.1 hStageA.2
  have hC := hStageC _ _ hB.1 hB.2.1 hB.2.2
  exact hStageD _ _ hC.1 hC.2.1 hC.2.2

/-- **Flagship Theorem (`chacha20Block_x86_bytes_eq_rfc8439`)**:
ZERO-GAP End-to-End Hardware-Bytes-to-RFC-8439 Equivalence!
Composes `NobleRfc8439LoopByteProof.sw_store_world_pcc_sound` (on the real 4,226-byte
`noble-lower compile-store-world` binary of `kernels/crypto/chacha20_block.nssa`) with
`chacha20BlockProg_op1_eq_rfc8439`:
For ANY valid `MemAbiInitState` (`op = 1`, `DisjointSpan ctx 256 io 64`, `SWEntryPreSat`,
arbitrary `stackMem0`, `1032 ≤ stackLimit`, `StackMemDisjoint`), and ANY `havoc`,
executing the exact 4,226 x86-64 machine bytes:
  1. Halts within `swStepBound`,
  2. Preserves System V AMD64 ABI (`rbx/rbp/r12..r15`, `rsp = rsp0 + 8`, `retPc = retAddr`,
     `maxStackUsed ≤ 1032`) and `memFramePreserved`,
  3. Returns `post.rax = 64#64`, AND
  4. Writes the EXACT 64-byte mathematical IETF RFC 8439 `NobleRfc8439Sem.chacha20Block`
     to BOTH `io[0..64)` (`init.rsi`) AND `ctx[192..256)` (`init.rdi + 192#64`)! -/
theorem chacha20Block_x86_bytes_eq_rfc8439
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (hdisjBuf : DisjointSpan init.rdi 256 init.rsi 64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1032 ≤ stackLimit)
    (hdisjStk : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat chacha20BlockEntryPre init writable) :
    let expected := chacha20Block (readKeyBytes init.mem0 init.rdi)
      (readWordNat init.mem0 init.rdi 11) (readNonceBytes init.mem0 init.rdi)
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked chacha20BlockChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound chacha20BlockProg [] init ∧
        post.halted = true ∧
        post.rax = 64#64 ∧
        readBlockBytes post.mem init.rsi = expected ∧
        readBlockBytes post.mem (init.rdi + 192#64) = expected ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1032 := by
  dsimp only
  intro havoc
  have hsound := sw_store_world_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisjStk hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg chacha20BlockProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have halg := chacha20BlockProg_op1_eq_rfc8439 init.rdi init.rsi init.rcx init.mem0 hdisjBuf
  dsimp only at halg
  rw [hop] at hrax hmemEq
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax, halg.1]
  · rw [hmemEq, halg.2.1]
  · rw [hmemEq, halg.2.2]

/-! ============================================================================
    SECTION 6: Concrete IETF RFC 8439 §2.3.2 Vector Directly on x86-64 Machine
               Execution + Constructive Non-Vacuity Witness
    ============================================================================ -/

/-- Concrete initial memory holding the official IETF RFC 8439 §2.3.2 test vector at
`ctx = 0x10000#64` (32-byte key at `[0..32)`, 12-byte nonce at `[32..44)`, counter `1` LE at `[44..48)`). -/
def rfc232CtxAddr : BitVec 64 := 0x10000#64
def rfc232IoAddr  : BitVec 64 := 0x20000#64

def rfc232InitMem : Mem := fun addr =>
  let off := (addr - rfc232CtxAddr).toNat
  if off < 32 then UInt8.ofNat (rfc232Key.getD off 0)
  else if off < 44 then UInt8.ofNat (rfc232Nonce.getD (off - 32) 0)
  else if off == 44 then (1 : UInt8)
  else (0 : UInt8)

def rfc232Readable : List MemRange :=
  [⟨rfc232CtxAddr, 256⟩, ⟨rfc232IoAddr, 2048⟩]

def rfc232InitState : MemAbiInitState where
  rdi := rfc232CtxAddr
  rsi := rfc232IoAddr
  rdx := 1#64
  rcx := 0#64
  rax0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r12_0 := 0#64
  r13_0 := 0#64
  r14_0 := 0#64
  r15_0 := 0#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := 0x800008#64
  retAddr := 0x400000#64
  mem0 := rfc232InitMem
  readable := rfc232Readable

private theorem rfc232_readKeyBytes_eq :
    readKeyBytes rfc232InitMem rfc232CtxAddr = rfc232Key := rfl

private theorem rfc232_readNonceBytes_eq :
    readNonceBytes rfc232InitMem rfc232CtxAddr = rfc232Nonce := rfl

private theorem rfc232_readCounter_eq :
    readWordNat rfc232InitMem rfc232CtxAddr 11 = 1 := rfl

private theorem rfc232_disjointBuf :
    DisjointSpan rfc232CtxAddr 256 rfc232IoAddr 64 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [rfc232CtxAddr, rfc232IoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at hnat
  omega

private theorem rfc232_stackDisjoint :
    StackMemDisjoint rfc232InitState.rsp0 2048 rfc232InitState.readable rfc232Readable := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [rfc232InitState, rfc232Readable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [rfc232Readable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem rfc232_entryPreSat :
    SWEntryPreSat chacha20BlockEntryPre rfc232InitState rfc232Readable := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [chacha20BlockEntryPre] at hp
  · intro p hp
    simp only [chacha20BlockEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
    · refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
  · intro p hp; simp [chacha20BlockEntryPre] at hp
  · intro p hp; simp [chacha20BlockEntryPre] at hp
  · intro p hp; simp [chacha20BlockEntryPre] at hp

/-- **Theorem (`chacha20Block_x86_bytes_rfc8439_2_3_2_vector`)**:
Concrete IETF RFC 8439 §2.3.2 64-byte test vector proved **directly on the x86-64 machine-code
execution** (`ExecStoreWorldLinked chacha20BlockChunks.flatten`) under arbitrary `stackMem0` and
universal `havoc`: returns `64#64` and writes the exact 64 bytes of `rfc232ExpectedBlock` to
`io[0..64)` (`0x20000`) and `ctx[192..256)` (`0x100c0`)! -/
theorem chacha20Block_x86_bytes_rfc8439_2_3_2_vector
    (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc) :
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked chacha20BlockChunks.flatten [] havoc steps
        (initCallLinkState rfc232InitState rfc232Readable 2048 stackMem0) post ∧
      post.halted = true ∧
      post.rax = 64#64 ∧
      readBlockBytes post.mem rfc232IoAddr = rfc232ExpectedBlock ∧
      readBlockBytes post.mem (rfc232CtxAddr + 192#64) = rfc232ExpectedBlock ∧
      post.maxStackUsed ≤ 1032 := by
  have hmain := chacha20Block_x86_bytes_eq_rfc8439 rfc232InitState rfc232Readable 2048 stackMem0
    rfl rfc232_disjointBuf (by decide) (by decide) rfc232_stackDisjoint rfc232_entryPreSat havoc
  rcases hmain with ⟨steps, post, hexec, _, hhalt, hrax, hio, hks, _, _, _, _, _, _, _, _, _, hstk⟩
  dsimp only [rfc232InitState] at hio hks
  rw [rfc232_readKeyBytes_eq, rfc232_readCounter_eq, rfc232_readNonceBytes_eq,
      rfc8439_2_3_2_chacha20_block_vector] at hio hks
  exact ⟨steps, post, hexec, hhalt, hrax, hio, hks, hstk⟩

/-- **Theorem (`chacha20Block_x86_bytes_eq_rfc8439_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of
`chacha20Block_x86_bytes_eq_rfc8439` are jointly satisfiable. -/
theorem chacha20Block_x86_bytes_eq_rfc8439_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rdx = 1#64 ∧
      DisjointSpan p.1.rdi 256 p.1.rsi 64 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      1032 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat chacha20BlockEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (rfc232InitState, rfc232Readable, 2048)
    ⟨rfl, rfc232_disjointBuf, by decide, by decide, rfc232_stackDisjoint, rfc232_entryPreSat⟩

#noble_nonvacuous_check chacha20BlockProg_op1_eq_rfc8439
#noble_nonvacuous_check chacha20Block_x86_bytes_eq_rfc8439
#noble_nonvacuous_check chacha20Block_x86_bytes_rfc8439_2_3_2_vector

end NobleRfc8439FullAlgByteProof
