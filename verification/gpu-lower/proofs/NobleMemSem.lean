import Std.Tactic.BVDecide

/-!
# Formal Byte-Addressed Memory, Frame Condition & Loop Semantics of `noble-ssa` (`GPU-HW-47A`)

Total, UB-free, poison-free `BitVec 64` semantics for `noble-ssa` functions operating over:
- Byte-addressed memory `Mem := BitVec 64 → UInt8` with little-endian `readU8`/`writeU8`,
  `readU16`/`writeU16`, `readU32`/`writeU32`, and `readU64`/`writeU64`.
- Explicit caller-memory frame preservation:
  `memFramePreserved (mem0 mem1 : Mem) (writableRanges : List (BitVec 64 × BitVec 64)) : Prop`
- Byte buffers & slices (`buf.u8`): `buf.load.u8`, `buf.store.u8`, `slice.load.u8`, `slice.store.u8`.
- 64-bit word buffers & slices (`buf`): `buf.load`, `buf.store`, `slice.load`, `slice.store`.
- All 12+ scalar `i64` ops, single- & multi-yield `if`, bounded counted loops `for %i = 0 .. N`,
  AND inductive arbitrary-`n` single-iteration loop-body transition semantics (`evalIterN`).
- Formal specifications for Noble's real RESP wire lexer (`lex_resp_wire`, `resp_classify_step`),
  FNV-1a byte-buffer hasher (`fnv1a_u8`), XOR-chained byte-buffer transform (`cbc_xor_u8`),
  64-bit prefix scan (`scan_i64_buf`), and direct buffer ops (`direct_buf_ops`).

All definitions are total and verified with zero `sorryAx` in pinned Lean 4.35.0.
-/

namespace NobleMemSem

/-! ## Byte-Addressed Memory State & Disjoint Range Algebra -/

/-- Total byte-addressed 64-bit memory map (`BitVec 64 → UInt8`). -/
abbrev Mem := BitVec 64 → UInt8

/-- Contiguous byte region `(base, byteLen)` in 64-bit address space. -/
abbrev MemRange := BitVec 64 × BitVec 64

/-- Decidable check whether byte address `addr` lies in `[r.1, r.1 + r.2)` (mod 2^64).
Returns `false` for empty ranges (`r.2 = 0`). -/
@[simp] def inRangeB (addr : BitVec 64) (r : MemRange) : Bool :=
  BitVec.ult (addr - r.1) r.2

/-- Propositional membership of byte address `addr` in range `r = (base, byteLen)`. -/
@[simp] def inRange (addr : BitVec 64) (r : MemRange) : Prop :=
  inRangeB addr r = true

/-- Decidable check whether the `width`-byte span `[addr, addr + width)` lies completely
inside `r = (base, byteLen)`. -/
@[simp] def inRangeSpanB (addr : BitVec 64) (width : Nat) (r : MemRange) : Bool :=
  let w := BitVec.ofNat 64 width
  BitVec.ule w r.2 && BitVec.ule (addr - r.1) (r.2 - w)

/-- Decidable check whether `addr` belongs to at least one range in `ranges`. -/
@[simp] def inAnyRangeB (addr : BitVec 64) : List MemRange → Bool
  | [] => false
  | r :: rs => inRangeB addr r || inAnyRangeB addr rs

/-- Decidable check whether the `width`-byte span at `addr` lies completely inside at least
one range in `ranges`. -/
@[simp] def inAnyRangeSpanB (addr : BitVec 64) (width : Nat) : List MemRange → Bool
  | [] => false
  | r :: rs => inRangeSpanB addr width r || inAnyRangeSpanB addr width rs

/-- Non-wrapping precondition for a byte range `(base, byteLen)` in 64-bit unsigned address space:
either empty (`byteLen == 0`) or `base ≤u base + (byteLen - 1)`. -/
@[simp] def noWrapB (r : MemRange) : Bool :=
  (r.2 == 0#64) || BitVec.ule r.1 (r.1 + (r.2 - 1#64))

/-- Decidable disjointness precondition for two non-wrapping byte ranges `r1` and `r2`. -/
@[simp] def rangesDisjointB (r1 r2 : MemRange) : Bool :=
  (r1.2 == 0#64) || (r2.2 == 0#64) ||
  BitVec.ult (r1.1 + (r1.2 - 1#64)) r2.1 ||
  BitVec.ult (r2.1 + (r2.2 - 1#64)) r1.1

/-- Explicit caller-memory frame condition: every byte address outside all `writableRanges`
retains its exact initial value `mem0 addr`. -/
def memFramePreserved (mem0 mem1 : Mem) (writableRanges : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ addr : BitVec 64, (∀ r ∈ writableRanges, ¬ inRange addr r) → mem1 addr = mem0 addr

/-! ## Little-Endian Memory Read & Write Primitives -/

/-- Read 1 byte (`UInt8`) from memory `m` at `addr`. -/
@[simp] def readU8 (m : Mem) (addr : BitVec 64) : UInt8 :=
  m addr

/-- Read 1 byte as `BitVec 8` from memory `m` at `addr`. -/
@[simp] def readU8Bv (m : Mem) (addr : BitVec 64) : BitVec 8 :=
  (m addr).toBitVec

/-- Read 1 byte from memory `m` at `addr` and zero-extend to `BitVec 64`. -/
@[simp] def readU8Zext64 (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 (m addr).toBitVec

/-- Write 1 byte (`UInt8`) to memory `m` at `addr`. -/
@[simp] def writeU8 (m : Mem) (addr : BitVec 64) (v : UInt8) : Mem :=
  fun a => cond (a == addr) v (m a)

/-- Write 1 byte (`BitVec 8`) to memory `m` at `addr`. -/
@[simp] def writeU8Bv (m : Mem) (addr : BitVec 64) (v : BitVec 8) : Mem :=
  writeU8 m addr (UInt8.ofBitVec v)

/-- Read little-endian 16-bit word from memory `m` at `addr`. -/
@[simp] def readU16 (m : Mem) (addr : BitVec 64) : BitVec 16 :=
  let b0 := BitVec.zeroExtend 16 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 16 (m (addr + 1#64)).toBitVec
  b0 ||| (b1 <<< 8#16)

/-- Write little-endian 16-bit word to memory `m` at `addr`. -/
@[simp] def writeU16 (m : Mem) (addr : BitVec 64) (v : BitVec 16) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 0 8 v)
  writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)

/-- Read little-endian 32-bit word from memory `m` at `addr`. -/
@[simp] def readU32 (m : Mem) (addr : BitVec 64) : BitVec 32 :=
  let b0 := BitVec.zeroExtend 32 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 32 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 32 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 32 (m (addr + 3#64)).toBitVec
  b0 ||| (b1 <<< 8#32) ||| (b2 <<< 16#32) ||| (b3 <<< 24#32)

/-- Write little-endian 32-bit word to memory `m` at `addr`. -/
@[simp] def writeU32 (m : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 0 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 16 8 v)
  writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 24 8 v)

/-- Read little-endian 64-bit word from memory `m` at `addr`. -/
@[simp] def readU64 (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 64 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 64 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 64 (m (addr + 3#64)).toBitVec
  let b4 := BitVec.zeroExtend 64 (m (addr + 4#64)).toBitVec
  let b5 := BitVec.zeroExtend 64 (m (addr + 5#64)).toBitVec
  let b6 := BitVec.zeroExtend 64 (m (addr + 6#64)).toBitVec
  let b7 := BitVec.zeroExtend 64 (m (addr + 7#64)).toBitVec
  b0 ||| (b1 <<< 8#64) ||| (b2 <<< 16#64) ||| (b3 <<< 24#64) |||
  (b4 <<< 32#64) ||| (b5 <<< 40#64) ||| (b6 <<< 48#64) ||| (b7 <<< 56#64)

/-- Write little-endian 64-bit word to memory `m` at `addr`. -/
@[simp] def writeU64 (m : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 0 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 16 8 v)
  let m3 := writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 24 8 v)
  let m4 := writeU8Bv m3 (addr + 4#64) (BitVec.extractLsb' 32 8 v)
  let m5 := writeU8Bv m4 (addr + 5#64) (BitVec.extractLsb' 40 8 v)
  let m6 := writeU8Bv m5 (addr + 6#64) (BitVec.extractLsb' 48 8 v)
  writeU8Bv m6 (addr + 7#64) (BitVec.extractLsb' 56 8 v)

/-- Conditional 1-byte write (`ok = false` leaves `m` unchanged while referencing `m` only ONCE,
preventing `2^k` AST blowup across `k` frame-checked stores). -/
@[simp] def writeU8Cond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : UInt8) : Mem :=
  fun a => cond (ok && (a == addr)) v (m a)

@[simp] def writeU8BvCond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : BitVec 8) : Mem :=
  writeU8Cond ok m addr (UInt8.ofBitVec v)

@[simp] def writeU16Cond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : BitVec 16) : Mem :=
  let m0 := writeU8BvCond ok m addr (BitVec.extractLsb' 0 8 v)
  writeU8BvCond ok m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)

@[simp] def writeU32Cond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let m0 := writeU8BvCond ok m addr (BitVec.extractLsb' 0 8 v)
  let m1 := writeU8BvCond ok m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)
  let m2 := writeU8BvCond ok m1 (addr + 2#64) (BitVec.extractLsb' 16 8 v)
  writeU8BvCond ok m2 (addr + 3#64) (BitVec.extractLsb' 24 8 v)

@[simp] def writeU64Cond (ok : Bool) (m : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := writeU8BvCond ok m addr (BitVec.extractLsb' 0 8 v)
  let m1 := writeU8BvCond ok m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)
  let m2 := writeU8BvCond ok m1 (addr + 2#64) (BitVec.extractLsb' 16 8 v)
  let m3 := writeU8BvCond ok m2 (addr + 3#64) (BitVec.extractLsb' 24 8 v)
  let m4 := writeU8BvCond ok m3 (addr + 4#64) (BitVec.extractLsb' 32 8 v)
  let m5 := writeU8BvCond ok m4 (addr + 5#64) (BitVec.extractLsb' 40 8 v)
  let m6 := writeU8BvCond ok m5 (addr + 6#64) (BitVec.extractLsb' 48 8 v)
  writeU8BvCond ok m6 (addr + 7#64) (BitVec.extractLsb' 56 8 v)

@[simp] theorem writeU8Cond_true (m : Mem) (addr : BitVec 64) (v : UInt8) :
    writeU8Cond true m addr v = writeU8 m addr v := rfl

@[simp] theorem writeU8Cond_false (m : Mem) (addr : BitVec 64) (v : UInt8) :
    writeU8Cond false m addr v = m := rfl

/-- Conditional memory blend: selects `mT` if `c = true` else `mE` pointwise. -/
@[simp] def condMem (c : Bool) (mT mE : Mem) : Mem :=
  fun a => cond c (mT a) (mE a)

@[simp] theorem condMem_true (mT mE : Mem) : condMem true mT mE = mT := rfl
@[simp] theorem condMem_false (mT mE : Mem) : condMem false mT mE = mE := rfl
@[simp] theorem condMem_same (c : Bool) (m : Mem) : condMem c m m = m := by
  cases c <;> rfl

/-! ## Core Memory & Frame Preservation Soundness Theorems -/

@[simp] theorem cond_uint8_toBitVec (c : Bool) (a b : UInt8) :
    (cond c a b).toBitVec = cond c a.toBitVec b.toBitVec := by
  cases c <;> rfl

theorem memFramePreserved_refl (m : Mem) (ranges : List MemRange) :
    memFramePreserved m m ranges := by
  intro _ _
  rfl

theorem memFramePreserved_trans {m0 m1 m2 : Mem} {ranges : List MemRange}
    (h01 : memFramePreserved m0 m1 ranges)
    (h12 : memFramePreserved m1 m2 ranges) :
    memFramePreserved m0 m2 ranges := by
  intro addr hout
  rw [h12 addr hout, h01 addr hout]

theorem condMem_preserves_frame (c : Bool) {m0 mT mE : Mem} {ranges : List MemRange}
    (hT : memFramePreserved m0 mT ranges)
    (hE : memFramePreserved m0 mE ranges) :
    memFramePreserved m0 (condMem c mT mE) ranges := by
  intro addr hout
  cases c
  · exact hE addr hout
  · exact hT addr hout

theorem rangesDisjointB_sound (r1 r2 : MemRange) (addr : BitVec 64)
    (hw1 : noWrapB r1 = true)
    (hw2 : noWrapB r2 = true)
    (hdisj : rangesDisjointB r1 r2 = true)
    (h1 : inRange addr r1) :
    ¬ inRange addr r2 := by
  rcases r1 with ⟨b1, l1⟩
  rcases r2 with ⟨b2, l2⟩
  intro h2
  simp only [noWrapB, rangesDisjointB, inRange, inRangeB, Bool.or_eq_true,
    beq_iff_eq, BitVec.ule, BitVec.ult, decide_eq_true_eq] at hw1 hw2 hdisj h1 h2
  have hl1_pos : 0 < l1.toNat := by
    have := (addr - b1).isLt; omega
  have hl2_pos : 0 < l2.toNat := by
    have := (addr - b2).isLt; omega
  have hl1_ne : l1 ≠ 0#64 := fun heq => by rw [heq] at hl1_pos; simp at hl1_pos
  have hl2_ne : l2 ≠ 0#64 := fun heq => by rw [heq] at hl2_pos; simp at hl2_pos
  have hw1' : b1.toNat ≤ (b1 + (l1 - 1#64)).toNat := hw1.resolve_left hl1_ne
  have hw2' : b2.toNat ≤ (b2 + (l2 - 1#64)).toNat := hw2.resolve_left hl2_ne
  have hdisj' : (b1 + (l1 - 1#64)).toNat < b2.toNat ∨ (b2 + (l2 - 1#64)).toNat < b1.toNat := by
    rcases hdisj with ((he | he) | hlt) | hlt
    · exact absurd he hl1_ne
    · exact absurd he hl2_ne
    · exact Or.inl hlt
    · exact Or.inr hlt
  have hb1 : b1.toNat < 2 ^ 64 := b1.isLt
  have hl1 : l1.toNat < 2 ^ 64 := l1.isLt
  have hb2 : b2.toNat < 2 ^ 64 := b2.isLt
  have hl2 : l2.toNat < 2 ^ 64 := l2.isLt
  have ha  : addr.toNat < 2 ^ 64 := addr.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hw1' hw2' hdisj' h1 h2
  omega

theorem inAnyRangeSpanB_exists {addr : BitVec 64} {w : Nat} {ranges : List MemRange}
    (h : inAnyRangeSpanB addr w ranges = true) :
    ∃ r ∈ ranges, inRangeSpanB addr w r = true := by
  induction ranges with
  | nil => simp at h
  | cons r rs ih =>
      simp only [inAnyRangeSpanB, Bool.or_eq_true] at h
      rcases h with hr | hrs
      · exact ⟨r, List.Mem.head _, hr⟩
      · rcases ih hrs with ⟨r', hr'mem, hr'ok⟩
        exact ⟨r', List.Mem.tail _ hr'mem, hr'ok⟩

/-- Pure-kernel (zero `bv_decide` axiom) span-membership theorem: for any span width `w < 2^64`
and offset `k < w`, if the `w`-byte span `[addr, addr + w)` lies inside `r`, then the byte at
`addr + k` lies inside `r`. Covers 1, 2, 4, 8, and 32-byte (AVX2) memory spans uniformly. -/
theorem span_byte_inRange_offset (addr : BitVec 64) (w k : Nat) (r : MemRange)
    (hw : w < 2 ^ 64) (hk : k < w)
    (h : inRangeSpanB addr w r = true) :
    inRange (addr + BitVec.ofNat 64 k) r := by
  rcases r with ⟨b, l⟩
  simp only [inRangeSpanB, inRange, inRangeB, Bool.and_eq_true, BitVec.ule, BitVec.ult,
    decide_eq_true_eq] at h ⊢
  rcases h with ⟨h1, h2⟩
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  have ha : addr.toNat < 2 ^ 64 := addr.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 h2 ⊢
  omega

private theorem span_byte_inRange_1 (addr : BitVec 64) (r : MemRange)
    (h : inRangeSpanB addr 1 r = true) : inRange addr r := by
  have h0 := span_byte_inRange_offset addr 1 0 r (by omega) (by omega) h
  simpa [BitVec.add_zero] using h0

private theorem span_byte_inRange_2 (addr : BitVec 64) (r : MemRange)
    (h : inRangeSpanB addr 2 r = true) :
    inRange addr r ∧ inRange (addr + 1#64) r := by
  refine ⟨?_, span_byte_inRange_offset addr 2 1 r (by omega) (by omega) h⟩
  have h0 := span_byte_inRange_offset addr 2 0 r (by omega) (by omega) h
  simpa [BitVec.add_zero] using h0

private theorem span_byte_inRange_4 (addr : BitVec 64) (r : MemRange)
    (h : inRangeSpanB addr 4 r = true) :
    inRange addr r ∧ inRange (addr + 1#64) r ∧
    inRange (addr + 2#64) r ∧ inRange (addr + 3#64) r := by
  refine ⟨?_,
    span_byte_inRange_offset addr 4 1 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 4 2 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 4 3 r (by omega) (by omega) h⟩
  have h0 := span_byte_inRange_offset addr 4 0 r (by omega) (by omega) h
  simpa [BitVec.add_zero] using h0

private theorem span_byte_inRange_8 (addr : BitVec 64) (r : MemRange)
    (h : inRangeSpanB addr 8 r = true) :
    inRange addr r ∧ inRange (addr + 1#64) r ∧
    inRange (addr + 2#64) r ∧ inRange (addr + 3#64) r ∧
    inRange (addr + 4#64) r ∧ inRange (addr + 5#64) r ∧
    inRange (addr + 6#64) r ∧ inRange (addr + 7#64) r := by
  refine ⟨?_,
    span_byte_inRange_offset addr 8 1 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 8 2 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 8 3 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 8 4 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 8 5 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 8 6 r (by omega) (by omega) h,
    span_byte_inRange_offset addr 8 7 r (by omega) (by omega) h⟩
  have h0 := span_byte_inRange_offset addr 8 0 r (by omega) (by omega) h
  simpa [BitVec.add_zero] using h0

theorem writeU8_preserves_frame {m0 m1 : Mem} {addr : BitVec 64} {v : UInt8}
    {ranges : List MemRange}
    (hframe : memFramePreserved m0 m1 ranges)
    (hin : ∃ r ∈ ranges, inRange addr r) :
    memFramePreserved m0 (writeU8 m1 addr v) ranges := by
  intro a hout
  rcases hin with ⟨r, hrmem, hrin⟩
  have hne : (a == addr) = false := by
    cases h : (a == addr)
    · rfl
    · have haeq : a = addr := eq_of_beq h
      subst haeq
      exact False.elim (hout r hrmem hrin)
  simp only [writeU8, hne, Bool.cond_false]
  exact hframe a hout

theorem writeU8Bv_preserves_frame {m0 m1 : Mem} {addr : BitVec 64} {v : BitVec 8}
    {ranges : List MemRange}
    (hframe : memFramePreserved m0 m1 ranges)
    (hin : inAnyRangeSpanB addr 1 ranges = true) :
    memFramePreserved m0 (writeU8Bv m1 addr v) ranges := by
  rcases inAnyRangeSpanB_exists hin with ⟨r, hrmem, hspan⟩
  exact writeU8_preserves_frame hframe ⟨r, hrmem, span_byte_inRange_1 addr r hspan⟩

theorem writeU16_preserves_frame {m0 m1 : Mem} {addr : BitVec 64} {v : BitVec 16}
    {ranges : List MemRange}
    (hframe : memFramePreserved m0 m1 ranges)
    (hin : inAnyRangeSpanB addr 2 ranges = true) :
    memFramePreserved m0 (writeU16 m1 addr v) ranges := by
  rcases inAnyRangeSpanB_exists hin with ⟨r, hrmem, hspan⟩
  rcases span_byte_inRange_2 addr r hspan with ⟨h0, h1⟩
  unfold writeU16 writeU8Bv
  apply writeU8_preserves_frame _ ⟨r, hrmem, h1⟩
  exact writeU8_preserves_frame hframe ⟨r, hrmem, h0⟩

theorem writeU32_preserves_frame {m0 m1 : Mem} {addr : BitVec 64} {v : BitVec 32}
    {ranges : List MemRange}
    (hframe : memFramePreserved m0 m1 ranges)
    (hin : inAnyRangeSpanB addr 4 ranges = true) :
    memFramePreserved m0 (writeU32 m1 addr v) ranges := by
  rcases inAnyRangeSpanB_exists hin with ⟨r, hrmem, hspan⟩
  rcases span_byte_inRange_4 addr r hspan with ⟨h0, h1, h2, h3⟩
  unfold writeU32 writeU8Bv
  apply writeU8_preserves_frame _ ⟨r, hrmem, h3⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h2⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h1⟩
  exact writeU8_preserves_frame hframe ⟨r, hrmem, h0⟩

theorem writeU64_preserves_frame {m0 m1 : Mem} {addr : BitVec 64} {v : BitVec 64}
    {ranges : List MemRange}
    (hframe : memFramePreserved m0 m1 ranges)
    (hin : inAnyRangeSpanB addr 8 ranges = true) :
    memFramePreserved m0 (writeU64 m1 addr v) ranges := by
  rcases inAnyRangeSpanB_exists hin with ⟨r, hrmem, hspan⟩
  rcases span_byte_inRange_8 addr r hspan with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold writeU64 writeU8Bv
  apply writeU8_preserves_frame _ ⟨r, hrmem, h7⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h6⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h5⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h4⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h3⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h2⟩
  apply writeU8_preserves_frame _ ⟨r, hrmem, h1⟩
  exact writeU8_preserves_frame hframe ⟨r, hrmem, h0⟩

theorem readU8Bv_writeU8Bv_same (m : Mem) (p : BitVec 64) (v : BitVec 8) :
    readU8Bv (writeU8Bv m p v) p = v := by
  simp only [readU8Bv, writeU8Bv, writeU8, beq_self_eq_true, Bool.cond_true, UInt8.toBitVec_ofBitVec]

private theorem bv64_add_ne_add_lt8 (p : BitVec 64) {a b : Nat}
    (ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    (p + BitVec.ofNat 64 a == p + BitVec.ofNat 64 b) = false := by
  apply beq_false_of_ne
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  have hp := p.isLt
  omega

private theorem bv64_self_ne_add_lt8 (p : BitVec 64) {b : Nat} (hb0 : 0 < b) (hb : b < 8) :
    (p == p + BitVec.ofNat 64 b) = false := by
  have h := bv64_add_ne_add_lt8 p (a := 0) (b := b) (by omega) hb (by omega)
  simpa using h

private theorem bv_getLsbD_byte0 {w : Nat} (v : BitVec w) (i : Nat) (hi : i < w) :
    (BitVec.zeroExtend w (BitVec.extractLsb' 0 8 v)).getLsbD i =
      if i < 8 then v.getLsbD i else false := by
  by_cases h8 : i < 8
  · simp [BitVec.zeroExtend, hi, h8]
  · simp [BitVec.zeroExtend, h8]

private theorem bv_getLsbD_byte_chunk {w : Nat} (v : BitVec w) (k i : Nat)
    (hk : 8 * k + 8 ≤ w) (hi : i < w) :
    (BitVec.zeroExtend w (BitVec.extractLsb' (8 * k) 8 v) <<< BitVec.ofNat w (8 * k)).getLsbD i =
      if 8 * k ≤ i ∧ i < 8 * k + 8 then v.getLsbD i else false := by
  have hlt : 8 * k < 2 ^ w := by
    have : w < 2 ^ w := Nat.lt_two_pow_self
    omega
  have hmod : (8 * k) % 2 ^ w = 8 * k := Nat.mod_eq_of_lt hlt
  by_cases h1 : 8 * k ≤ i
  · by_cases h2 : i < 8 * k + 8
    · have hge : ¬ (i < 8 * k) := by omega
      have hsub : i - 8 * k < 8 := by omega
      have hadd : 8 * k + (i - 8 * k) = i := by omega
      simp [BitVec.zeroExtend, hmod, h1, h2, hi, hge, hsub, hadd]
    · have hnsub : ¬ (i - 8 * k < 8) := by omega
      simp [BitVec.zeroExtend, hmod, h1, h2, hnsub]
  · have hlt' : i < 8 * k := by omega
    simp [BitVec.zeroExtend, hmod, h1, hlt']

theorem readU16_writeU16_same (m : Mem) (p : BitVec 64) (v : BitVec 16) :
    readU16 (writeU16 m p v) p = v := by
  have h01 : (p == p + 1#64) = false := bv64_self_ne_add_lt8 p (b := 1) (by omega) (by omega)
  simp only [readU16, writeU16, writeU8Bv, writeU8, UInt8.toBitVec_ofBitVec,
    beq_self_eq_true, h01, Bool.cond_true, Bool.cond_false]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc0 := bv_getLsbD_byte0 v i hi
  have hc1 := bv_getLsbD_byte_chunk v 1 i (by omega) hi
  rw [BitVec.getLsbD_or, hc0, hc1]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (8 ≤ i) by omega]
  · simp [h8, show 8 ≤ i by omega, show i < 16 by omega]

theorem readU32_writeU32_same (m : Mem) (p : BitVec 64) (v : BitVec 32) :
    readU32 (writeU32 m p v) p = v := by
  have h01 : (p == p + 1#64) = false := bv64_self_ne_add_lt8 p (b := 1) (by omega) (by omega)
  have h02 : (p == p + 2#64) = false := bv64_self_ne_add_lt8 p (b := 2) (by omega) (by omega)
  have h03 : (p == p + 3#64) = false := bv64_self_ne_add_lt8 p (b := 3) (by omega) (by omega)
  have h12 : (p + 1#64 == p + 2#64) = false := bv64_add_ne_add_lt8 p (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have h13 : (p + 1#64 == p + 3#64) = false := bv64_add_ne_add_lt8 p (a := 1) (b := 3) (by omega) (by omega) (by omega)
  have h23 : (p + 2#64 == p + 3#64) = false := bv64_add_ne_add_lt8 p (a := 2) (b := 3) (by omega) (by omega) (by omega)
  simp only [readU32, writeU32, writeU8Bv, writeU8, UInt8.toBitVec_ofBitVec,
    beq_self_eq_true, h01, h02, h03, h12, h13, h23, Bool.cond_true, Bool.cond_false]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc0 := bv_getLsbD_byte0 v i hi
  have hc1 := bv_getLsbD_byte_chunk v 1 i (by omega) hi
  have hc2 := bv_getLsbD_byte_chunk v 2 i (by omega) hi
  have hc3 := bv_getLsbD_byte_chunk v 3 i (by omega) hi
  simp only [BitVec.getLsbD_or, hc0, hc1, hc2, hc3]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show 8 ≤ i by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show 16 ≤ i by omega, show ¬ (24 ≤ i) by omega]
      · simp [h8, h16, h24, show 24 ≤ i by omega, show i < 32 by omega]

theorem readU64_writeU64_same (m : Mem) (p : BitVec 64) (v : BitVec 64) :
    readU64 (writeU64 m p v) p = v := by
  have h0 : ∀ b : Nat, 0 < b → b < 8 → (p == p + BitVec.ofNat 64 b) = false :=
    fun b h1 h2 => bv64_self_ne_add_lt8 p h1 h2
  have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b → (p + BitVec.ofNat 64 a == p + BitVec.ofNat 64 b) = false :=
    fun a b ha hb h => bv64_add_ne_add_lt8 p ha hb h
  simp only [readU64, writeU64, writeU8Bv, writeU8, UInt8.toBitVec_ofBitVec,
    beq_self_eq_true,
    h0 1 (by omega) (by omega), h0 2 (by omega) (by omega), h0 3 (by omega) (by omega),
    h0 4 (by omega) (by omega), h0 5 (by omega) (by omega), h0 6 (by omega) (by omega),
    h0 7 (by omega) (by omega),
    hne 1 2 (by omega) (by omega) (by omega), hne 1 3 (by omega) (by omega) (by omega),
    hne 1 4 (by omega) (by omega) (by omega), hne 1 5 (by omega) (by omega) (by omega),
    hne 1 6 (by omega) (by omega) (by omega), hne 1 7 (by omega) (by omega) (by omega),
    hne 2 3 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
    hne 2 5 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega),
    hne 2 7 (by omega) (by omega) (by omega),
    hne 3 4 (by omega) (by omega) (by omega), hne 3 5 (by omega) (by omega) (by omega),
    hne 3 6 (by omega) (by omega) (by omega), hne 3 7 (by omega) (by omega) (by omega),
    hne 4 5 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega),
    hne 4 7 (by omega) (by omega) (by omega),
    hne 5 6 (by omega) (by omega) (by omega), hne 5 7 (by omega) (by omega) (by omega),
    hne 6 7 (by omega) (by omega) (by omega),
    Bool.cond_true, Bool.cond_false]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc0 := bv_getLsbD_byte0 v i hi
  have hc1 := bv_getLsbD_byte_chunk v 1 i (by omega) hi
  have hc2 := bv_getLsbD_byte_chunk v 2 i (by omega) hi
  have hc3 := bv_getLsbD_byte_chunk v 3 i (by omega) hi
  have hc4 := bv_getLsbD_byte_chunk v 4 i (by omega) hi
  have hc5 := bv_getLsbD_byte_chunk v 5 i (by omega) hi
  have hc6 := bv_getLsbD_byte_chunk v 6 i (by omega) hi
  have hc7 := bv_getLsbD_byte_chunk v 7 i (by omega) hi
  simp only [BitVec.getLsbD_or, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
      show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show 8 ≤ i by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
        show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show 16 ≤ i by omega, show ¬ (24 ≤ i) by omega,
          show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show 24 ≤ i by omega,
            show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32, h40, show 32 ≤ i by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32, h40, h48, show 40 ≤ i by omega,
                show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, show 48 ≤ i by omega]
              · simp [h8, h16, h24, h32, h40, h48, h56, show 56 ≤ i by omega, show i < 64 by omega]

theorem writeU8BvCond_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 8)
    (ranges : List MemRange) :
    memFramePreserved m (writeU8BvCond (inAnyRangeSpanB addr 1 ranges) m addr v) ranges := by
  cases h : inAnyRangeSpanB addr 1 ranges
  · exact memFramePreserved_refl _ _
  · exact writeU8Bv_preserves_frame (memFramePreserved_refl _ _) h

theorem writeU16Cond_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 16)
    (ranges : List MemRange) :
    memFramePreserved m (writeU16Cond (inAnyRangeSpanB addr 2 ranges) m addr v) ranges := by
  cases h : inAnyRangeSpanB addr 2 ranges
  · exact memFramePreserved_refl _ _
  · exact writeU16_preserves_frame (memFramePreserved_refl _ _) h

theorem writeU32Cond_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 32)
    (ranges : List MemRange) :
    memFramePreserved m (writeU32Cond (inAnyRangeSpanB addr 4 ranges) m addr v) ranges := by
  cases h : inAnyRangeSpanB addr 4 ranges
  · exact memFramePreserved_refl _ _
  · exact writeU32_preserves_frame (memFramePreserved_refl _ _) h

theorem writeU64Cond_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 64)
    (ranges : List MemRange) :
    memFramePreserved m (writeU64Cond (inAnyRangeSpanB addr 8 ranges) m addr v) ranges := by
  cases h : inAnyRangeSpanB addr 8 ranges
  · exact memFramePreserved_refl _ _
  · exact writeU64_preserves_frame (memFramePreserved_refl _ _) h

/-- Non-overlapping 1-byte read past a conditional 1-byte write. -/
theorem readU8Bv_writeU8BvCond_ne (ok : Bool) (m : Mem) (p q : BitVec 64) (v : BitVec 8)
    (h : (q == p) = false) :
    readU8Bv (writeU8BvCond ok m p v) q = readU8Bv m q := by
  simp only [readU8Bv, writeU8BvCond, writeU8Cond, h, Bool.and_false, Bool.cond_false]

private theorem bv64_ne_of_ule8 (p q : BitVec 64) (k : Nat) (hk : k < 8)
    (h : BitVec.ule 8#64 (q - p) = true) :
    (q == p + BitVec.ofNat 64 k) = false := by
  simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  cases hb : (q == p + BitVec.ofNat 64 k)
  · rfl
  · have heq : q = p + BitVec.ofNat 64 k := eq_of_beq hb
    have hq := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hq
    have hp : p.toNat < 2 ^ 64 := p.isLt
    have hq_lt : q.toNat < 2 ^ 64 := q.isLt
    omega

private theorem writeU64Cond_apply_ne (ok : Bool) (m : Mem) (p q v : BitVec 64)
    (h : BitVec.ule 8#64 (q - p) = true) :
    writeU64Cond ok m p v q = m q := by
  have h0 : (q == p) = false := by
    simpa [BitVec.add_zero] using bv64_ne_of_ule8 p q 0 (by omega) h
  have h1 : (q == p + 1#64) = false := bv64_ne_of_ule8 p q 1 (by omega) h
  have h2 : (q == p + 2#64) = false := bv64_ne_of_ule8 p q 2 (by omega) h
  have h3 : (q == p + 3#64) = false := bv64_ne_of_ule8 p q 3 (by omega) h
  have h4 : (q == p + 4#64) = false := bv64_ne_of_ule8 p q 4 (by omega) h
  have h5 : (q == p + 5#64) = false := bv64_ne_of_ule8 p q 5 (by omega) h
  have h6 : (q == p + 6#64) = false := bv64_ne_of_ule8 p q 6 (by omega) h
  have h7 : (q == p + 7#64) = false := bv64_ne_of_ule8 p q 7 (by omega) h
  simp only [writeU64Cond, writeU8BvCond, writeU8Cond, h0, h1, h2, h3, h4, h5, h6, h7,
    Bool.and_false, Bool.cond_false]

private theorem bv64_ule8_shift (p q : BitVec 64) (k : Nat) (hk : k < 8)
    (h : (BitVec.ule 8#64 (q - p) && BitVec.ule 8#64 (p - q)) = true) :
    BitVec.ule 8#64 ((q + BitVec.ofNat 64 k) - p) = true := by
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  have hp : p.toNat < 2 ^ 64 := p.isLt
  have hq : q.toNat < 2 ^ 64 := q.isLt
  omega

/-- Non-overlapping 64-bit read past a conditional 64-bit write (eliminates `8^k` blowup!). -/
theorem readU64_writeU64Cond_disjoint (ok : Bool) (m : Mem) (p q v : BitVec 64)
    (h : (BitVec.ule 8#64 (q - p) && BitVec.ule 8#64 (p - q)) = true) :
    readU64 (writeU64Cond ok m p v) q = readU64 m q := by
  have d0 : BitVec.ule 8#64 (q - p) = true := by
    simpa [BitVec.add_zero] using bv64_ule8_shift p q 0 (by omega) h
  have d1 : BitVec.ule 8#64 ((q + 1#64) - p) = true := bv64_ule8_shift p q 1 (by omega) h
  have d2 : BitVec.ule 8#64 ((q + 2#64) - p) = true := bv64_ule8_shift p q 2 (by omega) h
  have d3 : BitVec.ule 8#64 ((q + 3#64) - p) = true := bv64_ule8_shift p q 3 (by omega) h
  have d4 : BitVec.ule 8#64 ((q + 4#64) - p) = true := bv64_ule8_shift p q 4 (by omega) h
  have d5 : BitVec.ule 8#64 ((q + 5#64) - p) = true := bv64_ule8_shift p q 5 (by omega) h
  have d6 : BitVec.ule 8#64 ((q + 6#64) - p) = true := bv64_ule8_shift p q 6 (by omega) h
  have d7 : BitVec.ule 8#64 ((q + 7#64) - p) = true := bv64_ule8_shift p q 7 (by omega) h
  simp only [readU64,
    writeU64Cond_apply_ne ok m p q v d0,
    writeU64Cond_apply_ne ok m p (q + 1#64) v d1,
    writeU64Cond_apply_ne ok m p (q + 2#64) v d2,
    writeU64Cond_apply_ne ok m p (q + 3#64) v d3,
    writeU64Cond_apply_ne ok m p (q + 4#64) v d4,
    writeU64Cond_apply_ne ok m p (q + 5#64) v d5,
    writeU64Cond_apply_ne ok m p (q + 6#64) v d6,
    writeU64Cond_apply_ne ok m p (q + 7#64) v d7]

/-- Non-overlapping 64-bit read at `base + c2` past a write at `base + c1` when `|c2 - c1| >= 8`. -/
theorem readU64_writeU64Cond_base_off (ok : Bool) (m : Mem) (base c1 c2 v : BitVec 64)
    (h : (BitVec.ule 8#64 (c2 - c1) && BitVec.ule 8#64 (c1 - c2)) = true) :
    readU64 (writeU64Cond ok m (base + c1) v) (base + c2) = readU64 m (base + c2) := by
  apply readU64_writeU64Cond_disjoint
  have h1 : (base + c2) - (base + c1) = c2 - c1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    have := base.isLt; have := c1.isLt; have := c2.isLt; omega
  have h2 : (base + c1) - (base + c2) = c1 - c2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    have := base.isLt; have := c1.isLt; have := c2.isLt; omega
  rw [h1, h2]
  exact h

/-- Non-overlapping 64-bit read at `base + c2` past a write at `base` when `8 <=u c2 <=u 2^64 - 8`. -/
theorem readU64_writeU64Cond_base0 (ok : Bool) (m : Mem) (base c2 v : BitVec 64)
    (h : (BitVec.ule 8#64 c2 && BitVec.ule 8#64 (0#64 - c2)) = true) :
    readU64 (writeU64Cond ok m base v) (base + c2) = readU64 m (base + c2) := by
  have h' := readU64_writeU64Cond_base_off ok m base 0#64 c2 v (by simpa [BitVec.sub_zero] using h)
  simpa [BitVec.add_zero] using h'

/-- Disjoint-buffer 64-bit read past a conditional 64-bit write into a disjoint slice. -/
theorem readU64_writeU64Cond_ranges_disjoint (ok : Bool) (m : Mem) (r1 r2 : MemRange) (p q v : BitVec 64)
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true) (hdisj : rangesDisjointB r1 r2 = true)
    (hp : inRangeSpanB p 8 r1 = true) (hq : inRangeSpanB q 8 r2 = true) :
    readU64 (writeU64Cond ok m p v) q = readU64 m q := by
  have hp8 := span_byte_inRange_8 p r1 hp
  have hq8 := span_byte_inRange_8 q r2 hq
  have hbyte : ∀ a : BitVec 64, inRange a r2 → writeU64Cond ok m p v a = m a := by
    intro a ha
    have hne : ∀ x : BitVec 64, inRange x r1 → (a == x) = false := by
      intro x hx
      cases h : (a == x)
      · rfl
      · have heq := eq_of_beq h; subst heq
        exact False.elim (rangesDisjointB_sound r1 r2 a hw1 hw2 hdisj hx ha)
    simp only [writeU64Cond, writeU8BvCond, writeU8Cond,
      hne p hp8.1, hne (p + 1#64) hp8.2.1, hne (p + 2#64) hp8.2.2.1, hne (p + 3#64) hp8.2.2.2.1,
      hne (p + 4#64) hp8.2.2.2.2.1, hne (p + 5#64) hp8.2.2.2.2.2.1,
      hne (p + 6#64) hp8.2.2.2.2.2.2.1, hne (p + 7#64) hp8.2.2.2.2.2.2.2,
      Bool.and_false, Bool.cond_false]
  simp only [readU64,
    hbyte q hq8.1, hbyte (q + 1#64) hq8.2.1, hbyte (q + 2#64) hq8.2.2.1, hbyte (q + 3#64) hq8.2.2.2.1,
    hbyte (q + 4#64) hq8.2.2.2.2.1, hbyte (q + 5#64) hq8.2.2.2.2.2.1,
    hbyte (q + 6#64) hq8.2.2.2.2.2.2.1, hbyte (q + 7#64) hq8.2.2.2.2.2.2.2]

/-- Disjoint-buffer 1-byte read past a conditional 1-byte write into a disjoint slice. -/
theorem readU8Bv_writeU8BvCond_ranges_disjoint (ok : Bool) (m : Mem) (r1 r2 : MemRange) (p q : BitVec 64) (v : BitVec 8)
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true) (hdisj : rangesDisjointB r1 r2 = true)
    (hp : inRangeSpanB p 1 r1 = true) (hq : inRangeSpanB q 1 r2 = true) :
    readU8Bv (writeU8BvCond ok m p v) q = readU8Bv m q := by
  have hp1 := span_byte_inRange_1 p r1 hp
  have hq1 := span_byte_inRange_1 q r2 hq
  apply readU8Bv_writeU8BvCond_ne
  cases h : (q == p)
  · rfl
  · have heq := eq_of_beq h; subst heq
    exact False.elim (rangesDisjointB_sound r1 r2 q hw1 hw2 hdisj hp1 hq1)

/-! ## `noble-ssa` Memory & Counted-Loop AST -/

/-- Operand in a `noble-ssa` memory statement: SSA variable ID or 64-bit immediate. -/
inductive MemOperand where
  | var (id : Nat)
  | imm (val : BitVec 64)
  deriving Repr, DecidableEq

/-- Total wrapping binary `i64` operations of `noble-ssa`. -/
inductive MemBinOp where
  | add
  | sub
  | mul
  | xor
  | and
  | or
  | shl
  | shr
  | lt
  | eq
  | ne
  | le
  | gt
  | ge
  deriving Repr, DecidableEq

/-- Unary scalar `i64` operation of `noble-ssa`. -/
inductive MemUnOp where
  | neg
  deriving Repr, DecidableEq

/-- Structured `noble-ssa` statements with byte/word memory operations, `if/yield`,
multi-yield `if`, and bounded counted `for` loops (`iterate %n (%i, %acc = ...)`). -/
inductive MemStmt where
  | bin          (dst : Nat) (op : MemBinOp) (lhs rhs : MemOperand)
  | un           (dst : Nat) (op : MemUnOp) (arg : MemOperand)
  /-- `buf.load.u8 %base, %idx`: zero-extended byte load at `base + idx`. -/
  | bufLoadU8    (dst : Nat) (base idx : MemOperand)
  /-- `buf.store.u8 %base, %idx, %val`: low-byte store at `base + idx`. -/
  | bufStoreU8   (base idx val : MemOperand)
  /-- `buf.load %base, %idx`: 64-bit word load at `base + (idx <<< 3)`. -/
  | bufLoad      (dst : Nat) (base idx : MemOperand)
  /-- `buf.store %base, %idx, %val`: 64-bit word store at `base + (idx <<< 3)`. -/
  | bufStore     (base idx val : MemOperand)
  /-- `slice.load.u8 (base, len), idx`: bounds-checked (`0 <=s idx <s len`) byte load; OOB yields `0`. -/
  | sliceLoadU8  (dst : Nat) (base len idx : MemOperand)
  /-- `slice.store.u8 (base, len), idx, val`: bounds-checked byte store; OOB is no-op. -/
  | sliceStoreU8 (base len idx val : MemOperand)
  /-- `slice.load (base, len), idx`: bounds-checked 64-bit word load (stride 8); OOB yields `0`. -/
  | sliceLoad    (dst : Nat) (base len idx : MemOperand)
  /-- `slice.store (base, len), idx, val`: bounds-checked 64-bit word store (stride 8); OOB is no-op. -/
  | sliceStore   (base len idx val : MemOperand)
  /-- Single-yield `if cond { thenStmts; yield thenYield } else { elseStmts; yield elseYield }`. -/
  | ite          (dst : Nat) (cond : MemOperand)
                 (thenStmts : List MemStmt) (thenYield : MemOperand)
                 (elseStmts : List MemStmt) (elseYield : MemOperand)
  /-- Multi-yield `if` updating a tuple of SSA variables (models struct/enum yields cleanly). -/
  | iteMulti     (dsts : List Nat) (cond : MemOperand)
                 (thenStmts : List MemStmt) (thenYields : List MemOperand)
                 (elseStmts : List MemStmt) (elseYields : List MemOperand)
  /-- Bounded counted loop `for %iterVar = 0 .. bound` with loop-carried accumulators
      `accInits = [(varId, initOp), ...]`, body `body`, yielded next values `accYields`,
      and static unroll cap `maxUnroll`. Final accumulator values are bound to `finalDsts`. -/
  | forLoop      (iterVar : Nat) (bound : MemOperand)
                 (accInits : List (Nat × MemOperand))
                 (body : List MemStmt) (accYields : List MemOperand)
                 (finalDsts : List Nat) (maxUnroll : Nat)
  deriving Repr

/-- A memory-and-loop `noble-ssa` function body.
Positional arguments (both buffer base pointers and scalar `i64` args) occupy variable IDs `0, 1, ...`. -/
structure MemProgram where
  stmts : List MemStmt
  ret   : MemOperand
  deriving Repr

/-- Runtime SSA environment mapping variable IDs to 64-bit values. -/
abbrev MemEnv := List (Nat × BitVec 64)

/-- Execution state of a `noble-ssa` memory program: SSA environment + byte-addressed memory. -/
structure MemExecState where
  env : MemEnv
  mem : Mem

/-- Observable result of evaluating a `MemProgram`: returned `i64` + post-memory. -/
structure MemEvalResult where
  retVal : BitVec 64
  mem    : Mem

/-! ## Total, UB-Free Denotational Evaluator -/

@[simp] def lookupMemEnv : MemEnv → Nat → BitVec 64
  | [], _ => 0#64
  | (k, v) :: rest, id => match Nat.beq k id with | true => v | false => lookupMemEnv rest id

@[simp] def initMemEnvAux (idx : Nat) : List (BitVec 64) → MemEnv
  | [] => []
  | v :: rest => (idx, v) :: initMemEnvAux (Nat.succ idx) rest

@[simp] def initMemEnv (args : List (BitVec 64)) : MemEnv :=
  initMemEnvAux 0 args

@[simp] def evalMemBinOp : MemBinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .shl, a, b => a <<< (b &&& 63#64)
  | .shr, a, b => a >>> (b &&& 63#64)
  | .lt,  a, b => cond (BitVec.slt a b) 1#64 0#64
  | .eq,  a, b => cond (a == b) 1#64 0#64
  | .ne,  a, b => cond (a != b) 1#64 0#64
  | .le,  a, b => cond (BitVec.sle a b) 1#64 0#64
  | .gt,  a, b => cond (BitVec.slt b a) 1#64 0#64
  | .ge,  a, b => cond (BitVec.sle b a) 1#64 0#64

@[simp] def evalMemUnOp : MemUnOp → BitVec 64 → BitVec 64
  | .neg, a => 0#64 - a

@[simp] def evalMemOperand (env : MemEnv) : MemOperand → BitVec 64
  | .var id => lookupMemEnv env id
  | .imm v  => v

/-- Bind a list of `(varId, value)` pairs onto the front of `env`. -/
@[simp] def bindMany (env : MemEnv) : List Nat → List (BitVec 64) → MemEnv
  | [], _ => env
  | _, [] => env
  | k :: ks, v :: vs => (k, v) :: bindMany env ks vs

/-- Evaluate a list of operands in `env`. -/
@[simp] def evalOperands (env : MemEnv) : List MemOperand → List (BitVec 64)
  | [] => []
  | o :: os => evalMemOperand env o :: evalOperands env os

/-- Pointwise conditional selection over two equal-length value lists. -/
@[simp] def condVals (c : Bool) : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)
  | [], _ => []
  | _, [] => []
  | t :: ts, e :: es => cond c t e :: condVals c ts es

/-- Bounds check matching `noble-gpu-lower`'s `slice.load` / `slice.store`: `0 <=s idx <s len`. -/
@[simp] def sliceIdxInBounds (idx len : BitVec 64) : Bool :=
  BitVec.sle 0#64 idx && BitVec.slt idx len

/-- Bounded counted loop evaluator structurally recursive on `rem : Nat` (kept outside the
`MemStmt` mutual block so `evalMemStmt`/`evalMemStmts` compile to pure structural recursion
with zero `WellFounded.fix` overhead). -/
@[simp] def evalMemForLoopAux (step : BitVec 64 → List (BitVec 64) × Mem → List (BitVec 64) × Mem)
    (bound : BitVec 64) (idx : Nat) (accVals : List (BitVec 64)) (mem : Mem) :
    Nat → List (BitVec 64) × Mem
  | 0 => (accVals, mem)
  | rem + 1 =>
      let iBv := BitVec.ofNat 64 idx
      let active := BitVec.slt iBv bound
      let next := step iBv (accVals, mem)
      cond active (evalMemForLoopAux step bound (idx + 1) next.1 next.2 rem) (accVals, mem)

mutual
  /-- Evaluate a single `MemStmt` on `(env, mem)` (pure structural recursion on `MemStmt`). -/
  @[simp] def evalMemStmt (st : MemExecState) : MemStmt → MemExecState
    | .bin dst op lhs rhs =>
        let a := evalMemOperand st.env lhs
        let b := evalMemOperand st.env rhs
        { st with env := (dst, evalMemBinOp op a b) :: st.env }
    | .un dst op arg =>
        let a := evalMemOperand st.env arg
        { st with env := (dst, evalMemUnOp op a) :: st.env }
    | .bufLoadU8 dst baseOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let v    := readU8Zext64 st.mem (base + idx)
        { st with env := (dst, v) :: st.env }
    | .bufStoreU8 baseOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        { st with mem := writeU8Bv st.mem (base + idx) (BitVec.extractLsb' 0 8 val) }
    | .bufLoad dst baseOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let v    := readU64 st.mem (base + (idx <<< 3#64))
        { st with env := (dst, v) :: st.env }
    | .bufStore baseOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        { st with mem := writeU64 st.mem (base + (idx <<< 3#64)) val }
    | .sliceLoadU8 dst baseOp lenOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let ok   := sliceIdxInBounds idx len
        let v    := cond ok (readU8Zext64 st.mem (base + idx)) 0#64
        { st with env := (dst, v) :: st.env }
    | .sliceStoreU8 baseOp lenOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        let ok   := sliceIdxInBounds idx len
        let mem' := condMem ok (writeU8Bv st.mem (base + idx) (BitVec.extractLsb' 0 8 val)) st.mem
        { st with mem := mem' }
    | .sliceLoad dst baseOp lenOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let ok   := sliceIdxInBounds idx len
        let v    := cond ok (readU64 st.mem (base + (idx <<< 3#64))) 0#64
        { st with env := (dst, v) :: st.env }
    | .sliceStore baseOp lenOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        let ok   := sliceIdxInBounds idx len
        let mem' := condMem ok (writeU64 st.mem (base + (idx <<< 3#64)) val) st.mem
        { st with mem := mem' }
    | .ite dst condOp thenStmts thenYield elseStmts elseYield =>
        let c   := evalMemOperand st.env condOp != 0#64
        let stT := evalMemStmts st thenStmts
        let stE := evalMemStmts st elseStmts
        let tv  := evalMemOperand stT.env thenYield
        let ev  := evalMemOperand stE.env elseYield
        { env := (dst, cond c tv ev) :: st.env
          mem := condMem c stT.mem stE.mem }
    | .iteMulti dsts condOp thenStmts thenYields elseStmts elseYields =>
        let c    := evalMemOperand st.env condOp != 0#64
        let stT  := evalMemStmts st thenStmts
        let stE  := evalMemStmts st elseStmts
        let tvs  := evalOperands stT.env thenYields
        let evs  := evalOperands stE.env elseYields
        let vals := condVals c tvs evs
        { env := bindMany st.env dsts vals
          mem := condMem c stT.mem stE.mem }
    | .forLoop iterVar boundOp accInits body accYields finalDsts maxUnroll =>
        let bound    := evalMemOperand st.env boundOp
        let accIds   := accInits.map Prod.fst
        let initVals := accInits.map (fun p => evalMemOperand st.env p.2)
        let stepFn   := fun (iBv : BitVec 64) (cur : List (BitVec 64) × Mem) =>
          let bodyEnv := (iterVar, iBv) :: bindMany st.env accIds cur.1
          let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } body
          (evalOperands afterBody.env accYields, afterBody.mem)
        let (finalVals, finalMem) :=
          evalMemForLoopAux stepFn bound 0 initVals st.mem maxUnroll
        { env := bindMany st.env finalDsts finalVals
          mem := finalMem }

  /-- Evaluate a sequence of `MemStmt`s. -/
  @[simp] def evalMemStmts (st : MemExecState) : List MemStmt → MemExecState
    | [] => st
    | s :: rest => evalMemStmts (evalMemStmt st s) rest
end

/-- Named loop-evaluation wrapper delegating directly to `evalMemForLoopAux`. -/
@[simp] def evalMemForLoop (outerEnv : MemEnv) (iterVar : Nat) (bound : BitVec 64)
    (accIds : List Nat) (body : List MemStmt) (accYields : List MemOperand)
    (idx : Nat) (accVals : List (BitVec 64)) (mem : Mem) (rem : Nat) :
    List (BitVec 64) × Mem :=
  evalMemForLoopAux
    (fun iBv cur =>
      let bodyEnv := (iterVar, iBv) :: bindMany outerEnv accIds cur.1
      let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } body
      (evalOperands afterBody.env accYields, afterBody.mem))
    bound idx accVals mem rem

/-- Evaluate a `MemProgram` on positional `BitVec 64` arguments and initial caller memory `mem0`. -/
@[simp] def evalMemProgram (prog : MemProgram) (args : List (BitVec 64)) (mem0 : Mem) :
    MemEvalResult :=
  let fin := evalMemStmts { env := initMemEnv args, mem := mem0 } prog.stmts
  { retVal := evalMemOperand fin.env prog.ret, mem := fin.mem }

/-! ## Arbitrary-`n` Inductive Single-Iteration Loop-Body Transition Semantics -/

/-- Execute one single iteration of a counted loop body at iteration index `iBv`. -/
@[simp] def evalLoopBodyStep (outerEnv : MemEnv) (iterVar : Nat) (accIds : List Nat)
    (body : List MemStmt) (accYields : List MemOperand)
    (iBv : BitVec 64) (state : List (BitVec 64) × Mem) : List (BitVec 64) × Mem :=
  let bodyEnv := (iterVar, iBv) :: bindMany outerEnv accIds state.1
  let afterBody := evalMemStmts { env := bodyEnv, mem := state.2 } body
  (evalOperands afterBody.env accYields, afterBody.mem)

/-- Inductive arbitrary-`n` iteration of any single-step transition `step : BitVec 64 → α → α`
for `i = 0, 1, ..., n - 1`. -/
@[simp] def evalIterN {α : Type} (step : BitVec 64 → α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => step (BitVec.ofNat 64 n) (evalIterN step n s)

/-- Shifted arbitrary-`n` iteration starting from offset `baseIdx`. -/
@[simp] def evalIterFrom {α : Type} (step : BitVec 64 → α → α) (baseIdx : Nat) : Nat → α → α
  | 0, s => s
  | n + 1, s => evalIterFrom step (baseIdx + 1) n (step (BitVec.ofNat 64 baseIdx) s)

theorem evalIterN_zero {α : Type} (step : BitVec 64 → α → α) (s : α) :
    evalIterN step 0 s = s := rfl

theorem evalIterN_succ {α : Type} (step : BitVec 64 → α → α) (n : Nat) (s : α) :
    evalIterN step (n + 1) s = step (BitVec.ofNat 64 n) (evalIterN step n s) := rfl

theorem evalIterFrom_add {α : Type} (step : BitVec 64 → α → α) (base m k : Nat) (s : α) :
    evalIterFrom step base (m + k) s = evalIterFrom step (base + m) k (evalIterFrom step base m s) := by
  induction m generalizing base s with
  | zero => simp [evalIterFrom]
  | succ m ih =>
      have h : m + 1 + k = (m + k) + 1 := by omega
      rw [h]
      simp only [evalIterFrom]
      rw [ih (base + 1) (step (BitVec.ofNat 64 base) s)]
      have h2 : base + 1 + m = base + (m + 1) := by omega
      rw [h2]

theorem evalIterFrom_zero_eq_evalIterN {α : Type} (step : BitVec 64 → α → α) (n : Nat) (s : α) :
    evalIterFrom step 0 n s = evalIterN step n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [evalIterN_succ, ← ih s]
      have h := evalIterFrom_add step 0 n 1 s
      simpa [evalIterFrom] using h

/-- Inductive frame-preservation theorem for arbitrary `n : Nat`: if each single iteration
preserves `memFramePreserved`, then iterating `n` times preserves `memFramePreserved` for
every `n : Nat` (unbounded!). -/
theorem evalIterN_frame_preserved {σ : Type} (step : BitVec 64 → σ × Mem → σ × Mem)
    (ranges : List MemRange)
    (hStep : ∀ (i : BitVec 64) (s : σ) (m0 m1 : Mem),
      memFramePreserved m0 m1 ranges → memFramePreserved m0 (step i (s, m1)).2 ranges)
    (n : Nat) (s0 : σ) (m0 : Mem) :
    memFramePreserved m0 (evalIterN step n (s0, m0)).2 ranges := by
  induction n with
  | zero => exact memFramePreserved_refl m0 ranges
  | succ n ih =>
      simp only [evalIterN]
      exact hStep (BitVec.ofNat 64 n) (evalIterN step n (s0, m0)).1 m0
        (evalIterN step n (s0, m0)).2 ih

/-- Equivalence between bounded `evalMemForLoop` (with `maxUnroll >= n` and `n < 2^63`)
and inductive `evalIterN` for any concrete iteration count `n`. -/
private theorem slt_ofNat_lt {i n : Nat} (hi : i < n) (hn : n < 2^63) :
    BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true := by
  rw [BitVec.slt, decide_eq_true_iff]
  have h1 : (BitVec.ofNat 64 i).toInt = (i : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]
    omega
  have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]
    omega
  omega

private theorem slt_ofNat_ge {i n : Nat} (hi : n ≤ i) (hi2 : i < 2^63) (hn : n < 2^63) :
    BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false := by
  rw [BitVec.slt, decide_eq_false_iff_not]
  have h1 : (BitVec.ofNat 64 i).toInt = (i : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]
    omega
  have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]
    omega
  omega

theorem evalMemForLoop_eq_evalIterFrom
    (outerEnv : MemEnv) (iterVar : Nat) (accIds : List Nat)
    (body : List MemStmt) (accYields : List MemOperand)
    (n idx rem : Nat) (accVals : List (BitVec 64)) (mem : Mem)
    (hn : n < 2^63) (hidx : idx ≤ n) (hrem : n - idx ≤ rem) :
    evalMemForLoop outerEnv iterVar (BitVec.ofNat 64 n) accIds body accYields idx accVals mem rem =
    evalIterFrom (evalLoopBodyStep outerEnv iterVar accIds body accYields) idx (n - idx) (accVals, mem) := by
  induction rem generalizing idx accVals mem with
  | zero =>
      have h0 : n - idx = 0 := by omega
      rw [h0]
      simp [evalMemForLoop, evalIterFrom]
  | succ rem ih =>
      by_cases hlt : idx < n
      · have hact := slt_ofNat_lt hlt hn
        have hsub : n - idx = (n - (idx + 1)) + 1 := by omega
        rw [hsub]
        simp only [evalMemForLoop, evalMemForLoopAux, hact, Bool.cond_true, evalIterFrom, evalLoopBodyStep]
        exact ih (idx + 1) _ _ (by omega) (by omega)
      · have hge : n ≤ idx := by omega
        have hsub : n - idx = 0 := by omega
        have hact := slt_ofNat_ge hge (by omega) hn
        rw [hsub]
        simp only [evalMemForLoop, evalMemForLoopAux, hact, Bool.cond_false, evalIterFrom]

theorem evalMemForLoop_eq_evalIterN
    (outerEnv : MemEnv) (iterVar : Nat) (accIds : List Nat)
    (body : List MemStmt) (accYields : List MemOperand)
    (n maxUnroll : Nat) (accVals : List (BitVec 64)) (mem : Mem)
    (hn : n < 2^63) (hcap : n ≤ maxUnroll) :
    evalMemForLoop outerEnv iterVar (BitVec.ofNat 64 n) accIds body accYields 0 accVals mem maxUnroll =
    evalIterN (evalLoopBodyStep outerEnv iterVar accIds body accYields) n (accVals, mem) := by
  have h := evalMemForLoop_eq_evalIterFrom outerEnv iterVar accIds body accYields
    n 0 maxUnroll accVals mem hn (Nat.zero_le n) (by omega)
  rw [Nat.sub_zero, evalIterFrom_zero_eq_evalIterN] at h
  exact h

/-! ## Reference Noble Memory & RESP Wire Lexer Programs -/

/-- Exact `noble-ssa` memory program for `resp_classify_step(buf.u8 %input, buf %out_stats, %idx, %h) -> i64`.
Parameters: `0 = input`, `1 = out_stats`, `2 = idx`, `3 = h`. -/
def respClassifyStepProg : MemProgram :=
  { stmts := [
      .sliceLoadU8 10 (.var 0) (.imm 16#64) (.var 2),
      .bin 11 .xor (.var 3) (.var 10),
      .bin 12 .mul (.var 11) (.imm 1099511628211#64),
      .bin 13 .eq  (.var 10) (.imm 36#64),
      .bin 14 .eq  (.var 10) (.imm 43#64),
      .bin 15 .eq  (.var 10) (.imm 58#64),
      .sliceLoad 16 (.var 1) (.imm 4#64) (.imm 0#64),
      .sliceLoad 17 (.var 1) (.imm 4#64) (.imm 1#64),
      .sliceLoad 18 (.var 1) (.imm 4#64) (.imm 2#64),
      .sliceLoad 19 (.var 1) (.imm 4#64) (.imm 3#64),
      .bin 20 .add (.var 16) (.var 13),
      .bin 21 .add (.var 17) (.var 14),
      .bin 22 .add (.var 18) (.var 15),
      .bin 23 .or  (.var 13) (.var 14),
      .bin 24 .or  (.var 23) (.var 15),
      .bin 25 .eq  (.var 24) (.imm 0#64),
      .bin 26 .add (.var 19) (.var 25),
      .sliceStore (.var 1) (.imm 4#64) (.imm 0#64) (.var 20),
      .sliceStore (.var 1) (.imm 4#64) (.imm 1#64) (.var 21),
      .sliceStore (.var 1) (.imm 4#64) (.imm 2#64) (.var 22),
      .sliceStore (.var 1) (.imm 4#64) (.imm 3#64) (.var 26)
    ],
    ret := .var 12 }

/-- Exact `noble-ssa` memory program for `fnv1a_u8(buf.u8 %input, %n: i64) -> i64`.
Parameters: `0 = input`, `1 = n`. -/
def fnv1aU8Prog (maxUnroll : Nat := 16) : MemProgram :=
  { stmts := [
      .forLoop 10 (.var 1) [(11, .imm 1469598103934665603#64)] [
        .sliceLoadU8 12 (.var 0) (.var 1) (.var 10),
        .bin 13 .xor (.var 11) (.var 12),
        .bin 14 .mul (.var 13) (.imm 1099511628211#64)
      ] [.var 14] [20] maxUnroll
    ],
    ret := .var 20 }

/-- Exact `noble-ssa` memory program for `scan_i64_buf(buf %src, buf %dst, %n: i64) -> i64`.
Parameters: `0 = src`, `1 = dst`, `2 = n`. -/
def scanI64BufProg (maxUnroll : Nat := 16) : MemProgram :=
  { stmts := [
      .forLoop 10 (.var 2) [(11, .imm 0#64)] [
        .sliceLoad 12 (.var 0) (.var 2) (.var 10),
        .bin 13 .add (.var 11) (.var 12),
        .sliceStore (.var 1) (.var 2) (.var 10) (.var 13)
      ] [.var 13] [20] maxUnroll
    ],
    ret := .var 20 }

/-- Exact `noble-ssa` memory program for `cbc_xor_u8(buf.u8 %src, buf.u8 %dst, %n: i64, %iv: i64) -> i64`.
Parameters: `0 = src`, `1 = dst`, `2 = n`, `3 = iv`. -/
def cbcXorU8Prog (maxUnroll : Nat := 16) : MemProgram :=
  { stmts := [
      .forLoop 10 (.var 2) [(11, .var 3)] [
        .sliceLoadU8 12 (.var 0) (.var 2) (.var 10),
        .bin 13 .xor (.var 12) (.var 11),
        .bin 14 .and (.var 13) (.imm 255#64),
        .sliceStoreU8 (.var 1) (.var 2) (.var 10) (.var 14)
      ] [.var 14] [20] maxUnroll
    ],
    ret := .var 20 }

/-- Exact `noble-ssa` memory program for `direct_buf_ops(buf.u8 %src, buf.u8 %dst, buf %stats, %idx: i64) -> i64`.
Parameters: `0 = src`, `1 = dst`, `2 = stats`, `3 = idx`. -/
def directBufOpsProg : MemProgram :=
  { stmts := [
      .bufLoadU8 10 (.var 0) (.var 3),
      .bin 11 .xor (.var 10) (.imm 90#64),
      .bufStoreU8 (.var 1) (.var 3) (.var 11),
      .bufLoad 12 (.var 2) (.imm 0#64),
      .bin 13 .add (.var 12) (.var 10),
      .bufStore (.var 2) (.imm 0#64) (.var 13)
    ],
    ret := .var 13 }

/-- Exact `noble-ssa` memory program for Noble's REAL `lex_resp_wire(buf.u8 %input, buf %out_stats, %n: i64) -> i64`
from `verification/gpu-lower/milestone-35.mjs`!
Parameters: `0 = input`, `1 = out_stats`, `2 = n`.
Loop-carried state (`8` registers): `[bulk(10), simple(11), ints(12), errs(13), checksum(14), at_start(15), prev_cr(16), in_bulk_body(17)]`. -/
def lexRespWireProg (maxUnroll : Nat := 16) : MemProgram :=
  { stmts := [
      .forLoop 9 (.var 2)
        [ (10, .imm 0#64),
          (11, .imm 0#64),
          (12, .imm 0#64),
          (13, .imm 0#64),
          (14, .imm 1469598103934665603#64),
          (15, .imm 1#64),
          (16, .imm 0#64),
          (17, .imm 0#64) ]
        [ -- Load byte & compute FNV-1a mix + CRLF state
          .sliceLoadU8 20 (.var 0) (.var 2) (.var 9),
          .bin 21 .xor (.var 14) (.var 20),
          .bin 22 .mul (.var 21) (.imm 1099511628211#64),
          .bin 23 .eq  (.var 20) (.imm 13#64),
          .bin 24 .eq  (.var 20) (.imm 10#64),
          .bin 25 .and (.var 16) (.var 24),
          -- Branch on at_start
          .iteMulti [30, 31, 32, 33, 34, 35] (.var 15)
            [ -- Branch on in_bulk_body
              .iteMulti [40, 41, 42, 43, 44, 45] (.var 17)
                []
                [.var 10, .var 11, .var 12, .var 13, .var 22, .imm 0#64]
                [ -- classify_wire_byte(%b): '$' (36), '+' (43), ':' (58), else Err
                  .bin 50 .eq (.var 20) (.imm 36#64),
                  .iteMulti [60, 61, 62, 63, 64, 65] (.var 50)
                    [ .bin 70 .add (.var 10) (.imm 1#64),
                      .bin 71 .xor (.var 22) (.var 20) ]
                    [.var 70, .var 11, .var 12, .var 13, .var 71, .imm 1#64]
                    [ .bin 51 .eq (.var 20) (.imm 43#64),
                      .iteMulti [66, 67, 68, 69, 72, 73] (.var 51)
                        [ .bin 74 .add (.var 11) (.imm 1#64),
                          .bin 75 .add (.var 22) (.var 20) ]
                        [.var 10, .var 74, .var 12, .var 13, .var 75, .imm 0#64]
                        [ .bin 52 .eq (.var 20) (.imm 58#64),
                          .iteMulti [76, 77, 78, 79, 80, 81] (.var 52)
                            [ .bin 82 .add (.var 12) (.imm 1#64),
                              .bin 83 .xor (.var 22) (.var 20) ]
                            [.var 10, .var 11, .var 82, .var 13, .var 83, .imm 0#64]
                            [ .bin 84 .add (.var 13) (.imm 1#64),
                              .bin 85 .sub (.var 22) (.var 20) ]
                            [.var 10, .var 11, .var 12, .var 84, .var 85, .imm 0#64]
                        ]
                        [.var 76, .var 77, .var 78, .var 79, .var 80, .var 81]
                    ]
                    [.var 66, .var 67, .var 68, .var 69, .var 72, .var 73]
                ]
                [.var 60, .var 61, .var 62, .var 63, .var 64, .var 65]
            ]
            [.var 40, .var 41, .var 42, .var 43, .var 44, .var 45]
            []
            [.var 10, .var 11, .var 12, .var 13, .var 22, .var 17]
        ]
        [.var 30, .var 31, .var 32, .var 33, .var 34, .var 25, .var 23, .var 35]
        [90, 91, 92, 93, 94, 95, 96, 97]
        maxUnroll,
      .sliceStore (.var 1) (.imm 4#64) (.imm 0#64) (.var 90),
      .sliceStore (.var 1) (.imm 4#64) (.imm 1#64) (.var 91),
      .sliceStore (.var 1) (.imm 4#64) (.imm 2#64) (.var 92),
      .sliceStore (.var 1) (.imm 4#64) (.imm 3#64) (.var 93)
    ],
    ret := .var 94 }

/-- Inductive single-iteration state & transition for `lex_resp_wire` over arbitrary-length
byte buffers (for arbitrary `n : Nat` induction). -/
structure RespLexState where
  bulk       : BitVec 64
  simple     : BitVec 64
  ints       : BitVec 64
  errs       : BitVec 64
  checksum   : BitVec 64
  atStart    : BitVec 64
  prevCr     : BitVec 64
  inBulkBody : BitVec 64
  deriving Repr, DecidableEq

@[simp] def initRespLexState : RespLexState :=
  { bulk := 0#64, simple := 0#64, ints := 0#64, errs := 0#64,
    checksum := 1469598103934665603#64, atStart := 1#64, prevCr := 0#64, inBulkBody := 0#64 }

/-- Single-byte RESP wire lexer state transition (matches `lex_resp_wire` loop body bit-for-bit). -/
@[simp] def lexRespStep (st : RespLexState) (byte : BitVec 8) : RespLexState :=
  let b : BitVec 64 := BitVec.zeroExtend 64 byte
  let h1 := (st.checksum ^^^ b) * 1099511628211#64
  let isCr := cond (b == 13#64) 1#64 0#64
  let isLf := cond (b == 10#64) 1#64 0#64
  let nextAtStart := st.prevCr &&& isLf
  if st.atStart != 0#64 then
    if st.inBulkBody != 0#64 then
      { st with checksum := h1, atStart := nextAtStart, prevCr := isCr, inBulkBody := 0#64 }
    else if b == 36#64 then
      { st with bulk := st.bulk + 1#64, checksum := h1 ^^^ b, atStart := nextAtStart, prevCr := isCr, inBulkBody := 1#64 }
    else if b == 43#64 then
      { st with simple := st.simple + 1#64, checksum := h1 + b, atStart := nextAtStart, prevCr := isCr, inBulkBody := 0#64 }
    else if b == 58#64 then
      { st with ints := st.ints + 1#64, checksum := h1 ^^^ b, atStart := nextAtStart, prevCr := isCr, inBulkBody := 0#64 }
    else
      { st with errs := st.errs + 1#64, checksum := h1 - b, atStart := nextAtStart, prevCr := isCr, inBulkBody := 0#64 }
  else
    { st with checksum := h1, atStart := nextAtStart, prevCr := isCr }

/-- Inductive arbitrary-`n` execution of `lex_resp_wire` over byte buffer `inputBase` in memory `mem`. -/
@[simp] def evalLexRespInductive (mem : Mem) (inputBase : BitVec 64) (n : Nat) : RespLexState :=
  evalIterN (fun i st => lexRespStep st (readU8Bv mem (inputBase + i))) n initRespLexState

private theorem inRangeSpanB_out_u64_slot (out : BitVec 64) (off : BitVec 64)
    (hoff : off.toNat + 8 ≤ 32) :
    inAnyRangeSpanB (out + off) 8 [(out, 32#64)] = true := by
  have hsub : (out + off) - out = off := by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel off out
  have h32sub8 : (32#64 - 8#64 : BitVec 64).toNat = 24 := rfl
  simp only [inAnyRangeSpanB, inRangeSpanB, hsub, Bool.or_false, Bool.and_eq_true,
    BitVec.ule, BitVec.toNat_ofNat, h32sub8, decide_eq_true_eq]
  omega

/-- Frame-preservation theorem for `respClassifyStepProg`: only writes within `(out_stats, 32#64)`. -/
theorem respClassifyStepProg_frame_preserved (inp out idx h : BitVec 64) (mem0 : Mem) :
    memFramePreserved mem0 (evalMemProgram respClassifyStepProg [inp, out, idx, h] mem0).mem
      [(out, 32#64)] := by
  simp only [evalMemProgram, respClassifyStepProg, evalMemStmts, evalMemStmt, evalMemOperand,
    lookupMemEnv, initMemEnv, initMemEnvAux]
  have hc0 : sliceIdxInBounds 0#64 4#64 = true := by decide
  have hc1 : sliceIdxInBounds 1#64 4#64 = true := by decide
  have hc2 : sliceIdxInBounds 2#64 4#64 = true := by decide
  have hc3 : sliceIdxInBounds 3#64 4#64 = true := by decide
  simp only [hc0, hc1, hc2, hc3, condMem_true]
  apply writeU64_preserves_frame _ (inRangeSpanB_out_u64_slot out (3#64 * 8#64) (by decide))
  apply writeU64_preserves_frame _ (inRangeSpanB_out_u64_slot out (2#64 * 8#64) (by decide))
  apply writeU64_preserves_frame _ (inRangeSpanB_out_u64_slot out (1#64 * 8#64) (by decide))
  apply writeU64_preserves_frame (memFramePreserved_refl mem0 _)
    (inRangeSpanB_out_u64_slot out (0#64 * 8#64) (by decide))

end NobleMemSem
