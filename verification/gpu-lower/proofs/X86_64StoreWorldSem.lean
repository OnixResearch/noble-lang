/-
  X86_64StoreWorldSem.lean — NSSA-2A Linear `World` Stores, Packed Big-Endian Wire Views,
  Tagged Enums, Bounded Slices & Stateful Compositional Linking in Pure Lean 4.35.

  Extends `X86_64CallLinkSem` (`NSSA-1` / `NSSA-1.5A`) cleanly with:
  - Mutable little-endian (`store`) & packed big-endian (`loadBE` / `storeBE`) memory ops
    using real x86_64 `mov{b,w,l,q}` + `xchgb %al,%ah` / `bswapl %eax` / `bswapq %rax`
    (zero unaligned UB!).
  - `MemRegionClass` (`ram | mmioVolatile`) tagging on every load/store (ready for `NSSA-3`
    adversarial DMA fresh-read semantics without rewriting).
  - Canonical tagged enum `WireOutcome` (`ok=0 | partialNeedMore=1 | invalidFrame=2 | tableFull=3`).
  - Single-pass O(N) chunked reflective validator `validateStoreWorldLinked` +
    `validateStoreWorldLinked_sound` (strict WHNF, <= 64 B chunks, 8 MB `nanoda_bin` safe).
  - Path-sensitive reflective safety & linear `World` token checker `checkStoreWorldSafe` +
    `checkStoreWorldSafe_sound`.
  - Flagship `kvWireTxProg` (packed-BE wire decode + fixed-capacity open-addressed KV table
    SET/GET/DEL calling separately certified `fnv1a_hash_u8` + `bytes_eq_avx512` by
    `CalleeContract`), with proved functional agreement `kvWireTx_refines_spec` and
    `kvWireTx_rejected_frame_invariance`!

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

import NobleMemSem
import X86_64MemSem
import X86_64CallLinkSem

namespace X86_64StoreWorldSem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem

/-! ============================================================================
    SECTION 1: Store Widths, Region Classes, Tagged Enums, Packed Big-Endian
               Wire Views (`bswap` Equivalence) & Stack/Writable Disjointness
    ============================================================================ -/

/-- Width selector for mutable little-endian and packed big-endian stores. -/
inductive StoreWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

@[simp] def StoreWidth.byteWidth : StoreWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- Memory region class tag on every load/store (ready for NSSA-3 DMA/MMIO fresh reads). -/
inductive MemRegionClass where
  | ram
  | mmioVolatile
  deriving DecidableEq, Repr

/-- Canonical tagged wire-transaction outcome enum (`0, 1, 2, 3`). -/
inductive WireOutcome where
  | ok
  | partialNeedMore
  | invalidFrame
  | tableFull
  deriving DecidableEq, Repr

@[simp] def WireOutcome.toTag : WireOutcome → BitVec 64
  | .ok              => 0#64
  | .partialNeedMore => 1#64
  | .invalidFrame    => 2#64
  | .tableFull       => 3#64

@[simp] def WireOutcome.ofTag (v : BitVec 64) : Option WireOutcome :=
  if v == 0#64 then some .ok
  else if v == 1#64 then some .partialNeedMore
  else if v == 2#64 then some .invalidFrame
  else if v == 3#64 then some .tableFull
  else none

theorem WireOutcome.ofTag_toTag (o : WireOutcome) : WireOutcome.ofTag o.toTag = some o := by
  cases o <;> rfl

/-- Byte-assembled packed big-endian reads (zero unaligned UB). -/
@[simp] def readU16BE (m : Mem) (addr : BitVec 64) : BitVec 16 :=
  let b0 := BitVec.zeroExtend 16 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 16 (m (addr + 1#64)).toBitVec
  (b0 <<< 8#16) ||| b1

@[simp] def readU32BE (m : Mem) (addr : BitVec 64) : BitVec 32 :=
  let b0 := BitVec.zeroExtend 32 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 32 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 32 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 32 (m (addr + 3#64)).toBitVec
  (b0 <<< 24#32) ||| (b1 <<< 16#32) ||| (b2 <<< 8#32) ||| b3

@[simp] def readU64BE (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 64 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 64 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 64 (m (addr + 3#64)).toBitVec
  let b4 := BitVec.zeroExtend 64 (m (addr + 4#64)).toBitVec
  let b5 := BitVec.zeroExtend 64 (m (addr + 5#64)).toBitVec
  let b6 := BitVec.zeroExtend 64 (m (addr + 6#64)).toBitVec
  let b7 := BitVec.zeroExtend 64 (m (addr + 7#64)).toBitVec
  (b0 <<< 56#64) ||| (b1 <<< 48#64) ||| (b2 <<< 40#64) ||| (b3 <<< 32#64) |||
  (b4 <<< 24#64) ||| (b5 <<< 16#64) ||| (b6 <<< 8#64) ||| b7

/-- Byte-assembled packed big-endian writes (zero unaligned UB). -/
@[simp] def writeU16BE (m : Mem) (addr : BitVec 64) (v : BitVec 16) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 8 8 v)
  writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 0 8 v)

@[simp] def writeU32BE (m : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 24 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 16 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 8 8 v)
  writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 0 8 v)

@[simp] def writeU64BE (m : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 56 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 48 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 40 8 v)
  let m3 := writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 32 8 v)
  let m4 := writeU8Bv m3 (addr + 4#64) (BitVec.extractLsb' 24 8 v)
  let m5 := writeU8Bv m4 (addr + 5#64) (BitVec.extractLsb' 16 8 v)
  let m6 := writeU8Bv m5 (addr + 6#64) (BitVec.extractLsb' 8 8 v)
  writeU8Bv m6 (addr + 7#64) (BitVec.extractLsb' 0 8 v)

@[simp] def readLoadWidthBE (mem : Mem) (addr : BitVec 64) : LoadWidth → BitVec 64
  | .u8  => BitVec.zeroExtend 64 (readU8Bv mem addr)
  | .u16 => BitVec.zeroExtend 64 (readU16BE mem addr)
  | .u32 => BitVec.zeroExtend 64 (readU32BE mem addr)
  | .u64 => readU64BE mem addr

@[simp] def writeStoreWidth (mem : Mem) (addr : BitVec 64) : StoreWidth → BitVec 64 → Mem
  | .u8,  v => writeU8Bv mem addr (BitVec.extractLsb' 0 8 v)
  | .u16, v => writeU16 mem addr (BitVec.extractLsb' 0 16 v)
  | .u32, v => writeU32 mem addr (BitVec.extractLsb' 0 32 v)
  | .u64, v => writeU64 mem addr v

@[simp] def writeStoreWidthBE (mem : Mem) (addr : BitVec 64) : StoreWidth → BitVec 64 → Mem
  | .u8,  v => writeU8Bv mem addr (BitVec.extractLsb' 0 8 v)
  | .u16, v => writeU16BE mem addr (BitVec.extractLsb' 0 16 v)
  | .u32, v => writeU32BE mem addr (BitVec.extractLsb' 0 32 v)
  | .u64, v => writeU64BE mem addr v

/-- Exact hardware x86_64 byte-swap operations (`xchgb %al,%ah`, `bswapl %eax`, `bswapq %rax`). -/
@[simp] def bswap16In64 (v : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)
  let b1 := BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 v)
  let hi := (v >>> 16#64) <<< 16#64
  hi ||| (b0 <<< 8#64) ||| b1

@[simp] def bswap32Zext64 (v : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)
  let b1 := BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 v)
  let b2 := BitVec.zeroExtend 64 (BitVec.extractLsb' 16 8 v)
  let b3 := BitVec.zeroExtend 64 (BitVec.extractLsb' 24 8 v)
  (b0 <<< 24#64) ||| (b1 <<< 16#64) ||| (b2 <<< 8#64) ||| b3

@[simp] def bswap64 (v : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 v)
  let b1 := BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 v)
  let b2 := BitVec.zeroExtend 64 (BitVec.extractLsb' 16 8 v)
  let b3 := BitVec.zeroExtend 64 (BitVec.extractLsb' 24 8 v)
  let b4 := BitVec.zeroExtend 64 (BitVec.extractLsb' 32 8 v)
  let b5 := BitVec.zeroExtend 64 (BitVec.extractLsb' 40 8 v)
  let b6 := BitVec.zeroExtend 64 (BitVec.extractLsb' 48 8 v)
  let b7 := BitVec.zeroExtend 64 (BitVec.extractLsb' 56 8 v)
  (b0 <<< 56#64) ||| (b1 <<< 48#64) ||| (b2 <<< 40#64) ||| (b3 <<< 32#64) |||
  (b4 <<< 24#64) ||| (b5 <<< 16#64) ||| (b6 <<< 8#64) ||| b7

private theorem getLsbD_byte_ge (b : BitVec 8) (j : Nat) (hj : 8 ≤ j) :
    b.getLsbD j = false :=
  BitVec.getLsbD_of_ge b j hj

private theorem shl_byte_getLsbD {w : Nat} (b : BitVec 8) (k i : Nat) (hk : k < 2 ^ w) (hi : i < w) :
    (BitVec.zeroExtend w b <<< BitVec.ofNat w k).getLsbD i =
    if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
  simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  by_cases h : k ≤ i ∧ i < k + 8
  · have h1 : decide (i < k) = false := decide_eq_false (by omega)
    simp [h, hi, h1]
  · simp only [h, ↓reduceIte]
    by_cases hlt : i < k
    · simp [decide_eq_true hlt]
    · have hge : 8 ≤ i - k := by omega
      simp [hi, show ¬(i < k) by omega, getLsbD_byte_ge b (i - k) hge]

private theorem bswap_shr16_shl16_lo (v : BitVec 64) (i : Nat) (hi : i < 16) :
    ((v >>> 16#64) <<< 16#64).getLsbD i = false := by
  have heq : (v >>> 16#64) <<< 16#64 = (v >>> 16#64) <<< (16 : Nat) := rfl
  rw [heq, BitVec.getLsbD_shiftLeft]
  simp [show i < 16 by omega]

theorem bswap16_readU16 (m : Mem) (addr : BitVec 64) :
    bswap16In64 (BitVec.zeroExtend 64 (readU16 m addr)) =
    BitVec.zeroExtend 64 (readU16BE m addr) := by
  have h0 : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU16 m addr)) = (m addr).toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, readU16, BitVec.getLsbD_or, Nat.zero_add]
    rw [shl_byte_getLsbD (w := 16) _ 8 i (by omega) (by omega)]
    simp [hi, show i < 16 by omega, show i < 64 by omega]; omega
  have h1 : BitVec.extractLsb' 8 8 (BitVec.zeroExtend 64 (readU16 m addr)) = (m (addr + 1#64)).toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, readU16, BitVec.getLsbD_or]
    rw [shl_byte_getLsbD (w := 16) _ 8 (8 + i) (by omega) (by omega)]
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 64 by omega,
      show 8 ≤ 8 + i ∧ 8 + i < 16 by omega, show 8 + i - 8 = i by omega]
  unfold bswap16In64
  rw [h0, h1]
  have hhi : (BitVec.zeroExtend 64 (readU16 m addr) >>> 16#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have heq : BitVec.zeroExtend 64 (readU16 m addr) >>> 16#64 = BitVec.zeroExtend 64 (readU16 m addr) >>> (16 : Nat) := rfl
    rw [heq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    simp
  rw [hhi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, readU16BE]
  have h0sh : (0#64 <<< 16#64).getLsbD i = false := by
    have heq : (0#64 : BitVec 64) <<< 16#64 = (0#64 : BitVec 64) <<< (16 : Nat) := rfl
    rw [heq, BitVec.getLsbD_shiftLeft]
    simp
  rw [h0sh, Bool.false_or, shl_byte_getLsbD (w := 64) _ 8 i (by omega) hi]
  by_cases h16 : i < 16
  · rw [shl_byte_getLsbD (w := 16) _ 8 i (by omega) h16]
    simp [hi, h16]
  · simp [h16, getLsbD_byte_ge _ i (by omega)]

theorem bswap32_readU32 (m : Mem) (addr : BitVec 64) :
    bswap32Zext64 (BitVec.zeroExtend 64 (readU32 m addr)) =
    BitVec.zeroExtend 64 (readU32BE m addr) := by
  have hk : ∀ idx : Nat, idx < 4 →
      BitVec.extractLsb' (8 * idx) 8 (BitVec.zeroExtend 64 (readU32 m addr)) =
      (m (addr + BitVec.ofNat 64 idx)).toBitVec := by
    intro idx hidx
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, readU32, BitVec.getLsbD_or]
    have hlt32 : 8 * idx + i < 32 := by omega
    rw [shl_byte_getLsbD (w := 32) _ 8 (8 * idx + i) (by omega) hlt32,
        shl_byte_getLsbD (w := 32) _ 16 (8 * idx + i) (by omega) hlt32,
        shl_byte_getLsbD (w := 32) _ 24 (8 * idx + i) (by omega) hlt32]
    match idx with
    | 0 => simp [hi, BitVec.add_zero, show i < 32 by omega, show i < 64 by omega,
        show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega]; omega
    | 1 => simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega,
        show 8 ≤ 8 + i ∧ 8 + i < 16 by omega, show ¬(16 ≤ 8 + i ∧ 8 + i < 24) by omega,
        show 8 + i - 8 = i by omega]; omega
    | 2 =>
      have hge := getLsbD_byte_ge (m addr).toBitVec (16 + i) (by omega)
      simp [hi, hge, show 16 + i < 32 by omega, show 16 + i < 64 by omega,
        show ¬(8 ≤ 16 + i ∧ 16 + i < 16) by omega, show 16 ≤ 16 + i ∧ 16 + i < 24 by omega,
        show 16 + i - 16 = i by omega]; omega
    | 3 =>
      have hge := getLsbD_byte_ge (m addr).toBitVec (24 + i) (by omega)
      simp [hi, hge, show 24 + i < 32 by omega, show 24 + i < 64 by omega,
        show ¬(8 ≤ 24 + i ∧ 24 + i < 16) by omega, show ¬(16 ≤ 24 + i ∧ 24 + i < 24) by omega,
        show 24 ≤ 24 + i ∧ 24 + i < 32 by omega, show 24 + i - 24 = i by omega]
  have h0 := hk 0 (by omega); simp only [BitVec.add_zero] at h0
  have h1 := hk 1 (by omega)
  have h2 := hk 2 (by omega)
  have h3 := hk 3 (by omega)
  unfold bswap32Zext64
  rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, readU32BE]
  rw [shl_byte_getLsbD (w := 64) _ 24 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 16 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 8 i (by omega) hi]
  by_cases h32 : i < 32
  · rw [shl_byte_getLsbD (w := 32) _ 24 i (by omega) h32,
        shl_byte_getLsbD (w := 32) _ 16 i (by omega) h32,
        shl_byte_getLsbD (w := 32) _ 8 i (by omega) h32]
    simp [hi, h32]
  · simp [h32, getLsbD_byte_ge _ i (by omega), show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega]

private theorem extractLsb_readU64_byte (m : Mem) (addr : BitVec 64) (idx : Nat) (hidx : idx < 8) :
    BitVec.extractLsb' (8 * idx) 8 (readU64 m addr) = (m (addr + BitVec.ofNat 64 idx)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', readU64, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have hlt64 : 8 * idx + i < 64 := by omega
  rw [shl_byte_getLsbD (w := 64) _ 8 (8 * idx + i) (by omega) hlt64,
      shl_byte_getLsbD (w := 64) _ 16 (8 * idx + i) (by omega) hlt64,
      shl_byte_getLsbD (w := 64) _ 24 (8 * idx + i) (by omega) hlt64,
      shl_byte_getLsbD (w := 64) _ 32 (8 * idx + i) (by omega) hlt64,
      shl_byte_getLsbD (w := 64) _ 40 (8 * idx + i) (by omega) hlt64,
      shl_byte_getLsbD (w := 64) _ 48 (8 * idx + i) (by omega) hlt64,
      shl_byte_getLsbD (w := 64) _ 56 (8 * idx + i) (by omega) hlt64]
  match idx with
  | 0 => simp [hi, BitVec.add_zero, show i < 64 by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega]; omega
  | 1 => simp [hi, show 8 ≤ 8 + i ∧ 8 + i < 16 by omega,
      show ¬(16 ≤ 8 + i ∧ 8 + i < 24) by omega, show ¬(24 ≤ 8 + i ∧ 8 + i < 32) by omega,
      show ¬(32 ≤ 8 + i ∧ 8 + i < 40) by omega, show ¬(40 ≤ 8 + i ∧ 8 + i < 48) by omega,
      show ¬(48 ≤ 8 + i ∧ 8 + i < 56) by omega, show ¬(56 ≤ 8 + i ∧ 8 + i < 64) by omega,
      show 8 + i - 8 = i by omega]
  | 2 =>
    have hge := getLsbD_byte_ge (m addr).toBitVec (16 + i) (by omega)
    simp [hi, hge, show ¬(8 ≤ 16 + i ∧ 16 + i < 16) by omega,
      show 16 ≤ 16 + i ∧ 16 + i < 24 by omega, show ¬(24 ≤ 16 + i ∧ 16 + i < 32) by omega,
      show ¬(32 ≤ 16 + i ∧ 16 + i < 40) by omega, show ¬(40 ≤ 16 + i ∧ 16 + i < 48) by omega,
      show ¬(48 ≤ 16 + i ∧ 16 + i < 56) by omega, show ¬(56 ≤ 16 + i ∧ 16 + i < 64) by omega,
      show 16 + i - 16 = i by omega]
  | 3 =>
    have hge := getLsbD_byte_ge (m addr).toBitVec (24 + i) (by omega)
    simp [hi, hge, show ¬(8 ≤ 24 + i ∧ 24 + i < 16) by omega,
      show ¬(16 ≤ 24 + i ∧ 24 + i < 24) by omega, show 24 ≤ 24 + i ∧ 24 + i < 32 by omega,
      show ¬(32 ≤ 24 + i ∧ 24 + i < 40) by omega, show ¬(40 ≤ 24 + i ∧ 24 + i < 48) by omega,
      show ¬(48 ≤ 24 + i ∧ 24 + i < 56) by omega, show ¬(56 ≤ 24 + i ∧ 24 + i < 64) by omega,
      show 24 + i - 24 = i by omega]
  | 4 =>
    have hge := getLsbD_byte_ge (m addr).toBitVec (32 + i) (by omega)
    simp [hi, hge, show ¬(8 ≤ 32 + i ∧ 32 + i < 16) by omega,
      show ¬(16 ≤ 32 + i ∧ 32 + i < 24) by omega, show ¬(24 ≤ 32 + i ∧ 32 + i < 32) by omega,
      show 32 ≤ 32 + i ∧ 32 + i < 40 by omega, show ¬(40 ≤ 32 + i ∧ 32 + i < 48) by omega,
      show ¬(48 ≤ 32 + i ∧ 32 + i < 56) by omega, show ¬(56 ≤ 32 + i ∧ 32 + i < 64) by omega,
      show 32 + i - 32 = i by omega]
  | 5 =>
    have hge := getLsbD_byte_ge (m addr).toBitVec (40 + i) (by omega)
    simp [hi, hge, show ¬(8 ≤ 40 + i ∧ 40 + i < 16) by omega,
      show ¬(16 ≤ 40 + i ∧ 40 + i < 24) by omega, show ¬(24 ≤ 40 + i ∧ 40 + i < 32) by omega,
      show ¬(32 ≤ 40 + i ∧ 40 + i < 40) by omega, show 40 ≤ 40 + i ∧ 40 + i < 48 by omega,
      show ¬(48 ≤ 40 + i ∧ 40 + i < 56) by omega, show ¬(56 ≤ 40 + i ∧ 40 + i < 64) by omega,
      show 40 + i - 40 = i by omega]
  | 6 =>
    have hge := getLsbD_byte_ge (m addr).toBitVec (48 + i) (by omega)
    simp [hi, hge, show ¬(8 ≤ 48 + i ∧ 48 + i < 16) by omega,
      show ¬(16 ≤ 48 + i ∧ 48 + i < 24) by omega, show ¬(24 ≤ 48 + i ∧ 48 + i < 32) by omega,
      show ¬(32 ≤ 48 + i ∧ 48 + i < 40) by omega, show ¬(40 ≤ 48 + i ∧ 48 + i < 48) by omega,
      show 48 ≤ 48 + i ∧ 48 + i < 56 by omega, show ¬(56 ≤ 48 + i ∧ 48 + i < 64) by omega,
      show 48 + i - 48 = i by omega]
  | 7 =>
    have hge := getLsbD_byte_ge (m addr).toBitVec (56 + i) (by omega)
    simp [hi, hge, show ¬(8 ≤ 56 + i ∧ 56 + i < 16) by omega,
      show ¬(16 ≤ 56 + i ∧ 56 + i < 24) by omega, show ¬(24 ≤ 56 + i ∧ 56 + i < 32) by omega,
      show ¬(32 ≤ 56 + i ∧ 56 + i < 40) by omega, show ¬(40 ≤ 56 + i ∧ 56 + i < 48) by omega,
      show ¬(48 ≤ 56 + i ∧ 56 + i < 56) by omega, show 56 ≤ 56 + i ∧ 56 + i < 64 by omega,
      show 56 + i - 56 = i by omega]

theorem bswap64_readU64 (m : Mem) (addr : BitVec 64) :
    bswap64 (readU64 m addr) = readU64BE m addr := by
  unfold bswap64 readU64BE
  have h0 := extractLsb_readU64_byte m addr 0 (by omega); simp only [BitVec.add_zero] at h0
  have h1 := extractLsb_readU64_byte m addr 1 (by omega)
  have h2 := extractLsb_readU64_byte m addr 2 (by omega)
  have h3 := extractLsb_readU64_byte m addr 3 (by omega)
  have h4 := extractLsb_readU64_byte m addr 4 (by omega)
  have h5 := extractLsb_readU64_byte m addr 5 (by omega)
  have h6 := extractLsb_readU64_byte m addr 6 (by omega)
  have h7 := extractLsb_readU64_byte m addr 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem writeU16_bswap16 (m : Mem) (addr v : BitVec 64) :
    writeU16 m addr (BitVec.extractLsb' 0 16 (bswap16In64 v)) =
    writeU16BE m addr (BitVec.extractLsb' 0 16 v) := by
  have hb0 : BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 16 (bswap16In64 v)) =
             BitVec.extractLsb' 8 8 (BitVec.extractLsb' 0 16 v) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap16In64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, Nat.zero_add]
    rw [bswap_shr16_shl16_lo v i (by omega), shl_byte_getLsbD (w := 64) _ 8 i (by omega) (by omega)]
    simp [hi, show i < 16 by omega, show i < 64 by omega, show 8 + i < 16 by omega]; omega
  have hb1 : BitVec.extractLsb' 8 8 (BitVec.extractLsb' 0 16 (bswap16In64 v)) =
             BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 16 v) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap16In64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, Nat.zero_add]
    rw [bswap_shr16_shl16_lo v (8 + i) (by omega), shl_byte_getLsbD (w := 64) _ 8 (8 + i) (by omega) (by omega)]
    simp [hi, show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega,
      show 8 ≤ 8 + i ∧ 8 + i < 16 by omega, show 8 + i - 8 = i by omega, show i < 16 by omega]
  unfold writeU16 writeU16BE
  rw [hb0, hb1]

theorem writeU32_bswap32 (m : Mem) (addr v : BitVec 64) :
    writeU32 m addr (BitVec.extractLsb' 0 32 (bswap32Zext64 v)) =
    writeU32BE m addr (BitVec.extractLsb' 0 32 v) := by
  have hb : ∀ k : Nat, k < 4 →
      BitVec.extractLsb' (8 * k) 8 (BitVec.extractLsb' 0 32 (bswap32Zext64 v)) =
      BitVec.extractLsb' (24 - 8 * k) 8 (BitVec.extractLsb' 0 32 v) := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap32Zext64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, Nat.zero_add]
    have hlt64 : 8 * k + i < 64 := by omega
    rw [shl_byte_getLsbD (w := 64) _ 24 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 16 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 8 (8 * k + i) (by omega) hlt64]
    match k with
    | 0 => simp [hi, show i < 32 by omega, show i < 64 by omega, show 24 + i < 32 by omega,
        show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(8 ≤ i ∧ i < 16) by omega]; omega
    | 1 => simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega,
        show ¬(8 + i < 8) by omega, show ¬(16 ≤ 8 + i ∧ 8 + i < 24) by omega,
        show 8 ≤ 8 + i ∧ 8 + i < 16 by omega, show 8 + i - 8 = i by omega]; omega
    | 2 => simp [hi, show 16 + i < 32 by omega, show 8 + i < 32 by omega,
        show ¬(16 + i < 8) by omega, show 16 ≤ 16 + i ∧ 16 + i < 24 by omega,
        show ¬(8 ≤ 16 + i ∧ 16 + i < 16) by omega, show 16 + i - 16 = i by omega]; omega
    | 3 => simp [hi, show 24 + i < 32 by omega, show i < 32 by omega,
        show ¬(24 + i < 8) by omega, show 24 ≤ 24 + i ∧ 24 + i < 32 by omega,
        show ¬(16 ≤ 24 + i ∧ 24 + i < 24) by omega, show ¬(8 ≤ 24 + i ∧ 24 + i < 16) by omega,
        show 24 + i - 24 = i by omega]
  unfold writeU32 writeU32BE
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

theorem writeU64_bswap64 (m : Mem) (addr v : BitVec 64) :
    writeU64 m addr (bswap64 v) = writeU64BE m addr v := by
  have hb : ∀ k : Nat, k < 8 →
      BitVec.extractLsb' (8 * k) 8 (bswap64 v) =
      BitVec.extractLsb' (56 - 8 * k) 8 v := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    have hlt64 : 8 * k + i < 64 := by omega
    rw [shl_byte_getLsbD (w := 64) _ 56 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 48 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 40 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 32 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 24 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 16 (8 * k + i) (by omega) hlt64,
        shl_byte_getLsbD (w := 64) _ 8 (8 * k + i) (by omega) hlt64]
    match k with
    | 0 => simp [hi, show i < 64 by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(8 ≤ i ∧ i < 16) by omega]; omega
    | 1 => simp [hi, show ¬(8 + i < 8) by omega, show ¬(56 ≤ 8 + i ∧ 8 + i < 64) by omega,
        show ¬(48 ≤ 8 + i ∧ 8 + i < 56) by omega, show ¬(40 ≤ 8 + i ∧ 8 + i < 48) by omega,
        show ¬(32 ≤ 8 + i ∧ 8 + i < 40) by omega, show ¬(24 ≤ 8 + i ∧ 8 + i < 32) by omega,
        show ¬(16 ≤ 8 + i ∧ 8 + i < 24) by omega, show 8 ≤ 8 + i ∧ 8 + i < 16 by omega,
        show 8 + i - 8 = i by omega]
    | 2 => simp [hi, show ¬(16 + i < 8) by omega, show ¬(56 ≤ 16 + i ∧ 16 + i < 64) by omega,
        show ¬(48 ≤ 16 + i ∧ 16 + i < 56) by omega, show ¬(40 ≤ 16 + i ∧ 16 + i < 48) by omega,
        show ¬(32 ≤ 16 + i ∧ 16 + i < 40) by omega, show ¬(24 ≤ 16 + i ∧ 16 + i < 32) by omega,
        show 16 ≤ 16 + i ∧ 16 + i < 24 by omega, show ¬(8 ≤ 16 + i ∧ 16 + i < 16) by omega,
        show 16 + i - 16 = i by omega]
    | 3 => simp [hi, show ¬(24 + i < 8) by omega, show ¬(56 ≤ 24 + i ∧ 24 + i < 64) by omega,
        show ¬(48 ≤ 24 + i ∧ 24 + i < 56) by omega, show ¬(40 ≤ 24 + i ∧ 24 + i < 48) by omega,
        show ¬(32 ≤ 24 + i ∧ 24 + i < 40) by omega, show 24 ≤ 24 + i ∧ 24 + i < 32 by omega,
        show ¬(16 ≤ 24 + i ∧ 24 + i < 24) by omega, show ¬(8 ≤ 24 + i ∧ 24 + i < 16) by omega,
        show 24 + i - 24 = i by omega]
    | 4 => simp [hi, show ¬(32 + i < 8) by omega, show ¬(56 ≤ 32 + i ∧ 32 + i < 64) by omega,
        show ¬(48 ≤ 32 + i ∧ 32 + i < 56) by omega, show ¬(40 ≤ 32 + i ∧ 32 + i < 48) by omega,
        show 32 ≤ 32 + i ∧ 32 + i < 40 by omega,
        show ¬(24 ≤ 32 + i ∧ 32 + i < 32) by omega, show ¬(16 ≤ 32 + i ∧ 32 + i < 24) by omega,
        show ¬(8 ≤ 32 + i ∧ 32 + i < 16) by omega, show 32 + i - 32 = i by omega]
    | 5 => simp [hi, show ¬(40 + i < 8) by omega, show ¬(56 ≤ 40 + i ∧ 40 + i < 64) by omega,
        show ¬(48 ≤ 40 + i ∧ 40 + i < 56) by omega, show 40 ≤ 40 + i ∧ 40 + i < 48 by omega,
        show ¬(32 ≤ 40 + i ∧ 40 + i < 40) by omega, show ¬(24 ≤ 40 + i ∧ 40 + i < 32) by omega,
        show ¬(16 ≤ 40 + i ∧ 40 + i < 24) by omega, show ¬(8 ≤ 40 + i ∧ 40 + i < 16) by omega,
        show 40 + i - 40 = i by omega]
    | 6 => simp [hi, show ¬(48 + i < 8) by omega, show ¬(56 ≤ 48 + i ∧ 48 + i < 64) by omega,
        show 48 ≤ 48 + i ∧ 48 + i < 56 by omega, show ¬(40 ≤ 48 + i ∧ 48 + i < 48) by omega,
        show ¬(32 ≤ 48 + i ∧ 48 + i < 40) by omega, show ¬(24 ≤ 48 + i ∧ 48 + i < 32) by omega,
        show ¬(16 ≤ 48 + i ∧ 48 + i < 24) by omega, show ¬(8 ≤ 48 + i ∧ 48 + i < 16) by omega,
        show 48 + i - 48 = i by omega]
    | 7 => simp [hi, show ¬(56 + i < 8) by omega, show 56 ≤ 56 + i ∧ 56 + i < 64 by omega,
        show ¬(48 ≤ 56 + i ∧ 56 + i < 56) by omega, show ¬(40 ≤ 56 + i ∧ 56 + i < 48) by omega,
        show ¬(32 ≤ 56 + i ∧ 56 + i < 40) by omega, show ¬(24 ≤ 56 + i ∧ 56 + i < 32) by omega,
        show ¬(16 ≤ 56 + i ∧ 56 + i < 24) by omega, show ¬(8 ≤ 56 + i ∧ 56 + i < 16) by omega,
        show 56 + i - 56 = i by omega]
  unfold writeU64 writeU64BE
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

/-- Frame preservation for any authorized `writeStoreWidth` (little-endian). -/
theorem writeStoreWidth_preserves_frame (m : Mem) (addr : BitVec 64) (w : StoreWidth) (v : BitVec 64)
    (writable : List MemRange)
    (hauth : inAnyRangeSpanB addr w.byteWidth writable = true) :
    memFramePreserved m (writeStoreWidth m addr w v) writable := by
  rcases inAnyRangeSpanB_exists hauth with ⟨r, hr, hspan⟩
  intro a hout
  have hbyte : ∀ k : Nat, k < w.byteWidth → a ≠ addr + BitVec.ofNat 64 k := by
    intro k hk heq
    subst heq
    have hin : inRange (addr + BitVec.ofNat 64 k) r :=
      span_byte_inRange_offset addr w.byteWidth k r (by cases w <;> decide) hk hspan
    exact hout r hr hin
  have hne : ∀ k : Nat, k < w.byteWidth → (a == addr + BitVec.ofNat 64 k) = false :=
    fun k hk => beq_false_of_ne (hbyte k hk)
  have hne0 : 0 < w.byteWidth → (a == addr) = false := fun h0 => by
    simpa [BitVec.add_zero] using hne 0 h0
  cases w with
  | u8 =>
    simp [writeStoreWidth, writeU8Bv, writeU8, hne0 (by decide)]
  | u16 =>
    simp [writeStoreWidth, writeU16, writeU8Bv, writeU8,
      hne0 (by decide), hne 1 (by decide)]
  | u32 =>
    simp [writeStoreWidth, writeU32, writeU8Bv, writeU8,
      hne0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)]
  | u64 =>
    simp [writeStoreWidth, writeU64, writeU8Bv, writeU8,
      hne0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide)]

/-- Frame preservation for any authorized `writeStoreWidthBE` (packed big-endian). -/
theorem writeStoreWidthBE_preserves_frame (m : Mem) (addr : BitVec 64) (w : StoreWidth) (v : BitVec 64)
    (writable : List MemRange)
    (hauth : inAnyRangeSpanB addr w.byteWidth writable = true) :
    memFramePreserved m (writeStoreWidthBE m addr w v) writable := by
  cases w with
  | u8 => exact writeStoreWidth_preserves_frame m addr .u8 v writable hauth
  | u16 =>
    rw [show writeStoreWidthBE m addr .u16 v = writeStoreWidth m addr .u16 (bswap16In64 v) from
      (writeU16_bswap16 m addr v).symm]
    exact writeStoreWidth_preserves_frame m addr .u16 (bswap16In64 v) writable hauth
  | u32 =>
    rw [show writeStoreWidthBE m addr .u32 v = writeStoreWidth m addr .u32 (bswap32Zext64 v) from
      (writeU32_bswap32 m addr v).symm]
    exact writeStoreWidth_preserves_frame m addr .u32 (bswap32Zext64 v) writable hauth
  | u64 =>
    rw [show writeStoreWidthBE m addr .u64 v = writeStoreWidth m addr .u64 (bswap64 v) from
      (writeU64_bswap64 m addr v).symm]
    exact writeStoreWidth_preserves_frame m addr .u64 (bswap64 v) writable hauth

/-- Unified-memory disjointness for mutable stores: under `StackMemDisjoint`, NO byte written
by any authorized `store`/`storeBE` (`inAnyRangeSpanB addr w writable = true`) can EVER alias
ANY byte inside `stackRange rsp0 stackLimit = [rsp0 - stackLimit, rsp0 + 8)`. -/
theorem stackMem_writable_unified_disjoint
    {rsp0 : BitVec 64} {stackLimit : Nat} {readable writable : List MemRange}
    (hdisj : StackMemDisjoint rsp0 stackLimit readable writable)
    {addr : BitVec 64} {w : Nat} (hw_lt : w < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr w writable = true)
    (j : Nat) (hj : j < w) (off : Nat) (hoff : off < stackLimit + 8) :
    addr + BitVec.ofNat 64 j ≠ (stackRange rsp0 stackLimit).1 + BitVec.ofNat 64 off := by
  have hswap : StackMemDisjoint rsp0 stackLimit writable readable := by
    rcases hdisj with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h5, h4⟩
  exact stackMem_mem_unified_disjoint hswap hw_lt hauth j hj off hoff

/-! ============================================================================
    SECTION 2: Linear `World`, `StoreWorldStmt`, `StoreWorldProg`, Pure
               Functional Semantics, Frame Preservation & Step/Stack Bounds
    ============================================================================ -/

/-- Single linear `World` state threaded through per-event stateful handlers
(zero hidden mutable globals; poll-mode single-core `IF=0` hypothesis). -/
structure World where
  mem : Mem

/-- Stateful Noble SSA statement AST extending `ScalarCallStmt` with:
- region-class-tagged `load` / `loadBE` (packed big-endian wire views)
- region-class-tagged `store` / `storeBE` consuming and returning the linear `World` token
- compositional `call` to separately certified `CalleeContract`s
- structured `ifNz`, bounded `forLoop`, and balanced `pair` trees. -/
inductive StoreWorldStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy     (dst src : Nat)
  | binOp    (op : ScalarBinOp) (dst lhs rhs : Nat)
  | load     (rc : MemRegionClass) (w : LoadWidth) (dst base idx : Nat)
  | loadBE   (rc : MemRegionClass) (w : LoadWidth) (dst base idx : Nat)
  | store    (rc : MemRegionClass) (w : StoreWidth) (base idx val : Nat)
  | storeBE  (rc : MemRegionClass) (w : StoreWidth) (base idx val : Nat)
  | call     (dst : Nat) (calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | callSW   (dst : Nat) (calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | ifNz     (cond : Nat) (thenBody elseBody : StoreWorldStmt)
  | forLoop  (countSlot iterSlot : Nat) (body : StoreWorldStmt)
  | pair     (s1 s2 : StoreWorldStmt)
  deriving DecidableEq, Repr

/-- Build a balanced binary `pair` tree from a statement list (`O(log N)` AST depth!). -/
def seqSWStmtsFuel : Nat → List StoreWorldStmt → StoreWorldStmt
  | _, [] => .nop
  | _, [s] => s
  | 0, s :: ss => ss.foldl StoreWorldStmt.pair s
  | fuel + 1, ss =>
    let mid := ss.length / 2
    .pair (seqSWStmtsFuel fuel (ss.take mid)) (seqSWStmtsFuel fuel (ss.drop mid))

def seqSWStmts (ss : List StoreWorldStmt) : StoreWorldStmt :=
  seqSWStmtsFuel 16 ss

structure StoreWorldProg where
  numSlots      : Nat
  frameBytes    : Nat
  body          : StoreWorldStmt
  retSlot       : Nat
  requiresWorld : Bool := true
  deriving DecidableEq, Repr

/-- Pure executable iteration helper threading linear `World` across `forLoop` iterations. -/
def evalSWForIter (step : BitVec 64 → SlotEnv → World → SlotEnv × World)
    (base : Nat) : Nat → SlotEnv → World → SlotEnv × World
  | 0, env, w => (env, w)
  | k + 1, env, w =>
    let (env1, w1) := step (BitVec.ofNat 64 base) env w
    evalSWForIter step (base + 1) k env1 w1

/-- Pure executable linear-`World` semantics of `StoreWorldStmt` against `linkTable`. -/
def evalStoreWorldStmt (linkTable : List LinkEntry) :
    StoreWorldStmt → SlotEnv → World → SlotEnv × World
  | .nop, env, w => (env, w)
  | .setConst dst imm, env, w => (updateSlot env dst imm, w)
  | .copy dst src, env, w => (updateSlot env dst (env src), w)
  | .binOp op dst lhs rhs, env, w =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w)
  | .load _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w)
  | .loadBE _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidthBE w.mem (env base + env idx) lw), w)
  | .store _ sw base idx val, env, w =>
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) })
  | .storeBE _ sw base idx val, env, w =>
    (env, { mem := writeStoreWidthBE w.mem (env base + env idx) sw (env val) })
  | .call dst calleeIdx _ args, env, w
  | .callSW dst calleeIdx _ args, env, w =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 w.mem),
       { mem := e.contract.specMem a0 a1 a2 a3 w.mem })
    | none => (env, w)
  | .ifNz cond thenBody elseBody, env, w =>
    if env cond != 0#64 then
      evalStoreWorldStmt linkTable thenBody env w
    else
      evalStoreWorldStmt linkTable elseBody env w
  | .forLoop countSlot iterSlot body, env, w =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1)
    evalSWForIter stepFn 0 cnt env0 w
  | .pair s1 s2, env, w =>
    let (env1, w1) := evalStoreWorldStmt linkTable s1 env w
    evalStoreWorldStmt linkTable s2 env1 w1

/-- Pure executable semantics of a `StoreWorldProg` returning `(retVal, finalMem)`. -/
def evalStoreWorldProg (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  let (env1, w1) := evalStoreWorldStmt linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem }
  (env1 prog.retSlot, w1.mem)

/-- Syntactic check that slot `s` is never written by `stmt`. -/
def swSlotNotWritten (s : Nat) : StoreWorldStmt → Bool
  | .nop => true
  | .setConst dst _ => dst != s
  | .copy dst _ => dst != s
  | .binOp _ dst _ _ => dst != s
  | .load _ _ dst _ _ => dst != s
  | .loadBE _ _ dst _ _ => dst != s
  | .store _ _ _ _ _ => true
  | .storeBE _ _ _ _ _ => true
  | .call dst _ _ _ | .callSW dst _ _ _ => dst != s
  | .ifNz _ t e => swSlotNotWritten s t && swSlotNotWritten s e
  | .forLoop _ iterSlot body => (iterSlot != s) && swSlotNotWritten s body
  | .pair s1 s2 => swSlotNotWritten s s1 && swSlotNotWritten s s2

private theorem evalSWForIter_preserves {step : BitVec 64 → SlotEnv → World → SlotEnv × World}
    {s : Nat}
    (hstep : ∀ i env w, (step i env w).1 s = env s) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      (evalSWForIter step base k env w).1 s = env s := by
  intro base k
  induction k generalizing base with
  | zero => intro env w; rfl
  | succ k ih =>
    intro env w
    simp only [evalSWForIter]
    rw [ih (base + 1) _ _, hstep]

theorem evalStoreWorldStmt_preserves_unwritten (linkTable : List LinkEntry)
    (stmt : StoreWorldStmt) (s : Nat) (h : swSlotNotWritten s stmt = true)
    (env : SlotEnv) (w : World) :
    (evalStoreWorldStmt linkTable stmt env w).1 s = env s := by
  induction stmt generalizing env w with
  | nop | store _ _ _ _ _ | storeBE _ _ _ _ _ => rfl
  | setConst dst imm =>
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp [evalStoreWorldStmt, updateSlot, Ne.symm h]
  | copy dst src =>
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp [evalStoreWorldStmt, updateSlot, Ne.symm h]
  | binOp op dst lhs rhs =>
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp [evalStoreWorldStmt, updateSlot, Ne.symm h]
  | load rc lw dst base idx =>
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp [evalStoreWorldStmt, updateSlot, Ne.symm h]
  | loadBE rc lw dst base idx =>
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp [evalStoreWorldStmt, updateSlot, Ne.symm h]
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    cases linkTable[cIdx]? with
    | none => rfl
    | some e => simp [updateSlot, Ne.symm h]
  | ifNz cond t e iht ihe =>
    simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    split
    · exact iht h.1 env w
    · exact ihe h.2 env w
  | forLoop countSlot iterSlot body ihb =>
    simp only [swSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    have hstep : ∀ i e w0,
        (let (e1, w1) := evalStoreWorldStmt linkTable body e w0
         (updateSlot e1 iterSlot (i + 1#64), w1)).1 s = e s := by
      intro i e w0
      simp only [updateSlot, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
      exact ihb h.2 e w0
    rw [evalSWForIter_preserves hstep]
    simp [updateSlot, Ne.symm h.1]
  | pair s1 s2 ih1 ih2 =>
    simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    rw [ih2 h.2, ih1 h.1]

/-- Compositional runtime safety predicate for `StoreWorldStmt`:
- Every `load` / `loadBE` is tagged `.ram` and lies strictly inside `readable`.
- Every `store` / `storeBE` is tagged `.ram` and lies strictly inside `writable`.
- Every `call` satisfies its target `CalleeContract.precond`.
- Every `forLoop` has bounded trip count `< 2^62`. -/
def SWForIterSafe (stepEval : BitVec 64 → SlotEnv → World → SlotEnv × World)
    (stepSafe : BitVec 64 → SlotEnv → World → Prop)
    (base : Nat) : Nat → SlotEnv → World → Prop
  | 0, _, _ => True
  | k + 1, env, w =>
    stepSafe (BitVec.ofNat 64 base) env w ∧
    let (env1, w1) := stepEval (BitVec.ofNat 64 base) env w
    SWForIterSafe stepEval stepSafe (base + 1) k env1 w1

def SWStmtSafe (linkTable : List LinkEntry) (readable writable : List MemRange) :
    StoreWorldStmt → SlotEnv → World → Prop
  | .nop, _, _ => True
  | .setConst _ _, _, _ => True
  | .copy _ _, _, _ => True
  | .binOp _ _ _ _, _, _ => True
  | .load rc lw _ base idx, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) lw.byteWidth readable = true
  | .loadBE rc lw _ base idx, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) lw.byteWidth readable = true
  | .store rc sw base idx _, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) sw.byteWidth writable = true
  | .storeBE rc sw base idx _, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) sw.byteWidth writable = true
  | .call _ calleeIdx _ args, env, w
  | .callSW _ calleeIdx _ args, env, w =>
    ∃ e, linkTable[calleeIdx]? = some e ∧
      e.contract.precond
        (evalArgAt env args 0) (evalArgAt env args 1)
        (evalArgAt env args 2) (evalArgAt env args 3)
        w.mem readable writable
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then
      SWStmtSafe linkTable readable writable t env w
    else
      SWStmtSafe linkTable readable writable e env w
  | .forLoop countSlot iterSlot body, env, w =>
    (env countSlot).toNat < 2 ^ 62 ∧
    let env0 := updateSlot env iterSlot 0#64
    let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1)
    let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
      SWStmtSafe linkTable readable writable body e w0
    SWForIterSafe stepEval stepSafe 0 (env countSlot).toNat env0 w
  | .pair s1 s2, env, w =>
    SWStmtSafe linkTable readable writable s1 env w ∧
    let (env1, w1) := evalStoreWorldStmt linkTable s1 env w
    SWStmtSafe linkTable readable writable s2 env1 w1

/-- **Definite-Initialization Must-Define Dataflow Checker (`checkSWStmtDefInit`)**:
Starts from `defInit` (initially `[0, 1, 2, 3]` written by the prologue), verifies every read slot
is definitely initialized before use, intersects `defInit` across `ifNz` branches, and preserves
pre-loop `defInit` across `forLoop` (sound for 0-trip loops!). Closes Round-6 `P0-1`. -/
def checkSWStmtDefInit (defInit : List Nat) : StoreWorldStmt → Option (List Nat)
  | .nop => some defInit
  | .setConst dst _ => some (addUniqueNat dst defInit)
  | .copy dst src =>
    if defInit.contains src then some (addUniqueNat dst defInit) else none
  | .binOp _ dst lhs rhs =>
    if defInit.contains lhs && defInit.contains rhs then some (addUniqueNat dst defInit) else none
  | .load _ _ dst base idx =>
    if defInit.contains base && defInit.contains idx then some (addUniqueNat dst defInit) else none
  | .loadBE _ _ dst base idx =>
    if defInit.contains base && defInit.contains idx then some (addUniqueNat dst defInit) else none
  | .store _ _ base idx val =>
    if defInit.contains base && defInit.contains idx && defInit.contains val then some defInit else none
  | .storeBE _ _ base idx val =>
    if defInit.contains base && defInit.contains idx && defInit.contains val then some defInit else none
  | .call dst _ _ args | .callSW dst _ _ args =>
    if args.all (fun s => defInit.contains s) then some (addUniqueNat dst defInit) else none
  | .ifNz cond t e =>
    if defInit.contains cond then
      match checkSWStmtDefInit defInit t, checkSWStmtDefInit defInit e with
      | some dT, some dE => some (listInterNat dT dE)
      | _, _ => none
    else none
  | .forLoop countSlot iterSlot body =>
    if defInit.contains countSlot then
      match checkSWStmtDefInit (addUniqueNat iterSlot defInit) body with
      | some _ => some defInit
      | none => none
    else none
  | .pair s1 s2 =>
    match checkSWStmtDefInit defInit s1 with
    | some d1 => checkSWStmtDefInit d1 s2
    | none => none

private theorem checkSWStmtDefInit_mono :
    ∀ {stmt : StoreWorldStmt} {d0 d1 : List Nat},
      checkSWStmtDefInit d0 stmt = some d1 → ∀ s ∈ d0, s ∈ d1 := by
  intro stmt
  induction stmt with
  | nop =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h; exact hs
  | setConst dst _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h
    exact mem_addUniqueNat.mpr (Or.inr hs)
  | copy dst src =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | binOp _ dst lhs rhs =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | load _ _ dst base idx =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | loadBE _ _ dst base idx =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | store _ _ base idx val =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact hs
    · cases h
  | storeBE _ _ base idx val =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact hs
    · cases h
  | call dst _ _ args | callSW dst _ _ args =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | ifNz cond t e iht ihe =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · cases ht : checkSWStmtDefInit d0 t with
      | none => rw [ht] at h; cases h
      | some dT =>
        cases he : checkSWStmtDefInit d0 e with
        | none => rw [ht, he] at h; cases h
        | some dE =>
          rw [ht, he] at h; injection h with heq; subst heq
          exact mem_listInterNat.mpr ⟨iht ht s hs, ihe he s hs⟩
    · cases h
  | forLoop countSlot iterSlot body _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · cases hb : checkSWStmtDefInit (addUniqueNat iterSlot d0) body with
      | none => rw [hb] at h; cases h
      | some _ => rw [hb] at h; injection h with heq; subst heq; exact hs
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    cases h1 : checkSWStmtDefInit d0 s1 with
    | none => rw [h1] at h; cases h
    | some dMid => rw [h1] at h; exact ih2 h s (ih1 h1 s hs)

def checkSWProgDefInit (prog : StoreWorldProg) : Bool :=
  match checkSWStmtDefInit [0, 1, 2, 3] prog.body with
  | some dEnd => dEnd.contains prog.retSlot
  | none => false

def SWProgSafe (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange) : Prop :=
  checkSWProgDefInit prog = true ∧
  SWStmtSafe linkTable readable writable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem }

private theorem evalSWForIter_frame_preserved
    {stepEval : BitVec 64 → SlotEnv → World → SlotEnv × World}
    {stepSafe : BitVec 64 → SlotEnv → World → Prop}
    {writable : List MemRange}
    (hstep : ∀ i e w, stepSafe i e w → memFramePreserved w.mem (stepEval i e w).2.mem writable) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      SWForIterSafe stepEval stepSafe base k e w →
      memFramePreserved w.mem (evalSWForIter stepEval base k e w).2.mem writable := by
  intro base k
  induction k generalizing base with
  | zero => intro _ w _; exact memFramePreserved_refl w.mem writable
  | succ k ih =>
    intro e w ⟨hs, hrest⟩
    simp only [evalSWForIter]
    exact memFramePreserved_trans (hstep _ e w hs) (ih (base + 1) _ _ hrest)

/-- Frame preservation of `evalStoreWorldStmt` whenever all linked callees preserve `writable`. -/
theorem evalStoreWorldStmt_frame_preserved (linkTable : List LinkEntry)
    (hcontracts : ∀ e ∈ linkTable, CalleeFramePreserving e.contract)
    (stmt : StoreWorldStmt) (readable writable : List MemRange)
    (env : SlotEnv) (w : World)
    (hsafe : SWStmtSafe linkTable readable writable stmt env w) :
    memFramePreserved w.mem (evalStoreWorldStmt linkTable stmt env w).2.mem writable := by
  induction stmt generalizing env w with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _ =>
    exact memFramePreserved_refl w.mem writable
  | store rc sw base idx val =>
    exact writeStoreWidth_preserves_frame w.mem (env base + env idx) sw (env val) writable hsafe.2
  | storeBE rc sw base idx val =>
    exact writeStoreWidthBE_preserves_frame w.mem (env base + env idx) sw (env val) writable hsafe.2
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    rcases hsafe with ⟨e, hget, hpre⟩
    simp only [evalStoreWorldStmt, hget]
    exact hcontracts e (List.mem_of_getElem? hget) _ _ _ _ w.mem readable writable hpre
  | ifNz cond t e iht ihe =>
    simp only [SWStmtSafe] at hsafe
    simp only [evalStoreWorldStmt]
    split at hsafe
    · rename_i hc; simp [hc]; exact iht env w hsafe
    · rename_i hc; simp [hc]; exact ihe env w hsafe
  | forLoop countSlot iterSlot body ihb =>
    rcases hsafe with ⟨_, hiter⟩
    simp only [evalStoreWorldStmt]
    exact evalSWForIter_frame_preserved (fun _ e w0 hs => by
      dsimp only
      exact ihb e w0 hs) 0 _ _ _ hiter
  | pair s1 s2 ih1 ih2 =>
    rcases hsafe with ⟨hs1, hs2⟩
    simp only [evalStoreWorldStmt]
    exact memFramePreserved_trans (ih1 env w hs1) (ih2 _ _ hs2)

/-- Maximum extra stack bytes required by any `call` reachable inside `StoreWorldStmt`. -/
def swMaxCalleeCallStack (linkTable : List LinkEntry) : StoreWorldStmt → Nat
  | .nop => 0
  | .setConst _ _ => 0
  | .copy _ _ => 0
  | .binOp _ _ _ _ => 0
  | .load _ _ _ _ _ => 0
  | .loadBE _ _ _ _ _ => 0
  | .store _ _ _ _ _ => 0
  | .storeBE _ _ _ _ _ => 0
  | .call _ calleeIdx _ _ | .callSW _ calleeIdx _ _ =>
    match linkTable[calleeIdx]? with
    | some e => 8 + e.contract.calleeStackBytes
    | none   => 0
  | .ifNz _ t e => Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
  | .forLoop _ _ body => swMaxCalleeCallStack linkTable body
  | .pair s1 s2 => Nat.max (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)

/-- Exact statically computed stack bound (in bytes) of a `StoreWorldProg`. -/
def swStaticStackBound (prog : StoreWorldProg) (linkTable : List LinkEntry) : Nat :=
  8 + prog.frameBytes + swMaxCalleeCallStack linkTable prog.body

@[simp] def loadBESteps : LoadWidth → Nat
  | .u8  => 4
  | .u16 => 5
  | .u32 => 5
  | .u64 => 5

@[simp] def storeBESteps : StoreWidth → Nat
  | .u8  => 4
  | .u16 => 5
  | .u32 => 5
  | .u64 => 5

/-- Exact instruction-step budget for a `forLoop` over `k` remaining iterations. -/
def evalSWForStepBound (linkTable : List LinkEntry) (iterSlot : Nat) (body : StoreWorldStmt)
    (stepFn : SlotEnv → World → Nat) (base : Nat) : Nat → SlotEnv → World → Nat
  | 0, _, _ => 4
  | k + 1, env, w =>
    let sBody := stepFn env w
    let (e1, w1) := evalStoreWorldStmt linkTable body env w
    let eNext := updateSlot e1 iterSlot (BitVec.ofNat 64 base + 1#64)
    4 + sBody + 4 + evalSWForStepBound linkTable iterSlot body stepFn (base + 1) k eNext w1

/-- Exact instruction-step budget (bounded-step execution, `AGENTS.md §2.6`). -/
def evalSWStmtStepBound (linkTable : List LinkEntry) :
    StoreWorldStmt → SlotEnv → World → Nat
  | .nop, _, _ => 0
  | .setConst _ _, _, _ => 2
  | .copy _ _, _, _ => 2
  | .binOp op _ _ _, _, _ => 2 + (binOpCoreSteps op + 1)
  | .load _ _ _ _ _, _, _ => 4
  | .loadBE _ lw _ _ _, _, _ => loadBESteps lw
  | .store _ _ _ _ _, _, _ => 4
  | .storeBE _ sw _ _ _, _, _ => storeBESteps sw
  | .call _ _ _ args, _, _ | .callSW _ _ _ args, _, _ => args.length + 2
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then
      3 + (evalSWStmtStepBound linkTable t env w + 1)
    else
      3 + evalSWStmtStepBound linkTable e env w
  | .forLoop countSlot iterSlot body, env, w =>
    2 + evalSWForStepBound linkTable iterSlot body (evalSWStmtStepBound linkTable body)
          0 (env countSlot).toNat (updateSlot env iterSlot 0#64) w
  | .pair s1 s2, env, w =>
    let (e1, w1) := evalStoreWorldStmt linkTable s1 env w
    evalSWStmtStepBound linkTable s1 env w + evalSWStmtStepBound linkTable s2 e1 w1

/-- Exact caller instruction-step budget (`6` prologue + body + `4` epilogue).
Unit: modeled x86_64 machine instructions / abstract steps (NOT OoO CPU cycles). -/
def swStepBound (prog : StoreWorldProg) (linkTable : List LinkEntry) (init : MemAbiInitState) : Nat :=
  6 + (evalSWStmtStepBound linkTable prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } + 4)

/-- Exact inclusive step budget for a `StoreWorldStmt` summing caller modeled x86_64 steps PLUS
every invoked callee's exported `entry.contract.calleeStepBound` (unit: modeled x86_64 machine
instructions / abstract steps — NEVER conflated with out-of-order CPU cycles!). -/
def evalSWStmtInclusiveStepBound (linkTable : List LinkEntry) :
    StoreWorldStmt → SlotEnv → World → Nat
  | .nop, _, _ => 0
  | .setConst _ _, _, _ => 2
  | .copy _ _, _, _ => 2
  | .binOp op _ _ _, _, _ => 2 + (binOpCoreSteps op + 1)
  | .load _ _ _ _ _, _, _ => 4
  | .loadBE _ lw _ _ _, _, _ => loadBESteps lw
  | .store _ _ _ _ _, _, _ => 4
  | .storeBE _ sw _ _ _, _, _ => storeBESteps sw
  | .call _ calleeIdx _ args, env, w
  | .callSW _ calleeIdx _ args, env, w =>
    let calleeCost :=
      match linkTable[calleeIdx]? with
      | some e =>
        e.contract.calleeStepBound
          (evalArgAt env args 0) (evalArgAt env args 1)
          (evalArgAt env args 2) (evalArgAt env args 3) w.mem
      | none => 0
    args.length + 2 + calleeCost
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then
      3 + (evalSWStmtInclusiveStepBound linkTable t env w + 1)
    else
      3 + evalSWStmtInclusiveStepBound linkTable e env w
  | .forLoop countSlot iterSlot body, env, w =>
    2 + evalSWForStepBound linkTable iterSlot body (evalSWStmtInclusiveStepBound linkTable body)
          0 (env countSlot).toNat (updateSlot env iterSlot 0#64) w
  | .pair s1 s2, env, w =>
    let (e1, w1) := evalStoreWorldStmt linkTable s1 env w
    evalSWStmtInclusiveStepBound linkTable s1 env w + evalSWStmtInclusiveStepBound linkTable s2 e1 w1

/-- Exact inclusive total step budget (`6` prologue + body incl. invoked callee step budgets + `4`
epilogue) for a `StoreWorldProg`. Unit: modeled x86_64 machine instructions / abstract steps
(NEVER OoO CPU cycles). -/
def swInclusiveStepBound (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (init : MemAbiInitState) : Nat :=
  6 + (evalSWStmtInclusiveStepBound linkTable prog.body
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } + 4)

private theorem evalSWForStepBound_mono (linkTable : List LinkEntry) (iterSlot : Nat)
    (body : StoreWorldStmt) (f1 f2 : SlotEnv → World → Nat)
    (hle : ∀ e w, f1 e w ≤ f2 e w) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      evalSWForStepBound linkTable iterSlot body f1 base k env w ≤
      evalSWForStepBound linkTable iterSlot body f2 base k env w
  | _, 0, _, _ => Nat.le_refl 4
  | base, k + 1, env, w => by
    unfold evalSWForStepBound
    have h1 := hle env w
    cases evalStoreWorldStmt linkTable body env w with
    | mk e1 w1 =>
      dsimp only
      have h2 := evalSWForStepBound_mono linkTable iterSlot body f1 f2 hle
        (base + 1) k (updateSlot e1 iterSlot (BitVec.ofNat 64 base + 1#64)) w1
      omega

theorem evalSWStmtStepBound_le_inclusive (linkTable : List LinkEntry) (stmt : StoreWorldStmt) :
    ∀ (env : SlotEnv) (w : World),
      evalSWStmtStepBound linkTable stmt env w ≤ evalSWStmtInclusiveStepBound linkTable stmt env w := by
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _
  | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro _ _; exact Nat.le_refl _
  | call _ _ _ _ | callSW _ _ _ _ =>
    intro _ _; simp only [evalSWStmtStepBound, evalSWStmtInclusiveStepBound]; omega
  | ifNz cond t e iht ihe =>
    intro env w
    simp only [evalSWStmtStepBound, evalSWStmtInclusiveStepBound]
    split
    · have := iht env w; omega
    · have := ihe env w; omega
  | forLoop countSlot iterSlot body ihb =>
    intro env w
    simp only [evalSWStmtStepBound, evalSWStmtInclusiveStepBound]
    have := evalSWForStepBound_mono linkTable iterSlot body
      (evalSWStmtStepBound linkTable body) (evalSWStmtInclusiveStepBound linkTable body) ihb
      0 (env countSlot).toNat (updateSlot env iterSlot 0#64) w
    omega
  | pair s1 s2 ih1 ih2 =>
    intro env w
    simp only [evalSWStmtStepBound, evalSWStmtInclusiveStepBound]
    have h1 := ih1 env w
    have h2 := ih2 (evalStoreWorldStmt linkTable s1 env w).1 (evalStoreWorldStmt linkTable s1 env w).2
    omega

theorem swStepBound_le_swInclusiveStepBound (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (init : MemAbiInitState) :
    swStepBound prog linkTable init ≤ swInclusiveStepBound prog linkTable init := by
  unfold swStepBound swInclusiveStepBound
  have h := evalSWStmtStepBound_le_inclusive linkTable prog.body
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  omega

/-! ============================================================================
    SECTION 3: Real x86_64 Store + Bswap Operational Semantics & Concrete
               Linked Binary Lifting (`compositional_storeWorld_link_sound`)
    ============================================================================ -/

/-- Decoded x86_64 instruction extending `CallLinkInstr` with mutable stores & byte-swaps. -/
inductive StoreWorldInstr where
  | base       (ins : CallLinkInstr)
  | storeMem   (w : StoreWidth)
  | bswap16Ax
  | bswap32Eax
  | bswap64Rax
  deriving DecidableEq, Repr

private def decodeSW_RexW81 : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0xec :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.subRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat), 7)
  | 0xc4 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.addRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat), 7)
  | _ => none

private def decodeSW_RexW8B : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.loadSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.loadSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.loadSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.loadSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.loadSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0x04 :: 0x0f :: _ => some (.base (.loadMem .u64), 4)
  | _ => none

private def decodeSW_RexW89 : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.storeSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.storeSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.storeSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.storeSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.storeSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat), 8)
  | 0x04 :: 0x0f :: _ => some (.storeMem .u64, 4)
  | _ => none

private def decodeSW_RexW0F : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0xaf :: 0xc1 :: _ => some (.base .imulRaxRcx, 4)
  | 0xb6 :: 0xc0 :: _ => some (.base .movzxRaxAl, 4)
  | 0xb6 :: 0x04 :: 0x0f :: _ => some (.base (.loadMem .u8), 5)
  | 0xb7 :: 0x04 :: 0x0f :: _ => some (.base (.loadMem .u16), 5)
  | 0xc8 :: _ => some (.bswap64Rax, 3)
  | _ => none

private def decodeSW_RexWD3 : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0xe0 :: _ => some (.base .shlRaxCl, 3)
  | 0xe8 :: _ => some (.base .shrRaxCl, 3)
  | _ => none

private def decodeSW_RexW : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0x81 :: r => decodeSW_RexW81 r
  | 0x8b :: r => decodeSW_RexW8B r
  | 0x89 :: r => decodeSW_RexW89 r
  | 0x0f :: r => decodeSW_RexW0F r
  | 0xd3 :: r => decodeSW_RexWD3 r
  | 0xb8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    some (.base (.movabsRax (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7)), 10)
  | 0x01 :: 0xc8 :: _ => some (.base .addRaxRcx, 3)
  | 0x29 :: 0xc8 :: _ => some (.base .subRaxRcx, 3)
  | 0x21 :: 0xc8 :: _ => some (.base .andRaxRcx, 3)
  | 0x09 :: 0xc8 :: _ => some (.base .orRaxRcx, 3)
  | 0x31 :: 0xc8 :: _ => some (.base .xorRaxRcx, 3)
  | 0x39 :: 0xc8 :: _ => some (.base .cmpRaxRcx, 3)
  | 0x85 :: 0xc0 :: _ => some (.base .testRaxRax, 3)
  | 0xff :: 0xc0 :: _ => some (.base .incRax, 3)
  | _ => none

private def decodeSW_0F : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0x84 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.jeRel32 (leBytesToU32 b0 b1 b2 b3)), 6)
  | 0x83 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.jaeRel32 (leBytesToU32 b0 b1 b2 b3)), 6)
  | 0x94 :: 0xc0 :: _ => some (.base .seteAl, 3)
  | 0x95 :: 0xc0 :: _ => some (.base .setneAl, 3)
  | 0x92 :: 0xc0 :: _ => some (.base .setbAl, 3)
  | 0x96 :: 0xc0 :: _ => some (.base .setbeAl, 3)
  | 0x9c :: 0xc0 :: _ => some (.base .setlAl, 3)
  | 0x9e :: 0xc0 :: _ => some (.base .setleAl, 3)
  | 0xc8 :: _ => some (.bswap32Eax, 2)
  | _ => none

/-- Exact self-contained x86_64 instruction decoder operating directly on raw bytes `code.drop pc`:
supports all `CallLinkInstr` opcodes PLUS:
- `88 04 0f`       = `movb %al, (%rdi,%rcx)`
- `66 89 04 0f`    = `movw %ax, (%rdi,%rcx)`
- `89 04 0f`       = `movl %eax, (%rdi,%rcx)`
- `48 89 04 0f`    = `movq %rax, (%rdi,%rcx)`
- `86 e0`          = `xchgb %al, %ah`
- `0f c8`          = `bswapl %eax`
- `48 0f c8`       = `bswapq %rax` -/
def decodeStoreWorldBytes : List UInt8 → Option (StoreWorldInstr × Nat)
  | 0x53 :: _ => some (.base .pushRbx, 1)
  | 0x5b :: _ => some (.base .popRbx, 1)
  | 0xc3 :: _ => some (.base .ret, 1)
  | 0x31 :: 0xc0 :: _ => some (.base .xorEaxEax, 2)
  | 0x8b :: 0x04 :: 0x0f :: _ => some (.base (.loadMem .u32), 3)
  | 0x88 :: 0x04 :: 0x0f :: _ => some (.storeMem .u8, 3)
  | 0x66 :: 0x89 :: 0x04 :: 0x0f :: _ => some (.storeMem .u16, 4)
  | 0x89 :: 0x04 :: 0x0f :: _ => some (.storeMem .u32, 3)
  | 0x86 :: 0xe0 :: _ => some (.bswap16Ax, 2)
  | 0xe8 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.callRel32 (leBytesToU32 b0 b1 b2 b3)), 5)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: _ => some (.base (.jmpRel32 (leBytesToU32 b0 b1 b2 b3)), 5)
  | 0x0f :: rest => decodeSW_0F rest
  | 0x48 :: rest => decodeSW_RexW rest
  | _ => none

@[simp] def decodeStoreWorldAt (code : List UInt8) (pc : Nat) : Option (StoreWorldInstr × Nat) :=
  decodeStoreWorldBytes (code.drop pc)

/-- Pure non-`call` x86_64 instruction transition relation over `decodeStoreWorldAt`. -/
inductive StepStoreWorldNonCall (code : List UInt8) : CallLinkState → CallLinkState → Prop where
  | pushRbx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .pushRbx, 1))
      (hlim : st.stackDepth + 8 ≤ st.stackLimit) :
      StepStoreWorldNonCall code st
        { st with
          rsp := st.rsp - 8#64,
          stackDepth := st.stackDepth + 8,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8),
          savedRbx := st.rbx :: st.savedRbx,
          pc := st.pc + 1 }
  | popRbx {st : CallLinkState} {v : BitVec 64} {rest : List (BitVec 64)}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .popRbx, 1))
      (hsaved : st.savedRbx = v :: rest)
      (halloc : st.stackAlloc = 0)
      (hdepth : 8 ≤ st.stackDepth) :
      StepStoreWorldNonCall code st
        { st with
          rbx := v,
          rsp := st.rsp + 8#64,
          stackDepth := st.stackDepth - 8,
          savedRbx := rest,
          pc := st.pc + 1 }
  | subRspImm32 {st : CallLinkState} {imm : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.subRspImm32 imm), 7))
      (hlim : st.stackDepth + imm ≤ st.stackLimit) :
      StepStoreWorldNonCall code st
        { st with
          rsp := st.rsp - BitVec.ofNat 64 imm,
          stackDepth := st.stackDepth + imm,
          stackAlloc := st.stackAlloc + imm,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + imm),
          pc := st.pc + 7 }
  | addRspImm32 {st : CallLinkState} {imm : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.addRspImm32 imm), 7))
      (halloc : imm ≤ st.stackAlloc)
      (hdepth : imm ≤ st.stackDepth) :
      StepStoreWorldNonCall code st
        { st with
          rsp := st.rsp + BitVec.ofNat 64 imm,
          stackDepth := st.stackDepth - imm,
          stackAlloc := st.stackAlloc - imm,
          pc := st.pc + 7 }
  | loadSlot {st : CallLinkState} {r : SlotReg} {disp : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.loadSlot r disp), 8))
      (hbound : disp + 8 ≤ st.stackAlloc) :
      StepStoreWorldNonCall code st
        { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp)) with
          pc := st.pc + 8 }
  | storeSlot {st : CallLinkState} {r : SlotReg} {disp : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.storeSlot r disp), 8))
      (hbound : disp + 8 ≤ st.stackAlloc) :
      StepStoreWorldNonCall code st
        { st with
          stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp) (getSlotReg st r),
          pc := st.pc + 8 }
  | movabsRax {st : CallLinkState} {imm : BitVec 64}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.movabsRax imm), 10)) :
      StepStoreWorldNonCall code st { st with rax := imm, pc := st.pc + 10 }
  | addRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .addRaxRcx, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax + st.rcx, pc := st.pc + 3 }
  | subRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .subRaxRcx, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax - st.rcx, pc := st.pc + 3 }
  | imulRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .imulRaxRcx, 4)) :
      StepStoreWorldNonCall code st { st with rax := st.rax * st.rcx, pc := st.pc + 4 }
  | andRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .andRaxRcx, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax &&& st.rcx, pc := st.pc + 3 }
  | orRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .orRaxRcx, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax ||| st.rcx, pc := st.pc + 3 }
  | xorRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .xorRaxRcx, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax ^^^ st.rcx, pc := st.pc + 3 }
  | shlRaxCl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .shlRaxCl, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax <<< (st.rcx.toNat % 64), pc := st.pc + 3 }
  | shrRaxCl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .shrRaxCl, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax >>> (st.rcx.toNat % 64), pc := st.pc + 3 }
  | cmpRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3)) :
      StepStoreWorldNonCall code st { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }
  | seteAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .seteAl, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setneAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .setneAl, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if !st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setbAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .setbAl, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.cf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setbeAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .setbeAl, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) |||
                         (if st.flags.cf || st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setlAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .setlAl, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) |||
                         (if st.flags.sf != st.flags.of then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setleAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .setleAl, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) |||
                         (if st.flags.zf || (st.flags.sf != st.flags.of) then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | movzxRaxAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .movzxRaxAl, 4)) :
      StepStoreWorldNonCall code st { st with rax := st.rax &&& 0xFF#64, pc := st.pc + 4 }
  | loadMem {st : CallLinkState} {w : LoadWidth} {len : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.loadMem w), len))
      (hauth : inAnyRangeSpanB (st.rdi + st.rcx) w.byteWidth st.readable = true) :
      StepStoreWorldNonCall code st
        { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) w, pc := st.pc + len }
  | storeMem {st : CallLinkState} {w : StoreWidth} {len : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.storeMem w, len))
      (hauth : inAnyRangeSpanB (st.rdi + st.rcx) w.byteWidth st.writable = true) :
      StepStoreWorldNonCall code st
        { st with
          mem := writeStoreWidth st.mem (st.rdi + st.rcx) w st.rax,
          pc := st.pc + len }
  | bswap16Ax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.bswap16Ax, 2)) :
      StepStoreWorldNonCall code st
        { st with rax := bswap16In64 st.rax, pc := st.pc + 2 }
  | bswap32Eax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.bswap32Eax, 2)) :
      StepStoreWorldNonCall code st
        { st with rax := bswap32Zext64 st.rax, pc := st.pc + 2 }
  | bswap64Rax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.bswap64Rax, 3)) :
      StepStoreWorldNonCall code st
        { st with rax := bswap64 st.rax, pc := st.pc + 3 }
  | testRaxRax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .testRaxRax, 3)) :
      StepStoreWorldNonCall code st
        { st with flags := { zf := st.rax == 0#64, sf := st.rax.msb, of := false, cf := false },
                  pc := st.pc + 3 }
  | jeRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.jeRel32 disp), 6))
      (htarget : (if st.flags.zf then (st.pc + 6 : Int) + disp.toInt else (st.pc + 6 : Int)) = (nextPc : Int)) :
      StepStoreWorldNonCall code st { st with pc := nextPc }
  | jaeRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.jaeRel32 disp), 6))
      (htarget : (if !st.flags.cf then (st.pc + 6 : Int) + disp.toInt else (st.pc + 6 : Int)) = (nextPc : Int)) :
      StepStoreWorldNonCall code st { st with pc := nextPc }
  | jmpRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.jmpRel32 disp), 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (nextPc : Int)) :
      StepStoreWorldNonCall code st { st with pc := nextPc }
  | xorEaxEax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .xorEaxEax, 2)) :
      StepStoreWorldNonCall code st { st with rax := 0#64, pc := st.pc + 2 }
  | incRax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .incRax, 3)) :
      StepStoreWorldNonCall code st { st with rax := st.rax + 1#64, pc := st.pc + 3 }
  | ret {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base .ret, 1))
      (hdepth : st.stackDepth = 0)
      (halloc : st.stackAlloc = 0)
      (hsaved : st.savedRbx = []) :
      StepStoreWorldNonCall code st { st with rsp := st.rsp + 8#64, halted := true }

/-- Single-step abstract-call x86_64 transition (compositional `CalleeContract` call rule). -/
inductive StepStoreWorld (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : CallLinkState → CallLinkState → Prop where
  | nonCall {s0 s1 : CallLinkState}
      (h : StepStoreWorldNonCall code s0 s1) :
      StepStoreWorld code linkEnv havoc s0 s1
  | callRel32 {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat} {c : CalleeContract}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt code st.pc = some (.base (.callRel32 disp), 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hlink : linkEnv (BitVec.ofNat 64 targetOff) = some c)
      (halign : st.rsp.toNat % 16 = 0)
      (hlim : st.stackDepth + 8 + c.calleeStackBytes ≤ st.stackLimit)
      (hpre : c.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable) :
      StepStoreWorld code linkEnv havoc st
        { st with
          rax := c.specRet st.rdi st.rsi st.rdx st.rcx st.mem,
          mem := c.specMem st.rdi st.rsi st.rdx st.rcx st.mem,
          rcx := (havoc st.callCount).rcx, rdx := (havoc st.callCount).rdx,
          rsi := (havoc st.callCount).rsi, rdi := (havoc st.callCount).rdi,
          r8 := (havoc st.callCount).r8, r9 := (havoc st.callCount).r9,
          r10 := (havoc st.callCount).r10, r11 := (havoc st.callCount).r11,
          flags := (havoc st.callCount).flags,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + c.calleeStackBytes),
          pc := st.pc + 5,
          callCount := st.callCount + 1 }

/-- Multi-step abstract-call execution relation (`n`-step trace). -/
inductive ExecStoreWorld (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecStoreWorld code linkEnv havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepStoreWorld code linkEnv havoc s0 s1)
      (h2 : ExecStoreWorld code linkEnv havoc n s1 s2) :
      ExecStoreWorld code linkEnv havoc (n + 1) s0 s2

theorem ExecStoreWorld.trans {code linkEnv havoc n1 n2 s0 s1 s2}
    (h1 : ExecStoreWorld code linkEnv havoc n1 s0 s1)
    (h2 : ExecStoreWorld code linkEnv havoc n2 s1 s2) :
    ExecStoreWorld code linkEnv havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h2)

theorem ExecStoreWorld.single {code linkEnv havoc s0 s1}
    (h : StepStoreWorld code linkEnv havoc s0 s1) :
    ExecStoreWorld code linkEnv havoc 1 s0 s1 :=
  .step h (.zero s1)

/-- Exact modeled step cost of a single `StepStoreWorld` transition: `1` for any non-`call`
instruction, and `1 + c.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem` for `call rel32`
to contract `c` (unit: modeled x86_64 instructions / abstract steps). -/
def stepSWCost (code : List UInt8) (linkEnv : LinkEnv) (st : CallLinkState) : Nat :=
  match decodeStoreWorldAt code st.pc with
  | some (.base (.callRel32 disp), 5) =>
    let tgt : Int := (st.pc + 5 : Int) + disp.toInt
    if tgt < 0 then 1
    else
      match linkEnv (BitVec.ofNat 64 tgt.toNat) with
      | some c => 1 + c.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem
      | none => 1
  | _ => 1

private theorem stepSWCost_nonCall {code : List UInt8} {linkEnv : LinkEnv} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) :
    stepSWCost code linkEnv s0 = 1 := by
  unfold stepSWCost
  cases h <;> simp only [*]

/-- Multi-step abstract-call execution relation tracking BOTH caller instruction count `steps`
AND inclusive total cost `totalSteps` (caller modeled steps + invoked callee `calleeStepBound`). -/
inductive ExecStoreWorldCost (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecStoreWorldCost code linkEnv havoc 0 0 st st
  | step {n total : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepStoreWorld code linkEnv havoc s0 s1)
      (h2 : ExecStoreWorldCost code linkEnv havoc n total s1 s2) :
      ExecStoreWorldCost code linkEnv havoc (n + 1) (stepSWCost code linkEnv s0 + total) s0 s2

theorem ExecStoreWorldCost.trans {code linkEnv havoc n1 t1 n2 t2 s0 s1 s2}
    (h1 : ExecStoreWorldCost code linkEnv havoc n1 t1 s0 s1)
    (h2 : ExecStoreWorldCost code linkEnv havoc n2 t2 s1 s2) :
    ExecStoreWorldCost code linkEnv havoc (n1 + n2) (t1 + t2) s0 s2 := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact .step hs (ih h2)

theorem ExecStoreWorldCost.toExecStoreWorld {code linkEnv havoc n total s0 s1}
    (h : ExecStoreWorldCost code linkEnv havoc n total s0 s1) :
    ExecStoreWorld code linkEnv havoc n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih => exact .step hs ih

theorem ExecStoreWorldCost.single {code linkEnv havoc s0 s1}
    (h : StepStoreWorld code linkEnv havoc s0 s1) :
    ExecStoreWorldCost code linkEnv havoc 1 (stepSWCost code linkEnv s0) s0 s1 := by
  simpa [Nat.add_zero] using ExecStoreWorldCost.step h (.zero s1)

private theorem execStoreWorld_none_to_cost {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (h : ExecStoreWorld code (fun _ => none) havoc n s0 s1) :
    ExecStoreWorldCost code linkEnv havoc n n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih =>
    cases hs with
    | nonCall hnc =>
      have hc : stepSWCost code linkEnv _ = 1 := stepSWCost_nonCall hnc
      have hstep := ExecStoreWorldCost.step (.nonCall (linkEnv := linkEnv) (havoc := havoc) hnc) ih
      simpa [hc, Nat.add_comm] using hstep
    | callRel32 _ _ _ hlink _ _ _ => cases hlink

/-- Strengthened abstract-call refinement statement tracking BOTH caller-only `swStepBound`
AND inclusive `swInclusiveStepBound` (caller + invoked callee modeled step budgets). -/
def SWCallerRefinesAbstractInclusive (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (callerBytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc),
    init.rsp0.toNat % 16 = 8 →
    swStaticStackBound prog linkTable ≤ stackLimit →
    SWProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldCost callerBytes (mkLinkEnv linkTable) havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      totalSteps ≤ swInclusiveStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable

/-- Top-level abstract-call refinement statement for a stateful `StoreWorldProg` caller binary. -/
def SWCallerRefinesAbstract (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (callerBytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc),
    init.rsp0.toNat % 16 = 8 →
    swStaticStackBound prog linkTable ≤ stackLimit →
    SWProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorld callerBytes (mkLinkEnv linkTable) havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable

/-- Concrete linked-binary step relation: non-`call` instructions fetch & execute directly
from `linkedImage` (including mutable `storeMem` & `bswap`), while `call rel32` looks up the
concrete `LinkedCallee` at `targetOff`, checks its exact bytes sit at `linkedImage[targetOff..]`,
invokes its real concrete machine executor `lc.execFn lc.calleeBytes`, and applies `havoc st.callCount`
to all caller-saved registers + flags! -/
inductive StepStoreWorldLinked (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    CallLinkState → CallLinkState → Prop where
  | callerInstr {s0 s1 : CallLinkState}
      (h : StepStoreWorldNonCall linkedImage s0 s1) :
      StepStoreWorldLinked linkedImage callees havoc s0 s1
  | concreteCall {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {lc : LinkedCallee} {fuel : Nat} {cPost : MemAbiPostState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt linkedImage st.pc = some (.base (.callRel32 disp), 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hmem_lc : lc ∈ callees)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.rsp.toNat % 16 = 0)
      (hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit)
      (hpre : lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable)
      (hcalleeExec :
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        lc.execFn lc.calleeBytes st.writable fuel cInit = some cPost ∧
        cPost.rsp = st.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.pc + 5)) :
      StepStoreWorldLinked linkedImage callees havoc st
        (let hv := havoc st.callCount
         { st with
           rax := cPost.rax,
           mem := cPost.mem,
           rbx := cPost.rbx, rbp := cPost.rbp,
           r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
           rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
           r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
           flags := hv.flags,
           maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
           pc := st.pc + 5,
           callCount := st.callCount + 1 })

inductive ExecStoreWorldLinked (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecStoreWorldLinked linkedImage callees havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepStoreWorldLinked linkedImage callees havoc s0 s1)
      (h2 : ExecStoreWorldLinked linkedImage callees havoc n s1 s2) :
      ExecStoreWorldLinked linkedImage callees havoc (n + 1) s0 s2

/-- Resource-accounting concrete linked-binary step relation for stateful `StoreWorld` binaries:
charges `1` for each caller non-call instruction and `1 + fuel` (`fuel ≤ lc.contract.calleeStepBound ...`)
for each concrete callee execution, AND checks concrete callee peak stack via `peakStackFn`
(`peakStack ≤ lc.contract.calleeStackBytes`)! Unit: modeled x86_64 instructions / abstract steps. -/
inductive StepStoreWorldLinkedWithRes (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → CallLinkState → CallLinkState → Prop where
  | callerInstr {s0 s1 : CallLinkState}
      (h : StepStoreWorldNonCall linkedImage s0 s1) :
      StepStoreWorldLinkedWithRes linkedImage callees havoc 1 s0 s1
  | concreteCall {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {lc : LinkedCallee} {fuel peakStack : Nat} {cPost : MemAbiPostState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt linkedImage st.pc = some (.base (.callRel32 disp), 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hmem_lc : lc ∈ callees)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.rsp.toNat % 16 = 0)
      (hpeak_le : peakStack ≤ lc.contract.calleeStackBytes)
      (hfuel_le : fuel ≤ lc.contract.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem)
      (hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit)
      (hpre : lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable)
      (hcalleeExec :
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        lc.execFn lc.calleeBytes st.writable fuel cInit = some cPost ∧
        lc.peakStackFn lc.calleeBytes st.writable fuel cInit = some peakStack ∧
        cPost.rsp = st.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.pc + 5)) :
      StepStoreWorldLinkedWithRes linkedImage callees havoc (1 + fuel) st
        (let hv := havoc st.callCount
         { st with
           rax := cPost.rax,
           mem := cPost.mem,
           rbx := cPost.rbx, rbp := cPost.rbp,
           r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
           rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
           r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
           flags := hv.flags,
           maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
           pc := st.pc + 5,
           callCount := st.callCount + 1 })

/-- Multi-step resource-accounting concrete linked-binary execution for `StoreWorld`, tracking
BOTH `steps` (caller steps) AND `totalSteps` (caller steps + invoked callee execution fuel). -/
inductive ExecStoreWorldLinkedWithRes (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecStoreWorldLinkedWithRes linkedImage callees havoc 0 0 st st
  | step {n cost total : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepStoreWorldLinkedWithRes linkedImage callees havoc cost s0 s1)
      (h2 : ExecStoreWorldLinkedWithRes linkedImage callees havoc n total s1 s2) :
      ExecStoreWorldLinkedWithRes linkedImage callees havoc (n + 1) (cost + total) s0 s2

theorem ExecStoreWorldLinkedWithRes.toExecStoreWorldLinked
    {linkedImage callees havoc n total s0 s1}
    (h : ExecStoreWorldLinkedWithRes linkedImage callees havoc n total s0 s1) :
    ExecStoreWorldLinked linkedImage callees havoc n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih =>
    cases hs with
    | callerInstr hnc => exact .step (.callerInstr hnc) ih
    | concreteCall hrun hdec htarget hmem hoff hbytes halign _ _ hlim hpre hex =>
      exact .step (.concreteCall hrun hdec htarget hmem hoff hbytes halign hlim hpre
        ⟨hex.1, hex.2.2.1, hex.2.2.2⟩) ih

private theorem decodeSW_0F_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_0F bs = some (ins, n)) : decodeSW_0F (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_0F at h ⊢; split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeSW_RexW81_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_RexW81 bs = some (ins, n)) : decodeSW_RexW81 (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_RexW81 at h ⊢; split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeSW_RexW8B_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_RexW8B bs = some (ins, n)) : decodeSW_RexW8B (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_RexW8B at h ⊢; split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeSW_RexW89_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_RexW89 bs = some (ins, n)) : decodeSW_RexW89 (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_RexW89 at h ⊢; split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeSW_RexW0F_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_RexW0F bs = some (ins, n)) : decodeSW_RexW0F (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_RexW0F at h ⊢; split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeSW_RexWD3_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_RexWD3 bs = some (ins, n)) : decodeSW_RexWD3 (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_RexWD3 at h ⊢; split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeSW_RexW_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeSW_RexW bs = some (ins, n)) : decodeSW_RexW (bs ++ tail) = some (ins, n) := by
  unfold decodeSW_RexW at h ⊢; split at h <;> try contradiction
  · simp only [List.cons_append]; exact decodeSW_RexW81_prefix_mono h
  · simp only [List.cons_append]; exact decodeSW_RexW8B_prefix_mono h
  · simp only [List.cons_append]; exact decodeSW_RexW89_prefix_mono h
  · simp only [List.cons_append]; exact decodeSW_RexW0F_prefix_mono h
  · simp only [List.cons_append]; exact decodeSW_RexWD3_prefix_mono h
  all_goals simp only [List.cons_append]; exact h

private theorem decodeStoreWorldBytes_prefix_mono {bs tail : List UInt8} {ins : StoreWorldInstr} {n : Nat}
    (h : decodeStoreWorldBytes bs = some (ins, n)) :
    decodeStoreWorldBytes (bs ++ tail) = some (ins, n) := by
  unfold decodeStoreWorldBytes at h ⊢; split at h <;> try contradiction
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact decodeSW_0F_prefix_mono h
  · simp only [List.cons_append]; exact decodeSW_RexW_prefix_mono h

private theorem decodeStoreWorldAt_append_right {callerBytes tail : List UInt8} {pc : Nat}
    {ins : StoreWorldInstr} {n : Nat}
    (h : decodeStoreWorldAt callerBytes pc = some (ins, n)) :
    decodeStoreWorldAt (callerBytes ++ tail) pc = some (ins, n) := by
  unfold decodeStoreWorldAt at h ⊢
  by_cases hle : pc ≤ callerBytes.length
  · rw [List.drop_append_of_le_length hle]
    exact decodeStoreWorldBytes_prefix_mono h
  · have hnil : callerBytes.drop pc = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at h
    simp [decodeStoreWorldBytes] at h

private theorem stepStoreWorldNonCall_append_right {callerBytes tail : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall callerBytes s0 s1) :
    StepStoreWorldNonCall (callerBytes ++ tail) s0 s1 := by
  cases h with
  | pushRbx h1 h2 h3 => exact .pushRbx h1 (decodeStoreWorldAt_append_right h2) h3
  | popRbx h1 h2 h3 h4 h5 => exact .popRbx h1 (decodeStoreWorldAt_append_right h2) h3 h4 h5
  | subRspImm32 h1 h2 h3 => exact .subRspImm32 h1 (decodeStoreWorldAt_append_right h2) h3
  | addRspImm32 h1 h2 h3 h4 => exact .addRspImm32 h1 (decodeStoreWorldAt_append_right h2) h3 h4
  | loadSlot h1 h2 h3 => exact .loadSlot h1 (decodeStoreWorldAt_append_right h2) h3
  | storeSlot h1 h2 h3 => exact .storeSlot h1 (decodeStoreWorldAt_append_right h2) h3
  | movabsRax h1 h2 => exact .movabsRax h1 (decodeStoreWorldAt_append_right h2)
  | addRaxRcx h1 h2 => exact .addRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | subRaxRcx h1 h2 => exact .subRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | imulRaxRcx h1 h2 => exact .imulRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | andRaxRcx h1 h2 => exact .andRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | orRaxRcx h1 h2 => exact .orRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | xorRaxRcx h1 h2 => exact .xorRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | shlRaxCl h1 h2 => exact .shlRaxCl h1 (decodeStoreWorldAt_append_right h2)
  | shrRaxCl h1 h2 => exact .shrRaxCl h1 (decodeStoreWorldAt_append_right h2)
  | cmpRaxRcx h1 h2 => exact .cmpRaxRcx h1 (decodeStoreWorldAt_append_right h2)
  | seteAl h1 h2 => exact .seteAl h1 (decodeStoreWorldAt_append_right h2)
  | setneAl h1 h2 => exact .setneAl h1 (decodeStoreWorldAt_append_right h2)
  | setbAl h1 h2 => exact .setbAl h1 (decodeStoreWorldAt_append_right h2)
  | setbeAl h1 h2 => exact .setbeAl h1 (decodeStoreWorldAt_append_right h2)
  | setlAl h1 h2 => exact .setlAl h1 (decodeStoreWorldAt_append_right h2)
  | setleAl h1 h2 => exact .setleAl h1 (decodeStoreWorldAt_append_right h2)
  | movzxRaxAl h1 h2 => exact .movzxRaxAl h1 (decodeStoreWorldAt_append_right h2)
  | loadMem h1 h2 h3 => exact .loadMem h1 (decodeStoreWorldAt_append_right h2) h3
  | storeMem h1 h2 h3 => exact .storeMem h1 (decodeStoreWorldAt_append_right h2) h3
  | bswap16Ax h1 h2 => exact .bswap16Ax h1 (decodeStoreWorldAt_append_right h2)
  | bswap32Eax h1 h2 => exact .bswap32Eax h1 (decodeStoreWorldAt_append_right h2)
  | bswap64Rax h1 h2 => exact .bswap64Rax h1 (decodeStoreWorldAt_append_right h2)
  | testRaxRax h1 h2 => exact .testRaxRax h1 (decodeStoreWorldAt_append_right h2)
  | jeRel32 h1 h2 h3 => exact .jeRel32 h1 (decodeStoreWorldAt_append_right h2) h3
  | jaeRel32 h1 h2 h3 => exact .jaeRel32 h1 (decodeStoreWorldAt_append_right h2) h3
  | jmpRel32 h1 h2 h3 => exact .jmpRel32 h1 (decodeStoreWorldAt_append_right h2) h3
  | xorEaxEax h1 h2 => exact .xorEaxEax h1 (decodeStoreWorldAt_append_right h2)
  | incRax h1 h2 => exact .incRax h1 (decodeStoreWorldAt_append_right h2)
  | ret h1 h2 h3 h4 h5 => exact .ret h1 (decodeStoreWorldAt_append_right h2) h3 h4 h5

private theorem stepStoreWorld_lift_to_linked
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hstep : StepStoreWorld callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    StepStoreWorldLinked linkedImage callees havoc s0 s1 := by
  rcases hlayout with ⟨hlen_lt, ⟨tail, rfl⟩, hcalleeBytes⟩
  cases hstep with
  | nonCall hb => exact .callerInstr (stepStoreWorldNonCall_append_right hb)
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeStoreWorldAt, hnil, decodeStoreWorldBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have ht_lt64 : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        subst hlc_eq
        rcases List.getElem_of_mem (List.mem_map_of_mem hlc_mem) with ⟨idx, hidx, hget_eq⟩
        have hlc_lt : lc.targetOff < 2 ^ 31 :=
          (linkTableWellFormed_entry hwf (List.getElem?_eq_getElem hidx ▸ congrArg some hget_eq)).1
        have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
        have hnat : lc.targetOff = targetOff := by
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ht_lt64] at this
          exact this
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hlc_mem, hlc_off, hlc_c⟩
    subst hlc_c
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    rcases lc.sound cInit s0.writable halign_c hpre with
      ⟨fuel, cPost, hexec, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hrsp' : cPost.rsp = s0.rsp := by
      rw [hrsp]; exact BitVec.sub_add_cancel s0.rsp 8#64
    have hmem' : cPost.mem = lc.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem :=
      funext hmem
    have hdec' := decodeStoreWorldAt_append_right (tail := tail) hdec
    have hbytes_lc : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hlc_off]; exact hcalleeBytes lc hlc_mem
    have hcc := StepStoreWorldLinked.concreteCall (linkedImage := callerBytes ++ tail) (callees := callees)
      (havoc := havoc) (st := s0) (disp := disp) (targetOff := targetOff) (lc := lc) (fuel := fuel)
      (cPost := cPost)
      hrun hdec' htarget hlc_mem hlc_off hbytes_lc halign hlim hpre
      ⟨hexec, hrsp', hret⟩
    simpa [hrax, hmem', hrbx, hrbp, hr12, hr13, hr14, hr15, cInit] using hcc

private theorem execStoreWorld_lift_to_linked
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecStoreWorld callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n s0 s1) :
    ExecStoreWorldLinked linkedImage callees havoc n s0 s1 := by
  induction hex with
  | zero st => exact .zero st
  | step hs _ ih => exact .step (stepStoreWorld_lift_to_linked hlayout hwf hs) ih

/-- **Compositional Stateful Linking Soundness Theorem (`compositional_storeWorld_link_sound`)**:
Universally quantified over ALL adversarial `havoc : Nat → CallerSavedHavoc`!
Lifts abstract-call refinement of a stateful `StoreWorldProg` caller binary into concrete
linked-binary execution (`ExecStoreWorldLinked`), preserving exact memory frame outside
`writable`, all 6 callee-saved GPRs, `rsp = rsp0 + 8`, `retPc`, `steps ≤ swStepBound`, and
`maxStackUsed ≤ swStaticStackBound`! -/
theorem compositional_storeWorld_link_sound
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerBytes linkedImage : List UInt8)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hcaller : SWCallerRefinesAbstract prog (callees.map LinkedCallee.toLinkEntry) callerBytes)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked linkedImage callees havoc steps (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  dsimp only
  intro havoc
  let linkTable := callees.map LinkedCallee.toLinkEntry
  rcases hcaller init writable stackLimit stackMem0 havoc halign hstack hsafe with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hlinked := execStoreWorld_lift_to_linked hlayout hwf hex
  have hframe_spec : memFramePreserved init.mem0
      (evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2 writable := by
    unfold evalStoreWorldProg
    apply evalStoreWorldStmt_frame_preserved linkTable _ prog.body init.readable writable _ { mem := init.mem0 } hsafe.2
    intro e he
    rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩
    exact hframes lc hlc
  have hframe_post : memFramePreserved init.mem0 post.mem writable := by
    intro addr hout
    rw [hmem addr]
    exact hframe_spec addr hout
  exact ⟨steps, post, hlinked, hsteps, hhalt, hrax, hmem, hframe_post,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

private theorem stepStoreWorld_lift_to_linked_withRes
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hstep : StepStoreWorld callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    ∃ cost,
      cost ≤ stepSWCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 ∧
      StepStoreWorldLinkedWithRes linkedImage callees havoc cost s0 s1 := by
  rcases hlayout with ⟨hlen_lt, ⟨tail, rfl⟩, hcalleeBytes⟩
  cases hstep with
  | nonCall hb =>
    exact ⟨1, by rw [stepSWCost_nonCall hb]; exact Nat.le_refl 1, .callerInstr (stepStoreWorldNonCall_append_right hb)⟩
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeStoreWorldAt, hnil, decodeStoreWorldBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have ht_lt64 : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        subst hlc_eq
        rcases List.getElem_of_mem (List.mem_map_of_mem hlc_mem) with ⟨idx, hidx, hget_eq⟩
        have hlc_lt : lc.targetOff < 2 ^ 31 :=
          (linkTableWellFormed_entry hwf (List.getElem?_eq_getElem hidx ▸ congrArg some hget_eq)).1
        have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
        have hnat : lc.targetOff = targetOff := by
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ht_lt64] at this
          exact this
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hlc_mem, hlc_off, hlc_c⟩
    subst hlc_c
    have hlc_res := hres lc hlc_mem
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    rcases hlc_res cInit s0.writable halign_c hpre with
      ⟨fuel, peakStack, cPost, hfuel_le, hpeak_le, hexec, hpeak_eq,
       hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hrsp' : cPost.rsp = s0.rsp := by
      rw [hrsp]; exact BitVec.sub_add_cancel s0.rsp 8#64
    have hmem' : cPost.mem = lc.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem :=
      funext hmem
    have hdec' := decodeStoreWorldAt_append_right (tail := tail) hdec
    have hbytes_lc : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hlc_off]; exact hcalleeBytes lc hlc_mem
    have hcost : stepSWCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 =
        1 + lc.contract.calleeStepBound s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := by
      unfold stepSWCost
      rw [hdec]
      have hnonneg : ¬ ((s0.pc + 5 : Int) + disp.toInt < 0) := by omega
      have htoNat : ((s0.pc + 5 : Int) + disp.toInt).toNat = targetOff := by rw [htarget]; rfl
      simp only [hnonneg, ↓reduceIte, htoNat, hlink]
    have hcc := StepStoreWorldLinkedWithRes.concreteCall (linkedImage := callerBytes ++ tail)
      (callees := callees) (havoc := havoc) (st := s0) (disp := disp) (targetOff := targetOff)
      (lc := lc) (fuel := fuel) (peakStack := peakStack) (cPost := cPost)
      hrun hdec' htarget hlc_mem hlc_off hbytes_lc halign hpeak_le hfuel_le hlim hpre
      ⟨hexec, hpeak_eq, hrsp', hret⟩
    refine ⟨1 + fuel, by rw [hcost]; exact Nat.add_le_add_left hfuel_le 1, ?_⟩
    simpa [hrax, hmem', hrbx, hrbp, hr12, hr13, hr14, hr15, cInit] using hcc

private theorem execStoreWorldCost_lift_to_linked_withRes
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n total : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hex : ExecStoreWorldCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n total s0 s1) :
    ∃ total', total' ≤ total ∧ ExecStoreWorldLinkedWithRes linkedImage callees havoc n total' s0 s1 := by
  induction hex with
  | zero st => exact ⟨0, Nat.le_refl 0, .zero st⟩
  | step hs _ ih =>
    rcases stepStoreWorld_lift_to_linked_withRes hlayout hwf hres hs with ⟨c, hc_le, hstep⟩
    rcases ih with ⟨t', ht'_le, hex'⟩
    exact ⟨c + t', Nat.add_le_add hc_le ht'_le, .step hstep hex'⟩

/-- **Compositional Inclusive Stateful Linking Soundness (`compositional_storeWorld_link_inclusive_sound`)**:
Strengthens `compositional_storeWorld_link_sound` with machine-checked `swInclusiveStepBound`
(charging every invoked callee's concrete execution fuel and verifying concrete callee peak stack
via `lc.peakStackFn`), universally over ALL arbitrary `stackMem0 : Mem` and adversarial
`havoc : Nat → CallerSavedHavoc`! -/
theorem compositional_storeWorld_link_inclusive_sound
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerBytes linkedImage : List UInt8)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hcaller : SWCallerRefinesAbstractInclusive prog (callees.map LinkedCallee.toLinkEntry) callerBytes)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImage callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      totalSteps ≤ swInclusiveStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  dsimp only
  intro havoc
  let linkTable := callees.map LinkedCallee.toLinkEntry
  rcases hcaller init writable stackLimit stackMem0 havoc halign hstack hsafe with
    ⟨steps, totalAbs, post, hex, hsteps, htotalAbs, hhalt, hrax, hmem,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rcases execStoreWorldCost_lift_to_linked_withRes hlayout hwf hres hex with
    ⟨totalSteps, htotal_le, hlinked⟩
  have hframe_spec : memFramePreserved init.mem0
      (evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2 writable := by
    unfold evalStoreWorldProg
    apply evalStoreWorldStmt_frame_preserved linkTable _ prog.body init.readable writable _ { mem := init.mem0 } hsafe.2
    intro e he
    rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩
    exact hframes lc hlc
  have hframe_post : memFramePreserved init.mem0 post.mem writable := by
    intro addr hout
    rw [hmem addr]
    exact hframe_spec addr hout
  exact ⟨steps, totalSteps, post, hlinked, hsteps, Nat.le_trans htotal_le htotalAbs,
    hhalt, hrax, hmem, hframe_post, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-! ============================================================================
    SECTION 4: Single-Pass O(N) Chunked Reflective Validator
               (`validateStoreWorldLinked` + `validateStoreWorldLinked_sound`)
    ============================================================================ -/

@[simp] def loadBECoreBytes : LoadWidth → List UInt8
  | .u8  => [0x48, 0x0f, 0xb6, 0x04, 0x0f]
  | .u16 => [0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x86, 0xe0]
  | .u32 => [0x8b, 0x04, 0x0f, 0x0f, 0xc8]
  | .u64 => [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x0f, 0xc8]

@[simp] def storeCoreBytes : StoreWidth → List UInt8
  | .u8  => [0x88, 0x04, 0x0f]
  | .u16 => [0x66, 0x89, 0x04, 0x0f]
  | .u32 => [0x89, 0x04, 0x0f]
  | .u64 => [0x48, 0x89, 0x04, 0x0f]

@[simp] def storeBECoreBytes : StoreWidth → List UInt8
  | .u8  => [0x88, 0x04, 0x0f]
  | .u16 => [0x86, 0xe0, 0x66, 0x89, 0x04, 0x0f]
  | .u32 => [0x0f, 0xc8, 0x89, 0x04, 0x0f]
  | .u64 => [0x48, 0x0f, 0xc8, 0x48, 0x89, 0x04, 0x0f]

/-- Exact static byte length of any `StoreWorldStmt`. -/
def swStmtByteLen : StoreWorldStmt → Nat
  | .nop => 0
  | .setConst _ _ => 18
  | .copy _ _ => 16
  | .binOp op _ _ _ => 16 + (binOpCoreBytes op).length + 8
  | .load _ w _ _ _ => 16 + (loadCoreBytes w).length + 8
  | .loadBE _ w _ _ _ => 16 + (loadBECoreBytes w).length + 8
  | .store _ w _ _ _ => 24 + (storeCoreBytes w).length
  | .storeBE _ w _ _ _ => 24 + (storeBECoreBytes w).length
  | .call _ _ _ args | .callSW _ _ _ args => 8 * args.length + 13
  | .ifNz _ t e => 22 + swStmtByteLen t + swStmtByteLen e
  | .forLoop _ _ b => 59 + swStmtByteLen b
  | .pair s1 s2 => swStmtByteLen s1 + swStmtByteLen s2

/-- Single-pass linear statement validator over chunk stream (`O(log N)` stack, strict WHNF). -/
def validateStoreWorldStmt (numSlots : Nat) (linkTable : List LinkEntry) :
    StoreWorldStmt → List UInt8 → List (List UInt8) → Nat → ScanResPc
  | .nop, cur, rest, pc => .ok cur rest pc
  | .setConst dst imm, cur, rest, pc =>
    if dst < numSlots then
      consumeBytesAt ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .copy dst src, cur, rest, pc =>
    if dst < numSlots && src < numSlots then
      consumeBytesAt (loadSlotBytes .rax src ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .binOp op dst lhs rhs, cur, rest, pc =>
    if dst < numSlots && lhs < numSlots && rhs < numSlots then
      consumeBytesAt (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++
        binOpCoreBytes op ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .load _ lw dst base idx, cur, rest, pc =>
    if dst < numSlots && base < numSlots && idx < numSlots then
      consumeBytesAt (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++
        loadCoreBytes lw ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .loadBE _ lw dst base idx, cur, rest, pc =>
    if dst < numSlots && base < numSlots && idx < numSlots then
      consumeBytesAt (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++
        loadBECoreBytes lw ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .store _ sw base idx val, cur, rest, pc =>
    if base < numSlots && idx < numSlots && val < numSlots then
      consumeBytesAt (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++
        loadSlotBytes .rax val ++ storeCoreBytes sw) cur rest pc
    else .err
  | .storeBE _ sw base idx val, cur, rest, pc =>
    if base < numSlots && idx < numSlots && val < numSlots then
      consumeBytesAt (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++
        loadSlotBytes .rax val ++ storeBECoreBytes sw) cur rest pc
    else .err
  | .call dst calleeIdx calleeHash args, cur, rest, pc
  | .callSW dst calleeIdx calleeHash args, cur, rest, pc =>
    if dst < numSlots && args.length ≤ 4 then
      match linkTable[calleeIdx]? with
      | some e =>
        if e.contract.fnHash == calleeHash && e.contract.arity == args.length then
          match validateCallArgs numSlots callArgRegs args cur rest pc with
          | .ok cur1 rest1 pc1 =>
            if pc1 + 5 < 2 ^ 31 then
              let disp : Int := (e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)
              consumeBytesAt ([0xe8] ++ i32le disp ++ storeSlotBytes .rax dst) cur1 rest1 pc1
            else .err
          | .err => .err
        else .err
      | none => .err
    else .err
  | .ifNz cond thenBody elseBody, cur, rest, pc =>
    if cond < numSlots then
      let thenLen := swStmtByteLen thenBody
      let elseLen := swStmtByteLen elseBody
      if thenLen + 5 < 2 ^ 31 && elseLen < 2 ^ 31 then
        match consumeBytesAt (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)) cur rest pc with
        | .ok cur1 rest1 pc1 =>
          match validateStoreWorldStmt numSlots linkTable thenBody cur1 rest1 pc1 with
          | .ok cur2 rest2 pc2 =>
            if pc2 == pc1 + thenLen then
              match consumeBytesAt ([0xe9] ++ i32le (elseLen : Nat)) cur2 rest2 pc2 with
              | .ok cur3 rest3 pc3 =>
                match validateStoreWorldStmt numSlots linkTable elseBody cur3 rest3 pc3 with
                | .ok cur4 rest4 pc4 => if pc4 == pc3 + elseLen then .ok cur4 rest4 pc4 else .err
                | .err => .err
              | .err => .err
            else .err
          | .err => .err
        | .err => .err
      else .err
    else .err
  | .forLoop countSlot iterSlot body, cur, rest, pc =>
    if countSlot < numSlots && iterSlot < numSlots &&
       countSlot != iterSlot &&
       swSlotNotWritten countSlot body && swSlotNotWritten iterSlot body then
      let bodyLen := swStmtByteLen body
      if bodyLen + 49 < 2 ^ 31 then
        let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                   loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                   [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
        match consumeBytesAt hdr cur rest pc with
        | .ok cur1 rest1 pc1 =>
          match validateStoreWorldStmt numSlots linkTable body cur1 rest1 pc1 with
          | .ok cur2 rest2 pc2 =>
            if pc2 == pc1 + bodyLen then
              let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
              let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                           storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
              consumeBytesAt latch cur2 rest2 pc2
            else .err
          | .err => .err
        | .err => .err
      else .err
    else .err
  | .pair s1 s2, cur, rest, pc =>
    match validateStoreWorldStmt numSlots linkTable s1 cur rest pc with
    | .ok cur1 rest1 pc1 => validateStoreWorldStmt numSlots linkTable s2 cur1 rest1 pc1
    | .err => .err

def validateStoreWorldProg (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8)) : Bool :=
  if 4 ≤ prog.numSlots &&
     prog.retSlot < prog.numSlots &&
     prog.frameBytes % 16 == 0 &&
     8 * prog.numSlots ≤ prog.frameBytes &&
     prog.frameBytes < 2 ^ 31 &&
     linkTableWellFormed linkTable then
    match consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | .ok cur1 rest1 pc1 =>
      match validateStoreWorldStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | .ok cur2 rest2 pc2 =>
        match consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2 with
        | .ok cur3 rest3 _ => isEmptyChunks cur3 rest3
        | .err => false
      | .err => false
    | .err => false
  else false

def validateStoreWorldCallerPrefix (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (linkedImageChunks : List (List UInt8)) : ScanResPc :=
  if 4 ≤ prog.numSlots &&
     prog.retSlot < prog.numSlots &&
     prog.frameBytes % 16 == 0 &&
     8 * prog.numSlots ≤ prog.frameBytes &&
     prog.frameBytes < 2 ^ 31 &&
     linkTableWellFormed linkTable then
    match consumeBytesAt (prologueBytes prog.frameBytes) [] linkedImageChunks 0 with
    | .ok cur1 rest1 pc1 =>
      match validateStoreWorldStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | .ok cur2 rest2 pc2 =>
        consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2
      | .err => .err
    | .err => .err
  else .err

/-- **Single-Pass Chunked Linked-Binary Validator (`validateStoreWorldLinked`)**:
Checks `callerChunks` AND `linkedImageChunks` (caller prefix + alignment padding + exact
callee machine bytes at every `lc.targetOff`) in O(N) time and O(log N) stack depth on
strict 8 MB `nanoda_bin`! -/
def validateStoreWorldLinked
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks : List (List UInt8))
    (linkedImageChunks : List (List UInt8)) : Bool :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  if validateStoreWorldProg prog linkTable callerChunks then
    match validateStoreWorldCallerPrefix prog linkTable linkedImageChunks with
    | .err => false
    | .ok cur3 rest3 pc3 => validateCalleesStream callees cur3 rest3 pc3
  else false

/-! ### Streaming Cursor Soundness Helpers (Local Mirrors for Strict Modularity) -/

private theorem sw_isEmptyRest_sound (rest : List (List UInt8))
    (h : isEmptyRest rest = true) : rest.flatten = [] := by
  induction rest with
  | nil => rfl
  | cons c rs ih =>
    cases c with
    | nil => simpa [isEmptyRest] using ih h
    | cons _ _ => simp [isEmptyRest] at h

private theorem sw_isEmptyChunks_sound (cur : List UInt8) (rest : List (List UInt8))
    (h : isEmptyChunks cur rest = true) : cur ++ rest.flatten = [] := by
  cases cur with
  | nil => simpa [isEmptyChunks] using sw_isEmptyRest_sound rest h
  | cons _ _ => simp [isEmptyChunks] at h

private theorem sw_popFromRest_sound (rest : List (List UInt8)) (b : UInt8)
    (bs : List UInt8) (rs : List (List UInt8))
    (h : popFromRest rest = .some b bs rs) :
    rest.flatten = b :: (bs ++ rs.flatten) := by
  induction rest with
  | nil => simp [popFromRest] at h
  | cons c r ih =>
    cases c with
    | nil => simpa [popFromRest] using ih h
    | cons x xs =>
      simp only [popFromRest, PopRes.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp

private theorem sw_consumeBytes_sound (expected : List UInt8) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur cur' rest rest' h
    simp only [consumeBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons e es ih =>
    intro cur cur' rest rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases heq : (b == e) with
      | false => rw [heq] at h; cases h
      | true =>
        rw [heq] at h
        have hbe : b = e := eq_of_beq heq
        subst hbe
        simpa [List.cons_append] using ih bs cur' rest rest' h
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases heq : (b == e) with
        | false => rw [heq] at h; cases h
        | true =>
          rw [heq] at h
          have hbe : b = e := eq_of_beq heq
          subst hbe
          have hflat := sw_popFromRest_sound rest b bs rs hp
          simpa [hflat, List.cons_append] using ih bs cur' rs rest' h

private theorem sw_cursorMatches_consumeAt {code : List UInt8}
    {expected cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    (hm : CursorMatches code cur rest pc)
    (h : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧
    CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length ∧
    pc' < 2 ^ 31 := by
  unfold consumeBytesAt at h
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i hlt
      injection h with hc1 hr1 hpc
      subst hc1; subst hr1
      have hflat := sw_consumeBytes_sound expected cur c1 rest r1 hc
      have hdrop_eq : code.drop pc = expected ++ (c1 ++ r1.flatten) := by
        rw [hm.1, hflat]
      have hdrop' : code.drop (pc + expected.length) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop expected.length) hdrop_eq
        rw [List.drop_drop, List.drop_left] at hd
        exact hd
      have hle' : pc + expected.length ≤ code.length := by
        have hlen := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append] at hlen
        have := hm.2
        omega
      refine ⟨?_, ⟨by rw [← hpc]; exact hdrop', by omega⟩, hpc.symm, by omega⟩
      unfold hasBytesAt
      rw [hdrop_eq, hdrop']
    · cases h

private theorem sw_consumePadBytes_sound (n : Nat) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)),
      consumePadBytes n cur rest = .ok cur' rest' →
      ∃ pad : List UInt8, pad.length = n ∧ cur ++ rest.flatten = pad ++ (cur' ++ rest'.flatten) := by
  induction n with
  | zero =>
    intro cur cur' rest rest' h
    simp only [consumePadBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro cur cur' rest rest' h
    cases cur with
    | cons b bs =>
      simp only [consumePadBytes] at h
      split at h
      · rcases ih bs cur' rest rest' h with ⟨pad, hlen, hflat⟩
        exact ⟨b :: pad, by simp [hlen], by simpa [List.cons_append] using hflat⟩
      · cases h
    | nil =>
      simp only [consumePadBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        split at h
        · rcases ih bs cur' rs rest' h with ⟨pad, hlen, hflat⟩
          have hf := sw_popFromRest_sound rest b bs rs hp
          exact ⟨b :: pad, by simp [hlen], by simpa [hf, List.cons_append] using hflat⟩
        · cases h

private theorem sw_cursorMatches_consumePadAt {code : List UInt8}
    {n : Nat} {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    (hm : CursorMatches code cur rest pc)
    (h : consumePadBytesAt n cur rest pc = .ok cur' rest' pc') :
    CursorMatches code cur' rest' pc' ∧ pc' = pc + n ∧ pc' < 2 ^ 31 := by
  unfold consumePadBytesAt at h
  cases hc : consumePadBytes n cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i hlt
      injection h with hc1 hr1 hpc
      subst hc1; subst hr1
      rcases sw_consumePadBytes_sound n cur c1 rest r1 hc with ⟨pad, hlen, hflat⟩
      have hdrop_eq : code.drop pc = pad ++ (c1 ++ r1.flatten) := by rw [hm.1, hflat]
      have hdrop' : code.drop (pc + n) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop pad.length) hdrop_eq
        rw [List.drop_drop, List.drop_left, hlen] at hd
        exact hd
      have hle' : pc + n ≤ code.length := by
        have hl := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append, hlen] at hl
        have := hm.2; omega
      exact ⟨⟨by rw [← hpc]; exact hdrop', by omega⟩, hpc.symm, by omega⟩
    · cases h

private theorem sw_consumeBytesAt_cons_match (e : UInt8) (es : List UInt8)
    (b : UInt8) (bs : List UInt8) (rest : List (List UInt8)) (pc : Nat) :
    consumeBytesAt (e :: es) (b :: bs) rest pc =
    if b == e then consumeBytesAt es bs rest (pc + 1) else .err := by
  unfold consumeBytesAt
  simp only [consumeBytes]
  cases heq : (b == e) with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    cases consumeBytes es bs rest with
    | err => rfl
    | ok c1 r1 =>
      simp only [List.length_cons]
      rw [show pc + (es.length + 1) = (pc + 1) + es.length by omega]

private theorem sw_consumeBytesAt_cons_nil (e : UInt8) (es : List UInt8)
    (rest : List (List UInt8)) (pc : Nat) :
    consumeBytesAt (e :: es) [] rest pc =
    match popFromRest rest with
    | .none => .err
    | .some b bs rs => if b == e then consumeBytesAt es bs rs (pc + 1) else .err := by
  unfold consumeBytesAt
  simp only [consumeBytes]
  cases popFromRest rest with
  | none => rfl
  | some b bs rs =>
    dsimp only
    cases (b == e) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases consumeBytes es bs rs with
      | err => rfl
      | ok c1 r1 =>
        simp only [List.length_cons]
        rw [show pc + (es.length + 1) = (pc + 1) + es.length by omega]

private theorem sw_consumeBytesFastPc_eq_consumeBytesAt :
    ∀ (expected cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      consumeBytesFastPc expected cur rest pc = consumeBytesAt expected cur rest pc
  | [], cur, rest, pc => by simp [consumeBytesFastPc, consumeBytesAt, consumeBytes]
  | [e0], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [sw_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt [] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [sw_consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt [] bs rest (pc + 1)
  | [e0, e1], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [sw_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt [e1] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [sw_consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt [e1] bs rest (pc + 1)
  | [e0, e1, e2], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [sw_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [sw_consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rest (pc + 1)
  | e0 :: e1 :: e2 :: e3 :: es, cur, rest, pc => by
    unfold consumeBytesFastPc
    match cur with
    | [] =>
      dsimp only; rw [sw_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) bs rs (pc + 1)
    | [b0] =>
      dsimp only; rw [sw_consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [] rest (pc + 1)
    | [b0, b1] =>
      dsimp only; rw [sw_consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1] rest (pc + 1)
    | [b0, b1, b2] =>
      dsimp only; rw [sw_consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact sw_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1, b2] rest (pc + 1)
    | b0 :: b1 :: b2 :: b3 :: bs =>
      dsimp only
      rw [sw_consumeBytesAt_cons_match]; cases (b0 == e0); · rfl
      simp only [↓reduceIte]; rw [sw_consumeBytesAt_cons_match]; cases (b1 == e1); · rfl
      simp only [↓reduceIte]; rw [sw_consumeBytesAt_cons_match]; cases (b2 == e2); · rfl
      simp only [↓reduceIte]; rw [sw_consumeBytesAt_cons_match]; cases (b3 == e3); · rfl
      simp only [↓reduceIte]
      have h4 : pc + 4 = pc + 1 + 1 + 1 + 1 := by omega
      rw [h4]
      exact sw_consumeBytesFastPc_eq_consumeBytesAt es bs rest _

private theorem sw_validateCalleesStream_sound {linkedImage : List UInt8} :
    ∀ (cs : List LinkedCallee) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      CursorMatches linkedImage cur rest pc →
      validateCalleesStream cs cur rest pc = true →
      ∀ lc ∈ cs, hasBytesAt linkedImage lc.targetOff lc.calleeBytes
  | [], _, _, _, _, _ => fun _ hmem => by cases hmem
  | c :: cs, cur, rest, pc, hm, hval => by
    unfold validateCalleesStream at hval
    split at hval
    · rename_i hge
      cases hpad : consumePadBytesAt (c.targetOff - pc) cur rest pc with
      | err => rw [hpad] at hval; simp at hval
      | ok cur1 rest1 pc1 =>
        rw [hpad] at hval; dsimp only at hval
        rcases sw_cursorMatches_consumePadAt hm hpad with ⟨hm1, hpc1, _⟩
        have hpc1_eq : pc1 = c.targetOff := by omega
        subst hpc1_eq
        rw [sw_consumeBytesFastPc_eq_consumeBytesAt] at hval
        cases hcb : consumeBytesAt c.calleeBytes cur1 rest1 c.targetOff with
        | err => rw [hcb] at hval; simp at hval
        | ok cur2 rest2 pc2 =>
          rw [hcb] at hval; dsimp only at hval
          rcases sw_cursorMatches_consumeAt hm1 hcb with ⟨hbytes_c, hm2, _, _⟩
          intro lc hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hbytes_c
          · exact sw_validateCalleesStream_sound cs cur2 rest2 pc2 hm2 hval lc hrest
    · cases hval

/-! ### Stack-Slot & Per-Instruction Decode/Exec Helpers (Flat for 8 MB `nanoda_bin`) -/

private theorem sw_bv64_add_off_ne {rsp : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    rsp + BitVec.ofNat 64 a ≠ rsp + BitVec.ofNat 64 b := by
  intro heq
  have hsub := congrArg (· - rsp) heq
  rw [BitVec.add_comm rsp, BitVec.add_sub_cancel, BitVec.add_comm rsp, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hne hnat

private theorem sw_writeU8Bv_read_ne (m : Mem) (p q : BitVec 64) (v : BitVec 8) (hne : p ≠ q) :
    writeU8Bv m p v q = m q := by
  unfold writeU8Bv writeU8
  simp [beq_false_of_ne (Ne.symm hne)]

private theorem sw_writeU64_read_byte_ne (m : Mem) (p q : BitVec 64) (v : BitVec 64)
    (h0 : p + 0#64 ≠ q) (h1 : p + 1#64 ≠ q) (h2 : p + 2#64 ≠ q) (h3 : p + 3#64 ≠ q)
    (h4 : p + 4#64 ≠ q) (h5 : p + 5#64 ≠ q) (h6 : p + 6#64 ≠ q) (h7 : p + 7#64 ≠ q) :
    writeU64 m p v q = m q := by
  unfold writeU64
  rw [sw_writeU8Bv_read_ne _ _ q _ h7, sw_writeU8Bv_read_ne _ _ q _ h6,
      sw_writeU8Bv_read_ne _ _ q _ h5, sw_writeU8Bv_read_ne _ _ q _ h4,
      sw_writeU8Bv_read_ne _ _ q _ h3, sw_writeU8Bv_read_ne _ _ q _ h2,
      sw_writeU8Bv_read_ne _ _ q _ h1, sw_writeU8Bv_read_ne _ _ q _ (by simpa using h0)]

private theorem sw_readU64_writeU64_slot_ne (m : Mem) (rsp : BitVec 64) (s1 s2 : Nat) (v : BitVec 64)
    (h1 : 8 * s1 + 8 < 2 ^ 32) (h2 : 8 * s2 + 8 < 2 ^ 32) (hne : s1 ≠ s2) :
    readU64 (writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v) (rsp + BitVec.ofNat 64 (8 * s2)) =
      readU64 m (rsp + BitVec.ofNat 64 (8 * s2)) := by
  have hbyte : ∀ j : Nat, j < 8 →
      writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) =
      m (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) := by
    intro j hj
    have hne_k : ∀ k : Nat, k < 8 →
        rsp + BitVec.ofNat 64 (8 * s1) + BitVec.ofNat 64 k ≠
        rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j := by
      intro k hk
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact sw_bv64_add_off_ne (by omega) (by omega) (by omega)
    exact sw_writeU64_read_byte_ne m _ _ v
      (hne_k 0 (by omega)) (hne_k 1 (by omega)) (hne_k 2 (by omega)) (hne_k 3 (by omega))
      (hne_k 4 (by omega)) (hne_k 5 (by omega)) (hne_k 6 (by omega)) (hne_k 7 (by omega))
  unfold readU64
  have b0 := hbyte 0 (by omega); simp only [BitVec.add_zero] at b0
  rw [b0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem sw_readU64_writeU64_same (m : Mem) (p v : BitVec 64) :
    readU64 (writeU64 m p v) p = v := by
  have hne : ∀ (a b : Nat), a < 8 → b < 8 → a ≠ b →
      ((p + BitVec.ofNat 64 a) == (p + BitVec.ofNat 64 b)) = false :=
    fun a b ha hb hab => beq_false_of_ne (sw_bv64_add_off_ne (by omega) (by omega) hab)
  have hne0 : ∀ (b : Nat), 0 < b → b < 8 → (p == (p + BitVec.ofNat 64 b)) = false := fun b h0 h8 => by
    simpa [BitVec.add_zero] using hne 0 b (by omega) h8 (by omega)
  have hb0 : (writeU64 m p v p).toBitVec = BitVec.extractLsb' 0 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne0 7 (by omega) (by omega), hne0 6 (by omega) (by omega), hne0 5 (by omega) (by omega),
      hne0 4 (by omega) (by omega), hne0 3 (by omega) (by omega), hne0 2 (by omega) (by omega),
      hne0 1 (by omega) (by omega), beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb1 : (writeU64 m p v (p + 1#64)).toBitVec = BitVec.extractLsb' 8 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 1 7 (by omega) (by omega) (by omega), hne 1 6 (by omega) (by omega) (by omega),
      hne 1 5 (by omega) (by omega) (by omega), hne 1 4 (by omega) (by omega) (by omega),
      hne 1 3 (by omega) (by omega) (by omega), hne 1 2 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb2 : (writeU64 m p v (p + 2#64)).toBitVec = BitVec.extractLsb' 16 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 2 7 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega),
      hne 2 5 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
      hne 2 3 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb3 : (writeU64 m p v (p + 3#64)).toBitVec = BitVec.extractLsb' 24 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 3 7 (by omega) (by omega) (by omega), hne 3 6 (by omega) (by omega) (by omega),
      hne 3 5 (by omega) (by omega) (by omega), hne 3 4 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb4 : (writeU64 m p v (p + 4#64)).toBitVec = BitVec.extractLsb' 32 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 4 7 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega),
      hne 4 5 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb5 : (writeU64 m p v (p + 5#64)).toBitVec = BitVec.extractLsb' 40 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 5 7 (by omega) (by omega) (by omega), hne 5 6 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb6 : (writeU64 m p v (p + 6#64)).toBitVec = BitVec.extractLsb' 48 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 6 7 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb7 : (writeU64 m p v (p + 7#64)).toBitVec = BitVec.extractLsb' 56 8 v := by
    simp only [writeU64, writeU8Bv, writeU8, beq_self_eq_true, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  unfold readU64
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [shl_byte_getLsbD (w := 64) _ 8 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 16 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 24 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 32 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 40 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 48 i (by omega) hi,
      shl_byte_getLsbD (w := 64) _ 56 i (by omega) hi]
  by_cases h0 : i < 8
  · simp [h0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
      show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp only [h0, decide_false, Bool.false_and, Bool.false_or]
    have hcases : (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hcases with hc | hc | hc | hc | hc | hc | hc
    · simp [hc, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
        show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]

private theorem sw_frameMatches_mono {numSlots : Nat} {d1 d2 : List Nat} {rsp : BitVec 64}
    {stackMem : Mem} {env : SlotEnv}
    (hsub : ∀ s ∈ d1, s ∈ d2)
    (hf : FrameMatches numSlots d2 rsp stackMem env) :
    FrameMatches numSlots d1 rsp stackMem env :=
  fun s hs hmem => hf s hs (hsub s hmem)

private theorem sw_frameMatches_update {numSlots : Nat} {defInit : List Nat} {rsp : BitVec 64} {stackMem : Mem}
    {env : SlotEnv} {dst : Nat} {v : BitVec 64}
    (hf : FrameMatches numSlots defInit rsp stackMem env)
    (hdst : dst < numSlots) (hbound : 8 * numSlots < 2 ^ 32) :
    FrameMatches numSlots (addUniqueNat dst defInit) rsp (writeU64 stackMem (rsp + BitVec.ofNat 64 (8 * dst)) v)
      (updateSlot env dst v) := by
  intro s hs hmem
  by_cases heq : s = dst
  · subst heq; simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
    exact sw_readU64_writeU64_same stackMem _ v
  · simp only [updateSlot, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    rw [sw_readU64_writeU64_slot_ne stackMem rsp dst s v (by omega) (by omega) (Ne.symm heq)]
    have hmem0 : s ∈ defInit := by
      rcases mem_addUniqueNat.mp hmem with rfl | h0
      · exact absurd rfl heq
      · exact h0
    exact hf s hs hmem0

private theorem sw_decode_loadSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (loadSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeStoreWorldAt code pc = some (.base (.loadSlot r (8 * s)), 8) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;> simp only [loadSlotBytes, u32le, List.cons_append, List.nil_append,
    decodeStoreWorldBytes, decodeSW_RexW, decodeSW_RexW8B, hle, hmod]

private theorem sw_decode_storeSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (storeSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeStoreWorldAt code pc = some (.base (.storeSlot r (8 * s)), 8) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;> simp only [storeSlotBytes, u32le, List.cons_append, List.nil_append,
    decodeStoreWorldBytes, decodeSW_RexW, decodeSW_RexW89, hle, hmod]

private theorem sw_ofInt32_toInt (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  have h := leBytesToU32_i32le_toInt x hlo hhi
  dsimp only at h
  rw [hle, hbv] at h
  exact h

private theorem sw_decode_callRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe8] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.callRel32 (BitVec.ofInt 32 x)), 5) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, hle, hbv]

private theorem sw_decode_jmpRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe9] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.jmpRel32 (BitVec.ofInt 32 x)), 5) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, hle, hbv]

private theorem sw_decode_jeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x84] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.jeRel32 (BitVec.ofInt 32 x)), 6) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, decodeSW_0F, hle, hbv]

private theorem sw_decode_jaeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x83] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.jaeRel32 (BitVec.ofInt 32 x)), 6) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, decodeSW_0F, hle, hbv]

private theorem sw_cmpFlags64_zf (a b : BitVec 64) : (cmpFlags64 a b).zf = (a == b) := by
  simp only [cmpFlags64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := fun hz => h (by
      have h1 := congrArg (· + b) hz; rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem sw_cmpFlags64_ule (a b : BitVec 64) :
    ((cmpFlags64 a b).cf || (cmpFlags64 a b).zf) = BitVec.ule a b := by
  rw [sw_cmpFlags64_zf]
  simp only [cmpFlags64, BitVec.ult, BitVec.ule]
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, Bool.or_false]
    have hneq : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
    by_cases hlt : a.toNat < b.toNat <;> simp [hlt, show (a.toNat ≤ b.toNat ↔ a.toNat < b.toNat) by omega]

private theorem sw_cmpFlags64_sf_xor_of (a b : BitVec 64) :
    ((cmpFlags64 a b).sf != (cmpFlags64 a b).of) = BitVec.slt a b := by
  simp only [cmpFlags64, BitVec.slt]
  have ha_lt := a.isLt; have hb_lt := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have hmsb : ∀ x : BitVec 64, x.msb = true ↔ 2 ^ 63 ≤ x.toNat := fun x => by rw [BitVec.msb_eq_decide]; simp
  have hti : ∀ x : BitVec 64, x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 :=
    fun x => by rw [BitVec.toInt]; split <;> split <;> omega
  have ha_iff := hmsb a; have hb_iff := hmsb b; have hd_iff := hmsb (a - b)
  rw [hti a, hti b]
  cases ha : a.msb <;> cases hb : b.msb <;> cases hd : (a - b).msb <;>
    simp only [ha, hb, hd, Bool.bne_false, Bool.bne_true, Bool.false_and, Bool.true_and,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, true_iff, false_iff] at ha_iff hb_iff hd_iff ⊢
  all_goals first
    | (symm; rw [decide_eq_true_eq]; split <;> split <;> omega)
    | (symm; rw [decide_eq_false_iff_not]; split <;> split <;> omega)
    | omega

private theorem sw_cmpFlags64_sle (a b : BitVec 64) :
    ((cmpFlags64 a b).zf || ((cmpFlags64 a b).sf != (cmpFlags64 a b).of)) = BitVec.sle a b := by
  rw [sw_cmpFlags64_zf, sw_cmpFlags64_sf_xor_of]
  simp only [BitVec.sle, BitVec.slt]
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, Bool.false_or]
    have hneq : a.toInt ≠ b.toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
    by_cases hlt : a.toInt < b.toInt <;> simp [hlt, show (a.toInt ≤ b.toInt ↔ a.toInt < b.toInt) by omega]

private theorem sw_setcc_movzx_val (old : BitVec 64) (b : Bool) :
    (((old &&& 0xFFFFFFFFFFFFFF00#64) ||| (if b then 1#64 else 0#64)) &&& 0xFF#64) =
    if b then 1#64 else 0#64 := by
  cases b <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h8 : i < 8
    · have hm1 : (0xFFFFFFFFFFFFFF00#64 : BitVec 64).getLsbD i = false := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      have hm2 : (0xFF#64 : BitVec 64).getLsbD i = true := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      simp [hm1, hm2]
    · have hm2 : (0xFF#64 : BitVec 64).getLsbD i = false := by
        have : (0xFF#64 : BitVec 64) = BitVec.zeroExtend 64 (0xFF#8) := rfl
        rw [this, BitVec.getLsbD_setWidth]; simp [getLsbD_byte_ge _ i (by omega)]
      have h1 : (1#64 : BitVec 64).getLsbD i = false := by
        have : (1#64 : BitVec 64) = BitVec.zeroExtend 64 (1#8) := rfl
        rw [this, BitVec.getLsbD_setWidth]; simp [getLsbD_byte_ge _ i (by omega)]
      simp [hm2, h1])

private theorem sw_exec_binOpCore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {st : CallLinkState} {op : ScalarBinOp}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (binOpCoreBytes op)) :
    ∃ flags',
      ExecStoreWorld code linkEnv havoc (binOpCoreSteps op) st
        { st with rax := evalScalarBinOp op st.rax st.rcx,
                  flags := flags',
                  pc := st.pc + (binOpCoreBytes op).length } := by
  cases op with
  | add =>
    refine ⟨st.flags, .single (.nonCall (.addRaxRcx hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | sub =>
    refine ⟨st.flags, .single (.nonCall (.subRaxRcx hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | mul =>
    refine ⟨st.flags, .single (.nonCall (.imulRaxRcx hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | band =>
    refine ⟨st.flags, .single (.nonCall (.andRaxRcx hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | bor =>
    refine ⟨st.flags, .single (.nonCall (.orRaxRcx hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | bxor =>
    refine ⟨st.flags, .single (.nonCall (.xorRaxRcx hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | shl =>
    refine ⟨st.flags, .single (.nonCall (.shlRaxCl hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | shr =>
    refine ⟨st.flags, .single (.nonCall (.shrRaxCl hrun ?_))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | eq =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x94, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x94, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .seteAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.cmpRaxRcx hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.seteAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2)
    have s3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).zf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3)
    have hx := ExecStoreWorld.step s1 (.step s2 (.single s3))
    rw [sw_cmpFlags64_zf, sw_setcc_movzx_val] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, by simpa [evalScalarBinOp, Nat.add_assoc] using hx⟩
  | ne =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x95, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x95, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setneAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.cmpRaxRcx hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.setneAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2)
    have s3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if !(cmpFlags64 st.rax st.rcx).zf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3)
    have hx := ExecStoreWorld.step s1 (.step s2 (.single s3))
    rw [sw_cmpFlags64_zf, sw_setcc_movzx_val] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, by simpa [evalScalarBinOp, bne, Nat.add_assoc] using hx⟩
  | ult =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x92, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x92, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setbAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.cmpRaxRcx hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.setbAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2)
    have s3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).cf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3)
    have hx := ExecStoreWorld.step s1 (.step s2 (.single s3))
    have hcf : (cmpFlags64 st.rax st.rcx).cf = BitVec.ult st.rax st.rcx := rfl
    rw [hcf, sw_setcc_movzx_val] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, by simpa [evalScalarBinOp, Nat.add_assoc] using hx⟩
  | ule =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x96, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x96, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setbeAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.cmpRaxRcx hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.setbeAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2)
    have s3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).cf || (cmpFlags64 st.rax st.rcx).zf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3)
    have hx := ExecStoreWorld.step s1 (.step s2 (.single s3))
    rw [sw_cmpFlags64_ule, sw_setcc_movzx_val] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, by simpa [evalScalarBinOp, Nat.add_assoc] using hx⟩
  | slt =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9c, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x9c, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setlAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.cmpRaxRcx hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.setlAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2)
    have s3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).sf != (cmpFlags64 st.rax st.rcx).of then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3)
    have hx := ExecStoreWorld.step s1 (.step s2 (.single s3))
    rw [sw_cmpFlags64_sf_xor_of, sw_setcc_movzx_val] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, by simpa [evalScalarBinOp, Nat.add_assoc] using hx⟩
  | sle =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9e, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x9e, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setleAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.cmpRaxRcx hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.setleAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2)
    have s3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).zf || ((cmpFlags64 st.rax st.rcx).sf != (cmpFlags64 st.rax st.rcx).of) then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3)
    have hx := ExecStoreWorld.step s1 (.step s2 (.single s3))
    rw [sw_cmpFlags64_sle, sw_setcc_movzx_val] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, by simpa [evalScalarBinOp, Nat.add_assoc] using hx⟩

private theorem sw_exec_loadCore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {st : CallLinkState} {lw : LoadWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (loadCoreBytes lw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) lw.byteWidth st.readable = true) :
    ExecStoreWorld code linkEnv havoc 1 st
      { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) lw,
                pc := st.pc + (loadCoreBytes lw).length } := by
  cases lw <;> (
    refine .single (.nonCall (.loadMem hrun ?_ hauth))
    unfold decodeStoreWorldAt; rw [hb]; rfl)

private theorem sw_exec_loadBECore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {st : CallLinkState} {lw : LoadWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (loadBECoreBytes lw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) lw.byteWidth st.readable = true) :
    ExecStoreWorld code linkEnv havoc (loadBESteps lw - 3) st
      { st with rax := readLoadWidthBE st.mem (st.rdi + st.rcx) lw,
                pc := st.pc + (loadBECoreBytes lw).length } := by
  cases lw with
  | u8 =>
    refine .single (.nonCall (.loadMem hrun ?_ hauth))
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | u16 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x0f, 0xb7, 0x04, 0x0f] ++ [0x86, 0xe0]) from hb)
    have h2' : hasBytesAt code (st.pc + 5) [0x86, 0xe0] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u16), 5) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 5) = some (.bswap16Ax, 2) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadMem hrun d1 hauth)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.bswap16Ax (st := { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) .u16, pc := st.pc + 5 }) hrun d2)
    have hx := ExecStoreWorld.step s1 (.single s2)
    simp only [readLoadWidth, bswap16_readU16, Nat.add_assoc] at hx
    exact hx
  | u32 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x8b, 0x04, 0x0f] ++ [0x0f, 0xc8]) from hb)
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0xc8] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u32), 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.bswap32Eax, 2) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadMem hrun d1 hauth)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.bswap32Eax (st := { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) .u32, pc := st.pc + 3 }) hrun d2)
    have hx := ExecStoreWorld.step s1 (.single s2)
    simp only [readLoadWidth, bswap32_readU32, Nat.add_assoc] at hx
    exact hx
  | u64 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x8b, 0x04, 0x0f] ++ [0x48, 0x0f, 0xc8]) from hb)
    have h2' : hasBytesAt code (st.pc + 4) [0x48, 0x0f, 0xc8] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u64), 4) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 4) = some (.bswap64Rax, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadMem hrun d1 hauth)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.bswap64Rax (st := { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) .u64, pc := st.pc + 4 }) hrun d2)
    have hx := ExecStoreWorld.step s1 (.single s2)
    simp only [readLoadWidth, bswap64_readU64, Nat.add_assoc] at hx
    exact hx

private theorem sw_exec_storeCore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {st : CallLinkState} {sw : StoreWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (storeCoreBytes sw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) sw.byteWidth st.writable = true) :
    ExecStoreWorld code linkEnv havoc 1 st
      { st with mem := writeStoreWidth st.mem (st.rdi + st.rcx) sw st.rax,
                pc := st.pc + (storeCoreBytes sw).length } := by
  cases sw <;> (
    refine .single (.nonCall (.storeMem hrun ?_ hauth))
    unfold decodeStoreWorldAt; rw [hb]; rfl)

private theorem sw_exec_storeBECore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {st : CallLinkState} {sw : StoreWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (storeBECoreBytes sw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) sw.byteWidth st.writable = true) :
    ∃ rax',
      ExecStoreWorld code linkEnv havoc (storeBESteps sw - 3) st
        { st with rax := rax',
                  mem := writeStoreWidthBE st.mem (st.rdi + st.rcx) sw st.rax,
                  pc := st.pc + (storeBECoreBytes sw).length } := by
  cases sw with
  | u8 =>
    refine ⟨st.rax, .single (.nonCall (.storeMem hrun ?_ hauth))⟩
    unfold decodeStoreWorldAt; rw [hb]; rfl
  | u16 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x86, 0xe0] ++ [0x66, 0x89, 0x04, 0x0f]) from hb)
    have h2' : hasBytesAt code (st.pc + 2) [0x66, 0x89, 0x04, 0x0f] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.bswap16Ax, 2) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 2) = some (.storeMem .u16, 4) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.bswap16Ax hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.storeMem (st := { st with rax := bswap16In64 st.rax, pc := st.pc + 2 }) hrun d2 hauth)
    have hx := ExecStoreWorld.step s1 (.single s2)
    simp only [writeStoreWidth, writeU16_bswap16, Nat.add_assoc] at hx
    exact ⟨bswap16In64 st.rax, hx⟩
  | u32 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x0f, 0xc8] ++ [0x89, 0x04, 0x0f]) from hb)
    have h2' : hasBytesAt code (st.pc + 2) [0x89, 0x04, 0x0f] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.bswap32Eax, 2) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 2) = some (.storeMem .u32, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.bswap32Eax hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.storeMem (st := { st with rax := bswap32Zext64 st.rax, pc := st.pc + 2 }) hrun d2 hauth)
    have hx := ExecStoreWorld.step s1 (.single s2)
    simp only [writeStoreWidth, writeU32_bswap32, Nat.add_assoc] at hx
    exact ⟨bswap32Zext64 st.rax, hx⟩
  | u64 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x0f, 0xc8] ++ [0x48, 0x89, 0x04, 0x0f]) from hb)
    have h2' : hasBytesAt code (st.pc + 3) [0x48, 0x89, 0x04, 0x0f] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.bswap64Rax, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.storeMem .u64, 4) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.bswap64Rax hrun d1)
    have s2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.storeMem (st := { st with rax := bswap64 st.rax, pc := st.pc + 3 }) hrun d2 hauth)
    have hx := ExecStoreWorld.step s1 (.single s2)
    simp only [writeStoreWidth, writeU64_bswap64, Nat.add_assoc] at hx
    exact ⟨bswap64 st.rax, hx⟩

/-! ### `validateStoreWorldStmt` Structural & Execution Soundness -/

private theorem validateCallArgs_pc_cursor {code : List UInt8} {numSlots : Nat}
    (regs : List SlotReg) :
    ∀ (args : List Nat)
      (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      CursorMatches code cur rest pc →
      validateCallArgs numSlots regs args cur rest pc = .ok cur' rest' pc' →
      CursorMatches code cur' rest' pc' ∧ pc' = pc + 8 * args.length ∧
      (∀ s ∈ args, s < numSlots) ∧ args.length ≤ regs.length := by
  induction regs with
  | nil =>
    intro args cur cur' rest rest' pc pc' hm hv
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨hm, rfl, (fun _ h => by cases h), Nat.zero_le _⟩
    | cons _ _ => simp [validateCallArgs] at hv
  | cons r rs ih =>
    intro args cur cur' rest rest' pc pc' hm hv
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨hm, rfl, (fun _ h => by cases h), Nat.zero_le _⟩
    | cons s ss =>
      unfold validateCallArgs at hv
      split at hv
      · rename_i hs
        cases hc : consumeBytesAt (loadSlotBytes r s) cur rest pc with
        | err => rw [hc] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [hc] at hv
          rcases sw_cursorMatches_consumeAt hm hc with ⟨_, hm1, hp1, _⟩
          rcases ih ss c1 cur' r1 rest' p1 pc' hm1 hv with ⟨hm', hp', hall, hlen⟩
          have hls : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
          refine ⟨hm', by simp [hp1, hp']; omega, ?_, by simp; omega⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hs
          · exact hall x hx'
      · cases hv

private theorem validateStoreWorldStmt_pc_cursor {code : List UInt8} {numSlots : Nat}
    {linkTable : List LinkEntry} (stmt : StoreWorldStmt) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      CursorMatches code cur rest pc →
      validateStoreWorldStmt numSlots linkTable stmt cur rest pc = .ok cur' rest' pc' →
      CursorMatches code cur' rest' pc' ∧ pc' = pc + swStmtByteLen stmt := by
  induction stmt with
  | nop =>
    intro cur cur' rest rest' pc pc' hm hv
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩; exact ⟨hm, rfl⟩
  | setConst dst imm =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simpa [swStmtByteLen] using hpc'⟩
    · cases hv
  | copy dst src =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simpa [swStmtByteLen] using hpc'⟩
    · cases hv
  | binOp op dst lhs rhs =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simp [swStmtByteLen, hpc']; omega⟩
    · cases hv
  | load rc lw dst base idx =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simp [swStmtByteLen, hpc']; omega⟩
    · cases hv
  | loadBE rc lw dst base idx =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simp [swStmtByteLen, hpc']; omega⟩
    · cases hv
  | store rc sw base idx val =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simp [swStmtByteLen, hpc']; omega⟩
    · cases hv
  | storeBE rc sw base idx val =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases sw_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simp [swStmtByteLen, hpc']; omega⟩
    · cases hv
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hv; cases hv
      | some e =>
        rw [hget] at hv; dsimp only at hv; split at hv
        · cases ha : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [ha] at hv; cases hv
          | ok c1 r1 p1 =>
            rw [ha] at hv; dsimp only at hv; split at hv
            · rcases validateCallArgs_pc_cursor callArgRegs args cur c1 rest r1 pc p1 hm ha with ⟨hm1, hp1, _, _⟩
              rcases sw_cursorMatches_consumeAt hm1 hv with ⟨_, hm', hpc', _⟩
              exact ⟨hm', by simp [swStmtByteLen, hpc', hp1]; omega⟩
            · cases hv
        · cases hv
    · cases hv
  | ifNz cond t e iht ihe =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · dsimp only at hv; split at hv
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases sw_cursorMatches_consumeAt hm h1 with ⟨_, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable t c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rcases iht c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, hp2⟩
              cases h3 : consumeBytesAt _ c2 r2 p2 with
              | err => rw [h3] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h3] at hv; dsimp only at hv
                rcases sw_cursorMatches_consumeAt hm2 h3 with ⟨_, hm3, hp3, _⟩
                cases h4 : validateStoreWorldStmt numSlots linkTable e c3 r3 p3 with
                | err => rw [h4] at hv; cases hv
                | ok c4 r4 p4 =>
                  rw [h4] at hv; dsimp only at hv; split at hv
                  · injection hv with hc hr hp; subst hc; subst hr; subst hp
                    rcases ihe c3 c4 r3 r4 p3 p4 hm3 h4 with ⟨hm4, hp4⟩
                    exact ⟨hm4, by simp [swStmtByteLen, hp4, hp3, hp2, hp1]; omega⟩
                  · cases hv
            · cases hv
      · cases hv
    · cases hv
  | forLoop countSlot iterSlot body ihb =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · dsimp only at hv; split at hv
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases sw_cursorMatches_consumeAt hm h1 with ⟨_, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable body c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rcases ihb c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, hp2⟩
              rcases sw_cursorMatches_consumeAt hm2 hv with ⟨_, hm3, hp3, _⟩
              exact ⟨hm3, by simp [swStmtByteLen, hp3, hp2, hp1]; omega⟩
            · cases hv
      · cases hv
    · cases hv
  | pair s1 s2 ih1 ih2 =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv
    cases h1 : validateStoreWorldStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at hv; cases hv
    | ok c1 r1 p1 =>
      rw [h1] at hv
      rcases ih1 cur c1 rest r1 pc p1 hm h1 with ⟨hm1, hp1⟩
      rcases ih2 c1 cur' r1 rest' p1 pc' hm1 hv with ⟨hm2, hp2⟩
      exact ⟨hm2, by simp [swStmtByteLen, hp2, hp1]; omega⟩

private theorem sw_validateCallArgs_exec {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {numSlots : Nat} (hbound : 8 * numSlots < 2 ^ 32)
    (defInit : List Nat)
    (args : List Nat) (cur cur' : List UInt8) (rest rest' : List (List UInt8))
    (pc pc' : Nat) (env : SlotEnv) (st : CallLinkState)
    (hm : CursorMatches code cur rest pc)
    (hv : validateCallArgs numSlots callArgRegs args cur rest pc = .ok cur' rest' pc')
    (hargs_def : ∀ s ∈ args, s ∈ defInit)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (halloc : 8 * numSlots ≤ st.stackAlloc)
    (hfm : FrameMatches numSlots defInit st.rsp st.stackMem env) :
    ∃ (rdi' rsi' rdx' rcx' : BitVec 64),
      (0 < args.length → rdi' = evalArgAt env args 0) ∧
      (1 < args.length → rsi' = evalArgAt env args 1) ∧
      (2 < args.length → rdx' = evalArgAt env args 2) ∧
      (3 < args.length → rcx' = evalArgAt env args 3) ∧
      ExecStoreWorld code linkEnv havoc args.length st
        { st with rdi := rdi', rsi := rsi', rdx := rdx', rcx := rcx', pc := pc' } := by
  subst hpc
  match args with
  | [] =>
    simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨_, _, rfl⟩
    exact ⟨st.rdi, st.rsi, st.rdx, st.rcx, fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h, .zero st⟩
  | [s0] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
        rcases hv with ⟨_, _, rfl⟩
        rcases sw_cursorMatches_consumeAt hm h0 with ⟨hb0, _, hp1, _⟩
        have d0 := sw_decode_loadSlot hb0 (by omega)
        have hstep := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
          (.loadSlot hrun d0 (by omega))
        rw [hfm s0 hs0 (hargs_def s0 (by simp))] at hstep
        refine ⟨env s0, st.rsi, st.rdx, st.rcx, fun _ => rfl, fun h => by simp at h,
          fun h => by simp at h, fun h => by simp at h, ?_⟩
        simpa [setSlotReg, hp1] using ExecStoreWorld.single hstep
    · cases hv
  | [s0, s1] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
        · rename_i hs1
          cases h1 : consumeBytesAt (loadSlotBytes .rsi s1) c1 r1 p1 with
          | err => rw [h1] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h1] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
            rcases hv with ⟨_, _, rfl⟩
            rcases sw_cursorMatches_consumeAt hm h0 with ⟨hb0, hm1, hp1, _⟩
            rcases sw_cursorMatches_consumeAt hm1 h1 with ⟨hb1, _, hp2, _⟩
            have d0 := sw_decode_loadSlot hb0 (by omega)
            have d1 := sw_decode_loadSlot hb1 (by omega)
            have st0 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot hrun d0 (by omega))
            rw [hfm s0 hs0 (hargs_def s0 (by simp))] at st0
            have st1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
              (.loadSlot (st := { st with rdi := env s0, pc := p1 }) hrun d1 (by dsimp only; omega))
            rw [hfm s1 hs1 (hargs_def s1 (by simp))] at st1
            refine ⟨env s0, env s1, st.rdx, st.rcx, fun _ => rfl, fun _ => rfl,
              fun h => by simp at h, fun h => by simp at h, ?_⟩
            have hp1' : st.pc + 8 = p1 := by simpa using hp1.symm
            have hp2' : p1 + 8 = p2 := by simpa using hp2.symm
            rw [hp1'] at st0; rw [hp2'] at st1
            exact .step st0 (.single st1)
        · cases hv
    · cases hv
  | [s0, s1, s2] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
        · rename_i hs1
          cases h1 : consumeBytesAt (loadSlotBytes .rsi s1) c1 r1 p1 with
          | err => rw [h1] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h1] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
            · rename_i hs2
              cases h2 : consumeBytesAt (loadSlotBytes .rdx s2) c2 r2 p2 with
              | err => rw [h2] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h2] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
                rcases hv with ⟨_, _, rfl⟩
                rcases sw_cursorMatches_consumeAt hm h0 with ⟨hb0, hm1, hp1, _⟩
                rcases sw_cursorMatches_consumeAt hm1 h1 with ⟨hb1, hm2, hp2, _⟩
                rcases sw_cursorMatches_consumeAt hm2 h2 with ⟨hb2, _, hp3, _⟩
                have st0 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot hrun (sw_decode_loadSlot hb0 (by omega)) (by omega))
                rw [hfm s0 hs0 (hargs_def s0 (by simp))] at st0
                have st1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot (st := { st with rdi := env s0, pc := p1 }) hrun (sw_decode_loadSlot hb1 (by omega)) (by dsimp only; omega))
                rw [hfm s1 hs1 (hargs_def s1 (by simp))] at st1
                have st2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot (st := { st with rdi := env s0, rsi := env s1, pc := p2 }) hrun (sw_decode_loadSlot hb2 (by omega)) (by dsimp only; omega))
                rw [hfm s2 hs2 (hargs_def s2 (by simp))] at st2
                refine ⟨env s0, env s1, env s2, st.rcx, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => by simp at h, ?_⟩
                rw [show st.pc + 8 = p1 by simpa using hp1.symm] at st0
                rw [show p1 + 8 = p2 by simpa using hp2.symm] at st1
                rw [show p2 + 8 = p3 by simpa using hp3.symm] at st2
                exact .step st0 (.step st1 (.single st2))
            · cases hv
        · cases hv
    · cases hv
  | [s0, s1, s2, s3] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
        · rename_i hs1
          cases h1 : consumeBytesAt (loadSlotBytes .rsi s1) c1 r1 p1 with
          | err => rw [h1] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h1] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
            · rename_i hs2
              cases h2 : consumeBytesAt (loadSlotBytes .rdx s2) c2 r2 p2 with
              | err => rw [h2] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h2] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
                · rename_i hs3
                  cases h3 : consumeBytesAt (loadSlotBytes .rcx s3) c3 r3 p3 with
                  | err => rw [h3] at hv; cases hv
                  | ok c4 r4 p4 =>
                    rw [h3] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
                    rcases hv with ⟨_, _, rfl⟩
                    rcases sw_cursorMatches_consumeAt hm h0 with ⟨hb0, hm1, hp1, _⟩
                    rcases sw_cursorMatches_consumeAt hm1 h1 with ⟨hb1, hm2, hp2, _⟩
                    rcases sw_cursorMatches_consumeAt hm2 h2 with ⟨hb2, hm3, hp3, _⟩
                    rcases sw_cursorMatches_consumeAt hm3 h3 with ⟨hb3, _, hp4, _⟩
                    have st0 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot hrun (sw_decode_loadSlot hb0 (by omega)) (by omega))
                    rw [hfm s0 hs0 (hargs_def s0 (by simp))] at st0
                    have st1 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot (st := { st with rdi := env s0, pc := p1 }) hrun (sw_decode_loadSlot hb1 (by omega)) (by dsimp only; omega))
                    rw [hfm s1 hs1 (hargs_def s1 (by simp))] at st1
                    have st2 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot (st := { st with rdi := env s0, rsi := env s1, pc := p2 }) hrun (sw_decode_loadSlot hb2 (by omega)) (by dsimp only; omega))
                    rw [hfm s2 hs2 (hargs_def s2 (by simp))] at st2
                    have st3 := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc) (.loadSlot (st := { st with rdi := env s0, rsi := env s1, rdx := env s2, pc := p3 }) hrun (sw_decode_loadSlot hb3 (by omega)) (by dsimp only; omega))
                    rw [hfm s3 hs3 (hargs_def s3 (by simp))] at st3
                    refine ⟨env s0, env s1, env s2, env s3, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
                    rw [show st.pc + 8 = p1 by simpa using hp1.symm] at st0
                    rw [show p1 + 8 = p2 by simpa using hp2.symm] at st1
                    rw [show p2 + 8 = p3 by simpa using hp3.symm] at st2
                    rw [show p3 + 8 = p4 by simpa using hp4.symm] at st3
                    exact .step st0 (.step st1 (.step st2 (.single st3)))
                · cases hv
            · cases hv
        · cases hv
    · cases hv
  | _ :: _ :: _ :: _ :: _ :: _ =>
    have ⟨_, _, _, hle⟩ := validateCallArgs_pc_cursor callArgRegs _ cur cur' rest rest' st.pc pc' hm hv
    simp [callArgRegs] at hle

private theorem sw_le_nat_max_left (a b : Nat) : a ≤ Nat.max a b := Nat.le_max_left a b
private theorem sw_le_nat_max_right (a b : Nat) : b ≤ Nat.max a b := Nat.le_max_right a b
private theorem sw_nat_max_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c := Nat.max_le.mpr ⟨h1, h2⟩

/-- **Core Inductive Soundness of `validateStoreWorldStmt`**:
Any validated `StoreWorldStmt` executes in `steps ≤ evalSWStmtStepBound` caller steps AND
`totalSteps ≤ evalSWStmtInclusiveStepBound` inclusive modeled steps, updates the local stack frame
and `mem` to match `evalStoreWorldStmt`, preserves callee-saved GPRs & stack invariants, and
respects `maxStackUsed`! -/
private theorem validateStoreWorldStmt_sound {code : List UInt8} {numSlots : Nat}
    {linkTable : List LinkEntry} (hwf : linkTableWellFormed linkTable = true)
    (hbound : 8 * numSlots < 2 ^ 32)
    (stmt : StoreWorldStmt) :
    ∀ (defInit defInit' : List Nat) (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      checkSWStmtDefInit defInit stmt = some defInit' →
      CursorMatches code cur rest pc →
      validateStoreWorldStmt numSlots linkTable stmt cur rest pc = .ok cur' rest' pc' →
      ∀ (havoc : Nat → CallerSavedHavoc) (env : SlotEnv) (st : CallLinkState),
        st.halted = false →
        st.pc = pc →
        st.rsp.toNat % 16 = 0 →
        8 * numSlots ≤ st.stackAlloc →
        st.stackDepth + swMaxCalleeCallStack linkTable stmt ≤ st.stackLimit →
        FrameMatches numSlots defInit st.rsp st.stackMem env →
        SWStmtSafe linkTable st.readable st.writable stmt env { mem := st.mem } →
        let res := evalStoreWorldStmt linkTable stmt env { mem := st.mem }
        ∃ (steps totalSteps : Nat) (st' : CallLinkState),
          ExecStoreWorldCost code (mkLinkEnv linkTable) havoc steps totalSteps st st' ∧
          steps ≤ evalSWStmtStepBound linkTable stmt env { mem := st.mem } ∧
          totalSteps ≤ evalSWStmtInclusiveStepBound linkTable stmt env { mem := st.mem } ∧
          st'.halted = false ∧
          st'.pc = pc' ∧
          st'.rsp = st.rsp ∧
          st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
          st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
          st'.rsp0 = st.rsp0 ∧ st'.stackDepth = st.stackDepth ∧
          st'.stackAlloc = st.stackAlloc ∧ st'.stackLimit = st.stackLimit ∧
          st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
          st'.writable = st.writable ∧ st'.retPc = st.retPc ∧
          st'.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable stmt) ∧
          st'.mem = res.2.mem ∧
          FrameMatches numSlots defInit' st'.rsp st'.stackMem res.1 := by
  induction stmt with
  | nop =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef _ hv havoc env st hrun hpc _ _ _ hfm _
    simp only [checkSWStmtDefInit, Option.some.injEq] at hdef; subst hdef
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨_, _, rfl⟩
    exact ⟨0, 0, st, .zero st, Nat.le_refl _, Nat.le_refl _, hrun, hpc, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _, rfl, hfm⟩
  | setConst dst imm =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm _
    simp only [checkSWStmtDefInit, Option.some.injEq] at hdef; subst hdef
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hdst
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h1, h2⟩ := hasBytesAt_append.mp hb
      have d1 : decodeStoreWorldAt code pc = some (.base (.movabsRax imm), 10) := by
        unfold decodeStoreWorldAt; rw [h1]
        simp only [u64le, List.cons_append, List.nil_append, decodeStoreWorldBytes, decodeSW_RexW, leBytesToU64_u64le imm]
      have d2 := sw_decode_storeSlot h2 (by omega)
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc) (.movabsRax hrun d1)
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.storeSlot (st := { st with rax := imm, pc := st.pc + 10 }) hrun (by simpa [List.length_append] using d2) (by dsimp only; omega))
      refine ⟨2, 2, _, execStoreWorld_none_to_cost (.step s1 (.single s2)), Nat.le_refl _, Nat.le_refl _, hrun, by simp [hpc'],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, sw_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | copy dst src =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm _
    have ⟨hsrc_def, hdef_eq⟩ : src ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc; injection hdef with heq; exact ⟨List.contains_iff_mem.mp hc, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hdst, hsrc⟩
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h1, h2⟩ := hasBytesAt_append.mp hb
      have d1 := sw_decode_loadSlot h1 (by omega)
      have d2 := sw_decode_storeSlot h2 (by omega)
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc) (.loadSlot hrun d1 (by omega))
      rw [hfm src hsrc hsrc_def] at s1
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.storeSlot (st := { st with rax := env src, pc := st.pc + 8 }) hrun (by simpa [List.length_append] using d2) (by dsimp only; omega))
      refine ⟨2, 2, _, execStoreWorld_none_to_cost (.step s1 (.single s2)), Nat.le_refl _, Nat.le_refl _, hrun, by simp [hpc'],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, sw_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | binOp op dst lhs rhs =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm _
    have ⟨hlhs_def, hrhs_def, hdef_eq⟩ : lhs ∈ defInit ∧ rhs ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1, hc.2, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst, hlhs⟩, hrhs⟩
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot hrun (sw_decode_loadSlot h1 (by omega)) (by omega))
      rw [hfm lhs hlhs hlhs_def] at s1
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rax := env lhs, pc := st.pc + 8 }) hrun
          (by simpa using sw_decode_loadSlot h2 (by omega)) (by dsimp only; omega))
      rw [hfm rhs hrhs hrhs_def] at s2
      have hb3 : hasBytesAt code (st.pc + 8 + 8) (binOpCoreBytes op) := by simpa [Nat.add_assoc] using h3
      rcases sw_exec_binOpCore (linkEnv := fun _ => none) (havoc := havoc)
        (st := { st with rax := env lhs, rcx := env rhs, pc := st.pc + 8 + 8 }) hrun hb3 with ⟨fl', ex3⟩
      have d4 := sw_decode_storeSlot h4 (by omega)
      have hd4_pc : st.pc + ((loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs) ++ binOpCoreBytes op).length =
          st.pc + 8 + 8 + (binOpCoreBytes op).length := by
        simp [loadSlotBytes, u32le]; omega
      rw [hd4_pc] at d4
      have s4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.storeSlot (st := { st with rax := evalScalarBinOp op (env lhs) (env rhs), rcx := env rhs, flags := fl', pc := st.pc + 8 + 8 + (binOpCoreBytes op).length }) hrun
          d4 (by dsimp only; omega))
      have ex := execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable)
        (ExecStoreWorld.trans (.step s1 (.single s2)) (ExecStoreWorld.trans ex3 (.single s4)))
      refine ⟨2 + (binOpCoreSteps op + 1), 2 + (binOpCoreSteps op + 1), _, ex, Nat.le_refl _, Nat.le_refl _, hrun,
        by simp [hpc', List.length_append]; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, sw_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | load rc lw dst base idx =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1, hc.2, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst, hbase⟩, hidx⟩
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot hrun (sw_decode_loadSlot h1 (by omega)) (by omega))
      rw [hfm base hbase hbase_def] at s1
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun
          (by simpa using sw_decode_loadSlot h2 (by omega)) (by dsimp only; omega))
      rw [hfm idx hidx hidx_def] at s2
      have hb3 : hasBytesAt code (st.pc + 8 + 8) (loadCoreBytes lw) := by simpa [Nat.add_assoc] using h3
      have ex3 := sw_exec_loadCore (linkEnv := fun _ => none) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun hb3 hsafe.2
      have d4 := sw_decode_storeSlot h4 (by omega)
      have hd4_pc : st.pc + ((loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx) ++ loadCoreBytes lw).length =
          st.pc + 8 + 8 + (loadCoreBytes lw).length := by
        simp [loadSlotBytes, u32le]; omega
      rw [hd4_pc] at d4
      have s4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.storeSlot (st := { st with rax := readLoadWidth st.mem (env base + env idx) lw, rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 + (loadCoreBytes lw).length }) hrun
          d4 (by dsimp only; omega))
      have ex := execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable)
        (ExecStoreWorld.trans (.step s1 (.single s2)) (ExecStoreWorld.trans ex3 (.single s4)))
      refine ⟨4, 4, _, ex, Nat.le_refl _, Nat.le_refl _, hrun,
        by simp [hpc', List.length_append]; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, sw_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | loadBE rc lw dst base idx =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1, hc.2, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst, hbase⟩, hidx⟩
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot hrun (sw_decode_loadSlot h1 (by omega)) (by omega))
      rw [hfm base hbase hbase_def] at s1
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun
          (by simpa using sw_decode_loadSlot h2 (by omega)) (by dsimp only; omega))
      rw [hfm idx hidx hidx_def] at s2
      have hb3 : hasBytesAt code (st.pc + 8 + 8) (loadBECoreBytes lw) := by simpa [Nat.add_assoc] using h3
      have ex3 := sw_exec_loadBECore (linkEnv := fun _ => none) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun hb3 hsafe.2
      have d4 := sw_decode_storeSlot h4 (by omega)
      have hd4_pc : st.pc + ((loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx) ++ loadBECoreBytes lw).length =
          st.pc + 8 + 8 + (loadBECoreBytes lw).length := by
        simp [loadSlotBytes, u32le]; omega
      rw [hd4_pc] at d4
      have s4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.storeSlot (st := { st with rax := readLoadWidthBE st.mem (env base + env idx) lw, rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 + (loadBECoreBytes lw).length }) hrun
          d4 (by dsimp only; omega))
      have ex := execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable)
        (ExecStoreWorld.trans (.step s1 (.single s2)) (ExecStoreWorld.trans ex3 (.single s4)))
      refine ⟨2 + (loadBESteps lw - 3 + 1), 2 + (loadBESteps lw - 3 + 1), _, ex,
        by simp only [evalSWStmtStepBound]; cases lw <;> decide,
        by simp only [evalSWStmtInclusiveStepBound]; cases lw <;> decide, hrun,
        by simp [hpc', List.length_append]; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, sw_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | store rc sw base idx val =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hval_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ val ∈ defInit ∧ defInit' = defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1.1, hc.1.2, hc.2, heq.symm⟩
      · cases hdef
    cases hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hbase, hidx⟩, hval⟩
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot hrun (sw_decode_loadSlot h1 (by omega)) (by omega))
      rw [hfm base hbase hbase_def] at s1
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun
          (by simpa using sw_decode_loadSlot h2 (by omega)) (by dsimp only; omega))
      rw [hfm idx hidx hidx_def] at s2
      have s3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun
          (by simpa [Nat.add_assoc] using sw_decode_loadSlot h3 (by omega)) (by dsimp only; omega))
      rw [hfm val hval hval_def] at s3
      have hb4 : hasBytesAt code (st.pc + 8 + 8 + 8) (storeCoreBytes sw) := by
        simpa [List.length_append, Nat.add_assoc] using h4
      have ex4 := sw_exec_storeCore (linkEnv := fun _ => none) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, rax := env val, pc := st.pc + 8 + 8 + 8 }) hrun hb4 hsafe.2
      have ex := execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable)
        (ExecStoreWorld.trans (.step s1 (.step s2 (.single s3))) ex4)
      refine ⟨4, 4, _, ex, Nat.le_refl _, Nat.le_refl _, hrun,
        by simp [hpc']; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, hfm⟩
    · cases hv
  | storeBE rc sw base idx val =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hval_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ val ∈ defInit ∧ defInit' = defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1.1, hc.1.2, hc.2, heq.symm⟩
      · cases hdef
    cases hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hbase, hidx⟩, hval⟩
      rcases sw_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot hrun (sw_decode_loadSlot h1 (by omega)) (by omega))
      rw [hfm base hbase hbase_def] at s1
      have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun
          (by simpa using sw_decode_loadSlot h2 (by omega)) (by dsimp only; omega))
      rw [hfm idx hidx hidx_def] at s2
      have s3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun
          (by simpa [Nat.add_assoc] using sw_decode_loadSlot h3 (by omega)) (by dsimp only; omega))
      rw [hfm val hval hval_def] at s3
      have hb4 : hasBytesAt code (st.pc + 8 + 8 + 8) (storeBECoreBytes sw) := by
        simpa [List.length_append, Nat.add_assoc] using h4
      rcases sw_exec_storeBECore (linkEnv := fun _ => none) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, rax := env val, pc := st.pc + 8 + 8 + 8 }) hrun hb4 hsafe.2 with ⟨rax', ex4⟩
      have ex := execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable)
        (ExecStoreWorld.trans (.step s1 (.step s2 (.single s3))) ex4)
      have hsteps_le : 3 + (storeBESteps sw - 3) ≤ storeBESteps sw := by cases sw <;> decide
      refine ⟨3 + (storeBESteps sw - 3), 3 + (storeBESteps sw - 3), _, ex, hsteps_le, hsteps_le, hrun,
        by simp [hpc']; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, hfm⟩
    · cases hv
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨hargs_def, hdef_eq⟩ : (∀ s ∈ args, s ∈ defInit) ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        injection hdef with heq
        exact ⟨fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs), heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hda
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hda
      rcases hda with ⟨hdst, hargs_le⟩
      cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hv; cases hv
      | some e =>
        rw [hget] at hv; dsimp only at hv; split at hv
        · rename_i hmeta
          simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
          rcases hmeta with ⟨_, harity⟩
          cases ha : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [ha] at hv; cases hv
          | ok c1 r1 p1 =>
            rw [ha] at hv; dsimp only at hv; split at hv
            · rename_i hp1_lt
              rcases validateCallArgs_pc_cursor callArgRegs args cur c1 rest r1 pc p1 hm ha with ⟨hm1, _, _, _⟩
              rcases sw_cursorMatches_consumeAt hm1 hv with ⟨hb_cs, _, hpc', _⟩
              have ⟨hb_call, hb_st⟩ := hasBytesAt_append.mp hb_cs
              rcases sw_validateCallArgs_exec (linkEnv := fun _ => none) hbound defInit args cur c1 rest r1 pc p1 env st hm ha hargs_def hrun hpc halloc hfm with
                ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, exArgs⟩
              rcases hsafe with ⟨e', hget', hpre'⟩
              rw [hget] at hget'; injection hget' with heq; subst heq
              have hwf_e := linkTableWellFormed_entry hwf hget
              have hlink := mkLinkEnv_getElem hwf hget
              have ha_ok := e.contract.arity_ok a0 a1 a2 a3
                (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3)
                st.mem st.readable st.writable
                (fun h => ha0 (by omega)) (fun h => ha1 (by omega))
                (fun h => ha2 (by omega)) (fun h => ha3 (by omega))
              have hstep_ok := e.contract.calleeStepBound_arity_ok a0 a1 a2 a3
                (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3)
                st.mem
                (fun h => ha0 (by omega)) (fun h => ha1 (by omega))
                (fun h => ha2 (by omega)) (fun h => ha3 (by omega))
              have hpre : e.contract.precond a0 a1 a2 a3 st.mem st.readable st.writable := ha_ok.1.mpr hpre'
              let disp : Int := (e.targetOff : Int) - ((p1 + 5 : Nat) : Int)
              have hdisp_int : (BitVec.ofInt 32 disp).toInt = disp :=
                sw_ofInt32_toInt disp (by omega) (by omega)
              have htarget : (p1 + 5 : Int) + (BitVec.ofInt 32 disp).toInt = (e.targetOff : Int) := by
                rw [hdisp_int]; omega
              have hdec_call := sw_decode_callRel32 hb_call
              have hlim : st.stackDepth + 8 + e.contract.calleeStackBytes ≤ st.stackLimit := by
                simp only [swMaxCalleeCallStack, hget] at hstack; omega
              let stCall : CallLinkState := { st with rdi := a0, rsi := a1, rdx := a2, rcx := a3, pc := p1 }
              have sCall := StepStoreWorld.callRel32 (code := code) (linkEnv := mkLinkEnv linkTable) (havoc := havoc)
                (st := stCall) hrun hdec_call htarget hlink halign hlim hpre
              have hcostCall : stepSWCost code (mkLinkEnv linkTable) stCall =
                  1 + e.contract.calleeStepBound (evalArgAt env args 0) (evalArgAt env args 1)
                        (evalArgAt env args 2) (evalArgAt env args 3) st.mem := by
                have htarget' : (p1 + 5 : Int) + (BitVec.ofInt 32 ((e.targetOff : Int) - ((p1 + 5 : Nat) : Int))).toInt =
                    (e.targetOff : Int) := htarget
                have hnonneg : ¬ ((e.targetOff : Int) < 0) := by omega
                have htoNat : (e.targetOff : Int).toNat = e.targetOff := rfl
                simp only [stepSWCost, stCall, hdec_call, htarget', hnonneg, ↓reduceIte, htoNat, hlink, hstep_ok]
              have dSt := sw_decode_storeSlot hb_st (by omega)
              have sSt := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                (.storeSlot (st := { st with
                  rax := e.contract.specRet a0 a1 a2 a3 st.mem,
                  mem := e.contract.specMem a0 a1 a2 a3 st.mem,
                  rcx := (havoc st.callCount).rcx, rdx := (havoc st.callCount).rdx,
                  rsi := (havoc st.callCount).rsi, rdi := (havoc st.callCount).rdi,
                  r8 := (havoc st.callCount).r8, r9 := (havoc st.callCount).r9,
                  r10 := (havoc st.callCount).r10, r11 := (havoc st.callCount).r11,
                  flags := (havoc st.callCount).flags,
                  maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + e.contract.calleeStackBytes),
                  pc := p1 + 5, callCount := st.callCount + 1 })
                  hrun (by simpa [List.length_append] using dSt) (by dsimp only; omega))
              have ex := ExecStoreWorldCost.trans
                (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) exArgs)
                (.step sCall (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.single sSt)))
              simp only [evalStoreWorldStmt, evalSWStmtStepBound, evalSWStmtInclusiveStepBound, hget]
              refine ⟨args.length + 2, args.length + (stepSWCost code (mkLinkEnv linkTable) stCall + 1), _, ex,
                Nat.le_refl _, by rw [hcostCall]; omega, hrun,
                by simp [hpc'],
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                by simp [swMaxCalleeCallStack, hget, Nat.add_assoc],
                ha_ok.2.2, ?_⟩
              rw [ha_ok.2.1]
              exact sw_frameMatches_update hfm hdst hbound
            · cases hv
        · cases hv
    · cases hv
  | ifNz cond t e iht ihe =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨hcond_def, dT, dE, hdefT, hdefE, hdef_eq⟩ :
        cond ∈ defInit ∧ ∃ dT dE,
          checkSWStmtDefInit defInit t = some dT ∧
          checkSWStmtDefInit defInit e = some dE ∧
          defInit' = listInterNat dT dE := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        cases ht : checkSWStmtDefInit defInit t with
        | none => rw [ht] at hdef; cases hdef
        | some dT =>
          cases he : checkSWStmtDefInit defInit e with
          | none => rw [ht, he] at hdef; cases hdef
          | some dE =>
            rw [ht, he] at hdef; injection hdef with heq
            exact ⟨List.contains_iff_mem.mp hc, dT, dE, rfl, rfl, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      dsimp only at hv; split at hv
      · rename_i hlens
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlens
        rcases hlens with ⟨htLen_lt, heLen_lt⟩
        cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases sw_cursorMatches_consumeAt hm h1 with ⟨hb1, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable t c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rename_i hp2_eq
              have hp2_nat : p2 = p1 + swStmtByteLen t := eq_of_beq hp2_eq
              rcases validateStoreWorldStmt_pc_cursor t c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, _⟩
              cases h3 : consumeBytesAt _ c2 r2 p2 with
              | err => rw [h3] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h3] at hv; dsimp only at hv
                rcases sw_cursorMatches_consumeAt hm2 h3 with ⟨hb3, hm3, hp3, _⟩
                cases h4 : validateStoreWorldStmt numSlots linkTable e c3 r3 p3 with
                | err => rw [h4] at hv; cases hv
                | ok c4 r4 p4 =>
                  rw [h4] at hv; dsimp only at hv; split at hv
                  · rename_i hp4_eq
                    injection hv with hc hr hp; subst hc; subst hr; subst hp
                    have hp4_nat : p4 = p3 + swStmtByteLen e := eq_of_beq hp4_eq
                    -- Execute header: loadSlot .rax cond ; testRaxRax ; jeRel32 (thenLen + 5)
                    have ⟨hb1a, hb1bc⟩ := hasBytesAt_append.mp (show hasBytesAt code pc
                      (loadSlotBytes .rax cond ++ ([0x48, 0x85, 0xc0] ++ ([0x0f, 0x84] ++ i32le (swStmtByteLen t + 5 : Nat)))) from by simpa [List.append_assoc] using hb1)
                    have ⟨hb1b, hb1c⟩ := hasBytesAt_append.mp hb1bc
                    subst hpc
                    have s1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                      (.loadSlot hrun (sw_decode_loadSlot hb1a (by omega)) (by omega))
                    rw [hfm cond hcond hcond_def] at s1
                    have d2 : decodeStoreWorldAt code (st.pc + 8) = some (.base .testRaxRax, 3) := by
                      unfold decodeStoreWorldAt; rw [show st.pc + 8 = st.pc + (loadSlotBytes .rax cond).length from rfl, hb1b]; rfl
                    have s2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                      (.testRaxRax (st := { st with rax := env cond, pc := st.pc + 8 }) hrun d2)
                    have d3 := sw_decode_jeRel32 hb1c
                    have hp1_eq : p1 = st.pc + 17 := by simpa [List.length_append] using hp1
                    have hp3_eq : p3 = p2 + 5 := by simpa [List.length_append] using hp3
                    have hdispT : (BitVec.ofInt 32 ((swStmtByteLen t + 5 : Nat) : Int)).toInt = ((swStmtByteLen t + 5 : Nat) : Int) :=
                      sw_ofInt32_toInt _ (by omega) (by omega)
                    have hdispE : (BitVec.ofInt 32 ((swStmtByteLen e : Nat) : Int)).toInt = ((swStmtByteLen e : Nat) : Int) :=
                      sw_ofInt32_toInt _ (by omega) (by omega)
                    have hstkT : st.stackDepth + swMaxCalleeCallStack linkTable t ≤ st.stackLimit := by
                      have := sw_le_nat_max_left (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                      simp only [swMaxCalleeCallStack] at hstack; omega
                    have hstkE : st.stackDepth + swMaxCalleeCallStack linkTable e ≤ st.stackLimit := by
                      have := sw_le_nat_max_right (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                      simp only [swMaxCalleeCallStack] at hstack; omega
                    by_cases hnz : (env cond != 0#64) = true
                    · have hzf : (env cond == 0#64) = false := by cases hq : (env cond == 0#64) <;> simp_all [bne]
                      have s3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                        (.jeRel32 (st := { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := st.pc + 8 + 3 })
                          hrun (by simpa [List.length_append, Nat.add_assoc] using d3)
                          (nextPc := p1) (by simp [hzf, hp1_eq]; omega))
                      have hsafeT : SWStmtSafe linkTable st.readable st.writable t env { mem := st.mem } := by
                        simpa [SWStmtSafe, hnz] using hsafe
                      rcases iht defInit dT c1 c2 r1 r2 p1 p2 hdefT hm1 h2 havoc env
                          { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := p1 }
                          hrun rfl halign halloc hstkT hfm hsafeT with
                        ⟨stT, totT, postT, exT, hstepsT, htotT, hrunT, hpcT, hrspT, hrbxT, hrbpT, hr12T, hr13T, hr14T, hr15T,
                         hrsp0T, hdepT, halT, hlimT, hsavT, hradT, hwrtT, hretT, hmaxT, hmemT, hfmT⟩
                      have dJmp := sw_decode_jmpRel32 hb3
                      have sJmp := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                        (.jmpRel32 (st := postT) hrunT (by rw [hpcT]; exact dJmp)
                          (nextPc := p4) (by rw [hpcT, hdispE, hp4_nat, hp3_eq]; omega))
                      have ex := ExecStoreWorldCost.trans
                        (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.step s1 (.step s2 (.single s3))))
                        (ExecStoreWorldCost.trans exT (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.single sJmp)))
                      simp only [evalStoreWorldStmt, evalSWStmtStepBound, evalSWStmtInclusiveStepBound, hnz, ↓reduceIte]
                      refine ⟨3 + (stT + 1), 3 + (totT + 1), _, ex, ?_, ?_, hrunT, rfl, hrspT, hrbxT, hrbpT,
                        hr12T, hr13T, hr14T, hr15T, hrsp0T, hdepT, halT, hlimT, hsavT, hradT, hwrtT, hretT,
                        ?_, hmemT, sw_frameMatches_mono (fun s hs => (mem_listInterNat.mp hs).1) hfmT⟩
                      · dsimp only at hstepsT; omega
                      · dsimp only at htotT; omega
                      · have h1 := sw_le_nat_max_left (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                        have h2 := sw_le_nat_max_left st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        have h3 := sw_le_nat_max_right st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        simp only [swMaxCalleeCallStack]; dsimp only at hmaxT
                        exact Nat.le_trans hmaxT (sw_nat_max_le h2 (by omega))
                    · have hnzF : (env cond != 0#64) = false := Bool.eq_false_iff.mpr hnz
                      have hzf : (env cond == 0#64) = true := by cases hq : (env cond == 0#64) <;> simp_all [bne]
                      have s3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                        (.jeRel32 (st := { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := st.pc + 8 + 3 })
                          hrun (by simpa [List.length_append, Nat.add_assoc] using d3)
                          (nextPc := p3) (by dsimp only; simp only [hzf, ↓reduceIte]; rw [show (↑(swStmtByteLen t) + 5 : Int) = ((swStmtByteLen t + 5 : Nat) : Int) by omega, hdispT]; omega))
                      have hsafeE : SWStmtSafe linkTable st.readable st.writable e env { mem := st.mem } := by
                        simpa [SWStmtSafe, hnzF] using hsafe
                      rcases ihe defInit dE c3 c4 r3 r4 p3 p4 hdefE hm3 h4 havoc env
                          { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := p3 }
                          hrun rfl halign halloc hstkE hfm hsafeE with
                        ⟨stE, totE, postE, exE, hstepsE, htotE, hrunE, hpcE, hrspE, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E,
                         hrsp0E, hdepE, halE, hlimE, hsavE, hradE, hwrtE, hretE, hmaxE, hmemE, hfmE⟩
                      have ex := ExecStoreWorldCost.trans
                        (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.step s1 (.step s2 (.single s3)))) exE
                      simp only [evalStoreWorldStmt, evalSWStmtStepBound, evalSWStmtInclusiveStepBound, hnzF, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨3 + stE, 3 + totE, _, ex, ?_, ?_, hrunE, hpcE, hrspE, hrbxE, hrbpE,
                        hr12E, hr13E, hr14E, hr15E, hrsp0E, hdepE, halE, hlimE, hsavE, hradE, hwrtE, hretE,
                        ?_, hmemE, sw_frameMatches_mono (fun s hs => (mem_listInterNat.mp hs).2) hfmE⟩
                      · dsimp only at hstepsE; omega
                      · dsimp only at htotE; omega
                      · have h1 := sw_le_nat_max_right (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                        have h2 := sw_le_nat_max_left st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        have h3 := sw_le_nat_max_right st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        simp only [swMaxCalleeCallStack]; dsimp only at hmaxE
                        exact Nat.le_trans hmaxE (sw_nat_max_le h2 (by omega))
                  · cases hv
            · cases hv
      · cases hv
    · cases hv
  | forLoop countSlot iterSlot body ihb =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨hcnt_def, dBody, hdefBody, hdef_eq⟩ :
        countSlot ∈ defInit ∧ ∃ dBody,
          checkSWStmtDefInit (addUniqueNat iterSlot defInit) body = some dBody ∧
          defInit' = defInit := by
      simp only [checkSWStmtDefInit] at hdef
      split at hdef
      · rename_i hc
        cases hb : checkSWStmtDefInit (addUniqueNat iterSlot defInit) body with
        | none => rw [hb] at hdef; cases hdef
        | some dB =>
          rw [hb] at hdef; injection hdef with heq
          exact ⟨List.contains_iff_mem.mp hc, dB, rfl, heq.symm⟩
      · cases hdef
    cases hdef_eq
    have hiter_in : iterSlot ∈ addUniqueNat iterSlot defInit := mem_addUniqueNat.mpr (Or.inl rfl)
    have hcnt_in : countSlot ∈ addUniqueNat iterSlot defInit := mem_addUniqueNat.mpr (Or.inr hcnt_def)
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hmeta
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hmeta
      rcases hmeta with ⟨⟨⟨⟨hcnt, hiter⟩, hne_ci⟩, hnw_cnt⟩, hnw_iter⟩
      dsimp only at hv; split at hv
      · rename_i hblen_lt
        cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases sw_cursorMatches_consumeAt hm h1 with ⟨hb1, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable body c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rename_i hp2_eq
              have hp2_nat : p2 = p1 + swStmtByteLen body := eq_of_beq hp2_eq
              rcases validateStoreWorldStmt_pc_cursor body c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, _⟩
              rcases sw_cursorMatches_consumeAt hm2 hv with ⟨hb3, _, hp3, _⟩
              -- Split header & latch bytes
              have ⟨h_xor, h_hdr1⟩ := hasBytesAt_append.mp (show hasBytesAt code pc
                ([0x31, 0xc0] ++ (storeSlotBytes .rax iterSlot ++ (loadSlotBytes .rax iterSlot ++
                  (loadSlotBytes .rcx countSlot ++ ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x83] ++ i32le (swStmtByteLen body + 24 : Nat))))))) from by simpa [List.append_assoc] using hb1)
              have ⟨h_st0, h_hdr2⟩ := hasBytesAt_append.mp h_hdr1
              have ⟨h_ldi, h_hdr3⟩ := hasBytesAt_append.mp h_hdr2
              have ⟨h_ldc, h_hdr4⟩ := hasBytesAt_append.mp h_hdr3
              have ⟨h_cmp, h_jae⟩ := hasBytesAt_append.mp h_hdr4
              have ⟨h_l1, h_lat1⟩ := hasBytesAt_append.mp (show hasBytesAt code p2
                (loadSlotBytes .rax iterSlot ++ ([0x48, 0xff, 0xc0] ++ (storeSlotBytes .rax iterSlot ++
                  ([0xe9] ++ i32le (-((swStmtByteLen body + 49 : Nat) : Int)))))) from by simpa [List.append_assoc] using hb3)
              have ⟨h_inc, h_lat2⟩ := hasBytesAt_append.mp h_lat1
              have ⟨h_l2, h_jmp⟩ := hasBytesAt_append.mp h_lat2
              have hp1_eq : p1 = pc + 35 := by simpa [List.length_append] using hp1
              have hp3_eq : pc' = p2 + 24 := by simpa [List.length_append] using hp3
              have hdispExit : (BitVec.ofInt 32 ((swStmtByteLen body + 24 : Nat) : Int)).toInt = ((swStmtByteLen body + 24 : Nat) : Int) :=
                sw_ofInt32_toInt _ (by omega) (by omega)
              have hdispBack : (BitVec.ofInt 32 (-((swStmtByteLen body + 49 : Nat) : Int))).toInt = -((swStmtByteLen body + 49 : Nat) : Int) :=
                sw_ofInt32_toInt _ (by omega) (by omega)
              -- Inductive loop execution lemma over remaining iterations `k`
              let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
                let (e1, w1) := evalStoreWorldStmt linkTable body e w0
                (updateSlot e1 iterSlot (i + 1#64), w1)
              let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
                SWStmtSafe linkTable st.readable st.writable body e w0
              have hloop : ∀ (k base : Nat) (eCur : SlotEnv) (sCur : CallLinkState),
                  base + k = (env countSlot).toNat →
                  (env countSlot).toNat < 2 ^ 62 →
                  eCur countSlot = env countSlot →
                  eCur iterSlot = BitVec.ofNat 64 base →
                  sCur.halted = false →
                  sCur.pc = pc + 10 →
                  sCur.rsp = st.rsp →
                  sCur.rbx = st.rbx → sCur.rbp = st.rbp →
                  sCur.r12 = st.r12 → sCur.r13 = st.r13 → sCur.r14 = st.r14 → sCur.r15 = st.r15 →
                  sCur.rsp0 = st.rsp0 → sCur.stackDepth = st.stackDepth →
                  sCur.stackAlloc = st.stackAlloc → sCur.stackLimit = st.stackLimit →
                  sCur.savedRbx = st.savedRbx → sCur.readable = st.readable →
                  sCur.writable = st.writable → sCur.retPc = st.retPc →
                  sCur.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable body) →
                  FrameMatches numSlots (addUniqueNat iterSlot defInit) sCur.rsp sCur.stackMem eCur →
                  SWForIterSafe stepEval stepSafe base k eCur { mem := sCur.mem } →
                  let resL := evalSWForIter stepEval base k eCur { mem := sCur.mem }
                  ∃ (steps totalSteps : Nat) (sFin : CallLinkState),
                    ExecStoreWorldCost code (mkLinkEnv linkTable) havoc steps totalSteps sCur sFin ∧
                    steps ≤ evalSWForStepBound linkTable iterSlot body (evalSWStmtStepBound linkTable body) base k eCur { mem := sCur.mem } ∧
                    totalSteps ≤ evalSWForStepBound linkTable iterSlot body (evalSWStmtInclusiveStepBound linkTable body) base k eCur { mem := sCur.mem } ∧
                    sFin.halted = false ∧ sFin.pc = pc' ∧
                    sFin.rsp = st.rsp ∧
                    sFin.rbx = st.rbx ∧ sFin.rbp = st.rbp ∧
                    sFin.r12 = st.r12 ∧ sFin.r13 = st.r13 ∧ sFin.r14 = st.r14 ∧ sFin.r15 = st.r15 ∧
                    sFin.rsp0 = st.rsp0 ∧ sFin.stackDepth = st.stackDepth ∧
                    sFin.stackAlloc = st.stackAlloc ∧ sFin.stackLimit = st.stackLimit ∧
                    sFin.savedRbx = st.savedRbx ∧ sFin.readable = st.readable ∧
                    sFin.writable = st.writable ∧ sFin.retPc = st.retPc ∧
                    sFin.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable body) ∧
                    sFin.mem = resL.2.mem ∧
                    FrameMatches numSlots defInit sFin.rsp sFin.stackMem resL.1 := by
                intro k
                induction k with
                | zero =>
                  intro base eCur sCur hbk hlt hcntEq hiterEq hrunC hpcC hrspC hrbxC hrbpC
                    hr12C hr13C hr14C hr15C hrsp0C hdepC halC hlimC hsavC hradC hwrtC hretC hmaxC hfmC _
                  have hldi := sw_decode_loadSlot h_ldi (by omega)
                  have hldc := sw_decode_loadSlot h_ldc (by omega)
                  have hcmp : decodeStoreWorldAt code (pc + 10 + 8 + 8) = some (.base .cmpRaxRcx, 3) := by
                    unfold decodeStoreWorldAt
                    have h_cmp' : hasBytesAt code (pc + 10 + 8 + 8) [0x48, 0x39, 0xc8] := by simpa [List.length_append, Nat.add_assoc] using h_cmp
                    rw [h_cmp']; rfl
                  have hjae := sw_decode_jaeRel32 h_jae
                  have sc1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.loadSlot (st := sCur) hrunC (by rw [hpcC]; simpa [List.length_append, Nat.add_assoc] using hldi) (by omega))
                  rw [hfmC iterSlot hiter hiter_in, hiterEq] at sc1
                  have sc2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.loadSlot (st := { sCur with rax := BitVec.ofNat 64 base, pc := pc + 10 + 8 }) hrunC
                      (by simpa [List.length_append, Nat.add_assoc] using hldc) (by dsimp only; omega))
                  rw [hfmC countSlot hcnt hcnt_in, hcntEq] at sc2
                  have sc3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.cmpRaxRcx (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, pc := pc + 10 + 8 + 8 }) hrunC hcmp)
                  have hcfF : (cmpFlags64 (BitVec.ofNat 64 base) (env countSlot)).cf = false := by
                    simp only [cmpFlags64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
                    exact decide_eq_false (by omega)
                  have sc4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.jaeRel32 (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, flags := cmpFlags64 (BitVec.ofNat 64 base) (env countSlot), pc := pc + 10 + 8 + 8 + 3 }) hrunC
                      (by simpa [List.length_append, Nat.add_assoc] using hjae)
                      (nextPc := pc') (by dsimp only; simp only [hcfF, Bool.not_false, ↓reduceIte]; rw [show (↑(swStmtByteLen body) + 24 : Int) = ((swStmtByteLen body + 24 : Nat) : Int) by omega, hdispExit]; omega))
                  rw [hpcC] at sc1
                  exact ⟨4, 4, _, execStoreWorld_none_to_cost (.step sc1 (.step sc2 (.step sc3 (.single sc4)))),
                    Nat.le_refl _, Nat.le_refl _,
                    hrunC, rfl, hrspC, hrbxC, hrbpC, hr12C, hr13C, hr14C, hr15C, hrsp0C, hdepC,
                    halC, hlimC, hsavC, hradC, hwrtC, hretC, hmaxC, rfl,
                    sw_frameMatches_mono (fun s hs => mem_addUniqueNat.mpr (Or.inr hs)) hfmC⟩
                | succ k' ihk =>
                  intro base eCur sCur hbk hlt hcntEq hiterEq hrunC hpcC hrspC hrbxC hrbpC
                    hr12C hr13C hr14C hr15C hrsp0C hdepC halC hlimC hsavC hradC hwrtC hretC hmaxC hfmC hsafeL
                  rcases hsafeL with ⟨hsBody, hsRest⟩
                  have hldi := sw_decode_loadSlot h_ldi (by omega)
                  have hldc := sw_decode_loadSlot h_ldc (by omega)
                  have hcmp : decodeStoreWorldAt code (pc + 10 + 8 + 8) = some (.base .cmpRaxRcx, 3) := by
                    unfold decodeStoreWorldAt
                    have h_cmp' : hasBytesAt code (pc + 10 + 8 + 8) [0x48, 0x39, 0xc8] := by simpa [List.length_append, Nat.add_assoc] using h_cmp
                    rw [h_cmp']; rfl
                  have hjae := sw_decode_jaeRel32 h_jae
                  have sc1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.loadSlot (st := sCur) hrunC (by rw [hpcC]; simpa [List.length_append, Nat.add_assoc] using hldi) (by omega))
                  rw [hfmC iterSlot hiter hiter_in, hiterEq] at sc1
                  have sc2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.loadSlot (st := { sCur with rax := BitVec.ofNat 64 base, pc := pc + 10 + 8 }) hrunC
                      (by simpa [List.length_append, Nat.add_assoc] using hldc) (by dsimp only; omega))
                  rw [hfmC countSlot hcnt hcnt_in, hcntEq] at sc2
                  have sc3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.cmpRaxRcx (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, pc := pc + 10 + 8 + 8 }) hrunC hcmp)
                  have hcfT : (cmpFlags64 (BitVec.ofNat 64 base) (env countSlot)).cf = true := by
                    simp only [cmpFlags64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
                    exact decide_eq_true (by omega)
                  have sc4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.jaeRel32 (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, flags := cmpFlags64 (BitVec.ofNat 64 base) (env countSlot), pc := pc + 10 + 8 + 8 + 3 }) hrunC
                      (by simpa [List.length_append, Nat.add_assoc] using hjae)
                      (nextPc := p1) (by simp only [hcfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega))
                  rw [hpcC] at sc1
                  have hstkB : sCur.stackDepth + swMaxCalleeCallStack linkTable body ≤ sCur.stackLimit := by
                    rw [hdepC, hlimC]; simpa [swMaxCalleeCallStack] using hstack
                  have hsafeB' : SWStmtSafe linkTable sCur.readable sCur.writable body eCur { mem := sCur.mem } := by
                    rw [hradC, hwrtC]; exact hsBody
                  rcases ihb (addUniqueNat iterSlot defInit) dBody c1 c2 r1 r2 p1 p2 hdefBody hm1 h2 havoc eCur
                      { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, flags := cmpFlags64 (BitVec.ofNat 64 base) (env countSlot), pc := p1 }
                      hrunC rfl (by rw [hrspC]; exact halign)
                    (by rw [halC]; exact halloc) hstkB hfmC hsafeB' with
                    ⟨stB, totB, postB, exB, hstepsB, htotB, hrunB, hpcB, hrspB, hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B,
                     hrsp0B, hdepB, halB, hlimB, hsavB, hradB, hwrtB, hretB, hmaxB, hmemB, hfmB⟩
                  -- Execute latch: loadSlot .rax iterSlot ; incRax ; storeSlot .rax iterSlot ; jmpRel32 backDisp
                  have hl1 := sw_decode_loadSlot h_l1 (by omega)
                  have hinc : decodeStoreWorldAt code (p2 + 8) = some (.base .incRax, 3) := by
                    unfold decodeStoreWorldAt; rw [show p2 + 8 = p2 + (loadSlotBytes .rax iterSlot).length from rfl, h_inc]; rfl
                  have hl2 := sw_decode_storeSlot h_l2 (by omega)
                  have hjmp := sw_decode_jmpRel32 h_jmp
                  have hiterPres : (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).1 iterSlot = BitVec.ofNat 64 base := by
                    rw [evalStoreWorldStmt_preserves_unwritten linkTable body iterSlot hnw_iter eCur _, hiterEq]
                  have hcntPres : (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).1 countSlot = env countSlot := by
                    rw [evalStoreWorldStmt_preserves_unwritten linkTable body countSlot hnw_cnt eCur _, hcntEq]
                  have halPB : 8 * iterSlot + 8 ≤ postB.stackAlloc := by rw [halB, halC]; omega
                  have sl1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.loadSlot (st := postB) hrunB (by rw [hpcB]; exact hl1) halPB)
                  rw [hfmB iterSlot hiter (checkSWStmtDefInit_mono hdefBody iterSlot hiter_in), hiterPres] at sl1
                  let sL1 : CallLinkState := { postB with rax := BitVec.ofNat 64 base, pc := postB.pc + 8 }
                  have sl2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.incRax (st := sL1) hrunB (by dsimp only [sL1]; rw [hpcB]; exact hinc))
                  let sL2 : CallLinkState := { sL1 with rax := BitVec.ofNat 64 base + 1#64, pc := sL1.pc + 3 }
                  have sl3 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.storeSlot (st := sL2) hrunB (by dsimp only [sL2, sL1]; rw [hpcB]; simpa [List.length_append, Nat.add_assoc] using hl2) halPB)
                  let sL3 : CallLinkState := { sL2 with stackMem := writeU64 postB.stackMem (postB.rsp + BitVec.ofNat 64 (8 * iterSlot)) (BitVec.ofNat 64 base + 1#64), pc := sL2.pc + 8 }
                  have sl4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                    (.jmpRel32 (st := sL3) hrunB (by dsimp only [sL3, sL2, sL1]; rw [hpcB]; simpa [List.length_append, Nat.add_assoc] using hjmp)
                      (nextPc := pc + 10) (by dsimp only [sL3, sL2, sL1]; rw [hpcB, show (-(↑(swStmtByteLen body) + 49) : Int) = -((swStmtByteLen body + 49 : Nat) : Int) by omega, hdispBack, hp2_nat, hp1_eq]; omega))
                  let sL4 : CallLinkState := { sL3 with pc := pc + 10 }
                  let eNext := updateSlot (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).1 iterSlot (BitVec.ofNat 64 base + 1#64)
                  have hfmNext : FrameMatches numSlots (addUniqueNat iterSlot defInit) sL4.rsp sL4.stackMem eNext :=
                    sw_frameMatches_mono
                      (fun s hs => mem_addUniqueNat.mpr (Or.inr (checkSWStmtDefInit_mono hdefBody s hs)))
                      (sw_frameMatches_update hfmB hiter hbound)
                  have hiterNext : eNext iterSlot = BitVec.ofNat 64 (base + 1) := by
                    simp [eNext, updateSlot, BitVec.ofNat_add]
                  have hcntNext : eNext countSlot = env countSlot := by
                    simp [eNext, updateSlot, beq_false_of_ne hne_ci, hcntPres]
                  have hmaxNext : sL4.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable body) := by
                    dsimp only [sL4, sL3, sL2, sL1]
                    rw [hdepC] at hmaxB
                    exact Nat.le_trans hmaxB (sw_nat_max_le hmaxC (sw_le_nat_max_right _ _))
                  have hsafeRest' : SWForIterSafe stepEval stepSafe (base + 1) k' eNext { mem := sL4.mem } := by
                    simpa [sL4, sL3, sL2, sL1, stepEval, hmemB, eNext] using hsRest
                  rcases ihk (base + 1) eNext sL4 (by omega) hlt hcntNext hiterNext hrunB rfl
                    (hrspB.trans hrspC) (hrbxB.trans hrbxC) (hrbpB.trans hrbpC)
                    (hr12B.trans hr12C) (hr13B.trans hr13C) (hr14B.trans hr14C) (hr15B.trans hr15C)
                    (hrsp0B.trans hrsp0C) (hdepB.trans hdepC) (halB.trans halC) (hlimB.trans hlimC)
                    (hsavB.trans hsavC) (hradB.trans hradC) (hwrtB.trans hwrtC) (hretB.trans hretC)
                    hmaxNext hfmNext hsafeRest' with
                    ⟨stRest, totRest, sFin, exRest, hstepsRest, htotRest, hrunF, hpcF, hrspF, hrbxF, hrbpF,
                     hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                     hmaxF, hmemF, hfmF⟩
                  have exAll := ExecStoreWorldCost.trans
                    (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.step sc1 (.step sc2 (.step sc3 (.single sc4)))))
                    (ExecStoreWorldCost.trans exB
                      (ExecStoreWorldCost.trans
                        (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.step sl1 (.step sl2 (.step sl3 (.single sl4)))))
                        exRest))
                  have hweq : ({ mem := sL4.mem } : World) = (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).2 := by
                    dsimp only [sL4, sL3, sL2, sL1]
                    cases h : (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).2
                    simp only [h] at hmemB; simp [hmemB]
                  simp only [evalSWForIter, evalSWForStepBound, stepEval]
                  refine ⟨4 + (stB + (4 + stRest)), 4 + (totB + (4 + totRest)), sFin, exAll, ?_, ?_, hrunF, hpcF, hrspF, hrbxF, hrbpF,
                    hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                    hmaxF, ?_, ?_⟩
                  · dsimp only at hstepsB; dsimp only [eNext] at hstepsRest; rw [hweq] at hstepsRest; omega
                  · dsimp only at htotB; dsimp only [eNext] at htotRest; rw [hweq] at htotRest; omega
                  · rw [hweq] at hmemF; simpa [stepEval, eNext] using hmemF
                  · rw [hweq] at hfmF; simpa [stepEval, eNext] using hfmF
              -- Execute 2-instruction init: xorEaxEax ; storeSlot .rax iterSlot
              subst hpc
              have dxor : decodeStoreWorldAt code st.pc = some (.base .xorEaxEax, 2) := by
                unfold decodeStoreWorldAt; rw [h_xor]; rfl
              have dst0 := sw_decode_storeSlot h_st0 (by omega)
              have si1 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc) (.xorEaxEax hrun dxor)
              have si2 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
                (.storeSlot (st := { st with rax := 0#64, pc := st.pc + 2 }) hrun (by simpa using dst0) (by dsimp only; omega))
              rcases hsafe with ⟨hcnt_lt, hiterSafe⟩
              have hfm0 := sw_frameMatches_update hfm hiter hbound (v := 0#64)
              rcases hloop (env countSlot).toNat 0 (updateSlot env iterSlot 0#64)
                { st with rax := 0#64, stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * iterSlot)) 0#64, pc := st.pc + 2 + 8 }
                (by omega) hcnt_lt
                (by simp [updateSlot, beq_false_of_ne hne_ci]) (by simp [updateSlot])
                hrun rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                (Nat.le_max_left _ _) hfm0 hiterSafe with
                ⟨stL, totL, sFin, exL, hstepsL, htotL, hrunF, hpcF, hrspF, hrbxF, hrbpF,
                 hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                 hmaxF, hmemF, hfmF⟩
              exact ⟨2 + stL, 2 + totL, sFin,
                ExecStoreWorldCost.trans (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.step si1 (.single si2))) exL,
                by simp only [evalSWStmtStepBound]; dsimp only at hstepsL; omega,
                by simp only [evalSWStmtInclusiveStepBound]; dsimp only at htotL; omega,
                hrunF, hpcF, hrspF, hrbxF, hrbpF,
                hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                by simpa [swMaxCalleeCallStack] using hmaxF, hmemF, hfmF⟩
            · cases hv
      · cases hv
    · cases hv
  | pair s1 s2 ih1 ih2 =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨d1, hdef1, hdef2⟩ : ∃ d1, checkSWStmtDefInit defInit s1 = some d1 ∧ checkSWStmtDefInit d1 s2 = some defInit' := by
      simp only [checkSWStmtDefInit] at hdef
      cases h1 : checkSWStmtDefInit defInit s1 with
      | none => rw [h1] at hdef; cases hdef
      | some d1 => rw [h1] at hdef; exact ⟨d1, rfl, hdef⟩
    unfold validateStoreWorldStmt at hv
    cases h1 : validateStoreWorldStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at hv; cases hv
    | ok c1 r1 p1 =>
      rw [h1] at hv
      rcases validateStoreWorldStmt_pc_cursor s1 cur c1 rest r1 pc p1 hm h1 with ⟨hm1, _⟩
      rcases hsafe with ⟨hs1, hs2⟩
      have hstk1 : st.stackDepth + swMaxCalleeCallStack linkTable s1 ≤ st.stackLimit := by
        have := sw_le_nat_max_left (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        simp only [swMaxCalleeCallStack] at hstack; omega
      rcases ih1 defInit d1 cur c1 rest r1 pc p1 hdef1 hm h1 havoc env st hrun hpc halign halloc hstk1 hfm hs1 with
        ⟨st1, tot1, post1, ex1, hsteps1, htot1, hrun1, hpc1, hrsp1, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1,
         hrsp0_1, hdep1, hal1, hlim1, hsav1, hrad1, hwrt1, hret1, hmax1, hmem1, hfm1⟩
      have hstk2 : post1.stackDepth + swMaxCalleeCallStack linkTable s2 ≤ post1.stackLimit := by
        have := sw_le_nat_max_right (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        rw [hdep1, hlim1]; simp only [swMaxCalleeCallStack] at hstack; omega
      have hs2' : SWStmtSafe linkTable post1.readable post1.writable s2
          (evalStoreWorldStmt linkTable s1 env { mem := st.mem }).1 { mem := post1.mem } := by
        rw [hrad1, hwrt1, hmem1]; exact hs2
      rcases ih2 d1 defInit' c1 cur' r1 rest' p1 pc' hdef2 hm1 hv havoc _ post1 hrun1 hpc1
        (by rw [hrsp1]; exact halign) (by rw [hal1]; exact halloc) hstk2 hfm1 hs2' with
        ⟨st2, tot2, post2, ex2, hsteps2, htot2, hrun2, hpc2, hrsp2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2,
         hrsp0_2, hdep2, hal2, hlim2, hsav2, hrad2, hwrt2, hret2, hmax2, hmem2, hfm2⟩
      have hweq : ({ mem := post1.mem } : World) = (evalStoreWorldStmt linkTable s1 env { mem := st.mem }).2 := by
        cases h : (evalStoreWorldStmt linkTable s1 env { mem := st.mem }).2; simp only [h] at hmem1; simp [hmem1]
      simp only [evalStoreWorldStmt, evalSWStmtStepBound, evalSWStmtInclusiveStepBound]
      refine ⟨st1 + st2, tot1 + tot2, post2, ExecStoreWorldCost.trans ex1 ex2, ?_, ?_, hrun2, hpc2,
        hrsp2.trans hrsp1, hrbx2.trans hrbx1, hrbp2.trans hrbp1,
        hr12_2.trans hr12_1, hr13_2.trans hr13_1, hr14_2.trans hr14_1, hr15_2.trans hr15_1,
        hrsp0_2.trans hrsp0_1, hdep2.trans hdep1, hal2.trans hal1, hlim2.trans hlim1,
        hsav2.trans hsav1, hrad2.trans hrad1, hwrt2.trans hwrt1, hret2.trans hret1,
        ?_, ?_, ?_⟩
      · rw [hweq] at hsteps2; omega
      · rw [hweq] at htot2; omega
      · have hml := sw_le_nat_max_left (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        have hmr := sw_le_nat_max_right (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        have hM1 := sw_le_nat_max_left st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2))
        have hM2 := sw_le_nat_max_right st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2))
        rw [hdep1] at hmax2; simp only [swMaxCalleeCallStack]
        exact Nat.le_trans hmax2 (sw_nat_max_le (Nat.le_trans hmax1 (sw_nat_max_le hM1 (by omega))) (by omega))
      · simpa [hmem1] using hmem2
      · simpa [hmem1] using hfm2

private theorem sw_rsp_aligned_after_prologue (rsp0 : BitVec 64) (frameBytes : Nat)
    (halign : rsp0.toNat % 16 = 8) (hfr : frameBytes % 16 = 0) :
    (rsp0 - 8#64 - BitVec.ofNat 64 frameBytes).toNat % 16 = 0 := by
  have h1 := BitVec.toNat_sub rsp0 8#64
  have h2 := BitVec.toNat_sub (rsp0 - 8#64) (BitVec.ofNat 64 frameBytes)
  have h3 := BitVec.toNat_ofNat frameBytes 64
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
  omega

private theorem sw_exec_prologue {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {frameBytes numSlots stackLimit : Nat}
    {init : MemAbiInitState} {writable : List MemRange} {stackMem0 : Mem}
    (hbPro : hasBytesAt code 0 (prologueBytes frameBytes))
    (h4slots : 4 ≤ numSlots) (h8slots : 8 * numSlots ≤ frameBytes)
    (hfr_lt : frameBytes < 2 ^ 31) (hlimF : 8 + frameBytes ≤ stackLimit) :
    ∃ s6 : CallLinkState,
      ExecStoreWorld code linkEnv havoc 6 (initCallLinkState init writable stackLimit stackMem0) s6 ∧
      s6.halted = false ∧ s6.pc = 40 ∧
      s6.rsp = init.rsp0 - 8#64 - BitVec.ofNat 64 frameBytes ∧
      s6.rbx = init.rbx0 ∧ s6.rbp = init.rbp0 ∧
      s6.r12 = init.r12_0 ∧ s6.r13 = init.r13_0 ∧ s6.r14 = init.r14_0 ∧ s6.r15 = init.r15_0 ∧
      s6.rsp0 = init.rsp0 ∧ s6.stackDepth = 8 + frameBytes ∧
      s6.stackAlloc = frameBytes ∧ s6.stackLimit = stackLimit ∧
      s6.maxStackUsed = 8 + frameBytes ∧ s6.savedRbx = [init.rbx0] ∧
      s6.readable = init.readable ∧ s6.writable = writable ∧
      s6.retPc = init.retAddr ∧ s6.mem = init.mem0 ∧
      FrameMatches numSlots [0, 1, 2, 3] s6.rsp s6.stackMem (initSlotEnv init.rdi init.rsi init.rdx init.rcx) := by
  have ⟨h_push, h_p1⟩ := hasBytesAt_append.mp (show hasBytesAt code 0
    ([0x53] ++ (([0x48, 0x81, 0xec] ++ u32le frameBytes) ++
      (storeSlotBytes .rdi 0 ++ (storeSlotBytes .rsi 1 ++ (storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)))))
    from by simpa [prologueBytes, List.append_assoc] using hbPro)
  have ⟨h_sub, h_p2⟩ := hasBytesAt_append.mp h_p1
  have ⟨h_s0, h_p3⟩ := hasBytesAt_append.mp h_p2
  have ⟨h_s1, h_p4⟩ := hasBytesAt_append.mp h_p3
  have ⟨h_s2, h_s3⟩ := hasBytesAt_append.mp h_p4
  have h_sub' : hasBytesAt code 1 ([0x48, 0x81, 0xec] ++ u32le frameBytes) := by simpa using h_sub
  have dPush : decodeStoreWorldAt code 0 = some (.base .pushRbx, 1) := by unfold decodeStoreWorldAt; rw [h_push]; rfl
  have dSub : decodeStoreWorldAt code 1 = some (.base (.subRspImm32 frameBytes), 7) := by
    unfold decodeStoreWorldAt; rw [h_sub']
    have hle := leBytesToU32_u32le frameBytes (by omega)
    have hmod : (BitVec.ofNat 32 frameBytes).toNat = frameBytes := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : frameBytes < 2 ^ 32)]
    simp only [u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, decodeSW_RexW, decodeSW_RexW81, hle, hmod]
  have hd_s0 : decodeStoreWorldAt code 8 = some (.base (.storeSlot .rdi 0), 8) := by
    simpa [List.length_append] using sw_decode_storeSlot h_s0 (by omega)
  have hd_s1 : decodeStoreWorldAt code 16 = some (.base (.storeSlot .rsi 8), 8) := by
    simpa [List.length_append] using sw_decode_storeSlot h_s1 (by omega)
  have hd_s2 : decodeStoreWorldAt code 24 = some (.base (.storeSlot .rdx 16), 8) := by
    simpa [List.length_append] using sw_decode_storeSlot h_s2 (by omega)
  have hd_s3 : decodeStoreWorldAt code 32 = some (.base (.storeSlot .rcx 24), 8) := by
    simpa [List.length_append] using sw_decode_storeSlot h_s3 (by omega)
  let s0 := initCallLinkState init writable stackLimit stackMem0
  let rsp2 := init.rsp0 - 8#64 - BitVec.ofNat 64 frameBytes
  let sm1 := writeU64 stackMem0 (rsp2 + BitVec.ofNat 64 0) init.rdi
  let sm2 := writeU64 sm1 (rsp2 + BitVec.ofNat 64 8) init.rsi
  let sm3 := writeU64 sm2 (rsp2 + BitVec.ofNat 64 16) init.rdx
  let sm4 := writeU64 sm3 (rsp2 + BitVec.ofNat 64 24) init.rcx
  let s1 : CallLinkState := { s0 with rsp := init.rsp0 - 8#64, stackDepth := 8, maxStackUsed := 8, savedRbx := [init.rbx0], pc := 1 }
  let s2 : CallLinkState := { s0 with rsp := rsp2, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 8 }
  let s3 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm1, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 16 }
  let s4 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm2, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 24 }
  let s5 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm3, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 32 }
  let s6 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm4, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 40 }
  have sp1 : StepStoreWorld code linkEnv havoc s0 s1 :=
    .nonCall (.pushRbx (st := s0) rfl dPush (by dsimp only [s0, initCallLinkState]; omega))
  have sp2 : StepStoreWorld code linkEnv havoc s1 s2 := by
    have hm : Nat.max 8 (8 + frameBytes) = 8 + frameBytes := Nat.max_eq_right (Nat.le_add_right 8 frameBytes)
    have h := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
      (.subRspImm32 (st := s1) rfl dSub (by dsimp only [s1, s0, initCallLinkState]; omega))
    simpa [s2, s1, s0, rsp2, initCallLinkState, hm] using h
  have sp3 : StepStoreWorld code linkEnv havoc s2 s3 := by
    have h := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
      (.storeSlot (st := s2) rfl hd_s0 (by dsimp only [s2]; omega))
    simpa [s3, s2, s0, sm1, initCallLinkState, getSlotReg] using h
  have sp4 : StepStoreWorld code linkEnv havoc s3 s4 := by
    have h := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
      (.storeSlot (st := s3) rfl hd_s1 (by dsimp only [s3]; omega))
    simpa [s4, s3, s0, sm2, initCallLinkState, getSlotReg] using h
  have sp5 : StepStoreWorld code linkEnv havoc s4 s5 := by
    have h := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
      (.storeSlot (st := s4) rfl hd_s2 (by dsimp only [s4]; omega))
    simpa [s5, s4, s0, sm3, initCallLinkState, getSlotReg] using h
  have sp6 : StepStoreWorld code linkEnv havoc s5 s6 := by
    have h := StepStoreWorld.nonCall (linkEnv := linkEnv) (havoc := havoc)
      (.storeSlot (st := s5) rfl hd_s3 (by dsimp only [s5]; omega))
    simpa [s6, s5, s0, sm4, initCallLinkState, getSlotReg] using h
  have hfmEmpty : FrameMatches numSlots [] rsp2 stackMem0 (fun _ => 0#64) :=
    fun _ _ h => by cases h
  have hfm0 := sw_frameMatches_update hfmEmpty (by omega : 0 < numSlots) (by omega) (v := init.rdi)
  have hfm1 := sw_frameMatches_update hfm0 (by omega : 1 < numSlots) (by omega) (v := init.rsi)
  have hfm2 := sw_frameMatches_update hfm1 (by omega : 2 < numSlots) (by omega) (v := init.rdx)
  have hfm3 := sw_frameMatches_update hfm2 (by omega : 3 < numSlots) (by omega) (v := init.rcx)
  refine ⟨s6, .step sp1 (.step sp2 (.step sp3 (.step sp4 (.step sp5 (.single sp6))))),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro s hs hmem
  dsimp only [s6, sm4, sm3, sm2, sm1]
  have hmem' : s ∈ addUniqueNat 3 (addUniqueNat 2 (addUniqueNat 1 (addUniqueNat 0 []))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> decide
  rw [hfm3 s hs hmem']
  match s with | 0 | 1 | 2 | 3 | _ + 4 => simp [updateSlot, initSlotEnv]

/-- **Inclusive Abstract-Call Soundness of `validateStoreWorldProg`**:
Proves that any validated `StoreWorldProg` satisfies `SWCallerRefinesAbstractInclusive`
(bounding BOTH caller modeled steps `swStepBound` AND inclusive total steps `swInclusiveStepBound`),
universally over arbitrary initial stack memory `stackMem0 : Mem`! -/
theorem validateStoreWorldProg_inclusive_sound
    (prog : StoreWorldProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateStoreWorldProg prog linkTable codeChunks = true) :
    SWCallerRefinesAbstractInclusive prog linkTable codeChunks.flatten := by
  unfold validateStoreWorldProg at hval
  split at hval
  · rename_i hmeta
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
    rcases hmeta with ⟨⟨⟨⟨⟨h4slots, hretSlot⟩, hfr16⟩, h8slots⟩, hfr_lt⟩, hwf⟩
    cases hpro : consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | err => rw [hpro] at hval; cases hval
    | ok c1 r1 p1 =>
      rw [hpro] at hval; dsimp only at hval
      cases hbody : validateStoreWorldStmt prog.numSlots linkTable prog.body c1 r1 p1 with
      | err => rw [hbody] at hval; cases hval
      | ok c2 r2 p2 =>
        rw [hbody] at hval; dsimp only at hval
        cases hepi : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) c2 r2 p2 with
        | err => rw [hepi] at hval; cases hval
        | ok c3 r3 p3 =>
          rw [hepi] at hval
          have hm0 : CursorMatches codeChunks.flatten [] codeChunks 0 := ⟨by simp, Nat.zero_le _⟩
          rcases sw_cursorMatches_consumeAt hm0 hpro with ⟨hbPro, hm1, hp1, _⟩
          rcases validateStoreWorldStmt_pc_cursor prog.body c1 c2 r1 r2 p1 p2 hm1 hbody with ⟨hm2, _⟩
          rcases sw_cursorMatches_consumeAt hm2 hepi with ⟨hbEpi, _, _, _⟩
          intro init writable stackLimit stackMem0 havoc halign hstack hsafe
          rcases hsafe with ⟨hprogDef, hbodySafe⟩
          have ⟨dEnd, hdefBody, hret_def⟩ : ∃ dEnd, checkSWStmtDefInit [0, 1, 2, 3] prog.body = some dEnd ∧ prog.retSlot ∈ dEnd := by
            unfold checkSWProgDefInit at hprogDef
            cases hd : checkSWStmtDefInit [0, 1, 2, 3] prog.body with
            | none => rw [hd] at hprogDef; cases hprogDef
            | some dEnd => rw [hd] at hprogDef; exact ⟨dEnd, rfl, List.contains_iff_mem.mp hprogDef⟩
          have hlimF : 8 + prog.frameBytes ≤ stackLimit := by unfold swStaticStackBound at hstack; omega
          rcases sw_exec_prologue (linkEnv := fun _ => none) (havoc := havoc) (stackMem0 := stackMem0)
            hbPro h4slots h8slots hfr_lt hlimF with
            ⟨s6, exPro, hrun6, hpc6, hrsp6, hrbx6, hrbp6, hr12_6, hr13_6, hr14_6, hr15_6,
             hrsp0_6, hdep6, hal6, hlim6, hmax6, hsav6, hrad6, hwrt6, hret6, hmem6, hfm6⟩
          have hp1_40 : p1 = 40 := by simpa [prologueBytes, List.length_append] using hp1
          have hstkB : s6.stackDepth + swMaxCalleeCallStack linkTable prog.body ≤ s6.stackLimit := by
            rw [hdep6, hlim6]; simpa [swStaticStackBound] using hstack
          have hsafe6 : SWStmtSafe linkTable s6.readable s6.writable prog.body
              (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := s6.mem } := by
            rw [hrad6, hwrt6, hmem6]; exact hbodySafe
          rcases validateStoreWorldStmt_sound hwf (by omega) prog.body [0, 1, 2, 3] dEnd c1 c2 r1 r2 p1 p2 hdefBody hm1 hbody
            havoc (initSlotEnv init.rdi init.rsi init.rdx init.rcx) s6
            hrun6 (by omega) (by rw [hrsp6]; exact sw_rsp_aligned_after_prologue init.rsp0 prog.frameBytes halign hfr16)
            (by rw [hal6]; exact h8slots) hstkB hfm6 hsafe6 with
            ⟨stB, totB, postB, exB, hstepsB, htotB, hrunB, hpcB, hrspB, hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B,
             hrsp0B, hdepB, halB, hlimB, hsavB, hradB, hwrtB, hretB, hmaxB, hmemB, hfmB⟩
          -- Epilogue: loadSlot .rax retSlot ; addRspImm32 frameBytes ; popRbx ; ret
          have ⟨h_er, h_e1⟩ := hasBytesAt_append.mp (show hasBytesAt codeChunks.flatten p2
            (loadSlotBytes .rax prog.retSlot ++ (([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes) ++ ([0x5b] ++ [0xc3]))) from by simpa [epilogueBytes, List.append_assoc] using hbEpi)
          have ⟨h_add, h_e2⟩ := hasBytesAt_append.mp h_e1
          have ⟨h_pop, h_ret⟩ := hasBytesAt_append.mp h_e2
          have dRetSlot := sw_decode_loadSlot h_er (by omega)
          have dAdd : decodeStoreWorldAt codeChunks.flatten (p2 + 8) = some (.base (.addRspImm32 prog.frameBytes), 7) := by
            unfold decodeStoreWorldAt; rw [show p2 + 8 = p2 + (loadSlotBytes .rax prog.retSlot).length from rfl, h_add]
            have hle := leBytesToU32_u32le prog.frameBytes (by omega)
            have hmod : (BitVec.ofNat 32 prog.frameBytes).toNat = prog.frameBytes := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prog.frameBytes < 2 ^ 32)]
            simp only [u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, decodeSW_RexW, decodeSW_RexW81, hle, hmod]
          have dPop : decodeStoreWorldAt codeChunks.flatten (p2 + 8 + 7) = some (.base .popRbx, 1) := by
            unfold decodeStoreWorldAt; rw [show p2 + 8 + 7 = p2 + (loadSlotBytes .rax prog.retSlot).length + ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length by simp, h_pop]; rfl
          have dRet : decodeStoreWorldAt codeChunks.flatten (p2 + 8 + 7 + 1) = some (.base .ret, 1) := by
            unfold decodeStoreWorldAt; rw [show p2 + 8 + 7 + 1 = p2 + (loadSlotBytes .rax prog.retSlot).length + ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length + ([0x5b] : List UInt8).length by simp, h_ret]; rfl
          have halPostB : postB.stackAlloc = prog.frameBytes := halB.trans hal6
          have hdepPostB : postB.stackDepth = 8 + prog.frameBytes := hdepB.trans hdep6
          have hsavPostB : postB.savedRbx = [init.rbx0] := hsavB.trans hsav6
          let retV := (evalStoreWorldStmt linkTable prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := s6.mem }).1 prog.retSlot
          let sE1 : CallLinkState := { postB with rax := retV, pc := p2 + 8 }
          let sE2 : CallLinkState := { postB with rax := retV, rsp := postB.rsp + BitVec.ofNat 64 prog.frameBytes, stackDepth := postB.stackDepth - prog.frameBytes, stackAlloc := postB.stackAlloc - prog.frameBytes, pc := p2 + 8 + 7 }
          let sE3 : CallLinkState := { postB with rax := retV, rbx := init.rbx0, rsp := postB.rsp + BitVec.ofNat 64 prog.frameBytes + 8#64, stackDepth := postB.stackDepth - prog.frameBytes - 8, stackAlloc := postB.stackAlloc - prog.frameBytes, savedRbx := [], pc := p2 + 8 + 7 + 1 }
          have se1 : StepStoreWorld codeChunks.flatten (fun _ => none) havoc postB sE1 := by
            have h := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
              (.loadSlot (st := postB) hrunB (by rw [hpcB]; exact dRetSlot) (by omega))
            rw [hfmB prog.retSlot hretSlot hret_def] at h
            simpa [sE1, retV, hpcB] using h
          have se2 : StepStoreWorld codeChunks.flatten (fun _ => none) havoc sE1 sE2 := by
            have h := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
              (.addRspImm32 (st := sE1) hrunB (by dsimp only [sE1]; exact dAdd) (by dsimp only [sE1]; omega) (by dsimp only [sE1]; omega))
            simpa [sE2, sE1] using h
          have se3 : StepStoreWorld codeChunks.flatten (fun _ => none) havoc sE2 sE3 := by
            have h := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
              (.popRbx (st := sE2) hrunB (by dsimp only [sE2]; exact dPop) hsavPostB (by dsimp only [sE2]; omega) (by dsimp only [sE2]; omega))
            simpa [sE3, sE2] using h
          have se4 := StepStoreWorld.nonCall (linkEnv := fun _ => none) (havoc := havoc)
            (.ret (st := sE3) hrunB (by dsimp only [sE3]; exact dRet) (by dsimp only [sE3]; omega) (by dsimp only [sE3]; omega) rfl)
          have exAll := ExecStoreWorldCost.trans
            (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) exPro)
            (ExecStoreWorldCost.trans exB
              (execStoreWorld_none_to_cost (linkEnv := mkLinkEnv linkTable) (.step se1 (.step se2 (.step se3 (.single se4))))))
          have hrspFin : sE3.rsp + 8#64 = init.rsp0 + 8#64 := by
            dsimp only [sE3]
            rw [hrspB, hrsp6, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
          refine ⟨6 + (stB + 4), 6 + (totB + 4), _, exAll, ?_, ?_, rfl,
            by dsimp only [sE3, retV]; rw [hmem6]; rfl,
            fun a => by dsimp only [sE3]; rw [hmemB, hmem6]; rfl,
            rfl, hrbpB.trans hrbp6, hr12B.trans hr12_6, hr13B.trans hr13_6,
            hr14B.trans hr14_6, hr15B.trans hr15_6, hrspFin, hretB.trans hret6, ?_⟩
          · unfold swStepBound; rw [hmem6] at hstepsB; omega
          · unfold swInclusiveStepBound; rw [hmem6] at htotB; omega
          · unfold swStaticStackBound
            dsimp only [sE3]
            rw [hmax6, hdep6] at hmaxB
            have h1 := sw_le_nat_max_left (8 + prog.frameBytes) (8 + prog.frameBytes + swMaxCalleeCallStack linkTable prog.body)
            have h2 := sw_le_nat_max_right (8 + prog.frameBytes) (8 + prog.frameBytes + swMaxCalleeCallStack linkTable prog.body)
            exact Nat.le_trans hmaxB (sw_nat_max_le (by omega) (by omega))
  · cases hval

/-- **Abstract-Call Soundness of `validateStoreWorldProg`**:
Proves that any validated `StoreWorldProg` satisfies `SWCallerRefinesAbstract`! -/
theorem validateStoreWorldProg_sound
    (prog : StoreWorldProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateStoreWorldProg prog linkTable codeChunks = true) :
    SWCallerRefinesAbstract prog linkTable codeChunks.flatten := by
  intro init writable stackLimit stackMem0 havoc halign hstack hsafe
  rcases validateStoreWorldProg_inclusive_sound prog linkTable codeChunks hval
      init writable stackLimit stackMem0 havoc halign hstack hsafe with
    ⟨steps, _, post, hex, hsteps, _, rest⟩
  exact ⟨steps, post, hex.toExecStoreWorld, hsteps, rest⟩

private theorem validateCallArgs_unique_bytes {codeA codeB : List UInt8} {numSlots : Nat} :
    ∀ (regs : List SlotReg) (args : List Nat)
      (cA cA' cB cB' : List UInt8) (rA rA' rB rB' : List (List UInt8)) (pc pcA' pcB' : Nat),
      CursorMatches codeA cA rA pc → CursorMatches codeB cB rB pc →
      validateCallArgs numSlots regs args cA rA pc = .ok cA' rA' pcA' →
      validateCallArgs numSlots regs args cB rB pc = .ok cB' rB' pcB' →
      pcA' = pcB' ∧ ∃ bs : List UInt8, bs.length = pcA' - pc ∧
        hasBytesAt codeA pc bs ∧ hasBytesAt codeB pc bs := by
  intro regs
  induction regs with
  | nil =>
    intro args cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' _ _ hA hB
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hA hB
      rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
      exact ⟨rfl, [], by simp, hasBytesAt_nil _ _, hasBytesAt_nil _ _⟩
    | cons _ _ => simp [validateCallArgs] at hA
  | cons r rs ih =>
    intro args cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hA hB
      rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
      exact ⟨rfl, [], by simp, hasBytesAt_nil _ _, hasBytesAt_nil _ _⟩
    | cons s ss =>
      unfold validateCallArgs at hA hB; split at hA
      · rename_i hs; simp only [hs, ↓reduceIte] at hB
        cases h1A : consumeBytesAt (loadSlotBytes r s) cA rA pc with
        | err => rw [h1A] at hA; cases hA
        | ok cA1 rA1 pA1 =>
          rw [h1A] at hA
          cases h1B : consumeBytesAt (loadSlotBytes r s) cB rB pc with
          | err => rw [h1B] at hB; cases hB
          | ok cB1 rB1 pB1 =>
            rw [h1B] at hB
            rcases sw_cursorMatches_consumeAt hmA h1A with ⟨hbA1, hmA1, hpA1, _⟩
            rcases sw_cursorMatches_consumeAt hmB h1B with ⟨hbB1, hmB1, hpB1, _⟩
            have hpeq : pA1 = pB1 := by omega
            subst hpeq
            rcases ih ss cA1 cA' cB1 cB' rA1 rA' rB1 rB' pA1 pcA' pcB' hmA1 hmB1 hA hB with
              ⟨hfin, bs2, hbs2_len, hbA2, hbB2⟩
            have hge : pA1 ≤ pcA' := by
              have := (validateCallArgs_pc_cursor rs ss cA1 cA' rA1 rA' pA1 pcA' hmA1 hA).2.1; omega
            have hls : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
            refine ⟨hfin, loadSlotBytes r s ++ bs2, by simp [hbs2_len, hpA1]; omega,
              hasBytesAt_append.mpr ⟨hbA1, by rw [← hpA1]; exact hbA2⟩,
              hasBytesAt_append.mpr ⟨hbB1, by rw [← hpA1]; exact hbB2⟩⟩
      · cases hA

private theorem validateStoreWorldStmt_unique_bytes {codeA codeB : List UInt8}
    {numSlots : Nat} {linkTable : List LinkEntry} (stmt : StoreWorldStmt) :
    ∀ (cA cA' cB cB' : List UInt8) (rA rA' rB rB' : List (List UInt8)) (pc pcA' pcB' : Nat),
      CursorMatches codeA cA rA pc → CursorMatches codeB cB rB pc →
      validateStoreWorldStmt numSlots linkTable stmt cA rA pc = .ok cA' rA' pcA' →
      validateStoreWorldStmt numSlots linkTable stmt cB rB pc = .ok cB' rB' pcB' →
      pcA' = pcB' ∧ ∃ bs : List UInt8, bs.length = pcA' - pc ∧
        hasBytesAt codeA pc bs ∧ hasBytesAt codeB pc bs := by
  induction stmt with
  | nop =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' _ _ hA hB
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hA hB
    rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
    exact ⟨rfl, [], by simp, hasBytesAt_nil _ _, hasBytesAt_nil _ _⟩
  | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _
  | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    unfold validateStoreWorldStmt at hA hB; split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB
      rcases sw_cursorMatches_consumeAt hmA hA with ⟨hbA, _, hpA, _⟩
      rcases sw_cursorMatches_consumeAt hmB hB with ⟨hbB, _, hpB, _⟩
      exact ⟨by omega, _, by omega, hbA, hbB⟩
    · cases hA
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    unfold validateStoreWorldStmt at hA hB; split at hA
    · rename_i hda; simp only [hda, ↓reduceIte] at hB
      cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hA; cases hA
      | some e =>
        rw [hget] at hA hB; dsimp only at hA hB; split at hA
        · rename_i hm; simp only [hm, ↓reduceIte] at hB
          cases haA : validateCallArgs numSlots callArgRegs args cA rA pc with
          | err => rw [haA] at hA; cases hA
          | ok cA1 rA1 pA1 =>
            rw [haA] at hA; dsimp only at hA
            cases haB : validateCallArgs numSlots callArgRegs args cB rB pc with
            | err => rw [haB] at hB; cases hB
            | ok cB1 rB1 pB1 =>
              rw [haB] at hB; dsimp only at hB
              rcases validateCallArgs_unique_bytes callArgRegs args cA cA1 cB cB1 rA rA1 rB rB1 pc pA1 pB1 hmA hmB haA haB with
                ⟨hp1eq, bs1, hbs1_len, hbA1, hbB1⟩
              subst hp1eq
              have hmA1 := (validateCallArgs_pc_cursor callArgRegs args cA cA1 rA rA1 pc pA1 hmA haA).1
              have hmB1 := (validateCallArgs_pc_cursor callArgRegs args cB cB1 rB rB1 pc pA1 hmB haB).1
              have hge1 : pc ≤ pA1 := by
                have := (validateCallArgs_pc_cursor callArgRegs args cA cA1 rA rA1 pc pA1 hmA haA).2.1; omega
              split at hA
              · rename_i hlt; simp only [hlt, ↓reduceIte] at hB
                rcases sw_cursorMatches_consumeAt hmA1 hA with ⟨hbA2, _, hpA2, _⟩
                rcases sw_cursorMatches_consumeAt hmB1 hB with ⟨hbB2, _, hpB2, _⟩
                let bs2 := [0xe8] ++ i32le ((e.targetOff : Int) - ((pA1 + 5 : Nat) : Int)) ++ storeSlotBytes .rax dst
                refine ⟨by omega, bs1 ++ bs2, by simp only [bs2, List.length_append, hbs1_len, hpA2]; omega,
                  hasBytesAt_append.mpr ⟨hbA1, by rw [hbs1_len, Nat.add_sub_cancel' hge1]; exact hbA2⟩,
                  hasBytesAt_append.mpr ⟨hbB1, by rw [hbs1_len, Nat.add_sub_cancel' hge1]; exact hbB2⟩⟩
              · cases hA
        · cases hA
    · cases hA
  | ifNz cond t e iht ihe =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    unfold validateStoreWorldStmt at hA hB; split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB; dsimp only at hA hB; split at hA
      · rename_i hl; simp only [hl, ↓reduceIte] at hB
        cases h1A : consumeBytesAt _ cA rA pc with
        | err => rw [h1A] at hA; cases hA
        | ok cA1 rA1 pA1 =>
          rw [h1A] at hA; dsimp only at hA
          cases h1B : consumeBytesAt _ cB rB pc with
          | err => rw [h1B] at hB; cases hB
          | ok cB1 rB1 pB1 =>
            rw [h1B] at hB; dsimp only at hB
            rcases sw_cursorMatches_consumeAt hmA h1A with ⟨hbA1, hmA1, hpA1, _⟩
            rcases sw_cursorMatches_consumeAt hmB h1B with ⟨hbB1, hmB1, hpB1, _⟩
            have hp1eq : pA1 = pB1 := by omega
            subst hp1eq
            cases h2A : validateStoreWorldStmt numSlots linkTable t cA1 rA1 pA1 with
            | err => rw [h2A] at hA; cases hA
            | ok cA2 rA2 pA2 =>
              rw [h2A] at hA; dsimp only at hA
              cases h2B : validateStoreWorldStmt numSlots linkTable t cB1 rB1 pA1 with
              | err => rw [h2B] at hB; cases hB
              | ok cB2 rB2 pB2 =>
                rw [h2B] at hB; dsimp only at hB
                rcases iht cA1 cA2 cB1 cB2 rA1 rA2 rB1 rB2 pA1 pA2 pB2 hmA1 hmB1 h2A h2B with
                  ⟨hp2eq, bs2, hbs2_len, hbA2, hbB2⟩
                subst hp2eq
                have hmA2 := (validateStoreWorldStmt_pc_cursor t cA1 cA2 rA1 rA2 pA1 pA2 hmA1 h2A).1
                have hmB2 := (validateStoreWorldStmt_pc_cursor t cB1 cB2 rB1 rB2 pA1 pA2 hmB1 h2B).1
                split at hA
                · rename_i heq2; simp only [heq2, ↓reduceIte] at hB
                  cases h3A : consumeBytesAt _ cA2 rA2 pA2 with
                  | err => rw [h3A] at hA; cases hA
                  | ok cA3 rA3 pA3 =>
                    rw [h3A] at hA; dsimp only at hA
                    cases h3B : consumeBytesAt _ cB2 rB2 pA2 with
                    | err => rw [h3B] at hB; cases hB
                    | ok cB3 rB3 pB3 =>
                      rw [h3B] at hB; dsimp only at hB
                      rcases sw_cursorMatches_consumeAt hmA2 h3A with ⟨hbA3, hmA3, hpA3, _⟩
                      rcases sw_cursorMatches_consumeAt hmB2 h3B with ⟨hbB3, hmB3, hpB3, _⟩
                      have hp3eq : pA3 = pB3 := by omega
                      subst hp3eq
                      cases h4A : validateStoreWorldStmt numSlots linkTable e cA3 rA3 pA3 with
                      | err => rw [h4A] at hA; cases hA
                      | ok cA4 rA4 pA4 =>
                        rw [h4A] at hA; dsimp only at hA
                        cases h4B : validateStoreWorldStmt numSlots linkTable e cB3 rB3 pA3 with
                        | err => rw [h4B] at hB; cases hB
                        | ok cB4 rB4 pB4 =>
                          rw [h4B] at hB; dsimp only at hB
                          rcases ihe cA3 cA4 cB3 cB4 rA3 rA4 rB3 rB4 pA3 pA4 pB4 hmA3 hmB3 h4A h4B with
                            ⟨hp4eq, bs4, hbs4_len, hbA4, hbB4⟩
                          subst hp4eq
                          split at hA
                          · rename_i heq4; simp only [heq4, ↓reduceIte] at hB
                            injection hA with _ _ hpa; injection hB with _ _ hpb; subst hpa; subst hpb
                            have hge2 : pA1 ≤ pA2 := by
                              have := (validateStoreWorldStmt_pc_cursor t cA1 cA2 rA1 rA2 pA1 pA2 hmA1 h2A).2; omega
                            have hge4 : pA3 ≤ pA4 := by
                              have := (validateStoreWorldStmt_pc_cursor e cA3 cA4 rA3 rA4 pA3 pA4 hmA3 h4A).2; omega
                            let bs1 := loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (swStmtByteLen t + 5 : Nat)
                            let bs3 := [0xe9] ++ i32le (swStmtByteLen e : Nat)
                            have hlen1 : bs1.length = pA1 - pc := by simp only [bs1, hpA1]; omega
                            have hlen3 : bs3.length = pA3 - pA2 := by simp only [bs3, hpA3]; omega
                            refine ⟨rfl, bs1 ++ (bs2 ++ (bs3 ++ bs4)),
                              by simp only [List.length_append, hlen1, hlen3, hbs2_len, hbs4_len]; omega,
                              hasBytesAt_append.mpr ⟨hbA1, by rw [← hpA1]; exact hasBytesAt_append.mpr ⟨hbA2, by
                                rw [hbs2_len, Nat.add_sub_cancel' hge2]; exact hasBytesAt_append.mpr ⟨hbA3, by rw [← hpA3]; exact hbA4⟩⟩⟩,
                              hasBytesAt_append.mpr ⟨hbB1, by rw [← hpA1]; exact hasBytesAt_append.mpr ⟨hbB2, by
                                rw [hbs2_len, Nat.add_sub_cancel' hge2]; exact hasBytesAt_append.mpr ⟨hbB3, by rw [← hpA3]; exact hbB4⟩⟩⟩⟩
                          · cases hA
                · cases hA
      · cases hA
    · cases hA
  | forLoop countSlot iterSlot body ihb =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    unfold validateStoreWorldStmt at hA hB; split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB; dsimp only at hA hB; split at hA
      · rename_i hl; simp only [hl, ↓reduceIte] at hB
        cases h1A : consumeBytesAt _ cA rA pc with
        | err => rw [h1A] at hA; cases hA
        | ok cA1 rA1 pA1 =>
          rw [h1A] at hA; dsimp only at hA
          cases h1B : consumeBytesAt _ cB rB pc with
          | err => rw [h1B] at hB; cases hB
          | ok cB1 rB1 pB1 =>
            rw [h1B] at hB; dsimp only at hB
            rcases sw_cursorMatches_consumeAt hmA h1A with ⟨hbA1, hmA1, hpA1, _⟩
            rcases sw_cursorMatches_consumeAt hmB h1B with ⟨hbB1, hmB1, hpB1, _⟩
            have hp1eq : pA1 = pB1 := by omega
            subst hp1eq
            cases h2A : validateStoreWorldStmt numSlots linkTable body cA1 rA1 pA1 with
            | err => rw [h2A] at hA; cases hA
            | ok cA2 rA2 pA2 =>
              rw [h2A] at hA; dsimp only at hA
              cases h2B : validateStoreWorldStmt numSlots linkTable body cB1 rB1 pA1 with
              | err => rw [h2B] at hB; cases hB
              | ok cB2 rB2 pB2 =>
                rw [h2B] at hB; dsimp only at hB
                rcases ihb cA1 cA2 cB1 cB2 rA1 rA2 rB1 rB2 pA1 pA2 pB2 hmA1 hmB1 h2A h2B with
                  ⟨hp2eq, bs2, hbs2_len, hbA2, hbB2⟩
                subst hp2eq
                have hmA2 := (validateStoreWorldStmt_pc_cursor body cA1 cA2 rA1 rA2 pA1 pA2 hmA1 h2A).1
                have hmB2 := (validateStoreWorldStmt_pc_cursor body cB1 cB2 rB1 rB2 pA1 pA2 hmB1 h2B).1
                have hge2 : pA1 ≤ pA2 := by
                  have := (validateStoreWorldStmt_pc_cursor body cA1 cA2 rA1 rA2 pA1 pA2 hmA1 h2A).2; omega
                split at hA
                · rename_i heq2; simp only [heq2, ↓reduceIte] at hB
                  rcases sw_cursorMatches_consumeAt hmA2 hA with ⟨hbA3, _, hpA3, _⟩
                  rcases sw_cursorMatches_consumeAt hmB2 hB with ⟨hbB3, _, hpB3, _⟩
                  let bs1 := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                    loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                    [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (swStmtByteLen body + 24 : Nat)
                  let bs3 := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                    storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((swStmtByteLen body + 49 : Nat) : Int))
                  have hlen1 : bs1.length = pA1 - pc := by simp only [bs1, hpA1]; omega
                  have hlen3 : bs3.length = pcA' - pA2 := by simp only [bs3, hpA3]; omega
                  refine ⟨by omega, bs1 ++ (bs2 ++ bs3),
                    by simp only [List.length_append, hlen1, hlen3, hbs2_len]; omega,
                    hasBytesAt_append.mpr ⟨hbA1, by rw [← hpA1]; exact hasBytesAt_append.mpr ⟨hbA2, by rw [hbs2_len, Nat.add_sub_cancel' hge2]; exact hbA3⟩⟩,
                    hasBytesAt_append.mpr ⟨hbB1, by rw [← hpA1]; exact hasBytesAt_append.mpr ⟨hbB2, by rw [hbs2_len, Nat.add_sub_cancel' hge2]; exact hbB3⟩⟩⟩
                · cases hA
      · cases hA
    · cases hA
  | pair s1 s2 ih1 ih2 =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    unfold validateStoreWorldStmt at hA hB
    cases h1A : validateStoreWorldStmt numSlots linkTable s1 cA rA pc with
    | err => rw [h1A] at hA; cases hA
    | ok cA1 rA1 pA1 =>
      rw [h1A] at hA
      cases h1B : validateStoreWorldStmt numSlots linkTable s1 cB rB pc with
      | err => rw [h1B] at hB; cases hB
      | ok cB1 rB1 pB1 =>
        rw [h1B] at hB
        rcases ih1 cA cA1 cB cB1 rA rA1 rB rB1 pc pA1 pB1 hmA hmB h1A h1B with
          ⟨h1eq, bs1, hbs1_len, hbA1, hbB1⟩
        subst h1eq
        have hmA1 := (validateStoreWorldStmt_pc_cursor s1 cA cA1 rA rA1 pc pA1 hmA h1A).1
        have hmB1 := (validateStoreWorldStmt_pc_cursor s1 cB cB1 rB rB1 pc pA1 hmB h1B).1
        rcases ih2 cA1 cA' cB1 cB' rA1 rA' rB1 rB' pA1 pcA' pcB' hmA1 hmB1 hA hB with
          ⟨h2eq, bs2, hbs2_len, hbA2, hbB2⟩
        have hge1 : pc ≤ pA1 := by
          have := (validateStoreWorldStmt_pc_cursor s1 cA cA1 rA rA1 pc pA1 hmA h1A).2; omega
        have hge2 : pA1 ≤ pcA' := by
          have := (validateStoreWorldStmt_pc_cursor s2 cA1 cA' rA1 rA' pA1 pcA' hmA1 hA).2; omega
        refine ⟨h2eq, bs1 ++ bs2, by simp only [List.length_append, hbs1_len, hbs2_len]; omega,
          hasBytesAt_append.mpr ⟨hbA1, by rw [hbs1_len, Nat.add_sub_cancel' hge1]; exact hbA2⟩,
          hasBytesAt_append.mpr ⟨hbB1, by rw [hbs1_len, Nat.add_sub_cancel' hge1]; exact hbB2⟩⟩

private theorem validateStoreWorldLinked_implies_layout
    {prog : StoreWorldProg} {callees : List LinkedCallee}
    {callerChunks linkedImageChunks : List (List UInt8)}
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true) :
    validateStoreWorldProg prog (callees.map LinkedCallee.toLinkEntry) callerChunks = true ∧
    linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true ∧
    LinkedImageLayout callerChunks.flatten linkedImageChunks.flatten callees := by
  let linkTable := callees.map LinkedCallee.toLinkEntry
  unfold validateStoreWorldLinked at hval; dsimp only at hval
  cases hsc : validateStoreWorldProg prog linkTable callerChunks with
  | false => rw [hsc] at hval; simp at hval
  | true =>
    rw [hsc] at hval; simp only [↓reduceIte] at hval
    cases hpref : validateStoreWorldCallerPrefix prog linkTable linkedImageChunks with
    | err => rw [hpref] at hval; cases hval
    | ok cur3B rest3B pc3B =>
      rw [hpref] at hval
      have hsc' := hsc
      unfold validateStoreWorldProg at hsc'
      unfold validateStoreWorldCallerPrefix at hpref
      split at hsc'
      · rename_i hmeta
        simp only [hmeta, ↓reduceIte] at hpref
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
        have hwf : linkTableWellFormed linkTable = true := hmeta.2
        cases hproA : consumeBytesAt (prologueBytes prog.frameBytes) [] callerChunks 0 with
        | err => rw [hproA] at hsc'; simp at hsc'
        | ok cur1A rest1A pc1A =>
          rw [hproA] at hsc'; dsimp only at hsc'
          cases hproB : consumeBytesAt (prologueBytes prog.frameBytes) [] linkedImageChunks 0 with
          | err => rw [hproB] at hpref; simp at hpref
          | ok cur1B rest1B pc1B =>
            rw [hproB] at hpref; dsimp only at hpref
            have hm0A : CursorMatches callerChunks.flatten [] callerChunks 0 := ⟨by simp, Nat.zero_le _⟩
            have hm0B : CursorMatches linkedImageChunks.flatten [] linkedImageChunks 0 := ⟨by simp, Nat.zero_le _⟩
            rcases sw_cursorMatches_consumeAt hm0A hproA with ⟨hbProA, hm1A, hpc1A, _⟩
            rcases sw_cursorMatches_consumeAt hm0B hproB with ⟨hbProB, hm1B, hpc1B, _⟩
            have hpc1_eq : pc1A = pc1B := by omega
            subst hpc1_eq
            cases hbodyA : validateStoreWorldStmt prog.numSlots linkTable prog.body cur1A rest1A pc1A with
            | err => rw [hbodyA] at hsc'; simp at hsc'
            | ok cur2A rest2A pc2A =>
              rw [hbodyA] at hsc'; dsimp only at hsc'
              cases hbodyB : validateStoreWorldStmt prog.numSlots linkTable prog.body cur1B rest1B pc1A with
              | err => rw [hbodyB] at hpref; simp at hpref
              | ok cur2B rest2B pc2B =>
                rw [hbodyB] at hpref; dsimp only at hpref
                rcases validateStoreWorldStmt_unique_bytes prog.body cur1A cur2A cur1B cur2B rest1A rest2A rest1B rest2B pc1A pc2A pc2B
                    hm1A hm1B hbodyA hbodyB with ⟨hpc2_eq, bsBody, hbsBody_len, hbBodyA, hbBodyB⟩
                subst hpc2_eq
                have hm2A := (validateStoreWorldStmt_pc_cursor prog.body cur1A cur2A rest1A rest2A pc1A pc2A hm1A hbodyA).1
                have hm2B := (validateStoreWorldStmt_pc_cursor prog.body cur1B cur2B rest1B rest2B pc1A pc2A hm1B hbodyB).1
                cases hepiA : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2A rest2A pc2A with
                | err => rw [hepiA] at hsc'; simp at hsc'
                | ok cur3A rest3A pc3A =>
                  rw [hepiA] at hsc'
                  rcases sw_cursorMatches_consumeAt hm2A hepiA with ⟨hbEpiA, hm3A, hpc3A, hpc3A_lt⟩
                  rcases sw_cursorMatches_consumeAt hm2B hpref with ⟨hbEpiB, hm3B, hpc3B, _⟩
                  have hpc3_eq : pc3A = pc3B := by omega
                  subst hpc3_eq
                  have hge2 : pc1A ≤ pc2A := by
                    have := (validateStoreWorldStmt_pc_cursor prog.body cur1A cur2A rest1A rest2A pc1A pc2A hm1A hbodyA).2; omega
                  let fullBs := prologueBytes prog.frameBytes ++ (bsBody ++ epilogueBytes prog.retSlot prog.frameBytes)
                  have hfullA : hasBytesAt callerChunks.flatten 0 fullBs := by
                    apply hasBytesAt_append.mpr; refine ⟨hbProA, ?_⟩
                    rw [show 0 + (prologueBytes prog.frameBytes).length = pc1A by omega]
                    apply hasBytesAt_append.mpr; refine ⟨hbBodyA, ?_⟩
                    rw [hbsBody_len, Nat.add_sub_cancel' hge2]; exact hbEpiA
                  have hfullB : hasBytesAt linkedImageChunks.flatten 0 fullBs := by
                    apply hasBytesAt_append.mpr; refine ⟨hbProB, ?_⟩
                    rw [show 0 + (prologueBytes prog.frameBytes).length = pc1A by omega]
                    apply hasBytesAt_append.mpr; refine ⟨hbBodyB, ?_⟩
                    rw [hbsBody_len, Nat.add_sub_cancel' hge2]; exact hbEpiB
                  have hfull_len : fullBs.length = pc3A := by
                    simp only [fullBs, List.length_append, hbsBody_len, hpc3A, hpc1A]; omega
                  have hemptyA : cur3A ++ rest3A.flatten = [] := sw_isEmptyChunks_sound cur3A rest3A hsc'
                  have hcaller_eq : callerChunks.flatten = fullBs := by
                    have hd := hfullA; unfold hasBytesAt at hd
                    rw [List.drop_zero, Nat.zero_add, hfull_len, hm3A.1, hemptyA, List.append_nil] at hd
                    exact hd
                  have hlinked_eq : linkedImageChunks.flatten = callerChunks.flatten ++ linkedImageChunks.flatten.drop pc3A := by
                    have hd := hfullB; unfold hasBytesAt at hd
                    rw [List.drop_zero, Nat.zero_add, hfull_len, ← hcaller_eq] at hd
                    exact hd
                  have hcaller_lt : callerChunks.flatten.length < 2 ^ 31 := by
                    rw [hcaller_eq, hfull_len]; exact hpc3A_lt
                  have hcallees_bytes := sw_validateCalleesStream_sound callees cur3B rest3B pc3A hm3B hval
                  exact ⟨rfl, hwf, hcaller_lt, ⟨linkedImageChunks.flatten.drop pc3A, hlinked_eq⟩, hcallees_bytes⟩
      · exact Bool.noConfusion hsc'

/-- **Concrete Stateful Linked-Binary Reflective Soundness Theorem (`validateStoreWorldLinked_sound`)**:
Universally quantified over ALL adversarial `havoc : Nat → CallerSavedHavoc`!
Given `validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true` (discharged
by `rfl`!), `∀ lc ∈ callees, CalleeFramePreserving lc.contract`, `StackMemDisjoint`, and
`SWProgSafe`, directly concludes full concrete linked-binary execution (`ExecStoreWorldLinked`),
exact instruction budget (`steps ≤ swStepBound`), memory frame preservation outside `writable`,
all 6 callee-saved GPRs, `rsp = rsp0 + 8`, `retPc`, and `maxStackUsed ≤ swStaticStackBound`! -/
theorem validateStoreWorldLinked_sound
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked linkedImageChunks.flatten callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  rcases validateStoreWorldLinked_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateStoreWorldProg_sound prog (callees.map LinkedCallee.toLinkEntry) callerChunks hsc
  exact compositional_storeWorld_link_sound prog callees callerChunks.flatten linkedImageChunks.flatten
    hwf hlayout hcaller hframes init writable stackLimit stackMem0 halign hstack hsafe

/-- **Inclusive Resource-Bounded Concrete Stateful Linked-Binary Reflective Soundness Theorem
(`validateStoreWorldLinked_inclusive_sound`)**:
Universally quantified over ALL arbitrary `stackMem0 : Mem` and adversarial `havoc : Nat → CallerSavedHavoc`,
proves BOTH:
- caller modeled step budget `steps ≤ swStepBound prog linkTable init`, AND
- **inclusive modeled step budget** `totalSteps ≤ swInclusiveStepBound prog linkTable init`
  (unit: modeled x86_64 instructions / abstract steps — NEVER OoO CPU cycles!), charging every
  invoked callee's concrete execution fuel `fuel ≤ lc.contract.calleeStepBound ...` and checking
  concrete callee peak stack `peakStack ≤ lc.contract.calleeStackBytes` via `lc.peakStackFn`! -/
theorem validateStoreWorldLinked_inclusive_sound
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImageChunks.flatten callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      totalSteps ≤ swInclusiveStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  rcases validateStoreWorldLinked_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateStoreWorldProg_inclusive_sound prog (callees.map LinkedCallee.toLinkEntry) callerChunks hsc
  exact compositional_storeWorld_link_inclusive_sound prog callees callerChunks.flatten linkedImageChunks.flatten
    hwf hlayout hcaller hframes hres init writable stackLimit stackMem0 halign hstack hsafe

/-! ============================================================================
    SECTION 5: Reflective Safety Checker (`checkStoreWorldSafe` + Soundness)
    ============================================================================ -/

/-- Entry extent precondition descriptor for a stateful `StoreWorldProg`.
- `readableConst`: `(argIdx, minBytes)` readable spans
- `writableConst`: `(argIdx, minBytes)` writable (and readable) spans
- `readableSlices`: `(ptrArgIdx, lenArgIdx, maxLen)` length-indexed readable slices
- `writableTables`: masked fixed-capacity power-of-two-stride tables (both readable & writable)
- `argBounds`: `(argIdx, lo, hi)` initial bounds on arguments
- `hasWorldToken`: linear `World` token availability at entry (`false` forbids all stores) -/
structure StoreWorldEntryPre where
  readableConst  : List (Nat × Nat) := []
  writableConst  : List (Nat × Nat) := []
  readableSlices : List (Nat × Nat × Nat) := []
  writableTables : List TableExtentSpec := []
  argBounds      : List (Nat × Nat × Nat) := []
  hasWorldToken  : Bool := true
  deriving DecidableEq, Repr

/-- Semantic satisfaction of a writable masked power-of-two-stride table extent. -/
def WritableTableExtentSat (t : TableExtentSpec) (a0 a1 a2 a3 : BitVec 64)
    (readable writable : List MemRange) : Prop :=
  let base := argAt4 a0 a1 a2 a3 t.baseArgIdx
  let mask := argAt4 a0 a1 a2 a3 t.maskArgIdx
  let stride := 2 ^ t.strideShift
  t.strideShift < 30 ∧
  mask.toNat ≤ t.maxMask ∧
  (t.maxMask + 1) * stride < 2 ^ 62 ∧
  spanInRanges base (BitVec.ofNat 64 ((mask.toNat + 1) * stride)) readable ∧
  spanInRanges base (BitVec.ofNat 64 ((mask.toNat + 1) * stride)) writable

/-- Semantic meaning of `StoreWorldEntryPre` on raw System V AMD64 arguments. -/
def SWEntryPreSatRaw (pre : StoreWorldEntryPre)
    (a0 a1 a2 a3 : BitVec 64) (readable writable : List MemRange) : Prop :=
  (∀ p ∈ pre.readableConst,
    p.2 < 2 ^ 62 ∧ spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable) ∧
  (∀ p ∈ pre.writableConst,
    p.2 < 2 ^ 62 ∧
    spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable ∧
    spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) writable) ∧
  (∀ s ∈ pre.readableSlices,
    s.2.2 < 2 ^ 62 ∧
    (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 ∧
    spanInRanges (argAt4 a0 a1 a2 a3 s.1) (argAt4 a0 a1 a2 a3 s.2.1) readable) ∧
  (∀ t ∈ pre.writableTables, WritableTableExtentSat t a0 a1 a2 a3 readable writable) ∧
  (∀ b ∈ pre.argBounds,
    b.2.1 ≤ (argAt4 a0 a1 a2 a3 b.1).toNat ∧ (argAt4 a0 a1 a2 a3 b.1).toNat ≤ b.2.2)

/-- Semantic meaning of `StoreWorldEntryPre` on an ABI initial state and writable ranges. -/
def SWEntryPreSat (pre : StoreWorldEntryPre) (init : MemAbiInitState)
    (writable : List MemRange) : Prop :=
  SWEntryPreSatRaw pre init.rdi init.rsi init.rdx init.rcx init.readable writable

/-! ### Constructive Non-Vacuity Satisfiability Checker (`checkSWEntryPreSat` + Soundness) -/

/-- Whether argument index `i` is used as a memory pointer base in `pre : StoreWorldEntryPre`. -/
def swIsPtrArg (pre : StoreWorldEntryPre) (i : Nat) : Bool :=
  pre.readableConst.any (fun p => p.1 == i) ||
  pre.writableConst.any (fun p => p.1 == i) ||
  pre.readableSlices.any (fun s => s.1 == i) ||
  pre.writableTables.any (fun t => t.baseArgIdx == i)

/-- Tightened lower bound for argument `i` induced by `pre.argBounds`. -/
def swArgLo (pre : StoreWorldEntryPre) (i : Nat) : Nat :=
  pre.argBounds.foldl (fun acc b => if b.1 == i then Nat.max acc b.2.1 else acc) 0

/-- Tightened upper bound for argument `i` induced by `pre.argBounds`, `readableSlices`,
`writableTables`, and `< 2^62` non-wrap headroom when `i` is a pointer argument. -/
def swArgHi (pre : StoreWorldEntryPre) (i : Nat) : Nat :=
  let h0 := if swIsPtrArg pre i then 2 ^ 62 - 1 else 2 ^ 64 - 1
  let h1 := pre.argBounds.foldl (fun acc b => if b.1 == i then Nat.min acc b.2.2 else acc) h0
  let h2 := pre.readableSlices.foldl (fun acc s => if s.2.1 == i then Nat.min acc s.2.2 else acc) h1
  pre.writableTables.foldl (fun acc t => if t.maskArgIdx == i then Nat.min acc t.maxMask else acc) h2

/-- Concrete constructive witness value for argument `i ∈ {0, 1, 2, 3}` (prefers distinct
non-overlapping concrete addresses `0x100000 * (i + 1)` for pointer arguments whenever admitted). -/
def swWitnessArgVal (pre : StoreWorldEntryPre) (i : Nat) : Nat :=
  let lo := swArgLo pre i
  let hi := swArgHi pre i
  let pref := (i + 1) * 0x100000
  if swIsPtrArg pre i && decide (lo ≤ pref) && decide (pref ≤ hi) then pref else lo

/-- **Decidable Constructive Non-Vacuity Checker (`checkSWEntryPreSat`)**:
Checks that every `readableConst`, `writableConst`, `readableSlices`, `writableTables`, and
`argBounds` clause in `pre : StoreWorldEntryPre` is mutually consistent and realizable without
64-bit wraparound or conflicting bounds! -/
def checkSWEntryPreSat (pre : StoreWorldEntryPre) : Bool :=
  pre.readableConst.all (fun p => decide (p.2 < 2 ^ 62)) &&
  pre.writableConst.all (fun p => decide (p.2 < 2 ^ 62)) &&
  pre.readableSlices.all (fun s => decide (s.2.2 < 2 ^ 62)) &&
  pre.writableTables.all (fun t =>
    decide (t.strideShift < 30) && decide ((t.maxMask + 1) * (2 ^ t.strideShift) < 2 ^ 62)) &&
  pre.argBounds.all (fun b =>
    decide (b.2.1 ≤ b.2.2) && (decide (b.1 < 4) || decide (b.2.1 == 0))) &&
  decide (swArgLo pre 0 ≤ swArgHi pre 0) &&
  decide (swArgLo pre 1 ≤ swArgHi pre 1) &&
  decide (swArgLo pre 2 ≤ swArgHi pre 2) &&
  decide (swArgLo pre 3 ≤ swArgHi pre 3)

private theorem swWitnessArgVal_bounds {pre : StoreWorldEntryPre} {i : Nat}
    (hle : swArgLo pre i ≤ swArgHi pre i) :
    swArgLo pre i ≤ swWitnessArgVal pre i ∧ swWitnessArgVal pre i ≤ swArgHi pre i := by
  dsimp only [swWitnessArgVal]
  by_cases hcond : (swIsPtrArg pre i && decide (swArgLo pre i ≤ (i + 1) * 0x100000) &&
      decide ((i + 1) * 0x100000 ≤ swArgHi pre i)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1.2, hcond.2⟩
  · simp only [hcond]
    exact ⟨Nat.le_refl _, hle⟩

private theorem swArgHi_le_init (pre : StoreWorldEntryPre) (i : Nat) :
    swArgHi pre i ≤ (if swIsPtrArg pre i then 2 ^ 62 - 1 else 2 ^ 64 - 1) := by
  unfold swArgHi
  exact Nat.le_trans (foldl_min_le _ _ _ _)
    (Nat.le_trans (foldl_min_le _ _ _ _) (foldl_min_le _ _ _ _))

private theorem swArgHi_le_2_64 (pre : StoreWorldEntryPre) (i : Nat) :
    swArgHi pre i < 2 ^ 64 := by
  have h := swArgHi_le_init pre i
  split at h <;> omega

private theorem swArgHi_ptr_lt (pre : StoreWorldEntryPre) (i : Nat) (hptr : swIsPtrArg pre i = true) :
    swArgHi pre i < 2 ^ 62 := by
  have h := swArgHi_le_init pre i
  rw [hptr] at h; simp only [↓reduceIte] at h; omega

private theorem swArgLo_ge_bound {pre : StoreWorldEntryPre} {b : Nat × Nat × Nat}
    (hb : b ∈ pre.argBounds) : b.2.1 ≤ swArgLo pre b.1 :=
  foldl_max_mem pre.argBounds (fun x => x.1 == b.1) (fun x => x.2.1) 0 hb (beq_self_eq_true _)

private theorem swArgHi_le_bound {pre : StoreWorldEntryPre} {b : Nat × Nat × Nat}
    (hb : b ∈ pre.argBounds) : swArgHi pre b.1 ≤ b.2.2 := by
  unfold swArgHi
  exact Nat.le_trans (foldl_min_le _ _ _ _)
    (Nat.le_trans (foldl_min_le _ _ _ _)
      (foldl_min_mem pre.argBounds (fun x => x.1 == b.1) (fun x => x.2.2) _ hb (beq_self_eq_true _)))

private theorem swArgHi_le_slice {pre : StoreWorldEntryPre} {s : Nat × Nat × Nat}
    (hs : s ∈ pre.readableSlices) : swArgHi pre s.2.1 ≤ s.2.2 := by
  unfold swArgHi
  exact Nat.le_trans (foldl_min_le _ _ _ _)
    (foldl_min_mem pre.readableSlices (fun x => x.2.1 == s.2.1) (fun x => x.2.2) _ hs (beq_self_eq_true _))

private theorem swArgHi_le_table {pre : StoreWorldEntryPre} {t : TableExtentSpec}
    (ht : t ∈ pre.writableTables) : swArgHi pre t.maskArgIdx ≤ t.maxMask := by
  unfold swArgHi
  exact foldl_min_mem pre.writableTables (fun x => x.maskArgIdx == t.maskArgIdx) (fun x => x.maxMask) _ ht (beq_self_eq_true _)

private theorem sw_argAt4_toNat (pre : StoreWorldEntryPre)
    (h0 : swArgLo pre 0 ≤ swArgHi pre 0) (h1 : swArgLo pre 1 ≤ swArgHi pre 1)
    (h2 : swArgLo pre 2 ≤ swArgHi pre 2) (h3 : swArgLo pre 3 ≤ swArgHi pre 3)
    (idx : Nat) :
    (argAt4 (BitVec.ofNat 64 (swWitnessArgVal pre 0)) (BitVec.ofNat 64 (swWitnessArgVal pre 1))
            (BitVec.ofNat 64 (swWitnessArgVal pre 2)) (BitVec.ofNat 64 (swWitnessArgVal pre 3)) idx).toNat =
    if idx < 4 then swWitnessArgVal pre idx else 0 := by
  match idx with
  | 0 =>
    have hlt : swWitnessArgVal pre 0 < 2 ^ 64 := Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h0).2 (swArgHi_le_2_64 pre 0)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | 1 =>
    have hlt : swWitnessArgVal pre 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h1).2 (swArgHi_le_2_64 pre 1)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | 2 =>
    have hlt : swWitnessArgVal pre 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h2).2 (swArgHi_le_2_64 pre 2)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | 3 =>
    have hlt : swWitnessArgVal pre 3 < 2 ^ 64 := Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h3).2 (swArgHi_le_2_64 pre 3)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | n + 4 => simp [argAt4, show ¬(n + 4 < 4) by omega]

private theorem sw_ptr_toNat_lt {pre : StoreWorldEntryPre}
    (h0 : swArgLo pre 0 ≤ swArgHi pre 0) (h1 : swArgLo pre 1 ≤ swArgHi pre 1)
    (h2 : swArgLo pre 2 ≤ swArgHi pre 2) (h3 : swArgLo pre 3 ≤ swArgHi pre 3)
    {idx : Nat} (hptr : swIsPtrArg pre idx = true) :
    (argAt4 (BitVec.ofNat 64 (swWitnessArgVal pre 0)) (BitVec.ofNat 64 (swWitnessArgVal pre 1))
            (BitVec.ofNat 64 (swWitnessArgVal pre 2)) (BitVec.ofNat 64 (swWitnessArgVal pre 3)) idx).toNat < 2 ^ 62 := by
  rw [sw_argAt4_toNat pre h0 h1 h2 h3 idx]
  match idx with
  | 0 => exact Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h0).2 (swArgHi_ptr_lt pre 0 hptr)
  | 1 => exact Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h1).2 (swArgHi_ptr_lt pre 1 hptr)
  | 2 => exact Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h2).2 (swArgHi_ptr_lt pre 2 hptr)
  | 3 => exact Nat.lt_of_le_of_lt (swWitnessArgVal_bounds h3).2 (swArgHi_ptr_lt pre 3 hptr)
  | n + 4 => simp [show ¬(n + 4 < 4) by omega]

/-- **Full Constructive Non-Vacuity Theorem (`checkSWEntryPreSat_sound_full`)**:
Whenever `checkSWEntryPreSat pre = true` (discharged by `rfl`!), constructively produces a
concrete aligned (`rsp0 % 16 = 8`), stack-disjoint (`StackMemDisjoint` for any
`stackLimit ≤ 2^60`), non-wrapping machine state satisfying `SWEntryPreSat pre init writable`! -/
theorem checkSWEntryPreSat_sound_full
    (pre : StoreWorldEntryPre) (stackLimit : Nat) (hstack : stackLimit ≤ 2 ^ 60)
    (h : checkSWEntryPreSat pre = true) :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      SWEntryPreSat pre init writable := by
  unfold checkSWEntryPreSat at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hrc, hwc⟩, hsl⟩, htbl⟩, hab⟩, h0⟩, h1⟩, h2⟩, h3⟩
  let a0 := BitVec.ofNat 64 (swWitnessArgVal pre 0)
  let a1 := BitVec.ofNat 64 (swWitnessArgVal pre 1)
  let a2 := BitVec.ofNat 64 (swWitnessArgVal pre 2)
  let a3 := BitVec.ofNat 64 (swWitnessArgVal pre 3)
  let writable : List MemRange :=
    pre.writableConst.map (fun p => (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2)) ++
    pre.writableTables.map (fun t =>
      (argAt4 a0 a1 a2 a3 t.baseArgIdx,
       BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * (2 ^ t.strideShift))))
  let readable : List MemRange :=
    pre.readableConst.map (fun p => (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2)) ++
    pre.readableSlices.map (fun s => (argAt4 a0 a1 a2 a3 s.1, argAt4 a0 a1 a2 a3 s.2.1)) ++
    writable
  let init : MemAbiInitState :=
    { rdi := a0, rsi := a1, rdx := a2, rcx := a3,
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      rsp0 := nonVacHighRsp0, retAddr := 0x400000#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      mem0 := emptyMem, readable := readable }
  have harg_le_hi : ∀ idx, (argAt4 a0 a1 a2 a3 idx).toNat ≤ swArgHi pre idx ∨ idx ≥ 4 := by
    intro idx
    rw [sw_argAt4_toNat pre h0 h1 h2 h3 idx]
    match idx with
    | 0 => exact Or.inl (swWitnessArgVal_bounds h0).2
    | 1 => exact Or.inl (swWitnessArgVal_bounds h1).2
    | 2 => exact Or.inl (swWitnessArgVal_bounds h2).2
    | 3 => exact Or.inl (swWitnessArgVal_bounds h3).2
    | _ + 4 => exact Or.inr (by omega)
  have hslice_len : ∀ s ∈ pre.readableSlices, (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 := by
    intro s hs
    rcases harg_le_hi s.2.1 with hle | hge
    · exact Nat.le_trans hle (swArgHi_le_slice hs)
    · rw [sw_argAt4_toNat pre h0 h1 h2 h3 s.2.1]; simp [show ¬(s.2.1 < 4) by omega]
  have htbl_mask : ∀ t ∈ pre.writableTables, (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ≤ t.maxMask := by
    intro t ht
    rcases harg_le_hi t.maskArgIdx with hle | hge
    · exact Nat.le_trans hle (swArgHi_le_table ht)
    · rw [sw_argAt4_toNat pre h0 h1 h2 h3 t.maskArgIdx]; simp [show ¬(t.maskArgIdx < 4) by omega]
  have hw_lt : ∀ r ∈ writable, r.1.toNat < 2 ^ 62 ∧ r.2.toNat < 2 ^ 62 := by
    intro r hr
    simp only [writable, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩
    · have hptr : swIsPtrArg pre p.1 = true := by
        unfold swIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        left; left; right; exact ⟨p, hp, rfl⟩
      have hsz : p.2 < 2 ^ 62 := hwc p hp
      refine ⟨sw_ptr_toNat_lt h0 h1 h2 h3 hptr, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsz
    · have hptr : swIsPtrArg pre t.baseArgIdx = true := by
        unfold swIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        right; exact ⟨t, ht, rfl⟩
      have hm_le := htbl_mask t ht
      have hprod_lt : (t.maxMask + 1) * 2 ^ t.strideShift < 2 ^ 62 := (htbl t ht).2
      have hspan_lt : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift < 2 ^ 62 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm_le 1)) hprod_lt
      refine ⟨sw_ptr_toNat_lt h0 h1 h2 h3 hptr, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hspan_lt
  have hr_lt : ∀ r ∈ readable, r.1.toNat < 2 ^ 62 ∧ r.2.toNat < 2 ^ 62 := by
    intro r hr
    simp only [readable, List.mem_append, List.mem_map] at hr
    rcases hr with (⟨p, hp, rfl⟩ | ⟨s, hs, rfl⟩) | hwmem
    · have hptr : swIsPtrArg pre p.1 = true := by
        unfold swIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        left; left; left; exact ⟨p, hp, rfl⟩
      have hsz : p.2 < 2 ^ 62 := hrc p hp
      refine ⟨sw_ptr_toNat_lt h0 h1 h2 h3 hptr, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsz
    · have hptr : swIsPtrArg pre s.1 = true := by
        unfold swIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        left; right; exact ⟨s, hs, rfl⟩
      have hlen_le := hslice_len s hs
      have hmax_lt : s.2.2 < 2 ^ 62 := hsl s hs
      exact ⟨sw_ptr_toNat_lt h0 h1 h2 h3 hptr, Nat.lt_of_le_of_lt hlen_le hmax_lt⟩
    · exact hw_lt r hwmem
  refine ⟨init, writable, nonVacHighRsp0_aligned, stackMemDisjoint_highStack hstack hr_lt hw_lt, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hmem : (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ readable := by
      simp only [readable, List.mem_append, List.mem_map]
      left; left; exact ⟨p, hp, rfl⟩
    rcases hr_lt _ hmem with ⟨h1', h2'⟩
    exact ⟨hrc p hp, spanInRanges_of_mem (noWrapB_of_lt_2_62 h1' h2') hmem⟩
  · intro p hp
    have hwmem : (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ writable := by
      simp only [writable, List.mem_append, List.mem_map]
      left; exact ⟨p, hp, rfl⟩
    have hrmem : (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ readable := by
      simp only [readable, List.mem_append]; right; exact hwmem
    rcases hw_lt _ hwmem with ⟨h1', h2'⟩
    have hnw := noWrapB_of_lt_2_62 h1' h2'
    exact ⟨hwc p hp, spanInRanges_of_mem hnw hrmem, spanInRanges_of_mem hnw hwmem⟩
  · intro s hs
    have hmem : (argAt4 a0 a1 a2 a3 s.1, argAt4 a0 a1 a2 a3 s.2.1) ∈ readable := by
      simp only [readable, List.mem_append, List.mem_map]
      left; right; exact ⟨s, hs, rfl⟩
    rcases hr_lt _ hmem with ⟨h1', h2'⟩
    exact ⟨hsl s hs, hslice_len s hs, spanInRanges_of_mem (noWrapB_of_lt_2_62 h1' h2') hmem⟩
  · intro t ht
    have hwmem : (argAt4 a0 a1 a2 a3 t.baseArgIdx,
        BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)) ∈ writable := by
      simp only [writable, List.mem_append, List.mem_map]
      right; exact ⟨t, ht, rfl⟩
    have hrmem : (argAt4 a0 a1 a2 a3 t.baseArgIdx,
        BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)) ∈ readable := by
      simp only [readable, List.mem_append]; right; exact hwmem
    rcases hw_lt _ hwmem with ⟨h1', h2'⟩
    have hnw := noWrapB_of_lt_2_62 h1' h2'
    exact ⟨(htbl t ht).1, htbl_mask t ht, (htbl t ht).2,
      spanInRanges_of_mem hnw hrmem, spanInRanges_of_mem hnw hwmem⟩
  · intro b hb
    rcases hab b hb with ⟨hlo_hi, hidx_ok⟩
    rw [sw_argAt4_toNat pre h0 h1 h2 h3 b.1]
    rcases hidx_ok with hlt4 | hlo0
    · simp only [hlt4, ↓reduceIte]
      have hbounds : swArgLo pre b.1 ≤ swWitnessArgVal pre b.1 ∧ swWitnessArgVal pre b.1 ≤ swArgHi pre b.1 := by
        match hb1 : b.1 with
        | 0 => exact swWitnessArgVal_bounds h0
        | 1 => exact swWitnessArgVal_bounds h1
        | 2 => exact swWitnessArgVal_bounds h2
        | 3 => exact swWitnessArgVal_bounds h3
        | _ + 4 => omega
      exact ⟨Nat.le_trans (swArgLo_ge_bound hb) hbounds.1, Nat.le_trans hbounds.2 (swArgHi_le_bound hb)⟩
    · by_cases hlt4 : b.1 < 4
      · simp only [hlt4, ↓reduceIte]
        have hbounds : swArgLo pre b.1 ≤ swWitnessArgVal pre b.1 ∧ swWitnessArgVal pre b.1 ≤ swArgHi pre b.1 := by
          match hb1 : b.1 with
          | 0 => exact swWitnessArgVal_bounds h0
          | 1 => exact swWitnessArgVal_bounds h1
          | 2 => exact swWitnessArgVal_bounds h2
          | 3 => exact swWitnessArgVal_bounds h3
          | _ + 4 => omega
        exact ⟨Nat.le_trans (swArgLo_ge_bound hb) hbounds.1, Nat.le_trans hbounds.2 (swArgHi_le_bound hb)⟩
      · simp only [hlt4, ↓reduceIte]
        exact ⟨by omega, Nat.zero_le _⟩

/-- **Constructive Non-Vacuity Theorem (`checkSWEntryPreSat_sound`)**:
Whenever `checkSWEntryPreSat pre = true` (discharged by `rfl`!), `SWEntryPreSat pre` is
constructively inhabited (`∃ init writable, SWEntryPreSat pre init writable`)! -/
theorem checkSWEntryPreSat_sound
    (pre : StoreWorldEntryPre) (h : checkSWEntryPreSat pre = true) :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      SWEntryPreSat pre init writable := by
  rcases checkSWEntryPreSat_sound_full pre 4096 (by decide) h with ⟨init, writable, _, _, hpre⟩
  exact ⟨init, writable, hpre⟩

/-- Abstract value tracked per stack slot during `checkStoreWorldSafe`. -/
inductive SWAbsVal where
  | top
  | constVal     (v : BitVec 64)
  | entryArg     (idx : Nat)
  | range        (lo hi : Nat)
  | ptrPlusConst (baseArg : Nat) (off : Nat)
  | tblIdx       (tblIdx : Nat)
  | tblByteOff   (tblIdx : Nat)
  | tblEntryPtr  (tblIdx : Nat)
  | tblEntryPlus (tblIdx : Nat) (off : Nat)
  deriving DecidableEq, Repr

/-- Relational/span facts tracked during `checkStoreWorldSafe`. -/
inductive SWAbsFact where
  | constLe        (c : Nat) (slot : Nat)
  | slotLeConst    (slot : Nat) (c : Nat)
  | sumConstLeSlot (s1 : Nat) (c : Nat) (s2 : Nat)
  | eqSumConst     (dst : Nat) (src : Nat) (c : Nat)
  | rSpanConst     (ptrSlot : Nat) (minBytes : Nat)
  | wSpanConst     (ptrSlot : Nat) (minBytes : Nat)
  | rSpanSlot      (ptrSlot : Nat) (lenSlot : Nat)
  deriving DecidableEq, Repr

/-- Abstract state for `checkStoreWorldSafe`, including path-sensitive linear `worldLive`. -/
structure SWAbsState where
  worldLive  : Bool
  slots      : List (Nat × SWAbsVal)
  facts      : List SWAbsFact
  guardTrue  : List (Nat × List SWAbsFact)
  guardFalse : List (Nat × List SWAbsFact)
  deriving DecidableEq, Repr

def getSWAbsSlot (st : SWAbsState) (s : Nat) : SWAbsVal :=
  match st.slots.find? (fun p => p.1 == s) with
  | some (_, v) => v
  | none => .top

def swFactMentions (s : Nat) : SWAbsFact → Bool
  | .constLe _ k => k == s
  | .slotLeConst k _ => k == s
  | .sumConstLeSlot s1 _ s2 => s1 == s || s2 == s
  | .eqSumConst d src _ => d == s || src == s
  | .rSpanConst p _ => p == s
  | .wSpanConst p _ => p == s
  | .rSpanSlot p l => p == s || l == s

def addSWFactUnique (f : SWAbsFact) (fs : List SWAbsFact) : List SWAbsFact :=
  if fs.contains f then fs else f :: fs

def mergeSWFacts (newFs acc : List SWAbsFact) : List SWAbsFact :=
  newFs.foldl (fun a f => addSWFactUnique f a) acc

def getSWGuardTrue (st : SWAbsState) (flag : Nat) : List SWAbsFact :=
  match st.guardTrue.find? (fun p => p.1 == flag) with
  | some (_, fs) => fs
  | none => []

def getSWGuardFalse (st : SWAbsState) (flag : Nat) : List SWAbsFact :=
  match st.guardFalse.find? (fun p => p.1 == flag) with
  | some (_, fs) => fs
  | none => []

def setSWGuardMap (m : List (Nat × List SWAbsFact)) (flag : Nat) (fs : List SWAbsFact) :
    List (Nat × List SWAbsFact) :=
  let cleaned := m.filter (fun p => p.1 != flag)
  if fs.isEmpty then cleaned else (flag, fs) :: cleaned

def invalidateSWSlot (st : SWAbsState) (dst : Nat) : SWAbsState :=
  { worldLive := st.worldLive,
    slots := st.slots.filter (fun p => p.1 != dst),
    facts := st.facts.filter (fun f => !swFactMentions dst f),
    guardTrue := (st.guardTrue.filter (fun p => p.1 != dst)).map
      (fun p => (p.1, p.2.filter (fun f => !swFactMentions dst f))),
    guardFalse := (st.guardFalse.filter (fun p => p.1 != dst)).map
      (fun p => (p.1, p.2.filter (fun f => !swFactMentions dst f))) }

def setSWAbsSlotVal (st : SWAbsState) (dst : Nat) (v : SWAbsVal) : SWAbsState :=
  let st1 := invalidateSWSlot st dst
  match v with
  | .top => st1
  | _ => { st1 with slots := (dst, v) :: st1.slots }

def addSWFacts (st : SWAbsState) (fs : List SWAbsFact) : SWAbsState :=
  { st with facts := mergeSWFacts fs st.facts }

def getSWConstNat (st : SWAbsState) (s : Nat) : Option Nat :=
  match getSWAbsSlot st s with
  | .constVal v => some v.toNat
  | _ => none

def getSWLowerBound (st : SWAbsState) (s : Nat) : Nat :=
  let fromSlot := match getSWAbsSlot st s with
    | .constVal v => v.toNat
    | .range lo _ => lo
    | _ => 0
  st.facts.foldl (fun acc f =>
    match f with
    | .constLe c k => if k == s then Nat.max acc c else acc
    | _ => acc) fromSlot

def getSWUpperBound (st : SWAbsState) (s : Nat) : Option Nat :=
  let fromSlot := match getSWAbsSlot st s with
    | .constVal v => some v.toNat
    | .range _ hi => some hi
    | _ => none
  st.facts.foldl (fun acc f =>
    match f with
    | .slotLeConst k c => if k == s then optMinNat acc (some c) else acc
    | _ => acc) fromSlot

def isTblEntryVal (pre : StoreWorldEntryPre) (v : SWAbsVal) (tblIdx : Nat) : Bool :=
  match v with
  | .tblEntryPtr ti => ti == tblIdx
  | .entryArg i =>
    match pre.writableTables[tblIdx]? with
    | some t => t.baseArgIdx == i
    | none => false
  | _ => false

def findTblIdxForBaseVal (pre : StoreWorldEntryPre) (v : SWAbsVal) : Option Nat :=
  match v with
  | .tblEntryPtr ti => if ti < pre.writableTables.length then some ti else none
  | .entryArg i => pre.writableTables.findIdx? (fun t => t.baseArgIdx == i)
  | _ => none

/-- Check whether `ptrSlot` has a readable span covering at least `needBytes`. -/
def checkSWRConstCover (st : SWAbsState) (ptrSlot : Nat) (needBytes : Nat) : Bool :=
  st.facts.any fun f =>
    match f with
    | .rSpanConst p m => p == ptrSlot && needBytes ≤ m
    | .rSpanSlot p l => p == ptrSlot && needBytes ≤ getSWLowerBound st l
    | _ => false

/-- Check whether `ptrSlot` has a writable span covering at least `needBytes`. -/
def checkSWWConstCover (st : SWAbsState) (ptrSlot : Nat) (needBytes : Nat) : Bool :=
  st.facts.any fun f =>
    match f with
    | .wSpanConst p m => p == ptrSlot && needBytes ≤ m
    | _ => false

/-- Upper-bound check helper for `checkSWLoadSafe`. -/
def checkSWLoadByHi (pre : StoreWorldEntryPre) (st : SWAbsState) (bw base idx : Nat) : Bool :=
  match getSWUpperBound st idx with
  | none => false
  | some idxHi =>
    let need := idxHi + bw
    if checkSWRConstCover st base need then true
    else
      match getSWAbsSlot st base with
      | .tblEntryPtr tblIdx =>
        match pre.writableTables[tblIdx]? with
        | some t => need ≤ 2 ^ t.strideShift
        | none => false
      | .tblEntryPlus tblIdx off =>
        match pre.writableTables[tblIdx]? with
        | some t => off + need ≤ 2 ^ t.strideShift
        | none => false
      | .ptrPlusConst bArg off =>
        st.slots.any fun p =>
          getSWAbsSlot st p.1 == SWAbsVal.entryArg bArg && checkSWRConstCover st p.1 (off + need)
      | _ =>
        match findTblIdxForBaseVal pre (getSWAbsSlot st base) with
        | some tblIdx =>
          match pre.writableTables[tblIdx]? with
          | some t => need ≤ 2 ^ t.strideShift
          | none => false
        | none => false

/-- Reflective read authorization checker (`load` / `loadBE`). -/
def checkSWLoadSafe (pre : StoreWorldEntryPre) (st : SWAbsState)
    (rc : MemRegionClass) (w : LoadWidth) (base idx : Nat) : Bool :=
  if rc != .ram then false
  else
    let bw := w.byteWidth
    if checkSWLoadByHi pre st bw base idx then true
    else
      -- Dynamic index bounded relative to a slice length (`base` = slice ptr or `base` = `ptrPlusConst bArg off`)
      match getSWAbsSlot st base with
      | .ptrPlusConst bArg off =>
        st.slots.any fun p =>
          getSWAbsSlot st p.1 == SWAbsVal.entryArg bArg &&
          st.facts.any fun f =>
            match f with
            | .rSpanSlot bp bl =>
              bp == p.1 &&
              st.facts.any fun g =>
                match g with
                | .sumConstLeSlot s1 c1 s2 =>
                  s1 == idx && bw ≤ c1 &&
                  ((s2 == bl && off + c1 ≤ c1) ||
                   st.facts.any fun h =>
                     match h with
                     | .sumConstLeSlot l1 c2 l2 => l1 == s2 && l2 == bl && off ≤ c2
                     | _ => false)
                | _ => false
            | _ => false
      | _ =>
        st.facts.any fun f =>
          match f with
          | .rSpanSlot p lenS =>
            p == base &&
            st.facts.any fun g =>
              match g with
              | .sumConstLeSlot s1 c s2 => s1 == idx && s2 == lenS && bw ≤ c
              | _ => false
          | _ => false

/-- Reflective write authorization checker (`store` / `storeBE`).
Requires `rc == .ram`, live linear `World` token (`st.worldLive == true`), and
target span inside `writable` (`wSpanConst` or `writableTables`). -/
def checkSWStoreSafe (pre : StoreWorldEntryPre) (st : SWAbsState)
    (rc : MemRegionClass) (w : StoreWidth) (base idx : Nat) : Bool :=
  if rc != .ram || !st.worldLive then false
  else
    let bw := w.byteWidth
    match getSWUpperBound st idx with
    | none => false
    | some idxHi =>
      let need := idxHi + bw
      if checkSWWConstCover st base need then true
      else
        match getSWAbsSlot st base with
        | .tblEntryPtr tblIdx =>
          match pre.writableTables[tblIdx]? with
          | some t => need ≤ 2 ^ t.strideShift
          | none => false
        | .tblEntryPlus tblIdx off =>
          match pre.writableTables[tblIdx]? with
          | some t => off + need ≤ 2 ^ t.strideShift
          | none => false
        | .ptrPlusConst bArg off =>
          st.slots.any fun p =>
            getSWAbsSlot st p.1 == SWAbsVal.entryArg bArg && checkSWWConstCover st p.1 (off + need)
        | _ =>
          match findTblIdxForBaseVal pre (getSWAbsSlot st base) with
          | some tblIdx =>
            match pre.writableTables[tblIdx]? with
            | some t => need ≤ 2 ^ t.strideShift
            | none => false
          | none => false

/-- Check a readable slice argument `(ptrSlot, lenSlot, maxLen)` for callee preconditions. -/
def checkSWSliceArg (pre : StoreWorldEntryPre) (st : SWAbsState) (ptrSlot lenSlot maxLen : Nat) : Bool :=
  match getSWUpperBound st lenSlot with
  | none => false
  | some hi =>
    if !(hi ≤ maxLen) then false
    else if st.facts.contains (.rSpanSlot ptrSlot lenSlot) then true
    else if checkSWRConstCover st ptrSlot hi then true
    else
      match getSWAbsSlot st ptrSlot with
      | .tblEntryPtr tblIdx =>
        match pre.writableTables[tblIdx]? with
        | some t => hi ≤ 2 ^ t.strideShift
        | none => false
      | .tblEntryPlus tblIdx off =>
        match pre.writableTables[tblIdx]? with
        | some t => off + hi ≤ 2 ^ t.strideShift
        | none => false
      | .ptrPlusConst bArg off =>
        st.slots.any fun p =>
          getSWAbsSlot st p.1 == SWAbsVal.entryArg bArg &&
          st.facts.any fun f =>
            match f with
            | .rSpanSlot bp bl =>
              bp == p.1 &&
              ((off + hi ≤ getSWLowerBound st bl) ||
               st.facts.any fun g =>
                 match g with
                 | .sumConstLeSlot s1 c s2 => s1 == lenSlot && s2 == bl && off ≤ c
                 | _ => false)
            | _ => false
      | _ => false

/-- Check a callee's `EntryExtentPre` against the current `SWAbsState`. -/
def checkSWCallPre (pre : StoreWorldEntryPre) (st : SWAbsState)
    (args : List Nat) (cpre : EntryExtentPre) : Bool :=
  (args.length ≤ 4) &&
  cpre.readableConst.all (fun p =>
    match args[p.1]? with
    | some s => p.2 < 2 ^ 62 && checkSWRConstCover st s p.2
    | none => false) &&
  cpre.writableConst.isEmpty &&
  cpre.readableSlices.all (fun s =>
    match args[s.1]?, args[s.2.1]? with
    | some pS, some lS => s.2.2 < 2 ^ 62 && checkSWSliceArg pre st pS lS s.2.2
    | _, _ => false) &&
  cpre.readableTables.isEmpty &&
  cpre.argBounds.all (fun b =>
    match args[b.1]? with
    | some s =>
      b.2.1 ≤ getSWLowerBound st s &&
      (match getSWUpperBound st s with | some hi => hi ≤ b.2.2 | none => false)
    | none => false)

/-- Check that `ptrSlot` covers `[env ptrSlot, env ptrSlot + need)` in BOTH `readable` AND `writable`
(via `writableConst`, `ptrPlusConst`, or `writableTables`). -/
def checkSWWConstCoverWithTbl (pre : StoreWorldEntryPre) (st : SWAbsState)
    (ptrSlot need : Nat) : Bool :=
  if checkSWWConstCover st ptrSlot need && checkSWRConstCover st ptrSlot need then true
  else
    match getSWAbsSlot st ptrSlot with
    | .ptrPlusConst bArg off =>
      st.slots.any fun p =>
        getSWAbsSlot st p.1 == SWAbsVal.entryArg bArg &&
        checkSWWConstCover st p.1 (off + need) &&
        checkSWRConstCover st p.1 (off + need)
    | .tblEntryPtr tblIdx =>
      match pre.writableTables[tblIdx]? with
      | some t => need ≤ 2 ^ t.strideShift
      | none => false
    | .tblEntryPlus tblIdx off =>
      match pre.writableTables[tblIdx]? with
      | some t => off + need ≤ 2 ^ t.strideShift
      | none => false
    | _ =>
      match findTblIdxForBaseVal pre (getSWAbsSlot st ptrSlot) with
      | some tblIdx =>
        match pre.writableTables[tblIdx]? with
        | some t => need ≤ 2 ^ t.strideShift
        | none => false
      | none => false

/-- Check that `(baseSlot, maskSlot)` satisfies a callee's `TableExtentSpec` inside one of the
caller's declared `pre.writableTables`. -/
def checkSWWritableTableArg (pre : StoreWorldEntryPre) (st : SWAbsState)
    (baseSlot maskSlot : Nat) (ct : TableExtentSpec) : Bool :=
  (ct.strideShift < 30) &&
  ((ct.maxMask + 1) * 2 ^ ct.strideShift < 2 ^ 62) &&
  pre.writableTables.any fun t =>
    (getSWAbsSlot st baseSlot == .entryArg t.baseArgIdx) &&
    (getSWAbsSlot st maskSlot == .entryArg t.maskArgIdx) &&
    (ct.strideShift == t.strideShift) &&
    (t.maxMask ≤ ct.maxMask)

/-- Check a mutable `StoreWorldCallee`'s `StoreWorldEntryPre` against the caller's `SWAbsState`:
enforces live linear `World` token whenever the callee may write, verifies every callee
`writableConst` / `writableTables` extent lies strictly inside the caller's declared writable
regions, and checks all `readableConst` / `readableSlices` / `argBounds`. -/
def checkSWCallSWPre (pre : StoreWorldEntryPre) (st : SWAbsState)
    (args : List Nat) (cpre : StoreWorldEntryPre) : Bool :=
  let calleeWrites := cpre.hasWorldToken || !cpre.writableConst.isEmpty || !cpre.writableTables.isEmpty
  (args.length ≤ 4) &&
  (!calleeWrites || st.worldLive) &&
  cpre.readableConst.all (fun p =>
    match args[p.1]? with
    | some s => p.2 < 2 ^ 62 && (checkSWRConstCover st s p.2 || checkSWWConstCoverWithTbl pre st s p.2)
    | none => false) &&
  cpre.writableConst.all (fun p =>
    match args[p.1]? with
    | some s => p.2 < 2 ^ 62 && checkSWWConstCoverWithTbl pre st s p.2
    | none => false) &&
  cpre.readableSlices.all (fun s =>
    match args[s.1]?, args[s.2.1]? with
    | some pS, some lS => s.2.2 < 2 ^ 62 && checkSWSliceArg pre st pS lS s.2.2
    | _, _ => false) &&
  cpre.writableTables.all (fun ct =>
    match args[ct.baseArgIdx]?, args[ct.maskArgIdx]? with
    | some baseS, some maskS => checkSWWritableTableArg pre st baseS maskS ct
    | _, _ => false) &&
  cpre.argBounds.all (fun b =>
    match args[b.1]? with
    | some s =>
      b.2.1 ≤ getSWLowerBound st s &&
      (match getSWUpperBound st s with | some hi => hi ≤ b.2.2 | none => false)
    | none => false)

/-- Join two `SWAbsVal`s across `ifNz` branches, upgrading `(entryArg base, tblEntryPtr ti)`
to `tblEntryPtr ti`. -/
def joinSWAbsVal (pre : StoreWorldEntryPre) (v1 v2 : SWAbsVal) : SWAbsVal :=
  if v1 == v2 then v1
  else
    match v1, v2 with
    | .constVal a, .constVal b => .range (Nat.min a.toNat b.toNat) (Nat.max a.toNat b.toNat)
    | .constVal a, .range lo hi => .range (Nat.min a.toNat lo) (Nat.max a.toNat hi)
    | .range lo hi, .constVal b => .range (Nat.min lo b.toNat) (Nat.max hi b.toNat)
    | .range lo1 hi1, .range lo2 hi2 => .range (Nat.min lo1 lo2) (Nat.max hi1 hi2)
    | _, _ =>
      match findTblIdxForBaseVal pre v1, findTblIdxForBaseVal pre v2 with
      | some ti1, some ti2 => if ti1 == ti2 then .tblEntryPtr ti1 else .top
      | _, _ => .top

/-- Join two `SWAbsState`s after `ifNz` (requiring identical `worldLive` for linear discipline!). -/
def joinSWAbsState (pre : StoreWorldEntryPre) (stT stE : SWAbsState) : Option SWAbsState :=
  if stT.worldLive != stE.worldLive then none
  else
    let commonSlots := stT.slots.filterMap fun p =>
      let jv := joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1)
      match jv with
      | .top => none
      | v => some (p.1, v)
    let commonFacts := stT.facts.filter (fun f => stE.facts.contains f)
    some { worldLive := stT.worldLive,
           slots := commonSlots,
           facts := commonFacts,
           guardTrue := [],
           guardFalse := [] }

/-- Abstract transfer for `binOp` (tracking table addressing, slice offsets, and branch guards). -/
def swTransferBinOp (pre : StoreWorldEntryPre) (st : SWAbsState)
    (op : ScalarBinOp) (dst lhs rhs : Nat) : SWAbsState :=
  let vL := getSWAbsSlot st lhs
  let vR := getSWAbsSlot st rhs
  let cL := getSWConstNat st lhs
  let cR := getSWConstNat st rhs
  let hiL := getSWUpperBound st lhs
  let hiR := getSWUpperBound st rhs
  let resVal : SWAbsVal :=
    match op with
    | .band =>
      match pre.writableTables.findIdx? (fun t => vR == SWAbsVal.entryArg t.maskArgIdx || vL == SWAbsVal.entryArg t.maskArgIdx) with
      | some tblIdx => .tblIdx tblIdx
      | none =>
        match cR with
        | some m => .range 0 m
        | none => match cL with | some m => .range 0 m | none => .top
    | .shl =>
      match vL, cR with
      | .tblIdx tblIdx, some sh =>
        match pre.writableTables[tblIdx]? with
        | some t => if t.strideShift == sh then .tblByteOff tblIdx else .top
        | none => .top
      | .range lo hi, some sh =>
        if sh < 62 && hi * (2 ^ sh) < 2 ^ 62 then
          .range (lo * (2 ^ sh)) (hi * (2 ^ sh))
        else .top
      | .constVal c, some sh =>
        if sh < 62 && c.toNat * (2 ^ sh) < 2 ^ 62 then
          .range (c.toNat * (2 ^ sh)) (c.toNat * (2 ^ sh))
        else .top
      | _, _ => .top
    | .shr =>
      -- Logical shift right by a constant: `x >>> (sh % 64)` is `x / 2 ^ (sh % 64)`.
      match cR, hiL with
      | some sh, some h => .range (getSWLowerBound st lhs / 2 ^ (sh % 64)) (h / 2 ^ (sh % 64))
      | _, _ => .top
    | .mul =>
      match cL, cR with
      | _, some c =>
        match hiL with
        | some h => if h * c < 2 ^ 62 then .range (getSWLowerBound st lhs * c) (h * c) else .top
        | none => .top
      | some c, _ =>
        match hiR with
        | some h => if c * h < 2 ^ 62 then .range (c * getSWLowerBound st rhs) (c * h) else .top
        | none => .top
      | none, none => .top
    | .add =>
      match vL, vR, cL, cR with
      | .entryArg bArg, .tblByteOff tblIdx, _, _ =>
        match pre.writableTables[tblIdx]? with
        | some t => if t.baseArgIdx == bArg then .tblEntryPtr tblIdx else .top
        | none => .top
      | .tblByteOff tblIdx, .entryArg bArg, _, _ =>
        match pre.writableTables[tblIdx]? with
        | some t => if t.baseArgIdx == bArg then .tblEntryPtr tblIdx else .top
        | none => .top
      | .tblEntryPtr tblIdx, _, _, some c =>
        match pre.writableTables[tblIdx]? with
        | some t => if c ≤ 2 ^ t.strideShift then .tblEntryPlus tblIdx c else .top
        | none => .top
      | .entryArg bArg, _, _, some c =>
        -- An argument with a known upper bound is a number (a length), not a buffer base.
        match hiL with
        | some h =>
          if h + c < 2 ^ 62 then .range (getSWLowerBound st lhs + c) (h + c)
          else if c < 2 ^ 62 then .ptrPlusConst bArg c else .top
        | none => if c < 2 ^ 62 then .ptrPlusConst bArg c else .top
      | _, _, _, some c =>
        match hiL with
        | some h => if h + c < 2 ^ 62 then .range (getSWLowerBound st lhs + c) (h + c) else .top
        | none => .top
      | _, _, some c, _ =>
        match hiR with
        | some h => if c + h < 2 ^ 62 then .range (c + getSWLowerBound st rhs) (c + h) else .top
        | none => .top
      | _, _, _, _ => .top
    | _ => .top
  let extraFacts : List SWAbsFact :=
    match op with
    | .add =>
      if dst != lhs then
        match cR, hiL with
        | some c, some h => if h + c < 2 ^ 62 then [.eqSumConst dst lhs c] else []
        | _, _ => []
      else []
    | _ => []
  let gTrue : List SWAbsFact :=
    if dst == lhs || dst == rhs then []
    else
      match op with
      | .ult =>
        -- `lhs < rhs`
        (match cR with | some c => if c > 0 then [.slotLeConst lhs (c - 1)] else [] | none => []) ++
        (match cL with | some c => [.constLe (c + 1) rhs] | none => [])
      | .ule =>
        (match cR with | some c => [.slotLeConst lhs c] | none => []) ++
        (match cL with | some c => [.constLe c rhs] | none => []) ++
        [.sumConstLeSlot lhs 0 rhs]
      | .band =>
        -- `a &&& b ≠ 0` implies `a ≠ 0` and `b ≠ 0`: both flags' guard facts hold.
        (getSWGuardTrue st lhs ++ getSWGuardTrue st rhs).filter (fun f => !swFactMentions dst f)
      | .eq =>
        (match cR with | some c => [.constLe c lhs, .slotLeConst lhs c] | none => []) ++
        (match cL with | some c => [.constLe c rhs, .slotLeConst rhs c] | none => [])
      | _ => []
  let gFalse : List SWAbsFact :=
    if dst == lhs || dst == rhs then []
    else
      match op with
      | .ult =>
        -- `!(lhs < rhs)` ↔ `rhs ≤ lhs`
        let f1 := match cR with | some c => [.constLe c lhs] | none => []
        let f2 := match cL with | some c => [.slotLeConst rhs c] | none => []
        let f3 := st.facts.filterMap fun f =>
          match f with
          | .eqSumConst d src c => if d == rhs && src != dst then some (.sumConstLeSlot src c lhs) else none
          | _ => none
        f1 ++ f2 ++ f3
      | .ule =>
        -- `!(lhs ≤ rhs)` ↔ `rhs + 1 ≤ lhs`
        (match cR with | some c => [.constLe (c + 1) lhs] | none => []) ++
        (match cL with | some c => if c > 0 then [.slotLeConst rhs (c - 1)] else [] | none => [])
      | _ => []
  let st1 := setSWAbsSlotVal st dst resVal
  let st2 := addSWFacts st1 extraFacts
  { st2 with
    guardTrue := setSWGuardMap st2.guardTrue dst gTrue,
    guardFalse := setSWGuardMap st2.guardFalse dst gFalse }

/-- One round of consequences of slot-to-slot facts: from `s + c ≤ k` and `k ≤ h` conclude
`s ≤ h - c`. Applied on entry to the taken branch of an `ifNz`, where the guard's facts become
available together (e.g. `len ≤ max` and `max ≤ 4096` give `len ≤ 4096`). -/
def saturateSWFacts (st : SWAbsState) : SWAbsState :=
  addSWFacts st (st.facts.filterMap fun f =>
    match f with
    | .sumConstLeSlot s c k =>
      match getSWUpperBound st k with
      | some h => some (.slotLeConst s (h - c))
      | none => none
    | _ => none)

/-- Drop all slot facts/values modified by a loop body so loop invariants are sound. -/
def dropModifiedSWSlots (st : SWAbsState) (stmt : StoreWorldStmt) (numSlots : Nat) : SWAbsState :=
  (List.range numSlots).foldl (fun acc s =>
    if swSlotNotWritten s stmt then acc else invalidateSWSlot acc s) st

/-- Reflective statement safety checker with linear `World` discipline and mutable `StoreWorld`
callee precondition checking (`swPreMap`). -/
def checkSWStmtSafe (numSlots : Nat) (linkTable : List LinkEntry)
    (pre : StoreWorldEntryPre) (stmt : StoreWorldStmt) (st : SWAbsState)
    (swPreMap : List (Nat × StoreWorldEntryPre) := []) : Option SWAbsState :=
  match stmt with
  | .nop => some st
  | .setConst dst imm =>
    if dst < numSlots then some (setSWAbsSlotVal st dst (.constVal imm)) else none
  | .copy dst src =>
    if dst < numSlots && src < numSlots then
      if dst == src then some st
      else
        let v := getSWAbsSlot st src
        let st1 := setSWAbsSlotVal st dst v
        let copiedFacts := st.facts.filterMap fun f =>
          match f with
          | .rSpanConst p m => if p == src then some (.rSpanConst dst m) else none
          | .wSpanConst p m => if p == src then some (.wSpanConst dst m) else none
          | .rSpanSlot p l => if p == src && l != dst then some (.rSpanSlot dst l) else none
          | .constLe c k => if k == src then some (.constLe c dst) else none
          | .slotLeConst k c => if k == src then some (.slotLeConst dst c) else none
          | _ => none
        some (addSWFacts st1 copiedFacts)
    else none
  | .binOp op dst lhs rhs =>
    if dst < numSlots && lhs < numSlots && rhs < numSlots then
      some (swTransferBinOp pre st op dst lhs rhs)
    else none
  | .load rc lw dst base idx =>
    if dst < numSlots && base < numSlots && idx < numSlots && checkSWLoadSafe pre st rc lw base idx then
      let resV := match lw with
        | .u8 => .range 0 255
        | .u16 => .range 0 65535
        | .u32 => .range 0 4294967295
        | .u64 => .top
      some (setSWAbsSlotVal st dst resV)
    else none
  | .loadBE rc lw dst base idx =>
    if dst < numSlots && base < numSlots && idx < numSlots && checkSWLoadSafe pre st rc lw base idx then
      let resV := match lw with
        | .u8 => .range 0 255
        | .u16 => .range 0 65535
        | .u32 => .range 0 4294967295
        | .u64 => .top
      some (setSWAbsSlotVal st dst resV)
    else none
  | .store rc sw base idx val =>
    if base < numSlots && idx < numSlots && val < numSlots && checkSWStoreSafe pre st rc sw base idx then
      some st
    else none
  | .storeBE rc sw base idx val =>
    if base < numSlots && idx < numSlots && val < numSlots && checkSWStoreSafe pre st rc sw base idx then
      some st
    else none
  | .call dst cIdx _ args =>
    if dst < numSlots && args.all (· < numSlots) then
      match linkTable[cIdx]? with
      | none => none
      | some e =>
        match e.contract.entryPre with
        | none => none
        | some cpre =>
          if args.length == e.contract.arity && checkSWCallPre pre st args cpre then
            some (setSWAbsSlotVal st dst .top)
          else none
    else none
  | .callSW dst cIdx _ args =>
    if dst < numSlots && args.all (· < numSlots) then
      match linkTable[cIdx]?, swPreMap.lookup cIdx with
      | some e, some cpre =>
        if args.length == e.contract.arity && checkSWCallSWPre pre st args cpre then
          some (setSWAbsSlotVal st dst .top)
        else none
      | _, _ => none
    else none
  | .ifNz cond t e =>
    if cond < numSlots then
      let stT0 := saturateSWFacts (addSWFacts st (getSWGuardTrue st cond))
      let stE0 := addSWFacts st (getSWGuardFalse st cond)
      match checkSWStmtSafe numSlots linkTable pre t stT0 swPreMap,
            checkSWStmtSafe numSlots linkTable pre e stE0 swPreMap with
      | some stT, some stE => joinSWAbsState pre stT stE
      | _, _ => none
    else none
  | .forLoop countSlot iterSlot body =>
    if countSlot < numSlots && iterSlot < numSlots && countSlot != iterSlot &&
       swSlotNotWritten countSlot body && swSlotNotWritten iterSlot body then
      match getSWUpperBound st countSlot with
      | none => none
      | some cntHi =>
        if !(cntHi < 2 ^ 62) then none
        else
          let stInv := dropModifiedSWSlots (invalidateSWSlot st iterSlot) body numSlots
          let iterV := if cntHi == 0 then .range 0 0 else .range 0 (cntHi - 1)
          let stBody0 := addSWFacts (setSWAbsSlotVal stInv iterSlot iterV)
            [.sumConstLeSlot iterSlot 1 countSlot]
          match checkSWStmtSafe numSlots linkTable pre body stBody0 swPreMap with
          | none => none
          | some stBodyOut =>
            if stBodyOut.worldLive == stInv.worldLive then some stInv else none
    else none
  | .pair s1 s2 =>
    match checkSWStmtSafe numSlots linkTable pre s1 st swPreMap with
    | none => none
    | some st1 => checkSWStmtSafe numSlots linkTable pre s2 st1 swPreMap

/-- Soundness binding between `swPreMap` entries `(calleeIdx, cpre)` and `linkTable[calleeIdx]`:
every registered `StoreWorldEntryPre` implies the target `CalleeContract.precond`. -/
def SWPreMapSound (linkTable : List LinkEntry) (swPreMap : List (Nat × StoreWorldEntryPre)) : Prop :=
  ∀ idx cpre, swPreMap.lookup idx = some cpre →
    ∃ e, linkTable[idx]? = some e ∧
      ∀ a0 a1 a2 a3 mem readable writable,
        SWEntryPreSatRaw cpre a0 a1 a2 a3 readable writable →
        e.contract.precond a0 a1 a2 a3 mem readable writable

theorem SWPreMapSound.nil (linkTable : List LinkEntry) :
    SWPreMapSound linkTable [] := by
  intro _ _ h; cases h

theorem SWPreMapSound.cons {linkTable : List LinkEntry} {idx : Nat} {cpre : StoreWorldEntryPre}
    {e : LinkEntry} {rest : List (Nat × StoreWorldEntryPre)}
    (hget : linkTable[idx]? = some e)
    (hpre : ∀ a0 a1 a2 a3 mem readable writable,
      SWEntryPreSatRaw cpre a0 a1 a2 a3 readable writable →
      e.contract.precond a0 a1 a2 a3 mem readable writable)
    (hrest : SWPreMapSound linkTable rest) :
    SWPreMapSound linkTable ((idx, cpre) :: rest) := by
  intro k cp hlook
  simp only [List.lookup] at hlook
  cases heq : (k == idx) with
  | true =>
    rw [heq] at hlook; injection hlook with hcp; subst hcp
    have hk : k = idx := eq_of_beq heq; subst hk
    exact ⟨e, hget, hpre⟩
  | false =>
    rw [heq] at hlook
    exact hrest k cp hlook

/-- Initial `SWAbsState` derived from `StoreWorldEntryPre` at function entry. -/
def initSWAbsState (pre : StoreWorldEntryPre) : SWAbsState :=
  let baseSlots : List (Nat × SWAbsVal) := [(0, .entryArg 0), (1, .entryArg 1), (2, .entryArg 2), (3, .entryArg 3)]
  let rFacts := pre.readableConst.map (fun p => SWAbsFact.rSpanConst p.1 p.2)
  let wFacts := pre.writableConst.foldl (fun acc p =>
    SWAbsFact.rSpanConst p.1 p.2 :: SWAbsFact.wSpanConst p.1 p.2 :: acc) []
  let sFacts := pre.readableSlices.foldl (fun acc s =>
    SWAbsFact.rSpanSlot s.1 s.2.1 :: SWAbsFact.slotLeConst s.2.1 s.2.2 :: acc) []
  let bFacts := pre.argBounds.foldl (fun acc b =>
    SWAbsFact.constLe b.2.1 b.1 :: SWAbsFact.slotLeConst b.1 b.2.2 :: acc) []
  { worldLive := pre.hasWorldToken,
    slots := baseSlots,
    facts := mergeSWFacts (rFacts ++ wFacts ++ sFacts ++ bFacts) [],
    guardTrue := [],
    guardFalse := [] }

/-- **Decidable Reflective Safety Checker with Mutable `StoreWorld` Callees (`checkStoreWorldSafeWithCallees`)**:
Returns `true` iff every `load`, `loadBE`, `store`, `storeBE`, `call`, `callSW`, and `forLoop` in
`prog` is statically proved memory-safe, region-class-safe (`.ram`), definitely initialized, and
linear-`World`-disciplined under `pre` and `swPreMap`! -/
def checkStoreWorldSafeWithCallees (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (pre : StoreWorldEntryPre) (swPreMap : List (Nat × StoreWorldEntryPre)) : Bool :=
  (4 ≤ prog.numSlots) &&
  (prog.retSlot < prog.numSlots) &&
  checkSWProgDefInit prog &&
  (checkSWStmtSafe prog.numSlots linkTable pre prog.body (initSWAbsState pre) swPreMap).isSome

/-- **Decidable Reflective Safety Checker (`checkStoreWorldSafe`)**:
Backward-compatible wrapper over `checkStoreWorldSafeWithCallees` with `swPreMap := []`. -/
def checkStoreWorldSafe (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (pre : StoreWorldEntryPre) : Bool :=
  checkStoreWorldSafeWithCallees prog linkTable pre []

/-! ### Soundness Proof of `checkStoreWorldSafe` -/

private def SWAbsValSat (pre : StoreWorldEntryPre)
    (a0 a1 a2 a3 : BitVec 64) (v : BitVec 64) : SWAbsVal → Prop
  | .top => True
  | .constVal c => v = c
  | .entryArg idx => v = argAt4 a0 a1 a2 a3 idx
  | .range lo hi => lo ≤ v.toNat ∧ v.toNat ≤ hi
  | .ptrPlusConst bArg off => v = argAt4 a0 a1 a2 a3 bArg + BitVec.ofNat 64 off ∧ off < 2 ^ 62
  | .tblIdx tblIdx =>
    ∃ t, pre.writableTables[tblIdx]? = some t ∧
      v.toNat ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat
  | .tblByteOff tblIdx =>
    ∃ t idx, pre.writableTables[tblIdx]? = some t ∧
      idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ∧
      v = BitVec.ofNat 64 (idx * 2 ^ t.strideShift)
  | .tblEntryPtr tblIdx =>
    ∃ t idx, pre.writableTables[tblIdx]? = some t ∧
      idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ∧
      v = argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift)
  | .tblEntryPlus tblIdx off =>
    ∃ t idx, pre.writableTables[tblIdx]? = some t ∧
      idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ∧
      off ≤ 2 ^ t.strideShift ∧
      v = argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) + BitVec.ofNat 64 off

private def SWAbsFactSat (readable writable : List MemRange) (env : SlotEnv) : SWAbsFact → Prop
  | .constLe c s => c ≤ (env s).toNat
  | .slotLeConst s c => (env s).toNat ≤ c
  | .sumConstLeSlot s1 c s2 => (env s1).toNat + c ≤ (env s2).toNat
  | .eqSumConst d src c => (env d).toNat = (env src).toNat + c
  | .rSpanConst p m => m < 2 ^ 62 ∧ spanInRanges (env p) (BitVec.ofNat 64 m) readable
  | .wSpanConst p m => m < 2 ^ 62 ∧ spanInRanges (env p) (BitVec.ofNat 64 m) writable
  | .rSpanSlot p l => spanInRanges (env p) (env l) readable

private def SWAbsStateSat (pre : StoreWorldEntryPre)
    (a0 a1 a2 a3 : BitVec 64) (readable writable : List MemRange)
    (env : SlotEnv) (st : SWAbsState) : Prop :=
  (∀ s, SWAbsValSat pre a0 a1 a2 a3 (env s) (getSWAbsSlot st s)) ∧
  (∀ f ∈ st.facts, SWAbsFactSat readable writable env f) ∧
  (∀ p ∈ st.guardTrue, (env p.1 != 0#64) = true → ∀ f ∈ p.2, SWAbsFactSat readable writable env f) ∧
  (∀ p ∈ st.guardFalse, (env p.1 != 0#64) = false → ∀ f ∈ p.2, SWAbsFactSat readable writable env f)

private theorem sw_find?_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : l.find? p = some x) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.find?] at h
    cases hp : p a with
    | true => rw [hp] at h; injection h with heq; subst heq; exact ⟨List.mem_cons_self .., hp⟩
    | false => rw [hp] at h; rcases ih h with ⟨hm, hpx⟩; exact ⟨List.mem_cons_of_mem _ hm, hpx⟩

private theorem sw_findIdx?_spec {α : Type} {p : α → Bool} {l : List α} {i : Nat}
    (h : l.findIdx? p = some i) : ∃ x, l[i]? = some x ∧ p x = true := by
  have h1 : ∀ (xs : List α) (k : Nat), List.findIdx?.go p xs k = some i →
      k ≤ i ∧ ∃ x, xs[i - k]? = some x ∧ p x = true := by
    intro xs
    induction xs with
    | nil => intro k hg; simp [List.findIdx?.go] at hg
    | cons a as ih =>
      intro k hg
      simp only [List.findIdx?.go] at hg
      cases hp : p a with
      | true =>
        rw [hp] at hg; injection hg with heq; subst heq
        exact ⟨Nat.le_refl _, a, by simp, hp⟩
      | false =>
        rw [hp] at hg
        rcases ih (k + 1) hg with ⟨hle, x, hx, hpx⟩
        refine ⟨by omega, x, ?_, hpx⟩
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]; simpa using hx
  unfold List.findIdx? at h
  rcases h1 l 0 h with ⟨_, x, hx, hpx⟩
  simpa using ⟨x, hx, hpx⟩

private theorem sw_getElem?_mem {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : x ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self ..
    | succ k => simp at h; exact List.mem_cons_of_mem _ (ih h)

private theorem sw_getLowerBound_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) (s : Nat) :
    getSWLowerBound st s ≤ (env s).toNat := by
  unfold getSWLowerBound
  have hinit : (match getSWAbsSlot st s with
      | .constVal v => v.toNat | .range lo _ => lo | _ => 0) ≤ (env s).toNat := by
    have hv := hsat.1 s
    cases hg : getSWAbsSlot st s <;> rw [hg] at hv <;> simp [SWAbsValSat] at hv ⊢
    · subst hv; exact Nat.le_refl _
    · exact hv.1
  have hfold : ∀ (fs : List SWAbsFact) (acc : Nat),
      (∀ f ∈ fs, SWAbsFactSat readable writable env f) →
      acc ≤ (env s).toNat →
      fs.foldl (fun a f => match f with | .constLe c k => if k == s then Nat.max a c else a | _ => a) acc ≤ (env s).toNat := by
    intro fs
    induction fs with
    | nil => intro acc _ hle; exact hle
    | cons f rest ih =>
      intro acc hall hle
      apply ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hf := hall f (List.mem_cons_self ..)
      cases f with
      | constLe c k =>
        dsimp only; split
        · rename_i heq; have hks := eq_of_beq heq; subst hks
          exact sw_nat_max_le hle hf
        · exact hle
      | _ => exact hle
  exact hfold st.facts _ hsat.2.1 hinit

private theorem sw_getUpperBound_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) {s hi : Nat}
    (h : getSWUpperBound st s = some hi) :
    (env s).toNat ≤ hi := by
  unfold getSWUpperBound at h
  have hinit : ∀ x, (match getSWAbsSlot st s with
      | .constVal v => some v.toNat | .range _ hi => some hi | _ => none) = some x → (env s).toNat ≤ x := by
    intro x hx
    have hv := hsat.1 s
    cases hg : getSWAbsSlot st s <;> rw [hg] at hv hx <;> simp [SWAbsValSat] at hv hx
    · subst hv; subst hx; exact Nat.le_refl _
    · subst hx; exact hv.2
  have hfold : ∀ (fs : List SWAbsFact) (acc : Option Nat),
      (∀ f ∈ fs, SWAbsFactSat readable writable env f) →
      (∀ x, acc = some x → (env s).toNat ≤ x) →
      ∀ y, fs.foldl (fun a f => match f with | .slotLeConst k c => if k == s then optMinNat a (some c) else a | _ => a) acc = some y →
        (env s).toNat ≤ y := by
    intro fs
    induction fs with
    | nil => intro acc _ hacc y hy; exact hacc y hy
    | cons f rest ih =>
      intro acc hall hacc y hy
      apply ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx)) _ y hy
      intro x hx
      have hf := hall f (List.mem_cons_self ..)
      cases f with
      | slotLeConst k c =>
        dsimp only at hx; split at hx
        · rename_i heq; have hks := eq_of_beq heq; subst hks
          cases hacc_eq : acc with
          | none => simp [hacc_eq, optMinNat] at hx; subst hx; exact hf
          | some a0 =>
            simp [hacc_eq, optMinNat] at hx; subst hx
            exact Nat.le_min.mpr ⟨hacc a0 hacc_eq, hf⟩
        · exact hacc x hx
      | _ => exact hacc x hx
  exact hfold st.facts _ hsat.2.1 hinit hi h

private theorem sw_getConstNat_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) {s c : Nat}
    (h : getSWConstNat st s = some c) :
    (env s).toNat = c := by
  unfold getSWConstNat at h
  have hv := hsat.1 s
  cases hg : getSWAbsSlot st s <;> rw [hg] at hv h <;> simp [SWAbsValSat] at hv h
  subst hv; subst h; rfl

private theorem sw_getSWAbsSlot_filter_ne {slots : List (Nat × SWAbsVal)} {dst s : Nat}
    (hne : s ≠ dst) :
    (slots.filter (fun p => p.1 != dst)).find? (fun p => p.1 == s) =
    slots.find? (fun p => p.1 == s) := by
  induction slots with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filter]
    by_cases hp : p.1 = dst
    · have h1 : (p.1 != dst) = false := by simp [hp]
      have h2 : (p.1 == s) = false := beq_false_of_ne (by omega)
      simp [h1, h2, List.find?, ih]
    · have h1 : (p.1 != dst) = true := bne_iff_ne.mpr hp
      simp only [h1, List.find?]
      cases (p.1 == s) <;> simp [ih]

private theorem sw_fact_unchanged_update {readable writable : List MemRange} {env : SlotEnv}
    {dst : Nat} {v : BitVec 64} {f : SWAbsFact}
    (hnm : swFactMentions dst f = false)
    (hsat : SWAbsFactSat readable writable env f) :
    SWAbsFactSat readable writable (updateSlot env dst v) f := by
  cases f with
  | constLe c k =>
    simp only [swFactMentions, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm, Bool.false_eq_true, ↓reduceIte]; exact hsat
  | slotLeConst k c =>
    simp only [swFactMentions, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm, Bool.false_eq_true, ↓reduceIte]; exact hsat
  | sumConstLeSlot s1 c s2 =>
    simp only [swFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm.1, beq_false_of_ne hnm.2, Bool.false_eq_true, ↓reduceIte]; exact hsat
  | eqSumConst d src c =>
    simp only [swFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm.1, beq_false_of_ne hnm.2, Bool.false_eq_true, ↓reduceIte]; exact hsat
  | rSpanConst p m =>
    simp only [swFactMentions, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm, Bool.false_eq_true, ↓reduceIte]; exact hsat
  | wSpanConst p m =>
    simp only [swFactMentions, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm, Bool.false_eq_true, ↓reduceIte]; exact hsat
  | rSpanSlot p l =>
    simp only [swFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
    simp only [SWAbsFactSat, updateSlot, beq_false_of_ne hnm.1, beq_false_of_ne hnm.2, Bool.false_eq_true, ↓reduceIte]; exact hsat

private theorem sw_invalidateSlot_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) (dst : Nat) (v : BitVec 64) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable (updateSlot env dst v) (invalidateSWSlot st dst) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    by_cases hsd : s = dst
    · subst hsd
      have hnone : (st.slots.filter (fun p => p.1 != s)).find? (fun p => p.1 == s) = none := by
        cases hf : (st.slots.filter (fun p => p.1 != s)).find? (fun p => p.1 == s) with
        | none => rfl
        | some p =>
          rcases sw_find?_mem hf with ⟨hm, hpeq⟩
          rw [List.mem_filter] at hm
          have := eq_of_beq hpeq; simp [this] at hm
      simp [getSWAbsSlot, invalidateSWSlot, hnone, SWAbsValSat]
    · simp only [getSWAbsSlot, invalidateSWSlot, sw_getSWAbsSlot_filter_ne hsd, updateSlot, beq_false_of_ne hsd, Bool.false_eq_true, ↓reduceIte]
      exact hsat.1 s
  · intro f hf
    simp only [invalidateSWSlot, List.mem_filter, Bool.not_eq_true'] at hf
    exact sw_fact_unchanged_update hf.2 (hsat.2.1 f hf.1)
  · intro p hp hcond f hf
    simp only [invalidateSWSlot, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨q, ⟨hqm, hqne⟩, rfl⟩
    simp only [List.mem_filter, Bool.not_eq_true'] at hf
    have hne : q.1 ≠ dst := bne_iff_ne.mp hqne
    simp only [updateSlot, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hcond
    exact sw_fact_unchanged_update hf.2 (hsat.2.2.1 q hqm hcond f hf.1)
  · intro p hp hcond f hf
    simp only [invalidateSWSlot, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨q, ⟨hqm, hqne⟩, rfl⟩
    simp only [List.mem_filter, Bool.not_eq_true'] at hf
    have hne : q.1 ≠ dst := bne_iff_ne.mp hqne
    simp only [updateSlot, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hcond
    exact sw_fact_unchanged_update hf.2 (hsat.2.2.2 q hqm hcond f hf.1)

private theorem sw_setAbsSlotVal_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    (dst : Nat) (v : BitVec 64) (av : SWAbsVal)
    (hav : SWAbsValSat pre a0 a1 a2 a3 v av) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable (updateSlot env dst v) (setSWAbsSlotVal st dst av) := by
  have hinv := sw_invalidateSlot_sound hsat dst v
  unfold setSWAbsSlotVal
  cases av with
  | top => exact hinv
  | _ =>
    refine ⟨?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩
    intro s
    by_cases hsd : s = dst
    · subst hsd; simp [getSWAbsSlot, List.find?, updateSlot]; exact hav
    · simp only [getSWAbsSlot, List.find?, beq_false_of_ne (Ne.symm hsd)]
      exact hinv.1 s

private theorem sw_addSWFacts_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    (fs : List SWAbsFact) (hfs : ∀ f ∈ fs, SWAbsFactSat readable writable env f) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable env (addSWFacts st fs) := by
  refine ⟨hsat.1, ?_, hsat.2.2.1, hsat.2.2.2⟩
  have hmerge : ∀ (ns acc : List SWAbsFact),
      (∀ f ∈ ns, SWAbsFactSat readable writable env f) →
      (∀ f ∈ acc, SWAbsFactSat readable writable env f) →
      ∀ f ∈ mergeSWFacts ns acc, SWAbsFactSat readable writable env f := by
    intro ns
    induction ns with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hns hacc
      apply ih _ (fun f hf => hns f (List.mem_cons_of_mem _ hf))
      intro f hf
      dsimp only [addSWFactUnique] at hf
      split at hf
      · exact hacc f hf
      · rcases List.mem_cons.mp hf with rfl | hf'
        · exact hns f (List.mem_cons_self ..)
        · exact hacc f hf'
  exact hmerge fs st.facts hfs hsat.2.1

private theorem sw_saturateSWFacts_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable env (saturateSWFacts st) := by
  unfold saturateSWFacts
  apply sw_addSWFacts_sound hsat
  intro f hf
  rw [List.mem_filterMap] at hf
  rcases hf with ⟨g, hg, hgf⟩
  cases g with
  | sumConstLeSlot s c k =>
    dsimp only at hgf
    cases hub : getSWUpperBound st k with
    | none => rw [hub] at hgf; cases hgf
    | some h =>
      rw [hub] at hgf
      injection hgf with hfe
      subst hfe
      have hk := sw_getUpperBound_sound hsat hub
      have hs := hsat.2.1 _ hg
      simp only [SWAbsFactSat] at hs ⊢
      omega
  | _ => cases hgf

private theorem sw_checkRConstCover_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) {ptrSlot need : Nat}
    (h : checkSWRConstCover st ptrSlot need = true) :
    ∃ len : BitVec 64, need ≤ len.toNat ∧ spanInRanges (env ptrSlot) len readable := by
  unfold checkSWRConstCover at h
  rcases List.any_eq_true.mp h with ⟨f, hfm, hfok⟩
  have hfs := hsat.2.1 f hfm
  cases f with
  | rSpanConst p m =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfok
    rcases hfok with ⟨rfl, hle⟩
    simp only [SWAbsFactSat] at hfs
    refine ⟨BitVec.ofNat 64 m, ?_, hfs.2⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]; exact hle
  | rSpanSlot p l =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfok
    rcases hfok with ⟨rfl, hle⟩
    have hlb := sw_getLowerBound_sound hsat l
    exact ⟨env l, by omega, hfs⟩
  | _ => simp at hfok

private theorem sw_checkWConstCover_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st) {ptrSlot need : Nat}
    (h : checkSWWConstCover st ptrSlot need = true) :
    ∃ len : BitVec 64, need ≤ len.toNat ∧ spanInRanges (env ptrSlot) len writable := by
  unfold checkSWWConstCover at h
  rcases List.any_eq_true.mp h with ⟨f, hfm, hfok⟩
  have hfs := hsat.2.1 f hfm
  cases f with
  | wSpanConst p m =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfok
    rcases hfok with ⟨rfl, hle⟩
    simp only [SWAbsFactSat] at hfs
    refine ⟨BitVec.ofNat 64 m, ?_, hfs.2⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]; exact hle
  | _ => simp at hfok

private theorem sw_tblEntry_span_subspan {t : TableExtentSpec} {a0 a1 a2 a3 : BitVec 64}
    {ranges : List MemRange} {idx off w : Nat}
    (hsh : t.strideShift < 30) (hmask : (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ≤ t.maxMask)
    (hprod : (t.maxMask + 1) * 2 ^ t.strideShift < 2 ^ 62)
    (hspan : spanInRanges (argAt4 a0 a1 a2 a3 t.baseArgIdx)
      (BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)) ranges)
    (hidx : idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat)
    (hoff : off + w ≤ 2 ^ t.strideShift) (hw : 0 < w) :
    inAnyRangeSpanB
      (argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) + BitVec.ofNat 64 off)
      w ranges = true := by
  have hlen_lt : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift < 2 ^ 62 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hprod
  have hle_mul : (idx + 1) * 2 ^ t.strideShift ≤ ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift :=
    Nat.mul_le_mul_right _ (by omega)
  have htot : idx * 2 ^ t.strideShift + off + w ≤
      (BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmul : (idx + 1) * 2 ^ t.strideShift = idx * 2 ^ t.strideShift + 2 ^ t.strideShift := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow_lt : 2 ^ t.strideShift < 2 ^ 30 := Nat.pow_lt_pow_right (by omega) hsh
  have hw_lt : w < 2 ^ 64 := by omega
  have haddr : argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) + BitVec.ofNat 64 off =
      argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift + off) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr]
  exact spanInRanges_subspan hspan htot hw hw_lt

private theorem sw_tblEntry_span_slice {t : TableExtentSpec} {a0 a1 a2 a3 subLen : BitVec 64}
    {ranges : List MemRange} {idx off : Nat}
    (hmask : (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ≤ t.maxMask)
    (hprod : (t.maxMask + 1) * 2 ^ t.strideShift < 2 ^ 62)
    (hspan : spanInRanges (argAt4 a0 a1 a2 a3 t.baseArgIdx)
      (BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)) ranges)
    (hidx : idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat)
    (hoff : off + subLen.toNat ≤ 2 ^ t.strideShift) :
    spanInRanges
      (argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) + BitVec.ofNat 64 off)
      subLen ranges := by
  have hlen_lt : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift < 2 ^ 62 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hprod
  have hle_mul : (idx + 1) * 2 ^ t.strideShift ≤ ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift :=
    Nat.mul_le_mul_right _ (by omega)
  have htot : idx * 2 ^ t.strideShift + off + subLen.toNat ≤
      (BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmul : (idx + 1) * 2 ^ t.strideShift = idx * 2 ^ t.strideShift + 2 ^ t.strideShift := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have haddr : argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) + BitVec.ofNat 64 off =
      argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift + off) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr]
  exact spanInRanges_slice hspan htot

private theorem sw_findTblIdx_sat {pre : StoreWorldEntryPre} {a0 a1 a2 a3 v : BitVec 64}
    {av : SWAbsVal} {tblIdx : Nat}
    (hv : SWAbsValSat pre a0 a1 a2 a3 v av)
    (hf : findTblIdxForBaseVal pre av = some tblIdx) :
    ∃ t idx, pre.writableTables[tblIdx]? = some t ∧
      idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ∧
      v = argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) := by
  cases av with
  | tblEntryPtr ti =>
    simp only [findTblIdxForBaseVal] at hf
    split at hf
    · injection hf with heq; subst heq; exact hv
    · cases hf
  | entryArg i =>
    simp only [findTblIdxForBaseVal] at hf
    rcases sw_findIdx?_spec hf with ⟨t, hget, hbeq⟩
    have hi : t.baseArgIdx = i := eq_of_beq hbeq
    refine ⟨t, 0, hget, Nat.zero_le _, ?_⟩
    simp only [SWAbsValSat] at hv
    rw [hv, hi]; simp
  | _ => simp [findTblIdxForBaseVal] at hf

private theorem sw_checkLoadSafe_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    {rc : MemRegionClass} {w : LoadWidth} {base idx : Nat}
    (h : checkSWLoadSafe pre st rc w base idx = true) :
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) w.byteWidth readable = true := by
  unfold checkSWLoadSafe at h
  cases rc with
  | mmioVolatile => simp at h
  | ram =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    have hbw_pos : 0 < w.byteWidth := by cases w <;> decide
    have hbw_lt : w.byteWidth < 2 ^ 64 := by cases w <;> decide
    have hidx_bv : env idx = BitVec.ofNat 64 (env idx).toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (env idx).isLt])
    cases hby : checkSWLoadByHi pre st w.byteWidth base idx with
    | true =>
      unfold checkSWLoadByHi at hby
      cases hub : getSWUpperBound st idx with
      | none => rw [hub] at hby; simp at hby
      | some idxHi =>
        rw [hub] at hby; dsimp only at hby
        have hidx_le := sw_getUpperBound_sound hsat hub
        split at hby
        · rename_i hcov
          rcases sw_checkRConstCover_sound hsat hcov with ⟨len, hneed, hsp⟩
          rw [hidx_bv]
          exact spanInRanges_subspan hsp (by omega) hbw_pos hbw_lt
        · cases hbv : getSWAbsSlot st base with
          | tblEntryPtr tblIdx =>
            rw [hbv] at hby; dsimp only at hby
            cases ht : pre.writableTables[tblIdx]? with
            | none => rw [ht] at hby; simp at hby
            | some t =>
              rw [ht] at hby; simp only [decide_eq_true_eq] at hby
              have hvs := hsat.1 base; rw [hbv] at hvs
              rcases hvs with ⟨t', idxT, ht', hidxT, heqT⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              rw [heqT, hidx_bv]
              exact sw_tblEntry_span_subspan htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega) hbw_pos
          | tblEntryPlus tblIdx off =>
            rw [hbv] at hby; dsimp only at hby
            cases ht : pre.writableTables[tblIdx]? with
            | none => rw [ht] at hby; simp at hby
            | some t =>
              rw [ht] at hby; simp only [decide_eq_true_eq] at hby
              have hvs := hsat.1 base; rw [hbv] at hvs
              rcases hvs with ⟨t', idxT, ht', hidxT, _, heqT⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              rw [heqT, hidx_bv, BitVec.add_assoc, ← BitVec.ofNat_add]
              exact sw_tblEntry_span_subspan htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega) hbw_pos
          | ptrPlusConst bArg off =>
            rw [hbv] at hby; dsimp only at hby
            rcases List.any_eq_true.mp hby with ⟨p, _, hpok⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hpok
            rcases hpok with ⟨hpget, hcov⟩
            have hvs := hsat.1 base; rw [hbv] at hvs
            rcases hvs with ⟨heqP, _⟩
            have hsp_p : env p.1 = argAt4 a0 a1 a2 a3 bArg := by
              have hv := hsat.1 p.1; rw [hpget] at hv; exact hv
            rcases sw_checkRConstCover_sound hsat hcov with ⟨len, hneed, hsp⟩
            rw [heqP, ← hsp_p, hidx_bv, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact spanInRanges_subspan hsp (by omega) hbw_pos hbw_lt
          | _ =>
            rw [hbv] at hby; dsimp only at hby
            cases hft : findTblIdxForBaseVal pre (getSWAbsSlot st base) with
            | none => rw [hbv] at hft; rw [hft] at hby; simp at hby
            | some tblIdx =>
              have hft' := hft; rw [hbv] at hft'; rw [hft'] at hby; dsimp only at hby
              cases ht : pre.writableTables[tblIdx]? with
              | none => rw [ht] at hby; simp at hby
              | some t =>
                rw [ht] at hby; simp only [decide_eq_true_eq] at hby
                have hvs := hsat.1 base
                rcases sw_findTblIdx_sat hvs hft with ⟨t', idxT, ht', hidxT, heqT⟩
                rw [ht] at ht'; injection ht' with hteq; subst hteq
                have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
                rw [heqT, hidx_bv]
                exact sw_tblEntry_span_subspan htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega) hbw_pos
    | false =>
      rw [hby] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hbv : getSWAbsSlot st base with
      | ptrPlusConst bArg off =>
        rw [hbv] at h; dsimp only at h
        rcases List.any_eq_true.mp h with ⟨p, _, hpok⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hpok
        rcases hpok with ⟨hpget, hfany⟩
        have hvs := hsat.1 base; rw [hbv] at hvs
        rcases hvs with ⟨heqP, _⟩
        have hsp_p : env p.1 = argAt4 a0 a1 a2 a3 bArg := by
          have hv := hsat.1 p.1; rw [hpget] at hv; exact hv
        rcases List.any_eq_true.mp hfany with ⟨f, hfm, hfok⟩
        have hfs := hsat.2.1 f hfm
        cases f with
        | rSpanSlot bp bl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hfok
          rcases hfok with ⟨rfl, hgany⟩
          rcases List.any_eq_true.mp hgany with ⟨g, hgm, hgok⟩
          have hgs := hsat.2.1 g hgm
          cases g with
          | sumConstLeSlot s1 c1 s2 =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgok
            rcases hgok with ⟨⟨rfl, hbw_c1⟩, ⟨rfl, hoff0⟩ | hhany⟩
            · simp only [SWAbsFactSat] at hfs hgs
              rw [heqP, ← hsp_p, hidx_bv, BitVec.add_assoc, ← BitVec.ofNat_add]
              exact spanInRanges_subspan hfs (by omega) hbw_pos hbw_lt
            · rcases List.any_eq_true.mp hhany with ⟨hh, hhm, hhok⟩
              have hhs := hsat.2.1 hh hhm
              cases hh with
              | sumConstLeSlot l1 c2 l2 =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhok
                rcases hhok with ⟨⟨rfl, rfl⟩, hoff_c2⟩
                simp only [SWAbsFactSat] at hfs hgs hhs
                rw [heqP, ← hsp_p, hidx_bv, BitVec.add_assoc, ← BitVec.ofNat_add]
                exact spanInRanges_subspan hfs (by omega) hbw_pos hbw_lt
              | _ => simp at hhok
          | _ => simp at hgok
        | _ => simp at hfok
      | _ =>
        rw [hbv] at h; dsimp only at h
        rcases List.any_eq_true.mp h with ⟨f, hfm, hfok⟩
        have hfs := hsat.2.1 f hfm
        cases f with
        | rSpanSlot p lenS =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hfok
          rcases hfok with ⟨rfl, hgany⟩
          rcases List.any_eq_true.mp hgany with ⟨g, hgm, hgok⟩
          have hgs := hsat.2.1 g hgm
          cases g with
          | sumConstLeSlot s1 c s2 =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgok
            rcases hgok with ⟨⟨rfl, rfl⟩, hbw_c⟩
            simp only [SWAbsFactSat] at hfs hgs
            rw [hidx_bv]
            exact spanInRanges_subspan hfs (by omega) hbw_pos hbw_lt
          | _ => simp at hgok
        | _ => simp at hfok

private theorem sw_checkStoreSafe_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    {rc : MemRegionClass} {w : StoreWidth} {base idx : Nat}
    (h : checkSWStoreSafe pre st rc w base idx = true) :
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) w.byteWidth writable = true := by
  unfold checkSWStoreSafe at h
  cases rc with
  | mmioVolatile => simp at h
  | ram =>
    cases hwL : st.worldLive with
    | false => rw [hwL] at h; simp at h
    | true =>
      rw [hwL] at h
      simp only [bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨rfl, ?_⟩
      have hbw_pos : 0 < w.byteWidth := by cases w <;> decide
      have hbw_lt : w.byteWidth < 2 ^ 64 := by cases w <;> decide
      cases hub : getSWUpperBound st idx with
      | none => rw [hub] at h; simp at h
      | some idxHi =>
        rw [hub] at h; dsimp only at h
        have hidx_le := sw_getUpperBound_sound hsat hub
        have hidx_bv : env idx = BitVec.ofNat 64 (env idx).toNat :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (env idx).isLt])
        split at h
        · rename_i hcov
          rcases sw_checkWConstCover_sound hsat hcov with ⟨len, hneed, hsp⟩
          rw [hidx_bv]
          exact spanInRanges_subspan hsp (by omega) hbw_pos hbw_lt
        · cases hbv : getSWAbsSlot st base with
          | tblEntryPtr tblIdx =>
            rw [hbv] at h; dsimp only at h
            cases ht : pre.writableTables[tblIdx]? with
            | none => rw [ht] at h; simp at h
            | some t =>
              rw [ht] at h; simp only [decide_eq_true_eq] at h
              have hvs := hsat.1 base; rw [hbv] at hvs
              rcases hvs with ⟨t', idxT, ht', hidxT, heqT⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              rw [heqT, hidx_bv]
              exact sw_tblEntry_span_subspan htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.2 hidxT (by omega) hbw_pos
          | tblEntryPlus tblIdx off =>
            rw [hbv] at h; dsimp only at h
            cases ht : pre.writableTables[tblIdx]? with
            | none => rw [ht] at h; simp at h
            | some t =>
              rw [ht] at h; simp only [decide_eq_true_eq] at h
              have hvs := hsat.1 base; rw [hbv] at hvs
              rcases hvs with ⟨t', idxT, ht', hidxT, _, heqT⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              rw [heqT, hidx_bv, BitVec.add_assoc, ← BitVec.ofNat_add]
              exact sw_tblEntry_span_subspan htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.2 hidxT (by omega) hbw_pos
          | ptrPlusConst bArg off =>
            rw [hbv] at h; dsimp only at h
            rcases List.any_eq_true.mp h with ⟨p, _, hpok⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hpok
            rcases hpok with ⟨hpget, hcov⟩
            have hvs := hsat.1 base; rw [hbv] at hvs
            rcases hvs with ⟨heqP, _⟩
            have hsp_p : env p.1 = argAt4 a0 a1 a2 a3 bArg := by
              have hv := hsat.1 p.1; rw [hpget] at hv; exact hv
            rcases sw_checkWConstCover_sound hsat hcov with ⟨len, hneed, hsp⟩
            rw [heqP, ← hsp_p, hidx_bv, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact spanInRanges_subspan hsp (by omega) hbw_pos hbw_lt
          | _ =>
            rw [hbv] at h; dsimp only at h
            cases hft : findTblIdxForBaseVal pre (getSWAbsSlot st base) with
            | none => rw [hbv] at hft; rw [hft] at h; simp at h
            | some tblIdx =>
              have hft' := hft; rw [hbv] at hft'; rw [hft'] at h; dsimp only at h
              cases ht : pre.writableTables[tblIdx]? with
              | none => rw [ht] at h; simp at h
              | some t =>
                rw [ht] at h; simp only [decide_eq_true_eq] at h
                have hvs := hsat.1 base
                rcases sw_findTblIdx_sat hvs hft with ⟨t', idxT, ht', hidxT, heqT⟩
                rw [ht] at ht'; injection ht' with hteq; subst hteq
                have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
                rw [heqT, hidx_bv]
                exact sw_tblEntry_span_subspan htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.2 hidxT (by omega) hbw_pos

private theorem sw_checkSliceArg_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    {ptrSlot lenSlot maxLen : Nat}
    (h : checkSWSliceArg pre st ptrSlot lenSlot maxLen = true) :
    (env lenSlot).toNat ≤ maxLen ∧ spanInRanges (env ptrSlot) (env lenSlot) readable := by
  unfold checkSWSliceArg at h
  cases hub : getSWUpperBound st lenSlot with
  | none => rw [hub] at h; simp at h
  | some hi =>
    rw [hub] at h; dsimp only at h
    have hlen_le := sw_getUpperBound_sound hsat hub
    split at h
    · simp at h
    · rename_i hnot
      have hhi_le : hi ≤ maxLen := by simpa using hnot
      refine ⟨by omega, ?_⟩
      split at h
      · rename_i hmem
        exact hsat.2.1 (.rSpanSlot ptrSlot lenSlot) (List.contains_iff_mem.mp hmem)
      · split at h
        · rename_i hcov
          rcases sw_checkRConstCover_sound hsat hcov with ⟨len, hle, hsp⟩
          have h0 := spanInRanges_slice (off := 0) (subLen := env lenSlot) hsp (by omega)
          simpa using h0
        · cases hbv : getSWAbsSlot st ptrSlot with
          | tblEntryPtr tblIdx =>
            rw [hbv] at h; dsimp only at h
            cases ht : pre.writableTables[tblIdx]? with
            | none => rw [ht] at h; simp at h
            | some t =>
              rw [ht] at h; simp only [decide_eq_true_eq] at h
              have hvs := hsat.1 ptrSlot; rw [hbv] at hvs
              rcases hvs with ⟨t', idxT, ht', hidxT, heqT⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              have hs := sw_tblEntry_span_slice (off := 0) (subLen := env lenSlot)
                htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega)
              rw [heqT]; simpa using hs
          | tblEntryPlus tblIdx off =>
            rw [hbv] at h; dsimp only at h
            cases ht : pre.writableTables[tblIdx]? with
            | none => rw [ht] at h; simp at h
            | some t =>
              rw [ht] at h; simp only [decide_eq_true_eq] at h
              have hvs := hsat.1 ptrSlot; rw [hbv] at hvs
              rcases hvs with ⟨t', idxT, ht', hidxT, _, heqT⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              rw [heqT]
              exact sw_tblEntry_span_slice (off := off) (subLen := env lenSlot)
                htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega)
          | ptrPlusConst bArg off =>
            rw [hbv] at h; dsimp only at h
            rcases List.any_eq_true.mp h with ⟨p, _, hpok⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hpok
            rcases hpok with ⟨hpget, hfany⟩
            have hvs := hsat.1 ptrSlot; rw [hbv] at hvs
            rcases hvs with ⟨heqP, _⟩
            have hsp_p : env p.1 = argAt4 a0 a1 a2 a3 bArg := by
              have hv := hsat.1 p.1; rw [hpget] at hv; exact hv
            rcases List.any_eq_true.mp hfany with ⟨f, hfm, hfok⟩
            have hfs := hsat.2.1 f hfm
            cases f with
            | rSpanSlot bp bl =>
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hfok
              rcases hfok with ⟨rfl, hlb | hgany⟩
              · have hlb_s := sw_getLowerBound_sound hsat bl
                rw [heqP, ← hsp_p]
                exact spanInRanges_slice hfs (by omega)
              · rcases List.any_eq_true.mp hgany with ⟨g, hgm, hgok⟩
                have hgs := hsat.2.1 g hgm
                cases g with
                | sumConstLeSlot s1 c s2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgok
                  rcases hgok with ⟨⟨rfl, rfl⟩, hoff_le⟩
                  simp only [SWAbsFactSat] at hfs hgs
                  rw [heqP, ← hsp_p]
                  exact spanInRanges_slice hfs (by omega)
                | _ => simp at hgok
            | _ => simp at hfok
          | _ => rw [hbv] at h; simp at h

private theorem sw_evalArgAt_eq_argAt4 (env : SlotEnv) (args : List Nat) {i s : Nat}
    (hi : args[i]? = some s) (hlt : i < 4) :
    argAt4 (evalArgAt env args 0) (evalArgAt env args 1)
           (evalArgAt env args 2) (evalArgAt env args 3) i = env s := by
  match i with
  | 0 => simp [argAt4, evalArgAt, hi]
  | 1 => simp [argAt4, evalArgAt, hi]
  | 2 => simp [argAt4, evalArgAt, hi]
  | 3 => simp [argAt4, evalArgAt, hi]

private theorem sw_getElem?_lt_length {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  exact Nat.lt_of_not_le fun hge => by
    have : l[i]? = none := List.getElem?_eq_none hge
    rw [this] at h; cases h

private theorem sw_checkCallPre_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    {args : List Nat} {cpre : EntryExtentPre} {mem : Mem}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    (h : checkSWCallPre pre st args cpre = true) :
    EntryPreSatRaw cpre
      (evalArgAt env args 0) (evalArgAt env args 1)
      (evalArgAt env args 2) (evalArgAt env args 3) mem readable writable := by
  unfold checkSWCallPre at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hlen4, hrc⟩, hwc⟩, hrs⟩, hrt⟩, hab⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hrc p hp
    cases hget : args[p.1]? with
    | none => rw [hget] at hp'; simp at hp'
    | some s =>
      rw [hget] at hp'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
      have hlt4 : p.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hget) hlen4
      rw [sw_evalArgAt_eq_argAt4 env args hget hlt4]
      rcases sw_checkRConstCover_sound hsat hp'.2 with ⟨len, hle, hsp⟩
      have hsub := spanInRanges_slice (off := 0) (subLen := BitVec.ofNat 64 p.2) hsp (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.2 < 2 ^ 64)]; omega)
      exact ⟨hp'.1, by simpa using hsub⟩
  · intro p hp
    cases hwe : cpre.writableConst with
    | nil => rw [hwe] at hp; cases hp
    | cons _ _ => rw [hwe] at hwc; simp at hwc
  · intro s hs
    have hs' := hrs s hs
    cases hgetP : args[s.1]? with
    | none => rw [hgetP] at hs'; simp at hs'
    | some pS =>
      cases hgetL : args[s.2.1]? with
      | none => rw [hgetP, hgetL] at hs'; simp at hs'
      | some lS =>
        rw [hgetP, hgetL] at hs'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
        have hltP : s.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hgetP) hlen4
        have hltL : s.2.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hgetL) hlen4
        rw [sw_evalArgAt_eq_argAt4 env args hgetP hltP, sw_evalArgAt_eq_argAt4 env args hgetL hltL]
        rcases sw_checkSliceArg_sound hpre hsat hs'.2 with ⟨hle, hsp⟩
        exact ⟨hs'.1, hle, hsp⟩
  · intro t ht
    cases hte : cpre.readableTables with
    | nil => rw [hte] at ht; cases ht
    | cons _ _ => rw [hte] at hrt; simp at hrt
  · intro b hb
    have hb' := hab b hb
    cases hget : args[b.1]? with
    | none => rw [hget] at hb'; simp at hb'
    | some s =>
      rw [hget] at hb'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
      have hlt4 : b.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hget) hlen4
      rw [sw_evalArgAt_eq_argAt4 env args hget hlt4]
      have hlb := sw_getLowerBound_sound hsat s
      cases hub : getSWUpperBound st s with
      | none => rw [hub] at hb'; simp at hb'
      | some hi =>
        rw [hub] at hb'; simp only [decide_eq_true_eq] at hb'
        have hub_s := sw_getUpperBound_sound hsat hub
        omega

private theorem sw_tblEntry_spanInRanges {t : TableExtentSpec} {a0 a1 a2 a3 : BitVec 64}
    {ranges : List MemRange} {idx off need : Nat}
    (hsh : t.strideShift < 30) (hmask : (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ≤ t.maxMask)
    (hprod : (t.maxMask + 1) * 2 ^ t.strideShift < 2 ^ 62)
    (hspan : spanInRanges (argAt4 a0 a1 a2 a3 t.baseArgIdx)
      (BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)) ranges)
    (hidx : idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat)
    (hoff : off + need ≤ 2 ^ t.strideShift) :
    spanInRanges
      (argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift) + BitVec.ofNat 64 off)
      (BitVec.ofNat 64 need) ranges := by
  have hstride_pos : 0 < 2 ^ t.strideShift := Nat.two_pow_pos _
  have hmul_le : (idx + 1) * 2 ^ t.strideShift ≤
      ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hidx)
  have htot_le : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift ≤
      (t.maxMask + 1) * 2 ^ t.strideShift :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hmask)
  have hlen_lt : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift < 2 ^ 62 :=
    Nat.lt_of_le_of_lt htot_le hprod
  have hneed_lt : need < 2 ^ 64 := by
    have : 2 ^ t.strideShift ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsub := spanInRanges_slice (off := idx * 2 ^ t.strideShift + off) (subLen := BitVec.ofNat 64 need) hspan (by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hneed_lt, Nat.mod_eq_of_lt (by omega)]
    have hmul : idx * 2 ^ t.strideShift + 2 ^ t.strideShift = (idx + 1) * 2 ^ t.strideShift := by
      rw [Nat.add_mul, Nat.one_mul]
    omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hsub

private theorem sw_checkWConstCoverWithTbl_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    {ptrSlot need : Nat} (hneed_lt : need < 2 ^ 62)
    (h : checkSWWConstCoverWithTbl pre st ptrSlot need = true) :
    spanInRanges (env ptrSlot) (BitVec.ofNat 64 need) readable ∧
    spanInRanges (env ptrSlot) (BitVec.ofNat 64 need) writable := by
  unfold checkSWWConstCoverWithTbl at h
  split at h
  · rename_i hcov
    simp only [Bool.and_eq_true] at hcov
    rcases sw_checkWConstCover_sound hsat hcov.1 with ⟨lenW, hleW, hspW⟩
    rcases sw_checkRConstCover_sound hsat hcov.2 with ⟨lenR, hleR, hspR⟩
    have hsubR := spanInRanges_slice (off := 0) (subLen := BitVec.ofNat 64 need) hspR (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : need < 2 ^ 64)]; omega)
    have hsubW := spanInRanges_slice (off := 0) (subLen := BitVec.ofNat 64 need) hspW (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : need < 2 ^ 64)]; omega)
    exact ⟨by simpa using hsubR, by simpa using hsubW⟩
  · cases hbv : getSWAbsSlot st ptrSlot with
    | ptrPlusConst bArg off =>
      rw [hbv] at h; dsimp only at h
      rcases List.any_eq_true.mp h with ⟨p, _, hpok⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hpok
      rcases hpok with ⟨⟨hpget, hcovW⟩, hcovR⟩
      have hvs := hsat.1 ptrSlot; rw [hbv] at hvs
      rcases hvs with ⟨heqP, _⟩
      have hsp_p : env p.1 = argAt4 a0 a1 a2 a3 bArg := by
        have hv := hsat.1 p.1; rw [hpget] at hv; exact hv
      rcases sw_checkWConstCover_sound hsat hcovW with ⟨lenW, hleW, hspW⟩
      rcases sw_checkRConstCover_sound hsat hcovR with ⟨lenR, hleR, hspR⟩
      rw [heqP, ← hsp_p]
      refine ⟨spanInRanges_slice (off := off) (subLen := BitVec.ofNat 64 need) hspR (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : need < 2 ^ 64)]; omega),
              spanInRanges_slice (off := off) (subLen := BitVec.ofNat 64 need) hspW (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : need < 2 ^ 64)]; omega)⟩
    | tblEntryPtr tblIdx =>
      rw [hbv] at h; dsimp only at h
      cases ht : pre.writableTables[tblIdx]? with
      | none => rw [ht] at h; simp at h
      | some t =>
        rw [ht] at h; simp only [decide_eq_true_eq] at h
        have hvs := hsat.1 ptrSlot; rw [hbv] at hvs
        rcases hvs with ⟨t', idxT, ht', hidxT, heqT⟩
        rw [ht] at ht'; injection ht' with hteq; subst hteq
        have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
        rw [heqT]
        have hR := sw_tblEntry_spanInRanges (off := 0) (need := need) htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega)
        have hW := sw_tblEntry_spanInRanges (off := 0) (need := need) htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.2 hidxT (by omega)
        exact ⟨by simpa using hR, by simpa using hW⟩
    | tblEntryPlus tblIdx off =>
      rw [hbv] at h; dsimp only at h
      cases ht : pre.writableTables[tblIdx]? with
      | none => rw [ht] at h; simp at h
      | some t =>
        rw [ht] at h; simp only [decide_eq_true_eq] at h
        have hvs := hsat.1 ptrSlot; rw [hbv] at hvs
        rcases hvs with ⟨t', idxT, ht', hidxT, _, heqT⟩
        rw [ht] at ht'; injection ht' with hteq; subst hteq
        have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
        rw [heqT]
        exact ⟨sw_tblEntry_spanInRanges htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT h,
               sw_tblEntry_spanInRanges htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.2 hidxT h⟩
    | _ =>
      rw [hbv] at h; dsimp only at h
      cases hft : findTblIdxForBaseVal pre (getSWAbsSlot st ptrSlot) with
      | none => rw [hbv] at hft; rw [hft] at h; simp at h
      | some tblIdx =>
        have hft' := hft; rw [hbv] at hft'; rw [hft'] at h; dsimp only at h
        cases ht : pre.writableTables[tblIdx]? with
        | none => rw [ht] at h; simp at h
        | some t =>
          rw [ht] at h; simp only [decide_eq_true_eq] at h
          have hvs := hsat.1 ptrSlot
          rcases sw_findTblIdx_sat hvs hft with ⟨t', idxT, ht', hidxT, heqT⟩
          rw [ht] at ht'; injection ht' with hteq; subst hteq
          have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
          rw [heqT]
          have hR := sw_tblEntry_spanInRanges (off := 0) (need := need) htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.1 hidxT (by omega)
          have hW := sw_tblEntry_spanInRanges (off := 0) (need := need) htsat.1 htsat.2.1 htsat.2.2.1 htsat.2.2.2.2 hidxT (by omega)
          exact ⟨by simpa using hR, by simpa using hW⟩

private theorem sw_checkCallSWPre_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    {args : List Nat} {cpre : StoreWorldEntryPre}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    (h : checkSWCallSWPre pre st args cpre = true) :
    SWEntryPreSatRaw cpre
      (evalArgAt env args 0) (evalArgAt env args 1)
      (evalArgAt env args 2) (evalArgAt env args 3) readable writable := by
  unfold checkSWCallSWPre at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlen4, _hworld⟩, hrc⟩, hwc⟩, hrs⟩, hwt⟩, hab⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hrc p hp
    cases hget : args[p.1]? with
    | none => rw [hget] at hp'; simp at hp'
    | some s =>
      rw [hget] at hp'; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp'
      have hlt4 : p.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hget) hlen4
      rw [sw_evalArgAt_eq_argAt4 env args hget hlt4]
      rcases hp'.2 with hcovR | hcovW
      · rcases sw_checkRConstCover_sound hsat hcovR with ⟨len, hle, hsp⟩
        have hsub := spanInRanges_slice (off := 0) (subLen := BitVec.ofNat 64 p.2) hsp (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.2 < 2 ^ 64)]; omega)
        exact ⟨hp'.1, by simpa using hsub⟩
      · exact ⟨hp'.1, (sw_checkWConstCoverWithTbl_sound hpre hsat hp'.1 hcovW).1⟩
  · intro p hp
    have hp' := hwc p hp
    cases hget : args[p.1]? with
    | none => rw [hget] at hp'; simp at hp'
    | some s =>
      rw [hget] at hp'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
      have hlt4 : p.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hget) hlen4
      rw [sw_evalArgAt_eq_argAt4 env args hget hlt4]
      rcases sw_checkWConstCoverWithTbl_sound hpre hsat hp'.1 hp'.2 with ⟨hspR, hspW⟩
      exact ⟨hp'.1, hspR, hspW⟩
  · intro s hs
    have hs' := hrs s hs
    cases hgetP : args[s.1]? with
    | none => rw [hgetP] at hs'; simp at hs'
    | some pS =>
      cases hgetL : args[s.2.1]? with
      | none => rw [hgetP, hgetL] at hs'; simp at hs'
      | some lS =>
        rw [hgetP, hgetL] at hs'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
        have hltP : s.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hgetP) hlen4
        have hltL : s.2.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hgetL) hlen4
        rw [sw_evalArgAt_eq_argAt4 env args hgetP hltP, sw_evalArgAt_eq_argAt4 env args hgetL hltL]
        rcases sw_checkSliceArg_sound hpre hsat hs'.2 with ⟨hle, hsp⟩
        exact ⟨hs'.1, hle, hsp⟩
  · intro ct hct
    have hct' := hwt ct hct
    cases hgetB : args[ct.baseArgIdx]? with
    | none => rw [hgetB] at hct'; simp at hct'
    | some baseS =>
      cases hgetM : args[ct.maskArgIdx]? with
      | none => rw [hgetB, hgetM] at hct'; simp at hct'
      | some maskS =>
        rw [hgetB, hgetM] at hct'; dsimp only at hct'
        unfold checkSWWritableTableArg at hct'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hct'
        rcases hct' with ⟨⟨hsh, hprod⟩, hany⟩
        rcases List.any_eq_true.mp hany with ⟨t, ht_mem, htok⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htok
        rcases htok with ⟨⟨⟨hbv, hmv⟩, hsh_eq⟩, hmax_le⟩
        have hltB : ct.baseArgIdx < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hgetB) hlen4
        have hltM : ct.maskArgIdx < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hgetM) hlen4
        have hbase_eq : argAt4 (evalArgAt env args 0) (evalArgAt env args 1)
            (evalArgAt env args 2) (evalArgAt env args 3) ct.baseArgIdx =
            argAt4 a0 a1 a2 a3 t.baseArgIdx := by
          rw [sw_evalArgAt_eq_argAt4 env args hgetB hltB]
          have hv := hsat.1 baseS; rw [hbv] at hv; exact hv
        have hmask_eq : argAt4 (evalArgAt env args 0) (evalArgAt env args 1)
            (evalArgAt env args 2) (evalArgAt env args 3) ct.maskArgIdx =
            argAt4 a0 a1 a2 a3 t.maskArgIdx := by
          rw [sw_evalArgAt_eq_argAt4 env args hgetM hltM]
          have hv := hsat.1 maskS; rw [hmv] at hv; exact hv
        have htsat := hpre.2.2.2.1 t ht_mem
        unfold WritableTableExtentSat at htsat ⊢
        rw [hbase_eq, hmask_eq, hsh_eq]
        exact ⟨hsh_eq ▸ hsh, Nat.le_trans htsat.2.1 hmax_le, hsh_eq ▸ hprod,
               htsat.2.2.2.1, htsat.2.2.2.2⟩
  · intro b hb
    have hb' := hab b hb
    cases hget : args[b.1]? with
    | none => rw [hget] at hb'; simp at hb'
    | some s =>
      rw [hget] at hb'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
      have hlt4 : b.1 < 4 := Nat.lt_of_lt_of_le (sw_getElem?_lt_length hget) hlen4
      rw [sw_evalArgAt_eq_argAt4 env args hget hlt4]
      have hlb := sw_getLowerBound_sound hsat s
      cases hub : getSWUpperBound st s with
      | none => rw [hub] at hb'; simp at hb'
      | some hi =>
        rw [hub] at hb'; simp only [decide_eq_true_eq] at hb'
        have hub_s := sw_getUpperBound_sound hsat hub
        omega

private theorem sw_bitvec_and_toNat_le_right (a b : BitVec 64) : (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

private theorem sw_bitvec_and_toNat_le_left (a b : BitVec 64) : (a &&& b).toNat ≤ a.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

private theorem sw_bitvec_shl_eq_mul (x : BitVec 64) (sh : Nat) (hsh : sh < 30) :
    x <<< (BitVec.ofNat 64 sh).toNat = BitVec.ofNat 64 (x.toNat * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64),
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

private theorem sw_setGuardMap_sound {m : List (Nat × List SWAbsFact)}
    {readable writable : List MemRange} {env : SlotEnv} {flag : Nat} {fs : List SWAbsFact}
    {polarity : Bool}
    (hm : ∀ p ∈ m, (env p.1 != 0#64) = polarity → ∀ f ∈ p.2, SWAbsFactSat readable writable env f)
    (hfs : (env flag != 0#64) = polarity → ∀ f ∈ fs, SWAbsFactSat readable writable env f) :
    ∀ p ∈ setSWGuardMap m flag fs, (env p.1 != 0#64) = polarity → ∀ f ∈ p.2, SWAbsFactSat readable writable env f := by
  intro p hp hpol f hf
  unfold setSWGuardMap at hp
  split at hp
  · simp only [List.mem_filter] at hp
    exact hm p hp.1 hpol f hf
  · rcases List.mem_cons.mp hp with rfl | hp'
    · exact hfs hpol f hf
    · simp only [List.mem_filter] at hp'
      exact hm p hp'.1 hpol f hf

private theorem sw_transferBinOp_sound {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {st : SWAbsState}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    (op : ScalarBinOp) (dst lhs rhs : Nat) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable
      (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)))
      (swTransferBinOp pre st op dst lhs rhs) := by
  unfold swTransferBinOp
  dsimp only
  -- 1. Prove `resVal` soundness
  have hresVal : SWAbsValSat pre a0 a1 a2 a3 (evalScalarBinOp op (env lhs) (env rhs))
      (match op with
       | .band =>
         match pre.writableTables.findIdx? (fun t => getSWAbsSlot st rhs == SWAbsVal.entryArg t.maskArgIdx || getSWAbsSlot st lhs == SWAbsVal.entryArg t.maskArgIdx) with
         | some tblIdx => .tblIdx tblIdx
         | none =>
           match getSWConstNat st rhs with
           | some m => .range 0 m
           | none => match getSWConstNat st lhs with | some m => .range 0 m | none => .top
       | .shl =>
         match getSWAbsSlot st lhs, getSWConstNat st rhs with
         | .tblIdx tblIdx, some sh =>
           match pre.writableTables[tblIdx]? with
           | some t => if t.strideShift == sh then .tblByteOff tblIdx else .top
           | none => .top
         | .range lo hi, some sh =>
           if sh < 62 && hi * (2 ^ sh) < 2 ^ 62 then
             .range (lo * (2 ^ sh)) (hi * (2 ^ sh))
           else .top
         | .constVal c, some sh =>
           if sh < 62 && c.toNat * (2 ^ sh) < 2 ^ 62 then
             .range (c.toNat * (2 ^ sh)) (c.toNat * (2 ^ sh))
           else .top
         | _, _ => .top
       | .shr =>
         match getSWConstNat st rhs, getSWUpperBound st lhs with
         | some sh, some h => .range (getSWLowerBound st lhs / 2 ^ (sh % 64)) (h / 2 ^ (sh % 64))
         | _, _ => .top
       | .mul =>
         match getSWConstNat st lhs, getSWConstNat st rhs with
         | _, some c =>
           match getSWUpperBound st lhs with
           | some h => if h * c < 2 ^ 62 then .range (getSWLowerBound st lhs * c) (h * c) else .top
           | none => .top
         | some c, _ =>
           match getSWUpperBound st rhs with
           | some h => if c * h < 2 ^ 62 then .range (c * getSWLowerBound st rhs) (c * h) else .top
           | none => .top
         | none, none => .top
       | .add =>
         match getSWAbsSlot st lhs, getSWAbsSlot st rhs, getSWConstNat st lhs, getSWConstNat st rhs with
         | .entryArg bArg, .tblByteOff tblIdx, _, _ =>
           match pre.writableTables[tblIdx]? with
           | some t => if t.baseArgIdx == bArg then .tblEntryPtr tblIdx else .top
           | none => .top
         | .tblByteOff tblIdx, .entryArg bArg, _, _ =>
           match pre.writableTables[tblIdx]? with
           | some t => if t.baseArgIdx == bArg then .tblEntryPtr tblIdx else .top
           | none => .top
         | .tblEntryPtr tblIdx, _, _, some c =>
           match pre.writableTables[tblIdx]? with
           | some t => if c ≤ 2 ^ t.strideShift then .tblEntryPlus tblIdx c else .top
           | none => .top
         | .entryArg bArg, _, _, some c =>
           match getSWUpperBound st lhs with
           | some h =>
             if h + c < 2 ^ 62 then .range (getSWLowerBound st lhs + c) (h + c)
             else if c < 2 ^ 62 then .ptrPlusConst bArg c else .top
           | none => if c < 2 ^ 62 then .ptrPlusConst bArg c else .top
         | _, _, _, some c =>
           match getSWUpperBound st lhs with
           | some h => if h + c < 2 ^ 62 then .range (getSWLowerBound st lhs + c) (h + c) else .top
           | none => .top
         | _, _, some c, _ =>
           match getSWUpperBound st rhs with
           | some h => if c + h < 2 ^ 62 then .range (c + getSWLowerBound st rhs) (c + h) else .top
           | none => .top
         | _, _, _, _ => .top
       | _ => .top) := by
    cases op with
    | band =>
      simp only [evalScalarBinOp]
      cases hfi : pre.writableTables.findIdx? (fun t => getSWAbsSlot st rhs == SWAbsVal.entryArg t.maskArgIdx || getSWAbsSlot st lhs == SWAbsVal.entryArg t.maskArgIdx) with
      | some tblIdx =>
        rcases sw_findIdx?_spec hfi with ⟨t, ht, hcond⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond
        refine ⟨t, ht, ?_⟩
        rcases hcond with hr | hl
        · have hv := hsat.1 rhs; rw [hr] at hv; simp only [SWAbsValSat] at hv
          rw [← hv]; exact sw_bitvec_and_toNat_le_right _ _
        · have hv := hsat.1 lhs; rw [hl] at hv; simp only [SWAbsValSat] at hv
          rw [← hv]; exact sw_bitvec_and_toNat_le_left _ _
      | none =>
        cases hcR : getSWConstNat st rhs with
        | some m =>
          have hrm := sw_getConstNat_sound hsat hcR
          exact ⟨Nat.zero_le _, by rw [← hrm]; exact sw_bitvec_and_toNat_le_right _ _⟩
        | none =>
          cases hcL : getSWConstNat st lhs with
          | some m =>
            have hlm := sw_getConstNat_sound hsat hcL
            exact ⟨Nat.zero_le _, by rw [← hlm]; exact sw_bitvec_and_toNat_le_left _ _⟩
          | none => trivial
    | shl =>
      simp only [evalScalarBinOp]
      cases hvL : getSWAbsSlot st lhs with
      | tblIdx tblIdx =>
        cases hcR : getSWConstNat st rhs with
        | none => exact trivial
        | some sh =>
          dsimp only
          cases ht : pre.writableTables[tblIdx]? with
          | none => trivial
          | some t =>
            dsimp only; split
            · rename_i hsh_eq
              have hsh : t.strideShift = sh := eq_of_beq hsh_eq
              have htsat := hpre.2.2.2.1 t (sw_getElem?_mem ht)
              have hsh_lt : sh < 30 := by have := htsat.1; omega
              have hvs := hsat.1 lhs; rw [hvL] at hvs
              rcases hvs with ⟨t', ht', hle⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have hrm := sw_getConstNat_sound hsat hcR
              refine ⟨t, (env lhs).toNat, ht, hle, ?_⟩
              rw [hrm, Nat.mod_eq_of_lt (by omega : sh < 64), hsh]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            · trivial
      | range lo hi =>
        cases hcR : getSWConstNat st rhs with
        | none => exact trivial
        | some sh =>
          dsimp only; split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨hsh_lt, hhi_lt⟩
            have hvs := hsat.1 lhs; rw [hvL] at hvs
            rcases hvs with ⟨hlo, hhi⟩
            have hrm := sw_getConstNat_sound hsat hcR
            have hprod_le : (env lhs).toNat * 2 ^ sh ≤ hi * 2 ^ sh := Nat.mul_le_mul_right (2 ^ sh) hhi
            have hlo_le : lo * 2 ^ sh ≤ (env lhs).toNat * 2 ^ sh := Nat.mul_le_mul_right (2 ^ sh) hlo
            have hval : ((env lhs) <<< ((env rhs).toNat % 64)).toNat = (env lhs).toNat * 2 ^ sh := by
              rw [hrm, Nat.mod_eq_of_lt (by omega : sh < 64), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
              exact Nat.mod_eq_of_lt (by omega)
            simp only [SWAbsValSat]; omega
          · trivial
      | constVal c =>
        cases hcR : getSWConstNat st rhs with
        | none => exact trivial
        | some sh =>
          dsimp only; split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨hsh_lt, hc_lt⟩
            have hvs := hsat.1 lhs; rw [hvL] at hvs; simp only [SWAbsValSat] at hvs
            have hrm := sw_getConstNat_sound hsat hcR
            have hval : ((env lhs) <<< ((env rhs).toNat % 64)).toNat = c.toNat * 2 ^ sh := by
              rw [hvs, hrm, Nat.mod_eq_of_lt (by omega : sh < 64), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
              exact Nat.mod_eq_of_lt (by omega)
            simp only [SWAbsValSat]; omega
          · trivial
      | _ => exact trivial
    | shr =>
      simp only [evalScalarBinOp]
      cases hcR : getSWConstNat st rhs with
      | none => trivial
      | some sh =>
        cases hub : getSWUpperBound st lhs with
        | none => trivial
        | some h =>
          dsimp only
          have hlb := sw_getLowerBound_sound hsat lhs
          have hub_s := sw_getUpperBound_sound hsat hub
          have hrm := sw_getConstNat_sound hsat hcR
          have hval : (env lhs >>> ((env rhs).toNat % 64)).toNat = (env lhs).toNat / 2 ^ (sh % 64) := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hrm]
          simp only [SWAbsValSat]
          rw [hval]
          exact ⟨Nat.div_le_div_right hlb, Nat.div_le_div_right hub_s⟩
    | mul =>
      simp only [evalScalarBinOp]
      have hmul_rc : ∀ c, getSWConstNat st rhs = some c →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs * env rhs)
            (match getSWUpperBound st lhs with
             | some h => if h * c < 2 ^ 62 then .range (getSWLowerBound st lhs * c) (h * c) else .top
             | none => .top) := by
        intro c hcR
        cases hub : getSWUpperBound st lhs with
        | none => trivial
        | some h =>
          dsimp only; split
          · rename_i hlt
            have hlb := sw_getLowerBound_sound hsat lhs
            have hub_s := sw_getUpperBound_sound hsat hub
            have hrm := sw_getConstNat_sound hsat hcR
            have hlo_le : getSWLowerBound st lhs * c ≤ (env lhs).toNat * c := Nat.mul_le_mul_right c hlb
            have hhi_le : (env lhs).toNat * c ≤ h * c := Nat.mul_le_mul_right c hub_s
            have hprod : (env lhs * env rhs).toNat = (env lhs).toNat * c := by
              rw [BitVec.toNat_mul, hrm, Nat.mod_eq_of_lt (by omega)]
            simp only [SWAbsValSat]; omega
          · trivial
      have hmul_lc : ∀ c, getSWConstNat st lhs = some c →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs * env rhs)
            (match getSWUpperBound st rhs with
             | some h => if c * h < 2 ^ 62 then .range (c * getSWLowerBound st rhs) (c * h) else .top
             | none => .top) := by
        intro c hcL
        cases hub : getSWUpperBound st rhs with
        | none => trivial
        | some h =>
          dsimp only; split
          · rename_i hlt
            have hlb := sw_getLowerBound_sound hsat rhs
            have hub_s := sw_getUpperBound_sound hsat hub
            have hlm := sw_getConstNat_sound hsat hcL
            have hlo_le : c * getSWLowerBound st rhs ≤ c * (env rhs).toNat := Nat.mul_le_mul_left c hlb
            have hhi_le : c * (env rhs).toNat ≤ c * h := Nat.mul_le_mul_left c hub_s
            have hprod : (env lhs * env rhs).toNat = c * (env rhs).toNat := by
              rw [BitVec.toNat_mul, hlm, Nat.mod_eq_of_lt (by omega)]
            simp only [SWAbsValSat]; omega
          · trivial
      cases hcL : getSWConstNat st lhs <;> cases hcR : getSWConstNat st rhs <;> dsimp only
      all_goals first
        | exact trivial
        | exact hmul_rc _ hcR
        | exact hmul_lc _ hcL
    | add =>
      simp only [evalScalarBinOp]
      have hadd_rc : ∀ c, getSWConstNat st rhs = some c →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (match getSWUpperBound st lhs with
             | some h => if h + c < 2 ^ 62 then .range (getSWLowerBound st lhs + c) (h + c) else .top
             | none => .top) := by
        intro c hcR
        cases hub : getSWUpperBound st lhs with
        | none => trivial
        | some h =>
          dsimp only; split
          · rename_i hlt
            have hlb := sw_getLowerBound_sound hsat lhs
            have hub_s := sw_getUpperBound_sound hsat hub
            have hrm := sw_getConstNat_sound hsat hcR
            have hsum : (env lhs + env rhs).toNat = (env lhs).toNat + c := by
              rw [BitVec.toNat_add, hrm, Nat.mod_eq_of_lt (by omega)]
            simp only [SWAbsValSat]; omega
          · trivial
      have hadd_lc : ∀ c, getSWConstNat st lhs = some c →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (match getSWUpperBound st rhs with
             | some h => if c + h < 2 ^ 62 then .range (c + getSWLowerBound st rhs) (c + h) else .top
             | none => .top) := by
        intro c hcL
        cases hub : getSWUpperBound st rhs with
        | none => trivial
        | some h =>
          dsimp only; split
          · rename_i hlt
            have hlb := sw_getLowerBound_sound hsat rhs
            have hub_s := sw_getUpperBound_sound hsat hub
            have hlm := sw_getConstNat_sound hsat hcL
            have hsum : (env lhs + env rhs).toNat = c + (env rhs).toNat := by
              rw [BitVec.toNat_add, hlm, Nat.mod_eq_of_lt (by omega)]
            simp only [SWAbsValSat]; omega
          · trivial
      have hadd_arg_tbl : ∀ bArg tblIdx, getSWAbsSlot st lhs = .entryArg bArg → getSWAbsSlot st rhs = .tblByteOff tblIdx →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (match pre.writableTables[tblIdx]? with | some t => if t.baseArgIdx == bArg then .tblEntryPtr tblIdx else .top | none => .top) := by
        intro bArg tblIdx hvL hvR
        cases ht : pre.writableTables[tblIdx]? with
        | none => trivial
        | some t =>
          dsimp only; split
          · rename_i hbEq
            have hb : t.baseArgIdx = bArg := eq_of_beq hbEq
            have hL := hsat.1 lhs; rw [hvL] at hL; simp only [SWAbsValSat] at hL
            have hR := hsat.1 rhs; rw [hvR] at hR
            rcases hR with ⟨t', idxT, ht', hle, heqR⟩
            rw [ht] at ht'; injection ht' with hteq; subst hteq
            exact ⟨t, idxT, ht, hle, by rw [hL, heqR, hb]⟩
          · trivial
      have hadd_tbl_arg : ∀ tblIdx bArg, getSWAbsSlot st lhs = .tblByteOff tblIdx → getSWAbsSlot st rhs = .entryArg bArg →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (match pre.writableTables[tblIdx]? with | some t => if t.baseArgIdx == bArg then .tblEntryPtr tblIdx else .top | none => .top) := by
        intro tblIdx bArg hvL hvR
        cases ht : pre.writableTables[tblIdx]? with
        | none => trivial
        | some t =>
          dsimp only; split
          · rename_i hbEq
            have hb : t.baseArgIdx = bArg := eq_of_beq hbEq
            have hL := hsat.1 lhs; rw [hvL] at hL
            have hR := hsat.1 rhs; rw [hvR] at hR; simp only [SWAbsValSat] at hR
            rcases hL with ⟨t', idxT, ht', hle, heqL⟩
            rw [ht] at ht'; injection ht' with hteq; subst hteq
            exact ⟨t, idxT, ht, hle, by rw [heqL, hR, hb, BitVec.add_comm]⟩
          · trivial
      have hadd_tbl_c : ∀ tblIdx c, getSWAbsSlot st lhs = .tblEntryPtr tblIdx → getSWConstNat st rhs = some c →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (match pre.writableTables[tblIdx]? with | some t => if c ≤ 2 ^ t.strideShift then .tblEntryPlus tblIdx c else .top | none => .top) := by
        intro tblIdx c hvL hcR
        cases ht : pre.writableTables[tblIdx]? with
        | none => trivial
        | some t =>
          dsimp only; split
          · rename_i hcle
            have hL := hsat.1 lhs; rw [hvL] at hL
            rcases hL with ⟨t', idxT, ht', hle, heqL⟩
            rw [ht] at ht'; injection ht' with hteq; subst hteq
            have hrm := sw_getConstNat_sound hsat hcR
            have hr_bv : env rhs = BitVec.ofNat 64 c :=
              BitVec.eq_of_toNat_eq (by rw [hrm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hrm]; exact (env rhs).isLt)])
            exact ⟨t, idxT, ht, hle, hcle, by rw [heqL, hr_bv]⟩
          · trivial
      have hadd_arg_c : ∀ bArg c, getSWAbsSlot st lhs = .entryArg bArg → getSWConstNat st rhs = some c →
          SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (match getSWUpperBound st lhs with
             | some h =>
               if h + c < 2 ^ 62 then .range (getSWLowerBound st lhs + c) (h + c)
               else if c < 2 ^ 62 then .ptrPlusConst bArg c else .top
             | none => if c < 2 ^ 62 then .ptrPlusConst bArg c else .top) := by
        intro bArg c hvL hcR
        have hptr : SWAbsValSat pre a0 a1 a2 a3 (env lhs + env rhs)
            (if c < 2 ^ 62 then .ptrPlusConst bArg c else .top) := by
          split
          · rename_i hclt
            have hL := hsat.1 lhs; rw [hvL] at hL; simp only [SWAbsValSat] at hL
            have hrm := sw_getConstNat_sound hsat hcR
            have hr_bv : env rhs = BitVec.ofNat 64 c :=
              BitVec.eq_of_toNat_eq (by rw [hrm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            exact ⟨by rw [hL, hr_bv], hclt⟩
          · trivial
        have hrange := hadd_rc c hcR
        cases hub : getSWUpperBound st lhs with
        | none => exact hptr
        | some h =>
          rw [hub] at hrange
          dsimp only at hrange ⊢
          split
          · rename_i hlt
            rw [if_pos hlt] at hrange
            exact hrange
          · exact hptr
      cases hvL : getSWAbsSlot st lhs <;> cases hvR : getSWAbsSlot st rhs <;>
        cases hcL : getSWConstNat st lhs <;> cases hcR : getSWConstNat st rhs <;> dsimp only
      all_goals first
        | exact trivial
        | exact hadd_arg_tbl _ _ hvL hvR
        | exact hadd_tbl_arg _ _ hvL hvR
        | exact hadd_tbl_c _ _ hvL hcR
        | exact hadd_arg_c _ _ hvL hcR
        | exact hadd_rc _ hcR
        | exact hadd_lc _ hcL
    | _ => trivial
  -- 2. Base updated state
  have hst1 := sw_setAbsSlotVal_sound hsat dst (evalScalarBinOp op (env lhs) (env rhs)) _ hresVal
  -- 3. Extra facts (`eqSumConst`)
  have hextra : ∀ f ∈ (match op with
      | .add =>
        if dst != lhs then
          match getSWConstNat st rhs, getSWUpperBound st lhs with
          | some c, some h => if h + c < 2 ^ 62 then [SWAbsFact.eqSumConst dst lhs c] else []
          | _, _ => []
        else []
      | _ => []),
      SWAbsFactSat readable writable (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs))) f := by
    intro f hf
    cases op with
    | add =>
      dsimp only at hf; split at hf
      · rename_i hne
        have hne' : dst ≠ lhs := bne_iff_ne.mp hne
        cases hcR : getSWConstNat st rhs with
        | none => rw [hcR] at hf; cases hf
        | some c =>
          cases hub : getSWUpperBound st lhs with
          | none => rw [hcR, hub] at hf; cases hf
          | some h =>
            rw [hcR, hub] at hf; dsimp only at hf; split at hf
            · rename_i hlt
              simp only [List.mem_singleton] at hf; subst hf
              have hrm := sw_getConstNat_sound hsat hcR
              have hub_s := sw_getUpperBound_sound hsat hub
              simp only [SWAbsFactSat, updateSlot, beq_self_eq_true, ↓reduceIte,
                beq_false_of_ne (Ne.symm hne'), Bool.false_eq_true, evalScalarBinOp, BitVec.toNat_add, hrm]
              rw [Nat.mod_eq_of_lt (by omega)]
            · cases hf
      · cases hf
    | _ => cases hf
  have hst2 := sw_addSWFacts_sound hst1 _ hextra
  -- 4. Guard true & guard false facts
  refine ⟨hst2.1, hst2.2.1, sw_setGuardMap_sound hst2.2.2.1 ?_, sw_setGuardMap_sound hst2.2.2.2 ?_⟩
  · -- guardTrue
    intro hnz f hf
    split at hf
    · cases hf
    · rename_i hne_both
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne_both
      rcases hne_both with ⟨hneL, hneR⟩
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte] at hnz
      cases op with
      | ult =>
        have hlt_bv : (env lhs).toNat < (env rhs).toNat := by
          simp only [evalScalarBinOp, BitVec.ult] at hnz
          by_cases hlt : (env lhs).toNat < (env rhs).toNat
          · exact hlt
          · simp [hlt] at hnz
        simp only [List.mem_append] at hf
        rcases hf with hf1 | hf2
        · cases hcR : getSWConstNat st rhs with
          | none => rw [hcR] at hf1; cases hf1
          | some c =>
            rw [hcR] at hf1; dsimp only at hf1; split at hf1
            · simp only [List.mem_singleton] at hf1; subst hf1
              have hrm := sw_getConstNat_sound hsat hcR
              simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte]; omega
            · cases hf1
        · cases hcL : getSWConstNat st lhs with
          | none => rw [hcL] at hf2; cases hf2
          | some c =>
            rw [hcL] at hf2; simp only [List.mem_singleton] at hf2; subst hf2
            have hlm := sw_getConstNat_sound hsat hcL
            simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte]; omega
      | ule =>
        have hle_bv : (env lhs).toNat ≤ (env rhs).toNat := by
          simp only [evalScalarBinOp, BitVec.ule] at hnz
          by_cases hle : (env lhs).toNat ≤ (env rhs).toNat
          · exact hle
          · simp [hle] at hnz
        simp only [List.mem_append] at hf
        rcases hf with (hf1 | hf2) | hf3
        · cases hcR : getSWConstNat st rhs with
          | none => rw [hcR] at hf1; cases hf1
          | some c =>
            rw [hcR] at hf1; simp only [List.mem_singleton] at hf1; subst hf1
            have hrm := sw_getConstNat_sound hsat hcR
            simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte]; omega
        · cases hcL : getSWConstNat st lhs with
          | none => rw [hcL] at hf2; cases hf2
          | some c =>
            rw [hcL] at hf2; simp only [List.mem_singleton] at hf2; subst hf2
            have hlm := sw_getConstNat_sound hsat hcL
            simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [List.mem_singleton] at hf3; subst hf3
          simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte]; omega
      | eq =>
        have heq_bv : env lhs = env rhs := by
          simp only [evalScalarBinOp] at hnz
          by_cases he : env lhs = env rhs
          · exact he
          · simp [beq_false_of_ne he] at hnz
        simp only [List.mem_append] at hf
        rcases hf with hf1 | hf2
        · cases hcR : getSWConstNat st rhs with
          | none => rw [hcR] at hf1; cases hf1
          | some c =>
            rw [hcR] at hf1; have hrm := sw_getConstNat_sound hsat hcR
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf1
            rcases hf1 with hfe | hfe
            · subst hfe; simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte, heq_bv, hrm]; exact Nat.le_refl _
            · subst hfe; simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte, heq_bv, hrm]; exact Nat.le_refl _
        · cases hcL : getSWConstNat st lhs with
          | none => rw [hcL] at hf2; cases hf2
          | some c =>
            rw [hcL] at hf2; have hlm := sw_getConstNat_sound hsat hcL
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf2
            rcases hf2 with hfe | hfe
            · subst hfe; simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte, ← heq_bv, hlm]; exact Nat.le_refl _
            · subst hfe; simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte, ← heq_bv, hlm]; exact Nat.le_refl _
      | band =>
        have hbothL : (env lhs != 0#64) = true := by
          simp only [evalScalarBinOp] at hnz
          apply bne_iff_ne.mpr; intro h0; rw [h0] at hnz; simp at hnz
        have hbothR : (env rhs != 0#64) = true := by
          simp only [evalScalarBinOp] at hnz
          apply bne_iff_ne.mpr; intro h0; rw [h0] at hnz; simp at hnz
        rw [List.mem_filter] at hf
        rcases hf with ⟨hfmem, hfnm⟩
        have hnm : swFactMentions dst f = false := by simpa using hfnm
        have hold : SWAbsFactSat readable writable env f := by
          rcases List.mem_append.mp hfmem with hfl | hfr
          · unfold getSWGuardTrue at hfl
            cases hg : st.guardTrue.find? (fun p => p.1 == lhs) with
            | none => rw [hg] at hfl; cases hfl
            | some p =>
              rw [hg] at hfl
              rcases sw_find?_mem hg with ⟨hpm, hpeq⟩
              have hp1 : p.1 = lhs := eq_of_beq hpeq
              exact hsat.2.2.1 p hpm (by rw [hp1]; exact hbothL) f hfl
          · unfold getSWGuardTrue at hfr
            cases hg : st.guardTrue.find? (fun p => p.1 == rhs) with
            | none => rw [hg] at hfr; cases hfr
            | some p =>
              rw [hg] at hfr
              rcases sw_find?_mem hg with ⟨hpm, hpeq⟩
              have hp1 : p.1 = rhs := eq_of_beq hpeq
              exact hsat.2.2.1 p hpm (by rw [hp1]; exact hbothR) f hfr
        exact sw_fact_unchanged_update hnm hold
      | _ => cases hf
  · -- guardFalse
    intro hz f hf
    split at hf
    · cases hf
    · rename_i hne_both
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne_both
      rcases hne_both with ⟨hneL, hneR⟩
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte] at hz
      cases op with
      | ult =>
        have hge_bv : (env rhs).toNat ≤ (env lhs).toNat := by
          simp only [evalScalarBinOp, BitVec.ult] at hz
          by_cases hlt : (env lhs).toNat < (env rhs).toNat
          · simp [hlt] at hz
          · omega
        simp only [List.mem_append] at hf
        rcases hf with (hf1 | hf2) | hf3
        · cases hcR : getSWConstNat st rhs with
          | none => rw [hcR] at hf1; cases hf1
          | some c =>
            rw [hcR] at hf1; simp only [List.mem_singleton] at hf1; subst hf1
            have hrm := sw_getConstNat_sound hsat hcR
            simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte]; omega
        · cases hcL : getSWConstNat st lhs with
          | none => rw [hcL] at hf2; cases hf2
          | some c =>
            rw [hcL] at hf2; simp only [List.mem_singleton] at hf2; subst hf2
            have hlm := sw_getConstNat_sound hsat hcL
            simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte]; omega
        · rcases List.mem_filterMap.mp hf3 with ⟨g, hgm, hge⟩
          have hgs := hsat.2.1 g hgm
          cases g with
          | eqSumConst d src c =>
            dsimp only at hge; split at hge
            · rename_i hdr
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hdr
              rcases hdr with ⟨rfl, hsrc_ne⟩
              injection hge with hfeq; subst hfeq
              simp only [SWAbsFactSat] at hgs ⊢
              simp only [updateSlot, beq_false_of_ne hsrc_ne, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte]; omega
            · cases hge
          | _ => cases hge
      | ule =>
        have hgt_bv : (env rhs).toNat < (env lhs).toNat := by
          simp only [evalScalarBinOp, BitVec.ule] at hz
          by_cases hle : (env lhs).toNat ≤ (env rhs).toNat
          · simp [hle] at hz
          · omega
        simp only [List.mem_append] at hf
        rcases hf with hf1 | hf2
        · cases hcR : getSWConstNat st rhs with
          | none => rw [hcR] at hf1; cases hf1
          | some c =>
            rw [hcR] at hf1; simp only [List.mem_singleton] at hf1; subst hf1
            have hrm := sw_getConstNat_sound hsat hcR
            simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneL), Bool.false_eq_true, ↓reduceIte]; omega
        · cases hcL : getSWConstNat st lhs with
          | none => rw [hcL] at hf2; cases hf2
          | some c =>
            rw [hcL] at hf2; dsimp only at hf2; split at hf2
            · simp only [List.mem_singleton] at hf2; subst hf2
              have hlm := sw_getConstNat_sound hsat hcL
              simp only [SWAbsFactSat, updateSlot, beq_false_of_ne (Ne.symm hneR), Bool.false_eq_true, ↓reduceIte]; omega
            · cases hf2
      | _ => cases hf


private theorem sw_joinSWAbsVal_left {pre : StoreWorldEntryPre} {a0 a1 a2 a3 v : BitVec 64}
    {v1 v2 : SWAbsVal} (h : SWAbsValSat pre a0 a1 a2 a3 v v1) :
    SWAbsValSat pre a0 a1 a2 a3 v (joinSWAbsVal pre v1 v2) := by
  unfold joinSWAbsVal
  split
  · exact h
  · have hfallback : SWAbsValSat pre a0 a1 a2 a3 v
        (match findTblIdxForBaseVal pre v1, findTblIdxForBaseVal pre v2 with
         | some ti1, some ti2 => if ti1 == ti2 then .tblEntryPtr ti1 else .top
         | _, _ => .top) := by
      cases hf1 : findTblIdxForBaseVal pre v1 with
      | none => trivial
      | some ti1 =>
        cases hf2 : findTblIdxForBaseVal pre v2 with
        | none => trivial
        | some ti2 =>
          dsimp only; split
          · exact sw_findTblIdx_sat h hf1
          · trivial
    cases v1 <;> cases v2 <;> dsimp only
    all_goals try exact hfallback
    · simp only [SWAbsValSat] at h ⊢; subst h; exact ⟨Nat.min_le_left _ _, sw_le_nat_max_left _ _⟩
    · simp only [SWAbsValSat] at h ⊢; subst h; exact ⟨Nat.min_le_left _ _, sw_le_nat_max_left _ _⟩
    · simp only [SWAbsValSat] at h ⊢; exact ⟨Nat.le_trans (Nat.min_le_left _ _) h.1, Nat.le_trans h.2 (sw_le_nat_max_left _ _)⟩
    · simp only [SWAbsValSat] at h ⊢; exact ⟨Nat.le_trans (Nat.min_le_left _ _) h.1, Nat.le_trans h.2 (sw_le_nat_max_left _ _)⟩

private theorem sw_joinSWAbsVal_right {pre : StoreWorldEntryPre} {a0 a1 a2 a3 v : BitVec 64}
    {v1 v2 : SWAbsVal} (h : SWAbsValSat pre a0 a1 a2 a3 v v2) :
    SWAbsValSat pre a0 a1 a2 a3 v (joinSWAbsVal pre v1 v2) := by
  unfold joinSWAbsVal
  split
  · rename_i heq; have hv := eq_of_beq heq; rw [hv]; exact h
  · have hfallback : SWAbsValSat pre a0 a1 a2 a3 v
        (match findTblIdxForBaseVal pre v1, findTblIdxForBaseVal pre v2 with
         | some ti1, some ti2 => if ti1 == ti2 then .tblEntryPtr ti1 else .top
         | _, _ => .top) := by
      cases hf1 : findTblIdxForBaseVal pre v1 with
      | none => trivial
      | some ti1 =>
        cases hf2 : findTblIdxForBaseVal pre v2 with
        | none => trivial
        | some ti2 =>
          dsimp only; split
          · rename_i hti; have hteq := eq_of_beq hti; rw [hteq]; exact sw_findTblIdx_sat h hf2
          · trivial
    cases v1 <;> cases v2 <;> dsimp only
    all_goals try exact hfallback
    · simp only [SWAbsValSat] at h ⊢; subst h; exact ⟨Nat.min_le_right _ _, sw_le_nat_max_right _ _⟩
    · simp only [SWAbsValSat] at h ⊢; exact ⟨Nat.le_trans (Nat.min_le_right _ _) h.1, Nat.le_trans h.2 (sw_le_nat_max_right _ _)⟩
    · simp only [SWAbsValSat] at h ⊢; subst h; exact ⟨Nat.min_le_right _ _, sw_le_nat_max_right _ _⟩
    · simp only [SWAbsValSat] at h ⊢; exact ⟨Nat.le_trans (Nat.min_le_right _ _) h.1, Nat.le_trans h.2 (sw_le_nat_max_right _ _)⟩

private theorem sw_joinAbsState_left {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {stT stE stJ : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env stT)
    (hj : joinSWAbsState pre stT stE = some stJ) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable env stJ := by
  unfold joinSWAbsState at hj
  split at hj
  · cases hj
  · injection hj with hjEq; subst hjEq
    refine ⟨?_, ?_, by simp, by simp⟩
    · intro s
      unfold getSWAbsSlot; dsimp only
      cases hf : (stT.slots.filterMap (fun p =>
          match joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
          | .top => none | v => some (p.1, v))).find? (fun p => p.1 == s) with
      | none =>
        change SWAbsValSat pre a0 a1 a2 a3 (env s) (match (stT.slots.filterMap (fun p =>
          match joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
          | .top => none | v => some (p.1, v))).find? (fun p => p.1 == s) with | some (_, v) => v | none => .top)
        rw [hf]; trivial
      | some q =>
        change SWAbsValSat pre a0 a1 a2 a3 (env s) (match (stT.slots.filterMap (fun p =>
          match joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
          | .top => none | v => some (p.1, v))).find? (fun p => p.1 == s) with | some (_, v) => v | none => .top)
        rw [hf]
        rcases sw_find?_mem hf with ⟨hm, hqeq⟩
        have hqs : q.1 = s := eq_of_beq hqeq
        rcases List.mem_filterMap.mp hm with ⟨p, _, hpmap⟩
        cases hjv : joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
        | top => rw [hjv] at hpmap; cases hpmap
        | _ =>
          rw [hjv] at hpmap; injection hpmap with hqpair; subst hqpair
          simp only at hqs; subst hqs
          dsimp only; rw [← hjv]
          exact sw_joinSWAbsVal_left (hsat.1 p.1)
    · intro f hf
      simp only [List.mem_filter] at hf
      exact hsat.2.1 f hf.1

private theorem sw_joinAbsState_right {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {env : SlotEnv} {stT stE stJ : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env stE)
    (hj : joinSWAbsState pre stT stE = some stJ) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable env stJ := by
  unfold joinSWAbsState at hj
  split at hj
  · cases hj
  · injection hj with hjEq; subst hjEq
    refine ⟨?_, ?_, by simp, by simp⟩
    · intro s
      unfold getSWAbsSlot; dsimp only
      cases hf : (stT.slots.filterMap (fun p =>
          match joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
          | .top => none | v => some (p.1, v))).find? (fun p => p.1 == s) with
      | none =>
        change SWAbsValSat pre a0 a1 a2 a3 (env s) (match (stT.slots.filterMap (fun p =>
          match joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
          | .top => none | v => some (p.1, v))).find? (fun p => p.1 == s) with | some (_, v) => v | none => .top)
        rw [hf]; trivial
      | some q =>
        change SWAbsValSat pre a0 a1 a2 a3 (env s) (match (stT.slots.filterMap (fun p =>
          match joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
          | .top => none | v => some (p.1, v))).find? (fun p => p.1 == s) with | some (_, v) => v | none => .top)
        rw [hf]
        rcases sw_find?_mem hf with ⟨hm, hqeq⟩
        have hqs : q.1 = s := eq_of_beq hqeq
        rcases List.mem_filterMap.mp hm with ⟨p, _, hpmap⟩
        cases hjv : joinSWAbsVal pre (getSWAbsSlot stT p.1) (getSWAbsSlot stE p.1) with
        | top => rw [hjv] at hpmap; cases hpmap
        | _ =>
          rw [hjv] at hpmap; injection hpmap with hqpair; subst hqpair
          simp only at hqs; subst hqs
          dsimp only; rw [← hjv]
          exact sw_joinSWAbsVal_right (hsat.1 p.1)
    · intro f hf
      simp only [List.mem_filter] at hf
      exact hsat.2.1 f (List.contains_iff_mem.mp hf.2)


private theorem sw_fact_congr {readable writable : List MemRange} {env env' : SlotEnv} {f : SWAbsFact}
    (h : ∀ s, swFactMentions s f = true → env' s = env s)
    (hsat : SWAbsFactSat readable writable env f) :
    SWAbsFactSat readable writable env' f := by
  cases f with
  | constLe c k => rw [SWAbsFactSat, h k (by simp [swFactMentions])]; exact hsat
  | slotLeConst k c => rw [SWAbsFactSat, h k (by simp [swFactMentions])]; exact hsat
  | sumConstLeSlot s1 c s2 =>
    rw [SWAbsFactSat, h s1 (by simp [swFactMentions]), h s2 (by simp [swFactMentions])]; exact hsat
  | eqSumConst d src c =>
    rw [SWAbsFactSat, h d (by simp [swFactMentions]), h src (by simp [swFactMentions])]; exact hsat
  | rSpanConst p m => rw [SWAbsFactSat, h p (by simp [swFactMentions])]; exact hsat
  | wSpanConst p m => rw [SWAbsFactSat, h p (by simp [swFactMentions])]; exact hsat
  | rSpanSlot p l =>
    rw [SWAbsFactSat, h p (by simp [swFactMentions]), h l (by simp [swFactMentions])]; exact hsat

private theorem sw_dropModified_preserves {pre : StoreWorldEntryPre} {a0 a1 a2 a3 : BitVec 64}
    {readable writable : List MemRange} {stmt : StoreWorldStmt} {numSlots : Nat}
    {env env' : SlotEnv} {st : SWAbsState}
    (hsat : SWAbsStateSat pre a0 a1 a2 a3 readable writable env st)
    (heq : ∀ s, (s < numSlots → swSlotNotWritten s stmt = true) → env' s = env s) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable env' (dropModifiedSWSlots st stmt numSlots) := by
  have hfold : ∀ (xs : List Nat) (acc : SWAbsState),
      (∀ s, SWAbsValSat pre a0 a1 a2 a3 (env s) (getSWAbsSlot acc s)) →
      (∀ f ∈ acc.facts, SWAbsFactSat readable writable env f) →
      (∀ p ∈ acc.guardTrue, (env p.1 != 0#64) = true → ∀ f ∈ p.2, SWAbsFactSat readable writable env f) →
      (∀ p ∈ acc.guardFalse, (env p.1 != 0#64) = false → ∀ f ∈ p.2, SWAbsFactSat readable writable env f) →
      let out := xs.foldl (fun a s => if swSlotNotWritten s stmt then a else invalidateSWSlot a s) acc
      (∀ s ∈ xs, swSlotNotWritten s stmt = false →
        getSWAbsSlot out s = .top ∧
        (∀ f ∈ out.facts, swFactMentions s f = false) ∧
        (∀ p ∈ out.guardTrue, p.1 ≠ s ∧ ∀ f ∈ p.2, swFactMentions s f = false) ∧
        (∀ p ∈ out.guardFalse, p.1 ≠ s ∧ ∀ f ∈ p.2, swFactMentions s f = false)) ∧
      (∀ s, getSWAbsSlot out s = .top ∨ getSWAbsSlot out s = getSWAbsSlot acc s) ∧
      (∀ f ∈ out.facts, f ∈ acc.facts) ∧
      (∀ p ∈ out.guardTrue, ∃ q ∈ acc.guardTrue, q.1 = p.1 ∧ ∀ f ∈ p.2, f ∈ q.2) ∧
      (∀ p ∈ out.guardFalse, ∃ q ∈ acc.guardFalse, q.1 = p.1 ∧ ∀ f ∈ p.2, f ∈ q.2) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ _ _ _
      exact ⟨by simp, fun _ => Or.inr rfl, fun _ h => h,
        fun p hp => ⟨p, hp, rfl, fun _ h => h⟩, fun p hp => ⟨p, hp, rfl, fun _ h => h⟩⟩
    | cons x rest ih =>
      intro acc h1 h2 h3 h4
      dsimp only [List.foldl]
      split
      · rename_i hnw
        rcases ih acc h1 h2 h3 h4 with ⟨hA, hB, hC, hD, hE⟩
        refine ⟨?_, hB, hC, hD, hE⟩
        intro s hs hwf
        rcases List.mem_cons.mp hs with rfl | hs'
        · rw [hnw] at hwf; cases hwf
        · exact hA s hs' hwf
      · rename_i hwr
        have hinv := sw_invalidateSlot_sound ⟨h1, h2, h3, h4⟩ x (env x)
        have hupd : updateSlot env x (env x) = env := by
          funext k; unfold updateSlot; split
          · rename_i he; rw [eq_of_beq he]
          · rfl
        rw [hupd] at hinv
        rcases ih (invalidateSWSlot acc x) hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 with ⟨hA, hB, hC, hD, hE⟩
        have hx_top : getSWAbsSlot (invalidateSWSlot acc x) x = .top := by
          unfold getSWAbsSlot invalidateSWSlot
          cases hf : (acc.slots.filter (fun p => p.1 != x)).find? (fun p => p.1 == x) with
          | none => rfl
          | some p =>
            rcases sw_find?_mem hf with ⟨hm, hpeq⟩
            rw [List.mem_filter] at hm
            have := eq_of_beq hpeq; simp [this] at hm
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s hs hwf
          rcases List.mem_cons.mp hs with rfl | hs'
          · refine ⟨?_, ?_, ?_, ?_⟩
            · rcases hB s with htop | heq0
              · exact htop
              · rw [heq0, hx_top]
            · intro f hf
              have hf' := hC f hf
              simp only [invalidateSWSlot, List.mem_filter, Bool.not_eq_true'] at hf'
              exact hf'.2
            · intro p hp
              rcases hD p hp with ⟨q, hqm, hq1, hq2⟩
              simp only [invalidateSWSlot, List.mem_map, List.mem_filter] at hqm
              rcases hqm with ⟨r, ⟨_, hrne⟩, rfl⟩
              exact ⟨by rw [← hq1]; exact bne_iff_ne.mp hrne, fun f hf => by
                have hf' := hq2 f hf
                simp only [List.mem_filter, Bool.not_eq_true'] at hf'; exact hf'.2⟩
            · intro p hp
              rcases hE p hp with ⟨q, hqm, hq1, hq2⟩
              simp only [invalidateSWSlot, List.mem_map, List.mem_filter] at hqm
              rcases hqm with ⟨r, ⟨_, hrne⟩, rfl⟩
              exact ⟨by rw [← hq1]; exact bne_iff_ne.mp hrne, fun f hf => by
                have hf' := hq2 f hf
                simp only [List.mem_filter, Bool.not_eq_true'] at hf'; exact hf'.2⟩
          · exact hA s hs' hwf
        · intro s
          rcases hB s with htop | heq0
          · exact Or.inl htop
          · by_cases hsx : s = x
            · subst hsx; exact Or.inl (by rw [heq0, hx_top])
            · exact Or.inr (by rw [heq0]; unfold getSWAbsSlot invalidateSWSlot; rw [sw_getSWAbsSlot_filter_ne hsx])
        · intro f hf
          have hf' := hC f hf
          simp only [invalidateSWSlot, List.mem_filter] at hf'; exact hf'.1
        · intro p hp
          rcases hD p hp with ⟨q, hqm, hq1, hq2⟩
          simp only [invalidateSWSlot, List.mem_map, List.mem_filter] at hqm
          rcases hqm with ⟨r, ⟨hrm, _⟩, rfl⟩
          exact ⟨r, hrm, hq1, fun f hf => (List.mem_filter.mp (hq2 f hf)).1⟩
        · intro p hp
          rcases hE p hp with ⟨q, hqm, hq1, hq2⟩
          simp only [invalidateSWSlot, List.mem_map, List.mem_filter] at hqm
          rcases hqm with ⟨r, ⟨hrm, _⟩, rfl⟩
          exact ⟨r, hrm, hq1, fun f hf => (List.mem_filter.mp (hq2 f hf)).1⟩
  rcases hfold (List.range numSlots) st hsat.1 hsat.2.1 hsat.2.2.1 hsat.2.2.2 with ⟨hA, hB, hC, hD, hE⟩
  unfold dropModifiedSWSlots
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    rcases hB s with htop | hsame
    · rw [htop]; trivial
    · by_cases hlt : s < numSlots
      · cases hnw : swSlotNotWritten s stmt with
        | false =>
          have h1 := (hA s (List.mem_range.mpr hlt) hnw).1
          rw [h1]; trivial
        | true =>
          rw [heq s (fun _ => hnw), hsame]; exact hsat.1 s
      · rw [heq s (fun h => absurd h hlt), hsame]; exact hsat.1 s
  · intro f hf
    apply sw_fact_congr _ (hsat.2.1 f (hC f hf))
    intro s hment
    apply heq s; intro hlt
    cases hnw : swSlotNotWritten s stmt with
    | true => rfl
    | false =>
      have hf0 := (hA s (List.mem_range.mpr hlt) hnw).2.1 f hf
      rw [hf0] at hment; cases hment
  · intro p hp hcond f hf
    rcases hD p hp with ⟨q, hqm, hq1, hq2⟩
    have hp1_eq : env' p.1 = env p.1 := by
      apply heq p.1; intro hlt
      cases hnw : swSlotNotWritten p.1 stmt with
      | true => rfl
      | false =>
        have hne := (hA p.1 (List.mem_range.mpr hlt) hnw).2.2.1 p hp
        exact absurd rfl hne.1
    rw [hp1_eq, ← hq1] at hcond
    apply sw_fact_congr _ (hsat.2.2.1 q hqm hcond f (hq2 f hf))
    intro s hment
    apply heq s; intro hlt
    cases hnw : swSlotNotWritten s stmt with
    | true => rfl
    | false =>
      have hf0 := ((hA s (List.mem_range.mpr hlt) hnw).2.2.1 p hp).2 f hf
      rw [hf0] at hment; cases hment
  · intro p hp hcond f hf
    rcases hE p hp with ⟨q, hqm, hq1, hq2⟩
    have hp1_eq : env' p.1 = env p.1 := by
      apply heq p.1; intro hlt
      cases hnw : swSlotNotWritten p.1 stmt with
      | true => rfl
      | false =>
        have hne := (hA p.1 (List.mem_range.mpr hlt) hnw).2.2.2 p hp
        exact absurd rfl hne.1
    rw [hp1_eq, ← hq1] at hcond
    apply sw_fact_congr _ (hsat.2.2.2 q hqm hcond f (hq2 f hf))
    intro s hment
    apply heq s; intro hlt
    cases hnw : swSlotNotWritten s stmt with
    | true => rfl
    | false =>
      have hf0 := ((hA s (List.mem_range.mpr hlt) hnw).2.2.2 p hp).2 f hf
      rw [hf0] at hment; cases hment

private theorem sw_dropModified_worldLive (st : SWAbsState) (stmt : StoreWorldStmt) (numSlots : Nat) :
    (dropModifiedSWSlots st stmt numSlots).worldLive = st.worldLive := by
  unfold dropModifiedSWSlots
  have h : ∀ (xs : List Nat) (acc : SWAbsState),
      (xs.foldl (fun a s => if swSlotNotWritten s stmt then a else invalidateSWSlot a s) acc).worldLive = acc.worldLive := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc; dsimp only [List.foldl]; split
      · exact ih acc
      · rw [ih]; rfl
  exact h (List.range numSlots) st

private theorem sw_zeroExtend_toNat {n : Nat} (x : BitVec n) (h : n ≤ 64) :
    (BitVec.zeroExtend 64 x).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

private theorem sw_readLoadWidth_range (mem : Mem) (addr : BitVec 64) (lw : LoadWidth) :
    SWAbsValSat pre a0 a1 a2 a3 (readLoadWidth mem addr lw)
      (match lw with | .u8 => .range 0 255 | .u16 => .range 0 65535 | .u32 => .range 0 4294967295 | .u64 => .top) := by
  cases lw with
  | u8 =>
    simp only [readLoadWidth, SWAbsValSat]
    rw [sw_zeroExtend_toNat _ (by omega)]
    have hlt : (readU8Bv mem addr).toNat < 256 := (readU8Bv mem addr).isLt
    omega
  | u16 =>
    simp only [readLoadWidth, SWAbsValSat]
    rw [sw_zeroExtend_toNat _ (by omega)]
    have hlt : (readU16 mem addr).toNat < 65536 := (readU16 mem addr).isLt
    omega
  | u32 =>
    simp only [readLoadWidth, SWAbsValSat]
    rw [sw_zeroExtend_toNat _ (by omega)]
    have hlt : (readU32 mem addr).toNat < 4294967296 := (readU32 mem addr).isLt
    omega
  | u64 => trivial

private theorem sw_readLoadWidthBE_range (mem : Mem) (addr : BitVec 64) (lw : LoadWidth) :
    SWAbsValSat pre a0 a1 a2 a3 (readLoadWidthBE mem addr lw)
      (match lw with | .u8 => .range 0 255 | .u16 => .range 0 65535 | .u32 => .range 0 4294967295 | .u64 => .top) := by
  cases lw with
  | u8 =>
    simp only [readLoadWidthBE, SWAbsValSat]
    rw [sw_zeroExtend_toNat _ (by omega)]
    have hlt : (readU8Bv mem addr).toNat < 256 := (readU8Bv mem addr).isLt
    omega
  | u16 =>
    simp only [readLoadWidthBE, SWAbsValSat]
    rw [sw_zeroExtend_toNat _ (by omega)]
    have hlt : (readU16BE mem addr).toNat < 65536 := (readU16BE mem addr).isLt
    omega
  | u32 =>
    simp only [readLoadWidthBE, SWAbsValSat]
    rw [sw_zeroExtend_toNat _ (by omega)]
    have hlt : (readU32BE mem addr).toNat < 4294967296 := (readU32BE mem addr).isLt
    omega
  | u64 => trivial


private theorem sw_checkSWStmtSafe_preserves_ge {numSlots : Nat} {linkTable : List LinkEntry}
    {pre : StoreWorldEntryPre} {swPreMap : List (Nat × StoreWorldEntryPre)} (stmt : StoreWorldStmt) :
    ∀ {st st' : SWAbsState} {env : SlotEnv} {w : World} {s : Nat},
      checkSWStmtSafe numSlots linkTable pre stmt st swPreMap = some st' →
      numSlots ≤ s →
      (evalStoreWorldStmt linkTable stmt env w).1 s = env s := by
  induction stmt with
  | nop => intro _ _ _ _ _ _ _; rfl
  | setConst dst imm =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hd; simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | copy dst src =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | binOp op dst lhs rhs =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | load rc lw dst base idx =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | loadBE rc lw dst base idx =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | store rc sw base idx val => intro _ _ _ _ _ _ _; rfl
  | storeBE rc sw base idx val => intro _ _ _ _ _ _ _; rfl
  | call dst cIdx cHash args =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hchk; cases hchk
      | some e => simp [evalStoreWorldStmt, hget, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | callSW dst cIdx cHash args =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hchk; cases hchk
      | some e => simp [evalStoreWorldStmt, hget, updateSlot, beq_false_of_ne (by omega : s ≠ dst)]
    · cases hchk
  | ifNz cond t e iht ihe =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · dsimp only at hchk
      cases ht : checkSWStmtSafe numSlots linkTable pre t (saturateSWFacts (addSWFacts st (getSWGuardTrue st cond))) swPreMap with
      | none => rw [ht] at hchk; cases hchk
      | some stT =>
        cases he : checkSWStmtSafe numSlots linkTable pre e (addSWFacts st (getSWGuardFalse st cond)) swPreMap with
        | none => rw [ht, he] at hchk; cases hchk
        | some stE =>
          simp only [evalStoreWorldStmt]
          split
          · exact iht ht hge
          · exact ihe he hge
    · cases hchk
  | forLoop countSlot iterSlot body ihb =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hmeta
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hmeta
      cases hub : getSWUpperBound st countSlot with
      | none => rw [hub] at hchk; cases hchk
      | some cntHi =>
        rw [hub] at hchk; dsimp only at hchk; split at hchk
        · cases hchk
        · cases hb : checkSWStmtSafe numSlots linkTable pre body _ swPreMap with
          | none => rw [hb] at hchk; cases hchk
          | some stB =>
            have hiter : ∀ (k base : Nat) (eCur : SlotEnv) (wCur : World),
                (evalSWForIter (fun i e w0 =>
                  let (e1, w1) := evalStoreWorldStmt linkTable body e w0
                  (updateSlot e1 iterSlot (i + 1#64), w1)) base k eCur wCur).1 s = eCur s := by
              intro k
              induction k with
              | zero => intro _ _ _; rfl
              | succ k' ihk =>
                intro base eCur wCur
                simp only [evalSWForIter]
                rw [ihk]
                simp only [updateSlot, beq_false_of_ne (by omega : s ≠ iterSlot), Bool.false_eq_true, ↓reduceIte]
                exact ihb hb hge
            simp only [evalStoreWorldStmt]
            rw [hiter]
            simp [updateSlot, beq_false_of_ne (by omega : s ≠ iterSlot)]
    · cases hchk
  | pair s1 s2 ih1 ih2 =>
    intro st st' env w s hchk hge
    unfold checkSWStmtSafe at hchk
    cases h1 : checkSWStmtSafe numSlots linkTable pre s1 st swPreMap with
    | none => rw [h1] at hchk; cases hchk
    | some st1 =>
      rw [h1] at hchk
      simp only [evalStoreWorldStmt]
      rw [ih2 hchk hge, ih1 h1 hge]

private theorem sw_checkSWStmtSafe_sound {numSlots : Nat} {linkTable : List LinkEntry}
    {pre : StoreWorldEntryPre} {swPreMap : List (Nat × StoreWorldEntryPre)}
    {a0 a1 a2 a3 : BitVec 64} {readable writable : List MemRange}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable)
    (hswPre : SWPreMapSound linkTable swPreMap)
    (stmt : StoreWorldStmt) :
    ∀ {st st' : SWAbsState} {env : SlotEnv} {w : World},
      checkSWStmtSafe numSlots linkTable pre stmt st swPreMap = some st' →
      SWAbsStateSat pre a0 a1 a2 a3 readable writable env st →
      SWStmtSafe linkTable readable writable stmt env w ∧
      SWAbsStateSat pre a0 a1 a2 a3 readable writable (evalStoreWorldStmt linkTable stmt env w).1 st' := by
  induction stmt with
  | nop =>
    intro st st' env w hchk hsat
    simp only [checkSWStmtSafe, Option.some.injEq] at hchk; subst hchk
    exact ⟨trivial, hsat⟩
  | setConst dst imm =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · injection hchk with heq; subst heq
      exact ⟨trivial, sw_setAbsSlotVal_sound hsat dst imm (.constVal imm) rfl⟩
    · cases hchk
  | copy dst src =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · split at hchk
      · rename_i heqDS
        have hd : dst = src := eq_of_beq heqDS; subst hd
        injection hchk with heq; subst heq
        have hupd : updateSlot env dst (env dst) = env := by
          funext s; unfold updateSlot; split
          · rename_i h; rw [eq_of_beq h]
          · rfl
        exact ⟨trivial, by simpa [evalStoreWorldStmt, hupd] using hsat⟩
      · rename_i hneDS
        have hne : dst ≠ src := by simpa using hneDS
        injection hchk with heq; subst heq
        have hst1 := sw_setAbsSlotVal_sound hsat dst (env src) (getSWAbsSlot st src) (hsat.1 src)
        refine ⟨trivial, sw_addSWFacts_sound hst1 _ ?_⟩
        intro f hf
        rcases List.mem_filterMap.mp hf with ⟨g, hgm, hge⟩
        have hgs := hsat.2.1 g hgm
        cases g with
        | rSpanConst p m =>
          dsimp only at hge; split at hge
          · rename_i hp; have hpeq : p = src := eq_of_beq hp; subst hpeq
            injection hge with hfeq; subst hfeq
            simpa [SWAbsFactSat, updateSlot] using hgs
          · cases hge
        | wSpanConst p m =>
          dsimp only at hge; split at hge
          · rename_i hp; have hpeq : p = src := eq_of_beq hp; subst hpeq
            injection hge with hfeq; subst hfeq
            simpa [SWAbsFactSat, updateSlot] using hgs
          · cases hge
        | rSpanSlot p l =>
          dsimp only at hge; split at hge
          · rename_i hpl; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpl
            rcases hpl with ⟨rfl, hlne⟩
            injection hge with hfeq; subst hfeq
            simpa [SWAbsFactSat, updateSlot, beq_false_of_ne hlne] using hgs
          · cases hge
        | constLe c k =>
          dsimp only at hge; split at hge
          · rename_i hk; have hkeq : k = src := eq_of_beq hk; subst hkeq
            injection hge with hfeq; subst hfeq
            simpa [SWAbsFactSat, updateSlot] using hgs
          · cases hge
        | slotLeConst k c =>
          dsimp only at hge; split at hge
          · rename_i hk; have hkeq : k = src := eq_of_beq hk; subst hkeq
            injection hge with hfeq; subst hfeq
            simpa [SWAbsFactSat, updateSlot] using hgs
          · cases hge
        | _ => cases hge
    · cases hchk
  | binOp op dst lhs rhs =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · injection hchk with heq; subst heq
      exact ⟨trivial, sw_transferBinOp_sound hpre hsat op dst lhs rhs⟩
    · cases hchk
  | load rc lw dst base idx =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hchk with heq; subst heq
      exact ⟨sw_checkLoadSafe_sound hpre hsat hcond.2,
        sw_setAbsSlotVal_sound hsat dst _ _ (sw_readLoadWidth_range w.mem (env base + env idx) lw)⟩
    · cases hchk
  | loadBE rc lw dst base idx =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hchk with heq; subst heq
      exact ⟨sw_checkLoadSafe_sound hpre hsat hcond.2,
        sw_setAbsSlotVal_sound hsat dst _ _ (sw_readLoadWidthBE_range w.mem (env base + env idx) lw)⟩
    · cases hchk
  | store rc sw base idx val =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hchk with heq; subst heq
      exact ⟨sw_checkStoreSafe_sound hpre hsat hcond.2, hsat⟩
    · cases hchk
  | storeBE rc sw base idx val =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hchk with heq; subst heq
      exact ⟨sw_checkStoreSafe_sound hpre hsat hcond.2, hsat⟩
    · cases hchk
  | call dst cIdx cHash args =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hchk; cases hchk
      | some e =>
        rw [hget] at hchk; dsimp only at hchk
        cases hcp : e.contract.entryPre with
        | none => rw [hcp] at hchk; cases hchk
        | some cpre =>
          rw [hcp] at hchk; dsimp only at hchk; split at hchk
          · rename_i hca
            simp only [Bool.and_eq_true, beq_iff_eq] at hca
            injection hchk with heq; subst heq
            have hcpre_sat := sw_checkCallPre_sound (mem := w.mem) hpre hsat hca.2
            have hpc := e.contract.entryPre_sound cpre
              (evalArgAt env args 0) (evalArgAt env args 1)
              (evalArgAt env args 2) (evalArgAt env args 3)
              w.mem readable writable hcp hcpre_sat
            refine ⟨⟨e, hget, hpc⟩, ?_⟩
            simp only [evalStoreWorldStmt, hget]
            exact sw_setAbsSlotVal_sound hsat dst _ .top trivial
          · cases hchk
    · cases hchk
  | callSW dst cIdx cHash args =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hchk; cases hchk
      | some e =>
        cases hcp : swPreMap.lookup cIdx with
        | none => rw [hget, hcp] at hchk; cases hchk
        | some cpre =>
          rw [hget, hcp] at hchk; dsimp only at hchk; split at hchk
          · rename_i hca
            simp only [Bool.and_eq_true, beq_iff_eq] at hca
            injection hchk with heq; subst heq
            have hcpre_sat := sw_checkCallSWPre_sound hpre hsat hca.2
            rcases hswPre cIdx cpre hcp with ⟨e', hget', hpre'⟩
            rw [hget] at hget'; injection hget' with heqE; subst heqE
            have hpc := hpre'
              (evalArgAt env args 0) (evalArgAt env args 1)
              (evalArgAt env args 2) (evalArgAt env args 3)
              w.mem readable writable hcpre_sat
            refine ⟨⟨e, hget, hpc⟩, ?_⟩
            simp only [evalStoreWorldStmt, hget]
            exact sw_setAbsSlotVal_sound hsat dst _ .top trivial
          · cases hchk
    · cases hchk
  | ifNz cond t e iht ihe =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · dsimp only at hchk
      cases ht : checkSWStmtSafe numSlots linkTable pre t (saturateSWFacts (addSWFacts st (getSWGuardTrue st cond))) swPreMap with
      | none => rw [ht] at hchk; cases hchk
      | some stT =>
        cases he : checkSWStmtSafe numSlots linkTable pre e (addSWFacts st (getSWGuardFalse st cond)) swPreMap with
        | none => rw [ht, he] at hchk; cases hchk
        | some stE =>
          rw [ht, he] at hchk; dsimp only at hchk
          by_cases hnz : (env cond != 0#64) = true
          · have hgt : ∀ f ∈ getSWGuardTrue st cond, SWAbsFactSat readable writable env f := by
              intro f hf; unfold getSWGuardTrue at hf
              cases hg : st.guardTrue.find? (fun p => p.1 == cond) with
              | none => rw [hg] at hf; cases hf
              | some p =>
                rw [hg] at hf
                rcases sw_find?_mem hg with ⟨hpm, hpeq⟩
                have hp1 : p.1 = cond := eq_of_beq hpeq
                exact hsat.2.2.1 p hpm (by rw [hp1]; exact hnz) f hf
            rcases iht ht (sw_saturateSWFacts_sound (sw_addSWFacts_sound hsat _ hgt)) with ⟨hsafeT, hsatT⟩
            simp only [SWStmtSafe, evalStoreWorldStmt, hnz, ↓reduceIte]
            exact ⟨hsafeT, sw_joinAbsState_left hsatT hchk⟩
          · have hnzF : (env cond != 0#64) = false := Bool.eq_false_iff.mpr hnz
            have hgf : ∀ f ∈ getSWGuardFalse st cond, SWAbsFactSat readable writable env f := by
              intro f hf; unfold getSWGuardFalse at hf
              cases hg : st.guardFalse.find? (fun p => p.1 == cond) with
              | none => rw [hg] at hf; cases hf
              | some p =>
                rw [hg] at hf
                rcases sw_find?_mem hg with ⟨hpm, hpeq⟩
                have hp1 : p.1 = cond := eq_of_beq hpeq
                exact hsat.2.2.2 p hpm (by rw [hp1]; exact hnzF) f hf
            rcases ihe he (sw_addSWFacts_sound hsat _ hgf) with ⟨hsafeE, hsatE⟩
            simp only [SWStmtSafe, evalStoreWorldStmt, hnzF, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hsafeE, sw_joinAbsState_right hsatE hchk⟩
    · cases hchk
  | forLoop countSlot iterSlot body ihb =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk; split at hchk
    · rename_i hmeta
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hmeta
      rcases hmeta with ⟨⟨⟨⟨hcnt_lt, hiter_lt⟩, hne_ci⟩, hnw_cnt⟩, hnw_iter⟩
      cases hub : getSWUpperBound st countSlot with
      | none => rw [hub] at hchk; cases hchk
      | some cntHi =>
        rw [hub] at hchk; dsimp only at hchk; split at hchk
        · cases hchk
        · rename_i hnot_ge
          have hcntHi_lt : cntHi < 2 ^ 62 := by simpa using hnot_ge
          have hcnt_le := sw_getUpperBound_sound hsat hub
          let stInv := dropModifiedSWSlots (invalidateSWSlot st iterSlot) body numSlots
          let iterV := if cntHi == 0 then SWAbsVal.range 0 0 else SWAbsVal.range 0 (cntHi - 1)
          let stBody0 := addSWFacts (setSWAbsSlotVal stInv iterSlot iterV)
            [.sumConstLeSlot iterSlot 1 countSlot]
          cases hb : checkSWStmtSafe numSlots linkTable pre body stBody0 swPreMap with
          | none => rw [hb] at hchk; cases hchk
          | some stBodyOut =>
            rw [hb] at hchk; dsimp only at hchk; split at hchk
            · injection hchk with heq; subst heq
              have hinv0 : SWAbsStateSat pre a0 a1 a2 a3 readable writable (updateSlot env iterSlot 0#64) stInv :=
                sw_dropModified_preserves (sw_invalidateSlot_sound hsat iterSlot 0#64) (fun _ _ => rfl)
              let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
                let (e1, w1) := evalStoreWorldStmt linkTable body e w0
                (updateSlot e1 iterSlot (i + 1#64), w1)
              let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
                SWStmtSafe linkTable readable writable body e w0
              have hloop : ∀ (k base : Nat) (eCur : SlotEnv) (wCur : World),
                  base + k = (env countSlot).toNat →
                  (∀ s, (s < numSlots → swSlotNotWritten s body = true) → s ≠ iterSlot → eCur s = env s) →
                  eCur iterSlot = BitVec.ofNat 64 base →
                  SWForIterSafe stepEval stepSafe base k eCur wCur ∧
                  SWAbsStateSat pre a0 a1 a2 a3 readable writable
                    (evalSWForIter stepEval base k eCur wCur).1 stInv := by
                intro k
                induction k with
                | zero =>
                  intro base eCur wCur _ heqEnv _
                  simp only [evalSWForIter]
                  refine ⟨trivial, sw_dropModified_preserves (sw_invalidateSlot_sound hsat iterSlot (eCur iterSlot)) ?_⟩
                  intro s hs
                  by_cases hsi : s = iterSlot
                  · subst hsi; simp [updateSlot]
                  · simp [updateSlot, beq_false_of_ne hsi, heqEnv s hs hsi]
                | succ k' ihk =>
                  intro base eCur wCur hbk heqEnv hiterEq
                  have hsatCur : SWAbsStateSat pre a0 a1 a2 a3 readable writable eCur stInv := by
                    apply sw_dropModified_preserves (sw_invalidateSlot_sound hsat iterSlot (eCur iterSlot))
                    intro s hs
                    by_cases hsi : s = iterSlot
                    · subst hsi; simp [updateSlot]
                    · simp [updateSlot, beq_false_of_ne hsi, heqEnv s hs hsi]
                  have hcntEq : eCur countSlot = env countSlot :=
                    heqEnv countSlot (fun _ => hnw_cnt) hne_ci
                  have hbase_lt : base < cntHi := by omega
                  have hiter_sat : SWAbsValSat pre a0 a1 a2 a3 (eCur iterSlot) iterV := by
                    have hcnt_ne0 : (cntHi == 0) = false := beq_false_of_ne (by omega)
                    simp only [iterV, hcnt_ne0, Bool.false_eq_true, ↓reduceIte, SWAbsValSat, hiterEq,
                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
                    omega
                  have hupd_same : updateSlot eCur iterSlot (eCur iterSlot) = eCur := by
                    funext s; unfold updateSlot; split
                    · rename_i h; rw [eq_of_beq h]
                    · rfl
                  have hsatBody1 : SWAbsStateSat pre a0 a1 a2 a3 readable writable eCur
                      (setSWAbsSlotVal stInv iterSlot iterV) := by
                    have h := sw_setAbsSlotVal_sound hsatCur iterSlot (eCur iterSlot) iterV hiter_sat
                    rwa [hupd_same] at h
                  have hsatBody0 : SWAbsStateSat pre a0 a1 a2 a3 readable writable eCur stBody0 := by
                    apply sw_addSWFacts_sound hsatBody1
                    intro f hf; simp only [List.mem_singleton] at hf; subst hf
                    simp only [SWAbsFactSat, hiterEq, hcntEq,
                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
                    omega
                  rcases ihb hb hsatBody0 with ⟨hsBody, _⟩
                  let resB := evalStoreWorldStmt linkTable body eCur wCur
                  let eNext := updateSlot resB.1 iterSlot (BitVec.ofNat 64 base + 1#64)
                  have heqNext : ∀ s, (s < numSlots → swSlotNotWritten s body = true) → s ≠ iterSlot → eNext s = env s := by
                    intro s hs hsi
                    simp only [eNext, resB, updateSlot, beq_false_of_ne hsi, Bool.false_eq_true, ↓reduceIte]
                    by_cases hlt : s < numSlots
                    · rw [evalStoreWorldStmt_preserves_unwritten linkTable body s (hs hlt) eCur wCur]
                      exact heqEnv s hs hsi
                    · rw [sw_checkSWStmtSafe_preserves_ge body hb (by omega)]
                      exact heqEnv s hs hsi
                  have hiterNext : eNext iterSlot = BitVec.ofNat 64 (base + 1) := by
                    simp [eNext, updateSlot, BitVec.ofNat_add]
                  rcases ihk (base + 1) eNext resB.2 (by omega) heqNext hiterNext with ⟨hsRest, hsatFin⟩
                  exact ⟨⟨hsBody, hsRest⟩, hsatFin⟩
              have heq0 : ∀ s, (s < numSlots → swSlotNotWritten s body = true) → s ≠ iterSlot →
                  (updateSlot env iterSlot 0#64) s = env s := by
                intro s _ hsi; simp [updateSlot, beq_false_of_ne hsi]
              have hiter0 : (updateSlot env iterSlot 0#64) iterSlot = BitVec.ofNat 64 0 := by
                simp [updateSlot]
              rcases hloop (env countSlot).toNat 0 (updateSlot env iterSlot 0#64) w (by omega) heq0 hiter0 with ⟨hsL, hsatL⟩
              exact ⟨⟨by omega, hsL⟩, hsatL⟩
            · cases hchk
    · cases hchk
  | pair s1 s2 ih1 ih2 =>
    intro st st' env w hchk hsat
    unfold checkSWStmtSafe at hchk
    cases h1 : checkSWStmtSafe numSlots linkTable pre s1 st swPreMap with
    | none => rw [h1] at hchk; cases hchk
    | some st1 =>
      rw [h1] at hchk
      rcases ih1 h1 hsat with ⟨hs1, hsat1⟩
      rcases ih2 hchk hsat1 with ⟨hs2, hsat2⟩
      exact ⟨⟨hs1, hs2⟩, hsat2⟩

private theorem sw_initSWAbsState_sound {pre : StoreWorldEntryPre}
    {a0 a1 a2 a3 : BitVec 64} {readable writable : List MemRange}
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable) :
    SWAbsStateSat pre a0 a1 a2 a3 readable writable (initSlotEnv a0 a1 a2 a3) (initSWAbsState pre) := by
  unfold initSWAbsState
  refine ⟨?_, ?_, by simp, by simp⟩
  · intro s
    match s with
    | 0 => simp [getSWAbsSlot, List.find?, SWAbsValSat, initSlotEnv, argAt4]
    | 1 => simp [getSWAbsSlot, List.find?, SWAbsValSat, initSlotEnv, argAt4]
    | 2 => simp [getSWAbsSlot, List.find?, SWAbsValSat, initSlotEnv, argAt4]
    | 3 => simp [getSWAbsSlot, List.find?, SWAbsValSat, initSlotEnv, argAt4]
    | k + 4 =>
      have h0 : (0 == k + 4) = false := beq_false_of_ne (by omega)
      have h1 : (1 == k + 4) = false := beq_false_of_ne (by omega)
      have h2 : (2 == k + 4) = false := beq_false_of_ne (by omega)
      have h3 : (3 == k + 4) = false := beq_false_of_ne (by omega)
      simp [getSWAbsSlot, List.find?, h0, h1, h2, h3, SWAbsValSat]
  · have hsat_env : ∀ i, initSlotEnv a0 a1 a2 a3 i = argAt4 a0 a1 a2 a3 i := by
      intro i; match i with | 0 | 1 | 2 | 3 | _ + 4 => rfl
    have hmerge : ∀ (ns acc : List SWAbsFact),
        (∀ f ∈ ns, SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) f) →
        (∀ f ∈ acc, SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) f) →
        ∀ f ∈ mergeSWFacts ns acc, SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) f := by
      intro ns
      induction ns with
      | nil => intro acc _ hacc; exact hacc
      | cons x xs ih =>
        intro acc hns hacc
        apply ih _ (fun f hf => hns f (List.mem_cons_of_mem _ hf))
        intro f hf
        dsimp only [addSWFactUnique] at hf; split at hf
        · exact hacc f hf
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact hns f (List.mem_cons_self ..)
          · exact hacc f hf'
    apply hmerge _ [] _ (by simp)
    intro f hf
    simp only [List.mem_append] at hf
    rcases hf with ((hr | hw) | hs) | hb
    · rcases List.mem_map.mp hr with ⟨p, hpm, rfl⟩
      have hp := hpre.1 p hpm
      simp only [SWAbsFactSat, hsat_env]; exact hp
    · have hwf : ∀ (ps : List (Nat × Nat)) (acc : List SWAbsFact),
          (∀ p ∈ ps, p.2 < 2 ^ 62 ∧ spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable ∧
            spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) writable) →
          (∀ x ∈ acc, SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) x) →
          ∀ x ∈ ps.foldl (fun a p => SWAbsFact.rSpanConst p.1 p.2 :: SWAbsFact.wSpanConst p.1 p.2 :: a) acc,
            SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) x := by
        intro ps; induction ps with
        | nil => intro acc _ hacc; exact hacc
        | cons p ps' ih =>
          intro acc hps hacc
          apply ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          intro x hx
          have hp := hps p (List.mem_cons_self ..)
          rcases List.mem_cons.mp hx with rfl | hx1
          · simp only [SWAbsFactSat, hsat_env]; exact ⟨hp.1, hp.2.1⟩
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · simp only [SWAbsFactSat, hsat_env]; exact ⟨hp.1, hp.2.2⟩
            · exact hacc x hx2
      exact hwf pre.writableConst [] hpre.2.1 (by simp) f hw
    · have hsf : ∀ (ss : List (Nat × Nat × Nat)) (acc : List SWAbsFact),
          (∀ s ∈ ss, s.2.2 < 2 ^ 62 ∧ (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 ∧
            spanInRanges (argAt4 a0 a1 a2 a3 s.1) (argAt4 a0 a1 a2 a3 s.2.1) readable) →
          (∀ x ∈ acc, SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) x) →
          ∀ x ∈ ss.foldl (fun a s => SWAbsFact.rSpanSlot s.1 s.2.1 :: SWAbsFact.slotLeConst s.2.1 s.2.2 :: a) acc,
            SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) x := by
        intro ss; induction ss with
        | nil => intro acc _ hacc; exact hacc
        | cons s ss' ih =>
          intro acc hss hacc
          apply ih _ (fun q hq => hss q (List.mem_cons_of_mem _ hq))
          intro x hx
          have hs := hss s (List.mem_cons_self ..)
          rcases List.mem_cons.mp hx with rfl | hx1
          · simp only [SWAbsFactSat, hsat_env]; exact hs.2.2
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · simp only [SWAbsFactSat, hsat_env]; exact hs.2.1
            · exact hacc x hx2
      exact hsf pre.readableSlices [] hpre.2.2.1 (by simp) f hs
    · have hbf : ∀ (bs : List (Nat × Nat × Nat)) (acc : List SWAbsFact),
          (∀ b ∈ bs, b.2.1 ≤ (argAt4 a0 a1 a2 a3 b.1).toNat ∧ (argAt4 a0 a1 a2 a3 b.1).toNat ≤ b.2.2) →
          (∀ x ∈ acc, SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) x) →
          ∀ x ∈ bs.foldl (fun a b => SWAbsFact.constLe b.2.1 b.1 :: SWAbsFact.slotLeConst b.1 b.2.2 :: a) acc,
            SWAbsFactSat readable writable (initSlotEnv a0 a1 a2 a3) x := by
        intro bs; induction bs with
        | nil => intro acc _ hacc; exact hacc
        | cons b bs' ih =>
          intro acc hbs hacc
          apply ih _ (fun q hq => hbs q (List.mem_cons_of_mem _ hq))
          intro x hx
          have hb := hbs b (List.mem_cons_self ..)
          rcases List.mem_cons.mp hx with rfl | hx1
          · simp only [SWAbsFactSat, hsat_env]; exact hb.1
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · simp only [SWAbsFactSat, hsat_env]; exact hb.2
            · exact hacc x hx2
      exact hbf pre.argBounds [] hpre.2.2.2.2 (by simp) f hb

/-- **Raw Reflective Safety Soundness with Mutable `StoreWorld` Callees**: -/
theorem checkStoreWorldSafeWithCallees_sound_raw
    (prog : StoreWorldProg) (linkTable : List LinkEntry) (pre : StoreWorldEntryPre)
    (swPreMap : List (Nat × StoreWorldEntryPre))
    (hchk : checkStoreWorldSafeWithCallees prog linkTable pre swPreMap = true)
    (hswPre : SWPreMapSound linkTable swPreMap)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange)
    (hpre : SWEntryPreSatRaw pre a0 a1 a2 a3 readable writable) :
    SWProgSafe prog linkTable a0 a1 a2 a3 mem readable writable := by
  unfold checkStoreWorldSafeWithCallees at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hchk
  rcases hchk with ⟨⟨_, hdef⟩, stOut, hstmt⟩
  exact ⟨hdef, (sw_checkSWStmtSafe_sound hpre hswPre prog.body hstmt (sw_initSWAbsState_sound hpre)).1⟩

/-- **Reflective Safety Soundness with Mutable `StoreWorld` Callees (`checkStoreWorldSafeWithCallees_sound`)**: -/
theorem checkStoreWorldSafeWithCallees_sound
    (prog : StoreWorldProg) (linkTable : List LinkEntry) (pre : StoreWorldEntryPre)
    (swPreMap : List (Nat × StoreWorldEntryPre))
    (hchk : checkStoreWorldSafeWithCallees prog linkTable pre swPreMap = true)
    (hswPre : SWPreMapSound linkTable swPreMap)
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat pre init writable) :
    SWProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
  checkStoreWorldSafeWithCallees_sound_raw prog linkTable pre swPreMap hchk hswPre
    init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable hpre

/-- **Main Reflective Safety Soundness Theorem (`checkStoreWorldSafe_sound`)**:
Any `StoreWorldProg` accepted by `checkStoreWorldSafe prog linkTable pre = true` (discharged by
`rfl`!) is GUARANTEED to satisfy `SWProgSafe` for EVERY `init` and `writable` satisfying
`SWEntryPreSat pre init writable`! -/
theorem checkStoreWorldSafe_sound
    (prog : StoreWorldProg) (linkTable : List LinkEntry) (pre : StoreWorldEntryPre)
    (hchk : checkStoreWorldSafe prog linkTable pre = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat pre init writable) :
    SWProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
  checkStoreWorldSafeWithCallees_sound prog linkTable pre [] hchk (SWPreMapSound.nil linkTable)
    init writable hpre


/-! ============================================================================
    SECTION 6: Chunked Emitter & Flagship Stateful Demo (`kvWireTxProg`)
    ============================================================================ -/

/-- Emit a `StoreWorldStmt` directly into `<= 64 B` chunks in right-to-left continuation style
(`O(log N)` depth on balanced `.pair`, ZERO `List.reverse`, ZERO `++`), matching
`validateStoreWorldStmt` byte-for-byte! -/
def emitSWStmtChunksAcc (linkTable : List LinkEntry) :
    StoreWorldStmt → Nat → List (List UInt8) → List (List UInt8)
  | .nop, _, acc => acc
  | .setConst dst imm, _, acc =>
    ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst) :: acc
  | .copy dst src, _, acc =>
    (loadSlotBytes .rax src ++ storeSlotBytes .rax dst) :: acc
  | .binOp op dst lhs rhs, _, acc =>
    (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++ binOpCoreBytes op ++ storeSlotBytes .rax dst) :: acc
  | .load _ lw dst base idx, _, acc =>
    (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadCoreBytes lw ++ storeSlotBytes .rax dst) :: acc
  | .loadBE _ lw dst base idx, _, acc =>
    (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadBECoreBytes lw ++ storeSlotBytes .rax dst) :: acc
  | .store _ sw base idx val, _, acc =>
    (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadSlotBytes .rax val ++ storeCoreBytes sw) :: acc
  | .storeBE _ sw base idx val, _, acc =>
    (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadSlotBytes .rax val ++ storeBECoreBytes sw) :: acc
  | .call dst cIdx _ args, pc, acc
  | .callSW dst cIdx _ args, pc, acc =>
    let argBs := marshalArgsBytes callArgRegs args
    let callPc := pc + argBs.length
    let targetOff := match linkTable[cIdx]? with | some e => e.targetOff | none => 0
    let disp : Int := (targetOff : Int) - ((callPc + 5 : Nat) : Int)
    (argBs ++ [0xe8] ++ i32le disp ++ storeSlotBytes .rax dst) :: acc
  | .ifNz cond t e, pc, acc =>
    let tLen := swStmtByteLen t
    let eLen := swStmtByteLen e
    let hdr := loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le ((tLen + 5 : Nat) : Int)
    let jmp := [0xe9] ++ i32le (eLen : Int)
    let accE := emitSWStmtChunksAcc linkTable e (pc + 17 + tLen + 5) acc
    hdr :: emitSWStmtChunksAcc linkTable t (pc + 17) (jmp :: accE)
  | .forLoop countSlot iterSlot body, pc, acc =>
    let bLen := swStmtByteLen body
    let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
               loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
               [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le ((bLen + 24 : Nat) : Int)
    let lat := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
               storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((bLen + 49 : Nat) : Int))
    hdr :: emitSWStmtChunksAcc linkTable body (pc + 35) (lat :: acc)
  | .pair s1 s2, pc, acc =>
    emitSWStmtChunksAcc linkTable s1 pc (emitSWStmtChunksAcc linkTable s2 (pc + swStmtByteLen s1) acc)

/-- Emit caller-only chunks for a `StoreWorldProg`. -/
def emitSWProgChunks (prog : StoreWorldProg) (linkTable : List LinkEntry) : List (List UInt8) :=
  prologueBytes prog.frameBytes ::
    emitSWStmtChunksAcc linkTable prog.body 40 [epilogueBytes prog.retSlot prog.frameBytes]

/-- Byte length of a `StoreWorldProg` caller image (prologue + body + epilogue). -/
def swProgByteLen (prog : StoreWorldProg) : Nat :=
  40 + swStmtByteLen prog.body + 17

/-- Emit a full linked binary (`caller ++ align16 pad ++ callees`) as `<= 64 B` chunks
with ZERO `callerChunks ++ ...` concatenation and literal `callerLen`! -/
def emitSWLinkedProgChunksAt (prog : StoreWorldProg) (callerLen : Nat) (callees : List LinkedCallee) :
    List (List UInt8) :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  prologueBytes prog.frameBytes ::
    emitSWStmtChunksAcc linkTable prog.body 40
      (epilogueBytes prog.retSlot prog.frameBytes :: emitLinkedCalleesTail callerLen callees)

def emitSWLinkedProgChunks (prog : StoreWorldProg) (callees : List LinkedCallee) :
    List (List UInt8) :=
  emitSWLinkedProgChunksAt prog (swProgByteLen prog) callees

/-- Helper to split a flat byte list into `<= 64 B` chunks (preserving `.flatten`). -/
def chunkBytes64 : List UInt8 → List (List UInt8)
  | [] => []
  | xs =>
    let rec go (fuel : Nat) (rem : List UInt8) (acc : List (List UInt8)) : List (List UInt8) :=
      match fuel, rem with
      | 0, [] => acc.reverse
      | 0, r => (r :: acc).reverse
      | _, [] => acc.reverse
      | f + 1, r => go f (r.drop 64) (r.take 64 :: acc)
    go (xs.length / 64 + 1) xs []

/-! ### Flagship `NSSA-2` Stateful Demo: `kvWireTxProg`
Bounded packed big-endian binary wire decode + fixed-capacity masked open-addressed KV table
(`SET` / `GET` / `DEL`) calling separately certified `fnv1a_hash_u8` + `bytes_eq_avx512`
solely by `CalleeContract` (zero unfolding of leaf proofs!). -/

/-- Wire magic `0x4E42` ("NB" = Noble) in big-endian header bytes `[0..2)`. -/
def kvWireMagic : BitVec 64 := 0x4E42#64

/-- Slot indices for `kvWireTxProg` (`44` slots = `352 B` frame). -/
abbrev kvSTbl       : Nat := 0
abbrev kvSMask      : Nat := 1
abbrev kvSFrm       : Nat := 2
abbrev kvSLen       : Nat := 3
abbrev kvSRet       : Nat := 4
abbrev kvSC0        : Nat := 5
abbrev kvSC1        : Nat := 6
abbrev kvSC2        : Nat := 7
abbrev kvSC3        : Nat := 8
abbrev kvSC4        : Nat := 9
abbrev kvSC6        : Nat := 10
abbrev kvSC8        : Nat := 11
abbrev kvSC12       : Nat := 12
abbrev kvSC16       : Nat := 13
abbrev kvSC24       : Nat := 14
abbrev kvSC32       : Nat := 15
abbrev kvSCMagic    : Nat := 16
abbrev kvSCMaxProbe : Nat := 17
abbrev kvSMagic     : Nat := 18
abbrev kvSOp        : Nat := 19
abbrev kvSKlen      : Nat := 20
abbrev kvSVal       : Nat := 21
abbrev kvSKeyPtr    : Nat := 22
abbrev kvSNeedLen   : Nat := 23
abbrev kvSCond      : Nat := 24
abbrev kvSTmp       : Nat := 25
abbrev kvSTmp2      : Nat := 26
abbrev kvSHash      : Nat := 27
abbrev kvSProbe     : Nat := 28
abbrev kvSDone      : Nat := 29
abbrev kvSFound     : Nat := 30
abbrev kvSFoundIdx  : Nat := 31
abbrev kvSFoundVal  : Nat := 32
abbrev kvSHasFree   : Nat := 33
abbrev kvSFreeIdx   : Nat := 34
abbrev kvSEntry     : Nat := 35
abbrev kvSEntryKey  : Nat := 36
abbrev kvSIdx       : Nat := 37
abbrev kvSOff       : Nat := 38
abbrev kvSEState    : Nat := 39
abbrev kvSEHash     : Nat := 40
abbrev kvSEKlen     : Nat := 41
abbrev kvSEq        : Nat := 42
abbrev kvSKi        : Nat := 43

/-- Probe-loop body of `kvWireTxProg`: probes `entry = table + (((hash + probe) & mask) << 6)`,
checks `EMPTY (0)` / `OCCUPIED (1)` / `TOMBSTONE (2)`, calls `bytes_eq_avx512` on hash+klen match,
and records `foundIdx/foundVal` or first `freeIdx` (ZERO stores inside probe loop!). -/
def kvWireTxProbeBody : StoreWorldStmt :=
  .ifNz kvSDone .nop (seqSWStmts [
    -- idx = (hash + probe) & mask ; entry = tbl + (idx << 6) ; entryKey = entry + 32
    .binOp .add kvSTmp kvSHash kvSProbe,
    .binOp .band kvSIdx kvSTmp kvSMask,
    .binOp .shl kvSOff kvSIdx kvSC6,
    .binOp .add kvSEntry kvSTbl kvSOff,
    .binOp .add kvSEntryKey kvSEntry kvSC32,
    .load .ram .u64 kvSEState kvSEntry kvSC0,
    -- If state == 0 (EMPTY): record first free slot if not yet seen, and stop probing
    .binOp .eq kvSCond kvSEState kvSC0,
    .ifNz kvSCond (seqSWStmts [
      .ifNz kvSHasFree .nop (seqSWStmts [
        .setConst kvSHasFree 1#64,
        .copy kvSFreeIdx kvSIdx
      ]),
      .setConst kvSDone 1#64
    ]) (seqSWStmts [
      -- Else if state == 1 (OCCUPIED): check hash == h && klen == key_len && bytes_eq
      .binOp .eq kvSCond kvSEState kvSC1,
      .ifNz kvSCond (seqSWStmts [
        .load .ram .u64 kvSEHash kvSEntry kvSC8,
        .binOp .eq kvSCond kvSEHash kvSHash,
        .ifNz kvSCond (seqSWStmts [
          .load .ram .u64 kvSEKlen kvSEntry kvSC16,
          .binOp .eq kvSCond kvSEKlen kvSKlen,
          .ifNz kvSCond (seqSWStmts [
            .call kvSEq 1 bytesEqAvx512DefaultHash [kvSEntryKey, kvSKeyPtr, kvSKlen],
            .ifNz kvSEq (seqSWStmts [
              .setConst kvSFound 1#64,
              .copy kvSFoundIdx kvSIdx,
              .load .ram .u64 kvSFoundVal kvSEntry kvSC24,
              .setConst kvSDone 1#64
            ]) .nop
          ]) .nop
        ]) .nop
      ]) (seqSWStmts [
        -- Else TOMBSTONE (state == 2): record first free slot if not yet seen, keep probing
        .ifNz kvSHasFree .nop (seqSWStmts [
          .setConst kvSHasFree 1#64,
          .copy kvSFreeIdx kvSIdx
        ])
      ])
    ])
  ])

/-- Key-byte copy loop body for `SET` insert: copies `key[ki]` from `frame + 12 + ki` to `freeEntry + 32 + ki`. -/
def kvWireTxKeyCopyBody : StoreWorldStmt :=
  seqSWStmts [
    .load .ram .u8 kvSTmp kvSKeyPtr kvSKi,
    .store .ram .u8 kvSEntryKey kvSKi kvSTmp
  ]

/-- Post-probe `GET`/`SET`/`DEL` dispatch of `kvWireTxProg`.
- `GET (1)`: found ⇒ `(val <<< 8) ||| 4#64` (ok + found), miss ⇒ `0#64` (ok + miss) — 0 stores!
- `SET (2)`: found ⇒ update `val` in-place, return `4#64`; else if `hasFree` ⇒ insert entry + copy key bytes, return `4#64`;
  else ⇒ return `3#64` (`WireOutcome.tableFull`, 0 stores!)
- `DEL (3)`: found ⇒ write `TOMBSTONE (2)` to `state`, return `4#64`; miss ⇒ `0#64` (0 stores!). -/
def kvWireTxDispatchStmt : StoreWorldStmt :=
  seqSWStmts [
    .binOp .eq kvSCond kvSOp kvSC1,
    .ifNz kvSCond (
      -- GET
      .ifNz kvSFound (seqSWStmts [
        .binOp .shl kvSTmp kvSFoundVal kvSC8,
        .binOp .bor kvSRet kvSTmp kvSC4
      ]) (
        .setConst kvSRet 0#64
      )
    ) (seqSWStmts [
      .binOp .eq kvSCond kvSOp kvSC2,
      .ifNz kvSCond (
        -- SET
        .ifNz kvSFound (seqSWStmts [
          .binOp .band kvSIdx kvSFoundIdx kvSMask,
          .binOp .shl kvSOff kvSIdx kvSC6,
          .binOp .add kvSEntry kvSTbl kvSOff,
          .store .ram .u64 kvSEntry kvSC24 kvSVal,
          .setConst kvSRet 4#64
        ]) (
          .ifNz kvSHasFree (seqSWStmts [
            .binOp .band kvSIdx kvSFreeIdx kvSMask,
            .binOp .shl kvSOff kvSIdx kvSC6,
            .binOp .add kvSEntry kvSTbl kvSOff,
            .binOp .add kvSEntryKey kvSEntry kvSC32,
            .store .ram .u64 kvSEntry kvSC0 kvSC1,
            .store .ram .u64 kvSEntry kvSC8 kvSHash,
            .store .ram .u64 kvSEntry kvSC16 kvSKlen,
            .store .ram .u64 kvSEntry kvSC24 kvSVal,
            .forLoop kvSKlen kvSKi kvWireTxKeyCopyBody,
            .setConst kvSRet 4#64
          ]) (
            .setConst kvSRet 3#64
          )
        )
      ) (
        -- DEL (op == 3)
        .ifNz kvSFound (seqSWStmts [
          .binOp .band kvSIdx kvSFoundIdx kvSMask,
          .binOp .shl kvSOff kvSIdx kvSC6,
          .binOp .add kvSEntry kvSTbl kvSOff,
          .store .ram .u64 kvSEntry kvSC0 kvSC2,
          .setConst kvSRet 4#64
        ]) (
          .setConst kvSRet 0#64
        )
      )
    ])
  ]

/-- Full body of `kvWireTxProg`: packed big-endian wire header decode + explicit
`partialNeedMore (1)` vs `invalidFrame (2)` vs `tableFull (3)` vs `ok (0)` discrimination +
`fnv1a_hash_u8` & `bytes_eq_avx512` calls + in-place linear-`World` KV table mutation! -/
def kvWireTxBody : StoreWorldStmt :=
  seqSWStmts [
    .setConst kvSRet 0#64,
    .setConst kvSC0 0#64,
    .setConst kvSC1 1#64,
    .setConst kvSC2 2#64,
    .setConst kvSC3 3#64,
    .setConst kvSC4 4#64,
    .setConst kvSC6 6#64,
    .setConst kvSC8 8#64,
    .setConst kvSC12 12#64,
    .setConst kvSC16 16#64,
    .setConst kvSC24 24#64,
    .setConst kvSC32 32#64,
    .setConst kvSCMagic kvWireMagic,
    .setConst kvSCMaxProbe 8#64,
    -- 1. Check header availability: frame_len < 12 => partialNeedMore (1)
    .binOp .ult kvSCond kvSLen kvSC12,
    .ifNz kvSCond (.setConst kvSRet 1#64) (seqSWStmts [
      -- 2. Decode packed big-endian wire header
      .loadBE .ram .u16 kvSMagic kvSFrm kvSC0,
      .load .ram .u8 kvSOp kvSFrm kvSC2,
      .load .ram .u8 kvSKlen kvSFrm kvSC3,
      .loadBE .ram .u64 kvSVal kvSFrm kvSC4,
      -- 3. Validate magic == 0x4E42, op ∈ {1,2,3}, key_len ∈ [1,32] => else invalidFrame (2)
      .binOp .ne kvSCond kvSMagic kvSCMagic,
      .ifNz kvSCond (.setConst kvSRet 2#64) (seqSWStmts [
        .binOp .ult kvSCond kvSOp kvSC1,
        .ifNz kvSCond (.setConst kvSRet 2#64) (seqSWStmts [
          .binOp .ult kvSCond kvSC3 kvSOp,
          .ifNz kvSCond (.setConst kvSRet 2#64) (seqSWStmts [
            .binOp .ult kvSCond kvSKlen kvSC1,
            .ifNz kvSCond (.setConst kvSRet 2#64) (seqSWStmts [
              .binOp .ult kvSCond kvSC32 kvSKlen,
              .ifNz kvSCond (.setConst kvSRet 2#64) (seqSWStmts [
                -- 4. Check key body completeness: frame_len < 12 + key_len => partialNeedMore (1)
                .binOp .add kvSNeedLen kvSKlen kvSC12,
                .binOp .ult kvSCond kvSLen kvSNeedLen,
                .ifNz kvSCond (.setConst kvSRet 1#64) (seqSWStmts [
                  -- 5. Hash key via separately certified `fnv1a_hash_u8`
                  .binOp .add kvSKeyPtr kvSFrm kvSC12,
                  .call kvSHash 0 fnv1aHashU8DefaultHash [kvSKeyPtr, kvSKlen],
                  -- 6. Probe open-addressed table (up to 8 slots, calling `bytes_eq_avx512`)
                  .setConst kvSDone 0#64,
                  .setConst kvSFound 0#64,
                  .setConst kvSFoundIdx 0#64,
                  .setConst kvSFoundVal 0#64,
                  .setConst kvSHasFree 0#64,
                  .setConst kvSFreeIdx 0#64,
                  .forLoop kvSCMaxProbe kvSProbe kvWireTxProbeBody,
                  -- 7. Execute GET / SET / DEL transaction
                  kvWireTxDispatchStmt
                ])
              ])
            ])
          ])
        ])
      ])
    ])
  ]

/-- Complete `StoreWorldProg` for `kvWireTxProg`. -/
def kvWireTxProg : StoreWorldProg where
  numSlots := 44
  frameBytes := 352
  retSlot := kvSRet
  body := kvWireTxBody

/-- Consumer-owned entry extent precondition for `kvWireTxProg`. -/
def kvWireTxEntryPre : StoreWorldEntryPre where
  readableSlices := [(2, 3, 4096)]
  writableTables := [{ baseArgIdx := 0, maskArgIdx := 1, strideShift := 6, maxMask := 255 }]
  hasWorldToken := true

/-- Linked callee table for `kvWireTxProg`: `fnv1a_hash_u8` (`2848`) + `bytes_eq_avx512` (`2896`)
at 16-byte aligned offsets following the `2,846 B` caller body. -/
def kvWireTxCallerLen  : Nat := 2846
def kvWireTxFnv1aOff   : Nat := 2848
def kvWireTxBytesEqOff : Nat := 2896

def kvWireTxCallees : List LinkedCallee :=
  [ { contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      targetOff := kvWireTxFnv1aOff,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      peakStackFn := execFnv1aPeakStack,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash },
    { contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash,
      targetOff := kvWireTxBytesEqOff,
      calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,
      execFn := execBytesEqCallee,
      peakStackFn := execBytesEqPeakStack,
      sound := bytes_eq_avx512_callee_sound bytesEqAvx512DefaultHash } ]

def kvWireTxLinkTable : List LinkEntry :=
  kvWireTxCallees.map LinkedCallee.toLinkEntry

def kvWireTxCallerChunks : List (List UInt8) :=
  emitSWProgChunks kvWireTxProg kvWireTxLinkTable

def kvWireTxLinkedImageChunks : List (List UInt8) :=
  emitSWLinkedProgChunksAt kvWireTxProg kvWireTxCallerLen kvWireTxCallees

set_option maxRecDepth 4096

/-- **ZERO Bespoke Machine-Byte Lean**: Reflective linked-binary validation of `kvWireTxProg`
discharged purely by `rfl`! -/
theorem kvWireTx_validate_linked :
    validateStoreWorldLinked kvWireTxProg kvWireTxCallees
      kvWireTxCallerChunks kvWireTxLinkedImageChunks = true := rfl

/-- **ZERO Bespoke Safety Lean**: Reflective memory, region-class (`.ram`), and linear-`World`
safety check of `kvWireTxProg` discharged purely by `rfl`! -/
theorem kvWireTx_check_safe :
    checkStoreWorldSafe kvWireTxProg kvWireTxLinkTable kvWireTxEntryPre = true := rfl

/-- Exact static stack bound of `kvWireTxProg` (`8 B push rbx + 352 B frame + 8 B call + 0 B leaf`). -/
theorem kvWireTx_static_stack_bound :
    swStaticStackBound kvWireTxProg kvWireTxLinkTable = 368 := rfl

private theorem kvWireTx_callees_frame_preserving :
    ∀ lc ∈ kvWireTxCallees, CalleeFramePreserving lc.contract := by
  intro lc hlc
  simp only [kvWireTxCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl
  · exact fnv1a_frame_preserving
  · exact bytesEq_frame_preserving

/-- **End-to-End Concrete Linked-Binary Certification of `kvWireTxProg`** (ZERO bespoke Lean —
combines `validateStoreWorldLinked_sound` + `checkStoreWorldSafe_sound`!):
Proves concrete x86_64 execution of `kvWireTxLinkedImageChunks` (`kvWireTxProg + fnv1a_hash_u8 + bytes_eq_avx512`),
exact return value & memory agreement with `evalStoreWorldProg`, memory frame preservation outside `writable`,
all 6 callee-saved GPRs, `rsp = rsp0 + 8`, `retPc`, `steps ≤ swStepBound`, and `maxStackUsed ≤ 368`! -/
theorem kvWireTx_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 368 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat kvWireTxEntryPre init writable) :
    let spec := evalStoreWorldProg kvWireTxProg kvWireTxLinkTable
      init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked kvWireTxLinkedImageChunks.flatten kvWireTxCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound kvWireTxProg kvWireTxLinkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 368 := by
  have hsafe := checkStoreWorldSafe_sound kvWireTxProg kvWireTxLinkTable kvWireTxEntryPre
    kvWireTx_check_safe init writable hpre
  exact validateStoreWorldLinked_sound kvWireTxProg kvWireTxCallees
    kvWireTxCallerChunks kvWireTxLinkedImageChunks
    kvWireTx_validate_linked kvWireTx_callees_frame_preserving
    init writable stackLimit stackMem0 halign (by change swStaticStackBound kvWireTxProg kvWireTxLinkTable ≤ stackLimit; rw [kvWireTx_static_stack_bound]; exact hstack) hdisj hsafe

theorem kvWireTx_callees_resource_sound :
    ∀ lc ∈ kvWireTxCallees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
  intro lc hlc
  simp only [kvWireTxCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl
  · exact fnv1a_hash_u8_resource_sound fnv1aHashU8DefaultHash
  · exact bytes_eq_avx512_resource_sound bytesEqAvx512DefaultHash

/-- **Inclusive Resource-Bounded Stateful KV Wire-Tx Theorem (`kvWireTx_inclusive_certified`)**:
Certifies `kvWireTxProg` with BOTH caller modeled steps `≤ swStepBound` AND inclusive modeled
steps `≤ swInclusiveStepBound` (charging real concrete `fnv1a_hash_u8` and `bytes_eq_avx512`
execution fuel & peak stack!), universally over ALL arbitrary `stackMem0 : Mem` and adversarial
`havoc : Nat → CallerSavedHavoc`! -/
theorem kvWireTx_inclusive_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 368 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat kvWireTxEntryPre init writable) :
    let spec := evalStoreWorldProg kvWireTxProg kvWireTxLinkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes kvWireTxLinkedImageChunks.flatten kvWireTxCallees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound kvWireTxProg kvWireTxLinkTable init ∧
      totalSteps ≤ swInclusiveStepBound kvWireTxProg kvWireTxLinkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 368 := by
  have hsafe := checkStoreWorldSafe_sound kvWireTxProg kvWireTxLinkTable kvWireTxEntryPre
    kvWireTx_check_safe init writable hpre
  exact validateStoreWorldLinked_inclusive_sound kvWireTxProg kvWireTxCallees
    kvWireTxCallerChunks kvWireTxLinkedImageChunks
    kvWireTx_validate_linked kvWireTx_callees_frame_preserving kvWireTx_callees_resource_sound
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound kvWireTxProg kvWireTxLinkTable ≤ stackLimit; rw [kvWireTx_static_stack_bound]; exact hstack)
    hdisj hsafe


/-! ### Executable Reference Transition Spec (`refKvWireTx`) & Functional Agreement Proofs -/

/-- Entry address for index `idx` in a 64-byte-stride masked KV table. -/
def refKvEntryAddr (tbl mask idx : BitVec 64) : BitVec 64 :=
  tbl + ((idx &&& mask) <<< 6)

/-- Clean executable reference probe loop for open-addressed KV lookup (max 8 probes).
Returns `(done, found, foundIdx, foundVal, hasFree, freeIdx)`. -/
def refKvProbe (mem : Mem) (tbl mask keyPtr klen h : BitVec 64) (base : Nat) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
  | 0, done, found, fIdx, fVal, hasFree, freeIdx =>
    (done, found, fIdx, fVal, hasFree, freeIdx)
  | k + 1, done, found, fIdx, fVal, hasFree, freeIdx =>
    if (done != 0#64) = true then
      refKvProbe mem tbl mask keyPtr klen h (base + 1) k done found fIdx fVal hasFree freeIdx
    else
      let probe := BitVec.ofNat 64 base
      let idx := (h + probe) &&& mask
      let entry := tbl + (idx <<< 6)
      let entryKey := entry + 32#64
      let eState := readU64 mem (entry + 0#64)
      if eState == 0#64 then
        let (hasFree', freeIdx') :=
          if (hasFree != 0#64) = true then (hasFree, freeIdx) else (1#64, idx)
        refKvProbe mem tbl mask keyPtr klen h (base + 1) k 1#64 found fIdx fVal hasFree' freeIdx'
      else if eState == 1#64 then
        let eHash := readU64 mem (entry + 8#64)
        if eHash == h then
          let eKlen := readU64 mem (entry + 16#64)
          if eKlen == klen then
            let eqBv := if X86_64MemEqSem.specBytesEq mem entryKey keyPtr klen.toNat then 1#64 else 0#64
            if (eqBv != 0#64) = true then
              let eVal := readU64 mem (entry + 24#64)
              refKvProbe mem tbl mask keyPtr klen h (base + 1) k 1#64 1#64 idx eVal hasFree freeIdx
            else
              refKvProbe mem tbl mask keyPtr klen h (base + 1) k done found fIdx fVal hasFree freeIdx
          else
            refKvProbe mem tbl mask keyPtr klen h (base + 1) k done found fIdx fVal hasFree freeIdx
        else
          refKvProbe mem tbl mask keyPtr klen h (base + 1) k done found fIdx fVal hasFree freeIdx
      else
        let (hasFree', freeIdx') :=
          if (hasFree != 0#64) = true then (hasFree, freeIdx) else (1#64, idx)
        refKvProbe mem tbl mask keyPtr klen h (base + 1) k done found fIdx fVal hasFree' freeIdx'

/-- Clean executable reference byte-copy loop for `SET` key insertion. -/
def refKvCopyKey (mem : Mem) (keyPtr dstKeyPtr : BitVec 64) (base : Nat) : Nat → Mem
  | 0 => mem
  | k + 1 =>
    let ki := BitVec.ofNat 64 base
    let mem' := writeU8Bv mem (dstKeyPtr + ki) (readU8Bv mem (keyPtr + ki))
    refKvCopyKey mem' keyPtr dstKeyPtr (base + 1) k

/-- **Clean Executable Reference Transition `refKvWireTx`**:
Models packed big-endian wire frame decode + explicit `WireOutcome` (`ok=0`, `partialNeedMore=1`,
`invalidFrame=2`, `tableFull=3`) + fixed-capacity open-addressed KV `GET`/`SET`/`DEL` transition
(handling hits, misses, hash collisions, updates, tombstones, truncation, invalid frames, and full
probe windows). -/
def refKvWireTx (tbl mask frm len : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  if len.ult 12#64 then
    (WireOutcome.partialNeedMore.toTag, mem)
  else
    let magic := readLoadWidthBE mem (frm + 0#64) .u16
    let op    := readLoadWidth mem (frm + 2#64) .u8
    let klen  := readLoadWidth mem (frm + 3#64) .u8
    let val   := readLoadWidthBE mem (frm + 4#64) .u64
    if magic != kvWireMagic then
      (WireOutcome.invalidFrame.toTag, mem)
    else if op.ult 1#64 then
      (WireOutcome.invalidFrame.toTag, mem)
    else if (3#64 : BitVec 64).ult op then
      (WireOutcome.invalidFrame.toTag, mem)
    else if klen.ult 1#64 then
      (WireOutcome.invalidFrame.toTag, mem)
    else if (32#64 : BitVec 64).ult klen then
      (WireOutcome.invalidFrame.toTag, mem)
    else if len.ult (klen + 12#64) then
      (WireOutcome.partialNeedMore.toTag, mem)
    else
      let keyPtr := frm + 12#64
      let h := X86_64Fnv1aSem.fnv1aFold mem keyPtr X86_64Fnv1aSem.fnv1aOffsetBasis X86_64Fnv1aSem.fnv1aPrime klen.toNat
      let (_, found, fIdx, fVal, hasFree, freeIdx) :=
        refKvProbe mem tbl mask keyPtr klen h 0 8 0#64 0#64 0#64 0#64 0#64 0#64
      if op == 1#64 then
        -- GET
        if (found != 0#64) = true then ((fVal <<< 8) ||| 4#64, mem)
        else (0#64, mem)
      else if op == 2#64 then
        -- SET
        if (found != 0#64) = true then
          let entry := refKvEntryAddr tbl mask fIdx
          (4#64, writeU64 mem (entry + 24#64) val)
        else if (hasFree != 0#64) = true then
          let entry := refKvEntryAddr tbl mask freeIdx
          let entryKey := entry + 32#64
          let m1 := writeU64 mem (entry + 0#64) 1#64
          let m2 := writeU64 m1 (entry + 8#64) h
          let m3 := writeU64 m2 (entry + 16#64) klen
          let m4 := writeU64 m3 (entry + 24#64) val
          let m5 := refKvCopyKey m4 keyPtr entryKey 0 klen.toNat
          (4#64, m5)
        else
          (WireOutcome.tableFull.toTag, mem)
      else
        -- DEL (op == 3)
        if (found != 0#64) = true then
          let entry := refKvEntryAddr tbl mask fIdx
          (4#64, writeU64 mem (entry + 0#64) 2#64)
        else
          (0#64, mem)

/-- Predicate stating that `env` holds all constant/header/table invariants needed by `kvWireTxProbeBody`. -/
private structure KvProbeInv (tbl mask keyPtr klen h : BitVec 64) (env : SlotEnv) : Prop where
  htbl    : env kvSTbl = tbl
  hmask   : env kvSMask = mask
  hc0     : env kvSC0 = 0#64
  hc1     : env kvSC1 = 1#64
  hc2     : env kvSC2 = 2#64
  hc4     : env kvSC4 = 4#64
  hc6     : env kvSC6 = 6#64
  hc8     : env kvSC8 = 8#64
  hc16    : env kvSC16 = 16#64
  hc24    : env kvSC24 = 24#64
  hc32    : env kvSC32 = 32#64
  hklen   : env kvSKlen = klen
  hkeyPtr : env kvSKeyPtr = keyPtr
  hhash   : env kvSHash = h

private theorem refKvProbe_zero (m : Mem) (tbl mask keyPtr klen h : BitVec 64) (base : Nat)
    (d f fi fv hf fri : BitVec 64) :
    refKvProbe m tbl mask keyPtr klen h base 0 d f fi fv hf fri = (d, f, fi, fv, hf, fri) := rfl

private theorem sw_kvProbe_body_eq {tbl mask keyPtr klen h : BitVec 64} {env : SlotEnv} {w : World}
    (hinv : KvProbeInv tbl mask keyPtr klen h env)
    (base : Nat) (hprobe : env kvSProbe = BitVec.ofNat 64 base) :
    let res := evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody env w
    let step := refKvProbe w.mem tbl mask keyPtr klen h base 1
      (env kvSDone) (env kvSFound) (env kvSFoundIdx) (env kvSFoundVal) (env kvSHasFree) (env kvSFreeIdx)
    res.2 = w ∧
    KvProbeInv tbl mask keyPtr klen h res.1 ∧
    res.1 kvSOp = env kvSOp ∧
    res.1 kvSVal = env kvSVal ∧
    res.1 kvSDone = step.1 ∧
    res.1 kvSFound = step.2.1 ∧
    res.1 kvSFoundIdx = step.2.2.1 ∧
    res.1 kvSFoundVal = step.2.2.2.1 ∧
    res.1 kvSHasFree = step.2.2.2.2.1 ∧
    res.1 kvSFreeIdx = step.2.2.2.2.2 := by
  have hlt1 : kvWireTxLinkTable[1]? = some (kvWireTxCallees[1].toLinkEntry) := rfl
  have hret1 : ∀ a0 a1 a2 a3 m, (kvWireTxCallees[1].toLinkEntry).contract.specRet a0 a1 a2 a3 m =
      if X86_64MemEqSem.specBytesEq m a0 a1 a2.toNat then 1#64 else 0#64 := fun _ _ _ _ _ => rfl
  have hmem1 : ∀ a0 a1 a2 a3 m, (kvWireTxCallees[1].toLinkEntry).contract.specMem a0 a1 a2 a3 m = m :=
    fun _ _ _ _ _ => rfl
  have hsh6 : (6#64 : BitVec 64).toNat % 64 = 6 := rfl
  have h1ne0 : (1#64 != 0#64) = true := rfl
  have h0ne0 : (0#64 != 0#64) = false := rfl
  unfold kvWireTxProbeBody refKvProbe
  simp only [seqSWStmts, seqSWStmtsFuel, List.length, List.take, List.drop, refKvProbe_zero]
  by_cases hdone : (env kvSDone != 0#64) = true
  · simp only [evalStoreWorldStmt, hdone, ↓reduceIte]
    exact ⟨trivial, hinv, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · have hdoneF : (env kvSDone != 0#64) = false := Bool.eq_false_iff.mpr hdone
    simp +decide only [evalStoreWorldStmt, hdoneF, Bool.false_eq_true, ↓reduceIte,
      evalScalarBinOp, readLoadWidth, updateSlot,
      hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc6, hinv.hc8,
      hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash,
      hprobe, hsh6, hlt1, evalArgAt, List.getElem?_cons_zero, List.getElem?_cons_succ, hret1, hmem1]
    by_cases hst0 : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 0#64) == 0#64) = true
    · simp only [hst0, ↓reduceIte, h1ne0]
      by_cases hhf : (env kvSHasFree != 0#64) = true
      · simp +decide only [hhf, ↓reduceIte, updateSlot]
        exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
          hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
      · have hhfF : (env kvSHasFree != 0#64) = false := Bool.eq_false_iff.mpr hhf
        simp +decide only [hhfF, Bool.false_eq_true, ↓reduceIte, updateSlot]
        exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
          hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
    · have hst0F : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 0#64) == 0#64) = false :=
        Bool.eq_false_iff.mpr hst0
      simp only [hst0F, Bool.false_eq_true, ↓reduceIte, h0ne0]
      by_cases hst1 : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 0#64) == 1#64) = true
      · simp +decide only [hst1, ↓reduceIte, h1ne0]
        by_cases hheq : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 8#64) == h) = true
        · simp +decide only [hheq, ↓reduceIte, h1ne0]
          by_cases hkeq : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 16#64) == klen) = true
          · simp +decide only [hkeq, ↓reduceIte, h1ne0]
            by_cases hbeq : X86_64MemEqSem.specBytesEq w.mem
                (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 32#64) keyPtr klen.toNat
            · simp +decide only [hbeq, ↓reduceIte, h1ne0, updateSlot]
              exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
                hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
            · simp +decide only [hbeq, ↓reduceIte, h0ne0, Bool.false_eq_true, updateSlot]
              exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
                hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
          · have hkeqF : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 16#64) == klen) = false :=
              Bool.eq_false_iff.mpr hkeq
            simp +decide only [hkeqF, Bool.false_eq_true, ↓reduceIte, h0ne0, updateSlot]
            exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
              hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
        · have hheqF : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 8#64) == h) = false :=
            Bool.eq_false_iff.mpr hheq
          simp +decide only [hheqF, Bool.false_eq_true, ↓reduceIte, h0ne0, updateSlot]
          exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
            hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
      · have hst1F : (readU64 w.mem (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 0#64) == 1#64) = false :=
          Bool.eq_false_iff.mpr hst1
        simp only [hst1F, Bool.false_eq_true, ↓reduceIte, h0ne0]
        by_cases hhf : (env kvSHasFree != 0#64) = true
        · simp +decide only [hhf, ↓reduceIte, updateSlot]
          exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
            hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩
        · have hhfF : (env kvSHasFree != 0#64) = false := Bool.eq_false_iff.mpr hhf
          simp +decide only [hhfF, Bool.false_eq_true, ↓reduceIte, updateSlot]
          exact ⟨trivial, ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
            hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩, trivial⟩

private theorem sw_kvProbe_loop_eq {tbl mask keyPtr klen h : BitVec 64} :
    ∀ (k base : Nat) (env : SlotEnv) (w : World),
      KvProbeInv tbl mask keyPtr klen h env →
      env kvSProbe = BitVec.ofNat 64 base →
      let res := evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody e w0
        (updateSlot e1 kvSProbe (i + 1#64), w1)) base k env w
      let ref := refKvProbe w.mem tbl mask keyPtr klen h base k
        (env kvSDone) (env kvSFound) (env kvSFoundIdx) (env kvSFoundVal) (env kvSHasFree) (env kvSFreeIdx)
      res.2 = w ∧
      KvProbeInv tbl mask keyPtr klen h res.1 ∧
      res.1 kvSOp = env kvSOp ∧
      res.1 kvSVal = env kvSVal ∧
      res.1 kvSDone = ref.1 ∧
      res.1 kvSFound = ref.2.1 ∧
      res.1 kvSFoundIdx = ref.2.2.1 ∧
      res.1 kvSFoundVal = ref.2.2.2.1 ∧
      res.1 kvSHasFree = ref.2.2.2.2.1 ∧
      res.1 kvSFreeIdx = ref.2.2.2.2.2 := by
  intro k
  induction k with
  | zero =>
    intro base env w hinv _
    exact ⟨rfl, hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k' ih =>
    intro base env w hinv hprobe
    have hstep := sw_kvProbe_body_eq (w := w) hinv base hprobe
    rcases hstep with ⟨hw1, hinv1, hop1, hval1, hd1, hf1, hfi1, hfv1, hhf1, hfri1⟩
    let res1 := evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody env w
    let eNext := updateSlot res1.1 kvSProbe (BitVec.ofNat 64 base + 1#64)
    have hinvNext : KvProbeInv tbl mask keyPtr klen h eNext :=
      ⟨hinv1.htbl, hinv1.hmask, hinv1.hc0, hinv1.hc1, hinv1.hc2, hinv1.hc4, hinv1.hc6,
       hinv1.hc8, hinv1.hc16, hinv1.hc24, hinv1.hc32, hinv1.hklen, hinv1.hkeyPtr, hinv1.hhash⟩
    have hprobeNext : eNext kvSProbe = BitVec.ofNat 64 (base + 1) := by
      simp [eNext, updateSlot, BitVec.ofNat_add]
    have hrest := ih (base + 1) eNext res1.2 hinvNext hprobeNext
    have href_split : ∀ (m : Mem) (d f fi fv hf fri : BitVec 64),
        refKvProbe m tbl mask keyPtr klen h base (k' + 1) d f fi fv hf fri =
        let s1 := refKvProbe m tbl mask keyPtr klen h base 1 d f fi fv hf fri
        refKvProbe m tbl mask keyPtr klen h (base + 1) k' s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2 := by
      intro m d f fi fv hf fri
      have h1 : ∀ (n : Nat),
          refKvProbe m tbl mask keyPtr klen h base (n + 1) d f fi fv hf fri =
          if (d != 0#64) = true then
            refKvProbe m tbl mask keyPtr klen h (base + 1) n d f fi fv hf fri
          else
            let probe := BitVec.ofNat 64 base
            let idx := (h + probe) &&& mask
            let entry := tbl + (idx <<< 6)
            let entryKey := entry + 32#64
            let eState := readU64 m (entry + 0#64)
            if eState == 0#64 then
              let (hasFree', freeIdx') :=
                if (hf != 0#64) = true then (hf, fri) else (1#64, idx)
              refKvProbe m tbl mask keyPtr klen h (base + 1) n 1#64 f fi fv hasFree' freeIdx'
            else if eState == 1#64 then
              let eHash := readU64 m (entry + 8#64)
              if eHash == h then
                let eKlen := readU64 m (entry + 16#64)
                if eKlen == klen then
                  let eqBv := if X86_64MemEqSem.specBytesEq m entryKey keyPtr klen.toNat then 1#64 else 0#64
                  if (eqBv != 0#64) = true then
                    let eVal := readU64 m (entry + 24#64)
                    refKvProbe m tbl mask keyPtr klen h (base + 1) n 1#64 1#64 idx eVal hf fri
                  else
                    refKvProbe m tbl mask keyPtr klen h (base + 1) n d f fi fv hf fri
                else
                  refKvProbe m tbl mask keyPtr klen h (base + 1) n d f fi fv hf fri
              else
                refKvProbe m tbl mask keyPtr klen h (base + 1) n d f fi fv hf fri
            else
              let (hasFree', freeIdx') :=
                if (hf != 0#64) = true then (hf, fri) else (1#64, idx)
              refKvProbe m tbl mask keyPtr klen h (base + 1) n d f fi fv hasFree' freeIdx' := fun _ => rfl
      rw [h1 k', show (1 : Nat) = 0 + 1 from rfl, h1 0]
      simp only [refKvProbe_zero]
      by_cases hd : (d != 0#64) = true
      · simp only [hd, ↓reduceIte]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        by_cases hst0 : (readU64 m (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 0#64) == 0#64) = true
        · simp only [hst0, ↓reduceIte]
        · simp only [hst0, Bool.false_eq_true, ↓reduceIte]
          by_cases hst1 : (readU64 m (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 0#64) == 1#64) = true
          · simp only [hst1, ↓reduceIte]
            by_cases hheq : (readU64 m (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 8#64) == h) = true
            · simp only [hheq, ↓reduceIte]
              by_cases hkeq : (readU64 m (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 16#64) == klen) = true
              · simp only [hkeq, ↓reduceIte]
                by_cases hbeq : X86_64MemEqSem.specBytesEq m
                    (tbl + (((h + BitVec.ofNat 64 base) &&& mask) <<< 6) + 32#64) keyPtr klen.toNat <;>
                  simp +decide only [hbeq, Bool.false_eq_true, ↓reduceIte]
              · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]
            · simp only [hheq, Bool.false_eq_true, ↓reduceIte]
          · simp only [hst1, Bool.false_eq_true, ↓reduceIte]
    simp only [evalSWForIter]
    rw [href_split]
    have heNext_slots :
        eNext kvSDone = res1.1 kvSDone ∧ eNext kvSFound = res1.1 kvSFound ∧
        eNext kvSFoundIdx = res1.1 kvSFoundIdx ∧ eNext kvSFoundVal = res1.1 kvSFoundVal ∧
        eNext kvSHasFree = res1.1 kvSHasFree ∧ eNext kvSFreeIdx = res1.1 kvSFreeIdx ∧
        eNext kvSOp = env kvSOp ∧ eNext kvSVal = env kvSVal := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · simp +decide only [eNext, updateSlot, ↓reduceIte]; exact hop1
      · simp +decide only [eNext, updateSlot, ↓reduceIte]; exact hval1
    rcases heNext_slots with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hw1, hd1, hf1, hfi1, hfv1, hhf1, hfri1] at hrest
    dsimp only
    rw [hw1]
    exact hrest

private theorem sw_extract8_zext64 (x : BitVec 8) :
    BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

private theorem sw_kvKeyCopy_body_eq {keyPtr dstKeyPtr : BitVec 64} {env : SlotEnv} {w : World}
    (base : Nat) (hkp : env kvSKeyPtr = keyPtr) (hdk : env kvSEntryKey = dstKeyPtr)
    (hki : env kvSKi = BitVec.ofNat 64 base) :
    let res := evalStoreWorldStmt kvWireTxLinkTable kvWireTxKeyCopyBody env w
    res.1 kvSKeyPtr = keyPtr ∧ res.1 kvSEntryKey = dstKeyPtr ∧
    res.2 = { mem := writeU8Bv w.mem (dstKeyPtr + BitVec.ofNat 64 base) (readU8Bv w.mem (keyPtr + BitVec.ofNat 64 base)) } := by
  simp +decide only [kvWireTxKeyCopyBody, seqSWStmts, seqSWStmtsFuel, List.length, List.take, List.drop,
    evalStoreWorldStmt, readLoadWidth, writeStoreWidth, hkp, hdk, hki, updateSlot, ↓reduceIte, sw_extract8_zext64, and_self]

private theorem sw_kvKeyCopy_loop_eq {keyPtr dstKeyPtr : BitVec 64} :
    ∀ (k base : Nat) (env : SlotEnv) (w : World),
      env kvSKeyPtr = keyPtr →
      env kvSEntryKey = dstKeyPtr →
      env kvSKi = BitVec.ofNat 64 base →
      let res := evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt kvWireTxLinkTable kvWireTxKeyCopyBody e w0
        (updateSlot e1 kvSKi (i + 1#64), w1)) base k env w
      res.2 = { mem := refKvCopyKey w.mem keyPtr dstKeyPtr base k } := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k' ih =>
    intro base env w hkp hdk hki
    have hstep := sw_kvKeyCopy_body_eq (w := w) base hkp hdk hki
    rcases hstep with ⟨hkp1, hdk1, hw1⟩
    simp only [evalSWForIter, refKvCopyKey]
    have hkiNext : (updateSlot (evalStoreWorldStmt kvWireTxLinkTable kvWireTxKeyCopyBody env w).1 kvSKi (BitVec.ofNat 64 base + 1#64)) kvSKi =
        BitVec.ofNat 64 (base + 1) := by
      simp [updateSlot, BitVec.ofNat_add]
    have hrest := ih (base + 1)
      (updateSlot (evalStoreWorldStmt kvWireTxLinkTable kvWireTxKeyCopyBody env w).1 kvSKi (BitVec.ofNat 64 base + 1#64))
      (evalStoreWorldStmt kvWireTxLinkTable kvWireTxKeyCopyBody env w).2
      (by simp +decide only [updateSlot, ↓reduceIte]; exact hkp1)
      (by simp +decide only [updateSlot, ↓reduceIte]; exact hdk1)
      hkiNext
    rw [hw1] at hrest
    rw [hw1]
    exact hrest

private theorem sw_updateSlot_apply (e : SlotEnv) (k : Nat) (v : BitVec 64) (s : Nat) :
    updateSlot e k v s = if s == k then v else e s := rfl

private theorem sw_initSlotEnv_apply (a0 a1 a2 a3 : BitVec 64) (k : Nat) :
    initSlotEnv a0 a1 a2 a3 k =
      match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => 0#64 := rfl

private theorem sw_kvWireTx_tail_eq {tbl mask keyPtr klen h op val : BitVec 64}
    {env : SlotEnv} {mem : Mem} (nProbes : Nat)
    (hinv : KvProbeInv tbl mask keyPtr klen h env)
    (hdone : env kvSDone = 0#64) (hfound : env kvSFound = 0#64)
    (hfi : env kvSFoundIdx = 0#64) (hfv : env kvSFoundVal = 0#64)
    (hhf : env kvSHasFree = 0#64) (hfri : env kvSFreeIdx = 0#64)
    (hop : env kvSOp = op) (hval : env kvSVal = val) :
    let rP := evalSWForIter (fun i e w0 =>
      (updateSlot (evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody e w0).1 kvSProbe (i + 1#64),
       (evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody e w0).2)) 0 nProbes (updateSlot env kvSProbe 0#64) { mem := mem }
    let rD := evalStoreWorldStmt kvWireTxLinkTable kvWireTxDispatchStmt rP.1 rP.2
    (rD.1 kvSRet, rD.2.mem) =
    let pr := refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64
    if op == 1#64 then
      if (pr.2.1 != 0#64) = true then ((pr.2.2.2.1 <<< 8) ||| 4#64, mem) else (0#64, mem)
    else if op == 2#64 then
      if (pr.2.1 != 0#64) = true then
        let entry := refKvEntryAddr tbl mask pr.2.2.1
        (4#64, writeU64 mem (entry + 24#64) val)
      else if (pr.2.2.2.2.1 != 0#64) = true then
        let entry := refKvEntryAddr tbl mask pr.2.2.2.2.2
        let entryKey := entry + 32#64
        let m1 := writeU64 mem (entry + 0#64) 1#64
        let m2 := writeU64 m1 (entry + 8#64) h
        let m3 := writeU64 m2 (entry + 16#64) klen
        let m4 := writeU64 m3 (entry + 24#64) val
        let m5 := refKvCopyKey m4 keyPtr entryKey 0 klen.toNat
        (4#64, m5)
      else
        (WireOutcome.tableFull.toTag, mem)
    else
      if (pr.2.1 != 0#64) = true then
        let entry := refKvEntryAddr tbl mask pr.2.2.1
        (4#64, writeU64 mem (entry + 0#64) 2#64)
      else
        (0#64, mem) := by
  have hsh6 : (6#64 : BitVec 64).toNat % 64 = 6 := rfl
  have hsh8 : (8#64 : BitVec 64).toNat % 64 = 8 := rfl
  have h1ne0 : (1#64 != 0#64) = true := rfl
  have h0ne0 : (0#64 != 0#64) = false := rfl
  have hinv0 : KvProbeInv tbl mask keyPtr klen h (updateSlot env kvSProbe 0#64) :=
    ⟨hinv.htbl, hinv.hmask, hinv.hc0, hinv.hc1, hinv.hc2, hinv.hc4, hinv.hc6,
     hinv.hc8, hinv.hc16, hinv.hc24, hinv.hc32, hinv.hklen, hinv.hkeyPtr, hinv.hhash⟩
  have hpl := sw_kvProbe_loop_eq (tbl := tbl) (mask := mask) (keyPtr := keyPtr) (klen := klen) (h := h)
    nProbes 0 (updateSlot env kvSProbe 0#64) { mem := mem } hinv0 (by simp +decide only [sw_updateSlot_apply, ↓reduceIte])
  rcases hpl with ⟨hwP, hinvP, hopP, hvalP, _, hfP, hfiP, hfvP, hhfP, hfriP⟩
  simp +decide only [sw_updateSlot_apply, ↓reduceIte, hop, hval, hdone, hfound, hfi, hfv, hhf, hfri] at hopP hvalP hfP hfiP hfvP hhfP hfriP
  dsimp only
  rw [hwP]
  unfold kvWireTxDispatchStmt refKvEntryAddr
  simp +decide only [seqSWStmts, seqSWStmtsFuel, List.length, List.take, List.drop,
    evalStoreWorldStmt, evalScalarBinOp, sw_updateSlot_apply, ↓reduceIte,
    hinvP.htbl, hinvP.hmask, hinvP.hc0, hinvP.hc1, hinvP.hc2, hinvP.hc4, hinvP.hc6,
    hinvP.hc8, hinvP.hc16, hinvP.hc24, hinvP.hc32, hinvP.hklen, hinvP.hhash,
    hopP, hvalP, hfP, hfiP, hfvP, hhfP, hfriP, hsh6, hsh8]
  by_cases heq1 : (op == 1#64) = true
  · simp only [heq1, ↓reduceIte, h1ne0]
    by_cases hfd : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.1 != 0#64) = true
    · simp +decide only [hfd, ↓reduceIte, sw_updateSlot_apply]
    · have hfdF : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.1 != 0#64) = false :=
        Bool.eq_false_iff.mpr hfd
      simp +decide only [hfdF, Bool.false_eq_true, ↓reduceIte, sw_updateSlot_apply]
  · have heq1F : (op == 1#64) = false := Bool.eq_false_iff.mpr heq1
    simp only [heq1F, Bool.false_eq_true, ↓reduceIte, h0ne0]
    by_cases heq2 : (op == 2#64) = true
    · simp only [heq2, ↓reduceIte, h1ne0]
      by_cases hfd : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.1 != 0#64) = true
      · simp +decide only [hfd, ↓reduceIte, writeStoreWidth, sw_updateSlot_apply]
      · have hfdF : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.1 != 0#64) = false :=
          Bool.eq_false_iff.mpr hfd
        simp only [hfdF, Bool.false_eq_true, ↓reduceIte]
        by_cases hhfB : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.1 != 0#64) = true
        · simp +decide only [hhfB, ↓reduceIte, writeStoreWidth, sw_updateSlot_apply]
          refine Prod.ext rfl ?_
          have hkc := sw_kvKeyCopy_loop_eq (keyPtr := keyPtr)
            (dstKeyPtr := tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6) + 32#64)
            klen.toNat 0
            (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (evalSWForIter (fun i e w0 =>
              let x := evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody e w0
              (updateSlot x.1 kvSProbe (i + 1#64), x.2)) 0 nProbes (updateSlot env kvSProbe 0#64) { mem := mem }).1
              kvSCond 0#64) kvSCond 1#64) kvSIdx ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask))
              kvSOff (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6))
              kvSEntry (tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6)))
              kvSEntryKey (tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6) + 32#64))
              kvSKi 0#64)
            { mem := writeU64 (writeU64 (writeU64 (writeU64 mem
                (tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6) + 0#64) 1#64)
                (tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6) + 8#64) h)
                (tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6) + 16#64) klen)
                (tbl + (((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.2 &&& mask) <<< 6) + 24#64) val }
            (by simp +decide only [sw_updateSlot_apply, ↓reduceIte, hinvP.hkeyPtr])
            (by simp +decide only [sw_updateSlot_apply, ↓reduceIte])
            (by simp +decide only [sw_updateSlot_apply, ↓reduceIte])
          exact congrArg World.mem hkc
        · have hhfF : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.2.2.2.1 != 0#64) = false :=
            Bool.eq_false_iff.mpr hhfB
          simp +decide only [hhfF, Bool.false_eq_true, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
    · have heq2F : (op == 2#64) = false := Bool.eq_false_iff.mpr heq2
      simp only [heq2F, Bool.false_eq_true, ↓reduceIte, h0ne0]
      by_cases hfd : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.1 != 0#64) = true
      · simp +decide only [hfd, ↓reduceIte, writeStoreWidth, sw_updateSlot_apply]
      · have hfdF : ((refKvProbe mem tbl mask keyPtr klen h 0 nProbes 0#64 0#64 0#64 0#64 0#64 0#64).2.1 != 0#64) = false :=
          Bool.eq_false_iff.mpr hfd
        simp +decide only [hfdF, Bool.false_eq_true, ↓reduceIte, sw_updateSlot_apply]

private theorem sw_kvWireTx_tail_eq8 {tbl mask keyPtr klen h op val : BitVec 64}
    {env : SlotEnv} {mem : Mem} {nProbes : Nat} (hNP : nProbes = 8)
    (hinv : KvProbeInv tbl mask keyPtr klen h env)
    (hdone : env kvSDone = 0#64) (hfound : env kvSFound = 0#64)
    (hfi : env kvSFoundIdx = 0#64) (hfv : env kvSFoundVal = 0#64)
    (hhf : env kvSHasFree = 0#64) (hfri : env kvSFreeIdx = 0#64)
    (hop : env kvSOp = op) (hval : env kvSVal = val) :
    let rP := evalSWForIter (fun i e w0 =>
      (updateSlot (evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody e w0).1 kvSProbe (i + 1#64),
       (evalStoreWorldStmt kvWireTxLinkTable kvWireTxProbeBody e w0).2)) 0 nProbes (updateSlot env kvSProbe 0#64) { mem := mem }
    let rD := evalStoreWorldStmt kvWireTxLinkTable kvWireTxDispatchStmt rP.1 rP.2
    (rD.1 kvSRet, rD.2.mem) =
    let pr := refKvProbe mem tbl mask keyPtr klen h 0 8 0#64 0#64 0#64 0#64 0#64 0#64
    if op == 1#64 then
      if (pr.2.1 != 0#64) = true then ((pr.2.2.2.1 <<< 8) ||| 4#64, mem) else (0#64, mem)
    else if op == 2#64 then
      if (pr.2.1 != 0#64) = true then
        let entry := refKvEntryAddr tbl mask pr.2.2.1
        (4#64, writeU64 mem (entry + 24#64) val)
      else if (pr.2.2.2.2.1 != 0#64) = true then
        let entry := refKvEntryAddr tbl mask pr.2.2.2.2.2
        let entryKey := entry + 32#64
        let m1 := writeU64 mem (entry + 0#64) 1#64
        let m2 := writeU64 m1 (entry + 8#64) h
        let m3 := writeU64 m2 (entry + 16#64) klen
        let m4 := writeU64 m3 (entry + 24#64) val
        let m5 := refKvCopyKey m4 keyPtr entryKey 0 klen.toNat
        (4#64, m5)
      else
        (WireOutcome.tableFull.toTag, mem)
    else
      if (pr.2.1 != 0#64) = true then
        let entry := refKvEntryAddr tbl mask pr.2.2.1
        (4#64, writeU64 mem (entry + 0#64) 2#64)
      else
        (0#64, mem) := by
  have ht := sw_kvWireTx_tail_eq (mem := mem) nProbes hinv hdone hfound hfi hfv hhf hfri hop hval
  exact ht.trans (by rw [hNP])

/-- **Functional Reference Agreement Theorem (`kvWireTx_refines_spec`)**:
Proves exact bit-for-bit agreement between `evalStoreWorldProg kvWireTxProg` and the clean
executable reference transition `refKvWireTx` (covering GET, SET, DEL, hits, misses, hash
collisions, overwrites, tombstones, truncation, invalid frames, and full probe windows)! -/
theorem kvWireTx_refines_spec (tbl mask frm len : BitVec 64) (mem : Mem) :
    evalStoreWorldProg kvWireTxProg kvWireTxLinkTable tbl mask frm len mem =
    refKvWireTx tbl mask frm len mem := by
  have hlt0 : kvWireTxLinkTable[0]? = some (kvWireTxCallees[0].toLinkEntry) := rfl
  have hret0 : ∀ a0 a1 a2 a3 m, (kvWireTxCallees[0].toLinkEntry).contract.specRet a0 a1 a2 a3 m =
      X86_64Fnv1aSem.fnv1aFold m a0 X86_64Fnv1aSem.fnv1aOffsetBasis X86_64Fnv1aSem.fnv1aPrime a1.toNat :=
    fun _ _ _ _ _ => rfl
  have hmem0 : ∀ a0 a1 a2 a3 m, (kvWireTxCallees[0].toLinkEntry).contract.specMem a0 a1 a2 a3 m = m :=
    fun _ _ _ _ _ => rfl
  have h1ne0 : (1#64 != 0#64) = true := rfl
  have h0ne0 : (0#64 != 0#64) = false := rfl
  unfold evalStoreWorldProg kvWireTxProg kvWireTxBody refKvWireTx
  simp +decide only [seqSWStmts, seqSWStmtsFuel, List.length, List.take, List.drop,
    evalStoreWorldStmt, evalScalarBinOp, sw_initSlotEnv_apply, sw_updateSlot_apply, ↓reduceIte,
    hlt0, evalArgAt, List.getElem?_cons_zero, List.getElem?_cons_succ, hret0, hmem0]
  by_cases hlen12 : len.ult 12#64 = true
  · simp +decide only [hlen12, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
  · have hlen12F : len.ult 12#64 = false := Bool.eq_false_iff.mpr hlen12
    simp +decide only [hlen12F, Bool.false_eq_true, ↓reduceIte, h0ne0]
    by_cases hmag : (readLoadWidthBE mem (frm + 0#64) .u16 != kvWireMagic) = true
    · simp +decide only [hmag, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
    · have hmagF : (readLoadWidthBE mem (frm + 0#64) .u16 != kvWireMagic) = false := Bool.eq_false_iff.mpr hmag
      simp +decide only [hmagF, Bool.false_eq_true, ↓reduceIte, h0ne0]
      by_cases hop1 : (readLoadWidth mem (frm + 2#64) .u8).ult 1#64 = true
      · simp +decide only [hop1, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
      · have hop1F : (readLoadWidth mem (frm + 2#64) .u8).ult 1#64 = false := Bool.eq_false_iff.mpr hop1
        simp +decide only [hop1F, Bool.false_eq_true, ↓reduceIte, h0ne0]
        by_cases hop3 : (3#64 : BitVec 64).ult (readLoadWidth mem (frm + 2#64) .u8) = true
        · simp +decide only [hop3, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
        · have hop3F : (3#64 : BitVec 64).ult (readLoadWidth mem (frm + 2#64) .u8) = false := Bool.eq_false_iff.mpr hop3
          simp +decide only [hop3F, Bool.false_eq_true, ↓reduceIte, h0ne0]
          by_cases hk1 : (readLoadWidth mem (frm + 3#64) .u8).ult 1#64 = true
          · simp +decide only [hk1, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
          · have hk1F : (readLoadWidth mem (frm + 3#64) .u8).ult 1#64 = false := Bool.eq_false_iff.mpr hk1
            simp +decide only [hk1F, Bool.false_eq_true, ↓reduceIte, h0ne0]
            by_cases hk32 : (32#64 : BitVec 64).ult (readLoadWidth mem (frm + 3#64) .u8) = true
            · simp +decide only [hk32, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
            · have hk32F : (32#64 : BitVec 64).ult (readLoadWidth mem (frm + 3#64) .u8) = false := Bool.eq_false_iff.mpr hk32
              simp +decide only [hk32F, Bool.false_eq_true, ↓reduceIte, h0ne0]
              by_cases hneed : len.ult (readLoadWidth mem (frm + 3#64) .u8 + 12#64) = true
              · simp +decide only [hneed, h1ne0, ↓reduceIte, sw_updateSlot_apply, WireOutcome.toTag]
              · have hneedF : len.ult (readLoadWidth mem (frm + 3#64) .u8 + 12#64) = false := Bool.eq_false_iff.mpr hneed
                simp +decide only [hneedF, Bool.false_eq_true, ↓reduceIte, h0ne0]
                apply sw_kvWireTx_tail_eq8
                · rfl
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl

/-- **Rejected-Frame Invariance Theorem (`kvWireTx_rejected_frame_invariance`)**:
Whenever the decoded wire outcome is NOT `WireOutcome.ok` (i.e. `partialNeedMore`, `invalidFrame`,
or `tableFull`), the KV table memory is **bit-for-bit identical** to `mem0` (`res.2 = mem0`)! -/
theorem kvWireTx_rejected_frame_invariance (tbl mask frm len : BitVec 64) (mem : Mem) :
    let res := evalStoreWorldProg kvWireTxProg kvWireTxLinkTable tbl mask frm len mem
    WireOutcome.ofTag (res.1 &&& 3#64) ≠ some .ok → res.2 = mem := by
  dsimp only
  rw [kvWireTx_refines_spec]
  unfold refKvWireTx
  by_cases h1 : len.ult 12#64 = true
  · simp only [h1, ↓reduceIte]; intro _; trivial
  · simp only [h1]
    by_cases h2 : (readLoadWidthBE mem (frm + 0#64) .u16 != kvWireMagic) = true
    · simp only [h2, ↓reduceIte]; intro _; trivial
    · simp only [h2]
      by_cases h3 : (readLoadWidth mem (frm + 2#64) .u8).ult 1#64 = true
      · simp only [h3, ↓reduceIte]; intro _; trivial
      · simp only [h3]
        by_cases h4 : (3#64 : BitVec 64).ult (readLoadWidth mem (frm + 2#64) .u8) = true
        · simp only [h4, ↓reduceIte]; intro _; trivial
        · simp only [h4]
          by_cases h5 : (readLoadWidth mem (frm + 3#64) .u8).ult 1#64 = true
          · simp only [h5, ↓reduceIte]; intro _; trivial
          · simp only [h5]
            by_cases h6 : (32#64 : BitVec 64).ult (readLoadWidth mem (frm + 3#64) .u8) = true
            · simp only [h6, ↓reduceIte]; intro _; trivial
            · simp only [h6]
              by_cases h7 : len.ult (readLoadWidth mem (frm + 3#64) .u8 + 12#64) = true
              · simp only [h7, ↓reduceIte]; intro _; trivial
              · simp only [h7]
                have h4ok : WireOutcome.ofTag (4#64 &&& 3#64) = some .ok := rfl
                generalize refKvProbe mem tbl mask (frm + 12#64) (readLoadWidth mem (frm + 3#64) .u8)
                  (X86_64Fnv1aSem.fnv1aFold mem (frm + 12#64) X86_64Fnv1aSem.fnv1aOffsetBasis
                    X86_64Fnv1aSem.fnv1aPrime (readLoadWidth mem (frm + 3#64) .u8).toNat)
                  0 8 0#64 0#64 0#64 0#64 0#64 0#64 = pr
                rcases pr with ⟨_, found, fIdx, fVal, hasFree, freeIdx⟩
                dsimp only
                by_cases hop1 : (readLoadWidth mem (frm + 2#64) .u8 == 1#64) = true
                · simp only [hop1, ↓reduceIte]
                  by_cases hfd : (found != 0#64) = true
                  · simp only [hfd, ↓reduceIte]; intro _; trivial
                  · simp only [hfd]; intro _; trivial
                · simp only [hop1]
                  by_cases hop2 : (readLoadWidth mem (frm + 2#64) .u8 == 2#64) = true
                  · simp only [hop2, ↓reduceIte]
                    by_cases hfd : (found != 0#64) = true
                    · simp only [hfd, ↓reduceIte]; intro hne; exact absurd h4ok hne
                    · simp only [hfd]
                      by_cases hhf : (hasFree != 0#64) = true
                      · simp only [hhf, ↓reduceIte]; intro hne; exact absurd h4ok hne
                      · simp only [hhf]; intro _; trivial
                  · simp only [hop2]
                    by_cases hfd : (found != 0#64) = true
                    · simp only [hfd, ↓reduceIte]; intro hne; exact absurd h4ok hne
                    · simp only [hfd]; intro _; trivial

/-- **Concrete Machine-Level Rejected-Frame Invariance (`kvWireTx_concrete_rejected_frame_invariance`)**:
Lifts rejected-frame invariance all the way down to concrete linked x86_64 execution:
for any truncated, invalid, or table-full wire transaction, the concrete x86_64 binary halts
with `post.mem = init.mem0` (zero bytes modified anywhere in memory)! -/
theorem kvWireTx_concrete_rejected_frame_invariance
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 368 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat kvWireTxEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked kvWireTxLinkedImageChunks.flatten kvWireTxCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = (refKvWireTx init.rdi init.rsi init.rdx init.rcx init.mem0).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (refKvWireTx init.rdi init.rsi init.rdx init.rcx init.mem0).2 addr) ∧
      (WireOutcome.ofTag (post.rax &&& 3#64) ≠ some .ok → ∀ addr : BitVec 64, post.mem addr = init.mem0 addr) := by
  intro havoc
  rcases kvWireTx_concrete_certified init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, _, hhalt, hrax, hmem, _⟩
  refine ⟨steps, post, hex, hhalt, ?_, ?_, ?_⟩
  · rw [hrax, kvWireTx_refines_spec]
  · intro a; rw [hmem a, kvWireTx_refines_spec]
  · intro hne a
    have hinv := kvWireTx_rejected_frame_invariance init.rdi init.rsi init.rdx init.rcx init.mem0
    rw [hrax] at hne
    rw [hmem a, hinv hne]

/-- **Non-Vacuity Witness (`kvWireTx_entryPre_inhabited`)**:
Demonstrates an explicit concrete machine state satisfying ALL preconditions of
`kvWireTx_concrete_certified` (`rsp0 % 16 = 8`, `368 ≤ stackLimit`, `StackMemDisjoint`,
and `SWEntryPreSat kvWireTxEntryPre`). -/
theorem kvWireTx_entryPre_inhabited :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat),
      init.rsp0.toNat % 16 = 8 ∧
      368 ≤ stackLimit ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      SWEntryPreSat kvWireTxEntryPre init writable := by
  let tblRange : MemRange := (0x100000#64, 0x400#64)   -- 16 slots * 64 B = 1024 B
  let frmRange : MemRange := (0x200000#64, 0x40#64)    -- 64 B wire frame
  let init : MemAbiInitState :=
    { rdi := 0x100000#64, rsi := 15#64, rdx := 0x200000#64, rcx := 64#64,
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      zf0 := false, sf0 := false, of0 := false, cf0 := false,
      rsp0 := 0x400008#64, retAddr := 0x1000#64,
      mem0 := emptyMem, readable := [tblRange, frmRange] }
  refine ⟨init, [tblRange], 4096, by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr; simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact ⟨by decide, by decide⟩
  · refine ⟨by simp [kvWireTxEntryPre], by simp [kvWireTxEntryPre], ?_, ?_, by simp [kvWireTxEntryPre]⟩
    · intro s hs; simp only [kvWireTxEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact ⟨by decide, by decide, by decide, Or.inr (by decide)⟩
    · intro t ht; simp only [kvWireTxEntryPre, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; exact ⟨by decide, by decide, by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩


/-! ============================================================================
    SECTION 7: Big-Endian Store Demo (`wireEchoBEProg`), Write-Heavy Scaling
               Generators (`2 KB` / `8 KB`), & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Big-endian round-trip wire echo demo exercising `loadBE` and `storeBE` across ALL 4 widths
(`u8`, `u16`, `u32`, `u64`), copying a packed big-endian header from read-only `rdi` (`16 B`)
to writable `rsi` (`16 B`) with ZERO bespoke per-function Lean! -/
def wireEchoBEProg : StoreWorldProg where
  numSlots := 12
  frameBytes := 96
  retSlot := 11
  body := seqSWStmts [
    .setConst 4 0#64,
    .setConst 5 1#64,
    .setConst 6 3#64,
    .setConst 7 7#64,
    .loadBE .ram .u8  8 0 4,
    .storeBE .ram .u8 1 4 8,
    .loadBE .ram .u16 9 0 5,
    .storeBE .ram .u16 1 5 9,
    .loadBE .ram .u32 10 0 6,
    .storeBE .ram .u32 1 6 10,
    .loadBE .ram .u64 11 0 7,
    .storeBE .ram .u64 1 7 11
  ]

def wireEchoBEEntryPre : StoreWorldEntryPre where
  readableConst := [(0, 16)]
  writableConst := [(1, 16)]
  hasWorldToken := true

def wireEchoBEChunks : List (List UInt8) :=
  emitSWProgChunks wireEchoBEProg []

theorem wireEchoBE_validate_linked :
    validateStoreWorldLinked wireEchoBEProg [] wireEchoBEChunks wireEchoBEChunks = true := rfl

theorem wireEchoBE_check_safe :
    checkStoreWorldSafe wireEchoBEProg [] wireEchoBEEntryPre = true := rfl

theorem wireEchoBE_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 104 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat wireEchoBEEntryPre init writable) :
    let spec := evalStoreWorldProg wireEchoBEProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked wireEchoBEChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound wireEchoBEProg [] init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ 104 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound wireEchoBEProg [] wireEchoBEEntryPre
    wireEchoBE_check_safe init writable hpre
  rcases validateStoreWorldLinked_sound wireEchoBEProg [] wireEchoBEChunks wireEchoBEChunks
      wireEchoBE_validate_linked (by simp) init writable stackLimit stackMem0 halign
      (by change swStaticStackBound wireEchoBEProg [] ≤ stackLimit; exact hstack) hdisj hsafe havoc with
    ⟨steps, post, hex, hst, hhalt, hrax, hmem, hfr, _, _, _, _, _, _, _, _, hmax⟩
  exact ⟨steps, post, hex, hst, hhalt, hrax, hmem, hfr, hmax⟩

/-! ### Write-Heavy Stateful Caller Generator (for O(N) `nanoda_bin` 8 MB Scaling Proof) -/

/-- Build a balanced write-heavy stateful caller performing `nRounds` rounds of
`loadBE .u64`, `bxor`, `storeBE .u64`, `store .u32`, and `call fnv1a_hash_u8` into a 64-byte
writable buffer (`rdi`), preserving strict `O(log N)` AST depth! -/
def mkWriteHeavyRound : StoreWorldStmt :=
  seqSWStmts [
    .loadBE .ram .u64 6 0 4,
    .binOp .bxor 6 6 7,
    .storeBE .ram .u64 0 4 6,
    .store .ram .u32 0 5 6,
    .call 7 0 fnv1aHashU8DefaultHash [1, 2]
  ]

def mkWriteHeavyCallerProg (nRounds : Nat) : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 6
  body :=
    let initStmt := seqSWStmts [
      .setConst 4 0#64,
      .setConst 5 8#64,
      .setConst 6 0#64,
      .setConst 7 0x9E3779B97F4A7C15#64
    ]
    .pair initStmt (seqSWStmts (List.replicate nRounds mkWriteHeavyRound))

def writeHeavyEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 64)]
  readableSlices := [(1, 2, 64)]
  hasWorldToken := true

def mkWriteHeavyCalleesAt (fnvOff : Nat) : List LinkedCallee :=
  [ { contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      targetOff := fnvOff,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      peakStackFn := execFnv1aPeakStack,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash } ]

def writeHeavy2kbProg : StoreWorldProg := mkWriteHeavyCallerProg 14
def writeHeavy8kbProg : StoreWorldProg := mkWriteHeavyCallerProg 56

theorem writeHeavy2kb_check_safe :
    checkStoreWorldSafe writeHeavy2kbProg
      ((mkWriteHeavyCalleesAt 2160).map LinkedCallee.toLinkEntry) writeHeavyEntryPre = true := rfl

theorem writeHeavy8kb_check_safe :
    checkStoreWorldSafe writeHeavy8kbProg
      ((mkWriteHeavyCalleesAt 8256).map LinkedCallee.toLinkEntry) writeHeavyEntryPre = true := rfl

/-! ### Fail-Closed Negative Controls (ALL Discharged by `rfl`!) -/

/-- Negative Control 1a: 1-byte-past-writable-table (`u8` store at offset 64 of 64-byte stride table)
is REJECTED by `checkStoreWorldSafe`, while offset 63 of the exact same table is ACCEPTED! -/
def negOneBytePastTableProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 4
  body := seqSWStmts [
    .setConst 4 0#64,
    .setConst 5 64#64,
    .setConst 6 0x42#64,
    .store .ram .u8 0 5 6
  ]

def posLastByteInTableProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 4
  body := seqSWStmts [
    .setConst 4 0#64,
    .setConst 5 63#64,
    .setConst 6 0x42#64,
    .store .ram .u8 0 5 6
  ]

def negU64OneBytePastTableProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 4
  body := seqSWStmts [
    .setConst 4 0#64,
    .setConst 5 57#64,
    .setConst 6 0x42#64,
    .store .ram .u64 0 5 6
  ]

theorem neg_one_byte_past_writable_table_rejected :
    checkStoreWorldSafe negOneBytePastTableProg [] kvWireTxEntryPre = false := rfl

theorem pos_last_byte_in_writable_table_accepted :
    checkStoreWorldSafe posLastByteInTableProg [] kvWireTxEntryPre = true := rfl

theorem neg_u64_one_byte_past_writable_table_rejected :
    checkStoreWorldSafe negU64OneBytePastTableProg [] kvWireTxEntryPre = false := rfl

/-- Negative Control 2: Store into read-only input wire buffer (`slot 2` in `readableSlices`,
NOT in `writableTables`/`writableConst`) is REJECTED by `checkStoreWorldSafe`! -/
def negStoreReadOnlyInputProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 4
  body := seqSWStmts [
    .setConst 4 0#64,
    .setConst 5 0#64,
    .setConst 6 0xFF#64,
    .store .ram .u8 2 5 6
  ]

theorem neg_store_into_readonly_input_rejected :
    checkStoreWorldSafe negStoreReadOnlyInputProg [] kvWireTxEntryPre = false := rfl

/-- Negative Control 3: Swapping 1 byte inside linked callee `fnv1a_hash_u8` bytes (caller bytes
intact) is REJECTED by `validateStoreWorldLinked`! -/
def kvWireTxTamperedCalleeImageChunks : List (List UInt8) :=
  let mutatedFnv := match X86_64Fnv1aSem.fnv1aHashU8Bytes with
    | b :: bs => (b ^^^ 0xFF) :: bs
    | [] => []
  let pad0 := List.replicate (kvWireTxFnv1aOff - kvWireTxCallerLen) 0xCC
  let pad1 := List.replicate (kvWireTxBytesEqOff - (kvWireTxFnv1aOff + X86_64Fnv1aSem.fnv1aHashU8Bytes.length)) 0xCC
  prologueBytes kvWireTxProg.frameBytes ::
    emitSWStmtChunksAcc kvWireTxLinkTable kvWireTxProg.body 40
      (epilogueBytes kvWireTxProg.retSlot kvWireTxProg.frameBytes ::
        pad0 :: mutatedFnv :: pad1 :: [X86_64MemEqSem.bytesEqAvx512Bytes])

theorem neg_swapped_callee_byte_rejected :
    validateStoreWorldLinked kvWireTxProg kvWireTxCallees
      kvWireTxCallerChunks kvWireTxTamperedCalleeImageChunks = false := rfl

/-- Negative Control 4: Attempting a `store` without a live linear `World` token
(`hasWorldToken := false`) is REJECTED by `checkStoreWorldSafe`! -/
def negNoWorldTokenPre : StoreWorldEntryPre :=
  { kvWireTxEntryPre with hasWorldToken := false }

theorem neg_store_without_world_token_rejected :
    checkStoreWorldSafe posLastByteInTableProg [] negNoWorldTokenPre = false := rfl

/-- Negative Control 5: Attempting an `.mmioVolatile` store in pure-RAM mode is REJECTED
fail-closed by `checkStoreWorldSafe` (reserved for `NSSA-3` DMA semantics)! -/
def negMmioVolatileStoreProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 4
  body := seqSWStmts [
    .setConst 4 0#64,
    .setConst 5 0#64,
    .setConst 6 1#64,
    .store .mmioVolatile .u64 0 5 6
  ]

theorem neg_mmio_volatile_store_rejected :
    checkStoreWorldSafe negMmioVolatileStoreProg [] kvWireTxEntryPre = false := rfl

/-- Negative Control 6: Flipping 1 byte of a caller `store` opcode in `wireEchoBEChunks` is
REJECTED by `validateStoreWorldLinked`! -/
def negTamperedStoreOpcodeChunks : List (List UInt8) :=
  match wireEchoBEChunks with
  | p :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: rest =>
    let badC6 := match c6 with | b :: bs => (b ^^^ 0x01) :: bs | [] => []
    p :: c1 :: c2 :: c3 :: c4 :: c5 :: badC6 :: rest
  | xs => xs

theorem neg_tampered_store_opcode_rejected :
    validateStoreWorldLinked wireEchoBEProg [] negTamperedStoreOpcodeChunks negTamperedStoreOpcodeChunks = false := rfl

/-! ### Constructive Non-Vacuity Reflective Witnesses & Unsatisfiable Precondition Negative Controls -/

/-- Reflective constructive non-vacuity checks via `checkSWEntryPreSat` (discharged by `rfl`!). -/
theorem wireEchoBE_entryPre_nonvacuous : checkSWEntryPreSat wireEchoBEEntryPre = true := rfl
theorem kvWireTx_entryPre_nonvacuous : checkSWEntryPreSat kvWireTxEntryPre = true := rfl

/-- Negative Control 7 (`neg_unsat_sw_entryPre_rejected`):
An unsatisfiable `StoreWorldEntryPre` with contradictory `argBounds` (`lo = 10, hi = 5`) is
REJECTED fail-closed (`false := rfl`)! -/
theorem neg_unsat_sw_entryPre_rejected :
    checkSWEntryPreSat { argBounds := [(0, 10, 5)] } = false := rfl

/-- Negative Control 8: Conflicting `argBounds` on the same argument index -> rejected (`false := rfl`)! -/
theorem neg_unsat_sw_conflict_bounds_rejected :
    checkSWEntryPreSat { argBounds := [(0, 10, 20), (0, 30, 40)] } = false := rfl

/-- Negative Control 9: Slice length lower bound exceeding `maxLen` -> rejected (`false := rfl`)! -/
theorem neg_unsat_sw_slice_bound_conflict_rejected :
    checkSWEntryPreSat { readableSlices := [(0, 1, 64)], argBounds := [(1, 100, 200)] } = false := rfl

/-- Negative Control 10: Writable table span `>= 2^62` -> rejected (`false := rfl`)! -/
theorem neg_unsat_sw_table_overflow_rejected :
    checkSWEntryPreSat { writableTables := [{ baseArgIdx := 0, maskArgIdx := 1, strideShift := 20, maxMask := 2 ^ 42 }] } = false := rfl

/-- Negative Control 11 (Round-6 `P0-1`, Fable `fn leak`):
`if %a { %x = const 7 }; ret %x` reads slot 4 after a single-branch write without an `else`
definition, which would leak pre-existing garbage stack memory when `%a == 0`.
REJECTED fail-closed by `checkStoreWorldSafe` (`false := rfl`)! -/
def negFableUninitIfLeakSWProg : StoreWorldProg where
  numSlots := 6
  frameBytes := 48
  retSlot := 4
  body := .ifNz 0 (.setConst 4 7#64) .nop

theorem neg_sw_fable_uninit_if_leak_rejected :
    checkStoreWorldSafe negFableUninitIfLeakSWProg [] {} = false := rfl

/-- Negative Control 12 (Round-6 `P0-1`, 0-trip `forLoop` uninitialized read):
Writing slot 5 only inside a `forLoop` body and returning slot 5 after the loop would read
uninitialized stack memory when the trip count is 0. REJECTED fail-closed (`false := rfl`)! -/
def negZeroTripLoopUninitReadSWProg : StoreWorldProg where
  numSlots := 6
  frameBytes := 48
  retSlot := 5
  body := .forLoop 0 4 (.setConst 5 42#64)

theorem neg_sw_zero_trip_loop_uninit_read_rejected :
    checkStoreWorldSafe negZeroTripLoopUninitReadSWProg [] {} = false := rfl

/-! ============================================================================
    SECTION 7: NSSA-2C Mutable `StoreWorldCallee` Lifting, Compositional
               Chaining & Truly-Inclusive Multi-Layer Resource Closure
    ============================================================================ -/

/-- A separately certified, mutable `StoreWorld` callee lifted into a reusable
contract without unfolding its instruction trace at call sites.
Carries:
- `linked : LinkedCallee` (with concrete `execFn` and execution-derived `peakStackFn`),
- `swEntryPre : StoreWorldEntryPre` (declared readable/writable constant & table extents),
- `pre_sound` (binding `SWEntryPreSatRaw swEntryPre` to `linked.contract.precond`),
- `frame_sound` (`CalleeFramePreserving` outside declared writable extents),
- `res_sound` (`CalleeResourceSound` with inclusive step & concrete peak stack bounds),
- `nonvacuous` (constructive `SWEntryPreSat` + `StackMemDisjoint` witness). -/
structure StoreWorldCallee where
  linked      : LinkedCallee
  swEntryPre  : StoreWorldEntryPre
  pre_sound   :
    ∀ a0 a1 a2 a3 mem readable writable,
      SWEntryPreSatRaw swEntryPre a0 a1 a2 a3 readable writable →
      linked.contract.precond a0 a1 a2 a3 mem readable writable
  frame_sound : CalleeFramePreserving linked.contract
  res_sound   : CalleeResourceSound linked.execFn linked.peakStackFn linked.calleeBytes linked.contract
  nonvacuous  :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 linked.contract.calleeStackBytes init.readable writable ∧
      SWEntryPreSat swEntryPre init writable

/-- Raw inclusive step budget on System V AMD64 arguments `(a0..a3, mem)`. -/
def swInclusiveStepBoundRaw (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) : Nat :=
  6 + (evalSWStmtInclusiveStepBound linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem } + 4)

/-- Syntactic check that `stmt` only reads argument slots `< arity` (or local slots `≥ 4`). -/
def swStmtUsesOnlyArgs (arity : Nat) : StoreWorldStmt → Bool
  | .nop => true
  | .setConst _ _ => true
  | .copy _ src => (src < arity) || (4 ≤ src)
  | .binOp _ _ lhs rhs => ((lhs < arity) || (4 ≤ lhs)) && ((rhs < arity) || (4 ≤ rhs))
  | .load _ _ _ base idx => ((base < arity) || (4 ≤ base)) && ((idx < arity) || (4 ≤ idx))
  | .loadBE _ _ _ base idx => ((base < arity) || (4 ≤ base)) && ((idx < arity) || (4 ≤ idx))
  | .store _ _ base idx val =>
    ((base < arity) || (4 ≤ base)) && ((idx < arity) || (4 ≤ idx)) && ((val < arity) || (4 ≤ val))
  | .storeBE _ _ base idx val =>
    ((base < arity) || (4 ≤ base)) && ((idx < arity) || (4 ≤ idx)) && ((val < arity) || (4 ≤ val))
  | .call _ _ _ args | .callSW _ _ _ args => args.all (fun s => (s < arity) || (4 ≤ s))
  | .ifNz cond t e => ((cond < arity) || (4 ≤ cond)) && swStmtUsesOnlyArgs arity t && swStmtUsesOnlyArgs arity e
  | .forLoop cnt iter b => ((cnt < arity) || (4 ≤ cnt)) && ((iter < arity) || (4 ≤ iter)) && swStmtUsesOnlyArgs arity b
  | .pair s1 s2 => swStmtUsesOnlyArgs arity s1 && swStmtUsesOnlyArgs arity s2

/-- Syntactic check that `pre : StoreWorldEntryPre` only references argument indices `< arity`. -/
def swPreUsesOnlyArgs (arity : Nat) (pre : StoreWorldEntryPre) : Bool :=
  pre.readableConst.all (fun p => p.1 < arity) &&
  pre.writableConst.all (fun p => p.1 < arity) &&
  pre.readableSlices.all (fun s => s.1 < arity && s.2.1 < arity) &&
  pre.writableTables.all (fun t => t.baseArgIdx < arity && t.maskArgIdx < arity) &&
  pre.argBounds.all (fun b => b.1 < arity)

/-- Decidable check that a `StoreWorldProg` and its `StoreWorldEntryPre` depend only on the first
`arity ≤ 4` System V AMD64 arguments (discharging `CalleeContract.arity_ok` by `rfl`!). -/
def swArityOkB (arity : Nat) (prog : StoreWorldProg) (pre : StoreWorldEntryPre) : Bool :=
  (arity ≤ 4) &&
  ((prog.retSlot < arity) || (4 ≤ prog.retSlot)) &&
  swStmtUsesOnlyArgs arity prog.body &&
  swPreUsesOnlyArgs arity pre

private theorem sw_argAt4_agree {arity : Nat} {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (h0 : 0 < arity → a0 = b0) (h1 : 1 < arity → a1 = b1)
    (h2 : 2 < arity → a2 = b2) (h3 : 3 < arity → a3 = b3)
    {i : Nat} (hi : i < arity) :
    argAt4 a0 a1 a2 a3 i = argAt4 b0 b1 b2 b3 i := by
  match i with
  | 0 => exact h0 hi
  | 1 => exact h1 hi
  | 2 => exact h2 hi
  | 3 => exact h3 hi
  | _ + 4 => rfl

private theorem swPreUsesOnlyArgs_iff {arity : Nat} {pre : StoreWorldEntryPre}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {r w : List MemRange}
    (hp : swPreUsesOnlyArgs arity pre = true)
    (h0 : 0 < arity → a0 = b0) (h1 : 1 < arity → a1 = b1)
    (h2 : 2 < arity → a2 = b2) (h3 : 3 < arity → a3 = b3) :
    SWEntryPreSatRaw pre a0 a1 a2 a3 r w ↔ SWEntryPreSatRaw pre b0 b1 b2 b3 r w := by
  unfold swPreUsesOnlyArgs at hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨hrc, hwc⟩, hsl⟩, htbl⟩, hab⟩
  have ha := fun {i} (hi : i < arity) => sw_argAt4_agree h0 h1 h2 h3 hi
  unfold SWEntryPreSatRaw WritableTableExtentSat
  constructor
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun p h => by rw [← ha (hrc p h)]; exact c1 p h,
            fun p h => by rw [← ha (hwc p h)]; exact c2 p h,
            fun s h => by rw [← ha (hsl s h).1, ← ha (hsl s h).2]; exact c3 s h,
            fun t h => by rw [← ha (htbl t h).1, ← ha (htbl t h).2]; exact c4 t h,
            fun b h => by rw [← ha (hab b h)]; exact c5 b h⟩
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun p h => by rw [ha (hrc p h)]; exact c1 p h,
            fun p h => by rw [ha (hwc p h)]; exact c2 p h,
            fun s h => by rw [ha (hsl s h).1, ha (hsl s h).2]; exact c3 s h,
            fun t h => by rw [ha (htbl t h).1, ha (htbl t h).2]; exact c4 t h,
            fun b h => by rw [ha (hab b h)]; exact c5 b h⟩

private theorem evalStoreWorldStmt_agree_on_args (linkTable : List LinkEntry) (arity : Nat) :
    ∀ (stmt : StoreWorldStmt) (envA envB : SlotEnv) (w : World),
      swStmtUsesOnlyArgs arity stmt = true →
      (∀ s, (s < arity ∨ 4 ≤ s) → envA s = envB s) →
      let rA := evalStoreWorldStmt linkTable stmt envA w
      let rB := evalStoreWorldStmt linkTable stmt envB w
      (∀ s, (s < arity ∨ 4 ≤ s) → rA.1 s = rB.1 s) ∧ rA.2 = rB.2 := by
  intro stmt
  induction stmt with
  | nop => intro envA envB w _ hag; exact ⟨hag, rfl⟩
  | setConst dst imm =>
    intro envA envB w _ hag
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalStoreWorldStmt, updateSlot]
    · simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | copy dst src =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalStoreWorldStmt, updateSlot, hag src hu]
    · simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | binOp op dst lhs rhs =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalStoreWorldStmt, updateSlot, hag lhs hu.1, hag rhs hu.2]
    · simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | load _ lw dst base idx =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalStoreWorldStmt, updateSlot, hag base hu.1, hag idx hu.2]
    · simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | loadBE _ lw dst base idx =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalStoreWorldStmt, updateSlot, hag base hu.1, hag idx hu.2]
    · simp [evalStoreWorldStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | store _ sw base idx val =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalStoreWorldStmt, hag base hu.1.1, hag idx hu.1.2, hag val hu.2]
    exact ⟨hag, trivial⟩
  | storeBE _ sw base idx val =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalStoreWorldStmt, hag base hu.1.1, hag idx hu.1.2, hag val hu.2]
    exact ⟨hag, trivial⟩
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    have harg_eq : ∀ i, evalArgAt envA args i = evalArgAt envB args i := by
      intro i; unfold evalArgAt
      cases hg : args[i]? with
      | none => rfl
      | some s => exact hag s (hu s (List.mem_of_getElem? hg))
    simp only [evalStoreWorldStmt]
    cases linkTable[cIdx]? with
    | none => exact ⟨hag, rfl⟩
    | some e =>
      rw [harg_eq 0, harg_eq 1, harg_eq 2, harg_eq 3]
      refine ⟨fun s hs => ?_, rfl⟩
      by_cases hsd : s = dst
      · subst hsd; simp [updateSlot]
      · simp [updateSlot, beq_false_of_ne hsd, hag s hs]
  | ifNz cond t e iht ihe =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalStoreWorldStmt, hag cond hu.1.1]
    split
    · exact iht envA envB w hu.1.2 hag
    · exact ihe envA envB w hu.2 hag
  | forLoop cnt iter b ihb =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalStoreWorldStmt, hag cnt hu.1.1]
    have hiter : ∀ (k base : Nat) (eA eB : SlotEnv) (w0 : World),
        (∀ s, (s < arity ∨ 4 ≤ s) → eA s = eB s) →
        let rA := evalSWForIter (fun i e w1 => let (e1, w2) := evalStoreWorldStmt linkTable b e w1; (updateSlot e1 iter (i + 1#64), w2)) base k eA w0
        let rB := evalSWForIter (fun i e w1 => let (e1, w2) := evalStoreWorldStmt linkTable b e w1; (updateSlot e1 iter (i + 1#64), w2)) base k eB w0
        (∀ s, (s < arity ∨ 4 ≤ s) → rA.1 s = rB.1 s) ∧ rA.2 = rB.2 := by
      intro k
      induction k with
      | zero => intro _ eA eB _ he; exact ⟨he, rfl⟩
      | succ k ihk =>
        intro base eA eB w0 he
        rcases ihb eA eB w0 hu.2 he with ⟨hb1, hb2⟩
        simp only [evalSWForIter]
        rw [hb2]
        apply ihk (base + 1) _ _ _
        intro s hs
        by_cases hsi : s = iter
        · subst hsi; simp [updateSlot]
        · simp [updateSlot, beq_false_of_ne hsi, hb1 s hs]
    apply hiter
    intro s hs
    by_cases hsi : s = iter
    · subst hsi; simp [updateSlot]
    · simp [updateSlot, beq_false_of_ne hsi, hag s hs]
  | pair s1 s2 ih1 ih2 =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true] at hu
    rcases ih1 envA envB w hu.1 hag with ⟨h1, hm1⟩
    simp only [evalStoreWorldStmt]
    rw [hm1]
    exact ih2 _ _ _ hu.2 h1

private theorem evalSWStmtInclusiveStepBound_agree_on_args (linkTable : List LinkEntry) (arity : Nat) :
    ∀ (stmt : StoreWorldStmt) (envA envB : SlotEnv) (w : World),
      swStmtUsesOnlyArgs arity stmt = true →
      (∀ s, (s < arity ∨ 4 ≤ s) → envA s = envB s) →
      evalSWStmtInclusiveStepBound linkTable stmt envA w =
        evalSWStmtInclusiveStepBound linkTable stmt envB w := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _
  | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro _ _ _ _ _; rfl
  | call _ cIdx _ args | callSW _ cIdx _ args =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    have harg_eq : ∀ i, evalArgAt envA args i = evalArgAt envB args i := by
      intro i; unfold evalArgAt
      cases hg : args[i]? with
      | none => rfl
      | some s => exact hag s (hu s (List.mem_of_getElem? hg))
    simp only [evalSWStmtInclusiveStepBound]
    cases linkTable[cIdx]? with
    | none => rfl
    | some e => rw [harg_eq 0, harg_eq 1, harg_eq 2, harg_eq 3]
  | ifNz cond t e iht ihe =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalSWStmtInclusiveStepBound, hag cond hu.1.1]
    split
    · rw [iht envA envB w hu.1.2 hag]
    · rw [ihe envA envB w hu.2 hag]
  | forLoop cnt iter b ihb =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalSWStmtInclusiveStepBound, hag cnt hu.1.1]
    have hiter : ∀ (k base : Nat) (eA eB : SlotEnv) (w0 : World),
        (∀ s, (s < arity ∨ 4 ≤ s) → eA s = eB s) →
        evalSWForStepBound linkTable iter b (evalSWStmtInclusiveStepBound linkTable b) base k eA w0 =
          evalSWForStepBound linkTable iter b (evalSWStmtInclusiveStepBound linkTable b) base k eB w0 := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _; rfl
      | succ k ihk =>
        intro base eA eB w0 he
        have hb_eq := ihb eA eB w0 hu.2 he
        rcases evalStoreWorldStmt_agree_on_args linkTable arity b eA eB w0 hu.2 he with ⟨hb1, hb2⟩
        simp only [evalSWForStepBound, hb_eq, hb2]
        congr 1
        apply ihk (base + 1) _ _ _
        intro s hs
        by_cases hsi : s = iter
        · subst hsi; simp [updateSlot]
        · simp [updateSlot, beq_false_of_ne hsi, hb1 s hs]
    congr 1
    apply hiter
    intro s hs
    by_cases hsi : s = iter
    · subst hsi; simp [updateSlot]
    · simp [updateSlot, beq_false_of_ne hsi, hag s hs]
  | pair s1 s2 ih1 ih2 =>
    intro envA envB w hu hag
    simp only [swStmtUsesOnlyArgs, Bool.and_eq_true] at hu
    rcases evalStoreWorldStmt_agree_on_args linkTable arity s1 envA envB w hu.1 hag with ⟨h1, hm1⟩
    simp only [evalSWStmtInclusiveStepBound, ih1 envA envB w hu.1 hag, hm1, ih2 _ _ _ hu.2 h1]

/-- Computable exported `CalleeContract` lifted from any certified `StoreWorldProg` +
`StoreWorldEntryPre`, carrying `specRet`, `specMem`, `calleeStackBytes := swStaticStackBound`,
and inclusive `calleeStepBound := swInclusiveStepBoundRaw`! -/
def storeWorldToCalleeContract
    (fnHash : String) (arity : Nat)
    (prog : StoreWorldProg) (linkTable : List LinkEntry) (pre : StoreWorldEntryPre)
    (harity : swArityOkB arity prog pre = true) : CalleeContract where
  fnHash := fnHash
  arity := arity
  precond := fun a0 a1 a2 a3 _mem r w => SWEntryPreSatRaw pre a0 a1 a2 a3 r w
  specRet := fun a0 a1 a2 a3 mem => (evalStoreWorldProg prog linkTable a0 a1 a2 a3 mem).1
  specMem := fun a0 a1 a2 a3 mem => (evalStoreWorldProg prog linkTable a0 a1 a2 a3 mem).2
  calleeStackBytes := swStaticStackBound prog linkTable
  calleeFuel := fun _ => 0
  arity_ok := by
    unfold swArityOkB at harity
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at harity
    rcases harity with ⟨⟨⟨_, hret⟩, hstmt⟩, hpre⟩
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 h3
    have hinit : ∀ s, (s < arity ∨ 4 ≤ s) → initSlotEnv a0 a1 a2 a3 s = initSlotEnv b0 b1 b2 b3 s := by
      intro s hs
      match s with
      | 0 => exact h0 (by omega)
      | 1 => exact h1 (by omega)
      | 2 => exact h2 (by omega)
      | 3 => exact h3 (by omega)
      | _ + 4 => rfl
    have heval := evalStoreWorldStmt_agree_on_args linkTable arity prog.body
      (initSlotEnv a0 a1 a2 a3) (initSlotEnv b0 b1 b2 b3) { mem := mem } hstmt hinit
    exact ⟨swPreUsesOnlyArgs_iff hpre h0 h1 h2 h3, heval.1 prog.retSlot hret, congrArg World.mem heval.2⟩
  entryPre := none
  readOnly := false
  calleeStepBound := fun a0 a1 a2 a3 mem => swInclusiveStepBoundRaw prog linkTable a0 a1 a2 a3 mem
  calleeStepBound_arity_ok := by
    unfold swArityOkB at harity
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at harity
    rcases harity with ⟨⟨⟨_, _⟩, hstmt⟩, _⟩
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem h0 h1 h2 h3
    have hinit : ∀ s, (s < arity ∨ 4 ≤ s) → initSlotEnv a0 a1 a2 a3 s = initSlotEnv b0 b1 b2 b3 s := by
      intro s hs
      match s with
      | 0 => exact h0 (by omega)
      | 1 => exact h1 (by omega)
      | 2 => exact h2 (by omega)
      | 3 => exact h3 (by omega)
      | _ + 4 => rfl
    simp only [swInclusiveStepBoundRaw]
    rw [evalSWStmtInclusiveStepBound_agree_on_args linkTable arity prog.body
      (initSlotEnv a0 a1 a2 a3) (initSlotEnv b0 b1 b2 b3) { mem := mem } hstmt hinit]

/-- Any lifted `StoreWorld` contract preserves memory outside `writable` whenever its own callees do! -/
theorem storeWorldToCalleeContract_frame_preserving
    (fnHash : String) (arity : Nat)
    (prog : StoreWorldProg) (callees : List LinkedCallee)
    (pre : StoreWorldEntryPre) (swPreMap : List (Nat × StoreWorldEntryPre))
    (harity : swArityOkB arity prog pre = true)
    (hsafe : checkStoreWorldSafeWithCallees prog (callees.map LinkedCallee.toLinkEntry) pre swPreMap = true)
    (hswPre : SWPreMapSound (callees.map LinkedCallee.toLinkEntry) swPreMap)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract) :
    CalleeFramePreserving
      (storeWorldToCalleeContract fnHash arity prog (callees.map LinkedCallee.toLinkEntry) pre harity) := by
  intro a0 a1 a2 a3 mem readable writable hpre
  have hps := checkStoreWorldSafeWithCallees_sound_raw prog (callees.map LinkedCallee.toLinkEntry) pre
    swPreMap hsafe hswPre a0 a1 a2 a3 mem readable writable hpre
  exact evalStoreWorldStmt_frame_preserved (callees.map LinkedCallee.toLinkEntry)
    (fun e he => by rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩; exact hframes lc hlc)
    prog.body readable writable (initSlotEnv a0 a1 a2 a3) { mem := mem } hps.2

private def swCallLinkPostToMemPost (st : CallLinkState) : MemAbiPostState :=
  { rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12, r13 := st.r13,
    r14 := st.r14, r15 := st.r15, rsp := st.rsp, retPc := st.retPc,
    flags := { zf := some st.flags.zf, sf := some st.flags.sf,
               of := some st.flags.of, cf := some st.flags.cf },
    mem := st.mem }

private def swDefaultCallHavoc : Nat → CallerSavedHavoc := fun _ =>
  { rcx := 0#64, rdx := 0#64, rsi := 0#64, rdi := 0#64,
    r8 := 0#64, r9 := 0#64, r10 := 0#64, r11 := 0#64,
    flags := { zf := false, sf := false, of := false, cf := false } }

private theorem stepSWNonCall_det {code : List UInt8} {s0 s1 s2 : CallLinkState}
    (h1 : StepStoreWorldNonCall code s0 s1)
    (h2 : StepStoreWorldNonCall code s0 s2) : s1 = s2 := by
  cases h1 with
  | pushRbx _ hd1 _ => cases h2 with | pushRbx _ hd2 _ => rfl | _ => simp_all
  | popRbx _ hd1 hs1 _ _ =>
    cases h2 with
    | popRbx _ hd2 hs2 _ _ => rw [hs1] at hs2; injection hs2 with hv hr; subst hv; subst hr; rfl
    | _ => simp_all
  | subRspImm32 _ hd1 _ =>
    cases h2 with
    | subRspImm32 _ hd2 _ => rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with h; subst h; rfl
    | _ => simp_all
  | addRspImm32 _ hd1 _ _ =>
    cases h2 with
    | addRspImm32 _ hd2 _ _ => rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with h; subst h; rfl
    | _ => simp_all
  | loadSlot _ hd1 _ =>
    cases h2 with
    | loadSlot _ hd2 _ =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with hr hd
      subst hr; subst hd; rfl
    | _ => simp_all
  | storeSlot _ hd1 _ =>
    cases h2 with
    | storeSlot _ hd2 _ =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with hr hd
      subst hr; subst hd; rfl
    | _ => simp_all
  | movabsRax _ hd1 =>
    cases h2 with
    | movabsRax _ hd2 => rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with h; subst h; rfl
    | _ => simp_all
  | addRaxRcx _ hd1 => cases h2 with | addRaxRcx _ hd2 => rfl | _ => simp_all
  | subRaxRcx _ hd1 => cases h2 with | subRaxRcx _ hd2 => rfl | _ => simp_all
  | imulRaxRcx _ hd1 => cases h2 with | imulRaxRcx _ hd2 => rfl | _ => simp_all
  | andRaxRcx _ hd1 => cases h2 with | andRaxRcx _ hd2 => rfl | _ => simp_all
  | orRaxRcx _ hd1 => cases h2 with | orRaxRcx _ hd2 => rfl | _ => simp_all
  | xorRaxRcx _ hd1 => cases h2 with | xorRaxRcx _ hd2 => rfl | _ => simp_all
  | shlRaxCl _ hd1 => cases h2 with | shlRaxCl _ hd2 => rfl | _ => simp_all
  | shrRaxCl _ hd1 => cases h2 with | shrRaxCl _ hd2 => rfl | _ => simp_all
  | cmpRaxRcx _ hd1 => cases h2 with | cmpRaxRcx _ hd2 => rfl | _ => simp_all
  | seteAl _ hd1 => cases h2 with | seteAl _ hd2 => rfl | _ => simp_all
  | setneAl _ hd1 => cases h2 with | setneAl _ hd2 => rfl | _ => simp_all
  | setbAl _ hd1 => cases h2 with | setbAl _ hd2 => rfl | _ => simp_all
  | setbeAl _ hd1 => cases h2 with | setbeAl _ hd2 => rfl | _ => simp_all
  | setlAl _ hd1 => cases h2 with | setlAl _ hd2 => rfl | _ => simp_all
  | setleAl _ hd1 => cases h2 with | setleAl _ hd2 => rfl | _ => simp_all
  | movzxRaxAl _ hd1 => cases h2 with | movzxRaxAl _ hd2 => rfl | _ => simp_all
  | loadMem _ hd1 _ =>
    cases h2 with
    | loadMem _ hd2 _ =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h1 h2n
      injection h1 with h1; injection h1 with hw; subst hw; subst h2n; rfl
    | _ => simp_all
  | storeMem _ hd1 _ =>
    cases h2 with
    | storeMem _ hd2 _ =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h1 h2n
      injection h1 with hw; subst hw; subst h2n; rfl
    | _ => simp_all
  | bswap16Ax _ hd1 => cases h2 with | bswap16Ax _ hd2 => rfl | _ => simp_all
  | bswap32Eax _ hd1 => cases h2 with | bswap32Eax _ hd2 => rfl | _ => simp_all
  | bswap64Rax _ hd1 => cases h2 with | bswap64Rax _ hd2 => rfl | _ => simp_all
  | testRaxRax _ hd1 => cases h2 with | testRaxRax _ hd2 => rfl | _ => simp_all
  | jeRel32 _ hd1 ht1 =>
    cases h2 with
    | jeRel32 _ hd2 ht2 =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with h; subst h
      split at ht1 <;> split at ht2 <;> simp_all <;> omega
    | _ => simp_all
  | jaeRel32 _ hd1 ht1 =>
    cases h2 with
    | jaeRel32 _ hd2 ht2 =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with h; subst h
      split at ht1 <;> split at ht2 <;> simp_all <;> omega
    | _ => simp_all
  | jmpRel32 _ hd1 ht1 =>
    cases h2 with
    | jmpRel32 _ hd2 ht2 =>
      rw [hd1] at hd2; injection hd2 with h; injection h with h; injection h with h; injection h with h; subst h
      have hnp : _ = _ := Int.ofNat.inj (ht1.symm.trans ht2)
      rw [hnp]
    | _ => simp_all
  | xorEaxEax _ hd1 => cases h2 with | xorEaxEax _ hd2 => rfl | _ => simp_all
  | incRax _ hd1 => cases h2 with | incRax _ hd2 => rfl | _ => simp_all
  | ret _ hd1 _ _ _ => cases h2 with | ret _ hd2 _ _ _ => rfl | _ => simp_all

private theorem stepSWNonCall_info {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) :
    s0.halted = false ∧
    ∃ ins n, decodeStoreWorldAt code s0.pc = some (ins, n) ∧ (∀ d, ins ≠ .base (.callRel32 d)) := by
  cases h with
  | pushRbx h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | popRbx h1 h2 _ _ _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | subRspImm32 h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | addRspImm32 h1 h2 _ _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | loadSlot h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | storeSlot h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | movabsRax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | addRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | subRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | imulRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | andRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | orRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | xorRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | shlRaxCl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | shrRaxCl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | cmpRaxRcx h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | seteAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | setneAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | setbAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | setbeAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | setlAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | setleAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | movzxRaxAl h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | loadMem h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | storeMem h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | bswap16Ax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | bswap32Eax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | bswap64Rax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | testRaxRax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | jeRel32 h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | jaeRel32 h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | jmpRel32 h1 h2 _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | xorEaxEax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | incRax h1 h2 => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩
  | ret h1 h2 _ _ _ => exact ⟨h1, _, _, h2, fun _ h => by cases h⟩

private theorem sw_linkedCallee_unique_target {callees : List LinkedCallee}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    {lc1 lc2 : LinkedCallee} (h1 : lc1 ∈ callees) (h2 : lc2 ∈ callees)
    (hoff : lc1.targetOff = lc2.targetOff) : lc1 = lc2 := by
  have haux : ∀ (cs : List LinkedCallee) (seen : List Nat),
      linkTargetsDistinctAux (cs.map LinkedCallee.toLinkEntry) seen = true →
      ∀ a ∈ cs, ∀ b ∈ cs, a.targetOff = b.targetOff → a = b := by
    intro cs
    induction cs with
    | nil => intro _ _ a ha; cases ha
    | cons c rest ih =>
      intro seen hwf' a ha b hb heq
      simp only [List.map_cons, linkTargetsDistinctAux, Bool.and_eq_true, Bool.not_eq_true'] at hwf'
      have hnot_rest : ∀ x ∈ rest, x.targetOff ≠ c.targetOff := by
        intro x hx heq'
        have hmem_map : x.toLinkEntry ∈ rest.map LinkedCallee.toLinkEntry := List.mem_map_of_mem hx
        have hmem_seen : c.targetOff ∈ c.toLinkEntry.targetOff :: seen := List.mem_cons_self ..
        have hrec : ∀ (es : List LinkEntry) (sn : List Nat),
            linkTargetsDistinctAux es sn = true →
            ∀ e ∈ es, ∀ y ∈ sn, e.targetOff ≠ y := by
          intro es
          induction es with
          | nil => intro _ _ e he; cases he
          | cons e0 es0 ihe =>
            intro sn hw0 e he y hy
            simp only [linkTargetsDistinctAux, Bool.and_eq_true, Bool.not_eq_true'] at hw0
            rcases List.mem_cons.mp he with rfl | he'
            · intro hyeq; subst hyeq
              have hc : sn.contains e.targetOff = true := List.contains_iff_mem.mpr hy
              rw [hc] at hw0; exact Bool.noConfusion hw0.1.2
            · exact ihe _ hw0.2 e he' y (List.mem_cons_of_mem _ hy)
        exact hrec _ _ hwf'.2 x.toLinkEntry hmem_map c.targetOff hmem_seen heq'
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd heq.symm (hnot_rest b hb')
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd heq (hnot_rest a ha')
        · exact ih _ hwf'.2 a ha' b hb' heq
  exact haux callees [] hwf lc1 h1 lc2 h2 hoff

/-- Deterministic concrete `StoreWorld` linked-binary step function charging **inclusive nested fuel**
(`1` for caller instructions, `1 + calleeFuel` for each `callRel32`). -/
noncomputable def stepSWLinkedConcreteDetInclusiveWithHavoc
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) : Option (Nat × CallLinkState) :=
  open Classical in
  if st.halted then none
  else
    match decodeStoreWorldAt linkedImage st.pc with
    | some (.base (.callRel32 disp), 5) =>
      if h : ∃ (targetOff : Nat) (lc : LinkedCallee),
          (st.pc + 5 : Int) + disp.toInt = (targetOff : Int) ∧
          lc ∈ callees ∧ lc.targetOff = targetOff ∧
          hasBytesAt linkedImage targetOff lc.calleeBytes ∧
          st.rsp.toNat % 16 = 0 ∧
          st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit ∧
          lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable then
        let h1 := Classical.choose_spec h
        let lc := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        have halign_c : cInit.rsp0.toNat % 16 = 8 := by
          have halign := h2.2.2.2.2.1
          have hsub : (st.rsp - 8#64).toNat = (2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub st.rsp 8#64
          have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
          simpa [cInit] using (by omega : ((2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64) % 16 = 8)
        let hr := hres lc h2.2.1 cInit st.writable halign_c h2.2.2.2.2.2.2
        let calleeFuel := Classical.choose hr
        let hr1 := Classical.choose_spec hr
        let cPost := Classical.choose (Classical.choose_spec hr1)
        let hv := havoc st.callCount
        some (1 + calleeFuel,
          { st with
            rax := cPost.rax, mem := cPost.mem,
            rbx := cPost.rbx, rbp := cPost.rbp,
            r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
            rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
            r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
            flags := hv.flags,
            maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
            pc := st.pc + 5,
            callCount := st.callCount + 1 })
      else none
    | _ =>
      if h : ∃ st', StepStoreWorldNonCall linkedImage st st' then
        some (1, Classical.choose h)
      else none

/-- Fuel-decrementing concrete `StoreWorld` linked-binary runner deducting `1 + calleeFuel` on every
nested call! -/
noncomputable def runSWLinkedConcreteDetInclusiveState
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (havoc : Nat → CallerSavedHavoc) : Nat → CallLinkState → Option CallLinkState
  | fuel, st =>
    if st.halted then some st
    else
      match stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
      | some (cost, st') =>
        if _hcost : 0 < cost ∧ cost ≤ fuel then
          runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc (fuel - cost) st'
        else none
      | none => none
termination_by fuel => fuel
decreasing_by omega

/-- Concrete inclusive executor for a lifted mutable `StoreWorld` callee. -/
noncomputable def execSWLinkedCalleeInclusiveFn
    (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  Option.map swCallLinkPostToMemPost
    (runSWLinkedConcreteDetInclusiveState bytes callees hres swDefaultCallHavoc fuel
      (initCallLinkState init writable stackLimit init.mem0))

/-- Execution-derived peak stack observer for a lifted mutable `StoreWorld` callee
(reads `post.maxStackUsed` directly from execution — zero unconstrained existentials!). -/
noncomputable def peakStackSWLinkedCalleeInclusiveFn
    (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  Option.map CallLinkState.maxStackUsed
    (runSWLinkedConcreteDetInclusiveState bytes callees hres swDefaultCallHavoc fuel
      (initCallLinkState init writable stackLimit init.mem0))

private theorem stepSW_lift_to_concreteDetInclusiveWithHavoc
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hstep : StepStoreWorld callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    ∃ cost,
      0 < cost ∧
      cost ≤ stepSWCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 ∧
      s0.halted = false ∧
      stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc s0 = some (cost, s1) := by
  open Classical in
  rcases hlayout with ⟨hcaller_lt, ⟨tail, rfl⟩, hcallees_bytes⟩
  cases hstep with
  | nonCall hnc =>
    rcases stepSWNonCall_info hnc with ⟨hrun, ins, n, hdec0, hnot⟩
    have hdec := decodeStoreWorldAt_append_right (tail := tail) hdec0
    have hnc' := stepStoreWorldNonCall_append_right (tail := tail) hnc
    have hcost1 : stepSWCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 = 1 := by
      unfold stepSWCost; rw [hdec0]
      cases ins with
      | base bi =>
        cases bi with
        | callRel32 d => exact absurd rfl (hnot d)
        | _ => rfl
      | _ => rfl
    refine ⟨1, by omega, by rw [hcost1]; exact Nat.le_refl 1, hrun, ?_⟩
    unfold stepSWLinkedConcreteDetInclusiveWithHavoc
    rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    have hex : ∃ st', StepStoreWorldNonCall (callerBytes ++ tail) s0 st' := ⟨s1, hnc'⟩
    have hch : Classical.choose hex = s1 := stepSWNonCall_det (Classical.choose_spec hex) hnc'
    cases ins with
    | base bi =>
      cases bi with
      | callRel32 d => exact absurd rfl (hnot d)
      | _ => simp only [dite_eq_left_of_eq_true (eq_true hex), hch]
    | _ => simp only [dite_eq_left_of_eq_true (eq_true hex), hch]
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hdec' := decodeStoreWorldAt_append_right (tail := tail) hdec
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeStoreWorldAt, hnil, decodeStoreWorldBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have htarget_lt : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        have hlt_e : e.targetOff < 2 ^ 31 := by
          have hmem_idx : ∃ idx : Nat, (callees.map LinkedCallee.toLinkEntry)[idx]? = some e := by
            rcases List.getElem_of_mem hmem_e with ⟨idx, hlt, heq⟩
            exact ⟨idx, by rw [List.getElem?_eq_getElem hlt, heq]⟩
          rcases hmem_idx with ⟨idx, hget⟩
          exact (linkTableWellFormed_entry hwf hget).1
        have hnat : lc.targetOff = targetOff := by
          have heq : BitVec.ofNat 64 e.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          rw [← hlc_eq] at this; exact this
        rw [← hlc_eq] at hc
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hmem_lc, hoff_eq, hc_eq⟩
    subst hc_eq
    have hbytes : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hoff_eq]; exact hcallees_bytes lc hmem_lc
    have hex : ∃ (targetOff' : Nat) (lc' : LinkedCallee),
        (s0.pc + 5 : Int) + disp.toInt = (targetOff' : Int) ∧
        lc' ∈ callees ∧ lc'.targetOff = targetOff' ∧
        hasBytesAt (callerBytes ++ tail) targetOff' lc'.calleeBytes ∧
        s0.rsp.toNat % 16 = 0 ∧
        s0.stackDepth + 8 + lc'.contract.calleeStackBytes ≤ s0.stackLimit ∧
        lc'.contract.precond s0.rdi s0.rsi s0.rdx s0.rcx s0.mem s0.readable s0.writable :=
      ⟨targetOff, lc, htarget, hmem_lc, hoff_eq, hbytes, halign, hlim, hpre⟩
    have ht_eq : Classical.choose hex = targetOff :=
      Int.ofNat.inj ((Classical.choose_spec (Classical.choose_spec hex)).1.symm.trans htarget)
    have hlc_eq : Classical.choose (Classical.choose_spec hex) = lc :=
      sw_linkedCallee_unique_target hwf (Classical.choose_spec (Classical.choose_spec hex)).2.1 hmem_lc
        ((Classical.choose_spec (Classical.choose_spec hex)).2.2.1.trans (ht_eq.trans hoff_eq.symm))
    let lc' := Classical.choose (Classical.choose_spec hex)
    let h2 := Classical.choose_spec (Classical.choose_spec hex)
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    let hr := hres lc' h2.2.1 cInit s0.writable halign_c h2.2.2.2.2.2.2
    let calleeFuel := Classical.choose hr
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hr))
    rcases hspec with ⟨hfuel_le, _, _, _, hrax', hmem', hrbx', hrbp', hr12', hr13', hr14', hr15', _, _⟩
    have hmem_fn : (Classical.choose (Classical.choose_spec (Classical.choose_spec hr))).mem =
        lc'.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := funext hmem'
    have hlc_c : lc'.contract = lc.contract := congrArg LinkedCallee.contract hlc_eq
    have hcost_eq : stepSWCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 =
        1 + lc.contract.calleeStepBound s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := by
      unfold stepSWCost; rw [hdec]
      have hnonneg : ¬ ((s0.pc + 5 : Int) + disp.toInt < 0) := by omega
      have htoNat : ((s0.pc + 5 : Int) + disp.toInt).toNat = targetOff := by rw [htarget]; rfl
      simp only [hnonneg, ↓reduceIte, htoNat, hlink]
    refine ⟨1 + calleeFuel, by omega, ?_, hrun, ?_⟩
    · rw [hcost_eq, ← hlc_c]
      exact Nat.add_le_add_left hfuel_le 1
    · unfold stepSWLinkedConcreteDetInclusiveWithHavoc
      rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec', dite_eq_left_of_eq_true (eq_true hex)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [hrax', hmem_fn, hrbx', hrbp', hr12', hr13', hr14', hr15']
      simp only [cInit, hlc_c, hlc_eq]

private theorem execSW_lift_to_runConcreteDetInclusiveState
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    {havoc : Nat → CallerSavedHavoc} {n total : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecStoreWorldCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n total s0 s1)
    (hhalt : s1.halted = true) :
    ∃ actualTotal,
      actualTotal ≤ total ∧
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc actualTotal s0 = some s1 := by
  induction hex with
  | zero st =>
    refine ⟨0, Nat.le_refl 0, ?_⟩
    rw [runSWLinkedConcreteDetInclusiveState]; simp [hhalt]
  | step hs _ ih =>
    rcases stepSW_lift_to_concreteDetInclusiveWithHavoc hres hlayout hwf hs with
      ⟨cost, hcost_pos, hcost_le, hrun, hdet⟩
    rcases ih hhalt with ⟨remTotal, hrem_le, hrunRem⟩
    refine ⟨cost + remTotal, Nat.add_le_add hcost_le hrem_le, ?_⟩
    rw [runSWLinkedConcreteDetInclusiveState]
    simp only [hrun, Bool.false_eq_true, ↓reduceIte, hdet]
    have hcond : 0 < cost ∧ cost ≤ cost + remTotal := ⟨hcost_pos, Nat.le_add_right cost remTotal⟩
    simp only [dite_eq_left_of_eq_true (eq_true hcond), Nat.add_sub_cancel_left]
    exact hrunRem

/-- Core truly-inclusive `CalleeResourceSound` witness for any lifted mutable `StoreWorld` program. -/
theorem store_world_to_callee_inclusive_resource_sound_core
    (fnHash : String) (arity : Nat)
    (prog : StoreWorldProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : StoreWorldEntryPre) (swPreMap : List (Nat × StoreWorldEntryPre))
    (harity : swArityOkB arity prog pre = true)
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkStoreWorldSafeWithCallees prog (callees.map LinkedCallee.toLinkEntry) pre swPreMap = true)
    (hswPre : SWPreMapSound (callees.map LinkedCallee.toLinkEntry) swPreMap)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let contract := storeWorldToCalleeContract fnHash arity prog linkTable pre harity
    let stackLim := swStaticStackBound prog linkTable
    CalleeResourceSound (execSWLinkedCalleeInclusiveFn callees hres stackLim)
      (peakStackSWLinkedCalleeInclusiveFn callees hres stackLim)
      linkedImageChunks.flatten contract := by
  intro linkTable contract stackLim init writable halign hpre
  rcases validateStoreWorldLinked_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateStoreWorldProg_inclusive_sound prog linkTable callerChunks hsc
  have hps := checkStoreWorldSafeWithCallees_sound prog linkTable pre swPreMap hsafe hswPre init writable hpre
  rcases hcaller init writable stackLim init.mem0 swDefaultCallHavoc halign (Nat.le_refl _) hps with
    ⟨_, absTotal, post, hex, _, htot_le, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rcases execSW_lift_to_runConcreteDetInclusiveState hres hlayout hwf hex hhalt with
    ⟨actualTotal, hact_le, hstate⟩
  have hrun : execSWLinkedCalleeInclusiveFn callees hres stackLim linkedImageChunks.flatten writable actualTotal init =
      some (swCallLinkPostToMemPost post) := by
    unfold execSWLinkedCalleeInclusiveFn
    rw [hstate]; rfl
  have hpeak : peakStackSWLinkedCalleeInclusiveFn callees hres stackLim linkedImageChunks.flatten writable actualTotal init =
      some post.maxStackUsed := by
    unfold peakStackSWLinkedCalleeInclusiveFn
    rw [hstate]; rfl
  exact ⟨actualTotal, post.maxStackUsed, swCallLinkPostToMemPost post,
    Nat.le_trans hact_le htot_le, hmax, hrun, hpeak,
    hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-- **Mutable `StoreWorld` Callee Lifting (`store_world_to_callee_contract`)**:
Lifts any verified `StoreWorldProg` (`validateStoreWorldLinked` + `checkStoreWorldSafeWithCallees` +
`checkSWEntryPreSat`) into a first-class reusable `StoreWorldCallee` whose `linked : LinkedCallee`
strictly accounts for ALL nested callee/grandchild/leaf fuel and execution-derived peak stack,
without unfolding its instruction trace at call sites! -/
noncomputable def store_world_to_callee_contract
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : StoreWorldProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : StoreWorldEntryPre) (swPreMap : List (Nat × StoreWorldEntryPre))
    (harity : swArityOkB arity prog pre = true)
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkStoreWorldSafeWithCallees prog (callees.map LinkedCallee.toLinkEntry) pre swPreMap = true)
    (hswPre : SWPreMapSound (callees.map LinkedCallee.toLinkEntry) swPreMap)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hnonvac : checkSWEntryPreSat pre = true)
    (hstackBound : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) < 2 ^ 20) : StoreWorldCallee :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  let contract := storeWorldToCalleeContract fnHash arity prog linkTable pre harity
  let stackLim := swStaticStackBound prog linkTable
  { linked :=
      { targetOff := targetOff,
        contract := contract,
        calleeBytes := linkedImageChunks.flatten,
        execFn := execSWLinkedCalleeInclusiveFn callees hres stackLim,
        peakStackFn := peakStackSWLinkedCalleeInclusiveFn callees hres stackLim,
        sound := by
          intro init writable halign hpre
          rcases store_world_to_callee_inclusive_resource_sound_core fnHash arity prog callees callerChunks
            linkedImageChunks pre swPreMap harity hval hsafe hswPre hres init writable halign hpre with
            ⟨fuel, _, post, _, _, hex, _, rest⟩
          exact ⟨fuel, post, hex, rest⟩ },
    swEntryPre := pre,
    pre_sound := fun _ _ _ _ _ _ _ h => h,
    frame_sound := storeWorldToCalleeContract_frame_preserving fnHash arity prog callees pre swPreMap
      harity hsafe hswPre hframes,
    res_sound := store_world_to_callee_inclusive_resource_sound_core fnHash arity prog callees callerChunks
      linkedImageChunks pre swPreMap harity hval hsafe hswPre hres,
    nonvacuous := checkSWEntryPreSat_sound_full pre stackLim (Nat.le_of_lt (Nat.lt_trans hstackBound (by decide))) hnonvac }

/-- **Depth-Composing Mutable `StoreWorld` Inclusive Resource Soundness (`store_world_to_callee_resource_sound`)**:
Combines BOTH:
1. Non-vacuous `CalleeResourceSound swc.linked.execFn swc.linked.peakStackFn swc.linked.calleeBytes swc.linked.contract`, AND
2. Full `ExecStoreWorldLinkedWithRes` inclusive-step soundness universally over arbitrary
   `(stackMem0 : Mem)` and `(havoc : Nat → CallerSavedHavoc)`! -/
theorem store_world_to_callee_resource_sound
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : StoreWorldProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : StoreWorldEntryPre) (swPreMap : List (Nat × StoreWorldEntryPre))
    (harity : swArityOkB arity prog pre = true)
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkStoreWorldSafeWithCallees prog (callees.map LinkedCallee.toLinkEntry) pre swPreMap = true)
    (hswPre : SWPreMapSound (callees.map LinkedCallee.toLinkEntry) swPreMap)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hnonvac : checkSWEntryPreSat pre = true)
    (hstackBound : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let swc := store_world_to_callee_contract fnHash arity targetOff prog callees
      callerChunks linkedImageChunks pre swPreMap harity hval hsafe hswPre hframes hres hnonvac hstackBound
    CalleeResourceSound swc.linked.execFn swc.linked.peakStackFn swc.linked.calleeBytes swc.linked.contract ∧
    (∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 →
      StackMemDisjoint init.rsp0 swc.linked.contract.calleeStackBytes init.readable writable →
      swc.linked.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (post : CallLinkState),
        ExecStoreWorldLinkedWithRes swc.linked.calleeBytes callees havoc steps totalSteps
          (initCallLinkState init writable swc.linked.contract.calleeStackBytes stackMem0) post ∧
        steps ≤ swStepBound prog (callees.map LinkedCallee.toLinkEntry) init ∧
        totalSteps ≤ swc.linked.contract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        post.halted = true ∧
        post.rax = swc.linked.contract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        (∀ addr : BitVec 64, post.mem addr = swc.linked.contract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ swc.linked.contract.calleeStackBytes) := by
  refine ⟨store_world_to_callee_inclusive_resource_sound_core fnHash arity prog callees callerChunks
    linkedImageChunks pre swPreMap harity hval hsafe hswPre hres, ?_⟩
  intro init writable stackMem0 halign hdisj hpre havoc
  have hps := checkStoreWorldSafeWithCallees_sound prog (callees.map LinkedCallee.toLinkEntry) pre
    swPreMap hsafe hswPre init writable hpre
  exact validateStoreWorldLinked_inclusive_sound prog callees callerChunks linkedImageChunks
    hval hframes hres init writable (swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry))
    stackMem0 halign (Nat.le_refl _) hdisj hps havoc

/-! ### Concrete 2-Layer Compositional `StoreWorld` Chaining Demo & Negative Controls -/

/-- Layer-1 mutable `StoreWorld` callee (`innerBumpStoreProg`):
Reads `u64` at `[a0 + 0..8)`, adds `a1`, stores the updated `u64` back to `[a0 + 0..8)`,
and returns the new value! -/
def innerBumpStoreHash : String := "nssa2c_inner_bump_store_v1"

def innerBumpStoreProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 6
  body := seqSWStmts [
    .setConst 4 0#64,
    .load .ram .u64 5 0 4,
    .binOp .add 6 5 1,
    .store .ram .u64 0 4 6
  ]

def innerBumpStoreEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 8)]
  hasWorldToken := true

def innerBumpStoreChunks : List (List UInt8) :=
  emitSWProgChunks innerBumpStoreProg []

theorem innerBumpStore_arity_ok :
    swArityOkB 2 innerBumpStoreProg innerBumpStoreEntryPre = true := rfl

theorem innerBumpStore_validated :
    validateStoreWorldLinked innerBumpStoreProg [] innerBumpStoreChunks innerBumpStoreChunks = true := rfl

theorem innerBumpStore_safe :
    checkStoreWorldSafeWithCallees innerBumpStoreProg [] innerBumpStoreEntryPre [] = true := rfl

theorem innerBumpStore_nonvacuous :
    checkSWEntryPreSat innerBumpStoreEntryPre = true := rfl

/-- Lifted Layer-1 mutable `StoreWorldCallee` via `store_world_to_callee_contract`! -/
noncomputable def innerBumpStoreCallee (targetOff : Nat) : StoreWorldCallee :=
  store_world_to_callee_contract innerBumpStoreHash 2 targetOff
    innerBumpStoreProg [] innerBumpStoreChunks innerBumpStoreChunks
    innerBumpStoreEntryPre []
    innerBumpStore_arity_ok innerBumpStore_validated innerBumpStore_safe
    (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h)
    innerBumpStore_nonvacuous (by decide)

/-- Layer-2 outer `StoreWorld` caller (`outerChainStoreProg`):
Takes writable 16-byte buffer `a0` and delta `a1`.
Calls separately certified mutable `innerBumpStoreCallee` TWICE via `.callSW` —
first on `[a0 + 0..8)` and then on `[a0 + 8..16)` — returning the sum of both updated counters! -/
def outerChainStoreProg : StoreWorldProg where
  numSlots := 10
  frameBytes := 80
  retSlot := 8
  body := seqSWStmts [
    .callSW 4 0 innerBumpStoreHash [0, 1],
    .setConst 5 8#64,
    .binOp .add 6 0 5,
    .callSW 7 0 innerBumpStoreHash [6, 1],
    .binOp .add 8 4 7
  ]

def outerChainStoreEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 16)]
  hasWorldToken := true

def outerChainCalleeOff : Nat := align16 (swProgByteLen outerChainStoreProg)

noncomputable def outerChainCallees : List LinkedCallee :=
  [(innerBumpStoreCallee outerChainCalleeOff).linked]

def outerChainSWPreMap : List (Nat × StoreWorldEntryPre) :=
  [(0, innerBumpStoreEntryPre)]

noncomputable def outerChainCallerChunks : List (List UInt8) :=
  emitSWProgChunks outerChainStoreProg (outerChainCallees.map LinkedCallee.toLinkEntry)

noncomputable def outerChainLinkedImageChunks : List (List UInt8) :=
  emitSWLinkedProgChunks outerChainStoreProg outerChainCallees

theorem outerChainStore_validated :
    validateStoreWorldLinked outerChainStoreProg outerChainCallees
      outerChainCallerChunks outerChainLinkedImageChunks = true := rfl

theorem outerChainStore_safe :
    checkStoreWorldSafeWithCallees outerChainStoreProg
      (outerChainCallees.map LinkedCallee.toLinkEntry)
      outerChainStoreEntryPre outerChainSWPreMap = true := rfl

theorem outerChainStore_swPreMap_sound :
    SWPreMapSound (outerChainCallees.map LinkedCallee.toLinkEntry) outerChainSWPreMap :=
  SWPreMapSound.cons (idx := 0) (cpre := innerBumpStoreEntryPre)
    (e := (innerBumpStoreCallee outerChainCalleeOff).linked.toLinkEntry)
    rfl (innerBumpStoreCallee outerChainCalleeOff).pre_sound
    (SWPreMapSound.nil _)

/-- **Concrete 2-Layer Compositional `StoreWorld` Certification Theorem (`outerChainStore_inclusive_pcc_sound`)**:
Certifies `outerChainStoreProg` calling lifted mutable `innerBumpStoreCallee` twice via `.callSW`
WITHOUT unfolding `innerBumpStoreProg`'s instruction trace, under arbitrary `(stackMem0 : Mem)` and
adversarial `havoc`, with truly-inclusive nested stack (`88 + 8 + 72 = 168 B`) and step bounds! -/
theorem outerChainStore_inclusive_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound outerChainStoreProg (outerChainCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat outerChainStoreEntryPre init writable) :
    let linkTable := outerChainCallees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg outerChainStoreProg linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes outerChainLinkedImageChunks.flatten outerChainCallees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound outerChainStoreProg linkTable init ∧
      totalSteps ≤ swInclusiveStepBound outerChainStoreProg linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound outerChainStoreProg linkTable := by
  have hsafe := checkStoreWorldSafeWithCallees_sound outerChainStoreProg
    (outerChainCallees.map LinkedCallee.toLinkEntry) outerChainStoreEntryPre outerChainSWPreMap
    outerChainStore_safe outerChainStore_swPreMap_sound init writable hpre
  have hframes : ∀ lc ∈ outerChainCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [outerChainCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc
    exact (innerBumpStoreCallee outerChainCalleeOff).frame_sound
  have hres : ∀ lc ∈ outerChainCallees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
    intro lc hlc
    simp only [outerChainCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc
    exact (innerBumpStoreCallee outerChainCalleeOff).res_sound
  exact validateStoreWorldLinked_inclusive_sound outerChainStoreProg outerChainCallees
    outerChainCallerChunks outerChainLinkedImageChunks
    outerChainStore_validated hframes hres init writable stackLimit stackMem0 halign hstack hdisj hsafe

/-- Negative Control 13 (`neg_callSW_writable_escape_rejected`):
Outer caller only has a 4-byte writable buffer `[(0, 4)]` while lifted mutable callee requires
`[(0, 8)]` — REJECTED fail-closed (`false := rfl`)! -/
theorem neg_callSW_writable_escape_rejected :
    checkStoreWorldSafeWithCallees outerChainStoreProg
      (outerChainCallees.map LinkedCallee.toLinkEntry)
      { writableConst := [(0, 4)], hasWorldToken := true }
      outerChainSWPreMap = false := rfl

/-- Negative Control 14 (`neg_callSW_uninit_arg_rejected`):
Outer caller passes uninitialized local slot 5 to `.callSW` — REJECTED fail-closed by definite
assignment (`false := rfl`)! -/
def negCallSWUninitArgProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 4
  body := .callSW 4 0 innerBumpStoreHash [0, 5]

theorem neg_callSW_uninit_arg_rejected :
    checkStoreWorldSafeWithCallees negCallSWUninitArgProg
      (outerChainCallees.map LinkedCallee.toLinkEntry)
      outerChainStoreEntryPre outerChainSWPreMap = false := rfl

/-- Negative Control 15 (`neg_callSW_no_world_token_rejected`):
Outer caller without a live linear `World` token (`hasWorldToken := false`) calling a mutable
`StoreWorldCallee` via `.callSW` — REJECTED fail-closed (`false := rfl`)! -/
theorem neg_callSW_no_world_token_rejected :
    checkStoreWorldSafeWithCallees outerChainStoreProg
      (outerChainCallees.map LinkedCallee.toLinkEntry)
      { writableConst := [(0, 16)], hasWorldToken := false }
      outerChainSWPreMap = false := rfl

/-- Negative Control 16 (`neg_callSW_readonly_input_as_writable_rejected`, Astra R7 Gate #2):
Outer caller passes a read-only input buffer (`readableConst := [(0, 16)]`, `writableConst := []`)
to a mutable `StoreWorldCallee` requiring `writableConst := [(0, 8)]` — REJECTED fail-closed (`false := rfl`)! -/
theorem neg_callSW_readonly_input_as_writable_rejected :
    checkStoreWorldSafeWithCallees outerChainStoreProg
      (outerChainCallees.map LinkedCallee.toLinkEntry)
      { readableConst := [(0, 16)], writableConst := [], hasWorldToken := true }
      outerChainSWPreMap = false := rfl

/-- Negative Control 17 (`neg_writable_aliases_retword_disjoint_rejected`, Astra R7 Gate #2):
Any mutable callee writable extent overlapping the caller's 8-byte return word `[rsp0, rsp0 + 8)`
violates `StackMemDisjoint` — proved impossible! -/
theorem neg_writable_aliases_retword_disjoint_rejected
    (rsp0 : BitVec 64) (stackLimit : Nat) (readable : List MemRange)
    (hdisj : StackMemDisjoint rsp0 stackLimit readable [(rsp0, 8#64)]) : False := by
  have hne := stackMem_writable_unified_disjoint hdisj (addr := rsp0) (w := 8) (by decide)
    (by simp [inAnyRangeSpanB, inRangeSpanB])
    0 (by decide) stackLimit (by omega)
  have hlo : (stackRange rsp0 stackLimit).1 + BitVec.ofNat 64 stackLimit = rsp0 := by
    simp only [stackRange]
    rw [BitVec.sub_add_cancel]
  rw [BitVec.add_zero, hlo] at hne
  exact hne rfl

end X86_64StoreWorldSem
