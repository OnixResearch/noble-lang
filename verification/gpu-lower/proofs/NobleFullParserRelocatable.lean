/-
  NobleFullParserRelocatable.lean
  ===============================
  Track 4 (`[P2-26a]`): Relocatable / Pointer-and-Register-Universal ABI Wrapper
  Soundness for Position-Independent (PIC) Native x86-64 Parsers.

  Generalizes the fixed canonical ABI harness (`rdi = 0x10000`, `rsi = 0x20000`,
  `rsp0 = 0x80008`, `retAddr = 0x90000`, fixed initial registers/flags, `0xAA` canary fill)
  to **ALL valid disjoint `(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)`**!

  Core Deliverables:
  1. Relocatable System V AMD64 ABI layout (`RelocatableLayout`) and pairwise-disjoint
     non-wrapping memory precondition (`ValidRelocatablePre`), built directly on
     `NobleBaseDefs` (`Mem`, `MemRange`, `memFramePreserved`, `readU8`, `readU64`, `writeU64`).
  2. Position-independent x86-64 parser execution machine (`PicInst`, `PicMachineState`,
     `execPicParserRelocated`) with explicit System V prologue/epilogue, stack spill frame,
     bounds-checked input loads, 4-word output stores, and definite-assignment tracking
     (`InitTracker`, `execPicTracked`).
  3. Main Relocation & Universal ABI Wrapper Theorems:
     - **`pic_parser_relocation_sound`**: for ANY PIC parser program `prog`, ANY `op`,
       ANY `input`, and ANY two valid disjoint layouts `layoutA` and `layoutB`, if tracked
       execution terminates cleanly on `layoutA`, then `execPicParserRelocated` terminates
       identically on `layoutB` with:
       - identical `RAX` return code,
       - identical written output words (`readU64` across all written output slots),
       - full System V callee-saved restoration (`rbx, rbp, r12, r13, r14, r15`),
       - exact `retPc = layoutB.retAddr`, `rsp = layoutB.rsp0 + 8`, `stackDepth = 0`,
         `peakStack ≤ stackBound`, and
       - strict `memFramePreserved layoutB.mem0 sB.mem [outRange, stackRange]` over
         arbitrary initial memory fill `layoutB.mem0`!
     - **`pic_parser_universal_abi_wrapper_sound`**: lifts any canonical fixed-harness
       (`0x10000`/`0x20000`/`0x80008`/`0x90000`/`0xAA`) proof to ALL valid disjoint layouts!
  4. Constructive Non-Vacuity & Negative Control:
     - **`pic_parser_relocatable_two_layouts_nonvacuous`**: concrete PIC protocol header
       parser verified at TWO completely distinct non-overlapping address layouts (low
       canonical `0x10000`/`0x20000`/`0x80008`/`0xAA` AND high relocated `0x7fff10000000`/
       `0x7fff20000000`/`0x7fff80000008`/`0x55` with distinct `initRegs`, `initFlags`,
       and `retAddr`)!
     - **`neg_overlapping_out_in_breaks_isolation`**: proves that violating `out ⊥ in`
       disjointness (`outPtr = inPtr`) allows an output write to corrupt input bytes.

  Honest Scope & Boundary Note (`[R2-P1-7]`):
  - This module proves relocatable ABI soundness AND a concrete byte-level x86-64 PIC
    encode/decode/relocation bridge (`Section 6`: `encodePicProg` / `decodePicProg` with
    true RIP-relative `rel32` displacements, ModRM/SIB/disp32 addressing, and
    `pic_x86_bytes_relocation_bridge`) for x86-64 parser binaries in the `PicInst` subset.
  - The full shipped HTTP/1.1 (`352 B` stack) and DNS (`160 B` stack) binary proofs in
    `NobleFullParserExecution` / `NobleFullParserUniversal` are certified separately under
    the fixed canonical harness (`0x10000`/`0x20000`/`0x80008`/`0x90000`); lifting those
    larger shipped binaries through `pic_x86_bytes_relocation_bridge` requires decoding them
    into `PicInst` (or an expanded PIC decoder), which is explicitly outside this module.

  Verification Discipline:
  - Imports ONLY `NobleBaseDefs` (zero duplicate core type names — `lean-core-uniqueness` clean!).
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`,
    ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
-/

import NobleBaseDefs

set_option autoImplicit false

namespace NobleFullParserRelocatable

open NobleBaseDefs (
  Mem MemRange inRange inRangeB memFramePreserved readU8 readU64 writeU8 writeU8Bv writeU64)

/-! ============================================================================
    SECTION 1: Relocatable ABI Layout, Disjointness & Low-Level Memory Lemmas
    ============================================================================ -/

/-- Architectural x86-64 registers (module-local name for `lean-core-uniqueness`). -/
inductive PicReg where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Architectural condition flags (module-local name for `lean-core-uniqueness`). -/
structure PicFlags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Register file mapping `PicReg → BitVec 64`. -/
abbrev PicRegFile := PicReg → BitVec 64

/-- Single-register update. -/
def updPicReg (rf : PicRegFile) (r : PicReg) (v : BitVec 64) : PicRegFile :=
  fun q => if q == r then v else rf q

/-- Whether register `r` is one of the 6 System V AMD64 callee-saved registers. -/
def isCalleeSavedReg : PicReg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Whether register `r` is an ordinary scalar register (never one of the 4 ABI base/stack
pointers `rdi`, `rsi`, `rbp`, `rsp`). -/
def isScalarPicReg : PicReg → Bool
  | .rdi | .rsi | .rbp | .rsp => false
  | _ => true

/-- Arbitrary relocatable System V AMD64 caller ABI layout:
quantifies over arbitrary `(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)`. -/
structure RelocatableLayout where
  outPtr    : BitVec 64
  inPtr     : BitVec 64
  rsp0      : BitVec 64
  retAddr   : BitVec 64
  initRegs  : PicRegFile
  initFlags : PicFlags
  mem0      : Mem

/-- Output buffer byte range `[outPtr, outPtr + 32)` (4 × 64-bit parser output words). -/
def outRangeOf (lay : RelocatableLayout) : MemRange :=
  (lay.outPtr, 32#64)

/-- Input buffer byte range `[inPtr, inPtr + inLen)`. -/
def inRangeOf (lay : RelocatableLayout) (inLen : Nat) : MemRange :=
  (lay.inPtr, BitVec.ofNat 64 inLen)

/-- Caller stack frame byte range `[rsp0 - stackBound, rsp0 + 8)` (including return-address slot). -/
def stackRangeOf (lay : RelocatableLayout) (stackBound : Nat) : MemRange :=
  (lay.rsp0 - BitVec.ofNat 64 stackBound, BitVec.ofNat 64 (stackBound + 8))

/-- Writable regions authorized by the relocatable ABI: output buffer + stack frame. -/
def writableRangesOf (lay : RelocatableLayout) (stackBound : Nat) : List MemRange :=
  [outRangeOf lay, stackRangeOf lay stackBound]

/-- Valid disjoint relocatable memory precondition over arbitrary
`(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)`. -/
structure ValidRelocatablePre
    (lay : RelocatableLayout) (inLen stackBound : Nat) (input : List UInt8) : Prop where
  inLenEq       : input.length = inLen
  inLenBound    : inLen < 2 ^ 60
  stackMin      : 48 ≤ stackBound
  stackMax      : stackBound < 2 ^ 32
  stackAligned  : stackBound % 8 = 0
  outNoWrap     : lay.outPtr.toNat + 32 ≤ 2 ^ 64
  inNoWrap      : lay.inPtr.toNat + inLen ≤ 2 ^ 64
  rspMin        : stackBound ≤ lay.rsp0.toNat
  rspMax        : lay.rsp0.toNat + 8 ≤ 2 ^ 64
  outInDisj     : lay.outPtr.toNat + 32 ≤ lay.inPtr.toNat ∨ lay.inPtr.toNat + inLen ≤ lay.outPtr.toNat
  outStackDisj  : lay.outPtr.toNat + 32 ≤ lay.rsp0.toNat - stackBound ∨ lay.rsp0.toNat + 8 ≤ lay.outPtr.toNat
  inStackDisj   : lay.inPtr.toNat + inLen ≤ lay.rsp0.toNat - stackBound ∨ lay.rsp0.toNat + 8 ≤ lay.inPtr.toNat
  inputResident : ∀ i : Nat, i < inLen → lay.mem0 (lay.inPtr + BitVec.ofNat 64 i) = input.getD i 0
  retAddrStored : readU64 lay.mem0 lay.rsp0 = lay.retAddr

/-! ### Low-Level Byte Memory & BitVec Helpers -/

private theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have h1 : 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + (a.toNat - b.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem writeU8Bv_eq (m : Mem) (addr : BitVec 64) (v : BitVec 8) :
    writeU8Bv m addr v addr = UInt8.ofBitVec v := by
  simp [writeU8Bv, writeU8]

private theorem writeU8Bv_ne (m : Mem) {a1 a2 : BitVec 64} (v : BitVec 8) (hne : a1 ≠ a2) :
    writeU8Bv m a2 v a1 = m a1 := by
  simp [writeU8Bv, writeU8, beq_eq_false_iff_ne.mpr hne]

private theorem writeU64_outside (m : Mem) (base : BitVec 64) (v : BitVec 64) (a : BitVec 64)
    (h0 : a ≠ base) (h1 : a ≠ base + 1#64) (h2 : a ≠ base + 2#64) (h3 : a ≠ base + 3#64)
    (h4 : a ≠ base + 4#64) (h5 : a ≠ base + 5#64) (h6 : a ≠ base + 6#64) (h7 : a ≠ base + 7#64) :
    writeU64 m base v a = m a := by
  unfold writeU64
  rw [writeU8Bv_ne _ _ h7, writeU8Bv_ne _ _ h6, writeU8Bv_ne _ _ h5, writeU8Bv_ne _ _ h4,
      writeU8Bv_ne _ _ h3, writeU8Bv_ne _ _ h2, writeU8Bv_ne _ _ h1, writeU8Bv_ne _ _ h0]

private theorem writeU64_outside_nat (m : Mem) (base : BitVec 64) (v : BitVec 64) (a : BitVec 64)
    (hNoWrap : base.toNat + 8 ≤ 2 ^ 64)
    (hout : a.toNat < base.toNat ∨ base.toNat + 8 ≤ a.toNat) :
    writeU64 m base v a = m a := by
  have hne : ∀ k : Nat, k < 8 → a ≠ base + BitVec.ofNat 64 k := by
    intro k hk heq
    have hto := congrArg BitVec.toNat heq
    have hkLt : k < 2 ^ 64 := by omega
    rw [bv64_add_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt hkLt]; omega),
        bv64_ofNat_toNat_of_lt hkLt] at hto
    omega
  have h0 : a ≠ base := by
    have := hne 0 (by decide)
    simpa [BitVec.add_zero] using this
  exact writeU64_outside m base v a h0
    (hne 1 (by decide)) (hne 2 (by decide)) (hne 3 (by decide))
    (hne 4 (by decide)) (hne 5 (by decide)) (hne 6 (by decide)) (hne 7 (by decide))

private theorem bv64_add_distinct (base : BitVec 64) (j k : Nat)
    (hj : j < 8) (hk : k < 8) (hne : j ≠ k) :
    base + BitVec.ofNat 64 j ≠ base + BitVec.ofNat 64 k := by
  intro heq
  have hsub := congrArg (fun z => z - base) heq
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)] at hnat
  exact hne hnat

private theorem readU64_writeU64_eq (m : Mem) (base v : BitVec 64) :
    readU64 (writeU64 m base v) base = v := by
  have hne01 : base ≠ base + 1#64 := by
    have h := bv64_add_distinct base 0 1 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hne02 : base ≠ base + 2#64 := by
    have h := bv64_add_distinct base 0 2 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hne03 : base ≠ base + 3#64 := by
    have h := bv64_add_distinct base 0 3 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hne04 : base ≠ base + 4#64 := by
    have h := bv64_add_distinct base 0 4 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hne05 : base ≠ base + 5#64 := by
    have h := bv64_add_distinct base 0 5 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hne06 : base ≠ base + 6#64 := by
    have h := bv64_add_distinct base 0 6 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hne07 : base ≠ base + 7#64 := by
    have h := bv64_add_distinct base 0 7 (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hb0 : writeU64 m base v base = UInt8.ofBitVec (BitVec.extractLsb' 0 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ hne07, writeU8Bv_ne _ _ hne06, writeU8Bv_ne _ _ hne05,
        writeU8Bv_ne _ _ hne04, writeU8Bv_ne _ _ hne03, writeU8Bv_ne _ _ hne02,
        writeU8Bv_ne _ _ hne01, writeU8Bv_eq]
  have hb1 : writeU64 m base v (base + 1#64) = UInt8.ofBitVec (BitVec.extractLsb' 8 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ (bv64_add_distinct base 1 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 1 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 1 5 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 1 4 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 1 3 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 1 2 (by decide) (by decide) (by decide)),
        writeU8Bv_eq]
  have hb2 : writeU64 m base v (base + 2#64) = UInt8.ofBitVec (BitVec.extractLsb' 16 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ (bv64_add_distinct base 2 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 2 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 2 5 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 2 4 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 2 3 (by decide) (by decide) (by decide)),
        writeU8Bv_eq]
  have hb3 : writeU64 m base v (base + 3#64) = UInt8.ofBitVec (BitVec.extractLsb' 24 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ (bv64_add_distinct base 3 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 3 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 3 5 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 3 4 (by decide) (by decide) (by decide)),
        writeU8Bv_eq]
  have hb4 : writeU64 m base v (base + 4#64) = UInt8.ofBitVec (BitVec.extractLsb' 32 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ (bv64_add_distinct base 4 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 4 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 4 5 (by decide) (by decide) (by decide)),
        writeU8Bv_eq]
  have hb5 : writeU64 m base v (base + 5#64) = UInt8.ofBitVec (BitVec.extractLsb' 40 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ (bv64_add_distinct base 5 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (bv64_add_distinct base 5 6 (by decide) (by decide) (by decide)),
        writeU8Bv_eq]
  have hb6 : writeU64 m base v (base + 6#64) = UInt8.ofBitVec (BitVec.extractLsb' 48 8 v) := by
    unfold writeU64
    rw [writeU8Bv_ne _ _ (bv64_add_distinct base 6 7 (by decide) (by decide) (by decide)),
        writeU8Bv_eq]
  have hb7 : writeU64 m base v (base + 7#64) = UInt8.ofBitVec (BitVec.extractLsb' 56 8 v) := by
    unfold writeU64
    rw [writeU8Bv_eq]
  unfold readU64
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and]
  by_cases h0 : i < 8
  · simp [hi, h0, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h1 : i < 16
    · simp [hi, h0, h1, show i - 8 < 8 by omega,
            show i < 24 by omega, show i < 32 by omega, show i < 40 by omega,
            show i < 48 by omega, show i < 56 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp [hi, h0, h1, h2, show ¬ (i - 8 < 8) by omega,
              show i - 16 < 8 by omega, show i < 32 by omega, show i < 40 by omega,
              show i < 48 by omega, show i < 56 by omega, show 16 + (i - 16) = i by omega]
      · by_cases h3 : i < 32
        · simp [hi, h0, h1, h2, h3, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                show i - 24 < 8 by omega,
                show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
                show 24 + (i - 24) = i by omega]
        · by_cases h4 : i < 40
          · simp [hi, h0, h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                  show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega,
                  show i < 48 by omega, show i < 56 by omega, show 32 + (i - 32) = i by omega]
          · by_cases h5 : i < 48
            · simp [hi, h0, h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                    show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega,
                    show i - 40 < 8 by omega,
                    show i < 56 by omega, show 40 + (i - 40) = i by omega]
            · by_cases h6 : i < 56
              · simp [hi, h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                      show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega,
                      show ¬ (i - 40 < 8) by omega, show i - 48 < 8 by omega,
                      show 48 + (i - 48) = i by omega]
              · simp [hi, h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                      show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega,
                      show ¬ (i - 40 < 8) by omega, show ¬ (i - 48 < 8) by omega,
                      show i - 56 < 8 by omega,
                      show 56 + (i - 56) = i by omega]

private theorem readU64_writeU64_disjoint (m : Mem) (a1 a2 v : BitVec 64)
    (hnw1 : a1.toNat + 8 ≤ 2 ^ 64) (hnw2 : a2.toNat + 8 ≤ 2 ^ 64)
    (hdisj : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    readU64 (writeU64 m a2 v) a1 = readU64 m a1 := by
  have hbyte : ∀ k : Nat, k < 8 → writeU64 m a2 v (a1 + BitVec.ofNat 64 k) = m (a1 + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeU64_outside_nat m a2 v (a1 + BitVec.ofNat 64 k) hnw2
    rw [bv64_add_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
        bv64_ofNat_toNat_of_lt (by omega)]
    omega
  have h0 : writeU64 m a2 v a1 = m a1 := by
    simpa [BitVec.add_zero] using hbyte 0 (by decide)
  unfold readU64
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem inRange_of_nat_bounds {a base len : BitVec 64}
    (_hnw : base.toNat + len.toNat ≤ 2 ^ 64)
    (hlo : base.toNat ≤ a.toNat) (hhi : a.toNat < base.toNat + len.toNat) :
    inRange a (base, len) := by
  unfold inRange inRangeB BitVec.ult
  rw [bv64_sub_toNat_of_le hlo]
  simp only [decide_eq_true_eq]
  omega

private theorem memFramePreserved_writeU64_in_range
    {m0 m1 : Mem} {ranges : List MemRange} {r : MemRange} {base v : BitVec 64}
    (hframe : memFramePreserved m0 m1 ranges)
    (hrMem : r ∈ ranges)
    (hrNoWrap : r.1.toNat + r.2.toNat ≤ 2 ^ 64)
    (hlo : r.1.toNat ≤ base.toNat)
    (hhi : base.toNat + 8 ≤ r.1.toNat + r.2.toNat) :
    memFramePreserved m0 (writeU64 m1 base v) ranges := by
  intro a haOut
  have hNotInR : ¬ inRange a r := haOut r hrMem
  have hOutR : a.toNat < r.1.toNat ∨ r.1.toNat + r.2.toNat ≤ a.toNat := by
    by_cases h1 : a.toNat < r.1.toNat
    · exact Or.inl h1
    · by_cases h2 : a.toNat < r.1.toNat + r.2.toNat
      · exact absurd (inRange_of_nat_bounds hrNoWrap (by omega) h2) hNotInR
      · exact Or.inr (by omega)
  have hOutBase : a.toNat < base.toNat ∨ base.toNat + 8 ≤ a.toNat := by omega
  rw [writeU64_outside_nat m1 base v a (by omega) hOutBase]
  exact hframe a haOut

/-! ============================================================================
    SECTION 2: Position-Independent (PIC) Parser ISA & Relocatable Machine
    ============================================================================ -/

/-- Position-independent x86-64 parser instruction set (base-relative addressing only). -/
inductive PicInst where
  | prologue    (localsBytes : Nat)
  | movImm      (dst : PicReg) (imm : BitVec 64)
  | movRR       (dst src : PicReg)
  | addRR       (dst src : PicReg)
  | subRR       (dst src : PicReg)
  | xorRR       (dst src : PicReg)
  | addRI       (dst : PicReg) (imm : BitVec 64)
  | shlI        (dst : PicReg) (sh : Nat)
  | cmpRR       (lhs rhs : PicReg)
  | cmpRI       (lhs : PicReg) (imm : BitVec 64)
  | loadInU8    (dst idxReg : PicReg)
  | loadInDisp  (dst : PicReg) (disp : Nat)
  | storeOutU64 (wordIdx : Nat) (src : PicReg)
  | storeSpill  (slotIdx : Nat) (src : PicReg)
  | loadSpill   (dst : PicReg) (slotIdx : Nat)
  | jmp         (target : Nat)
  | je          (target : Nat)
  | jne         (target : Nat)
  | jb          (target : Nat)
  | jae         (target : Nat)
  | epilogueRet
  deriving DecidableEq, Repr

/-- Concrete execution state of the PIC parser machine. -/
structure PicMachineState where
  regs       : PicRegFile
  flags      : PicFlags
  mem        : Mem
  pc         : Nat
  halted     : Bool
  retPc      : BitVec 64
  stackDepth : Nat
  peakStack  : Nat
  frameBase  : BitVec 64

/-- Compute x86-64 SUB/CMP flags `(zf, sf, of, cf)` from two 64-bit operands. -/
def picFlagsOfSub (lhs rhs : BitVec 64) : PicFlags :=
  let diff := lhs - rhs
  { zf := diff == 0#64
    sf := diff.msb
    of := (lhs.msb != rhs.msb) && (diff.msb != lhs.msb)
    cf := BitVec.ult lhs rhs }

/-- Initial machine state built directly from an arbitrary `RelocatableLayout` + `(op, inLen)`. -/
def mkPicInitState (lay : RelocatableLayout) (op : BitVec 64) (inLen : Nat) : PicMachineState where
  regs := fun r =>
    match r with
    | .rdi => lay.outPtr
    | .rsi => lay.inPtr
    | .rdx => op
    | .rcx => BitVec.ofNat 64 inLen
    | .rsp => lay.rsp0
    | _ => lay.initRegs r
  flags      := lay.initFlags
  mem        := lay.mem0
  pc         := 0
  halted     := false
  retPc      := 0#64
  stackDepth := 0
  peakStack  := 0
  frameBase  := lay.rsp0

/-- Save all 6 System V callee-saved registers (`rbx, rbp, r12, r13, r14, r15`) into `[rsp0 - 48, rsp0)`. -/
def saveCalleeSaved (m : Mem) (rsp0 : BitVec 64) (rf : PicRegFile) : Mem :=
  let m1 := writeU64 m  (rsp0 - 8#64)  (rf .rbx)
  let m2 := writeU64 m1 (rsp0 - 16#64) (rf .rbp)
  let m3 := writeU64 m2 (rsp0 - 24#64) (rf .r12)
  let m4 := writeU64 m3 (rsp0 - 32#64) (rf .r13)
  let m5 := writeU64 m4 (rsp0 - 40#64) (rf .r14)
  writeU64 m5 (rsp0 - 48#64) (rf .r15)

/-- Restore all 6 System V callee-saved registers from `[rsp0 - 48, rsp0)`. -/
def restoreCalleeSaved (m : Mem) (rsp0 : BitVec 64) (rf : PicRegFile) : PicRegFile :=
  let rf1 := updPicReg rf  .rbx (readU64 m (rsp0 - 8#64))
  let rf2 := updPicReg rf1 .rbp (readU64 m (rsp0 - 16#64))
  let rf3 := updPicReg rf2 .r12 (readU64 m (rsp0 - 24#64))
  let rf4 := updPicReg rf3 .r13 (readU64 m (rsp0 - 32#64))
  let rf5 := updPicReg rf4 .r14 (readU64 m (rsp0 - 40#64))
  updPicReg rf5 .r15 (readU64 m (rsp0 - 48#64))

/-- Single-step concrete semantics of the PIC parser machine. -/
def stepPicInst (inLen stackBound : Nat) (inst : PicInst) (s : PicMachineState) :
    Option PicMachineState :=
  match inst with
  | .prologue localsBytes =>
    let totalFrame := 48 + localsBytes
    if decide (totalFrame ≤ stackBound ∧ localsBytes % 8 = 0) && (s.stackDepth == 0) then
      let rsp0 := s.regs .rsp
      let m' := saveCalleeSaved s.mem rsp0 s.regs
      let rf1 := updPicReg s.regs .rbp (rsp0 - 48#64)
      let rf2 := updPicReg rf1 .rsp (rsp0 - BitVec.ofNat 64 totalFrame)
      some { s with
        regs := rf2
        mem := m'
        pc := s.pc + 1
        stackDepth := totalFrame
        peakStack := max s.peakStack totalFrame
        frameBase := rsp0 - 48#64 }
    else none
  | .movImm dst imm =>
    if isScalarPicReg dst then
      some { s with regs := updPicReg s.regs dst imm, pc := s.pc + 1 }
    else none
  | .movRR dst src =>
    if isScalarPicReg dst && isScalarPicReg src then
      some { s with regs := updPicReg s.regs dst (s.regs src), pc := s.pc + 1 }
    else none
  | .addRR dst src =>
    if isScalarPicReg dst && isScalarPicReg src then
      some { s with regs := updPicReg s.regs dst (s.regs dst + s.regs src), pc := s.pc + 1 }
    else none
  | .subRR dst src =>
    if isScalarPicReg dst && isScalarPicReg src then
      some { s with regs := updPicReg s.regs dst (s.regs dst - s.regs src), pc := s.pc + 1 }
    else none
  | .xorRR dst src =>
    if isScalarPicReg dst && isScalarPicReg src then
      some { s with regs := updPicReg s.regs dst (s.regs dst ^^^ s.regs src), pc := s.pc + 1 }
    else none
  | .addRI dst imm =>
    if isScalarPicReg dst then
      some { s with regs := updPicReg s.regs dst (s.regs dst + imm), pc := s.pc + 1 }
    else none
  | .shlI dst sh =>
    if isScalarPicReg dst then
      some { s with regs := updPicReg s.regs dst (s.regs dst <<< sh), pc := s.pc + 1 }
    else none
  | .cmpRR lhs rhs =>
    if isScalarPicReg lhs && isScalarPicReg rhs then
      some { s with flags := picFlagsOfSub (s.regs lhs) (s.regs rhs), pc := s.pc + 1 }
    else none
  | .cmpRI lhs imm =>
    if isScalarPicReg lhs then
      some { s with flags := picFlagsOfSub (s.regs lhs) imm, pc := s.pc + 1 }
    else none
  | .loadInU8 dst idxReg =>
    if isScalarPicReg dst && isScalarPicReg idxReg then
      let idx := (s.regs idxReg).toNat
      if decide (idx < inLen) then
        let b := readU8 s.mem (s.regs .rsi + BitVec.ofNat 64 idx)
        some { s with regs := updPicReg s.regs dst (BitVec.zeroExtend 64 b.toBitVec), pc := s.pc + 1 }
      else none
    else none
  | .loadInDisp dst disp =>
    if isScalarPicReg dst && decide (disp < inLen) then
      let b := readU8 s.mem (s.regs .rsi + BitVec.ofNat 64 disp)
      some { s with regs := updPicReg s.regs dst (BitVec.zeroExtend 64 b.toBitVec), pc := s.pc + 1 }
    else none
  | .storeOutU64 wordIdx src =>
    if isScalarPicReg src && decide (wordIdx < 4) then
      let addr := s.regs .rdi + BitVec.ofNat 64 (wordIdx * 8)
      some { s with mem := writeU64 s.mem addr (s.regs src), pc := s.pc + 1 }
    else none
  | .storeSpill slotIdx src =>
    let disp := (slotIdx + 1) * 8
    if isScalarPicReg src && decide (48 + disp ≤ s.stackDepth) then
      let addr := s.frameBase - BitVec.ofNat 64 disp
      some { s with mem := writeU64 s.mem addr (s.regs src), pc := s.pc + 1 }
    else none
  | .loadSpill dst slotIdx =>
    let disp := (slotIdx + 1) * 8
    if isScalarPicReg dst && decide (48 + disp ≤ s.stackDepth) then
      let addr := s.frameBase - BitVec.ofNat 64 disp
      some { s with regs := updPicReg s.regs dst (readU64 s.mem addr), pc := s.pc + 1 }
    else none
  | .jmp target => some { s with pc := target }
  | .je  target => some { s with pc := if s.flags.zf then target else s.pc + 1 }
  | .jne target => some { s with pc := if !s.flags.zf then target else s.pc + 1 }
  | .jb  target => some { s with pc := if s.flags.cf then target else s.pc + 1 }
  | .jae target => some { s with pc := if !s.flags.cf then target else s.pc + 1 }
  | .epilogueRet =>
    if decide (48 ≤ s.stackDepth) then
      let rsp0 := s.frameBase + 48#64
      let rfRestored := restoreCalleeSaved s.mem rsp0 s.regs
      let rfFinal := updPicReg rfRestored .rsp (rsp0 + 8#64)
      let retAddr := readU64 s.mem rsp0
      some { s with
        regs := rfFinal
        halted := true
        retPc := retAddr
        stackDepth := 0 }
    else none

/-- Fetch-and-execute loop for `fuel` steps (`execPicLoop`). -/
def execPicLoop (prog : List PicInst) (inLen stackBound : Nat) :
    Nat → PicMachineState → Option PicMachineState
  | 0, s => if s.halted then some s else none
  | n + 1, s =>
    if s.halted then some s
    else
      match prog[s.pc]? with
      | none => none
      | some inst =>
        match stepPicInst inLen stackBound inst s with
        | none => none
        | some s' => execPicLoop prog inLen stackBound n s'

/-- Top-level relocated PIC parser execution over arbitrary `RelocatableLayout`. -/
def execPicParserRelocated
    (prog : List PicInst) (lay : RelocatableLayout)
    (inLen stackBound : Nat) (op : BitVec 64) (fuel : Nat) : Option PicMachineState :=
  execPicLoop prog inLen stackBound fuel (mkPicInitState lay op inLen)

/-! ============================================================================
    SECTION 3: Definite-Assignment Tracking & Relocation Simulation
    ============================================================================ -/

/-- Dynamic definite-initialization mask tracking initialized scalar registers, flags,
written output words (`0..3`), and initialized stack spill slots. -/
structure InitTracker where
  regInit   : PicReg → Bool
  flagsInit : Bool
  outInit   : Nat → Bool
  spillInit : Nat → Bool

/-- At function entry, ONLY System V scalar arguments `rdx` (`op`) and `rcx` (`inLen`)
are initialized (`rdi`/`rsi`/`rsp` are base pointers; `rax`/`r8..r15`/`flags` are arbitrary!). -/
def entryInitTracker : InitTracker where
  regInit   := fun r => r == .rdx || r == .rcx
  flagsInit := false
  outInit   := fun _ => false
  spillInit := fun _ => false

/-- Update `InitTracker` for a single executed instruction (fails closed `none` if ANY
uninitialized register, flag, or spill slot is read — enforcing TCB Invariant #17!). -/
def stepInitTracker (inst : PicInst) (tr : InitTracker) : Option InitTracker :=
  match inst with
  | .prologue _ => some { tr with spillInit := fun _ => false }
  | .movImm dst _ => some { tr with regInit := fun r => if r == dst then true else tr.regInit r }
  | .movRR dst src =>
    if tr.regInit src then some { tr with regInit := fun r => if r == dst then true else tr.regInit r }
    else none
  | .addRR dst src | .subRR dst src | .xorRR dst src =>
    if tr.regInit dst && tr.regInit src then some tr else none
  | .addRI dst _ | .shlI dst _ =>
    if tr.regInit dst then some tr else none
  | .cmpRR lhs rhs =>
    if tr.regInit lhs && tr.regInit rhs then some { tr with flagsInit := true } else none
  | .cmpRI lhs _ =>
    if tr.regInit lhs then some { tr with flagsInit := true } else none
  | .loadInU8 dst idxReg =>
    if tr.regInit idxReg then some { tr with regInit := fun r => if r == dst then true else tr.regInit r }
    else none
  | .loadInDisp dst _ =>
    some { tr with regInit := fun r => if r == dst then true else tr.regInit r }
  | .storeOutU64 w src =>
    if tr.regInit src then some { tr with outInit := fun k => if k == w then true else tr.outInit k }
    else none
  | .storeSpill slot src =>
    if tr.regInit src then some { tr with spillInit := fun k => if k == slot then true else tr.spillInit k }
    else none
  | .loadSpill dst slot =>
    if tr.spillInit slot then some { tr with regInit := fun r => if r == dst then true else tr.regInit r }
    else none
  | .jmp _ => some tr
  | .je _ | .jne _ | .jb _ | .jae _ => if tr.flagsInit then some tr else none
  | .epilogueRet =>
    if tr.regInit .rax then some { tr with regInit := fun r => r == .rax } else none

/-- Tracked execution verifying definite assignment along the dynamic execution path. -/
def execPicTrackedLoop (prog : List PicInst) (inLen stackBound : Nat) :
    Nat → InitTracker → PicMachineState → Option (InitTracker × PicMachineState)
  | 0, tr, s => if s.halted then some (tr, s) else none
  | n + 1, tr, s =>
    if s.halted then some (tr, s)
    else
      match prog[s.pc]? with
      | none => none
      | some inst =>
        match stepInitTracker inst tr, stepPicInst inLen stackBound inst s with
        | some tr', some s' => execPicTrackedLoop prog inLen stackBound n tr' s'
        | _, _ => none

/-- Top-level tracked execution from entry state. -/
def execPicTracked
    (prog : List PicInst) (lay : RelocatableLayout)
    (inLen stackBound : Nat) (op : BitVec 64) (fuel : Nat) :
    Option (InitTracker × PicMachineState) :=
  execPicTrackedLoop prog inLen stackBound fuel entryInitTracker (mkPicInitState lay op inLen)

/-- **Relocation Simulation Relation (`PicRelocSim`)**:
Relates state `sA` (at `layA`) and arbitrarily relocated state `sB` (at `layB`) step-by-step! -/
structure PicRelocSim
    (layA layB : RelocatableLayout) (inLen stackBound : Nat)
    (tr : InitTracker) (sA sB : PicMachineState) : Prop where
  pcEq         : sB.pc = sA.pc
  haltedEq     : sB.halted = sA.halted
  depthEq      : sB.stackDepth = sA.stackDepth
  peakEq       : sB.peakStack = sA.peakStack
  depthBound   : sA.stackDepth ≤ stackBound
  peakBound    : sA.peakStack ≤ stackBound
  rdiA         : sA.regs .rdi = layA.outPtr
  rdiB         : sB.regs .rdi = layB.outPtr
  rsiA         : sA.regs .rsi = layA.inPtr
  rsiB         : sB.regs .rsi = layB.inPtr
  rspA         : sA.halted = false → sA.regs .rsp = layA.rsp0 - BitVec.ofNat 64 sA.stackDepth
  rspB         : sB.halted = false → sB.regs .rsp = layB.rsp0 - BitVec.ofNat 64 sB.stackDepth
  frameBaseA   : sA.stackDepth ≥ 48 → sA.frameBase = layA.rsp0 - 48#64
  frameBaseB   : sB.stackDepth ≥ 48 → sB.frameBase = layB.rsp0 - 48#64
  scalarRegsEq : ∀ r : PicReg, isScalarPicReg r = true → tr.regInit r = true → sB.regs r = sA.regs r
  flagsEq      : tr.flagsInit = true → sB.flags = sA.flags
  outWordsEq   : ∀ w : Nat, w < 4 → tr.outInit w = true →
                   readU64 sB.mem (layB.outPtr + BitVec.ofNat 64 (w * 8)) =
                   readU64 sA.mem (layA.outPtr + BitVec.ofNat 64 (w * 8))
  spillsEq     : ∀ slot : Nat, 48 + (slot + 1) * 8 ≤ sA.stackDepth → tr.spillInit slot = true →
                   readU64 sB.mem (layB.rsp0 - 48#64 - BitVec.ofNat 64 ((slot + 1) * 8)) =
                   readU64 sA.mem (layA.rsp0 - 48#64 - BitVec.ofNat 64 ((slot + 1) * 8))
  savedCsB     : sB.stackDepth ≥ 48 →
                   readU64 sB.mem (layB.rsp0 - 8#64)  = layB.initRegs .rbx ∧
                   readU64 sB.mem (layB.rsp0 - 16#64) = layB.initRegs .rbp ∧
                   readU64 sB.mem (layB.rsp0 - 24#64) = layB.initRegs .r12 ∧
                   readU64 sB.mem (layB.rsp0 - 32#64) = layB.initRegs .r13 ∧
                   readU64 sB.mem (layB.rsp0 - 40#64) = layB.initRegs .r14 ∧
                   readU64 sB.mem (layB.rsp0 - 48#64) = layB.initRegs .r15
  csPreProA    : sA.stackDepth = 0 → sA.halted = false →
                   ∀ r : PicReg, isCalleeSavedReg r = true → sA.regs r = layA.initRegs r
  csPreProB    : sB.stackDepth = 0 → sB.halted = false →
                   ∀ r : PicReg, isCalleeSavedReg r = true → sB.regs r = layB.initRegs r
  retSlotA     : readU64 sA.mem layA.rsp0 = layA.retAddr
  retSlotB     : readU64 sB.mem layB.rsp0 = layB.retAddr
  frameA       : memFramePreserved layA.mem0 sA.mem (writableRangesOf layA stackBound)
  frameB       : memFramePreserved layB.mem0 sB.mem (writableRangesOf layB stackBound)
  haltedAbiB   : sB.halted = true →
                   sB.retPc = layB.retAddr ∧
                   sB.regs .rsp = layB.rsp0 + 8#64 ∧
                   sB.stackDepth = 0 ∧
                   (∀ r : PicReg, isCalleeSavedReg r = true → sB.regs r = layB.initRegs r)

/-- Helper: memory inside `inRange` is strictly outside `writableRangesOf` under `ValidRelocatablePre`. -/
private theorem input_byte_preserved
    {lay : RelocatableLayout} {inLen stackBound : Nat} {input : List UInt8} {m : Mem}
    (hpre : ValidRelocatablePre lay inLen stackBound input)
    (hframe : memFramePreserved lay.mem0 m (writableRangesOf lay stackBound))
    (i : Nat) (hi : i < inLen) :
    m (lay.inPtr + BitVec.ofNat 64 i) = input.getD i 0 := by
  have hi64 : i < 2 ^ 64 := by have := hpre.inLenBound; omega
  have haddr : (lay.inPtr + BitVec.ofNat 64 i).toNat = lay.inPtr.toNat + i := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt hi64]; have := hpre.inNoWrap; omega),
        bv64_ofNat_toNat_of_lt hi64]
  have hout : ∀ r ∈ writableRangesOf lay stackBound, ¬ inRange (lay.inPtr + BitVec.ofNat 64 i) r := by
    intro r hr hin
    simp only [writableRangesOf, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · unfold outRangeOf inRange inRangeB BitVec.ult at hin
      have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
      simp only [decide_eq_true_eq, h32] at hin
      rcases hpre.outInDisj with hL | hR
      · rw [bv64_sub_toNat_of_le (by omega), haddr] at hin; omega
      · have hsub : ((lay.inPtr + BitVec.ofNat 64 i) - lay.outPtr).toNat =
            2 ^ 64 - lay.outPtr.toNat + (lay.inPtr.toNat + i) := by
          rw [BitVec.toNat_sub, haddr, Nat.mod_eq_of_lt (by have := hpre.outNoWrap; omega)]
        rw [hsub] at hin
        have := hpre.outNoWrap; omega
    · unfold stackRangeOf inRange inRangeB BitVec.ult at hin
      have hsb64 : stackBound < 2 ^ 64 := by have := hpre.stackMax; omega
      have hsb864 : stackBound + 8 < 2 ^ 64 := by have := hpre.stackMax; omega
      have hbase : (lay.rsp0 - BitVec.ofNat 64 stackBound).toNat = lay.rsp0.toNat - stackBound := by
        rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt hsb64]; exact hpre.rspMin),
            bv64_ofNat_toNat_of_lt hsb64]
      simp only [decide_eq_true_eq, bv64_ofNat_toNat_of_lt hsb864] at hin
      rcases hpre.inStackDisj with hL | hR
      · have hsub : ((lay.inPtr + BitVec.ofNat 64 i) - (lay.rsp0 - BitVec.ofNat 64 stackBound)).toNat =
            2 ^ 64 - (lay.rsp0.toNat - stackBound) + (lay.inPtr.toNat + i) := by
          rw [BitVec.toNat_sub, haddr, hbase, Nat.mod_eq_of_lt (by have := hpre.rspMax; omega)]
        rw [hsub] at hin
        have := hpre.rspMax; omega
      · rw [bv64_sub_toNat_of_le (by rw [hbase, haddr]; omega), haddr, hbase] at hin
        have := hpre.rspMin; omega
  rw [hframe _ hout]
  exact hpre.inputResident i hi

/-- Helper: `saveCalleeSaved` stores all 6 callee-saved registers into `[rsp0 - 48, rsp0)`,
preserves `memFramePreserved`, and leaves `[rsp0, rsp0 + 8)` (`retAddr`) untouched. -/
private theorem saveCalleeSaved_props
    {lay : RelocatableLayout} {inLen stackBound : Nat} {input : List UInt8}
    {m : Mem} {rf : PicRegFile}
    (hpre : ValidRelocatablePre lay inLen stackBound input)
    (hframe : memFramePreserved lay.mem0 m (writableRangesOf lay stackBound))
    (hret : readU64 m lay.rsp0 = lay.retAddr)
    (hcs : ∀ r, isCalleeSavedReg r = true → rf r = lay.initRegs r) :
    let m' := saveCalleeSaved m lay.rsp0 rf
    memFramePreserved lay.mem0 m' (writableRangesOf lay stackBound) ∧
    readU64 m' lay.rsp0 = lay.retAddr ∧
    readU64 m' (lay.rsp0 - 8#64)  = lay.initRegs .rbx ∧
    readU64 m' (lay.rsp0 - 16#64) = lay.initRegs .rbp ∧
    readU64 m' (lay.rsp0 - 24#64) = lay.initRegs .r12 ∧
    readU64 m' (lay.rsp0 - 32#64) = lay.initRegs .r13 ∧
    readU64 m' (lay.rsp0 - 40#64) = lay.initRegs .r14 ∧
    readU64 m' (lay.rsp0 - 48#64) = lay.initRegs .r15 := by
  have hsb : 48 ≤ stackBound := hpre.stackMin
  have hsb64 : stackBound < 2 ^ 64 := by have := hpre.stackMax; omega
  have hsb864 : stackBound + 8 < 2 ^ 64 := by have := hpre.stackMax; omega
  have hrMin : 48 ≤ lay.rsp0.toNat := Nat.le_trans hsb hpre.rspMin
  have hrMax : lay.rsp0.toNat + 8 ≤ 2 ^ 64 := hpre.rspMax
  have hsubNat : ∀ d : Nat, d ≤ 48 → (lay.rsp0 - BitVec.ofNat 64 d).toNat = lay.rsp0.toNat - d := by
    intro d hd
    rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
        bv64_ofNat_toNat_of_lt (by omega)]
  have hstkMem : stackRangeOf lay stackBound ∈ writableRangesOf lay stackBound := by
    simp [writableRangesOf]
  have hstkBase : (stackRangeOf lay stackBound).1.toNat = lay.rsp0.toNat - stackBound := by
    unfold stackRangeOf
    rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt hsb64]; exact hpre.rspMin),
        bv64_ofNat_toNat_of_lt hsb64]
  have hstkLen : (stackRangeOf lay stackBound).2.toNat = stackBound + 8 := by
    unfold stackRangeOf; exact bv64_ofNat_toNat_of_lt hsb864
  have hstkNW : (stackRangeOf lay stackBound).1.toNat + (stackRangeOf lay stackBound).2.toNat ≤ 2 ^ 64 := by
    rw [hstkBase, hstkLen]; have := hpre.rspMin; omega
  have hstepFrame : ∀ (mCur : Mem) (d : Nat) (v : BitVec 64),
      8 ≤ d → d ≤ 48 →
      memFramePreserved lay.mem0 mCur (writableRangesOf lay stackBound) →
      memFramePreserved lay.mem0 (writeU64 mCur (lay.rsp0 - BitVec.ofNat 64 d) v)
        (writableRangesOf lay stackBound) := by
    intro mCur d v hd8 hd48 hfCur
    exact memFramePreserved_writeU64_in_range hfCur hstkMem hstkNW
      (by rw [hstkBase, hsubNat d hd48]; omega)
      (by rw [hstkBase, hstkLen, hsubNat d hd48]; have := hpre.rspMin; omega)
  have hdisjW : ∀ (mCur : Mem) (a d : Nat) (v : BitVec 64),
      a ≤ 48 → d ≤ 48 → (a + 8 ≤ d ∨ d + 8 ≤ a) →
      readU64 (writeU64 mCur (lay.rsp0 - BitVec.ofNat 64 d) v) (lay.rsp0 - BitVec.ofNat 64 a) =
      readU64 mCur (lay.rsp0 - BitVec.ofNat 64 a) := by
    intro mCur a d v ha hd hsep
    exact readU64_writeU64_disjoint mCur _ _ v
      (by rw [hsubNat a ha]; omega) (by rw [hsubNat d hd]; omega)
      (by rw [hsubNat a ha, hsubNat d hd]; omega)
  dsimp only [saveCalleeSaved]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hstepFrame _ 48 _ (by decide) (by decide)
     (hstepFrame _ 40 _ (by decide) (by decide)
     (hstepFrame _ 32 _ (by decide) (by decide)
     (hstepFrame _ 24 _ (by decide) (by decide)
     (hstepFrame _ 16 _ (by decide) (by decide)
     (hstepFrame _ 8  _ (by decide) (by decide) hframe)))))
  · have h0 : ∀ mCur : Mem, readU64 mCur lay.rsp0 = readU64 mCur (lay.rsp0 - BitVec.ofNat 64 0) :=
      fun mCur => by simp
    rw [h0,
        hdisjW _ 0 48 _ (by decide) (by decide) (by decide),
        hdisjW _ 0 40 _ (by decide) (by decide) (by decide),
        hdisjW _ 0 32 _ (by decide) (by decide) (by decide),
        hdisjW _ 0 24 _ (by decide) (by decide) (by decide),
        hdisjW _ 0 16 _ (by decide) (by decide) (by decide),
        hdisjW _ 0 8  _ (by decide) (by decide) (by decide), ← h0]
    exact hret
  · rw [hdisjW _ 8 48 _ (by decide) (by decide) (by decide),
        hdisjW _ 8 40 _ (by decide) (by decide) (by decide),
        hdisjW _ 8 32 _ (by decide) (by decide) (by decide),
        hdisjW _ 8 24 _ (by decide) (by decide) (by decide),
        hdisjW _ 8 16 _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
    exact hcs .rbx rfl
  · rw [hdisjW _ 16 48 _ (by decide) (by decide) (by decide),
        hdisjW _ 16 40 _ (by decide) (by decide) (by decide),
        hdisjW _ 16 32 _ (by decide) (by decide) (by decide),
        hdisjW _ 16 24 _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
    exact hcs .rbp rfl
  · rw [hdisjW _ 24 48 _ (by decide) (by decide) (by decide),
        hdisjW _ 24 40 _ (by decide) (by decide) (by decide),
        hdisjW _ 24 32 _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
    exact hcs .r12 rfl
  · rw [hdisjW _ 32 48 _ (by decide) (by decide) (by decide),
        hdisjW _ 32 40 _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
    exact hcs .r13 rfl
  · rw [hdisjW _ 40 48 _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
    exact hcs .r14 rfl
  · rw [readU64_writeU64_eq]
    exact hcs .r15 rfl

/-- Shared simulation step helper for scalar register-updating instructions (`pc + 1`, no memory write). -/
private theorem picRelocSim_updScalar
    {layA layB : RelocatableLayout} {inLen stackBound : Nat} {tr : InitTracker}
    {sA sB : PicMachineState} {dst : PicReg} {vA vB : BitVec 64}
    (hsim : PicRelocSim layA layB inLen stackBound tr sA sB)
    (hnh : sA.halted = false)
    (hdst : isScalarPicReg dst = true)
    (hveq : vB = vA)
    (hcsOk : isCalleeSavedReg dst = true → sA.stackDepth ≠ 0) :
    PicRelocSim layA layB inLen stackBound
      { tr with regInit := fun r => if r == dst then true else tr.regInit r }
      { sA with regs := updPicReg sA.regs dst vA, pc := sA.pc + 1 }
      { sB with regs := updPicReg sB.regs dst vB, pc := sB.pc + 1 } := by
  have hneRdi : .rdi ≠ dst := fun h => by subst h; cases hdst
  have hneRsi : .rsi ≠ dst := fun h => by subst h; cases hdst
  have hneRsp : .rsp ≠ dst := fun h => by subst h; cases hdst
  have hnhB : sB.halted = false := hsim.haltedEq.trans hnh
  exact {
    pcEq := congrArg (· + 1) hsim.pcEq
    haltedEq := hsim.haltedEq
    depthEq := hsim.depthEq
    peakEq := hsim.peakEq
    depthBound := hsim.depthBound
    peakBound := hsim.peakBound
    rdiA := by simp [updPicReg, hneRdi, hsim.rdiA]
    rdiB := by simp [updPicReg, hneRdi, hsim.rdiB]
    rsiA := by simp [updPicReg, hneRsi, hsim.rsiA]
    rsiB := by simp [updPicReg, hneRsi, hsim.rsiB]
    rspA := fun h => by simp [updPicReg, hneRsp]; exact hsim.rspA h
    rspB := fun h => by simp [updPicReg, hneRsp]; exact hsim.rspB h
    frameBaseA := hsim.frameBaseA
    frameBaseB := hsim.frameBaseB
    scalarRegsEq := fun r hr hinit => by
      dsimp only at hinit
      by_cases hrd : r = dst
      · subst hrd; simp [updPicReg, hveq]
      · simp only [beq_eq_false_iff_ne.mpr hrd, Bool.false_eq_true, ↓reduceIte] at hinit
        simp [updPicReg, hrd]
        exact hsim.scalarRegsEq r hr hinit
    flagsEq := hsim.flagsEq
    outWordsEq := hsim.outWordsEq
    spillsEq := hsim.spillsEq
    savedCsB := hsim.savedCsB
    csPreProA := fun hd0 hh r hcs => by
      have hne : r ≠ dst := fun heq => by subst heq; exact hcsOk hcs hd0
      simp [updPicReg, hne]
      exact hsim.csPreProA hd0 hh r hcs
    csPreProB := fun hd0 hh r hcs => by
      have hd0A : sA.stackDepth = 0 := hsim.depthEq.symm.trans hd0
      have hne : r ≠ dst := fun heq => by subst heq; exact hcsOk hcs hd0A
      simp [updPicReg, hne]
      exact hsim.csPreProB hd0 hh r hcs
    retSlotA := hsim.retSlotA
    retSlotB := hsim.retSlotB
    frameA := hsim.frameA
    frameB := hsim.frameB
    haltedAbiB := fun hh => by rw [hnhB] at hh; cases hh
  }

/-- Shared simulation step helper for flag-updating instructions (`cmpRR`, `cmpRI`). -/
private theorem picRelocSim_updFlags
    {layA layB : RelocatableLayout} {inLen stackBound : Nat} {tr : InitTracker}
    {sA sB : PicMachineState} {fA fB : PicFlags}
    (hsim : PicRelocSim layA layB inLen stackBound tr sA sB)
    (hnh : sA.halted = false)
    (hfeq : fB = fA) :
    PicRelocSim layA layB inLen stackBound
      { tr with flagsInit := true }
      { sA with flags := fA, pc := sA.pc + 1 }
      { sB with flags := fB, pc := sB.pc + 1 } := by
  have hnhB : sB.halted = false := hsim.haltedEq.trans hnh
  exact {
    pcEq := congrArg (· + 1) hsim.pcEq
    haltedEq := hsim.haltedEq
    depthEq := hsim.depthEq
    peakEq := hsim.peakEq
    depthBound := hsim.depthBound
    peakBound := hsim.peakBound
    rdiA := hsim.rdiA
    rdiB := hsim.rdiB
    rsiA := hsim.rsiA
    rsiB := hsim.rsiB
    rspA := hsim.rspA
    rspB := hsim.rspB
    frameBaseA := hsim.frameBaseA
    frameBaseB := hsim.frameBaseB
    scalarRegsEq := hsim.scalarRegsEq
    flagsEq := fun _ => hfeq
    outWordsEq := hsim.outWordsEq
    spillsEq := hsim.spillsEq
    savedCsB := hsim.savedCsB
    csPreProA := hsim.csPreProA
    csPreProB := hsim.csPreProB
    retSlotA := hsim.retSlotA
    retSlotB := hsim.retSlotB
    frameA := hsim.frameA
    frameB := hsim.frameB
    haltedAbiB := fun hh => by rw [hnhB] at hh; cases hh
  }

/-- Shared simulation step helper for pure PC-updating jumps (`jmp`, `je`, `jne`, `jb`, `jae`). -/
private theorem picRelocSim_jmp
    {layA layB : RelocatableLayout} {inLen stackBound : Nat} {tr : InitTracker}
    {sA sB : PicMachineState} {pcA pcB : Nat}
    (hsim : PicRelocSim layA layB inLen stackBound tr sA sB)
    (hnh : sA.halted = false)
    (hpc : pcB = pcA) :
    PicRelocSim layA layB inLen stackBound tr
      { sA with pc := pcA } { sB with pc := pcB } := by
  have hnhB : sB.halted = false := hsim.haltedEq.trans hnh
  exact {
    pcEq := hpc
    haltedEq := hsim.haltedEq
    depthEq := hsim.depthEq
    peakEq := hsim.peakEq
    depthBound := hsim.depthBound
    peakBound := hsim.peakBound
    rdiA := hsim.rdiA
    rdiB := hsim.rdiB
    rsiA := hsim.rsiA
    rsiB := hsim.rsiB
    rspA := hsim.rspA
    rspB := hsim.rspB
    frameBaseA := hsim.frameBaseA
    frameBaseB := hsim.frameBaseB
    scalarRegsEq := hsim.scalarRegsEq
    flagsEq := hsim.flagsEq
    outWordsEq := hsim.outWordsEq
    spillsEq := hsim.spillsEq
    savedCsB := hsim.savedCsB
    csPreProA := hsim.csPreProA
    csPreProB := hsim.csPreProB
    retSlotA := hsim.retSlotA
    retSlotB := hsim.retSlotB
    frameA := hsim.frameA
    frameB := hsim.frameB
    haltedAbiB := fun hh => by rw [hnhB] at hh; cases hh
  }

/-- Enforce that callee-saved registers are never clobbered before `prologue` runs (so `saveCalleeSaved`
saves the caller's exact initial callee-saved values!). -/
def instCalleeSaveSafe (sDepth : Nat) : PicInst → Bool
  | .movImm dst _ | .movRR dst _ | .addRR dst _ | .subRR dst _ | .xorRR dst _
  | .addRI dst _ | .shlI dst _ | .loadInU8 dst _ | .loadInDisp dst _ | .loadSpill dst _ =>
    !(isCalleeSavedReg dst && sDepth == 0)
  | _ => true

/-- Tracked execution enforcing BOTH definite assignment AND prologue-before-callee-saved-write. -/
def execPicSafeLoop (prog : List PicInst) (inLen stackBound : Nat) :
    Nat → InitTracker → PicMachineState → Option (InitTracker × PicMachineState)
  | 0, tr, s => if s.halted then some (tr, s) else none
  | n + 1, tr, s =>
    if s.halted then some (tr, s)
    else
      match prog[s.pc]? with
      | none => none
      | some inst =>
        if instCalleeSaveSafe s.stackDepth inst then
          match stepInitTracker inst tr, stepPicInst inLen stackBound inst s with
          | some tr', some s' => execPicSafeLoop prog inLen stackBound n tr' s'
          | _, _ => none
        else none

/-- Top-level safe tracked execution from entry state. -/
def execPicSafe
    (prog : List PicInst) (lay : RelocatableLayout)
    (inLen stackBound : Nat) (op : BitVec 64) (fuel : Nat) :
    Option (InitTracker × PicMachineState) :=
  execPicSafeLoop prog inLen stackBound fuel entryInitTracker (mkPicInitState lay op inLen)

private theorem csSafe_imp {d : Nat} {dst : PicReg}
    (h : (!(isCalleeSavedReg dst && d == 0)) = true) :
    isCalleeSavedReg dst = true → d ≠ 0 := by
  intro hcs hd0
  rw [hcs, beq_iff_eq.mpr hd0] at h
  cases h

/-- **Single-Step Relocation Simulation Theorem (`stepPicInst_reloc_sim`)**:
Every PIC instruction preserves `PicRelocSim` across arbitrary disjoint `layA` and `layB`! -/
theorem stepPicInst_reloc_sim
    {layA layB : RelocatableLayout} {inLen stackBound : Nat} {input : List UInt8}
    {inst : PicInst} {tr tr' : InitTracker} {sA sA' sB : PicMachineState}
    (hpreA : ValidRelocatablePre layA inLen stackBound input)
    (hpreB : ValidRelocatablePre layB inLen stackBound input)
    (hsim : PicRelocSim layA layB inLen stackBound tr sA sB)
    (hnh : sA.halted = false)
    (hcsSafe : instCalleeSaveSafe sA.stackDepth inst = true)
    (htr : stepInitTracker inst tr = some tr')
    (hstepA : stepPicInst inLen stackBound inst sA = some sA') :
    ∃ sB' : PicMachineState,
      stepPicInst inLen stackBound inst sB = some sB' ∧
      PicRelocSim layA layB inLen stackBound tr' sA' sB' := by
  have hnhB : sB.halted = false := hsim.haltedEq.trans hnh
  cases inst with
  | prologue localsBytes =>
    simp only [stepPicInst] at hstepA ⊢
    cases htr
    cases hcond : (decide (48 + localsBytes ≤ stackBound ∧ localsBytes % 8 = 0) && (sA.stackDepth == 0)) with
    | false => rw [hcond] at hstepA; cases hstepA
    | true =>
      rw [hcond] at hstepA
      simp only [↓reduceIte, Option.some.injEq] at hstepA
      subst hstepA
      have hcondB : (decide (48 + localsBytes ≤ stackBound ∧ localsBytes % 8 = 0) && (sB.stackDepth == 0)) = true := by
        rw [hsim.depthEq]; exact hcond
      simp only [hcondB, ↓reduceIte]
      have ⟨hdec, hd0B⟩ := Bool.and_eq_true_iff.mp hcond
      have hd0A : sA.stackDepth = 0 := beq_iff_eq.mp hd0B
      have hd0B' : sB.stackDepth = 0 := hsim.depthEq.trans hd0A
      have hle : 48 + localsBytes ≤ stackBound := (of_decide_eq_true hdec).1
      have hrspA : sA.regs .rsp = layA.rsp0 := by
        have := hsim.rspA hnh; rw [hd0A] at this; simpa using this
      have hrspB : sB.regs .rsp = layB.rsp0 := by
        have := hsim.rspB hnhB; rw [hd0B'] at this; simpa using this
      have hSaveA := saveCalleeSaved_props hpreA hsim.frameA hsim.retSlotA (hsim.csPreProA hd0A hnh)
      have hSaveB := saveCalleeSaved_props hpreB hsim.frameB hsim.retSlotB (hsim.csPreProB hd0B' hnhB)
      have houtSave : ∀ (lay : RelocatableLayout) (m : Mem) (rf : PicRegFile) (w : Nat),
          ValidRelocatablePre lay inLen stackBound input → w < 4 →
          readU64 (saveCalleeSaved m lay.rsp0 rf) (lay.outPtr + BitVec.ofNat 64 (w * 8)) =
          readU64 m (lay.outPtr + BitVec.ofNat 64 (w * 8)) := by
        intro lay m rf w hp hw
        have hsub : ∀ d : Nat, d ≤ 48 → (lay.rsp0 - BitVec.ofNat 64 d).toNat = lay.rsp0.toNat - d := by
          intro d hd
          rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hp.stackMin; have := hp.rspMin; omega),
              bv64_ofNat_toNat_of_lt (by omega)]
        have houtA : (lay.outPtr + BitVec.ofNat 64 (w * 8)).toNat = lay.outPtr.toNat + w * 8 := by
          rw [bv64_add_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hp.outNoWrap; omega),
              bv64_ofNat_toNat_of_lt (by omega)]
        have hdStep : ∀ (mCur : Mem) (d : Nat) (v : BitVec 64), 8 ≤ d → d ≤ 48 →
            readU64 (writeU64 mCur (lay.rsp0 - BitVec.ofNat 64 d) v) (lay.outPtr + BitVec.ofNat 64 (w * 8)) =
            readU64 mCur (lay.outPtr + BitVec.ofNat 64 (w * 8)) := by
          intro mCur d v hd8 hd48
          exact readU64_writeU64_disjoint mCur _ _ v
            (by rw [houtA]; have := hp.outNoWrap; omega)
            (by rw [hsub d hd48]; have := hp.rspMax; omega)
            (by rw [houtA, hsub d hd48]; have := hp.outStackDisj; have := hp.stackMin; have := hp.rspMin; omega)
        unfold saveCalleeSaved
        rw [hdStep _ 48 _ (by decide) (by decide), hdStep _ 40 _ (by decide) (by decide),
            hdStep _ 32 _ (by decide) (by decide), hdStep _ 24 _ (by decide) (by decide),
            hdStep _ 16 _ (by decide) (by decide), hdStep _ 8  _ (by decide) (by decide)]
      refine ⟨_, rfl, {
        pcEq := congrArg (· + 1) hsim.pcEq
        haltedEq := hsim.haltedEq
        depthEq := rfl
        peakEq := by rw [hsim.peakEq]
        depthBound := hle
        peakBound := Nat.max_le.mpr ⟨hsim.peakBound, hle⟩
        rdiA := by simp [updPicReg, hsim.rdiA]
        rdiB := by simp [updPicReg, hsim.rdiB]
        rsiA := by simp [updPicReg, hsim.rsiA]
        rsiB := by simp [updPicReg, hsim.rsiB]
        rspA := fun _ => by simp [updPicReg, hrspA]
        rspB := fun _ => by simp [updPicReg, hrspB]
        frameBaseA := fun _ => by simp [hrspA]
        frameBaseB := fun _ => by simp [hrspB]
        scalarRegsEq := fun r hr hinit => by
          have hneRsp : r ≠ .rsp := fun h => by subst h; cases hr
          have hneRbp : r ≠ .rbp := fun h => by subst h; cases hr
          simp [updPicReg, hneRsp, hneRbp]
          exact hsim.scalarRegsEq r hr hinit
        flagsEq := hsim.flagsEq
        outWordsEq := fun w hw hinit => by
          rw [hrspA, hrspB, houtSave layA sA.mem sA.regs w hpreA hw, houtSave layB sB.mem sB.regs w hpreB hw]
          exact hsim.outWordsEq w hw hinit
        spillsEq := fun _ _ hinit => by cases hinit
        savedCsB := fun _ => by rw [hrspB]; exact hSaveB.2.2
        csPreProA := fun h0 => by dsimp only at h0; omega
        csPreProB := fun h0 => by dsimp only at h0; omega
        retSlotA := by rw [hrspA]; exact hSaveA.2.1
        retSlotB := by rw [hrspB]; exact hSaveB.2.1
        frameA := by rw [hrspA]; exact hSaveA.1
        frameB := by rw [hrspB]; exact hSaveB.1
        haltedAbiB := fun hh => by rw [hnhB] at hh; cases hh
      }⟩
  | movImm dst imm =>
    simp only [stepPicInst] at hstepA ⊢
    cases htr
    cases hsc : isScalarPicReg dst with
    | false => rw [hsc] at hstepA; cases hstepA
    | true =>
      rw [hsc] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
      exact ⟨_, rfl, picRelocSim_updScalar hsim hnh hsc rfl (csSafe_imp hcsSafe)⟩
  | movRR dst src =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hsrcI : tr.regInit src with
    | false => rw [hsrcI] at htr; cases htr
    | true =>
      rw [hsrcI] at htr; cases htr
      cases hsc : (isScalarPicReg dst && isScalarPicReg src) with
      | false => rw [hsc] at hstepA; cases hstepA
      | true =>
        rw [hsc] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have ⟨hdst, hsrc⟩ := Bool.and_eq_true_iff.mp hsc
        exact ⟨_, rfl, picRelocSim_updScalar hsim hnh hdst (hsim.scalarRegsEq src hsrc hsrcI) (csSafe_imp hcsSafe)⟩
  | addRR dst src =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hi : (tr.regInit dst && tr.regInit src) with
    | false => rw [hi] at htr; cases htr
    | true =>
      rw [hi] at htr; cases htr
      have ⟨hdI, hsI⟩ := Bool.and_eq_true_iff.mp hi
      cases hsc : (isScalarPicReg dst && isScalarPicReg src) with
      | false => rw [hsc] at hstepA; cases hstepA
      | true =>
        rw [hsc] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have ⟨hdst, hsrc⟩ := Bool.and_eq_true_iff.mp hsc
        have heq : sB.regs dst + sB.regs src = sA.regs dst + sA.regs src := by
          rw [hsim.scalarRegsEq dst hdst hdI, hsim.scalarRegsEq src hsrc hsI]
        have hsim' := picRelocSim_updScalar hsim hnh hdst heq (csSafe_imp hcsSafe)
        have htrEq : { tr with regInit := fun r => if r == dst then true else tr.regInit r } = tr := by
          cases tr; congr 1; funext r
          by_cases h : r = dst
          · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hdI.symm
          · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
        rw [htrEq] at hsim'
        exact ⟨_, rfl, hsim'⟩
  | subRR dst src =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hi : (tr.regInit dst && tr.regInit src) with
    | false => rw [hi] at htr; cases htr
    | true =>
      rw [hi] at htr; cases htr
      have ⟨hdI, hsI⟩ := Bool.and_eq_true_iff.mp hi
      cases hsc : (isScalarPicReg dst && isScalarPicReg src) with
      | false => rw [hsc] at hstepA; cases hstepA
      | true =>
        rw [hsc] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have ⟨hdst, hsrc⟩ := Bool.and_eq_true_iff.mp hsc
        have heq : sB.regs dst - sB.regs src = sA.regs dst - sA.regs src := by
          rw [hsim.scalarRegsEq dst hdst hdI, hsim.scalarRegsEq src hsrc hsI]
        have hsim' := picRelocSim_updScalar hsim hnh hdst heq (csSafe_imp hcsSafe)
        have htrEq : { tr with regInit := fun r => if r == dst then true else tr.regInit r } = tr := by
          cases tr; congr 1; funext r
          by_cases h : r = dst
          · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hdI.symm
          · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
        rw [htrEq] at hsim'
        exact ⟨_, rfl, hsim'⟩
  | xorRR dst src =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hi : (tr.regInit dst && tr.regInit src) with
    | false => rw [hi] at htr; cases htr
    | true =>
      rw [hi] at htr; cases htr
      have ⟨hdI, hsI⟩ := Bool.and_eq_true_iff.mp hi
      cases hsc : (isScalarPicReg dst && isScalarPicReg src) with
      | false => rw [hsc] at hstepA; cases hstepA
      | true =>
        rw [hsc] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have ⟨hdst, hsrc⟩ := Bool.and_eq_true_iff.mp hsc
        have heq : sB.regs dst ^^^ sB.regs src = sA.regs dst ^^^ sA.regs src := by
          rw [hsim.scalarRegsEq dst hdst hdI, hsim.scalarRegsEq src hsrc hsI]
        have hsim' := picRelocSim_updScalar hsim hnh hdst heq (csSafe_imp hcsSafe)
        have htrEq : { tr with regInit := fun r => if r == dst then true else tr.regInit r } = tr := by
          cases tr; congr 1; funext r
          by_cases h : r = dst
          · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hdI.symm
          · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
        rw [htrEq] at hsim'
        exact ⟨_, rfl, hsim'⟩
  | addRI dst imm =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hdI : tr.regInit dst with
    | false => rw [hdI] at htr; cases htr
    | true =>
      rw [hdI] at htr; cases htr
      cases hdst : isScalarPicReg dst with
      | false => rw [hdst] at hstepA; cases hstepA
      | true =>
        rw [hdst] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have heq : sB.regs dst + imm = sA.regs dst + imm := by rw [hsim.scalarRegsEq dst hdst hdI]
        have hsim' := picRelocSim_updScalar hsim hnh hdst heq (csSafe_imp hcsSafe)
        have htrEq : { tr with regInit := fun r => if r == dst then true else tr.regInit r } = tr := by
          cases tr; congr 1; funext r
          by_cases h : r = dst
          · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hdI.symm
          · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
        rw [htrEq] at hsim'
        exact ⟨_, rfl, hsim'⟩
  | shlI dst sh =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hdI : tr.regInit dst with
    | false => rw [hdI] at htr; cases htr
    | true =>
      rw [hdI] at htr; cases htr
      cases hdst : isScalarPicReg dst with
      | false => rw [hdst] at hstepA; cases hstepA
      | true =>
        rw [hdst] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have heq : sB.regs dst <<< sh = sA.regs dst <<< sh := by rw [hsim.scalarRegsEq dst hdst hdI]
        have hsim' := picRelocSim_updScalar hsim hnh hdst heq (csSafe_imp hcsSafe)
        have htrEq : { tr with regInit := fun r => if r == dst then true else tr.regInit r } = tr := by
          cases tr; congr 1; funext r
          by_cases h : r = dst
          · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hdI.symm
          · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
        rw [htrEq] at hsim'
        exact ⟨_, rfl, hsim'⟩
  | cmpRR lhs rhs =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hi : (tr.regInit lhs && tr.regInit rhs) with
    | false => rw [hi] at htr; cases htr
    | true =>
      rw [hi] at htr; cases htr
      have ⟨hlI, hrI⟩ := Bool.and_eq_true_iff.mp hi
      cases hsc : (isScalarPicReg lhs && isScalarPicReg rhs) with
      | false => rw [hsc] at hstepA; cases hstepA
      | true =>
        rw [hsc] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have ⟨hlS, hrS⟩ := Bool.and_eq_true_iff.mp hsc
        have hfeq : picFlagsOfSub (sB.regs lhs) (sB.regs rhs) = picFlagsOfSub (sA.regs lhs) (sA.regs rhs) := by
          rw [hsim.scalarRegsEq lhs hlS hlI, hsim.scalarRegsEq rhs hrS hrI]
        exact ⟨_, rfl, picRelocSim_updFlags hsim hnh hfeq⟩
  | cmpRI lhs imm =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hlI : tr.regInit lhs with
    | false => rw [hlI] at htr; cases htr
    | true =>
      rw [hlI] at htr; cases htr
      cases hlS : isScalarPicReg lhs with
      | false => rw [hlS] at hstepA; cases hstepA
      | true =>
        rw [hlS] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have hfeq : picFlagsOfSub (sB.regs lhs) imm = picFlagsOfSub (sA.regs lhs) imm := by
          rw [hsim.scalarRegsEq lhs hlS hlI]
        exact ⟨_, rfl, picRelocSim_updFlags hsim hnh hfeq⟩
  | loadInU8 dst idxReg =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hiI : tr.regInit idxReg with
    | false => rw [hiI] at htr; cases htr
    | true =>
      rw [hiI] at htr; cases htr
      cases hsc : (isScalarPicReg dst && isScalarPicReg idxReg) with
      | false => rw [hsc] at hstepA; cases hstepA
      | true =>
        rw [hsc] at hstepA; simp only [↓reduceIte] at hstepA ⊢
        have ⟨hdst, hidxS⟩ := Bool.and_eq_true_iff.mp hsc
        have hidxEq : sB.regs idxReg = sA.regs idxReg := hsim.scalarRegsEq idxReg hidxS hiI
        cases hlt : decide ((sA.regs idxReg).toNat < inLen) with
        | false => rw [hlt] at hstepA; cases hstepA
        | true =>
          rw [hlt] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
          rw [hidxEq, hlt]; simp only [↓reduceIte]
          have hltN : (sA.regs idxReg).toNat < inLen := of_decide_eq_true hlt
          have hbA := input_byte_preserved hpreA hsim.frameA (sA.regs idxReg).toNat hltN
          have hbB := input_byte_preserved hpreB hsim.frameB (sA.regs idxReg).toNat hltN
          have hveq : BitVec.zeroExtend 64 (readU8 sB.mem (sB.regs .rsi + BitVec.ofNat 64 (sA.regs idxReg).toNat)).toBitVec =
              BitVec.zeroExtend 64 (readU8 sA.mem (sA.regs .rsi + BitVec.ofNat 64 (sA.regs idxReg).toNat)).toBitVec := by
            unfold readU8; rw [hsim.rsiA, hsim.rsiB, hbA, hbB]
          exact ⟨_, rfl, picRelocSim_updScalar hsim hnh hdst hveq (csSafe_imp hcsSafe)⟩
  | loadInDisp dst disp =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases htr
    cases hcond : (isScalarPicReg dst && decide (disp < inLen)) with
    | false => rw [hcond] at hstepA; cases hstepA
    | true =>
      rw [hcond] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
      simp only [↓reduceIte]
      have ⟨hdst, hltB⟩ := Bool.and_eq_true_iff.mp hcond
      have hltN : disp < inLen := of_decide_eq_true hltB
      have hbA := input_byte_preserved hpreA hsim.frameA disp hltN
      have hbB := input_byte_preserved hpreB hsim.frameB disp hltN
      have hveq : BitVec.zeroExtend 64 (readU8 sB.mem (sB.regs .rsi + BitVec.ofNat 64 disp)).toBitVec =
          BitVec.zeroExtend 64 (readU8 sA.mem (sA.regs .rsi + BitVec.ofNat 64 disp)).toBitVec := by
        unfold readU8; rw [hsim.rsiA, hsim.rsiB, hbA, hbB]
      exact ⟨_, rfl, picRelocSim_updScalar hsim hnh hdst hveq (csSafe_imp hcsSafe)⟩
  | storeOutU64 wordIdx src =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hsI : tr.regInit src with
    | false => rw [hsI] at htr; cases htr
    | true =>
      rw [hsI] at htr; cases htr
      cases hcond : (isScalarPicReg src && decide (wordIdx < 4)) with
      | false => rw [hcond] at hstepA; cases hstepA
      | true =>
        rw [hcond] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        simp only [↓reduceIte]
        have ⟨hsrcS, hwB⟩ := Bool.and_eq_true_iff.mp hcond
        have hwLt : wordIdx < 4 := of_decide_eq_true hwB
        have hvEq : sB.regs src = sA.regs src := hsim.scalarRegsEq src hsrcS hsI
        have houtAddr : ∀ (lay : RelocatableLayout) (w : Nat),
            ValidRelocatablePre lay inLen stackBound input → w < 4 →
            (lay.outPtr + BitVec.ofNat 64 (w * 8)).toNat = lay.outPtr.toNat + w * 8 := by
          intro lay w hp hw
          rw [bv64_add_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hp.outNoWrap; omega),
              bv64_ofNat_toNat_of_lt (by omega)]
        have hFrameStep : ∀ (lay : RelocatableLayout) (m : Mem) (v : BitVec 64),
            ValidRelocatablePre lay inLen stackBound input →
            memFramePreserved lay.mem0 m (writableRangesOf lay stackBound) →
            memFramePreserved lay.mem0 (writeU64 m (lay.outPtr + BitVec.ofNat 64 (wordIdx * 8)) v)
              (writableRangesOf lay stackBound) := by
          intro lay m v hp hf
          exact memFramePreserved_writeU64_in_range (r := outRangeOf lay) hf (by simp [writableRangesOf])
            (by unfold outRangeOf; dsimp only; have h32 : (32#64 : BitVec 64).toNat = 32 := rfl; rw [h32]; exact hp.outNoWrap)
            (by unfold outRangeOf; dsimp only; rw [houtAddr lay wordIdx hp hwLt]; omega)
            (by unfold outRangeOf; dsimp only; have h32 : (32#64 : BitVec 64).toNat = 32 := rfl; rw [h32, houtAddr lay wordIdx hp hwLt]; omega)
        have hDisjStk : ∀ (lay : RelocatableLayout) (m : Mem) (a v : BitVec 64),
            ValidRelocatablePre lay inLen stackBound input →
            lay.rsp0.toNat - stackBound ≤ a.toNat → a.toNat + 8 ≤ lay.rsp0.toNat + 8 →
            readU64 (writeU64 m (lay.outPtr + BitVec.ofNat 64 (wordIdx * 8)) v) a = readU64 m a := by
          intro lay m a v hp haLo haHi
          exact readU64_writeU64_disjoint m a _ v
            (by have := hp.rspMax; omega)
            (by rw [houtAddr lay wordIdx hp hwLt]; have := hp.outNoWrap; omega)
            (by rw [houtAddr lay wordIdx hp hwLt]; have := hp.outStackDisj; omega)
        have hsubStk : ∀ (lay : RelocatableLayout) (d : Nat),
            ValidRelocatablePre lay inLen stackBound input → d ≤ stackBound →
            (lay.rsp0 - BitVec.ofNat 64 d).toNat = lay.rsp0.toNat - d := by
          intro lay d hp hd
          have hsb64 : stackBound < 2 ^ 64 := by have := hp.stackMax; omega
          rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hp.rspMin; omega),
              bv64_ofNat_toNat_of_lt (by omega)]
        refine ⟨_, rfl, {
          pcEq := congrArg (· + 1) hsim.pcEq
          haltedEq := hsim.haltedEq
          depthEq := hsim.depthEq
          peakEq := hsim.peakEq
          depthBound := hsim.depthBound
          peakBound := hsim.peakBound
          rdiA := hsim.rdiA
          rdiB := hsim.rdiB
          rsiA := hsim.rsiA
          rsiB := hsim.rsiB
          rspA := hsim.rspA
          rspB := hsim.rspB
          frameBaseA := hsim.frameBaseA
          frameBaseB := hsim.frameBaseB
          scalarRegsEq := hsim.scalarRegsEq
          flagsEq := hsim.flagsEq
          outWordsEq := fun w hw hinit => by
            dsimp only at hinit
            rw [hsim.rdiA, hsim.rdiB]
            by_cases hweq : w = wordIdx
            · subst hweq; rw [readU64_writeU64_eq, readU64_writeU64_eq, hvEq]
            · simp only [beq_eq_false_iff_ne.mpr hweq, Bool.false_eq_true, ↓reduceIte] at hinit
              rw [readU64_writeU64_disjoint sB.mem _ _ _ (by rw [houtAddr layB w hpreB hw]; have := hpreB.outNoWrap; omega)
                    (by rw [houtAddr layB wordIdx hpreB hwLt]; have := hpreB.outNoWrap; omega)
                    (by rw [houtAddr layB w hpreB hw, houtAddr layB wordIdx hpreB hwLt]; omega),
                  readU64_writeU64_disjoint sA.mem _ _ _ (by rw [houtAddr layA w hpreA hw]; have := hpreA.outNoWrap; omega)
                    (by rw [houtAddr layA wordIdx hpreA hwLt]; have := hpreA.outNoWrap; omega)
                    (by rw [houtAddr layA w hpreA hw, houtAddr layA wordIdx hpreA hwLt]; omega)]
              exact hsim.outWordsEq w hw hinit
          spillsEq := fun slot hslot hinit => by
            dsimp only at hslot
            rw [hsim.rdiA, hsim.rdiB]
            have hsbA := hsim.depthBound
            have hslotAddr : ∀ (lay : RelocatableLayout), ValidRelocatablePre lay inLen stackBound input →
                (lay.rsp0 - 48#64 - BitVec.ofNat 64 ((slot + 1) * 8)).toNat =
                  lay.rsp0.toNat - 48 - (slot + 1) * 8 := by
              intro lay hp
              have h48 : (lay.rsp0 - 48#64).toNat = lay.rsp0.toNat - 48 := hsubStk lay 48 hp hp.stackMin
              have hsb64 : stackBound < 2 ^ 64 := by have := hp.stackMax; omega
              rw [bv64_sub_toNat_of_le (by rw [h48, bv64_ofNat_toNat_of_lt (by omega)]; have := hp.rspMin; omega),
                  h48, bv64_ofNat_toNat_of_lt (by omega)]
            rw [hDisjStk layB sB.mem _ _ hpreB (by rw [hslotAddr layB hpreB]; omega) (by rw [hslotAddr layB hpreB]; have := hpreB.rspMin; omega),
                hDisjStk layA sA.mem _ _ hpreA (by rw [hslotAddr layA hpreA]; omega) (by rw [hslotAddr layA hpreA]; have := hpreA.rspMin; omega)]
            exact hsim.spillsEq slot hslot hinit
          savedCsB := fun hd48 => by
            have hcs := hsim.savedCsB hd48
            rw [hsim.rdiB]
            have hcsStep : ∀ d : Nat, 8 ≤ d → d ≤ 48 →
                readU64 (writeU64 sB.mem (layB.outPtr + BitVec.ofNat 64 (wordIdx * 8)) (sB.regs src))
                  (layB.rsp0 - BitVec.ofNat 64 d) = readU64 sB.mem (layB.rsp0 - BitVec.ofNat 64 d) := by
              intro d hd8 hd48'
              have hd := hsubStk layB d hpreB (Nat.le_trans hd48' hpreB.stackMin)
              exact hDisjStk layB sB.mem _ _ hpreB (by rw [hd]; have := hpreB.stackMin; omega)
                (by rw [hd]; have := hpreB.rspMin; have := hpreB.stackMin; omega)
            rw [hcsStep 8 (by decide) (by decide), hcsStep 16 (by decide) (by decide),
                hcsStep 24 (by decide) (by decide), hcsStep 32 (by decide) (by decide),
                hcsStep 40 (by decide) (by decide), hcsStep 48 (by decide) (by decide)]
            exact hcs
          csPreProA := hsim.csPreProA
          csPreProB := hsim.csPreProB
          retSlotA := by
            rw [hsim.rdiA]
            exact hDisjStk layA sA.mem _ _ hpreA (by omega) (Nat.le_refl _) |>.trans hsim.retSlotA
          retSlotB := by
            rw [hsim.rdiB]
            exact hDisjStk layB sB.mem _ _ hpreB (by omega) (Nat.le_refl _) |>.trans hsim.retSlotB
          frameA := by rw [hsim.rdiA]; exact hFrameStep layA sA.mem (sA.regs src) hpreA hsim.frameA
          frameB := by rw [hsim.rdiB]; exact hFrameStep layB sB.mem (sB.regs src) hpreB hsim.frameB
          haltedAbiB := fun hh => by rw [hnhB] at hh; cases hh
        }⟩
  | storeSpill slotIdx src =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hsI : tr.regInit src with
    | false => rw [hsI] at htr; cases htr
    | true =>
      rw [hsI] at htr; cases htr
      cases hcond : (isScalarPicReg src && decide (48 + (slotIdx + 1) * 8 ≤ sA.stackDepth)) with
      | false => rw [hcond] at hstepA; cases hstepA
      | true =>
        rw [hcond] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have hcondB : (isScalarPicReg src && decide (48 + (slotIdx + 1) * 8 ≤ sB.stackDepth)) = true := by
          rw [hsim.depthEq]; exact hcond
        simp only [hcondB, ↓reduceIte]
        have ⟨hsrcS, hspB⟩ := Bool.and_eq_true_iff.mp hcond
        have hspLe : 48 + (slotIdx + 1) * 8 ≤ sA.stackDepth := of_decide_eq_true hspB
        have hsbA := hsim.depthBound
        have hd48A : sA.stackDepth ≥ 48 := by omega
        have hd48B : sB.stackDepth ≥ 48 := by rw [hsim.depthEq]; omega
        have hfbA : sA.frameBase = layA.rsp0 - 48#64 := hsim.frameBaseA hd48A
        have hfbB : sB.frameBase = layB.rsp0 - 48#64 := hsim.frameBaseB hd48B
        have hvEq : sB.regs src = sA.regs src := hsim.scalarRegsEq src hsrcS hsI
        have hslotAddr : ∀ (lay : RelocatableLayout) (sl : Nat),
            ValidRelocatablePre lay inLen stackBound input → 48 + (sl + 1) * 8 ≤ stackBound →
            (lay.rsp0 - 48#64 - BitVec.ofNat 64 ((sl + 1) * 8)).toNat =
              lay.rsp0.toNat - 48 - (sl + 1) * 8 := by
          intro lay sl hp hsl
          have hsb64 : stackBound < 2 ^ 64 := by have := hp.stackMax; omega
          have h48 : (lay.rsp0 - 48#64).toNat = lay.rsp0.toNat - 48 := by
            rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hp.stackMin; have := hp.rspMin; omega),
                bv64_ofNat_toNat_of_lt (by omega)]
          rw [bv64_sub_toNat_of_le (by rw [h48, bv64_ofNat_toNat_of_lt (by omega)]; have := hp.rspMin; omega),
              h48, bv64_ofNat_toNat_of_lt (by omega)]
        have hFrameSpill : ∀ (lay : RelocatableLayout) (m : Mem) (v : BitVec 64),
            ValidRelocatablePre lay inLen stackBound input →
            memFramePreserved lay.mem0 m (writableRangesOf lay stackBound) →
            memFramePreserved lay.mem0 (writeU64 m (lay.rsp0 - 48#64 - BitVec.ofNat 64 ((slotIdx + 1) * 8)) v)
              (writableRangesOf lay stackBound) := by
          intro lay m v hp hf
          have hsb64 : stackBound < 2 ^ 64 := by have := hp.stackMax; omega
          have hsb864 : stackBound + 8 < 2 ^ 64 := by have := hp.stackMax; omega
          have hbase : (stackRangeOf lay stackBound).1.toNat = lay.rsp0.toNat - stackBound := by
            unfold stackRangeOf
            rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt hsb64]; exact hp.rspMin),
                bv64_ofNat_toNat_of_lt hsb64]
          have hlen : (stackRangeOf lay stackBound).2.toNat = stackBound + 8 := by
            unfold stackRangeOf; exact bv64_ofNat_toNat_of_lt hsb864
          exact memFramePreserved_writeU64_in_range (r := stackRangeOf lay stackBound) hf (by simp [writableRangesOf])
            (by rw [hbase, hlen]; have := hp.rspMin; have := hp.rspMax; omega)
            (by rw [hbase, hslotAddr lay slotIdx hp (by omega)]; omega)
            (by rw [hbase, hlen, hslotAddr lay slotIdx hp (by omega)]; have := hp.rspMin; omega)
        have hDisjAbove48 : ∀ (lay : RelocatableLayout) (m : Mem) (a v : BitVec 64),
            ValidRelocatablePre lay inLen stackBound input →
            lay.rsp0.toNat - 48 ≤ a.toNat → a.toNat + 8 ≤ lay.rsp0.toNat + 8 →
            readU64 (writeU64 m (lay.rsp0 - 48#64 - BitVec.ofNat 64 ((slotIdx + 1) * 8)) v) a = readU64 m a := by
          intro lay m a v hp haLo haHi
          exact readU64_writeU64_disjoint m a _ v
            (by have := hp.rspMax; omega)
            (by rw [hslotAddr lay slotIdx hp (by omega)]; have := hp.rspMax; omega)
            (by rw [hslotAddr lay slotIdx hp (by omega)]; have := hp.rspMin; omega)
        have hDisjOut : ∀ (lay : RelocatableLayout) (m : Mem) (w : Nat) (v : BitVec 64),
            ValidRelocatablePre lay inLen stackBound input → w < 4 →
            readU64 (writeU64 m (lay.rsp0 - 48#64 - BitVec.ofNat 64 ((slotIdx + 1) * 8)) v)
              (lay.outPtr + BitVec.ofNat 64 (w * 8)) = readU64 m (lay.outPtr + BitVec.ofNat 64 (w * 8)) := by
          intro lay m w v hp hw
          have ho : (lay.outPtr + BitVec.ofNat 64 (w * 8)).toNat = lay.outPtr.toNat + w * 8 := by
            rw [bv64_add_toNat_of_lt (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hp.outNoWrap; omega),
                bv64_ofNat_toNat_of_lt (by omega)]
          exact readU64_writeU64_disjoint m _ _ v
            (by rw [ho]; have := hp.outNoWrap; omega)
            (by rw [hslotAddr lay slotIdx hp (by omega)]; have := hp.rspMax; omega)
            (by rw [ho, hslotAddr lay slotIdx hp (by omega)]; have := hp.outStackDisj; have := hp.rspMin; omega)
        refine ⟨_, rfl, {
          pcEq := congrArg (· + 1) hsim.pcEq
          haltedEq := hsim.haltedEq
          depthEq := hsim.depthEq
          peakEq := hsim.peakEq
          depthBound := hsim.depthBound
          peakBound := hsim.peakBound
          rdiA := hsim.rdiA
          rdiB := hsim.rdiB
          rsiA := hsim.rsiA
          rsiB := hsim.rsiB
          rspA := hsim.rspA
          rspB := hsim.rspB
          frameBaseA := hsim.frameBaseA
          frameBaseB := hsim.frameBaseB
          scalarRegsEq := hsim.scalarRegsEq
          flagsEq := hsim.flagsEq
          outWordsEq := fun w hw hinit => by
            rw [hfbA, hfbB, hDisjOut layB sB.mem w _ hpreB hw, hDisjOut layA sA.mem w _ hpreA hw]
            exact hsim.outWordsEq w hw hinit
          spillsEq := fun slot hslot hinit => by
            dsimp only at hslot hinit
            rw [hfbA, hfbB]
            by_cases hseq : slot = slotIdx
            · subst hseq; rw [readU64_writeU64_eq, readU64_writeU64_eq, hvEq]
            · simp only [beq_eq_false_iff_ne.mpr hseq, Bool.false_eq_true, ↓reduceIte] at hinit
              rw [readU64_writeU64_disjoint sB.mem _ _ _
                    (by rw [hslotAddr layB slot hpreB (by omega)]; have := hpreB.rspMax; omega)
                    (by rw [hslotAddr layB slotIdx hpreB (by omega)]; have := hpreB.rspMax; omega)
                    (by rw [hslotAddr layB slot hpreB (by omega), hslotAddr layB slotIdx hpreB (by omega)]; have := hpreB.rspMin; omega),
                  readU64_writeU64_disjoint sA.mem _ _ _
                    (by rw [hslotAddr layA slot hpreA (by omega)]; have := hpreA.rspMax; omega)
                    (by rw [hslotAddr layA slotIdx hpreA (by omega)]; have := hpreA.rspMax; omega)
                    (by rw [hslotAddr layA slot hpreA (by omega), hslotAddr layA slotIdx hpreA (by omega)]; have := hpreA.rspMin; omega)]
              exact hsim.spillsEq slot hslot hinit
          savedCsB := fun hd => by
            have hcs := hsim.savedCsB hd
            rw [hfbB]
            have hcsStep : ∀ d : Nat, 8 ≤ d → d ≤ 48 →
                readU64 (writeU64 sB.mem (layB.rsp0 - 48#64 - BitVec.ofNat 64 ((slotIdx + 1) * 8)) (sB.regs src))
                  (layB.rsp0 - BitVec.ofNat 64 d) = readU64 sB.mem (layB.rsp0 - BitVec.ofNat 64 d) := by
              intro d hd8 hd48'
              have hdSub : (layB.rsp0 - BitVec.ofNat 64 d).toNat = layB.rsp0.toNat - d := by
                rw [bv64_sub_toNat_of_le (by rw [bv64_ofNat_toNat_of_lt (by omega)]; have := hpreB.stackMin; have := hpreB.rspMin; omega),
                    bv64_ofNat_toNat_of_lt (by omega)]
              exact hDisjAbove48 layB sB.mem _ _ hpreB (by rw [hdSub]; omega) (by rw [hdSub]; have := hpreB.rspMin; have := hpreB.stackMin; omega)
            rw [hcsStep 8 (by decide) (by decide), hcsStep 16 (by decide) (by decide),
                hcsStep 24 (by decide) (by decide), hcsStep 32 (by decide) (by decide),
                hcsStep 40 (by decide) (by decide), hcsStep 48 (by decide) (by decide)]
            exact hcs
          csPreProA := hsim.csPreProA
          csPreProB := hsim.csPreProB
          retSlotA := by rw [hfbA]; exact (hDisjAbove48 layA sA.mem _ _ hpreA (by omega) (Nat.le_refl _)).trans hsim.retSlotA
          retSlotB := by rw [hfbB]; exact (hDisjAbove48 layB sB.mem _ _ hpreB (by omega) (Nat.le_refl _)).trans hsim.retSlotB
          frameA := by rw [hfbA]; exact hFrameSpill layA sA.mem (sA.regs src) hpreA hsim.frameA
          frameB := by rw [hfbB]; exact hFrameSpill layB sB.mem (sB.regs src) hpreB hsim.frameB
          haltedAbiB := fun hh => by rw [hnhB] at hh; cases hh
        }⟩
  | loadSpill dst slotIdx =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hspI : tr.spillInit slotIdx with
    | false => rw [hspI] at htr; cases htr
    | true =>
      rw [hspI] at htr; cases htr
      cases hcond : (isScalarPicReg dst && decide (48 + (slotIdx + 1) * 8 ≤ sA.stackDepth)) with
      | false => rw [hcond] at hstepA; cases hstepA
      | true =>
        rw [hcond] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have hcondB : (isScalarPicReg dst && decide (48 + (slotIdx + 1) * 8 ≤ sB.stackDepth)) = true := by
          rw [hsim.depthEq]; exact hcond
        simp only [hcondB, ↓reduceIte]
        have ⟨hdst, hspB⟩ := Bool.and_eq_true_iff.mp hcond
        have hspLe : 48 + (slotIdx + 1) * 8 ≤ sA.stackDepth := of_decide_eq_true hspB
        have hfbA := hsim.frameBaseA (by omega)
        have hfbB := hsim.frameBaseB (by rw [hsim.depthEq]; omega)
        have hveq : readU64 sB.mem (sB.frameBase - BitVec.ofNat 64 ((slotIdx + 1) * 8)) =
            readU64 sA.mem (sA.frameBase - BitVec.ofNat 64 ((slotIdx + 1) * 8)) := by
          rw [hfbA, hfbB]
          exact hsim.spillsEq slotIdx hspLe hspI
        exact ⟨_, rfl, picRelocSim_updScalar hsim hnh hdst hveq (csSafe_imp hcsSafe)⟩
  | jmp target =>
    cases htr; cases hstepA
    exact ⟨_, rfl, picRelocSim_jmp hsim hnh rfl⟩
  | je target =>
    simp only [stepInitTracker] at htr
    cases hfI : tr.flagsInit with
    | false => rw [hfI] at htr; cases htr
    | true =>
      rw [hfI] at htr; cases htr; cases hstepA
      have hfeq := hsim.flagsEq hfI
      exact ⟨_, rfl, picRelocSim_jmp hsim hnh (by rw [hfeq, hsim.pcEq])⟩
  | jne target =>
    simp only [stepInitTracker] at htr
    cases hfI : tr.flagsInit with
    | false => rw [hfI] at htr; cases htr
    | true =>
      rw [hfI] at htr; cases htr; cases hstepA
      have hfeq := hsim.flagsEq hfI
      exact ⟨_, rfl, picRelocSim_jmp hsim hnh (by rw [hfeq, hsim.pcEq])⟩
  | jb target =>
    simp only [stepInitTracker] at htr
    cases hfI : tr.flagsInit with
    | false => rw [hfI] at htr; cases htr
    | true =>
      rw [hfI] at htr; cases htr; cases hstepA
      have hfeq := hsim.flagsEq hfI
      exact ⟨_, rfl, picRelocSim_jmp hsim hnh (by rw [hfeq, hsim.pcEq])⟩
  | jae target =>
    simp only [stepInitTracker] at htr
    cases hfI : tr.flagsInit with
    | false => rw [hfI] at htr; cases htr
    | true =>
      rw [hfI] at htr; cases htr; cases hstepA
      have hfeq := hsim.flagsEq hfI
      exact ⟨_, rfl, picRelocSim_jmp hsim hnh (by rw [hfeq, hsim.pcEq])⟩
  | epilogueRet =>
    simp only [stepInitTracker] at htr; simp only [stepPicInst] at hstepA ⊢
    cases hraxI : tr.regInit .rax with
    | false => rw [hraxI] at htr; cases htr
    | true =>
      rw [hraxI] at htr; cases htr
      cases h48 : decide (48 ≤ sA.stackDepth) with
      | false => rw [h48] at hstepA; cases hstepA
      | true =>
        rw [h48] at hstepA; simp only [↓reduceIte, Option.some.injEq] at hstepA; subst hstepA
        have h48B : decide (48 ≤ sB.stackDepth) = true := by rw [hsim.depthEq]; exact h48
        simp only [h48B, ↓reduceIte]
        have hd48A : sA.stackDepth ≥ 48 := of_decide_eq_true h48
        have hd48B : sB.stackDepth ≥ 48 := by rw [hsim.depthEq]; exact hd48A
        have hrsp0A : sA.frameBase + 48#64 = layA.rsp0 := by
          rw [hsim.frameBaseA hd48A]; exact BitVec.sub_add_cancel _ _
        have hrsp0B : sB.frameBase + 48#64 = layB.rsp0 := by
          rw [hsim.frameBaseB hd48B]; exact BitVec.sub_add_cancel _ _
        have hcsB := hsim.savedCsB hd48B
        have hrestB : ∀ r : PicReg, isCalleeSavedReg r = true →
            updPicReg (restoreCalleeSaved sB.mem (sB.frameBase + 48#64) sB.regs) .rsp
              (sB.frameBase + 48#64 + 8#64) r = layB.initRegs r := by
          intro r hr
          rw [hrsp0B]
          cases r with
          | rbx => simp only [updPicReg, restoreCalleeSaved]; exact hcsB.1
          | rbp => simp only [updPicReg, restoreCalleeSaved]; exact hcsB.2.1
          | r12 => simp only [updPicReg, restoreCalleeSaved]; exact hcsB.2.2.1
          | r13 => simp only [updPicReg, restoreCalleeSaved]; exact hcsB.2.2.2.1
          | r14 => simp only [updPicReg, restoreCalleeSaved]; exact hcsB.2.2.2.2.1
          | r15 => simp only [updPicReg, restoreCalleeSaved]; exact hcsB.2.2.2.2.2
          | _ => cases hr
        refine ⟨_, rfl, {
          pcEq := hsim.pcEq
          haltedEq := rfl
          depthEq := rfl
          peakEq := hsim.peakEq
          depthBound := Nat.zero_le _
          peakBound := hsim.peakBound
          rdiA := by simp [updPicReg, restoreCalleeSaved, hsim.rdiA]
          rdiB := by simp [updPicReg, restoreCalleeSaved, hsim.rdiB]
          rsiA := by simp [updPicReg, restoreCalleeSaved, hsim.rsiA]
          rsiB := by simp [updPicReg, restoreCalleeSaved, hsim.rsiB]
          rspA := fun h => by cases h
          rspB := fun h => by cases h
          frameBaseA := fun h => by dsimp only at h; omega
          frameBaseB := fun h => by dsimp only at h; omega
          scalarRegsEq := fun r _ hinit => by
            have hrax : r = .rax := beq_iff_eq.mp hinit
            subst hrax
            simp only [updPicReg, restoreCalleeSaved]
            exact hsim.scalarRegsEq .rax rfl hraxI
          flagsEq := hsim.flagsEq
          outWordsEq := hsim.outWordsEq
          spillsEq := fun _ h => by dsimp only at h; omega
          savedCsB := fun h => by dsimp only at h; omega
          csPreProA := fun _ hh => by cases hh
          csPreProB := fun _ hh => by cases hh
          retSlotA := hsim.retSlotA
          retSlotB := hsim.retSlotB
          frameA := hsim.frameA
          frameB := hsim.frameB
          haltedAbiB := fun _ => ⟨by rw [hrsp0B]; exact hsim.retSlotB,
            by simp [updPicReg, hrsp0B], rfl, hrestB⟩
        }⟩

/-! ============================================================================
    SECTION 4: Multi-Step Relocation & Universal ABI Wrapper Soundness
    ============================================================================ -/

/-- Entry states `mkPicInitState layA op inLen` and `mkPicInitState layB op inLen` satisfy
`PicRelocSim` for ANY two valid disjoint layouts `layA`, `layB`! -/
private theorem mkPicInitState_reloc_sim
    {layA layB : RelocatableLayout} {inLen stackBound : Nat} {input : List UInt8}
    (op : BitVec 64)
    (hpreA : ValidRelocatablePre layA inLen stackBound input)
    (hpreB : ValidRelocatablePre layB inLen stackBound input) :
    PicRelocSim layA layB inLen stackBound entryInitTracker
      (mkPicInitState layA op inLen) (mkPicInitState layB op inLen) := by
  exact {
    pcEq := rfl
    haltedEq := rfl
    depthEq := rfl
    peakEq := rfl
    depthBound := Nat.zero_le _
    peakBound := Nat.zero_le _
    rdiA := rfl
    rdiB := rfl
    rsiA := rfl
    rsiB := rfl
    rspA := fun _ => by simp [mkPicInitState]
    rspB := fun _ => by simp [mkPicInitState]
    frameBaseA := fun h => by cases h
    frameBaseB := fun h => by cases h
    scalarRegsEq := fun r _ hinit => by
      unfold entryInitTracker at hinit
      dsimp only at hinit
      cases r <;> first | rfl | cases hinit
    flagsEq := fun h => by cases h
    outWordsEq := fun _ _ h => by cases h
    spillsEq := fun _ h => by cases h
    savedCsB := fun h => by cases h
    csPreProA := fun _ _ r hr => by cases r <;> first | rfl | cases hr
    csPreProB := fun _ _ r hr => by cases r <;> first | rfl | cases hr
    retSlotA := hpreA.retAddrStored
    retSlotB := hpreB.retAddrStored
    frameA := fun _ _ => rfl
    frameB := fun _ _ => rfl
    haltedAbiB := fun h => by cases h
  }

/-- Multi-step induction lifting `stepPicInst_reloc_sim` across arbitrary `fuel : Nat`. -/
private theorem execPicSafeLoop_reloc_sim
    (prog : List PicInst) (layA layB : RelocatableLayout)
    (inLen stackBound : Nat) (input : List UInt8)
    (hpreA : ValidRelocatablePre layA inLen stackBound input)
    (hpreB : ValidRelocatablePre layB inLen stackBound input) :
    ∀ (fuel : Nat) (tr trFin : InitTracker) (sA sAFin sB : PicMachineState),
      PicRelocSim layA layB inLen stackBound tr sA sB →
      execPicSafeLoop prog inLen stackBound fuel tr sA = some (trFin, sAFin) →
      ∃ sBFin : PicMachineState,
        execPicLoop prog inLen stackBound fuel sB = some sBFin ∧
        sBFin.halted = true ∧
        PicRelocSim layA layB inLen stackBound trFin sAFin sBFin := by
  intro fuel
  induction fuel with
  | zero =>
    intro tr trFin sA sAFin sB hsim hexec
    unfold execPicSafeLoop at hexec
    cases hh : sA.halted with
    | false => rw [hh] at hexec; cases hexec
    | true =>
      rw [hh] at hexec; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
      rcases hexec with ⟨rfl, rfl⟩
      have hhB : sB.halted = true := hsim.haltedEq.trans hh
      exact ⟨sB, by simp [execPicLoop, hhB], hhB, hsim⟩
  | succ n ih =>
    intro tr trFin sA sAFin sB hsim hexec
    unfold execPicSafeLoop at hexec
    cases hh : sA.halted with
    | true =>
      rw [hh] at hexec; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
      rcases hexec with ⟨rfl, rfl⟩
      have hhB : sB.halted = true := hsim.haltedEq.trans hh
      exact ⟨sB, by simp [execPicLoop, hhB], hhB, hsim⟩
    | false =>
      rw [hh] at hexec
      simp only [Bool.false_eq_true, ↓reduceIte] at hexec
      cases hget : prog[sA.pc]? with
      | none => rw [hget] at hexec; cases hexec
      | some inst =>
        rw [hget] at hexec
        dsimp only at hexec
        cases hcs : instCalleeSaveSafe sA.stackDepth inst with
        | false => rw [hcs] at hexec; cases hexec
        | true =>
          rw [hcs] at hexec
          simp only [↓reduceIte] at hexec
          cases htr : stepInitTracker inst tr with
          | none => rw [htr] at hexec; cases hexec
          | some tr' =>
            rw [htr] at hexec
            cases hst : stepPicInst inLen stackBound inst sA with
            | none => rw [hst] at hexec; cases hexec
            | some sA' =>
              rw [hst] at hexec
              rcases stepPicInst_reloc_sim hpreA hpreB hsim hh hcs htr hst with ⟨sB', hstB, hsim'⟩
              rcases ih tr' trFin sA' sAFin sB' hsim' hexec with ⟨sBFin, hexecB, hhFin, hsimFin⟩
              refine ⟨sBFin, ?_, hhFin, hsimFin⟩
              have hhB : sB.halted = false := hsim.haltedEq.trans hh
              simp only [execPicLoop, hhB, Bool.false_eq_true, ↓reduceIte, hsim.pcEq, hget, hstB]
              exact hexecB

/-- **Main Relocation Theorem (`pic_parser_relocation_sound`)**:
For ANY PIC parser program `prog`, ANY `(op, input)`, and ANY two valid disjoint relocatable
layouts `layA` and `layB` (arbitrary `outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0`),
if safe tracked execution succeeds on `layA` producing `(trFin, sAFin)`, then relocated
execution `execPicParserRelocated prog layB inLen stackBound op fuel` succeeds with `some sBFin`
preserving exact `RAX`, exact written output words, full SysV ABI restoration, and caller memory
frame isolation! -/
theorem pic_parser_relocation_sound
    (prog : List PicInst) (layA layB : RelocatableLayout)
    (inLen stackBound : Nat) (input : List UInt8) (op : BitVec 64) (fuel : Nat)
    (trFin : InitTracker) (sAFin : PicMachineState)
    (hpreA : ValidRelocatablePre layA inLen stackBound input)
    (hpreB : ValidRelocatablePre layB inLen stackBound input)
    (hSafeA : execPicSafe prog layA inLen stackBound op fuel = some (trFin, sAFin))
    (hRaxInit : trFin.regInit .rax = true) :
    ∃ sBFin : PicMachineState,
      execPicParserRelocated prog layB inLen stackBound op fuel = some sBFin ∧
      sBFin.halted = true ∧
      sBFin.regs .rax = sAFin.regs .rax ∧
      (∀ w : Nat, w < 4 → trFin.outInit w = true →
        readU64 sBFin.mem (layB.outPtr + BitVec.ofNat 64 (w * 8)) =
        readU64 sAFin.mem (layA.outPtr + BitVec.ofNat 64 (w * 8))) ∧
      sBFin.retPc = layB.retAddr ∧
      sBFin.regs .rsp = layB.rsp0 + 8#64 ∧
      sBFin.stackDepth = 0 ∧
      sBFin.peakStack ≤ stackBound ∧
      (∀ r : PicReg, isCalleeSavedReg r = true → sBFin.regs r = layB.initRegs r) ∧
      memFramePreserved layB.mem0 sBFin.mem (writableRangesOf layB stackBound) := by
  have hsim0 := mkPicInitState_reloc_sim op hpreA hpreB
  rcases execPicSafeLoop_reloc_sim prog layA layB inLen stackBound input hpreA hpreB
      fuel entryInitTracker trFin (mkPicInitState layA op inLen) sAFin (mkPicInitState layB op inLen)
      hsim0 hSafeA with ⟨sBFin, hexecB, hhB, hsimFin⟩
  have ⟨hRet, hRsp, hDep, hCs⟩ := hsimFin.haltedAbiB hhB
  exact ⟨sBFin, hexecB, hhB,
    hsimFin.scalarRegsEq .rax rfl hRaxInit,
    hsimFin.outWordsEq,
    hRet, hRsp, hDep,
    by rw [hsimFin.peakEq]; exact hsimFin.peakBound,
    hCs, hsimFin.frameB⟩

/-- Canonical fixed ABI harness matching `NobleFullParserExecution.entry`
(`rdi = 0x10000`, `rsi = 0x20000`, `rsp0 = 0x80008`, `retAddr = 0x90000`, `0xAA` canary fill). -/
def canonicalFixedLayout (input : List UInt8) : RelocatableLayout where
  outPtr    := 0x10000#64
  inPtr     := 0x20000#64
  rsp0      := 0x80008#64
  retAddr   := 0x90000#64
  initRegs  := fun r =>
    match r with
    | .rax => 0xa5#64 | .rbx => 1#64 | .rbp => 2#64 | .r8 => 3#64
    | .r9  => 4#64    | .r10 => 5#64 | .r11 => 6#64 | .r12 => 7#64
    | .r13 => 8#64    | .r14 => 9#64 | .r15 => 10#64 | _ => 0#64
  initFlags := { zf := false, sf := false, of := false, cf := false }
  mem0      := writeU64 (fun a => input.getD (a - 0x20000#64).toNat 0xaa) 0x80008#64 0x90000#64

/-- **Universal ABI Wrapper Soundness (`pic_parser_universal_abi_wrapper_sound`)**:
Lifts ANY canonical fixed-harness parser theorem (`0x10000`/`0x20000`/`0x80008`/`0x90000`/`0xAA`)
to **ALL valid disjoint relocatable layouts `(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)`**,
preserving exact `RAX`, all 4 output words, SysV ABI restoration, and caller frame isolation! -/
theorem pic_parser_universal_abi_wrapper_sound
    (prog : List PicInst) (inLen stackBound : Nat) (input : List UInt8)
    (op expectedRax w0 w1 w2 w3 : BitVec 64) (fuel : Nat)
    (trFin : InitTracker) (sCanon : PicMachineState)
    (hCanonPre : ValidRelocatablePre (canonicalFixedLayout input) inLen stackBound input)
    (hCanonExec : execPicSafe prog (canonicalFixedLayout input) inLen stackBound op fuel = some (trFin, sCanon))
    (hRaxInit : trFin.regInit .rax = true)
    (hAllOutInit : trFin.outInit 0 = true ∧ trFin.outInit 1 = true ∧ trFin.outInit 2 = true ∧ trFin.outInit 3 = true)
    (hCanonRax : sCanon.regs .rax = expectedRax)
    (hCanonOut :
      readU64 sCanon.mem 0x10000#64 = w0 ∧
      readU64 sCanon.mem 0x10008#64 = w1 ∧
      readU64 sCanon.mem 0x10010#64 = w2 ∧
      readU64 sCanon.mem 0x10018#64 = w3) :
    ∀ (lay : RelocatableLayout),
      ValidRelocatablePre lay inLen stackBound input →
      ∃ sFin : PicMachineState,
        execPicParserRelocated prog lay inLen stackBound op fuel = some sFin ∧
        sFin.halted = true ∧
        sFin.regs .rax = expectedRax ∧
        readU64 sFin.mem (lay.outPtr + 0#64)  = w0 ∧
        readU64 sFin.mem (lay.outPtr + 8#64)  = w1 ∧
        readU64 sFin.mem (lay.outPtr + 16#64) = w2 ∧
        readU64 sFin.mem (lay.outPtr + 24#64) = w3 ∧
        sFin.retPc = lay.retAddr ∧
        sFin.regs .rsp = lay.rsp0 + 8#64 ∧
        sFin.stackDepth = 0 ∧
        sFin.peakStack ≤ stackBound ∧
        (∀ r : PicReg, isCalleeSavedReg r = true → sFin.regs r = lay.initRegs r) ∧
        memFramePreserved lay.mem0 sFin.mem (writableRangesOf lay stackBound) := by
  intro lay hPre
  rcases pic_parser_relocation_sound prog (canonicalFixedLayout input) lay inLen stackBound input
      op fuel trFin sCanon hCanonPre hPre hCanonExec hRaxInit with
      ⟨sFin, hexec, hh, hrax, hout, hret, hrsp, hdep, hpeak, hcs, hframe⟩
  refine ⟨sFin, hexec, hh, hrax.trans hCanonRax, ?_, ?_, ?_, ?_, hret, hrsp, hdep, hpeak, hcs, hframe⟩
  · exact (hout 0 (by decide) hAllOutInit.1).trans hCanonOut.1
  · exact (hout 1 (by decide) hAllOutInit.2.1).trans hCanonOut.2.1
  · exact (hout 2 (by decide) hAllOutInit.2.2.1).trans hCanonOut.2.2.1
  · exact (hout 3 (by decide) hAllOutInit.2.2.2).trans hCanonOut.2.2.2

/-! ============================================================================
    SECTION 5: Constructive Non-Vacuity at TWO Distinct Disjoint Layouts
               & Overlapping-Layout Negative Control
    ============================================================================ -/

/-- Concrete PIC protocol header parser program (16-byte local spill frame, uses callee-saved
`rbx` & `r12`, loads input header bytes `0` and `1`, spills/reloads across stack, writes all
4 output words `[out+0..out+24]`, returns `rax = 0`). -/
def samplePicParserProg : List PicInst :=
  [ .prologue 16,             -- 0: save callee-saved (48 B) + 16 B locals = 64 B stack
    .cmpRI .rcx 2#64,         -- 1: check inLen >= 2
    .jb 13,                   -- 2: if inLen < 2, jump to reject
    .loadInDisp .rbx 0,       -- 3: rbx := in[0] (clobbers callee-saved rbx!)
    .loadInDisp .r12 1,       -- 4: r12 := in[1] (clobbers callee-saved r12!)
    .storeSpill 0 .rbx,       -- 5: spill rbx to [rbp - 8]
    .loadSpill .rax 0,        -- 6: reload rax from [rbp - 8]
    .addRR .rax .r12,         -- 7: rax := in[0] + in[1] (checksum word)
    .storeOutU64 0 .rdx,      -- 8: out[0] := op
    .storeOutU64 1 .rcx,      -- 9: out[1] := inLen
    .storeOutU64 2 .rbx,      -- 10: out[2] := in[0]
    .storeOutU64 3 .rax,      -- 11: out[3] := in[0] + in[1]
    .movImm .rax 0#64,        -- 12: rc := 0 (OK)
    .epilogueRet ]            -- 13: restore callee-saved + ret

/-- Concrete 4-byte protocol packet input ("GET "). -/
def sampleInput : List UInt8 := [0x47, 0x45, 0x54, 0x20]

/-- Layout 1: Canonical low memory (`0x10000`/`0x20000`/`0x80008`/`0x90000`, `0xAA` fill). -/
def layoutLow : RelocatableLayout :=
  canonicalFixedLayout sampleInput

/-- Layout 2: Completely disjoint high 64-bit address layout
(`outPtr = 0x7fff10000000`, `inPtr = 0x7fff20000000`, `rsp0 = 0x7fff80000008`,
`retAddr = 0x555500401234`, `0x55` memory fill, inverted `initFlags`, distinct `initRegs`)! -/
def layoutHigh : RelocatableLayout where
  outPtr    := 0x00007fff10000000#64
  inPtr     := 0x00007fff20000000#64
  rsp0      := 0x00007fff80000008#64
  retAddr   := 0x0000555500401234#64
  initRegs  := fun r =>
    match r with
    | .rax => 0xdeadbeef#64 | .rbx => 0x1111#64 | .rbp => 0x2222#64 | .r8 => 0x3333#64
    | .r9  => 0x4444#64     | .r10 => 0x5555#64 | .r11 => 0x6666#64 | .r12 => 0x7777#64
    | .r13 => 0x8888#64     | .r14 => 0x9999#64 | .r15 => 0xaaaa#64 | _ => 0#64
  initFlags := { zf := true, sf := true, of := true, cf := true }
  mem0      := writeU64 (fun a => sampleInput.getD (a - 0x00007fff20000000#64).toNat 0x55)
                 0x00007fff80000008#64 0x0000555500401234#64

private theorem nat_lt_pow64_of_lt_2_48 {n : Nat} (h : n < 2 ^ 48) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide)))

private theorem layoutLow_valid : ValidRelocatablePre layoutLow 4 160 sampleInput := by
  refine {
    inLenEq := rfl
    inLenBound := Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by decide))
    stackMin := by decide
    stackMax := Nat.lt_of_lt_of_le (by decide : 160 < 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by decide))
    stackAligned := by decide
    outNoWrap := nat_lt_pow64_of_lt_2_48 (by decide)
    inNoWrap := nat_lt_pow64_of_lt_2_48 (by decide)
    rspMin := by decide
    rspMax := nat_lt_pow64_of_lt_2_48 (by decide)
    outInDisj := Or.inl (by decide)
    outStackDisj := Or.inl (by decide)
    inStackDisj := Or.inl (by decide)
    inputResident := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    retAddrStored := by decide
  }

private theorem layoutHigh_valid : ValidRelocatablePre layoutHigh 4 160 sampleInput := by
  refine {
    inLenEq := rfl
    inLenBound := Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by decide))
    stackMin := by decide
    stackMax := Nat.lt_of_lt_of_le (by decide : 160 < 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by decide))
    stackAligned := by decide
    outNoWrap := nat_lt_pow64_of_lt_2_48 (by decide)
    inNoWrap := nat_lt_pow64_of_lt_2_48 (by decide)
    rspMin := by decide
    rspMax := nat_lt_pow64_of_lt_2_48 (by decide)
    outInDisj := Or.inl (by decide)
    outStackDisj := Or.inl (by decide)
    inStackDisj := Or.inl (by decide)
    inputResident := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    retAddrStored := by decide
  }

/-- **Constructive Non-Vacuity at Two Distinct Non-Overlapping Layouts
(`pic_parser_relocatable_two_layouts_nonvacuous`)**:
Witnesses BOTH `layoutLow` (`0x10000`/`0x20000`/`0x80008`/`0x90000`/`0xAA`) AND
`layoutHigh` (`0x7fff10000000`/`0x7fff20000000`/`0x7fff80000008`/`0x555500401234`/`0x55`)
producing exact identical `RAX = 0` and all 4 output words `[1, 4, 0x47, 0x8c]`, restoring
distinct callee-saved registers & return addresses, and preserving distinct background fills! -/
theorem pic_parser_relocatable_two_layouts_nonvacuous :
    layoutLow.rsp0.toNat + 8 < layoutHigh.outPtr.toNat ∧
    ValidRelocatablePre layoutLow 4 160 sampleInput ∧
    ValidRelocatablePre layoutHigh 4 160 sampleInput ∧
    (∃ sLow sHigh : PicMachineState,
      execPicParserRelocated samplePicParserProg layoutLow  4 160 1#64 20 = some sLow ∧
      execPicParserRelocated samplePicParserProg layoutHigh 4 160 1#64 20 = some sHigh ∧
      sLow.halted = true ∧ sHigh.halted = true ∧
      sLow.regs .rax = 0#64 ∧ sHigh.regs .rax = 0#64 ∧
      readU64 sLow.mem  (layoutLow.outPtr  + 0#64)  = 1#64 ∧
      readU64 sHigh.mem (layoutHigh.outPtr + 0#64)  = 1#64 ∧
      readU64 sLow.mem  (layoutLow.outPtr  + 8#64)  = 4#64 ∧
      readU64 sHigh.mem (layoutHigh.outPtr + 8#64)  = 4#64 ∧
      readU64 sLow.mem  (layoutLow.outPtr  + 16#64) = 0x47#64 ∧
      readU64 sHigh.mem (layoutHigh.outPtr + 16#64) = 0x47#64 ∧
      readU64 sLow.mem  (layoutLow.outPtr  + 24#64) = 0x8c#64 ∧
      readU64 sHigh.mem (layoutHigh.outPtr + 24#64) = 0x8c#64 ∧
      sLow.retPc = 0x90000#64 ∧ sHigh.retPc = 0x0000555500401234#64 ∧
      sLow.regs .rbx = 1#64 ∧ sHigh.regs .rbx = 0x1111#64 ∧
      sLow.regs .r12 = 7#64 ∧ sHigh.regs .r12 = 0x7777#64 ∧
      memFramePreserved layoutLow.mem0  sLow.mem  (writableRangesOf layoutLow  160) ∧
      memFramePreserved layoutHigh.mem0 sHigh.mem (writableRangesOf layoutHigh 160)) := by
  have hSafeLow : (execPicSafe samplePicParserProg layoutLow 4 160 1#64 20).isSome = true := by
    decide
  cases hRun : execPicSafe samplePicParserProg layoutLow 4 160 1#64 20 with
  | none => rw [hRun] at hSafeLow; cases hSafeLow
  | some p =>
    rcases p with ⟨trFin, sCanon⟩
    have hRaxInit : trFin.regInit .rax = true := by
      have h : (match execPicSafe samplePicParserProg layoutLow 4 160 1#64 20 with
                | some (tr, _) => tr.regInit .rax | none => false) = true := by decide
      rw [hRun] at h; exact h
    have hOutInit : trFin.outInit 0 = true ∧ trFin.outInit 1 = true ∧
        trFin.outInit 2 = true ∧ trFin.outInit 3 = true := by
      have h : (match execPicSafe samplePicParserProg layoutLow 4 160 1#64 20 with
                | some (tr, _) => tr.outInit 0 && tr.outInit 1 && tr.outInit 2 && tr.outInit 3
                | none => false) = true := by decide
      rw [hRun] at h
      have h1 := Bool.and_eq_true_iff.mp h
      have h2 := Bool.and_eq_true_iff.mp h1.1
      have h3 := Bool.and_eq_true_iff.mp h2.1
      exact ⟨h3.1, h3.2, h2.2, h1.2⟩
    have hCanonRax : sCanon.regs .rax = 0#64 := by
      have h : (match execPicSafe samplePicParserProg layoutLow 4 160 1#64 20 with
                | some (_, s) => s.regs .rax == 0#64 | none => false) = true := by decide
      rw [hRun] at h; exact beq_iff_eq.mp h
    have hCanonOut :
        readU64 sCanon.mem 0x10000#64 = 1#64 ∧
        readU64 sCanon.mem 0x10008#64 = 4#64 ∧
        readU64 sCanon.mem 0x10010#64 = 0x47#64 ∧
        readU64 sCanon.mem 0x10018#64 = 0x8c#64 := by
      have h : (match execPicSafe samplePicParserProg layoutLow 4 160 1#64 20 with
                | some (_, s) =>
                  (readU64 s.mem 0x10000#64 == 1#64) &&
                  (readU64 s.mem 0x10008#64 == 4#64) &&
                  (readU64 s.mem 0x10010#64 == 0x47#64) &&
                  (readU64 s.mem 0x10018#64 == 0x8c#64)
                | none => false) = true := by decide
      rw [hRun] at h
      have h1 := Bool.and_eq_true_iff.mp h
      have h2 := Bool.and_eq_true_iff.mp h1.1
      have h3 := Bool.and_eq_true_iff.mp h2.1
      exact ⟨beq_iff_eq.mp h3.1, beq_iff_eq.mp h3.2, beq_iff_eq.mp h2.2, beq_iff_eq.mp h1.2⟩
    have hUniv := pic_parser_universal_abi_wrapper_sound samplePicParserProg 4 160 sampleInput
      1#64 0#64 1#64 4#64 0x47#64 0x8c#64 20 trFin sCanon
      layoutLow_valid hRun hRaxInit hOutInit hCanonRax hCanonOut
    rcases hUniv layoutLow  layoutLow_valid  with ⟨sLow,  hEL, hHL, hRL, hO0L, hO1L, hO2L, hO3L, hRetL, _, _, _, hCsL, hFrL⟩
    rcases hUniv layoutHigh layoutHigh_valid with ⟨sHigh, hEH, hHH, hRH, hO0H, hO1H, hO2H, hO3H, hRetH, _, _, _, hCsH, hFrH⟩
    exact ⟨by decide, layoutLow_valid, layoutHigh_valid,
      ⟨sLow, sHigh, hEL, hEH, hHL, hHH, hRL, hRH,
       hO0L, hO0H, hO1L, hO1H, hO2L, hO2H, hO3L, hO3H,
       hRetL, hRetH,
       hCsL .rbx rfl, hCsH .rbx rfl, hCsL .r12 rfl, hCsH .r12 rfl,
       hFrL, hFrH⟩⟩

/-- **Constructive Negative Control (`neg_overlapping_out_in_breaks_isolation`)**:
Demonstrates why pairwise disjointness (`ValidRelocatablePre.outInDisj`) is strictly necessary:
when `outPtr = inPtr = 0x20000`, storing output word 0 overwrites `in[0]` (`0x47 -> 0x01`)
and violates `ValidRelocatablePre`! -/
theorem neg_overlapping_out_in_breaks_isolation :
    let badLay : RelocatableLayout := { layoutLow with outPtr := 0x20000#64 }
    ¬ ValidRelocatablePre badLay 4 160 sampleInput ∧
    ∃ sBad : PicMachineState,
      execPicParserRelocated samplePicParserProg badLay 4 160 1#64 20 = some sBad ∧
      sBad.mem badLay.inPtr ≠ sampleInput.getD 0 0 := by
  dsimp only
  let badLay : RelocatableLayout := { layoutLow with outPtr := 0x20000#64 }
  refine ⟨?_, ?_⟩
  · intro hPre
    have hDisj := hPre.outInDisj
    simp [layoutLow, canonicalFixedLayout] at hDisj
  · have hSome : (execPicParserRelocated samplePicParserProg badLay 4 160 1#64 20).isSome = true := by
      decide
    cases hRun : execPicParserRelocated samplePicParserProg badLay 4 160 1#64 20 with
    | none => rw [hRun] at hSome; cases hSome
    | some sBad =>
      refine ⟨sBad, rfl, ?_⟩
      have hByte : (match execPicParserRelocated samplePicParserProg badLay 4 160 1#64 20 with
                    | some s => s.mem badLay.inPtr == 0x01
                    | none => false) = true := by decide
      rw [hRun] at hByte
      have hEq : sBad.mem badLay.inPtr = 0x01 := beq_iff_eq.mp hByte
      rw [hEq]
      decide

/-! ============================================================================
    SECTION 6: Concrete x86-64 PIC Machine-Byte Bridge (RIP-Relative `rel32`)
               (`pic_x86_bytes_relocation_bridge`, `[R2-P1-7]`)
    ============================================================================ -/

/-- Architectural 4-bit x86-64 register encoding `(isExt, low3)` for `PicReg`. -/
def PicReg.isExt : PicReg → Bool
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

def PicReg.low3 : PicReg → UInt8
  | .rax | .r8  => 0 | .rcx | .r9  => 1 | .rdx | .r10 => 2 | .rbx | .r11 => 3
  | .rsp | .r12 => 4 | .rbp | .r13 => 5 | .rsi | .r14 => 6 | .rdi | .r15 => 7

def PicReg.ofExtLow3 (ext : Bool) (low3 : UInt8) : Option PicReg :=
  match ext, low3 with
  | false, 0 => some .rax | false, 1 => some .rcx | false, 2 => some .rdx | false, 3 => some .rbx
  | false, 4 => some .rsp | false, 5 => some .rbp | false, 6 => some .rsi | false, 7 => some .rdi
  | true,  0 => some .r8  | true,  1 => some .r9  | true,  2 => some .r10 | true,  3 => some .r11
  | true,  4 => some .r12 | true,  5 => some .r13 | true,  6 => some .r14 | true,  7 => some .r15
  | _, _ => none

private theorem PicReg.ofExtLow3_roundtrip (r : PicReg) :
    PicReg.ofExtLow3 r.isExt r.low3 = some r := by
  cases r <;> rfl

/-- Build x86-64 REX.W prefix (`0x48 | (R<<2) | (X<<1) | B`). -/
def picRexW (rBit xBit bBit : Bool) : UInt8 :=
  (0x48 : UInt8) ||| (if rBit then 0x04 else 0) ||| (if xBit then 0x02 else 0) ||| (if bBit then 0x01 else 0)

def picU32Le (v : BitVec 32) : List UInt8 :=
  [ (v.extractLsb' 0 8).toNat.toUInt8,
    (v.extractLsb' 8 8).toNat.toUInt8,
    (v.extractLsb' 16 8).toNat.toUInt8,
    (v.extractLsb' 24 8).toNat.toUInt8 ]

def picLeToU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

def picU64Le (v : BitVec 64) : List UInt8 :=
  picU32Le (v.extractLsb' 0 32) ++ picU32Le (v.extractLsb' 32 32)

def picLeToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64
    ((picLeToU32 b0 b1 b2 b3).toNat + (picLeToU32 b4 b5 b6 b7).toNat * 4294967296)

/-- Exact architectural x86-64 byte length of each `PicInst` (independent of branch target). -/
def picInstByteLen : PicInst → Nat
  | .prologue _      => 20 -- push rbx..r15 (10 B) + mov rbp, rsp (3 B) + sub rsp, imm32 (7 B)
  | .movImm _ _      => 10 -- REX.W B8+rd imm64
  | .movRR _ _       => 3  -- REX.W 89 ModRM
  | .addRR _ _       => 3  -- REX.W 01 ModRM
  | .subRR _ _       => 3  -- REX.W 29 ModRM
  | .xorRR _ _       => 3  -- REX.W 31 ModRM
  | .addRI _ _       => 7  -- REX.W 81 /0 imm32
  | .shlI _ _        => 4  -- REX.W C1 /4 imm8
  | .cmpRR _ _       => 3  -- REX.W 39 ModRM
  | .cmpRI _ _       => 7  -- REX.W 81 /7 imm32
  | .loadInU8 _ _    => 5  -- REX.W 0F B6 ModRM(00,r,4) SIB(0,idx,rsi)
  | .loadInDisp _ _  => 8  -- REX.W 0F B6 ModRM(10,r,rsi) disp32
  | .storeOutU64 _ _ => 7  -- REX.W 89 ModRM(10,src,rdi) disp32
  | .storeSpill _ _  => 7  -- REX.W 89 ModRM(10,src,rbp) sdisp32
  | .loadSpill _ _   => 7  -- REX.W 8B ModRM(10,dst,rbp) sdisp32
  | .jmp _           => 5  -- E9 rel32
  | .je _            => 6  -- 0F 84 rel32
  | .jne _           => 6  -- 0F 85 rel32
  | .jb _            => 6  -- 0F 82 rel32
  | .jae _           => 6  -- 0F 83 rel32
  | .epilogueRet     => 14 -- mov rsp, rbp (3 B) + pop r15..rbx (10 B) + ret (1 B)

/-- Byte offset of instruction `idx` inside `prog`. -/
def picProgByteOffset (prog : List PicInst) (idx : Nat) : Nat :=
  (prog.take idx).foldl (fun acc ins => acc + picInstByteLen ins) 0

/-- Compute signed 32-bit RIP-relative displacement `targetByteOff - nextRipByteOff`. -/
def picRel32 (prog : List PicInst) (pc tgt : Nat) : BitVec 32 :=
  let nextRip := picProgByteOffset prog (pc + 1)
  let tgtOff  := picProgByteOffset prog tgt
  BitVec.ofInt 32 ((tgtOff : Int) - (nextRip : Int))

/-- Exact real x86-64 machine-byte encoder for a single `PicInst` at index `pc` inside `prog`.
    Every memory access is strictly base-relative (`[rsi+...]`, `[rdi+...]`, `[rbp-...]`) and
    every branch uses a true RIP-relative 32-bit displacement (`rel32`) — ZERO absolute addresses! -/
def encodePicInstAt (prog : List PicInst) (pc : Nat) : PicInst → List UInt8
  | .prologue localsBytes =>
      -- push rbx; push rbp; push r12; push r13; push r14; push r15; mov rbp, rsp; sub rsp, imm32
      [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
       0x48, 0x89, 0xE5, 0x48, 0x81, 0xEC] ++ picU32Le (BitVec.ofNat 32 localsBytes)
  | .movImm dst imm =>
      [picRexW false false dst.isExt, (0xB8 : UInt8) ||| dst.low3] ++ picU64Le imm
  | .movRR dst src =>
      [picRexW src.isExt false dst.isExt, 0x89, (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .addRR dst src =>
      [picRexW src.isExt false dst.isExt, 0x01, (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .subRR dst src =>
      [picRexW src.isExt false dst.isExt, 0x29, (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .xorRR dst src =>
      [picRexW src.isExt false dst.isExt, 0x31, (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .addRI dst imm =>
      [picRexW false false dst.isExt, 0x81, (0xC0 : UInt8) ||| dst.low3] ++ picU32Le (imm.truncate 32)
  | .shlI dst sh =>
      [picRexW false false dst.isExt, 0xC1, (0xE0 : UInt8) ||| dst.low3, sh.toUInt8]
  | .cmpRR lhs rhs =>
      [picRexW rhs.isExt false lhs.isExt, 0x39, (0xC0 : UInt8) ||| (rhs.low3 <<< 3) ||| lhs.low3]
  | .cmpRI lhs imm =>
      [picRexW false false lhs.isExt, 0x81, (0xF8 : UInt8) ||| lhs.low3] ++ picU32Le (imm.truncate 32)
  | .loadInU8 dst idxReg =>
      -- movzx dst, byte ptr [rsi + idxReg] (SIB: scale=0, index=idxReg, base=rsi(6))
      [picRexW dst.isExt idxReg.isExt false, 0x0F, 0xB6,
       (dst.low3 <<< 3) ||| 0x04, (idxReg.low3 <<< 3) ||| 0x06]
  | .loadInDisp dst disp =>
      -- movzx dst, byte ptr [rsi + disp32] (ModRM: mod=10(0x80), reg=dst, rm=rsi(6))
      [picRexW dst.isExt false false, 0x0F, 0xB6,
       (0x80 : UInt8) ||| (dst.low3 <<< 3) ||| 0x06] ++ picU32Le (BitVec.ofNat 32 disp)
  | .storeOutU64 wordIdx src =>
      -- mov qword ptr [rdi + wordIdx*8], src (ModRM: mod=10(0x80), reg=src, rm=rdi(7))
      [picRexW src.isExt false false, 0x89,
       (0x80 : UInt8) ||| (src.low3 <<< 3) ||| 0x07] ++ picU32Le (BitVec.ofNat 32 (wordIdx * 8))
  | .storeSpill slotIdx src =>
      -- mov qword ptr [rbp - (slotIdx+1)*8], src (ModRM: mod=10(0x80), reg=src, rm=rbp(5))
      let negDisp : BitVec 32 := BitVec.ofInt 32 (-(((slotIdx + 1) * 8 : Nat) : Int))
      [picRexW src.isExt false false, 0x89,
       (0x80 : UInt8) ||| (src.low3 <<< 3) ||| 0x05] ++ picU32Le negDisp
  | .loadSpill dst slotIdx =>
      -- mov dst, qword ptr [rbp - (slotIdx+1)*8] (ModRM: mod=10(0x80), reg=dst, rm=rbp(5))
      let negDisp : BitVec 32 := BitVec.ofInt 32 (-(((slotIdx + 1) * 8 : Nat) : Int))
      [picRexW dst.isExt false false, 0x8B,
       (0x80 : UInt8) ||| (dst.low3 <<< 3) ||| 0x05] ++ picU32Le negDisp
  | .jmp tgt => [0xE9] ++ picU32Le (picRel32 prog pc tgt)
  | .je  tgt => [0x0F, 0x84] ++ picU32Le (picRel32 prog pc tgt)
  | .jne tgt => [0x0F, 0x85] ++ picU32Le (picRel32 prog pc tgt)
  | .jb  tgt => [0x0F, 0x82] ++ picU32Le (picRel32 prog pc tgt)
  | .jae tgt => [0x0F, 0x83] ++ picU32Le (picRel32 prog pc tgt)
  | .epilogueRet =>
      -- mov rsp, rbp; pop r15; pop r14; pop r13; pop r12; pop rbp; pop rbx; ret
      [0x48, 0x89, 0xEC, 0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3]

def encodePicProgAux (prog : List PicInst) : Nat → List PicInst → List UInt8
  | _, [] => []
  | pc, ins :: rest => encodePicInstAt prog pc ins ++ encodePicProgAux prog (pc + 1) rest

/-- Position-independent x86-64 machine-byte encoding of an entire `List PicInst`. -/
def encodePicProg (prog : List PicInst) : List UInt8 :=
  encodePicProgAux prog 0 prog

/-- Intermediate raw decoded instruction carrying signed 32-bit `rel32` byte displacements for
    branches (before resolving byte offsets back to instruction indices). -/
inductive RawPicInst where
  | inst (i : PicInst)
  | jmpRel (rel32 : BitVec 32)
  | jeRel  (rel32 : BitVec 32)
  | jneRel (rel32 : BitVec 32)
  | jbRel  (rel32 : BitVec 32)
  | jaeRel (rel32 : BitVec 32)
  deriving DecidableEq, Repr

/-- Exact single-instruction x86-64 PIC decoder. Fails closed (`none`) on any non-PIC,
    RIP-data-access, absolute-address, or unrecognized opcode byte sequence! -/
def decodeRawPicInst : List UInt8 → Option (RawPicInst × Nat × List UInt8)
  | 0x53 :: 0x55 :: 0x41 :: 0x54 :: 0x41 :: 0x55 :: 0x41 :: 0x56 :: 0x41 :: 0x57 ::
    0x48 :: 0x89 :: 0xE5 :: 0x48 :: 0x81 :: 0xEC :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.inst (.prologue (picLeToU32 b0 b1 b2 b3).toNat), 20, rest)
  | 0x48 :: 0x89 :: 0xEC :: 0x41 :: 0x5F :: 0x41 :: 0x5E :: 0x41 :: 0x5D :: 0x41 :: 0x5C ::
    0x5D :: 0x5B :: 0xC3 :: rest =>
      some (.inst .epilogueRet, 14, rest)
  | 0xE9 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jmpRel (picLeToU32 b0 b1 b2 b3), 5, rest)
  | 0x0F :: 0x84 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jeRel (picLeToU32 b0 b1 b2 b3), 6, rest)
  | 0x0F :: 0x85 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jneRel (picLeToU32 b0 b1 b2 b3), 6, rest)
  | 0x0F :: 0x82 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jbRel (picLeToU32 b0 b1 b2 b3), 6, rest)
  | 0x0F :: 0x83 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jaeRel (picLeToU32 b0 b1 b2 b3), 6, rest)
  | rex :: rest =>
      if (rex &&& 0xF8) == 0x48 then
        let rBit := (rex &&& 0x04) != 0
        let xBit := (rex &&& 0x02) != 0
        let bBit := (rex &&& 0x01) != 0
        match rest with
        | 0x0F :: 0xB6 :: modrm :: b3 :: rest2 =>
            let md := modrm &&& 0xC0
            let reg3 := (modrm >>> 3) &&& 0x07
            let rm3 := modrm &&& 0x07
            if md == 0x00 && rm3 == 0x04 && !bBit && (b3 &&& 0xC7) == 0x06 then
              match PicReg.ofExtLow3 rBit reg3, PicReg.ofExtLow3 xBit ((b3 >>> 3) &&& 0x07) with
              | some dst, some idxReg => some (.inst (.loadInU8 dst idxReg), 5, rest2)
              | _, _ => none
            else if md == 0x80 && rm3 == 0x06 && !xBit && !bBit then
              match rest2 with
              | d1 :: d2 :: d3 :: rest3 =>
                  match PicReg.ofExtLow3 rBit reg3 with
                  | some dst => some (.inst (.loadInDisp dst (picLeToU32 b3 d1 d2 d3).toNat), 8, rest3)
                  | none => none
              | _ => none
            else none
        | 0x89 :: modrm :: rest2 =>
            let md := modrm &&& 0xC0
            let reg3 := (modrm >>> 3) &&& 0x07
            let rm3 := modrm &&& 0x07
            if md == 0xC0 && !xBit then
              match PicReg.ofExtLow3 rBit reg3, PicReg.ofExtLow3 bBit rm3 with
              | some src, some dst => some (.inst (.movRR dst src), 3, rest2)
              | _, _ => none
            else if md == 0x80 && rm3 == 0x07 && !xBit && !bBit then
              match rest2 with
              | d0 :: d1 :: d2 :: d3 :: rest3 =>
                  let disp := (picLeToU32 d0 d1 d2 d3).toNat
                  if disp % 8 == 0 then
                    match PicReg.ofExtLow3 rBit reg3 with
                    | some src => some (.inst (.storeOutU64 (disp / 8) src), 7, rest3)
                    | none => none
                  else none
              | _ => none
            else if md == 0x80 && rm3 == 0x05 && !xBit && !bBit then
              match rest2 with
              | d0 :: d1 :: d2 :: d3 :: rest3 =>
                  let sdisp : Int := (picLeToU32 d0 d1 d2 d3).toInt
                  if sdisp < 0 && ((-sdisp).toNat % 8 == 0) then
                    let slotIdx := ((-sdisp).toNat / 8) - 1
                    match PicReg.ofExtLow3 rBit reg3 with
                    | some src => some (.inst (.storeSpill slotIdx src), 7, rest3)
                    | none => none
                  else none
              | _ => none
            else none
        | 0x8B :: modrm :: d0 :: d1 :: d2 :: d3 :: rest3 =>
            let md := modrm &&& 0xC0
            let reg3 := (modrm >>> 3) &&& 0x07
            let rm3 := modrm &&& 0x07
            if md == 0x80 && rm3 == 0x05 && !xBit && !bBit then
              let sdisp : Int := (picLeToU32 d0 d1 d2 d3).toInt
              if sdisp < 0 && ((-sdisp).toNat % 8 == 0) then
                let slotIdx := ((-sdisp).toNat / 8) - 1
                match PicReg.ofExtLow3 rBit reg3 with
                | some dst => some (.inst (.loadSpill dst slotIdx), 7, rest3)
                | none => none
              else none
            else none
        | 0x01 :: modrm :: rest2 =>
            if !xBit && (modrm &&& 0xC0) == 0xC0 then
              match PicReg.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), PicReg.ofExtLow3 bBit (modrm &&& 0x07) with
              | some src, some dst => some (.inst (.addRR dst src), 3, rest2)
              | _, _ => none
            else none
        | 0x29 :: modrm :: rest2 =>
            if !xBit && (modrm &&& 0xC0) == 0xC0 then
              match PicReg.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), PicReg.ofExtLow3 bBit (modrm &&& 0x07) with
              | some src, some dst => some (.inst (.subRR dst src), 3, rest2)
              | _, _ => none
            else none
        | 0x31 :: modrm :: rest2 =>
            if !xBit && (modrm &&& 0xC0) == 0xC0 then
              match PicReg.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), PicReg.ofExtLow3 bBit (modrm &&& 0x07) with
              | some src, some dst => some (.inst (.xorRR dst src), 3, rest2)
              | _, _ => none
            else none
        | 0x39 :: modrm :: rest2 =>
            if !xBit && (modrm &&& 0xC0) == 0xC0 then
              match PicReg.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), PicReg.ofExtLow3 bBit (modrm &&& 0x07) with
              | some rhs, some lhs => some (.inst (.cmpRR lhs rhs), 3, rest2)
              | _, _ => none
            else none
        | 0x81 :: modrm :: i0 :: i1 :: i2 :: i3 :: rest2 =>
            if !rBit && !xBit && (modrm &&& 0xC0) == 0xC0 then
              let ext := (modrm >>> 3) &&& 0x07
              let imm := BitVec.signExtend 64 (picLeToU32 i0 i1 i2 i3)
              match PicReg.ofExtLow3 bBit (modrm &&& 0x07) with
              | some dst =>
                  if ext == 0x00 then some (.inst (.addRI dst imm), 7, rest2)
                  else if ext == 0x07 then some (.inst (.cmpRI dst imm), 7, rest2)
                  else none
              | none => none
            else none
        | 0xC1 :: modrm :: imm8 :: rest2 =>
            if !rBit && !xBit && (modrm &&& 0xF8) == 0xE0 then
              match PicReg.ofExtLow3 bBit (modrm &&& 0x07) with
              | some dst => some (.inst (.shlI dst imm8.toNat), 4, rest2)
              | none => none
            else none
        | op :: i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: rest2 =>
            if !rBit && !xBit && (op &&& 0xF8) == 0xB8 then
              match PicReg.ofExtLow3 bBit (op &&& 0x07) with
              | some dst => some (.inst (.movImm dst (picLeToU64 i0 i1 i2 i3 i4 i5 i6 i7)), 10, rest2)
              | none => none
            else none
        | _ => none
      else none
  | _ => none

def decodeRawPicProgAux : Nat → Nat → List UInt8 → Option (List (Nat × RawPicInst × Nat))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, off, bs =>
      match decodeRawPicInst bs with
      | none => none
      | some (raw, len, rest) =>
          match decodeRawPicProgAux fuel (off + len) rest with
          | none => none
          | some tail => some ((off, raw, off + len) :: tail)

def lookupByteOffIdx (entries : List (Nat × RawPicInst × Nat)) (targetOff : Int) : Option Nat :=
  let rec go (idx : Nat) : List (Nat × RawPicInst × Nat) → Option Nat
    | [] => none
    | (off, _, _) :: rest => if (off : Int) == targetOff then some idx else go (idx + 1) rest
  go 0 entries

def resolveRawPicProg (all : List (Nat × RawPicInst × Nat)) :
    List (Nat × RawPicInst × Nat) → Option (List PicInst)
  | [] => some []
  | (_, raw, nextOff) :: rest =>
      let insOpt : Option PicInst :=
        match raw with
        | .inst i => some i
        | .jmpRel rel => (lookupByteOffIdx all ((nextOff : Int) + rel.toInt)).map PicInst.jmp
        | .jeRel  rel => (lookupByteOffIdx all ((nextOff : Int) + rel.toInt)).map PicInst.je
        | .jneRel rel => (lookupByteOffIdx all ((nextOff : Int) + rel.toInt)).map PicInst.jne
        | .jbRel  rel => (lookupByteOffIdx all ((nextOff : Int) + rel.toInt)).map PicInst.jb
        | .jaeRel rel => (lookupByteOffIdx all ((nextOff : Int) + rel.toInt)).map PicInst.jae
      match insOpt, resolveRawPicProg all rest with
      | some ins, some tail => some (ins :: tail)
      | _, _ => none

/-- Full program-level x86-64 PIC byte decoder (`List UInt8 → Option (List PicInst)`):
    decodes all instructions AND resolves every signed RIP-relative `rel32` displacement
    to an exact instruction boundary (failing closed on mid-instruction jump targets or
    any non-PIC/absolute-address opcode!). -/
def decodePicProg (codeBytes : List UInt8) : Option (List PicInst) :=
  match decodeRawPicProgAux codeBytes.length 0 codeBytes with
  | none => none
  | some rawEntries => resolveRawPicProg rawEntries rawEntries

/-- Concrete x86-64 machine bytes of `samplePicParserProg` (verified with `llvm-mc 21.1.8`!). -/
def samplePicParserBytes : List UInt8 :=
  encodePicProg samplePicParserProg

/-- Byte-level PIC execution: decodes raw x86-64 machine bytes `codeBytes` via `decodePicProg`
    (resolving true RIP-relative `rel32` branches) and executes on `RelocatableLayout`. -/
def execPicBytesRelocated
    (codeBytes : List UInt8) (lay : RelocatableLayout)
    (inLen stackBound : Nat) (op : BitVec 64) (fuel : Nat) : Option PicMachineState :=
  match decodePicProg codeBytes with
  | none => none
  | some prog => execPicParserRelocated prog lay inLen stackBound op fuel

/-- **Verified x86-64 Machine-Byte Relocation Bridge (`pic_x86_bytes_relocation_bridge`, `[R2-P1-7]`):**
    Connects raw x86-64 machine bytes (`codeBytes : List UInt8`) directly to universal
    relocation soundness: for ANY raw x86-64 byte sequence `codeBytes` accepted by the PIC
    decoder (`decodePicProg codeBytes = some prog`), if tracked execution terminates cleanly
    on the canonical fixed harness (`0x10000`/`0x20000`/`0x80008`/`0x90000`/`0xAA`), then
    executing those **EXACT SAME MACHINE BYTES** (`execPicBytesRelocated codeBytes lay ...`)
    at **EVERY valid disjoint layout `lay`** produces identical `RAX` and all 4 output words,
    restores all 6 System V callee-saved registers, returns to `lay.retAddr`, and preserves
    arbitrary background memory `lay.mem0` outside `[outRange, stackRange]`! -/
theorem pic_x86_bytes_relocation_bridge
    (codeBytes : List UInt8) (prog : List PicInst)
    (inLen stackBound : Nat) (input : List UInt8) (op expectedRax w0 w1 w2 w3 : BitVec 64)
    (fuel : Nat) (trFin : InitTracker) (sCanon : PicMachineState)
    (hDec : decodePicProg codeBytes = some prog)
    (hCanonPre : ValidRelocatablePre (canonicalFixedLayout input) inLen stackBound input)
    (hCanonExec : execPicSafe prog (canonicalFixedLayout input) inLen stackBound op fuel =
        some (trFin, sCanon))
    (hRaxInit : trFin.regInit .rax = true)
    (hAllOutInit : trFin.outInit 0 = true ∧ trFin.outInit 1 = true ∧
                   trFin.outInit 2 = true ∧ trFin.outInit 3 = true)
    (hCanonRax : sCanon.regs .rax = expectedRax)
    (hCanonOut :
      readU64 sCanon.mem 0x10000#64 = w0 ∧
      readU64 sCanon.mem 0x10008#64 = w1 ∧
      readU64 sCanon.mem 0x10010#64 = w2 ∧
      readU64 sCanon.mem 0x10018#64 = w3) :
    ∀ (lay : RelocatableLayout),
      ValidRelocatablePre lay inLen stackBound input →
      ∃ sFin : PicMachineState,
        execPicBytesRelocated codeBytes lay inLen stackBound op fuel = some sFin ∧
        sFin.halted = true ∧
        sFin.regs .rax = expectedRax ∧
        readU64 sFin.mem (lay.outPtr + 0#64)  = w0 ∧
        readU64 sFin.mem (lay.outPtr + 8#64)  = w1 ∧
        readU64 sFin.mem (lay.outPtr + 16#64) = w2 ∧
        readU64 sFin.mem (lay.outPtr + 24#64) = w3 ∧
        sFin.retPc = lay.retAddr ∧
        sFin.regs .rsp = lay.rsp0 + 8#64 ∧
        sFin.stackDepth = 0 ∧
        sFin.peakStack ≤ stackBound ∧
        (∀ r : PicReg, isCalleeSavedReg r = true → sFin.regs r = lay.initRegs r) ∧
        memFramePreserved lay.mem0 sFin.mem (writableRangesOf lay stackBound) := by
  intro lay hPre
  have hUniv := pic_parser_universal_abi_wrapper_sound prog inLen stackBound input op
    expectedRax w0 w1 w2 w3 fuel trFin sCanon hCanonPre hCanonExec hRaxInit hAllOutInit
    hCanonRax hCanonOut lay hPre
  rcases hUniv with ⟨sFin, hExec, hRest⟩
  refine ⟨sFin, ?_, hRest⟩
  unfold execPicBytesRelocated
  rw [hDec]
  exact hExec

/-- **Concrete Byte-Level Decode & Relocation Witness (`samplePicParserBytes_decode_and_relocate`):**
    Proves that `samplePicParserBytes` (118 real x86-64 bytes with RIP-relative `jb +71` jumping
    over 10 instructions to exact `epilogueRet`!) decodes back to `samplePicParserProg` identically,
    AND rejects a non-PIC RIP-relative global load (`48 8B 05 00 00 00 00` = `mov rax, [rip+0]`)
    fail-closed (`decodePicProg = none`)! -/
theorem samplePicParserBytes_decode_and_relocate :
    decodePicProg samplePicParserBytes = some samplePicParserProg ∧
    samplePicParserBytes.length = 118 ∧
    decodePicProg [0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3] = none :=
  ⟨by decide, by decide, rfl⟩

end NobleFullParserRelocatable
