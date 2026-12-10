/-
  NobleSha3KeccakFastByteProof.lean
  =================================
  Wave 15 Benchmark Finding #2 — Proved Fast AVX2 `noble_sha3_sponge_absorb_pad` (246 B, 8 B stack)
  & Fused Register-Allocated + Hardware-`rol` + BMI1-`andn` `noble_keccak_f1600` (2,227 B, 56 B stack).

  Pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
  strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) importing `X86_64RegAllocSuperoptSem`,
  `NoblePqcLmsSem`, `NobleSha3ShakeE2E`, and `NobleOptionBTactics` **strictly read-only**.
-/

import X86_64RegAllocSuperoptSem
import NoblePqcLmsSem
import NobleSha3ShakeE2E
import NobleOptionBTactics

namespace NobleSha3KeccakFastByteProof

open NobleMemSem (Mem MemRange memFramePreserved inRange inAnyRangeSpanB
  readU8Bv readU16 readU32 readU64 writeU8Bv writeU16 writeU32 writeU64)
open X86_64MemSem (MemAbiInitState)
open X86_64CallLinkSem (StackMemDisjoint ScalarBinOp LoadWidth evalScalarBinOp readLoadWidth
  SlotEnv updateSlot initSlotEnv)
open X86_64StoreWorldSem (StoreWidth StoreWorldStmt StoreWorldProg World
  evalStoreWorldStmt evalStoreWorldProg evalSWForIter writeStoreWidth
  StoreWorldEntryPre SWEntryPreSat)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq writeMem64Le_outside readMem64Le_writeMem64Le_disjoint
  readMem64Le_congr evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest rexByte
  u32ToLeBytes leBytesToU32 applyRel32)
open X86_64RegAllocLinkedSem (LinkedX86Inst wfLinkedInst encodeLinkedInst
  decodeLinkedPrefix mkUnifiedMem unifiedToHeapMem inStackRegion inStackRegionB
  inStackRegionB_iff mkUnifiedMem_outside readMem64Le_eq_readU64 writeMem64Le_eq_writeU64)
open X86_64RegAllocSuperoptSem (Ymm YmmReg YmmFile updateYmm updateYmm_eq updateYmm_ne
  getByte getDword getQword ofBytes readYmm256 writeYmm256 writeYmm256Aux
  vpxorVal vpadddVal vzeroupperFile getByte_vpxor getByte_readYmm256
  writeYmm256_outside writeYmm256_readByte writeYmm256_preserves_frame
  vzeroupper_clears_upper128 MemWidth DispKind SuperoptInst wfDispBase wfSuperoptInst
  encodeDispTail decodeDispTail encodeSuperoptInst decodeSuperoptPrefix decodeSuperoptAt
  decodeSuperoptPrefix_encodeSuperoptInst decodeSuperoptAt_embed
  SuperoptState stepBaseInst stepSuperoptInst stepSuperopt execSuperopt execSuperopt_add)
open NoblePqcLmsSem (KeccakState keccakZero keccakRC keccakRound keccakRoundsAux
  keccakF1600 keccakGetLane keccakXorLane keccakXorByte keccakXorBytes keccakReadByte
  keccakReadBlockAux keccakAbsorb keccakSqueeze keccakSponge sha3_384 sha3_512 shake256
  expectedSha3_384Empty expectedSha3_512Empty expectedSha3_512Abc expectedShake256Empty32
  sha3_384_empty_kat sha3_512_empty_kat sha3_512_abc_kat shake256_empty_kat)
open NobleSha3ShakeE2E (sha3AbsorbPadProg sha3AbsorbPadEntryPre DisjointSpan
  keccakStateOfMem fips202RateAbsorbPadModel fips202RateAbsorbPadModel_preserves_capacity)
open NobleOptionBTactics

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ============================================================================
    SECTION 1: `FastKeccakInst` Extension Semantics (`rolImm8`, `rolOne`,
               `xorMemDisp`, BMI1 `andnRR`) & Certified Block Executors
    ============================================================================ -/

/-- Exact 64-bit hardware rotate-left (`rol r64, imm`). -/
@[inline] def bvRol64 (x : BitVec 64) (sh : Nat) : BitVec 64 :=
  BitVec.rotateLeft x (sh % 64)

/-- 4-instruction Keccak hardware extension strictly extending `SuperoptInst`:
- `rolImm8 dst shamt`: `REX.W C1 /0 ib` (`48/49 C1 C0+r imm8`)
- `rolOne dst`: `REX.W D1 /0` (`48/49 D1 C0+r`)
- `xorMemDisp dst base disp`: `REX.W 33 /r disp` (`xor dst, [base + disp]`)
- `andnRR dst src1 src2`: BMI1 `VEX.LZ.0F38.W1 F2 /r` (`dst := (~src1) & src2`). -/
inductive FastKeccakInst where
  | superopt   (inst : SuperoptInst)
  | rolImm8    (dst : Gpr) (shamt : UInt8)
  | rolOne     (dst : Gpr)
  | xorMemDisp (dst base : Gpr) (disp : DispKind)
  | andnRR     (dst src1 src2 : Gpr)
  deriving DecidableEq, Repr

/-- Well-formedness predicate for `FastKeccakInst`. -/
def wfFastKeccakInst : FastKeccakInst → Prop
  | .superopt i              => wfSuperoptInst i
  | .rolImm8 _ _             => True
  | .rolOne _                => True
  | .xorMemDisp _ base disp  => wfDispBase base disp
  | .andnRR _ _ _            => True

/-- Exact Intel SDM / AMD64 APM machine-byte encoder for `FastKeccakInst`. -/
def encodeFastKeccakInst : FastKeccakInst → List UInt8
  | .superopt i => encodeSuperoptInst i
  | .rolImm8 dst shamt =>
    [rexByte true false false dst.isExt, 0xc1, (0xc0 : UInt8) ||| dst.low3, shamt]
  | .rolOne dst =>
    [rexByte true false false dst.isExt, 0xd1, (0xc0 : UInt8) ||| dst.low3]
  | .xorMemDisp dst base disp =>
    [rexByte true dst.isExt false base.isExt, 0x33] ++ encodeDispTail dst.low3 base disp
  | .andnRR dst src1 src2 =>
    let b1 : UInt8 :=
      (if dst.isExt then 0x00 else 0x80) |||
      (0x40 : UInt8) |||
      (if src2.isExt then 0x00 else 0x20) |||
      (0x02 : UInt8)
    let vvvvInv : UInt8 := (0x0f : UInt8) - (src1.enc &&& 0x0f)
    let b2 : UInt8 := (0x80 : UInt8) ||| (vvvvInv <<< 3)
    [0xc4, b1, b2, 0xf2, (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src2.low3]

/-- Independent raw-byte prefix decoder for the 4 Keccak hardware extension instructions. -/
def decodeFastKeccakExtPrefix (bs : List UInt8) : Option (FastKeccakInst × Nat) :=
  match bs with
  | 0xc4 :: b1 :: b2 :: 0xf2 :: modrm :: _ =>
    let rExt := (b1 &&& 0x80) == 0
    let xExt := (b1 &&& 0x40) == 0
    let bExt := (b1 &&& 0x20) == 0
    let map  := b1 &&& 0x1f
    let wBit := (b2 &&& 0x80) != 0
    let lBit := (b2 &&& 0x04) != 0
    let pp   := b2 &&& 0x03
    let vvvv := (0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)
    if !xExt && map == 0x02 && wBit && !lBit && pp == 0x00 && (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7),
            Gpr.ofEnc? vvvv,
            Gpr.ofExtLow3 bExt (modrm &&& 7) with
      | some dst, some src1, some src2 => some (.andnRR dst src1 src2, 5)
      | _, _, _ => none
    else none
  | rex :: 0xc1 :: modrm :: imm8 :: _ =>
    if (rex == 0x48 || rex == 0x49) && (modrm &&& 0xf8) == 0xc0 then
      let bBit := (rex &&& 1) != 0
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.rolImm8 dst imm8, 4)
      | none => none
    else none
  | rex :: 0xd1 :: modrm :: _ =>
    if (rex == 0x48 || rex == 0x49) && (modrm &&& 0xf8) == 0xc0 then
      let bBit := (rex &&& 1) != 0
      match Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some dst => some (.rolOne dst, 3)
      | none => none
    else none
  | rex :: 0x33 :: rest =>
    if rex == 0x48 || rex == 0x49 || rex == 0x4c || rex == 0x4d then
      let rBit := (rex &&& 4) != 0
      let bBit := (rex &&& 1) != 0
      match decodeDispTail bBit rest with
      | some (regF, base, disp, n) =>
        match Gpr.ofExtLow3 rBit regF with
        | some dst => some (.xorMemDisp dst base disp, 2 + n)
        | none => none
      | none => none
    else none
  | _ => none

/-- Master independent raw-byte prefix decoder for `FastKeccakInst`. -/
def decodeFastKeccakPrefix (bs : List UInt8) : Option (FastKeccakInst × Nat) :=
  match decodeFastKeccakExtPrefix bs with
  | some res => some res
  | none =>
    match decodeSuperoptPrefix bs with
    | some (inst, len) => some (.superopt inst, len)
    | none => none

/-- Decode the `FastKeccakInst` at byte offset `pc` in `code`. -/
def decodeFastKeccakAt (code : List UInt8) (pc : Nat) : Option (FastKeccakInst × Nat) :=
  match decodeFastKeccakPrefix (code.drop pc) with
  | some (inst, len) => some (inst, pc + len)
  | none => none

/-! ### Factored Decode Roundtrip Lemmas (Strict 8 MiB `nanoda_bin` Safe) -/

private theorem decodeFastKeccakExt_rolImm8 (dst : Gpr) (shamt : UInt8) (rest : List UInt8) :
    decodeFastKeccakExtPrefix (encodeFastKeccakInst (.rolImm8 dst shamt) ++ rest) =
      some (.rolImm8 dst shamt, 4) := by
  cases dst <;> rfl

private theorem decodeFastKeccakExt_rolOne (dst : Gpr) (rest : List UInt8) :
    decodeFastKeccakExtPrefix (encodeFastKeccakInst (.rolOne dst) ++ rest) =
      some (.rolOne dst, 3) := by
  cases dst <;> rfl

private theorem decodeFastKeccakExt_andnRR (dst src1 src2 : Gpr) (rest : List UInt8) :
    decodeFastKeccakExtPrefix (encodeFastKeccakInst (.andnRR dst src1 src2) ++ rest) =
      some (.andnRR dst src1 src2, 5) := by
  have hb1 : ∀ (rE bE : Bool),
      let b1 : UInt8 := (if rE then 0x00 else 0x80) ||| 0x40 ||| (if bE then 0x00 else 0x20) ||| 0x02
      ((b1 &&& 0x80) == 0) = rE ∧ ((b1 &&& 0x40) == 0) = false ∧
      ((b1 &&& 0x20) == 0) = bE ∧ (b1 &&& 0x1f) = 0x02 := by
    intro rE bE; cases rE <;> cases bE <;> decide
  have hb2 : ∀ (s1 : Gpr),
      let b2 : UInt8 := (0x80 : UInt8) ||| (((0x0f : UInt8) - (s1.enc &&& 0x0f)) <<< 3)
      ((b2 &&& 0x80) != 0) = true ∧ ((b2 &&& 0x04) != 0) = false ∧
      (b2 &&& 0x03) = 0x00 ∧ ((0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)) = s1.enc := by
    intro s1; cases s1 <;> decide
  have hm : ∀ (d s2 : Gpr),
      ((((0xc0 : UInt8) ||| (d.low3 <<< 3) ||| s2.low3) >>> 6) == 3) = true ∧
      ((((0xc0 : UInt8) ||| (d.low3 <<< 3) ||| s2.low3) >>> 3) &&& 7) = d.low3 ∧
      (((0xc0 : UInt8) ||| (d.low3 <<< 3) ||| s2.low3) &&& 7) = s2.low3 := by
    intro d s2; cases d <;> cases s2 <;> decide
  rcases hb1 dst.isExt src2.isExt with ⟨h1, h2, h3, h4⟩
  rcases hb2 src1 with ⟨h5, h6, h7, h8⟩
  rcases hm dst src2 with ⟨h9, h10, h11⟩
  unfold encodeFastKeccakInst decodeFastKeccakExtPrefix
  simp only [List.cons_append, List.nil_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    Bool.not_false, beq_self_eq_true, Bool.and_true, ↓reduceIte,
    Gpr.ofExtLow3_eq, Gpr.ofEnc?_enc]

private theorem leBytesToU32_u32ToLeBytes_local (v : BitVec 32) :
    leBytesToU32 (UInt8.ofBitVec (v.extractLsb' 0 8))
                 (UInt8.ofBitVec (v.extractLsb' 8 8))
                 (UInt8.ofBitVec (v.extractLsb' 16 8))
                 (UInt8.ofBitVec (v.extractLsb' 24 8)) = v := by
  dsimp only [leBytesToU32]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', UInt8.toBitVec_ofBitVec]
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hsplit with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [hi, h0, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show ¬(i < 8) by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
          show 8 + (i - 8) = i by omega, h2, show i < 24 by omega]
  · simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i < 16) by omega,
          show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega, h2]
  · simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show ¬(i < 16) by omega, show ¬(i < 24) by omega,
          show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega]

private theorem decodeDispTail_encodeDispTail_gpr (dst base : Gpr) (disp : DispKind)
    (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeDispTail base.isExt (encodeDispTail dst.low3 base disp ++ rest) =
      some (dst.low3, base, disp, (encodeDispTail dst.low3 base disp).length) := by
  rcases hwf with ⟨hneRbp, hne5⟩
  have hregMask : dst.low3 &&& 7 = dst.low3 := by cases dst <;> decide
  have hbaseNe : (base == .rbp) = false := beq_false_of_ne hneRbp
  cases disp with
  | zero =>
    have hlowNe5 : (base.low3 == 5) = false := beq_false_of_ne (hne5 rfl)
    have hmb : ((((dst.low3 <<< 3) ||| base.low3) >>> 6) = 0) ∧
               (((((dst.low3 <<< 3) ||| base.low3) >>> 3) &&& 7) = dst.low3) ∧
               ((((dst.low3 <<< 3) ||| base.low3) &&& 7) = base.low3) := by
      cases dst <;> cases base <;> decide
    unfold encodeDispTail
    rw [hregMask]
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq,
        hbaseNe, h4, hlowNe5]; rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4, hlowNe5]; rfl
  | disp8 d =>
    have hmb : (((((0x40 : UInt8) ||| (dst.low3 <<< 3) ||| base.low3) >>> 6) = 1) ∧
               (((((0x40 : UInt8) ||| (dst.low3 <<< 3) ||| base.low3) >>> 3) &&& 7) = dst.low3) ∧
               ((((0x40 : UInt8) ||| (dst.low3 <<< 3) ||| base.low3) &&& 7) = base.low3)) := by
      cases dst <;> cases base <;> decide
    unfold encodeDispTail
    rw [hregMask]
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        UInt8.toBitVec_ofBitVec]; rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        UInt8.toBitVec_ofBitVec]; rfl
  | disp32 d =>
    have hmb : (((((0x80 : UInt8) ||| (dst.low3 <<< 3) ||| base.low3) >>> 6) = 2) ∧
               (((((0x80 : UInt8) ||| (dst.low3 <<< 3) ||| base.low3) >>> 3) &&& 7) = dst.low3) ∧
               ((((0x80 : UInt8) ||| (dst.low3 <<< 3) ||| base.low3) &&& 7) = base.low3)) := by
      cases dst <;> cases base <;> decide
    unfold encodeDispTail u32ToLeBytes
    rw [hregMask]
    cases h4 : (base.low3 == 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        leBytesToU32_u32ToLeBytes_local]; rfl
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        decodeDispTail, hmb.1, hmb.2.1, hmb.2.2, Gpr.ofExtLow3_eq, hbaseNe, h4,
        leBytesToU32_u32ToLeBytes_local]; rfl

private theorem decodeFastKeccakExt_xorMemDisp (dst base : Gpr) (disp : DispKind)
    (hwf : wfDispBase base disp) (rest : List UInt8) :
    decodeFastKeccakExtPrefix (encodeFastKeccakInst (.xorMemDisp dst base disp) ++ rest) =
      some (.xorMemDisp dst base disp, (encodeFastKeccakInst (.xorMemDisp dst base disp)).length) := by
  have hdt := decodeDispTail_encodeDispTail_gpr dst base disp hwf rest
  have h48 : ∀ t, decodeFastKeccakExtPrefix (0x48 :: 0x33 :: t) =
      match decodeDispTail false t with
      | some (r, b, d, n) => match Gpr.ofExtLow3 false r with | some dst => some (.xorMemDisp dst b d, 2 + n) | none => none
      | none => none := fun _ => rfl
  have h49 : ∀ t, decodeFastKeccakExtPrefix (0x49 :: 0x33 :: t) =
      match decodeDispTail true t with
      | some (r, b, d, n) => match Gpr.ofExtLow3 false r with | some dst => some (.xorMemDisp dst b d, 2 + n) | none => none
      | none => none := fun _ => rfl
  have h4c : ∀ t, decodeFastKeccakExtPrefix (0x4c :: 0x33 :: t) =
      match decodeDispTail false t with
      | some (r, b, d, n) => match Gpr.ofExtLow3 true r with | some dst => some (.xorMemDisp dst b d, 2 + n) | none => none
      | none => none := fun _ => rfl
  have h4d : ∀ t, decodeFastKeccakExtPrefix (0x4d :: 0x33 :: t) =
      match decodeDispTail true t with
      | some (r, b, d, n) => match Gpr.ofExtLow3 true r with | some dst => some (.xorMemDisp dst b d, 2 + n) | none => none
      | none => none := fun _ => rfl
  dsimp only [encodeFastKeccakInst]
  cases hd : dst.isExt <;> cases hb : base.isExt
  · rw [hb] at hdt
    rw [show rexByte true false false false = 0x48 from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [h48, hdt]; simp only [← hd, Gpr.ofExtLow3_eq, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · rw [hb] at hdt
    rw [show rexByte true false false true = 0x49 from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [h49, hdt]; simp only [← hd, Gpr.ofExtLow3_eq, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · rw [hb] at hdt
    rw [show rexByte true true false false = 0x4c from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [h4c, hdt]; simp only [← hd, Gpr.ofExtLow3_eq, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · rw [hb] at hdt
    rw [show rexByte true true false true = 0x4d from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil]
    rw [h4d, hdt]; simp only [← hd, Gpr.ofExtLow3_eq, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem rexByte_ne_c4 (w r x b : Bool) : rexByte w r x b ≠ 0xc4 := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

private theorem rexByte_false_ne_ext (r x b : Bool) :
    rexByte false r x b ≠ 0xc4 ∧ rexByte false r x b ≠ 0x48 ∧
    rexByte false r x b ≠ 0x49 ∧ rexByte false r x b ≠ 0x4c ∧ rexByte false r x b ≠ 0x4d := by
  cases r <;> cases x <;> cases b <;> decide

private theorem decodeFastKeccakExt_of_b0 (b0 : UInt8) (t : List UInt8)
    (hc4 : b0 ≠ 0xc4) (h48 : b0 ≠ 0x48) (h49 : b0 ≠ 0x49) (h4c : b0 ≠ 0x4c) (h4d : b0 ≠ 0x4d) :
    decodeFastKeccakExtPrefix (b0 :: t) = none := by
  have h1 : (b0 == 0x48 || b0 == 0x49) = false := by
    simp [beq_false_of_ne h48, beq_false_of_ne h49]
  have h2 : (b0 == 0x48 || b0 == 0x49 || b0 == 0x4c || b0 == 0x4d) = false := by
    simp [beq_false_of_ne h48, beq_false_of_ne h49, beq_false_of_ne h4c, beq_false_of_ne h4d]
  unfold decodeFastKeccakExtPrefix
  split
  · rename_i heq; exact absurd (List.cons.inj heq).1 hc4
  · rename_i rex _ _ _ _ heq
    have : rex = b0 := (List.cons.inj heq).1.symm; subst this; simp [h1]
  · rename_i rex _ _ _ heq
    have : rex = b0 := (List.cons.inj heq).1.symm; subst this; simp [h1]
  · rename_i rex _ _ heq
    have : rex = b0 := (List.cons.inj heq).1.symm; subst this; simp [h2]
  · rfl

private theorem decodeFastKeccakExt_of_b0_b1 (b0 b1 : UInt8) (t : List UInt8)
    (hc4 : b0 ≠ 0xc4) (hc1 : b1 ≠ 0xc1) (hd1 : b1 ≠ 0xd1) (h33 : b1 ≠ 0x33) :
    decodeFastKeccakExtPrefix (b0 :: b1 :: t) = none := by
  unfold decodeFastKeccakExtPrefix
  split
  · rename_i heq; exact absurd (List.cons.inj heq).1 hc4
  · rename_i heq; exact absurd (List.cons.inj (List.cons.inj heq).2).1 hc1
  · rename_i heq; exact absurd (List.cons.inj (List.cons.inj heq).2).1 hd1
  · rename_i heq; exact absurd (List.cons.inj (List.cons.inj heq).2).1 h33
  · rfl

private theorem decodeFastKeccakExt_of_vex (r x b : Bool) (vvvv pp op : UInt8) (t : List UInt8)
    (hop : op ≠ 0xf2) :
    decodeFastKeccakExtPrefix (X86_64RegAllocSuperoptSem.encodeVex256 r x b vvvv pp ++ op :: t) = none := by
  unfold X86_64RegAllocSuperoptSem.encodeVex256
  cases x <;> cases b
  · simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact decodeFastKeccakExt_of_b0 0xc5 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals
    simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append]
    unfold decodeFastKeccakExtPrefix
    split
    · rename_i heq
      have h3 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).2).1
      exact absurd h3 hop
    · rename_i heq; have h0 := (List.cons.inj heq).1; simp [← h0]
    · rename_i heq; have h0 := (List.cons.inj heq).1; simp [← h0]
    · rename_i heq; have h0 := (List.cons.inj heq).1; simp [← h0]
    · rfl

private theorem decodeFastKeccakExt_superopt_none (i : SuperoptInst) (_hwf : wfSuperoptInst i)
    (rest : List UInt8) :
    decodeFastKeccakExtPrefix (encodeSuperoptInst i ++ rest) = none := by
  cases i with
  | linked li =>
    cases li with
    | base b =>
      cases b with
      | pushReg r | popReg r | xorSelf32 r | movImm32Z r _ =>
        cases r
        all_goals
          simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
            List.append_assoc, List.cons_append, List.nil_append]
          exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      | setccAl cc | jccRel32 cc _ =>
        cases cc
        all_goals
          simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
            List.append_assoc, List.cons_append, List.nil_append]
          exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      | jmpRel32 _ | ret =>
        simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
          List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      | movImm64 d _ =>
        cases d
        all_goals
          simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
            List.append_assoc, List.cons_append, List.nil_append]
          exact decodeFastKeccakExt_of_b0_b1 _ _ _ (by decide) (by decide) (by decide) (by decide)
      | loadMemIdx _ b _ | storeMemIdx b _ _ =>
        simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst]
        split
        all_goals
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
      | movzxAl d =>
        cases d
        all_goals
          simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
            List.append_assoc, List.cons_append, List.nil_append]
          exact decodeFastKeccakExt_of_b0_b1 _ _ _ (by decide) (by decide) (by decide) (by decide)
      | movRR _ _ | imulRR _ _ | cmpRR _ _
      | movImm32S _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ | incReg _ | loadSpill _ _ | storeSpill _ _ =>
        simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
          List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
      | aluRR op _ _ =>
        simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
          List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by cases op <;> decide) (by cases op <;> decide) (by cases op <;> decide)
      | aluRI8 _ _ _ | aluRI32 _ _ _ | shiftCl _ _ =>
        simp only [encodeSuperoptInst, encodeLinkedInst, X86_64RegAllocSem.encodeInst,
          List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
      | shiftImm8 op d _ => cases op <;> cases d <;> rfl
    | loadMemSub w _ _ _ =>
      cases w
      all_goals
        simp only [encodeSuperoptInst, encodeLinkedInst, List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
    | storeMemSub w b idx s =>
      cases w with
      | u8 | u32 =>
        simp only [encodeSuperoptInst, encodeLinkedInst, List.append_assoc, List.cons_append, List.nil_append]
        have hr := rexByte_false_ne_ext s.isExt idx.isExt b.isExt
        exact decodeFastKeccakExt_of_b0 _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
      | u16 =>
        simp only [encodeSuperoptInst, encodeLinkedInst, List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    | bswap16Reg r | bswap32Reg r | bswap64Reg r | loadSpillNeg128 r | storeSpillNeg128 r
    | loadSpill32 r _ | storeSpill32 _ r =>
      cases r
      all_goals
        simp only [encodeSuperoptInst, encodeLinkedInst, List.append_assoc, List.cons_append, List.nil_append]
        first
          | exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
          | exact decodeFastKeccakExt_of_b0_b1 _ _ _ (by decide) (by decide) (by decide) (by decide)
    | callRel32 _ =>
      simp only [encodeSuperoptInst, encodeLinkedInst, List.append_assoc, List.cons_append, List.nil_append]
      exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | loadMemDisp w d b disp =>
    cases w with
    | u8 | u16 | u32 =>
      simp only [encodeSuperoptInst, X86_64RegAllocSuperoptSem.optRexLow]
      cases h : (d.isExt || b.isExt || false)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        have hr := rexByte_false_ne_ext d.isExt false b.isExt
        exact decodeFastKeccakExt_of_b0 _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
    | u64 =>
      simp only [encodeSuperoptInst, List.append_assoc, List.cons_append, List.nil_append]
      exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
  | storeMemDisp w b disp s =>
    cases w with
    | u8 =>
      simp only [encodeSuperoptInst, X86_64RegAllocSuperoptSem.optRexLow]
      cases h : (s.isExt || b.isExt || decide (s.enc.toNat ≥ 4))
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        have hr := rexByte_false_ne_ext s.isExt false b.isExt
        exact decodeFastKeccakExt_of_b0 _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
    | u16 =>
      simp only [encodeSuperoptInst, List.append_assoc, List.cons_append, List.nil_append]
      exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    | u32 =>
      simp only [encodeSuperoptInst, X86_64RegAllocSuperoptSem.optRexLow]
      cases h : (s.isExt || b.isExt || false)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        have hr := rexByte_false_ne_ext s.isExt false b.isExt
        exact decodeFastKeccakExt_of_b0 _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
    | u64 =>
      simp only [encodeSuperoptInst, List.append_assoc, List.cons_append, List.nil_append]
      exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
  | leaDisp _ _ _ | imulRRI8 _ _ _ | imulRRI32 _ _ _ =>
    simp only [encodeSuperoptInst, List.append_assoc, List.cons_append, List.nil_append]
    exact decodeFastKeccakExt_of_b0_b1 _ _ _ (rexByte_ne_c4 _ _ _ _) (by decide) (by decide) (by decide)
  | mov32ZextRR d s =>
    simp only [encodeSuperoptInst, X86_64RegAllocSuperoptSem.optRexLow]
    cases h : (s.isExt || d.isExt || false)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      exact decodeFastKeccakExt_of_b0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      have hr := rexByte_false_ne_ext s.isExt false d.isExt
      exact decodeFastKeccakExt_of_b0 _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  | shiftOne op d => cases op <;> cases d <;> rfl
  | vmovdquLoad _ _ _ | vmovdquLoadIdx _ _ _ | vmovdquStore _ _ _ | vmovdquStoreIdx _ _ _
  | vpaddd _ _ _ | vpxor _ _ _ =>
    simp only [encodeSuperoptInst, List.append_assoc, List.cons_append, List.nil_append]
    exact decodeFastKeccakExt_of_vex _ _ _ _ _ _ _ (by decide)
  | vzeroupper => rfl

/-- **Master Raw-Byte Decode Roundtrip Theorem (`decodeFastKeccakPrefix_encodeFastKeccakInst`)**:
Every well-formed `FastKeccakInst` decodes uniquely from its exact raw x86-64/AVX2/BMI1 bytes. -/
theorem decodeFastKeccakPrefix_encodeFastKeccakInst (inst : FastKeccakInst)
    (hwf : wfFastKeccakInst inst) (rest : List UInt8) :
    decodeFastKeccakPrefix (encodeFastKeccakInst inst ++ rest) =
      some (inst, (encodeFastKeccakInst inst).length) := by
  cases inst with
  | superopt si =>
    unfold decodeFastKeccakPrefix encodeFastKeccakInst
    rw [decodeFastKeccakExt_superopt_none si hwf rest,
        decodeSuperoptPrefix_encodeSuperoptInst si hwf rest]
  | rolImm8 dst sh =>
    unfold decodeFastKeccakPrefix
    rw [decodeFastKeccakExt_rolImm8 dst sh rest]; rfl
  | rolOne dst =>
    unfold decodeFastKeccakPrefix
    rw [decodeFastKeccakExt_rolOne dst rest]; rfl
  | xorMemDisp dst base disp =>
    unfold decodeFastKeccakPrefix
    rw [decodeFastKeccakExt_xorMemDisp dst base disp hwf rest]
  | andnRR dst src1 src2 =>
    unfold decodeFastKeccakPrefix
    rw [decodeFastKeccakExt_andnRR dst src1 src2 rest]; rfl

/-! ### Execution Semantics for `FastKeccakInst` & Certified Straight-Line Block Executors -/

/-- Intel SDM 64-bit `rol r64, imm8` / `rol r64, 1` (`sh = shamt % 64`) flag semantics:
    - `sh = 0`: flags unchanged (`prev`).
    - `sh > 0`: `ZF` and `SF` are preserved per Intel SDM, `CF = LSB(res)` (the bit shifted
      from MSB into LSB), and `OF = (MSB(res) XOR CF)` for `sh = 1`, else undefined
      (explicitly cleared to `false`). -/
def flagsOfRol64 (res : BitVec 64) (sh : Nat) (prev : X86Flags) : X86Flags :=
  let c := sh % 64
  if c == 0 then prev
  else
    let cf := res.getLsbD 0
    { zf  := prev.zf
      cf  := cf
      sf  := prev.sf
      of_ := if c == 1 then (res.msb != cf) else false }

/-- Execute a single decoded `FastKeccakInst` on `SuperoptState`. -/
def stepFastKeccakInst (inst : FastKeccakInst) (st : SuperoptState) (nextPc : Nat) :
    Option SuperoptState :=
  match inst with
  | .superopt si => stepSuperoptInst si st nextPc
  | .rolImm8 dst shamt =>
    let res := bvRol64 (st.regs dst) shamt.toNat
    some { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfRol64 res shamt.toNat st.flags
      pc    := nextPc
      steps := st.steps + 1 }
  | .rolOne dst =>
    let res := bvRol64 (st.regs dst) 1
    some { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfRol64 res 1 st.flags
      pc    := nextPc
      steps := st.steps + 1 }
  | .xorMemDisp dst base disp =>
    let addr := st.regs base + disp.toBV64
    let res := st.regs dst ^^^ readU64 st.mem addr
    some { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }
  | .andnRR dst src1 src2 =>
    let res := (~~~ (st.regs src1)) &&& (st.regs src2)
    some { st with
      regs  := updateReg st.regs dst res
      flags := flagsOfTest res
      pc    := nextPc
      steps := st.steps + 1 }

/-- Single raw-byte fetch-decode-execute step on `FastKeccakInst`. -/
def stepFastKeccak (code : List UInt8) (st : SuperoptState) : Option SuperoptState :=
  if st.halted then some st
  else
    match decodeFastKeccakAt code st.pc with
    | some (inst, nextPc) => stepFastKeccakInst inst st nextPc
    | none => none

/-- Multi-step bounded execution of `code : List UInt8` under `FastKeccakInst` semantics. -/
def execFastKeccak (code : List UInt8) : Nat → SuperoptState → Option SuperoptState
  | 0, st => some st
  | n + 1, st =>
    if st.halted then some st
    else
      match stepFastKeccak code st with
      | some st' => execFastKeccak code n st'
      | none => none

private theorem execFastKeccak_succ (code : List UInt8) (n : Nat) (st : SuperoptState) :
    execFastKeccak code (n + 1) st =
      if st.halted then some st
      else match stepFastKeccak code st with
           | some st' => execFastKeccak code n st'
           | none => none := rfl

theorem execFastKeccak_add (code : List UInt8) (n m : Nat) (st st1 : SuperoptState)
    (h1 : execFastKeccak code n st = some st1) :
    execFastKeccak code (n + m) st = execFastKeccak code m st1 := by
  induction n generalizing st with
  | zero =>
    simp only [Nat.zero_add, execFastKeccak, Option.some.injEq] at h1 ⊢
    rw [h1]
  | succ k ih =>
    rw [Nat.succ_add, execFastKeccak_succ]
    rw [execFastKeccak_succ] at h1
    cases hh : st.halted
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hs : stepFastKeccak code st with
      | none => simp [hs] at h1
      | some st' =>
        simp only [hs] at h1 ⊢
        exact ih st' h1
    · simp only [hh, ↓reduceIte, Option.some.injEq] at h1 ⊢
      subst h1
      cases m with
      | zero => rfl
      | succ m' => rw [execFastKeccak_succ]; simp [hh]

private theorem execSuperopt_step_local (code : List UInt8) (n : Nat) (st st' : SuperoptState)
    (hnh : st.halted = false) (hstep : stepSuperopt code st = some st') :
    execSuperopt code (n + 1) st = execSuperopt code n st' := by
  show (if st.halted then some st else match stepSuperopt code st with | some x => execSuperopt code n x | none => none) = _
  simp only [hnh, Bool.false_eq_true, ↓reduceIte, hstep]

private theorem execFastKeccak_step_local (code : List UInt8) (n : Nat) (st st' : SuperoptState)
    (hnh : st.halted = false) (hstep : stepFastKeccak code st = some st') :
    execFastKeccak code (n + 1) st = execFastKeccak code n st' := by
  rw [execFastKeccak_succ]
  simp only [hnh, Bool.false_eq_true, ↓reduceIte, hstep]

/-- Certified raw-byte sequence matcher for `SuperoptInst` blocks starting at `pc`. -/
def matchSuperoptBlockAt (code : List UInt8) (pc : Nat) : List SuperoptInst → Bool
  | [] => true
  | i :: rest =>
    match decodeSuperoptAt code pc with
    | some (decI, nextPc) =>
      decI == i && nextPc == pc + (encodeSuperoptInst i).length &&
      matchSuperoptBlockAt code nextPc rest
    | none => false

/-- Symbolic straight-line execution of a `SuperoptInst` block (verifying sequential PC advance). -/
def execSuperoptBlock : List SuperoptInst → SuperoptState → Option SuperoptState
  | [], st => some st
  | i :: rest, st =>
    if st.halted then none
    else
      let nextPc := st.pc + (encodeSuperoptInst i).length
      match stepSuperoptInst i st nextPc with
      | some st' => if st'.pc == nextPc then execSuperoptBlock rest st' else none
      | none => none

/-- **Certified Straight-Line Lifting Theorem (`matchSuperoptBlockAt_sound`)**:
Any straight-line `SuperoptInst` block validated by `matchSuperoptBlockAt code st.pc is = true`
executes identically on the raw machine bytes `code` under `X86_64RegAllocSuperoptSem.execSuperopt`. -/
theorem matchSuperoptBlockAt_sound
    (code : List UInt8) (is : List SuperoptInst) (st st' : SuperoptState)
    (hm : matchSuperoptBlockAt code st.pc is = true)
    (hblk : execSuperoptBlock is st = some st') :
    execSuperopt code is.length st = some st' := by
  induction is generalizing st with
  | nil =>
    simp only [execSuperoptBlock, Option.some.injEq] at hblk
    subst hblk; rfl
  | cons i rest ih =>
    unfold matchSuperoptBlockAt at hm
    unfold execSuperoptBlock at hblk
    cases hh : st.halted
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hblk
      cases hdec : decodeSuperoptAt code st.pc with
      | none => simp [hdec] at hm
      | some v =>
        rcases v with ⟨decI, nextPc⟩
        simp only [hdec, Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨⟨rfl, hnpc⟩, hmRest⟩
        cases hstep : stepSuperoptInst decI st (st.pc + (encodeSuperoptInst decI).length) with
        | none => simp [hstep] at hblk
        | some st1 =>
          simp only [hstep] at hblk
          cases hpc1 : (st1.pc == st.pc + (encodeSuperoptInst decI).length)
          · simp [hpc1] at hblk
          · simp only [hpc1, ↓reduceIte] at hblk
            have hpcEq : st1.pc = nextPc := (beq_iff_eq.mp hpc1).trans hnpc.symm
            have hs : stepSuperopt code st = some st1 := by
              simp only [stepSuperopt, hh, Bool.false_eq_true, ↓reduceIte, hdec, hnpc, hstep]
            rw [List.length_cons, execSuperopt_step_local code rest.length st st1 hh hs]
            exact ih st1 (hpcEq ▸ hmRest) hblk
    · simp [hh] at hblk

/-- Certified raw-byte sequence matcher for `FastKeccakInst` blocks starting at `pc`. -/
def matchFastBlockAt (code : List UInt8) (pc : Nat) : List FastKeccakInst → Bool
  | [] => true
  | i :: rest =>
    match decodeFastKeccakAt code pc with
    | some (decI, nextPc) =>
      decI == i && nextPc == pc + (encodeFastKeccakInst i).length &&
      matchFastBlockAt code nextPc rest
    | none => false

/-- Symbolic straight-line execution of a `FastKeccakInst` block (verifying sequential PC advance). -/
def execFastBlock : List FastKeccakInst → SuperoptState → Option SuperoptState
  | [], st => some st
  | i :: rest, st =>
    if st.halted then none
    else
      let nextPc := st.pc + (encodeFastKeccakInst i).length
      match stepFastKeccakInst i st nextPc with
      | some st' => if st'.pc == nextPc then execFastBlock rest st' else none
      | none => none

/-- **Certified Straight-Line Lifting Theorem (`matchFastBlockAt_sound`)**:
Any straight-line `FastKeccakInst` block validated by `matchFastBlockAt code st.pc is = true`
executes identically on the raw machine bytes `code` under `execFastKeccak`. -/
theorem matchFastBlockAt_sound
    (code : List UInt8) (is : List FastKeccakInst) (st st' : SuperoptState)
    (hm : matchFastBlockAt code st.pc is = true)
    (hblk : execFastBlock is st = some st') :
    execFastKeccak code is.length st = some st' := by
  induction is generalizing st with
  | nil =>
    simp only [execFastBlock, Option.some.injEq] at hblk
    subst hblk; rfl
  | cons i rest ih =>
    unfold matchFastBlockAt at hm
    unfold execFastBlock at hblk
    cases hh : st.halted
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hblk
      cases hdec : decodeFastKeccakAt code st.pc with
      | none => simp [hdec] at hm
      | some v =>
        rcases v with ⟨decI, nextPc⟩
        simp only [hdec, Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨⟨rfl, hnpc⟩, hmRest⟩
        cases hstep : stepFastKeccakInst decI st (st.pc + (encodeFastKeccakInst decI).length) with
        | none => simp [hstep] at hblk
        | some st1 =>
          simp only [hstep] at hblk
          cases hpc1 : (st1.pc == st.pc + (encodeFastKeccakInst decI).length)
          · simp [hpc1] at hblk
          · simp only [hpc1, ↓reduceIte] at hblk
            have hpcEq : st1.pc = nextPc := (beq_iff_eq.mp hpc1).trans hnpc.symm
            have hs : stepFastKeccak code st = some st1 := by
              simp only [stepFastKeccak, hh, Bool.false_eq_true, ↓reduceIte, hdec, hnpc, hstep]
            rw [List.length_cons, execFastKeccak_step_local code rest.length st st1 hh hs]
            exact ih st1 (hpcEq ▸ hmRest) hblk
    · simp [hh] at hblk

/-- O(N) tail-advancing raw-byte matcher for `FastKeccakInst` blocks (avoids repeated `code.drop pc`). -/
def matchFastBytes : List UInt8 → List FastKeccakInst → Bool
  | _, [] => true
  | bs, i :: rest =>
    match decodeFastKeccakPrefix bs with
    | some (decI, len) =>
      decI == i && len == (encodeFastKeccakInst i).length &&
      matchFastBytes (bs.drop len) rest
    | none => false

theorem matchFastBytes_to_block (code : List UInt8) (pc : Nat) (is : List FastKeccakInst)
    (hm : matchFastBytes (code.drop pc) is = true) :
    matchFastBlockAt code pc is = true := by
  induction is generalizing pc with
  | nil => rfl
  | cons i rest ih =>
    unfold matchFastBytes at hm
    unfold matchFastBlockAt decodeFastKeccakAt
    cases hdec : decodeFastKeccakPrefix (code.drop pc) with
    | none => simp [hdec] at hm
    | some v =>
      rcases v with ⟨decI, len⟩
      simp only [hdec, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      rcases hm with ⟨⟨rfl, hlen⟩, hmRest⟩
      refine ⟨⟨rfl, by omega⟩, ?_⟩
      rw [List.drop_drop] at hmRest
      exact ih (pc + len) hmRest

/-- Chunk-skipping byte-slice helper: skips whole 64-byte chunks in O(pc/64) before flattening. -/
def dropChunks : List (List UInt8) → Nat → List UInt8
  | [], _ => []
  | c :: cs, n =>
    if n < c.length then c.drop n ++ cs.flatten
    else dropChunks cs (n - c.length)

theorem dropChunks_eq_drop_flatten (chunks : List (List UInt8)) (n : Nat) :
    dropChunks chunks n = chunks.flatten.drop n := by
  induction chunks generalizing n with
  | nil => simp [dropChunks]
  | cons c cs ih =>
    unfold dropChunks
    rw [List.flatten_cons, List.drop_append]
    split
    · rename_i hlt
      have hsub : n - c.length = 0 := by omega
      simp [hsub]
    · rename_i hge
      have hdrop : c.drop n = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, List.nil_append, ih (n - c.length)]

theorem matchFastChunks_to_block (chunks : List (List UInt8)) (pc : Nat) (is : List FastKeccakInst)
    (hm : matchFastBytes (dropChunks chunks pc) is = true) :
    matchFastBlockAt chunks.flatten pc is = true := by
  rw [dropChunks_eq_drop_flatten] at hm
  exact matchFastBytes_to_block chunks.flatten pc is hm

/-- O(1)-step composition lemmas for straight-line `execSuperoptBlock` and `execFastBlock`. -/
private theorem execSuperoptBlock_cons {i : SuperoptInst} {rest : List SuperoptInst}
    {st st1 st2 : SuperoptState} {len : Nat}
    (hlen : (encodeSuperoptInst i).length = len)
    (hnh : st.halted = false)
    (hs : stepSuperoptInst i st (st.pc + len) = some st1)
    (hpc : st1.pc = st.pc + len)
    (hrest : execSuperoptBlock rest st1 = some st2) :
    execSuperoptBlock (i :: rest) st = some st2 := by
  unfold execSuperoptBlock
  simp only [hnh, Bool.false_eq_true, ↓reduceIte, hlen, hs, hpc, beq_self_eq_true, hrest]

private theorem execFastBlock_cons {i : FastKeccakInst} {rest : List FastKeccakInst}
    {st st1 st2 : SuperoptState} {len : Nat}
    (hlen : (encodeFastKeccakInst i).length = len)
    (hnh : st.halted = false)
    (hs : stepFastKeccakInst i st (st.pc + len) = some st1)
    (hpc : st1.pc = st.pc + len)
    (hrest : execFastBlock rest st1 = some st2) :
    execFastBlock (i :: rest) st = some st2 := by
  unfold execFastBlock
  simp only [hnh, Bool.false_eq_true, ↓reduceIte, hlen, hs, hpc, beq_self_eq_true, hrest]

/-- O(1)-chunk single-instruction decode helper for `Keccak` raw bytes. -/
theorem decodeFastKeccakAt_of_dropChunks (chunks : List (List UInt8)) (pc : Nat)
    (inst : FastKeccakInst) (len : Nat)
    (h : decodeFastKeccakPrefix (dropChunks chunks pc) = some (inst, len)) :
    decodeFastKeccakAt chunks.flatten pc = some (inst, pc + len) := by
  rw [dropChunks_eq_drop_flatten] at h
  unfold decodeFastKeccakAt
  rw [h]

/-- Initial `SuperoptState` from a System V AMD64 `MemAbiInitState` over arbitrary `(stackMem0 : Mem)`
and arbitrary initial `(ymms0 : YmmFile)` (matching `X86_64RegAllocLinkedSem.mkUnifiedMem`). -/
def initFastAbiState (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem)
    (ymms0 : YmmFile) : SuperoptState where
  regs := fun r =>
    match r with
    | .rdi => init.rdi   | .rsi => init.rsi   | .rdx => init.rdx   | .rcx => init.rcx
    | .rax => init.rax0  | .r8  => init.r8_0  | .r9  => init.r9_0  | .r10 => init.r10_0
    | .r11 => init.r11_0 | .rbx => init.rbx0  | .rbp => init.rbp0  | .r12 => init.r12_0
    | .r13 => init.r13_0 | .r14 => init.r14_0 | .r15 => init.r15_0 | .rsp => init.rsp0
  ymms   := ymms0
  flags  := { zf := init.zf0.getD false, sf := init.sf0.getD false,
              of_ := init.of0.getD false, cf := init.cf0.getD false }
  mem    := mkUnifiedMem init.rsp0 stackLimit init.mem0 stackMem0 init.retAddr
  pc     := 0
  halted := false
  steps  := 0

/-! ### Shared Address, Memory & BitVec Algebra Helpers -/

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

private theorem bv64_add_ofNat_ne {a : BitVec 64} {m n : Nat}
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (hne : m ≠ n) :
    a + BitVec.ofNat 64 m ≠ a + BitVec.ofNat 64 n := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h1
  have := a.isLt
  omega

private theorem writeU8Bv_apply_eq (m : Mem) (addr : BitVec 64) (b : BitVec 8) :
    writeU8Bv m addr b addr = UInt8.ofBitVec b := by
  simp [writeU8Bv, NobleMemSem.writeU8]

private theorem writeU8Bv_apply_ne (m : Mem) (addr a : BitVec 64) (b : BitVec 8) (h : a ≠ addr) :
    writeU8Bv m addr b a = m a := by
  simp [writeU8Bv, NobleMemSem.writeU8, beq_false_of_ne h]

private theorem writeU64_byte_at (m : Mem) (addr v : BitVec 64) (k : Nat) (hk : k < 8) :
    writeU64 m addr v (addr + BitVec.ofNat 64 k) = UInt8.ofBitVec (v.extractLsb' (8 * k) 8) := by
  rw [← writeMem64Le_eq_writeU64]
  unfold writeMem64Le
  match k with
  | 0 => simp [BitVec.add_zero]
  | 1 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 1 ≠ 0)]
  | 2 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 2 ≠ 0),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 2 ≠ 1)]
  | 3 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 3 ≠ 0),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 3 ≠ 1),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 3 ≠ 2)]
  | 4 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 4 ≠ 0),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 4 ≠ 1),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 4 ≠ 2),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 4 ≠ 3)]
  | 5 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 5 ≠ 0),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 5 ≠ 1),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 5 ≠ 2),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 5 ≠ 3),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 5 ≠ 4)]
  | 6 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 6 ≠ 0),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 6 ≠ 1),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 6 ≠ 2),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 6 ≠ 3),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 6 ≠ 4),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 6 ≠ 5)]
  | 7 => simp [bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 0),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 1),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 2),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 3),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 4),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 5),
               bv64_add_ofNat_ne (by decide) (by decide) (by decide : 7 ≠ 6)]
  | _ + 8 => omega

private theorem writeU64_outside (m : Mem) (addr v a : BitVec 64)
    (hout : ∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) :
    writeU64 m addr v a = m a := by
  rw [← writeMem64Le_eq_writeU64]
  exact writeMem64Le_outside m addr v a hout

private theorem readU64_extractByte (m : Mem) (addr : BitVec 64) (k : Nat) (hk : k < 8) :
    (readU64 m addr).extractLsb' (8 * k) 8 = readU8Bv m (addr + BitVec.ofNat 64 k) := by
  have hbit : ∀ b : Nat, b < 8 →
      ((readU64 m addr).extractLsb' (8 * k) 8).getLsbD b =
      (readU8Bv m (addr + BitVec.ofNat 64 k)).getLsbD b := by
    intro b hb
    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    rw [← readMem64Le_eq_readU64]
    -- Expand readMem64Le bit-by-bit
    unfold readMem64Le readU8Bv
    have hsh : ∀ (u : UInt8) (sh bit : Nat), sh < 64 → bit < 64 →
        (BitVec.zeroExtend 64 u.toBitVec <<< sh).getLsbD bit =
          if sh ≤ bit ∧ bit < sh + 8 then u.toBitVec.getLsbD (bit - sh) else false := by
      intro u sh bit hsh hbit64
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases h1 : sh ≤ bit
      · by_cases h2 : bit < sh + 8
        · simp [h1, h2, show ¬(bit < sh) by omega, hbit64, show bit - sh < 64 by omega]
        · have hge := BitVec.getLsbD_of_ge u.toBitVec (bit - sh) (by omega)
          simp [h1, h2, show ¬(bit < sh) by omega, hge]
      · simp [h1, show bit < sh by omega]
    have h0 : ∀ (u : UInt8) (bit : Nat), bit < 64 →
        (BitVec.zeroExtend 64 u.toBitVec).getLsbD bit =
          if bit < 8 then u.toBitVec.getLsbD bit else false := by
      intro u bit hbit64
      rw [BitVec.getLsbD_setWidth]
      by_cases h : bit < 8
      · simp [h, hbit64]
      · simp [h, BitVec.getLsbD_of_ge u.toBitVec bit (by omega)]
    simp only [BitVec.getLsbD_or,
      h0 _ (8 * k + b) (by omega),
      hsh _ 8  (8 * k + b) (by decide) (by omega),
      hsh _ 16 (8 * k + b) (by decide) (by omega),
      hsh _ 24 (8 * k + b) (by decide) (by omega),
      hsh _ 32 (8 * k + b) (by decide) (by omega),
      hsh _ 40 (8 * k + b) (by decide) (by omega),
      hsh _ 48 (8 * k + b) (by decide) (by omega),
      hsh _ 56 (8 * k + b) (by decide) (by omega)]
    match k with
    | 0 => simp [hb, show ¬(8 ≤ b) by omega, show ¬(16 ≤ b) by omega, show ¬(24 ≤ b) by omega,
                 show ¬(32 ≤ b) by omega, show ¬(40 ≤ b) by omega, show ¬(48 ≤ b) by omega,
                 show ¬(56 ≤ b) by omega]
    | 1 => simp [hb, show ¬(8 + b < 8) by omega, show 8 ≤ 8 + b by omega, show 8 + b < 16 by omega,
                 show ¬(16 ≤ 8 + b) by omega, show ¬(24 ≤ 8 + b) by omega, show ¬(32 ≤ 8 + b) by omega,
                 show ¬(40 ≤ 8 + b) by omega, show ¬(48 ≤ 8 + b) by omega, show ¬(56 ≤ 8 + b) by omega,
                 show 8 + b - 8 = b by omega]
    | 2 => simp [hb, show ¬(16 + b < 8) by omega, show ¬(16 + b < 16) by omega, show 16 ≤ 16 + b by omega,
                 show 16 + b < 24 by omega, show ¬(24 ≤ 16 + b) by omega, show ¬(32 ≤ 16 + b) by omega,
                 show ¬(40 ≤ 16 + b) by omega, show ¬(48 ≤ 16 + b) by omega, show ¬(56 ≤ 16 + b) by omega,
                 show 16 + b - 16 = b by omega]
    | 3 => simp [hb, show ¬(24 + b < 8) by omega, show ¬(24 + b < 16) by omega, show ¬(24 + b < 24) by omega,
                 show 24 ≤ 24 + b by omega, show 24 + b < 32 by omega, show ¬(32 ≤ 24 + b) by omega,
                 show ¬(40 ≤ 24 + b) by omega, show ¬(48 ≤ 24 + b) by omega, show ¬(56 ≤ 24 + b) by omega,
                 show 24 + b - 24 = b by omega]
    | 4 => simp [hb, show ¬(32 + b < 8) by omega, show ¬(32 + b < 16) by omega, show ¬(32 + b < 24) by omega,
                 show ¬(32 + b < 32) by omega, show 32 ≤ 32 + b by omega, show 32 + b < 40 by omega,
                 show ¬(40 ≤ 32 + b) by omega, show ¬(48 ≤ 32 + b) by omega, show ¬(56 ≤ 32 + b) by omega,
                 show 32 + b - 32 = b by omega]
    | 5 => simp [hb, show ¬(40 + b < 8) by omega, show ¬(40 + b < 16) by omega, show ¬(40 + b < 24) by omega,
                 show ¬(40 + b < 32) by omega, show ¬(40 + b < 40) by omega, show 40 ≤ 40 + b by omega,
                 show 40 + b < 48 by omega, show ¬(48 ≤ 40 + b) by omega, show ¬(56 ≤ 40 + b) by omega,
                 show 40 + b - 40 = b by omega]
    | 6 => simp [hb, show ¬(48 + b < 8) by omega, show ¬(48 + b < 16) by omega, show ¬(48 + b < 24) by omega,
                 show ¬(48 + b < 32) by omega, show ¬(48 + b < 40) by omega, show ¬(48 + b < 48) by omega,
                 show 48 ≤ 48 + b by omega, show 48 + b < 56 by omega, show ¬(56 ≤ 48 + b) by omega,
                 show 48 + b - 48 = b by omega]
    | 7 => simp [hb, show ¬(56 + b < 8) by omega, show ¬(56 + b < 16) by omega, show ¬(56 + b < 24) by omega,
                 show ¬(56 + b < 32) by omega, show ¬(56 + b < 40) by omega, show ¬(56 + b < 48) by omega,
                 show ¬(56 + b < 56) by omega, show 56 ≤ 56 + b by omega, show 56 + b < 64 by omega,
                 show 56 + b - 56 = b by omega]
    | _ + 8 => omega
  exact BitVec.eq_of_getLsbD_eq hbit

private theorem span_not_in_stack_of_disjoint
    (rsp0 : BitVec 64) (stackLimit : Nat) (readable writable : List MemRange)
    (hdisj : StackMemDisjoint rsp0 stackLimit readable writable)
    (base : BitVec 64) (len : Nat) (hlen : len < 2 ^ 64)
    (hspan : inAnyRangeSpanB base len writable = true)
    (k : Nat) (hk : k < len) :
    ¬ inStackRegion rsp0 stackLimit (base + BitVec.ofNat 64 k) := by
  intro hin
  rcases NobleMemSem.inAnyRangeSpanB_exists hspan with ⟨r, hrmem, hrspan⟩
  have hbyteIn : inRange (base + BitVec.ofNat 64 k) r :=
    NobleMemSem.span_byte_inRange_offset base len k r hlen hk hrspan
  rcases hdisj with ⟨hlim, _, hstNoWrap, _, hdisjW⟩
  rcases hdisjW r hrmem with ⟨hrNoWrap, hnoOv⟩
  rcases hin with ⟨off, hoff, haEq⟩
  have hinStack : inRange (base + BitVec.ofNat 64 k) (X86_64CallLinkSem.stackRange rsp0 stackLimit) := by
    have hsub : (rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 off - (rsp0 - BitVec.ofNat 64 stackLimit) = BitVec.ofNat 64 off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    unfold inRange NobleMemSem.inRangeB X86_64CallLinkSem.stackRange
    simp only [BitVec.ult]
    apply decide_eq_true
    rw [haEq, hsub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
               Nat.mod_eq_of_lt (by omega : stackLimit + 8 < 2 ^ 64)]
    exact hoff
  exact NobleMemSem.rangesDisjointB_sound r (X86_64CallLinkSem.stackRange rsp0 stackLimit)
    (base + BitVec.ofNat 64 k) hrNoWrap hstNoWrap hnoOv hbyteIn hinStack

/-! ============================================================================
    SECTION 2: Part A — Verbatim 246-Byte Zero-Stall AVX2
               `noble_sha3_sponge_absorb_pad` (`sha3AbsorbPadFastChunks`)
    ============================================================================ -/

/-- Exact 246-byte zero-stall AVX2 x86-64 machine code for `noble_sha3_sponge_absorb_pad`
(100% pure `X86_64RegAllocSuperoptSem.SuperoptInst`, 8 B static stack vs 248 B, 246 B vs 907 B). -/
def sha3AbsorbPadFastChunks : List (List UInt8) :=
[
  [0x48, 0x83, 0xfa, 0x01, 0x0f, 0x87, 0xe4, 0x00, 0x00, 0x00, 0x48, 0x81, 0xf9, 0x88, 0x00, 0x00, 0x00, 0x0f, 0x87, 0xd7, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x07, 0xc5, 0xfe, 0x6f, 0x0e, 0xc5, 0xfe, 0x6f, 0x57, 0x20, 0xc5, 0xfe, 0x6f, 0x5e, 0x20, 0xc5, 0xfd, 0xef, 0xc1, 0xc5, 0xed, 0xef, 0xd3, 0xc5, 0xfe, 0x6f, 0x67, 0x40, 0xc5, 0xfe, 0x6f, 0x6e, 0x40, 0xc5, 0xfe, 0x6f, 0x77, 0x60],
  [0xc5, 0xfe, 0x6f, 0x7e, 0x60, 0xc5, 0xdd, 0xef, 0xe5, 0xc5, 0xcd, 0xef, 0xf7, 0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x86, 0x80, 0x00, 0x00, 0x00, 0x4c, 0x31, 0xc0, 0x48, 0x81, 0xf9, 0x88, 0x00, 0x00, 0x00, 0x0f, 0x84, 0x60, 0x00, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0x0c, 0x0f, 0x44, 0x0f, 0xb6, 0x14, 0x0e, 0x48, 0x6b, 0xd2, 0x19, 0x48, 0x83, 0xc2, 0x06, 0x4d, 0x31, 0xd1],
  [0x49, 0x31, 0xd1, 0x48, 0x81, 0xf9, 0x87, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x07, 0x00, 0x00, 0x00, 0x49, 0x81, 0xf1, 0x80, 0x00, 0x00, 0x00, 0x49, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x4c, 0x31, 0xc0, 0xc5, 0xfe, 0x7f, 0x07, 0xc5, 0xfe, 0x7f, 0x57, 0x20, 0xc5, 0xfe, 0x7f, 0x67, 0x40, 0xc5, 0xfe, 0x7f, 0x77, 0x60, 0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00, 0x44, 0x88],
  [0x0c, 0x0f, 0xc5, 0xf8, 0x77, 0xb8, 0x88, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xfe, 0x7f, 0x07, 0xc5, 0xfe, 0x7f, 0x57, 0x20, 0xc5, 0xfe, 0x7f, 0x67, 0x40, 0xc5, 0xfe, 0x7f, 0x77, 0x60, 0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00, 0xc5, 0xf8, 0x77, 0xb8, 0x88, 0x00, 0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0xea, 0xff, 0xff, 0xff, 0xc3]
]

/-- Exact static stack bound for `sha3AbsorbPadFastChunks`: 0 B local frame + 8 B caller ret slot. -/
def sha3AbsorbPadFastStaticStackBound : Nat := 8

theorem sha3AbsorbPadFastChunks_length : sha3AbsorbPadFastChunks.flatten.length = 246 := rfl

-- Structured basic blocks of `sha3AbsorbPadFastChunks` (100% pure `SuperoptInst`)
private def sha3LoadXorInsts : List SuperoptInst :=
  [ .vmovdquLoad .ymm0 .rdi .zero,
    .vmovdquLoad .ymm1 .rsi .zero,
    .vmovdquLoad .ymm2 .rdi (.disp8 (32#8)),
    .vmovdquLoad .ymm3 .rsi (.disp8 (32#8)),
    .vpxor .ymm0 .ymm0 .ymm1,
    .vpxor .ymm2 .ymm2 .ymm3,
    .vmovdquLoad .ymm4 .rdi (.disp8 (64#8)),
    .vmovdquLoad .ymm5 .rsi (.disp8 (64#8)),
    .vmovdquLoad .ymm6 .rdi (.disp8 (96#8)),
    .vmovdquLoad .ymm7 .rsi (.disp8 (96#8)),
    .vpxor .ymm4 .ymm4 .ymm5,
    .vpxor .ymm6 .ymm6 .ymm7,
    .loadMemDisp .u64 .rax .rdi (.disp32 (128#32)),
    .loadMemDisp .u64 .r8 .rsi (.disp32 (128#32)),
    .linked (.base (.aluRR .bxor .rax .r8)),
    .linked (.base (.cmpRI32 .rcx (0x00000088#32))) ]

private def sha3PadPrepInsts : List SuperoptInst :=
  [ .linked (.loadMemSub .u8 .r9 .rdi .rcx),
    .linked (.loadMemSub .u8 .r10 .rsi .rcx),
    .imulRRI8 .rdx .rdx (25#8),
    .linked (.base (.aluRI8 .add .rdx (6#8))),
    .linked (.base (.aluRR .bxor .r9 .r10)),
    .linked (.base (.aluRR .bxor .r9 .rdx)),
    .linked (.base (.cmpRI32 .rcx (0x00000087#32))) ]

private def sha3PadStoreInsts : List SuperoptInst :=
  [ .linked (.base (.movImm64 .r8 (0x8000000000000000#64))),
    .linked (.base (.aluRR .bxor .rax .r8)),
    .vmovdquStore .rdi .zero .ymm0,
    .vmovdquStore .rdi (.disp8 (32#8)) .ymm2,
    .vmovdquStore .rdi (.disp8 (64#8)) .ymm4,
    .vmovdquStore .rdi (.disp8 (96#8)) .ymm6,
    .storeMemDisp .u64 .rdi (.disp32 (128#32)) .rax,
    .linked (.storeMemSub .u8 .rdi .rcx .r9),
    .vzeroupper,
    .linked (.base (.movImm32Z .rax (0x00000088#32))),
    .linked (.base .ret) ]

private def sha3NoPadStoreInsts : List SuperoptInst :=
  [ .vmovdquStore .rdi .zero .ymm0,
    .vmovdquStore .rdi (.disp8 (32#8)) .ymm2,
    .vmovdquStore .rdi (.disp8 (64#8)) .ymm4,
    .vmovdquStore .rdi (.disp8 (96#8)) .ymm6,
    .storeMemDisp .u64 .rdi (.disp32 (128#32)) .rax,
    .vzeroupper,
    .linked (.base (.movImm32Z .rax (0x00000088#32))),
    .linked (.base .ret) ]

private def sha3InvalidInsts : List SuperoptInst :=
  [ .linked (.base (.movImm32S .rax (0xffffffea#32))),
    .linked (.base .ret) ]

-- Kernel-checked raw-byte decode certificates (`rfl`, 0 ms!)
private theorem sha3_dec_0 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 0 =
      some (.linked (.base (.cmpRI8 .rdx (1#8))), 4) := rfl
private theorem sha3_dec_4 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 4 =
      some (.linked (.base (.jccRel32 .ugt (0x000000e4#32))), 10) := rfl
private theorem sha3_dec_10 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 10 =
      some (.linked (.base (.cmpRI32 .rcx (0x00000088#32))), 17) := rfl
private theorem sha3_dec_17 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 17 =
      some (.linked (.base (.jccRel32 .ugt (0x000000d7#32))), 23) := rfl
private theorem sha3_match_loadXor :
    matchSuperoptBlockAt sha3AbsorbPadFastChunks.flatten 23 sha3LoadXorInsts = true := rfl
private theorem sha3_dec_101 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 101 =
      some (.linked (.base (.jccRel32 .eq (0x00000060#32))), 107) := rfl
private theorem sha3_match_padPrep :
    matchSuperoptBlockAt sha3AbsorbPadFastChunks.flatten 107 sha3PadPrepInsts = true := rfl
private theorem sha3_dec_138 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 138 =
      some (.linked (.base (.jccRel32 .ne (0x00000007#32))), 144) := rfl
private theorem sha3_dec_144 :
    decodeSuperoptAt sha3AbsorbPadFastChunks.flatten 144 =
      some (.linked (.base (.aluRI32 .bxor .r9 (0x00000080#32))), 151) := rfl
private theorem sha3_match_padStore :
    matchSuperoptBlockAt sha3AbsorbPadFastChunks.flatten 151 sha3PadStoreInsts = true := rfl
private theorem sha3_match_noPadStore :
    matchSuperoptBlockAt sha3AbsorbPadFastChunks.flatten 203 sha3NoPadStoreInsts = true := rfl
private theorem sha3_match_invalid :
    matchSuperoptBlockAt sha3AbsorbPadFastChunks.flatten 238 sha3InvalidInsts = true := rfl

/-- Pure byte-level specification of the 136-byte rate XOR `state[0..136) ^= blk[0..136)`. -/
def sha3Xor136Mem (m0 : Mem) (statePtr blkPtr : BitVec 64) : Mem :=
  let m1 := writeYmm256 m0 (statePtr + 0#64)  (vpxorVal (readYmm256 m0 (statePtr + 0#64))  (readYmm256 m0 (blkPtr + 0#64)))
  let m2 := writeYmm256 m1 (statePtr + 32#64) (vpxorVal (readYmm256 m0 (statePtr + 32#64)) (readYmm256 m0 (blkPtr + 32#64)))
  let m3 := writeYmm256 m2 (statePtr + 64#64) (vpxorVal (readYmm256 m0 (statePtr + 64#64)) (readYmm256 m0 (blkPtr + 64#64)))
  let m4 := writeYmm256 m3 (statePtr + 96#64) (vpxorVal (readYmm256 m0 (statePtr + 96#64)) (readYmm256 m0 (blkPtr + 96#64)))
  writeU64 m4 (statePtr + 128#64) (readU64 m0 (statePtr + 128#64) ^^^ readU64 m0 (blkPtr + 128#64))

private theorem sha3Xor136Mem_at_lt136 (m0 : Mem) (statePtr blkPtr : BitVec 64)
    (k : Nat) (hk : k < 136) :
    sha3Xor136Mem m0 statePtr blkPtr (statePtr + BitVec.ofNat 64 k) =
      UInt8.ofBitVec (readU8Bv m0 (statePtr + BitVec.ofNat 64 k) ^^^
                      readU8Bv m0 (blkPtr + BitVec.ofNat 64 k)) := by
  unfold sha3Xor136Mem
  by_cases h128 : 128 ≤ k
  · have hsub : k - 128 < 8 := by omega
    have ha : statePtr + BitVec.ofNat 64 k = statePtr + 128#64 + BitVec.ofNat 64 (k - 128) := by
      rw [bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
    rw [ha, writeU64_byte_at _ _ _ (k - 128) hsub]
    have hex : ((readU64 m0 (statePtr + 128#64) ^^^ readU64 m0 (blkPtr + 128#64)).extractLsb' (8 * (k - 128)) 8) =
        (readU64 m0 (statePtr + 128#64)).extractLsb' (8 * (k - 128)) 8 ^^^
        (readU64 m0 (blkPtr + 128#64)).extractLsb' (8 * (k - 128)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]
    rw [hex, readU64_extractByte m0 _ (k - 128) hsub, readU64_extractByte m0 _ (k - 128) hsub,
        bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
  · rw [writeU64_outside _ _ _ _ (fun j hj => by
      rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
    by_cases h96 : 96 ≤ k
    · have hsub : k - 96 < 32 := by omega
      have ha : statePtr + BitVec.ofNat 64 k = statePtr + 96#64 + BitVec.ofNat 64 (k - 96) := by
        rw [bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
      rw [ha, writeYmm256_readByte _ _ _ (k - 96) hsub, getByte_vpxor,
          getByte_readYmm256 _ _ _ hsub, getByte_readYmm256 _ _ _ hsub,
          bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
    · rw [writeYmm256_outside _ _ _ _ (fun j hj => by
        rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
      by_cases h64 : 64 ≤ k
      · have hsub : k - 64 < 32 := by omega
        have ha : statePtr + BitVec.ofNat 64 k = statePtr + 64#64 + BitVec.ofNat 64 (k - 64) := by
          rw [bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
        rw [ha, writeYmm256_readByte _ _ _ (k - 64) hsub, getByte_vpxor,
            getByte_readYmm256 _ _ _ hsub, getByte_readYmm256 _ _ _ hsub,
            bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
      · rw [writeYmm256_outside _ _ _ _ (fun j hj => by
          rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
        by_cases h32 : 32 ≤ k
        · have hsub : k - 32 < 32 := by omega
          have ha : statePtr + BitVec.ofNat 64 k = statePtr + 32#64 + BitVec.ofNat 64 (k - 32) := by
            rw [bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
          rw [ha, writeYmm256_readByte _ _ _ (k - 32) hsub, getByte_vpxor,
              getByte_readYmm256 _ _ _ hsub, getByte_readYmm256 _ _ _ hsub,
              bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
        · rw [writeYmm256_outside _ _ _ _ (fun j hj => by
            rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
          have ha : statePtr + BitVec.ofNat 64 k = statePtr + 0#64 + BitVec.ofNat 64 k := by
            simp [BitVec.add_zero]
          rw [ha, writeYmm256_readByte _ _ _ k (by omega), getByte_vpxor,
              getByte_readYmm256 _ _ _ (by omega), getByte_readYmm256 _ _ _ (by omega)]
          simp [BitVec.add_zero]

private theorem sha3Xor136Mem_outside (m0 : Mem) (statePtr blkPtr a : BitVec 64)
    (hout : ∀ k : Nat, k < 136 → a ≠ statePtr + BitVec.ofNat 64 k) :
    sha3Xor136Mem m0 statePtr blkPtr a = m0 a := by
  unfold sha3Xor136Mem
  rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (128 + j) (by omega))]
  rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (96 + j) (by omega))]
  rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (64 + j) (by omega))]
  rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (32 + j) (by omega))]
  rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact hout j (by omega))]

/-- Exact equivalence between the 17-lane scalar `StoreWorldStmt` loop in `sha3AbsorbPadProg`
and `sha3Xor136Mem`. -/
private theorem sha3_sw_loop_eq_xor136
    (statePtr blkPtr : BitVec 64) (hdisj : DisjointSpan statePtr 200 blkPtr 136)
    (m0 : Mem) (base k : Nat) (hbk : base + k ≤ 17) (env : SlotEnv)
    (he0 : env 0 = statePtr) (he1 : env 1 = blkPtr) (he6 : env 6 = 8#64)
    (he20 : env 20 = BitVec.ofNat 64 base)
    (mCur : Mem)
    (hmIn : ∀ j : Nat, j < 8 * base →
      mCur (statePtr + BitVec.ofNat 64 j) =
        UInt8.ofBitVec (readU8Bv m0 (statePtr + BitVec.ofNat 64 j) ^^^
                        readU8Bv m0 (blkPtr + BitVec.ofNat 64 j)))
    (hmOut : ∀ a : BitVec 64, (∀ j : Nat, j < 8 * base → a ≠ statePtr + BitVec.ofNat 64 j) →
      mCur a = m0 a) :
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt []
        (.pair (.pair (.binOp .mul 21 20 6) (.load .ram .u64 22 0 21))
               (.pair (.load .ram .u64 23 1 21)
                 (.pair (.binOp .bxor 24 22 23) (.store .ram .u64 0 21 24)))) e w0
      (updateSlot e1 20 (i + 1#64), w1)
    let res := evalSWForIter stepFn base k env { mem := mCur }
    (∀ s : Nat, s ≤ 19 → res.1 s = env s) ∧
    (∀ j : Nat, j < 8 * (base + k) →
      res.2.mem (statePtr + BitVec.ofNat 64 j) =
        UInt8.ofBitVec (readU8Bv m0 (statePtr + BitVec.ofNat 64 j) ^^^
                        readU8Bv m0 (blkPtr + BitVec.ofNat 64 j))) ∧
    (∀ a : BitVec 64, (∀ j : Nat, j < 8 * (base + k) → a ≠ statePtr + BitVec.ofNat 64 j) →
      res.2.mem a = m0 a) := by
  induction k generalizing base env mCur with
  | zero =>
    refine ⟨fun _ _ => rfl, hmIn, hmOut⟩
  | succ n ih =>
    intro stepFn
    have hmul : BitVec.ofNat 64 base * 8#64 = BitVec.ofNat 64 (8 * base) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega), Nat.mul_comm]
    have hreadSt : readU64 mCur (statePtr + BitVec.ofNat 64 (8 * base)) =
        readU64 m0 (statePtr + BitVec.ofNat 64 (8 * base)) := by
      rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
      apply readMem64Le_congr; intro c hc
      rw [bv64_add_ofNat_assoc]
      exact hmOut _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
    have hreadBk : readU64 mCur (blkPtr + BitVec.ofNat 64 (8 * base)) =
        readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * base)) := by
      rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
      apply readMem64Le_congr; intro c hc
      rw [bv64_add_ofNat_assoc]
      exact hmOut _ (fun j hj => (hdisj j (8 * base + c) (by omega) (by omega)).symm)
    let env1 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot env 21 (BitVec.ofNat 64 (8 * base)))
      22 (readU64 m0 (statePtr + BitVec.ofNat 64 (8 * base))))
      23 (readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * base))))
      24 (readU64 m0 (statePtr + BitVec.ofNat 64 (8 * base)) ^^^ readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * base))))
      20 (BitVec.ofNat 64 (base + 1))
    let m1 := writeU64 mCur (statePtr + BitVec.ofNat 64 (8 * base))
      (readU64 m0 (statePtr + BitVec.ofNat 64 (8 * base)) ^^^ readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * base)))
    have hnext20 : BitVec.ofNat 64 base + 1#64 = BitVec.ofNat 64 (base + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show base + 1 < 2 ^ 64 by omega)]
    have hstepEq : stepFn (BitVec.ofNat 64 base) env { mem := mCur } = (env1, { mem := m1 }) := by
      simp only [stepFn, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth,
        updateSlot, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        he0, he1, he6, he20, hmul, hreadSt, hreadBk, hnext20, env1, m1]
    have hev : evalSWForIter stepFn base (n + 1) env { mem := mCur } =
        evalSWForIter stepFn (base + 1) n env1 { mem := m1 } := by
      dsimp only [evalSWForIter]
      rw [hstepEq]
    dsimp only
    rw [hev]
    have hm1In : ∀ j : Nat, j < 8 * (base + 1) →
        m1 (statePtr + BitVec.ofNat 64 j) =
          UInt8.ofBitVec (readU8Bv m0 (statePtr + BitVec.ofNat 64 j) ^^^
                          readU8Bv m0 (blkPtr + BitVec.ofNat 64 j)) := by
      intro j hj
      dsimp only [m1]
      by_cases hlt : j < 8 * base
      · rw [writeU64_outside _ _ _ _ (fun c hc => by
          rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
        exact hmIn j hlt
      · have hsub : j - 8 * base < 8 := by omega
        have ha : statePtr + BitVec.ofNat 64 j =
            statePtr + BitVec.ofNat 64 (8 * base) + BitVec.ofNat 64 (j - 8 * base) := by
          rw [bv64_add_ofNat_assoc, show 8 * base + (j - 8 * base) = j by omega]
        rw [ha, writeU64_byte_at _ _ _ (j - 8 * base) hsub]
        have hex : ((readU64 m0 (statePtr + BitVec.ofNat 64 (8 * base)) ^^^
                     readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * base))).extractLsb' (8 * (j - 8 * base)) 8) =
            (readU64 m0 (statePtr + BitVec.ofNat 64 (8 * base))).extractLsb' (8 * (j - 8 * base)) 8 ^^^
            (readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * base))).extractLsb' (8 * (j - 8 * base)) 8 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]
        rw [hex, readU64_extractByte m0 _ (j - 8 * base) hsub,
            readU64_extractByte m0 _ (j - 8 * base) hsub,
            bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 8 * base + (j - 8 * base) = j by omega]
    have hm1Out : ∀ a : BitVec 64, (∀ j : Nat, j < 8 * (base + 1) → a ≠ statePtr + BitVec.ofNat 64 j) →
        m1 a = m0 a := by
      intro a ha
      dsimp only [m1]
      rw [writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact ha (8 * base + c) (by omega))]
      exact hmOut a (fun j hj => ha j (by omega))
    have hrec := ih (base + 1) (by omega) env1
      (by simp [env1, updateSlot, he0])
      (by simp [env1, updateSlot, he1])
      (by simp [env1, updateSlot, he6])
      (by simp [env1, updateSlot])
      m1 hm1In hm1Out
    rw [show base + (n + 1) = base + 1 + n by omega]
    refine ⟨fun s hs => ?_, hrec.2.1, hrec.2.2⟩
    rw [hrec.1 s hs]
    have hne : s ≠ 20 ∧ s ≠ 21 ∧ s ≠ 22 ∧ s ≠ 23 ∧ s ≠ 24 := by omega
    simp [env1, updateSlot, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1,
          beq_false_of_ne hne.2.2.1, beq_false_of_ne hne.2.2.2.1, beq_false_of_ne hne.2.2.2.2]

private theorem sha3PadFastMem_eq_sw
    (m0 : Mem) (statePtr blkPtr padPos : BitVec 64) (mode : BitVec 64)
    (hmode : mode = 0#64 ∨ mode = 1#64) (hpos : padPos.toNat < 136) :
    let domBv : BitVec 64 := if mode == 0#64 then 0x06#64 else 0x1f#64
    let dom8  : BitVec 8  := if mode == 0#64 then 0x06#8  else 0x1f#8
    let r9v : BitVec 64 :=
      let b := BitVec.zeroExtend 64 (readU8Bv m0 (statePtr + padPos)) ^^^
               BitVec.zeroExtend 64 (readU8Bv m0 (blkPtr + padPos)) ^^^ domBv
      if padPos == 135#64 then b ^^^ 0x80#64 else b
    let mFast :=
      let m1 := writeYmm256 m0 (statePtr + 0#64)  (vpxorVal (readYmm256 m0 (statePtr + 0#64))  (readYmm256 m0 (blkPtr + 0#64)))
      let m2 := writeYmm256 m1 (statePtr + 32#64) (vpxorVal (readYmm256 m0 (statePtr + 32#64)) (readYmm256 m0 (blkPtr + 32#64)))
      let m3 := writeYmm256 m2 (statePtr + 64#64) (vpxorVal (readYmm256 m0 (statePtr + 64#64)) (readYmm256 m0 (blkPtr + 64#64)))
      let m4 := writeYmm256 m3 (statePtr + 96#64) (vpxorVal (readYmm256 m0 (statePtr + 96#64)) (readYmm256 m0 (blkPtr + 96#64)))
      let m5 := writeU64 m4 (statePtr + 128#64) ((readU64 m0 (statePtr + 128#64) ^^^ readU64 m0 (blkPtr + 128#64)) ^^^ 0x8000000000000000#64)
      writeU8Bv m5 (statePtr + padPos) (BitVec.extractLsb' 0 8 r9v)
    let mXor := sha3Xor136Mem m0 statePtr blkPtr
    let mSw1 := writeU8Bv mXor (statePtr + padPos) (readU8Bv mXor (statePtr + padPos) ^^^ dom8)
    let mSw2 := writeU8Bv mSw1 (statePtr + 135#64) (readU8Bv mSw1 (statePtr + 135#64) ^^^ 0x80#8)
    ∀ a : BitVec 64, mFast a = mSw2 a := by
  intro domBv dom8 r9v mFast mXor mSw1 mSw2 a
  have hposEq : padPos = BitVec.ofNat 64 padPos.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hdomExt : BitVec.extractLsb' 0 8 domBv = dom8 := by
    rcases hmode with rfl | rfl <;> rfl
  have hexXor : ∀ (x y : BitVec 64), BitVec.extractLsb' 0 8 (x ^^^ y) =
      BitVec.extractLsb' 0 8 x ^^^ BitVec.extractLsb' 0 8 y := by
    intro x y; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]
  have hexZ : ∀ (x : BitVec 8), BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 x) = x := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb, show b < 64 by omega]
  have hxor136AtPos : readU8Bv mXor (statePtr + padPos) =
      readU8Bv m0 (statePtr + padPos) ^^^ readU8Bv m0 (blkPtr + padPos) := by
    dsimp only [mXor, readU8Bv]
    rw [hposEq, sha3Xor136Mem_at_lt136 m0 statePtr blkPtr padPos.toNat hpos]
    simp
  by_cases haPos : a = statePtr + padPos
  · subst haPos
    by_cases h135 : padPos = 135#64
    · subst h135
      have hx135 : (mXor (statePtr + 135#64)).toBitVec =
          (m0 (statePtr + 135#64)).toBitVec ^^^ (m0 (blkPtr + 135#64)).toBitVec := hxor136AtPos
      have h80 : BitVec.extractLsb' 0 8 (128#64 : BitVec 64) = 128#8 := rfl
      simp only [mFast, mSw2, mSw1, writeU8Bv_apply_eq, readU8Bv, r9v, beq_self_eq_true, ↓reduceIte,
        hexXor, hexZ, hdomExt, hx135, h80, UInt8.toBitVec_ofBitVec]
    · have hne135 : statePtr + padPos ≠ statePtr + 135#64 := by
        rw [hposEq]; exact bv64_add_ofNat_ne (by omega) (by decide) (fun h => h135 (by
          apply BitVec.eq_of_toNat_eq; exact h))
      simp only [mFast, mSw2, mSw1, writeU8Bv_apply_eq, writeU8Bv_apply_ne _ _ _ _ hne135,
        r9v, beq_false_of_ne h135, Bool.false_eq_true, ↓reduceIte, hexXor, hexZ, hdomExt, hxor136AtPos]
  · -- `a ≠ statePtr + padPos`
    simp only [mFast, writeU8Bv_apply_ne _ _ _ _ haPos]
    by_cases ha135 : a = statePtr + 135#64
    · subst ha135
      have hnePos : statePtr + 135#64 ≠ statePtr + padPos := haPos
      simp only [mSw2, mSw1, writeU8Bv_apply_eq, readU8Bv, writeU8Bv_apply_ne _ _ _ _ hnePos]
      have ha7 : statePtr + 135#64 = statePtr + 128#64 + BitVec.ofNat 64 7 := by
        rw [bv64_add_ofNat_assoc]
      rw [ha7, writeU64_byte_at _ _ _ 7 (by decide)]
      have h135m : mXor (statePtr + 128#64 + BitVec.ofNat 64 7) =
          UInt8.ofBitVec (readU8Bv m0 (statePtr + 135#64) ^^^ readU8Bv m0 (blkPtr + 135#64)) := by
        rw [← ha7]; exact sha3Xor136Mem_at_lt136 m0 statePtr blkPtr 135 (by decide)
      rw [h135m]
      have hex80 : ((readU64 m0 (statePtr + 128#64) ^^^ readU64 m0 (blkPtr + 128#64)) ^^^
          0x8000000000000000#64).extractLsb' 56 8 =
          readU8Bv m0 (statePtr + 135#64) ^^^ readU8Bv m0 (blkPtr + 135#64) ^^^ 0x80#8 := by
        have h7r1 := readU64_extractByte m0 (statePtr + 128#64) 7 (by decide)
        have h7r2 := readU64_extractByte m0 (blkPtr + 128#64) 7 (by decide)
        rw [bv64_add_ofNat_assoc] at h7r1 h7r2
        change ((readU64 m0 (statePtr + 128#64) ^^^ readU64 m0 (blkPtr + 128#64)) ^^^
          0x8000000000000000#64).extractLsb' (8 * 7) 8 = _
        rw [← h7r1, ← h7r2]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        have hbit80 : (0x8000000000000000#64 : BitVec 64).getLsbD (56 + b) = (0x80#8 : BitVec 8).getLsbD b := by
          have : ∀ k : Fin 8, (0x8000000000000000#64 : BitVec 64).getLsbD (56 + k.val) = (0x80#8 : BitVec 8).getLsbD k.val := by decide
          exact this ⟨b, hb⟩
        simp [hb, hbit80]
      exact congrArg UInt8.ofBitVec hex80
    · -- `a ≠ statePtr + padPos` AND `a ≠ statePtr + 135#64`
      simp only [mSw2, mSw1, writeU8Bv_apply_ne _ _ _ _ ha135, writeU8Bv_apply_ne _ _ _ _ haPos,
        mXor, sha3Xor136Mem]
      by_cases hInTail : ∃ c : Nat, c < 7 ∧ a = statePtr + 128#64 + BitVec.ofNat 64 c
      · rcases hInTail with ⟨c, hc, rfl⟩
        rw [writeU64_byte_at _ _ _ c (by omega), writeU64_byte_at _ _ _ c (by omega)]
        congr 1
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        have hzero : (0x8000000000000000#64 : BitVec 64).getLsbD (8 * c + b) = false := by
          have : ∀ k : Fin 56, (0x8000000000000000#64 : BitVec 64).getLsbD k.val = false := by decide
          exact this ⟨8 * c + b, by omega⟩
        simp [hb, hzero]
      · have hout8 : ∀ c : Nat, c < 8 → a ≠ statePtr + 128#64 + BitVec.ofNat 64 c := by
          intro c hc heq
          by_cases hc7 : c = 7
          · subst hc7; rw [bv64_add_ofNat_assoc] at heq; exact ha135 heq
          · exact hInTail ⟨c, by omega, heq⟩
        rw [writeU64_outside _ _ _ _ hout8, writeU64_outside _ _ _ _ hout8]

/-- Pointwise evaluation of `sha3AbsorbPadProg` (connecting directly to `sha3Xor136Mem` & `sha3PadFastMem_eq_sw`). -/
private theorem evalStoreWorldProg_sha3AbsorbPad_valid
    (statePtr blkPtr mode padPos : BitVec 64) (m0 : Mem)
    (hdisj : DisjointSpan statePtr 200 blkPtr 136)
    (hmode : mode = 0#64 ∨ mode = 1#64) (hpos : padPos.toNat ≤ 136) :
    let spec := evalStoreWorldProg sha3AbsorbPadProg [] statePtr blkPtr mode padPos m0
    let dom8 : BitVec 8 := if mode == 0#64 then 0x06#8 else 0x1f#8
    let mXor := sha3Xor136Mem m0 statePtr blkPtr
    spec.1 = 136#64 ∧
    (∀ a : BitVec 64, spec.2 a =
      if padPos.toNat < 136 then
        let m1 := writeU8Bv mXor (statePtr + padPos) (readU8Bv mXor (statePtr + padPos) ^^^ dom8)
        writeU8Bv m1 (statePtr + 135#64) (readU8Bv m1 (statePtr + 135#64) ^^^ 0x80#8) a
      else mXor a) := by
  let e0 := initSlotEnv statePtr blkPtr mode padPos
  let w0 : World := { mem := m0 }
  let domBv : BitVec 64 := if mode == 0#64 then 0x06#64 else 0x1f#64
  let dom8  : BitVec 8  := if mode == 0#64 then 0x06#8  else 0x1f#8
  -- Evaluate prefix consts + dispatch
  have h17 : (mode == 0#64) = true ∨ (mode == 1#64) = true := by
    rcases hmode with rfl | rfl <;> simp
  have hule : BitVec.ule padPos 136#64 = true := by
    unfold BitVec.ule; exact decide_eq_true hpos
  let isSha3  := if mode == 0#64 then 1#64 else 0#64
  let isShake := if mode == 1#64 then 1#64 else 0#64
  let eC := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot (updateSlot e0 4 0#64) 5 1#64) 6 8#64) 7 17#64)
              8 135#64) 9 136#64) 10 0x06#64) 11 0x1f#64) 12 0x80#64
  let eD0 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot eC 13 isSha3) 14 isShake) 15 (isSha3 ||| isShake)) 16 1#64)
               17 ((isSha3 ||| isShake) &&& 1#64)) 18 (0xffffffffffffffea#64)) 19 0x06#64
  let eD := updateSlot eD0 19 domBv
  have hevPair : ∀ (s1 s2 : StoreWorldStmt) (e : SlotEnv) (w : World) {e1 e2 : SlotEnv} {w1 w2 : World},
      evalStoreWorldStmt [] s1 e w = (e1, w1) → evalStoreWorldStmt [] s2 e1 w1 = (e2, w2) →
      evalStoreWorldStmt [] (.pair s1 s2) e w = (e2, w2) := by
    intro s1 s2 e w _ _ _ _ h1 h2; unfold evalStoreWorldStmt; rw [h1]; exact h2
  have hpreEval : evalStoreWorldStmt [] (.pair (.pair
      (.pair (.pair (.setConst 4 0#64) (.setConst 5 1#64)) (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
      (.pair (.pair (.setConst 8 135#64) (.setConst 9 136#64)) (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64)))))
      (.pair (.pair (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5)) (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9)))
             (.pair (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
                    (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop))))) e0 w0 = (eD, w0) := by
    have h1 : evalStoreWorldStmt []
        (.pair (.pair (.pair (.setConst 4 0#64) (.setConst 5 1#64)) (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
               (.pair (.pair (.setConst 8 135#64) (.setConst 9 136#64)) (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64)))))
        e0 w0 = (eC, w0) := rfl
    apply hevPair _ _ _ _ h1
    let e13 := updateSlot eC 13 isSha3
    let e14 := updateSlot e13 14 isShake
    let e15 := updateSlot e14 15 (isSha3 ||| isShake)
    let e16 := updateSlot e15 16 1#64
    let e17 := updateSlot e16 17 ((isSha3 ||| isShake) &&& 1#64)
    let e18 := updateSlot e17 18 (0xffffffffffffffea#64)
    have h13 : evalStoreWorldStmt [] (.binOp .eq 13 2 4) eC w0 = (e13, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e13, eC, e0, initSlotEnv, updateSlot, isSha3]
    have h14 : evalStoreWorldStmt [] (.binOp .eq 14 2 5) e13 w0 = (e14, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e14, e13, eC, e0, initSlotEnv, updateSlot, isShake]
    have h15 : evalStoreWorldStmt [] (.binOp .bor 15 13 14) e14 w0 = (e15, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e15, e14, e13, updateSlot]
    have h16 : evalStoreWorldStmt [] (.binOp .ule 16 3 9) e15 w0 = (e16, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e16, e15, e14, e13, eC, e0, initSlotEnv, updateSlot, hule]
    have h17s : evalStoreWorldStmt [] (.binOp .band 17 15 16) e16 w0 = (e17, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e17, e16, e15, updateSlot]
    have h18s : evalStoreWorldStmt [] (.setConst 18 (0xffffffffffffffea#64)) e17 w0 = (e18, w0) := rfl
    have h19s : evalStoreWorldStmt [] (.setConst 19 0x06#64) e18 w0 = (eD0, w0) := rfl
    have hif14 : evalStoreWorldStmt [] (.ifNz 14 (.copy 19 11) .nop) eD0 w0 = (eD, w0) := by
      rcases hmode with rfl | rfl
      · have h0 : (eD0 14 != 0#64) = false := rfl
        simp only [evalStoreWorldStmt, h0, Bool.false_eq_true, ↓reduceIte]
        congr 1; funext s
        simp only [eD, eD0, domBv, beq_self_eq_true, ↓reduceIte, updateSlot]
        by_cases hs : (s == 19) = true <;> simp [hs]
      · have h1 : (eD0 14 != 0#64) = true := rfl
        have h11 : eD0 11 = 0x1f#64 := rfl
        simp only [evalStoreWorldStmt, h1, ↓reduceIte, h11]; rfl
    exact hevPair _ _ _ _ (hevPair _ _ _ _ (hevPair _ _ _ _ h13 h14) (hevPair _ _ _ _ h15 h16))
      (hevPair _ _ _ _ (hevPair _ _ _ _ h17s h18s) (hevPair _ _ _ _ h19s hif14))
  have hok17 : (eD 17 != 0#64) = true := by
    rcases hmode with rfl | rfl <;> simp [eD, eD0, isSha3, isShake, updateSlot]
  have hloop := sha3_sw_loop_eq_xor136 statePtr blkPtr hdisj m0 0 17 (by decide)
    (updateSlot eD 20 0#64)
    (by simp [eD, eD0, eC, e0, initSlotEnv, updateSlot])
    (by simp [eD, eD0, eC, e0, initSlotEnv, updateSlot])
    (by simp [eD, eD0, eC, e0, initSlotEnv, updateSlot])
    (by simp [updateSlot])
    m0 (fun _ h => by omega) (fun _ _ => rfl)
  dsimp only at hloop
  -- Connect loop output memory to `sha3Xor136Mem` without unfolding `evalSWForIter`
  generalize hlEq : evalSWForIter (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt []
        (.pair (.pair (.binOp .mul 21 20 6) (.load .ram .u64 22 0 21))
               (.pair (.load .ram .u64 23 1 21)
                 (.pair (.binOp .bxor 24 22 23) (.store .ram .u64 0 21 24)))) e w0
      (updateSlot e1 20 (i + 1#64), w1)) 0 17 (updateSlot eD 20 0#64) w0 = lRes at hloop
  have hlMem : lRes.2.mem = sha3Xor136Mem m0 statePtr blkPtr := by
    funext a
    by_cases hin : ∃ j : Nat, j < 136 ∧ a = statePtr + BitVec.ofNat 64 j
    · rcases hin with ⟨j, hj, rfl⟩
      rw [hloop.2.1 j hj, sha3Xor136Mem_at_lt136 m0 statePtr blkPtr j hj]
    · have hout : ∀ j : Nat, j < 136 → a ≠ statePtr + BitVec.ofNat 64 j :=
        fun j hj heq => hin ⟨j, hj, heq⟩
      rw [hloop.2.2 a hout, sha3Xor136Mem_outside m0 statePtr blkPtr a hout]
  have hslot : ∀ s ≤ 19, lRes.1 s = eD s := fun s hs => by
    have := hloop.1 s hs
    simp [updateSlot, show (s == 20) = false from beq_false_of_ne (by omega)] at this
    exact this
  have hprog : evalStoreWorldProg sha3AbsorbPadProg [] statePtr blkPtr mode padPos m0 =
      let eU := updateSlot lRes.1 25 (if BitVec.ult padPos 136#64 then 1#64 else 0#64)
      let rPad := if eU 25 != 0#64 then
          evalStoreWorldStmt []
            (.pair (.pair (.load .ram .u8 26 0 3) (.pair (.binOp .bxor 27 26 19) (.store .ram .u8 0 3 27)))
                   (.pair (.load .ram .u8 28 0 8) (.pair (.binOp .bxor 29 28 12) (.store .ram .u8 0 8 29))))
            eU lRes.2
        else (eU, lRes.2)
      (rPad.1 9, rPad.2.mem) := by
    have hevPair' : ∀ s1 s2 e w, evalStoreWorldStmt [] (.pair s1 s2) e w =
        let (e1, w1) := evalStoreWorldStmt [] s1 e w; evalStoreWorldStmt [] s2 e1 w1 := fun _ _ _ _ => rfl
    have hevIf : ∀ c sT sE e w, evalStoreWorldStmt [] (.ifNz c sT sE) e w =
        if e c != 0#64 then evalStoreWorldStmt [] sT e w else evalStoreWorldStmt [] sE e w := fun _ _ _ _ _ => rfl
    have hevFor : ∀ lim idx body e w, evalStoreWorldStmt [] (.forLoop lim idx body) e w =
        evalSWForIter (fun i e' w' => let (e1, w1) := evalStoreWorldStmt [] body e' w'; (updateSlot e1 idx (i + 1#64), w1))
          0 (e lim).toNat (updateSlot e idx 0#64) w := fun _ _ _ _ _ => rfl
    have hevCopy : ∀ d s e w, evalStoreWorldStmt [] (.copy d s) e w = (updateSlot e d (e s), w) := fun _ _ _ _ => rfl
    have hevNop : ∀ e w, evalStoreWorldStmt [] .nop e w = (e, w) := fun _ _ => rfl
    let sPre : StoreWorldStmt := .pair
      (.pair (.pair (.setConst 4 0#64) (.setConst 5 1#64)) (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
      (.pair (.pair (.setConst 8 135#64) (.setConst 9 136#64)) (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64))))
    let sDisp : StoreWorldStmt := .pair
      (.pair (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5)) (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9)))
      (.pair (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
             (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop)))
    let sValid : StoreWorldStmt := .pair
      (.forLoop 7 20
        (.pair (.pair (.binOp .mul 21 20 6) (.load .ram .u64 22 0 21))
               (.pair (.load .ram .u64 23 1 21) (.pair (.binOp .bxor 24 22 23) (.store .ram .u64 0 21 24)))))
      (.pair (.binOp .ult 25 3 9)
             (.pair (.ifNz 25
               (.pair (.pair (.load .ram .u8 26 0 3) (.pair (.binOp .bxor 27 26 19) (.store .ram .u8 0 3 27)))
                      (.pair (.load .ram .u8 28 0 8) (.pair (.binOp .bxor 29 28 12) (.store .ram .u8 0 8 29))))
               .nop) (.copy 18 9)))
    have hbodyEq : sha3AbsorbPadProg.body = .pair (.pair sPre sDisp) (.ifNz 17 sValid .nop) := rfl
    unfold evalStoreWorldProg
    rw [hbodyEq, show sha3AbsorbPadProg.retSlot = 18 from rfl]
    dsimp only
    rw [show initSlotEnv statePtr blkPtr mode padPos = e0 from rfl, show ({ mem := m0 } : World) = w0 from rfl]
    rw [hevPair', hpreEval]; dsimp only
    rw [hevIf, hok17]; simp only [↓reduceIte]
    rw [hevPair', hevFor]
    have h7 : (eD 7).toNat = 17 := by rcases hmode with rfl | rfl <;> rfl
    rw [h7, hlEq]; dsimp only
    rw [hevPair']
    have hultStep : evalStoreWorldStmt [] (.binOp .ult 25 3 9) lRes.1 lRes.2 =
        (updateSlot lRes.1 25 (if BitVec.ult padPos 136#64 then 1#64 else 0#64), lRes.2) := by
      simp only [evalStoreWorldStmt, evalScalarBinOp, hslot 3 (by decide), hslot 9 (by decide),
                 show eD 3 = padPos by simp [eD, eD0, eC, e0, initSlotEnv, updateSlot],
                 show eD 9 = 136#64 by simp [eD, eD0, eC, e0, initSlotEnv, updateSlot]]
    rw [hultStep]; dsimp only
    rw [hevPair', hevIf, hevNop]; dsimp only
    rw [hevCopy]; simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
  rw [hprog]
  dsimp only
  by_cases hlt : padPos.toNat < 136
  · have hultT : BitVec.ult padPos 136#64 = true := by unfold BitVec.ult; exact decide_eq_true hlt
    simp only [hlt, hultT, ↓reduceIte]
    let eU := updateSlot lRes.1 25 1#64
    let m1 := writeU8Bv (sha3Xor136Mem m0 statePtr blkPtr) (statePtr + padPos)
      (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU8Bv (sha3Xor136Mem m0 statePtr blkPtr) (statePtr + padPos)) ^^^ domBv))
    let m2 := writeU8Bv m1 (statePtr + 135#64)
      (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU8Bv m1 (statePtr + 135#64)) ^^^ 0x80#64))
    have heU0  : eU 0  = statePtr := by simp [eU, updateSlot, hslot 0 (by decide), eD, eD0, eC, e0, initSlotEnv]
    have heU3  : eU 3  = padPos   := by simp [eU, updateSlot, hslot 3 (by decide), eD, eD0, eC, e0, initSlotEnv]
    have heU8  : eU 8  = 135#64   := by simp [eU, updateSlot, hslot 8 (by decide), eD, eD0, eC, e0, initSlotEnv]
    have heU9  : eU 9  = 136#64   := by simp [eU, updateSlot, hslot 9 (by decide), eD, eD0, eC, e0, initSlotEnv]
    have heU12 : eU 12 = 0x80#64  := by simp [eU, updateSlot, hslot 12 (by decide), eD, eD0, eC, e0, initSlotEnv]
    have heU19 : eU 19 = domBv    := by simp [eU, updateSlot, hslot 19 (by decide), eD]
    let v26 := BitVec.zeroExtend 64 (readU8Bv (sha3Xor136Mem m0 statePtr blkPtr) (statePtr + padPos))
    let e26 := updateSlot eU 26 v26
    let e27 := updateSlot e26 27 (v26 ^^^ domBv)
    let v28 := BitVec.zeroExtend 64 (readU8Bv m1 (statePtr + 135#64))
    let e28 := updateSlot e27 28 v28
    let e29 := updateSlot e28 29 (v28 ^^^ 0x80#64)
    have hp1 : evalStoreWorldStmt [] (.load .ram .u8 26 0 3) eU lRes.2 = (e26, lRes.2) := by
      simp [evalStoreWorldStmt, readLoadWidth, heU0, heU3, hlMem, e26, v26]
    have hp2 : evalStoreWorldStmt [] (.binOp .bxor 27 26 19) e26 lRes.2 = (e27, lRes.2) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e27, e26, updateSlot, heU19]
    have hp3 : evalStoreWorldStmt [] (.store .ram .u8 0 3 27) e27 lRes.2 = (e27, { mem := m1 }) := by
      simp [evalStoreWorldStmt, writeStoreWidth, e27, e26, updateSlot, heU0, heU3, hlMem, m1, v26]
    have hp4 : evalStoreWorldStmt [] (.load .ram .u8 28 0 8) e27 { mem := m1 } = (e28, { mem := m1 }) := by
      simp [evalStoreWorldStmt, readLoadWidth, e28, e27, e26, updateSlot, heU0, heU8, v28]
    have hp5 : evalStoreWorldStmt [] (.binOp .bxor 29 28 12) e28 { mem := m1 } = (e29, { mem := m1 }) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e29, e28, e27, e26, updateSlot, heU12]
    have hp6 : evalStoreWorldStmt [] (.store .ram .u8 0 8 29) e29 { mem := m1 } = (e29, { mem := m2 }) := by
      simp [evalStoreWorldStmt, writeStoreWidth, e29, e28, e27, e26, updateSlot, heU0, heU8, m2, v28]
    have hpadEval : evalStoreWorldStmt []
        (.pair (.pair (.load .ram .u8 26 0 3) (.pair (.binOp .bxor 27 26 19) (.store .ram .u8 0 3 27)))
               (.pair (.load .ram .u8 28 0 8) (.pair (.binOp .bxor 29 28 12) (.store .ram .u8 0 8 29))))
        eU lRes.2 = (e29, { mem := m2 }) :=
      hevPair _ _ _ _ (hevPair _ _ _ _ hp1 (hevPair _ _ _ _ hp2 hp3))
        (hevPair _ _ _ _ hp4 (hevPair _ _ _ _ hp5 hp6))
    have hcond1 : (eU 25 != 0#64) = true := by simp [eU, updateSlot]
    rw [show updateSlot lRes.1 25 1#64 = eU from rfl, hcond1]
    simp only [↓reduceIte, hpadEval]
    refine ⟨by simp [e29, e28, e27, e26, updateSlot, heU9], fun a => ?_⟩
    have hb1 : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU8Bv (sha3Xor136Mem m0 statePtr blkPtr) (statePtr + padPos)) ^^^ domBv) =
        readU8Bv (sha3Xor136Mem m0 statePtr blkPtr) (statePtr + padPos) ^^^ dom8 := by
      have hex8 : ∀ (x : BitVec 8) (c64 : BitVec 64) (c8 : BitVec 8),
          (∀ k : Fin 8, c64.getLsbD k.val = c8.getLsbD k.val) →
          BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 x ^^^ c64) = x ^^^ c8 := by
        intro x c64 c8 hc; apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
                   hb, show b < 64 by omega, decide_true, Bool.true_and, Nat.zero_add, hc ⟨b, hb⟩]
      rcases hmode with rfl | rfl
      · exact hex8 _ 0x06#64 0x06#8 (by decide)
      · exact hex8 _ 0x1f#64 0x1f#8 (by decide)
    have hb2 : ∀ (x : BitVec 8), BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 x ^^^ 0x80#64) = x ^^^ 0x80#8 := by
      intro x; apply BitVec.eq_of_getLsbD_eq; intro b hb
      have hc : ∀ k : Fin 8, (0x80#64 : BitVec 64).getLsbD k.val = (0x80#8 : BitVec 8).getLsbD k.val := by decide
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
                 hb, show b < 64 by omega, decide_true, Bool.true_and, Nat.zero_add, hc ⟨b, hb⟩]
    dsimp only [m2, m1]; rw [hb1, hb2]
  · have hultF : BitVec.ult padPos 136#64 = false := by unfold BitVec.ult; exact decide_eq_false hlt
    have hcond0 : (updateSlot lRes.1 25 0#64 25 != 0#64) = false := by simp [updateSlot]
    simp only [hlt, hultF, ↓reduceIte, hcond0, Bool.false_eq_true]
    refine ⟨by simp [updateSlot, hslot 9 (by decide), eD, eD0, eC, e0, initSlotEnv], fun a => by rw [hlMem]⟩

/-- Exact fail-closed evaluation of `sha3AbsorbPadProg` on invalid `mode ∉ {0, 1}` or `padPos > 136`. -/
private theorem evalStoreWorldProg_sha3AbsorbPad_invalid
    (statePtr blkPtr mode padPos : BitVec 64) (m0 : Mem)
    (hbad : (mode ≠ 0#64 ∧ mode ≠ 1#64) ∨ 136 < padPos.toNat) :
    evalStoreWorldProg sha3AbsorbPadProg [] statePtr blkPtr mode padPos m0 = ((-22#64), m0) := by
  let e0 := initSlotEnv statePtr blkPtr mode padPos
  let w0 : World := { mem := m0 }
  let isSha3  := if mode == 0#64 then 1#64 else 0#64
  let isShake := if mode == 1#64 then 1#64 else 0#64
  let posOk   := if BitVec.ule padPos 136#64 then 1#64 else 0#64
  let okVal   := (isSha3 ||| isShake) &&& posOk
  have hok0 : okVal = 0#64 := by
    rcases hbad with ⟨h0, h1⟩ | hgt
    · simp [okVal, isSha3, isShake, beq_false_of_ne h0, beq_false_of_ne h1]
    · have hule : BitVec.ule padPos 136#64 = false := by
        unfold BitVec.ule
        exact decide_eq_false (show ¬(padPos.toNat ≤ (136#64 : BitVec 64).toNat) by
          change ¬(padPos.toNat ≤ 136); omega)
      simp [okVal, posOk, hule]
  have hevPair : ∀ s1 s2 e w, evalStoreWorldStmt [] (.pair s1 s2) e w =
      let (e1, w1) := evalStoreWorldStmt [] s1 e w; evalStoreWorldStmt [] s2 e1 w1 := fun _ _ _ _ => rfl
  have hevIf : ∀ c sT sE e w, evalStoreWorldStmt [] (.ifNz c sT sE) e w =
      if e c != 0#64 then evalStoreWorldStmt [] sT e w else evalStoreWorldStmt [] sE e w := fun _ _ _ _ _ => rfl
  let eC := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot (updateSlot e0 4 0#64) 5 1#64) 6 8#64) 7 17#64)
              8 135#64) 9 136#64) 10 0x06#64) 11 0x1f#64) 12 0x80#64
  let eD0 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot eC 13 isSha3) 14 isShake) 15 (isSha3 ||| isShake)) 16 posOk)
               17 okVal) 18 (0xffffffffffffffea#64)) 19 0x06#64
  let eD := if (isShake != 0#64) then updateSlot eD0 19 0x1f#64 else eD0
  have hpre : evalStoreWorldStmt [] (.pair (.pair
      (.pair (.pair (.setConst 4 0#64) (.setConst 5 1#64)) (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
      (.pair (.pair (.setConst 8 135#64) (.setConst 9 136#64)) (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64)))))
      (.pair (.pair (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5)) (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9)))
             (.pair (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
                    (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop))))) e0 w0 = (eD, w0) := by
    have hevP : ∀ (s1 s2 : StoreWorldStmt) (e : SlotEnv) (w : World) {e1 e2 : SlotEnv} {w1 w2 : World},
        evalStoreWorldStmt [] s1 e w = (e1, w1) → evalStoreWorldStmt [] s2 e1 w1 = (e2, w2) →
        evalStoreWorldStmt [] (.pair s1 s2) e w = (e2, w2) := by
      intro s1 s2 e w _ _ _ _ h1 h2; unfold evalStoreWorldStmt; rw [h1]; exact h2
    have h1 : evalStoreWorldStmt []
        (.pair (.pair (.pair (.setConst 4 0#64) (.setConst 5 1#64)) (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
               (.pair (.pair (.setConst 8 135#64) (.setConst 9 136#64)) (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64)))))
        e0 w0 = (eC, w0) := rfl
    apply hevP _ _ _ _ h1
    let e13 := updateSlot eC 13 isSha3
    let e14 := updateSlot e13 14 isShake
    let e15 := updateSlot e14 15 (isSha3 ||| isShake)
    let e16 := updateSlot e15 16 posOk
    let e17 := updateSlot e16 17 okVal
    let e18 := updateSlot e17 18 (0xffffffffffffffea#64)
    have h13 : evalStoreWorldStmt [] (.binOp .eq 13 2 4) eC w0 = (e13, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e13, eC, e0, initSlotEnv, updateSlot, isSha3]
    have h14 : evalStoreWorldStmt [] (.binOp .eq 14 2 5) e13 w0 = (e14, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e14, e13, eC, e0, initSlotEnv, updateSlot, isShake]
    have h15 : evalStoreWorldStmt [] (.binOp .bor 15 13 14) e14 w0 = (e15, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e15, e14, e13, updateSlot]
    have h16 : evalStoreWorldStmt [] (.binOp .ule 16 3 9) e15 w0 = (e16, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e16, e15, e14, e13, eC, e0, initSlotEnv, updateSlot, posOk]
    have h17s : evalStoreWorldStmt [] (.binOp .band 17 15 16) e16 w0 = (e17, w0) := by
      simp [evalStoreWorldStmt, evalScalarBinOp, e17, e16, e15, updateSlot, okVal]
    have h18s : evalStoreWorldStmt [] (.setConst 18 (0xffffffffffffffea#64)) e17 w0 = (e18, w0) := rfl
    have h19s : evalStoreWorldStmt [] (.setConst 19 0x06#64) e18 w0 = (eD0, w0) := rfl
    have hif14 : evalStoreWorldStmt [] (.ifNz 14 (.copy 19 11) .nop) eD0 w0 = (eD, w0) := by
      have h14v : eD0 14 = isShake := rfl
      have h11v : eD0 11 = 0x1f#64 := rfl
      cases hsk : (isShake != 0#64) <;> simp [evalStoreWorldStmt, eD, h14v, h11v, hsk]
    exact hevP _ _ _ _ (hevP _ _ _ _ (hevP _ _ _ _ h13 h14) (hevP _ _ _ _ h15 h16))
      (hevP _ _ _ _ (hevP _ _ _ _ h17s h18s) (hevP _ _ _ _ h19s hif14))
  let sPre : StoreWorldStmt := .pair
    (.pair (.pair (.setConst 4 0#64) (.setConst 5 1#64)) (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
    (.pair (.pair (.setConst 8 135#64) (.setConst 9 136#64)) (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64))))
  let sDisp : StoreWorldStmt := .pair
    (.pair (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5)) (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9)))
    (.pair (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
           (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop)))
  have hbodyPre : ∃ sValid : StoreWorldStmt, sha3AbsorbPadProg.body = .pair (.pair sPre sDisp) (.ifNz 17 sValid .nop) := ⟨_, rfl⟩
  rcases hbodyPre with ⟨sValid, hbodyEq⟩
  unfold evalStoreWorldProg
  rw [hbodyEq, show sha3AbsorbPadProg.retSlot = 18 from rfl]
  dsimp only
  rw [show initSlotEnv statePtr blkPtr mode padPos = e0 from rfl, show ({ mem := m0 } : World) = w0 from rfl]
  rw [hevPair, hpre]; dsimp only
  rw [hevIf]
  have h17 : eD 17 = 0#64 := by cases hsk : (isShake != 0#64) <;> simp [eD, eD0, hsk, updateSlot, hok0]
  have h18 : eD 18 = (-22#64) := by cases hsk : (isShake != 0#64) <;> simp [eD, eD0, hsk, updateSlot]
  rw [h17]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, evalStoreWorldStmt, h18]; rfl

/-- Top-level O(1) Keccak lane extractor for `keccakStateOfMem`. -/
private theorem keccakGetLane_stateOfMem (m : Mem) (base : BitVec 64) (i : Nat) (hi : i < 25) :
    keccakGetLane (keccakStateOfMem m base) i = (readU64 m (base + BitVec.ofNat 64 (8 * i))).toNat := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

/-- Top-level O(1) Keccak extensionality for `keccakXorLane`. -/
private theorem keccakXorLane_eq_of_lanes (s1 s2 : KeccakState) (lane val : Nat) (hl : lane < 25)
    (h : ∀ i : Nat, i < 25 → keccakGetLane s1 i = if i = lane then keccakGetLane s2 i ^^^ val else keccakGetLane s2 i) :
    s1 = keccakXorLane s2 lane val := by
  cases s1; cases s2
  have e0  := h 0  (by decide); have e1  := h 1  (by decide); have e2  := h 2  (by decide)
  have e3  := h 3  (by decide); have e4  := h 4  (by decide); have e5  := h 5  (by decide)
  have e6  := h 6  (by decide); have e7  := h 7  (by decide); have e8  := h 8  (by decide)
  have e9  := h 9  (by decide); have e10 := h 10 (by decide); have e11 := h 11 (by decide)
  have e12 := h 12 (by decide); have e13 := h 13 (by decide); have e14 := h 14 (by decide)
  have e15 := h 15 (by decide); have e16 := h 16 (by decide); have e17 := h 17 (by decide)
  have e18 := h 18 (by decide); have e19 := h 19 (by decide); have e20 := h 20 (by decide)
  have e21 := h 21 (by decide); have e22 := h 22 (by decide); have e23 := h 23 (by decide)
  have e24 := h 24 (by decide)
  clear h
  simp only [keccakGetLane] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24]
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  match lane with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

/-- Top-level O(1) `fips202XorRateLanesAux` closed form for 17 rate lanes. -/
private theorem fips202XorRateLanesAux_17 (m0 : Mem) (blkPtr : BitVec 64) (s : KeccakState) :
    NobleSha3ShakeE2E.fips202XorRateLanesAux m0 blkPtr 0 17 s =
      ⟨s.a0  ^^^ (readU64 m0 (blkPtr + 0#64)).toNat,   s.a1  ^^^ (readU64 m0 (blkPtr + 8#64)).toNat,
       s.a2  ^^^ (readU64 m0 (blkPtr + 16#64)).toNat,  s.a3  ^^^ (readU64 m0 (blkPtr + 24#64)).toNat,
       s.a4  ^^^ (readU64 m0 (blkPtr + 32#64)).toNat,  s.a5  ^^^ (readU64 m0 (blkPtr + 40#64)).toNat,
       s.a6  ^^^ (readU64 m0 (blkPtr + 48#64)).toNat,  s.a7  ^^^ (readU64 m0 (blkPtr + 56#64)).toNat,
       s.a8  ^^^ (readU64 m0 (blkPtr + 64#64)).toNat,  s.a9  ^^^ (readU64 m0 (blkPtr + 72#64)).toNat,
       s.a10 ^^^ (readU64 m0 (blkPtr + 80#64)).toNat,  s.a11 ^^^ (readU64 m0 (blkPtr + 88#64)).toNat,
       s.a12 ^^^ (readU64 m0 (blkPtr + 96#64)).toNat,  s.a13 ^^^ (readU64 m0 (blkPtr + 104#64)).toNat,
       s.a14 ^^^ (readU64 m0 (blkPtr + 112#64)).toNat, s.a15 ^^^ (readU64 m0 (blkPtr + 120#64)).toNat,
       s.a16 ^^^ (readU64 m0 (blkPtr + 128#64)).toNat,
       s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24⟩ := by
  cases s; rfl

/-- Pure-kernel bridge: `keccakStateOfMem (sha3Xor136Mem m0 statePtr blkPtr) statePtr`
equals `fips202RateAbsorbPadModel` with `padPos = 136`, and `writeU8Bv` pad updates match
`fips202RateAbsorbPadModel` for all `padPos < 136`! -/
private theorem sha3Xor136Mem_to_fips202_state
    (m0 : Mem) (statePtr blkPtr mode padPos : BitVec 64)
    (hdisj : DisjointSpan statePtr 200 blkPtr 136)
    (hmode : mode = 0#64 ∨ mode = 1#64) (hpos : padPos.toNat ≤ 136) :
    let dom8 : BitVec 8 := if mode == 0#64 then 0x06#8 else 0x1f#8
    let mXor := sha3Xor136Mem m0 statePtr blkPtr
    let mFinal : Mem :=
      if padPos.toNat < 136 then
        let m1 := writeU8Bv mXor (statePtr + padPos) (readU8Bv mXor (statePtr + padPos) ^^^ dom8)
        writeU8Bv m1 (statePtr + 135#64) (readU8Bv m1 (statePtr + 135#64) ^^^ 0x80#8)
      else mXor
    keccakStateOfMem mFinal statePtr =
      fips202RateAbsorbPadModel (keccakStateOfMem m0 statePtr) m0 blkPtr
        (if mode = 0#64 then 0x06 else 0x1F) padPos.toNat := by
  intro dom8 mXor mFinal
  -- Reuse `sha3_absorb_pad_x86_refines_fips202` via a concrete dummy valid call frame
  -- Wait: even cleaner and 0 extra dependencies: prove directly from `evalStoreWorldProg_sha3AbsorbPad_valid`
  -- and `NobleSha3ShakeE2E.sha3_absorb_pad_x86_refines_fips202`? No, `statePtr`/`blkPtr` are arbitrary!
  -- Prove directly in 25 lines!
  have hlaneXor : ∀ (i : Nat), i < 17 →
      readU64 mXor (statePtr + BitVec.ofNat 64 (8 * i)) =
        readU64 m0 (statePtr + BitVec.ofNat 64 (8 * i)) ^^^ readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * i)) := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hb8 : bit % 8 < 8 := Nat.mod_lt bit (by decide)
    have hd8 : bit / 8 < 8 := by omega
    have hr := fun (m : Mem) (p : BitVec 64) =>
      congrArg (fun x => x.getLsbD (bit % 8)) (readU64_extractByte m p (bit / 8) hd8)
    simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
      show 8 * (bit / 8) + bit % 8 = bit by omega] at hr
    rw [hr mXor, BitVec.getLsbD_xor, hr m0, hr m0]
    simp only [readU8Bv, bv64_add_ofNat_assoc, mXor]
    rw [sha3Xor136Mem_at_lt136 m0 statePtr blkPtr (8 * i + bit / 8) (by omega)]
    simp [readU8Bv]
  have hlaneCap : ∀ (i : Nat), 17 ≤ i → i < 25 →
      readU64 mXor (statePtr + BitVec.ofNat 64 (8 * i)) =
        readU64 m0 (statePtr + BitVec.ofNat 64 (8 * i)) := by
    intro i hi1 hi2
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    apply readMem64Le_congr; intro c hc
    rw [bv64_add_ofNat_assoc]
    exact sha3Xor136Mem_outside m0 statePtr blkPtr _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
  have hxorState : keccakStateOfMem mXor statePtr =
      NobleSha3ShakeE2E.fips202XorRateLanesAux m0 blkPtr 0 17 (keccakStateOfMem m0 statePtr) := by
    rw [fips202XorRateLanesAux_17]; unfold keccakStateOfMem; dsimp only
    have hx : ∀ i (hi : i < 17),
        (readU64 mXor (statePtr + BitVec.ofNat 64 (8 * i))).toNat =
        (readU64 m0 (statePtr + BitVec.ofNat 64 (8 * i))).toNat ^^^
        (readU64 m0 (blkPtr + BitVec.ofNat 64 (8 * i))).toNat :=
      fun i hi => by rw [hlaneXor i hi, BitVec.toNat_xor]
    have hc : ∀ i (h1 : 17 ≤ i) (h2 : i < 25),
        (readU64 mXor (statePtr + BitVec.ofNat 64 (8 * i))).toNat =
        (readU64 m0 (statePtr + BitVec.ofNat 64 (8 * i))).toNat :=
      fun i h1 h2 => by rw [hlaneCap i h1 h2]
    congr 1
    · exact hx 0 (by decide)
    · exact hx 1 (by decide)
    · exact hx 2 (by decide)
    · exact hx 3 (by decide)
    · exact hx 4 (by decide)
    · exact hx 5 (by decide)
    · exact hx 6 (by decide)
    · exact hx 7 (by decide)
    · exact hx 8 (by decide)
    · exact hx 9 (by decide)
    · exact hx 10 (by decide)
    · exact hx 11 (by decide)
    · exact hx 12 (by decide)
    · exact hx 13 (by decide)
    · exact hx 14 (by decide)
    · exact hx 15 (by decide)
    · exact hx 16 (by decide)
    · exact hc 17 (by decide) (by decide)
    · exact hc 18 (by decide) (by decide)
    · exact hc 19 (by decide) (by decide)
    · exact hc 20 (by decide) (by decide)
    · exact hc 21 (by decide) (by decide)
    · exact hc 22 (by decide) (by decide)
    · exact hc 23 (by decide) (by decide)
    · exact hc 24 (by decide) (by decide)
  have hxorByte : ∀ (m : Mem) (pos : Nat) (hpos200 : pos < 200) (b : BitVec 8),
      keccakStateOfMem (writeU8Bv m (statePtr + BitVec.ofNat 64 pos)
        (readU8Bv m (statePtr + BitVec.ofNat 64 pos) ^^^ b)) statePtr =
      keccakXorByte (keccakStateOfMem m statePtr) pos b.toNat := by
    intro m pos hpos200 b
    have hlaneEq : ∀ (i : Nat), i < 25 →
        (readU64 (writeU8Bv m (statePtr + BitVec.ofNat 64 pos)
          (readU8Bv m (statePtr + BitVec.ofNat 64 pos) ^^^ b)) (statePtr + BitVec.ofNat 64 (8 * i))).toNat =
        if i = pos / 8 then
          (readU64 m (statePtr + BitVec.ofNat 64 (8 * i))).toNat ^^^ ((b.toNat % 256) <<< ((pos % 8) * 8))
        else (readU64 m (statePtr + BitVec.ofNat 64 (8 * i))).toNat := by
      intro i hi
      by_cases hdiv : i = pos / 8
      · subst hdiv
        simp only [↓reduceIte]
        have hbv : readU64 (writeU8Bv m (statePtr + BitVec.ofNat 64 pos)
            (readU8Bv m (statePtr + BitVec.ofNat 64 pos) ^^^ b)) (statePtr + BitVec.ofNat 64 (8 * (pos / 8))) =
            readU64 m (statePtr + BitVec.ofNat 64 (8 * (pos / 8))) ^^^ (BitVec.zeroExtend 64 b <<< ((pos % 8) * 8)) := by
          apply BitVec.eq_of_getLsbD_eq; intro bit hbit
          have hb8 : bit % 8 < 8 := Nat.mod_lt bit (by decide)
          have hd8 : bit / 8 < 8 := by omega
          have hr := fun (mm : Mem) =>
            congrArg (fun x => x.getLsbD (bit % 8)) (readU64_extractByte mm (statePtr + BitVec.ofNat 64 (8 * (pos / 8))) (bit / 8) hd8)
          simp only [BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
            show 8 * (bit / 8) + bit % 8 = bit by omega] at hr
          rw [hr _, BitVec.getLsbD_xor, hr m, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
          simp only [readU8Bv, bv64_add_ofNat_assoc]
          by_cases hbyte : bit / 8 = pos % 8
          · have heqOff : 8 * (pos / 8) + bit / 8 = pos := by omega
            rw [heqOff, writeU8Bv_apply_eq]
            simp [readU8Bv, show ¬(bit < (pos % 8) * 8) by omega,
                  show bit - (pos % 8) * 8 = bit % 8 by omega, hbit, show bit % 8 < 64 by omega]
          · have hne : statePtr + BitVec.ofNat 64 (8 * (pos / 8) + bit / 8) ≠ statePtr + BitVec.ofNat 64 pos :=
              bv64_add_ofNat_ne (by omega) (by omega) (by omega)
            rw [writeU8Bv_apply_ne _ _ _ _ hne]
            by_cases hlt : bit < (pos % 8) * 8
            · simp [hlt]
            · have hge8 : 8 ≤ bit - (pos % 8) * 8 := by omega
              simp [hlt, BitVec.getLsbD_of_ge b _ hge8]
        rw [hbv, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt b.isLt]
        have hlt64 : b.toNat <<< ((pos % 8) * 8) < 2 ^ 64 := by
          have hb256 : b.toNat < 256 := b.isLt
          have hm8 : pos % 8 < 8 := Nat.mod_lt pos (by decide)
          have hpow : b.toNat <<< ((pos % 8) * 8) = b.toNat * 2 ^ ((pos % 8) * 8) := Nat.shiftLeft_eq _ _
          rw [hpow]
          have hle : 2 ^ ((pos % 8) * 8) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
          calc b.toNat * 2 ^ ((pos % 8) * 8) ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hle
            _ < 2 ^ 64 := by decide
        rw [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by have := b.isLt; omega), Nat.mod_eq_of_lt hlt64]
      · simp only [hdiv, ↓reduceIte]
        congr 1
        rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
        apply readMem64Le_congr; intro c hc
        rw [bv64_add_ofNat_assoc]
        exact writeU8Bv_apply_ne _ _ _ _ (bv64_add_ofNat_ne (by omega) (by omega) (by omega))
    unfold keccakXorByte
    apply keccakXorLane_eq_of_lanes _ _ (pos / 8) _ (by omega)
    intro i hi
    rw [keccakGetLane_stateOfMem _ statePtr i hi, keccakGetLane_stateOfMem m statePtr i hi]
    exact hlaneEq i hi
  unfold fips202RateAbsorbPadModel
  dsimp only [mFinal]
  by_cases hlt : padPos.toNat < 136
  · simp only [hlt, ↓reduceIte]
    have hposEq : padPos = BitVec.ofNat 64 padPos.toNat := by apply BitVec.eq_of_toNat_eq; simp
    have hdomNat : dom8.toNat = (if mode = 0#64 then 0x06 else 0x1F) := by
      rcases hmode with rfl | rfl <;> rfl
    rw [show (135#64 : BitVec 64) = BitVec.ofNat 64 135 from rfl,
        hxorByte _ 135 (by decide) 0x80#8, hposEq,
        hxorByte mXor padPos.toNat (by omega) dom8, hxorState, hdomNat]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show padPos.toNat < 2 ^ 64 by omega)]
  · simp only [hlt, ↓reduceIte]
    exact hxorState

/-- Factored O(16) straight-line execution of `sha3LoadXorInsts` (pc 23 -> 101). -/
private theorem sha3LoadXor_exec (st : SuperoptState) (statePtr blkPtr padPos : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 23)
    (hrdi : st.regs .rdi = statePtr) (hrsi : st.regs .rsi = blkPtr) (hrcx : st.regs .rcx = padPos) :
    ∃ st' : SuperoptState,
      execSuperoptBlock sha3LoadXorInsts st = some st' ∧
      st'.halted = false ∧ st'.pc = 101 ∧ st'.mem = st.mem ∧
      st'.flags = flagsOfSub padPos 136#64 ∧
      st'.ymms .ymm0 = vpxorVal (readYmm256 st.mem (statePtr + 0#64))  (readYmm256 st.mem (blkPtr + 0#64)) ∧
      st'.ymms .ymm2 = vpxorVal (readYmm256 st.mem (statePtr + 32#64)) (readYmm256 st.mem (blkPtr + 32#64)) ∧
      st'.ymms .ymm4 = vpxorVal (readYmm256 st.mem (statePtr + 64#64)) (readYmm256 st.mem (blkPtr + 64#64)) ∧
      st'.ymms .ymm6 = vpxorVal (readYmm256 st.mem (statePtr + 96#64)) (readYmm256 st.mem (blkPtr + 96#64)) ∧
      st'.regs .rax = readU64 st.mem (statePtr + 128#64) ^^^ readU64 st.mem (blkPtr + 128#64) ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .r8 → st'.regs r = st.regs r) := by
  let a0 := readYmm256 st.mem (statePtr + 0#64);  let b0 := readYmm256 st.mem (blkPtr + 0#64)
  let a1 := readYmm256 st.mem (statePtr + 32#64); let b1 := readYmm256 st.mem (blkPtr + 32#64)
  let a2 := readYmm256 st.mem (statePtr + 64#64); let b2 := readYmm256 st.mem (blkPtr + 64#64)
  let a3 := readYmm256 st.mem (statePtr + 96#64); let b3 := readYmm256 st.mem (blkPtr + 96#64)
  let v0 := vpxorVal a0 b0; let v2 := vpxorVal a1 b1
  let v4 := vpxorVal a2 b2; let v6 := vpxorVal a3 b3
  let uSt := readU64 st.mem (statePtr + 128#64); let uBk := readU64 st.mem (blkPtr + 128#64)
  let ym1 := updateYmm st.ymms .ymm0 a0
  let ym2 := updateYmm ym1 .ymm1 b0
  let ym3 := updateYmm ym2 .ymm2 a1
  let ym4 := updateYmm ym3 .ymm3 b1
  let ym5 := updateYmm ym4 .ymm0 v0
  let ym6 := updateYmm ym5 .ymm2 v2
  let ym7 := updateYmm ym6 .ymm4 a2
  let ym8 := updateYmm ym7 .ymm5 b2
  let ym9 := updateYmm ym8 .ymm6 a3
  let ym10 := updateYmm ym9 .ymm7 b3
  let ym11 := updateYmm ym10 .ymm4 v4
  let ym12 := updateYmm ym11 .ymm6 v6
  let rg13 := updateReg st.regs .rax uSt
  let rg14 := updateReg rg13 .r8 uBk
  let rg15 := updateReg rg14 .rax (uSt ^^^ uBk)
  let st1  : SuperoptState := { st   with ymms := ym1,  pc := 27,  steps := st.steps + 1 }
  let st2  : SuperoptState := { st1  with ymms := ym2,  pc := 31,  steps := st1.steps + 1 }
  let st3  : SuperoptState := { st2  with ymms := ym3,  pc := 36,  steps := st2.steps + 1 }
  let st4  : SuperoptState := { st3  with ymms := ym4,  pc := 41,  steps := st3.steps + 1 }
  let st5  : SuperoptState := { st4  with ymms := ym5,  pc := 45,  steps := st4.steps + 1 }
  let st6  : SuperoptState := { st5  with ymms := ym6,  pc := 49,  steps := st5.steps + 1 }
  let st7  : SuperoptState := { st6  with ymms := ym7,  pc := 54,  steps := st6.steps + 1 }
  let st8  : SuperoptState := { st7  with ymms := ym8,  pc := 59,  steps := st7.steps + 1 }
  let st9  : SuperoptState := { st8  with ymms := ym9,  pc := 64,  steps := st8.steps + 1 }
  let st10 : SuperoptState := { st9  with ymms := ym10, pc := 69,  steps := st9.steps + 1 }
  let st11 : SuperoptState := { st10 with ymms := ym11, pc := 73,  steps := st10.steps + 1 }
  let st12 : SuperoptState := { st11 with ymms := ym12, pc := 77,  steps := st11.steps + 1 }
  let st13 : SuperoptState := { st12 with regs := rg13, pc := 84,  steps := st12.steps + 1 }
  let st14 : SuperoptState := { st13 with regs := rg14, pc := 91,  steps := st13.steps + 1 }
  let st15 : SuperoptState := { st14 with regs := rg15, flags := flagsOfTest (uSt ^^^ uBk), pc := 94, steps := st14.steps + 1 }
  let st16 : SuperoptState := { st15 with flags := flagsOfSub padPos 136#64, pc := 101, steps := st15.steps + 1 }
  have h32 : BitVec.signExtend 64 (32#8) = 32#64 := rfl
  have h64 : BitVec.signExtend 64 (64#8) = 64#64 := rfl
  have h96 : BitVec.signExtend 64 (96#8) = 96#64 := rfl
  have h128 : BitVec.signExtend 64 (128#32) = 128#64 := rfl
  have h136 : BitVec.signExtend 64 (0x00000088#32) = 136#64 := rfl
  refine ⟨st16, ?_, hnh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun r hr1 hr2 => by simp [st16, st15, rg15, rg14, rg13, updateReg, beq_false_of_ne hr1, beq_false_of_ne hr2]⟩
  unfold sha3LoadXorInsts
  refine execSuperoptBlock_cons (st1 := st1)  (len := 4) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hpc, st1, ym1, a0, BitVec.add_zero]) (by rw [hpc]) ?_
  refine execSuperoptBlock_cons (st1 := st2)  (len := 4) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrsi, st1, st2, ym2, b0, BitVec.add_zero]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st3)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, h32, st2, st1, st3, ym3, a1]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st4)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrsi, h32, st3, st2, st1, st4, ym4, b1]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st5)  (len := 4) rfl hnh (by simp [stepSuperoptInst, st4, st5, ym5, ym4, ym3, ym2, ym1, updateYmm, v0]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st6)  (len := 4) rfl hnh (by simp [stepSuperoptInst, st5, st6, ym6, ym5, ym4, ym3, updateYmm, v2]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st7)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, h64, st6, st5, st4, st3, st2, st1, st7, ym7, a2]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st8)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrsi, h64, st7, st6, st5, st4, st3, st2, st1, st8, ym8, b2]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st9)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, h96, st8, st7, st6, st5, st4, st3, st2, st1, st9, ym9, a3]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st10) (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrsi, h96, st9, st8, st7, st6, st5, st4, st3, st2, st1, st10, ym10, b3]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st11) (len := 4) rfl hnh (by simp [stepSuperoptInst, st10, st11, ym11, ym10, ym9, ym8, ym7, updateYmm, v4]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st12) (len := 4) rfl hnh (by simp [stepSuperoptInst, st11, st12, ym12, ym11, ym10, ym9, updateYmm, v6]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st13) (len := 7) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, hrdi, h128, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, st13, rg13, uSt]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st14) (len := 7) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, hrsi, h128, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, st14, rg14, rg13, updateReg, uBk]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st15) (len := 3) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, evalAluOp, st14, st15, rg15, rg14, rg13, updateReg]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st16) (len := 7) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, hrcx, h136, st15, st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, st16, rg15, rg14, rg13, updateReg]) rfl rfl

/-- Factored O(8) straight-line execution of `sha3NoPadStoreInsts` (pc 203 -> 238, halted). -/
private theorem sha3NoPadStore_exec (st : SuperoptState) (statePtr tailXor : BitVec 64)
    (v0 v2 v4 v6 : BitVec 256)
    (hnh : st.halted = false) (hpc : st.pc = 203)
    (hrdi : st.regs .rdi = statePtr) (hrax : st.regs .rax = tailXor)
    (hy0 : st.ymms .ymm0 = v0) (hy2 : st.ymms .ymm2 = v2)
    (hy4 : st.ymms .ymm4 = v4) (hy6 : st.ymms .ymm6 = v6) :
    ∃ st' : SuperoptState,
      execSuperoptBlock sha3NoPadStoreInsts st = some st' ∧
      st'.halted = true ∧
      st'.regs .rax = 136#64 ∧
      st'.regs .rsp = st.regs .rsp + 8#64 ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .rsp → st'.regs r = st.regs r) ∧
      st'.ymms = vzeroupperFile st.ymms ∧
      st'.mem =
        let m1 := writeYmm256 st.mem (statePtr + 0#64)  v0
        let m2 := writeYmm256 m1     (statePtr + 32#64) v2
        let m3 := writeYmm256 m2     (statePtr + 64#64) v4
        let m4 := writeYmm256 m3     (statePtr + 96#64) v6
        writeU64 m4 (statePtr + 128#64) tailXor := by
  let m1 := writeYmm256 st.mem (statePtr + 0#64)  v0
  let m2 := writeYmm256 m1     (statePtr + 32#64) v2
  let m3 := writeYmm256 m2     (statePtr + 64#64) v4
  let m4 := writeYmm256 m3     (statePtr + 96#64) v6
  let m5 := writeU64    m4     (statePtr + 128#64) tailXor
  let st1 : SuperoptState := { st  with mem := m1, pc := 207, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with mem := m2, pc := 212, steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with mem := m3, pc := 217, steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with mem := m4, pc := 222, steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with mem := m5, pc := 229, steps := st4.steps + 1 }
  let st6 : SuperoptState := { st5 with ymms := vzeroupperFile st.ymms, pc := 232, steps := st5.steps + 1 }
  let st7 : SuperoptState := { st6 with regs := updateReg st.regs .rax 136#64, pc := 237, steps := st6.steps + 1 }
  let st8 : SuperoptState := { st7 with regs := updateReg st7.regs .rsp (st.regs .rsp + 8#64), pc := 238, halted := true, steps := st7.steps + 1 }
  have h32 : BitVec.signExtend 64 (32#8) = 32#64 := rfl
  have h64 : BitVec.signExtend 64 (64#8) = 64#64 := rfl
  have h96 : BitVec.signExtend 64 (96#8) = 96#64 := rfl
  have h128 : BitVec.signExtend 64 (128#32) = 128#64 := rfl
  refine ⟨st8, ?_, rfl, by simp [st8, st7, updateReg], by simp [st8, updateReg],
    fun r h1 h2 => by simp [st8, st7, updateReg, beq_false_of_ne h1, beq_false_of_ne h2], rfl, rfl⟩
  unfold sha3NoPadStoreInsts
  refine execSuperoptBlock_cons (st1 := st1) (len := 4) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy0, hpc, st1, m1, BitVec.add_zero]) (by rw [hpc]) ?_
  refine execSuperoptBlock_cons (st1 := st2) (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy2, h32, st1, st2, m2]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st3) (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy4, h64, st2, st1, st3, m3]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st4) (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy6, h96, st3, st2, st1, st4, m4]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st5) (len := 7) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, hrdi, hrax, h128, st4, st3, st2, st1, st5, m5]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st6) (len := 3) rfl hnh (by simp [stepSuperoptInst, st5, st4, st3, st2, st1, st6]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st7) (len := 5) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, st6, st5, st4, st3, st2, st1, st7]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st8) (len := 1) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, st7, st8, updateReg]) rfl rfl

/-- Factored O(7) straight-line execution of `sha3PadPrepInsts` (pc 107 -> 138). -/
private theorem sha3PadPrep_exec (st : SuperoptState) (statePtr blkPtr mode padPos : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 107)
    (hrdi : st.regs .rdi = statePtr) (hrsi : st.regs .rsi = blkPtr)
    (hrdx : st.regs .rdx = mode) (hrcx : st.regs .rcx = padPos) :
    let domBv := mode * BitVec.signExtend 64 (25#8) + BitVec.signExtend 64 (6#8)
    let r9Base := BitVec.zeroExtend 64 (readU8Bv st.mem (statePtr + padPos)) ^^^
                  BitVec.zeroExtend 64 (readU8Bv st.mem (blkPtr + padPos)) ^^^ domBv
    ∃ st' : SuperoptState,
      execSuperoptBlock sha3PadPrepInsts st = some st' ∧
      st'.halted = false ∧ st'.pc = 138 ∧ st'.mem = st.mem ∧ st'.ymms = st.ymms ∧
      st'.flags = flagsOfSub padPos 135#64 ∧
      st'.regs .r9 = r9Base ∧
      (∀ r : Gpr, r ≠ .r9 → r ≠ .r10 → r ≠ .rdx → st'.regs r = st.regs r) := by
  let bSt := BitVec.zeroExtend 64 (readU8Bv st.mem (statePtr + padPos))
  let bBk := BitVec.zeroExtend 64 (readU8Bv st.mem (blkPtr + padPos))
  let d1  := mode * BitVec.signExtend 64 (25#8)
  let dom := d1 + BitVec.signExtend 64 (6#8)
  let rg1 := updateReg st.regs .r9 bSt
  let rg2 := updateReg rg1 .r10 bBk
  let rg3 := updateReg rg2 .rdx d1
  let rg4 := updateReg rg3 .rdx dom
  let rg5 := updateReg rg4 .r9 (bSt ^^^ bBk)
  let rg6 := updateReg rg5 .r9 (bSt ^^^ bBk ^^^ dom)
  let st1 : SuperoptState := { st  with regs := rg1, pc := 112, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := rg2, pc := 117, steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with regs := rg3, pc := 121, steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with regs := rg4, flags := flagsOfTest dom, pc := 125, steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with regs := rg5, flags := flagsOfTest (bSt ^^^ bBk), pc := 128, steps := st4.steps + 1 }
  let st6 : SuperoptState := { st5 with regs := rg6, flags := flagsOfTest (bSt ^^^ bBk ^^^ dom), pc := 131, steps := st5.steps + 1 }
  let st7 : SuperoptState := { st6 with flags := flagsOfSub padPos 135#64, pc := 138, steps := st6.steps + 1 }
  have h135 : BitVec.signExtend 64 (0x00000087#32) = 135#64 := rfl
  refine ⟨st7, ?_, hnh, rfl, rfl, rfl, rfl, by simp [st7, st6, rg6, updateReg, bSt, bBk, dom, d1],
    fun r h1 h2 h3 => by simp [st7, st6, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]⟩
  unfold sha3PadPrepInsts
  refine execSuperoptBlock_cons (st1 := st1) (len := 5) rfl hnh (by simp [stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, hrdi, hrcx, hpc, st1, rg1, bSt]) (by rw [hpc]) ?_
  refine execSuperoptBlock_cons (st1 := st2) (len := 5) rfl hnh (by simp [stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, hrsi, hrcx, st1, st2, rg2, rg1, updateReg, bBk]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st3) (len := 4) rfl hnh (by simp [stepSuperoptInst, hrdx, st2, st1, st3, rg3, rg2, rg1, updateReg, d1]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st4) (len := 4) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, evalAluOp, st3, st4, rg4, rg3, updateReg, dom]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st5) (len := 3) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, evalAluOp, st4, st5, rg5, rg4, rg3, rg2, rg1, updateReg]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st6) (len := 3) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, evalAluOp, st5, st6, rg6, rg5, rg4, updateReg]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st7) (len := 7) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, hrcx, h135, st6, st7, rg6, rg5, rg4, rg3, rg2, rg1, updateReg]) rfl rfl

/-- Factored O(11) straight-line execution of `sha3PadStoreInsts` (pc 151 -> 203, halted). -/
private theorem sha3PadStore_exec (st : SuperoptState) (statePtr padPos tailXor r9Final : BitVec 64)
    (v0 v2 v4 v6 : BitVec 256)
    (hnh : st.halted = false) (hpc : st.pc = 151)
    (hrdi : st.regs .rdi = statePtr) (hrcx : st.regs .rcx = padPos)
    (hrax : st.regs .rax = tailXor) (hr9 : st.regs .r9 = r9Final)
    (hy0 : st.ymms .ymm0 = v0) (hy2 : st.ymms .ymm2 = v2)
    (hy4 : st.ymms .ymm4 = v4) (hy6 : st.ymms .ymm6 = v6) :
    ∃ st' : SuperoptState,
      execSuperoptBlock sha3PadStoreInsts st = some st' ∧
      st'.halted = true ∧
      st'.regs .rax = 136#64 ∧
      st'.regs .rsp = st.regs .rsp + 8#64 ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .r8 → r ≠ .rsp → st'.regs r = st.regs r) ∧
      st'.ymms = vzeroupperFile st.ymms ∧
      st'.mem =
        let m1 := writeYmm256 st.mem (statePtr + 0#64)  v0
        let m2 := writeYmm256 m1     (statePtr + 32#64) v2
        let m3 := writeYmm256 m2     (statePtr + 64#64) v4
        let m4 := writeYmm256 m3     (statePtr + 96#64) v6
        let m5 := writeU64    m4     (statePtr + 128#64) (tailXor ^^^ 0x8000000000000000#64)
        writeU8Bv m5 (statePtr + padPos) (BitVec.extractLsb' 0 8 r9Final) := by
  let rg1 := updateReg st.regs .r8 0x8000000000000000#64
  let rg2 := updateReg rg1 .rax (tailXor ^^^ 0x8000000000000000#64)
  let m1 := writeYmm256 st.mem (statePtr + 0#64)  v0
  let m2 := writeYmm256 m1     (statePtr + 32#64) v2
  let m3 := writeYmm256 m2     (statePtr + 64#64) v4
  let m4 := writeYmm256 m3     (statePtr + 96#64) v6
  let m5 := writeU64    m4     (statePtr + 128#64) (tailXor ^^^ 0x8000000000000000#64)
  let m6 := writeU8Bv   m5     (statePtr + padPos) (BitVec.extractLsb' 0 8 r9Final)
  let st1  : SuperoptState := { st   with regs := rg1, pc := 161, steps := st.steps + 1 }
  let st2  : SuperoptState := { st1  with regs := rg2, flags := flagsOfTest (tailXor ^^^ 0x8000000000000000#64), pc := 164, steps := st1.steps + 1 }
  let st3  : SuperoptState := { st2  with mem := m1, pc := 168, steps := st2.steps + 1 }
  let st4  : SuperoptState := { st3  with mem := m2, pc := 173, steps := st3.steps + 1 }
  let st5  : SuperoptState := { st4  with mem := m3, pc := 178, steps := st4.steps + 1 }
  let st6  : SuperoptState := { st5  with mem := m4, pc := 183, steps := st5.steps + 1 }
  let st7  : SuperoptState := { st6  with mem := m5, pc := 190, steps := st6.steps + 1 }
  let st8  : SuperoptState := { st7  with mem := m6, pc := 194, steps := st7.steps + 1 }
  let st9  : SuperoptState := { st8  with ymms := vzeroupperFile st.ymms, pc := 197, steps := st8.steps + 1 }
  let st10 : SuperoptState := { st9  with regs := updateReg rg2 .rax 136#64, pc := 202, steps := st9.steps + 1 }
  let st11 : SuperoptState := { st10 with regs := updateReg st10.regs .rsp (st.regs .rsp + 8#64), pc := 203, halted := true, steps := st10.steps + 1 }
  have h32 : BitVec.signExtend 64 (32#8) = 32#64 := rfl
  have h64 : BitVec.signExtend 64 (64#8) = 64#64 := rfl
  have h96 : BitVec.signExtend 64 (96#8) = 96#64 := rfl
  have h128 : BitVec.signExtend 64 (128#32) = 128#64 := rfl
  refine ⟨st11, ?_, rfl, by simp [st11, st10, updateReg], by simp [st11, updateReg],
    fun r h1 h2 h3 => by simp [st11, st10, rg2, rg1, updateReg, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3], rfl, rfl⟩
  unfold sha3PadStoreInsts
  refine execSuperoptBlock_cons (st1 := st1)  (len := 10) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, hpc, st1, rg1]) (by rw [hpc]) ?_
  refine execSuperoptBlock_cons (st1 := st2)  (len := 3) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, evalAluOp, hrax, st1, st2, rg2, rg1, updateReg]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st3)  (len := 4) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy0, st2, st1, st3, rg2, rg1, updateReg, m1, BitVec.add_zero]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st4)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy2, h32, st3, st2, st1, st4, rg2, rg1, updateReg, m2]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st5)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy4, h64, st4, st3, st2, st1, st5, rg2, rg1, updateReg, m3]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st6)  (len := 5) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, hrdi, hy6, h96, st5, st4, st3, st2, st1, st6, rg2, rg1, updateReg, m4]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st7)  (len := 7) rfl hnh (by simp [stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, hrdi, h128, st6, st5, st4, st3, st2, st1, st7, rg2, rg1, updateReg, m5]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st8)  (len := 4) rfl hnh (by simp [stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth, writeStoreWidth, hrdi, hrcx, hr9, st7, st6, st5, st4, st3, st2, st1, st8, rg2, rg1, updateReg, m6]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st9)  (len := 3) rfl hnh (by simp [stepSuperoptInst, st8, st7, st6, st5, st4, st3, st2, st1, st9]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st10) (len := 5) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, st9, st8, st7, st6, st5, st4, st3, st2, st1, st10]) rfl ?_
  refine execSuperoptBlock_cons (st1 := st11) (len := 1) rfl hnh (by simp [stepSuperoptInst, stepBaseInst, st10, st11, rg2, rg1, updateReg]) rfl rfl

/-- **Flagship Part A Theorem (`sha3_absorb_pad_fast_eq_sw_and_fips202`)**:
End-to-end hardware refinement on the verbatim 246-byte AVX2 machine code
`sha3AbsorbPadFastChunks.flatten` directly under `X86_64RegAllocSuperoptSem.execSuperopt`
over arbitrary `(stackMem0 : Mem)` and arbitrary `(ymms0 : YmmFile)`. -/
theorem sha3_absorb_pad_fast_eq_sw_and_fips202
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile)
    (hdisjBuf : DisjointSpan init.rdi 200 init.rsi 136)
    (hstack : sha3AbsorbPadFastStaticStackBound ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat sha3AbsorbPadEntryPre init writable) :
    let code := sha3AbsorbPadFastChunks.flatten
    let st0  := initFastAbiState init stackLimit stackMem0 ymms0
    let spec := evalStoreWorldProg sha3AbsorbPadProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (stF : SuperoptState),
      execSuperopt code steps st0 = some stF ∧
      steps ≤ 42 ∧
      stF.halted = true ∧
      stF.regs .rax = spec.1 ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem a = spec.2 a) ∧
      (∀ a : BitVec 64, inStackRegion init.rsp0 stackLimit a → stF.mem a = st0.mem a) ∧
      (((init.rdx = 0#64 ∨ init.rdx = 1#64) ∧ init.rcx.toNat ≤ 136) →
        stF.regs .rax = 136#64 ∧
        keccakStateOfMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem) init.rdi =
          fips202RateAbsorbPadModel (keccakStateOfMem init.mem0 init.rdi) init.mem0 init.rsi
            (if init.rdx = 0#64 then 0x06 else 0x1F) init.rcx.toNat ∧
        (∀ laneIdx : Nat, 17 ≤ laneIdx →
          keccakGetLane (keccakStateOfMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem) init.rdi) laneIdx =
          keccakGetLane (keccakStateOfMem init.mem0 init.rdi) laneIdx) ∧
        (∀ k : Nat, 136 ≤ k → k < 200 →
          unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem (init.rdi + BitVec.ofNat 64 k) =
          init.mem0 (init.rdi + BitVec.ofNat 64 k)) ∧
        (∀ r bit, bit < 256 → (stF.ymms r).getLsbD bit = if bit < 128 then (stF.ymms r).getLsbD bit else false)) ∧
      (((init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64) ∨ 136 < init.rcx.toNat) →
        stF.regs .rax = (-22#64) ∧
        (∀ a : BitVec 64, stF.mem a = st0.mem a)) ∧
      memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem) writable ∧
      stF.regs .rbx = init.rbx0 ∧
      stF.regs .rbp = init.rbp0 ∧
      stF.regs .r12 = init.r12_0 ∧
      stF.regs .r13 = init.r13_0 ∧
      stF.regs .r14 = init.r14_0 ∧
      stF.regs .r15 = init.r15_0 ∧
      stF.regs .rsp = init.rsp0 + 8#64 := by
  intro code st0 spec
  have hlim64 : stackLimit + 8 < 2 ^ 64 := by rcases hdisj with ⟨h1, _⟩; omega
  have hspanSt : inAnyRangeSpanB init.rdi 200 writable = true :=
    (hpre.2.1 (0, 200) (by simp [sha3AbsorbPadEntryPre])).2.2.2.resolve_left (by decide)
  have hspanBk : inAnyRangeSpanB init.rsi 136 writable = true :=
    (hpre.2.1 (1, 136) (by simp [sha3AbsorbPadEntryPre])).2.2.2.resolve_left (by decide)
  have hst0St : ∀ k : Nat, k < 200 → st0.mem (init.rdi + BitVec.ofNat 64 k) = init.mem0 (init.rdi + BitVec.ofNat 64 k) :=
    fun k hk => mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr _
      (span_not_in_stack_of_disjoint init.rsp0 stackLimit init.readable writable hdisj init.rdi 200 (by decide) hspanSt k hk)
  have hst0Bk : ∀ k : Nat, k < 136 → st0.mem (init.rsi + BitVec.ofNat 64 k) = init.mem0 (init.rsi + BitVec.ofNat 64 k) :=
    fun k hk => mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr _
      (span_not_in_stack_of_disjoint init.rsp0 stackLimit init.readable writable hdisj init.rsi 136 (by decide) hspanBk k hk)
  have hunifId : ∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 st0.mem a = init.mem0 a := by
    intro a; unfold unifiedToHeapMem
    cases hb : inStackRegionB init.rsp0 stackLimit a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr a
        (fun hin => by rw [(inStackRegionB_iff init.rsp0 stackLimit hlim64 a).mpr hin] at hb; exact Bool.noConfusion hb)
    · simp
  -- Step 1: `cmp rdx, 1` at pc=0
  let st1 : SuperoptState := { st0 with flags := flagsOfSub init.rdx 1#64, pc := 4, steps := 1 }
  have hs1 : stepSuperopt code st0 = some st1 := by
    unfold stepSuperopt; rw [show st0.halted = false from rfl, show st0.pc = 0 from rfl, sha3_dec_0]; rfl
  have hugtMode : evalCond .ugt (flagsOfSub init.rdx 1#64) = decide (1 < init.rdx.toNat) := by
    unfold evalCond flagsOfSub
    by_cases h0 : init.rdx = 0#64
    · rw [h0]; decide
    · by_cases h1 : init.rdx = 1#64
      · rw [h1]; decide
      · have hgt : 1 < init.rdx.toNat := by
          have hn0 : init.rdx.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
          have hn1 : init.rdx.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
          omega
        simp [show ¬(init.rdx.toNat < 1) by omega, beq_false_of_ne h1, hgt]
  -- Shared helper: invalid-path epilogue from any state at pc=238 with mem = st0.mem
  have hInvalidTail : ∀ (stJ : SuperoptState),
      stJ.halted = false → stJ.pc = 238 → stJ.regs = st0.regs → stJ.mem = st0.mem →
      ((init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64) ∨ 136 < init.rcx.toNat) →
      ∃ stF : SuperoptState,
        execSuperopt code 2 stJ = some stF ∧
        stF.halted = true ∧
        stF.regs .rax = spec.1 ∧
        (∀ a, unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem a = spec.2 a) ∧
        (∀ a, inStackRegion init.rsp0 stackLimit a → stF.mem a = st0.mem a) ∧
        (((init.rdx = 0#64 ∨ init.rdx = 1#64) ∧ init.rcx.toNat ≤ 136) → False) ∧
        (stF.regs .rax = (-22#64) ∧ ∀ a, stF.mem a = st0.mem a) ∧
        memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem) writable ∧
        stF.regs .rbx = init.rbx0 ∧ stF.regs .rbp = init.rbp0 ∧
        stF.regs .r12 = init.r12_0 ∧ stF.regs .r13 = init.r13_0 ∧
        stF.regs .r14 = init.r14_0 ∧ stF.regs .r15 = init.r15_0 ∧
        stF.regs .rsp = init.rsp0 + 8#64 := by
    intro stJ hnhJ hpcJ hregsJ hmemJ hbad
    let stF : SuperoptState :=
      { stJ with regs := updateReg (updateReg stJ.regs .rax (-22#64)) .rsp (init.rsp0 + 8#64),
                 pc := 246, halted := true, steps := stJ.steps + 2 }
    have hex2 : execSuperopt code 2 stJ = some stF :=
      matchSuperoptBlockAt_sound code sha3InvalidInsts stJ stF (hpcJ ▸ sha3_match_invalid) (by
        let stM : SuperoptState := { stJ with regs := updateReg stJ.regs .rax (-22#64), pc := 245, steps := stJ.steps + 1 }
        unfold sha3InvalidInsts
        refine execSuperoptBlock_cons (len := 7) rfl hnhJ (by simp [stepSuperoptInst, stepBaseInst, hpcJ, stM]; rfl) (by dsimp [stM]; omega) ?_
        refine execSuperoptBlock_cons (len := 1) rfl hnhJ (by simp [stepSuperoptInst, stepBaseInst, stM, stF, hregsJ, st0, initFastAbiState, updateReg]) rfl rfl)
    have hspecInv := evalStoreWorldProg_sha3AbsorbPad_invalid init.rdi init.rsi init.rdx init.rcx init.mem0 hbad
    have hcontra : ((init.rdx = 0#64 ∨ init.rdx = 1#64) ∧ init.rcx.toNat ≤ 136) → False := by
      rintro ⟨hm, hp⟩; rcases hbad with ⟨hn0, hn1⟩ | hgt
      · rcases hm with h0 | h1; exact hn0 h0; exact hn1 h1
      · omega
    refine ⟨stF, hex2, rfl, by rw [show spec = (-22#64, init.mem0) from hspecInv]; simp [stF, updateReg],
            fun a => by rw [show spec = (-22#64, init.mem0) from hspecInv]; dsimp only; rw [show stF.mem = st0.mem from hmemJ, hunifId a],
            fun a _ => congrFun hmemJ a, hcontra,
            ⟨by simp [stF, updateReg], fun a => congrFun hmemJ a⟩,
            fun a _ => by rw [show stF.mem = st0.mem from hmemJ, hunifId a],
            by simp [stF, hregsJ, st0, initFastAbiState, updateReg],
            by simp [stF, hregsJ, st0, initFastAbiState, updateReg],
            by simp [stF, hregsJ, st0, initFastAbiState, updateReg],
            by simp [stF, hregsJ, st0, initFastAbiState, updateReg],
            by simp [stF, hregsJ, st0, initFastAbiState, updateReg],
            by simp [stF, hregsJ, st0, initFastAbiState, updateReg],
            by simp [stF, updateReg]⟩
  by_cases hbadMode : 1 < init.rdx.toNat
  · have hcond : evalCond .ugt st1.flags = true := by
      rw [show st1.flags = flagsOfSub init.rdx 1#64 from rfl, hugtMode]; exact decide_eq_true hbadMode
    let st2 : SuperoptState := { st1 with pc := 238, steps := 2 }
    have hs2 : stepSuperopt code st1 = some st2 := by
      unfold stepSuperopt; rw [show st1.halted = false from rfl, show st1.pc = 4 from rfl, sha3_dec_4]
      simp [stepSuperoptInst, stepBaseInst, hcond, st2, st1]; rfl
    have hbad : (init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64) ∨ 136 < init.rcx.toNat :=
      Or.inl ⟨fun h => by rw [h] at hbadMode; simp at hbadMode, fun h => by rw [h] at hbadMode; simp at hbadMode⟩
    rcases hInvalidTail st2 rfl rfl rfl rfl hbad with
      ⟨stF, hex2, hhalt, hrax, hheap, hstk, hcontra, hrej, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
    refine ⟨4, stF, ?_, by decide, hhalt, hrax, hheap, hstk, fun hv => absurd hv hcontra,
            fun _ => hrej, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
    rw [execSuperopt_step_local code 3 st0 st1 rfl hs1, execSuperopt_step_local code 2 st1 st2 rfl hs2]
    exact hex2
  · -- Mode valid (`init.rdx = 0 ∨ init.rdx = 1`): fall through to pc=10 (`cmp rcx, 136; ja invalid`)
    have hmode : init.rdx = 0#64 ∨ init.rdx = 1#64 := by
      have hle : init.rdx.toNat ≤ 1 := by omega
      match hm : init.rdx.toNat with
      | 0 => exact Or.inl (BitVec.eq_of_toNat_eq hm)
      | 1 => exact Or.inr (BitVec.eq_of_toNat_eq hm)
      | _ + 2 => omega
    have hcond1 : evalCond .ugt st1.flags = false := by
      rw [show st1.flags = flagsOfSub init.rdx 1#64 from rfl, hugtMode]; exact decide_eq_false hbadMode
    let st2 : SuperoptState := { st1 with pc := 10, steps := 2 }
    have hs2 : stepSuperopt code st1 = some st2 := by
      unfold stepSuperopt; rw [show st1.halted = false from rfl, show st1.pc = 4 from rfl, sha3_dec_4]
      simp [stepSuperoptInst, stepBaseInst, hcond1, st2, st1]
    let st3 : SuperoptState := { st2 with flags := flagsOfSub init.rcx 136#64, pc := 17, steps := 3 }
    have hs3 : stepSuperopt code st2 = some st3 := by
      unfold stepSuperopt; rw [show st2.halted = false from rfl, show st2.pc = 10 from rfl, sha3_dec_10]; rfl
    have hugtPos : evalCond .ugt (flagsOfSub init.rcx 136#64) = decide (136 < init.rcx.toNat) := by
      unfold evalCond flagsOfSub
      by_cases hgt : 136 < init.rcx.toNat
      · have hne : init.rcx ≠ 136#64 := fun h => by rw [h] at hgt; simp at hgt
        simp [show ¬(init.rcx.toNat < 136) by omega, beq_false_of_ne hne, hgt]
      · by_cases heq : init.rcx = 136#64
        · rw [heq]; decide
        · have hlt : init.rcx.toNat < 136 := by
            have hne : init.rcx.toNat ≠ 136 := fun h => heq (BitVec.eq_of_toNat_eq h)
            omega
          simp [hlt, hgt]
    by_cases hbadPos : 136 < init.rcx.toNat
    · have hcond2 : evalCond .ugt st3.flags = true := by
        rw [show st3.flags = flagsOfSub init.rcx 136#64 from rfl, hugtPos]; exact decide_eq_true hbadPos
      let st4 : SuperoptState := { st3 with pc := 238, steps := 4 }
      have hs4 : stepSuperopt code st3 = some st4 := by
        unfold stepSuperopt; rw [show st3.halted = false from rfl, show st3.pc = 17 from rfl, sha3_dec_17]
        simp [stepSuperoptInst, stepBaseInst, hcond2, st4, st3]; rfl
      rcases hInvalidTail st4 rfl rfl rfl rfl (Or.inr hbadPos) with
        ⟨stF, hex2, hhalt, hrax, hheap, hstk, hcontra, hrej, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
      refine ⟨6, stF, ?_, by decide, hhalt, hrax, hheap, hstk, fun hv => absurd hv hcontra,
              fun _ => hrej, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
      rw [execSuperopt_step_local code 5 st0 st1 rfl hs1, execSuperopt_step_local code 4 st1 st2 rfl hs2,
          execSuperopt_step_local code 3 st2 st3 rfl hs3, execSuperopt_step_local code 2 st3 st4 rfl hs4]
      exact hex2
    · -- BOTH mode ∈ {0, 1} AND padPos ≤ 136! Execute AVX2 load+XOR block (16 steps, pc 23 -> 101)!
      have hpos : init.rcx.toNat ≤ 136 := by omega
      have hcond2 : evalCond .ugt st3.flags = false := by
        rw [show st3.flags = flagsOfSub init.rcx 136#64 from rfl, hugtPos]; exact decide_eq_false hbadPos
      let st4 : SuperoptState := { st3 with pc := 23, steps := 4 }
      have hs4 : stepSuperopt code st3 = some st4 := by
        unfold stepSuperopt; rw [show st3.halted = false from rfl, show st3.pc = 17 from rfl, sha3_dec_17]
        simp [stepSuperoptInst, stepBaseInst, hcond2, st4, st3]
      -- Connect `readYmm256 st0.mem` / `readU64 st0.mem` to `init.mem0` on `[state, state+136)` and `[blk, blk+136)`
      have hreadYmmEq : ∀ (m1 m2 : Mem) (p : BitVec 64),
          (∀ j < 32, m1 (p + BitVec.ofNat 64 j) = m2 (p + BitVec.ofNat 64 j)) →
          readYmm256 m1 p = readYmm256 m2 p := by
        intro m1 m2 p h
        apply BitVec.eq_of_getLsbD_eq; intro bit hbit
        have hb8 : bit % 8 < 8 := Nat.mod_lt bit (by decide)
        have hd8 : bit / 8 < 32 := by omega
        have hg := fun (m : Mem) =>
          congrArg (fun x => x.getLsbD (bit % 8)) (getByte_readYmm256 m p (bit / 8) hd8)
        simp only [getByte, BitVec.getLsbD_extractLsb', hb8, decide_true, Bool.true_and,
          show 8 * (bit / 8) + bit % 8 = bit by omega] at hg
        rw [hg m1, hg m2]; unfold readU8Bv; rw [h (bit / 8) hd8]
      have hySt0 : readYmm256 st0.mem (init.rdi + 0#64)  = readYmm256 init.mem0 (init.rdi + 0#64)  :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact hst0St j (by omega))
      have hySt1 : readYmm256 st0.mem (init.rdi + 32#64) = readYmm256 init.mem0 (init.rdi + 32#64) :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hst0St (32 + j) (by omega))
      have hySt2 : readYmm256 st0.mem (init.rdi + 64#64) = readYmm256 init.mem0 (init.rdi + 64#64) :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hst0St (64 + j) (by omega))
      have hySt3 : readYmm256 st0.mem (init.rdi + 96#64) = readYmm256 init.mem0 (init.rdi + 96#64) :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hst0St (96 + j) (by omega))
      have hyBk0 : readYmm256 st0.mem (init.rsi + 0#64)  = readYmm256 init.mem0 (init.rsi + 0#64)  :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact hst0Bk j (by omega))
      have hyBk1 : readYmm256 st0.mem (init.rsi + 32#64) = readYmm256 init.mem0 (init.rsi + 32#64) :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hst0Bk (32 + j) (by omega))
      have hyBk2 : readYmm256 st0.mem (init.rsi + 64#64) = readYmm256 init.mem0 (init.rsi + 64#64) :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hst0Bk (64 + j) (by omega))
      have hyBk3 : readYmm256 st0.mem (init.rsi + 96#64) = readYmm256 init.mem0 (init.rsi + 96#64) :=
        hreadYmmEq _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hst0Bk (96 + j) (by omega))
      have huSt4 : readU64 st0.mem (init.rdi + 128#64) = readU64 init.mem0 (init.rdi + 128#64) := by
        rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
        exact readMem64Le_congr (fun c hc => by rw [bv64_add_ofNat_assoc]; exact hst0St (128 + c) (by omega))
      have huBk4 : readU64 st0.mem (init.rsi + 128#64) = readU64 init.mem0 (init.rsi + 128#64) := by
        rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
        exact readMem64Le_congr (fun c hc => by rw [bv64_add_ofNat_assoc]; exact hst0Bk (128 + c) (by omega))
      -- Run `sha3LoadXorInsts` (16 steps, pc 23 -> 101) via factored `sha3LoadXor_exec`
      let v0 := vpxorVal (readYmm256 init.mem0 (init.rdi + 0#64))  (readYmm256 init.mem0 (init.rsi + 0#64))
      let v2 := vpxorVal (readYmm256 init.mem0 (init.rdi + 32#64)) (readYmm256 init.mem0 (init.rsi + 32#64))
      let v4 := vpxorVal (readYmm256 init.mem0 (init.rdi + 64#64)) (readYmm256 init.mem0 (init.rsi + 64#64))
      let v6 := vpxorVal (readYmm256 init.mem0 (init.rdi + 96#64)) (readYmm256 init.mem0 (init.rsi + 96#64))
      let tailXor := readU64 init.mem0 (init.rdi + 128#64) ^^^ readU64 init.mem0 (init.rsi + 128#64)
      rcases sha3LoadXor_exec st4 init.rdi init.rsi init.rcx rfl rfl rfl rfl rfl with
        ⟨stLoad, hLoadSome, hnhL, hpcL, hmemL, hflgL, hy0L', hy2L', hy4L', hy6L', hraxL', hregsL⟩
      have hy0L : stLoad.ymms .ymm0 = v0 := by
        rw [hy0L']; dsimp only [st4, st3, st2, st1, v0]; rw [hySt0, hyBk0]
      have hy2L : stLoad.ymms .ymm2 = v2 := by rw [hy2L']; dsimp only [st4, st3, st2, st1, v2]; rw [hySt1, hyBk1]
      have hy4L : stLoad.ymms .ymm4 = v4 := by rw [hy4L']; dsimp only [st4, st3, st2, st1, v4]; rw [hySt2, hyBk2]
      have hy6L : stLoad.ymms .ymm6 = v6 := by rw [hy6L']; dsimp only [st4, st3, st2, st1, v6]; rw [hySt3, hyBk3]
      have hraxL : stLoad.regs .rax = tailXor := by rw [hraxL']; dsimp only [st4, st3, st2, st1, tailXor]; rw [huSt4, huBk4]
      have hexLoad : execSuperopt code 16 st4 = some stLoad :=
        matchSuperoptBlockAt_sound code sha3LoadXorInsts st4 stLoad sha3_match_loadXor hLoadSome
      have hrdiL : stLoad.regs .rdi = init.rdi := hregsL .rdi (by decide) (by decide)
      have hrsiL : stLoad.regs .rsi = init.rsi := hregsL .rsi (by decide) (by decide)
      have hrdxL : stLoad.regs .rdx = init.rdx := hregsL .rdx (by decide) (by decide)
      have hrcxL : stLoad.regs .rcx = init.rcx := hregsL .rcx (by decide) (by decide)
      have hrspL : stLoad.regs .rsp = init.rsp0 := hregsL .rsp (by decide) (by decide)
      have hrbxL : stLoad.regs .rbx = init.rbx0 := hregsL .rbx (by decide) (by decide)
      have hrbpL : stLoad.regs .rbp = init.rbp0 := hregsL .rbp (by decide) (by decide)
      have hr12L : stLoad.regs .r12 = init.r12_0 := hregsL .r12 (by decide) (by decide)
      have hr13L : stLoad.regs .r13 = init.r13_0 := hregsL .r13 (by decide) (by decide)
      have hr14L : stLoad.regs .r14 = init.r14_0 := hregsL .r14 (by decide) (by decide)
      have hr15L : stLoad.regs .r15 = init.r15_0 := hregsL .r15 (by decide) (by decide)
      have hswVal := evalStoreWorldProg_sha3AbsorbPad_valid init.rdi init.rsi init.rdx init.rcx init.mem0 hdisjBuf hmode hpos
      have hfipsEq := sha3Xor136Mem_to_fips202_state init.mem0 init.rdi init.rsi init.rdx init.rcx hdisjBuf hmode hpos
      -- Helper: any write strictly inside `[init.rdi, init.rdi + 136)` leaves stack untouched and maps cleanly under `unifiedToHeapMem`!
      have hnotStk136 : ∀ k : Nat, k < 136 → ¬ inStackRegion init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k) :=
        fun k hk => span_not_in_stack_of_disjoint init.rsp0 stackLimit init.readable writable hdisj init.rdi 200 (by decide) hspanSt k (by omega)
      have hframe136 : ∀ (mP : Mem),
          (∀ a, (∀ k < 136, a ≠ init.rdi + BitVec.ofNat 64 k) → mP a = init.mem0 a) →
          memFramePreserved init.mem0 mP writable := by
        intro mP hout a hnotW
        apply hout a; intro k hk heq; subst heq
        rcases NobleMemSem.inAnyRangeSpanB_exists hspanSt with ⟨r, hrm, hrsp⟩
        exact hnotW r hrm (NobleMemSem.span_byte_inRange_offset init.rdi 200 k r (by decide) (by omega) hrsp)
      -- Now branch on `rcx == 136#64` at pc=101!
      by_cases h136 : init.rcx = 136#64
      · -- Case A: `padPos = 136` (no pad10*1): jump to pc=203 (`sha3NoPadStoreInsts`, 8 steps)
        have hcondEq : evalCond .eq stLoad.flags = true := by
          rw [hflgL, h136]; decide
        let st5 : SuperoptState := { stLoad with pc := 203, steps := stLoad.steps + 1 }
        have hs5 : stepSuperopt code stLoad = some st5 := by
          unfold stepSuperopt; rw [hnhL, hpcL, sha3_dec_101]
          simp [stepSuperoptInst, stepBaseInst, hcondEq, st5]; rfl
        rcases sha3NoPadStore_exec st5 init.rdi tailXor v0 v2 v4 v6 hnhL rfl hrdiL hraxL hy0L hy2L hy4L hy6L with
          ⟨stF, hNoPadSome, hhaltF, hraxF, hrspF', hregsF, hymmF, hFmem'⟩
        have hexNoPad : execSuperopt code 8 st5 = some stF :=
          matchSuperoptBlockAt_sound code sha3NoPadStoreInsts st5 stF sha3_match_noPadStore hNoPadSome
        have hexAll : execSuperopt code 29 st0 = some stF := by
          rw [execSuperopt_step_local code 28 st0 st1 rfl hs1,
              execSuperopt_step_local code 27 st1 st2 rfl hs2,
              execSuperopt_step_local code 26 st2 st3 rfl hs3,
              execSuperopt_step_local code 25 st3 st4 rfl hs4,
              show (25 : Nat) = 16 + 9 from rfl,
              execSuperopt_add code 16 9 st4 stLoad hexLoad,
              execSuperopt_step_local code 8 stLoad st5 hnhL hs5]
          exact hexNoPad
        have hFmem : stF.mem =
            let m1 := writeYmm256 st0.mem (init.rdi + 0#64)  v0
            let m2 := writeYmm256 m1      (init.rdi + 32#64) v2
            let m3 := writeYmm256 m2      (init.rdi + 64#64) v4
            let m4 := writeYmm256 m3      (init.rdi + 96#64) v6
            writeU64 m4 (init.rdi + 128#64) tailXor := by
          rw [hFmem']; dsimp only [st5]; rw [hmemL]
        have hFmemPt : ∀ a : BitVec 64,
            (∀ k < 136, a ≠ init.rdi + BitVec.ofNat 64 k) → stF.mem a = st0.mem a := by
          intro a hout; rw [hFmem]; dsimp only
          rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (128 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (96 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (64 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (32 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact hout j (by omega))]
        have hFmemIn : ∀ k : Nat, k < 136 →
            stF.mem (init.rdi + BitVec.ofNat 64 k) = sha3Xor136Mem init.mem0 init.rdi init.rsi (init.rdi + BitVec.ofNat 64 k) := by
          intro k hk; rw [hFmem, sha3Xor136Mem_at_lt136 init.mem0 init.rdi init.rsi k hk]; dsimp only
          by_cases h128 : 128 ≤ k
          · have hs : k - 128 < 8 := by omega
            have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 128#64 + BitVec.ofNat 64 (k - 128) := by
              rw [bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
            rw [ha, writeU64_byte_at _ _ _ (k - 128) hs]
            have hex : (tailXor.extractLsb' (8 * (k - 128)) 8) =
                (readU64 init.mem0 (init.rdi + 128#64)).extractLsb' (8 * (k - 128)) 8 ^^^
                (readU64 init.mem0 (init.rsi + 128#64)).extractLsb' (8 * (k - 128)) 8 := by
              apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [tailXor, hb]
            rw [hex, readU64_extractByte _ _ _ hs, readU64_extractByte _ _ _ hs,
                bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
          · rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
            by_cases h96 : 96 ≤ k
            · have hs : k - 96 < 32 := by omega
              have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 96#64 + BitVec.ofNat 64 (k - 96) := by
                rw [bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
              rw [ha, writeYmm256_readByte _ _ _ (k - 96) hs, getByte_vpxor,
                  getByte_readYmm256 _ _ _ hs, getByte_readYmm256 _ _ _ hs,
                  bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
            · rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
              by_cases h64 : 64 ≤ k
              · have hs : k - 64 < 32 := by omega
                have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 64#64 + BitVec.ofNat 64 (k - 64) := by
                  rw [bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
                rw [ha, writeYmm256_readByte _ _ _ (k - 64) hs, getByte_vpxor,
                    getByte_readYmm256 _ _ _ hs, getByte_readYmm256 _ _ _ hs,
                    bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
              · rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
                by_cases h32 : 32 ≤ k
                · have hs : k - 32 < 32 := by omega
                  have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 32#64 + BitVec.ofNat 64 (k - 32) := by
                    rw [bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
                  rw [ha, writeYmm256_readByte _ _ _ (k - 32) hs, getByte_vpxor,
                      getByte_readYmm256 _ _ _ hs, getByte_readYmm256 _ _ _ hs,
                      bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
                · rw [writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
                  have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 0#64 + BitVec.ofNat 64 k := by simp [BitVec.add_zero]
                  rw [ha, writeYmm256_readByte _ _ _ k (by omega), getByte_vpxor,
                      getByte_readYmm256 _ _ _ (by omega), getByte_readYmm256 _ _ _ (by omega)]
                  simp [BitVec.add_zero]
        have hHeapEq : unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem = sha3Xor136Mem init.mem0 init.rdi init.rsi := by
          funext a
          by_cases hin : ∃ k < 136, a = init.rdi + BitVec.ofNat 64 k
          · rcases hin with ⟨k, hk, rfl⟩
            have hns := hnotStk136 k hk
            have hnb : inStackRegionB init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k) = false := by
              cases h : inStackRegionB init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k)
              · rfl
              · exact absurd ((inStackRegionB_iff init.rsp0 stackLimit hlim64 _).mp h) hns
            simp only [unifiedToHeapMem, hnb, Bool.false_eq_true, ↓reduceIte]
            exact hFmemIn k hk
          · have hout : ∀ k < 136, a ≠ init.rdi + BitVec.ofNat 64 k := fun k hk h => hin ⟨k, hk, h⟩
            rw [sha3Xor136Mem_outside init.mem0 init.rdi init.rsi a hout]
            unfold unifiedToHeapMem
            cases hb : inStackRegionB init.rsp0 stackLimit a
            · simp only [Bool.false_eq_true, ↓reduceIte, hFmemPt a hout]
              exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr a
                (fun hin2 => by rw [(inStackRegionB_iff init.rsp0 stackLimit hlim64 a).mpr hin2] at hb; exact Bool.noConfusion hb)
            · simp
        have hFregs : stF.halted = true ∧ stF.regs .rax = 136#64 ∧
            stF.regs .rbx = init.rbx0 ∧ stF.regs .rbp = init.rbp0 ∧
            stF.regs .r12 = init.r12_0 ∧ stF.regs .r13 = init.r13_0 ∧
            stF.regs .r14 = init.r14_0 ∧ stF.regs .r15 = init.r15_0 ∧
            stF.regs .rsp = init.rsp0 + 8#64 ∧
            stF.ymms = vzeroupperFile stLoad.ymms :=
          ⟨hhaltF, hraxF,
           (hregsF .rbx (by decide) (by decide)).trans hrbxL,
           (hregsF .rbp (by decide) (by decide)).trans hrbpL,
           (hregsF .r12 (by decide) (by decide)).trans hr12L,
           (hregsF .r13 (by decide) (by decide)).trans hr13L,
           (hregsF .r14 (by decide) (by decide)).trans hr14L,
           (hregsF .r15 (by decide) (by decide)).trans hr15L,
           by rw [hrspF']; dsimp only [st5]; rw [hrspL],
           hymmF⟩
        have hnotLt : ¬(init.rcx.toNat < 136) := by rw [h136]; decide
        refine ⟨29, stF, hexAll, by decide, hFregs.1, by rw [hFregs.2.1, hswVal.1],
                fun a => by rw [hHeapEq, hswVal.2 a]; simp [hnotLt],
                fun a ha => hFmemPt a (fun k hk heq => hnotStk136 k hk (heq ▸ ha)),
                ?_, ?_, ?_, hFregs.2.2.1, hFregs.2.2.2.1, hFregs.2.2.2.2.1,
                hFregs.2.2.2.2.2.1, hFregs.2.2.2.2.2.2.1, hFregs.2.2.2.2.2.2.2.1, hFregs.2.2.2.2.2.2.2.2.1⟩
        · intro _
          refine ⟨hFregs.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hHeapEq]; simpa [hnotLt] using hfipsEq
          · intro laneIdx hcap; rw [hHeapEq]
            have hf : keccakStateOfMem (sha3Xor136Mem init.mem0 init.rdi init.rsi) init.rdi =
                fips202RateAbsorbPadModel (keccakStateOfMem init.mem0 init.rdi) init.mem0 init.rsi
                  (if init.rdx = 0#64 then 0x06 else 0x1F) init.rcx.toNat := by
              simpa [hnotLt] using hfipsEq
            rw [hf]; exact fips202RateAbsorbPadModel_preserves_capacity _ _ _ _ _ laneIdx hcap
          · intro k hk1 hk2; rw [hHeapEq]
            exact sha3Xor136Mem_outside init.mem0 init.rdi init.rsi _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
          · intro r bit hbit; rw [hFregs.2.2.2.2.2.2.2.2.2]
            have hvz := vzeroupper_clears_upper128 stLoad.ymms r bit hbit
            simp only [hvz]; by_cases h128 : bit < 128 <;> simp [h128]
        · intro hbad; exfalso; rcases hbad with ⟨hn0, hn1⟩ | hgt
          · rcases hmode with h0 | h1; exact hn0 h0; exact hn1 h1
          · omega
        · rw [hHeapEq]; exact hframe136 _ (fun a hout => sha3Xor136Mem_outside init.mem0 init.rdi init.rsi a hout)
      · -- Case B: `padPos < 136`: fall through to pc=107 (`sha3PadPrepInsts` + optional `^= 0x80` + `sha3PadStoreInsts`)!
        have hlt136 : init.rcx.toNat < 136 := by
          have hne : init.rcx.toNat ≠ 136 := fun h => h136 (BitVec.eq_of_toNat_eq h)
          omega
        have hcondEq : evalCond .eq stLoad.flags = false := by
          rw [hflgL]; unfold evalCond flagsOfSub; exact beq_false_of_ne h136
        let st5 : SuperoptState := { stLoad with pc := 107, steps := stLoad.steps + 1 }
        have hs5 : stepSuperopt code stLoad = some st5 := by
          unfold stepSuperopt; rw [hnhL, hpcL, sha3_dec_101]
          simp [stepSuperoptInst, stepBaseInst, hcondEq, st5]
        rcases sha3PadPrep_exec st5 init.rdi init.rsi init.rdx init.rcx hnhL rfl hrdiL hrsiL hrdxL hrcxL with
          ⟨stPrep, hPrepSome, hnhP, hpcP, hmemP', hymmP, hflgP, hr9P', hregsP⟩
        have hexPrep : execSuperopt code 7 st5 = some stPrep :=
          matchSuperoptBlockAt_sound code sha3PadPrepInsts st5 stPrep sha3_match_padPrep hPrepSome
        let domBv : BitVec 64 := if init.rdx == 0#64 then 0x06#64 else 0x1f#64
        have hdomCalc : init.rdx * BitVec.signExtend 64 (25#8) + BitVec.signExtend 64 (6#8) = domBv := by
          dsimp only [domBv]
          rcases hmode with hm0 | hm1
          · rw [hm0]; decide
          · rw [hm1]; decide
        have hposEq : init.rcx = BitVec.ofNat 64 init.rcx.toNat := by apply BitVec.eq_of_toNat_eq; simp
        have hst0PosSt : st0.mem (init.rdi + init.rcx) = init.mem0 (init.rdi + init.rcx) := by
          rw [hposEq]; exact hst0St init.rcx.toNat (by omega)
        have hst0PosBk : st0.mem (init.rsi + init.rcx) = init.mem0 (init.rsi + init.rcx) := by
          rw [hposEq]; exact hst0Bk init.rcx.toNat hlt136
        let r9Base : BitVec 64 :=
          BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + init.rcx)) ^^^
          BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rsi + init.rcx)) ^^^ domBv
        have hmemP : stPrep.mem = st0.mem := hmemP'.trans hmemL
        have hr9P : stPrep.regs .r9 = r9Base := by
          rw [hr9P']; dsimp only [st5, r9Base]; rw [hmemL, readU8Bv, readU8Bv, hst0PosSt, hst0PosBk, hdomCalc]; rfl
        have hraxP : stPrep.regs .rax = tailXor := (hregsP .rax (by decide) (by decide) (by decide)).trans hraxL
        have hrdiP : stPrep.regs .rdi = init.rdi := (hregsP .rdi (by decide) (by decide) (by decide)).trans hrdiL
        have hrcxP : stPrep.regs .rcx = init.rcx := (hregsP .rcx (by decide) (by decide) (by decide)).trans hrcxL
        have hrspP : stPrep.regs .rsp = init.rsp0 := (hregsP .rsp (by decide) (by decide) (by decide)).trans hrspL
        have hrbxP : stPrep.regs .rbx = init.rbx0 := (hregsP .rbx (by decide) (by decide) (by decide)).trans hrbxL
        have hrbpP : stPrep.regs .rbp = init.rbp0 := (hregsP .rbp (by decide) (by decide) (by decide)).trans hrbpL
        have hr12P : stPrep.regs .r12 = init.r12_0 := (hregsP .r12 (by decide) (by decide) (by decide)).trans hr12L
        have hr13P : stPrep.regs .r13 = init.r13_0 := (hregsP .r13 (by decide) (by decide) (by decide)).trans hr13L
        have hr14P : stPrep.regs .r14 = init.r14_0 := (hregsP .r14 (by decide) (by decide) (by decide)).trans hr14L
        have hr15P : stPrep.regs .r15 = init.r15_0 := (hregsP .r15 (by decide) (by decide) (by decide)).trans hr15L
        -- Step through `jne not_135` (pc=138) + optional `xor r9, 0x80` (pc=144) -> pc=151!
        let r9Final : BitVec 64 := if init.rcx == 135#64 then r9Base ^^^ 0x80#64 else r9Base
        have hReach151 : ∃ (kMid : Nat) (st151 : SuperoptState),
            kMid ≤ 2 ∧
            execSuperopt code kMid stPrep = some st151 ∧
            st151.halted = false ∧ st151.pc = 151 ∧ st151.mem = st0.mem ∧
            st151.ymms = stLoad.ymms ∧ st151.regs .r9 = r9Final ∧
            st151.regs .rax = tailXor ∧ st151.regs .rdi = init.rdi ∧
            st151.regs .rcx = init.rcx ∧ st151.regs .rsp = init.rsp0 ∧
            st151.regs .rbx = init.rbx0 ∧ st151.regs .rbp = init.rbp0 ∧
            st151.regs .r12 = init.r12_0 ∧ st151.regs .r13 = init.r13_0 ∧
            st151.regs .r14 = init.r14_0 ∧ st151.regs .r15 = init.r15_0 := by
          by_cases h135 : init.rcx = 135#64
          · have hneF : evalCond .ne stPrep.flags = false := by rw [hflgP, h135]; decide
            let st144 : SuperoptState := { stPrep with pc := 144, steps := stPrep.steps + 1 }
            have hs144 : stepSuperopt code stPrep = some st144 := by
              unfold stepSuperopt; rw [hnhP, hpcP, sha3_dec_138]; simp [stepSuperoptInst, stepBaseInst, hneF, st144]
            let st151 : SuperoptState :=
              { st144 with regs := updateReg st144.regs .r9 (r9Base ^^^ 0x80#64),
                           flags := flagsOfTest (r9Base ^^^ 0x80#64), pc := 151, steps := st144.steps + 1 }
            have hs151 : stepSuperopt code st144 = some st151 := by
              unfold stepSuperopt; rw [show st144.halted = false from hnhP, show st144.pc = 144 from rfl, sha3_dec_144]
              simp [stepSuperoptInst, stepBaseInst, evalAluOp, st151, st144, hr9P,
                    show BitVec.signExtend 64 (0x00000080#32) = 0x80#64 by decide]
            refine ⟨2, st151, by decide, ?_, hnhP, rfl, hmemP, hymmP,
              by simp [st151, r9Final, h135, updateReg],
              by simp [st151, st144, hraxP, updateReg], by simp [st151, st144, hrdiP, updateReg],
              by simp [st151, st144, hrcxP, updateReg], by simp [st151, st144, hrspP, updateReg],
              by simp [st151, st144, hrbxP, updateReg], by simp [st151, st144, hrbpP, updateReg],
              by simp [st151, st144, hr12P, updateReg], by simp [st151, st144, hr13P, updateReg],
              by simp [st151, st144, hr14P, updateReg], by simp [st151, st144, hr15P, updateReg]⟩
            rw [execSuperopt_step_local code 1 stPrep st144 hnhP hs144,
                execSuperopt_step_local code 0 st144 st151 hnhP hs151]; rfl
          · have hneT : evalCond .ne stPrep.flags = true := by
              rw [hflgP]; unfold evalCond flagsOfSub; simp [beq_false_of_ne h135]
            let st151 : SuperoptState := { stPrep with pc := 151, steps := stPrep.steps + 1 }
            have hs151 : stepSuperopt code stPrep = some st151 := by
              unfold stepSuperopt; rw [hnhP, hpcP, sha3_dec_138]; simp [stepSuperoptInst, stepBaseInst, hneT, st151]; rfl
            refine ⟨1, st151, by decide, ?_, hnhP, rfl, hmemP, hymmP,
              by simp [st151, r9Final, beq_false_of_ne h135, hr9P],
              hraxP, hrdiP, hrcxP, hrspP, hrbxP, hrbpP, hr12P, hr13P, hr14P, hr15P⟩
            rw [execSuperopt_step_local code 0 stPrep st151 hnhP hs151]; rfl
        rcases hReach151 with ⟨kMid, st151, hkMid, hexMid, hnh151, hpc151, hmem151, hymm151,
          hr9_151, hrax151, hrdi151, hrcx151, hrsp151, hrbx151, hrbp151, hr12_151, hr13_151, hr14_151, hr15_151⟩
        -- Execute `sha3PadStoreInsts` (11 steps, pc 151 -> 203, halted=true) via factored `sha3PadStore_exec`!
        rcases sha3PadStore_exec st151 init.rdi init.rcx tailXor r9Final v0 v2 v4 v6
            hnh151 hpc151 hrdi151 hrcx151 hrax151 hr9_151
            (by rw [hymm151, hy0L]) (by rw [hymm151, hy2L]) (by rw [hymm151, hy4L]) (by rw [hymm151, hy6L]) with
          ⟨stF, hStoreSome, hhaltF, hraxF, hrspF', hregsF, hymmF, hFmem'⟩
        have hexStore : execSuperopt code 11 st151 = some stF :=
          matchSuperoptBlockAt_sound code sha3PadStoreInsts st151 stF (hpc151 ▸ sha3_match_padStore) hStoreSome
        have hexAll : execSuperopt code (4 + 16 + 1 + 7 + kMid + 11) st0 = some stF := by
          rw [show 4 + 16 + 1 + 7 + kMid + 11 = ((((16 + ((7 + (kMid + 11)) + 1)) + 1) + 1) + 1) + 1 by omega]
          rw [execSuperopt_step_local code _ st0 st1 rfl hs1,
              execSuperopt_step_local code _ st1 st2 rfl hs2,
              execSuperopt_step_local code _ st2 st3 rfl hs3,
              execSuperopt_step_local code _ st3 st4 rfl hs4,
              execSuperopt_add code 16 _ st4 stLoad hexLoad,
              execSuperopt_step_local code _ stLoad st5 hnhL hs5,
              execSuperopt_add code 7 _ st5 stPrep hexPrep,
              execSuperopt_add code kMid 11 stPrep st151 hexMid]
          exact hexStore
        have hFmem : stF.mem =
            let m1 := writeYmm256 st0.mem (init.rdi + 0#64)  v0
            let m2 := writeYmm256 m1      (init.rdi + 32#64) v2
            let m3 := writeYmm256 m2      (init.rdi + 64#64) v4
            let m4 := writeYmm256 m3      (init.rdi + 96#64) v6
            let m5 := writeU64    m4      (init.rdi + 128#64) (tailXor ^^^ 0x8000000000000000#64)
            writeU8Bv m5 (init.rdi + init.rcx) (BitVec.extractLsb' 0 8 r9Final) := by
          rw [hFmem', hmem151]
        have hFmemOut : ∀ a : BitVec 64,
            (∀ k < 136, a ≠ init.rdi + BitVec.ofNat 64 k) → stF.mem a = st0.mem a := by
          intro a hout; rw [hFmem]; dsimp only
          rw [writeU8Bv_apply_ne _ _ _ _ (by rw [hposEq]; exact hout init.rcx.toNat hlt136),
              writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (128 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (96 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (64 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hout (32 + j) (by omega)),
              writeYmm256_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact hout j (by omega))]
        -- Define target padded memory `mTarget` on `init.mem0` and prove `unifiedToHeapMem ... stF.mem = mTarget`!
        let dom8 : BitVec 8 := if init.rdx == 0#64 then 0x06#8 else 0x1f#8
        let mXor := sha3Xor136Mem init.mem0 init.rdi init.rsi
        let mSw1 := writeU8Bv mXor (init.rdi + init.rcx) (readU8Bv mXor (init.rdi + init.rcx) ^^^ dom8)
        let mTarget := writeU8Bv mSw1 (init.rdi + 135#64) (readU8Bv mSw1 (init.rdi + 135#64) ^^^ 0x80#8)
        have hPadBridge := sha3PadFastMem_eq_sw init.mem0 init.rdi init.rsi init.rcx init.rdx hmode hlt136
        have hHeapEq : unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem = mTarget := by
          funext a
          by_cases hin : ∃ k < 136, a = init.rdi + BitVec.ofNat 64 k
          · rcases hin with ⟨k, hk, rfl⟩
            have hns := hnotStk136 k hk
            have hnb : inStackRegionB init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k) = false := by
              cases h : inStackRegionB init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k)
              · rfl
              · exact absurd ((inStackRegionB_iff init.rsp0 stackLimit hlim64 _).mp h) hns
            simp only [unifiedToHeapMem, hnb, Bool.false_eq_true, ↓reduceIte]
            dsimp only [mTarget, mSw1, mXor, dom8]
            rw [← hPadBridge (init.rdi + BitVec.ofNat 64 k), hFmem]
            -- Both sides do the exact same 6 writes over `[init.rdi, init.rdi+136)`!
            -- Since `init.rdi + k` is overwritten by one of those 6 writes, the underlying base `st0.mem` vs `init.mem0` is completely overwritten!
            dsimp only [v0, v2, v4, v6, tailXor, r9Final, r9Base, domBv]
            by_cases hkp : init.rdi + BitVec.ofNat 64 k = init.rdi + init.rcx
            · rw [hkp, writeU8Bv_apply_eq, writeU8Bv_apply_eq]
            · rw [writeU8Bv_apply_ne _ _ _ _ hkp, writeU8Bv_apply_ne _ _ _ _ hkp]
              by_cases h128 : 128 ≤ k
              · have hs : k - 128 < 8 := by omega
                have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 128#64 + BitVec.ofNat 64 (k - 128) := by
                  rw [bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
                rw [ha, writeU64_byte_at _ _ _ (k - 128) hs, writeU64_byte_at _ _ _ (k - 128) hs]
              · have hne128 : ∀ j < 8, init.rdi + BitVec.ofNat 64 k ≠ init.rdi + 128#64 + BitVec.ofNat 64 j := fun j hj => by
                  rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)
                rw [writeU64_outside _ (init.rdi + 128#64) _ _ hne128, writeU64_outside _ (init.rdi + 128#64) _ _ hne128]
                by_cases h96 : 96 ≤ k
                · have hs : k - 96 < 32 := by omega
                  have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 96#64 + BitVec.ofNat 64 (k - 96) := by
                    rw [bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
                  rw [ha, writeYmm256_readByte _ (init.rdi + 96#64) _ (k - 96) hs, writeYmm256_readByte _ (init.rdi + 96#64) _ (k - 96) hs]
                · have hne96 : ∀ j < 32, init.rdi + BitVec.ofNat 64 k ≠ init.rdi + 96#64 + BitVec.ofNat 64 j := fun j hj => by
                    rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)
                  rw [writeYmm256_outside _ (init.rdi + 96#64) _ _ hne96, writeYmm256_outside _ (init.rdi + 96#64) _ _ hne96]
                  by_cases h64 : 64 ≤ k
                  · have hs : k - 64 < 32 := by omega
                    have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 64#64 + BitVec.ofNat 64 (k - 64) := by
                      rw [bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
                    rw [ha, writeYmm256_readByte _ (init.rdi + 64#64) _ (k - 64) hs, writeYmm256_readByte _ (init.rdi + 64#64) _ (k - 64) hs]
                  · have hne64 : ∀ j < 32, init.rdi + BitVec.ofNat 64 k ≠ init.rdi + 64#64 + BitVec.ofNat 64 j := fun j hj => by
                      rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)
                    rw [writeYmm256_outside _ (init.rdi + 64#64) _ _ hne64, writeYmm256_outside _ (init.rdi + 64#64) _ _ hne64]
                    by_cases h32 : 32 ≤ k
                    · have hs : k - 32 < 32 := by omega
                      have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 32#64 + BitVec.ofNat 64 (k - 32) := by
                        rw [bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
                      rw [ha, writeYmm256_readByte _ (init.rdi + 32#64) _ (k - 32) hs, writeYmm256_readByte _ (init.rdi + 32#64) _ (k - 32) hs]
                    · have hne32 : ∀ j < 32, init.rdi + BitVec.ofNat 64 k ≠ init.rdi + 32#64 + BitVec.ofNat 64 j := fun j hj => by
                        rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)
                      rw [writeYmm256_outside _ (init.rdi + 32#64) _ _ hne32, writeYmm256_outside _ (init.rdi + 32#64) _ _ hne32]
                      have ha : init.rdi + BitVec.ofNat 64 k = init.rdi + 0#64 + BitVec.ofNat 64 k := by simp [BitVec.add_zero]
                      rw [ha, writeYmm256_readByte _ (init.rdi + 0#64) _ k (by omega), writeYmm256_readByte _ (init.rdi + 0#64) _ k (by omega)]
          · have hout : ∀ k < 136, a ≠ init.rdi + BitVec.ofNat 64 k := fun k hk h => hin ⟨k, hk, h⟩
            have hmtOut : mTarget a = init.mem0 a := by
              dsimp only [mTarget, mSw1, mXor]
              rw [writeU8Bv_apply_ne _ _ _ _ (hout 135 (by decide)),
                  writeU8Bv_apply_ne _ _ _ _ (by rw [hposEq]; exact hout init.rcx.toNat hlt136),
                  sha3Xor136Mem_outside init.mem0 init.rdi init.rsi a hout]
            rw [hmtOut]
            unfold unifiedToHeapMem
            cases hb : inStackRegionB init.rsp0 stackLimit a
            · simp only [Bool.false_eq_true, ↓reduceIte, hFmemOut a hout]
              exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr a
                (fun hin2 => by rw [(inStackRegionB_iff init.rsp0 stackLimit hlim64 a).mpr hin2] at hb; exact Bool.noConfusion hb)
            · simp
        have hFregs : stF.halted = true ∧ stF.regs .rax = 136#64 ∧
            stF.regs .rbx = init.rbx0 ∧ stF.regs .rbp = init.rbp0 ∧
            stF.regs .r12 = init.r12_0 ∧ stF.regs .r13 = init.r13_0 ∧
            stF.regs .r14 = init.r14_0 ∧ stF.regs .r15 = init.r15_0 ∧
            stF.regs .rsp = init.rsp0 + 8#64 ∧
            stF.ymms = vzeroupperFile stLoad.ymms :=
          ⟨hhaltF, hraxF,
           (hregsF .rbx (by decide) (by decide) (by decide)).trans hrbx151,
           (hregsF .rbp (by decide) (by decide) (by decide)).trans hrbp151,
           (hregsF .r12 (by decide) (by decide) (by decide)).trans hr12_151,
           (hregsF .r13 (by decide) (by decide) (by decide)).trans hr13_151,
           (hregsF .r14 (by decide) (by decide) (by decide)).trans hr14_151,
           (hregsF .r15 (by decide) (by decide) (by decide)).trans hr15_151,
           by rw [hrspF', hrsp151],
           by rw [hymmF, hymm151]⟩
        refine ⟨4 + 16 + 1 + 7 + kMid + 11, stF, hexAll, by omega, hFregs.1,
                by rw [hFregs.2.1, hswVal.1],
                fun a => by rw [hHeapEq, hswVal.2 a]; simp [hlt136, mTarget, mSw1, mXor, dom8],
                fun a ha => hFmemOut a (fun k hk heq => hnotStk136 k hk (heq ▸ ha)),
                ?_, ?_, ?_, hFregs.2.2.1, hFregs.2.2.2.1, hFregs.2.2.2.2.1,
                hFregs.2.2.2.2.2.1, hFregs.2.2.2.2.2.2.1, hFregs.2.2.2.2.2.2.2.1, hFregs.2.2.2.2.2.2.2.2.1⟩
        · intro _
          refine ⟨hFregs.2.1, ?_, ?_, ?_, ?_⟩
          · rw [hHeapEq]; simpa [hlt136, mTarget, mSw1, mXor, dom8] using hfipsEq
          · intro laneIdx hcap; rw [hHeapEq]
            have hf : keccakStateOfMem mTarget init.rdi =
                fips202RateAbsorbPadModel (keccakStateOfMem init.mem0 init.rdi) init.mem0 init.rsi
                  (if init.rdx = 0#64 then 0x06 else 0x1F) init.rcx.toNat := by
              simpa [hlt136, mTarget, mSw1, mXor, dom8] using hfipsEq
            rw [hf]; exact fips202RateAbsorbPadModel_preserves_capacity _ _ _ _ _ laneIdx hcap
          · intro k hk1 hk2; rw [hHeapEq]
            dsimp only [mTarget, mSw1, mXor]
            rw [writeU8Bv_apply_ne _ _ _ _ (bv64_add_ofNat_ne (by omega) (by decide) (by omega)),
                writeU8Bv_apply_ne _ _ _ _ (by rw [hposEq]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
                sha3Xor136Mem_outside init.mem0 init.rdi init.rsi _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
          · intro r bit hbit; rw [hFregs.2.2.2.2.2.2.2.2.2]
            have hvz := vzeroupper_clears_upper128 stLoad.ymms r bit hbit
            simp only [hvz]; by_cases h128 : bit < 128 <;> simp [h128]
        · intro hbad; exfalso; rcases hbad with ⟨hn0, hn1⟩ | hgt
          · rcases hmode with h0 | h1; exact hn0 h0; exact hn1 h1
          · omega
        · rw [hHeapEq]; exact hframe136 _ (fun a hout => by
            dsimp only [mTarget, mSw1, mXor]
            rw [writeU8Bv_apply_ne _ _ _ _ (hout 135 (by decide)),
                writeU8Bv_apply_ne _ _ _ _ (by rw [hposEq]; exact hout init.rcx.toNat hlt136),
                sha3Xor136Mem_outside init.mem0 init.rdi init.rsi a hout])

/-! ### Part A Concrete Boundary Control, Invalid-Mode Negative Control & Non-Vacuity Witness -/

private def sha3FastStateAddr : BitVec 64 := 0x0000000000010000#64
private def sha3FastBlkAddr   : BitVec 64 := 0x0000000000020000#64
private def sha3FastRsp0      : BitVec 64 := 0x0000000000080008#64
private def sha3FastRetAddr   : BitVec 64 := 0x0000000000040000#64
private def sha3FastRanges    : List MemRange := [(sha3FastStateAddr, 200#64), (sha3FastBlkAddr, 136#64)]
private def fastZeroMem       : Mem := fun _ => 0
private def fastZeroYmms      : YmmFile := fun _ => 0#256

private def mkSha3FastInit (mem : Mem) (mode padPos : BitVec 64) : MemAbiInitState where
  rdi := sha3FastStateAddr
  rsi := sha3FastBlkAddr
  rdx := mode
  rcx := padPos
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
  rsp0 := sha3FastRsp0
  retAddr := sha3FastRetAddr
  mem0 := mem
  readable := sha3FastRanges

private theorem sha3Fast_bufDisj : DisjointSpan sha3FastStateAddr 200 sha3FastBlkAddr 136 := by
  intro i j hi hj h
  have h1 := congrArg BitVec.toNat h
  simp only [sha3FastStateAddr, sha3FastBlkAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

private theorem sha3Fast_stackDisj (mem : Mem) (mode padPos : BitVec 64) :
    StackMemDisjoint (mkSha3FastInit mem mode padPos).rsp0 64
      (mkSha3FastInit mem mode padPos).readable sha3FastRanges := by
  dsimp only [StackMemDisjoint, mkSha3FastInit, sha3FastRanges, sha3FastRsp0,
              sha3FastStateAddr, sha3FastBlkAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem sha3Fast_entryPre (mem : Mem) (mode padPos : BitVec 64) :
    SWEntryPreSat sha3AbsorbPadEntryPre (mkSha3FastInit mem mode padPos) sha3FastRanges := by
  dsimp only [SWEntryPreSat, X86_64StoreWorldSem.SWEntryPreSatRaw, mkSha3FastInit, sha3FastRanges,
              sha3FastStateAddr, sha3FastBlkAddr, X86_64CallLinkSem.spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp
  · intro p hp; simp only [sha3AbsorbPadEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [X86_64CallLinkSem.argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [X86_64CallLinkSem.argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp

/-- **Concrete Part A Boundary Control (`sha3_absorb_pad_fast_boundary_135_domain_sep`)**:
On the verbatim 246-byte AVX2 binary at `pad_pos = 135` with zero state & zero block,
SHA3-256 (`mode = 0`) writes `0x86` at byte `135` while SHAKE256 (`mode = 1`) writes `0x9F`,
with ZERO mutation of capacity bytes `[136..200)` and ZERO stack writes! -/
theorem sha3_absorb_pad_fast_boundary_135_domain_sep (stackMem0 : Mem) (ymms0 : YmmFile) :
    (∃ (steps : Nat) (stF : SuperoptState),
      execSuperopt sha3AbsorbPadFastChunks.flatten steps
        (initFastAbiState (mkSha3FastInit fastZeroMem 0#64 135#64) 64 stackMem0 ymms0) = some stF ∧
      stF.halted = true ∧ stF.regs .rax = 136#64 ∧
      keccakReadByte (keccakStateOfMem (unifiedToHeapMem sha3FastRsp0 64 fastZeroMem stF.mem) sha3FastStateAddr) 135 = 0x86 ∧
      (∀ k : Nat, 136 ≤ k → k < 200 →
        unifiedToHeapMem sha3FastRsp0 64 fastZeroMem stF.mem (sha3FastStateAddr + BitVec.ofNat 64 k) = 0)) ∧
    (∃ (steps : Nat) (stF : SuperoptState),
      execSuperopt sha3AbsorbPadFastChunks.flatten steps
        (initFastAbiState (mkSha3FastInit fastZeroMem 1#64 135#64) 64 stackMem0 ymms0) = some stF ∧
      stF.halted = true ∧ stF.regs .rax = 136#64 ∧
      keccakReadByte (keccakStateOfMem (unifiedToHeapMem sha3FastRsp0 64 fastZeroMem stF.mem) sha3FastStateAddr) 135 = 0x9F ∧
      (∀ k : Nat, 136 ≤ k → k < 200 →
        unifiedToHeapMem sha3FastRsp0 64 fastZeroMem stF.mem (sha3FastStateAddr + BitVec.ofNat 64 k) = 0)) := by
  constructor
  · rcases sha3_absorb_pad_fast_eq_sw_and_fips202 (mkSha3FastInit fastZeroMem 0#64 135#64)
        sha3FastRanges 64 stackMem0 ymms0 sha3Fast_bufDisj (by decide)
        (sha3Fast_stackDisj fastZeroMem 0#64 135#64)
        (sha3Fast_entryPre fastZeroMem 0#64 135#64) with
      ⟨steps, stF, hex, _, hhalt, _, _, _, hval, _, _, _, _, _, _, _, _, _⟩
    rcases hval ⟨Or.inl rfl, by decide⟩ with ⟨hrax, hst, _, hcap, _⟩
    dsimp only [mkSha3FastInit] at hst hcap
    exact ⟨steps, stF, hex, hhalt, hrax, by rw [hst]; rfl, hcap⟩
  · rcases sha3_absorb_pad_fast_eq_sw_and_fips202 (mkSha3FastInit fastZeroMem 1#64 135#64)
        sha3FastRanges 64 stackMem0 ymms0 sha3Fast_bufDisj (by decide)
        (sha3Fast_stackDisj fastZeroMem 1#64 135#64)
        (sha3Fast_entryPre fastZeroMem 1#64 135#64) with
      ⟨steps, stF, hex, _, hhalt, _, _, _, hval, _, _, _, _, _, _, _, _, _⟩
    rcases hval ⟨Or.inr rfl, by decide⟩ with ⟨hrax, hst, _, hcap, _⟩
    dsimp only [mkSha3FastInit] at hst hcap
    exact ⟨steps, stF, hex, hhalt, hrax, by rw [hst]; rfl, hcap⟩

/-- **Concrete Part A Fail-Closed Control (`sha3_absorb_pad_fast_invalid_mode_fail_closed`)**:
Invalid `mode = 2` fails closed with `rax = -22` and ZERO memory mutation! -/
theorem sha3_absorb_pad_fast_invalid_mode_fail_closed (mem : Mem) (stackMem0 : Mem) (ymms0 : YmmFile) :
    ∃ (steps : Nat) (stF : SuperoptState),
      execSuperopt sha3AbsorbPadFastChunks.flatten steps
        (initFastAbiState (mkSha3FastInit mem 2#64 0#64) 64 stackMem0 ymms0) = some stF ∧
      stF.halted = true ∧ stF.regs .rax = (-22#64) ∧
      (∀ a, stF.mem a = (initFastAbiState (mkSha3FastInit mem 2#64 0#64) 64 stackMem0 ymms0).mem a) := by
  rcases sha3_absorb_pad_fast_eq_sw_and_fips202 (mkSha3FastInit mem 2#64 0#64)
      sha3FastRanges 64 stackMem0 ymms0 sha3Fast_bufDisj (by decide)
      (sha3Fast_stackDisj mem 2#64 0#64) (sha3Fast_entryPre mem 2#64 0#64) with
    ⟨steps, stF, hex, _, hhalt, _, _, _, _, hrej, _, _, _, _, _, _, _, _⟩
  rcases hrej (Or.inl ⟨by dsimp [mkSha3FastInit]; decide, by dsimp [mkSha3FastInit]; decide⟩) with ⟨hrax, hmem⟩
  exact ⟨steps, stF, hex, hhalt, hrax, hmem⟩

/-- Constructive `NobleNonVacuous` witness for Part A (`sha3_absorb_pad_fast_eq_sw_and_fips202`). -/
theorem sha3_absorb_pad_fast_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 200 p.1.rsi 136 ∧
      sha3AbsorbPadFastStaticStackBound ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat sha3AbsorbPadEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkSha3FastInit fastZeroMem 0#64 100#64, sha3FastRanges, 64)
    ⟨sha3Fast_bufDisj, by decide,
     sha3Fast_stackDisj fastZeroMem 0#64 100#64,
     sha3Fast_entryPre fastZeroMem 0#64 100#64⟩

/-! ============================================================================
    SECTION 3: Part B — Verbatim 2,227-Byte Fused Register-Allocated +
               Hardware-`rol` + BMI1-`andn` `noble_keccak_f1600` (`keccakF1600FastChunks`)
    ============================================================================ -/

/-- Exact 2,227-byte fused register-allocated + hardware-`rol` + BMI1-`andn` + AVX2-copy
x86-64 machine code for `noble_keccak_f1600` (2,227 B vs 14,509 B; 56 B static stack vs 2,456 B;
supports ALL 4 ops: `op=1` raw permute -> `200`, `op=2` SHA3-384 -> `48`, `op=3` SHA3-512 -> `64`,
`op=4` SHAKE256 -> `effOut`, plus fail-closed `-1` bad len/out_len and `-44` unknown op). -/
def keccakF1600FastChunks : List (List UInt8) :=
[
  [0x48, 0x83, 0xfa, 0x01, 0x0f, 0x85, 0x2f, 0x05, 0x00, 0x00, 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x89, 0xbf, 0x58, 0x02, 0x00, 0x00, 0x48, 0x89, 0xb7, 0x60, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x87, 0x90, 0x02, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x06, 0xc5, 0xfe, 0x7f, 0x07, 0xc5, 0xfe, 0x6f, 0x46, 0x20, 0xc5, 0xfe, 0x7f, 0x47, 0x20, 0xc5, 0xfe, 0x6f],
  [0x46, 0x40, 0xc5, 0xfe, 0x7f, 0x47, 0x40, 0xc5, 0xfe, 0x6f, 0x46, 0x60, 0xc5, 0xfe, 0x7f, 0x47, 0x60, 0xc5, 0xfe, 0x6f, 0x86, 0x80, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x7f, 0x87, 0x80, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x86, 0xa0, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x7f, 0x87, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x86, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x87, 0xc0, 0x00, 0x00, 0x00, 0xc5],
  [0xf8, 0x77, 0x4c, 0x8d, 0xb7, 0x10, 0x02, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x49, 0x89, 0x46, 0x80, 0xb8, 0x82, 0x80, 0x00, 0x00, 0x49, 0x89, 0x46, 0x88, 0x48, 0xb8, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x90, 0x48, 0xb8, 0x00, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x98, 0xb8, 0x8b, 0x80, 0x00, 0x00, 0x49, 0x89, 0x46, 0xa0],
  [0xb8, 0x01, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xa8, 0x48, 0xb8, 0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xb0, 0x48, 0xb8, 0x09, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xb8, 0xb8, 0x8a, 0x00, 0x00, 0x00, 0x49, 0x89, 0x46, 0xc0, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x49, 0x89, 0x46, 0xc8, 0xb8, 0x09, 0x80, 0x00, 0x80, 0x49, 0x89, 0x46, 0xd0],
  [0xb8, 0x0a, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xd8, 0xb8, 0x8b, 0x80, 0x00, 0x80, 0x49, 0x89, 0x46, 0xe0, 0x48, 0xb8, 0x8b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xe8, 0x48, 0xb8, 0x89, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xf0, 0x48, 0xb8, 0x03, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xf8, 0x48, 0xb8, 0x02, 0x80],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x06, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x08, 0xb8, 0x0a, 0x80, 0x00, 0x00, 0x49, 0x89, 0x46, 0x10, 0x48, 0xb8, 0x0a, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x18, 0x48, 0xb8, 0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x20, 0x48, 0xb8, 0x80, 0x80],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x28, 0xb8, 0x01, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x30, 0x48, 0xb8, 0x08, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x38, 0x4c, 0x8d, 0xb7, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8d, 0xb7, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8d, 0xbf, 0x80, 0x00, 0x00, 0x00, 0x41, 0xbf, 0x18, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x47, 0x80],
  [0x4c, 0x33, 0x47, 0xa8, 0x4c, 0x33, 0x47, 0xd0, 0x4c, 0x33, 0x47, 0xf8, 0x4c, 0x33, 0x47, 0x20, 0x4c, 0x8b, 0x4f, 0x88, 0x4c, 0x33, 0x4f, 0xb0, 0x4c, 0x33, 0x4f, 0xd8, 0x4c, 0x33, 0x0f, 0x4c, 0x33, 0x4f, 0x28, 0x4c, 0x8b, 0x57, 0x90, 0x4c, 0x33, 0x57, 0xb8, 0x4c, 0x33, 0x57, 0xe0, 0x4c, 0x33, 0x57, 0x08, 0x4c, 0x33, 0x57, 0x30, 0x4c, 0x8b, 0x5f, 0x98, 0x4c, 0x33, 0x5f, 0xc0, 0x4c],
  [0x33, 0x5f, 0xe8, 0x4c, 0x33, 0x5f, 0x10, 0x4c, 0x33, 0x5f, 0x38, 0x4c, 0x8b, 0x67, 0xa0, 0x4c, 0x33, 0x67, 0xc8, 0x4c, 0x33, 0x67, 0xf0, 0x4c, 0x33, 0x67, 0x18, 0x4c, 0x33, 0x67, 0x40, 0x4c, 0x89, 0xc8, 0x48, 0xd1, 0xc0, 0x4c, 0x31, 0xe0, 0x4c, 0x89, 0xd3, 0x48, 0xd1, 0xc3, 0x4c, 0x31, 0xc3, 0x4c, 0x89, 0xd9, 0x48, 0xd1, 0xc1, 0x4c, 0x31, 0xc9, 0x4c, 0x89, 0xe2, 0x48, 0xd1, 0xc2],
  [0x4c, 0x31, 0xd2, 0x4c, 0x89, 0xc5, 0x48, 0xd1, 0xc5, 0x4c, 0x31, 0xdd, 0x4c, 0x8b, 0x47, 0x80, 0x49, 0x31, 0xc0, 0x4c, 0x8b, 0x4f, 0xb0, 0x49, 0x31, 0xd9, 0x49, 0xc1, 0xc1, 0x2c, 0x4c, 0x8b, 0x57, 0xe0, 0x49, 0x31, 0xca, 0x49, 0xc1, 0xc2, 0x2b, 0x4c, 0x8b, 0x5f, 0x10, 0x49, 0x31, 0xd3, 0x49, 0xc1, 0xc3, 0x15, 0x4c, 0x8b, 0x67, 0x40, 0x49, 0x31, 0xec, 0x49, 0xc1, 0xc4, 0x0e, 0xc4],
  [0x42, 0xb0, 0xf2, 0xea, 0x4d, 0x31, 0xc5, 0x4d, 0x33, 0x2e, 0x4c, 0x89, 0x6e, 0x80, 0xc4, 0x42, 0xa8, 0xf2, 0xeb, 0x4d, 0x31, 0xcd, 0x4c, 0x89, 0x6e, 0x88, 0xc4, 0x42, 0xa0, 0xf2, 0xec, 0x4d, 0x31, 0xd5, 0x4c, 0x89, 0x6e, 0x90, 0xc4, 0x42, 0x98, 0xf2, 0xe8, 0x4d, 0x31, 0xdd, 0x4c, 0x89, 0x6e, 0x98, 0xc4, 0x42, 0xb8, 0xf2, 0xe9, 0x4d, 0x31, 0xe5, 0x4c, 0x89, 0x6e, 0xa0, 0x4c, 0x8b],
  [0x47, 0x98, 0x49, 0x31, 0xd0, 0x49, 0xc1, 0xc0, 0x1c, 0x4c, 0x8b, 0x4f, 0xc8, 0x49, 0x31, 0xe9, 0x49, 0xc1, 0xc1, 0x14, 0x4c, 0x8b, 0x57, 0xd0, 0x49, 0x31, 0xc2, 0x49, 0xc1, 0xc2, 0x03, 0x4c, 0x8b, 0x1f, 0x49, 0x31, 0xdb, 0x49, 0xc1, 0xc3, 0x2d, 0x4c, 0x8b, 0x67, 0x30, 0x49, 0x31, 0xcc, 0x49, 0xc1, 0xc4, 0x3d, 0xc4, 0x42, 0xb0, 0xf2, 0xea, 0x4d, 0x31, 0xc5, 0x4c, 0x89, 0x6e, 0xa8],
  [0xc4, 0x42, 0xa8, 0xf2, 0xeb, 0x4d, 0x31, 0xcd, 0x4c, 0x89, 0x6e, 0xb0, 0xc4, 0x42, 0xa0, 0xf2, 0xec, 0x4d, 0x31, 0xd5, 0x4c, 0x89, 0x6e, 0xb8, 0xc4, 0x42, 0x98, 0xf2, 0xe8, 0x4d, 0x31, 0xdd, 0x4c, 0x89, 0x6e, 0xc0, 0xc4, 0x42, 0xb8, 0xf2, 0xe9, 0x4d, 0x31, 0xe5, 0x4c, 0x89, 0x6e, 0xc8, 0x4c, 0x8b, 0x47, 0x88, 0x49, 0x31, 0xd8, 0x49, 0xd1, 0xc0, 0x4c, 0x8b, 0x4f, 0xb8, 0x49, 0x31],
  [0xc9, 0x49, 0xc1, 0xc1, 0x06, 0x4c, 0x8b, 0x57, 0xe8, 0x49, 0x31, 0xd2, 0x49, 0xc1, 0xc2, 0x19, 0x4c, 0x8b, 0x5f, 0x18, 0x49, 0x31, 0xeb, 0x49, 0xc1, 0xc3, 0x08, 0x4c, 0x8b, 0x67, 0x20, 0x49, 0x31, 0xc4, 0x49, 0xc1, 0xc4, 0x12, 0xc4, 0x42, 0xb0, 0xf2, 0xea, 0x4d, 0x31, 0xc5, 0x4c, 0x89, 0x6e, 0xd0, 0xc4, 0x42, 0xa8, 0xf2, 0xeb, 0x4d, 0x31, 0xcd, 0x4c, 0x89, 0x6e, 0xd8, 0xc4, 0x42],
  [0xa0, 0xf2, 0xec, 0x4d, 0x31, 0xd5, 0x4c, 0x89, 0x6e, 0xe0, 0xc4, 0x42, 0x98, 0xf2, 0xe8, 0x4d, 0x31, 0xdd, 0x4c, 0x89, 0x6e, 0xe8, 0xc4, 0x42, 0xb8, 0xf2, 0xe9, 0x4d, 0x31, 0xe5, 0x4c, 0x89, 0x6e, 0xf0, 0x4c, 0x8b, 0x47, 0xa0, 0x49, 0x31, 0xe8, 0x49, 0xc1, 0xc0, 0x1b, 0x4c, 0x8b, 0x4f, 0xa8, 0x49, 0x31, 0xc1, 0x49, 0xc1, 0xc1, 0x24, 0x4c, 0x8b, 0x57, 0xd8, 0x49, 0x31, 0xda, 0x49],
  [0xc1, 0xc2, 0x0a, 0x4c, 0x8b, 0x5f, 0x08, 0x49, 0x31, 0xcb, 0x49, 0xc1, 0xc3, 0x0f, 0x4c, 0x8b, 0x67, 0x38, 0x49, 0x31, 0xd4, 0x49, 0xc1, 0xc4, 0x38, 0xc4, 0x42, 0xb0, 0xf2, 0xea, 0x4d, 0x31, 0xc5, 0x4c, 0x89, 0x6e, 0xf8, 0xc4, 0x42, 0xa8, 0xf2, 0xeb, 0x4d, 0x31, 0xcd, 0x4c, 0x89, 0x2e, 0xc4, 0x42, 0xa0, 0xf2, 0xec, 0x4d, 0x31, 0xd5, 0x4c, 0x89, 0x6e, 0x08, 0xc4, 0x42, 0x98, 0xf2],
  [0xe8, 0x4d, 0x31, 0xdd, 0x4c, 0x89, 0x6e, 0x10, 0xc4, 0x42, 0xb8, 0xf2, 0xe9, 0x4d, 0x31, 0xe5, 0x4c, 0x89, 0x6e, 0x18, 0x4c, 0x8b, 0x47, 0x90, 0x49, 0x31, 0xc8, 0x49, 0xc1, 0xc0, 0x3e, 0x4c, 0x8b, 0x4f, 0xc0, 0x49, 0x31, 0xd1, 0x49, 0xc1, 0xc1, 0x37, 0x4c, 0x8b, 0x57, 0xf0, 0x49, 0x31, 0xea, 0x49, 0xc1, 0xc2, 0x27, 0x4c, 0x8b, 0x5f, 0xf8, 0x49, 0x31, 0xc3, 0x49, 0xc1, 0xc3, 0x29],
  [0x4c, 0x8b, 0x67, 0x28, 0x49, 0x31, 0xdc, 0x49, 0xc1, 0xc4, 0x02, 0xc4, 0x42, 0xb0, 0xf2, 0xea, 0x4d, 0x31, 0xc5, 0x4c, 0x89, 0x6e, 0x20, 0xc4, 0x42, 0xa8, 0xf2, 0xeb, 0x4d, 0x31, 0xcd, 0x4c, 0x89, 0x6e, 0x28, 0xc4, 0x42, 0xa0, 0xf2, 0xec, 0x4d, 0x31, 0xd5, 0x4c, 0x89, 0x6e, 0x30, 0xc4, 0x42, 0x98, 0xf2, 0xe8, 0x4d, 0x31, 0xdd, 0x4c, 0x89, 0x6e, 0x38, 0xc4, 0x42, 0xb8, 0xf2, 0xe9],
  [0x4d, 0x31, 0xe5, 0x4c, 0x89, 0x6e, 0x40, 0x49, 0x89, 0xfd, 0x48, 0x89, 0xf7, 0x4c, 0x89, 0xee, 0x49, 0x83, 0xc6, 0x08, 0x49, 0x83, 0xef, 0x01, 0x4d, 0x85, 0xff, 0x0f, 0x85, 0x1b, 0xfd, 0xff, 0xff, 0x48, 0x8d, 0x7f, 0x80, 0x48, 0x8b, 0x87, 0x90, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x85, 0x75, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xb7, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8d, 0xb6, 0x00],
  [0x04, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x07, 0xc5, 0xfe, 0x7f, 0x06, 0xc5, 0xfe, 0x6f, 0x47, 0x20, 0xc5, 0xfe, 0x7f, 0x46, 0x20, 0xc5, 0xfe, 0x6f, 0x47, 0x40, 0xc5, 0xfe, 0x7f, 0x46, 0x40, 0xc5, 0xfe, 0x6f, 0x47, 0x60, 0xc5, 0xfe, 0x7f, 0x46, 0x60, 0xc5, 0xfe, 0x6f, 0x87, 0x80, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x7f, 0x86, 0x80, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x87, 0xa0, 0x00, 0x00],
  [0x00, 0xc5, 0xfe, 0x7f, 0x86, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x87, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x86, 0xc0, 0x00, 0x00, 0x00, 0xc5, 0xf8, 0x77, 0xb8, 0xc8, 0x00, 0x00, 0x00, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0x48, 0x83, 0xf8, 0x01, 0x0f, 0x84, 0x34, 0x02, 0x00, 0x00, 0xe9, 0x0a, 0x03, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0x24],
  [0x00, 0x00, 0x00, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x0f, 0x87, 0x58, 0x03, 0x00, 0x00, 0x41, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x06, 0x00, 0x00, 0x00, 0x41, 0xba, 0x30, 0x00, 0x00, 0x00, 0xe9, 0x74, 0x00, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x03, 0x0f, 0x85, 0x24, 0x00, 0x00, 0x00, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x0f, 0x87, 0x2a, 0x03, 0x00, 0x00, 0x41, 0xb8],
  [0x48, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x06, 0x00, 0x00, 0x00, 0x41, 0xba, 0x40, 0x00, 0x00, 0x00, 0xe9, 0x46, 0x00, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x04, 0x0f, 0x85, 0x11, 0x03, 0x00, 0x00, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x0f, 0x87, 0xfc, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x97, 0x60, 0x03, 0x00, 0x00, 0x4d, 0x85, 0xd2, 0x0f, 0x85, 0x06, 0x00, 0x00, 0x00, 0x41, 0xba, 0x20, 0x00],
  [0x00, 0x00, 0x49, 0x81, 0xfa, 0x00, 0x02, 0x00, 0x00, 0x0f, 0x87, 0xd9, 0x02, 0x00, 0x00, 0x41, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x1f, 0x00, 0x00, 0x00, 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x89, 0xbf, 0x58, 0x02, 0x00, 0x00, 0x48, 0x89, 0xb7, 0x60, 0x02, 0x00, 0x00, 0x4c, 0x89, 0x87, 0x68, 0x02, 0x00, 0x00, 0x4c, 0x89, 0x8f, 0x70, 0x02, 0x00],
  [0x00, 0x4c, 0x89, 0x97, 0x78, 0x02, 0x00, 0x00, 0x48, 0x89, 0x8f, 0x80, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x87, 0x88, 0x02, 0x00, 0x00, 0xc5, 0xfd, 0xef, 0xc0, 0xc5, 0xfe, 0x7f, 0x07, 0xc5, 0xfe, 0x7f, 0x47, 0x20, 0xc5, 0xfe, 0x7f, 0x47, 0x40, 0xc5, 0xfe, 0x7f, 0x47, 0x60, 0xc5, 0xfe, 0x7f, 0x87, 0x80, 0x00, 0x00, 0x00, 0xc5, 0xfe, 0x7f, 0x87, 0xa0, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x87, 0xc0, 0x00, 0x00, 0x00, 0xc5, 0xf8, 0x77, 0x4c, 0x8d, 0xb7, 0x10, 0x02, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x49, 0x89, 0x46, 0x80, 0xb8, 0x82, 0x80, 0x00, 0x00, 0x49, 0x89, 0x46, 0x88, 0x48, 0xb8, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x90, 0x48, 0xb8, 0x00, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x98, 0xb8, 0x8b],
  [0x80, 0x00, 0x00, 0x49, 0x89, 0x46, 0xa0, 0xb8, 0x01, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xa8, 0x48, 0xb8, 0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xb0, 0x48, 0xb8, 0x09, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xb8, 0xb8, 0x8a, 0x00, 0x00, 0x00, 0x49, 0x89, 0x46, 0xc0, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x49, 0x89, 0x46, 0xc8, 0xb8, 0x09],
  [0x80, 0x00, 0x80, 0x49, 0x89, 0x46, 0xd0, 0xb8, 0x0a, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xd8, 0xb8, 0x8b, 0x80, 0x00, 0x80, 0x49, 0x89, 0x46, 0xe0, 0x48, 0xb8, 0x8b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xe8, 0x48, 0xb8, 0x89, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0xf0, 0x48, 0xb8, 0x03, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49],
  [0x89, 0x46, 0xf8, 0x48, 0xb8, 0x02, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x06, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x08, 0xb8, 0x0a, 0x80, 0x00, 0x00, 0x49, 0x89, 0x46, 0x10, 0x48, 0xb8, 0x0a, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x18, 0x48, 0xb8, 0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49],
  [0x89, 0x46, 0x20, 0x48, 0xb8, 0x80, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x28, 0xb8, 0x01, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x30, 0x48, 0xb8, 0x08, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x49, 0x89, 0x46, 0x38, 0x48, 0x8b, 0xb7, 0x60, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x87, 0x68, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x8f, 0x80, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x97],
  [0x88, 0x02, 0x00, 0x00, 0x4d, 0x89, 0xcb, 0x4d, 0x29, 0xd3, 0x4d, 0x39, 0xc3, 0x0f, 0x82, 0x45, 0x00, 0x00, 0x00, 0x31, 0xc9, 0x4c, 0x39, 0xc1, 0x0f, 0x83, 0x1f, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x01, 0xca, 0x40, 0x0f, 0xb6, 0x04, 0x16, 0x40, 0x0f, 0xb6, 0x1c, 0x0f, 0x48, 0x31, 0xc3, 0x40, 0x88, 0x1c, 0x0f, 0x48, 0xff, 0xc1, 0xe9, 0xd8, 0xff, 0xff, 0xff, 0x4d, 0x01, 0xc2],
  [0x4c, 0x89, 0x97, 0x88, 0x02, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x87, 0x90, 0x02, 0x00, 0x00, 0xe9, 0xc9, 0xf9, 0xff, 0xff, 0x31, 0xc9, 0x4c, 0x39, 0xd9, 0x0f, 0x83, 0x1f, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x01, 0xca, 0x40, 0x0f, 0xb6, 0x04, 0x16, 0x40, 0x0f, 0xb6, 0x1c, 0x0f, 0x48, 0x31, 0xc3, 0x40, 0x88, 0x1c, 0x0f, 0x48, 0xff, 0xc1, 0xe9, 0xd8, 0xff],
  [0xff, 0xff, 0x4c, 0x8b, 0x8f, 0x70, 0x02, 0x00, 0x00, 0x42, 0x0f, 0xb6, 0x04, 0x1f, 0x4c, 0x31, 0xc8, 0x42, 0x88, 0x04, 0x1f, 0x49, 0x83, 0xe8, 0x01, 0x42, 0x0f, 0xb6, 0x04, 0x07, 0x48, 0x81, 0xf0, 0x80, 0x00, 0x00, 0x00, 0x42, 0x88, 0x04, 0x07, 0x31, 0xc0, 0x48, 0x89, 0x87, 0x88, 0x02, 0x00, 0x00, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0x87, 0x90, 0x02, 0x00, 0x00, 0xe9, 0x5e],
  [0xf9, 0xff, 0xff, 0x48, 0x8b, 0xb7, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8d, 0xb6, 0x00, 0x04, 0x00, 0x00, 0x4c, 0x8b, 0x87, 0x68, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x8f, 0x78, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x97, 0x88, 0x02, 0x00, 0x00, 0x31, 0xc9, 0x4d, 0x39, 0xca, 0x0f, 0x83, 0x29, 0x00, 0x00, 0x00, 0x4c, 0x39, 0xc1, 0x0f, 0x83, 0x14, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0x04, 0x0f, 0x42],
  [0x88, 0x04, 0x16, 0x48, 0xff, 0xc1, 0x49, 0xff, 0xc2, 0xe9, 0xda, 0xff, 0xff, 0xff, 0x4c, 0x89, 0x97, 0x88, 0x02, 0x00, 0x00, 0xe9, 0x07, 0xf9, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3]
]

/-- Exact static stack bound for `keccakF1600FastChunks`: 6 pushed callee-saved regs (48 B) + 8 B caller ret slot. -/
def keccakF1600FastStaticStackBound : Nat := 56

theorem keccakF1600FastChunks_length : keccakF1600FastChunks.flatten.length = 2232 := by
  rw [List.length_flatten]; rfl

/-- Exact `StoreWorldEntryPre` for `noble_keccak_f1600`:
`%ctx` (arg 0) writable 1024 B, `%io` (arg 1) writable 2048 B. -/
def keccakF1600FastEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 1024), (1, 2048)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Read `n` bytes starting at `base + off` as `List Nat`. -/
def readBytesMem (mem : Mem) (base : BitVec 64) (off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (mem (base + BitVec.ofNat 64 off)).toNat :: readBytesMem mem base (off + 1) k

/-- Effective SHAKE256 output length: `ctx[864]` if non-zero, else default `32`. -/
def shake256FastEffOut (mem : Mem) (ctx : BitVec 64) : BitVec 64 :=
  let v := readU64 mem (ctx + 864#64)
  if v == 0#64 then 32#64 else v

/-! ### BitVec ↔ Nat Keccak Algebraic Bridges -/

private theorem bvRol64_zero (x : BitVec 64) : bvRol64 x 0 = x := by
  unfold bvRol64
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.getLsbD_rotateLeft, hk]

private theorem bvRol64_toNat_eq_rotl64 (x : BitVec 64) (sh : Nat) (h1 : 1 ≤ sh) (h2 : sh < 64) :
    (bvRol64 x sh).toNat = NoblePqcLmsSem.rotl64 x.toNat sh := by
  unfold bvRol64 NoblePqcLmsSem.rotl64 NoblePqcLmsSem.mask64
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt x.isLt]
  apply Nat.eq_of_testBit_eq; intro k
  have htb : ∀ (v : BitVec 64) (j : Nat), v.toNat.testBit j = v.getLsbD j := fun _ _ => rfl
  by_cases hk : k < 64
  · rw [htb, BitVec.getLsbD_rotateLeft]
    simp only [hk, decide_true, Bool.true_and, Nat.mod_eq_of_lt h2, Nat.testBit_or, Nat.testBit_mod_two_pow,
      show (18446744073709551616 : Nat) = 2 ^ 64 from rfl,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, htb]
    by_cases hlt : k < sh
    · have hsub1 : (64 - sh + k) % 64 = 64 - sh + k := Nat.mod_eq_of_lt (by omega)
      have hge : ¬(sh ≤ k) := by omega
      simp [hsub1, hge, show 64 - sh + k < 64 by omega, show k + (64 - sh) = 64 - sh + k by omega]
    · have hsub2 : (64 - sh + k) % 64 = k - sh := by
        have : 64 - sh + k = (k - sh) + 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hge : sh ≤ k := by omega
      have hzero : x.toNat.testBit (64 - sh + k) = false := by
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [htb] at hzero
      simp [hsub2, hge, hlt, hzero]
  · have hge64 : 64 ≤ k := by omega
    have hl : (BitVec.rotateLeft x sh).toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.rotateLeft x sh).isLt (Nat.pow_le_pow_right (by decide) hge64))
    have hr1 : ((x.toNat <<< sh) % 2 ^ 64).testBit k = false := by
      rw [Nat.testBit_mod_two_pow]; simp [show ¬(k < 64) by omega]
    have hr2 : (x.toNat >>> (64 - sh)).testBit k = false := by
      rw [Nat.testBit_shiftRight]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [show (18446744073709551616 : Nat) = 2 ^ 64 from rfl, Nat.testBit_or, hl, hr1, hr2, Bool.or_false]

private theorem andn_toNat_eq (a b : BitVec 64) :
    ((~~~ a) &&& b).toNat = NoblePqcLmsSem.not64 a.toNat &&& b.toNat := by
  unfold NoblePqcLmsSem.not64 NoblePqcLmsSem.mask64 NoblePqcLmsSem.allOnes64
  rw [Nat.mod_eq_of_lt a.isLt]
  apply Nat.eq_of_testBit_eq; intro k
  have htb : ∀ (v : BitVec 64) (j : Nat), v.toNat.testBit j = v.getLsbD j := fun _ _ => rfl
  by_cases hk : k < 64
  · rw [htb, BitVec.getLsbD_and, BitVec.getLsbD_not,
        Nat.testBit_and, Nat.testBit_xor, htb, htb]
    have hall : (18446744073709551615 : Nat).testBit k = true := by
      rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    simp [hk, hall]
  · have hge : 64 ≤ k := by omega
    have hl : ((~~~ a) &&& b).toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ((~~~ a) &&& b).isLt (Nat.pow_le_pow_right (by decide) hge))
    have hb : b.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge))
    simp [Nat.testBit_and, hl, hb]

private theorem keccakRC_lt64 (r : Nat) (hr : r < 24) : keccakRC r < 2 ^ 64 := by
  match r with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9  | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | _ + 24 => omega

/-- Address displacement helper: `(base + 128) + signExtend(8*lane - 128) = base + 8*lane` for `lane < 25`. -/
private def laneDisp (lane : Nat) : DispKind :=
  if lane == 16 then .zero else .disp8 (BitVec.ofNat 8 (8 * lane + 128))

private theorem add128_laneDisp (base : BitVec 64) (lane : Nat) (hl : lane < 25) :
    (base + 128#64) + (laneDisp lane).toBV64 = base + BitVec.ofNat 64 (8 * lane) := by
  rw [BitVec.add_assoc]; congr 1
  match lane with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => decide
  | _ + 25 => omega

/-- Exact `KeccakRC` table memory predicate at `rcBase` (`ctx + 400`). -/
def RcTableAt (m : Mem) (rcBase : BitVec 64) : Prop :=
  ∀ i : Nat, i < 24 → readU64 m (rcBase + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (keccakRC i)

private def rcLoadInst (rc : Nat) : FastKeccakInst :=
  if rc ≤ 0xffffffff then .superopt (.linked (.base (.movImm32Z .rax (BitVec.ofNat 32 rc))))
  else .superopt (.linked (.base (.movImm64 .rax (BitVec.ofNat 64 rc))))

private def rcInitTailInsts : Nat → List FastKeccakInst
  | 0 => []
  | k + 1 =>
    let idx := 23 - k
    rcLoadInst (keccakRC idx) ::
    .superopt (.storeMemDisp .u64 .r14 (laneDisp idx) .rax) ::
    rcInitTailInsts k

private def kRcInitInsts : List FastKeccakInst :=
  .superopt (.leaDisp .r14 .rdi (.disp32 (528#32))) :: rcInitTailInsts 24

private theorem keccak_match_op1RcInit :
    matchFastBlockAt keccakF1600FastChunks.flatten 130 kRcInitInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 130 kRcInitInsts rfl

private theorem keccak_match_spongeRcInit :
    matchFastBlockAt keccakF1600FastChunks.flatten 1609 kRcInitInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1609 kRcInitInsts rfl

private theorem rcLoadInst_val (r : Nat) (hr : r < 24) :
    ∀ (st : SuperoptState) (npc : Nat),
      stepFastKeccakInst (rcLoadInst (keccakRC r)) st npc =
        some { st with regs := updateReg st.regs .rax (BitVec.ofNat 64 (keccakRC r)),
                       pc := npc, steps := st.steps + 1 } := by
  intro st npc
  match r with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9  | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    rfl
  | _ + 24 => omega

private theorem kRcInit_sound
    (pc0 : Nat) (hm : matchFastBlockAt keccakF1600FastChunks.flatten pc0 kRcInitInsts = true)
    (st : SuperoptState) (ctx : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = pc0) (hrdi : st.regs .rdi = ctx) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten kRcInitInsts.length st = some st' ∧
      st'.halted = false ∧
      st'.pc = pc0 + 287 ∧
      RcTableAt st'.mem (ctx + 400#64) ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 192 → a ≠ ctx + BitVec.ofNat 64 (400 + k)) → st'.mem a = st.mem a) ∧
      st'.regs .rdi = ctx ∧
      st'.regs .rsp = st.regs .rsp ∧
      st'.ymms = st.ymms := by
  -- Step 1: `lea r14, [rdi + 528]` (7 bytes), then 24× (load + store) = 280 bytes -> +287 bytes!
  have h1 : ∀ (k : Nat) (hk : k ≤ 24) (stC : SuperoptState),
      stC.halted = false → stC.regs .r14 = ctx + 528#64 → stC.regs .rdi = ctx →
      (∀ i : Nat, i < 24 - k → readU64 stC.mem (ctx + 400#64 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (keccakRC i)) →
      (∀ a : BitVec 64, (∀ j : Nat, j < 8 * (24 - k) → a ≠ ctx + BitVec.ofNat 64 (400 + j)) → stC.mem a = st.mem a) →
      ∃ stF : SuperoptState,
        execFastBlock (rcInitTailInsts k) stC = some stF ∧
        stF.halted = false ∧
        stF.pc = stC.pc + (rcInitTailInsts k).foldl (fun acc i => acc + (encodeFastKeccakInst i).length) 0 ∧
        RcTableAt stF.mem (ctx + 400#64) ∧
        (∀ a : BitVec 64, (∀ j : Nat, j < 192 → a ≠ ctx + BitVec.ofNat 64 (400 + j)) → stF.mem a = st.mem a) ∧
        stF.regs .rdi = ctx ∧ stF.regs .rsp = stC.regs .rsp ∧ stF.ymms = stC.ymms := by
    intro k; induction k with
    | zero =>
      intro _ stC hnhC _ hrdiC hrcC houtC
      refine ⟨stC, rfl, hnhC, by simp [rcInitTailInsts], hrcC, houtC, hrdiC, rfl, rfl⟩
    | succ m ih =>
      intro hm24 stC hnhC hr14C hrdiC hrcC houtC
      let idx := 23 - m
      have hidx24 : idx < 24 := by omega
      let iLoad := rcLoadInst (keccakRC idx)
      let iStore := FastKeccakInst.superopt (.storeMemDisp .u64 .r14 (laneDisp idx) .rax)
      let pc1 := stC.pc + (encodeFastKeccakInst iLoad).length
      let pc2 := pc1 + (encodeFastKeccakInst iStore).length
      let st1 : SuperoptState := { stC with regs := updateReg stC.regs .rax (BitVec.ofNat 64 (keccakRC idx)), pc := pc1, steps := stC.steps + 1 }
      have haddr : ctx + 528#64 + (laneDisp idx).toBV64 = ctx + 400#64 + BitVec.ofNat 64 (8 * idx) := by
        have h528 : ctx + 528#64 = (ctx + 400#64) + 128#64 := by rw [bv64_add_ofNat_assoc]
        rw [h528, add128_laneDisp (ctx + 400#64) idx (by omega)]
      let st2 : SuperoptState :=
        { st1 with mem := writeU64 stC.mem (ctx + 400#64 + BitVec.ofNat 64 (8 * idx)) (BitVec.ofNat 64 (keccakRC idx)),
                   pc := pc2, steps := st1.steps + 1 }
      have hstep1 : stepFastKeccakInst iLoad stC pc1 = some st1 := rcLoadInst_val idx hidx24 stC pc1
      have hstep2 : stepFastKeccakInst iStore st1 pc2 = some st2 := by
        simp only [iStore, stepFastKeccakInst, stepSuperoptInst, MemWidth.toStoreWidth, writeStoreWidth,
          st1, st2, updateReg, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hr14C,
          show (Gpr.r14 == .rax) = false by decide, haddr]
      have hrc2 : ∀ i : Nat, i < 24 - m →
          readU64 st2.mem (ctx + 400#64 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (keccakRC i) := by
        intro i hi
        by_cases heq : i = idx
        · subst heq; dsimp only [st2]
          rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
        · dsimp only [st2]
          rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
              readMem64Le_congr (fun c hc => writeMem64Le_outside _ _ _ _ (fun j hj => by
                rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
                exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
              readMem64Le_eq_readU64]
          exact hrcC i (by omega)
      have hout2 : ∀ a : BitVec 64, (∀ j : Nat, j < 8 * (24 - m) → a ≠ ctx + BitVec.ofNat 64 (400 + j)) →
          st2.mem a = st.mem a := by
        intro a ha; dsimp only [st2]
        rw [writeU64_outside _ _ _ _ (fun c hc => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact ha (8 * idx + c) (by omega))]
        exact houtC a (fun j hj => ha j (by omega))
      rcases ih (by omega) st2 hnhC (by simp [st2, st1, updateReg, hr14C]) (by simp [st2, st1, updateReg, hrdiC]) hrc2 hout2 with
        ⟨stF, hblkF, hnhF, hpcF, hrcF, houtF, hrdiF, hrspF, hymmF⟩
      have hfold : ∀ (l : List FastKeccakInst) (acc : Nat),
          l.foldl (fun a x => a + (encodeFastKeccakInst x).length) acc =
          acc + l.foldl (fun a x => a + (encodeFastKeccakInst x).length) 0 := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ihL => intro acc; simp only [List.foldl_cons, Nat.zero_add]; rw [ihL, ihL (encodeFastKeccakInst x).length]; omega
      refine ⟨stF, ?_, hnhF, ?_, hrcF, houtF, hrdiF, by simpa [st2, st1, updateReg] using hrspF, hymmF⟩
      · unfold rcInitTailInsts
        refine execFastBlock_cons (st1 := st1) rfl hnhC hstep1 rfl ?_
        refine execFastBlock_cons (st1 := st2) rfl hnhC hstep2 rfl hblkF
      · dsimp only [st2, st1, pc2, pc1, iLoad, iStore, idx] at hpcF
        rw [hpcF]; dsimp only [rcInitTailInsts]
        simp only [List.foldl_cons, Nat.zero_add]
        have hstep := hfold (rcInitTailInsts m) ((encodeFastKeccakInst (rcLoadInst (keccakRC (23 - m)))).length +
          (encodeFastKeccakInst (FastKeccakInst.superopt (.storeMemDisp .u64 .r14 (laneDisp (23 - m)) .rax))).length)
        omega
  -- Combine `lea r14, [rdi + 528]` + `rcInitTailInsts 24`!
  let st0' : SuperoptState := { st with regs := updateReg st.regs .r14 (ctx + 528#64), pc := pc0 + 7, steps := st.steps + 1 }
  have hlenTail : (rcInitTailInsts 24).foldl (fun acc i => acc + (encodeFastKeccakInst i).length) 0 = 280 := rfl
  rcases h1 24 (by decide) st0' hnh (by simp [st0', updateReg]) (by simp [st0', updateReg, hrdi])
      (fun _ h => by omega) (fun _ _ => rfl) with
    ⟨stF, hblkF, hnhF, hpcF, hrcF, houtF, hrdiF, hrspF, hymmF⟩
  have hfullBlk : execFastBlock kRcInitInsts st = some stF := by
    unfold kRcInitInsts
    refine execFastBlock_cons (len := 7) rfl hnh ?_ (by dsimp [st0']; omega) hblkF
    simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, hpc,
      show BitVec.signExtend 64 (528#32) = 528#64 by decide, st0']
  refine ⟨stF, matchFastBlockAt_sound _ kRcInitInsts st stF (hpc ▸ hm) hfullBlk, hnhF, ?_, hrcF, houtF, hrdiF,
          by simpa [st0', updateReg] using hrspF, hymmF⟩
  rw [hpcF, hlenTail]

/-! ### Section 3.2: Shared Micro-Blocks (Callee-Saved Push/Pop+Ret, AVX2 200 B Copy & Zero) -/

private theorem execFastBlock_append (l1 l2 : List FastKeccakInst) (st : SuperoptState) :
    execFastBlock (l1 ++ l2) st = (execFastBlock l1 st).bind (execFastBlock l2) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execFastBlock]
    cases st.halted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h : stepFastKeccakInst i st (st.pc + (encodeFastKeccakInst i).length) with
      | none => rfl
      | some st1 =>
        dsimp only
        cases hpc : (st1.pc == st.pc + (encodeFastKeccakInst i).length)
        · rfl
        · exact ih st1
    · rfl

private theorem execFastBlock_append_some {l1 l2 : List FastKeccakInst} {st st1 st2 : SuperoptState}
    (h1 : execFastBlock l1 st = some st1) (h2 : execFastBlock l2 st1 = some st2) :
    execFastBlock (l1 ++ l2) st = some st2 := by
  rw [execFastBlock_append, h1]; exact h2

private theorem bv64_sub_eq_add_sub48 (rsp0 : BitVec 64) (off : Nat) (h : off ≤ 48) :
    rsp0 - BitVec.ofNat 64 (48 - off) = (rsp0 - 48#64) + BitVec.ofNat 64 off := by
  have : BitVec.ofNat 64 (48 - off) + BitVec.ofNat 64 off = 48#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : 48 - off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega
  calc rsp0 - BitVec.ofNat 64 (48 - off)
      = rsp0 - BitVec.ofNat 64 (48 - off) - BitVec.ofNat 64 off + BitVec.ofNat 64 off := by
          rw [BitVec.sub_add_cancel]
    _ = rsp0 - (BitVec.ofNat 64 (48 - off) + BitVec.ofNat 64 off) + BitVec.ofNat 64 off := by
          rw [BitVec.sub_sub]
    _ = (rsp0 - 48#64) + BitVec.ofNat 64 off := by rw [this]

private def kPushCalleeInsts : List FastKeccakInst :=
  [ .superopt (.linked (.base (.pushReg .rbx))),
    .superopt (.linked (.base (.pushReg .rbp))),
    .superopt (.linked (.base (.pushReg .r12))),
    .superopt (.linked (.base (.pushReg .r13))),
    .superopt (.linked (.base (.pushReg .r14))),
    .superopt (.linked (.base (.pushReg .r15))) ]

private theorem keccak_match_op1Push :
    matchFastBlockAt keccakF1600FastChunks.flatten 10 kPushCalleeInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 10 kPushCalleeInsts rfl

private theorem keccak_match_spongePush :
    matchFastBlockAt keccakF1600FastChunks.flatten 1499 kPushCalleeInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1499 kPushCalleeInsts rfl

private theorem kPushCallee_sound
    (pc0 : Nat) (hm : matchFastBlockAt keccakF1600FastChunks.flatten pc0 kPushCalleeInsts = true)
    (st : SuperoptState) (rsp0 : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = pc0) (hrsp : st.regs .rsp = rsp0) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 6 st = some st' ∧
      st'.halted = false ∧
      st'.pc = pc0 + 10 ∧
      st'.regs .rsp = rsp0 - 48#64 ∧
      (∀ r : Gpr, r ≠ .rsp → st'.regs r = st.regs r) ∧
      st'.ymms = st.ymms ∧
      readU64 st'.mem ((rsp0 - 48#64) + 40#64) = st.regs .rbx ∧
      readU64 st'.mem ((rsp0 - 48#64) + 32#64) = st.regs .rbp ∧
      readU64 st'.mem ((rsp0 - 48#64) + 24#64) = st.regs .r12 ∧
      readU64 st'.mem ((rsp0 - 48#64) + 16#64) = st.regs .r13 ∧
      readU64 st'.mem ((rsp0 - 48#64) +  8#64) = st.regs .r14 ∧
      readU64 st'.mem ((rsp0 - 48#64) +  0#64) = st.regs .r15 ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 48 → a ≠ (rsp0 - 48#64) + BitVec.ofNat 64 k) → st'.mem a = st.mem a) := by
  let b := rsp0 - 48#64
  have h40 : rsp0 - 8#64 = b + 40#64 := bv64_sub_eq_add_sub48 rsp0 40 (by decide)
  have h32 : b + 40#64 - 8#64 = b + 32#64 := by
    rw [← h40, BitVec.sub_sub, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]; exact bv64_sub_eq_add_sub48 rsp0 32 (by decide)
  have h24 : b + 32#64 - 8#64 = b + 24#64 := by
    rw [← bv64_sub_eq_add_sub48 rsp0 32 (by decide), BitVec.sub_sub, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]; exact bv64_sub_eq_add_sub48 rsp0 24 (by decide)
  have h16 : b + 24#64 - 8#64 = b + 16#64 := by
    rw [← bv64_sub_eq_add_sub48 rsp0 24 (by decide), BitVec.sub_sub, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl]; exact bv64_sub_eq_add_sub48 rsp0 16 (by decide)
  have h8 : b + 16#64 - 8#64 = b + 8#64 := by
    rw [← bv64_sub_eq_add_sub48 rsp0 16 (by decide), BitVec.sub_sub, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]; exact bv64_sub_eq_add_sub48 rsp0 8 (by decide)
  have h0 : b + 8#64 - 8#64 = b + 0#64 := by
    rw [BitVec.add_sub_cancel, BitVec.add_zero]
  let m1 := writeU64 st.mem (b + 40#64) (st.regs .rbx)
  let m2 := writeU64 m1 (b + 32#64) (st.regs .rbp)
  let m3 := writeU64 m2 (b + 24#64) (st.regs .r12)
  let m4 := writeU64 m3 (b + 16#64) (st.regs .r13)
  let m5 := writeU64 m4 (b +  8#64) (st.regs .r14)
  let m6 := writeU64 m5 (b +  0#64) (st.regs .r15)
  let rg1 := updateReg st.regs .rsp (b + 40#64)
  let rg2 := updateReg rg1 .rsp (b + 32#64)
  let rg3 := updateReg rg2 .rsp (b + 24#64)
  let rg4 := updateReg rg3 .rsp (b + 16#64)
  let rg5 := updateReg rg4 .rsp (b +  8#64)
  let rg6 := updateReg rg5 .rsp (b +  0#64)
  let st1 : SuperoptState := { st  with regs := rg1, mem := m1, pc := pc0 + 1,  steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := rg2, mem := m2, pc := pc0 + 2,  steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with regs := rg3, mem := m3, pc := pc0 + 4,  steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with regs := rg4, mem := m4, pc := pc0 + 6,  steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with regs := rg5, mem := m5, pc := pc0 + 8,  steps := st4.steps + 1 }
  let st6 : SuperoptState := { st5 with regs := rg6, mem := m6, pc := pc0 + 10, steps := st5.steps + 1 }
  have hblk : execFastBlock kPushCalleeInsts st = some st6 := by
    unfold kPushCalleeInsts
    refine execFastBlock_cons (st1 := st1) (len := 1) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrsp, h40, hpc, st1, rg1, m1, writeMem64Le_eq_writeU64]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := st2) (len := 1) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st1, st2, rg1, rg2, updateReg, h32, m2, writeMem64Le_eq_writeU64]) rfl ?_
    refine execFastBlock_cons (st1 := st3) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st2, st1, st3, rg2, rg1, rg3, updateReg, h24, m3, writeMem64Le_eq_writeU64]) rfl ?_
    refine execFastBlock_cons (st1 := st4) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st3, st2, st1, st4, rg3, rg2, rg1, rg4, updateReg, h16, m4, writeMem64Le_eq_writeU64]) rfl ?_
    refine execFastBlock_cons (st1 := st5) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st4, st3, st2, st1, st5, rg4, rg3, rg2, rg1, rg5, updateReg, h8, m5, writeMem64Le_eq_writeU64]) rfl ?_
    refine execFastBlock_cons (st1 := st6) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st5, st4, st3, st2, st1, st6, rg5, rg4, rg3, rg2, rg1, rg6, updateReg, h0, m6, writeMem64Le_eq_writeU64]) rfl rfl
  have hread_eq : ∀ (m : Mem) (addr v : BitVec 64), readU64 (writeU64 m addr v) addr = v := fun m a v => by
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
  have hread_ne : ∀ (m : Mem) (p q : Nat) (v : BitVec 64), p + 8 ≤ q ∨ q + 8 ≤ p → p < 48 → q < 48 →
      readU64 (writeU64 m (b + BitVec.ofNat 64 q) v) (b + BitVec.ofNat 64 p) = readU64 m (b + BitVec.ofNat 64 p) := fun m p q v hsep hp hq => by
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
        readMem64Le_congr (fun c hc => writeMem64Le_outside _ _ _ _ (fun j hj => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
        readMem64Le_eq_readU64]
  refine ⟨st6, matchFastBlockAt_sound _ kPushCalleeInsts st st6 (hpc ▸ hm) hblk, hnh, rfl,
    by simp [st6, rg6, updateReg, b, BitVec.add_zero],
    fun r hr => by simp [st6, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, beq_false_of_ne hr],
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [st6, m6, m5, m4, m3, m2, m1]
    rw [hread_ne _ 40 0 _ (by omega) (by decide) (by decide),
        hread_ne _ 40 8 _ (by omega) (by decide) (by decide),
        hread_ne _ 40 16 _ (by omega) (by decide) (by decide),
        hread_ne _ 40 24 _ (by omega) (by decide) (by decide),
        hread_ne _ 40 32 _ (by omega) (by decide) (by decide), hread_eq]
  · dsimp only [st6, m6, m5, m4, m3, m2]
    rw [hread_ne _ 32 0 _ (by omega) (by decide) (by decide),
        hread_ne _ 32 8 _ (by omega) (by decide) (by decide),
        hread_ne _ 32 16 _ (by omega) (by decide) (by decide),
        hread_ne _ 32 24 _ (by omega) (by decide) (by decide), hread_eq]
  · dsimp only [st6, m6, m5, m4, m3]
    rw [hread_ne _ 24 0 _ (by omega) (by decide) (by decide),
        hread_ne _ 24 8 _ (by omega) (by decide) (by decide),
        hread_ne _ 24 16 _ (by omega) (by decide) (by decide), hread_eq]
  · dsimp only [st6, m6, m5, m4]
    rw [hread_ne _ 16 0 _ (by omega) (by decide) (by decide),
        hread_ne _ 16 8 _ (by omega) (by decide) (by decide), hread_eq]
  · dsimp only [st6, m6, m5]
    rw [hread_ne _ 8 0 _ (by omega) (by decide) (by decide), hread_eq]
  · dsimp only [st6, m6]; exact hread_eq _ _ _
  · intro a ha; dsimp only [st6, m6, m5, m4, m3, m2, m1]
    rw [writeU64_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact ha k (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact ha (8 + k) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact ha (16 + k) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact ha (24 + k) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact ha (32 + k) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact ha (40 + k) (by omega))]

private def kPopCalleeRetInsts : List FastKeccakInst :=
  [ .superopt (.linked (.base (.popReg .r15))),
    .superopt (.linked (.base (.popReg .r14))),
    .superopt (.linked (.base (.popReg .r13))),
    .superopt (.linked (.base (.popReg .r12))),
    .superopt (.linked (.base (.popReg .rbp))),
    .superopt (.linked (.base (.popReg .rbx))),
    .superopt (.linked (.base .ret)) ]

private theorem keccak_match_op1PopRet :
    matchFastBlockAt keccakF1600FastChunks.flatten 1311 kPopCalleeRetInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1311 kPopCalleeRetInsts rfl

private theorem keccak_match_spongePopRet :
    matchFastBlockAt keccakF1600FastChunks.flatten 2205 kPopCalleeRetInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 2205 kPopCalleeRetInsts rfl

private theorem kPopCalleeRet_sound
    (pc0 : Nat) (hm : matchFastBlockAt keccakF1600FastChunks.flatten pc0 kPopCalleeRetInsts = true)
    (st : SuperoptState) (rsp0 : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = pc0) (hrsp : st.regs .rsp = rsp0 - 48#64) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 7 st = some st' ∧
      st'.halted = true ∧
      st'.regs .rax = st.regs .rax ∧
      st'.regs .rsp = rsp0 + 8#64 ∧
      st'.regs .r15 = readU64 st.mem ((rsp0 - 48#64) +  0#64) ∧
      st'.regs .r14 = readU64 st.mem ((rsp0 - 48#64) +  8#64) ∧
      st'.regs .r13 = readU64 st.mem ((rsp0 - 48#64) + 16#64) ∧
      st'.regs .r12 = readU64 st.mem ((rsp0 - 48#64) + 24#64) ∧
      st'.regs .rbp = readU64 st.mem ((rsp0 - 48#64) + 32#64) ∧
      st'.regs .rbx = readU64 st.mem ((rsp0 - 48#64) + 40#64) ∧
      st'.mem = st.mem ∧
      st'.ymms = st.ymms := by
  let b := rsp0 - 48#64
  have h48 : b + 48#64 = rsp0 := BitVec.sub_add_cancel rsp0 48#64
  let v15 := readU64 st.mem (b +  0#64)
  let v14 := readU64 st.mem (b +  8#64)
  let v13 := readU64 st.mem (b + 16#64)
  let v12 := readU64 st.mem (b + 24#64)
  let vbp := readU64 st.mem (b + 32#64)
  let vbx := readU64 st.mem (b + 40#64)
  let rg1 := updateReg (updateReg st.regs .r15 v15) .rsp (b + 8#64)
  let rg2 := updateReg (updateReg rg1 .r14 v14) .rsp (b + 16#64)
  let rg3 := updateReg (updateReg rg2 .r13 v13) .rsp (b + 24#64)
  let rg4 := updateReg (updateReg rg3 .r12 v12) .rsp (b + 32#64)
  let rg5 := updateReg (updateReg rg4 .rbp vbp) .rsp (b + 40#64)
  let rg6 := updateReg (updateReg rg5 .rbx vbx) .rsp rsp0
  let rg7 := updateReg rg6 .rsp (rsp0 + 8#64)
  let st1 : SuperoptState := { st  with regs := rg1, pc := pc0 + 2,  steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := rg2, pc := pc0 + 4,  steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with regs := rg3, pc := pc0 + 6,  steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with regs := rg4, pc := pc0 + 8,  steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with regs := rg5, pc := pc0 + 9,  steps := st4.steps + 1 }
  let st6 : SuperoptState := { st5 with regs := rg6, pc := pc0 + 10, steps := st5.steps + 1 }
  let st7 : SuperoptState := { st6 with regs := rg7, pc := pc0 + 11, halted := true, steps := st6.steps + 1 }
  have hblk : execFastBlock kPopCalleeRetInsts st = some st7 := by
    unfold kPopCalleeRetInsts
    refine execFastBlock_cons (st1 := st1) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrsp, hpc, st1, rg1, v15, b, BitVec.add_zero, readMem64Le_eq_readU64]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := st2) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st1, st2, rg1, rg2, updateReg, v14, bv64_add_ofNat_assoc, readMem64Le_eq_readU64]) rfl ?_
    refine execFastBlock_cons (st1 := st3) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st2, st1, st3, rg2, rg1, rg3, updateReg, v13, bv64_add_ofNat_assoc, readMem64Le_eq_readU64]) rfl ?_
    refine execFastBlock_cons (st1 := st4) (len := 2) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st3, st2, st1, st4, rg3, rg2, rg1, rg4, updateReg, v12, bv64_add_ofNat_assoc, readMem64Le_eq_readU64]) rfl ?_
    refine execFastBlock_cons (st1 := st5) (len := 1) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st4, st3, st2, st1, st5, rg4, rg3, rg2, rg1, rg5, updateReg, vbp, bv64_add_ofNat_assoc, readMem64Le_eq_readU64]) rfl ?_
    refine execFastBlock_cons (st1 := st6) (len := 1) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st5, st4, st3, st2, st1, st6, rg5, rg4, rg3, rg2, rg1, rg6, updateReg, vbx, bv64_add_ofNat_assoc, h48, readMem64Le_eq_readU64]) rfl ?_
    refine execFastBlock_cons (st1 := st7) (len := 1) rfl hnh
      (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st6, st7, rg6, rg7, updateReg]) rfl rfl
  refine ⟨st7, matchFastBlockAt_sound _ kPopCalleeRetInsts st st7 (hpc ▸ hm) hblk, rfl,
    by simp only [st7, rg7, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, show (Gpr.rax == .rsp) = false by decide,
        show (Gpr.rax == .rbx) = false by decide, show (Gpr.rax == .rbp) = false by decide,
        show (Gpr.rax == .r12) = false by decide, show (Gpr.rax == .r13) = false by decide,
        show (Gpr.rax == .r14) = false by decide, show (Gpr.rax == .r15) = false by decide, Bool.false_eq_true, ↓reduceIte],
    by simp only [st7, rg7, updateReg, beq_self_eq_true, ↓reduceIte],
    by simp only [st7, rg7, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, beq_self_eq_true,
        show (Gpr.r15 == .rsp) = false by decide, show (Gpr.r15 == .rbx) = false by decide,
        show (Gpr.r15 == .rbp) = false by decide, show (Gpr.r15 == .r12) = false by decide,
        show (Gpr.r15 == .r13) = false by decide, show (Gpr.r15 == .r14) = false by decide, Bool.false_eq_true, ↓reduceIte, v15, b],
    by simp only [st7, rg7, rg6, rg5, rg4, rg3, rg2, updateReg, beq_self_eq_true,
        show (Gpr.r14 == .rsp) = false by decide, show (Gpr.r14 == .rbx) = false by decide,
        show (Gpr.r14 == .rbp) = false by decide, show (Gpr.r14 == .r12) = false by decide,
        show (Gpr.r14 == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, v14, b],
    by simp only [st7, rg7, rg6, rg5, rg4, rg3, updateReg, beq_self_eq_true,
        show (Gpr.r13 == .rsp) = false by decide, show (Gpr.r13 == .rbx) = false by decide,
        show (Gpr.r13 == .rbp) = false by decide, show (Gpr.r13 == .r12) = false by decide, Bool.false_eq_true, ↓reduceIte, v13, b],
    by simp only [st7, rg7, rg6, rg5, rg4, updateReg, beq_self_eq_true,
        show (Gpr.r12 == .rsp) = false by decide, show (Gpr.r12 == .rbx) = false by decide,
        show (Gpr.r12 == .rbp) = false by decide, Bool.false_eq_true, ↓reduceIte, v12, b],
    by simp only [st7, rg7, rg6, rg5, updateReg, beq_self_eq_true,
        show (Gpr.rbp == .rsp) = false by decide, show (Gpr.rbp == .rbx) = false by decide, Bool.false_eq_true, ↓reduceIte, vbp, b],
    by simp only [st7, rg7, rg6, updateReg, beq_self_eq_true,
        show (Gpr.rbx == .rsp) = false by decide, Bool.false_eq_true, ↓reduceIte, vbx, b],
    rfl, rfl⟩

private def kAvx2Copy200Insts (dst src : Gpr) : List FastKeccakInst :=
  [ .superopt (.vmovdquLoad  .ymm0 src .zero),
    .superopt (.vmovdquStore dst .zero .ymm0),
    .superopt (.vmovdquLoad  .ymm0 src (.disp8 (32#8))),
    .superopt (.vmovdquStore dst (.disp8 (32#8)) .ymm0),
    .superopt (.vmovdquLoad  .ymm0 src (.disp8 (64#8))),
    .superopt (.vmovdquStore dst (.disp8 (64#8)) .ymm0),
    .superopt (.vmovdquLoad  .ymm0 src (.disp8 (96#8))),
    .superopt (.vmovdquStore dst (.disp8 (96#8)) .ymm0),
    .superopt (.vmovdquLoad  .ymm0 src (.disp32 (128#32))),
    .superopt (.vmovdquStore dst (.disp32 (128#32)) .ymm0),
    .superopt (.vmovdquLoad  .ymm0 src (.disp32 (160#32))),
    .superopt (.vmovdquStore dst (.disp32 (160#32)) .ymm0),
    .superopt (.loadMemDisp  .u64 .rax src (.disp32 (192#32))),
    .superopt (.storeMemDisp .u64 dst (.disp32 (192#32)) .rax),
    .superopt .vzeroupper ]

private theorem keccak_match_op1CopyIn :
    matchFastBlockAt keccakF1600FastChunks.flatten 43 (kAvx2Copy200Insts .rdi .rsi) = true :=
  matchFastChunks_to_block keccakF1600FastChunks 43 (kAvx2Copy200Insts .rdi .rsi) rfl

private theorem keccak_match_op1CopyOut :
    matchFastBlockAt keccakF1600FastChunks.flatten 1219 (kAvx2Copy200Insts .rsi .rdi) = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1219 (kAvx2Copy200Insts .rsi .rdi) rfl

private theorem readYmm256_getByte (m : Mem) (base : BitVec 64) (j : Nat) (hj : j < 32) :
    getByte (readYmm256 m base) j = (m (base + BitVec.ofNat 64 j)).toBitVec :=
  getByte_readYmm256 m base j hj

private theorem readYmm256_congr {m1 m2 : Mem} {base : BitVec 64}
    (h : ∀ j : Nat, j < 32 → m1 (base + BitVec.ofNat 64 j) = m2 (base + BitVec.ofNat 64 j)) :
    readYmm256 m1 base = readYmm256 m2 base := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hbyte : getByte (readYmm256 m1 base) (bit / 8) = getByte (readYmm256 m2 base) (bit / 8) := by
    rw [readYmm256_getByte _ _ _ (by omega), readYmm256_getByte _ _ _ (by omega), h (bit / 8) (by omega)]
  have hb := congrArg (fun v : BitVec 8 => v.getLsbD (bit % 8)) hbyte
  simp only [getByte, BitVec.getLsbD_extractLsb', show bit % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (bit / 8) + bit % 8 = bit by omega] at hb
  exact hb

private theorem kAvx2Copy200_sound
    (dst src : Gpr) (hds : (dst = .rdi ∧ src = .rsi) ∨ (dst = .rsi ∧ src = .rdi))
    (pc0 : Nat) (hm : matchFastBlockAt keccakF1600FastChunks.flatten pc0 (kAvx2Copy200Insts dst src) = true)
    (st : SuperoptState) (dstPtr srcPtr : BitVec 64)
    (hdisj : DisjointSpan dstPtr 200 srcPtr 200)
    (hnh : st.halted = false) (hpc : st.pc = pc0)
    (hdst : st.regs dst = dstPtr) (hsrc : st.regs src = srcPtr) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 15 st = some st' ∧
      st'.halted = false ∧
      st'.pc = pc0 + 87 ∧
      (∀ k : Nat, k < 200 → st'.mem (dstPtr + BitVec.ofNat 64 k) = st.mem (srcPtr + BitVec.ofNat 64 k)) ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ dstPtr + BitVec.ofNat 64 k) → st'.mem a = st.mem a) ∧
      (∀ r : Gpr, r ≠ .rax → st'.regs r = st.regs r) ∧
      (∃ y : YmmFile, st'.ymms = vzeroupperFile y) := by
  have hdne : dst ≠ .rax := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hsep : ∀ (off : Nat) (n : Nat) (j : Nat), off + n ≤ 200 → j < n →
      ∀ (offD : Nat) (c : Nat), offD + c < 200 →
      srcPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j ≠ dstPtr + BitVec.ofNat 64 offD + BitVec.ofNat 64 c := by
    intro off n j hon hj offD c hdc heq
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc] at heq
    exact hdisj (offD + c) (off + j) hdc (by omega) heq.symm
  let v0 := readYmm256 st.mem (srcPtr +   0#64)
  let m1 := writeYmm256 st.mem (dstPtr +   0#64) v0
  let v1 := readYmm256 st.mem (srcPtr +  32#64)
  let m2 := writeYmm256 m1     (dstPtr +  32#64) v1
  let v2 := readYmm256 st.mem (srcPtr +  64#64)
  let m3 := writeYmm256 m2     (dstPtr +  64#64) v2
  let v3 := readYmm256 st.mem (srcPtr +  96#64)
  let m4 := writeYmm256 m3     (dstPtr +  96#64) v3
  let v4 := readYmm256 st.mem (srcPtr + 128#64)
  let m5 := writeYmm256 m4     (dstPtr + 128#64) v4
  let v5 := readYmm256 st.mem (srcPtr + 160#64)
  let m6 := writeYmm256 m5     (dstPtr + 160#64) v5
  let u6 := readU64    st.mem (srcPtr + 192#64)
  let m7 := writeU64   m6     (dstPtr + 192#64) u6
  have hr1 : readYmm256 m1 (srcPtr + 32#64) = v1 := readYmm256_congr (fun j hj =>
    writeYmm256_outside _ _ _ _ (fun c hc => hsep 32 32 j (by decide) hj 0 c (by omega)))
  have hr2 : readYmm256 m2 (srcPtr + 64#64) = v2 := readYmm256_congr (fun j hj => by
    dsimp only [m2, m1]
    rw [writeYmm256_outside _ _ _ _ (fun c hc => hsep 64 32 j (by decide) hj 32 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 64 32 j (by decide) hj 0 c (by omega))])
  have hr3 : readYmm256 m3 (srcPtr + 96#64) = v3 := readYmm256_congr (fun j hj => by
    dsimp only [m3, m2, m1]
    rw [writeYmm256_outside _ _ _ _ (fun c hc => hsep 96 32 j (by decide) hj 64 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 96 32 j (by decide) hj 32 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 96 32 j (by decide) hj 0 c (by omega))])
  have hr4 : readYmm256 m4 (srcPtr + 128#64) = v4 := readYmm256_congr (fun j hj => by
    dsimp only [m4, m3, m2, m1]
    rw [writeYmm256_outside _ _ _ _ (fun c hc => hsep 128 32 j (by decide) hj 96 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 128 32 j (by decide) hj 64 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 128 32 j (by decide) hj 32 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 128 32 j (by decide) hj 0 c (by omega))])
  have hr5 : readYmm256 m5 (srcPtr + 160#64) = v5 := readYmm256_congr (fun j hj => by
    dsimp only [m5, m4, m3, m2, m1]
    rw [writeYmm256_outside _ _ _ _ (fun c hc => hsep 160 32 j (by decide) hj 128 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 160 32 j (by decide) hj 96 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 160 32 j (by decide) hj 64 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 160 32 j (by decide) hj 32 c (by omega)),
        writeYmm256_outside _ _ _ _ (fun c hc => hsep 160 32 j (by decide) hj 0 c (by omega))])
  have hr6 : readU64 m6 (srcPtr + 192#64) = u6 := by
    dsimp only [u6]
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by
      dsimp only [m6, m5, m4, m3, m2, m1]
      rw [writeYmm256_outside _ _ _ _ (fun c hc => hsep 192 8 j (by decide) hj 160 c (by omega)),
          writeYmm256_outside _ _ _ _ (fun c hc => hsep 192 8 j (by decide) hj 128 c (by omega)),
          writeYmm256_outside _ _ _ _ (fun c hc => hsep 192 8 j (by decide) hj 96 c (by omega)),
          writeYmm256_outside _ _ _ _ (fun c hc => hsep 192 8 j (by decide) hj 64 c (by omega)),
          writeYmm256_outside _ _ _ _ (fun c hc => hsep 192 8 j (by decide) hj 32 c (by omega)),
          writeYmm256_outside _ _ _ _ (fun c hc => hsep 192 8 j (by decide) hj 0 c (by omega))])
  let y1 := updateYmm st.ymms .ymm0 v0
  let y2 := updateYmm y1 .ymm0 v1
  let y3 := updateYmm y2 .ymm0 v2
  let y4 := updateYmm y3 .ymm0 v3
  let y5 := updateYmm y4 .ymm0 v4
  let y6 := updateYmm y5 .ymm0 v5
  let rg13 := updateReg st.regs .rax u6
  let st1  : SuperoptState := { st   with ymms := y1, pc := pc0 +  4, steps := st.steps   + 1 }
  let st2  : SuperoptState := { st1  with mem  := m1, pc := pc0 +  8, steps := st1.steps  + 1 }
  let st3  : SuperoptState := { st2  with ymms := y2, pc := pc0 + 13, steps := st2.steps  + 1 }
  let st4  : SuperoptState := { st3  with mem  := m2, pc := pc0 + 18, steps := st3.steps  + 1 }
  let st5  : SuperoptState := { st4  with ymms := y3, pc := pc0 + 23, steps := st4.steps  + 1 }
  let st6  : SuperoptState := { st5  with mem  := m3, pc := pc0 + 28, steps := st5.steps  + 1 }
  let st7  : SuperoptState := { st6  with ymms := y4, pc := pc0 + 33, steps := st6.steps  + 1 }
  let st8  : SuperoptState := { st7  with mem  := m4, pc := pc0 + 38, steps := st7.steps  + 1 }
  let st9  : SuperoptState := { st8  with ymms := y5, pc := pc0 + 46, steps := st8.steps  + 1 }
  let st10 : SuperoptState := { st9  with mem  := m5, pc := pc0 + 54, steps := st9.steps  + 1 }
  let st11 : SuperoptState := { st10 with ymms := y6, pc := pc0 + 62, steps := st10.steps + 1 }
  let st12 : SuperoptState := { st11 with mem  := m6, pc := pc0 + 70, steps := st11.steps + 1 }
  let st13 : SuperoptState := { st12 with regs := rg13, pc := pc0 + 77, steps := st12.steps + 1 }
  let st14 : SuperoptState := { st13 with mem  := m7, pc := pc0 + 84, steps := st13.steps + 1 }
  let st15 : SuperoptState := { st14 with ymms := vzeroupperFile y6, pc := pc0 + 87, steps := st14.steps + 1 }
  have hL0 : (encodeFastKeccakInst (.superopt (.vmovdquLoad  .ymm0 src .zero))).length = 4 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS0 : (encodeFastKeccakInst (.superopt (.vmovdquStore dst .zero .ymm0))).length = 4 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hL1 : (encodeFastKeccakInst (.superopt (.vmovdquLoad  .ymm0 src (.disp8 (32#8))))).length = 5 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS1 : (encodeFastKeccakInst (.superopt (.vmovdquStore dst (.disp8 (32#8)) .ymm0))).length = 5 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hL2 : (encodeFastKeccakInst (.superopt (.vmovdquLoad  .ymm0 src (.disp8 (64#8))))).length = 5 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS2 : (encodeFastKeccakInst (.superopt (.vmovdquStore dst (.disp8 (64#8)) .ymm0))).length = 5 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hL3 : (encodeFastKeccakInst (.superopt (.vmovdquLoad  .ymm0 src (.disp8 (96#8))))).length = 5 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS3 : (encodeFastKeccakInst (.superopt (.vmovdquStore dst (.disp8 (96#8)) .ymm0))).length = 5 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hL4 : (encodeFastKeccakInst (.superopt (.vmovdquLoad  .ymm0 src (.disp32 (128#32))))).length = 8 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS4 : (encodeFastKeccakInst (.superopt (.vmovdquStore dst (.disp32 (128#32)) .ymm0))).length = 8 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hL5 : (encodeFastKeccakInst (.superopt (.vmovdquLoad  .ymm0 src (.disp32 (160#32))))).length = 8 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS5 : (encodeFastKeccakInst (.superopt (.vmovdquStore dst (.disp32 (160#32)) .ymm0))).length = 8 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hL6 : (encodeFastKeccakInst (.superopt (.loadMemDisp  .u64 .rax src (.disp32 (192#32))))).length = 7 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hS6 : (encodeFastKeccakInst (.superopt (.storeMemDisp .u64 dst (.disp32 (192#32)) .rax))).length = 7 := by rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h32  : BitVec.signExtend 64 (32#8)   = 32#64  := rfl
  have h64  : BitVec.signExtend 64 (64#8)   = 64#64  := rfl
  have h96  : BitVec.signExtend 64 (96#8)   = 96#64  := rfl
  have h128 : BitVec.signExtend 64 (128#32) = 128#64 := rfl
  have h160 : BitVec.signExtend 64 (160#32) = 160#64 := rfl
  have h192 : BitVec.signExtend 64 (192#32) = 192#64 := rfl
  have hblk : execFastBlock (kAvx2Copy200Insts dst src) st = some st15 := by
    unfold kAvx2Copy200Insts
    refine execFastBlock_cons (st1 := st1)  hL0 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hsrc, hpc, st1, y1, v0, BitVec.add_zero]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := st2)  hS0 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hdst, st1, st2, y1, updateYmm, m1, BitVec.add_zero]) rfl ?_
    refine execFastBlock_cons (st1 := st3)  hL1 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hsrc, h32, hr1, st2, st1, st3, y2]) rfl ?_
    refine execFastBlock_cons (st1 := st4)  hS1 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hdst, h32, st3, st2, st1, st4, y2, updateYmm, m2]) rfl ?_
    refine execFastBlock_cons (st1 := st5)  hL2 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hsrc, h64, hr2, st4, st3, st2, st1, st5, y3]) rfl ?_
    refine execFastBlock_cons (st1 := st6)  hS2 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hdst, h64, st5, st4, st3, st2, st1, st6, y3, updateYmm, m3]) rfl ?_
    refine execFastBlock_cons (st1 := st7)  hL3 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hsrc, h96, hr3, st6, st5, st4, st3, st2, st1, st7, y4]) rfl ?_
    refine execFastBlock_cons (st1 := st8)  hS3 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hdst, h96, st7, st6, st5, st4, st3, st2, st1, st8, y4, updateYmm, m4]) rfl ?_
    refine execFastBlock_cons (st1 := st9)  hL4 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hsrc, h128, hr4, st8, st7, st6, st5, st4, st3, st2, st1, st9, y5]) rfl ?_
    refine execFastBlock_cons (st1 := st10) hS4 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hdst, h128, st9, st8, st7, st6, st5, st4, st3, st2, st1, st10, y5, updateYmm, m5]) rfl ?_
    refine execFastBlock_cons (st1 := st11) hL5 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hsrc, h160, hr5, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, st11, y6]) rfl ?_
    refine execFastBlock_cons (st1 := st12) hS5 hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hdst, h160, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, st12, y6, updateYmm, m6]) rfl ?_
    refine execFastBlock_cons (st1 := st13) hL6 hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, hsrc, h192, hr6, st13, rg13]) rfl ?_
    refine execFastBlock_cons (st1 := st14) hS6 hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, rg13, updateReg, beq_self_eq_true, beq_false_of_ne hdne, Bool.false_eq_true, ↓reduceIte, hdst, h192, st14, m7]) rfl ?_
    refine execFastBlock_cons (st1 := st15) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, st15]) rfl rfl
  refine ⟨st15, matchFastBlockAt_sound _ (kAvx2Copy200Insts dst src) st st15 (hpc ▸ hm) hblk, hnh, rfl,
    ?_, ?_, fun r hr => by simp [st15, st14, st13, rg13, updateReg, beq_false_of_ne hr], ⟨y6, rfl⟩⟩
  · intro k hk; dsimp only [st15, st14, m7, m6, m5, m4, m3, m2, m1]
    by_cases h192k : 192 ≤ k
    · have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 192#64 + BitVec.ofNat 64 (k - 192) := by
        rw [bv64_add_ofNat_assoc, show 192 + (k - 192) = k by omega]
      have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 192#64 + BitVec.ofNat 64 (k - 192) := by
        rw [bv64_add_ofNat_assoc, show 192 + (k - 192) = k by omega]
      rw [ha, writeU64_byte_at _ _ _ (k - 192) (by omega), readU64_extractByte _ _ (k - 192) (by omega), haS]; rfl
    · rw [writeU64_outside _ (dstPtr + 192#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
      by_cases h160k : 160 ≤ k
      · have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 160#64 + BitVec.ofNat 64 (k - 160) := by
          rw [bv64_add_ofNat_assoc, show 160 + (k - 160) = k by omega]
        have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 160#64 + BitVec.ofNat 64 (k - 160) := by
          rw [bv64_add_ofNat_assoc, show 160 + (k - 160) = k by omega]
        rw [ha, writeYmm256_readByte _ (dstPtr + 160#64) _ (k - 160) (by omega), readYmm256_getByte _ _ _ (by omega), haS]
      · rw [writeYmm256_outside _ (dstPtr + 160#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
        by_cases h128k : 128 ≤ k
        · have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 128#64 + BitVec.ofNat 64 (k - 128) := by
            rw [bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
          have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 128#64 + BitVec.ofNat 64 (k - 128) := by
            rw [bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
          rw [ha, writeYmm256_readByte _ (dstPtr + 128#64) _ (k - 128) (by omega), readYmm256_getByte _ _ _ (by omega), haS]
        · rw [writeYmm256_outside _ (dstPtr + 128#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
          by_cases h96k : 96 ≤ k
          · have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 96#64 + BitVec.ofNat 64 (k - 96) := by
              rw [bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
            have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 96#64 + BitVec.ofNat 64 (k - 96) := by
              rw [bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
            rw [ha, writeYmm256_readByte _ (dstPtr + 96#64) _ (k - 96) (by omega), readYmm256_getByte _ _ _ (by omega), haS]
          · rw [writeYmm256_outside _ (dstPtr + 96#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
            by_cases h64k : 64 ≤ k
            · have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 64#64 + BitVec.ofNat 64 (k - 64) := by
                rw [bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
              have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 64#64 + BitVec.ofNat 64 (k - 64) := by
                rw [bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
              rw [ha, writeYmm256_readByte _ (dstPtr + 64#64) _ (k - 64) (by omega), readYmm256_getByte _ _ _ (by omega), haS]
            · rw [writeYmm256_outside _ (dstPtr + 64#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
              by_cases h32k : 32 ≤ k
              · have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 32#64 + BitVec.ofNat 64 (k - 32) := by
                  rw [bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
                have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 32#64 + BitVec.ofNat 64 (k - 32) := by
                  rw [bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
                rw [ha, writeYmm256_readByte _ (dstPtr + 32#64) _ (k - 32) (by omega), readYmm256_getByte _ _ _ (by omega), haS]
              · rw [writeYmm256_outside _ (dstPtr + 32#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
                have ha : dstPtr + BitVec.ofNat 64 k = dstPtr + 0#64 + BitVec.ofNat 64 k := by simp [BitVec.add_zero]
                have haS : srcPtr + BitVec.ofNat 64 k = srcPtr + 0#64 + BitVec.ofNat 64 k := by simp [BitVec.add_zero]
                rw [ha, writeYmm256_readByte _ (dstPtr + 0#64) _ k (by omega), readYmm256_getByte _ _ _ (by omega), haS]
  · intro a ha; dsimp only [st15, st14, m7, m6, m5, m4, m3, m2, m1]
    rw [writeU64_outside _ (dstPtr + 192#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha (192 + j) (by omega)),
        writeYmm256_outside _ (dstPtr + 160#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha (160 + j) (by omega)),
        writeYmm256_outside _ (dstPtr + 128#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha (128 + j) (by omega)),
        writeYmm256_outside _ (dstPtr +  96#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha ( 96 + j) (by omega)),
        writeYmm256_outside _ (dstPtr +  64#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha ( 64 + j) (by omega)),
        writeYmm256_outside _ (dstPtr +  32#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha ( 32 + j) (by omega)),
        writeYmm256_outside _ (dstPtr +   0#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact ha j (by omega))]

private def kAvx2Zero200Insts : List FastKeccakInst :=
  [ .superopt (.vpxor .ymm0 .ymm0 .ymm0),
    .superopt (.vmovdquStore .rdi .zero .ymm0),
    .superopt (.vmovdquStore .rdi (.disp8 (32#8)) .ymm0),
    .superopt (.vmovdquStore .rdi (.disp8 (64#8)) .ymm0),
    .superopt (.vmovdquStore .rdi (.disp8 (96#8)) .ymm0),
    .superopt (.vmovdquStore .rdi (.disp32 (128#32)) .ymm0),
    .superopt (.vmovdquStore .rdi (.disp32 (160#32)) .ymm0),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (192#32)) .rax),
    .superopt .vzeroupper ]

private theorem keccak_match_spongeZero200 :
    matchFastBlockAt keccakF1600FastChunks.flatten 1560 kAvx2Zero200Insts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1560 kAvx2Zero200Insts rfl

private theorem kAvx2Zero200_sound (st : SuperoptState) (ctx : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 1560)
    (hrdi : st.regs .rdi = ctx) (hrax : st.regs .rax = 0#64) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 9 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 1609 ∧
      (∀ k : Nat, k < 200 → st'.mem (ctx + BitVec.ofNat 64 k) = 0) ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ ctx + BitVec.ofNat 64 k) → st'.mem a = st.mem a) ∧
      st'.regs = st.regs ∧
      (∃ y : YmmFile, st'.ymms = vzeroupperFile y) := by
  let y1 := updateYmm st.ymms .ymm0 (0#256)
  have hxor0 : vpxorVal (st.ymms .ymm0) (st.ymms .ymm0) = 0#256 := BitVec.xor_self
  let m1 := writeYmm256 st.mem (ctx +   0#64) 0#256
  let m2 := writeYmm256 m1     (ctx +  32#64) 0#256
  let m3 := writeYmm256 m2     (ctx +  64#64) 0#256
  let m4 := writeYmm256 m3     (ctx +  96#64) 0#256
  let m5 := writeYmm256 m4     (ctx + 128#64) 0#256
  let m6 := writeYmm256 m5     (ctx + 160#64) 0#256
  let m7 := writeU64    m6     (ctx + 192#64) 0#64
  let st1 : SuperoptState := { st  with ymms := y1, pc := 1564, steps := st.steps  + 1 }
  let st2 : SuperoptState := { st1 with mem  := m1, pc := 1568, steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with mem  := m2, pc := 1573, steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with mem  := m3, pc := 1578, steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with mem  := m4, pc := 1583, steps := st4.steps + 1 }
  let st6 : SuperoptState := { st5 with mem  := m5, pc := 1591, steps := st5.steps + 1 }
  let st7 : SuperoptState := { st6 with mem  := m6, pc := 1599, steps := st6.steps + 1 }
  let st8 : SuperoptState := { st7 with mem  := m7, pc := 1606, steps := st7.steps + 1 }
  let st9 : SuperoptState := { st8 with ymms := vzeroupperFile y1, pc := 1609, steps := st8.steps + 1 }
  have h32  : BitVec.signExtend 64 (32#8)   = 32#64  := rfl
  have h64  : BitVec.signExtend 64 (64#8)   = 64#64  := rfl
  have h96  : BitVec.signExtend 64 (96#8)   = 96#64  := rfl
  have h128 : BitVec.signExtend 64 (128#32) = 128#64 := rfl
  have h160 : BitVec.signExtend 64 (160#32) = 160#64 := rfl
  have h192 : BitVec.signExtend 64 (192#32) = 192#64 := rfl
  have hblk : execFastBlock kAvx2Zero200Insts st = some st9 := by
    unfold kAvx2Zero200Insts
    refine execFastBlock_cons (st1 := st1) (len := 4) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, hxor0, hpc, st1, y1]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := st2) (len := 4) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, st1, st2, y1, updateYmm, m1, BitVec.add_zero]) rfl ?_
    refine execFastBlock_cons (st1 := st3) (len := 5) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h32, st2, st1, st3, y1, updateYmm, m2]) rfl ?_
    refine execFastBlock_cons (st1 := st4) (len := 5) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h64, st3, st2, st1, st4, y1, updateYmm, m3]) rfl ?_
    refine execFastBlock_cons (st1 := st5) (len := 5) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h96, st4, st3, st2, st1, st5, y1, updateYmm, m4]) rfl ?_
    refine execFastBlock_cons (st1 := st6) (len := 8) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h128, st5, st4, st3, st2, st1, st6, y1, updateYmm, m5]) rfl ?_
    refine execFastBlock_cons (st1 := st7) (len := 8) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h160, st6, st5, st4, st3, st2, st1, st7, y1, updateYmm, m6]) rfl ?_
    refine execFastBlock_cons (st1 := st8) (len := 7) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, hrdi, hrax, h192, st7, st6, st5, st4, st3, st2, st1, st8, m7]) rfl ?_
    refine execFastBlock_cons (st1 := st9) (len := 3) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, st8, st7, st6, st5, st4, st3, st2, st1, st9]) rfl rfl
  have hgb0 : ∀ j : Nat, UInt8.ofBitVec (getByte 0#256 j) = 0 := fun j => by
    simp [getByte]
  have hex0 : ∀ j : Nat, UInt8.ofBitVec ((0#64 : BitVec 64).extractLsb' (8 * j) 8) = 0 := fun j => by
    simp
  refine ⟨st9, matchFastBlockAt_sound _ kAvx2Zero200Insts st st9 (hpc ▸ keccak_match_spongeZero200) hblk,
    hnh, rfl, ?_, ?_, rfl, ⟨y1, rfl⟩⟩
  · intro k hk; dsimp only [st9, st8, m7, m6, m5, m4, m3, m2, m1]
    by_cases h192k : 192 ≤ k
    · have ha : ctx + BitVec.ofNat 64 k = ctx + 192#64 + BitVec.ofNat 64 (k - 192) := by
        rw [bv64_add_ofNat_assoc, show 192 + (k - 192) = k by omega]
      rw [ha, writeU64_byte_at _ _ _ (k - 192) (by omega), hex0]
    · rw [writeU64_outside _ (ctx + 192#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
      by_cases h160k : 160 ≤ k
      · have ha : ctx + BitVec.ofNat 64 k = ctx + 160#64 + BitVec.ofNat 64 (k - 160) := by
          rw [bv64_add_ofNat_assoc, show 160 + (k - 160) = k by omega]
        rw [ha, writeYmm256_readByte _ (ctx + 160#64) _ (k - 160) (by omega), hgb0]
      · rw [writeYmm256_outside _ (ctx + 160#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
        by_cases h128k : 128 ≤ k
        · have ha : ctx + BitVec.ofNat 64 k = ctx + 128#64 + BitVec.ofNat 64 (k - 128) := by
            rw [bv64_add_ofNat_assoc, show 128 + (k - 128) = k by omega]
          rw [ha, writeYmm256_readByte _ (ctx + 128#64) _ (k - 128) (by omega), hgb0]
        · rw [writeYmm256_outside _ (ctx + 128#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
          by_cases h96k : 96 ≤ k
          · have ha : ctx + BitVec.ofNat 64 k = ctx + 96#64 + BitVec.ofNat 64 (k - 96) := by
              rw [bv64_add_ofNat_assoc, show 96 + (k - 96) = k by omega]
            rw [ha, writeYmm256_readByte _ (ctx + 96#64) _ (k - 96) (by omega), hgb0]
          · rw [writeYmm256_outside _ (ctx + 96#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
            by_cases h64k : 64 ≤ k
            · have ha : ctx + BitVec.ofNat 64 k = ctx + 64#64 + BitVec.ofNat 64 (k - 64) := by
                rw [bv64_add_ofNat_assoc, show 64 + (k - 64) = k by omega]
              rw [ha, writeYmm256_readByte _ (ctx + 64#64) _ (k - 64) (by omega), hgb0]
            · rw [writeYmm256_outside _ (ctx + 64#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
              by_cases h32k : 32 ≤ k
              · have ha : ctx + BitVec.ofNat 64 k = ctx + 32#64 + BitVec.ofNat 64 (k - 32) := by
                  rw [bv64_add_ofNat_assoc, show 32 + (k - 32) = k by omega]
                rw [ha, writeYmm256_readByte _ (ctx + 32#64) _ (k - 32) (by omega), hgb0]
              · rw [writeYmm256_outside _ (ctx + 32#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
                have ha : ctx + BitVec.ofNat 64 k = ctx + 0#64 + BitVec.ofNat 64 k := by simp [BitVec.add_zero]
                rw [ha, writeYmm256_readByte _ (ctx + 0#64) _ k (by omega), hgb0]
  · intro a ha; dsimp only [st9, st8, m7, m6, m5, m4, m3, m2, m1]
    rw [writeU64_outside _ (ctx + 192#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha (192 + j) (by omega)),
        writeYmm256_outside _ (ctx + 160#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha (160 + j) (by omega)),
        writeYmm256_outside _ (ctx + 128#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha (128 + j) (by omega)),
        writeYmm256_outside _ (ctx +  96#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha ( 96 + j) (by omega)),
        writeYmm256_outside _ (ctx +  64#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha ( 64 + j) (by omega)),
        writeYmm256_outside _ (ctx +  32#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha ( 32 + j) (by omega)),
        writeYmm256_outside _ (ctx +   0#64) _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, Nat.zero_add]; exact ha j (by omega))]

/-! ### Section 3.3: Fused 24-Round Keccak-f[1600] Permutation Engine (`pc 417 -> 1185`) -/

private def kThetaColInsts (dst : Gpr) (x : Nat) : List FastKeccakInst :=
  [ .superopt (.loadMemDisp .u64 dst .rdi (laneDisp x)),
    .xorMemDisp dst .rdi (laneDisp (x + 5)),
    .xorMemDisp dst .rdi (laneDisp (x + 10)),
    .xorMemDisp dst .rdi (laneDisp (x + 15)),
    .xorMemDisp dst .rdi (laneDisp (x + 20)) ]

private def kThetaCInsts : List FastKeccakInst :=
  kThetaColInsts .r8 0 ++ kThetaColInsts .r9 1 ++ kThetaColInsts .r10 2 ++
  kThetaColInsts .r11 3 ++ kThetaColInsts .r12 4

private theorem keccak_match_thetaC :
    matchFastBlockAt keccakF1600FastChunks.flatten 444 kThetaCInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 444 kThetaCInsts rfl

private theorem kThetaCol_exec (dst : Gpr) (x : Nat) (hx : x < 5) (hdne : dst ≠ .rdi)
    (st : SuperoptState) (srcBase : BitVec 64)
    (hnh : st.halted = false) (hrdi : st.regs .rdi = srcBase + 128#64) :
    let v :=
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * x)) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 5))) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 10))) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 15))) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 20)))
    ∃ st' : SuperoptState,
      execFastBlock (kThetaColInsts dst x) st = some st' ∧
      st'.halted = false ∧
      st'.pc = st.pc + (kThetaColInsts dst x).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 ∧
      st'.regs dst = v ∧
      (∀ r : Gpr, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.ymms = st.ymms := by
  intro v
  let i0 := FastKeccakInst.superopt (.loadMemDisp .u64 dst .rdi (laneDisp x))
  let i1 := FastKeccakInst.xorMemDisp dst .rdi (laneDisp (x + 5))
  let i2 := FastKeccakInst.xorMemDisp dst .rdi (laneDisp (x + 10))
  let i3 := FastKeccakInst.xorMemDisp dst .rdi (laneDisp (x + 15))
  let i4 := FastKeccakInst.xorMemDisp dst .rdi (laneDisp (x + 20))
  let l0 := (encodeFastKeccakInst i0).length
  let l1 := (encodeFastKeccakInst i1).length
  let l2 := (encodeFastKeccakInst i2).length
  let l3 := (encodeFastKeccakInst i3).length
  let l4 := (encodeFastKeccakInst i4).length
  let a0 := readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * x))
  let a1 := a0 ^^^ readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 5)))
  let a2 := a1 ^^^ readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 10)))
  let a3 := a2 ^^^ readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 15)))
  let a4 := a3 ^^^ readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 20)))
  let st1 : SuperoptState := { st  with regs := updateReg st.regs dst a0,  pc := st.pc + l0, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := updateReg st1.regs dst a1, flags := flagsOfTest a1, pc := st.pc + l0 + l1, steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with regs := updateReg st2.regs dst a2, flags := flagsOfTest a2, pc := st.pc + l0 + l1 + l2, steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with regs := updateReg st3.regs dst a3, flags := flagsOfTest a3, pc := st.pc + l0 + l1 + l2 + l3, steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with regs := updateReg st4.regs dst a4, flags := flagsOfTest a4, pc := st.pc + l0 + l1 + l2 + l3 + l4, steps := st4.steps + 1 }
  have hne : (Gpr.rdi == dst) = false := beq_false_of_ne hdne.symm
  have hd0 := add128_laneDisp srcBase x (by omega)
  have hd1 := add128_laneDisp srcBase (x + 5) (by omega)
  have hd2 := add128_laneDisp srcBase (x + 10) (by omega)
  have hd3 := add128_laneDisp srcBase (x + 15) (by omega)
  have hd4 := add128_laneDisp srcBase (x + 20) (by omega)
  have hblk : execFastBlock (kThetaColInsts dst x) st = some st5 := by
    unfold kThetaColInsts
    refine execFastBlock_cons (st1 := st1) (len := l0) rfl hnh
      (by simp only [stepFastKeccakInst, stepSuperoptInst, MemWidth.toLoadWidth, readLoadWidth, hrdi, hd0, st1, a0]) rfl ?_
    refine execFastBlock_cons (st1 := st2) (len := l1) rfl hnh
      (by simp only [stepFastKeccakInst, st1, st2, updateReg, beq_self_eq_true, hne, Bool.false_eq_true, ↓reduceIte, hrdi, hd1, a1]) rfl ?_
    refine execFastBlock_cons (st1 := st3) (len := l2) rfl hnh
      (by simp only [stepFastKeccakInst, st2, st1, st3, updateReg, beq_self_eq_true, hne, Bool.false_eq_true, ↓reduceIte, hrdi, hd2, a2]) rfl ?_
    refine execFastBlock_cons (st1 := st4) (len := l3) rfl hnh
      (by simp only [stepFastKeccakInst, st3, st2, st1, st4, updateReg, beq_self_eq_true, hne, Bool.false_eq_true, ↓reduceIte, hrdi, hd3, a3]) rfl ?_
    refine execFastBlock_cons (st1 := st5) (len := l4) rfl hnh
      (by simp only [stepFastKeccakInst, st4, st3, st2, st1, st5, updateReg, beq_self_eq_true, hne, Bool.false_eq_true, ↓reduceIte, hrdi, hd4, a4]) rfl rfl
  refine ⟨st5, hblk, hnh, ?_, by simp only [st5, updateReg, beq_self_eq_true, ↓reduceIte, a4, a3, a2, a1, a0, v],
    fun r hr => by simp only [st5, st4, st3, st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
  dsimp only [st5, kThetaColInsts, l0, l1, l2, l3, l4, i0, i1, i2, i3, i4]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]; omega

private theorem kThetaC_sound (st : SuperoptState) (srcBase : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 444) (hrdi : st.regs .rdi = srcBase + 128#64) :
    let col (x : Nat) : BitVec 64 :=
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * x)) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 5))) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 10))) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 15))) ^^^
      readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * (x + 20)))
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 25 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 543 ∧
      st'.regs .r8  = col 0 ∧ st'.regs .r9  = col 1 ∧ st'.regs .r10 = col 2 ∧
      st'.regs .r11 = col 3 ∧ st'.regs .r12 = col 4 ∧
      (∀ r : Gpr, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  intro col
  rcases kThetaCol_exec .r8  0 (by decide) (by decide) st  srcBase hnh hrdi with ⟨s1, hb1, hnh1, hpc1, hr1, ho1, hm1, hy1⟩
  rcases kThetaCol_exec .r9  1 (by decide) (by decide) s1  srcBase hnh1 (by rw [ho1 .rdi (by decide), hrdi]) with ⟨s2, hb2, hnh2, hpc2, hr2, ho2, hm2, hy2⟩
  rcases kThetaCol_exec .r10 2 (by decide) (by decide) s2  srcBase hnh2 (by rw [ho2 .rdi (by decide), ho1 .rdi (by decide), hrdi]) with ⟨s3, hb3, hnh3, hpc3, hr3, ho3, hm3, hy3⟩
  rcases kThetaCol_exec .r11 3 (by decide) (by decide) s3  srcBase hnh3 (by rw [ho3 .rdi (by decide), ho2 .rdi (by decide), ho1 .rdi (by decide), hrdi]) with ⟨s4, hb4, hnh4, hpc4, hr4, ho4, hm4, hy4⟩
  rcases kThetaCol_exec .r12 4 (by decide) (by decide) s4  srcBase hnh4 (by rw [ho4 .rdi (by decide), ho3 .rdi (by decide), ho2 .rdi (by decide), ho1 .rdi (by decide), hrdi]) with ⟨s5, hb5, hnh5, hpc5, hr5, ho5, hm5, hy5⟩
  have hblk : execFastBlock kThetaCInsts st = some s5 := by
    unfold kThetaCInsts
    exact execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some hb1 hb2) hb3) hb4) hb5
  have hL0 : (kThetaColInsts .r8  0).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 20 := rfl
  have hL1 : (kThetaColInsts .r9  1).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 19 := rfl
  have hL2 : (kThetaColInsts .r10 2).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 20 := rfl
  have hL3 : (kThetaColInsts .r11 3).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 20 := rfl
  have hL4 : (kThetaColInsts .r12 4).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 20 := rfl
  refine ⟨s5, matchFastBlockAt_sound _ kThetaCInsts st s5 (hpc ▸ keccak_match_thetaC) hblk,
    hnh5, by omega,
    by rw [ho5 .r8 (by decide), ho4 .r8 (by decide), ho3 .r8 (by decide), ho2 .r8 (by decide), hr1],
    by rw [ho5 .r9 (by decide), ho4 .r9 (by decide), ho3 .r9 (by decide), hr2, hm1],
    by rw [ho5 .r10 (by decide), ho4 .r10 (by decide), hr3, hm2, hm1],
    by rw [ho5 .r11 (by decide), hr4, hm3, hm2, hm1],
    by rw [hr5, hm4, hm3, hm2, hm1],
    fun r h8 h9 h10 h11 h12 => by rw [ho5 r h12, ho4 r h11, ho3 r h10, ho2 r h9, ho1 r h8],
    by rw [hm5, hm4, hm3, hm2, hm1],
    by rw [hy5, hy4, hy3, hy2, hy1]⟩

private def kThetaDLaneInsts (dReg rotSrc xorSrc : Gpr) : List FastKeccakInst :=
  [ .superopt (.linked (.base (.movRR dReg rotSrc))),
    .rolOne dReg,
    .superopt (.linked (.base (.aluRR .bxor dReg xorSrc))) ]

private def kThetaDInsts : List FastKeccakInst :=
  kThetaDLaneInsts .rax .r9  .r12 ++
  kThetaDLaneInsts .rbx .r10 .r8  ++
  kThetaDLaneInsts .rcx .r11 .r9  ++
  kThetaDLaneInsts .rdx .r12 .r10 ++
  kThetaDLaneInsts .rbp .r8  .r11

private theorem keccak_match_thetaD :
    matchFastBlockAt keccakF1600FastChunks.flatten 543 kThetaDInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 543 kThetaDInsts rfl

private theorem kThetaDLane_exec (dReg rotSrc xorSrc : Gpr) (hne : dReg ≠ xorSrc)
    (st : SuperoptState) (hnh : st.halted = false) :
    ∃ st' : SuperoptState,
      execFastBlock (kThetaDLaneInsts dReg rotSrc xorSrc) st = some st' ∧
      st'.halted = false ∧
      st'.pc = st.pc + 9 ∧
      st'.regs dReg = bvRol64 (st.regs rotSrc) 1 ^^^ st.regs xorSrc ∧
      (∀ r : Gpr, r ≠ dReg → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  let v0 := st.regs rotSrc
  let v1 := bvRol64 v0 1
  let v2 := v1 ^^^ st.regs xorSrc
  let st1 : SuperoptState := { st  with regs := updateReg st.regs dReg v0,  pc := st.pc + 3, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := updateReg st1.regs dReg v1, flags := flagsOfRol64 v1 1 st1.flags, pc := st.pc + 6, steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with regs := updateReg st2.regs dReg v2, flags := flagsOfTest v2, pc := st.pc + 9, steps := st2.steps + 1 }
  have hneB : (xorSrc == dReg) = false := beq_false_of_ne hne.symm
  have hblk : execFastBlock (kThetaDLaneInsts dReg rotSrc xorSrc) st = some st3 := by
    unfold kThetaDLaneInsts
    refine execFastBlock_cons (st1 := st1) (len := 3) (by cases dReg <;> cases rotSrc <;> rfl) hnh
      (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st1, v0]) rfl ?_
    refine execFastBlock_cons (st1 := st2) (len := 3) (by cases dReg <;> rfl) hnh
      (by simp only [stepFastKeccakInst, st1, st2, updateReg, beq_self_eq_true, ↓reduceIte, v1]) rfl ?_
    refine execFastBlock_cons (st1 := st3) (len := 3) (by cases dReg <;> cases xorSrc <;> rfl) hnh
      (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, st2, st1, st3, updateReg, beq_self_eq_true, hneB, Bool.false_eq_true, ↓reduceIte, v2]) rfl rfl
  exact ⟨st3, hblk, hnh, rfl, by simp only [st3, updateReg, beq_self_eq_true, ↓reduceIte, v2, v1, v0],
    fun r hr => by simp only [st3, st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩

private theorem kThetaD_sound (st : SuperoptState) (c0 c1 c2 c3 c4 : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 543)
    (hc0 : st.regs .r8 = c0) (hc1 : st.regs .r9 = c1) (hc2 : st.regs .r10 = c2)
    (hc3 : st.regs .r11 = c3) (hc4 : st.regs .r12 = c4) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 15 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 588 ∧
      st'.regs .rax = bvRol64 c1 1 ^^^ c4 ∧
      st'.regs .rbx = bvRol64 c2 1 ^^^ c0 ∧
      st'.regs .rcx = bvRol64 c3 1 ^^^ c1 ∧
      st'.regs .rdx = bvRol64 c4 1 ^^^ c2 ∧
      st'.regs .rbp = bvRol64 c0 1 ^^^ c3 ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rbp → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  rcases kThetaDLane_exec .rax .r9  .r12 (by decide) st hnh  with ⟨s1, hb1, hnh1, hpc1, hr1, ho1, hm1, hy1⟩
  rcases kThetaDLane_exec .rbx .r10 .r8  (by decide) s1 hnh1 with ⟨s2, hb2, hnh2, hpc2, hr2, ho2, hm2, hy2⟩
  rcases kThetaDLane_exec .rcx .r11 .r9  (by decide) s2 hnh2 with ⟨s3, hb3, hnh3, hpc3, hr3, ho3, hm3, hy3⟩
  rcases kThetaDLane_exec .rdx .r12 .r10 (by decide) s3 hnh3 with ⟨s4, hb4, hnh4, hpc4, hr4, ho4, hm4, hy4⟩
  rcases kThetaDLane_exec .rbp .r8  .r11 (by decide) s4 hnh4 with ⟨s5, hb5, hnh5, hpc5, hr5, ho5, hm5, hy5⟩
  have hblk : execFastBlock kThetaDInsts st = some s5 := by
    unfold kThetaDInsts
    exact execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some hb1 hb2) hb3) hb4) hb5
  refine ⟨s5, matchFastBlockAt_sound _ kThetaDInsts st s5 (hpc ▸ keccak_match_thetaD) hblk,
    hnh5, by omega,
    by rw [ho5 .rax (by decide), ho4 .rax (by decide), ho3 .rax (by decide), ho2 .rax (by decide), hr1, hc1, hc4],
    by rw [ho5 .rbx (by decide), ho4 .rbx (by decide), ho3 .rbx (by decide), hr2, ho1 .r10 (by decide), ho1 .r8 (by decide), hc2, hc0],
    by rw [ho5 .rcx (by decide), ho4 .rcx (by decide), hr3, ho2 .r11 (by decide), ho1 .r11 (by decide), ho2 .r9 (by decide), ho1 .r9 (by decide), hc3, hc1],
    by rw [ho5 .rdx (by decide), hr4, ho3 .r12 (by decide), ho2 .r12 (by decide), ho1 .r12 (by decide), ho3 .r10 (by decide), ho2 .r10 (by decide), ho1 .r10 (by decide), hc4, hc2],
    by rw [hr5, ho4 .r8 (by decide), ho3 .r8 (by decide), ho2 .r8 (by decide), ho1 .r8 (by decide), ho4 .r11 (by decide), ho3 .r11 (by decide), ho2 .r11 (by decide), ho1 .r11 (by decide), hc0, hc3],
    fun r h1 h2 h3 h4 h5 => by rw [ho5 r h5, ho4 r h4, ho3 r h3, ho2 r h2, ho1 r h1],
    by rw [hm5, hm4, hm3, hm2, hm1],
    by rw [hy5, hy4, hy3, hy2, hy1]⟩

private def kLoadXorRotInsts (dst dReg : Gpr) (lane rot : Nat) : List FastKeccakInst :=
  let base := [ .superopt (.loadMemDisp .u64 dst .rdi (laneDisp lane)),
                .superopt (.linked (.base (.aluRR .bxor dst dReg))) ]
  if rot == 0 then base
  else if rot == 1 then base ++ [.rolOne dst]
  else base ++ [.rolImm8 dst (UInt8.ofNat rot)]

private theorem kLoadXorRot_exec (dst dReg : Gpr) (lane rot : Nat)
    (hl : lane < 25) (hrot : rot < 64) (hdne : dst ≠ dReg)
    (st : SuperoptState) (srcBase : BitVec 64)
    (hnh : st.halted = false) (hrdi : st.regs .rdi = srcBase + 128#64) :
    ∃ st' : SuperoptState,
      execFastBlock (kLoadXorRotInsts dst dReg lane rot) st = some st' ∧
      st'.halted = false ∧
      st'.pc = st.pc + (kLoadXorRotInsts dst dReg lane rot).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 ∧
      st'.regs dst = bvRol64 (readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * lane)) ^^^ st.regs dReg) rot ∧
      (∀ r : Gpr, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  let i0 := FastKeccakInst.superopt (.loadMemDisp .u64 dst .rdi (laneDisp lane))
  let i1 := FastKeccakInst.superopt (.linked (.base (.aluRR .bxor dst dReg)))
  let l0 := (encodeFastKeccakInst i0).length
  let l1 := (encodeFastKeccakInst i1).length
  let v0 := readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * lane))
  let v1 := v0 ^^^ st.regs dReg
  let st1 : SuperoptState := { st  with regs := updateReg st.regs dst v0,  pc := st.pc + l0, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := updateReg st1.regs dst v1, flags := flagsOfTest v1, pc := st.pc + l0 + l1, steps := st1.steps + 1 }
  have hd := add128_laneDisp srcBase lane hl
  have hneB : (dReg == dst) = false := beq_false_of_ne hdne.symm
  have hbase : execFastBlock [i0, i1] st = some st2 := by
    refine execFastBlock_cons (st1 := st1) (len := l0) rfl hnh
      (by simp only [i0, stepFastKeccakInst, stepSuperoptInst, MemWidth.toLoadWidth, readLoadWidth, hrdi, hd, st1, v0]) rfl ?_
    refine execFastBlock_cons (st1 := st2) (len := l1) rfl hnh
      (by simp only [i1, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, st1, st2, updateReg, beq_self_eq_true, hneB, Bool.false_eq_true, ↓reduceIte, v1]) rfl rfl
  by_cases hr0 : rot = 0
  · subst hr0
    refine ⟨st2, by simpa [kLoadXorRotInsts, i0, i1] using hbase, hnh,
      by dsimp only [st2, kLoadXorRotInsts, l0, l1, i0, i1]; simp only [beq_self_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_add]; omega,
      by simp only [st2, updateReg, beq_self_eq_true, ↓reduceIte, bvRol64_zero, v1, v0],
      fun r hr => by simp only [st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
  · by_cases hr1 : rot = 1
    · subst hr1
      let i2 := FastKeccakInst.rolOne dst
      let l2 := (encodeFastKeccakInst i2).length
      let st3 : SuperoptState := { st2 with regs := updateReg st2.regs dst (bvRol64 v1 1), flags := flagsOfRol64 (bvRol64 v1 1) 1 st2.flags, pc := st.pc + l0 + l1 + l2, steps := st2.steps + 1 }
      have hb3 : execFastBlock [i2] st2 = some st3 :=
        execFastBlock_cons (st1 := st3) (len := l2) rfl hnh (by simp only [i2, stepFastKeccakInst, st2, st3, updateReg, beq_self_eq_true, ↓reduceIte]) rfl rfl
      refine ⟨st3, ?_, hnh, ?_, by simp only [st3, updateReg, beq_self_eq_true, ↓reduceIte, v1, v0],
        fun r hr => by simp only [st3, st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
      · simpa [kLoadXorRotInsts, i0, i1, i2] using execFastBlock_append_some hbase hb3
      · dsimp only [st3, kLoadXorRotInsts, l0, l1, l2, i0, i1, i2]
        simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
        omega
    · let i2 := FastKeccakInst.rolImm8 dst (UInt8.ofNat rot)
      let l2 := (encodeFastKeccakInst i2).length
      have hmod : (UInt8.ofNat rot).toNat = rot := by
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rot < 256)]
      let st3 : SuperoptState := { st2 with regs := updateReg st2.regs dst (bvRol64 v1 rot), flags := flagsOfRol64 (bvRol64 v1 rot) rot st2.flags, pc := st.pc + l0 + l1 + l2, steps := st2.steps + 1 }
      have hb3 : execFastBlock [i2] st2 = some st3 :=
        execFastBlock_cons (st1 := st3) (len := l2) rfl hnh (by simp only [i2, stepFastKeccakInst, st2, st3, updateReg, beq_self_eq_true, ↓reduceIte, hmod]) rfl rfl
      refine ⟨st3, ?_, hnh, ?_, by simp only [st3, updateReg, beq_self_eq_true, ↓reduceIte, v1, v0],
        fun r hr => by simp only [st3, st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
      · have hne0 : (rot == 0) = false := beq_false_of_ne hr0
        have hne1 : (rot == 1) = false := beq_false_of_ne hr1
        simpa [kLoadXorRotInsts, hne0, hne1, i0, i1, i2] using execFastBlock_append_some hbase hb3
      · have hne0 : (rot == 0) = false := beq_false_of_ne hr0
        have hne1 : (rot == 1) = false := beq_false_of_ne hr1
        dsimp only [st3, kLoadXorRotInsts, l0, l1, l2, i0, i1, i2]
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
        omega

private def kChiStoreInsts (n1 n2 bReg : Gpr) (outLane : Nat) (addRc : Bool) : List FastKeccakInst :=
  let pre := [ .andnRR .r13 n1 n2, .superopt (.linked (.base (.aluRR .bxor .r13 bReg))) ]
  let mid := if addRc then pre ++ [.xorMemDisp .r13 .r14 .zero] else pre
  mid ++ [.superopt (.storeMemDisp .u64 .rsi (laneDisp outLane) .r13)]

private theorem kChiStore_exec (n1 n2 bReg : Gpr) (outLane : Nat) (addRc : Bool)
    (hl : outLane < 25) (hbne : bReg ≠ .r13)
    (st : SuperoptState) (dstBase rcPtr : BitVec 64)
    (hnh : st.halted = false) (hrsi : st.regs .rsi = dstBase + 128#64) (hr14 : st.regs .r14 = rcPtr) :
    let vBase := ((~~~ st.regs n1) &&& st.regs n2) ^^^ st.regs bReg
    let vOut  := if addRc then vBase ^^^ readU64 st.mem rcPtr else vBase
    ∃ st' : SuperoptState,
      execFastBlock (kChiStoreInsts n1 n2 bReg outLane addRc) st = some st' ∧
      st'.halted = false ∧
      st'.pc = st.pc + (kChiStoreInsts n1 n2 bReg outLane addRc).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 ∧
      st'.mem = writeU64 st.mem (dstBase + BitVec.ofNat 64 (8 * outLane)) vOut ∧
      (∀ r : Gpr, r ≠ .r13 → st'.regs r = st.regs r) ∧
      st'.ymms = st.ymms := by
  intro vBase vOut
  let i0 := FastKeccakInst.andnRR .r13 n1 n2
  let i1 := FastKeccakInst.superopt (.linked (.base (.aluRR .bxor .r13 bReg)))
  let iS := FastKeccakInst.superopt (.storeMemDisp .u64 .rsi (laneDisp outLane) .r13)
  let l0 := (encodeFastKeccakInst i0).length
  let l1 := (encodeFastKeccakInst i1).length
  let lS := (encodeFastKeccakInst iS).length
  let vAndn := (~~~ st.regs n1) &&& st.regs n2
  let st1 : SuperoptState := { st  with regs := updateReg st.regs .r13 vAndn, flags := flagsOfTest vAndn, pc := st.pc + l0, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := updateReg st1.regs .r13 vBase, flags := flagsOfTest vBase, pc := st.pc + l0 + l1, steps := st1.steps + 1 }
  have hneB : (bReg == .r13) = false := beq_false_of_ne hbne
  have hd := add128_laneDisp dstBase outLane hl
  have hpre : execFastBlock [i0, i1] st = some st2 := by
    refine execFastBlock_cons (st1 := st1) (len := l0) rfl hnh
      (by simp only [i0, stepFastKeccakInst, st1, vAndn]) rfl ?_
    refine execFastBlock_cons (st1 := st2) (len := l1) rfl hnh
      (by simp only [i1, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, st1, st2, updateReg, beq_self_eq_true, hneB, Bool.false_eq_true, ↓reduceIte, vBase, vAndn]) rfl rfl
  cases addRc with
  | false =>
    let st3 : SuperoptState := { st2 with mem := writeU64 st.mem (dstBase + BitVec.ofNat 64 (8 * outLane)) vBase, pc := st.pc + l0 + l1 + lS, steps := st2.steps + 1 }
    have hbS : execFastBlock [iS] st2 = some st3 :=
      execFastBlock_cons (st1 := st3) (len := lS) rfl hnh
        (by simp only [iS, stepFastKeccakInst, stepSuperoptInst, MemWidth.toStoreWidth, writeStoreWidth, st2, st1, st3, updateReg, beq_self_eq_true, show (Gpr.rsi == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, hrsi, hd]) rfl rfl
    refine ⟨st3, by simpa [kChiStoreInsts, i0, i1, iS] using execFastBlock_append_some hpre hbS, hnh, ?_, rfl,
      fun r hr => by simp only [st3, st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl⟩
    dsimp only [st3, kChiStoreInsts, l0, l1, lS, i0, i1, iS]
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]; omega
  | true =>
    let iR := FastKeccakInst.xorMemDisp .r13 .r14 .zero
    let lR := (encodeFastKeccakInst iR).length
    let vRc := vBase ^^^ readU64 st.mem rcPtr
    let st3 : SuperoptState := { st2 with regs := updateReg st2.regs .r13 vRc, flags := flagsOfTest vRc, pc := st.pc + l0 + l1 + lR, steps := st2.steps + 1 }
    let st4 : SuperoptState := { st3 with mem := writeU64 st.mem (dstBase + BitVec.ofNat 64 (8 * outLane)) vRc, pc := st.pc + l0 + l1 + lR + lS, steps := st3.steps + 1 }
    have hbR : execFastBlock [iR] st2 = some st3 :=
      execFastBlock_cons (st1 := st3) (len := lR) rfl hnh
        (by simp only [iR, stepFastKeccakInst, DispKind.toBV64, st2, st1, st3, updateReg, beq_self_eq_true, show (Gpr.r14 == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, hr14, BitVec.add_zero, vRc]) rfl rfl
    have hbS : execFastBlock [iS] st3 = some st4 :=
      execFastBlock_cons (st1 := st4) (len := lS) rfl hnh
        (by simp only [iS, stepFastKeccakInst, stepSuperoptInst, MemWidth.toStoreWidth, writeStoreWidth, st3, st2, st1, st4, updateReg, beq_self_eq_true, show (Gpr.rsi == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, hrsi, hd]) rfl rfl
    refine ⟨st4, by simpa [kChiStoreInsts, i0, i1, iR, iS] using execFastBlock_append_some (execFastBlock_append_some hpre hbR) hbS, hnh, ?_, rfl,
      fun r hr => by simp only [st4, st3, st2, st1, updateReg, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte], rfl⟩
    dsimp only [st4, kChiStoreInsts, l0, l1, lR, lS, i0, i1, iR, iS]
    simp only [↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]; omega

private def kRowInsts
    (l0 l1 l2 l3 l4 : Nat × Gpr × Nat) (outStart : Nat) (addRc : Bool) : List FastKeccakInst :=
  kLoadXorRotInsts .r8  l0.2.1 l0.1 l0.2.2 ++
  kLoadXorRotInsts .r9  l1.2.1 l1.1 l1.2.2 ++
  kLoadXorRotInsts .r10 l2.2.1 l2.1 l2.2.2 ++
  kLoadXorRotInsts .r11 l3.2.1 l3.1 l3.2.2 ++
  kLoadXorRotInsts .r12 l4.2.1 l4.1 l4.2.2 ++
  kChiStoreInsts .r9  .r10 .r8  (outStart + 0) addRc ++
  kChiStoreInsts .r10 .r11 .r9  (outStart + 1) false ++
  kChiStoreInsts .r11 .r12 .r10 (outStart + 2) false ++
  kChiStoreInsts .r12 .r8  .r11 (outStart + 3) false ++
  kChiStoreInsts .r8  .r9  .r12 (outStart + 4) false

private def kRow0Insts := kRowInsts (0, .rax, 0)  (6, .rbx, 44)  (12, .rcx, 43) (18, .rdx, 21) (24, .rbp, 14) 0  true
private def kRow1Insts := kRowInsts (3, .rdx, 28) (9, .rbp, 20)  (10, .rax, 3)  (16, .rbx, 45) (22, .rcx, 61) 5  false
private def kRow2Insts := kRowInsts (1, .rbx, 1)  (7, .rcx, 6)   (13, .rdx, 25) (19, .rbp, 8)  (20, .rax, 18) 10 false
private def kRow3Insts := kRowInsts (4, .rbp, 27) (5, .rax, 36)  (11, .rbx, 10) (17, .rcx, 15) (23, .rdx, 56) 15 false
private def kRow4Insts := kRowInsts (2, .rcx, 62) (8, .rdx, 55)  (14, .rbp, 39) (15, .rax, 41) (21, .rbx, 2)  20 false

private theorem keccak_match_row0 : matchFastBlockAt keccakF1600FastChunks.flatten  588 kRow0Insts = true := matchFastChunks_to_block keccakF1600FastChunks  588 kRow0Insts rfl
private theorem keccak_match_row1 : matchFastBlockAt keccakF1600FastChunks.flatten  702 kRow1Insts = true := matchFastChunks_to_block keccakF1600FastChunks  702 kRow1Insts rfl
private theorem keccak_match_row2 : matchFastBlockAt keccakF1600FastChunks.flatten  816 kRow2Insts = true := matchFastChunks_to_block keccakF1600FastChunks  816 kRow2Insts rfl
private theorem keccak_match_row3 : matchFastBlockAt keccakF1600FastChunks.flatten  930 kRow3Insts = true := matchFastChunks_to_block keccakF1600FastChunks  930 kRow3Insts rfl
private theorem keccak_match_row4 : matchFastBlockAt keccakF1600FastChunks.flatten 1044 kRow4Insts = true := matchFastChunks_to_block keccakF1600FastChunks 1044 kRow4Insts rfl

private theorem foldl_len_shift (l : List FastKeccakInst) (acc : Nat) :
    l.foldl (fun a i => a + (encodeFastKeccakInst i).length) acc =
    acc + l.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ih (encodeFastKeccakInst x).length]; omega

private theorem foldl_len_append_zero (l1 l2 : List FastKeccakInst) :
    (l1 ++ l2).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 =
    l1.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 +
    l2.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 := by
  rw [List.foldl_append, foldl_len_shift]

private theorem kRow_sound
    (l0 l1 l2 l3 l4 : Nat × Gpr × Nat) (outStart : Nat) (addRc : Bool)
    (pc0 pc1 : Nat)
    (hm : matchFastBlockAt keccakF1600FastChunks.flatten pc0 (kRowInsts l0 l1 l2 l3 l4 outStart addRc) = true)
    (hlen : pc0 + (kRowInsts l0 l1 l2 l3 l4 outStart addRc).foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = pc1)
    (hl : l0.1 < 25 ∧ l1.1 < 25 ∧ l2.1 < 25 ∧ l3.1 < 25 ∧ l4.1 < 25 ∧ outStart + 5 ≤ 25)
    (hr : l0.2.2 < 64 ∧ l1.2.2 < 64 ∧ l2.2.2 < 64 ∧ l3.2.2 < 64 ∧ l4.2.2 < 64)
    (hd : ∀ g ∈ [l0.2.1, l1.2.1, l2.2.1, l3.2.1, l4.2.1], g = .rax ∨ g = .rbx ∨ g = .rcx ∨ g = .rdx ∨ g = .rbp)
    (st : SuperoptState) (srcBase dstBase rcPtr : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = pc0)
    (hrdi : st.regs .rdi = srcBase + 128#64) (hrsi : st.regs .rsi = dstBase + 128#64)
    (hr14 : st.regs .r14 = rcPtr) :
    let b0 := bvRol64 (readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l0.1)) ^^^ st.regs l0.2.1) l0.2.2
    let b1 := bvRol64 (readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l1.1)) ^^^ st.regs l1.2.1) l1.2.2
    let b2 := bvRol64 (readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l2.1)) ^^^ st.regs l2.2.1) l2.2.2
    let b3 := bvRol64 (readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l3.1)) ^^^ st.regs l3.2.1) l3.2.2
    let b4 := bvRol64 (readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l4.1)) ^^^ st.regs l4.2.1) l4.2.2
    let o0Base := ((~~~ b1) &&& b2) ^^^ b0
    let o0 := if addRc then o0Base ^^^ readU64 st.mem rcPtr else o0Base
    let o1 := ((~~~ b2) &&& b3) ^^^ b1
    let o2 := ((~~~ b3) &&& b4) ^^^ b2
    let o3 := ((~~~ b4) &&& b0) ^^^ b3
    let o4 := ((~~~ b0) &&& b1) ^^^ b4
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten (kRowInsts l0 l1 l2 l3 l4 outStart addRc).length st = some st' ∧
      st'.halted = false ∧
      st'.pc = pc1 ∧
      readU64 st'.mem (dstBase + BitVec.ofNat 64 (8 * (outStart + 0))) = o0 ∧
      readU64 st'.mem (dstBase + BitVec.ofNat 64 (8 * (outStart + 1))) = o1 ∧
      readU64 st'.mem (dstBase + BitVec.ofNat 64 (8 * (outStart + 2))) = o2 ∧
      readU64 st'.mem (dstBase + BitVec.ofNat 64 (8 * (outStart + 3))) = o3 ∧
      readU64 st'.mem (dstBase + BitVec.ofNat 64 (8 * (outStart + 4))) = o4 ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 40 → a ≠ dstBase + BitVec.ofNat 64 (8 * outStart + k)) → st'.mem a = st.mem a) ∧
      (∀ r : Gpr, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → r ≠ .r13 → st'.regs r = st.regs r) ∧
      st'.ymms = st.ymms := by
  intro b0 b1 b2 b3 b4 o0Base o0 o1 o2 o3 o4
  have hdNe : ∀ g ∈ [l0.2.1, l1.2.1, l2.2.1, l3.2.1, l4.2.1],
      g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .r11 ∧ g ≠ .r12 := fun g hg => by
    rcases hd g hg with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne0 := hdNe l0.2.1 (by simp)
  have hne1 := hdNe l1.2.1 (by simp)
  have hne2 := hdNe l2.2.1 (by simp)
  have hne3 := hdNe l3.2.1 (by simp)
  have hne4 := hdNe l4.2.1 (by simp)
  rcases kLoadXorRot_exec .r8  l0.2.1 l0.1 l0.2.2 hl.1 hr.1 hne0.1.symm st srcBase hnh hrdi with ⟨s1, hb1, hnh1, hpc1, hr1, ho1, hm1, hy1⟩
  rcases kLoadXorRot_exec .r9  l1.2.1 l1.1 l1.2.2 hl.2.1 hr.2.1 hne1.2.1.symm s1 srcBase hnh1 (by rw [ho1 .rdi (by decide), hrdi]) with ⟨s2, hb2, hnh2, hpc2, hr2, ho2, hm2, hy2⟩
  rcases kLoadXorRot_exec .r10 l2.2.1 l2.1 l2.2.2 hl.2.2.1 hr.2.2.1 hne2.2.2.1.symm s2 srcBase hnh2 (by rw [ho2 .rdi (by decide), ho1 .rdi (by decide), hrdi]) with ⟨s3, hb3, hnh3, hpc3, hr3, ho3, hm3, hy3⟩
  rcases kLoadXorRot_exec .r11 l3.2.1 l3.1 l3.2.2 hl.2.2.2.1 hr.2.2.2.1 hne3.2.2.2.1.symm s3 srcBase hnh3 (by rw [ho3 .rdi (by decide), ho2 .rdi (by decide), ho1 .rdi (by decide), hrdi]) with ⟨s4, hb4, hnh4, hpc4, hr4, ho4, hm4, hy4⟩
  rcases kLoadXorRot_exec .r12 l4.2.1 l4.1 l4.2.2 hl.2.2.2.2.1 hr.2.2.2.2 hne4.2.2.2.2.symm s4 srcBase hnh4 (by rw [ho4 .rdi (by decide), ho3 .rdi (by decide), ho2 .rdi (by decide), ho1 .rdi (by decide), hrdi]) with ⟨s5, hb5, hnh5, hpc5, hr5, ho5, hm5, hy5⟩
  have hm5Eq : s5.mem = st.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  have hb0Eq : s5.regs .r8  = b0 := by rw [ho5 .r8 (by decide), ho4 .r8 (by decide), ho3 .r8 (by decide), ho2 .r8 (by decide), hr1]
  have hb1Eq : s5.regs .r9  = b1 := by rw [ho5 .r9 (by decide), ho4 .r9 (by decide), ho3 .r9 (by decide), hr2, hm1, ho1 _ hne1.1]
  have hb2Eq : s5.regs .r10 = b2 := by rw [ho5 .r10 (by decide), ho4 .r10 (by decide), hr3, hm2, hm1, ho2 _ hne2.2.1, ho1 _ hne2.1]
  have hb3Eq : s5.regs .r11 = b3 := by rw [ho5 .r11 (by decide), hr4, hm3, hm2, hm1, ho3 _ hne3.2.2.1, ho2 _ hne3.2.1, ho1 _ hne3.1]
  have hb4Eq : s5.regs .r12 = b4 := by rw [hr5, hm4, hm3, hm2, hm1, ho4 _ hne4.2.2.2.1, ho3 _ hne4.2.2.1, ho2 _ hne4.2.1, ho1 _ hne4.1]
  have h5Pres : ∀ r : Gpr, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → s5.regs r = st.regs r :=
    fun r h8 h9 h10 h11 h12 => by rw [ho5 r h12, ho4 r h11, ho3 r h10, ho2 r h9, ho1 r h8]
  rcases kChiStore_exec .r9  .r10 .r8  (outStart + 0) addRc (by omega) (by decide) s5 dstBase rcPtr hnh5 (by rw [h5Pres .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hrsi]) (by rw [h5Pres .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hr14]) with ⟨s6, hb6, hnh6, hpc6, hm6, ho6, hy6⟩
  rcases kChiStore_exec .r10 .r11 .r9  (outStart + 1) false (by omega) (by decide) s6 dstBase rcPtr hnh6 (by rw [ho6 .rsi (by decide), h5Pres .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hrsi]) (by rw [ho6 .r14 (by decide), h5Pres .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hr14]) with ⟨s7, hb7, hnh7, hpc7, hm7, ho7, hy7⟩
  rcases kChiStore_exec .r11 .r12 .r10 (outStart + 2) false (by omega) (by decide) s7 dstBase rcPtr hnh7 (by rw [ho7 .rsi (by decide), ho6 .rsi (by decide), h5Pres .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hrsi]) (by rw [ho7 .r14 (by decide), ho6 .r14 (by decide), h5Pres .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hr14]) with ⟨s8, hb8, hnh8, hpc8, hm8, ho8, hy8⟩
  rcases kChiStore_exec .r12 .r8  .r11 (outStart + 3) false (by omega) (by decide) s8 dstBase rcPtr hnh8 (by rw [ho8 .rsi (by decide), ho7 .rsi (by decide), ho6 .rsi (by decide), h5Pres .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hrsi]) (by rw [ho8 .r14 (by decide), ho7 .r14 (by decide), ho6 .r14 (by decide), h5Pres .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hr14]) with ⟨s9, hb9, hnh9, hpc9, hm9, ho9, hy9⟩
  rcases kChiStore_exec .r8  .r9  .r12 (outStart + 4) false (by omega) (by decide) s9 dstBase rcPtr hnh9 (by rw [ho9 .rsi (by decide), ho8 .rsi (by decide), ho7 .rsi (by decide), ho6 .rsi (by decide), h5Pres .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hrsi]) (by rw [ho9 .r14 (by decide), ho8 .r14 (by decide), ho7 .r14 (by decide), ho6 .r14 (by decide), h5Pres .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hr14]) with ⟨s10, hb10, hnh10, hpc10, hm10, ho10, hy10⟩
  have hblk : execFastBlock (kRowInsts l0 l1 l2 l3 l4 outStart addRc) st = some s10 := by
    unfold kRowInsts
    exact execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some
      (execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some
        (execFastBlock_append_some (execFastBlock_append_some (execFastBlock_append_some hb1 hb2) hb3) hb4) hb5) hb6) hb7) hb8) hb9) hb10
  have hpc10Eq : s10.pc = pc1 := by
    rw [hpc10, hpc9, hpc8, hpc7, hpc6, hpc5, hpc4, hpc3, hpc2, hpc1, hpc, ← hlen]
    unfold kRowInsts
    simp only [foldl_len_append_zero]
    omega
  have hm10Eq : s10.mem =
      writeU64 (writeU64 (writeU64 (writeU64 (writeU64 st.mem
        (dstBase + BitVec.ofNat 64 (8 * (outStart + 0))) o0)
        (dstBase + BitVec.ofNat 64 (8 * (outStart + 1))) o1)
        (dstBase + BitVec.ofNat 64 (8 * (outStart + 2))) o2)
        (dstBase + BitVec.ofNat 64 (8 * (outStart + 3))) o3)
        (dstBase + BitVec.ofNat 64 (8 * (outStart + 4))) o4 := by
    rw [hm10, hm9, hm8, hm7, hm6, hm5Eq]
    have hs6_8  : s6.regs .r8  = b0 := by rw [ho6 .r8  (by decide), hb0Eq]
    have hs6_9  : s6.regs .r9  = b1 := by rw [ho6 .r9  (by decide), hb1Eq]
    have hs6_10 : s6.regs .r10 = b2 := by rw [ho6 .r10 (by decide), hb2Eq]
    have hs6_11 : s6.regs .r11 = b3 := by rw [ho6 .r11 (by decide), hb3Eq]
    have hs6_12 : s6.regs .r12 = b4 := by rw [ho6 .r12 (by decide), hb4Eq]
    have hs7_8  : s7.regs .r8  = b0 := by rw [ho7 .r8  (by decide), hs6_8]
    have hs7_9  : s7.regs .r9  = b1 := by rw [ho7 .r9  (by decide), hs6_9]
    have hs7_10 : s7.regs .r10 = b2 := by rw [ho7 .r10 (by decide), hs6_10]
    have hs7_11 : s7.regs .r11 = b3 := by rw [ho7 .r11 (by decide), hs6_11]
    have hs7_12 : s7.regs .r12 = b4 := by rw [ho7 .r12 (by decide), hs6_12]
    have hs8_8  : s8.regs .r8  = b0 := by rw [ho8 .r8  (by decide), hs7_8]
    have hs8_9  : s8.regs .r9  = b1 := by rw [ho8 .r9  (by decide), hs7_9]
    have hs8_11 : s8.regs .r11 = b3 := by rw [ho8 .r11 (by decide), hs7_11]
    have hs8_12 : s8.regs .r12 = b4 := by rw [ho8 .r12 (by decide), hs7_12]
    have hs9_8  : s9.regs .r8  = b0 := by rw [ho9 .r8  (by decide), hs8_8]
    have hs9_9  : s9.regs .r9  = b1 := by rw [ho9 .r9  (by decide), hs8_9]
    have hs9_12 : s9.regs .r12 = b4 := by rw [ho9 .r12 (by decide), hs8_12]
    simp only [hb0Eq, hb1Eq, hb2Eq, hs6_9, hs6_10, hs6_11, hs7_10, hs7_11, hs7_12,
      hs8_12, hs8_8, hs8_11, hs9_8, hs9_9, hs9_12, o0, o0Base, o1, o2, o3, o4, Bool.false_eq_true, ↓reduceIte]
  have hread_eq : ∀ (m : Mem) (addr v : BitVec 64), readU64 (writeU64 m addr v) addr = v := fun m a v => by
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
  have hread_ne : ∀ (m : Mem) (p q : Nat) (v : BitVec 64), p ≠ q → p < 5 → q < 5 →
      readU64 (writeU64 m (dstBase + BitVec.ofNat 64 (8 * (outStart + q))) v)
        (dstBase + BitVec.ofNat 64 (8 * (outStart + p))) =
      readU64 m (dstBase + BitVec.ofNat 64 (8 * (outStart + p))) := fun m p q v hpq hp hq => by
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
        readMem64Le_congr (fun c hc => writeMem64Le_outside _ _ _ _ (fun j hj => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
        readMem64Le_eq_readU64]
  refine ⟨s10, matchFastBlockAt_sound _ _ st s10 (hpc ▸ hm) hblk, hnh10, hpc10Eq,
    ?_, ?_, ?_, ?_, ?_, ?_,
    fun r h8 h9 h10 h11 h12 h13 => by rw [ho10 r h13, ho9 r h13, ho8 r h13, ho7 r h13, ho6 r h13, h5Pres r h8 h9 h10 h11 h12],
    by rw [hy10, hy9, hy8, hy7, hy6, hy5, hy4, hy3, hy2, hy1]⟩
  · rw [hm10Eq, hread_ne _ 0 4 _ (by decide) (by decide) (by decide),
        hread_ne _ 0 3 _ (by decide) (by decide) (by decide),
        hread_ne _ 0 2 _ (by decide) (by decide) (by decide),
        hread_ne _ 0 1 _ (by decide) (by decide) (by decide), hread_eq]
  · rw [hm10Eq, hread_ne _ 1 4 _ (by decide) (by decide) (by decide),
        hread_ne _ 1 3 _ (by decide) (by decide) (by decide),
        hread_ne _ 1 2 _ (by decide) (by decide) (by decide), hread_eq]
  · rw [hm10Eq, hread_ne _ 2 4 _ (by decide) (by decide) (by decide),
        hread_ne _ 2 3 _ (by decide) (by decide) (by decide), hread_eq]
  · rw [hm10Eq, hread_ne _ 3 4 _ (by decide) (by decide) (by decide), hread_eq]
  · rw [hm10Eq, hread_eq]
  · intro a ha; rw [hm10Eq]
    rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 8 * (outStart + 4) + j = 8 * outStart + (32 + j) by omega]; exact ha (32 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 8 * (outStart + 3) + j = 8 * outStart + (24 + j) by omega]; exact ha (24 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 8 * (outStart + 2) + j = 8 * outStart + (16 + j) by omega]; exact ha (16 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 8 * (outStart + 1) + j = 8 * outStart + ( 8 + j) by omega]; exact ha ( 8 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 8 * (outStart + 0) + j = 8 * outStart + j by omega]; exact ha j (by omega))]

private def kRoundFooterInsts : List FastKeccakInst :=
  [ .superopt (.linked (.base (.movRR .r13 .rdi))),
    .superopt (.linked (.base (.movRR .rdi .rsi))),
    .superopt (.linked (.base (.movRR .rsi .r13))),
    .superopt (.linked (.base (.aluRI8 .add .r14 (8#8)))),
    .superopt (.linked (.base (.aluRI8 .sub .r15 (1#8)))),
    .superopt (.linked (.base (.testSelf .r15))) ]

private theorem keccak_match_roundFooter :
    matchFastBlockAt keccakF1600FastChunks.flatten 1159 kRoundFooterInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1159 kRoundFooterInsts rfl

private theorem keccak_dec_1179 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 1179 =
      some (.superopt (.linked (.base (.jccRel32 .ne (0xfffffd1b#32)))), 1185) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1179 _ 6 rfl

private theorem kRoundFooter_sound (st : SuperoptState) (srcOff dstOff rcPtr rem : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 1159)
    (hrdi : st.regs .rdi = srcOff) (hrsi : st.regs .rsi = dstOff)
    (hr14 : st.regs .r14 = rcPtr) (hr15 : st.regs .r15 = rem) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 7 st = some st' ∧
      st'.halted = false ∧
      st'.pc = (if rem - 1#64 == 0#64 then 1185 else 444) ∧
      st'.regs .rdi = dstOff ∧
      st'.regs .rsi = srcOff ∧
      st'.regs .r14 = rcPtr + 8#64 ∧
      st'.regs .r15 = rem - 1#64 ∧
      st'.regs .rsp = st.regs .rsp ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  let rg1 := updateReg st.regs .r13 srcOff
  let rg2 := updateReg rg1 .rdi dstOff
  let rg3 := updateReg rg2 .rsi srcOff
  let rg4 := updateReg rg3 .r14 (rcPtr + 8#64)
  let rg5 := updateReg rg4 .r15 (rem - 1#64)
  let st1 : SuperoptState := { st  with regs := rg1, pc := 1162, steps := st.steps + 1 }
  let st2 : SuperoptState := { st1 with regs := rg2, pc := 1165, steps := st1.steps + 1 }
  let st3 : SuperoptState := { st2 with regs := rg3, pc := 1168, steps := st2.steps + 1 }
  let st4 : SuperoptState := { st3 with regs := rg4, flags := flagsOfTest (rcPtr + 8#64), pc := 1172, steps := st3.steps + 1 }
  let st5 : SuperoptState := { st4 with regs := rg5, flags := flagsOfTest (rem - 1#64), pc := 1176, steps := st4.steps + 1 }
  let st6 : SuperoptState := { st5 with flags := flagsOfTest (rem - 1#64), pc := 1179, steps := st5.steps + 1 }
  have h8 : BitVec.signExtend 64 (8#8) = 8#64 := rfl
  have h1 : BitVec.signExtend 64 (1#8) = 1#64 := rfl
  have hblk : execFastBlock kRoundFooterInsts st = some st6 := by
    unfold kRoundFooterInsts
    refine execFastBlock_cons (st1 := st1) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrdi, hpc, st1, rg1]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := st2) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st1, st2, rg1, rg2, updateReg, show (Gpr.rsi == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, hrsi]) rfl ?_
    refine execFastBlock_cons (st1 := st3) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st2, st1, st3, rg2, rg1, rg3, updateReg, beq_self_eq_true, show (Gpr.r13 == .rdi) = false by decide, Bool.false_eq_true, ↓reduceIte]) rfl ?_
    refine execFastBlock_cons (st1 := st4) (len := 4) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, st3, st2, st1, st4, rg3, rg2, rg1, rg4, updateReg, show (Gpr.r14 == .rsi) = false by decide, show (Gpr.r14 == .rdi) = false by decide, show (Gpr.r14 == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, hr14, h8]) rfl ?_
    refine execFastBlock_cons (st1 := st5) (len := 4) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, st4, st3, st2, st1, st5, rg4, rg3, rg2, rg1, rg5, updateReg, show (Gpr.r15 == .r14) = false by decide, show (Gpr.r15 == .rsi) = false by decide, show (Gpr.r15 == .rdi) = false by decide, show (Gpr.r15 == .r13) = false by decide, Bool.false_eq_true, ↓reduceIte, hr15, h1]) rfl ?_
    refine execFastBlock_cons (st1 := st6) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, st5, st6, rg5, updateReg, beq_self_eq_true, ↓reduceIte]) rfl rfl
  have hex6 := matchFastBlockAt_sound _ kRoundFooterInsts st st6 (hpc ▸ keccak_match_roundFooter) hblk
  have htarget : applyRel32 1185 (0xfffffd1b#32) = some 444 := rfl
  let st7 : SuperoptState := { st6 with pc := if rem - 1#64 == 0#64 then 1185 else 444, steps := st6.steps + 1 }
  have hstep7 : stepFastKeccak keccakF1600FastChunks.flatten st6 = some st7 := by
    unfold stepFastKeccak
    simp only [st6, st5, st4, st3, st2, st1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1179,
      stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, flagsOfTest]
    by_cases hz : (rem - 1#64 == 0#64) = true
    · simp only [st7, st6, st5, st4, st3, st2, st1, hnh, hz, flagsOfTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have hzf : (rem - 1#64 == 0#64) = false := Bool.eq_false_iff.mpr hz
      simp only [st7, st6, st5, st4, st3, st2, st1, hnh, hzf, flagsOfTest, Bool.not_false, Bool.false_eq_true, ↓reduceIte, htarget, Option.getD_some]
  have hex1 : execFastKeccak keccakF1600FastChunks.flatten 1 st6 = some st7 :=
    (execFastKeccak_step_local _ 0 st6 st7 hnh hstep7).trans rfl
  refine ⟨st7, (execFastKeccak_add _ 6 1 st st6 hex6).trans hex1,
    hnh, rfl,
    by simp [st7, st6, st5, rg5, rg4, rg3, rg2, updateReg],
    by simp [st7, st6, st5, rg5, rg4, rg3, updateReg],
    by simp [st7, st6, st5, rg5, rg4, updateReg],
    by simp [st7, st6, st5, rg5, updateReg],
    by simp [st7, st6, st5, rg5, rg4, rg3, rg2, rg1, updateReg],
    rfl, rfl⟩

private theorem readU64_xor_toNat (a b : BitVec 64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat := by
  simp [BitVec.toNat_xor]

private theorem kOneRound_sound
    (st : SuperoptState) (srcBase dstBase rcBase : BitVec 64) (r : Nat) (hr : r < 24)
    (hdisjSD : DisjointSpan srcBase 200 dstBase 200)
    (hdisjRC : DisjointSpan dstBase 200 rcBase 192)
    (hrc : RcTableAt st.mem rcBase)
    (hnh : st.halted = false) (hpc : st.pc = 444)
    (hrdi : st.regs .rdi = srcBase + 128#64) (hrsi : st.regs .rsi = dstBase + 128#64)
    (hr14 : st.regs .r14 = rcBase + BitVec.ofNat 64 (8 * r))
    (hr15 : st.regs .r15 = BitVec.ofNat 64 (24 - r)) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 197 st = some st' ∧
      st'.halted = false ∧
      st'.pc = (if r + 1 = 24 then 1185 else 444) ∧
      keccakStateOfMem st'.mem dstBase = keccakRound (keccakStateOfMem st.mem srcBase) r ∧
      RcTableAt st'.mem rcBase ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ dstBase + BitVec.ofNat 64 k) → st'.mem a = st.mem a) ∧
      st'.regs .rdi = dstBase + 128#64 ∧
      st'.regs .rsi = srcBase + 128#64 ∧
      st'.regs .r14 = rcBase + BitVec.ofNat 64 (8 * (r + 1)) ∧
      st'.regs .r15 = BitVec.ofNat 64 (24 - (r + 1)) ∧
      st'.regs .rsp = st.regs .rsp ∧
      st'.ymms = st.ymms := by
  rcases kThetaC_sound st srcBase hnh hpc hrdi with
    ⟨sC, hexC, hnhC, hpcC, hc0, hc1, hc2, hc3, hc4, hoC, hmC, hyC⟩
  rcases kThetaD_sound sC _ _ _ _ _ hnhC hpcC hc0 hc1 hc2 hc3 hc4 with
    ⟨sD, hexD, hnhD, hpcD, hd0, hd1, hd2, hd3, hd4, hoD, hmD, hyD⟩
  have hmDEq : sD.mem = st.mem := hmD.trans hmC
  have hsD_rdi : sD.regs .rdi = srcBase + 128#64 := by rw [hoD .rdi (by decide) (by decide) (by decide) (by decide) (by decide), hoC .rdi (by decide) (by decide) (by decide) (by decide) (by decide), hrdi]
  have hsD_rsi : sD.regs .rsi = dstBase + 128#64 := by rw [hoD .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hoC .rsi (by decide) (by decide) (by decide) (by decide) (by decide), hrsi]
  have hsD_r14 : sD.regs .r14 = rcBase + BitVec.ofNat 64 (8 * r) := by rw [hoD .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hoC .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hr14]
  have hsD_r15 : sD.regs .r15 = BitVec.ofNat 64 (24 - r) := by rw [hoD .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hoC .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hr15]
  have hsD_rsp : sD.regs .rsp = st.regs .rsp := by rw [hoD .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hoC .rsp (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hlenR0 : 588 + kRow0Insts.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 702 := rfl
  have hlenR1 : 702 + kRow1Insts.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 816 := rfl
  have hlenR2 : 816 + kRow2Insts.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 930 := rfl
  have hlenR3 : 930 + kRow3Insts.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 1044 := rfl
  have hlenR4 : 1044 + kRow4Insts.foldl (fun a i => a + (encodeFastKeccakInst i).length) 0 = 1159 := rfl
  rcases kRow_sound (0, .rax, 0) (6, .rbx, 44) (12, .rcx, 43) (18, .rdx, 21) (24, .rbp, 14) 0 true 588 702
    keccak_match_row0 hlenR0 (by decide) (by decide) (by decide) sD srcBase dstBase (rcBase + BitVec.ofNat 64 (8 * r))
    hnhD hpcD hsD_rdi hsD_rsi hsD_r14 with ⟨s0, hex0, hnh0, hpc0, o00, o01, o02, o03, o04, hm0Out, ho0, hy0⟩
  rcases kRow_sound (3, .rdx, 28) (9, .rbp, 20) (10, .rax, 3) (16, .rbx, 45) (22, .rcx, 61) 5 false 702 816
    keccak_match_row1 hlenR1 (by decide) (by decide) (by decide) s0 srcBase dstBase (rcBase + BitVec.ofNat 64 (8 * r))
    hnh0 hpc0 (by rw [ho0 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rdi])
    (by rw [ho0 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rsi])
    (by rw [ho0 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_r14]) with ⟨s1, hex1, hnh1, hpc1, o10, o11, o12, o13, o14, hm1Out, ho1, hy1⟩
  rcases kRow_sound (1, .rbx, 1) (7, .rcx, 6) (13, .rdx, 25) (19, .rbp, 8) (20, .rax, 18) 10 false 816 930
    keccak_match_row2 hlenR2 (by decide) (by decide) (by decide) s1 srcBase dstBase (rcBase + BitVec.ofNat 64 (8 * r))
    hnh1 hpc1 (by rw [ho1 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rdi])
    (by rw [ho1 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rsi])
    (by rw [ho1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_r14]) with ⟨s2, hex2, hnh2, hpc2, o20, o21, o22, o23, o24, hm2Out, ho2, hy2⟩
  rcases kRow_sound (4, .rbp, 27) (5, .rax, 36) (11, .rbx, 10) (17, .rcx, 15) (23, .rdx, 56) 15 false 930 1044
    keccak_match_row3 hlenR3 (by decide) (by decide) (by decide) s2 srcBase dstBase (rcBase + BitVec.ofNat 64 (8 * r))
    hnh2 hpc2 (by rw [ho2 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho1 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rdi])
    (by rw [ho2 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho1 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rsi])
    (by rw [ho2 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_r14]) with ⟨s3, hex3, hnh3, hpc3, o30, o31, o32, o33, o34, hm3Out, ho3, hy3⟩
  rcases kRow_sound (2, .rcx, 62) (8, .rdx, 55) (14, .rbp, 39) (15, .rax, 41) (21, .rbx, 2) 20 false 1044 1159
    keccak_match_row4 hlenR4 (by decide) (by decide) (by decide) s3 srcBase dstBase (rcBase + BitVec.ofNat 64 (8 * r))
    hnh3 hpc3 (by rw [ho3 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho2 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho1 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rdi])
    (by rw [ho3 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho2 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho1 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rsi])
    (by rw [ho3 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho2 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho0 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_r14]) with ⟨s4, hex4, hnh4, hpc4, o40, o41, o42, o43, o44, hm4Out, ho4, hy4⟩
  have hRowPres : ∀ g : Gpr, g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → g ≠ .r12 → g ≠ .r13 → s4.regs g = sD.regs g :=
    fun g h8 h9 h10 h11 h12 h13 => by rw [ho4 g h8 h9 h10 h11 h12 h13, ho3 g h8 h9 h10 h11 h12 h13, ho2 g h8 h9 h10 h11 h12 h13, ho1 g h8 h9 h10 h11 h12 h13, ho0 g h8 h9 h10 h11 h12 h13]
  rcases kRoundFooter_sound s4 (srcBase + 128#64) (dstBase + 128#64) (rcBase + BitVec.ofNat 64 (8 * r)) (BitVec.ofNat 64 (24 - r))
    hnh4 hpc4 (by rw [hRowPres .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rdi])
    (by rw [hRowPres .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rsi])
    (by rw [hRowPres .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_r14])
    (by rw [hRowPres .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_r15]) with
    ⟨sF, hexF, hnhF, hpcF, hFrdi, hFrsi, hFr14, hFr15, hFrsp, hFmem, hFymms⟩
  have hexAll : execFastKeccak keccakF1600FastChunks.flatten 197 st = some sF := by
    have h1 := (execFastKeccak_add _ 25 15 st sC hexC).trans hexD
    have h2 := (execFastKeccak_add _ 40 30 st sD h1).trans hex0
    have h3 := (execFastKeccak_add _ 70 30 st s0 h2).trans hex1
    have h4 := (execFastKeccak_add _ 100 30 st s1 h3).trans hex2
    have h5 := (execFastKeccak_add _ 130 30 st s2 h4).trans hex3
    have h6 := (execFastKeccak_add _ 160 30 st s3 h5).trans hex4
    exact (execFastKeccak_add _ 190 7 st s4 h6).trans hexF
  -- Outside dstBase[0..200) preservation
  have hOut : ∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ dstBase + BitVec.ofNat 64 k) → sF.mem a = st.mem a := by
    intro a ha
    rw [hFmem,
        hm4Out a (fun k hk => ha (160 + k) (by omega)),
        hm3Out a (fun k hk => ha (120 + k) (by omega)),
        hm2Out a (fun k hk => ha ( 80 + k) (by omega)),
        hm1Out a (fun k hk => ha ( 40 + k) (by omega)),
        hm0Out a (fun k hk => ha (  0 + k) (by omega)), hmDEq]
  -- Helper: row preservation on earlier dst rows and on srcBase
  have hSrcPres : ∀ {m1 m2 : Mem} {off : Nat}, off + 40 ≤ 200 →
      (∀ a, (∀ k < 40, a ≠ dstBase + BitVec.ofNat 64 (off + k)) → m2 a = m1 a) →
      ∀ lane < 25, readU64 m2 (srcBase + BitVec.ofNat 64 (8 * lane)) = readU64 m1 (srcBase + BitVec.ofNat 64 (8 * lane)) := by
    intro m1 m2 off hoff hpres lane hlane
    rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hpres _ (fun k hk heq => by
      rw [bv64_add_ofNat_assoc] at heq; exact hdisjSD (8 * lane + j) (off + k) (by omega) (by omega) heq)),
      readMem64Le_eq_readU64]
  have hDstPres : ∀ {m1 m2 : Mem} {lane outStart : Nat},
      lane < outStart → outStart + 5 ≤ 25 →
      (∀ a, (∀ k < 40, a ≠ dstBase + BitVec.ofNat 64 (8 * outStart + k)) → m2 a = m1 a) →
      readU64 m2 (dstBase + BitVec.ofNat 64 (8 * lane)) = readU64 m1 (dstBase + BitVec.ofNat 64 (8 * lane)) := by
    intro m1 m2 lane outStart hlt hout hpres
    rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hpres _ (fun k hk => by
      rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
      readMem64Le_eq_readU64]
  -- Helper: simplify D regs across s0..s3
  have hs0_d : ∀ g, (g = .rax ∨ g = .rbx ∨ g = .rcx ∨ g = .rdx ∨ g = .rbp) → s0.regs g = sD.regs g := by
    intro g hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ho0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1_d : ∀ g, (g = .rax ∨ g = .rbx ∨ g = .rcx ∨ g = .rdx ∨ g = .rbp) → s1.regs g = sD.regs g := by
    intro g hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [ho1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_d _ (by simp)]
  have hs2_d : ∀ g, (g = .rax ∨ g = .rbx ∨ g = .rcx ∨ g = .rdx ∨ g = .rbp) → s2.regs g = sD.regs g := by
    intro g hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [ho2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_d _ (by simp)]
  have hs3_d : ∀ g, (g = .rax ∨ g = .rbx ∨ g = .rcx ∨ g = .rdx ∨ g = .rbp) → s3.regs g = sD.regs g := by
    intro g hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [ho3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_d _ (by simp)]
  -- Simplify src reads on s0, s1, s2, s3 back to st.mem
  have hS0 : ∀ l < 25, readU64 s0.mem (srcBase + BitVec.ofNat 64 (8 * l)) = readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l)) :=
    fun l hl => (hSrcPres (by decide) hm0Out l hl).trans (by rw [hmDEq])
  have hS1 : ∀ l < 25, readU64 s1.mem (srcBase + BitVec.ofNat 64 (8 * l)) = readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l)) :=
    fun l hl => (hSrcPres (by decide) hm1Out l hl).trans (hS0 l hl)
  have hS2 : ∀ l < 25, readU64 s2.mem (srcBase + BitVec.ofNat 64 (8 * l)) = readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l)) :=
    fun l hl => (hSrcPres (by decide) hm2Out l hl).trans (hS1 l hl)
  have hS3 : ∀ l < 25, readU64 s3.mem (srcBase + BitVec.ofNat 64 (8 * l)) = readU64 st.mem (srcBase + BitVec.ofNat 64 (8 * l)) :=
    fun l hl => (hSrcPres (by decide) hm3Out l hl).trans (hS2 l hl)
  -- Final dst lane reads in sF.mem -> o_{y,x}
  have hR0 : ∀ i < 5, readU64 sF.mem (dstBase + BitVec.ofNat 64 (8 * i)) = readU64 s0.mem (dstBase + BitVec.ofNat 64 (8 * i)) := fun i hi => by
    rw [hFmem, hDstPres (by omega) (by decide) hm4Out, hDstPres (by omega) (by decide) hm3Out,
        hDstPres (by omega) (by decide) hm2Out, hDstPres (by omega) (by decide) hm1Out]
  have hR1 : ∀ i, 5 ≤ i → i < 10 → readU64 sF.mem (dstBase + BitVec.ofNat 64 (8 * i)) = readU64 s1.mem (dstBase + BitVec.ofNat 64 (8 * i)) := fun i h1 h2 => by
    rw [hFmem, hDstPres (by omega) (by decide) hm4Out, hDstPres (by omega) (by decide) hm3Out,
        hDstPres (by omega) (by decide) hm2Out]
  have hR2 : ∀ i, 10 ≤ i → i < 15 → readU64 sF.mem (dstBase + BitVec.ofNat 64 (8 * i)) = readU64 s2.mem (dstBase + BitVec.ofNat 64 (8 * i)) := fun i h1 h2 => by
    rw [hFmem, hDstPres (by omega) (by decide) hm4Out, hDstPres (by omega) (by decide) hm3Out]
  have hR3 : ∀ i, 15 ≤ i → i < 20 → readU64 sF.mem (dstBase + BitVec.ofNat 64 (8 * i)) = readU64 s3.mem (dstBase + BitVec.ofNat 64 (8 * i)) := fun i h1 h2 => by
    rw [hFmem, hDstPres (by omega) (by decide) hm4Out]
  -- Algebraic bridge: convert each of the 25 BitVec 64 lanes to Nat matching `keccakRound`
  have hD0n : (sD.regs .rax).toNat =
      (keccakStateOfMem st.mem srcBase).a4 ^^^ (keccakStateOfMem st.mem srcBase).a9 ^^^
      (keccakStateOfMem st.mem srcBase).a14 ^^^ (keccakStateOfMem st.mem srcBase).a19 ^^^
      (keccakStateOfMem st.mem srcBase).a24 ^^^
      NoblePqcLmsSem.rotl64 ((keccakStateOfMem st.mem srcBase).a1 ^^^ (keccakStateOfMem st.mem srcBase).a6 ^^^
        (keccakStateOfMem st.mem srcBase).a11 ^^^ (keccakStateOfMem st.mem srcBase).a16 ^^^
        (keccakStateOfMem st.mem srcBase).a21) 1 := by
    rw [hd0, readU64_xor_toNat, bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), Nat.xor_comm]
    simp [keccakStateOfMem, BitVec.toNat_xor]
  have hD1n : (sD.regs .rbx).toNat =
      (keccakStateOfMem st.mem srcBase).a0 ^^^ (keccakStateOfMem st.mem srcBase).a5 ^^^
      (keccakStateOfMem st.mem srcBase).a10 ^^^ (keccakStateOfMem st.mem srcBase).a15 ^^^
      (keccakStateOfMem st.mem srcBase).a20 ^^^
      NoblePqcLmsSem.rotl64 ((keccakStateOfMem st.mem srcBase).a2 ^^^ (keccakStateOfMem st.mem srcBase).a7 ^^^
        (keccakStateOfMem st.mem srcBase).a12 ^^^ (keccakStateOfMem st.mem srcBase).a17 ^^^
        (keccakStateOfMem st.mem srcBase).a22) 1 := by
    rw [hd1, readU64_xor_toNat, bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), Nat.xor_comm]
    simp [keccakStateOfMem, BitVec.toNat_xor]
  have hD2n : (sD.regs .rcx).toNat =
      (keccakStateOfMem st.mem srcBase).a1 ^^^ (keccakStateOfMem st.mem srcBase).a6 ^^^
      (keccakStateOfMem st.mem srcBase).a11 ^^^ (keccakStateOfMem st.mem srcBase).a16 ^^^
      (keccakStateOfMem st.mem srcBase).a21 ^^^
      NoblePqcLmsSem.rotl64 ((keccakStateOfMem st.mem srcBase).a3 ^^^ (keccakStateOfMem st.mem srcBase).a8 ^^^
        (keccakStateOfMem st.mem srcBase).a13 ^^^ (keccakStateOfMem st.mem srcBase).a18 ^^^
        (keccakStateOfMem st.mem srcBase).a23) 1 := by
    rw [hd2, readU64_xor_toNat, bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), Nat.xor_comm]
    simp [keccakStateOfMem, BitVec.toNat_xor]
  have hD3n : (sD.regs .rdx).toNat =
      (keccakStateOfMem st.mem srcBase).a2 ^^^ (keccakStateOfMem st.mem srcBase).a7 ^^^
      (keccakStateOfMem st.mem srcBase).a12 ^^^ (keccakStateOfMem st.mem srcBase).a17 ^^^
      (keccakStateOfMem st.mem srcBase).a22 ^^^
      NoblePqcLmsSem.rotl64 ((keccakStateOfMem st.mem srcBase).a4 ^^^ (keccakStateOfMem st.mem srcBase).a9 ^^^
        (keccakStateOfMem st.mem srcBase).a14 ^^^ (keccakStateOfMem st.mem srcBase).a19 ^^^
        (keccakStateOfMem st.mem srcBase).a24) 1 := by
    rw [hd3, readU64_xor_toNat, bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), Nat.xor_comm]
    simp [keccakStateOfMem, BitVec.toNat_xor]
  have hD4n : (sD.regs .rbp).toNat =
      (keccakStateOfMem st.mem srcBase).a3 ^^^ (keccakStateOfMem st.mem srcBase).a8 ^^^
      (keccakStateOfMem st.mem srcBase).a13 ^^^ (keccakStateOfMem st.mem srcBase).a18 ^^^
      (keccakStateOfMem st.mem srcBase).a23 ^^^
      NoblePqcLmsSem.rotl64 ((keccakStateOfMem st.mem srcBase).a0 ^^^ (keccakStateOfMem st.mem srcBase).a5 ^^^
        (keccakStateOfMem st.mem srcBase).a10 ^^^ (keccakStateOfMem st.mem srcBase).a15 ^^^
        (keccakStateOfMem st.mem srcBase).a20) 1 := by
    rw [hd4, readU64_xor_toNat, bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), Nat.xor_comm]
    simp [keccakStateOfMem, BitVec.toNat_xor]
  have hChiToNat : ∀ (x y z : BitVec 64), ((((~~~ y) &&& z) ^^^ x)).toNat = x.toNat ^^^ (NoblePqcLmsSem.not64 y.toNat &&& z.toNat) := fun x y z => by
    rw [readU64_xor_toNat, andn_toNat_eq, Nat.xor_comm]
  have hRcVal : (readU64 st.mem (rcBase + BitVec.ofNat 64 (8 * r))).toNat = keccakRC r := by
    rw [hrc r hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (keccakRC_lt64 r hr)]
  have hState : keccakStateOfMem sF.mem dstBase = keccakRound (keccakStateOfMem st.mem srcBase) r := by
    unfold keccakRound
    dsimp only
    rw [← hD0n, ← hD1n, ← hD2n, ← hD3n, ← hD4n]
    unfold keccakStateOfMem
    congr 1
    -- 25 lanes (explicit shift constants -> zero metavariables, instant kernel check!)
    · rw [hR0 0 (by decide), o00]; simp only [↓reduceIte, hmDEq, readU64_xor_toNat, hChiToNat, hRcVal, bvRol64_zero, bvRol64_toNat_eq_rotl64 _ 44 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 43 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR0 1 (by decide), o01]; simp only [hmDEq, hChiToNat, bvRol64_toNat_eq_rotl64 _ 44 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 43 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 21 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR0 2 (by decide), o02]; simp only [hmDEq, hChiToNat, bvRol64_toNat_eq_rotl64 _ 43 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 21 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 14 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR0 3 (by decide), o03]; simp only [hmDEq, hChiToNat, bvRol64_zero, bvRol64_toNat_eq_rotl64 _ 21 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 14 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR0 4 (by decide), o04]; simp only [hmDEq, hChiToNat, bvRol64_zero, bvRol64_toNat_eq_rotl64 _ 14 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 44 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR1 5 (by decide) (by decide), o10]; simp only [Bool.false_eq_true, ↓reduceIte, hS0 3 (by decide), hS0 9 (by decide), hS0 10 (by decide), hs0_d .rdx (by simp), hs0_d .rbp (by simp), hs0_d .rax (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 28 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 20 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 3 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR1 6 (by decide) (by decide), o11]; simp only [hS0 9 (by decide), hS0 10 (by decide), hS0 16 (by decide), hs0_d .rbp (by simp), hs0_d .rax (by simp), hs0_d .rbx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 20 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 3 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 45 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR1 7 (by decide) (by decide), o12]; simp only [hS0 10 (by decide), hS0 16 (by decide), hS0 22 (by decide), hs0_d .rax (by simp), hs0_d .rbx (by simp), hs0_d .rcx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 3 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 45 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 61 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR1 8 (by decide) (by decide), o13]; simp only [hS0 16 (by decide), hS0 22 (by decide), hS0 3 (by decide), hs0_d .rbx (by simp), hs0_d .rcx (by simp), hs0_d .rdx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 45 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 61 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 28 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR1 9 (by decide) (by decide), o14]; simp only [hS0 22 (by decide), hS0 3 (by decide), hS0 9 (by decide), hs0_d .rcx (by simp), hs0_d .rdx (by simp), hs0_d .rbp (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 61 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 28 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 20 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR2 10 (by decide) (by decide), o20]; simp only [Bool.false_eq_true, ↓reduceIte, hS1 1 (by decide), hS1 7 (by decide), hS1 13 (by decide), hs1_d .rbx (by simp), hs1_d .rcx (by simp), hs1_d .rdx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 6 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 25 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR2 11 (by decide) (by decide), o21]; simp only [hS1 7 (by decide), hS1 13 (by decide), hS1 19 (by decide), hs1_d .rcx (by simp), hs1_d .rdx (by simp), hs1_d .rbp (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 6 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 25 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 8 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR2 12 (by decide) (by decide), o22]; simp only [hS1 13 (by decide), hS1 19 (by decide), hS1 20 (by decide), hs1_d .rdx (by simp), hs1_d .rbp (by simp), hs1_d .rax (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 25 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 8 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 18 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR2 13 (by decide) (by decide), o23]; simp only [hS1 19 (by decide), hS1 20 (by decide), hS1 1 (by decide), hs1_d .rbp (by simp), hs1_d .rax (by simp), hs1_d .rbx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 8 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 18 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR2 14 (by decide) (by decide), o24]; simp only [hS1 20 (by decide), hS1 1 (by decide), hS1 7 (by decide), hs1_d .rax (by simp), hs1_d .rbx (by simp), hs1_d .rcx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 18 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 1 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 6 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR3 15 (by decide) (by decide), o30]; simp only [Bool.false_eq_true, ↓reduceIte, hS2 4 (by decide), hS2 5 (by decide), hS2 11 (by decide), hs2_d .rbp (by simp), hs2_d .rax (by simp), hs2_d .rbx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 27 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 36 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 10 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR3 16 (by decide) (by decide), o31]; simp only [hS2 5 (by decide), hS2 11 (by decide), hS2 17 (by decide), hs2_d .rax (by simp), hs2_d .rbx (by simp), hs2_d .rcx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 36 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 10 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 15 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR3 17 (by decide) (by decide), o32]; simp only [hS2 11 (by decide), hS2 17 (by decide), hS2 23 (by decide), hs2_d .rbx (by simp), hs2_d .rcx (by simp), hs2_d .rdx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 10 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 15 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 56 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR3 18 (by decide) (by decide), o33]; simp only [hS2 17 (by decide), hS2 23 (by decide), hS2 4 (by decide), hs2_d .rcx (by simp), hs2_d .rdx (by simp), hs2_d .rbp (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 15 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 56 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 27 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hR3 19 (by decide) (by decide), o34]; simp only [hS2 23 (by decide), hS2 4 (by decide), hS2 5 (by decide), hs2_d .rdx (by simp), hs2_d .rbp (by simp), hs2_d .rax (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 56 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 27 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 36 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hFmem, o40]; simp only [Bool.false_eq_true, ↓reduceIte, hS3 2 (by decide), hS3 8 (by decide), hS3 14 (by decide), hs3_d .rcx (by simp), hs3_d .rdx (by simp), hs3_d .rbp (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 62 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 55 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 39 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hFmem, o41]; simp only [hS3 8 (by decide), hS3 14 (by decide), hS3 15 (by decide), hs3_d .rdx (by simp), hs3_d .rbp (by simp), hs3_d .rax (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 55 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 39 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 41 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hFmem, o42]; simp only [hS3 14 (by decide), hS3 15 (by decide), hS3 21 (by decide), hs3_d .rbp (by simp), hs3_d .rax (by simp), hs3_d .rbx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 39 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 41 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 2 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hFmem, o43]; simp only [hS3 15 (by decide), hS3 21 (by decide), hS3 2 (by decide), hs3_d .rax (by simp), hs3_d .rbx (by simp), hs3_d .rcx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 41 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 2 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 62 (by decide) (by decide), BitVec.toNat_xor]
    · rw [hFmem, o44]; simp only [hS3 21 (by decide), hS3 2 (by decide), hS3 8 (by decide), hs3_d .rbx (by simp), hs3_d .rcx (by simp), hs3_d .rdx (by simp), hChiToNat, bvRol64_toNat_eq_rotl64 _ 2 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 62 (by decide) (by decide), bvRol64_toNat_eq_rotl64 _ 55 (by decide) (by decide), BitVec.toNat_xor]
  have hRcPres : RcTableAt sF.mem rcBase := by
    intro i hi
    rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOut _ (fun k hk heq => by
      rw [bv64_add_ofNat_assoc] at heq; exact hdisjRC k (8 * i + j) hk (by omega) heq.symm)),
      readMem64Le_eq_readU64]
    exact hrc i hi
  have hSub1 : BitVec.ofNat 64 (24 - r) - 1#64 = BitVec.ofNat 64 (24 - (r + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : 24 - r < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 - (r + 1) < 2 ^ 64)]; omega
  have hPcDone : (if BitVec.ofNat 64 (24 - r) - 1#64 == 0#64 then 1185 else 444) =
      (if r + 1 = 24 then 1185 else 444) := by
    rw [hSub1]
    by_cases h24 : r + 1 = 24
    · rw [h24]; simp
    · have hne : BitVec.ofNat 64 (24 - (r + 1)) ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : 24 - (r + 1) < 2 ^ 64)] at this; omega
      simp only [h24, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hR14Next : rcBase + BitVec.ofNat 64 (8 * r) + 8#64 = rcBase + BitVec.ofNat 64 (8 * (r + 1)) := by
    rw [bv64_add_ofNat_assoc, show 8 * r + 8 = 8 * (r + 1) by omega]
  refine ⟨sF, hexAll, hnhF, hpcF.trans hPcDone, hState, hRcPres, hOut,
    hFrdi, hFrsi, hFr14.trans hR14Next, hFr15.trans hSub1,
    by rw [hFrsp, hRowPres .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsD_rsp],
    by rw [hFymms, hy4, hy3, hy2, hy1, hy0, hyD, hyC]⟩

private def kPermPreambleInsts : List FastKeccakInst :=
  [ .superopt (.leaDisp .r14 .rdi (.disp32 (400#32))),
    .superopt (.leaDisp .rsi .rdi (.disp32 (328#32))),
    .superopt (.leaDisp .rdi .rdi (.disp32 (128#32))),
    .superopt (.linked (.base (.movImm32Z .r15 (24#32)))) ]

private theorem keccak_match_permPreamble :
    matchFastBlockAt keccakF1600FastChunks.flatten 417 kPermPreambleInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 417 kPermPreambleInsts rfl

/-- **24-Round Fused Keccak-f[1600] Permutation Engine (`pc 417 -> 1185`)**:
Executes `4 + 24 * 197 = 4,732` instructions directly on `keccakF1600FastChunks.flatten`,
ping-ponging `ctx[0..200)` and `ctx[200..400)` for 24 rounds, leaving `keccakF1600 (keccakStateOfMem st.mem ctx)`
in `ctx[0..200)`, preserving `RcTableAt st'.mem (ctx + 400)` and ALL memory outside `ctx[0..400)`. -/
private theorem kPerm24_sound (st : SuperoptState) (ctx : BitVec 64)
    (hrc : RcTableAt st.mem (ctx + 400#64))
    (hnh : st.halted = false) (hpc : st.pc = 417) (hrdi : st.regs .rdi = ctx) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 4732 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 1185 ∧
      keccakStateOfMem st'.mem ctx = keccakF1600 (keccakStateOfMem st.mem ctx) ∧
      RcTableAt st'.mem (ctx + 400#64) ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 400 → a ≠ ctx + BitVec.ofNat 64 k) → st'.mem a = st.mem a) ∧
      st'.regs .rdi = ctx + 128#64 ∧
      st'.regs .rsp = st.regs .rsp ∧
      st'.ymms = st.ymms := by
  have hDisj01 : DisjointSpan ctx 200 (ctx + 200#64) 200 := fun i j hi hj heq => by
    rw [bv64_add_ofNat_assoc] at heq; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega) heq
  have hDisj10 : DisjointSpan (ctx + 200#64) 200 ctx 200 := fun i j hi hj heq =>
    hDisj01 j i hj hi heq.symm
  have hDisj0RC : DisjointSpan ctx 200 (ctx + 400#64) 192 := fun i j hi hj heq => by
    rw [bv64_add_ofNat_assoc] at heq; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega) heq
  have hDisj1RC : DisjointSpan (ctx + 200#64) 200 (ctx + 400#64) 192 := fun i j hi hj heq => by
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc] at heq; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega) heq
  -- Preamble (4 insts, 417 -> 444)
  let rg1 := updateReg st.regs .r14 (ctx + 400#64)
  let rg2 := updateReg rg1 .rsi (ctx + 328#64)
  let rg3 := updateReg rg2 .rdi (ctx + 128#64)
  let rg4 := updateReg rg3 .r15 24#64
  let sP1 : SuperoptState := { st  with regs := rg1, pc := 424, steps := st.steps + 1 }
  let sP2 : SuperoptState := { sP1 with regs := rg2, pc := 431, steps := sP1.steps + 1 }
  let sP3 : SuperoptState := { sP2 with regs := rg3, pc := 438, steps := sP2.steps + 1 }
  let sP4 : SuperoptState := { sP3 with regs := rg4, pc := 444, steps := sP3.steps + 1 }
  have h400 : BitVec.signExtend 64 (400#32) = 400#64 := rfl
  have h328 : BitVec.signExtend 64 (328#32) = 328#64 := rfl
  have h128 : BitVec.signExtend 64 (128#32) = 128#64 := rfl
  have hPreBlk : execFastBlock kPermPreambleInsts st = some sP4 := by
    unfold kPermPreambleInsts
    refine execFastBlock_cons (st1 := sP1) (len := 7) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h400, hpc, sP1, rg1]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := sP2) (len := 7) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h328, sP1, sP2, rg1, rg2, updateReg]) rfl ?_
    refine execFastBlock_cons (st1 := sP3) (len := 7) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, h128, sP2, sP1, sP3, rg2, rg1, rg3, updateReg]) rfl ?_
    refine execFastBlock_cons (st1 := sP4) (len := 6) rfl hnh (by simp [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, sP3, sP4, rg3, rg4, updateReg]) rfl rfl
  have hexPre : execFastKeccak keccakF1600FastChunks.flatten 4 st = some sP4 :=
    matchFastBlockAt_sound _ kPermPreambleInsts st sP4 (hpc ▸ keccak_match_permPreamble) hPreBlk
  -- Inductive loop over `rem ≤ 24` rounds starting at `r = 24 - rem`
  have hLoop : ∀ (rem : Nat), rem ≤ 24 → ∀ (sCur : SuperoptState),
      sCur.halted = false →
      sCur.pc = (if rem = 0 then 1185 else 444) →
      RcTableAt sCur.mem (ctx + 400#64) →
      sCur.regs .rdi = (if (24 - rem) % 2 = 0 then ctx else ctx + 200#64) + 128#64 →
      sCur.regs .rsi = (if (24 - rem) % 2 = 0 then ctx + 200#64 else ctx) + 128#64 →
      sCur.regs .r14 = (ctx + 400#64) + BitVec.ofNat 64 (8 * (24 - rem)) →
      sCur.regs .r15 = BitVec.ofNat 64 rem →
      ∃ sEnd : SuperoptState,
        execFastKeccak keccakF1600FastChunks.flatten (rem * 197) sCur = some sEnd ∧
        sEnd.halted = false ∧
        sEnd.pc = 1185 ∧
        keccakStateOfMem sEnd.mem ctx = keccakRoundsAux (24 - rem) rem (keccakStateOfMem sCur.mem (if (24 - rem) % 2 = 0 then ctx else ctx + 200#64)) ∧
        RcTableAt sEnd.mem (ctx + 400#64) ∧
        (∀ a : BitVec 64, (∀ k : Nat, k < 400 → a ≠ ctx + BitVec.ofNat 64 k) → sEnd.mem a = sCur.mem a) ∧
        sEnd.regs .rdi = ctx + 128#64 ∧
        sEnd.regs .rsp = sCur.regs .rsp ∧
        sEnd.ymms = sCur.ymms := by
    intro rem; induction rem with
    | zero =>
      intro _ sCur hnhC hpcC hrcC hrdiC _ _ _
      simp only [Nat.sub_zero, Nat.zero_mul, ↓reduceIte, show 24 % 2 = 0 by decide, keccakRoundsAux] at *
      exact ⟨sCur, rfl, hnhC, hpcC, rfl, hrcC, fun _ _ => rfl, hrdiC, rfl, rfl⟩
    | succ m ih =>
      intro hm24 sCur hnhC hpcC hrcC hrdiC hrsiC hr14C hr15C
      let r := 24 - (m + 1)
      have hr24 : r < 24 := by omega
      have hpc444 : sCur.pc = 444 := by simpa using hpcC
      have hr15Eq : sCur.regs .r15 = BitVec.ofNat 64 (24 - r) := by
        simpa [show 24 - r = m + 1 by omega] using hr15C
      let srcB := if r % 2 = 0 then ctx else ctx + 200#64
      let dstB := if r % 2 = 0 then ctx + 200#64 else ctx
      have hSD : DisjointSpan srcB 200 dstB 200 := by
        dsimp only [srcB, dstB]; split
        · exact hDisj01
        · exact hDisj10
      have hDRC : DisjointSpan dstB 200 (ctx + 400#64) 192 := by
        dsimp only [dstB]; split
        · exact hDisj1RC
        · exact hDisj0RC
      rcases kOneRound_sound sCur srcB dstB (ctx + 400#64) r hr24 hSD hDRC hrcC hnhC hpc444 hrdiC hrsiC hr14C hr15Eq with
        ⟨sNext, hex1, hnhN, hpcN, hStN, hRcN, hOutN, hRdiN, hRsiN, hR14N, hR15N, hRspN, hYmmN⟩
      have hrSucc : 24 - m = r + 1 := by omega
      have hPar : (if (r + 1) % 2 = 0 then ctx else ctx + 200#64) = dstB ∧
                  (if (r + 1) % 2 = 0 then ctx + 200#64 else ctx) = srcB := by
        dsimp only [srcB, dstB]
        by_cases hp : r % 2 = 0
        · have hp1 : (r + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1]
        · have hp1 : (r + 1) % 2 = 0 := by omega
          simp [hp, hp1]
      have hpcNext : sNext.pc = (if m = 0 then 1185 else 444) := by
        rw [hpcN]
        by_cases hm0 : m = 0
        · simp [hm0, show r + 1 = 24 by omega]
        · simp [hm0, show r + 1 ≠ 24 by omega]
      rcases ih (by omega) sNext hnhN hpcNext hRcN
        (by rw [hrSucc, hPar.1]; exact hRdiN)
        (by rw [hrSucc, hPar.2]; exact hRsiN)
        (by rw [hrSucc]; exact hR14N)
        (by simpa [show 24 - (r + 1) = m by omega] using hR15N) with
        ⟨sEnd, hexRest, hnhE, hpcE, hStE, hRcE, hOutE, hRdiE, hRspE, hYmmE⟩
      refine ⟨sEnd, ?_, hnhE, hpcE, ?_, hRcE, ?_, hRdiE, hRspE.trans hRspN, hYmmE.trans hYmmN⟩
      · have hmul : (m + 1) * 197 = 197 + m * 197 := by omega
        rw [hmul]; exact (execFastKeccak_add _ 197 (m * 197) sCur sNext hex1).trans hexRest
      · rw [hStE, hrSucc, hPar.1, hStN]; rfl
      · intro a ha
        rw [hOutE a ha]
        apply hOutN a
        intro k hk
        dsimp only [dstB]
        split
        · rw [bv64_add_ofNat_assoc]; exact ha (200 + k) (by omega)
        · exact ha k (by omega)
  have h328Eq : ctx + 328#64 = (ctx + 200#64) + 128#64 := by rw [bv64_add_ofNat_assoc]
  rcases hLoop 24 (by decide) sP4 hnh rfl hrc
    (by simp [sP4, rg4, rg3, updateReg])
    (by simp [sP4, rg4, rg3, rg2, updateReg, h328Eq])
    (by simp [sP4, rg4, rg3, rg2, rg1, updateReg, BitVec.add_zero])
    (by simp [sP4, rg4, updateReg]) with
    ⟨sEnd, hexL, hnhE, hpcE, hStE, hRcE, hOutE, hRdiE, hRspE, hYmmE⟩
  refine ⟨sEnd, (execFastKeccak_add _ 4 (24 * 197) st sP4 hexPre).trans hexL,
    hnhE, hpcE, ?_, hRcE, hOutE, hRdiE,
    by simpa [sP4, rg4, rg3, rg2, rg1, updateReg] using hRspE, hYmmE⟩
  simpa [keccakF1600] using hStE

/-! ### Section 3.4: End-to-End Hardware Theorems (`op = 1, 2, 3, 4`, Fail-Closed `-1` / `-44`, 5 NIST FIPS 202 KATs) -/

/-- O(1) chaining lemma: avoids ANY kernel `isDefEq` unfolding of `execFastKeccak` on large step counts! -/
private theorem execFastKeccak_chain {code : List UInt8} {n m k : Nat} {st st1 st2 : SuperoptState}
    (h1 : execFastKeccak code n st = some st1)
    (h2 : execFastKeccak code m st1 = some st2)
    (heq : n + m = k := by omega) :
    execFastKeccak code k st = some st2 := by
  rw [← heq]; exact (execFastKeccak_add code n m st st1 h1).trans h2

private theorem execFastKeccak_one {code : List UInt8} {st st1 : SuperoptState}
    (hnh : st.halted = false) (hstep : stepFastKeccak code st = some st1) :
    execFastKeccak code 1 st = some st1 :=
  (execFastKeccak_step_local code 0 st st1 hnh hstep).trans rfl

private theorem keccakState_eq_of_lanes (s1 s2 : KeccakState)
    (h : ∀ i : Nat, i < 25 → keccakGetLane s1 i = keccakGetLane s2 i) : s1 = s2 := by
  cases s1; cases s2
  congr 1
  · exact h  0 (by decide)
  · exact h  1 (by decide)
  · exact h  2 (by decide)
  · exact h  3 (by decide)
  · exact h  4 (by decide)
  · exact h  5 (by decide)
  · exact h  6 (by decide)
  · exact h  7 (by decide)
  · exact h  8 (by decide)
  · exact h  9 (by decide)
  · exact h 10 (by decide)
  · exact h 11 (by decide)
  · exact h 12 (by decide)
  · exact h 13 (by decide)
  · exact h 14 (by decide)
  · exact h 15 (by decide)
  · exact h 16 (by decide)
  · exact h 17 (by decide)
  · exact h 18 (by decide)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact h 21 (by decide)
  · exact h 22 (by decide)
  · exact h 23 (by decide)
  · exact h 24 (by decide)

private theorem keccak_dec_0 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 0 =
      some (.superopt (.linked (.base (.cmpRI8 .rdx (1#8)))), 4) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 0 _ 4 rfl

private theorem keccak_dec_4 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 4 =
      some (.superopt (.linked (.base (.jccRel32 .ne (0x0000052f#32)))), 10) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 4 _ 6 rfl

private def kPermExitHeadInsts : List FastKeccakInst :=
  [ .superopt (.leaDisp .rdi .rdi (.disp8 (128#8))),
    .superopt (.loadMemDisp .u64 .rax .rdi (.disp32 (656#32))),
    .superopt (.linked (.base (.testSelf .rax))) ]

private theorem keccak_match_permExitHead :
    matchFastBlockAt keccakF1600FastChunks.flatten 1185 kPermExitHeadInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1185 kPermExitHeadInsts rfl

private theorem keccak_dec_1199 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 1199 =
      some (.superopt (.linked (.base (.jccRel32 .ne (0x00000075#32)))), 1205) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1199 _ 6 rfl

private theorem keccak_dec_1322 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 1322 =
      some (.superopt (.linked (.base (.cmpRI8 .rax (1#8)))), 1326) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1322 _ 4 rfl

private theorem keccak_dec_1326 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 1326 =
      some (.superopt (.linked (.base (.jccRel32 .eq (0x00000234#32)))), 1332) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1326 _ 6 rfl

private theorem keccak_dec_1332 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 1332 =
      some (.superopt (.linked (.base (.jmpRel32 (0x0000030a#32)))), 1337) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1332 _ 5 rfl

/-- Dispatch at `perm_exit` (`pc 1185`): restores `rdi = ctx`, loads `tag = ctx[656]`:
`tag = 0` -> `pc 1205` (4 steps); `tag = 1` -> `pc 1896` (6 steps); `tag = 2` -> `pc 2115` (7 steps). -/
private theorem kPermExit_sound (st : SuperoptState) (ctx tag : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 1185) (hrdi : st.regs .rdi = ctx + 128#64)
    (htag : readU64 st.mem (ctx + 656#64) = tag) :
    let steps := if tag == 0#64 then 4 else if tag == 1#64 then 6 else 7
    let tgtPc := if tag == 0#64 then 1205 else if tag == 1#64 then 1896 else 2115
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten steps st = some st' ∧
      st'.halted = false ∧
      st'.pc = tgtPc ∧
      st'.regs .rdi = ctx ∧
      st'.regs .rsp = st.regs .rsp ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  intro steps tgtPc
  have hm128 : (ctx + 128#64) + BitVec.signExtend 64 (128#8) = ctx := by
    rw [BitVec.add_assoc, show (128#64 : BitVec 64) + BitVec.signExtend 64 (128#8) = 0#64 from rfl, BitVec.add_zero]
  have h656 : BitVec.signExtend 64 (656#32) = 656#64 := rfl
  let rg1 := updateReg st.regs .rdi ctx
  let rg2 := updateReg rg1 .rax tag
  let s1 : SuperoptState := { st with regs := rg1, pc := 1189, steps := st.steps + 1 }
  let s2 : SuperoptState := { s1 with regs := rg2, pc := 1196, steps := s1.steps + 1 }
  let s3 : SuperoptState := { s2 with flags := flagsOfTest tag, pc := 1199, steps := s2.steps + 1 }
  have hblk : execFastBlock kPermExitHeadInsts st = some s3 := by
    unfold kPermExitHeadInsts
    refine execFastBlock_cons (st1 := s1) (len := 4) rfl hnh
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, hrdi, hm128, hpc, s1, rg1]) (by rw [hpc]) ?_
    refine execFastBlock_cons (st1 := s2) (len := 7) rfl hnh
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s1, s2, rg1, rg2, updateReg, beq_self_eq_true, ↓reduceIte, h656, htag]) rfl ?_
    refine execFastBlock_cons (st1 := s3) (len := 3) rfl hnh
      (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s2, s3, rg2, updateReg, beq_self_eq_true, ↓reduceIte]) rfl rfl
  have hex3 := matchFastBlockAt_sound _ kPermExitHeadInsts st s3 (hpc ▸ keccak_match_permExitHead) hblk
  have hT1322 : applyRel32 1205 (0x00000075#32) = some 1322 := rfl
  by_cases ht0 : tag = 0#64
  · subst ht0
    let s4 : SuperoptState := { s3 with pc := 1205, steps := s3.steps + 1 }
    have hs4 : stepFastKeccak keccakF1600FastChunks.flatten s3 = some s4 := by
      unfold stepFastKeccak
      simp only [s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1199, stepFastKeccakInst,
        stepSuperoptInst, stepBaseInst, evalCond, flagsOfTest, beq_self_eq_true, Bool.not_true, s4]
    have hex4 : execFastKeccak keccakF1600FastChunks.flatten 4 st = some s4 :=
      (execFastKeccak_add _ 3 1 st s3 hex3).trans ((execFastKeccak_step_local _ 0 s3 s4 hnh hs4).trans rfl)
    refine ⟨s4, by simpa [steps] using hex4, hnh, by simp [tgtPc, s4],
      by simp [s4, s3, s2, rg2, rg1, updateReg], by simp [s4, s3, s2, rg2, rg1, updateReg], rfl, rfl⟩
  · have ht0B : (tag == 0#64) = false := beq_false_of_ne ht0
    let s4 : SuperoptState := { s3 with pc := 1322, steps := s3.steps + 1 }
    have hs4 : stepFastKeccak keccakF1600FastChunks.flatten s3 = some s4 := by
      unfold stepFastKeccak
      simp only [s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1199, stepFastKeccakInst,
        stepSuperoptInst, stepBaseInst, evalCond, flagsOfTest, ht0B, Bool.not_false, hT1322, Option.getD_some, s4]
    have hex4 : execFastKeccak keccakF1600FastChunks.flatten 4 st = some s4 :=
      (execFastKeccak_add _ 3 1 st s3 hex3).trans ((execFastKeccak_step_local _ 0 s3 s4 hnh hs4).trans rfl)
    let s5 : SuperoptState := { s4 with flags := flagsOfSub tag 1#64, pc := 1326, steps := s4.steps + 1 }
    have hs5 : stepFastKeccak keccakF1600FastChunks.flatten s4 = some s5 := by
      unfold stepFastKeccak
      simp only [s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1322, stepFastKeccakInst,
        stepSuperoptInst, stepBaseInst, rg2, updateReg, beq_self_eq_true, show BitVec.signExtend 64 (1#8) = 1#64 from rfl, s5]
    have hex5 : execFastKeccak keccakF1600FastChunks.flatten 5 st = some s5 :=
      (execFastKeccak_add _ 4 1 st s4 hex4).trans ((execFastKeccak_step_local _ 0 s4 s5 hnh hs5).trans rfl)
    have hT1896 : applyRel32 1332 (0x00000234#32) = some 1896 := rfl
    have hT2115 : applyRel32 1337 (0x0000030a#32) = some 2115 := rfl
    by_cases ht1 : tag = 1#64
    · subst ht1
      let s6 : SuperoptState := { s5 with pc := 1896, steps := s5.steps + 1 }
      have hs6 : stepFastKeccak keccakF1600FastChunks.flatten s5 = some s6 := by
        unfold stepFastKeccak
        simp only [s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1326, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, evalCond, flagsOfSub, BitVec.sub_self, beq_self_eq_true, hT1896, Option.getD_some, s6]
      have hex6 : execFastKeccak keccakF1600FastChunks.flatten 6 st = some s6 :=
        (execFastKeccak_add _ 5 1 st s5 hex5).trans ((execFastKeccak_step_local _ 0 s5 s6 hnh hs6).trans rfl)
      refine ⟨s6, by simpa [steps, ht0B] using hex6, hnh, by simp [tgtPc, ht0B, s6],
        by simp [s6, s5, s4, s3, s2, rg2, rg1, updateReg], by simp [s6, s5, s4, s3, s2, rg2, rg1, updateReg], rfl, rfl⟩
    · have ht1B : (tag == 1#64) = false := beq_false_of_ne ht1
      have hsubNe : (tag - 1#64 == 0#64) = false := beq_false_of_ne (fun h => ht1 (by
        have := congrArg (· + 1#64) h; simpa [BitVec.sub_add_cancel] using this))
      let s6 : SuperoptState := { s5 with pc := 1332, steps := s5.steps + 1 }
      have hs6 : stepFastKeccak keccakF1600FastChunks.flatten s5 = some s6 := by
        unfold stepFastKeccak
        simp only [s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1326, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, evalCond, flagsOfSub, ht1B, s6]
      let s7 : SuperoptState := { s6 with pc := 2115, steps := s6.steps + 1 }
      have hs7 : stepFastKeccak keccakF1600FastChunks.flatten s6 = some s7 := by
        unfold stepFastKeccak
        simp only [s6, s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1332, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, hT2115, Option.getD_some, s7]
      have hex6 : execFastKeccak keccakF1600FastChunks.flatten 6 st = some s6 :=
        (execFastKeccak_add _ 5 1 st s5 hex5).trans ((execFastKeccak_step_local _ 0 s5 s6 hnh hs6).trans rfl)
      have hex7 : execFastKeccak keccakF1600FastChunks.flatten 7 st = some s7 :=
        (execFastKeccak_add _ 6 1 st s6 hex6).trans ((execFastKeccak_step_local _ 0 s6 s7 hnh hs7).trans rfl)
      refine ⟨s7, by simpa [steps, ht0B, ht1B] using hex7, hnh, by simp [tgtPc, ht0B, ht1B, s7],
        by simp [s7, s6, s5, s4, s3, s2, rg2, rg1, updateReg], by simp [s7, s6, s5, s4, s3, s2, rg2, rg1, updateReg], rfl, rfl⟩

private def kOp1SaveInsts : List FastKeccakInst :=
  [ .superopt (.storeMemDisp .u64 .rdi (.disp32 (600#32)) .rdi),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (608#32)) .rsi),
    .superopt (.linked (.base (.xorSelf32 .rax))),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (656#32)) .rax) ]

private theorem keccak_match_op1Save :
    matchFastBlockAt keccakF1600FastChunks.flatten 20 kOp1SaveInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 20 kOp1SaveInsts rfl

private def kOp1OutSetupInsts : List FastKeccakInst :=
  [ .superopt (.loadMemDisp .u64 .rsi .rdi (.disp32 (608#32))),
    .superopt (.leaDisp .rsi .rsi (.disp32 (1024#32))) ]

private theorem keccak_match_op1OutSetup :
    matchFastBlockAt keccakF1600FastChunks.flatten 1205 kOp1OutSetupInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1205 kOp1OutSetupInsts rfl

private theorem keccak_dec_1306 :
    decodeFastKeccakAt keccakF1600FastChunks.flatten 1306 =
      some (.superopt (.linked (.base (.movImm32Z .rax (200#32)))), 1311) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1306 _ 5 rfl

/-- Helper: `ctx[0..1024)` and `io[0..2048)` are disjoint from the 48-byte push frame `[rsp0 - 48, rsp0)`. -/
private theorem kCtxIoDisjFromStack48
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (hstack : 56 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600FastEntryPre init writable) :
    (∀ (k : Nat), k < 1024 → ∀ (j : Nat), j < 48 →
      init.rdi + BitVec.ofNat 64 k ≠ (init.rsp0 - 48#64) + BitVec.ofNat 64 j) ∧
    (∀ (k : Nat), k < 2048 → ∀ (j : Nat), j < 48 →
      init.rsi + BitVec.ofNat 64 k ≠ (init.rsp0 - 48#64) + BitVec.ofNat 64 j) ∧
    (∀ (k : Nat), k < 1024 → ¬ inStackRegion init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k)) ∧
    (∀ (k : Nat), k < 2048 → ¬ inStackRegion init.rsp0 stackLimit (init.rsi + BitVec.ofNat 64 k)) := by
  have hctxSpan : inAnyRangeSpanB init.rdi 1024 writable = true := by
    have hw := hpre.2.1 (0, 1024) (by simp [keccakF1600FastEntryPre])
    rcases hw.2.2.2 with h0 | hsp
    · exact absurd h0 (by decide)
    · simpa [X86_64CallLinkSem.argAt4] using hsp
  have hioSpan : inAnyRangeSpanB init.rsi 2048 writable = true := by
    have hw := hpre.2.1 (1, 2048) (by simp [keccakF1600FastEntryPre])
    rcases hw.2.2.2 with h0 | hsp
    · exact absurd h0 (by decide)
    · simpa [X86_64CallLinkSem.argAt4] using hsp
  have hctxNS : ∀ k < 1024, ¬ inStackRegion init.rsp0 stackLimit (init.rdi + BitVec.ofNat 64 k) :=
    fun k hk => span_not_in_stack_of_disjoint init.rsp0 stackLimit init.readable writable hdisj init.rdi 1024 (by decide) hctxSpan k hk
  have hioNS : ∀ k < 2048, ¬ inStackRegion init.rsp0 stackLimit (init.rsi + BitVec.ofNat 64 k) :=
    fun k hk => span_not_in_stack_of_disjoint init.rsp0 stackLimit init.readable writable hdisj init.rsi 2048 (by decide) hioSpan k hk
  have hFrameIn : ∀ j < 48, inStackRegion init.rsp0 stackLimit ((init.rsp0 - 48#64) + BitVec.ofNat 64 j) := by
    intro j hj
    refine ⟨stackLimit - 48 + j, by omega, ?_⟩
    have hlim64 : stackLimit + 8 < 2 ^ 64 := hdisj.1
    calc (init.rsp0 - 48#64) + BitVec.ofNat 64 j
        = init.rsp0 - BitVec.ofNat 64 (48 - j) := (bv64_sub_eq_add_sub48 init.rsp0 j (by omega)).symm
      _ = init.rsp0 - BitVec.ofNat 64 stackLimit + BitVec.ofNat 64 (stackLimit - 48 + j) := by
          have heq : BitVec.ofNat 64 stackLimit = BitVec.ofNat 64 (48 - j) + BitVec.ofNat 64 (stackLimit - 48 + j) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : stackLimit < 2 ^ 64), Nat.mod_eq_of_lt (by omega : stackLimit - 48 + j < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 48 - j < 2 ^ 64)]; omega
          rw [heq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact ⟨fun k hk j hj heq => hctxNS k hk (heq ▸ hFrameIn j hj),
         fun k hk j hj heq => hioNS k hk (heq ▸ hFrameIn j hj),
         hctxNS, hioNS⟩

private theorem readMem64Le_congr₂ {m1 m2 : Mem} {a1 a2 : BitVec 64}
    (h : ∀ j : Nat, j < 8 → m1 (a1 + BitVec.ofNat 64 j) = m2 (a2 + BitVec.ofNat 64 j)) :
    readMem64Le m1 a1 = readMem64Le m2 a2 := by
  dsimp only [readMem64Le]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- **Flagship Part B Theorem 1 (`keccakF1600_fast_op1_perm_eq`)**:
End-to-end hardware refinement directly on the verbatim 2,232-byte fused register-allocated +
hardware-`rol` + BMI1-`andn` + AVX2 binary `keccakF1600FastChunks.flatten` (`op = 1`, `4,837` steps):
for EVERY arbitrary `(stackMem0 : Mem)` and `(ymms0 : YmmFile)` with `56 ≤ stackLimit`,
computes exact NIST FIPS 202 24-round `keccakF1600 (keccakStateOfMem init.mem0 init.rsi)` into
`io[1024..1224)`, returns `200#64`, preserves ALL 6 System V callee-saved GPRs, preserves
`memFramePreserved` outside `writable`, zeroes upper 128 bits of all 16 YMMs (`vzeroupper`),
and leaves all stack bytes outside `[rsp0 - 48, rsp0)` untouched! -/
theorem keccakF1600_fast_op1_perm_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile)
    (hop : init.rdx = 1#64)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (hstack : keccakF1600FastStaticStackBound ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600FastEntryPre init writable) :
    ∃ (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten 4837
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      post.halted = true ∧
      post.regs .rax = 200#64 ∧
      keccakStateOfMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) (init.rsi + 1024#64) =
        keccakF1600 (keccakStateOfMem init.mem0 init.rsi) ∧
      memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 ∧
      (∀ (r : YmmReg) (bit : Nat), 128 ≤ bit → bit < 256 → (post.ymms r).getLsbD bit = false) := by
  let st0 := initFastAbiState init stackLimit stackMem0 ymms0
  have hstack56 : 56 ≤ stackLimit := hstack
  have hlim64 : stackLimit + 8 < 2 ^ 64 := hdisj.1
  rcases kCtxIoDisjFromStack48 init writable stackLimit hstack56 hdisj hpre with ⟨hCtxF, hIoF, hCtxNS, hIoNS⟩
  -- Step 1..2: cmp rdx, 1; jne check_op2 (not taken)
  let s1 : SuperoptState := { st0 with flags := flagsOfSub 1#64 1#64, pc := 4, steps := 1 }
  let s2 : SuperoptState := { s1 with pc := 10, steps := 2 }
  have hs1 : stepFastKeccak keccakF1600FastChunks.flatten st0 = some s1 := by
    unfold stepFastKeccak
    simp only [st0, initFastAbiState, keccak_dec_0, stepFastKeccakInst, stepSuperoptInst, stepBaseInst,
      hop, show BitVec.signExtend 64 (1#8) = 1#64 from rfl, Bool.false_eq_true, ↓reduceIte, s1]
  have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
    unfold stepFastKeccak
    simp only [s1, st0, initFastAbiState, keccak_dec_4, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond,
      flagsOfSub, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, s2]
  have hex2 : execFastKeccak keccakF1600FastChunks.flatten 2 st0 = some s2 :=
    execFastKeccak_chain (execFastKeccak_one rfl hs1) (execFastKeccak_one rfl hs2) rfl
  -- Step 3..8: push 6 callee-saved regs (pc 10 -> 20)
  rcases kPushCallee_sound 10 keccak_match_op1Push s2 init.rsp0 rfl rfl (by simp [s2, s1, st0, initFastAbiState]) with
    ⟨s3, hexPush, hnh3, hpc3, hrsp3, ho3, hy3, hbx3, hbp3, h12_3, h13_3, h14_3, h15_3, hOut3⟩
  have hex8 : execFastKeccak keccakF1600FastChunks.flatten 8 st0 = some s3 := execFastKeccak_chain hex2 hexPush rfl
  -- Step 9..12: save ctx[600]=ctx, ctx[608]=io, ctx[656]=0 (pc 20 -> 43)
  have h3rdi : s3.regs .rdi = init.rdi := by rw [ho3 .rdi (by decide)]; simp [s2, s1, st0, initFastAbiState]
  have h3rsi : s3.regs .rsi = init.rsi := by rw [ho3 .rsi (by decide)]; simp [s2, s1, st0, initFastAbiState]
  let mS1 := writeU64 s3.mem (init.rdi + 600#64) init.rdi
  let mS2 := writeU64 mS1    (init.rdi + 608#64) init.rsi
  let mS3 := writeU64 mS2    (init.rdi + 656#64) 0#64
  let s4a : SuperoptState := { s3  with mem := mS1, pc := 27, steps := s3.steps + 1 }
  let s4b : SuperoptState := { s4a with mem := mS2, pc := 34, steps := s4a.steps + 1 }
  let s4c : SuperoptState := { s4b with regs := updateReg s3.regs .rax 0#64, flags := flagsOfTest 0#64, pc := 36, steps := s4b.steps + 1 }
  let s4  : SuperoptState := { s4c with mem := mS3, pc := 43, steps := s4c.steps + 1 }
  have h600 : BitVec.signExtend 64 (600#32) = 600#64 := rfl
  have h608 : BitVec.signExtend 64 (608#32) = 608#64 := rfl
  have h656 : BitVec.signExtend 64 (656#32) = 656#64 := rfl
  have hSaveBlk : execFastBlock kOp1SaveInsts s3 = some s4 := by
    unfold kOp1SaveInsts
    refine execFastBlock_cons (st1 := s4a) (len := 7) rfl hnh3
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, h3rdi, h600, hpc3, s4a, mS1]) (by rw [hpc3]) ?_
    refine execFastBlock_cons (st1 := s4b) (len := 7) rfl hnh3
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, s4a, s4b, h3rdi, h3rsi, h608, mS2]) rfl ?_
    refine execFastBlock_cons (st1 := s4c) (len := 2) rfl hnh3
      (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s4b, s4a, s4c]) rfl ?_
    refine execFastBlock_cons (st1 := s4) (len := 7) rfl hnh3
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, s4c, s4b, s4a, s4, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte, h3rdi, h656, mS3]) rfl rfl
  have hex12 : execFastKeccak keccakF1600FastChunks.flatten 12 st0 = some s4 :=
    execFastKeccak_chain hex8 (matchFastBlockAt_sound _ kOp1SaveInsts s3 s4 (hpc3 ▸ keccak_match_op1Save) hSaveBlk) rfl
  -- Step 13..27: AVX2 copy 200 B io -> ctx (pc 43 -> 130)
  have hDisjCtxIo200 : DisjointSpan init.rdi 200 init.rsi 200 := fun i j hi hj => hdisjBuf i j (by omega) (by omega)
  rcases kAvx2Copy200_sound .rdi .rsi (Or.inl ⟨rfl, rfl⟩) 43 keccak_match_op1CopyIn s4 init.rdi init.rsi hDisjCtxIo200
    hnh3 rfl (by simp [s4, s4c, updateReg, h3rdi]) (by simp [s4, s4c, updateReg, h3rsi]) with
    ⟨s5, hexCopyIn, hnh5, hpc5, hCopyIn, hOut5, ho5, _⟩
  have hex27 : execFastKeccak keccakF1600FastChunks.flatten 27 st0 = some s5 := execFastKeccak_chain hex12 hexCopyIn rfl
  -- Step 28..76: RC table init (pc 130 -> 417)
  have h5rdi : s5.regs .rdi = init.rdi := by rw [ho5 .rdi (by decide)]; simp [s4, s4c, updateReg, h3rdi]
  have h5rsp : s5.regs .rsp = init.rsp0 - 48#64 := by rw [ho5 .rsp (by decide)]; simp [s4, s4c, updateReg, hrsp3]
  rcases kRcInit_sound 130 keccak_match_op1RcInit s5 init.rdi hnh5 hpc5 h5rdi with
    ⟨s6, hexRc, hnh6, hpc6, hRc6, hOut6, h6rdi, h6rsp, _⟩
  have hex76 : execFastKeccak keccakF1600FastChunks.flatten 76 st0 = some s6 := execFastKeccak_chain hex27 hexRc rfl
  -- Step 77..4808: 24-round fused Keccak-f[1600] (pc 417 -> 1185)
  rcases kPerm24_sound s6 init.rdi hRc6 hnh6 hpc6 h6rdi with
    ⟨s7, hexPerm, hnh7, hpc7, hPerm7, _, hOut7, h7rdi, h7rsp, _⟩
  have hex4808 : execFastKeccak keccakF1600FastChunks.flatten 4808 st0 = some s7 := execFastKeccak_chain hex76 hexPerm rfl
  -- Helper: ctx[600..664) untouched since s4!
  have hCtxMetaPres : ∀ (off : Nat), 600 ≤ off → off + 8 ≤ 664 → readU64 s7.mem (init.rdi + BitVec.ofNat 64 off) = readU64 s4.mem (init.rdi + BitVec.ofNat 64 off) := by
    intro off h1 h2
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by
      rw [hOut7 _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
          hOut6 _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
          hOut5 _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))])
  have hTag7 : readU64 s7.mem (init.rdi + 656#64) = 0#64 := by
    rw [hCtxMetaPres 656 (by decide) (by decide)]
    dsimp only [s4, mS3]; rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
  have hIo7 : readU64 s7.mem (init.rdi + 608#64) = init.rsi := by
    rw [hCtxMetaPres 608 (by decide) (by decide)]
    dsimp only [s4, mS3, mS2]
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
        readMem64Le_congr (fun j hj => writeMem64Le_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
        ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
  -- Step 4809..4812: perm_exit (pc 1185 -> 1205)
  rcases kPermExit_sound s7 init.rdi 0#64 hnh7 hpc7 h7rdi hTag7 with
    ⟨s8, hexExit, hnh8, hpc8, h8rdi, h8rsp, h8mem, _⟩
  have hpc8' : s8.pc = 1205 := by simpa using hpc8
  have hex4812 : execFastKeccak keccakF1600FastChunks.flatten 4812 st0 = some s8 :=
    execFastKeccak_chain hex4808 (by simpa using hexExit) rfl
  -- Step 4813..4814: load rsi=[rdi+608], lea rsi=[rsi+1024] (pc 1205 -> 1219)
  let s9a : SuperoptState := { s8  with regs := updateReg s8.regs .rsi init.rsi, pc := 1212, steps := s8.steps + 1 }
  let s9  : SuperoptState := { s9a with regs := updateReg s9a.regs .rsi (init.rsi + 1024#64), pc := 1219, steps := s9a.steps + 1 }
  have h1024 : BitVec.signExtend 64 (1024#32) = 1024#64 := rfl
  have hOutSetupBlk : execFastBlock kOp1OutSetupInsts s8 = some s9 := by
    unfold kOp1OutSetupInsts
    refine execFastBlock_cons (st1 := s9a) (len := 7) rfl hnh8
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, h8rdi, h608, h8mem, hIo7, hpc8', s9a]) (by rw [hpc8']) ?_
    refine execFastBlock_cons (st1 := s9) (len := 7) rfl hnh8
      (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, s9a, s9, updateReg, beq_self_eq_true, ↓reduceIte, h1024]) rfl rfl
  have hex4814 : execFastKeccak keccakF1600FastChunks.flatten 4814 st0 = some s9 :=
    execFastKeccak_chain hex4812 (matchFastBlockAt_sound _ kOp1OutSetupInsts s8 s9 (hpc8' ▸ keccak_match_op1OutSetup) hOutSetupBlk) rfl
  -- Step 4815..4829: AVX2 copy 200 B ctx -> io+1024 (pc 1219 -> 1306)
  have hDisjOutCtx : DisjointSpan (init.rsi + 1024#64) 200 init.rdi 200 := fun i j hi hj heq => by
    rw [bv64_add_ofNat_assoc] at heq; exact hdisjBuf j (1024 + i) (by omega) (by omega) heq.symm
  rcases kAvx2Copy200_sound .rsi .rdi (Or.inr ⟨rfl, rfl⟩) 1219 keccak_match_op1CopyOut s9 (init.rsi + 1024#64) init.rdi hDisjOutCtx
    hnh8 rfl (by simp [s9, updateReg]) (by simp [s9, s9a, updateReg, h8rdi]) with
    ⟨s10, hexCopyOut, hnh10, hpc10, hCopyOut, hOut10, ho10, ⟨y10, hy10⟩⟩
  have hex4829 : execFastKeccak keccakF1600FastChunks.flatten 4829 st0 = some s10 := execFastKeccak_chain hex4814 hexCopyOut rfl
  -- Step 4830: mov eax, 200 (pc 1306 -> 1311)
  let s11 : SuperoptState := { s10 with regs := updateReg s10.regs .rax 200#64, pc := 1311, steps := s10.steps + 1 }
  have hs11 : stepFastKeccak keccakF1600FastChunks.flatten s10 = some s11 := by
    unfold stepFastKeccak
    have hpc10' : s10.pc = 1306 := hpc10
    simp only [hnh10, Bool.false_eq_true, ↓reduceIte, hpc10', keccak_dec_1306, stepFastKeccakInst, stepSuperoptInst, stepBaseInst,
      show BitVec.zeroExtend 64 (200#32) = 200#64 from rfl, s11]
  have hex4830 : execFastKeccak keccakF1600FastChunks.flatten 4830 st0 = some s11 :=
    execFastKeccak_chain hex4829 (execFastKeccak_one hnh10 hs11) rfl
  -- Step 4831..4837: pop 6 callee-saved regs + ret (pc 1311 -> halted)
  have h11rsp : s11.regs .rsp = init.rsp0 - 48#64 := by
    simp only [s11, updateReg, show (Gpr.rsp == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [ho10 .rsp (by decide)]; simp [s9, s9a, updateReg, h8rsp, h7rsp, h6rsp, h5rsp]
  rcases kPopCalleeRet_sound 1311 keccak_match_op1PopRet s11 init.rsp0 hnh10 rfl h11rsp with
    ⟨sF, hexPop, hhaltF, hraxF, hrspF, h15F, h14F, h13F, h12F, hbpF, hbxF, hmemF, hymmF⟩
  have hex4837 : execFastKeccak keccakF1600FastChunks.flatten 4837 st0 = some sF := execFastKeccak_chain hex4830 hexPop rfl
  -- Memory preservation helper: every write between s3 and sF is in ctx[0..664) ∪ io[1024..1224)!
  have hMemPostS3 : ∀ a : BitVec 64,
      (∀ k < 664, a ≠ init.rdi + BitVec.ofNat 64 k) →
      (∀ k < 200, a ≠ (init.rsi + 1024#64) + BitVec.ofNat 64 k) →
      sF.mem a = s3.mem a := by
    intro a haCtx haIoOut
    rw [hmemF, show s11.mem = s10.mem from rfl, hOut10 a haIoOut, show s9.mem = s8.mem from rfl, h8mem,
        hOut7 a (fun k hk => haCtx k (by omega)),
        hOut6 a (fun k hk => haCtx (400 + k) (by omega)),
        hOut5 a (fun k hk => haCtx k (by omega))]
    dsimp only [s4, mS3, mS2, mS1]
    rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (656 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (608 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (600 + j) (by omega))]
  -- Stack frame reads back exact initial callee-saved regs!
  have hFramePres : ∀ off : Nat, off + 8 ≤ 48 →
      readU64 s11.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off) = readU64 s3.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off) := by
    intro off hoff
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by
      have hEq : s11.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
                 sF.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by rw [hmemF]
      rw [hEq, bv64_add_ofNat_assoc]
      exact hMemPostS3 _
        (fun k hk heq => hCtxF k (by omega) (off + j) (by omega) heq.symm)
        (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hIoF (1024 + k) (by omega) (off + j) (by omega) heq.symm))
  -- Exact FIPS 202 Keccak-f[1600] state equality!
  have hInState : keccakStateOfMem s6.mem init.rdi = keccakStateOfMem init.mem0 init.rsi := by
    apply keccakState_eq_of_lanes; intro i hi
    rw [keccakGetLane_stateOfMem _ _ i hi, keccakGetLane_stateOfMem _ _ i hi]
    congr 1
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr₂ (fun j hj => by
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
      rw [hOut6 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
          hCopyIn (8 * i + j) (by omega)]
      dsimp only [s4, mS3, mS2, mS1]
      rw [writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (656 + c) (8 * i + j) (by omega) (by omega) heq.symm),
          writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (608 + c) (8 * i + j) (by omega) (by omega) heq.symm),
          writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (600 + c) (8 * i + j) (by omega) (by omega) heq.symm),
          hOut3 _ (fun c hc => hIoF (8 * i + j) (by omega) c hc)]
      exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr _ (hIoNS (8 * i + j) (by omega)))
  have hOutState : keccakStateOfMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 sF.mem) (init.rsi + 1024#64) =
      keccakStateOfMem s7.mem init.rdi := by
    apply keccakState_eq_of_lanes; intro i hi
    rw [keccakGetLane_stateOfMem _ _ i hi, keccakGetLane_stateOfMem _ _ i hi]
    congr 1
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr₂ (fun j hj => by
      have hns : ¬ inStackRegion init.rsp0 stackLimit ((init.rsi + 1024#64) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact hIoNS (1024 + (8 * i + j)) (by omega)
      have hb : inStackRegionB init.rsp0 stackLimit ((init.rsi + 1024#64) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = false :=
        Bool.eq_false_iff.mpr (fun h => hns ((inStackRegionB_iff init.rsp0 stackLimit hlim64 _).mp h))
      simp only [unifiedToHeapMem, hb, Bool.false_eq_true, ↓reduceIte]
      rw [hmemF, show s11.mem = s10.mem from rfl, bv64_add_ofNat_assoc,
          hCopyOut (8 * i + j) (by omega), show s9.mem = s8.mem from rfl, h8mem, ← bv64_add_ofNat_assoc])
  -- memFramePreserved outside writable!
  have hFrame : memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 sF.mem) writable := by
    intro a haOut
    have hctxSpan : inAnyRangeSpanB init.rdi 1024 writable = true := by
      have hw := hpre.2.1 (0, 1024) (by simp [keccakF1600FastEntryPre])
      rcases hw.2.2.2 with h0 | hsp; exact absurd h0 (by decide); simpa [X86_64CallLinkSem.argAt4] using hsp
    have hioSpan : inAnyRangeSpanB init.rsi 2048 writable = true := by
      have hw := hpre.2.1 (1, 2048) (by simp [keccakF1600FastEntryPre])
      rcases hw.2.2.2 with h0 | hsp; exact absurd h0 (by decide); simpa [X86_64CallLinkSem.argAt4] using hsp
    have hNotIn : ∀ (base : BitVec 64) (len : Nat), len < 2 ^ 64 → inAnyRangeSpanB base len writable = true →
        ∀ k < len, a ≠ base + BitVec.ofNat 64 k := by
      intro base len hlen hsp k hk heq
      rcases NobleMemSem.inAnyRangeSpanB_exists hsp with ⟨r, hrM, hrS⟩
      have hin := NobleMemSem.span_byte_inRange_offset base len k r hlen hk hrS
      exact haOut r hrM (heq ▸ hin)
    unfold unifiedToHeapMem
    cases hb : inStackRegionB init.rsp0 stackLimit a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hns : ¬ inStackRegion init.rsp0 stackLimit a := fun h => by
        have := (inStackRegionB_iff init.rsp0 stackLimit hlim64 a).mpr h; rw [hb] at this; exact Bool.false_ne_true this
      rw [hMemPostS3 a (fun k hk => hNotIn init.rdi 1024 (by decide) hctxSpan k (by omega))
                       (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hNotIn init.rsi 2048 (by decide) hioSpan (1024 + k) (by omega) heq),
          hOut3 a (fun k hk heq => hns (by
            rw [heq]
            refine ⟨stackLimit - 48 + k, by omega, ?_⟩
            calc (init.rsp0 - 48#64) + BitVec.ofNat 64 k
                = init.rsp0 - BitVec.ofNat 64 (48 - k) := (bv64_sub_eq_add_sub48 init.rsp0 k (by omega)).symm
              _ = init.rsp0 - BitVec.ofNat 64 stackLimit + BitVec.ofNat 64 (stackLimit - 48 + k) := by
                  have hlt : BitVec.ofNat 64 stackLimit = BitVec.ofNat 64 (48 - k) + BitVec.ofNat 64 (stackLimit - 48 + k) := by
                    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : stackLimit < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : stackLimit - 48 + k < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 48 - k < 2 ^ 64)]; omega
                  rw [hlt, ← BitVec.sub_sub, BitVec.sub_add_cancel]))]
      exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr a hns
    · simp only [↓reduceIte]
  refine ⟨sF, hex4837, hhaltF, by rw [hraxF]; simp [s11, updateReg],
    by rw [hOutState, hPerm7, hInState], hFrame,
    by rw [hbxF, hFramePres 40 (by decide), hbx3]; simp [s2, s1, st0, initFastAbiState],
    by rw [hbpF, hFramePres 32 (by decide), hbp3]; simp [s2, s1, st0, initFastAbiState],
    by rw [h12F, hFramePres 24 (by decide), h12_3]; simp [s2, s1, st0, initFastAbiState],
    by rw [h13F, hFramePres 16 (by decide), h13_3]; simp [s2, s1, st0, initFastAbiState],
    by rw [h14F, hFramePres  8 (by decide), h14_3]; simp [s2, s1, st0, initFastAbiState],
    by rw [h15F, hFramePres  0 (by decide), h15_3]; simp [s2, s1, st0, initFastAbiState],
    hrspF,
    fun r bit h128 h256 => by
      rw [hymmF, show s11.ymms = s10.ymms from rfl, hy10, vzeroupper_clears_upper128 y10 r bit h256]
      simp [show ¬(bit < 128) by omega]⟩

/-! ### Section 3.5: Sponge Byte Bridges, Absorb/Squeeze Loops (`op = 2, 3, 4`) & Fail-Closed Paths -/

private theorem extractLsb8_zeroExtend_local (b : BitVec 8) :
    (BitVec.zeroExtend 64 b).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 64 by omega]

private theorem extractLsb8_xor_zeroExtend_local (a b : BitVec 8) :
    (BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b).extractLsb' 0 8 = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi, show i < 64 by omega]

private theorem extractLsb8_xor_ofNat_local (a : BitVec 8) (v : BitVec 64) :
    (BitVec.zeroExtend 64 a ^^^ v).extractLsb' 0 8 = a ^^^ v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi, show i < 64 by omega]

private theorem readBytesMem_length (m : Mem) (base : BitVec 64) (off cnt : Nat) :
    (readBytesMem m base off cnt).length = cnt := by
  induction cnt generalizing off with
  | zero => rfl
  | succ k ih => simp [readBytesMem, ih]

private theorem readBytesMem_congr {m1 m2 : Mem} {base : BitVec 64} {off cnt : Nat}
    (h : ∀ j : Nat, j < cnt → m1 (base + BitVec.ofNat 64 (off + j)) = m2 (base + BitVec.ofNat 64 (off + j))) :
    readBytesMem m1 base off cnt = readBytesMem m2 base off cnt := by
  induction cnt generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold readBytesMem
    congr 1
    · exact congrArg UInt8.toNat (h 0 (by omega))
    · exact ih (fun j hj => by simpa [show off + 1 + j = off + (j + 1) by omega] using h (j + 1) (by omega))

private theorem readBytesMem_append (m : Mem) (base : BitVec 64) (off n1 n2 : Nat) :
    readBytesMem m base off (n1 + n2) = readBytesMem m base off n1 ++ readBytesMem m base (off + n1) n2 := by
  induction n1 generalizing off with
  | zero => simp [readBytesMem]
  | succ k ih =>
    rw [show k + 1 + n2 = (k + n2) + 1 by omega]
    simp only [readBytesMem, List.cons_append]
    congr 1
    rw [ih (off + 1), show off + 1 + k = off + (k + 1) by omega]

private theorem readBytesMem_take (m : Mem) (base : BitVec 64) (off cnt k : Nat) (hk : k ≤ cnt) :
    (readBytesMem m base off cnt).take k = readBytesMem m base off k := by
  have hEq : cnt = k + (cnt - k) := by omega
  rw [hEq, readBytesMem_append, List.take_left' (readBytesMem_length m base off k)]

private theorem readBytesMem_drop (m : Mem) (base : BitVec 64) (off cnt k : Nat) (hk : k ≤ cnt) :
    (readBytesMem m base off cnt).drop k = readBytesMem m base (off + k) (cnt - k) := by
  have hEq : cnt = k + (cnt - k) := by omega
  calc (readBytesMem m base off cnt).drop k
      = (readBytesMem m base off (k + (cnt - k))).drop k := by rw [← hEq]
    _ = (readBytesMem m base off k ++ readBytesMem m base (off + k) (cnt - k)).drop k := by rw [readBytesMem_append]
    _ = readBytesMem m base (off + k) (cnt - k) := List.drop_left' (readBytesMem_length m base off k)

private theorem keccakAbsorb_fuel_indep (rate padByte : Nat) (hr : 0 < rate) :
    ∀ (f1 f2 : Nat) (st : KeccakState) (msg : List Nat),
      msg.length < f1 → msg.length < f2 →
      keccakAbsorb rate padByte f1 st msg = keccakAbsorb rate padByte f2 st msg := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h; omega
  | succ n1 ih =>
    intro f2 st msg h1 h2
    cases f2 with
    | zero => omega
    | succ n2 =>
      unfold keccakAbsorb
      split
      · rfl
      · apply ih n2 _ (msg.drop rate)
        · simp only [List.length_drop]; omega
        · simp only [List.length_drop]; omega

private theorem keccakSqueeze_fuel_indep (rate : Nat) (hr : 0 < rate) :
    ∀ (f1 f2 : Nat) (st : KeccakState) (rem : Nat),
      rem < f1 → rem < f2 →
      keccakSqueeze rate f1 st rem = keccakSqueeze rate f2 st rem := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h; omega
  | succ n1 ih =>
    intro f2 st rem h1 h2
    cases f2 with
    | zero => omega
    | succ n2 =>
      unfold keccakSqueeze
      by_cases h0 : rem = 0
      · simp [h0]
      · simp only [beq_iff_eq, h0, ↓reduceIte]
        by_cases hle : rem ≤ rate
        · simp [hle]
        · simp only [hle, ↓reduceIte]
          congr 1; exact ih n2 _ (rem - rate) (by omega) (by omega)

private theorem keccakGetLane_keccakXorLane_local (s : KeccakState) (lane i val : Nat)
    (hl : lane < 25) (hi : i < 25) :
    keccakGetLane (keccakXorLane s lane val) i =
      if i = lane then keccakGetLane s i ^^^ val else keccakGetLane s i := by
  by_cases heq : i = lane
  · subst heq; simp only [↓reduceIte]
    clear hl
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
    | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
    | _ + 25 => omega
  · simp only [heq, ↓reduceIte]
    have hneq : ∀ (a b : Nat), a ≠ b → a < 25 → b < 25 → keccakGetLane (keccakXorLane s b val) a = keccakGetLane s a := by
      intro a b hab ha hb
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
      | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
        match a with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
        | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
          first | rfl | exact absurd rfl hab
        | _ + 25 => omega
      | _ + 25 => omega
    exact hneq i lane heq hi hl

private theorem keccakStateOfMem_xorByte (m : Mem) (ctx : BitVec 64) (pos : Nat) (b : BitVec 8)
    (hpos : pos < 200) :
    keccakStateOfMem (writeU8Bv m (ctx + BitVec.ofNat 64 pos) (readU8Bv m (ctx + BitVec.ofNat 64 pos) ^^^ b)) ctx =
      keccakXorByte (keccakStateOfMem m ctx) pos b.toNat := by
  apply keccakState_eq_of_lanes; intro i hi
  rw [keccakGetLane_stateOfMem _ _ i hi]
  unfold keccakXorByte
  have hlane : pos / 8 < 25 := by omega
  rw [keccakGetLane_keccakXorLane_local _ (pos / 8) i _ hlane hi, keccakGetLane_stateOfMem _ _ i hi]
  by_cases heq : i = pos / 8
  · subst heq; simp only [↓reduceIte]
    rw [Nat.mod_eq_of_lt b.isLt]
    apply Nat.eq_of_testBit_eq; intro bit
    have htb : ∀ (v : BitVec 64) (j : Nat), v.toNat.testBit j = v.getLsbD j := fun _ _ => rfl
    by_cases h64 : bit < 64
    · rw [htb, Nat.testBit_xor, htb, Nat.testBit_shiftLeft]
      have hbyte : ∀ (mem : Mem),
          (readU64 mem (ctx + BitVec.ofNat 64 (8 * (pos / 8)))).getLsbD bit =
          (readU8Bv mem (ctx + BitVec.ofNat 64 (8 * (pos / 8) + bit / 8))).getLsbD (bit % 8) := fun mem => by
        have hx := congrArg (fun v : BitVec 8 => v.getLsbD (bit % 8))
          (readU64_extractByte mem (ctx + BitVec.ofNat 64 (8 * (pos / 8))) (bit / 8) (by omega))
        simp only [BitVec.getLsbD_extractLsb', show bit % 8 < 8 by omega, decide_true, Bool.true_and,
          show 8 * (bit / 8) + bit % 8 = bit by omega, bv64_add_ofNat_assoc] at hx
        exact hx
      rw [hbyte, hbyte]
      by_cases hsame : bit / 8 = pos % 8
      · have haddr : 8 * (pos / 8) + bit / 8 = pos := by omega
        rw [haddr, show readU8Bv (writeU8Bv m (ctx + BitVec.ofNat 64 pos) (readU8Bv m (ctx + BitVec.ofNat 64 pos) ^^^ b))
            (ctx + BitVec.ofNat 64 pos) = readU8Bv m (ctx + BitVec.ofNat 64 pos) ^^^ b by
              simp [readU8Bv, writeU8Bv_apply_eq]]
        rw [BitVec.getLsbD_xor]
        have hge : (pos % 8) * 8 ≤ bit := by omega
        have hsub : bit - (pos % 8) * 8 = bit % 8 := by omega
        have htb8 : b.toNat.testBit (bit % 8) = b.getLsbD (bit % 8) := rfl
        simp [hge, hsub, htb8]
      · have hne : ctx + BitVec.ofNat 64 (8 * (pos / 8) + bit / 8) ≠ ctx + BitVec.ofNat 64 pos :=
          bv64_add_ofNat_ne (by omega) (by omega) (by omega)
        rw [show readU8Bv (writeU8Bv m (ctx + BitVec.ofNat 64 pos) (readU8Bv m (ctx + BitVec.ofNat 64 pos) ^^^ b))
            (ctx + BitVec.ofNat 64 (8 * (pos / 8) + bit / 8)) =
            readU8Bv m (ctx + BitVec.ofNat 64 (8 * (pos / 8) + bit / 8)) by
              unfold readU8Bv; rw [writeU8Bv_apply_ne _ _ _ _ hne]]
        by_cases hge : (pos % 8) * 8 ≤ bit
        · have hge8 : 8 ≤ bit - (pos % 8) * 8 := by omega
          have hz : b.toNat.testBit (bit - (pos % 8) * 8) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge8))
          simp only [hge, decide_true, Bool.true_and, hz, Bool.xor_false]
        · simp only [hge, decide_false, Bool.false_and, Bool.xor_false]
    · have hge64 : 64 ≤ bit := by omega
      have hL : (readU64 (writeU8Bv m (ctx + BitVec.ofNat 64 pos) (readU8Bv m (ctx + BitVec.ofNat 64 pos) ^^^ b))
          (ctx + BitVec.ofNat 64 (8 * (pos / 8)))).toNat.testBit bit = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readU64 _ _).isLt (Nat.pow_le_pow_right (by decide) hge64))
      have hR1 : (readU64 m (ctx + BitVec.ofNat 64 (8 * (pos / 8)))).toNat.testBit bit = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readU64 _ _).isLt (Nat.pow_le_pow_right (by decide) hge64))
      have hR2 : (b.toNat <<< ((pos % 8) * 8)).testBit bit = false := by
        rw [Nat.testBit_shiftLeft]
        have hge8 : 8 ≤ bit - (pos % 8) * 8 := by omega
        have hz : b.toNat.testBit (bit - (pos % 8) * 8) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge8))
        simp [hz]
      rw [Nat.testBit_xor, hL, hR1, hR2]; rfl
  · simp only [heq, ↓reduceIte]
    congr 1
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by
      rw [bv64_add_ofNat_assoc]
      exact writeU8Bv_apply_ne _ _ _ _ (bv64_add_ofNat_ne (by omega) (by omega) (by omega)))

private theorem keccakReadByte_stateOfMem (m : Mem) (ctx : BitVec 64) (pos : Nat) (hpos : pos < 200) :
    keccakReadByte (keccakStateOfMem m ctx) pos = (m (ctx + BitVec.ofNat 64 pos)).toNat := by
  unfold keccakReadByte
  rw [keccakGetLane_stateOfMem m ctx (pos / 8) (by omega)]
  have hex := readU64_extractByte m (ctx + BitVec.ofNat 64 (8 * (pos / 8))) (pos % 8) (by omega)
  rw [bv64_add_ofNat_assoc, show 8 * (pos / 8) + pos % 8 = pos by omega] at hex
  apply Nat.eq_of_testBit_eq; intro bit
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h8 : bit < 8
  · simp only [h8, decide_true, Bool.true_and]
    have hbit := congrArg (fun v : BitVec 8 => v.getLsbD bit) hex
    simp only [BitVec.getLsbD_extractLsb', h8, decide_true, Bool.true_and, readU8Bv] at hbit
    rw [show (pos % 8) * 8 + bit = 8 * (pos % 8) + bit by omega]
    exact hbit
  · simp only [h8, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (m (ctx + BitVec.ofNat 64 pos)).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem keccakXorBytes_append (st : KeccakState) (pos : Nat) (l1 l2 : List Nat) :
    keccakXorBytes st pos (l1 ++ l2) = keccakXorBytes (keccakXorBytes st pos l1) (pos + l1.length) l2 := by
  induction l1 generalizing st pos with
  | nil => simp [keccakXorBytes]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, keccakXorBytes]
    rw [ih, show pos + 1 + bs.length = pos + (bs.length + 1) by omega]

private theorem keccakReadBlockAux_congr (st : KeccakState) (m : Mem) (ctx : BitVec 64)
    (pos cnt : Nat) (h : pos + cnt ≤ 200) (hst : st = keccakStateOfMem m ctx) :
    keccakReadBlockAux st pos cnt = readBytesMem m ctx pos cnt := by
  subst hst
  induction cnt generalizing pos with
  | zero => rfl
  | succ k ih =>
    simp only [keccakReadBlockAux, readBytesMem, keccakReadByte_stateOfMem m ctx pos (by omega)]
    congr 1; exact ih (pos + 1) (by omega)

/-- Shared byte-XOR loop (`pc 1941` with `limReg = .r8`, `pc 2010` with `limReg = .r11`). -/
private def kXorBodyInsts : List FastKeccakInst :=
  [ .superopt (.linked (.base (.movRR .rdx .r10))),
    .superopt (.linked (.base (.aluRR .add .rdx .rcx))),
    .superopt (.linked (.loadMemSub .u8 .rax .rsi .rdx)),
    .superopt (.linked (.loadMemSub .u8 .rbx .rdi .rcx)),
    .superopt (.linked (.base (.aluRR .bxor .rbx .rax))),
    .superopt (.linked (.storeMemSub .u8 .rdi .rcx .rbx)),
    .superopt (.linked (.base (.incReg .rcx))) ]

private theorem keccak_match_fullXorBody :
    matchFastBlockAt keccakF1600FastChunks.flatten 1950 kXorBodyInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1950 kXorBodyInsts rfl

private theorem keccak_match_partXorBody :
    matchFastBlockAt keccakF1600FastChunks.flatten 2019 kXorBodyInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 2019 kXorBodyInsts rfl

private theorem kXorLoop_sound
    (pc0 : Nat) (limReg : Gpr) (hlimR : limReg = .r8 ∨ limReg = .r11)
    (hdecCmp : decodeFastKeccakAt keccakF1600FastChunks.flatten pc0 =
      some (.superopt (.linked (.base (.cmpRR .rcx limReg))), pc0 + 3))
    (hdecJcc : decodeFastKeccakAt keccakF1600FastChunks.flatten (pc0 + 3) =
      some (.superopt (.linked (.base (.jccRel32 .uge (0x0000001f#32)))), pc0 + 9))
    (hmBody : matchFastBlockAt keccakF1600FastChunks.flatten (pc0 + 9) kXorBodyInsts = true)
    (hdecJmp : decodeFastKeccakAt keccakF1600FastChunks.flatten (pc0 + 35) =
      some (.superopt (.linked (.base (.jmpRel32 (0xffffffd8#32)))), pc0 + 40))
    (hTgtExit : applyRel32 (pc0 + 9) (0x0000001f#32) = some (pc0 + 40))
    (hTgtBack : applyRel32 (pc0 + 40) (0xffffffd8#32) = some pc0)
    (ctx io : BitVec 64) (off cnt : Nat)
    (hcnt : cnt ≤ 200) (hoff : off + cnt ≤ 1024)
    (hdisjBuf : DisjointSpan ctx 1024 io 2048)
    (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = pc0)
    (hrdi : st.regs .rdi = ctx) (hrsi : st.regs .rsi = io)
    (hr10 : st.regs .r10 = BitVec.ofNat 64 off)
    (hlim : st.regs limReg = BitVec.ofNat 64 cnt)
    (hrcx : st.regs .rcx = 0#64) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten (cnt * 10 + 2) st = some st' ∧
      st'.halted = false ∧
      st'.pc = pc0 + 40 ∧
      keccakStateOfMem st'.mem ctx =
        keccakXorBytes (keccakStateOfMem st.mem ctx) 0 (readBytesMem st.mem io off cnt) ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ ctx + BitVec.ofNat 64 k) → st'.mem a = st.mem a) ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → st'.regs r = st.regs r) ∧
      st'.ymms = st.ymms := by
  have hlimNe : limReg ≠ .rax ∧ limReg ≠ .rbx ∧ limReg ≠ .rcx ∧ limReg ≠ .rdx := by
    rcases hlimR with rfl | rfl <;> decide
  have hInd : ∀ (rem : Nat), rem ≤ cnt → ∀ (sCur : SuperoptState),
      sCur.halted = false → sCur.pc = pc0 →
      sCur.regs .rdi = ctx → sCur.regs .rsi = io →
      sCur.regs .r10 = BitVec.ofNat 64 off →
      sCur.regs limReg = BitVec.ofNat 64 cnt →
      sCur.regs .rcx = BitVec.ofNat 64 (cnt - rem) →
      ∃ st' : SuperoptState,
        execFastKeccak keccakF1600FastChunks.flatten (rem * 10 + 2) sCur = some st' ∧
        st'.halted = false ∧
        st'.pc = pc0 + 40 ∧
        keccakStateOfMem st'.mem ctx =
          keccakXorBytes (keccakStateOfMem sCur.mem ctx) (cnt - rem) (readBytesMem sCur.mem io (off + (cnt - rem)) rem) ∧
        (∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ ctx + BitVec.ofNat 64 k) → st'.mem a = sCur.mem a) ∧
        (∀ r : Gpr, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → st'.regs r = sCur.regs r) ∧
        st'.ymms = sCur.ymms := by
    intro rem; induction rem with
    | zero =>
      intro _ sCur hnhC hpcC _ _ _ hlimC hrcxC
      have hrcxCnt : sCur.regs .rcx = BitVec.ofNat 64 cnt := by simpa using hrcxC
      let s1 : SuperoptState := { sCur with flags := flagsOfSub (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 cnt), pc := pc0 + 3, steps := sCur.steps + 1 }
      let s2 : SuperoptState := { s1 with pc := pc0 + 40, steps := s1.steps + 1 }
      have hs1 : stepFastKeccak keccakF1600FastChunks.flatten sCur = some s1 := by
        unfold stepFastKeccak
        simp only [hnhC, Bool.false_eq_true, ↓reduceIte, hpcC, hdecCmp, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrcxCnt, hlimC, s1]
      have hcf : (flagsOfSub (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 cnt)).cf = false := by
        simp [flagsOfSub, BitVec.ult]
      have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
        unfold stepFastKeccak
        simp only [s1, hnhC, Bool.false_eq_true, ↓reduceIte, hdecJcc, stepFastKeccakInst, stepSuperoptInst, stepBaseInst,
          evalCond, hcf, Bool.not_false, hTgtExit, Option.getD_some, s2]
      have hex2 : execFastKeccak keccakF1600FastChunks.flatten 2 sCur = some s2 :=
        (execFastKeccak_add _ 1 1 sCur s1 ((execFastKeccak_step_local _ 0 sCur s1 hnhC hs1).trans rfl)).trans
          ((execFastKeccak_step_local _ 0 s1 s2 hnhC hs2).trans rfl)
      exact ⟨s2, by simpa using hex2, hnhC, rfl, by simp [readBytesMem, keccakXorBytes, s2, s1], fun _ _ => rfl, fun _ _ _ _ _ => rfl, rfl⟩
    | succ m ih =>
      intro hm sCur hnhC hpcC hrdiC hrsiC hr10C hlimC hrcxC
      let cur := cnt - (m + 1)
      let s1 : SuperoptState := { sCur with flags := flagsOfSub (BitVec.ofNat 64 cur) (BitVec.ofNat 64 cnt), pc := pc0 + 3, steps := sCur.steps + 1 }
      let s2 : SuperoptState := { s1 with pc := pc0 + 9, steps := s1.steps + 1 }
      have hs1 : stepFastKeccak keccakF1600FastChunks.flatten sCur = some s1 := by
        unfold stepFastKeccak
        simp only [hnhC, Bool.false_eq_true, ↓reduceIte, hpcC, hdecCmp, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrcxC, hlimC, s1, cur]
      have hcf : (flagsOfSub (BitVec.ofNat 64 cur) (BitVec.ofNat 64 cnt)).cf = true := by
        simp only [flagsOfSub, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), decide_eq_true_eq]
        omega
      have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
        unfold stepFastKeccak
        simp only [s1, hnhC, Bool.false_eq_true, ↓reduceIte, hdecJcc, stepFastKeccakInst, stepSuperoptInst, stepBaseInst,
          evalCond, hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, s2]
      have hex2 : execFastKeccak keccakF1600FastChunks.flatten 2 sCur = some s2 :=
        (execFastKeccak_add _ 1 1 sCur s1 ((execFastKeccak_step_local _ 0 sCur s1 hnhC hs1).trans rfl)).trans
          ((execFastKeccak_step_local _ 0 s1 s2 hnhC hs2).trans rfl)
      -- 7-inst body (pc0 + 9 -> pc0 + 35)
      let bIo := readU8Bv sCur.mem (io + BitVec.ofNat 64 (off + cur))
      let bSt := readU8Bv sCur.mem (ctx + BitVec.ofNat 64 cur)
      let vXor : BitVec 64 := BitVec.zeroExtend 64 bSt ^^^ BitVec.zeroExtend 64 bIo
      let mNew := writeU8Bv sCur.mem (ctx + BitVec.ofNat 64 cur) (bSt ^^^ bIo)
      let rg3 := updateReg sCur.regs .rdx (BitVec.ofNat 64 off)
      let rg4 := updateReg rg3 .rdx (BitVec.ofNat 64 (off + cur))
      let rg5 := updateReg rg4 .rax (BitVec.zeroExtend 64 bIo)
      let rg6 := updateReg rg5 .rbx (BitVec.zeroExtend 64 bSt)
      let rg7 := updateReg rg6 .rbx vXor
      let rg9 := updateReg rg7 .rcx (BitVec.ofNat 64 (cur + 1))
      have hAddOC : BitVec.ofNat 64 off + BitVec.ofNat 64 cur = BitVec.ofNat 64 (off + cur) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off + cur < 2 ^ 64)]
      have hIncC : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 64)]
      let s3 : SuperoptState := { s2 with regs := rg3, pc := pc0 + 12, steps := s2.steps + 1 }
      let s4 : SuperoptState := { s3 with regs := rg4, flags := flagsOfTest (BitVec.ofNat 64 (off + cur)), pc := pc0 + 15, steps := s3.steps + 1 }
      let s5 : SuperoptState := { s4 with regs := rg5, pc := pc0 + 20, steps := s4.steps + 1 }
      let s6 : SuperoptState := { s5 with regs := rg6, pc := pc0 + 25, steps := s5.steps + 1 }
      let s7 : SuperoptState := { s6 with regs := rg7, flags := flagsOfTest vXor, pc := pc0 + 28, steps := s6.steps + 1 }
      let s8 : SuperoptState := { s7 with mem := mNew, pc := pc0 + 32, steps := s7.steps + 1 }
      let s9 : SuperoptState := { s8 with regs := rg9, flags := flagsOfTest (BitVec.ofNat 64 (cur + 1)), pc := pc0 + 35, steps := s8.steps + 1 }
      have hBodyBlk : execFastBlock kXorBodyInsts s2 = some s9 := by
        unfold kXorBodyInsts
        refine execFastBlock_cons (st1 := s3) (len := 3) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s2, s1, hr10C, s3, rg3, show pc0 + 9 + 3 = pc0 + 12 by omega]) rfl ?_
        refine execFastBlock_cons (st1 := s4) (len := 3) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, s3, s4, rg3, rg4, updateReg, beq_self_eq_true, show (Gpr.rcx == .rdx) = false by decide, Bool.false_eq_true, ↓reduceIte, hrcxC, cur, hAddOC, show pc0 + 12 + 3 = pc0 + 15 by omega]) rfl ?_
        refine execFastBlock_cons (st1 := s5) (len := 5) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, s4, s3, s2, s1, s5, rg4, rg3, rg5, updateReg, beq_self_eq_true, show (Gpr.rsi == .rdx) = false by decide, Bool.false_eq_true, ↓reduceIte, hrsiC, bIo, readU8Bv, NobleMemSem.readU8, cur, show pc0 + 15 + 5 = pc0 + 20 by omega]) rfl ?_
        refine execFastBlock_cons (st1 := s6) (len := 5) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, s5, s4, s3, s2, s1, s6, rg5, rg4, rg3, rg6, updateReg, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .rdx) = false by decide, show (Gpr.rcx == .rax) = false by decide, show (Gpr.rcx == .rdx) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdiC, hrcxC, bSt, readU8Bv, NobleMemSem.readU8, cur, show pc0 + 20 + 5 = pc0 + 25 by omega]) rfl ?_
        refine execFastBlock_cons (st1 := s7) (len := 3) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, s6, s5, s4, s3, s2, s1, s7, rg6, rg5, rg4, rg3, rg7, updateReg, beq_self_eq_true, show (Gpr.rax == .rbx) = false by decide, Bool.false_eq_true, ↓reduceIte, vXor, show pc0 + 25 + 3 = pc0 + 28 by omega]) rfl ?_
        refine execFastBlock_cons (st1 := s8) (len := 4) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth, writeStoreWidth, s7, s6, s5, s4, s3, s2, s1, s8, rg7, rg6, rg5, rg4, rg3, updateReg, beq_self_eq_true, show (Gpr.rdi == .rbx) = false by decide, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .rdx) = false by decide, show (Gpr.rcx == .rbx) = false by decide, show (Gpr.rcx == .rax) = false by decide, show (Gpr.rcx == .rdx) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdiC, hrcxC, vXor, extractLsb8_xor_zeroExtend_local, mNew, writeU8Bv, NobleMemSem.writeU8, cur, show pc0 + 28 + 4 = pc0 + 32 by omega]) rfl ?_
        refine execFastBlock_cons (st1 := s9) (len := 3) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s8, s7, s6, s5, s4, s3, s2, s1, s9, rg7, rg6, rg5, rg4, rg3, rg9, updateReg, show (Gpr.rcx == .rbx) = false by decide, show (Gpr.rcx == .rax) = false by decide, show (Gpr.rcx == .rdx) = false by decide, Bool.false_eq_true, ↓reduceIte, hrcxC, cur, hIncC, show pc0 + 32 + 3 = pc0 + 35 by omega]) rfl rfl
      have hex9 := (execFastKeccak_add _ 2 7 sCur s2 hex2).trans (matchFastBlockAt_sound _ kXorBodyInsts s2 s9 hmBody hBodyBlk)
      -- jmp back (pc0 + 35 -> pc0)
      let s10 : SuperoptState := { s9 with pc := pc0, steps := s9.steps + 1 }
      have hs10 : stepFastKeccak keccakF1600FastChunks.flatten s9 = some s10 := by
        unfold stepFastKeccak
        simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, hnhC, Bool.false_eq_true, ↓reduceIte, hdecJmp,
          stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hTgtBack, Option.getD_some, s10]
      have hex10 : execFastKeccak keccakF1600FastChunks.flatten 10 sCur = some s10 :=
        (execFastKeccak_add _ 9 1 sCur s9 hex9).trans ((execFastKeccak_step_local _ 0 s9 s10 hnhC hs10).trans rfl)
      have hPres9 : ∀ r : Gpr, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → s10.regs r = sCur.regs r := fun r h1 h2 h3 h4 => by
        simp [s10, s9, rg9, rg7, rg6, rg5, rg4, rg3, updateReg, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
      rcases ih (by omega) s10 hnhC rfl
        (by rw [hPres9 .rdi (by decide) (by decide) (by decide) (by decide), hrdiC])
        (by rw [hPres9 .rsi (by decide) (by decide) (by decide) (by decide), hrsiC])
        (by rw [hPres9 .r10 (by decide) (by decide) (by decide) (by decide), hr10C])
        (by rw [hPres9 limReg hlimNe.1 hlimNe.2.1 hlimNe.2.2.1 hlimNe.2.2.2, hlimC])
        (by simp [s10, s9, rg9, updateReg, show cnt - m = cur + 1 by omega]) with
        ⟨st', hexRest, hnh', hpc', hSt', hOut', ho', hy'⟩
      have hMul : (m + 1) * 10 + 2 = 10 + (m * 10 + 2) := by omega
      have hReadTail : readBytesMem s10.mem io (off + (cnt - m)) m = readBytesMem sCur.mem io (off + cur + 1) m := by
        rw [show off + (cnt - m) = off + cur + 1 by omega]
        apply readBytesMem_congr; intro j hj
        dsimp only [s10, s9, s8, mNew]
        exact writeU8Bv_apply_ne _ _ _ _ (fun heq => hdisjBuf cur (off + cur + 1 + j) (by omega) (by omega) heq.symm)
      refine ⟨st', by rw [hMul]; exact (execFastKeccak_add _ 10 (m * 10 + 2) sCur s10 hex10).trans hexRest,
        hnh', hpc', ?_, ?_, fun r h1 h2 h3 h4 => (ho' r h1 h2 h3 h4).trans (hPres9 r h1 h2 h3 h4), hy'⟩
      · rw [hSt', hReadTail]
        have hStepSt : keccakStateOfMem s10.mem ctx = keccakXorByte (keccakStateOfMem sCur.mem ctx) cur bIo.toNat :=
          keccakStateOfMem_xorByte sCur.mem ctx cur bIo (by omega)
        rw [hStepSt, show cnt - m = cur + 1 by omega]
        simp only [readBytesMem, keccakXorBytes, bIo, readU8Bv, UInt8.toNat_toBitVec, cur]
      · intro a ha
        rw [hOut' a ha]
        dsimp only [s10, s9, s8, mNew]
        exact writeU8Bv_apply_ne _ _ _ _ (ha cur (by omega))
  simpa using hInd cnt (Nat.le_refl cnt) st hnh hpc hrdi hrsi hr10 hlim (by simpa using hrcx)

/-- Sponge context metadata predicate stored at `ctx[600..656)`. -/
private def SpongeMetaAt (m : Mem) (ctx io : BitVec 64) (rate padByte outLen msgLen : Nat) : Prop :=
  readU64 m (ctx + 600#64) = ctx ∧
  readU64 m (ctx + 608#64) = io ∧
  readU64 m (ctx + 616#64) = BitVec.ofNat 64 rate ∧
  readU64 m (ctx + 624#64) = BitVec.ofNat 64 padByte ∧
  readU64 m (ctx + 632#64) = BitVec.ofNat 64 outLen ∧
  readU64 m (ctx + 640#64) = BitVec.ofNat 64 msgLen

private theorem spongeMeta_of_out {m1 m2 : Mem} {ctx io : BitVec 64} {rate padByte outLen msgLen : Nat}
    (h : SpongeMetaAt m1 ctx io rate padByte outLen msgLen)
    (hpres : ∀ off : Nat, 600 ≤ off → off < 648 → m2 (ctx + BitVec.ofNat 64 off) = m1 (ctx + BitVec.ofNat 64 off)) :
    SpongeMetaAt m2 ctx io rate padByte outLen msgLen := by
  have hU : ∀ off : Nat, 600 ≤ off → off + 8 ≤ 648 →
      readU64 m2 (ctx + BitVec.ofNat 64 off) = readU64 m1 (ctx + BitVec.ofNat 64 off) := fun off h1 h2 => by
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by rw [bv64_add_ofNat_assoc]; exact hpres (off + j) (by omega) (by omega))
  exact ⟨(hU 600 (by decide) (by decide)).trans h.1,
         (hU 608 (by decide) (by decide)).trans h.2.1,
         (hU 616 (by decide) (by decide)).trans h.2.2.1,
         (hU 624 (by decide) (by decide)).trans h.2.2.2.1,
         (hU 632 (by decide) (by decide)).trans h.2.2.2.2.1,
         (hU 640 (by decide) (by decide)).trans h.2.2.2.2.2⟩

private theorem rcTable_of_out {m1 m2 : Mem} {ctx : BitVec 64}
    (h : RcTableAt m1 (ctx + 400#64))
    (hpres : ∀ k : Nat, k < 192 → m2 (ctx + BitVec.ofNat 64 (400 + k)) = m1 (ctx + BitVec.ofNat 64 (400 + k))) :
    RcTableAt m2 (ctx + 400#64) := by
  intro i hi
  rw [← readMem64Le_eq_readU64]
  exact (readMem64Le_congr (fun j hj => by
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
    exact hpres (8 * i + j) (by omega))).trans ((readMem64Le_eq_readU64 _ _).trans (h i hi))

private def kAbsHeadInsts : List FastKeccakInst :=
  [ .superopt (.loadMemDisp .u64 .rsi .rdi (.disp32 (608#32))),
    .superopt (.loadMemDisp .u64 .r8  .rdi (.disp32 (616#32))),
    .superopt (.loadMemDisp .u64 .r9  .rdi (.disp32 (640#32))),
    .superopt (.loadMemDisp .u64 .r10 .rdi (.disp32 (648#32))),
    .superopt (.linked (.base (.movRR .r11 .r9))),
    .superopt (.linked (.base (.aluRR .sub .r11 .r10))),
    .superopt (.linked (.base (.cmpRR .r11 .r8))) ]

private theorem keccak_match_absHead : matchFastBlockAt keccakF1600FastChunks.flatten 1896 kAbsHeadInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1896 kAbsHeadInsts rfl
private theorem keccak_dec_1933 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1933 = some (.superopt (.linked (.base (.jccRel32 .ult (0x00000045#32)))), 1939) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1933 _ 6 rfl
private theorem keccak_dec_1939 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1939 = some (.superopt (.linked (.base (.xorSelf32 .rcx))), 1941) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1939 _ 2 rfl
private theorem keccak_dec_1941 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1941 = some (.superopt (.linked (.base (.cmpRR .rcx .r8))), 1944) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1941 _ 3 rfl
private theorem keccak_dec_1944 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1944 = some (.superopt (.linked (.base (.jccRel32 .uge (0x0000001f#32)))), 1950) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1944 _ 6 rfl
private theorem keccak_dec_1976 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1976 = some (.superopt (.linked (.base (.jmpRel32 (0xffffffd8#32)))), 1981) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1976 _ 5 rfl

private def kAbsFullDoneInsts : List FastKeccakInst :=
  [ .superopt (.linked (.base (.aluRR .add .r10 .r8))),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (648#32)) .r10),
    .superopt (.linked (.base (.movImm32Z .rax (1#32)))),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (656#32)) .rax) ]

private theorem keccak_match_absFullDone : matchFastBlockAt keccakF1600FastChunks.flatten 1981 kAbsFullDoneInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1981 kAbsFullDoneInsts rfl
private theorem keccak_dec_2003 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2003 = some (.superopt (.linked (.base (.jmpRel32 (0xfffff9c9#32)))), 2008) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2003 _ 5 rfl
private theorem keccak_dec_2008 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2008 = some (.superopt (.linked (.base (.xorSelf32 .rcx))), 2010) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2008 _ 2 rfl
private theorem keccak_dec_2010 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2010 = some (.superopt (.linked (.base (.cmpRR .rcx .r11))), 2013) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2010 _ 3 rfl
private theorem keccak_dec_2013 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2013 = some (.superopt (.linked (.base (.jccRel32 .uge (0x0000001f#32)))), 2019) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2013 _ 6 rfl
private theorem keccak_dec_2045 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2045 = some (.superopt (.linked (.base (.jmpRel32 (0xffffffd8#32)))), 2050) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2045 _ 5 rfl

private def kAbsPartPadInsts : List FastKeccakInst :=
  [ .superopt (.loadMemDisp .u64 .r9 .rdi (.disp32 (624#32))),
    .superopt (.linked (.loadMemSub .u8 .rax .rdi .r11)),
    .superopt (.linked (.base (.aluRR .bxor .rax .r9))),
    .superopt (.linked (.storeMemSub .u8 .rdi .r11 .rax)),
    .superopt (.linked (.base (.aluRI8 .sub .r8 (1#8)))),
    .superopt (.linked (.loadMemSub .u8 .rax .rdi .r8)),
    .superopt (.linked (.base (.aluRI32 .bxor .rax (0x80#32)))),
    .superopt (.linked (.storeMemSub .u8 .rdi .r8 .rax)),
    .superopt (.linked (.base (.xorSelf32 .rax))),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (648#32)) .rax),
    .superopt (.linked (.base (.movImm32Z .rax (2#32)))),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (656#32)) .rax) ]

private theorem keccak_match_absPartPad : matchFastBlockAt keccakF1600FastChunks.flatten 2050 kAbsPartPadInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 2050 kAbsPartPadInsts rfl
private theorem keccak_dec_2110 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2110 = some (.superopt (.linked (.base (.jmpRel32 (0xfffff95e#32)))), 2115) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2110 _ 5 rfl

/-- **Sponge Absorb Loop (`pc 1896 -> 2115`)**:
Absorbs remaining `msgLen - off` bytes of `io[off..msgLen)` at rate `rate` with domain pad `padByte`,
running fused 24-round `kPerm24_sound` per block and finishing at `squeeze_loop` (`pc 2115`) with
`ctx[648] = 0`, `ctx[656] = 2`, exact `keccakAbsorb` state in `ctx[0..200)`, and zero writes outside `ctx[0..664)`. -/
private theorem kAbsorbLoop_sound
    (ctx io : BitVec 64) (rate padByte outLen msgLen : Nat)
    (hr1 : 0 < rate) (hr2 : rate ≤ 200) (hpad : padByte < 256) (hmsg : msgLen ≤ 1024)
    (hdisjBuf : DisjointSpan ctx 1024 io 2048) :
    ∀ (fuel off : Nat) (st : SuperoptState),
      off ≤ msgLen →
      msgLen - off < fuel →
      st.halted = false →
      st.pc = 1896 →
      st.regs .rdi = ctx →
      SpongeMetaAt st.mem ctx io rate padByte outLen msgLen →
      RcTableAt st.mem (ctx + 400#64) →
      readU64 st.mem (ctx + 648#64) = BitVec.ofNat 64 off →
      ∃ (steps : Nat) (st' : SuperoptState),
        execFastKeccak keccakF1600FastChunks.flatten steps st = some st' ∧
        st'.halted = false ∧
        st'.pc = 2115 ∧
        st'.regs .rdi = ctx ∧
        st'.regs .rsp = st.regs .rsp ∧
        keccakStateOfMem st'.mem ctx =
          keccakAbsorb rate padByte fuel (keccakStateOfMem st.mem ctx) (readBytesMem st.mem io off (msgLen - off)) ∧
        SpongeMetaAt st'.mem ctx io rate padByte outLen msgLen ∧
        RcTableAt st'.mem (ctx + 400#64) ∧
        readU64 st'.mem (ctx + 648#64) = 0#64 ∧
        readU64 st'.mem (ctx + 656#64) = 2#64 ∧
        (∀ a : BitVec 64, (∀ k : Nat, k < 664 → a ≠ ctx + BitVec.ofNat 64 k) → st'.mem a = st.mem a) ∧
        st'.ymms = st.ymms := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro off st hoff hremLt hnh hpc hrdi hmeta hrc hoffMem
    let rem := msgLen - off
    have hSubRem : BitVec.ofNat 64 msgLen - BitVec.ofNat 64 off = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : msgLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]; omega
    -- Head block (7 insts, 1896 -> 1933)
    let rg1 := updateReg st.regs .rsi io
    let rg2 := updateReg rg1 .r8 (BitVec.ofNat 64 rate)
    let rg3 := updateReg rg2 .r9 (BitVec.ofNat 64 msgLen)
    let rg4 := updateReg rg3 .r10 (BitVec.ofNat 64 off)
    let rg5 := updateReg rg4 .r11 (BitVec.ofNat 64 msgLen)
    let rg6 := updateReg rg5 .r11 (BitVec.ofNat 64 rem)
    let s1 : SuperoptState := { st with regs := rg1, pc := 1903, steps := st.steps + 1 }
    let s2 : SuperoptState := { s1 with regs := rg2, pc := 1910, steps := s1.steps + 1 }
    let s3 : SuperoptState := { s2 with regs := rg3, pc := 1917, steps := s2.steps + 1 }
    let s4 : SuperoptState := { s3 with regs := rg4, pc := 1924, steps := s3.steps + 1 }
    let s5 : SuperoptState := { s4 with regs := rg5, pc := 1927, steps := s4.steps + 1 }
    let s6 : SuperoptState := { s5 with regs := rg6, flags := flagsOfTest (BitVec.ofNat 64 rem), pc := 1930, steps := s5.steps + 1 }
    let s7 : SuperoptState := { s6 with flags := flagsOfSub (BitVec.ofNat 64 rem) (BitVec.ofNat 64 rate), pc := 1933, steps := s6.steps + 1 }
    have h608 : BitVec.signExtend 64 (608#32) = 608#64 := rfl
    have h616 : BitVec.signExtend 64 (616#32) = 616#64 := rfl
    have h640 : BitVec.signExtend 64 (640#32) = 640#64 := rfl
    have h648 : BitVec.signExtend 64 (648#32) = 648#64 := rfl
    have hHeadBlk : execFastBlock kAbsHeadInsts st = some s7 := by
      unfold kAbsHeadInsts
      refine execFastBlock_cons (st1 := s1) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, hrdi, h608, hmeta.2.1, hpc, s1, rg1]) (by rw [hpc]) ?_
      refine execFastBlock_cons (st1 := s2) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s1, s2, rg1, rg2, updateReg, show (Gpr.rdi == .rsi) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdi, h616, hmeta.2.2.1]) rfl ?_
      refine execFastBlock_cons (st1 := s3) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s2, s1, s3, rg2, rg1, rg3, updateReg, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .rsi) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdi, h640, hmeta.2.2.2.2.2]) rfl ?_
      refine execFastBlock_cons (st1 := s4) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s3, s2, s1, s4, rg3, rg2, rg1, rg4, updateReg, show (Gpr.rdi == .r9) = false by decide, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .rsi) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdi, h648, hoffMem]) rfl ?_
      refine execFastBlock_cons (st1 := s5) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s4, s3, s2, s1, s5, rg4, rg3, rg5, updateReg, beq_self_eq_true, show (Gpr.r9 == .r10) = false by decide, Bool.false_eq_true, ↓reduceIte]) rfl ?_
      refine execFastBlock_cons (st1 := s6) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, s5, s4, s3, s2, s1, s6, rg5, rg4, rg6, updateReg, beq_self_eq_true, show (Gpr.r10 == .r11) = false by decide, Bool.false_eq_true, ↓reduceIte, hSubRem]) rfl ?_
      refine execFastBlock_cons (st1 := s7) (len := 3) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s6, s5, s4, s3, s2, s1, s7, rg6, rg5, rg4, rg3, rg2, updateReg, beq_self_eq_true, show (Gpr.r8 == .r11) = false by decide, show (Gpr.r8 == .r10) = false by decide, show (Gpr.r8 == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte]) rfl rfl
    have hex7 := matchFastBlockAt_sound _ kAbsHeadInsts st s7 (hpc ▸ keccak_match_absHead) hHeadBlk
    by_cases hlt : rem < rate
    · -- Final partial block + pad (pc 1933 -> 2008 -> xor loop -> 2050 -> pad -> perm -> 2115)
      have hcf : (flagsOfSub (BitVec.ofNat 64 rem) (BitVec.ofNat 64 rate)).cf = true := by
        simp only [flagsOfSub, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64), decide_eq_true_eq]
        exact hlt
      have hT2008 : applyRel32 1939 (0x00000045#32) = some 2008 := rfl
      let s8 : SuperoptState := { s7 with pc := 2008, steps := s7.steps + 1 }
      let s9 : SuperoptState := { s8 with regs := updateReg rg6 .rcx 0#64, flags := flagsOfTest 0#64, pc := 2010, steps := s8.steps + 1 }
      have hs8 : stepFastKeccak keccakF1600FastChunks.flatten s7 = some s8 := by
        unfold stepFastKeccak
        simp only [s7, s6, s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1933, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, evalCond, hcf, hT2008, Option.getD_some, s8]
      have hs9 : stepFastKeccak keccakF1600FastChunks.flatten s8 = some s9 := by
        unfold stepFastKeccak
        simp only [s8, s7, s6, s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_2008, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, s9]
      have hex9 : execFastKeccak keccakF1600FastChunks.flatten 9 st = some s9 :=
        (execFastKeccak_add _ 7 1 st s7 hex7).trans ((execFastKeccak_step_local _ 0 s7 s8 hnh hs8).trans rfl)
          |> fun hex8 => (execFastKeccak_add _ 8 1 st s8 hex8).trans ((execFastKeccak_step_local _ 0 s8 s9 hnh hs9).trans rfl)
      rcases kXorLoop_sound 2010 .r11 (Or.inr rfl) keccak_dec_2010 keccak_dec_2013 keccak_match_partXorBody
        keccak_dec_2045 rfl rfl ctx io off rem (by omega) (by omega) hdisjBuf s9 hnh rfl
        (by simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, hrdi])
        (by simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg])
        (by simp [s9, rg6, rg5, rg4, updateReg])
        (by simp [s9, rg6, updateReg])
        (by simp [s9, updateReg]) with ⟨s10, hexXor, hnh10, hpc10, hXorSt, hOut10, ho10, hy10⟩
      -- Pad block (12 insts, 2050 -> 2110) + jmp 417
      have h10rdi : s10.regs .rdi = ctx := by rw [ho10 .rdi (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, hrdi]
      have h10r8  : s10.regs .r8 = BitVec.ofNat 64 rate := by rw [ho10 .r8 (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, rg3, rg2, updateReg]
      have h10r11 : s10.regs .r11 = BitVec.ofNat 64 rem := by rw [ho10 .r11 (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, updateReg]
      have h10rsp : s10.regs .rsp = st.regs .rsp := by rw [ho10 .rsp (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg]
      have h10pad : readU64 s10.mem (ctx + 624#64) = BitVec.ofNat 64 padByte := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOut10 _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            readMem64Le_eq_readU64]; exact hmeta.2.2.2.1
      have h624 : BitVec.signExtend 64 (624#32) = 624#64 := rfl
      have h656 : BitVec.signExtend 64 (656#32) = 656#64 := rfl
      have h1_8 : BitVec.signExtend 64 (1#8) = 1#64 := rfl
      have h80_32 : BitVec.signExtend 64 (0x80#32) = 0x80#64 := rfl
      have hRateSub1 : BitVec.ofNat 64 rate - 1#64 = BitVec.ofNat 64 (rate - 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rate - 1 < 2 ^ 64)]; omega
      have hPadExt : (BitVec.ofNat 64 padByte).extractLsb' 0 8 = BitVec.ofNat 8 padByte := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : padByte < 2 ^ 64), Nat.mod_eq_of_lt hpad]
      have h80Ext : (0x80#64 : BitVec 64).extractLsb' 0 8 = 0x80#8 := rfl
      let bP1 := readU8Bv s10.mem (ctx + BitVec.ofNat 64 rem)
      let mP1 := writeU8Bv s10.mem (ctx + BitVec.ofNat 64 rem) (bP1 ^^^ BitVec.ofNat 8 padByte)
      let bP2 := readU8Bv mP1 (ctx + BitVec.ofNat 64 (rate - 1))
      let mP2 := writeU8Bv mP1 (ctx + BitVec.ofNat 64 (rate - 1)) (bP2 ^^^ 0x80#8)
      let mP3 := writeU64 mP2 (ctx + 648#64) 0#64
      let mP4 := writeU64 mP3 (ctx + 656#64) 2#64
      let pR1 := updateReg s10.regs .r9 (BitVec.ofNat 64 padByte)
      let pR2 := updateReg pR1 .rax (BitVec.zeroExtend 64 bP1)
      let pR3 := updateReg pR2 .rax (BitVec.zeroExtend 64 bP1 ^^^ BitVec.ofNat 64 padByte)
      let pR5 := updateReg pR3 .r8 (BitVec.ofNat 64 (rate - 1))
      let pR6 := updateReg pR5 .rax (BitVec.zeroExtend 64 bP2)
      let pR7 := updateReg pR6 .rax (BitVec.zeroExtend 64 bP2 ^^^ 0x80#64)
      let pR9 := updateReg pR7 .rax 0#64
      let pR11 := updateReg pR9 .rax 2#64
      let sp1  : SuperoptState := { s10  with regs := pR1, pc := 2057, steps := s10.steps + 1 }
      let sp2  : SuperoptState := { sp1  with regs := pR2, pc := 2062, steps := sp1.steps + 1 }
      let sp3  : SuperoptState := { sp2  with regs := pR3, flags := flagsOfTest (BitVec.zeroExtend 64 bP1 ^^^ BitVec.ofNat 64 padByte), pc := 2065, steps := sp2.steps + 1 }
      let sp4  : SuperoptState := { sp3  with mem  := mP1, pc := 2069, steps := sp3.steps + 1 }
      let sp5  : SuperoptState := { sp4  with regs := pR5, flags := flagsOfTest (BitVec.ofNat 64 (rate - 1)), pc := 2073, steps := sp4.steps + 1 }
      let sp6  : SuperoptState := { sp5  with regs := pR6, pc := 2078, steps := sp5.steps + 1 }
      let sp7  : SuperoptState := { sp6  with regs := pR7, flags := flagsOfTest (BitVec.zeroExtend 64 bP2 ^^^ 0x80#64), pc := 2085, steps := sp6.steps + 1 }
      let sp8  : SuperoptState := { sp7  with mem  := mP2, pc := 2089, steps := sp7.steps + 1 }
      let sp9  : SuperoptState := { sp8  with regs := pR9, flags := flagsOfTest 0#64, pc := 2091, steps := sp8.steps + 1 }
      let sp10 : SuperoptState := { sp9  with mem  := mP3, pc := 2098, steps := sp9.steps + 1 }
      let sp11 : SuperoptState := { sp10 with regs := pR11, pc := 2103, steps := sp10.steps + 1 }
      let sp12 : SuperoptState := { sp11 with mem  := mP4, pc := 2110, steps := sp11.steps + 1 }
      have hPadBlk : execFastBlock kAbsPartPadInsts s10 = some sp12 := by
        unfold kAbsPartPadInsts
        refine execFastBlock_cons (st1 := sp1)  (len := 7) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, h10rdi, h624, h10pad, hpc10, sp1, pR1]) (by rw [hpc10]) ?_
        refine execFastBlock_cons (st1 := sp2)  (len := 5) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, sp1, sp2, pR1, pR2, updateReg, show (Gpr.rdi == .r9) = false by decide, show (Gpr.r11 == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, h10r11, bP1, readU8Bv, NobleMemSem.readU8]) rfl ?_
        refine execFastBlock_cons (st1 := sp3)  (len := 3) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, sp2, sp1, sp3, pR2, pR1, pR3, updateReg, beq_self_eq_true, show (Gpr.r9 == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte]) rfl ?_
        refine execFastBlock_cons (st1 := sp4)  (len := 4) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth, writeStoreWidth, sp3, sp2, sp1, sp4, pR3, pR2, pR1, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .r9) = false by decide, show (Gpr.r11 == .rax) = false by decide, show (Gpr.r11 == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, h10r11, extractLsb8_xor_ofNat_local, hPadExt, mP1, writeU8Bv, NobleMemSem.writeU8]) rfl ?_
        refine execFastBlock_cons (st1 := sp5)  (len := 4) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, sp4, sp3, sp2, sp1, sp5, pR3, pR2, pR1, pR5, updateReg, show (Gpr.r8 == .rax) = false by decide, show (Gpr.r8 == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte, h10r8, h1_8, hRateSub1]) rfl ?_
        refine execFastBlock_cons (st1 := sp6)  (len := 5) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, sp5, sp4, sp3, sp2, sp1, sp6, pR5, pR3, pR2, pR1, pR6, updateReg, beq_self_eq_true, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, bP2, readU8Bv, NobleMemSem.readU8]) rfl ?_
        refine execFastBlock_cons (st1 := sp7)  (len := 7) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, sp6, sp5, sp4, sp3, sp2, sp1, sp7, pR6, pR5, pR3, pR2, pR1, pR7, updateReg, beq_self_eq_true, ↓reduceIte, h80_32]) rfl ?_
        refine execFastBlock_cons (st1 := sp8)  (len := 4) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth, writeStoreWidth, sp7, sp6, sp5, sp4, sp3, sp2, sp1, sp8, pR7, pR6, pR5, pR3, pR2, pR1, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .r9) = false by decide, show (Gpr.r8 == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, extractLsb8_xor_ofNat_local, h80Ext, mP2, writeU8Bv, NobleMemSem.writeU8]) rfl ?_
        refine execFastBlock_cons (st1 := sp9)  (len := 2) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, sp9, pR9]) rfl ?_
        refine execFastBlock_cons (st1 := sp10) (len := 7) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, sp10, pR9, pR7, pR6, pR5, pR3, pR2, pR1, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, h648, mP3]) rfl ?_
        refine execFastBlock_cons (st1 := sp11) (len := 5) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, sp11, pR11, show BitVec.zeroExtend 64 (2#32) = 2#64 from rfl]) rfl ?_
        refine execFastBlock_cons (st1 := sp12) (len := 7) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sp11, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, sp12, pR11, pR9, pR7, pR6, pR5, pR3, pR2, pR1, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .r9) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, h656, mP4]) rfl rfl
      have hT417 : applyRel32 2115 (0xfffff95e#32) = some 417 := rfl
      let sp13 : SuperoptState := { sp12 with pc := 417, steps := sp12.steps + 1 }
      have hsp13 : stepFastKeccak keccakF1600FastChunks.flatten sp12 = some sp13 := by
        unfold stepFastKeccak
        simp only [sp12, sp11, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, hnh10, Bool.false_eq_true, ↓reduceIte,
          keccak_dec_2110, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hT417, Option.getD_some, sp13]
      have hOutP : ∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ ctx + BitVec.ofNat 64 k) →
          (∀ k : Nat, k < 16 → a ≠ ctx + BitVec.ofNat 64 (648 + k)) → sp13.mem a = st.mem a := by
        intro a ha200 ha648
        dsimp only [sp13, sp12, mP4, mP3, mP2, mP1]
        rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 656 + j = 648 + (8 + j) by omega]; exact ha648 (8 + j) (by omega)),
            writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha648 j (by omega)),
            writeU8Bv_apply_ne _ _ _ _ (ha200 (rate - 1) (by omega)),
            writeU8Bv_apply_ne _ _ _ _ (ha200 rem (by omega)),
            hOut10 a ha200]
      have hRcP : RcTableAt sp13.mem (ctx + 400#64) := rcTable_of_out hrc (fun k hk =>
        hOutP _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega)))
      have hMetaP : SpongeMetaAt sp13.mem ctx io rate padByte outLen msgLen := spongeMeta_of_out hmeta (fun j hj1 hj2 =>
        hOutP _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)))
      rcases kPerm24_sound sp13 ctx hRcP hnh10 rfl (by simp [sp13, sp12, sp11, pR11, pR9, pR7, pR6, pR5, pR3, pR2, pR1, updateReg, h10rdi]) with
        ⟨sP, hexPerm, hnhP, hpcP, hPermSt, hRcAfter, hOutPerm, hPrdi, hPrsp, hPymm⟩
      have hTag2 : readU64 sP.mem (ctx + 656#64) = 2#64 := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOutPerm _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            readMem64Le_eq_readU64]
        dsimp only [sp13, sp12, mP4]; rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
      have hOff0 : readU64 sP.mem (ctx + 648#64) = 0#64 := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOutPerm _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            readMem64Le_eq_readU64]
        dsimp only [sp13, sp12, mP4, mP3]
        rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
            readMem64Le_congr (fun j hj => writeMem64Le_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
      rcases kPermExit_sound sP ctx 2#64 hnhP hpcP hPrdi hTag2 with
        ⟨sEnd, hexExit, hnhE, hpcE, hErdi, hErsp, hEmem, hEymm⟩
      have hPadState : keccakStateOfMem sp13.mem ctx =
          keccakXorByte (keccakXorByte (keccakStateOfMem s10.mem ctx) rem padByte) (rate - 1) 0x80 := by
        have hEq1 : keccakStateOfMem sp13.mem ctx = keccakStateOfMem mP2 ctx := by
          apply keccakState_eq_of_lanes; intro i hi
          rw [keccakGetLane_stateOfMem _ _ i hi, keccakGetLane_stateOfMem _ _ i hi]; congr 1
          rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
          exact readMem64Le_congr (fun j hj => by
            dsimp only [sp13, sp12, mP4, mP3]
            rw [writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
                writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))])
        rw [hEq1]
        have hSt2 := keccakStateOfMem_xorByte mP1 ctx (rate - 1) 0x80#8 (by omega)
        have hSt1 := keccakStateOfMem_xorByte s10.mem ctx rem (BitVec.ofNat 8 padByte) (by omega)
        rw [hSt2, hSt1]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpad]
      have hexTot : execFastKeccak keccakF1600FastChunks.flatten (9 + (rem * 10 + 2) + 12 + 1 + 4732 + 7) st = some sEnd :=
        execFastKeccak_chain
          (execFastKeccak_chain
            (execFastKeccak_chain
              (execFastKeccak_chain
                (execFastKeccak_chain hex9 hexXor rfl)
                (matchFastBlockAt_sound _ kAbsPartPadInsts s10 sp12 (hpc10 ▸ keccak_match_absPartPad) hPadBlk) rfl)
              (execFastKeccak_one hnh10 hsp13) rfl)
            hexPerm rfl)
          (by simpa using hexExit) rfl
      refine ⟨_, sEnd, hexTot, hnhE, by simpa using hpcE, hErdi,
        by rw [hErsp, hPrsp]; simp [sp13, sp12, sp11, pR11, pR9, pR7, pR6, pR5, pR3, pR2, pR1, updateReg, h10rsp],
        ?_, spongeMeta_of_out hMetaP (fun j h1 h2 => by rw [hEmem]; exact hOutPerm _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
        by rw [hEmem]; exact hRcAfter,
        by rw [hEmem]; exact hOff0,
        by rw [hEmem]; exact hTag2,
        fun a ha => by
          rw [hEmem, hOutPerm a (fun k hk => ha k (by omega))]
          exact hOutP a (fun k hk => ha k (by omega)) (fun k hk => ha (648 + k) (by omega)),
        by rw [hEymm, hPymm]; simp [sp13, sp12, sp11, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, hy10, s9, s8, s7, s6, s5, s4, s3, s2, s1]⟩
      · rw [hEmem, hPermSt, hPadState, hXorSt]
        simp only [keccakAbsorb, readBytesMem_length, show msgLen - off < rate from hlt, ↓reduceIte, s9, s8, s7, s6, s5, s4, s3, s2, s1, rem]
    · -- Full block (rem ≥ rate): pc 1933 -> 1939 -> xor loop -> 1981 -> perm -> 1896 -> IH!
      have hcf : (flagsOfSub (BitVec.ofNat 64 rem) (BitVec.ofNat 64 rate)).cf = false := by
        simp only [flagsOfSub, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64), decide_eq_false_iff_not]
        exact hlt
      let s8 : SuperoptState := { s7 with pc := 1939, steps := s7.steps + 1 }
      let s9 : SuperoptState := { s8 with regs := updateReg rg6 .rcx 0#64, flags := flagsOfTest 0#64, pc := 1941, steps := s8.steps + 1 }
      have hs8 : stepFastKeccak keccakF1600FastChunks.flatten s7 = some s8 := by
        unfold stepFastKeccak
        simp only [s7, s6, s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1933, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, evalCond, hcf, s8]
      have hs9 : stepFastKeccak keccakF1600FastChunks.flatten s8 = some s9 := by
        unfold stepFastKeccak
        simp only [s8, s7, s6, s5, s4, s3, s2, s1, hnh, Bool.false_eq_true, ↓reduceIte, keccak_dec_1939, stepFastKeccakInst,
          stepSuperoptInst, stepBaseInst, s9]
      have hex9 : execFastKeccak keccakF1600FastChunks.flatten 9 st = some s9 :=
        (execFastKeccak_add _ 7 1 st s7 hex7).trans ((execFastKeccak_step_local _ 0 s7 s8 hnh hs8).trans rfl)
          |> fun hex8 => (execFastKeccak_add _ 8 1 st s8 hex8).trans ((execFastKeccak_step_local _ 0 s8 s9 hnh hs9).trans rfl)
      rcases kXorLoop_sound 1941 .r8 (Or.inl rfl) keccak_dec_1941 keccak_dec_1944 keccak_match_fullXorBody
        keccak_dec_1976 rfl rfl ctx io off rate hr2 (by omega) hdisjBuf s9 hnh rfl
        (by simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, hrdi])
        (by simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg])
        (by simp [s9, rg6, rg5, rg4, updateReg])
        (by simp [s9, rg6, rg5, rg4, rg3, rg2, updateReg])
        (by simp [s9, updateReg]) with ⟨s10, hexXor, hnh10, hpc10, hXorSt, hOut10, ho10, hy10⟩
      -- Full done footer (4 insts, 1981 -> 2003) + jmp 417
      have h10rdi : s10.regs .rdi = ctx := by rw [ho10 .rdi (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, hrdi]
      have h10r8  : s10.regs .r8 = BitVec.ofNat 64 rate := by rw [ho10 .r8 (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, rg3, rg2, updateReg]
      have h10r10 : s10.regs .r10 = BitVec.ofNat 64 off := by rw [ho10 .r10 (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, updateReg]
      have h10rsp : s10.regs .rsp = st.regs .rsp := by rw [ho10 .rsp (by decide) (by decide) (by decide) (by decide)]; simp [s9, rg6, rg5, rg4, rg3, rg2, rg1, updateReg]
      have hAddOR : BitVec.ofNat 64 off + BitVec.ofNat 64 rate = BitVec.ofNat 64 (off + rate) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off + rate < 2 ^ 64)]
      have h656 : BitVec.signExtend 64 (656#32) = 656#64 := rfl
      let mF1 := writeU64 s10.mem (ctx + 648#64) (BitVec.ofNat 64 (off + rate))
      let mF2 := writeU64 mF1 (ctx + 656#64) 1#64
      let fR1 := updateReg s10.regs .r10 (BitVec.ofNat 64 (off + rate))
      let fR3 := updateReg fR1 .rax 1#64
      let sf1 : SuperoptState := { s10 with regs := fR1, flags := flagsOfTest (BitVec.ofNat 64 (off + rate)), pc := 1984, steps := s10.steps + 1 }
      let sf2 : SuperoptState := { sf1 with mem := mF1, pc := 1991, steps := sf1.steps + 1 }
      let sf3 : SuperoptState := { sf2 with regs := fR3, pc := 1996, steps := sf2.steps + 1 }
      let sf4 : SuperoptState := { sf3 with mem := mF2, pc := 2003, steps := sf3.steps + 1 }
      have hFullBlk : execFastBlock kAbsFullDoneInsts s10 = some sf4 := by
        unfold kAbsFullDoneInsts
        refine execFastBlock_cons (st1 := sf1) (len := 3) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalAluOp, h10r10, h10r8, hAddOR, hpc10, sf1, fR1]) (by rw [hpc10]) ?_
        refine execFastBlock_cons (st1 := sf2) (len := 7) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sf1, sf2, fR1, updateReg, beq_self_eq_true, show (Gpr.rdi == .r10) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, h648, mF1]) rfl ?_
        refine execFastBlock_cons (st1 := sf3) (len := 5) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, sf2, sf1, sf3, fR3, show BitVec.zeroExtend 64 (1#32) = 1#64 from rfl]) rfl ?_
        refine execFastBlock_cons (st1 := sf4) (len := 7) rfl hnh10 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sf3, sf2, sf1, sf4, fR3, fR1, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, show (Gpr.rdi == .r10) = false by decide, Bool.false_eq_true, ↓reduceIte, h10rdi, h656, mF2]) rfl rfl
      have hT417 : applyRel32 2008 (0xfffff9c9#32) = some 417 := rfl
      let sf5 : SuperoptState := { sf4 with pc := 417, steps := sf4.steps + 1 }
      have hsf5 : stepFastKeccak keccakF1600FastChunks.flatten sf4 = some sf5 := by
        unfold stepFastKeccak
        simp only [sf4, sf3, sf2, sf1, hnh10, Bool.false_eq_true, ↓reduceIte, keccak_dec_2003,
          stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hT417, Option.getD_some, sf5]
      have hOutF : ∀ a : BitVec 64, (∀ k : Nat, k < 200 → a ≠ ctx + BitVec.ofNat 64 k) →
          (∀ k : Nat, k < 16 → a ≠ ctx + BitVec.ofNat 64 (648 + k)) → sf5.mem a = st.mem a := by
        intro a ha200 ha648
        dsimp only [sf5, sf4, mF2, mF1]
        rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, show 656 + j = 648 + (8 + j) by omega]; exact ha648 (8 + j) (by omega)),
            writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha648 j (by omega)),
            hOut10 a ha200]
      have hRcF : RcTableAt sf5.mem (ctx + 400#64) := rcTable_of_out hrc (fun k hk =>
        hOutF _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega)))
      have hMetaF : SpongeMetaAt sf5.mem ctx io rate padByte outLen msgLen := spongeMeta_of_out hmeta (fun j hj1 hj2 =>
        hOutF _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)))
      rcases kPerm24_sound sf5 ctx hRcF hnh10 rfl (by simp [sf5, sf4, sf3, fR3, fR1, updateReg, h10rdi]) with
        ⟨sP, hexPerm, hnhP, hpcP, hPermSt, hRcAfter, hOutPerm, hPrdi, hPrsp, hPymm⟩
      have hTag1 : readU64 sP.mem (ctx + 656#64) = 1#64 := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOutPerm _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            readMem64Le_eq_readU64]
        dsimp only [sf5, sf4, mF2]; rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
      have hOffNext : readU64 sP.mem (ctx + 648#64) = BitVec.ofNat 64 (off + rate) := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOutPerm _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            readMem64Le_eq_readU64]
        dsimp only [sf5, sf4, mF2, mF1]
        rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
            readMem64Le_congr (fun j hj => writeMem64Le_outside _ _ _ _ (fun k hk => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
      rcases kPermExit_sound sP ctx 1#64 hnhP hpcP hPrdi hTag1 with
        ⟨sNext, hexExit, hnhN, hpcN, hNrdi, hNrsp, hNmem, hNymm⟩
      have hMetaN : SpongeMetaAt sNext.mem ctx io rate padByte outLen msgLen := spongeMeta_of_out hMetaF (fun j h1 h2 => by
        rw [hNmem]; exact hOutPerm _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)))
      rcases ih (off + rate) sNext (by omega) (by omega) hnhN (by simpa using hpcN) hNrdi hMetaN
        (by rw [hNmem]; exact hRcAfter) (by rw [hNmem]; exact hOffNext) with
        ⟨stepsTail, sEnd, hexTail, hnhE, hpcE, hErdi, hErsp, hEndSt, hMetaE, hRcE, hOffE, hTagE, hOutE, hEymm⟩
      have hexPre : execFastKeccak keccakF1600FastChunks.flatten (9 + (rate * 10 + 2) + 4 + 1 + 4732 + 6) st = some sNext :=
        execFastKeccak_chain
          (execFastKeccak_chain
            (execFastKeccak_chain
              (execFastKeccak_chain
                (execFastKeccak_chain hex9 hexXor rfl)
                (matchFastBlockAt_sound _ kAbsFullDoneInsts s10 sf4 (hpc10 ▸ keccak_match_absFullDone) hFullBlk) rfl)
              (execFastKeccak_one hnh10 hsf5) rfl)
            hexPerm rfl)
          (by simpa using hexExit) rfl
      have hSf5St : keccakStateOfMem sf5.mem ctx = keccakStateOfMem s10.mem ctx := by
        apply keccakState_eq_of_lanes; intro i hi
        rw [keccakGetLane_stateOfMem _ _ i hi, keccakGetLane_stateOfMem _ _ i hi]; congr 1
        rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
        exact readMem64Le_congr (fun j hj => by
          dsimp only [sf5, sf4, mF2, mF1]
          rw [writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
              writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))])
      have hIoNext : readBytesMem sNext.mem io (off + rate) (msgLen - (off + rate)) =
          readBytesMem st.mem io (off + rate) (msgLen - (off + rate)) := by
        apply readBytesMem_congr; intro j hj
        rw [hNmem, hOutPerm _ (fun k hk heq => hdisjBuf k (off + rate + j) (by omega) (by omega) heq.symm)]
        exact hOutF _ (fun k hk heq => hdisjBuf k (off + rate + j) (by omega) (by omega) heq.symm)
          (fun k hk heq => hdisjBuf (648 + k) (off + rate + j) (by omega) (by omega) heq.symm)
      refine ⟨_, sEnd, (execFastKeccak_add _ _ stepsTail st sNext hexPre).trans hexTail,
        hnhE, hpcE, hErdi,
        by rw [hErsp, hNrsp, hPrsp]; simp [sf5, sf4, sf3, fR3, fR1, updateReg, h10rsp],
        ?_, hMetaE, hRcE, hOffE, hTagE,
        fun a ha => by
          rw [hOutE a ha, hNmem, hOutPerm a (fun k hk => ha k (by omega))]
          exact hOutF a (fun k hk => ha k (by omega)) (fun k hk => ha (648 + k) (by omega)),
        by rw [hEymm, hNymm, hPymm]; simp [sf5, sf4, sf3, sf2, sf1, hy10, s9, s8, s7, s6, s5, s4, s3, s2, s1]⟩
      · rw [hEndSt, hIoNext, hNmem, hPermSt, hSf5St, hXorSt]
        simp only [keccakAbsorb, readBytesMem_length, show ¬(msgLen - off < rate) from hlt, ↓reduceIte, s9, s8, s7, s6, s5, s4, s3, s2, s1, rem]
        rw [readBytesMem_take st.mem io off (msgLen - off) rate (by omega),
            readBytesMem_drop st.mem io off (msgLen - off) rate (by omega),
            show msgLen - off - rate = msgLen - (off + rate) by omega]

private def kSqHeadInsts : List FastKeccakInst :=
  [ .superopt (.loadMemDisp .u64 .rsi .rdi (.disp32 (608#32))),
    .superopt (.leaDisp .rsi .rsi (.disp32 (1024#32))),
    .superopt (.loadMemDisp .u64 .r8  .rdi (.disp32 (616#32))),
    .superopt (.loadMemDisp .u64 .r9  .rdi (.disp32 (632#32))),
    .superopt (.loadMemDisp .u64 .r10 .rdi (.disp32 (648#32))),
    .superopt (.linked (.base (.xorSelf32 .rcx))) ]

private theorem keccak_match_sqHead : matchFastBlockAt keccakF1600FastChunks.flatten 2115 kSqHeadInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 2115 kSqHeadInsts rfl
private theorem keccak_dec_2152 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2152 = some (.superopt (.linked (.base (.cmpRR .r10 .r9))), 2155) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2152 _ 3 rfl
private theorem keccak_dec_2155 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2155 = some (.superopt (.linked (.base (.jccRel32 .uge (0x00000029#32)))), 2161) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2155 _ 6 rfl
private theorem keccak_dec_2161 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2161 = some (.superopt (.linked (.base (.cmpRR .rcx .r8))), 2164) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2161 _ 3 rfl
private theorem keccak_dec_2164 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2164 = some (.superopt (.linked (.base (.jccRel32 .uge (0x00000014#32)))), 2170) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2164 _ 6 rfl

private def kSqCopyBodyInsts : List FastKeccakInst :=
  [ .superopt (.linked (.loadMemSub .u8 .rax .rdi .rcx)),
    .superopt (.linked (.storeMemSub .u8 .rsi .r10 .rax)),
    .superopt (.linked (.base (.incReg .rcx))),
    .superopt (.linked (.base (.incReg .r10))) ]

private theorem keccak_match_sqCopyBody : matchFastBlockAt keccakF1600FastChunks.flatten 2170 kSqCopyBodyInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 2170 kSqCopyBodyInsts rfl
private theorem keccak_dec_2185 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2185 = some (.superopt (.linked (.base (.jmpRel32 (0xffffffda#32)))), 2190) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2185 _ 5 rfl
private theorem keccak_dec_2190 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2190 = some (.superopt (.storeMemDisp .u64 .rdi (.disp32 (648#32)) .r10), 2197) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2190 _ 7 rfl
private theorem keccak_dec_2197 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2197 = some (.superopt (.linked (.base (.jmpRel32 (0xfffff907#32)))), 2202) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2197 _ 5 rfl
private theorem keccak_dec_2202 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2202 = some (.superopt (.linked (.base (.movRR .rax .r9))), 2205) :=
  decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2202 _ 3 rfl

/-- Inner squeeze copy loop (`pc 2152`): copies `cnt = min(rate, outLen - written)` bytes
from `ctx[0..cnt)` into `io[1024 + written .. 1024 + written + cnt)`, exiting to `pc 2202`
when `written + cnt = outLen` or `pc 2190` (`sq_need_perm`) when `written + cnt < outLen`. -/
private theorem kSqCopyLoop_sound
    (ctx io : BitVec 64) (rate outLen written : Nat)
    (hr2 : rate ≤ 200) (hout : outLen ≤ 512) (hw : written ≤ outLen)
    (hdisjBuf : DisjointSpan ctx 1024 io 2048)
    (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = 2152)
    (hrdi : st.regs .rdi = ctx) (hrsi : st.regs .rsi = io + 1024#64)
    (hr8 : st.regs .r8 = BitVec.ofNat 64 rate)
    (hr9 : st.regs .r9 = BitVec.ofNat 64 outLen)
    (hr10 : st.regs .r10 = BitVec.ofNat 64 written)
    (hrcx : st.regs .rcx = 0#64) :
    let cnt := Nat.min rate (outLen - written)
    ∃ (steps : Nat) (st' : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps st = some st' ∧
      st'.halted = false ∧
      st'.pc = (if written + cnt = outLen then 2202 else 2190) ∧
      st'.regs .rdi = ctx ∧
      st'.regs .r9 = BitVec.ofNat 64 outLen ∧
      st'.regs .r10 = BitVec.ofNat 64 (written + cnt) ∧
      st'.regs .rsp = st.regs .rsp ∧
      readBytesMem st'.mem io (1024 + written) cnt = readBytesMem st.mem ctx 0 cnt ∧
      (∀ a : BitVec 64, (∀ k : Nat, k < cnt → a ≠ (io + 1024#64) + BitVec.ofNat 64 (written + k)) → st'.mem a = st.mem a) ∧
      st'.ymms = st.ymms := by
  intro cnt
  have hT2202 : applyRel32 2161 (0x00000029#32) = some 2202 := rfl
  have hT2190 : applyRel32 2170 (0x00000014#32) = some 2190 := rfl
  have hT2152 : applyRel32 2190 (0xffffffda#32) = some 2152 := rfl
  have hInd : ∀ (rem : Nat), rem ≤ cnt → ∀ (sCur : SuperoptState),
      sCur.halted = false → sCur.pc = 2152 →
      sCur.regs .rdi = ctx → sCur.regs .rsi = io + 1024#64 →
      sCur.regs .r8 = BitVec.ofNat 64 rate → sCur.regs .r9 = BitVec.ofNat 64 outLen →
      sCur.regs .r10 = BitVec.ofNat 64 (written + (cnt - rem)) → sCur.regs .rcx = BitVec.ofNat 64 (cnt - rem) →
      ∃ (steps : Nat) (st' : SuperoptState),
        execFastKeccak keccakF1600FastChunks.flatten steps sCur = some st' ∧
        st'.halted = false ∧
        st'.pc = (if written + cnt = outLen then 2202 else 2190) ∧
        st'.regs .rdi = ctx ∧ st'.regs .r9 = BitVec.ofNat 64 outLen ∧
        st'.regs .r10 = BitVec.ofNat 64 (written + cnt) ∧ st'.regs .rsp = sCur.regs .rsp ∧
        readBytesMem st'.mem io (1024 + written + (cnt - rem)) rem = readBytesMem sCur.mem ctx (cnt - rem) rem ∧
        (∀ a : BitVec 64, (∀ k : Nat, k < rem → a ≠ (io + 1024#64) + BitVec.ofNat 64 (written + (cnt - rem) + k)) → st'.mem a = sCur.mem a) ∧
        st'.ymms = sCur.ymms := by
    intro rem; induction rem with
    | zero =>
      intro _ sCur hnhC hpcC hrdiC _ hr8C hr9C hr10C hrcxC
      have hiCnt : cnt - 0 = cnt := Nat.sub_zero cnt
      rw [hiCnt] at hr10C hrcxC
      by_cases hdone : written + cnt = outLen
      · let s1 : SuperoptState := { sCur with flags := flagsOfSub (BitVec.ofNat 64 outLen) (BitVec.ofNat 64 outLen), pc := 2155, steps := sCur.steps + 1 }
        let s2 : SuperoptState := { s1 with pc := 2202, steps := s1.steps + 1 }
        have hs1 : stepFastKeccak keccakF1600FastChunks.flatten sCur = some s1 := by
          unfold stepFastKeccak
          simp only [hnhC, Bool.false_eq_true, ↓reduceIte, hpcC, keccak_dec_2152, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hr10C, hr9C, hdone, s1]
        have hcf : (flagsOfSub (BitVec.ofNat 64 outLen) (BitVec.ofNat 64 outLen)).cf = false := by simp [flagsOfSub, BitVec.ult]
        have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
          unfold stepFastKeccak
          simp only [s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2155, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, hcf, Bool.not_false, hT2202, Option.getD_some, s2]
        have hex2 : execFastKeccak keccakF1600FastChunks.flatten 2 sCur = some s2 :=
          execFastKeccak_chain (execFastKeccak_one hnhC hs1) (execFastKeccak_one hnhC hs2) rfl
        exact ⟨2, s2, hex2, hnhC, by simp [hdone, s2], hrdiC, hr9C, hr10C, rfl, rfl, fun _ _ => rfl, rfl⟩
      · have hcntRate : cnt = rate := by
          dsimp only [cnt] at hdone ⊢
          by_cases hle : rate ≤ outLen - written
          · exact Nat.min_eq_left hle
          · have hmr : rate.min (outLen - written) = outLen - written := Nat.min_eq_right (by omega)
            rw [hmr] at hdone; omega
        let s1 : SuperoptState := { sCur with flags := flagsOfSub (BitVec.ofNat 64 (written + cnt)) (BitVec.ofNat 64 outLen), pc := 2155, steps := sCur.steps + 1 }
        let s2 : SuperoptState := { s1 with pc := 2161, steps := s1.steps + 1 }
        let s3 : SuperoptState := { s2 with flags := flagsOfSub (BitVec.ofNat 64 rate) (BitVec.ofNat 64 rate), pc := 2164, steps := s2.steps + 1 }
        let s4 : SuperoptState := { s3 with pc := 2190, steps := s3.steps + 1 }
        have hs1 : stepFastKeccak keccakF1600FastChunks.flatten sCur = some s1 := by
          unfold stepFastKeccak
          simp only [hnhC, Bool.false_eq_true, ↓reduceIte, hpcC, keccak_dec_2152, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hr10C, hr9C, s1]
        have hcf1 : (flagsOfSub (BitVec.ofNat 64 (written + cnt)) (BitVec.ofNat 64 outLen)).cf = true := by
          have hcntLe : cnt ≤ outLen - written := Nat.min_le_right _ _
          simp only [flagsOfSub, BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : written + cnt < 2 ^ 64), Nat.mod_eq_of_lt (by omega : outLen < 2 ^ 64), decide_eq_true_eq]
          omega
        have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
          unfold stepFastKeccak
          simp only [s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2155, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, hcf1, Bool.not_true, s2]
        have hs3 : stepFastKeccak keccakF1600FastChunks.flatten s2 = some s3 := by
          unfold stepFastKeccak
          simp only [s2, s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2161, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrcxC, hr8C, hcntRate, s3]
        have hcf3 : (flagsOfSub (BitVec.ofNat 64 rate) (BitVec.ofNat 64 rate)).cf = false := by simp [flagsOfSub, BitVec.ult]
        have hs4 : stepFastKeccak keccakF1600FastChunks.flatten s3 = some s4 := by
          unfold stepFastKeccak
          simp only [s3, s2, s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2164, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, hcf3, Bool.not_false, hT2190, Option.getD_some, s4]
        have hex4 : execFastKeccak keccakF1600FastChunks.flatten 4 sCur = some s4 :=
          execFastKeccak_chain
            (execFastKeccak_chain (execFastKeccak_chain (execFastKeccak_one hnhC hs1) (execFastKeccak_one hnhC hs2) rfl) (execFastKeccak_one hnhC hs3) rfl)
            (execFastKeccak_one hnhC hs4) rfl
        exact ⟨4, s4, hex4, hnhC, by simp [hdone, s4], hrdiC, hr9C, hr10C, rfl, rfl, fun _ _ => rfl, rfl⟩
    | succ m ih =>
      intro hm sCur hnhC hpcC hrdiC hrsiC hr8C hr9C hr10C hrcxC
      let i := cnt - (m + 1)
      have hcntLeR : cnt ≤ rate := Nat.min_le_left _ _
      have hcntLeO : cnt ≤ outLen - written := Nat.min_le_right _ _
      have hltOut : written + i < outLen := by dsimp only [i]; omega
      have hltRate : i < rate := by dsimp only [i]; omega
      let s1 : SuperoptState := { sCur with flags := flagsOfSub (BitVec.ofNat 64 (written + i)) (BitVec.ofNat 64 outLen), pc := 2155, steps := sCur.steps + 1 }
      let s2 : SuperoptState := { s1 with pc := 2161, steps := s1.steps + 1 }
      let s3 : SuperoptState := { s2 with flags := flagsOfSub (BitVec.ofNat 64 i) (BitVec.ofNat 64 rate), pc := 2164, steps := s2.steps + 1 }
      let s4 : SuperoptState := { s3 with pc := 2170, steps := s3.steps + 1 }
      have hs1 : stepFastKeccak keccakF1600FastChunks.flatten sCur = some s1 := by
        unfold stepFastKeccak
        simp only [hnhC, Bool.false_eq_true, ↓reduceIte, hpcC, keccak_dec_2152, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hr10C, hr9C, s1, i]
      have hcf1 : (flagsOfSub (BitVec.ofNat 64 (written + i)) (BitVec.ofNat 64 outLen)).cf = true := by
        simp only [flagsOfSub, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : written + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : outLen < 2 ^ 64), decide_eq_true_eq]
        exact hltOut
      have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
        unfold stepFastKeccak
        simp only [s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2155, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, hcf1, Bool.not_true, s2]
      have hs3 : stepFastKeccak keccakF1600FastChunks.flatten s2 = some s3 := by
        unfold stepFastKeccak
        simp only [s2, s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2161, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hrcxC, hr8C, s3, i]
      have hcf3 : (flagsOfSub (BitVec.ofNat 64 i) (BitVec.ofNat 64 rate)).cf = true := by
        simp only [flagsOfSub, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64), decide_eq_true_eq]
        exact hltRate
      have hs4 : stepFastKeccak keccakF1600FastChunks.flatten s3 = some s4 := by
        unfold stepFastKeccak
        simp only [s3, s2, s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2164, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, hcf3, Bool.not_true, s4]
      have hex4 : execFastKeccak keccakF1600FastChunks.flatten 4 sCur = some s4 :=
        execFastKeccak_chain
          (execFastKeccak_chain (execFastKeccak_chain (execFastKeccak_one hnhC hs1) (execFastKeccak_one hnhC hs2) rfl) (execFastKeccak_one hnhC hs3) rfl)
          (execFastKeccak_one hnhC hs4) rfl
      let bC := readU8Bv sCur.mem (ctx + BitVec.ofNat 64 i)
      let mN := writeU8Bv sCur.mem ((io + 1024#64) + BitVec.ofNat 64 (written + i)) bC
      let rg5 := updateReg sCur.regs .rax (BitVec.zeroExtend 64 bC)
      let rg7 := updateReg rg5 .rcx (BitVec.ofNat 64 (i + 1))
      let rg8 := updateReg rg7 .r10 (BitVec.ofNat 64 (written + i + 1))
      have hIncI : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
      have hIncW : BitVec.ofNat 64 (written + i) + 1#64 = BitVec.ofNat 64 (written + i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : written + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : written + i + 1 < 2 ^ 64)]
      let s5 : SuperoptState := { s4 with regs := rg5, pc := 2175, steps := s4.steps + 1 }
      let s6 : SuperoptState := { s5 with mem := mN, pc := 2179, steps := s5.steps + 1 }
      let s7 : SuperoptState := { s6 with regs := rg7, flags := flagsOfTest (BitVec.ofNat 64 (i + 1)), pc := 2182, steps := s6.steps + 1 }
      let s8 : SuperoptState := { s7 with regs := rg8, flags := flagsOfTest (BitVec.ofNat 64 (written + i + 1)), pc := 2185, steps := s7.steps + 1 }
      have hBodyBlk : execFastBlock kSqCopyBodyInsts s4 = some s8 := by
        unfold kSqCopyBodyInsts
        refine execFastBlock_cons (st1 := s5) (len := 5) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toLoadWidth, readLoadWidth, s4, s3, s2, s1, hrdiC, hrcxC, s5, rg5, bC, readU8Bv, NobleMemSem.readU8, i]) rfl ?_
        refine execFastBlock_cons (st1 := s6) (len := 4) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth, writeStoreWidth, s5, s4, s3, s2, s1, s6, rg5, updateReg, beq_self_eq_true, show (Gpr.rsi == .rax) = false by decide, show (Gpr.r10 == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte, hrsiC, hr10C, extractLsb8_zeroExtend_local, mN, writeU8Bv, NobleMemSem.writeU8, i]) rfl ?_
        refine execFastBlock_cons (st1 := s7) (len := 3) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s6, s5, s4, s3, s2, s1, s7, rg5, rg7, updateReg, show (Gpr.rcx == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte, hrcxC, hIncI, i]) rfl ?_
        refine execFastBlock_cons (st1 := s8) (len := 3) rfl hnhC (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s7, s6, s5, s4, s3, s2, s1, s8, rg7, rg5, rg8, updateReg, show (Gpr.r10 == .rcx) = false by decide, show (Gpr.r10 == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte, hr10C, hIncW, i]) rfl rfl
      let s9 : SuperoptState := { s8 with pc := 2152, steps := s8.steps + 1 }
      have hs9 : stepFastKeccak keccakF1600FastChunks.flatten s8 = some s9 := by
        unfold stepFastKeccak
        simp only [s8, s7, s6, s5, s4, s3, s2, s1, hnhC, Bool.false_eq_true, ↓reduceIte, keccak_dec_2185, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hT2152, Option.getD_some, s9]
      have hex9 : execFastKeccak keccakF1600FastChunks.flatten 9 sCur = some s9 :=
        execFastKeccak_chain
          (execFastKeccak_chain hex4 (matchFastBlockAt_sound _ kSqCopyBodyInsts s4 s8 keccak_match_sqCopyBody hBodyBlk) rfl)
          (execFastKeccak_one hnhC hs9) rfl
      have hNextI : cnt - m = i + 1 := by dsimp only [i]; omega
      rcases ih (by omega) s9 hnhC rfl
        (by simp [s9, s8, rg8, rg7, rg5, updateReg, hrdiC])
        (by simp [s9, s8, rg8, rg7, rg5, updateReg, hrsiC])
        (by simp [s9, s8, rg8, rg7, rg5, updateReg, hr8C])
        (by simp [s9, s8, rg8, rg7, rg5, updateReg, hr9C])
        (by simp [s9, s8, rg8, updateReg, hNextI, show written + (i + 1) = written + i + 1 by omega])
        (by simp [s9, s8, rg8, rg7, updateReg, hNextI]) with
        ⟨stTail, st', hexTail, hnh', hpc', hrdi', hr9', hr10', hrsp', hRd', hOut', hy'⟩
      have hCtxPres : readBytesMem s9.mem ctx (i + 1) m = readBytesMem sCur.mem ctx (i + 1) m := by
        apply readBytesMem_congr; intro j hj
        dsimp only [s9, s8, s7, s6, mN]
        exact writeU8Bv_apply_ne _ _ _ _ (fun heq => by
          rw [bv64_add_ofNat_assoc] at heq; exact hdisjBuf (i + 1 + j) (1024 + (written + i)) (by dsimp only [i] at *; omega) (by omega) heq)
      have hHeadByte : st'.mem (io + BitVec.ofNat 64 (1024 + written + i)) = sCur.mem (ctx + BitVec.ofNat 64 i) := by
        have hEqA : io + BitVec.ofNat 64 (1024 + written + i) = (io + 1024#64) + BitVec.ofNat 64 (written + i) := by
          rw [bv64_add_ofNat_assoc, show 1024 + (written + i) = 1024 + written + i by omega]
        rw [hEqA, hOut' _ (fun k hk => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by dsimp only [i] at *; omega) (by dsimp only [i] at *; omega))]
        dsimp only [s9, s8, s7, s6, mN, bC, readU8Bv]
        exact writeU8Bv_apply_eq _ _ _
      refine ⟨9 + stTail, st', execFastKeccak_chain hex9 hexTail rfl,
        hnh', hpc', hrdi', hr9', hr10',
        by rw [hrsp']; simp [s9, s8, rg8, rg7, rg5, updateReg],
        ?_, ?_, hy'⟩
      · dsimp only [i] at hHeadByte
        simp only [readBytesMem, hHeadByte]
        congr 1
        rw [show 1024 + written + (cnt - (m + 1)) + 1 = 1024 + written + (cnt - m) by omega, hRd', hNextI, hCtxPres]
      · intro a ha
        rw [hOut' a (fun k hk => by
          rw [show written + (cnt - m) + k = written + i + (k + 1) by dsimp only [i]; omega]
          exact ha (k + 1) (by omega))]
        dsimp only [s9, s8, s7, s6, mN]
        exact writeU8Bv_apply_ne _ _ _ _ (by simpa [Nat.add_zero] using ha 0 (by omega))
  simpa using hInd cnt (Nat.le_refl cnt) st hnh hpc hrdi hrsi hr8 hr9 (by simpa using hr10) (by simpa using hrcx)

/-- **Sponge Squeeze Loop (`pc 2115 -> 2202`)**:
Extracts `outLen - written` bytes from `ctx[0..rate)` into `io[1024 + written .. 1024 + outLen)`,
re-permuting `ctx[0..200)` via `kPerm24_sound` between rate blocks, finishing at `sq_done` (`pc 2202`)
with `r9 = outLen`, exact `keccakSqueeze` bytes in `io[1024 + written .. 1024 + outLen)`, and zero writes
outside `ctx[0..656) ∪ io[1024 + written .. 1024 + outLen)`. -/
private theorem kSqueezeLoop_sound
    (ctx io : BitVec 64) (rate padByte outLen msgLen : Nat)
    (hr1 : 0 < rate) (hr2 : rate ≤ 200) (hout : outLen ≤ 512)
    (hdisjBuf : DisjointSpan ctx 1024 io 2048) :
    ∀ (fuel written : Nat) (st : SuperoptState),
      written ≤ outLen →
      outLen - written < fuel →
      st.halted = false →
      st.pc = 2115 →
      st.regs .rdi = ctx →
      SpongeMetaAt st.mem ctx io rate padByte outLen msgLen →
      RcTableAt st.mem (ctx + 400#64) →
      readU64 st.mem (ctx + 648#64) = BitVec.ofNat 64 written →
      readU64 st.mem (ctx + 656#64) = 2#64 →
      ∃ (steps : Nat) (st' : SuperoptState),
        execFastKeccak keccakF1600FastChunks.flatten steps st = some st' ∧
        st'.halted = false ∧
        st'.pc = 2202 ∧
        st'.regs .r9 = BitVec.ofNat 64 outLen ∧
        st'.regs .rsp = st.regs .rsp ∧
        readBytesMem st'.mem io (1024 + written) (outLen - written) =
          keccakSqueeze rate fuel (keccakStateOfMem st.mem ctx) (outLen - written) ∧
        (∀ a : BitVec 64,
          (∀ k : Nat, k < 664 → a ≠ ctx + BitVec.ofNat 64 k) →
          (∀ k : Nat, k < outLen - written → a ≠ (io + 1024#64) + BitVec.ofNat 64 (written + k)) →
          st'.mem a = st.mem a) ∧
        st'.ymms = st.ymms := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro written st hw hremLt hnh hpc hrdi hmeta hrc hwMem htag2
    let rem := outLen - written
    -- Squeeze head (6 insts, 2115 -> 2152)
    let rg1 := updateReg st.regs .rsi io
    let rg2 := updateReg rg1 .rsi (io + 1024#64)
    let rg3 := updateReg rg2 .r8 (BitVec.ofNat 64 rate)
    let rg4 := updateReg rg3 .r9 (BitVec.ofNat 64 outLen)
    let rg5 := updateReg rg4 .r10 (BitVec.ofNat 64 written)
    let rg6 := updateReg rg5 .rcx 0#64
    let s1 : SuperoptState := { st with regs := rg1, pc := 2122, steps := st.steps + 1 }
    let s2 : SuperoptState := { s1 with regs := rg2, pc := 2129, steps := s1.steps + 1 }
    let s3 : SuperoptState := { s2 with regs := rg3, pc := 2136, steps := s2.steps + 1 }
    let s4 : SuperoptState := { s3 with regs := rg4, pc := 2143, steps := s3.steps + 1 }
    let s5 : SuperoptState := { s4 with regs := rg5, pc := 2150, steps := s4.steps + 1 }
    let s6 : SuperoptState := { s5 with regs := rg6, flags := flagsOfTest 0#64, pc := 2152, steps := s5.steps + 1 }
    have h608  : BitVec.signExtend 64 (608#32)  = 608#64  := rfl
    have h1024 : BitVec.signExtend 64 (1024#32) = 1024#64 := rfl
    have h616  : BitVec.signExtend 64 (616#32)  = 616#64  := rfl
    have h632  : BitVec.signExtend 64 (632#32)  = 632#64  := rfl
    have h648  : BitVec.signExtend 64 (648#32)  = 648#64  := rfl
    have hHeadBlk : execFastBlock kSqHeadInsts st = some s6 := by
      unfold kSqHeadInsts
      refine execFastBlock_cons (st1 := s1) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, hrdi, h608, hmeta.2.1, hpc, s1, rg1]) (by rw [hpc]) ?_
      refine execFastBlock_cons (st1 := s2) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, s1, s2, rg1, rg2, updateReg, beq_self_eq_true, ↓reduceIte, h1024]) rfl ?_
      refine execFastBlock_cons (st1 := s3) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s2, s1, s3, rg2, rg1, rg3, updateReg, show (Gpr.rdi == .rsi) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdi, h616, hmeta.2.2.1]) rfl ?_
      refine execFastBlock_cons (st1 := s4) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s3, s2, s1, s4, rg3, rg2, rg1, rg4, updateReg, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .rsi) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdi, h632, hmeta.2.2.2.2.1]) rfl ?_
      refine execFastBlock_cons (st1 := s5) (len := 7) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, s4, s3, s2, s1, s5, rg4, rg3, rg2, rg1, rg5, updateReg, show (Gpr.rdi == .r9) = false by decide, show (Gpr.rdi == .r8) = false by decide, show (Gpr.rdi == .rsi) = false by decide, Bool.false_eq_true, ↓reduceIte, hrdi, h648, hwMem]) rfl ?_
      refine execFastBlock_cons (st1 := s6) (len := 2) rfl hnh (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s5, s4, s3, s2, s1, s6, rg6]) rfl rfl
    have hex6 := matchFastBlockAt_sound _ kSqHeadInsts st s6 (hpc ▸ keccak_match_sqHead) hHeadBlk
    rcases kSqCopyLoop_sound ctx io rate outLen written hr2 hout hw hdisjBuf s6 hnh rfl
      (by simp [s6, rg6, rg5, rg4, rg3, rg2, rg1, updateReg, hrdi])
      (by simp [s6, rg6, rg5, rg4, rg3, rg2, updateReg])
      (by simp [s6, rg6, rg5, rg4, rg3, updateReg])
      (by simp [s6, rg6, rg5, rg4, updateReg])
      (by simp [s6, rg6, rg5, updateReg])
      (by simp [s6, rg6, updateReg]) with
      ⟨stCopy, s7, hexCopy, hnh7, hpc7, h7rdi, h7r9, h7r10, h7rsp, hRd7, hOut7, h7ymm⟩
    by_cases hle : rem ≤ rate
    · have hmin : rate.min (outLen - written) = outLen - written := Nat.min_eq_right hle
      have hDoneEq : written + rate.min (outLen - written) = outLen := by rw [hmin]; omega
      refine ⟨6 + stCopy, s7, (execFastKeccak_add _ 6 stCopy st s6 hex6).trans hexCopy,
        hnh7, by simpa [hDoneEq] using hpc7, h7r9,
        by rw [h7rsp]; simp [s6, rg6, rg5, rg4, rg3, rg2, rg1, updateReg],
        ?_, fun a _ haIo => hOut7 a (fun k hk => haIo k (by rw [hmin] at hk; exact hk)), h7ymm⟩
      · by_cases hrem0 : rem = 0
        · simp [keccakSqueeze, hrem0, rem, readBytesMem]
        · simp only [keccakSqueeze, beq_iff_eq, hrem0, hle, ↓reduceIte, rem]
          rw [keccakReadBlockAux_congr _ st.mem ctx 0 (outLen - written) (by dsimp only [rem] at *; omega) rfl]
          simpa [hmin, show s6.mem = st.mem from rfl] using hRd7
    · -- More blocks needed: rem > rate, so min(rate, rem) = rate, written + rate < outLen!
      have hmin : rate.min (outLen - written) = rate := Nat.min_eq_left (by dsimp only [rem] at *; omega)
      have hNotDone : written + rate.min (outLen - written) ≠ outLen := by rw [hmin]; dsimp only [rem] at *; omega
      have hpc2190 : s7.pc = 2190 := by simpa [hNotDone] using hpc7
      have h7r10' : s7.regs .r10 = BitVec.ofNat 64 (written + rate) := by simpa [hmin] using h7r10
      let m8 := writeU64 s7.mem (ctx + 648#64) (BitVec.ofNat 64 (written + rate))
      let s8 : SuperoptState := { s7 with mem := m8, pc := 2197, steps := s7.steps + 1 }
      let s9 : SuperoptState := { s8 with pc := 417, steps := s8.steps + 1 }
      have hs8 : stepFastKeccak keccakF1600FastChunks.flatten s7 = some s8 := by
        unfold stepFastKeccak
        simp only [hnh7, Bool.false_eq_true, ↓reduceIte, hpc2190, keccak_dec_2190, stepFastKeccakInst, stepSuperoptInst,
          DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, h7rdi, h7r10', h648, s8, m8]
      have hT417 : applyRel32 2202 (0xfffff907#32) = some 417 := rfl
      have hs9 : stepFastKeccak keccakF1600FastChunks.flatten s8 = some s9 := by
        unfold stepFastKeccak
        simp only [s8, hnh7, Bool.false_eq_true, ↓reduceIte, keccak_dec_2197, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, hT417, Option.getD_some, s9]
      have hOut9 : ∀ a : BitVec 64, (∀ k : Nat, k < 8 → a ≠ ctx + BitVec.ofNat 64 (648 + k)) →
          (∀ k : Nat, k < rate → a ≠ (io + 1024#64) + BitVec.ofNat 64 (written + k)) → s9.mem a = st.mem a := by
        intro a ha648 haIo
        dsimp only [s9, s8, m8]
        rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact ha648 j hj),
            hOut7 a (fun k hk => haIo k (by rw [hmin] at hk; exact hk))]
      have hRc9 : RcTableAt s9.mem (ctx + 400#64) := rcTable_of_out hrc (fun k hk =>
        hOut9 _ (fun j hj => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                (fun j hj heq => by rw [bv64_add_ofNat_assoc] at heq; exact hdisjBuf (400 + k) (1024 + (written + j)) (by omega) (by omega) heq))
      have hMeta9 : SpongeMetaAt s9.mem ctx io rate padByte outLen msgLen := spongeMeta_of_out hmeta (fun j h1 h2 =>
        hOut9 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hdisjBuf j (1024 + (written + k)) (by omega) (by omega) heq))
      rcases kPerm24_sound s9 ctx hRc9 hnh7 rfl h7rdi with
        ⟨sP, hexPerm, hnhP, hpcP, hPermSt, hRcAfter, hOutPerm, hPrdi, hPrsp, hPymm⟩
      have hTag2P : readU64 sP.mem (ctx + 656#64) = 2#64 := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (m2 := st.mem) (fun j hj => by
          rw [hOutPerm _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))]
          exact hOut9 _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                        (fun k hk heq => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc] at heq; exact hdisjBuf (656 + j) (1024 + (written + k)) (by omega) (by omega) heq)),
          readMem64Le_eq_readU64]
        exact htag2
      have hOffNext : readU64 sP.mem (ctx + 648#64) = BitVec.ofNat 64 (written + rate) := by
        rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => hOutPerm _ (fun k hk => by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
            readMem64Le_eq_readU64]
        dsimp only [s9, s8, m8]; rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
      rcases kPermExit_sound sP ctx 2#64 hnhP hpcP hPrdi hTag2P with
        ⟨sNext, hexExit, hnhN, hpcN, hNrdi, hNrsp, hNmem, hNymm⟩
      have hMetaN : SpongeMetaAt sNext.mem ctx io rate padByte outLen msgLen := spongeMeta_of_out hMeta9 (fun j h1 h2 => by
        rw [hNmem]; exact hOutPerm _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)))
      rcases ih (written + rate) sNext (by omega) (by omega) hnhN (by simpa using hpcN) hNrdi hMetaN
        (by rw [hNmem]; exact hRcAfter) (by rw [hNmem]; exact hOffNext) (by rw [hNmem]; exact hTag2P) with
        ⟨stTail, sEnd, hexTail, hnhE, hpcE, hEr9, hErsp, hRdTail, hOutE, hEymm⟩
      have hexPre : execFastKeccak keccakF1600FastChunks.flatten (6 + stCopy + 1 + 1 + 4732 + 7) st = some sNext := by
        have hA := execFastKeccak_chain hex6 hexCopy rfl
        have hB := execFastKeccak_chain hA (execFastKeccak_one hnh7 hs8) rfl
        have hC := execFastKeccak_chain hB (execFastKeccak_one hnh7 hs9) rfl
        have hD := execFastKeccak_chain hC hexPerm rfl
        exact execFastKeccak_chain hD (by simpa using hexExit) rfl
      have hS9St : keccakStateOfMem s9.mem ctx = keccakStateOfMem st.mem ctx := by
        apply keccakState_eq_of_lanes; intro i hi
        rw [keccakGetLane_stateOfMem _ _ i hi, keccakGetLane_stateOfMem _ _ i hi]; congr 1
        rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
        exact readMem64Le_congr (fun j hj => by
          rw [bv64_add_ofNat_assoc]
          exact hOut9 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
                        (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hdisjBuf (8 * i + j) (1024 + (written + k)) (by omega) (by omega) heq))
      have hRdFirst : readBytesMem sEnd.mem io (1024 + written) rate = readBytesMem st.mem ctx 0 rate := by
        have hEq1 : readBytesMem sEnd.mem io (1024 + written) rate = readBytesMem s7.mem io (1024 + written) rate := by
          apply readBytesMem_congr; intro j hj
          have hA : io + BitVec.ofNat 64 (1024 + written + j) = (io + 1024#64) + BitVec.ofNat 64 (written + j) := by
            rw [bv64_add_ofNat_assoc, show 1024 + (written + j) = 1024 + written + j by omega]
          rw [hOutE _ (fun k hk heq => hdisjBuf k (1024 + written + j) (by omega) (by omega) heq.symm)
                      (fun k hk heq => by rw [hA] at heq; rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc] at heq; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega) heq),
              hNmem, hOutPerm _ (fun k hk heq => hdisjBuf k (1024 + written + j) (by omega) (by omega) heq.symm)]
          dsimp only [s9, s8, m8]
          exact writeU64_outside _ _ _ _ (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hdisjBuf (648 + k) (1024 + written + j) (by omega) (by omega) heq.symm)
        rw [hEq1]; simpa [hmin, show s6.mem = st.mem from rfl] using hRd7
      refine ⟨_, sEnd, (execFastKeccak_add _ _ stTail st sNext hexPre).trans hexTail,
        hnhE, hpcE, hEr9,
        by rw [hErsp, hNrsp, hPrsp, h7rsp]; simp [s6, rg6, rg5, rg4, rg3, rg2, rg1, updateReg],
        ?_, ?_, by rw [hEymm, hNymm, hPymm, h7ymm]⟩
      · have hremNe : outLen - written ≠ 0 := by dsimp only [rem] at *; omega
        have hnotLe : ¬(outLen - written ≤ rate) := hle
        have hRhs : keccakSqueeze rate (f + 1) (keccakStateOfMem st.mem ctx) (outLen - written) =
            readBytesMem st.mem ctx 0 rate ++
            keccakSqueeze rate f (keccakF1600 (keccakStateOfMem st.mem ctx)) (outLen - (written + rate)) := by
          simp only [keccakSqueeze, beq_iff_eq, hremNe, hnotLe, ↓reduceIte]
          rw [keccakReadBlockAux_congr _ st.mem ctx 0 rate (by omega) rfl, Nat.sub_sub]
        have hLhs : readBytesMem sEnd.mem io (1024 + written) (outLen - written) =
            readBytesMem sEnd.mem io (1024 + written) rate ++
            readBytesMem sEnd.mem io (1024 + (written + rate)) (outLen - (written + rate)) := by
          have hSplit : outLen - written = rate + (outLen - (written + rate)) := by dsimp only [rem] at *; omega
          calc readBytesMem sEnd.mem io (1024 + written) (outLen - written)
              = readBytesMem sEnd.mem io (1024 + written) (rate + (outLen - (written + rate))) := by rw [← hSplit]
            _ = readBytesMem sEnd.mem io (1024 + written) rate ++
                readBytesMem sEnd.mem io (1024 + written + rate) (outLen - (written + rate)) := readBytesMem_append _ _ _ _ _
            _ = readBytesMem sEnd.mem io (1024 + written) rate ++
                readBytesMem sEnd.mem io (1024 + (written + rate)) (outLen - (written + rate)) := by rw [show 1024 + written + rate = 1024 + (written + rate) by omega]
        rw [hLhs, hRhs, hRdFirst, hRdTail, hNmem, hPermSt, hS9St]
      · intro a haCtx haIo
        rw [hOutE a haCtx (fun k hk => by rw [show written + rate + k = written + (rate + k) by omega]; exact haIo (rate + k) (by omega)),
            hNmem, hOutPerm a (fun k hk => haCtx k (by omega))]
        exact hOut9 a (fun k hk => haCtx (648 + k) (by omega)) (fun k hk => haIo k (by omega))

private def kSpongeMetaSaveInsts : List FastKeccakInst :=
  [ .superopt (.storeMemDisp .u64 .rdi (.disp32 (600#32)) .rdi),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (608#32)) .rsi),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (616#32)) .r8),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (624#32)) .r9),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (632#32)) .r10),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (640#32)) .rcx),
    .superopt (.linked (.base (.xorSelf32 .rax))),
    .superopt (.storeMemDisp .u64 .rdi (.disp32 (648#32)) .rax) ]

private theorem keccak_match_spongeMetaSave :
    matchFastBlockAt keccakF1600FastChunks.flatten 1509 kSpongeMetaSaveInsts = true :=
  matchFastChunks_to_block keccakF1600FastChunks 1509 kSpongeMetaSaveInsts rfl

/-- Shared Sponge Entry (`pc 1499 -> halted`) for `op ∈ {2, 3, 4}` once `(r8=rate, r9=padByte, r10=outLen)` are loaded! -/
private theorem kSpongeEntry_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (rate padByte outLen : Nat)
    (hr1 : 0 < rate) (hr2 : rate ≤ 200) (hpad : padByte < 256)
    (hout : outLen ≤ 512) (hmsg : init.rcx.toNat ≤ 1024)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (hstack : keccakF1600FastStaticStackBound ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600FastEntryPre init writable)
    (st : SuperoptState)
    (hnh : st.halted = false) (hpc : st.pc = 1499)
    (hmem : st.mem = mkUnifiedMem init.rsp0 stackLimit init.mem0 stackMem0 init.retAddr)
    (hrdi : st.regs .rdi = init.rdi) (hrsi : st.regs .rsi = init.rsi) (hrcx : st.regs .rcx = init.rcx)
    (hr8 : st.regs .r8 = BitVec.ofNat 64 rate)
    (hr9 : st.regs .r9 = BitVec.ofNat 64 padByte)
    (hr10 : st.regs .r10 = BitVec.ofNat 64 outLen)
    (hbx : st.regs .rbx = init.rbx0) (hbp : st.regs .rbp = init.rbp0)
    (h12 : st.regs .r12 = init.r12_0) (h13 : st.regs .r13 = init.r13_0)
    (h14 : st.regs .r14 = init.r14_0) (h15 : st.regs .r15 = init.r15_0)
    (hrsp : st.regs .rsp = init.rsp0) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps st = some post ∧
      post.halted = true ∧
      post.regs .rax = BitVec.ofNat 64 outLen ∧
      readBytesMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) init.rsi 1024 outLen =
        keccakSponge rate padByte outLen (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
      memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 ∧
      (∀ (r : YmmReg) (bit : Nat), 128 ≤ bit → bit < 256 → (post.ymms r).getLsbD bit = false) := by
  have hstack56 : 56 ≤ stackLimit := hstack
  have hlim64 : stackLimit + 8 < 2 ^ 64 := hdisj.1
  rcases kCtxIoDisjFromStack48 init writable stackLimit hstack56 hdisj hpre with ⟨hCtxF, hIoF, hCtxNS, hIoNS⟩
  -- 1. Push 6 callee-saved regs (1499 -> 1509)
  rcases kPushCallee_sound 1499 keccak_match_spongePush st init.rsp0 hnh hpc hrsp with
    ⟨s1, hexPush, hnh1, hpc1, hrsp1, ho1, _, hbx1, hbp1, h12_1, h13_1, h14_1, h15_1, hOut1⟩
  have h1rdi : s1.regs .rdi = init.rdi := by rw [ho1 .rdi (by decide), hrdi]
  have h1rsi : s1.regs .rsi = init.rsi := by rw [ho1 .rsi (by decide), hrsi]
  have h1rcx : s1.regs .rcx = BitVec.ofNat 64 init.rcx.toNat := by
    rw [ho1 .rcx (by decide), hrcx]; apply BitVec.eq_of_toNat_eq; simp
  have h1r8  : s1.regs .r8  = BitVec.ofNat 64 rate := by rw [ho1 .r8 (by decide), hr8]
  have h1r9  : s1.regs .r9  = BitVec.ofNat 64 padByte := by rw [ho1 .r9 (by decide), hr9]
  have h1r10 : s1.regs .r10 = BitVec.ofNat 64 outLen := by rw [ho1 .r10 (by decide), hr10]
  -- 2. Save 7 metadata slots (1509 -> 1560)
  let mM1 := writeU64 s1.mem (init.rdi + 600#64) init.rdi
  let mM2 := writeU64 mM1    (init.rdi + 608#64) init.rsi
  let mM3 := writeU64 mM2    (init.rdi + 616#64) (BitVec.ofNat 64 rate)
  let mM4 := writeU64 mM3    (init.rdi + 624#64) (BitVec.ofNat 64 padByte)
  let mM5 := writeU64 mM4    (init.rdi + 632#64) (BitVec.ofNat 64 outLen)
  let mM6 := writeU64 mM5    (init.rdi + 640#64) (BitVec.ofNat 64 init.rcx.toNat)
  let mM7 := writeU64 mM6    (init.rdi + 648#64) 0#64
  let sm1 : SuperoptState := { s1  with mem := mM1, pc := 1516, steps := s1.steps + 1 }
  let sm2 : SuperoptState := { sm1 with mem := mM2, pc := 1523, steps := sm1.steps + 1 }
  let sm3 : SuperoptState := { sm2 with mem := mM3, pc := 1530, steps := sm2.steps + 1 }
  let sm4 : SuperoptState := { sm3 with mem := mM4, pc := 1537, steps := sm3.steps + 1 }
  let sm5 : SuperoptState := { sm4 with mem := mM5, pc := 1544, steps := sm4.steps + 1 }
  let sm6 : SuperoptState := { sm5 with mem := mM6, pc := 1551, steps := sm5.steps + 1 }
  let sm7 : SuperoptState := { sm6 with regs := updateReg s1.regs .rax 0#64, flags := flagsOfTest 0#64, pc := 1553, steps := sm6.steps + 1 }
  let s2  : SuperoptState := { sm7 with mem := mM7, pc := 1560, steps := sm7.steps + 1 }
  have h600 : BitVec.signExtend 64 (600#32) = 600#64 := rfl
  have h608 : BitVec.signExtend 64 (608#32) = 608#64 := rfl
  have h616 : BitVec.signExtend 64 (616#32) = 616#64 := rfl
  have h624 : BitVec.signExtend 64 (624#32) = 624#64 := rfl
  have h632 : BitVec.signExtend 64 (632#32) = 632#64 := rfl
  have h640 : BitVec.signExtend 64 (640#32) = 640#64 := rfl
  have h648 : BitVec.signExtend 64 (648#32) = 648#64 := rfl
  have hMetaBlk : execFastBlock kSpongeMetaSaveInsts s1 = some s2 := by
    unfold kSpongeMetaSaveInsts
    refine execFastBlock_cons (st1 := sm1) (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, h1rdi, h600, hpc1, sm1, mM1]) (by rw [hpc1]) ?_
    refine execFastBlock_cons (st1 := sm2) (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sm1, sm2, h1rdi, h1rsi, h608, mM2]) rfl ?_
    refine execFastBlock_cons (st1 := sm3) (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sm2, sm1, sm3, h1rdi, h1r8, h616, mM3]) rfl ?_
    refine execFastBlock_cons (st1 := sm4) (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sm3, sm2, sm1, sm4, h1rdi, h1r9, h624, mM4]) rfl ?_
    refine execFastBlock_cons (st1 := sm5) (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sm4, sm3, sm2, sm1, sm5, h1rdi, h1r10, h632, mM5]) rfl ?_
    refine execFastBlock_cons (st1 := sm6) (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sm5, sm4, sm3, sm2, sm1, sm6, h1rdi, h1rcx, h640, mM6]) rfl ?_
    refine execFastBlock_cons (st1 := sm7) (len := 2) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, stepBaseInst, sm6, sm5, sm4, sm3, sm2, sm1, sm7]) rfl ?_
    refine execFastBlock_cons (st1 := s2)  (len := 7) rfl hnh1 (by simp only [stepFastKeccakInst, stepSuperoptInst, DispKind.toBV64, MemWidth.toStoreWidth, writeStoreWidth, sm7, sm6, sm5, sm4, sm3, sm2, sm1, s2, updateReg, beq_self_eq_true, show (Gpr.rdi == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte, h1rdi, h648, mM7]) rfl rfl
  have hexMeta := matchFastBlockAt_sound _ kSpongeMetaSaveInsts s1 s2 ((by simpa using hpc1 : s1.pc = 1509) ▸ keccak_match_spongeMetaSave) hMetaBlk
  -- 3. AVX2 zero 200 B (1560 -> 1609)
  rcases kAvx2Zero200_sound s2 init.rdi hnh1 rfl (by simp [s2, sm7, updateReg, h1rdi]) (by simp [s2, sm7, updateReg]) with
    ⟨s3, hexZero, hnh3, hpc3, hZero3, hOut3, hr3, ⟨y3, hy3⟩⟩
  -- 4. RC table init (1609 -> 1896)
  rcases kRcInit_sound 1609 keccak_match_spongeRcInit s3 init.rdi hnh3 hpc3 (by rw [hr3]; simp [s2, sm7, updateReg, h1rdi]) with
    ⟨s4, hexRc, hnh4, hpc4, hRc4, hOut4, h4rdi, h4rsp, h4ymm⟩
  -- Build SpongeMetaAt & zero state & off=0 on s4
  have hReadSlot : ∀ (m : Mem) (p q : Nat) (v : BitVec 64), p + 8 ≤ q ∨ q + 8 ≤ p → p < 656 → q < 656 →
      readU64 (writeU64 m (init.rdi + BitVec.ofNat 64 q) v) (init.rdi + BitVec.ofNat 64 p) = readU64 m (init.rdi + BitVec.ofNat 64 p) := fun m p q v hsep hp hq => by
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64,
        readMem64Le_congr (fun c hc => writeMem64Le_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne (by omega) (by omega) (by omega))),
        readMem64Le_eq_readU64]
  have hReadEq : ∀ (m : Mem) (addr v : BitVec 64), readU64 (writeU64 m addr v) addr = v := fun m a v => by
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64, readMem64Le_writeMem64Le_eq]
  have hMeta2 : SpongeMetaAt s2.mem init.rdi init.rsi rate padByte outLen init.rcx.toNat := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [s2, mM7, mM6, mM5, mM4, mM3, mM2, mM1]
    · rw [hReadSlot _ 600 648 _ (by omega) (by decide) (by decide), hReadSlot _ 600 640 _ (by omega) (by decide) (by decide),
          hReadSlot _ 600 632 _ (by omega) (by decide) (by decide), hReadSlot _ 600 624 _ (by omega) (by decide) (by decide),
          hReadSlot _ 600 616 _ (by omega) (by decide) (by decide), hReadSlot _ 600 608 _ (by omega) (by decide) (by decide), hReadEq]
    · rw [hReadSlot _ 608 648 _ (by omega) (by decide) (by decide), hReadSlot _ 608 640 _ (by omega) (by decide) (by decide),
          hReadSlot _ 608 632 _ (by omega) (by decide) (by decide), hReadSlot _ 608 624 _ (by omega) (by decide) (by decide),
          hReadSlot _ 608 616 _ (by omega) (by decide) (by decide), hReadEq]
    · rw [hReadSlot _ 616 648 _ (by omega) (by decide) (by decide), hReadSlot _ 616 640 _ (by omega) (by decide) (by decide),
          hReadSlot _ 616 632 _ (by omega) (by decide) (by decide), hReadSlot _ 616 624 _ (by omega) (by decide) (by decide), hReadEq]
    · rw [hReadSlot _ 624 648 _ (by omega) (by decide) (by decide), hReadSlot _ 624 640 _ (by omega) (by decide) (by decide),
          hReadSlot _ 624 632 _ (by omega) (by decide) (by decide), hReadEq]
    · rw [hReadSlot _ 632 648 _ (by omega) (by decide) (by decide), hReadSlot _ 632 640 _ (by omega) (by decide) (by decide), hReadEq]
    · rw [hReadSlot _ 640 648 _ (by omega) (by decide) (by decide), hReadEq]
  have hMeta4 : SpongeMetaAt s4.mem init.rdi init.rsi rate padByte outLen init.rcx.toNat := spongeMeta_of_out hMeta2 (fun off h1 h2 => by
    rw [hOut4 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
        hOut3 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))])
  have hOff4 : readU64 s4.mem (init.rdi + 648#64) = 0#64 := by
    rw [← readMem64Le_eq_readU64, readMem64Le_congr (fun j hj => by
      rw [bv64_add_ofNat_assoc, hOut4 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)),
          hOut3 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega))]),
      readMem64Le_eq_readU64]
    dsimp only [s2, mM7]; exact hReadEq _ _ _
  have hZeroSt4 : keccakStateOfMem s4.mem init.rdi = keccakZero := by
    apply keccakState_eq_of_lanes; intro i hi
    rw [keccakGetLane_stateOfMem _ _ i hi]
    have hzLane : readU64 s4.mem (init.rdi + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      have hAll0 : ∀ j < 8, s4.mem (init.rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = 0 := fun j hj => by
        rw [bv64_add_ofNat_assoc, hOut4 _ (fun k hk => bv64_add_ofNat_ne (by omega) (by omega) (by omega)), hZero3 (8 * i + j) (by omega)]
      rw [← readMem64Le_eq_readU64, readMem64Le_congr (m2 := fun _ => 0) (fun j hj => hAll0 j hj)]; simp [readMem64Le]
    rw [hzLane]; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
    | _ + 25 => omega
  -- 5. Absorb loop (1896 -> 2115)
  rcases kAbsorbLoop_sound init.rdi init.rsi rate padByte outLen init.rcx.toNat hr1 hr2 hpad hmsg hdisjBuf
    (init.rcx.toNat + 1) 0 s4 (Nat.zero_le _) (by omega) hnh4 hpc4 h4rdi hMeta4 hRc4 hOff4 with
    ⟨stAbs, s5, hexAbs, hnh5, hpc5, h5rdi, h5rsp, hAbsSt, hMeta5, hRc5, hOff5, hTag5, hOut5, h5ymm⟩
  -- 6. Squeeze loop (2115 -> 2202)
  rcases kSqueezeLoop_sound init.rdi init.rsi rate padByte outLen init.rcx.toNat hr1 hr2 hout hdisjBuf
    (outLen + 1) 0 s5 (Nat.zero_le _) (by omega) hnh5 hpc5 h5rdi hMeta5 hRc5 hOff5 hTag5 with
    ⟨stSq, s6, hexSq, hnh6, hpc6, h6r9, h6rsp, hSqRd, hOut6, h6ymm⟩
  -- 7. mov rax, r9 (2202 -> 2205) + pop 6 callee-saved regs + ret (2205 -> halted)
  let s7 : SuperoptState := { s6 with regs := updateReg s6.regs .rax (BitVec.ofNat 64 outLen), pc := 2205, steps := s6.steps + 1 }
  have hs7 : stepFastKeccak keccakF1600FastChunks.flatten s6 = some s7 := by
    unfold stepFastKeccak
    simp only [hnh6, Bool.false_eq_true, ↓reduceIte, hpc6, keccak_dec_2202, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, h6r9, s7]
  have h7rsp : s7.regs .rsp = init.rsp0 - 48#64 := by
    simp only [s7, updateReg, show (Gpr.rsp == .rax) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [h6rsp, h5rsp, h4rsp, hr3]; simp [s2, sm7, updateReg, hrsp1]
  rcases kPopCalleeRet_sound 2205 keccak_match_spongePopRet s7 init.rsp0 hnh6 rfl h7rsp with
    ⟨sF, hexPop, hhaltF, hraxF, hrspF, h15F, h14F, h13F, h12F, hbpF, hbxF, hmemF, hymmF⟩
  have hexAll : execFastKeccak keccakF1600FastChunks.flatten (6 + 8 + 9 + 49 + stAbs + stSq + 1 + 7) st = some sF := by
    have hA := execFastKeccak_chain hexPush hexMeta rfl
    have hB := execFastKeccak_chain hA hexZero rfl
    have hC := execFastKeccak_chain hB hexRc rfl
    have hD := execFastKeccak_chain hC hexAbs rfl
    have hE := execFastKeccak_chain hD hexSq rfl
    have hF := execFastKeccak_chain hE (execFastKeccak_one hnh6 hs7) rfl
    exact execFastKeccak_chain hF hexPop rfl
  -- Outside ctx[0..664) ∪ io[1024..1024+outLen) preservation from s1 to sF
  have hMemPostS1 : ∀ a : BitVec 64,
      (∀ k < 664, a ≠ init.rdi + BitVec.ofNat 64 k) →
      (∀ k < outLen, a ≠ (init.rsi + 1024#64) + BitVec.ofNat 64 k) →
      sF.mem a = s1.mem a := by
    intro a haCtx haIo
    rw [hmemF, show s7.mem = s6.mem from rfl,
        hOut6 a haCtx (fun k hk => by simpa [Nat.zero_add] using haIo k (by omega)),
        hOut5 a haCtx,
        hOut4 a (fun k hk => haCtx (400 + k) (by omega)),
        hOut3 a (fun k hk => haCtx k (by omega))]
    dsimp only [s2, mM7, mM6, mM5, mM4, mM3, mM2, mM1]
    rw [writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (648 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (640 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (632 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (624 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (616 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (608 + j) (by omega)),
        writeU64_outside _ _ _ _ (fun j hj => by rw [bv64_add_ofNat_assoc]; exact haCtx (600 + j) (by omega))]
  have hFramePres : ∀ off : Nat, off + 8 ≤ 48 →
      readU64 s7.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off) = readU64 s1.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off) := by
    intro off hoff
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by
      have hEq : s7.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
                 sF.mem ((init.rsp0 - 48#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by rw [hmemF]
      rw [hEq, bv64_add_ofNat_assoc]
      exact hMemPostS1 _
        (fun k hk heq => hCtxF k (by omega) (off + j) (by omega) heq.symm)
        (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hIoF (1024 + k) (by omega) (off + j) (by omega) heq.symm))
  have hMsgEq : readBytesMem s4.mem init.rsi 0 init.rcx.toNat = readBytesMem init.mem0 init.rsi 0 init.rcx.toNat := by
    apply readBytesMem_congr; intro j hj
    rw [Nat.zero_add,
        hOut4 _ (fun k hk heq => hdisjBuf (400 + k) j (by omega) (by omega) heq.symm),
        hOut3 _ (fun k hk heq => hdisjBuf k j (by omega) (by omega) heq.symm)]
    dsimp only [s2, mM7, mM6, mM5, mM4, mM3, mM2, mM1]
    rw [writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (648 + c) j (by omega) (by omega) heq.symm),
        writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (640 + c) j (by omega) (by omega) heq.symm),
        writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (632 + c) j (by omega) (by omega) heq.symm),
        writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (624 + c) j (by omega) (by omega) heq.symm),
        writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (616 + c) j (by omega) (by omega) heq.symm),
        writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (608 + c) j (by omega) (by omega) heq.symm),
        writeU64_outside _ _ _ _ (fun c hc => by rw [bv64_add_ofNat_assoc]; exact fun heq => hdisjBuf (600 + c) j (by omega) (by omega) heq.symm),
        hOut1 _ (fun c hc => hIoF j (by omega) c hc), hmem]
    exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr _ (hIoNS j (by omega))
  have hOutEq : readBytesMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 sF.mem) init.rsi 1024 outLen =
      readBytesMem s6.mem init.rsi 1024 outLen := by
    apply readBytesMem_congr; intro j hj
    have hns := hIoNS (1024 + j) (by omega)
    have hb : inStackRegionB init.rsp0 stackLimit (init.rsi + BitVec.ofNat 64 (1024 + j)) = false :=
      Bool.eq_false_iff.mpr (fun h => hns ((inStackRegionB_iff init.rsp0 stackLimit hlim64 _).mp h))
    simp only [unifiedToHeapMem, hb, Bool.false_eq_true, ↓reduceIte, hmemF, show s7.mem = s6.mem from rfl]
  have hFrame : memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 sF.mem) writable := by
    intro a haOut
    have hctxSpan : inAnyRangeSpanB init.rdi 1024 writable = true := by
      have hw := hpre.2.1 (0, 1024) (by simp [keccakF1600FastEntryPre])
      rcases hw.2.2.2 with h0 | hsp; exact absurd h0 (by decide); simpa [X86_64CallLinkSem.argAt4] using hsp
    have hioSpan : inAnyRangeSpanB init.rsi 2048 writable = true := by
      have hw := hpre.2.1 (1, 2048) (by simp [keccakF1600FastEntryPre])
      rcases hw.2.2.2 with h0 | hsp; exact absurd h0 (by decide); simpa [X86_64CallLinkSem.argAt4] using hsp
    have hNotIn : ∀ (base : BitVec 64) (len : Nat), len < 2 ^ 64 → inAnyRangeSpanB base len writable = true →
        ∀ k < len, a ≠ base + BitVec.ofNat 64 k := by
      intro base len hlen hsp k hk heq
      rcases NobleMemSem.inAnyRangeSpanB_exists hsp with ⟨r, hrM, hrS⟩
      exact haOut r hrM (heq ▸ NobleMemSem.span_byte_inRange_offset base len k r hlen hk hrS)
    unfold unifiedToHeapMem
    cases hb : inStackRegionB init.rsp0 stackLimit a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hns : ¬ inStackRegion init.rsp0 stackLimit a := fun h => by
        have := (inStackRegionB_iff init.rsp0 stackLimit hlim64 a).mpr h; rw [hb] at this; exact Bool.false_ne_true this
      rw [hMemPostS1 a (fun k hk => hNotIn init.rdi 1024 (by decide) hctxSpan k (by omega))
                       (fun k hk heq => by rw [bv64_add_ofNat_assoc] at heq; exact hNotIn init.rsi 2048 (by decide) hioSpan (1024 + k) (by omega) heq),
          hOut1 a (fun k hk heq => hns (by
            rw [heq]; refine ⟨stackLimit - 48 + k, by omega, ?_⟩
            calc (init.rsp0 - 48#64) + BitVec.ofNat 64 k
                = init.rsp0 - BitVec.ofNat 64 (48 - k) := (bv64_sub_eq_add_sub48 init.rsp0 k (by omega)).symm
              _ = init.rsp0 - BitVec.ofNat 64 stackLimit + BitVec.ofNat 64 (stackLimit - 48 + k) := by
                  have hlt : BitVec.ofNat 64 stackLimit = BitVec.ofNat 64 (48 - k) + BitVec.ofNat 64 (stackLimit - 48 + k) := by
                    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : stackLimit < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : stackLimit - 48 + k < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 48 - k < 2 ^ 64)]; omega
                  rw [hlt, ← BitVec.sub_sub, BitVec.sub_add_cancel])), hmem]
      exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr a hns
    · simp only [↓reduceIte]
  refine ⟨_, sF, hexAll, hhaltF, by rw [hraxF]; simp [s7, updateReg], ?_, hFrame,
    by rw [hbxF, hFramePres 40 (by decide), hbx1, hbx],
    by rw [hbpF, hFramePres 32 (by decide), hbp1, hbp],
    by rw [h12F, hFramePres 24 (by decide), h12_1, h12],
    by rw [h13F, hFramePres 16 (by decide), h13_1, h13],
    by rw [h14F, hFramePres  8 (by decide), h14_1, h14],
    by rw [h15F, hFramePres  0 (by decide), h15_1, h15],
    hrspF,
    fun r bit h128 h256 => by
      rw [hymmF, show s7.ymms = s6.ymms from rfl, h6ymm, h5ymm, h4ymm, hy3, vzeroupper_clears_upper128 y3 r bit h256]
      simp [show ¬(bit < 128) by omega]⟩
  · rw [hOutEq]
    simpa [keccakSponge, readBytesMem_length, hAbsSt, hZeroSt4, hMsgEq] using hSqRd

/-! ### Top-Level Exported Part B Theorems (`op = 2, 3, 4`, Fail-Closed `-1` / `-44`, 5 NIST FIPS 202 KATs) -/

private theorem keccak_dec_1337 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1337 = some (.superopt (.linked (.base (.cmpRI8 .rdx (2#8)))), 1341) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1337 _ 4 rfl
private theorem keccak_dec_1341 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1341 = some (.superopt (.linked (.base (.jccRel32 .ne (0x00000024#32)))), 1347) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1341 _ 6 rfl
private theorem keccak_dec_1347 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1347 = some (.superopt (.linked (.base (.cmpRI32 .rcx (0x400#32)))), 1354) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1347 _ 7 rfl
private theorem keccak_dec_1354 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1354 = some (.superopt (.linked (.base (.jccRel32 .ugt (0x00000358#32)))), 1360) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1354 _ 6 rfl
private theorem keccak_dec_1360 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1360 = some (.superopt (.linked (.base (.movImm32Z .r8 (0x68#32)))), 1366) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1360 _ 6 rfl
private theorem keccak_dec_1366 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1366 = some (.superopt (.linked (.base (.movImm32Z .r9 (0x06#32)))), 1372) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1366 _ 6 rfl
private theorem keccak_dec_1372 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1372 = some (.superopt (.linked (.base (.movImm32Z .r10 (0x30#32)))), 1378) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1372 _ 6 rfl
private theorem keccak_dec_1378 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1378 = some (.superopt (.linked (.base (.jmpRel32 (0x00000074#32)))), 1383) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1378 _ 5 rfl
private theorem keccak_dec_1383 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1383 = some (.superopt (.linked (.base (.cmpRI8 .rdx (3#8)))), 1387) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1383 _ 4 rfl
private theorem keccak_dec_1387 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1387 = some (.superopt (.linked (.base (.jccRel32 .ne (0x00000024#32)))), 1393) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1387 _ 6 rfl
private theorem keccak_dec_1393 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1393 = some (.superopt (.linked (.base (.cmpRI32 .rcx (0x400#32)))), 1400) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1393 _ 7 rfl
private theorem keccak_dec_1400 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1400 = some (.superopt (.linked (.base (.jccRel32 .ugt (0x0000032a#32)))), 1406) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1400 _ 6 rfl
private theorem keccak_dec_1406 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1406 = some (.superopt (.linked (.base (.movImm32Z .r8 (0x48#32)))), 1412) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1406 _ 6 rfl
private theorem keccak_dec_1412 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1412 = some (.superopt (.linked (.base (.movImm32Z .r9 (0x06#32)))), 1418) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1412 _ 6 rfl
private theorem keccak_dec_1418 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1418 = some (.superopt (.linked (.base (.movImm32Z .r10 (0x40#32)))), 1424) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1418 _ 6 rfl
private theorem keccak_dec_1424 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1424 = some (.superopt (.linked (.base (.jmpRel32 (0x00000046#32)))), 1429) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1424 _ 5 rfl
private theorem keccak_dec_1429 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1429 = some (.superopt (.linked (.base (.cmpRI8 .rdx (4#8)))), 1433) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1429 _ 4 rfl
private theorem keccak_dec_1433 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1433 = some (.superopt (.linked (.base (.jccRel32 .ne (0x00000311#32)))), 1439) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1433 _ 6 rfl
private theorem keccak_dec_1439 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1439 = some (.superopt (.linked (.base (.cmpRI32 .rcx (0x400#32)))), 1446) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1439 _ 7 rfl
private theorem keccak_dec_1446 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1446 = some (.superopt (.linked (.base (.jccRel32 .ugt (0x000002fc#32)))), 1452) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1446 _ 6 rfl
private theorem keccak_dec_1452 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1452 = some (.superopt (.loadMemDisp .u64 .r10 .rdi (.disp32 (864#32))), 1459) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1452 _ 7 rfl
private theorem keccak_dec_1459 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1459 = some (.superopt (.linked (.base (.testSelf .r10))), 1462) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1459 _ 3 rfl
private theorem keccak_dec_1462 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1462 = some (.superopt (.linked (.base (.jccRel32 .ne (0x00000006#32)))), 1468) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1462 _ 6 rfl
private theorem keccak_dec_1468 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1468 = some (.superopt (.linked (.base (.movImm32Z .r10 (0x20#32)))), 1474) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1468 _ 6 rfl
private theorem keccak_dec_1474 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1474 = some (.superopt (.linked (.base (.cmpRI32 .r10 (0x200#32)))), 1481) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1474 _ 7 rfl
private theorem keccak_dec_1481 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1481 = some (.superopt (.linked (.base (.jccRel32 .ugt (0x000002d9#32)))), 1487) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1481 _ 6 rfl
private theorem keccak_dec_1487 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1487 = some (.superopt (.linked (.base (.movImm32Z .r8 (0x88#32)))), 1493) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1487 _ 6 rfl
private theorem keccak_dec_1493 : decodeFastKeccakAt keccakF1600FastChunks.flatten 1493 = some (.superopt (.linked (.base (.movImm32Z .r9 (0x1f#32)))), 1499) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 1493 _ 6 rfl
private theorem keccak_dec_2216 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2216 = some (.superopt (.linked (.base (.movImm32S .rax (0xffffffff#32)))), 2223) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2216 _ 7 rfl
private theorem keccak_dec_2223 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2223 = some (.superopt (.linked (.base .ret)), 2224) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2223 _ 1 rfl
private theorem keccak_dec_2224 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2224 = some (.superopt (.linked (.base (.movImm32S .rax (0xffffffd4#32)))), 2231) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2224 _ 7 rfl
private theorem keccak_dec_2231 : decodeFastKeccakAt keccakF1600FastChunks.flatten 2231 = some (.superopt (.linked (.base .ret)), 2232) := decodeFastKeccakAt_of_dropChunks keccakF1600FastChunks 2231 _ 1 rfl

private theorem kStepCmpNe (pc0 pc1 pc2 tgt : Nat) (k : BitVec 8) (rel : BitVec 32)
    (hdec1 : decodeFastKeccakAt keccakF1600FastChunks.flatten pc0 = some (.superopt (.linked (.base (.cmpRI8 .rdx k))), pc1))
    (hdec2 : decodeFastKeccakAt keccakF1600FastChunks.flatten pc1 = some (.superopt (.linked (.base (.jccRel32 .ne rel))), pc2))
    (hrel : applyRel32 pc2 rel = some tgt)
    (st : SuperoptState) (hnh : st.halted = false) (hpc : st.pc = pc0) :
    let taken := st.regs .rdx ≠ BitVec.signExtend 64 k
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 2 st = some st' ∧
      st'.halted = false ∧
      st'.pc = (if st.regs .rdx == BitVec.signExtend 64 k then pc2 else tgt) ∧
      st'.regs = st.regs ∧ st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  intro _
  let kv := BitVec.signExtend 64 k
  let s1 : SuperoptState := { st with flags := flagsOfSub (st.regs .rdx) kv, pc := pc1, steps := st.steps + 1 }
  have hs1 : stepFastKeccak keccakF1600FastChunks.flatten st = some s1 := by
    unfold stepFastKeccak
    simp only [hnh, Bool.false_eq_true, ↓reduceIte, hpc, hdec1, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s1, kv]
  let s2 : SuperoptState := { s1 with pc := if st.regs .rdx == kv then pc2 else tgt, steps := s1.steps + 1 }
  have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
    unfold stepFastKeccak
    simp only [s1, hnh, Bool.false_eq_true, ↓reduceIte, hdec2, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, flagsOfSub]
    by_cases heq : st.regs .rdx = kv
    · simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, s2, s1, flagsOfSub, hnh]
    · have hneB : (st.regs .rdx == kv) = false := beq_false_of_ne heq
      simp only [hneB, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hrel, Option.getD_some, s2, s1, flagsOfSub, hnh]
  exact ⟨s2, execFastKeccak_chain (execFastKeccak_one hnh hs1) (execFastKeccak_one hnh hs2) rfl, hnh, rfl, rfl, rfl, rfl⟩

private theorem kStepCmpUgt (pc0 pc1 pc2 tgt : Nat) (r : Gpr) (lim : BitVec 32) (rel : BitVec 32)
    (hdec1 : decodeFastKeccakAt keccakF1600FastChunks.flatten pc0 = some (.superopt (.linked (.base (.cmpRI32 r lim))), pc1))
    (hdec2 : decodeFastKeccakAt keccakF1600FastChunks.flatten pc1 = some (.superopt (.linked (.base (.jccRel32 .ugt rel))), pc2))
    (hrel : applyRel32 pc2 rel = some tgt)
    (st : SuperoptState) (hnh : st.halted = false) (hpc : st.pc = pc0) :
    let lim64 := BitVec.signExtend 64 lim
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 2 st = some st' ∧
      st'.halted = false ∧
      st'.pc = (if lim64.toNat < (st.regs r).toNat then tgt else pc2) ∧
      st'.regs = st.regs ∧ st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  intro lim64
  let s1 : SuperoptState := { st with flags := flagsOfSub (st.regs r) lim64, pc := pc1, steps := st.steps + 1 }
  have hs1 : stepFastKeccak keccakF1600FastChunks.flatten st = some s1 := by
    unfold stepFastKeccak
    simp only [hnh, Bool.false_eq_true, ↓reduceIte, hpc, hdec1, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s1, lim64]
  let s2 : SuperoptState := { s1 with pc := if lim64.toNat < (st.regs r).toNat then tgt else pc2, steps := s1.steps + 1 }
  have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
    unfold stepFastKeccak
    simp only [s1, hnh, Bool.false_eq_true, ↓reduceIte, hdec2, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, flagsOfSub]
    by_cases hgt : lim64.toNat < (st.regs r).toNat
    · have hcf : decide ((st.regs r).toNat < lim64.toNat) = false := decide_eq_false (by omega)
      have hzf : (st.regs r == lim64) = false := beq_false_of_ne (fun h => by rw [h] at hgt; exact Nat.lt_irrefl _ hgt)
      simp only [hgt, hcf, hzf, Bool.not_false, Bool.and_self, ↓reduceIte, hrel, Option.getD_some, s2, s1, flagsOfSub, hnh]
    · have hle : (st.regs r).toNat ≤ lim64.toNat := by omega
      by_cases heq : st.regs r = lim64
      · simp only [hgt, heq, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, s2, s1, flagsOfSub, hnh, Nat.lt_irrefl, decide_false, Bool.not_false]
      · have hcf : decide ((st.regs r).toNat < lim64.toNat) = true := by
          have hneN : (st.regs r).toNat ≠ lim64.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          exact decide_eq_true (by omega)
        simp only [hgt, hcf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, s2, s1, flagsOfSub, hnh]
  exact ⟨s2, execFastKeccak_chain (execFastKeccak_one hnh hs1) (execFastKeccak_one hnh hs2) rfl, hnh, rfl, rfl, rfl, rfl⟩

private theorem kRetErr_sound (pc0 : Nat) (imm : BitVec 32)
    (hdec1 : decodeFastKeccakAt keccakF1600FastChunks.flatten pc0 = some (.superopt (.linked (.base (.movImm32S .rax imm))), pc0 + 7))
    (hdec2 : decodeFastKeccakAt keccakF1600FastChunks.flatten (pc0 + 7) = some (.superopt (.linked (.base .ret)), pc0 + 8))
    (st : SuperoptState) (hnh : st.halted = false) (hpc : st.pc = pc0) :
    ∃ st' : SuperoptState,
      execFastKeccak keccakF1600FastChunks.flatten 2 st = some st' ∧
      st'.halted = true ∧
      st'.regs .rax = BitVec.signExtend 64 imm ∧
      st'.regs .rsp = st.regs .rsp + 8#64 ∧
      (∀ r : Gpr, r ≠ .rax → r ≠ .rsp → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.ymms = st.ymms := by
  let s1 : SuperoptState := { st with regs := updateReg st.regs .rax (BitVec.signExtend 64 imm), pc := pc0 + 7, steps := st.steps + 1 }
  let s2 : SuperoptState := { s1 with regs := updateReg s1.regs .rsp (st.regs .rsp + 8#64), pc := pc0 + 8, halted := true, steps := s1.steps + 1 }
  have hs1 : stepFastKeccak keccakF1600FastChunks.flatten st = some s1 := by
    unfold stepFastKeccak; simp only [hnh, Bool.false_eq_true, ↓reduceIte, hpc, hdec1, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, s1]
  have hs2 : stepFastKeccak keccakF1600FastChunks.flatten s1 = some s2 := by
    unfold stepFastKeccak
    simp only [s1, hnh, Bool.false_eq_true, ↓reduceIte, hdec2, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, updateReg,
      show (Gpr.rsp == .rax) = false by decide, s2]
  exact ⟨s2, (execFastKeccak_add _ 1 1 st s1 ((execFastKeccak_step_local _ 0 st s1 hnh hs1).trans rfl)).trans
    ((execFastKeccak_step_local _ 0 s1 s2 hnh hs2).trans rfl), rfl,
    by simp [s2, s1, updateReg], by simp [s2, updateReg],
    fun r h1 h2 => by simp [s2, s1, updateReg, beq_false_of_ne h1, beq_false_of_ne h2], rfl, rfl⟩

/-- **Flagship Part B Theorem 2 (`keccakF1600_fast_sha3_384_eq`)**:
Universal equivalence between `keccakF1600FastChunks.flatten` (`op = 2`, `len ≤ 1024`) and
NIST FIPS 202 `sha3_384` (rate 104, pad `0x06`, 48-byte digest) over arbitrary `stackMem0` & `ymms0`. -/
theorem keccakF1600_fast_sha3_384_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile)
    (hop : init.rdx = 2#64) (hlen : init.rcx.toNat ≤ 1024)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (hstack : keccakF1600FastStaticStackBound ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600FastEntryPre init writable) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      post.halted = true ∧
      post.regs .rax = 48#64 ∧
      readBytesMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) init.rsi 1024 48 =
        sha3_384 (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
      memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 ∧
      (∀ (r : YmmReg) (bit : Nat), 128 ≤ bit → bit < 256 → (post.ymms r).getLsbD bit = false) := by
  let st0 := initFastAbiState init stackLimit stackMem0 ymms0
  rcases kStepCmpNe 0 4 10 1337 1#8 0x0000052f#32 keccak_dec_0 keccak_dec_4 rfl st0 rfl rfl with ⟨s1, hx1, hnh1, hpc1, hr1, hm1, _⟩
  have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, _⟩
  have hpc2' : s2.pc = 1347 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpUgt 1347 1354 1360 2216 .rcx 0x400#32 0x00000358#32 keccak_dec_1347 keccak_dec_1354 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, _⟩
  have hpc3' : s3.pc = 1360 := by
    rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, hlen]
  let rg4 := updateReg s3.regs .r8 104#64
  let rg5 := updateReg rg4 .r9 6#64
  let rg6 := updateReg rg5 .r10 48#64
  let s4 : SuperoptState := { s3 with regs := rg4, pc := 1366, steps := s3.steps + 1 }
  let s5 : SuperoptState := { s4 with regs := rg5, pc := 1372, steps := s4.steps + 1 }
  let s6 : SuperoptState := { s5 with regs := rg6, pc := 1378, steps := s5.steps + 1 }
  let s7 : SuperoptState := { s6 with pc := 1499, steps := s6.steps + 1 }
  have hs4 : stepFastKeccak keccakF1600FastChunks.flatten s3 = some s4 := by unfold stepFastKeccak; simp only [hnh3, Bool.false_eq_true, ↓reduceIte, hpc3', keccak_dec_1360, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x68#32) = 104#64 from rfl, s4, rg4]
  have hs5 : stepFastKeccak keccakF1600FastChunks.flatten s4 = some s5 := by unfold stepFastKeccak; simp only [s4, hnh3, Bool.false_eq_true, ↓reduceIte, keccak_dec_1366, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x06#32) = 6#64 from rfl, s5, rg5]
  have hs6 : stepFastKeccak keccakF1600FastChunks.flatten s5 = some s6 := by unfold stepFastKeccak; simp only [s5, s4, hnh3, Bool.false_eq_true, ↓reduceIte, keccak_dec_1372, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x30#32) = 48#64 from rfl, s6, rg6]
  have hs7 : stepFastKeccak keccakF1600FastChunks.flatten s6 = some s7 := by unfold stepFastKeccak; simp only [s6, s5, s4, hnh3, Bool.false_eq_true, ↓reduceIte, keccak_dec_1378, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show applyRel32 1383 (0x00000074#32) = some 1499 from rfl, Option.getD_some, s7]
  have hxPre : execFastKeccak keccakF1600FastChunks.flatten 10 st0 = some s7 :=
    (execFastKeccak_add _ 2 8 st0 s1 hx1).trans
      ((execFastKeccak_add _ 2 6 s1 s2 hx2).trans
        ((execFastKeccak_add _ 2 4 s2 s3 hx3).trans
          ((execFastKeccak_add _ 1 3 s3 s4 ((execFastKeccak_step_local _ 0 s3 s4 hnh3 hs4).trans rfl)).trans
            ((execFastKeccak_add _ 1 2 s4 s5 ((execFastKeccak_step_local _ 0 s4 s5 hnh3 hs5).trans rfl)).trans
              ((execFastKeccak_add _ 1 1 s5 s6 ((execFastKeccak_step_local _ 0 s5 s6 hnh3 hs6).trans rfl)).trans
                ((execFastKeccak_step_local _ 0 s6 s7 hnh3 hs7).trans rfl))))))
  rcases kSpongeEntry_sound init writable stackLimit stackMem0 104 6 48 (by decide) (by decide) (by decide) (by decide)
    hlen hdisjBuf hstack hdisj hpre s7 hnh3 rfl (by rw [show s7.mem = s3.mem from rfl, hm3, hm2, hm1]; rfl)
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg]) (by simp [s7, s6, rg6, rg5, updateReg]) (by simp [s7, s6, rg6, updateReg])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s7, s6, rg6, rg5, rg4, updateReg, hr3, hr2, hr1, st0, initFastAbiState]) with
    ⟨stSp, post, hexSp, hhalt, hrax, hdig, hfr, hbx, hbp, h12, h13, h14, h15, hrsp, hymm⟩
  exact ⟨10 + stSp, post, (execFastKeccak_add _ 10 stSp st0 s7 hxPre).trans hexSp,
    hhalt, hrax, hdig, hfr, hbx, hbp, h12, h13, h14, h15, hrsp, hymm⟩

/-- **Flagship Part B Theorem 3 (`keccakF1600_fast_sha3_512_eq`)**:
Universal equivalence between `keccakF1600FastChunks.flatten` (`op = 3`, `len ≤ 1024`) and
NIST FIPS 202 `sha3_512` (rate 72, pad `0x06`, 64-byte digest) over arbitrary `stackMem0` & `ymms0`. -/
theorem keccakF1600_fast_sha3_512_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile)
    (hop : init.rdx = 3#64) (hlen : init.rcx.toNat ≤ 1024)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (hstack : keccakF1600FastStaticStackBound ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600FastEntryPre init writable) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      post.halted = true ∧
      post.regs .rax = 64#64 ∧
      readBytesMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) init.rsi 1024 64 =
        sha3_512 (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
      memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 ∧
      (∀ (r : YmmReg) (bit : Nat), 128 ≤ bit → bit < 256 → (post.ymms r).getLsbD bit = false) := by
  let st0 := initFastAbiState init stackLimit stackMem0 ymms0
  rcases kStepCmpNe 0 4 10 1337 1#8 0x0000052f#32 keccak_dec_0 keccak_dec_4 rfl st0 rfl rfl with ⟨s1, hx1, hnh1, hpc1, hr1, hm1, _⟩
  have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, _⟩
  have hpc2' : s2.pc = 1383 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpNe 1383 1387 1393 1429 3#8 0x00000024#32 keccak_dec_1383 keccak_dec_1387 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, _⟩
  have hpc3' : s3.pc = 1393 := by rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpUgt 1393 1400 1406 2216 .rcx 0x400#32 0x0000032a#32 keccak_dec_1393 keccak_dec_1400 rfl s3 hnh3 hpc3' with ⟨s4, hx4, hnh4, hpc4, hr4, hm4, _⟩
  have hpc4' : s4.pc = 1406 := by
    rw [hpc4, hr3, hr2, hr1]; simp [st0, initFastAbiState, hlen]
  let rg5 := updateReg s4.regs .r8 72#64
  let rg6 := updateReg rg5 .r9 6#64
  let rg7 := updateReg rg6 .r10 64#64
  let s5 : SuperoptState := { s4 with regs := rg5, pc := 1412, steps := s4.steps + 1 }
  let s6 : SuperoptState := { s5 with regs := rg6, pc := 1418, steps := s5.steps + 1 }
  let s7 : SuperoptState := { s6 with regs := rg7, pc := 1424, steps := s6.steps + 1 }
  let s8 : SuperoptState := { s7 with pc := 1499, steps := s7.steps + 1 }
  have hs5 : stepFastKeccak keccakF1600FastChunks.flatten s4 = some s5 := by unfold stepFastKeccak; simp only [hnh4, Bool.false_eq_true, ↓reduceIte, hpc4', keccak_dec_1406, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x48#32) = 72#64 from rfl, s5, rg5]
  have hs6 : stepFastKeccak keccakF1600FastChunks.flatten s5 = some s6 := by unfold stepFastKeccak; simp only [s5, hnh4, Bool.false_eq_true, ↓reduceIte, keccak_dec_1412, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x06#32) = 6#64 from rfl, s6, rg6]
  have hs7 : stepFastKeccak keccakF1600FastChunks.flatten s6 = some s7 := by unfold stepFastKeccak; simp only [s6, s5, hnh4, Bool.false_eq_true, ↓reduceIte, keccak_dec_1418, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x40#32) = 64#64 from rfl, s7, rg7]
  have hs8 : stepFastKeccak keccakF1600FastChunks.flatten s7 = some s8 := by unfold stepFastKeccak; simp only [s7, s6, s5, hnh4, Bool.false_eq_true, ↓reduceIte, keccak_dec_1424, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show applyRel32 1429 (0x00000046#32) = some 1499 from rfl, Option.getD_some, s8]
  have hxPre : execFastKeccak keccakF1600FastChunks.flatten 12 st0 = some s8 :=
    (execFastKeccak_add _ 2 10 st0 s1 hx1).trans
      ((execFastKeccak_add _ 2 8 s1 s2 hx2).trans
        ((execFastKeccak_add _ 2 6 s2 s3 hx3).trans
          ((execFastKeccak_add _ 2 4 s3 s4 hx4).trans
            ((execFastKeccak_add _ 1 3 s4 s5 ((execFastKeccak_step_local _ 0 s4 s5 hnh4 hs5).trans rfl)).trans
              ((execFastKeccak_add _ 1 2 s5 s6 ((execFastKeccak_step_local _ 0 s5 s6 hnh4 hs6).trans rfl)).trans
                ((execFastKeccak_add _ 1 1 s6 s7 ((execFastKeccak_step_local _ 0 s6 s7 hnh4 hs7).trans rfl)).trans
                  ((execFastKeccak_step_local _ 0 s7 s8 hnh4 hs8).trans rfl)))))))
  rcases kSpongeEntry_sound init writable stackLimit stackMem0 72 6 64 (by decide) (by decide) (by decide) (by decide)
    hlen hdisjBuf hstack hdisj hpre s8 hnh4 rfl (by rw [show s8.mem = s4.mem from rfl, hm4, hm3, hm2, hm1]; rfl)
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg]) (by simp [s8, s7, rg7, rg6, updateReg]) (by simp [s8, s7, rg7, updateReg])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState])
    (by simp [s8, s7, rg7, rg6, rg5, updateReg, hr4, hr3, hr2, hr1, st0, initFastAbiState]) with
    ⟨stSp, post, hexSp, hhalt, hrax, hdig, hfr, hbx, hbp, h12, h13, h14, h15, hrsp, hymm⟩
  exact ⟨12 + stSp, post, (execFastKeccak_add _ 12 stSp st0 s8 hxPre).trans hexSp,
    hhalt, hrax, hdig, hfr, hbx, hbp, h12, h13, h14, h15, hrsp, hymm⟩

/-- **Flagship Part B Theorem 4 (`keccakF1600_fast_shake256_eq`)**:
Universal equivalence between `keccakF1600FastChunks.flatten` (`op = 4`, `len ≤ 1024`,
`effOut ≤ 512`) and NIST FIPS 202 `shake256` XOF (rate 136, pad `0x1f`, default 32 B / max 512 B)
over arbitrary `stackMem0` & `ymms0`. -/
theorem keccakF1600_fast_shake256_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile)
    (hop : init.rdx = 4#64) (hlen : init.rcx.toNat ≤ 1024)
    (hout : (shake256FastEffOut init.mem0 init.rdi).toNat ≤ 512)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (hstack : keccakF1600FastStaticStackBound ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600FastEntryPre init writable) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      post.halted = true ∧
      post.regs .rax = shake256FastEffOut init.mem0 init.rdi ∧
      readBytesMem (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) init.rsi 1024
        (shake256FastEffOut init.mem0 init.rdi).toNat =
        shake256 (shake256FastEffOut init.mem0 init.rdi).toNat
          (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
      memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 ∧
      (∀ (r : YmmReg) (bit : Nat), 128 ≤ bit → bit < 256 → (post.ymms r).getLsbD bit = false) := by
  let st0 := initFastAbiState init stackLimit stackMem0 ymms0
  have hlim64 : stackLimit + 8 < 2 ^ 64 := hdisj.1
  rcases kCtxIoDisjFromStack48 init writable stackLimit hstack hdisj hpre with ⟨_, _, hCtxNS, _⟩
  have hRead864 : readU64 st0.mem (init.rdi + 864#64) = readU64 init.mem0 (init.rdi + 864#64) := by
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr (fun j hj => by
      dsimp only [st0, initFastAbiState]
      rw [bv64_add_ofNat_assoc]
      exact mkUnifiedMem_outside init.rsp0 stackLimit hlim64 init.mem0 stackMem0 init.retAddr _ (hCtxNS (864 + j) (by omega)))
  rcases kStepCmpNe 0 4 10 1337 1#8 0x0000052f#32 keccak_dec_0 keccak_dec_4 rfl st0 rfl rfl with ⟨s1, hx1, hnh1, hpc1, hr1, hm1, _⟩
  have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, _⟩
  have hpc2' : s2.pc = 1383 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpNe 1383 1387 1393 1429 3#8 0x00000024#32 keccak_dec_1383 keccak_dec_1387 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, _⟩
  have hpc3' : s3.pc = 1429 := by rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpNe 1429 1433 1439 2224 4#8 0x00000311#32 keccak_dec_1429 keccak_dec_1433 rfl s3 hnh3 hpc3' with ⟨s4, hx4, hnh4, hpc4, hr4, hm4, _⟩
  have hpc4' : s4.pc = 1439 := by rw [hpc4, hr3, hr2, hr1]; simp [st0, initFastAbiState, hop]
  rcases kStepCmpUgt 1439 1446 1452 2216 .rcx 0x400#32 0x000002fc#32 keccak_dec_1439 keccak_dec_1446 rfl s4 hnh4 hpc4' with ⟨s5, hx5, hnh5, hpc5, hr5, hm5, _⟩
  have hpc5' : s5.pc = 1452 := by
    rw [hpc5, hr4, hr3, hr2, hr1]; simp [st0, initFastAbiState, hlen]
  have hx10 : execFastKeccak keccakF1600FastChunks.flatten 10 st0 = some s5 :=
    (execFastKeccak_add _ 2 8 st0 s1 hx1).trans
      ((execFastKeccak_add _ 2 6 s1 s2 hx2).trans
        ((execFastKeccak_add _ 2 4 s2 s3 hx3).trans
          ((execFastKeccak_add _ 2 2 s3 s4 hx4).trans hx5)))
  -- Load r10 = ctx[864], default to 32 if zero -> arrive at pc 1474 with r10 = effOut!
  let rawOut := readU64 init.mem0 (init.rdi + 864#64)
  let effOut := shake256FastEffOut init.mem0 init.rdi
  have h5Mem : s5.mem = st0.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  have h5Regs : s5.regs = st0.regs := by rw [hr5, hr4, hr3, hr2, hr1]
  let s6 : SuperoptState := { s5 with regs := updateReg s5.regs .r10 rawOut, pc := 1459, steps := s5.steps + 1 }
  let s7 : SuperoptState := { s6 with flags := flagsOfTest rawOut, pc := 1462, steps := s6.steps + 1 }
  have hs6 : stepFastKeccak keccakF1600FastChunks.flatten s5 = some s6 := by
    unfold stepFastKeccak
    simp only [hnh5, Bool.false_eq_true, ↓reduceIte, hpc5', keccak_dec_1452, stepFastKeccakInst, stepSuperoptInst,
      DispKind.toBV64, MemWidth.toLoadWidth, readLoadWidth, h5Regs, h5Mem, show BitVec.signExtend 64 (864#32) = 864#64 from rfl,
      show st0.regs .rdi = init.rdi from rfl, hRead864, s6, rawOut]
  have hs7 : stepFastKeccak keccakF1600FastChunks.flatten s6 = some s7 := by
    unfold stepFastKeccak
    simp only [s6, hnh5, Bool.false_eq_true, ↓reduceIte, keccak_dec_1459, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, updateReg, beq_self_eq_true, s7]
  have hAt1474 : ∃ (kEff : Nat) (s8 : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten kEff s7 = some s8 ∧
      s8.halted = false ∧ s8.pc = 1474 ∧
      s8.regs = updateReg s5.regs .r10 effOut ∧ s8.mem = s5.mem := by
    by_cases hz : rawOut = 0#64
    · have heff32 : effOut = 32#64 := by simp only [effOut, shake256FastEffOut, rawOut, hz, beq_self_eq_true, ↓reduceIte]
      let sa : SuperoptState := { s7 with pc := 1468, steps := s7.steps + 1 }
      let sb : SuperoptState := { sa with regs := updateReg s6.regs .r10 32#64, pc := 1474, steps := sa.steps + 1 }
      have hsa : stepFastKeccak keccakF1600FastChunks.flatten s7 = some sa := by
        unfold stepFastKeccak; simp only [s7, s6, hnh5, Bool.false_eq_true, ↓reduceIte, keccak_dec_1462, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, flagsOfTest, hz, beq_self_eq_true, Bool.not_true, sa]
      have hsb : stepFastKeccak keccakF1600FastChunks.flatten sa = some sb := by
        unfold stepFastKeccak; simp only [sa, s7, s6, hnh5, Bool.false_eq_true, ↓reduceIte, keccak_dec_1468, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x20#32) = 32#64 from rfl, sb]
      have hrg : updateReg s6.regs .r10 32#64 = updateReg s5.regs .r10 effOut := by
        funext r; rw [heff32]; dsimp only [s6, updateReg]; by_cases h : r = .r10 <;> simp [h]
      exact ⟨2, sb, (execFastKeccak_add _ 1 1 s7 sa ((execFastKeccak_step_local _ 0 s7 sa hnh5 hsa).trans rfl)).trans
        ((execFastKeccak_step_local _ 0 sa sb hnh5 hsb).trans rfl), hnh5, rfl, hrg, rfl⟩
    · have hzB : (rawOut == 0#64) = false := beq_false_of_ne hz
      have heffRaw : effOut = rawOut := by simp only [effOut, shake256FastEffOut, rawOut, hzB, Bool.false_eq_true, ↓reduceIte]
      let sa : SuperoptState := { s7 with pc := 1474, steps := s7.steps + 1 }
      have hsa : stepFastKeccak keccakF1600FastChunks.flatten s7 = some sa := by
        unfold stepFastKeccak; simp only [s7, s6, hnh5, Bool.false_eq_true, ↓reduceIte, keccak_dec_1462, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, evalCond, flagsOfTest, hzB, Bool.not_false, show applyRel32 1468 (0x00000006#32) = some 1474 from rfl, Option.getD_some, sa]
      exact ⟨1, sa, (execFastKeccak_step_local _ 0 s7 sa hnh5 hsa).trans rfl, hnh5, rfl, by rw [heffRaw], rfl⟩
  rcases hAt1474 with ⟨kEff, s8, hxEff, hnh8, hpc8, hr8Eq, hm8Eq⟩
  rcases kStepCmpUgt 1474 1481 1487 2216 .r10 0x200#32 0x000002d9#32 keccak_dec_1474 keccak_dec_1481 rfl s8 hnh8 hpc8 with ⟨s9, hx9, hnh9, hpc9, hr9, hm9, _⟩
  have hpc9' : s9.pc = 1487 := by
    rw [hpc9, hr8Eq]; simp [updateReg, effOut, hout]
  let rg10 := updateReg s9.regs .r8 136#64
  let rg11 := updateReg rg10 .r9 31#64
  let s10 : SuperoptState := { s9 with regs := rg10, pc := 1493, steps := s9.steps + 1 }
  let s11 : SuperoptState := { s10 with regs := rg11, pc := 1499, steps := s10.steps + 1 }
  have hs10 : stepFastKeccak keccakF1600FastChunks.flatten s9 = some s10 := by unfold stepFastKeccak; simp only [hnh9, Bool.false_eq_true, ↓reduceIte, hpc9', keccak_dec_1487, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x88#32) = 136#64 from rfl, s10, rg10]
  have hs11 : stepFastKeccak keccakF1600FastChunks.flatten s10 = some s11 := by unfold stepFastKeccak; simp only [s10, hnh9, Bool.false_eq_true, ↓reduceIte, keccak_dec_1493, stepFastKeccakInst, stepSuperoptInst, stepBaseInst, show BitVec.zeroExtend 64 (0x1f#32) = 31#64 from rfl, s11, rg11]
  have hxPre : execFastKeccak keccakF1600FastChunks.flatten (10 + 1 + 1 + kEff + 2 + 1 + 1) st0 = some s11 := by
    have hA := execFastKeccak_chain hx10 (execFastKeccak_one hnh5 hs6) rfl
    have hB := execFastKeccak_chain hA (execFastKeccak_one hnh5 hs7) rfl
    have hC := execFastKeccak_chain hB hxEff rfl
    have hD := execFastKeccak_chain hC hx9 rfl
    have hE := execFastKeccak_chain hD (execFastKeccak_one hnh9 hs10) rfl
    exact execFastKeccak_chain hE (execFastKeccak_one hnh9 hs11) rfl
  have heffBv : BitVec.ofNat 64 effOut.toNat = effOut := by apply BitVec.eq_of_toNat_eq; simp
  rcases kSpongeEntry_sound init writable stackLimit stackMem0 136 31 effOut.toNat (by decide) (by decide) (by decide) hout
    hlen hdisjBuf hstack hdisj hpre s11 hnh9 rfl (by rw [show s11.mem = s9.mem from rfl, hm9, hm8Eq, h5Mem]; rfl)
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg]) (by simp [s11, s10, rg11, updateReg])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, heffBv])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState])
    (by simp [s11, s10, rg11, rg10, updateReg, hr9, hr8Eq, h5Regs, st0, initFastAbiState]) with
    ⟨stSp, post, hexSp, hhalt, hrax, hdig, hfr, hbx, hbp, h12, h13, h14, h15, hrsp, hymm⟩
  exact ⟨_, post, (execFastKeccak_add _ _ stSp st0 s11 hxPre).trans hexSp,
    hhalt, hrax.trans heffBv, hdig, hfr, hbx, hbp, h12, h13, h14, h15, hrsp, hymm⟩

/-- **Fail-Closed Bad-Length Theorem (`keccakF1600_fast_bad_len_fail_closed`)**:
For `op ∈ {2, 3, 4}` with `1024 < len.toNat`, returns `-1` (`0xffffffffffffffff#64`) in `<= 12` steps
with ZERO memory/stack/YMM mutation and ALL 6 System V callee-saved regs preserved! -/
theorem keccakF1600_fast_bad_len_fail_closed
    (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem) (ymms0 : YmmFile)
    (hop : init.rdx = 2#64 ∨ init.rdx = 3#64 ∨ init.rdx = 4#64)
    (hlen : 1024 < init.rcx.toNat) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      steps ≤ 12 ∧
      post.halted = true ∧
      post.regs .rax = 0xffffffffffffffff#64 ∧
      post.mem = (initFastAbiState init stackLimit stackMem0 ymms0).mem ∧
      post.ymms = ymms0 ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 := by
  let st0 := initFastAbiState init stackLimit stackMem0 ymms0
  have hgt : (BitVec.signExtend 64 (0x400#32)).toNat < init.rcx.toNat := by
    rw [show (BitVec.signExtend 64 (0x400#32)).toNat = 1024 from rfl]; exact hlen
  rcases kStepCmpNe 0 4 10 1337 1#8 0x0000052f#32 keccak_dec_0 keccak_dec_4 rfl st0 rfl rfl with ⟨s1, hx1, hnh1, hpc1, hr1, hm1, hy1⟩
  rcases hop with h2 | h3 | h4
  · have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, h2]
    rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, hy2⟩
    have hpc2' : s2.pc = 1347 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, h2]
    rcases kStepCmpUgt 1347 1354 1360 2216 .rcx 0x400#32 0x00000358#32 keccak_dec_1347 keccak_dec_1354 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, hy3⟩
    have hpc3' : s3.pc = 2216 := by rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, hlen]
    rcases kRetErr_sound 2216 0xffffffff#32 keccak_dec_2216 keccak_dec_2223 s3 hnh3 hpc3' with ⟨sF, hxF, hhF, hraxF, hrspF, hoF, hmF, hyF⟩
    exact ⟨8, sF, (execFastKeccak_add _ 2 6 st0 s1 hx1).trans ((execFastKeccak_add _ 2 4 s1 s2 hx2).trans ((execFastKeccak_add _ 2 2 s2 s3 hx3).trans hxF)),
      by decide, hhF, hraxF, by rw [hmF, hm3, hm2, hm1], by rw [hyF, hy3, hy2, hy1]; rfl,
      by rw [hoF .rbx (by decide) (by decide), hr3, hr2, hr1]; rfl,
      by rw [hoF .rbp (by decide) (by decide), hr3, hr2, hr1]; rfl,
      by rw [hoF .r12 (by decide) (by decide), hr3, hr2, hr1]; rfl,
      by rw [hoF .r13 (by decide) (by decide), hr3, hr2, hr1]; rfl,
      by rw [hoF .r14 (by decide) (by decide), hr3, hr2, hr1]; rfl,
      by rw [hoF .r15 (by decide) (by decide), hr3, hr2, hr1]; rfl,
      by rw [hrspF, hr3, hr2, hr1]; rfl⟩
  · have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, h3]
    rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, hy2⟩
    have hpc2' : s2.pc = 1383 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, h3]
    rcases kStepCmpNe 1383 1387 1393 1429 3#8 0x00000024#32 keccak_dec_1383 keccak_dec_1387 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, hy3⟩
    have hpc3' : s3.pc = 1393 := by rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, h3]
    rcases kStepCmpUgt 1393 1400 1406 2216 .rcx 0x400#32 0x0000032a#32 keccak_dec_1393 keccak_dec_1400 rfl s3 hnh3 hpc3' with ⟨s4, hx4, hnh4, hpc4, hr4, hm4, hy4⟩
    have hpc4' : s4.pc = 2216 := by rw [hpc4, hr3, hr2, hr1]; simp [st0, initFastAbiState, hlen]
    rcases kRetErr_sound 2216 0xffffffff#32 keccak_dec_2216 keccak_dec_2223 s4 hnh4 hpc4' with ⟨sF, hxF, hhF, hraxF, hrspF, hoF, hmF, hyF⟩
    exact ⟨10, sF, (execFastKeccak_add _ 2 8 st0 s1 hx1).trans ((execFastKeccak_add _ 2 6 s1 s2 hx2).trans ((execFastKeccak_add _ 2 4 s2 s3 hx3).trans ((execFastKeccak_add _ 2 2 s3 s4 hx4).trans hxF))),
      by decide, hhF, hraxF, by rw [hmF, hm4, hm3, hm2, hm1], by rw [hyF, hy4, hy3, hy2, hy1]; rfl,
      by rw [hoF .rbx (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .rbp (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r12 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r13 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r14 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r15 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
      by rw [hrspF, hr4, hr3, hr2, hr1]; rfl⟩
  · have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, h4]
    rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, hy2⟩
    have hpc2' : s2.pc = 1383 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, h4]
    rcases kStepCmpNe 1383 1387 1393 1429 3#8 0x00000024#32 keccak_dec_1383 keccak_dec_1387 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, hy3⟩
    have hpc3' : s3.pc = 1429 := by rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, h4]
    rcases kStepCmpNe 1429 1433 1439 2224 4#8 0x00000311#32 keccak_dec_1429 keccak_dec_1433 rfl s3 hnh3 hpc3' with ⟨s4, hx4, hnh4, hpc4, hr4, hm4, hy4⟩
    have hpc4' : s4.pc = 1439 := by rw [hpc4, hr3, hr2, hr1]; simp [st0, initFastAbiState, h4]
    rcases kStepCmpUgt 1439 1446 1452 2216 .rcx 0x400#32 0x000002fc#32 keccak_dec_1439 keccak_dec_1446 rfl s4 hnh4 hpc4' with ⟨s5, hx5, hnh5, hpc5, hr5, hm5, hy5⟩
    have hpc5' : s5.pc = 2216 := by rw [hpc5, hr4, hr3, hr2, hr1]; simp [st0, initFastAbiState, hlen]
    rcases kRetErr_sound 2216 0xffffffff#32 keccak_dec_2216 keccak_dec_2223 s5 hnh5 hpc5' with ⟨sF, hxF, hhF, hraxF, hrspF, hoF, hmF, hyF⟩
    exact ⟨12, sF, (execFastKeccak_add _ 2 10 st0 s1 hx1).trans ((execFastKeccak_add _ 2 8 s1 s2 hx2).trans ((execFastKeccak_add _ 2 6 s2 s3 hx3).trans ((execFastKeccak_add _ 2 4 s3 s4 hx4).trans ((execFastKeccak_add _ 2 2 s4 s5 hx5).trans hxF)))),
      by decide, hhF, hraxF, by rw [hmF, hm5, hm4, hm3, hm2, hm1], by rw [hyF, hy5, hy4, hy3, hy2, hy1]; rfl,
      by rw [hoF .rbx (by decide) (by decide), hr5, hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .rbp (by decide) (by decide), hr5, hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r12 (by decide) (by decide), hr5, hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r13 (by decide) (by decide), hr5, hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r14 (by decide) (by decide), hr5, hr4, hr3, hr2, hr1]; rfl,
      by rw [hoF .r15 (by decide) (by decide), hr5, hr4, hr3, hr2, hr1]; rfl,
      by rw [hrspF, hr5, hr4, hr3, hr2, hr1]; rfl⟩

/-- **Fail-Closed Unknown-Op Theorem (`keccakF1600_fast_unknown_op_fail_closed`)**:
For EVERY `op ∉ {1, 2, 3, 4}`, returns `-44` (`0xffffffffffffffd4#64`) in 10 steps with ZERO
memory/stack/YMM mutation and ALL 6 System V callee-saved regs preserved! -/
theorem keccakF1600_fast_unknown_op_fail_closed
    (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem) (ymms0 : YmmFile)
    (h1 : init.rdx ≠ 1#64) (h2 : init.rdx ≠ 2#64) (h3 : init.rdx ≠ 3#64) (h4 : init.rdx ≠ 4#64) :
    ∃ (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten 10
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      post.halted = true ∧
      post.regs .rax = 0xffffffffffffffd4#64 ∧
      post.mem = (initFastAbiState init stackLimit stackMem0 ymms0).mem ∧
      post.ymms = ymms0 ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 := by
  let st0 := initFastAbiState init stackLimit stackMem0 ymms0
  rcases kStepCmpNe 0 4 10 1337 1#8 0x0000052f#32 keccak_dec_0 keccak_dec_4 rfl st0 rfl rfl with ⟨s1, hx1, hnh1, hpc1, hr1, hm1, hy1⟩
  have hpc1' : s1.pc = 1337 := by rw [hpc1]; simp [st0, initFastAbiState, beq_false_of_ne h1]
  rcases kStepCmpNe 1337 1341 1347 1383 2#8 0x00000024#32 keccak_dec_1337 keccak_dec_1341 rfl s1 hnh1 hpc1' with ⟨s2, hx2, hnh2, hpc2, hr2, hm2, hy2⟩
  have hpc2' : s2.pc = 1383 := by rw [hpc2, hr1]; simp [st0, initFastAbiState, beq_false_of_ne h2]
  rcases kStepCmpNe 1383 1387 1393 1429 3#8 0x00000024#32 keccak_dec_1383 keccak_dec_1387 rfl s2 hnh2 hpc2' with ⟨s3, hx3, hnh3, hpc3, hr3, hm3, hy3⟩
  have hpc3' : s3.pc = 1429 := by rw [hpc3, hr2, hr1]; simp [st0, initFastAbiState, beq_false_of_ne h3]
  rcases kStepCmpNe 1429 1433 1439 2224 4#8 0x00000311#32 keccak_dec_1429 keccak_dec_1433 rfl s3 hnh3 hpc3' with ⟨s4, hx4, hnh4, hpc4, hr4, hm4, hy4⟩
  have hpc4' : s4.pc = 2224 := by rw [hpc4, hr3, hr2, hr1]; simp [st0, initFastAbiState, beq_false_of_ne h4]
  rcases kRetErr_sound 2224 0xffffffd4#32 keccak_dec_2224 keccak_dec_2231 s4 hnh4 hpc4' with ⟨sF, hxF, hhF, hraxF, hrspF, hoF, hmF, hyF⟩
  exact ⟨sF, (execFastKeccak_add _ 2 8 st0 s1 hx1).trans ((execFastKeccak_add _ 2 6 s1 s2 hx2).trans ((execFastKeccak_add _ 2 4 s2 s3 hx3).trans ((execFastKeccak_add _ 2 2 s3 s4 hx4).trans hxF))),
    hhF, hraxF, by rw [hmF, hm4, hm3, hm2, hm1], by rw [hyF, hy4, hy3, hy2, hy1]; rfl,
    by rw [hoF .rbx (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
    by rw [hoF .rbp (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
    by rw [hoF .r12 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
    by rw [hoF .r13 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
    by rw [hoF .r14 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
    by rw [hoF .r15 (by decide) (by decide), hr4, hr3, hr2, hr1]; rfl,
    by rw [hrspF, hr4, hr3, hr2, hr1]; rfl⟩

/-! ### 5 Official NIST FIPS 202 KAT Theorems Directly on the Verbatim 2,232-Byte Binary -/

def expectedFastKeccakZeroPerm : KeccakState :=
  ⟨0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d, 0x8b284e056253d057,
   0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76, 0xad30a6f71b19059c, 0x30935ab7d08ffc64,
   0xeb5aa93f2317d635, 0xa9a6e6260d712103, 0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f,
   0x05e5635a21d9ae61, 0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
   0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b, 0xeaf1ff7b5ceca249⟩

theorem keccakF1600_fast_zero_perm_kat : keccakF1600 keccakZero = expectedFastKeccakZeroPerm := rfl

private def kFastCtxAddr : BitVec 64 := 0x0000000000010000#64
private def kFastIoAddr  : BitVec 64 := 0x0000000000020000#64
private def kFastRsp0    : BitVec 64 := 0x0000000000040008#64
private def kFastRetAddr : BitVec 64 := 0x0000000000080000#64
private def kFastRanges  : List MemRange := [(kFastCtxAddr, 1024#64), (kFastIoAddr, 2048#64)]

private def mkKFastInit (op len : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := kFastCtxAddr; rsi := kFastIoAddr; rdx := op; rcx := len
  rax0 := 0#64; r8_0 := 0#64; r9_0 := 0#64; r10_0 := 0#64; r11_0 := 0#64
  rbx0 := 0#64; rbp0 := 0#64; r12_0 := 0#64; r13_0 := 0#64; r14_0 := 0#64; r15_0 := 0#64
  zf0 := false; sf0 := false; of0 := false; cf0 := false
  rsp0 := kFastRsp0; retAddr := kFastRetAddr; mem0 := mem; readable := kFastRanges

private def kFastAbcMem : Mem :=
  writeU8Bv (writeU8Bv (writeU8Bv fastZeroMem (kFastIoAddr + 0#64) 0x61#8) (kFastIoAddr + 1#64) 0x62#8) (kFastIoAddr + 2#64) 0x63#8

private theorem kFast_disjBuf : DisjointSpan kFastCtxAddr 1024 kFastIoAddr 2048 := by
  intro i j hi hj h
  have h1 := congrArg BitVec.toNat h
  simp only [kFastCtxAddr, kFastIoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

private theorem kFast_stackDisj (op len : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkKFastInit op len mem).rsp0 4096 (mkKFastInit op len mem).readable kFastRanges := by
  dsimp only [StackMemDisjoint, mkKFastInit, kFastRanges, kFastRsp0, kFastCtxAddr, kFastIoAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem kFast_entryPreSat (op len : BitVec 64) (mem : Mem) :
    SWEntryPreSat keccakF1600FastEntryPre (mkKFastInit op len mem) kFastRanges := by
  dsimp only [SWEntryPreSat, mkKFastInit, kFastRanges, kFastCtxAddr, kFastIoAddr, X86_64CallLinkSem.spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [keccakF1600FastEntryPre] at hp
  · intro p hp; simp only [keccakF1600FastEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [X86_64CallLinkSem.argAt4] <;>
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [keccakF1600FastEntryPre] at hp
  · intro p hp; simp [keccakF1600FastEntryPre] at hp
  · intro p hp; simp [keccakF1600FastEntryPre] at hp

theorem keccakF1600_fast_nist_empty_sha3_384 (stackMem0 : Mem) (ymms0 : YmmFile) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState (mkKFastInit 2#64 0#64 fastZeroMem) 4096 stackMem0 ymms0) = some post ∧
      post.halted = true ∧ post.regs .rax = 48#64 ∧
      readBytesMem (unifiedToHeapMem kFastRsp0 4096 fastZeroMem post.mem) kFastIoAddr 1024 48 = expectedSha3_384Empty := by
  rcases keccakF1600_fast_sha3_384_eq (mkKFastInit 2#64 0#64 fastZeroMem) kFastRanges 4096 stackMem0 ymms0
    rfl (by decide) kFast_disjBuf (by decide) (kFast_stackDisj 2#64 0#64 fastZeroMem) (kFast_entryPreSat 2#64 0#64 fastZeroMem) with
    ⟨steps, post, hex, hh, hrax, hdig, _, _, _, _, _, _, _, _, _⟩
  exact ⟨steps, post, hex, hh, hrax, hdig.trans sha3_384_empty_kat⟩

theorem keccakF1600_fast_nist_empty_sha3_512 (stackMem0 : Mem) (ymms0 : YmmFile) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState (mkKFastInit 3#64 0#64 fastZeroMem) 4096 stackMem0 ymms0) = some post ∧
      post.halted = true ∧ post.regs .rax = 64#64 ∧
      readBytesMem (unifiedToHeapMem kFastRsp0 4096 fastZeroMem post.mem) kFastIoAddr 1024 64 = expectedSha3_512Empty := by
  rcases keccakF1600_fast_sha3_512_eq (mkKFastInit 3#64 0#64 fastZeroMem) kFastRanges 4096 stackMem0 ymms0
    rfl (by decide) kFast_disjBuf (by decide) (kFast_stackDisj 3#64 0#64 fastZeroMem) (kFast_entryPreSat 3#64 0#64 fastZeroMem) with
    ⟨steps, post, hex, hh, hrax, hdig, _, _, _, _, _, _, _, _, _⟩
  exact ⟨steps, post, hex, hh, hrax, hdig.trans sha3_512_empty_kat⟩

theorem keccakF1600_fast_nist_empty_shake256_32 (stackMem0 : Mem) (ymms0 : YmmFile) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState (mkKFastInit 4#64 0#64 fastZeroMem) 4096 stackMem0 ymms0) = some post ∧
      post.halted = true ∧ post.regs .rax = 32#64 ∧
      readBytesMem (unifiedToHeapMem kFastRsp0 4096 fastZeroMem post.mem) kFastIoAddr 1024 32 = expectedShake256Empty32 := by
  have heff : shake256FastEffOut fastZeroMem kFastCtxAddr = 32#64 := rfl
  rcases keccakF1600_fast_shake256_eq (mkKFastInit 4#64 0#64 fastZeroMem) kFastRanges 4096 stackMem0 ymms0
    rfl (by decide) (by dsimp [mkKFastInit]; rw [heff]; decide) kFast_disjBuf (by decide)
    (kFast_stackDisj 4#64 0#64 fastZeroMem) (kFast_entryPreSat 4#64 0#64 fastZeroMem) with
    ⟨steps, post, hex, hh, hrax, hdig, _, _, _, _, _, _, _, _, _⟩
  dsimp [mkKFastInit] at hrax hdig; rw [heff] at hrax hdig
  exact ⟨steps, post, hex, hh, hrax, hdig.trans shake256_empty_kat⟩

theorem keccakF1600_fast_nist_abc_sha3_512 (stackMem0 : Mem) (ymms0 : YmmFile) :
    ∃ (steps : Nat) (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten steps
        (initFastAbiState (mkKFastInit 3#64 3#64 kFastAbcMem) 4096 stackMem0 ymms0) = some post ∧
      post.halted = true ∧ post.regs .rax = 64#64 ∧
      readBytesMem (unifiedToHeapMem kFastRsp0 4096 kFastAbcMem post.mem) kFastIoAddr 1024 64 = expectedSha3_512Abc := by
  have habc : readBytesMem kFastAbcMem kFastIoAddr 0 3 = [0x61, 0x62, 0x63] := rfl
  rcases keccakF1600_fast_sha3_512_eq (mkKFastInit 3#64 3#64 kFastAbcMem) kFastRanges 4096 stackMem0 ymms0
    rfl (by decide) kFast_disjBuf (by decide) (kFast_stackDisj 3#64 3#64 kFastAbcMem) (kFast_entryPreSat 3#64 3#64 kFastAbcMem) with
    ⟨steps, post, hex, hh, hrax, hdig, _, _, _, _, _, _, _, _, _⟩
  dsimp [mkKFastInit] at hdig; rw [habc] at hdig
  exact ⟨steps, post, hex, hh, hrax, hdig.trans sha3_512_abc_kat⟩

theorem keccakF1600_fast_nist_zero_perm (stackMem0 : Mem) (ymms0 : YmmFile) :
    ∃ (post : SuperoptState),
      execFastKeccak keccakF1600FastChunks.flatten 4837
        (initFastAbiState (mkKFastInit 1#64 0#64 fastZeroMem) 4096 stackMem0 ymms0) = some post ∧
      post.halted = true ∧ post.regs .rax = 200#64 ∧
      keccakStateOfMem (unifiedToHeapMem kFastRsp0 4096 fastZeroMem post.mem) (kFastIoAddr + 1024#64) = expectedFastKeccakZeroPerm := by
  have hz : keccakStateOfMem fastZeroMem kFastIoAddr = keccakZero := rfl
  rcases keccakF1600_fast_op1_perm_eq (mkKFastInit 1#64 0#64 fastZeroMem) kFastRanges 4096 stackMem0 ymms0
    rfl kFast_disjBuf (by decide) (kFast_stackDisj 1#64 0#64 fastZeroMem) (kFast_entryPreSat 1#64 0#64 fastZeroMem) with
    ⟨post, hex, hh, hrax, hst, _, _, _, _, _, _, _, _, _⟩
  dsimp [mkKFastInit] at hst; rw [hz] at hst
  exact ⟨post, hex, hh, hrax, hst.trans keccakF1600_fast_zero_perm_kat⟩

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Controls + Non-Vacuity + Hygiene Gate
    ============================================================================ -/

/-- Negative control 1: corrupting the `rol r64, imm8` ModRM `/0` extension (`0xC0 -> 0xC8`, `ror`) fails closed! -/
theorem neg_ctrl_1_rol_bad_subop :
    decodeFastKeccakExtPrefix [0x49, 0xc1, 0xc8, 0x2c] = none := rfl

/-- Negative control 2: corrupting the `andn` VEX3 map byte (`0x02 -> 0x03`) fails closed! -/
theorem neg_ctrl_2_andn_bad_vex_map :
    decodeFastKeccakExtPrefix [0xc4, 0x43, 0xb0, 0xf2, 0xea] = none := rfl

/-- Negative control 3: corrupting `andn` `W=1`/`L=0`/`pp=0` byte (`0xB0 -> 0x30`, `W=0`) fails closed! -/
theorem neg_ctrl_3_andn_bad_vex_w :
    decodeFastKeccakExtPrefix [0xc4, 0x42, 0x30, 0xf2, 0xea] = none := rfl

/-- Negative control 4: 1-bit flip on `sha3AbsorbPadFastChunks` byte 41 (`vpxor`) fails `matchSuperoptBlockAt`! -/
theorem neg_ctrl_4_sha3_1bit_tamper :
    matchSuperoptBlockAt (sha3AbsorbPadFastChunks.flatten.set 41 (sha3AbsorbPadFastChunks.flatten[41]! ^^^ 1)) 23 sha3LoadXorInsts = false := rfl

/-- Negative control 5: 1-bit flip on `keccakF1600FastChunks` byte 639 (`andn` in Row 0) fails `matchFastBytes`! -/
theorem neg_ctrl_5_keccak_andn_1bit_tamper :
    let raw := dropChunks keccakF1600FastChunks 588
    matchFastBytes (raw.set 51 (raw[51]! ^^^ 1)) kRow0Insts = false := rfl

/-- Negative control 6: 1-bit flip on `keccakF1600FastChunks` byte 602 (`rolImm8 44` in Row 0) fails `matchFastBytes`! -/
theorem neg_ctrl_6_keccak_rol_1bit_tamper :
    let raw := dropChunks keccakF1600FastChunks 588
    matchFastBytes (raw.set 14 (raw[14]! ^^^ 1)) kRow0Insts = false := rfl

/-- Constructive `NobleNonVacuous` witness proving ALL preconditions of the Part B theorems are jointly satisfiable! -/
theorem keccakF1600_fast_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 1024 p.1.rsi 2048 ∧
      p.1.rcx.toNat ≤ 1024 ∧
      (shake256FastEffOut p.1.mem0 p.1.rdi).toNat ≤ 512 ∧
      keccakF1600FastStaticStackBound ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat keccakF1600FastEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkKFastInit 4#64 0#64 fastZeroMem, kFastRanges, 4096)
    ⟨kFast_disjBuf, by decide,
     by dsimp [mkKFastInit]; rw [show shake256FastEffOut fastZeroMem kFastCtxAddr = 32#64 from rfl]; decide,
     by decide, kFast_stackDisj 4#64 0#64 fastZeroMem, kFast_entryPreSat 4#64 0#64 fastZeroMem⟩

#noble_nonvacuous_check sha3_absorb_pad_fast_eq_sw_and_fips202
#noble_nonvacuous_check keccakF1600_fast_op1_perm_eq
#noble_nonvacuous_check keccakF1600_fast_sha3_384_eq
#noble_nonvacuous_check keccakF1600_fast_sha3_512_eq
#noble_nonvacuous_check keccakF1600_fast_shake256_eq
#noble_nonvacuous_check keccakF1600_fast_bad_len_fail_closed
#noble_nonvacuous_check keccakF1600_fast_unknown_op_fail_closed
#noble_nonvacuous_check keccakF1600_fast_nist_empty_sha3_384
#noble_nonvacuous_check keccakF1600_fast_nist_empty_sha3_512
#noble_nonvacuous_check keccakF1600_fast_nist_empty_shake256_32
#noble_nonvacuous_check keccakF1600_fast_nist_abc_sha3_512
#noble_nonvacuous_check keccakF1600_fast_nist_zero_perm

end NobleSha3KeccakFastByteProof
