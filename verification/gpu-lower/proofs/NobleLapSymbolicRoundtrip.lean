import X86_64RegAllocSem
import Aarch64PureSem

/-!
# Universal Symbolic Encode/Decode Roundtrip Proofs for Noble LAP (`x86_64` + `aarch64`)

Pure Lean 4.35 formalization (`0 sorryAx`, `0 native_decide`, `0 bv_decide`, axioms strictly
`⊆ ["propext", "Classical.choice", "Quot.sound"]`, ZERO duplicate core types — imports
`X86_64RegAllocSem` and `Aarch64PureSem` directly without redefining any core type).

## Coverage
1. **Base `X86_64RegAllocSem.X86Inst` (27/27 constructors)**:
   - Universal `x86Base_symbolic_roundtrip` + trailing-byte `x86Base_symbolic_roundtrip_append`.
   - Explicit RIP-relative `jccRel32` / `jmpRel32` roundtrip & forward/backward PC-target theorems.
   - Explicit `sext32` (`movImm32S`, `aluRI32`, `cmpRI32`) roundtrip & signed-value preservation.
2. **Active x86-64 / AVX2 / AVX-512 LAP Extensions (`LapX86ExtInst`, 30 constructors)**:
   - All 20 `RegAllocInst` extensions beyond base `X86Inst` (`callRel32`, `jccRel8`, `jmpRel8`,
     `int3`, `bswap16Reg`, `bswap32Reg`, `bswap64Reg`, `loadSpillNeg128`, `storeSpillNeg128`,
     `loadSpill32`, `storeSpill32`, `shiftOne`, `loadMemDisp`, `storeMemDisp`,
     `loadMemIdxSub`, `storeMemIdxSub`, `loadMemIdxSubCompact`, `storeMemIdxSubCompact`,
     `cmpSpillImm8`, `cmpSpillImm32`) — achieving 47/47 `RegAllocInst` coverage.
   - Canonical VEX2 (`0xC5`) / VEX3 (`0xC4`) AVX2 forms (`vzeroupper`, `vmovdquLoad`,
     `vmovdquStore`, `vpxor`, `vpaddd`).
   - 7-byte+ EVEX-512 (`0x62` 4-byte EVEX + opcode + ModRM + SIB) AVX-512BW forms
     (`vmovdqu8ZmmLoadIdx`, `vpandqZmm`, `vpshufbZmm`, `vptestmbZmm`, `vpcmpeqbZmm`).
   - Exact byte-for-byte parity with `crates/noble-isa-lap/src/x86_typed.rs`.
3. **All `Aarch64PureSem.A64Instr` constructors (26/26 constructors)**:
   - Bit-exact `encodeA64Pure : A64Instr → Option UInt32` (matching `aarch64_typed.rs`) with
     self-verifying `N=1` 64-bit cyclic-run bitmask encoder `encodeBitMask64`.
   - Universal `a64Pure_symbolic_roundtrip`:
     `∀ inst w, encodeA64Pure inst = some w → decodeA64 w = some inst ∧ fetchDecodeA64 (word32ToLeBytes w) 0 = some inst`.
4. **All Remaining AArch64 LAP Extensions (`LapA64ExtInst`, 33 constructors → 58/58 Rust `A64Inst`)**:
   - `b`, `bl`, `adr`, `adrp`, `ldrU8`, `ldrU16`, `ldrU32`, `strU8`, `strU16`, `strU32`,
     `ldp`, `stp`, `addsReg`, `andsReg`, `addsImm`, `andsImm`, `asrReg`, `asrImm`, `mul`,
     `udiv`, `sdiv`, `movk`, `br`, `blr`, `svc`, `hvc`, `brk`, `nop`, `wfe`, `wfi`, `dmb`,
     `dsb`, `isb`.
   - Universal `lapA64Ext_symbolic_roundtrip` + byte-level `fetchWord32Le` roundtrip.
5. **Fail-Closed Negative Controls, Constructor Inventories & Master Certificate**:
   - Rejects invalid EVEX reserved/k0-zeroing prefixes, non-canonical VEX3, truncated VEX2,
     invalid AArch64 words (`0x00000000`, `0xffffffff`), invalid `cond = 0xf`, and reserved
     barrier `CRm` encodings.
   - Exports `coveredX86BaseTags`, `coveredX86ExtTags`, `coveredA64PureTags`, `coveredA64ExtTags`,
     and `noble_lap_symbolic_roundtrip_master_certificate`.
-/

namespace NobleLapSymbolicRoundtrip

open X86_64RegAllocSem (Gpr AluOp ShiftOp CondCode X86Inst RegAllocState
  encodeInst decodePrefix decodeAt wfInst applyRel32 stepInst
  rexByte u32ToLeBytes leBytesToU32 evalAluOp flagsOfSub evalCond)
open Aarch64PureSem (A64Reg5 A64Cond A64Instr bv5ToReg5 decodeCond decodeBitMask64
  decodeA64 word32ToLeBytes fetchWord32Le fetchDecodeA64)

/-! ## 0. Reusable Pure BitVec & UInt8/UInt32 Lemmas (8 MiB `nanoda_bin` Safe) -/

private theorem bv_extractLsb'_self {n : Nat} (a : BitVec n) :
    a.extractLsb' 0 n = a := by
  ext i hi
  simp

private theorem bv_extractLsb'_append_lo {m n : Nat} (a : BitVec m) (b : BitVec n)
    (s k : Nat) (h : s + k ≤ n) :
    (a ++ b).extractLsb' s k = b.extractLsb' s k := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have h1 : s + i < n := by omega
  simp [h1]

private theorem bv_extractLsb'_append_hi {m n : Nat} (a : BitVec m) (b : BitVec n)
    (s k : Nat) (h : n ≤ s) :
    (a ++ b).extractLsb' s k = a.extractLsb' (s - n) k := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬ (s + i < n) := by omega
  have h2 : s + i - n = s - n + i := by omega
  simp [h1, h2]

private theorem bv_extractLsb'_append_right {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' 0 n = b := by
  rw [bv_extractLsb'_append_lo a b 0 n (by omega), bv_extractLsb'_self]

private theorem bv_extractLsb'_append_left {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' n m = a := by
  rw [bv_extractLsb'_append_hi a b n m (by omega), Nat.sub_self, bv_extractLsb'_self]

private theorem bv_extractLsb'_split_append {m n : Nat} (x : BitVec (m + n)) :
    (x.extractLsb' n m) ++ (x.extractLsb' 0 n) = x := by
  ext i hi
  simp only [BitVec.getElem_append]
  by_cases h : i < n
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · have h2 : n + (i - n) = i := by omega
    simp [h, h2, BitVec.getLsbD_eq_getElem hi]

private theorem leBytesToU32_u32ToLeBytes (v : BitVec 32) :
    leBytesToU32
      (UInt8.ofBitVec (v.extractLsb' 0 8))
      (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8))
      (UInt8.ofBitVec (v.extractLsb' 24 8)) = v := by
  unfold leBytesToU32
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_extractLsb']
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
          h2, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega,
          show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega, h2,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega,
          show 24 + (i - 24) = i by omega, h2]

private theorem u8_ofNat_toNat_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  change n % 256 = n
  exact Nat.mod_eq_of_lt h

private theorem u8_lt8_cases (x : UInt8) (hx : x.toNat < 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  have h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
           x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; right; right; right; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u8_lt4_cases (x : UInt8) (hx : x.toNat < 4) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases h with h | h | h | h
  · left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u8_lt16_cases (x : UInt8) (hx : x.toNat < 16) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
    x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by
  have h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
           x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
           x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
           x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first
    | exact Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    | exact Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
    | exact Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))))))))

private theorem neg_neg_u8 (x : UInt8) : (0 : UInt8) - ((0 : UInt8) - x) = x := by
  have h1 : ((0 : UInt8) - ((0 : UInt8) - x)).toNat = x.toNat := by
    simp only [UInt8.toNat_sub, UInt8.toNat_zero]
    have hx := x.toNat_lt
    omega
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)

private theorem neg_neg_u32 (x : UInt32) : (0 : UInt32) - ((0 : UInt32) - x) = x := by
  have h1 : ((0 : UInt32) - ((0 : UInt32) - x)).toNat = x.toNat := by
    simp only [UInt32.toNat_sub, UInt32.toNat_zero]
    have hx := x.toNat_lt
    omega
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)

/-! ## 1. Base `X86_64RegAllocSem.X86Inst` (All 27 Constructors) -/

/-- Well-formedness predicate for the 27 base `X86_64RegAllocSem.X86Inst` constructors. -/
def ValidX86BaseInst (inst : X86Inst) : Prop :=
  wfInst inst

/-- Universal symbolic roundtrip across all 27 base `X86Inst` constructors with arbitrary trailing bytes. -/
theorem x86Base_symbolic_roundtrip_append (inst : X86Inst) (hvalid : ValidX86BaseInst inst)
    (rest : List UInt8) :
    decodePrefix (encodeInst inst ++ rest) = some (inst, (encodeInst inst).length) :=
  X86_64RegAllocSem.decodePrefix_encodeInst inst hvalid rest

/-- Universal symbolic roundtrip across all 27 base `X86Inst` constructors. -/
theorem x86Base_symbolic_roundtrip (inst : X86Inst) (hvalid : ValidX86BaseInst inst) :
    decodePrefix (encodeInst inst) = some (inst, (encodeInst inst).length) := by
  have h := X86_64RegAllocSem.decodePrefix_encodeInst inst hvalid []
  simpa using h

/-- Explicit RIP-relative `jccRel32` encode/decode roundtrip (6-byte near conditional branch). -/
theorem x86Base_jccRel32_roundtrip (cc : CondCode) (rel32 : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.jccRel32 cc rel32) ++ rest) = some (.jccRel32 cc rel32, 6) :=
  X86_64RegAllocSem.decodePrefix_encodeInst (.jccRel32 cc rel32) trivial rest

/-- Explicit RIP-relative `jmpRel32` encode/decode roundtrip (5-byte near unconditional branch). -/
theorem x86Base_jmpRel32_roundtrip (rel32 : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.jmpRel32 rel32) ++ rest) = some (.jmpRel32 rel32, 5) :=
  X86_64RegAllocSem.decodePrefix_encodeInst (.jmpRel32 rel32) trivial rest

/-- Forward RIP-relative 32-bit displacement target preservation (`targetPc = nextPc + rel32`). -/
theorem x86Base_ripRel32_fwd_target (nextPc targetPc : Nat)
    (hle : nextPc ≤ targetPc) (hbound : targetPc - nextPc < 2 ^ 31) :
    applyRel32 nextPc (BitVec.ofNat 32 (targetPc - nextPc)) = some targetPc := by
  unfold applyRel32
  have htoInt : (BitVec.ofNat 32 (targetPc - nextPc)).toInt = ((targetPc - nextPc : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have hm : (targetPc - nextPc) % 2 ^ 32 = targetPc - nextPc := Nat.mod_eq_of_lt (by omega)
    rw [hm]; simp [show 2 * (targetPc - nextPc) < 2 ^ 32 by omega]
  rw [htoInt]
  have heq : (nextPc : Int) + ((targetPc - nextPc : Nat) : Int) = (targetPc : Int) := by omega
  rw [heq]; simp

/-- Backward RIP-relative 32-bit displacement target preservation (`targetPc = nextPc + rel32`). -/
theorem x86Base_ripRel32_bwd_target (nextPc targetPc : Nat)
    (hle : targetPc ≤ nextPc) (hbound : nextPc - targetPc ≤ 2 ^ 31) :
    applyRel32 nextPc (BitVec.ofInt 32 ((targetPc : Int) - (nextPc : Int))) = some targetPc := by
  unfold applyRel32
  have htoInt : (BitVec.ofInt 32 ((targetPc : Int) - (nextPc : Int))).toInt =
      (targetPc : Int) - (nextPc : Int) := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [htoInt]
  have heq : (nextPc : Int) + ((targetPc : Int) - (nextPc : Int)) = (targetPc : Int) := by omega
  rw [heq]; simp

/-- Decoding and stepping `jmpRel32` from its encoded bytes lands at exact RIP-relative target. -/
theorem x86Base_jmpRel32_step_rip_target (st : RegAllocState) (rel32 : BitVec 32) (tgt : Nat)
    (htgt : applyRel32 (st.pc + 5) rel32 = some tgt) :
    ∃ inst len st',
      decodePrefix (encodeInst (.jmpRel32 rel32)) = some (inst, len) ∧
      len = 5 ∧
      stepInst inst (st.pc + len) st = some st' ∧
      st'.pc = tgt := by
  refine ⟨.jmpRel32 rel32, 5, { st with pc := tgt, steps := st.steps + 1 },
    x86Base_jmpRel32_roundtrip rel32 [], rfl, ?_, rfl⟩
  simp [stepInst, htgt]

/-- Decoding and stepping `jccRel32` branches to `tgt` iff `evalCond cc st.flags = true`. -/
theorem x86Base_jccRel32_step_rip_target (st : RegAllocState) (cc : CondCode)
    (rel32 : BitVec 32) (tgt : Nat)
    (htgt : applyRel32 (st.pc + 6) rel32 = some tgt) :
    ∃ inst len st',
      decodePrefix (encodeInst (.jccRel32 cc rel32)) = some (inst, len) ∧
      len = 6 ∧
      stepInst inst (st.pc + len) st = some st' ∧
      st'.pc = (if evalCond cc st.flags then tgt else st.pc + 6) := by
  refine ⟨.jccRel32 cc rel32, 6,
    { st with pc := if evalCond cc st.flags then tgt else st.pc + 6, steps := st.steps + 1 },
    x86Base_jccRel32_roundtrip cc rel32 [], rfl, ?_, rfl⟩
  cases hcc : evalCond cc st.flags <;> simp [stepInst, hcc, htgt]

/-- 32-to-64 sign-extension preserves exact signed integer value (`sext32`). -/
theorem sext32_toInt_eq (imm32 : BitVec 32) :
    (BitVec.signExtend 64 imm32).toInt = imm32.toInt := by
  rw [BitVec.toInt_signExtend]
  change imm32.toInt.bmod (2 ^ 32) = imm32.toInt
  have hlo := imm32.le_toInt
  have hhi := imm32.toInt_lt
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Explicit `sext32` preservation for `movImm32S`: byte roundtrip + exact `signExtend 64` write. -/
theorem x86Base_movImm32S_sext32_roundtrip (st : RegAllocState) (dst : Gpr) (imm32 : BitVec 32) :
    ∃ inst len st',
      decodePrefix (encodeInst (.movImm32S dst imm32)) = some (inst, len) ∧
      len = 7 ∧
      stepInst inst (st.pc + len) st = some st' ∧
      st'.regs dst = BitVec.signExtend 64 imm32 ∧
      (st'.regs dst).toInt = imm32.toInt := by
  have hdec := x86Base_symbolic_roundtrip (.movImm32S dst imm32) trivial
  have hlen : (encodeInst (.movImm32S dst imm32)).length = 7 := rfl
  rw [hlen] at hdec
  refine ⟨.movImm32S dst imm32, 7,
    { st with regs := X86_64RegAllocSem.updateReg st.regs dst (BitVec.signExtend 64 imm32),
              pc := st.pc + 7, steps := st.steps + 1 },
    hdec, rfl, rfl, by simp, by simp [sext32_toInt_eq]⟩

/-- Explicit `sext32` preservation for `aluRI32`: byte roundtrip + exact `signExtend 64` operand. -/
theorem x86Base_aluRI32_sext32_roundtrip (st : RegAllocState) (op : AluOp)
    (dst : Gpr) (imm32 : BitVec 32) :
    ∃ inst len st',
      decodePrefix (encodeInst (.aluRI32 op dst imm32)) = some (inst, len) ∧
      len = 7 ∧
      stepInst inst (st.pc + len) st = some st' ∧
      st'.regs dst = evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm32) ∧
      (BitVec.signExtend 64 imm32).toInt = imm32.toInt := by
  have hdec := x86Base_symbolic_roundtrip (.aluRI32 op dst imm32) trivial
  have hlen : (encodeInst (.aluRI32 op dst imm32)).length = 7 := rfl
  rw [hlen] at hdec
  refine ⟨.aluRI32 op dst imm32, 7,
    { st with regs := X86_64RegAllocSem.updateReg st.regs dst
                        (evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm32)),
              pc := st.pc + 7, steps := st.steps + 1 },
    hdec, rfl, rfl, by simp, sext32_toInt_eq imm32⟩

/-- Explicit `sext32` preservation for `cmpRI32`: byte roundtrip + exact `signExtend 64` compare. -/
theorem x86Base_cmpRI32_sext32_roundtrip (st : RegAllocState) (lhs : Gpr) (imm32 : BitVec 32) :
    ∃ inst len st',
      decodePrefix (encodeInst (.cmpRI32 lhs imm32)) = some (inst, len) ∧
      len = 7 ∧
      stepInst inst (st.pc + len) st = some st' ∧
      st'.flags = flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm32) ∧
      (BitVec.signExtend 64 imm32).toInt = imm32.toInt := by
  have hdec := x86Base_symbolic_roundtrip (.cmpRI32 lhs imm32) trivial
  have hlen : (encodeInst (.cmpRI32 lhs imm32)).length = 7 := rfl
  rw [hlen] at hdec
  refine ⟨.cmpRI32 lhs imm32, 7,
    { st with flags := flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm32),
              pc := st.pc + 7, steps := st.steps + 1 },
    hdec, rfl, rfl, rfl, sext32_toInt_eq imm32⟩

/-! ## 2. Active x86-64 / AVX2 / AVX-512 LAP Extensions (`LapX86ExtInst`, 30 Constructors) -/

/-- Sub-64-bit memory widths for `LapX86ExtInst` (mirrors `x86_typed.rs::SubWidth`). -/
inductive LapSubWidth where
  | u8 | u16 | u32
  deriving DecidableEq, Repr

/-- Memory access widths for `LapX86ExtInst` (mirrors `x86_typed.rs::MemWidth`). -/
inductive LapMemWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

/-- Signed base+displacement addressing mode (mirrors `x86_typed.rs::DispKind`). -/
inductive LapDispKind where
  | zero
  | disp8  (d : BitVec 8)
  | disp32 (d : BitVec 32)
  deriving DecidableEq, Repr

/-- Negative `[rbp - off]` displacement for `cmp qword ptr [rbp - off], imm` (mirrors `x86_typed.rs::SpillDisp`). -/
inductive LapSpillDisp where
  | disp8  (off : UInt8)
  | disp32 (off : UInt32)
  deriving DecidableEq, Repr

/-- AVX2 256-bit YMM register encoding (`ymm0..ymm15`). -/
abbrev LapYmm := Fin 16

/-- AVX-512 512-bit ZMM register encoding (`zmm0..zmm15`). -/
abbrev LapZmm := Fin 16

/-- AVX-512 opmask register encoding (`k0..k7`). -/
abbrev LapOpmask := Fin 8

private def fin16Low3 (r : Fin 16) : UInt8 := UInt8.ofNat (r.val &&& 7)
private def fin16IsExt (r : Fin 16) : Bool := decide (r.val ≥ 8)
private def fin16OfExtLow3 (ext : Bool) (low3 : UInt8) : Option (Fin 16) :=
  let n := (if ext then 8 else 0) + (low3.toNat &&& 7)
  if h : n < 16 then some ⟨n, h⟩ else none

private theorem fin16Low3_lt8 (r : Fin 16) : (fin16Low3 r).toNat < 8 := by
  unfold fin16Low3
  have hmod : r.val &&& 7 = r.val % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod r.val 3
  have hlt : r.val % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [hmod, u8_ofNat_toNat_lt _ (by omega)]
  exact hlt

private theorem fin16OfExtLow3_eq (r : Fin 16) :
    fin16OfExtLow3 (fin16IsExt r) (fin16Low3 r) = some r := by
  unfold fin16OfExtLow3 fin16IsExt fin16Low3
  have hr : r.val < 16 := r.isLt
  have hmod : r.val &&& 7 = r.val % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod r.val 3
  have hlt : r.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have hu : (UInt8.ofNat (r.val &&& 7)).toNat = r.val % 8 := by
    rw [hmod, u8_ofNat_toNat_lt _ (by omega)]
  have hu2 : (UInt8.ofNat (r.val &&& 7)).toNat &&& 7 = r.val % 8 := by
    rw [hu, Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.mod_eq_of_lt hlt]
  by_cases hge : r.val ≥ 8
  · have heq : 8 + r.val % 8 = r.val := by omega
    simp only [hge, decide_true, ↓reduceIte, hu2, heq, hr, ↓reduceDIte]
  · have heq : 0 + r.val % 8 = r.val := by omega
    simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, hu2, heq, hr, ↓reduceDIte]

private def fin8OfLow3 (low3 : UInt8) : Fin 8 :=
  ⟨low3.toNat &&& 7, by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3]
    exact Nat.mod_lt _ (by decide)⟩

private theorem fin8OfLow3_eq (k : Fin 8) :
    fin8OfLow3 (UInt8.ofNat k.val) = k := by
  unfold fin8OfLow3
  have hk := k.isLt
  apply Fin.ext
  change (UInt8.ofNat k.val).toNat &&& 7 = k.val
  rw [u8_ofNat_toNat_lt k.val (by omega), Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.mod_eq_of_lt hk]

/-- Active x86-64 / AVX2 / AVX-512 LAP extension AST (30 constructors beyond base `X86Inst`).
    Matches `crates/noble-isa-lap/src/x86_typed.rs` byte-for-byte. -/
inductive LapX86ExtInst where
  -- RIP-relative & short control flow (4)
  | callRel32     (rel32 : BitVec 32)
  | jccRel8       (cc : CondCode) (rel8 : BitVec 8)
  | jmpRel8       (rel8 : BitVec 8)
  | int3
  -- Byte-swap & spill32 / neg128 (7)
  | bswap16Reg       (r : Gpr)
  | bswap32Reg       (r : Gpr)
  | bswap64Reg       (r : Gpr)
  | loadSpillNeg128  (dst : Gpr)
  | storeSpillNeg128 (src : Gpr)
  | loadSpill32      (dst : Gpr) (disp32 : UInt32)
  | storeSpill32     (disp32 : UInt32) (src : Gpr)
  -- ModRM/SIB/disp8/disp32 memory, spill-cmp & shift-one (9)
  | shiftOne             (op : ShiftOp) (dst : Gpr)
  | loadMemDisp          (width : LapMemWidth) (dst base : Gpr) (disp : LapDispKind)
  | storeMemDisp         (width : LapMemWidth) (base : Gpr) (disp : LapDispKind) (src : Gpr)
  | loadMemIdxSub        (width : LapSubWidth) (dst base idx : Gpr)
  | storeMemIdxSub       (width : LapSubWidth) (base idx src : Gpr)
  | loadMemIdxSubCompact (width : LapSubWidth) (dst base idx : Gpr)
  | storeMemIdxSubCompact (width : LapSubWidth) (base idx src : Gpr)
  | cmpSpillImm8         (disp : LapSpillDisp) (imm8 : BitVec 8)
  | cmpSpillImm32        (disp : LapSpillDisp) (imm32 : BitVec 32)
  -- VEX2 (0xC5) / canonical VEX3 (0xC4) AVX2 forms (5)
  | vzeroupper
  | vmovdquLoad  (dst : LapYmm) (base : Gpr) (disp : LapDispKind)
  | vmovdquStore (base : Gpr) (disp : LapDispKind) (src : LapYmm)
  | vpxor        (dst src1 src2 : LapYmm)
  | vpaddd       (dst src1 src2 : LapYmm)
  -- 7-byte+ EVEX-512 (0x62 4-byte prefix + op + ModRM [+ SIB]) AVX-512BW forms (5)
  | vmovdqu8ZmmLoadIdx (dst : LapZmm) (base idx : Gpr) (mask : Option (LapOpmask × Bool))
  | vpandqZmm          (dst src1 src2 : LapZmm)
  | vpshufbZmm         (dst src1 src2 : LapZmm)
  | vptestmbZmm        (dst : LapOpmask) (src1 src2 : LapZmm) (mask : Option LapOpmask)
  | vpcmpeqbZmm        (dst : LapOpmask) (src1 src2 : LapZmm) (mask : Option LapOpmask)
  deriving DecidableEq, Repr

/-- Valid negative `[rbp - off]` displacement predicate matching `x86_typed.rs::SpillDisp::validate`. -/
def ValidLapSpillDisp : LapSpillDisp → Prop
  | .disp8 off  => 1 ≤ off.toNat ∧ off.toNat ≤ 128
  | .disp32 off => 129 ≤ off.toNat ∧ off.toNat ≤ 0x7fffffff

/-- Canonical operand validity predicate for `LapX86ExtInst`, matching Rust `x86_typed.rs` fail-closed checks. -/
def ValidLapX86Ext : LapX86ExtInst → Prop
  | .loadSpill32 _ d  => 129 ≤ d.toNat ∧ d.toNat ≤ 0x7fffffff
  | .storeSpill32 d _ => 129 ≤ d.toNat ∧ d.toNat ≤ 0x7fffffff
  | .loadMemDisp _ _ base disp => base ≠ .rbp ∧ ¬(disp = .zero ∧ base.low3 = 5)
  | .storeMemDisp _ base disp _ => base ≠ .rbp ∧ ¬(disp = .zero ∧ base.low3 = 5)
  | .loadMemIdxSub _ _ _ idx => idx ≠ .rsp
  | .storeMemIdxSub _ _ idx _ => idx ≠ .rsp
  | .loadMemIdxSubCompact _ dst base idx =>
      idx ≠ .rsp ∧ dst.isExt = false ∧ base.isExt = false ∧ idx.isExt = false
  | .storeMemIdxSubCompact w base idx src =>
      idx ≠ .rsp ∧ src.isExt = false ∧ base.isExt = false ∧ idx.isExt = false ∧
      (w = .u8 → src.enc.toNat < 4)
  | .cmpSpillImm8 disp _  => ValidLapSpillDisp disp
  | .cmpSpillImm32 disp _ => ValidLapSpillDisp disp
  | .vmovdquLoad _ base disp  => base ≠ .rbp ∧ ¬(disp = .zero ∧ base.low3 = 5)
  | .vmovdquStore base disp _ => base ≠ .rbp ∧ ¬(disp = .zero ∧ base.low3 = 5)
  | .vmovdqu8ZmmLoadIdx _ _ idx mask =>
      idx ≠ .rsp ∧ (match mask with | none => True | some (k, _) => k.val ≠ 0)
  | .vptestmbZmm _ _ _ mask => match mask with | none => True | some k => k.val ≠ 0
  | .vpcmpeqbZmm _ _ _ mask => match mask with | none => True | some k => k.val ≠ 0
  | _ => True

/-! ### Shared x86-64 Extension Encoding/Decoding Primitives -/

private def ccJccRel8Op : CondCode → UInt8
  | .ult => 0x72 | .uge => 0x73 | .eq  => 0x74 | .ne  => 0x75
  | .ule => 0x76 | .ugt => 0x77 | .slt => 0x7c | .sge => 0x7d
  | .sle => 0x7e | .sgt => 0x7f

private def ccOfJccRel8Op? : UInt8 → Option CondCode
  | 0x72 => some .ult | 0x73 => some .uge | 0x74 => some .eq  | 0x75 => some .ne
  | 0x76 => some .ule | 0x77 => some .ugt | 0x7c => some .slt | 0x7d => some .sge
  | 0x7e => some .sle | 0x7f => some .sgt
  | _    => none

private def optRexLow (r x b force : Bool) : List UInt8 :=
  if r || x || b || force then [rexByte false r x b] else []

private def encodeDispTail (regLow3 : UInt8) (base : Gpr) (disp : LapDispKind) : List UInt8 :=
  let regBits : UInt8 := (regLow3 &&& 7) <<< 3
  let bLow := base.low3
  let sib : List UInt8 := if bLow == 4 then [0x24] else []
  match disp with
  | .zero => [regBits ||| bLow] ++ sib
  | .disp8 d => [0x40 ||| regBits ||| bLow] ++ sib ++ [UInt8.ofBitVec d]
  | .disp32 d => [0x80 ||| regBits ||| bLow] ++ sib ++ u32ToLeBytes d

private def encodeSibTail (regLow3 : UInt8) (base idx : Gpr) : List UInt8 :=
  let regBits : UInt8 := (regLow3 &&& 7) <<< 3
  let sib : UInt8 := (idx.low3 <<< 3) ||| base.low3
  if base.low3 == 5 then
    [0x44 ||| regBits, sib, 0x00]
  else
    [0x04 ||| regBits, sib]

private def encodeSpillModrmDisp (regLow3 : UInt8) (disp : LapSpillDisp) : List UInt8 :=
  let regBits : UInt8 := (regLow3 &&& 7) <<< 3
  match disp with
  | .disp8 off => [0x45 ||| regBits, (0 : UInt8) - off]
  | .disp32 off => [0x85 ||| regBits] ++ u32ToLeBytes ((0 : UInt32) - off).toBitVec

/-- Canonical VEX2 (`0xC5`) / VEX3 (`0xC4`) prefix spec matching `x86_typed.rs::VexSpec`. -/
structure LapVexSpec where
  rExt : Bool
  xExt : Bool
  bExt : Bool
  map  : UInt8
  w    : Bool
  vvvv : UInt8
  l    : Bool
  pp   : UInt8
  deriving DecidableEq, Repr

/-- Encode canonical VEX2 (`0xC5`) when `!xExt && !bExt && map == 1 && !w`, else VEX3 (`0xC4`). -/
def encodeVex (spec : LapVexSpec) : List UInt8 :=
  let vvvvInv : UInt8 := 0x0f - (spec.vvvv &&& 0x0f)
  let lBit : UInt8 := if spec.l then 0x04 else 0x00
  let b2Low : UInt8 := (vvvvInv <<< 3) ||| lBit ||| (spec.pp &&& 0x03)
  if !spec.xExt && !spec.bExt && spec.map == 1 && !spec.w then
    [0xc5, (if spec.rExt then 0x00 else 0x80) ||| b2Low]
  else
    let b1 : UInt8 :=
      (if spec.rExt then 0x00 else 0x80) |||
      (if spec.xExt then 0x00 else 0x40) |||
      (if spec.bExt then 0x00 else 0x20) |||
      (spec.map &&& 0x1f)
    let b2 : UInt8 := (if spec.w then 0x80 else 0x00) ||| b2Low
    [0xc4, b1, b2]

/-- Fail-closed VEX2 / canonical VEX3 prefix decoder matching `x86_typed.rs::decode_vex`. -/
def decodeVex : List UInt8 → Option (LapVexSpec × List UInt8)
  | 0xc5 :: b1 :: rest =>
    let rExt := (b1 &&& 0x80) == 0
    let vvvv : UInt8 := (0x0f : UInt8) - ((b1 >>> 3) &&& 0x0f)
    let l := (b1 &&& 0x04) != 0
    let pp := b1 &&& 0x03
    some ({ rExt, xExt := false, bExt := false, map := 1, w := false, vvvv, l, pp }, rest)
  | 0xc4 :: b1 :: b2 :: rest =>
    let rExt := (b1 &&& 0x80) == 0
    let xExt := (b1 &&& 0x40) == 0
    let bExt := (b1 &&& 0x20) == 0
    let map := b1 &&& 0x1f
    let w := (b2 &&& 0x80) != 0
    let vvvv : UInt8 := (0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)
    let l := (b2 &&& 0x04) != 0
    let pp := b2 &&& 0x03
    if !xExt && !bExt && map == 1 && !w then none -- reject non-canonical VEX3
    else some ({ rExt, xExt, bExt, map, w, vvvv, l, pp }, rest)
  | _ => none

/-- 4-byte EVEX-512 (`0x62 p0 p1 p2`) prefix spec matching `x86_typed.rs::Evex512Spec`. -/
structure LapEvex512Spec where
  rExt    : Bool
  xExt    : Bool
  bExt    : Bool
  map     : UInt8
  w       : Bool
  vvvv    : UInt8
  pp      : UInt8
  zeroing : Bool
  maskReg : UInt8
  deriving DecidableEq, Repr

/-- Encode 4-byte EVEX-512 prefix (`0x62 p0 p1 p2`) matching `x86_typed.rs::push_evex512`. -/
def encodeEvex512 (spec : LapEvex512Spec) : List UInt8 :=
  let p0 : UInt8 :=
    (if spec.rExt then 0x00 else 0x80) |||
    (if spec.xExt then 0x00 else 0x40) |||
    (if spec.bExt then 0x00 else 0x20) |||
    0x10 ||| (spec.map &&& 0x03)
  let vvvvInv : UInt8 := (0x0f : UInt8) - (spec.vvvv &&& 0x0f)
  let p1 : UInt8 :=
    (if spec.w then (0x80 : UInt8) else 0x00) ||| (vvvvInv <<< 3) ||| 0x04 ||| (spec.pp &&& 0x03)
  let p2 : UInt8 :=
    (if spec.zeroing then (0x80 : UInt8) else 0x00) ||| 0x48 ||| (spec.maskReg &&& 0x07)
  [0x62, p0, p1, p2]

/-- Fail-closed 4-byte EVEX-512 prefix decoder matching `x86_typed.rs::decode_evex512`. -/
def decodeEvex512 : List UInt8 → Option (LapEvex512Spec × List UInt8)
  | 0x62 :: p0 :: p1 :: p2 :: rest =>
    if (p0 &&& 0x1c) != 0x10 then none
    else if (p1 &&& 0x04) != 0x04 then none
    else if (p2 &&& 0x78) != 0x48 then none
    else
      let rExt := (p0 &&& 0x80) == 0
      let xExt := (p0 &&& 0x40) == 0
      let bExt := (p0 &&& 0x20) == 0
      let map := p0 &&& 0x03
      let w := (p1 &&& 0x80) != 0
      let vvvv : UInt8 := (0x0f : UInt8) - ((p1 >>> 3) &&& 0x0f)
      let pp := p1 &&& 0x03
      let zeroing := (p2 &&& 0x80) != 0
      let maskReg := p2 &&& 0x07
      if zeroing && maskReg == 0 then none
      else some ({ rExt, xExt, bExt, map, w, vvvv, pp, zeroing, maskReg }, rest)
  | _ => none

/-- Exact byte-for-byte encoder for all 30 `LapX86ExtInst` constructors (matches `x86_typed.rs`). -/
def encodeLapX86Ext : LapX86ExtInst → List UInt8
  | .callRel32 rel32 => [0xe8] ++ u32ToLeBytes rel32
  | .jccRel8 cc rel8 => [ccJccRel8Op cc, UInt8.ofBitVec rel8]
  | .jmpRel8 rel8 => [0xeb, UInt8.ofBitVec rel8]
  | .int3 => [0xcc]
  | .bswap16Reg r =>
    [0x66] ++ (if r.isExt then [0x41] else []) ++ [0xc1, (0xc0 : UInt8) ||| r.low3, 0x08]
  | .bswap32Reg r =>
    (if r.isExt then [0x41] else []) ++ [0x0f, (0xc8 : UInt8) ||| r.low3]
  | .bswap64Reg r =>
    [rexByte true false false r.isExt, 0x0f, (0xc8 : UInt8) ||| r.low3]
  | .loadSpillNeg128 dst =>
    [rexByte true dst.isExt false false, 0x8b, (0x45 : UInt8) ||| (dst.low3 <<< 3), 0x80]
  | .storeSpillNeg128 src =>
    [rexByte true src.isExt false false, 0x89, (0x45 : UInt8) ||| (src.low3 <<< 3), 0x80]
  | .loadSpill32 dst disp32 =>
    [rexByte true dst.isExt false false, 0x8b, (0x85 : UInt8) ||| (dst.low3 <<< 3)] ++
      u32ToLeBytes ((0 : UInt32) - disp32).toBitVec
  | .storeSpill32 disp32 src =>
    [rexByte true src.isExt false false, 0x89, (0x85 : UInt8) ||| (src.low3 <<< 3)] ++
      u32ToLeBytes ((0 : UInt32) - disp32).toBitVec
  | .shiftOne op dst =>
    let modrm : UInt8 := (match op with | .shl => 0xe0 | .shr => 0xe8) ||| dst.low3
    [rexByte true false false dst.isExt, 0xd1, modrm]
  | .loadMemDisp width dst base disp =>
    let pfx := match width with
      | .u8  => optRexLow dst.isExt false base.isExt false ++ [0x0f, 0xb6]
      | .u16 => optRexLow dst.isExt false base.isExt false ++ [0x0f, 0xb7]
      | .u32 => optRexLow dst.isExt false base.isExt false ++ [0x8b]
      | .u64 => [rexByte true dst.isExt false base.isExt, 0x8b]
    pfx ++ encodeDispTail dst.low3 base disp
  | .storeMemDisp width base disp src =>
    let pfx := match width with
      | .u8  => optRexLow src.isExt false base.isExt (decide (src.enc.toNat ≥ 4)) ++ [0x88]
      | .u16 => [0x66] ++ optRexLow src.isExt false base.isExt false ++ [0x89]
      | .u32 => optRexLow src.isExt false base.isExt false ++ [0x89]
      | .u64 => [rexByte true src.isExt false base.isExt, 0x89]
    pfx ++ encodeDispTail src.low3 base disp
  | .loadMemIdxSub width dst base idx =>
    let op := match width with
      | .u8  => [0x0f, 0xb6]
      | .u16 => [0x0f, 0xb7]
      | .u32 => [0x8b]
    [rexByte false dst.isExt idx.isExt base.isExt] ++ op ++ encodeSibTail dst.low3 base idx
  | .storeMemIdxSub width base idx src =>
    let pfx := match width with
      | .u8  => [rexByte false src.isExt idx.isExt base.isExt, 0x88]
      | .u16 => [0x66, rexByte false src.isExt idx.isExt base.isExt, 0x89]
      | .u32 => [rexByte false src.isExt idx.isExt base.isExt, 0x89]
    pfx ++ encodeSibTail src.low3 base idx
  | .loadMemIdxSubCompact width dst base idx =>
    let op := match width with
      | .u8  => [0x0f, 0xb6]
      | .u16 => [0x0f, 0xb7]
      | .u32 => [0x8b]
    optRexLow dst.isExt idx.isExt base.isExt false ++ op ++ encodeSibTail dst.low3 base idx
  | .storeMemIdxSubCompact width base idx src =>
    let pfx := match width with
      | .u8  => optRexLow src.isExt idx.isExt base.isExt (decide (src.enc.toNat ≥ 4)) ++ [0x88]
      | .u16 => [0x66] ++ optRexLow src.isExt idx.isExt base.isExt false ++ [0x89]
      | .u32 => optRexLow src.isExt idx.isExt base.isExt false ++ [0x89]
    pfx ++ encodeSibTail src.low3 base idx
  | .cmpSpillImm8 disp imm8 =>
    [0x48, 0x83] ++ encodeSpillModrmDisp 7 disp ++ [UInt8.ofBitVec imm8]
  | .cmpSpillImm32 disp imm32 =>
    [0x48, 0x81] ++ encodeSpillModrmDisp 7 disp ++ u32ToLeBytes imm32
  | .vzeroupper => [0xc5, 0xf8, 0x77]
  | .vmovdquLoad dst base disp =>
    encodeVex { rExt := fin16IsExt dst, xExt := false, bExt := base.isExt,
                map := 1, w := false, vvvv := 0, l := true, pp := 2 } ++
      [0x6f] ++ encodeDispTail (fin16Low3 dst) base disp
  | .vmovdquStore base disp src =>
    encodeVex { rExt := fin16IsExt src, xExt := false, bExt := base.isExt,
                map := 1, w := false, vvvv := 0, l := true, pp := 2 } ++
      [0x7f] ++ encodeDispTail (fin16Low3 src) base disp
  | .vpxor dst src1 src2 =>
    encodeVex { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
                map := 1, w := false, vvvv := UInt8.ofNat src1.val, l := true, pp := 1 } ++
      [(0xef : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
  | .vpaddd dst src1 src2 =>
    encodeVex { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
                map := 1, w := false, vvvv := UInt8.ofNat src1.val, l := true, pp := 1 } ++
      [(0xfe : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
  | .vmovdqu8ZmmLoadIdx dst base idx mask =>
    let (maskReg, zeroing) := match mask with
      | none => (0, false)
      | some (k, z) => (UInt8.ofNat k.val, z)
    encodeEvex512 { rExt := fin16IsExt dst, xExt := idx.isExt, bExt := base.isExt,
                    map := 1, w := false, vvvv := 0, pp := 3, zeroing, maskReg } ++
      [(0x6f : UInt8)] ++ encodeSibTail (fin16Low3 dst) base idx
  | .vpandqZmm dst src1 src2 =>
    encodeEvex512 { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
                    map := 1, w := true, vvvv := UInt8.ofNat src1.val, pp := 1,
                    zeroing := false, maskReg := 0 } ++
      [(0xdb : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
  | .vpshufbZmm dst src1 src2 =>
    encodeEvex512 { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
                    map := 2, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
                    zeroing := false, maskReg := 0 } ++
      [(0x00 : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
  | .vptestmbZmm dst src1 src2 mask =>
    let maskReg : UInt8 := match mask with | none => 0 | some k => UInt8.ofNat k.val
    encodeEvex512 { rExt := false, xExt := false, bExt := fin16IsExt src2,
                    map := 2, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
                    zeroing := false, maskReg } ++
      [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]
  | .vpcmpeqbZmm dst src1 src2 mask =>
    let maskReg : UInt8 := match mask with | none => 0 | some k => UInt8.ofNat k.val
    encodeEvex512 { rExt := false, xExt := false, bExt := fin16IsExt src2,
                    map := 1, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
                    zeroing := false, maskReg } ++
      [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]

/-! ### Independent Fail-Closed Decoder for `LapX86ExtInst` -/

private def decodeDispTailExact (bExt : Bool) : List UInt8 → Option (UInt8 × Gpr × LapDispKind)
  | modrm :: tail =>
    let mod_ := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF  := modrm &&& 7
    if mod_ == 3 then none
    else
      match Gpr.ofExtLow3 bExt rmF with
      | none => none
      | some base =>
        if base == .rbp then none
        else
          let tailAfterSib : Option (List UInt8) :=
            if rmF == 4 then
              match tail with
              | 0x24 :: t => some t
              | _ => none
            else some tail
          match tailAfterSib with
          | none => none
          | some t =>
            if mod_ == 0 then
              if rmF == 5 || !t.isEmpty then none
              else some (regF, base, .zero)
            else if mod_ == 1 then
              match t with
              | [d8] => some (regF, base, .disp8 d8.toBitVec)
              | _ => none
            else if mod_ == 2 then
              match t with
              | [b0, b1, b2, b3] => some (regF, base, .disp32 (leBytesToU32 b0 b1 b2 b3))
              | _ => none
            else none
  | [] => none

private def decodeSibTailExact (xExt bExt : Bool) : List UInt8 → Option (UInt8 × Gpr × Gpr)
  | [modrm, sib] =>
    let mod_ := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF  := modrm &&& 7
    let idxF := (sib >>> 3) &&& 7
    let baseF := sib &&& 7
    if mod_ == 0 && rmF == 4 && baseF != 5 then
      match Gpr.ofExtLow3 bExt baseF, Gpr.ofExtLow3 xExt idxF with
      | some base, some idx => if idx != .rsp then some (regF, base, idx) else none
      | _, _ => none
    else none
  | [modrm, sib, 0x00] =>
    let mod_ := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF  := modrm &&& 7
    let idxF := (sib >>> 3) &&& 7
    let baseF := sib &&& 7
    if mod_ == 1 && rmF == 4 && baseF == 5 then
      match Gpr.ofExtLow3 bExt baseF, Gpr.ofExtLow3 xExt idxF with
      | some base, some idx => if idx != .rsp then some (regF, base, idx) else none
      | _, _ => none
    else none
  | _ => none

private def decodeMemLoadTail (hasRex rExt xExt bExt : Bool) (w : LapSubWidth)
    (tail : List UInt8) : Option LapX86ExtInst :=
  let mw : LapMemWidth := match w with | .u8 => .u8 | .u16 => .u16 | .u32 => .u32
  match decodeSibTailExact xExt bExt tail with
  | some (regF, base, idx) =>
    match Gpr.ofExtLow3 rExt regF with
    | some dst =>
      if hasRex then some (.loadMemIdxSub w dst base idx)
      else some (.loadMemIdxSubCompact w dst base idx)
    | none => none
  | none =>
    if xExt then none
    else match decodeDispTailExact bExt tail with
    | some (regF, base, disp) =>
      match Gpr.ofExtLow3 rExt regF with
      | some dst =>
        if hasRex == (dst.isExt || base.isExt) then some (.loadMemDisp mw dst base disp)
        else none
      | none => none
    | none => none

private def decodeMemStoreTail (hasRex rExt xExt bExt : Bool) (w : LapSubWidth)
    (tail : List UInt8) : Option LapX86ExtInst :=
  let mw : LapMemWidth := match w with | .u8 => .u8 | .u16 => .u16 | .u32 => .u32
  match decodeSibTailExact xExt bExt tail with
  | some (regF, base, idx) =>
    match Gpr.ofExtLow3 rExt regF with
    | some src =>
      if hasRex then some (.storeMemIdxSub w base idx src)
      else if w == .u8 && decide (src.enc.toNat ≥ 4) then none
      else some (.storeMemIdxSubCompact w base idx src)
    | none => none
  | none =>
    if xExt then none
    else match decodeDispTailExact bExt tail with
    | some (regF, base, disp) =>
      match Gpr.ofExtLow3 rExt regF with
      | some src =>
        let needRex := src.isExt || base.isExt || (w == .u8 && decide (src.enc.toNat ≥ 4))
        if hasRex == needRex then some (.storeMemDisp mw base disp src)
        else none
      | none => none
    | none => none

private def decodeSpillCmpTail (tail : List UInt8) (wantImm32 : Bool) : Option LapX86ExtInst :=
  match tail with
  | [0x7d, dispByte, imm8] =>
    if !wantImm32 && dispByte.toNat ≥ 128 then
      some (.cmpSpillImm8 (.disp8 ((0 : UInt8) - dispByte)) imm8.toBitVec)
    else none
  | [0xbd, d0, d1, d2, d3, imm8] =>
    if !wantImm32 then
      let raw : UInt32 := UInt32.ofBitVec (leBytesToU32 d0 d1 d2 d3)
      let off : UInt32 := (0 : UInt32) - raw
      if off.toNat ≥ 129 && off.toNat ≤ 0x7fffffff then
        some (.cmpSpillImm8 (.disp32 off) imm8.toBitVec)
      else none
    else none
  | [0x7d, dispByte, i0, i1, i2, i3] =>
    if wantImm32 && dispByte.toNat ≥ 128 then
      some (.cmpSpillImm32 (.disp8 ((0 : UInt8) - dispByte)) (leBytesToU32 i0 i1 i2 i3))
    else none
  | [0xbd, d0, d1, d2, d3, i0, i1, i2, i3] =>
    if wantImm32 then
      let raw : UInt32 := UInt32.ofBitVec (leBytesToU32 d0 d1 d2 d3)
      let off : UInt32 := (0 : UInt32) - raw
      if off.toNat ≥ 129 && off.toNat ≤ 0x7fffffff then
        some (.cmpSpillImm32 (.disp32 off) (leBytesToU32 i0 i1 i2 i3))
      else none
    else none
  | _ => none

private def decodeLapRexW (rex : UInt8) (rest : List UInt8) : Option LapX86ExtInst :=
  let rExt := (rex &&& 4) != 0
  let xExt := (rex &&& 2) != 0
  let bExt := (rex &&& 1) != 0
  match rest with
  | [0x0f, op2] =>
    if !rExt && !xExt && (op2 &&& 0xf8) == 0xc8 then
      match Gpr.ofExtLow3 bExt (op2 &&& 7) with
      | some r => some (.bswap64Reg r)
      | none => none
    else none
  | [0xd1, modrm] =>
    if !rExt && !xExt then
      let hi := modrm &&& 0xf8
      match Gpr.ofExtLow3 bExt (modrm &&& 7) with
      | some dst =>
        if hi == 0xe0 then some (.shiftOne .shl dst)
        else if hi == 0xe8 then some (.shiftOne .shr dst)
        else none
      | none => none
    else none
  | 0x83 :: tail =>
    if rex == 0x48 then decodeSpillCmpTail tail false else none
  | 0x81 :: tail =>
    if rex == 0x48 then decodeSpillCmpTail tail true else none
  | 0x8b :: tail =>
    if xExt then none
    else match tail with
    | [modrm, 0x80] =>
      if !bExt && (modrm >>> 6) == 1 && (modrm &&& 7) == 5 then
        match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7) with
        | some dst => some (.loadSpillNeg128 dst)
        | none => none
      else match decodeDispTailExact bExt tail with
        | some (regF, base, disp) =>
          match Gpr.ofExtLow3 rExt regF with
          | some dst => some (.loadMemDisp .u64 dst base disp)
          | none => none
        | none => none
    | [modrm, d0, d1, d2, d3] =>
      if !bExt && (modrm >>> 6) == 2 && (modrm &&& 7) == 5 then
        let off : UInt32 := (0 : UInt32) - UInt32.ofBitVec (leBytesToU32 d0 d1 d2 d3)
        if off.toNat ≥ 129 && off.toNat ≤ 0x7fffffff then
          match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7) with
          | some dst => some (.loadSpill32 dst off)
          | none => none
        else none
      else match decodeDispTailExact bExt tail with
        | some (regF, base, disp) =>
          match Gpr.ofExtLow3 rExt regF with
          | some dst => some (.loadMemDisp .u64 dst base disp)
          | none => none
        | none => none
    | _ =>
      match decodeDispTailExact bExt tail with
      | some (regF, base, disp) =>
        match Gpr.ofExtLow3 rExt regF with
        | some dst => some (.loadMemDisp .u64 dst base disp)
        | none => none
      | none => none
  | 0x89 :: tail =>
    if xExt then none
    else match tail with
    | [modrm, 0x80] =>
      if !bExt && (modrm >>> 6) == 1 && (modrm &&& 7) == 5 then
        match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7) with
        | some src => some (.storeSpillNeg128 src)
        | none => none
      else match decodeDispTailExact bExt tail with
        | some (regF, base, disp) =>
          match Gpr.ofExtLow3 rExt regF with
          | some src => some (.storeMemDisp .u64 base disp src)
          | none => none
        | none => none
    | [modrm, d0, d1, d2, d3] =>
      if !bExt && (modrm >>> 6) == 2 && (modrm &&& 7) == 5 then
        let off : UInt32 := (0 : UInt32) - UInt32.ofBitVec (leBytesToU32 d0 d1 d2 d3)
        if off.toNat ≥ 129 && off.toNat ≤ 0x7fffffff then
          match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7) with
          | some src => some (.storeSpill32 off src)
          | none => none
        else none
      else match decodeDispTailExact bExt tail with
        | some (regF, base, disp) =>
          match Gpr.ofExtLow3 rExt regF with
          | some src => some (.storeMemDisp .u64 base disp src)
          | none => none
        | none => none
    | _ =>
      match decodeDispTailExact bExt tail with
      | some (regF, base, disp) =>
        match Gpr.ofExtLow3 rExt regF with
        | some src => some (.storeMemDisp .u64 base disp src)
        | none => none
      | none => none
  | _ => none

private def decodeLapRexLow (rex : UInt8) (rest : List UInt8) : Option LapX86ExtInst :=
  let rExt := (rex &&& 4) != 0
  let xExt := (rex &&& 2) != 0
  let bExt := (rex &&& 1) != 0
  match rest with
  | 0x0f :: 0xb6 :: tail => decodeMemLoadTail true rExt xExt bExt .u8 tail
  | 0x0f :: 0xb7 :: tail => decodeMemLoadTail true rExt xExt bExt .u16 tail
  | [0x0f, op2] =>
    if rex == 0x41 && (op2 &&& 0xf8) == 0xc8 then
      match Gpr.ofExtLow3 true (op2 &&& 7) with
      | some r => some (.bswap32Reg r)
      | none => none
    else none
  | 0x8b :: tail => decodeMemLoadTail true rExt xExt bExt .u32 tail
  | 0x88 :: tail => decodeMemStoreTail true rExt xExt bExt .u8 tail
  | 0x89 :: tail => decodeMemStoreTail true rExt xExt bExt .u32 tail
  | _ => none

private def decodeLapVex (bs : List UInt8) : Option LapX86ExtInst :=
  match decodeVex bs with
  | none => none
  | some (spec, rest) =>
    match rest with
    | [0x77] =>
      if !spec.rExt && !spec.xExt && !spec.bExt && spec.map == 1 &&
         !spec.w && spec.vvvv == 0 && !spec.l && spec.pp == 0 then
        some .vzeroupper
      else none
    | 0x6f :: tail =>
      if !spec.xExt && spec.map == 1 && !spec.w && spec.vvvv == 0 && spec.l && spec.pp == 2 then
        match decodeDispTailExact spec.bExt tail with
        | some (regF, base, disp) =>
          match fin16OfExtLow3 spec.rExt regF with
          | some dst => some (.vmovdquLoad dst base disp)
          | none => none
        | none => none
      else none
    | 0x7f :: tail =>
      if !spec.xExt && spec.map == 1 && !spec.w && spec.vvvv == 0 && spec.l && spec.pp == 2 then
        match decodeDispTailExact spec.bExt tail with
        | some (regF, base, disp) =>
          match fin16OfExtLow3 spec.rExt regF with
          | some src => some (.vmovdquStore base disp src)
          | none => none
        | none => none
      else none
    | [0xef, modrm] =>
      if !spec.xExt && spec.map == 1 && !spec.w && spec.l && spec.pp == 1 && (modrm >>> 6) == 3 then
        match fin16OfExtLow3 spec.rExt ((modrm >>> 3) &&& 7),
              fin16OfExtLow3 (decide (spec.vvvv.toNat ≥ 8)) (spec.vvvv &&& 7),
              fin16OfExtLow3 spec.bExt (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpxor dst src1 src2)
        | _, _, _ => none
      else none
    | [0xfe, modrm] =>
      if !spec.xExt && spec.map == 1 && !spec.w && spec.l && spec.pp == 1 && (modrm >>> 6) == 3 then
        match fin16OfExtLow3 spec.rExt ((modrm >>> 3) &&& 7),
              fin16OfExtLow3 (decide (spec.vvvv.toNat ≥ 8)) (spec.vvvv &&& 7),
              fin16OfExtLow3 spec.bExt (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpaddd dst src1 src2)
        | _, _, _ => none
      else none
    | _ => none

private def decodeLapEvex (bs : List UInt8) : Option LapX86ExtInst :=
  match decodeEvex512 bs with
  | none => none
  | some (spec, rest) =>
    match rest with
    | 0x6f :: tail =>
      if spec.map == 1 && !spec.w && spec.vvvv == 0 && spec.pp == 3 then
        match decodeSibTailExact spec.xExt spec.bExt tail with
        | some (regF, base, idx) =>
          match fin16OfExtLow3 spec.rExt regF with
          | some dst =>
            let mask : Option (LapOpmask × Bool) :=
              if spec.maskReg == 0 then none
              else some (fin8OfLow3 spec.maskReg, spec.zeroing)
            some (.vmovdqu8ZmmLoadIdx dst base idx mask)
          | none => none
        | none => none
      else none
    | [0xdb, modrm] =>
      if !spec.xExt && spec.map == 1 && spec.w && spec.pp == 1 &&
         !spec.zeroing && spec.maskReg == 0 && (modrm >>> 6) == 3 then
        match fin16OfExtLow3 spec.rExt ((modrm >>> 3) &&& 7),
              fin16OfExtLow3 (decide (spec.vvvv.toNat ≥ 8)) (spec.vvvv &&& 7),
              fin16OfExtLow3 spec.bExt (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpandqZmm dst src1 src2)
        | _, _, _ => none
      else none
    | [0x00, modrm] =>
      if !spec.xExt && spec.map == 2 && !spec.w && spec.pp == 1 &&
         !spec.zeroing && spec.maskReg == 0 && (modrm >>> 6) == 3 then
        match fin16OfExtLow3 spec.rExt ((modrm >>> 3) &&& 7),
              fin16OfExtLow3 (decide (spec.vvvv.toNat ≥ 8)) (spec.vvvv &&& 7),
              fin16OfExtLow3 spec.bExt (modrm &&& 7) with
        | some dst, some src1, some src2 => some (.vpshufbZmm dst src1 src2)
        | _, _, _ => none
      else none
    | [0x26, modrm] =>
      if !spec.rExt && !spec.xExt && spec.map == 2 && !spec.w && spec.pp == 1 &&
         !spec.zeroing && (modrm >>> 6) == 3 then
        match fin16OfExtLow3 (decide (spec.vvvv.toNat ≥ 8)) (spec.vvvv &&& 7),
              fin16OfExtLow3 spec.bExt (modrm &&& 7) with
        | some src1, some src2 =>
          let dst := fin8OfLow3 ((modrm >>> 3) &&& 7)
          let mask : Option LapOpmask :=
            if spec.maskReg == 0 then none else some (fin8OfLow3 spec.maskReg)
          some (.vptestmbZmm dst src1 src2 mask)
        | _, _ => none
      else none
    | [0x74, modrm] =>
      if !spec.rExt && !spec.xExt && spec.map == 1 && !spec.w && spec.pp == 1 &&
         !spec.zeroing && (modrm >>> 6) == 3 then
        match fin16OfExtLow3 (decide (spec.vvvv.toNat ≥ 8)) (spec.vvvv &&& 7),
              fin16OfExtLow3 spec.bExt (modrm &&& 7) with
        | some src1, some src2 =>
          let dst := fin8OfLow3 ((modrm >>> 3) &&& 7)
          let mask : Option LapOpmask :=
            if spec.maskReg == 0 then none else some (fin8OfLow3 spec.maskReg)
          some (.vpcmpeqbZmm dst src1 src2 mask)
        | _, _ => none
      else none
    | _ => none

/-- Independent whole-instruction fail-closed decoder for all 30 `LapX86ExtInst` constructors. -/
def decodeLapX86Ext : List UInt8 → Option LapX86ExtInst
  | [0xe8, b0, b1, b2, b3] => some (.callRel32 (leBytesToU32 b0 b1 b2 b3))
  | [0xeb, r8] => some (.jmpRel8 r8.toBitVec)
  | [0xcc] => some .int3
  | 0x66 :: 0x89 :: tail => decodeMemStoreTail false false false false .u16 tail
  | 0x66 :: 0xc1 :: modrm :: 0x08 :: [] =>
    if (modrm &&& 0xf8) == 0xc0 then
      match Gpr.ofExtLow3 false (modrm &&& 7) with
      | some r => some (.bswap16Reg r)
      | none => none
    else none
  | 0x66 :: 0x41 :: 0xc1 :: modrm :: 0x08 :: [] =>
    if (modrm &&& 0xf8) == 0xc0 then
      match Gpr.ofExtLow3 true (modrm &&& 7) with
      | some r => some (.bswap16Reg r)
      | none => none
    else none
  | 0x66 :: rex :: 0x89 :: tail =>
    if (rex &&& 0xf8) == 0x40 then
      decodeMemStoreTail true ((rex &&& 4) != 0) ((rex &&& 2) != 0) ((rex &&& 1) != 0) .u16 tail
    else none
  | 0x0f :: 0xb6 :: tail => decodeMemLoadTail false false false false .u8 tail
  | 0x0f :: 0xb7 :: tail => decodeMemLoadTail false false false false .u16 tail
  | [0x0f, op2] =>
    if (op2 &&& 0xf8) == 0xc8 then
      match Gpr.ofExtLow3 false (op2 &&& 7) with
      | some r => some (.bswap32Reg r)
      | none => none
    else none
  | 0x8b :: tail => decodeMemLoadTail false false false false .u32 tail
  | 0x88 :: tail => decodeMemStoreTail false false false false .u8 tail
  | 0x89 :: tail => decodeMemStoreTail false false false false .u32 tail
  | 0xc5 :: rest => decodeLapVex (0xc5 :: rest)
  | 0xc4 :: rest => decodeLapVex (0xc4 :: rest)
  | 0x62 :: rest => decodeLapEvex (0x62 :: rest)
  | b :: rest =>
    if (b &&& 0xf8) == 0x40 then decodeLapRexLow b rest
    else if (b &&& 0xf8) == 0x48 then decodeLapRexW b rest
    else match ccOfJccRel8Op? b, rest with
      | some cc, [r8] => some (.jccRel8 cc r8.toBitVec)
      | _, _ => none
  | [] => none

/-! ### Factored Per-Constructor Roundtrip Lemmas for `LapX86ExtInst` -/

private theorem rexByte_low_extract (r x b : Bool) :
    (rexByte false r x b &&& 0xf8) = 0x40 ∧
    ((rexByte false r x b &&& 4) != 0) = r ∧
    ((rexByte false r x b &&& 2) != 0) = x ∧
    ((rexByte false r x b &&& 1) != 0) = b := by
  cases r <;> cases x <;> cases b <;> decide

private theorem rexByte_w_extract (r x b : Bool) :
    (rexByte true r x b &&& 0xf8) = 0x48 ∧
    ((rexByte true r x b &&& 4) != 0) = r ∧
    ((rexByte true r x b &&& 2) != 0) = x ∧
    ((rexByte true r x b &&& 1) != 0) = b := by
  cases r <;> cases x <;> cases b <;> decide

private theorem modrm_fields_extract (m a b : UInt8) (hm : m.toNat < 4)
    (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((m <<< 6) ||| (a <<< 3) ||| b) >>> 6) = m ∧
    ((((m <<< 6) ||| (a <<< 3) ||| b) >>> 3) &&& 7) = a ∧
    (((m <<< 6) ||| (a <<< 3) ||| b) &&& 7) = b := by
  rcases u8_lt4_cases m hm with rfl | rfl | rfl | rfl <;>
  rcases u8_lt8_cases a ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases u8_lt8_cases b hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

private theorem modrm_0_extract (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((a <<< 3) ||| b) >>> 6) = 0 ∧
    ((((a <<< 3) ||| b) >>> 3) &&& 7) = a ∧
    (((a <<< 3) ||| b) &&& 7) = b := by
  have h := modrm_fields_extract 0 a b (by decide) ha hb
  simpa using h

private theorem modrm_1_extract (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    ((((0x40 : UInt8) ||| (a <<< 3) ||| b)) >>> 6) = 1 ∧
    (((((0x40 : UInt8) ||| (a <<< 3) ||| b)) >>> 3) &&& 7) = a ∧
    ((((0x40 : UInt8) ||| (a <<< 3) ||| b)) &&& 7) = b := by
  have h := modrm_fields_extract 1 a b (by decide) ha hb
  have h1 : ((1 : UInt8) <<< 6) = 0x40 := rfl
  rwa [h1] at h

private theorem modrm_2_extract (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    ((((0x80 : UInt8) ||| (a <<< 3) ||| b)) >>> 6) = 2 ∧
    (((((0x80 : UInt8) ||| (a <<< 3) ||| b)) >>> 3) &&& 7) = a ∧
    ((((0x80 : UInt8) ||| (a <<< 3) ||| b)) &&& 7) = b := by
  have h := modrm_fields_extract 2 a b (by decide) ha hb
  have h2 : ((2 : UInt8) <<< 6) = 0x80 := rfl
  rwa [h2] at h

private theorem modrm_3_extract (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    ((((0xc0 : UInt8) ||| (a <<< 3) ||| b)) >>> 6) = 3 ∧
    (((((0xc0 : UInt8) ||| (a <<< 3) ||| b)) >>> 3) &&& 7) = a ∧
    ((((0xc0 : UInt8) ||| (a <<< 3) ||| b)) &&& 7) = b := by
  have h := modrm_fields_extract 3 a b (by decide) ha hb
  have h3 : ((3 : UInt8) <<< 6) = 0xc0 := rfl
  rwa [h3] at h

private theorem gpr_low3_lt8 (r : Gpr) : r.low3.toNat < 8 := by cases r <;> decide

private theorem u8_and7_eq_of_lt8 {x : UInt8} (hx : x.toNat < 8) : (x &&& 7) = x := by
  rcases u8_lt8_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem decodeDispTailExact_encode (regLow3 : UInt8) (hr : regLow3.toNat < 8)
    (base : Gpr) (disp : LapDispKind)
    (hbp : base ≠ .rbp) (hzero : ¬(disp = .zero ∧ base.low3 = 5)) :
    decodeDispTailExact base.isExt (encodeDispTail regLow3 base disp) = some (regLow3, base, disp) := by
  have hr7 : regLow3 &&& 7 = regLow3 := u8_and7_eq_of_lt8 hr
  have hbpF : (base == .rbp) = false := beq_false_of_ne hbp
  cases disp with
  | zero =>
    have h5ne : base.low3 ≠ 5 := fun h => hzero ⟨rfl, h⟩
    have h5F : (base.low3 == 5) = false := beq_false_of_ne h5ne
    obtain ⟨hm, hreg, hrm⟩ := modrm_0_extract regLow3 base.low3 hr (gpr_low3_lt8 base)
    unfold encodeDispTail
    by_cases h4 : base.low3 == 4
    · simp only [hr7, h4, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeDispTailExact
      simp only [hm, hreg, hrm, h4, hbpF, h5F, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hr7, h4, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      unfold decodeDispTailExact
      simp only [hm, hreg, hrm, h4, hbpF, h5F, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
  | disp8 d =>
    obtain ⟨hm, hreg, hrm⟩ := modrm_1_extract regLow3 base.low3 hr (gpr_low3_lt8 base)
    unfold encodeDispTail
    by_cases h4 : base.low3 == 4
    · simp only [hr7, h4, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeDispTailExact
      simp only [hm, hreg, hrm, h4, hbpF, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hr7, h4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeDispTailExact
      simp only [hm, hreg, hrm, h4, hbpF, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  | disp32 d =>
    obtain ⟨hm, hreg, hrm⟩ := modrm_2_extract regLow3 base.low3 hr (gpr_low3_lt8 base)
    unfold encodeDispTail u32ToLeBytes
    by_cases h4 : base.low3 == 4
    · simp only [hr7, h4, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeDispTailExact
      simp only [hm, hreg, hrm, h4, hbpF, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        leBytesToU32_u32ToLeBytes, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hr7, h4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeDispTailExact
      simp only [hm, hreg, hrm, h4, hbpF, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        leBytesToU32_u32ToLeBytes, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem decodeSibTailExact_encodeDispTail_none (regLow3 : UInt8) (hr : regLow3.toNat < 8)
    (base : Gpr) (disp : LapDispKind) :
    decodeSibTailExact false base.isExt (encodeDispTail regLow3 base disp) = none := by
  have hr7 : regLow3 &&& 7 = regLow3 := u8_and7_eq_of_lt8 hr
  have h36i : ((0x24 : UInt8) >>> 3) &&& 7 = 4 := rfl
  have h36b : (0x24 : UInt8) &&& 7 = 4 := rfl
  cases disp with
  | zero =>
    obtain ⟨hm, hreg, hrm⟩ := modrm_0_extract regLow3 base.low3 hr (gpr_low3_lt8 base)
    unfold encodeDispTail
    by_cases h4 : base.low3 == 4
    · simp only [hr7, h4, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeSibTailExact
      have hne45 : ((4 : UInt8) != 5) = true := rfl
      have hidxRsp : Gpr.ofExtLow3 false 4 = some .rsp := rfl
      cases base.isExt
      · simp only [hm, hrm, h4, h36i, h36b, hne45, hidxRsp,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
      · have hbR12 : Gpr.ofExtLow3 true 4 = some .r12 := rfl
        simp only [hm, hrm, h4, h36i, h36b, hne45, hidxRsp, hbR12,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    · simp only [hr7, h4, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rfl
  | disp8 d =>
    obtain ⟨hm, hreg, hrm⟩ := modrm_1_extract regLow3 base.low3 hr (gpr_low3_lt8 base)
    unfold encodeDispTail
    by_cases h4 : base.low3 == 4
    · simp only [hr7, h4, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeSibTailExact
      by_cases hd0 : UInt8.ofBitVec d = 0x00
      · rw [hd0]
        simp only [hm, hrm, h4, h36b, beq_self_eq_true, Bool.and_self,
          show ((4 : UInt8) == 5) = false by rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · simp [hd0]
    · simp only [hr7, h4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeSibTailExact
      simp [hm]
  | disp32 d =>
    unfold encodeDispTail u32ToLeBytes
    by_cases h4 : base.low3 == 4
    · simp only [hr7, h4, ↓reduceIte, List.cons_append, List.nil_append]; simp [decodeSibTailExact]
    · simp only [hr7, h4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; simp [decodeSibTailExact]

private theorem decodeSibTailExact_encode (regLow3 : UInt8) (hr : regLow3.toNat < 8)
    (base idx : Gpr) (hidx : idx ≠ .rsp) :
    decodeSibTailExact idx.isExt base.isExt (encodeSibTail regLow3 base idx) = some (regLow3, base, idx) := by
  have hr7 : regLow3 &&& 7 = regLow3 := u8_and7_eq_of_lt8 hr
  have hmod0 : (((0x04 : UInt8) ||| (regLow3 <<< 3)) >>> 6) = 0 ∧
      ((((0x04 : UInt8) ||| (regLow3 <<< 3)) >>> 3) &&& 7) = regLow3 ∧
      (((0x04 : UInt8) ||| (regLow3 <<< 3)) &&& 7) = 4 := by
    rcases u8_lt8_cases regLow3 hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmod1 : (((0x44 : UInt8) ||| (regLow3 <<< 3)) >>> 6) = 1 ∧
      ((((0x44 : UInt8) ||| (regLow3 <<< 3)) >>> 3) &&& 7) = regLow3 ∧
      (((0x44 : UInt8) ||| (regLow3 <<< 3)) &&& 7) = 4 := by
    rcases u8_lt8_cases regLow3 hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨_, hsibi, hsibb⟩ := modrm_0_extract idx.low3 base.low3 (gpr_low3_lt8 idx) (gpr_low3_lt8 base)
  unfold encodeSibTail
  by_cases h5 : base.low3 == 5
  · simp only [hr7, h5, ↓reduceIte]
    unfold decodeSibTailExact
    simp only [hmod1.1, hmod1.2.1, hmod1.2.2, hsibi, hsibb, h5,
      X86_64RegAllocSem.Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hidx, not_false_eq_true, ↓reduceIte]
    rfl
  · simp only [hr7, h5, Bool.false_eq_true, ↓reduceIte]
    unfold decodeSibTailExact
    have h5ne : base.low3 ≠ 5 := fun h => h5 (beq_iff_eq.mpr h)
    have h5b : (base.low3 != 5) = true := by simp [bne_iff_ne, h5ne]
    simp only [hmod0.1, hmod0.2.1, hmod0.2.2, hsibi, hsibb, h5b,
      X86_64RegAllocSem.Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hidx,
      not_false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]

private theorem decodeVex_encodeVex (spec : LapVexSpec) (rest : List UInt8)
    (hmap : spec.map.toNat < 32) (hvvvv : spec.vvvv.toNat < 16) (hpp : spec.pp.toNat < 4) :
    decodeVex (encodeVex spec ++ rest) = some (spec, rest) := by
  have hb2 : ∀ (w l : Bool) (v p : UInt8), v.toNat < 16 → p.toNat < 4 →
      let b2Low : UInt8 := (((0x0f : UInt8) - (v &&& 0x0f)) <<< 3) ||| (if l then (0x04 : UInt8) else 0x00) ||| (p &&& 0x03)
      let b2 : UInt8 := (if w then (0x80 : UInt8) else 0x00) ||| b2Low
      ((b2 &&& 0x80) != 0) = w ∧
      ((0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)) = v ∧
      ((b2 &&& 0x04) != 0) = l ∧
      (b2 &&& 0x03) = p := by
    intro w l v p hv hp
    cases w <;> cases l <;>
    rcases u8_lt4_cases p hp with rfl | rfl | rfl | rfl <;>
    rcases u8_lt16_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hb1 : ∀ (r x b : Bool) (m : UInt8), m.toNat < 32 →
      let b1 : UInt8 :=
        (if r then (0x00 : UInt8) else 0x80) ||| (if x then (0x00 : UInt8) else 0x40) |||
        (if b then (0x00 : UInt8) else 0x20) ||| (m &&& 0x1f)
      ((b1 &&& 0x80) == 0) = r ∧ ((b1 &&& 0x40) == 0) = x ∧
      ((b1 &&& 0x20) == 0) = b ∧ (b1 &&& 0x1f) = m := by
    intro r x b m hm
    have hm_bit : ∀ i : Nat, 5 ≤ i → (h8 : i < 8) → m.toBitVec[i]'h8 = false := by
      intro i h5 h8
      rw [BitVec.getElem_eq_testBit_toNat, UInt8.toNat_toBitVec]
      exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h5
        omega)
    have hhi_eq : ∀ (hi : UInt8), (hi &&& 0x1f) = 0 →
        ((hi ||| (m &&& 0x1f)) &&& 0x80) = (hi &&& 0x80) ∧
        ((hi ||| (m &&& 0x1f)) &&& 0x40) = (hi &&& 0x40) ∧
        ((hi ||| (m &&& 0x1f)) &&& 0x20) = (hi &&& 0x20) ∧
        ((hi ||| (m &&& 0x1f)) &&& 0x1f) = m := by
      intro hi hhi0
      have hhi_lo : ∀ i : Nat, (hi5 : i < 5) → hi.toBitVec[i]'(by omega) = false := by
        intro i hi5
        have h1 : (hi &&& 0x1f).toBitVec[i]'(by omega) = false := by rw [hhi0]; simp
        have hmask : (0x1f : UInt8).toBitVec[i]'(by omega) = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
        simp only [UInt8.toBitVec_and, BitVec.getElem_and, hmask, Bool.and_true] at h1
        exact h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply UInt8.eq_of_toBitVec_eq; ext i h8
        simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
        by_cases h5 : i < 5
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
        · simp [hm_bit i (by omega) h8]
      · apply UInt8.eq_of_toBitVec_eq; ext i h8
        simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
        by_cases h5 : i < 5
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
        · simp [hm_bit i (by omega) h8]
      · apply UInt8.eq_of_toBitVec_eq; ext i h8
        simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
        by_cases h5 : i < 5
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
        · simp [hm_bit i (by omega) h8]
      · apply UInt8.eq_of_toBitVec_eq; ext i h8
        simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
        by_cases h5 : i < 5
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hhi_lo _ h5]
        · have : i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases this with rfl | rfl | rfl <;> simp [hm_bit _ (by omega) h8]
    let hi : UInt8 :=
      (if r then (0x00 : UInt8) else 0x80) ||| (if x then (0x00 : UInt8) else 0x40) |||
      (if b then (0x00 : UInt8) else 0x20)
    have hhi0 : (hi &&& 0x1f) = 0 := by cases r <;> cases x <;> cases b <;> decide
    have h := hhi_eq hi hhi0
    change ((hi ||| (m &&& 0x1f)) &&& 0x80 == 0) = r ∧
           ((hi ||| (m &&& 0x1f)) &&& 0x40 == 0) = x ∧
           ((hi ||| (m &&& 0x1f)) &&& 0x20 == 0) = b ∧
           ((hi ||| (m &&& 0x1f)) &&& 0x1f) = m
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
    cases r <;> cases x <;> cases b <;> exact ⟨by decide, by decide, by decide, rfl⟩
  cases spec with
  | mk rExt xExt bExt map w vvvv l pp =>
    unfold encodeVex
    by_cases hv2 : (!xExt && !bExt && map == 1 && !w) = true
    · simp only [hv2, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeVex
      have hcond : xExt = false ∧ bExt = false ∧ map = 1 ∧ w = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv2
        exact ⟨hv2.1.1.1, hv2.1.1.2, hv2.1.2, hv2.2⟩
      rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
      have h2 := hb2 (!rExt) l vvvv pp hvvvv hpp
      obtain ⟨h2r, h2v, h2l, h2p⟩ := h2
      have h2r' : ((((if rExt then (0 : UInt8) else 0x80) |||
          ((((0x0f : UInt8) - (vvvv &&& 0x0f)) <<< 3) ||| (if l then (0x04 : UInt8) else 0x00) ||| (pp &&& 0x03))) &&& 0x80) == 0) = rExt := by
        cases rExt <;> simpa using h2r
      have h2v' : (0x0f : UInt8) - (((((if rExt then (0 : UInt8) else 0x80) |||
          ((((0x0f : UInt8) - (vvvv &&& 0x0f)) <<< 3) ||| (if l then (0x04 : UInt8) else 0x00) ||| (pp &&& 0x03))) >>> 3) &&& 0x0f)) = vvvv := by
        cases rExt <;> simpa using h2v
      have h2l' : ((((if rExt then (0 : UInt8) else 0x80) |||
          ((((0x0f : UInt8) - (vvvv &&& 0x0f)) <<< 3) ||| (if l then (0x04 : UInt8) else 0x00) ||| (pp &&& 0x03))) &&& 0x04) != 0) = l := by
        cases rExt <;> simpa using h2l
      have h2p' : ((((if rExt then (0 : UInt8) else 0x80) |||
          ((((0x0f : UInt8) - (vvvv &&& 0x0f)) <<< 3) ||| (if l then (0x04 : UInt8) else 0x00) ||| (pp &&& 0x03))) &&& 0x03)) = pp := by
        cases rExt <;> simpa using h2p
      simp only [h2r', h2v', h2l', h2p']
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      unfold decodeVex
      obtain ⟨h1r, h1x, h1b, h1m⟩ := hb1 rExt xExt bExt map hmap
      obtain ⟨h2w, h2v, h2l, h2p⟩ := hb2 w l vvvv pp hvvvv hpp
      simp only [h1r, h1x, h1b, h1m, h2w, h2v, h2l, h2p, hv2, Bool.false_eq_true, ↓reduceIte]

private theorem decodeEvex512_encodeEvex512 (spec : LapEvex512Spec) (rest : List UInt8)
    (hmap : spec.map.toNat < 4) (hvvvv : spec.vvvv.toNat < 16)
    (hpp : spec.pp.toNat < 4) (hmask : spec.maskReg.toNat < 8)
    (hz : ¬(spec.zeroing = true ∧ spec.maskReg = 0)) :
    decodeEvex512 (encodeEvex512 spec ++ rest) = some (spec, rest) := by
  have hp0 : ∀ (r x b : Bool) (m : UInt8), m.toNat < 4 →
      let p0 : UInt8 :=
        (if r then (0x00 : UInt8) else 0x80) ||| (if x then (0x00 : UInt8) else 0x40) |||
        (if b then (0x00 : UInt8) else 0x20) ||| 0x10 ||| (m &&& 0x03)
      (p0 &&& 0x1c) = 0x10 ∧ ((p0 &&& 0x80) == 0) = r ∧ ((p0 &&& 0x40) == 0) = x ∧
      ((p0 &&& 0x20) == 0) = b ∧ (p0 &&& 0x03) = m := by
    intro r x b m hm
    cases r <;> cases x <;> cases b <;>
    rcases u8_lt4_cases m hm with rfl | rfl | rfl | rfl <;> decide
  have hp1 : ∀ (w : Bool) (v p : UInt8), v.toNat < 16 → p.toNat < 4 →
      let p1 : UInt8 := (if w then (0x80 : UInt8) else 0x00) ||| (((0x0f : UInt8) - (v &&& 0x0f)) <<< 3) ||| 0x04 ||| (p &&& 0x03)
      (p1 &&& 0x04) = 0x04 ∧ ((p1 &&& 0x80) != 0) = w ∧
      ((0x0f : UInt8) - ((p1 >>> 3) &&& 0x0f)) = v ∧ (p1 &&& 0x03) = p := by
    intro w v p hv hp
    cases w <;>
    rcases u8_lt4_cases p hp with rfl | rfl | rfl | rfl <;>
    rcases u8_lt16_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp2 : ∀ (z : Bool) (k : UInt8), k.toNat < 8 →
      let p2 : UInt8 := (if z then (0x80 : UInt8) else 0x00) ||| 0x48 ||| (k &&& 0x07)
      (p2 &&& 0x78) = 0x48 ∧ ((p2 &&& 0x80) != 0) = z ∧ (p2 &&& 0x07) = k := by
    intro z k hk
    cases z <;> rcases u8_lt8_cases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  cases spec with
  | mk rExt xExt bExt map w vvvv pp zeroing maskReg =>
    obtain ⟨h0c, h0r, h0x, h0b, h0m⟩ := hp0 rExt xExt bExt map hmap
    obtain ⟨h1c, h1w, h1v, h1p⟩ := hp1 w vvvv pp hvvvv hpp
    obtain ⟨h2c, h2z, h2k⟩ := hp2 zeroing maskReg hmask
    have hzF : (zeroing && (maskReg == 0)) = false := by
      cases zeroing
      · rfl
      · simp only [Bool.true_and, beq_eq_false_iff_ne]
        exact fun h => hz ⟨rfl, h⟩
    unfold encodeEvex512 decodeEvex512
    simp only [List.cons_append, List.nil_append, h0c, h0r, h0x, h0b, h0m,
      h1c, h1w, h1v, h1p, h2c, h2z, h2k, hzF, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem fin16_vvvv_roundtrip (r : Fin 16) :
    fin16OfExtLow3 (decide ((UInt8.ofNat r.val).toNat ≥ 8)) (UInt8.ofNat r.val &&& 7) = some r := by
  have hr := r.isLt
  have h1 : (UInt8.ofNat r.val).toNat = r.val := u8_ofNat_toNat_lt r.val (by omega)
  have h2 : UInt8.ofNat r.val &&& 7 = fin16Low3 r := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    unfold fin16Low3
    have hlt : (r.val &&& 7) < 256 := by
      rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; have := Nat.mod_lt r.val (show 0 < 8 by decide); omega
    simp only [UInt8.toBitVec_and, BitVec.toNat_and, UInt8.toNat_toBitVec, h1,
      u8_ofNat_toNat_lt _ hlt]
    rfl
  rw [h1, h2]
  exact fin16OfExtLow3_eq r

private theorem fin16_vvvv_roundtrip_mod (r : Fin 16) :
    fin16OfExtLow3 (decide (8 ≤ r.val % 256)) (UInt8.ofNat r.val &&& 7) = some r := by
  have h := fin16_vvvv_roundtrip r
  have hmod : (UInt8.ofNat r.val).toNat = r.val % 256 := rfl
  simpa [hmod] using h

private theorem decodeLapX86Ext_callRel32 (rel32 : BitVec 32) :
    decodeLapX86Ext (encodeLapX86Ext (.callRel32 rel32)) = some (.callRel32 rel32) := by
  simp [encodeLapX86Ext, u32ToLeBytes, decodeLapX86Ext, leBytesToU32_u32ToLeBytes]

private theorem decodeLapX86Ext_jccRel8 (cc : CondCode) (rel8 : BitVec 8) :
    decodeLapX86Ext (encodeLapX86Ext (.jccRel8 cc rel8)) = some (.jccRel8 cc rel8) := by
  cases cc <;> rfl

private theorem decodeLapX86Ext_jmpRel8 (rel8 : BitVec 8) :
    decodeLapX86Ext (encodeLapX86Ext (.jmpRel8 rel8)) = some (.jmpRel8 rel8) := by
  simp [encodeLapX86Ext, decodeLapX86Ext]

private theorem decodeLapX86Ext_int3 :
    decodeLapX86Ext (encodeLapX86Ext .int3) = some .int3 := rfl

private theorem decodeLapX86Ext_bswap16Reg (r : Gpr) :
    decodeLapX86Ext (encodeLapX86Ext (.bswap16Reg r)) = some (.bswap16Reg r) := by
  cases r <;> rfl

private theorem decodeLapX86Ext_bswap32Reg (r : Gpr) :
    decodeLapX86Ext (encodeLapX86Ext (.bswap32Reg r)) = some (.bswap32Reg r) := by
  cases r <;> rfl

private theorem decodeLapX86Ext_bswap64Reg (r : Gpr) :
    decodeLapX86Ext (encodeLapX86Ext (.bswap64Reg r)) = some (.bswap64Reg r) := by
  cases r <;> rfl

private theorem decodeLapX86Ext_loadSpillNeg128 (dst : Gpr) :
    decodeLapX86Ext (encodeLapX86Ext (.loadSpillNeg128 dst)) = some (.loadSpillNeg128 dst) := by
  cases dst <;> rfl

private theorem decodeLapX86Ext_storeSpillNeg128 (src : Gpr) :
    decodeLapX86Ext (encodeLapX86Ext (.storeSpillNeg128 src)) = some (.storeSpillNeg128 src) := by
  cases src <;> rfl

private theorem decodeLapX86Ext_rexW_dispatch (r x b : Bool) (rest : List UInt8) :
    decodeLapX86Ext (rexByte true r x b :: rest) = decodeLapRexW (rexByte true r x b) rest := by
  cases r <;> cases x <;> cases b <;> rfl

private theorem decodeLapX86Ext_loadSpill32 (dst : Gpr) (disp32 : UInt32)
    (h1 : 129 ≤ disp32.toNat) (h2 : disp32.toNat ≤ 0x7fffffff) :
    decodeLapX86Ext (encodeLapX86Ext (.loadSpill32 dst disp32)) = some (.loadSpill32 dst disp32) := by
  have hnn := neg_neg_u32 disp32
  obtain ⟨_, hr, hx, hb⟩ := rexByte_w_extract dst.isExt false false
  have hm : (((0x85 : UInt8) ||| (dst.low3 <<< 3)) >>> 6) = 2 ∧
      ((((0x85 : UInt8) ||| (dst.low3 <<< 3)) >>> 3) &&& 7) = dst.low3 ∧
      (((0x85 : UInt8) ||| (dst.low3 <<< 3)) &&& 7) = 5 := by
    cases dst <;> decide
  unfold encodeLapX86Ext u32ToLeBytes; simp only [List.cons_append, List.nil_append]
  rw [decodeLapX86Ext_rexW_dispatch]; unfold decodeLapRexW
  simp only [hr, hx, hb, hm.1, hm.2.1, hm.2.2, leBytesToU32_u32ToLeBytes,
    UInt32.ofBitVec_toBitVec, hnn, decide_eq_true h1, decide_eq_true h2,
    X86_64RegAllocSem.Gpr.ofExtLow3_eq, Bool.not_false, Bool.and_self,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem decodeLapX86Ext_storeSpill32 (disp32 : UInt32) (src : Gpr)
    (h1 : 129 ≤ disp32.toNat) (h2 : disp32.toNat ≤ 0x7fffffff) :
    decodeLapX86Ext (encodeLapX86Ext (.storeSpill32 disp32 src)) = some (.storeSpill32 disp32 src) := by
  have hnn := neg_neg_u32 disp32
  obtain ⟨_, hr, hx, hb⟩ := rexByte_w_extract src.isExt false false
  have hm : (((0x85 : UInt8) ||| (src.low3 <<< 3)) >>> 6) = 2 ∧
      ((((0x85 : UInt8) ||| (src.low3 <<< 3)) >>> 3) &&& 7) = src.low3 ∧
      (((0x85 : UInt8) ||| (src.low3 <<< 3)) &&& 7) = 5 := by
    cases src <;> decide
  unfold encodeLapX86Ext u32ToLeBytes; simp only [List.cons_append, List.nil_append]
  rw [decodeLapX86Ext_rexW_dispatch]; unfold decodeLapRexW
  simp only [hr, hx, hb, hm.1, hm.2.1, hm.2.2, leBytesToU32_u32ToLeBytes,
    UInt32.ofBitVec_toBitVec, hnn, decide_eq_true h1, decide_eq_true h2,
    X86_64RegAllocSem.Gpr.ofExtLow3_eq, Bool.not_false, Bool.and_self,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem decodeLapX86Ext_shiftOne (op : ShiftOp) (dst : Gpr) :
    decodeLapX86Ext (encodeLapX86Ext (.shiftOne op dst)) = some (.shiftOne op dst) := by
  cases op <;> cases dst <;> rfl

private theorem decodeLapX86Ext_loadMemDisp (w : LapMemWidth) (dst base : Gpr)
    (disp : LapDispKind) (hbp : base ≠ .rbp) (hzero : ¬(disp = .zero ∧ base.low3 = 5)) :
    decodeLapX86Ext (encodeLapX86Ext (.loadMemDisp w dst base disp)) =
    some (.loadMemDisp w dst base disp) := by
  have hdt := decodeDispTailExact_encode dst.low3 (gpr_low3_lt8 dst) base disp hbp hzero
  have hsib := decodeSibTailExact_encodeDispTail_none dst.low3 (gpr_low3_lt8 dst) base disp
  have hnonempty : encodeDispTail dst.low3 base disp ≠ [] := by
    cases disp <;> simp [encodeDispTail]
  cases w with
  | u8 =>
    unfold encodeLapX86Ext optRexLow
    by_cases hrex : (dst.isExt || false || base.isExt || false) = true
    · obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract dst.isExt false base.isExt
      have hrb : (dst.isExt || base.isExt) = true := by simpa using hrex
      simp only [hrex, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : decodeLapX86Ext (rexByte false dst.isExt false base.isExt :: 0x0f :: 0xb6 :: encodeDispTail dst.low3 base disp) =
          decodeLapRexLow (rexByte false dst.isExt false base.isExt) (0x0f :: 0xb6 :: encodeDispTail dst.low3 base disp) := by
        cases dst.isExt <;> cases base.isExt <;> rfl
      rw [h1]; unfold decodeLapRexLow decodeMemLoadTail
      simp only [hr, hx, hb, hsib, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hrb,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    · have hdF : dst.isExt = false := by cases h1 : dst.isExt <;> simp_all
      have hbF : base.isExt = false := by cases h2 : base.isExt <;> simp_all
      have hdst : Gpr.ofExtLow3 false dst.low3 = some dst := by rw [← hdF]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
      simp only [hrex, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold decodeLapX86Ext decodeMemLoadTail
      rw [hbF] at hsib hdt
      simp only [hsib, hdt, hdst, hdF, hbF, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  | u16 =>
    unfold encodeLapX86Ext optRexLow
    by_cases hrex : (dst.isExt || false || base.isExt || false) = true
    · obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract dst.isExt false base.isExt
      have hrb : (dst.isExt || base.isExt) = true := by simpa using hrex
      simp only [hrex, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : decodeLapX86Ext (rexByte false dst.isExt false base.isExt :: 0x0f :: 0xb7 :: encodeDispTail dst.low3 base disp) =
          decodeLapRexLow (rexByte false dst.isExt false base.isExt) (0x0f :: 0xb7 :: encodeDispTail dst.low3 base disp) := by
        cases dst.isExt <;> cases base.isExt <;> rfl
      rw [h1]; unfold decodeLapRexLow decodeMemLoadTail
      simp only [hr, hx, hb, hsib, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hrb,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    · have hdF : dst.isExt = false := by cases h1 : dst.isExt <;> simp_all
      have hbF : base.isExt = false := by cases h2 : base.isExt <;> simp_all
      have hdst : Gpr.ofExtLow3 false dst.low3 = some dst := by rw [← hdF]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
      simp only [hrex, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold decodeLapX86Ext decodeMemLoadTail
      rw [hbF] at hsib hdt
      simp only [hsib, hdt, hdst, hdF, hbF, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  | u32 =>
    unfold encodeLapX86Ext optRexLow
    by_cases hrex : (dst.isExt || false || base.isExt || false) = true
    · obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract dst.isExt false base.isExt
      have hrb : (dst.isExt || base.isExt) = true := by simpa using hrex
      simp only [hrex, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : decodeLapX86Ext (rexByte false dst.isExt false base.isExt :: 0x8b :: encodeDispTail dst.low3 base disp) =
          decodeLapRexLow (rexByte false dst.isExt false base.isExt) (0x8b :: encodeDispTail dst.low3 base disp) := by
        cases dst.isExt <;> cases base.isExt <;> rfl
      rw [h1]; unfold decodeLapRexLow decodeMemLoadTail
      simp only [hr, hx, hb, hsib, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hrb,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    · have hdF : dst.isExt = false := by cases h1 : dst.isExt <;> simp_all
      have hbF : base.isExt = false := by cases h2 : base.isExt <;> simp_all
      have hdst : Gpr.ofExtLow3 false dst.low3 = some dst := by rw [← hdF]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
      simp only [hrex, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold decodeLapX86Ext decodeMemLoadTail
      rw [hbF] at hsib hdt
      simp only [hsib, hdt, hdst, hdF, hbF, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  | u64 =>
    obtain ⟨_, hr, hx, hb⟩ := rexByte_w_extract dst.isExt false base.isExt
    unfold encodeLapX86Ext; simp only [List.cons_append, List.nil_append]
    have h1 : decodeLapX86Ext (rexByte true dst.isExt false base.isExt :: 0x8b :: encodeDispTail dst.low3 base disp) =
        decodeLapRexW (rexByte true dst.isExt false base.isExt) (0x8b :: encodeDispTail dst.low3 base disp) := by
      cases dst.isExt <;> cases base.isExt <;> rfl
    rw [h1]; unfold decodeLapRexW
    simp only [hr, hx, hb, Bool.false_eq_true, ↓reduceIte]
    have hnotSpill : ∀ (m : UInt8), (base.isExt = false → (m &&& 7) = base.low3 →
        ¬((!base.isExt) = true ∧ (m &&& 7) == 5)) := by
      intro m hb0 hm ⟨_, h5⟩
      have hlow5 : base.low3 = 5 := by rw [← hm]; exact beq_iff_eq.mp h5
      cases base <;> first | exact hbp rfl | (revert hb0 hlow5; decide)
    cases htail : encodeDispTail dst.low3 base disp with
    | nil => exact absurd htail hnonempty
    | cons m tl =>
      have hm7 : (m &&& 7) = base.low3 := by
        have hr7 := u8_and7_eq_of_lt8 (gpr_low3_lt8 dst)
        cases disp with
        | zero =>
          obtain ⟨_, _, hrm⟩ := modrm_0_extract dst.low3 base.low3 (gpr_low3_lt8 dst) (gpr_low3_lt8 base)
          unfold encodeDispTail at htail; simp only [hr7] at htail
          split at htail <;> (simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; rw [← htail.1]; exact hrm)
        | disp8 d =>
          obtain ⟨_, _, hrm⟩ := modrm_1_extract dst.low3 base.low3 (gpr_low3_lt8 dst) (gpr_low3_lt8 base)
          unfold encodeDispTail at htail; simp only [hr7] at htail
          split at htail <;> (simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; rw [← htail.1]; exact hrm)
        | disp32 d =>
          obtain ⟨_, _, hrm⟩ := modrm_2_extract dst.low3 base.low3 (gpr_low3_lt8 dst) (gpr_low3_lt8 base)
          unfold encodeDispTail at htail; simp only [hr7] at htail
          split at htail <;> (simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; rw [← htail.1]; exact hrm)
      rw [htail] at hdt
      cases tl with
      | nil => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
      | cons b1 tl2 =>
        cases tl2 with
        | nil =>
          by_cases h80 : b1 = 0x80
          · subst h80
            have hcond : ((!base.isExt) && ((m >>> 6) == 1) && ((m &&& 7) == 5)) = false := by
              cases hb0 : base.isExt
              · have hne5 : ¬((m &&& 7) == 5) := fun h5 => hnotSpill m hb0 hm7 ⟨by simp [hb0], h5⟩
                simp [hne5]
              · simp
            simp [hcond, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
          · simp [h80, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
        | cons b2 tl3 =>
          cases tl3 with
          | nil => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
          | cons b3 tl4 =>
            cases tl4 with
            | nil => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
            | cons b4 tl5 =>
              cases tl5 with
              | nil =>
                have hcond : ((!base.isExt) && ((m >>> 6) == 2) && ((m &&& 7) == 5)) = false := by
                  cases hb0 : base.isExt
                  · have hne5 : ¬((m &&& 7) == 5) := fun h5 => hnotSpill m hb0 hm7 ⟨by simp [hb0], h5⟩
                    simp [hne5]
                  · simp
                simp [hcond, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
              | cons b5 tl6 => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]

private theorem decodeLapX86Ext_storeMemDisp (w : LapMemWidth) (base : Gpr)
    (disp : LapDispKind) (src : Gpr) (hbp : base ≠ .rbp) (hzero : ¬(disp = .zero ∧ base.low3 = 5)) :
    decodeLapX86Ext (encodeLapX86Ext (.storeMemDisp w base disp src)) =
    some (.storeMemDisp w base disp src) := by
  have hdt := decodeDispTailExact_encode src.low3 (gpr_low3_lt8 src) base disp hbp hzero
  have hsib := decodeSibTailExact_encodeDispTail_none src.low3 (gpr_low3_lt8 src) base disp
  have hnonempty : encodeDispTail src.low3 base disp ≠ [] := by
    cases disp <;> simp [encodeDispTail]
  cases w with
  | u8 =>
    unfold encodeLapX86Ext optRexLow
    by_cases hrex : (src.isExt || false || base.isExt || decide (src.enc.toNat ≥ 4)) = true
    · obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract src.isExt false base.isExt
      have hrb : (src.isExt || base.isExt || decide (src.enc.toNat ≥ 4)) = true := by simpa using hrex
      simp only [hrex, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : decodeLapX86Ext (rexByte false src.isExt false base.isExt :: 0x88 :: encodeDispTail src.low3 base disp) =
          decodeLapRexLow (rexByte false src.isExt false base.isExt) (0x88 :: encodeDispTail src.low3 base disp) := by
        cases src.isExt <;> cases base.isExt <;> rfl
      rw [h1]; unfold decodeLapRexLow decodeMemStoreTail
      simp only [hr, hx, hb, hsib, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hrb,
        beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · have hsF : src.isExt = false := by cases h1 : src.isExt <;> simp_all
      have hbF : base.isExt = false := by cases h2 : base.isExt <;> simp_all
      have hgeF : decide (src.enc.toNat ≥ 4) = false := by cases h3 : decide (src.enc.toNat ≥ 4) <;> simp_all
      have hsrc : Gpr.ofExtLow3 false src.low3 = some src := by rw [← hsF]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq src
      simp only [hrex, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold decodeLapX86Ext decodeMemStoreTail
      rw [hbF] at hsib hdt
      simp only [hsib, hdt, hsrc, hsF, hbF, hgeF,
        Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  | u16 =>
    unfold encodeLapX86Ext optRexLow
    have hne16 : (LapSubWidth.u16 == LapSubWidth.u8) = false := rfl
    by_cases hrex : (src.isExt || false || base.isExt || false) = true
    · obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract src.isExt false base.isExt
      have hrb : (src.isExt || base.isExt) = true := by simpa using hrex
      simp only [hrex, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : decodeLapX86Ext (0x66 :: rexByte false src.isExt false base.isExt :: 0x89 :: encodeDispTail src.low3 base disp) =
          decodeMemStoreTail true src.isExt false base.isExt .u16 (encodeDispTail src.low3 base disp) := by
        cases src.isExt <;> cases base.isExt <;> rfl
      rw [h1]; unfold decodeMemStoreTail
      simp only [hsib, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hrb, hne16,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_and, Bool.or_false]
    · have hsF : src.isExt = false := by cases h1 : src.isExt <;> simp_all
      have hbF : base.isExt = false := by cases h2 : base.isExt <;> simp_all
      have hsrc : Gpr.ofExtLow3 false src.low3 = some src := by rw [← hsF]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq src
      simp only [hrex, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold decodeLapX86Ext decodeMemStoreTail
      rw [hbF] at hsib hdt
      simp only [hsib, hdt, hsrc, hsF, hbF, hne16,
        Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  | u32 =>
    unfold encodeLapX86Ext optRexLow
    have hne32 : (LapSubWidth.u32 == LapSubWidth.u8) = false := rfl
    by_cases hrex : (src.isExt || false || base.isExt || false) = true
    · obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract src.isExt false base.isExt
      have hrb : (src.isExt || base.isExt) = true := by simpa using hrex
      simp only [hrex, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : decodeLapX86Ext (rexByte false src.isExt false base.isExt :: 0x89 :: encodeDispTail src.low3 base disp) =
          decodeLapRexLow (rexByte false src.isExt false base.isExt) (0x89 :: encodeDispTail src.low3 base disp) := by
        cases src.isExt <;> cases base.isExt <;> rfl
      rw [h1]; unfold decodeLapRexLow decodeMemStoreTail
      simp only [hr, hx, hb, hsib, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hrb, hne32,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_and, Bool.or_false]
    · have hsF : src.isExt = false := by cases h1 : src.isExt <;> simp_all
      have hbF : base.isExt = false := by cases h2 : base.isExt <;> simp_all
      have hsrc : Gpr.ofExtLow3 false src.low3 = some src := by rw [← hsF]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq src
      simp only [hrex, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
      unfold decodeLapX86Ext decodeMemStoreTail
      rw [hbF] at hsib hdt
      simp only [hsib, hdt, hsrc, hsF, hbF, hne32,
        Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  | u64 =>
    obtain ⟨_, hr, hx, hb⟩ := rexByte_w_extract src.isExt false base.isExt
    unfold encodeLapX86Ext; simp only [List.cons_append, List.nil_append]
    have h1 : decodeLapX86Ext (rexByte true src.isExt false base.isExt :: 0x89 :: encodeDispTail src.low3 base disp) =
        decodeLapRexW (rexByte true src.isExt false base.isExt) (0x89 :: encodeDispTail src.low3 base disp) := by
      cases src.isExt <;> cases base.isExt <;> rfl
    rw [h1]; unfold decodeLapRexW
    simp only [hr, hx, hb, Bool.false_eq_true, ↓reduceIte]
    have hnotSpill : ∀ (m : UInt8), (base.isExt = false → (m &&& 7) = base.low3 →
        ¬((!base.isExt) = true ∧ (m &&& 7) == 5)) := by
      intro m hb0 hm ⟨_, h5⟩
      have hlow5 : base.low3 = 5 := by rw [← hm]; exact beq_iff_eq.mp h5
      cases base <;> first | exact hbp rfl | (revert hb0 hlow5; decide)
    cases htail : encodeDispTail src.low3 base disp with
    | nil => exact absurd htail hnonempty
    | cons m tl =>
      have hm7 : (m &&& 7) = base.low3 := by
        have hr7 := u8_and7_eq_of_lt8 (gpr_low3_lt8 src)
        cases disp with
        | zero =>
          obtain ⟨_, _, hrm⟩ := modrm_0_extract src.low3 base.low3 (gpr_low3_lt8 src) (gpr_low3_lt8 base)
          unfold encodeDispTail at htail; simp only [hr7] at htail
          split at htail <;> (simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; rw [← htail.1]; exact hrm)
        | disp8 d =>
          obtain ⟨_, _, hrm⟩ := modrm_1_extract src.low3 base.low3 (gpr_low3_lt8 src) (gpr_low3_lt8 base)
          unfold encodeDispTail at htail; simp only [hr7] at htail
          split at htail <;> (simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; rw [← htail.1]; exact hrm)
        | disp32 d =>
          obtain ⟨_, _, hrm⟩ := modrm_2_extract src.low3 base.low3 (gpr_low3_lt8 src) (gpr_low3_lt8 base)
          unfold encodeDispTail at htail; simp only [hr7] at htail
          split at htail <;> (simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail; rw [← htail.1]; exact hrm)
      rw [htail] at hdt
      cases tl with
      | nil => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
      | cons b1 tl2 =>
        cases tl2 with
        | nil =>
          by_cases h80 : b1 = 0x80
          · subst h80
            have hcond : ((!base.isExt) && ((m >>> 6) == 1) && ((m &&& 7) == 5)) = false := by
              cases hb0 : base.isExt
              · have hne5 : ¬((m &&& 7) == 5) := fun h5 => hnotSpill m hb0 hm7 ⟨by simp [hb0], h5⟩
                simp [hne5]
              · simp
            simp [hcond, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
          · simp [h80, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
        | cons b2 tl3 =>
          cases tl3 with
          | nil => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
          | cons b3 tl4 =>
            cases tl4 with
            | nil => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
            | cons b4 tl5 =>
              cases tl5 with
              | nil =>
                have hcond : ((!base.isExt) && ((m >>> 6) == 2) && ((m &&& 7) == 5)) = false := by
                  cases hb0 : base.isExt
                  · have hne5 : ¬((m &&& 7) == 5) := fun h5 => hnotSpill m hb0 hm7 ⟨by simp [hb0], h5⟩
                    simp [hne5]
                  · simp
                simp [hcond, hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]
              | cons b5 tl6 => simp [hdt, X86_64RegAllocSem.Gpr.ofExtLow3_eq]

private theorem decodeLapX86Ext_loadMemIdxSub (w : LapSubWidth) (dst base idx : Gpr)
    (hidx : idx ≠ .rsp) :
    decodeLapX86Ext (encodeLapX86Ext (.loadMemIdxSub w dst base idx)) =
    some (.loadMemIdxSub w dst base idx) := by
  have hsib := decodeSibTailExact_encode dst.low3 (gpr_low3_lt8 dst) base idx hidx
  obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract dst.isExt idx.isExt base.isExt
  have hdispatch : ∀ (op : List UInt8),
      decodeLapX86Ext (rexByte false dst.isExt idx.isExt base.isExt :: op) =
      decodeLapRexLow (rexByte false dst.isExt idx.isExt base.isExt) op := by
    intro op; cases dst.isExt <;> cases idx.isExt <;> cases base.isExt <;> rfl
  cases w <;>
  · unfold encodeLapX86Ext; simp only [List.cons_append, List.nil_append]
    rw [hdispatch]; unfold decodeLapRexLow decodeMemLoadTail
    simp only [hr, hx, hb, hsib, X86_64RegAllocSem.Gpr.ofExtLow3_eq, ↓reduceIte]

private theorem decodeLapX86Ext_storeMemIdxSub (w : LapSubWidth) (base idx src : Gpr)
    (hidx : idx ≠ .rsp) :
    decodeLapX86Ext (encodeLapX86Ext (.storeMemIdxSub w base idx src)) =
    some (.storeMemIdxSub w base idx src) := by
  have hsib := decodeSibTailExact_encode src.low3 (gpr_low3_lt8 src) base idx hidx
  obtain ⟨_, hr, hx, hb⟩ := rexByte_low_extract src.isExt idx.isExt base.isExt
  have hdispatch : ∀ (op : List UInt8),
      decodeLapX86Ext (rexByte false src.isExt idx.isExt base.isExt :: op) =
      decodeLapRexLow (rexByte false src.isExt idx.isExt base.isExt) op := by
    intro op; cases src.isExt <;> cases idx.isExt <;> cases base.isExt <;> rfl
  cases w with
  | u8 =>
    unfold encodeLapX86Ext; simp only [List.cons_append, List.nil_append]
    rw [hdispatch]; unfold decodeLapRexLow decodeMemStoreTail
    simp only [hr, hx, hb, hsib, X86_64RegAllocSem.Gpr.ofExtLow3_eq, ↓reduceIte]
  | u16 =>
    unfold encodeLapX86Ext; simp only [List.cons_append, List.nil_append]
    have h66 : decodeLapX86Ext (0x66 :: rexByte false src.isExt idx.isExt base.isExt :: 0x89 :: encodeSibTail src.low3 base idx) =
        decodeMemStoreTail true src.isExt idx.isExt base.isExt .u16 (encodeSibTail src.low3 base idx) := by
      cases src.isExt <;> cases idx.isExt <;> cases base.isExt <;> rfl
    rw [h66]; unfold decodeMemStoreTail
    simp only [hsib, X86_64RegAllocSem.Gpr.ofExtLow3_eq, ↓reduceIte]
  | u32 =>
    unfold encodeLapX86Ext; simp only [List.cons_append, List.nil_append]
    rw [hdispatch]; unfold decodeLapRexLow decodeMemStoreTail
    simp only [hr, hx, hb, hsib, X86_64RegAllocSem.Gpr.ofExtLow3_eq, ↓reduceIte]

private theorem decodeLapX86Ext_loadMemIdxSubCompact (w : LapSubWidth) (dst base idx : Gpr)
    (hidx : idx ≠ .rsp) (hd : dst.isExt = false) (hb : base.isExt = false) (hx : idx.isExt = false) :
    decodeLapX86Ext (encodeLapX86Ext (.loadMemIdxSubCompact w dst base idx)) =
    some (.loadMemIdxSubCompact w dst base idx) := by
  have hsib := decodeSibTailExact_encode dst.low3 (gpr_low3_lt8 dst) base idx hidx
  have hdst : Gpr.ofExtLow3 false dst.low3 = some dst := by rw [← hd]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
  rw [hx, hb] at hsib
  cases w <;>
  · unfold encodeLapX86Ext optRexLow
    simp only [hd, hb, hx, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
    unfold decodeLapX86Ext decodeMemLoadTail
    simp only [hsib, hdst, Bool.false_eq_true, ↓reduceIte]

private theorem decodeLapX86Ext_storeMemIdxSubCompact (w : LapSubWidth) (base idx src : Gpr)
    (hidx : idx ≠ .rsp) (hs : src.isExt = false) (hb : base.isExt = false) (hx : idx.isExt = false)
    (hu8 : w = .u8 → src.enc.toNat < 4) :
    decodeLapX86Ext (encodeLapX86Ext (.storeMemIdxSubCompact w base idx src)) =
    some (.storeMemIdxSubCompact w base idx src) := by
  have hsib := decodeSibTailExact_encode src.low3 (gpr_low3_lt8 src) base idx hidx
  have hsrc : Gpr.ofExtLow3 false src.low3 = some src := by rw [← hs]; exact X86_64RegAllocSem.Gpr.ofExtLow3_eq src
  rw [hx, hb] at hsib
  cases w with
  | u8 =>
    have hlt4 : decide (src.enc.toNat ≥ 4) = false := decide_eq_false (by have := hu8 rfl; omega)
    unfold encodeLapX86Ext optRexLow
    simp only [hs, hb, hx, hlt4, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
    unfold decodeLapX86Ext decodeMemStoreTail
    simp only [hsib, hsrc, hlt4, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | u16 =>
    unfold encodeLapX86Ext optRexLow
    simp only [hs, hb, hx, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
    unfold decodeLapX86Ext decodeMemStoreTail
    simp only [hsib, hsrc, Bool.false_eq_true, ↓reduceIte]
    rfl
  | u32 =>
    unfold encodeLapX86Ext optRexLow
    simp only [hs, hb, hx, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
    unfold decodeLapX86Ext decodeMemStoreTail
    simp only [hsib, hsrc, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem decodeLapX86Ext_cmpSpillImm8 (disp : LapSpillDisp) (imm8 : BitVec 8)
    (hvalid : ValidLapSpillDisp disp) :
    decodeLapX86Ext (encodeLapX86Ext (.cmpSpillImm8 disp imm8)) = some (.cmpSpillImm8 disp imm8) := by
  have h48 : rexByte true false false false = 0x48 := rfl
  cases disp with
  | disp8 off =>
    have h1 := hvalid.1; have h2 := hvalid.2
    have hge : ((0 : UInt8) - off).toNat ≥ 128 := by
      simp only [UInt8.toNat_sub, UInt8.toNat_zero]; omega
    have hnn := neg_neg_u8 off
    have h7d : ((0x45 : UInt8) ||| (((7 : UInt8) &&& 7) <<< 3)) = 0x7d := rfl
    unfold encodeLapX86Ext encodeSpillModrmDisp; dsimp only
    simp only [List.cons_append, List.nil_append, h7d]
    rw [← h48, decodeLapX86Ext_rexW_dispatch, h48]; unfold decodeLapRexW decodeSpillCmpTail
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      decide_eq_true hge, hnn]
  | disp32 off =>
    have hnn := neg_neg_u32 off
    have hbd : ((0x85 : UInt8) ||| (((7 : UInt8) &&& 7) <<< 3)) = 0xbd := rfl
    unfold encodeLapX86Ext encodeSpillModrmDisp u32ToLeBytes; dsimp only
    simp only [List.cons_append, List.nil_append, hbd]
    rw [← h48, decodeLapX86Ext_rexW_dispatch, h48]; unfold decodeLapRexW decodeSpillCmpTail
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false, leBytesToU32_u32ToLeBytes,
      UInt32.ofBitVec_toBitVec, hnn, decide_eq_true hvalid.1, decide_eq_true hvalid.2,
      Bool.and_self]

private theorem decodeLapX86Ext_cmpSpillImm32 (disp : LapSpillDisp) (imm32 : BitVec 32)
    (hvalid : ValidLapSpillDisp disp) :
    decodeLapX86Ext (encodeLapX86Ext (.cmpSpillImm32 disp imm32)) = some (.cmpSpillImm32 disp imm32) := by
  have h48 : rexByte true false false false = 0x48 := rfl
  cases disp with
  | disp8 off =>
    have h1 := hvalid.1; have h2 := hvalid.2
    have hge : ((0 : UInt8) - off).toNat ≥ 128 := by
      simp only [UInt8.toNat_sub, UInt8.toNat_zero]; omega
    have hnn := neg_neg_u8 off
    have h7d : ((0x45 : UInt8) ||| (((7 : UInt8) &&& 7) <<< 3)) = 0x7d := rfl
    unfold encodeLapX86Ext encodeSpillModrmDisp u32ToLeBytes; dsimp only
    simp only [List.cons_append, List.nil_append, h7d]
    rw [← h48, decodeLapX86Ext_rexW_dispatch, h48]; unfold decodeLapRexW decodeSpillCmpTail
    simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, decide_eq_true hge, hnn,
      leBytesToU32_u32ToLeBytes]
  | disp32 off =>
    have hnn := neg_neg_u32 off
    have hbd : ((0x85 : UInt8) ||| (((7 : UInt8) &&& 7) <<< 3)) = 0xbd := rfl
    unfold encodeLapX86Ext encodeSpillModrmDisp u32ToLeBytes; dsimp only
    simp only [List.cons_append, List.nil_append, hbd]
    rw [← h48, decodeLapX86Ext_rexW_dispatch, h48]; unfold decodeLapRexW decodeSpillCmpTail
    simp only [beq_self_eq_true, ↓reduceIte, leBytesToU32_u32ToLeBytes,
      UInt32.ofBitVec_toBitVec, hnn, decide_eq_true hvalid.1, decide_eq_true hvalid.2,
      Bool.and_self]

private theorem decodeLapX86Ext_vex_dispatch (spec : LapVexSpec) (rest : List UInt8) :
    decodeLapX86Ext (encodeVex spec ++ rest) = decodeLapVex (encodeVex spec ++ rest) := by
  unfold encodeVex
  by_cases hv : (!spec.xExt && !spec.bExt && spec.map == 1 && !spec.w) = true
  · simp only [hv, ↓reduceIte, List.cons_append, List.nil_append]; rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; rfl

private theorem decodeLapX86Ext_vzeroupper :
    decodeLapX86Ext (encodeLapX86Ext .vzeroupper) = some .vzeroupper := rfl

private theorem decodeLapX86Ext_vmovdquLoad (dst : LapYmm) (base : Gpr) (disp : LapDispKind)
    (hbp : base ≠ .rbp) (hzero : ¬(disp = .zero ∧ base.low3 = 5)) :
    decodeLapX86Ext (encodeLapX86Ext (.vmovdquLoad dst base disp)) =
    some (.vmovdquLoad dst base disp) := by
  let spec : LapVexSpec :=
    { rExt := fin16IsExt dst, xExt := false, bExt := base.isExt,
      map := 1, w := false, vvvv := 0, l := true, pp := 2 }
  have hvex := decodeVex_encodeVex spec (0x6f :: encodeDispTail (fin16Low3 dst) base disp)
    (by simp [spec]) (by simp [spec]) (by simp [spec])
  have hdt := decodeDispTailExact_encode (fin16Low3 dst) (fin16Low3_lt8 dst) base disp hbp hzero
  unfold encodeLapX86Ext; dsimp only; rw [List.append_assoc]
  change decodeLapX86Ext (encodeVex spec ++ (0x6f :: encodeDispTail (fin16Low3 dst) base disp)) = _
  rw [decodeLapX86Ext_vex_dispatch]; unfold decodeLapVex
  rw [hvex]
  simp [spec, hdt, fin16OfExtLow3_eq]

private theorem decodeLapX86Ext_vmovdquStore (base : Gpr) (disp : LapDispKind) (src : LapYmm)
    (hbp : base ≠ .rbp) (hzero : ¬(disp = .zero ∧ base.low3 = 5)) :
    decodeLapX86Ext (encodeLapX86Ext (.vmovdquStore base disp src)) =
    some (.vmovdquStore base disp src) := by
  let spec : LapVexSpec :=
    { rExt := fin16IsExt src, xExt := false, bExt := base.isExt,
      map := 1, w := false, vvvv := 0, l := true, pp := 2 }
  have hvex := decodeVex_encodeVex spec (0x7f :: encodeDispTail (fin16Low3 src) base disp)
    (by simp [spec]) (by simp [spec]) (by simp [spec])
  have hdt := decodeDispTailExact_encode (fin16Low3 src) (fin16Low3_lt8 src) base disp hbp hzero
  unfold encodeLapX86Ext; dsimp only; rw [List.append_assoc]
  change decodeLapX86Ext (encodeVex spec ++ (0x7f :: encodeDispTail (fin16Low3 src) base disp)) = _
  rw [decodeLapX86Ext_vex_dispatch]; unfold decodeLapVex
  rw [hvex]
  simp [spec, hdt, fin16OfExtLow3_eq]

private theorem decodeLapX86Ext_vpxor (dst src1 src2 : LapYmm) :
    decodeLapX86Ext (encodeLapX86Ext (.vpxor dst src1 src2)) = some (.vpxor dst src1 src2) := by
  let spec : LapVexSpec :=
    { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
      map := 1, w := false, vvvv := UInt8.ofNat src1.val, l := true, pp := 1 }
  have hvlt : (UInt8.ofNat src1.val).toNat < 16 := by
    have h := src1.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  have hvex := decodeVex_encodeVex spec
    [(0xef : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
    (by simp [spec]) hvlt (by simp [spec])
  obtain ⟨hm, hreg, hrm⟩ := modrm_3_extract (fin16Low3 dst) (fin16Low3 src2)
    (fin16Low3_lt8 dst) (fin16Low3_lt8 src2)
  unfold encodeLapX86Ext; dsimp only
  change decodeLapX86Ext (encodeVex spec ++ [(0xef : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) = _
  rw [decodeLapX86Ext_vex_dispatch]; unfold decodeLapVex
  rw [hvex]
  simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod]

private theorem decodeLapX86Ext_vpaddd (dst src1 src2 : LapYmm) :
    decodeLapX86Ext (encodeLapX86Ext (.vpaddd dst src1 src2)) = some (.vpaddd dst src1 src2) := by
  let spec : LapVexSpec :=
    { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
      map := 1, w := false, vvvv := UInt8.ofNat src1.val, l := true, pp := 1 }
  have hvlt : (UInt8.ofNat src1.val).toNat < 16 := by
    have h := src1.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  have hvex := decodeVex_encodeVex spec
    [(0xfe : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
    (by simp [spec]) hvlt (by simp [spec])
  obtain ⟨hm, hreg, hrm⟩ := modrm_3_extract (fin16Low3 dst) (fin16Low3 src2)
    (fin16Low3_lt8 dst) (fin16Low3_lt8 src2)
  unfold encodeLapX86Ext; dsimp only
  change decodeLapX86Ext (encodeVex spec ++ [(0xfe : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) = _
  rw [decodeLapX86Ext_vex_dispatch]; unfold decodeLapVex
  rw [hvex]
  simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod]

private theorem decodeLapX86Ext_vmovdqu8ZmmLoadIdx (dst : LapZmm) (base idx : Gpr)
    (mask : Option (LapOpmask × Bool))
    (hidx : idx ≠ .rsp)
    (hmask : match mask with | none => True | some (k, _) => k.val ≠ 0) :
    decodeLapX86Ext (encodeLapX86Ext (.vmovdqu8ZmmLoadIdx dst base idx mask)) =
    some (.vmovdqu8ZmmLoadIdx dst base idx mask) := by
  have hsib := decodeSibTailExact_encode (fin16Low3 dst) (fin16Low3_lt8 dst) base idx hidx
  cases mask with
  | none =>
    let spec : LapEvex512Spec :=
      { rExt := fin16IsExt dst, xExt := idx.isExt, bExt := base.isExt,
        map := 1, w := false, vvvv := 0, pp := 3, zeroing := false, maskReg := 0 }
    have hevex := decodeEvex512_encodeEvex512 spec
      (0x6f :: encodeSibTail (fin16Low3 dst) base idx)
      (by simp [spec]) (by simp [spec]) (by simp [spec]) (by simp [spec]) (by simp [spec])
    unfold encodeLapX86Ext; dsimp only; rw [List.append_assoc]
    change decodeLapX86Ext (encodeEvex512 spec ++ (0x6f :: encodeSibTail (fin16Low3 dst) base idx)) = _
    have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ (0x6f :: encodeSibTail (fin16Low3 dst) base idx)) =
        decodeLapEvex (encodeEvex512 spec ++ (0x6f :: encodeSibTail (fin16Low3 dst) base idx)) := rfl
    rw [hdisp]; unfold decodeLapEvex; rw [hevex]
    simp [spec, hsib, fin16OfExtLow3_eq]
  | some kz =>
    rcases kz with ⟨k, z⟩
    have hklt : (UInt8.ofNat k.val).toNat < 8 := by
      have hk := k.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact hk
    have hkne : UInt8.ofNat k.val ≠ 0 := by
      intro h0
      have h1 := congrArg UInt8.toNat h0
      have hk := k.isLt
      rw [u8_ofNat_toNat_lt _ (by omega)] at h1
      exact hmask h1
    let spec : LapEvex512Spec :=
      { rExt := fin16IsExt dst, xExt := idx.isExt, bExt := base.isExt,
        map := 1, w := false, vvvv := 0, pp := 3, zeroing := z, maskReg := UInt8.ofNat k.val }
    have hevex := decodeEvex512_encodeEvex512 spec
      (0x6f :: encodeSibTail (fin16Low3 dst) base idx)
      (by simp [spec]) (by simp [spec]) (by simp [spec]) hklt (fun h => hkne h.2)
    unfold encodeLapX86Ext; dsimp only; rw [List.append_assoc]
    change decodeLapX86Ext (encodeEvex512 spec ++ (0x6f :: encodeSibTail (fin16Low3 dst) base idx)) = _
    have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ (0x6f :: encodeSibTail (fin16Low3 dst) base idx)) =
        decodeLapEvex (encodeEvex512 spec ++ (0x6f :: encodeSibTail (fin16Low3 dst) base idx)) := rfl
    rw [hdisp]; unfold decodeLapEvex; rw [hevex]
    simp [spec, hsib, fin16OfExtLow3_eq, hkne, fin8OfLow3_eq]

private theorem decodeLapX86Ext_vpandqZmm (dst src1 src2 : LapZmm) :
    decodeLapX86Ext (encodeLapX86Ext (.vpandqZmm dst src1 src2)) = some (.vpandqZmm dst src1 src2) := by
  let spec : LapEvex512Spec :=
    { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
      map := 1, w := true, vvvv := UInt8.ofNat src1.val, pp := 1,
      zeroing := false, maskReg := 0 }
  have hvlt : (UInt8.ofNat src1.val).toNat < 16 := by
    have h := src1.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  have hevex := decodeEvex512_encodeEvex512 spec
    [(0xdb : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
    (by simp [spec]) hvlt (by simp [spec]) (by simp [spec]) (by simp [spec])
  obtain ⟨hm, hreg, hrm⟩ := modrm_3_extract (fin16Low3 dst) (fin16Low3 src2)
    (fin16Low3_lt8 dst) (fin16Low3_lt8 src2)
  unfold encodeLapX86Ext; dsimp only
  change decodeLapX86Ext (encodeEvex512 spec ++ [(0xdb : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) = _
  have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ [(0xdb : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) =
      decodeLapEvex (encodeEvex512 spec ++ [(0xdb : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) := rfl
  rw [hdisp]; unfold decodeLapEvex; rw [hevex]
  simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod]

private theorem decodeLapX86Ext_vpshufbZmm (dst src1 src2 : LapZmm) :
    decodeLapX86Ext (encodeLapX86Ext (.vpshufbZmm dst src1 src2)) = some (.vpshufbZmm dst src1 src2) := by
  let spec : LapEvex512Spec :=
    { rExt := fin16IsExt dst, xExt := false, bExt := fin16IsExt src2,
      map := 2, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
      zeroing := false, maskReg := 0 }
  have hvlt : (UInt8.ofNat src1.val).toNat < 16 := by
    have h := src1.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  have hevex := decodeEvex512_encodeEvex512 spec
    [(0x00 : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]
    (by simp [spec]) hvlt (by simp [spec]) (by simp [spec]) (by simp [spec])
  obtain ⟨hm, hreg, hrm⟩ := modrm_3_extract (fin16Low3 dst) (fin16Low3 src2)
    (fin16Low3_lt8 dst) (fin16Low3_lt8 src2)
  unfold encodeLapX86Ext; dsimp only
  change decodeLapX86Ext (encodeEvex512 spec ++ [(0x00 : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) = _
  have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ [(0x00 : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) =
      decodeLapEvex (encodeEvex512 spec ++ [(0x00 : UInt8), (0xc0 : UInt8) ||| (fin16Low3 dst <<< 3) ||| fin16Low3 src2]) := rfl
  rw [hdisp]; unfold decodeLapEvex; rw [hevex]
  simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod]

private theorem decodeLapX86Ext_vptestmbZmm (dst : LapOpmask) (src1 src2 : LapZmm)
    (mask : Option LapOpmask) (hmask : match mask with | none => True | some k => k.val ≠ 0) :
    decodeLapX86Ext (encodeLapX86Ext (.vptestmbZmm dst src1 src2 mask)) =
    some (.vptestmbZmm dst src1 src2 mask) := by
  have hdlt : (UInt8.ofNat dst.val).toNat < 8 := by
    have h := dst.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  have hvlt : (UInt8.ofNat src1.val).toNat < 16 := by
    have h := src1.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  obtain ⟨hm, hreg, hrm⟩ := modrm_3_extract (UInt8.ofNat dst.val) (fin16Low3 src2)
    hdlt (fin16Low3_lt8 src2)
  cases mask with
  | none =>
    let spec : LapEvex512Spec :=
      { rExt := false, xExt := false, bExt := fin16IsExt src2,
        map := 2, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
        zeroing := false, maskReg := 0 }
    have hevex := decodeEvex512_encodeEvex512 spec
      [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]
      (by simp [spec]) hvlt (by simp [spec]) (by simp [spec]) (by simp [spec])
    unfold encodeLapX86Ext; dsimp only
    change decodeLapX86Ext (encodeEvex512 spec ++ [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) = _
    have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) =
        decodeLapEvex (encodeEvex512 spec ++ [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) := rfl
    rw [hdisp]; unfold decodeLapEvex; rw [hevex]
    simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod, fin8OfLow3_eq]
  | some k =>
    have hklt : (UInt8.ofNat k.val).toNat < 8 := by
      have hk := k.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact hk
    have hkne : UInt8.ofNat k.val ≠ 0 := by
      intro h0; have h1 := congrArg UInt8.toNat h0; have hk := k.isLt
      rw [u8_ofNat_toNat_lt _ (by omega)] at h1; exact hmask h1
    let spec : LapEvex512Spec :=
      { rExt := false, xExt := false, bExt := fin16IsExt src2,
        map := 2, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
        zeroing := false, maskReg := UInt8.ofNat k.val }
    have hevex := decodeEvex512_encodeEvex512 spec
      [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]
      (by simp [spec]) hvlt (by simp [spec]) hklt (by simp [spec])
    unfold encodeLapX86Ext; dsimp only
    change decodeLapX86Ext (encodeEvex512 spec ++ [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) = _
    have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) =
        decodeLapEvex (encodeEvex512 spec ++ [(0x26 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) := rfl
    rw [hdisp]; unfold decodeLapEvex; rw [hevex]
    simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod, fin8OfLow3_eq, hkne]

private theorem decodeLapX86Ext_vpcmpeqbZmm (dst : LapOpmask) (src1 src2 : LapZmm)
    (mask : Option LapOpmask) (hmask : match mask with | none => True | some k => k.val ≠ 0) :
    decodeLapX86Ext (encodeLapX86Ext (.vpcmpeqbZmm dst src1 src2 mask)) =
    some (.vpcmpeqbZmm dst src1 src2 mask) := by
  have hdlt : (UInt8.ofNat dst.val).toNat < 8 := by
    have h := dst.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  have hvlt : (UInt8.ofNat src1.val).toNat < 16 := by
    have h := src1.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact h
  obtain ⟨hm, hreg, hrm⟩ := modrm_3_extract (UInt8.ofNat dst.val) (fin16Low3 src2)
    hdlt (fin16Low3_lt8 src2)
  cases mask with
  | none =>
    let spec : LapEvex512Spec :=
      { rExt := false, xExt := false, bExt := fin16IsExt src2,
        map := 1, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
        zeroing := false, maskReg := 0 }
    have hevex := decodeEvex512_encodeEvex512 spec
      [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]
      (by simp [spec]) hvlt (by simp [spec]) (by simp [spec]) (by simp [spec])
    unfold encodeLapX86Ext; dsimp only
    change decodeLapX86Ext (encodeEvex512 spec ++ [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) = _
    have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) =
        decodeLapEvex (encodeEvex512 spec ++ [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) := rfl
    rw [hdisp]; unfold decodeLapEvex; rw [hevex]
    simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod, fin8OfLow3_eq]
  | some k =>
    have hklt : (UInt8.ofNat k.val).toNat < 8 := by
      have hk := k.isLt; rw [u8_ofNat_toNat_lt _ (by omega)]; exact hk
    have hkne : UInt8.ofNat k.val ≠ 0 := by
      intro h0; have h1 := congrArg UInt8.toNat h0; have hk := k.isLt
      rw [u8_ofNat_toNat_lt _ (by omega)] at h1; exact hmask h1
    let spec : LapEvex512Spec :=
      { rExt := false, xExt := false, bExt := fin16IsExt src2,
        map := 1, w := false, vvvv := UInt8.ofNat src1.val, pp := 1,
        zeroing := false, maskReg := UInt8.ofNat k.val }
    have hevex := decodeEvex512_encodeEvex512 spec
      [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]
      (by simp [spec]) hvlt (by simp [spec]) hklt (by simp [spec])
    unfold encodeLapX86Ext; dsimp only
    change decodeLapX86Ext (encodeEvex512 spec ++ [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) = _
    have hdisp : decodeLapX86Ext (encodeEvex512 spec ++ [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) =
        decodeLapEvex (encodeEvex512 spec ++ [(0x74 : UInt8), (0xc0 : UInt8) ||| (UInt8.ofNat dst.val <<< 3) ||| fin16Low3 src2]) := rfl
    rw [hdisp]; unfold decodeLapEvex; rw [hevex]
    simp [spec, hm, hreg, hrm, fin16OfExtLow3_eq, fin16_vvvv_roundtrip_mod, fin8OfLow3_eq, hkne]

/-- Universal symbolic encode/decode roundtrip across all 30 `LapX86ExtInst` constructors
    (covering RIP-relative/short branches, byte-swaps, spill32/neg128, ModRM/SIB/disp8/disp32,
     VEX2/VEX3 AVX2, and 7-byte+ EVEX-512 AVX-512BW). -/
theorem lapX86Ext_symbolic_roundtrip (inst : LapX86ExtInst) (hvalid : ValidLapX86Ext inst) :
    decodeLapX86Ext (encodeLapX86Ext inst) = some inst := by
  cases inst with
  | callRel32 rel32 => exact decodeLapX86Ext_callRel32 rel32
  | jccRel8 cc rel8 => exact decodeLapX86Ext_jccRel8 cc rel8
  | jmpRel8 rel8 => exact decodeLapX86Ext_jmpRel8 rel8
  | int3 => exact decodeLapX86Ext_int3
  | bswap16Reg r => exact decodeLapX86Ext_bswap16Reg r
  | bswap32Reg r => exact decodeLapX86Ext_bswap32Reg r
  | bswap64Reg r => exact decodeLapX86Ext_bswap64Reg r
  | loadSpillNeg128 dst => exact decodeLapX86Ext_loadSpillNeg128 dst
  | storeSpillNeg128 src => exact decodeLapX86Ext_storeSpillNeg128 src
  | loadSpill32 dst d32 => exact decodeLapX86Ext_loadSpill32 dst d32 hvalid.1 hvalid.2
  | storeSpill32 d32 src => exact decodeLapX86Ext_storeSpill32 d32 src hvalid.1 hvalid.2
  | shiftOne op dst => exact decodeLapX86Ext_shiftOne op dst
  | loadMemDisp w dst base disp => exact decodeLapX86Ext_loadMemDisp w dst base disp hvalid.1 hvalid.2
  | storeMemDisp w base disp src => exact decodeLapX86Ext_storeMemDisp w base disp src hvalid.1 hvalid.2
  | loadMemIdxSub w dst base idx => exact decodeLapX86Ext_loadMemIdxSub w dst base idx hvalid
  | storeMemIdxSub w base idx src => exact decodeLapX86Ext_storeMemIdxSub w base idx src hvalid
  | loadMemIdxSubCompact w dst base idx =>
    exact decodeLapX86Ext_loadMemIdxSubCompact w dst base idx hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2
  | storeMemIdxSubCompact w base idx src =>
    exact decodeLapX86Ext_storeMemIdxSubCompact w base idx src
      hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 hvalid.2.2.2.2
  | cmpSpillImm8 disp imm8 => exact decodeLapX86Ext_cmpSpillImm8 disp imm8 hvalid
  | cmpSpillImm32 disp imm32 => exact decodeLapX86Ext_cmpSpillImm32 disp imm32 hvalid
  | vzeroupper => exact decodeLapX86Ext_vzeroupper
  | vmovdquLoad dst base disp => exact decodeLapX86Ext_vmovdquLoad dst base disp hvalid.1 hvalid.2
  | vmovdquStore base disp src => exact decodeLapX86Ext_vmovdquStore base disp src hvalid.1 hvalid.2
  | vpxor dst src1 src2 => exact decodeLapX86Ext_vpxor dst src1 src2
  | vpaddd dst src1 src2 => exact decodeLapX86Ext_vpaddd dst src1 src2
  | vmovdqu8ZmmLoadIdx dst base idx mask =>
    exact decodeLapX86Ext_vmovdqu8ZmmLoadIdx dst base idx mask hvalid.1 hvalid.2
  | vpandqZmm dst src1 src2 => exact decodeLapX86Ext_vpandqZmm dst src1 src2
  | vpshufbZmm dst src1 src2 => exact decodeLapX86Ext_vpshufbZmm dst src1 src2
  | vptestmbZmm dst src1 src2 mask => exact decodeLapX86Ext_vptestmbZmm dst src1 src2 mask hvalid
  | vpcmpeqbZmm dst src1 src2 mask => exact decodeLapX86Ext_vpcmpeqbZmm dst src1 src2 mask hvalid

/-! ## 3. All 26 `Aarch64PureSem.A64Instr` Constructors (Universal Symbolic Roundtrip) -/

/-- Little-endian 32-bit word fetch/encode roundtrip for arbitrary `w : UInt32`. -/
theorem fetchWord32Le_word32ToLeBytes (w : UInt32) :
    fetchWord32Le (word32ToLeBytes w) 0 = some w := by
  unfold fetchWord32Le word32ToLeBytes
  simp only [Nat.zero_mod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
  have hlt : ∀ k : Nat, ((w.toNat >>> k) &&& 0xff) < 256 := by
    intro k
    have : ((w.toNat >>> k) % 256) < 256 := Nat.mod_lt _ (by decide)
    simpa [Nat.and_two_pow_sub_one_eq_mod _ 8] using this
  have hnat :
      (w.toNat &&& 0xff) |||
      (((w.toNat >>> 8) &&& 0xff) <<< 8) |||
      (((w.toNat >>> 16) &&& 0xff) <<< 16) |||
      (((w.toNat >>> 24) &&& 0xff) <<< 24) = w.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
    have hwlt : w.toNat < 2 ^ 32 := w.toNat_lt
    by_cases h32 : i < 32
    · have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      have htb_lt8 : ∀ k : Nat, k < 8 → Nat.testBit 255 k = true := by
        intro k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have htb_ge8 : ∀ k : Nat, 8 ≤ k → Nat.testBit 255 k = false := by
        intro k hk
        exact Nat.testBit_lt_two_pow (by
          have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega)
      rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [htb_lt8 i h, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
      · simp [htb_ge8 i h1, htb_lt8 (i - 8) (by omega), h1,
          show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, show 8 + (i - 8) = i by omega]
      · simp [htb_ge8 i (by omega), htb_ge8 (i - 8) (by omega), htb_lt8 (i - 16) (by omega),
          h1, show 8 ≤ i by omega, show ¬ 24 ≤ i by omega, show 16 + (i - 16) = i by omega]
      · simp [htb_ge8 i (by omega), htb_ge8 (i - 8) (by omega), htb_ge8 (i - 16) (by omega),
          htb_lt8 (i - 24) (by omega), h1, show 8 ≤ i by omega, show 16 ≤ i by omega,
          show 24 + (i - 24) = i by omega]
    · have htb_ge8 : ∀ k : Nat, 8 ≤ k → Nat.testBit 255 k = false := by
        intro k hk
        exact Nat.testBit_lt_two_pow (by
          have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega)
      have hfw : Nat.testBit w.toNat i = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
      simp [htb_ge8 i (by omega), htb_ge8 (i - 8) (by omega), htb_ge8 (i - 16) (by omega),
        htb_ge8 (i - 24) (by omega), hfw]
  rw [u8_ofNat_toNat_lt _ (by simpa using hlt 0), u8_ofNat_toNat_lt _ (hlt 8),
      u8_ofNat_toNat_lt _ (hlt 16), u8_ofNat_toNat_lt _ (hlt 24), hnat]
  exact UInt32.ofNat_toNat

private def reg5ToBv5 (r : A64Reg5) : BitVec 5 := BitVec.ofNat 5 r.val

private theorem bv5ToReg5_reg5ToBv5 (r : A64Reg5) : bv5ToReg5 (reg5ToBv5 r) = r := by
  unfold bv5ToReg5 reg5ToBv5
  apply Fin.ext
  change (BitVec.ofNat 5 r.val).toNat = r.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.isLt]

/-- 4-bit hardware encoding of `Aarch64PureSem.A64Cond` (`0x0..0xe`), matching `aarch64_typed.rs`. -/
def encodeA64Cond : A64Cond → BitVec 4
  | .eq => 0x0#4 | .ne => 0x1#4 | .hs => 0x2#4 | .lo => 0x3#4
  | .mi => 0x4#4 | .pl => 0x5#4 | .vs => 0x6#4 | .vc => 0x7#4
  | .hi => 0x8#4 | .ls => 0x9#4 | .ge => 0xa#4 | .lt => 0xb#4
  | .gt => 0xc#4 | .le => 0xd#4 | .al => 0xe#4

theorem decodeCond_encodeA64Cond (c : A64Cond) : decodeCond (encodeA64Cond c) = some c := by
  cases c <;> rfl

private def popcount64 (x : BitVec 64) : Nat :=
  (List.range 64).foldl (fun acc i => if x.getLsbD i then acc + 1 else acc) 0

private def ctz64Aux (x : BitVec 64) : Nat → Nat
  | 0 => 64
  | k + 1 =>
    let idx := 63 - k
    if x.getLsbD idx then idx else ctz64Aux x k

private def ctz64 (x : BitVec 64) : Nat := ctz64Aux x 64

/-- Self-verifying 64-bit `N = 1` ARMv8-A logical bitmask immediate encoder matching
    `aarch64_typed.rs::encode_bitmask64` and `Aarch64PureSem.decodeBitMask64`. -/
def encodeBitMask64 (imm : BitVec 64) : Option (BitVec 6 × BitVec 6) :=
  let ones := popcount64 imm
  if ones == 0 || ones ≥ 64 then none
  else
    let rotL1 : BitVec 64 := (imm <<< 1) ||| (imm >>> 63)
    let transitions : BitVec 64 := imm &&& (~~~rotL1)
    let start := ctz64 transitions
    let immr : BitVec 6 := BitVec.ofNat 6 ((64 - start) % 64)
    let imms : BitVec 6 := BitVec.ofNat 6 (ones - 1)
    if decodeBitMask64 1#1 immr imms == some imm then
      some (immr, imms)
    else none

theorem decodeBitMask64_of_encodeBitMask64 {imm : BitVec 64} {immr imms : BitVec 6}
    (h : encodeBitMask64 imm = some (immr, imms)) :
    decodeBitMask64 1#1 immr imms = some imm := by
  unfold encodeBitMask64 at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hcheck
      injection h with hp
      injection hp with hr hs
      subst hr; subst hs
      exact beq_iff_eq.mp hcheck
    · cases h

/-! ### Bit-Exact 32-bit ARMv8-A Word Packers -/

private def pack_11_5_6_5_5 (top11 : BitVec 11) (rm : A64Reg5) (op6 : BitVec 6)
    (rn rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec ((((top11 ++ reg5ToBv5 rm) ++ op6) ++ reg5ToBv5 rn) ++ reg5ToBv5 rd)

private def pack_10_12_5_5 (top10 : BitVec 10) (imm12 : BitVec 12) (rn rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec (((top10 ++ imm12) ++ reg5ToBv5 rn) ++ reg5ToBv5 rd)

private def pack_9_1_6_6_5_5 (top9 : BitVec 9) (nBit : BitVec 1) (immr imms : BitVec 6)
    (rn rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec (((((top9 ++ nBit) ++ immr) ++ imms) ++ reg5ToBv5 rn) ++ reg5ToBv5 rd)

private def pack_10_6_6_5_5 (top10 : BitVec 10) (immr imms : BitVec 6)
    (rn rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec ((((top10 ++ immr) ++ imms) ++ reg5ToBv5 rn) ++ reg5ToBv5 rd)

private def pack_9_2_16_5 (top9 : BitVec 9) (hw : BitVec 2) (imm16 : BitVec 16)
    (rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec (((top9 ++ hw) ++ imm16) ++ reg5ToBv5 rd)

private def pack_11_5_4_2_5_5 (top11 : BitVec 11) (rm : A64Reg5) (cond : BitVec 4)
    (op2 : BitVec 2) (rn rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec (((((top11 ++ reg5ToBv5 rm) ++ cond) ++ op2) ++ reg5ToBv5 rn) ++ reg5ToBv5 rd)

private def pack_8_19_1_4 (top8 : BitVec 8) (imm19 : BitVec 19) (bit4 : BitVec 1)
    (cond : BitVec 4) : UInt32 :=
  UInt32.ofBitVec (((top8 ++ imm19) ++ bit4) ++ cond)

private def pack_8_19_5 (top8 : BitVec 8) (imm19 : BitVec 19) (rt : A64Reg5) : UInt32 :=
  UInt32.ofBitVec ((top8 ++ imm19) ++ reg5ToBv5 rt)

private def pack_22_5_5 (top22 : BitVec 22) (rn : A64Reg5) (low5 : BitVec 5) : UInt32 :=
  UInt32.ofBitVec ((top22 ++ reg5ToBv5 rn) ++ low5)

private def pack_6_26 (top6 : BitVec 6) (imm26 : BitVec 26) : UInt32 :=
  UInt32.ofBitVec (top6 ++ imm26)

private def pack_10_7_5_5_5 (top10 : BitVec 10) (simm7 : BitVec 7)
    (rt2 rn rt1 : A64Reg5) : UInt32 :=
  UInt32.ofBitVec ((((top10 ++ simm7) ++ reg5ToBv5 rt2) ++ reg5ToBv5 rn) ++ reg5ToBv5 rt1)

private def pack_1_2_5_19_5 (op : BitVec 1) (immlo : BitVec 2) (mid5 : BitVec 5)
    (immhi : BitVec 19) (rd : A64Reg5) : UInt32 :=
  UInt32.ofBitVec ((((op ++ immlo) ++ mid5) ++ immhi) ++ reg5ToBv5 rd)

private def pack_11_16_5 (top11 : BitVec 11) (imm16 : BitVec 16) (low5 : BitVec 5) : UInt32 :=
  UInt32.ofBitVec ((top11 ++ imm16) ++ low5)

private def pack_20_4_8 (top20 : BitVec 20) (crm : BitVec 4) (low8 : BitVec 8) : UInt32 :=
  UInt32.ofBitVec ((top20 ++ crm) ++ low8)

/-- Exact 32-bit ARMv8-A encoder for all 26 `Aarch64PureSem.A64Instr` constructors
    (matches `crates/noble-isa-lap/src/aarch64_typed.rs::encode_word` bit-for-bit). -/
def encodeA64Pure : A64Instr → Option UInt32
  | .addReg rd rn rm  => some (pack_11_5_6_5_5 0x458#11 rm 0#6 rn rd)
  | .subReg rd rn rm  => some (pack_11_5_6_5_5 0x658#11 rm 0#6 rn rd)
  | .subsReg rd rn rm => some (pack_11_5_6_5_5 0x758#11 rm 0#6 rn rd)
  | .addImm rd rn imm12  => some (pack_10_12_5_5 0x244#10 imm12 rn rd)
  | .subImm rd rn imm12  => some (pack_10_12_5_5 0x344#10 imm12 rn rd)
  | .subsImm rd rn imm12 => some (pack_10_12_5_5 0x3c4#10 imm12 rn rd)
  | .andReg rd rn rm => some (pack_11_5_6_5_5 0x450#11 rm 0#6 rn rd)
  | .orrReg rd rn rm => some (pack_11_5_6_5_5 0x550#11 rm 0#6 rn rd)
  | .eorReg rd rn rm => some (pack_11_5_6_5_5 0x650#11 rm 0#6 rn rd)
  | .andImm rd rn imm =>
    match encodeBitMask64 imm with
    | some (immr, imms) => some (pack_9_1_6_6_5_5 0x124#9 1#1 immr imms rn rd)
    | none => none
  | .orrImm rd rn imm =>
    match encodeBitMask64 imm with
    | some (immr, imms) => some (pack_9_1_6_6_5_5 0x164#9 1#1 immr imms rn rd)
    | none => none
  | .eorImm rd rn imm =>
    match encodeBitMask64 imm with
    | some (immr, imms) => some (pack_9_1_6_6_5_5 0x1a4#9 1#1 immr imms rn rd)
    | none => none
  | .lslReg rd rn rm => some (pack_11_5_6_5_5 0x4d6#11 rm 0x08#6 rn rd)
  | .lsrReg rd rn rm => some (pack_11_5_6_5_5 0x4d6#11 rm 0x09#6 rn rd)
  | .lslImm rd rn shamt =>
    if 1 ≤ shamt ∧ shamt ≤ 63 then
      some (pack_10_6_6_5_5 0x34d#10 (BitVec.ofNat 6 (64 - shamt)) (BitVec.ofNat 6 (63 - shamt)) rn rd)
    else none
  | .lsrImm rd rn shamt =>
    if shamt ≤ 63 then
      some (pack_10_6_6_5_5 0x34d#10 (BitVec.ofNat 6 shamt) 63#6 rn rd)
    else none
  | .movz rd imm16 hw =>
    if hw < 4 then some (pack_9_2_16_5 0x1a5#9 (BitVec.ofNat 2 hw) imm16 rd) else none
  | .movn rd imm16 hw =>
    if hw < 4 then some (pack_9_2_16_5 0x125#9 (BitVec.ofNat 2 hw) imm16 rd) else none
  | .csinc rd rn rm cond =>
    some (pack_11_5_4_2_5_5 0x4d4#11 rm (encodeA64Cond cond) 0x1#2 rn rd)
  | .bCond cond imm19 =>
    some (pack_8_19_1_4 0x54#8 imm19 0#1 (encodeA64Cond cond))
  | .cbz rt imm19 =>
    some (pack_8_19_5 0xb4#8 imm19 rt)
  | .cbnz rt imm19 =>
    some (pack_8_19_5 0xb5#8 imm19 rt)
  | .ldrbU8 rt rn uimm12 => some (pack_10_12_5_5 0x0e5#10 uimm12 rn rt)
  | .ldrU64 rt rn uimm12 => some (pack_10_12_5_5 0x3e5#10 uimm12 rn rt)
  | .strU64 rt rn uimm12 => some (pack_10_12_5_5 0x3e4#10 uimm12 rn rt)
  | .ret rn => some (pack_22_5_5 0x3597c0#22 rn 0#5)

/-! ### Reusable Bit-Field Extraction Lemmas for AArch64 Packers -/

private theorem extract_pack_11_5_6_5_5 (top11 : BitVec 11) (rm : A64Reg5) (op6 : BitVec 6)
    (rn rd : A64Reg5) :
    let bv := (pack_11_5_6_5_5 top11 rm op6 rn rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 6 = op6 ∧
    bv.extractLsb' 16 5 = reg5ToBv5 rm ∧
    bv.extractLsb' 21 11 = top11 ∧
    bv.extractLsb' 22 10 = top11.extractLsb' 1 10 ∧
    bv.extractLsb' 23 9 = top11.extractLsb' 2 9 ∧
    bv.extractLsb' 24 8 = top11.extractLsb' 3 8 ∧
    bv.extractLsb' 10 22 = ((top11 ++ reg5ToBv5 rm) ++ op6) := by
  dsimp only [pack_11_5_6_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 6 (by omega), bv_extractLsb'_append_hi _ _ 5 6 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 16 5 (by omega), bv_extractLsb'_append_hi _ _ 11 5 (by omega),
        bv_extractLsb'_append_hi _ _ 6 5 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 21 11 (by omega), bv_extractLsb'_append_hi _ _ 16 11 (by omega),
        bv_extractLsb'_append_hi _ _ 11 11 (by omega), bv_extractLsb'_append_hi _ _ 5 11 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 22 10 (by omega), bv_extractLsb'_append_hi _ _ 17 10 (by omega),
        bv_extractLsb'_append_hi _ _ 12 10 (by omega), bv_extractLsb'_append_hi _ _ 6 10 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 23 9 (by omega), bv_extractLsb'_append_hi _ _ 18 9 (by omega),
        bv_extractLsb'_append_hi _ _ 13 9 (by omega), bv_extractLsb'_append_hi _ _ 7 9 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 14 8 (by omega), bv_extractLsb'_append_hi _ _ 8 8 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 10 22 (by omega), bv_extractLsb'_append_hi _ _ 5 22 (by omega)]
    exact bv_extractLsb'_self _

private theorem extract_pack_10_12_5_5 (top10 : BitVec 10) (imm12 : BitVec 12) (rn rd : A64Reg5) :
    let bv := (pack_10_12_5_5 top10 imm12 rn rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 12 = imm12 ∧
    bv.extractLsb' 22 10 = top10 ∧
    bv.extractLsb' 23 9 = top10.extractLsb' 1 9 ∧
    bv.extractLsb' 24 8 = top10.extractLsb' 2 8 := by
  dsimp only [pack_10_12_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 12 (by omega), bv_extractLsb'_append_hi _ _ 5 12 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 22 10 (by omega), bv_extractLsb'_append_hi _ _ 17 10 (by omega),
        bv_extractLsb'_append_hi _ _ 12 10 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 23 9 (by omega), bv_extractLsb'_append_hi _ _ 18 9 (by omega),
        bv_extractLsb'_append_hi _ _ 13 9 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 14 8 (by omega)]

private theorem extract_pack_9_1_6_6_5_5 (top9 : BitVec 9) (nBit : BitVec 1)
    (immr imms : BitVec 6) (rn rd : A64Reg5) :
    let bv := (pack_9_1_6_6_5_5 top9 nBit immr imms rn rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 6 = imms ∧
    bv.extractLsb' 16 6 = immr ∧
    bv.extractLsb' 22 1 = nBit ∧
    bv.extractLsb' 23 9 = top9 ∧
    bv.extractLsb' 22 10 = (top9 ++ nBit) ∧
    bv.extractLsb' 24 8 = top9.extractLsb' 1 8 := by
  dsimp only [pack_9_1_6_6_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 6 (by omega), bv_extractLsb'_append_hi _ _ 5 6 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 16 6 (by omega), bv_extractLsb'_append_hi _ _ 11 6 (by omega),
        bv_extractLsb'_append_hi _ _ 6 6 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 22 1 (by omega), bv_extractLsb'_append_hi _ _ 17 1 (by omega),
        bv_extractLsb'_append_hi _ _ 12 1 (by omega), bv_extractLsb'_append_hi _ _ 6 1 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 23 9 (by omega), bv_extractLsb'_append_hi _ _ 18 9 (by omega),
        bv_extractLsb'_append_hi _ _ 13 9 (by omega), bv_extractLsb'_append_hi _ _ 7 9 (by omega),
        bv_extractLsb'_append_hi _ _ 1 9 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 22 10 (by omega), bv_extractLsb'_append_hi _ _ 17 10 (by omega),
        bv_extractLsb'_append_hi _ _ 12 10 (by omega), bv_extractLsb'_append_hi _ _ 6 10 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 14 8 (by omega), bv_extractLsb'_append_hi _ _ 8 8 (by omega),
        bv_extractLsb'_append_hi _ _ 2 8 (by omega)]

private theorem extract_pack_10_6_6_5_5 (top10 : BitVec 10) (immr imms : BitVec 6)
    (rn rd : A64Reg5) :
    let bv := (pack_10_6_6_5_5 top10 immr imms rn rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 6 = imms ∧
    bv.extractLsb' 16 6 = immr ∧
    bv.extractLsb' 22 10 = top10 ∧
    bv.extractLsb' 23 9 = top10.extractLsb' 1 9 ∧
    bv.extractLsb' 24 8 = top10.extractLsb' 2 8 := by
  dsimp only [pack_10_6_6_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 6 (by omega), bv_extractLsb'_append_hi _ _ 5 6 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 16 6 (by omega), bv_extractLsb'_append_hi _ _ 11 6 (by omega),
        bv_extractLsb'_append_hi _ _ 6 6 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 22 10 (by omega), bv_extractLsb'_append_hi _ _ 17 10 (by omega),
        bv_extractLsb'_append_hi _ _ 12 10 (by omega), bv_extractLsb'_append_hi _ _ 6 10 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 23 9 (by omega), bv_extractLsb'_append_hi _ _ 18 9 (by omega),
        bv_extractLsb'_append_hi _ _ 13 9 (by omega), bv_extractLsb'_append_hi _ _ 7 9 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 14 8 (by omega), bv_extractLsb'_append_hi _ _ 8 8 (by omega)]

private theorem extract_pack_9_2_16_5 (top9 : BitVec 9) (hw : BitVec 2) (imm16 : BitVec 16)
    (rd : A64Reg5) :
    let bv := (pack_9_2_16_5 top9 hw imm16 rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 16 = imm16 ∧
    bv.extractLsb' 21 2 = hw ∧
    bv.extractLsb' 23 9 = top9 ∧
    bv.extractLsb' 24 8 = top9.extractLsb' 1 8 := by
  dsimp only [pack_9_2_16_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 16 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 21 2 (by omega), bv_extractLsb'_append_hi _ _ 16 2 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 23 9 (by omega), bv_extractLsb'_append_hi _ _ 18 9 (by omega),
        bv_extractLsb'_append_hi _ _ 2 9 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 3 8 (by omega)]

private theorem extract_pack_11_5_4_2_5_5 (top11 : BitVec 11) (rm : A64Reg5) (cond : BitVec 4)
    (op2 : BitVec 2) (rn rd : A64Reg5) :
    let bv := (pack_11_5_4_2_5_5 top11 rm cond op2 rn rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 2 = op2 ∧
    bv.extractLsb' 12 4 = cond ∧
    bv.extractLsb' 16 5 = reg5ToBv5 rm ∧
    bv.extractLsb' 21 11 = top11 ∧
    bv.extractLsb' 22 10 = top11.extractLsb' 1 10 ∧
    bv.extractLsb' 23 9 = top11.extractLsb' 2 9 ∧
    bv.extractLsb' 24 8 = top11.extractLsb' 3 8 := by
  dsimp only [pack_11_5_4_2_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 2 (by omega), bv_extractLsb'_append_hi _ _ 5 2 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 12 4 (by omega), bv_extractLsb'_append_hi _ _ 7 4 (by omega),
        bv_extractLsb'_append_hi _ _ 2 4 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 16 5 (by omega), bv_extractLsb'_append_hi _ _ 11 5 (by omega),
        bv_extractLsb'_append_hi _ _ 6 5 (by omega), bv_extractLsb'_append_hi _ _ 4 5 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 21 11 (by omega), bv_extractLsb'_append_hi _ _ 16 11 (by omega),
        bv_extractLsb'_append_hi _ _ 11 11 (by omega), bv_extractLsb'_append_hi _ _ 9 11 (by omega),
        bv_extractLsb'_append_hi _ _ 5 11 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 22 10 (by omega), bv_extractLsb'_append_hi _ _ 17 10 (by omega),
        bv_extractLsb'_append_hi _ _ 12 10 (by omega), bv_extractLsb'_append_hi _ _ 10 10 (by omega),
        bv_extractLsb'_append_hi _ _ 6 10 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 23 9 (by omega), bv_extractLsb'_append_hi _ _ 18 9 (by omega),
        bv_extractLsb'_append_hi _ _ 13 9 (by omega), bv_extractLsb'_append_hi _ _ 11 9 (by omega),
        bv_extractLsb'_append_hi _ _ 7 9 (by omega)]
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 14 8 (by omega), bv_extractLsb'_append_hi _ _ 12 8 (by omega),
        bv_extractLsb'_append_hi _ _ 8 8 (by omega)]

private theorem extract_pack_8_19_1_4 (top8 : BitVec 8) (imm19 : BitVec 19)
    (bit4 : BitVec 1) (cond : BitVec 4) :
    let bv := (pack_8_19_1_4 top8 imm19 bit4 cond).toBitVec
    bv.extractLsb' 0 4 = cond ∧
    bv.extractLsb' 4 1 = bit4 ∧
    bv.extractLsb' 5 19 = imm19 ∧
    bv.extractLsb' 24 8 = top8 := by
  dsimp only [pack_8_19_1_4, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 4 1 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 19 (by omega), bv_extractLsb'_append_hi _ _ 1 19 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 20 8 (by omega),
        bv_extractLsb'_append_hi _ _ 19 8 (by omega)]
    exact bv_extractLsb'_self _

private theorem extract_pack_8_19_5 (top8 : BitVec 8) (imm19 : BitVec 19) (rt : A64Reg5) :
    let bv := (pack_8_19_5 top8 imm19 rt).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rt ∧
    bv.extractLsb' 5 19 = imm19 ∧
    bv.extractLsb' 24 8 = top8 := by
  dsimp only [pack_8_19_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 19 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega)]
    exact bv_extractLsb'_self _

private theorem extract_pack_22_5_5 (top22 : BitVec 22) (rn : A64Reg5) (low5 : BitVec 5) :
    let bv := (pack_22_5_5 top22 rn low5).toBitVec
    bv.extractLsb' 0 5 = low5 ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 22 = top22 ∧
    bv.extractLsb' 24 8 = top22.extractLsb' 14 8 := by
  dsimp only [pack_22_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 22 (by omega), bv_extractLsb'_append_hi _ _ 5 22 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega)]

private theorem bv32_top8_ne_implies_top9_ne {bv : BitVec 32} {c : BitVec 9}
    (h : bv.extractLsb' 24 8 ≠ c.extractLsb' 1 8) : bv.extractLsb' 23 9 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 23 9).extractLsb' 1 8 = bv.extractLsb' 24 8 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 23 + (1 + i) = 24 + i by omega, show 1 + i < 9 by omega]
  rw [← h1, heq]

private theorem bv32_top8_ne_implies_top10_ne {bv : BitVec 32} {c : BitVec 10}
    (h : bv.extractLsb' 24 8 ≠ c.extractLsb' 2 8) : bv.extractLsb' 22 10 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 22 10).extractLsb' 2 8 = bv.extractLsb' 24 8 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 22 + (2 + i) = 24 + i by omega, show 2 + i < 10 by omega]
  rw [← h1, heq]

private theorem bv32_top8_ne_implies_top11_ne {bv : BitVec 32} {c : BitVec 11}
    (h : bv.extractLsb' 24 8 ≠ c.extractLsb' 3 8) : bv.extractLsb' 21 11 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 21 11).extractLsb' 3 8 = bv.extractLsb' 24 8 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 21 + (3 + i) = 24 + i by omega, show 3 + i < 11 by omega]
  rw [← h1, heq]

private theorem bv32_top8_ne_implies_top22_ne {bv : BitVec 32} {c : BitVec 22}
    (h : bv.extractLsb' 24 8 ≠ c.extractLsb' 14 8) : bv.extractLsb' 10 22 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 10 22).extractLsb' 14 8 = bv.extractLsb' 24 8 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 10 + (14 + i) = 24 + i by omega, show 14 + i < 22 by omega]
  rw [← h1, heq]

private theorem bv32_top9_ne_implies_top10_ne {bv : BitVec 32} {c : BitVec 10}
    (h : bv.extractLsb' 23 9 ≠ c.extractLsb' 1 9) : bv.extractLsb' 22 10 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 22 10).extractLsb' 1 9 = bv.extractLsb' 23 9 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 22 + (1 + i) = 23 + i by omega, show 1 + i < 10 by omega]
  rw [← h1, heq]

private theorem bv32_top9_ne_implies_top11_ne {bv : BitVec 32} {c : BitVec 11}
    (h : bv.extractLsb' 23 9 ≠ c.extractLsb' 2 9) : bv.extractLsb' 21 11 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 21 11).extractLsb' 2 9 = bv.extractLsb' 23 9 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 21 + (2 + i) = 23 + i by omega, show 2 + i < 11 by omega]
  rw [← h1, heq]

private theorem bv32_top10_ne_implies_top11_ne {bv : BitVec 32} {c : BitVec 11}
    (h : bv.extractLsb' 22 10 ≠ c.extractLsb' 1 10) : bv.extractLsb' 21 11 ≠ c := by
  intro heq
  apply h
  have h1 : (bv.extractLsb' 21 11).extractLsb' 1 10 = bv.extractLsb' 22 10 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 21 + (1 + i) = 22 + i by omega, show 1 + i < 11 by omega]
  rw [← h1, heq]

/-! ### Factored Per-Constructor Roundtrip Lemmas for All 26 `A64Instr` Constructors -/

private theorem decodeA64_dpReg (top11 : BitVec 11) (rd rn rm : A64Reg5)
    (htop : top11 = 0x458#11 ∨ top11 = 0x658#11 ∨ top11 = 0x758#11 ∨
            top11 = 0x450#11 ∨ top11 = 0x550#11 ∨ top11 = 0x650#11) :
    decodeA64 (pack_11_5_6_5_5 top11 rm 0#6 rn rd) =
    if top11 == 0x458#11 then some (.addReg rd rn rm)
    else if top11 == 0x658#11 then some (.subReg rd rn rm)
    else if top11 == 0x758#11 then some (.subsReg rd rn rm)
    else if top11 == 0x450#11 then some (.andReg rd rn rm)
    else if top11 == 0x550#11 then some (.orrReg rd rn rm)
    else some (.eorReg rd rn rm) := by
  obtain ⟨hrd, hrn, hop6, hrm, ht11, _, _, ht8, _⟩ := extract_pack_11_5_6_5_5 top11 rm 0#6 rn rd
  unfold decodeA64; dsimp only
  rcases htop with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have hret : (pack_11_5_6_5_5 _ rm 0#6 rn rd).toBitVec.extractLsb' 10 22 ≠ 0x3597c0#22 :=
      bv32_top8_ne_implies_top22_ne (by rw [ht8]; decide)
    simp [hrd, hrn, hop6, hrm, ht11, beq_false_of_ne hret, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_addSubImm (top10 : BitVec 10) (rd rn : A64Reg5) (imm12 : BitVec 12)
    (htop : top10 = 0x244#10 ∨ top10 = 0x344#10 ∨ top10 = 0x3c4#10) :
    decodeA64 (pack_10_12_5_5 top10 imm12 rn rd) =
    if top10 == 0x244#10 then some (.addImm rd rn imm12)
    else if top10 == 0x344#10 then some (.subImm rd rn imm12)
    else some (.subsImm rd rn imm12) := by
  obtain ⟨hrd, hrn, himm, ht10, _, ht8⟩ := extract_pack_10_12_5_5 top10 imm12 rn rd
  unfold decodeA64; dsimp only
  rcases htop with rfl | rfl | rfl <;>
  · have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
    have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
    have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
    have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
    have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
    have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
    have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
    simp [hrd, hrn, himm, ht10, hret, h458, h658, h758, h450, h550, h650, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_logicalImm (top9 : BitVec 9) (rd rn : A64Reg5)
    (immr imms : BitVec 6) (imm : BitVec 64)
    (hbm : decodeBitMask64 1#1 immr imms = some imm)
    (htop : top9 = 0x124#9 ∨ top9 = 0x164#9 ∨ top9 = 0x1a4#9) :
    decodeA64 (pack_9_1_6_6_5_5 top9 1#1 immr imms rn rd) =
    if top9 == 0x124#9 then some (.andImm rd rn imm)
    else if top9 == 0x164#9 then some (.orrImm rd rn imm)
    else some (.eorImm rd rn imm) := by
  obtain ⟨hrd, hrn, himms, himmr, hn, ht9, ht10, ht8⟩ :=
    extract_pack_9_1_6_6_5_5 top9 1#1 immr imms rn rd
  unfold decodeA64; dsimp only
  rcases htop with rfl | rfl | rfl <;>
  · have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
    have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
    have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
    have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
    have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
    have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
    have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
    simp [hrd, hrn, himms, himmr, hn, ht9, ht10, hbm, hret, h458, h658, h758, h450, h550, h650,
      bv5ToReg5_reg5ToBv5]

private theorem decodeA64_shiftReg (op6 : BitVec 6) (rd rn rm : A64Reg5)
    (hop : op6 = 0x08#6 ∨ op6 = 0x09#6) :
    decodeA64 (pack_11_5_6_5_5 0x4d6#11 rm op6 rn rd) =
    if op6 == 0x08#6 then some (.lslReg rd rn rm) else some (.lsrReg rd rn rm) := by
  obtain ⟨hrd, hrn, hop6, hrm, ht11, ht10, ht9, ht8, _⟩ := extract_pack_11_5_6_5_5 0x4d6#11 rm op6 rn rd
  unfold decodeA64; dsimp only
  have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
  rcases hop with rfl | rfl <;>
    simp [hrd, hrn, hop6, hrm, ht11, ht10, ht9, hret, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_lslImm (rd rn : A64Reg5) (shamt : Nat)
    (h1 : 1 ≤ shamt) (h2 : shamt ≤ 63) :
    decodeA64 (pack_10_6_6_5_5 0x34d#10 (BitVec.ofNat 6 (64 - shamt)) (BitVec.ofNat 6 (63 - shamt)) rn rd) =
    some (.lslImm rd rn shamt) := by
  obtain ⟨hrd, hrn, himms, himmr, ht10, ht9, ht8⟩ :=
    extract_pack_10_6_6_5_5 0x34d#10 (BitVec.ofNat 6 (64 - shamt)) (BitVec.ofNat 6 (63 - shamt)) rn rd
  unfold decodeA64; dsimp only
  have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
  have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
  have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
  have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
  have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
  have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
  have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
  have hmr : (BitVec.ofNat 6 (64 - shamt)).toNat = 64 - shamt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hms : (BitVec.ofNat 6 (63 - shamt)).toNat = 63 - shamt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hne63 : ¬ (63 - shamt = 63) := by omega
  have hsucc : 63 - shamt + 1 = 64 - shamt := by omega
  have hpos : 64 - shamt > 0 := by omega
  have hback : 64 - (64 - shamt) = shamt := by omega
  simp [hrd, hrn, himms, himmr, ht10, ht9, hret, h458, h658, h758, h450, h550, h650,
    hmr, hms, hne63, hsucc, hpos, hback, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_lsrImm (rd rn : A64Reg5) (shamt : Nat) (h : shamt ≤ 63) :
    decodeA64 (pack_10_6_6_5_5 0x34d#10 (BitVec.ofNat 6 shamt) 63#6 rn rd) =
    some (.lsrImm rd rn shamt) := by
  obtain ⟨hrd, hrn, himms, himmr, ht10, ht9, ht8⟩ :=
    extract_pack_10_6_6_5_5 0x34d#10 (BitVec.ofNat 6 shamt) 63#6 rn rd
  unfold decodeA64; dsimp only
  have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
  have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
  have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
  have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
  have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
  have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
  have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
  have hmr : (BitVec.ofNat 6 shamt).toNat = shamt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp [hrd, hrn, himms, himmr, ht10, ht9, hret, h458, h658, h758, h450, h550, h650,
    hmr, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_movWide (top9 : BitVec 9) (rd : A64Reg5) (imm16 : BitVec 16)
    (hw : Nat) (hhw : hw < 4) (htop : top9 = 0x1a5#9 ∨ top9 = 0x125#9) :
    decodeA64 (pack_9_2_16_5 top9 (BitVec.ofNat 2 hw) imm16 rd) =
    if top9 == 0x1a5#9 then some (.movz rd imm16 hw) else some (.movn rd imm16 hw) := by
  obtain ⟨hrd, himm, hhwE, ht9, ht8⟩ := extract_pack_9_2_16_5 top9 (BitVec.ofNat 2 hw) imm16 rd
  have hhwNat : (BitVec.ofNat 2 hw).toNat = hw := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hhw
  unfold decodeA64; dsimp only
  rcases htop with rfl | rfl <;>
  · have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
    have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
    have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
    have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
    have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
    have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
    have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
    have h244 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x244#10) (by rw [ht8]; decide))
    have h344 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x344#10) (by rw [ht8]; decide))
    have h3c4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x3c4#10) (by rw [ht8]; decide))
    simp [hrd, himm, hhwE, ht9, hhwNat, hret, h458, h658, h758, h450, h550, h650,
      h244, h344, h3c4, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_csinc (rd rn rm : A64Reg5) (cond : A64Cond) :
    decodeA64 (pack_11_5_4_2_5_5 0x4d4#11 rm (encodeA64Cond cond) 0x1#2 rn rd) =
    some (.csinc rd rn rm cond) := by
  obtain ⟨hrd, hrn, hop2, hcond, hrm, ht11, ht10, ht9, ht8⟩ :=
    extract_pack_11_5_4_2_5_5 0x4d4#11 rm (encodeA64Cond cond) 0x1#2 rn rd
  unfold decodeA64; dsimp only
  have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
  simp [hrd, hrn, hop2, hcond, hrm, ht11, ht10, ht9, hret,
    decodeCond_encodeA64Cond, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_bCond (cond : A64Cond) (imm19 : BitVec 19) :
    decodeA64 (pack_8_19_1_4 0x54#8 imm19 0#1 (encodeA64Cond cond)) =
    some (.bCond cond imm19) := by
  obtain ⟨hc, hb4, himm, ht8⟩ := extract_pack_8_19_1_4 0x54#8 imm19 0#1 (encodeA64Cond cond)
  unfold decodeA64; dsimp only
  have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
  have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
  have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
  have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
  have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
  have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
  have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
  have h244 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x244#10) (by rw [ht8]; decide))
  have h344 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x344#10) (by rw [ht8]; decide))
  have h3c4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x3c4#10) (by rw [ht8]; decide))
  have h124 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x124#9) (by rw [ht8]; decide))
  have h164 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x164#9) (by rw [ht8]; decide))
  have h1a4 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x1a4#9) (by rw [ht8]; decide))
  have h1a5 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x1a5#9) (by rw [ht8]; decide))
  have h125 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x125#9) (by rw [ht8]; decide))
  have h34d := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x34d#10) (by rw [ht8]; decide))
  have h4d6 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d6#11) (by rw [ht8]; decide))
  have h4d4 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d4#11) (by rw [ht8]; decide))
  simp [hc, hb4, himm, ht8, hret, h458, h658, h758, h450, h550, h650,
    h244, h344, h3c4, h124, h164, h1a4, h1a5, h125, h34d, h4d6, h4d4, decodeCond_encodeA64Cond]

private theorem decodeA64_cbz_cbnz (top8 : BitVec 8) (rt : A64Reg5) (imm19 : BitVec 19)
    (htop : top8 = 0xb4#8 ∨ top8 = 0xb5#8) :
    decodeA64 (pack_8_19_5 top8 imm19 rt) =
    if top8 == 0xb4#8 then some (.cbz rt imm19) else some (.cbnz rt imm19) := by
  obtain ⟨hrt, himm, ht8⟩ := extract_pack_8_19_5 top8 imm19 rt
  unfold decodeA64; dsimp only
  rcases htop with rfl | rfl <;>
  · have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
    have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
    have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
    have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
    have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
    have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
    have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
    have h244 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x244#10) (by rw [ht8]; decide))
    have h344 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x344#10) (by rw [ht8]; decide))
    have h3c4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x3c4#10) (by rw [ht8]; decide))
    have h124 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x124#9) (by rw [ht8]; decide))
    have h164 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x164#9) (by rw [ht8]; decide))
    have h1a4 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x1a4#9) (by rw [ht8]; decide))
    have h1a5 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x1a5#9) (by rw [ht8]; decide))
    have h125 := beq_false_of_ne (bv32_top8_ne_implies_top9_ne (c := 0x125#9) (by rw [ht8]; decide))
    have h34d := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x34d#10) (by rw [ht8]; decide))
    have h4d6 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d6#11) (by rw [ht8]; decide))
    have h4d4 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d4#11) (by rw [ht8]; decide))
    simp [hrt, himm, ht8, hret, h458, h658, h758, h450, h550, h650,
      h244, h344, h3c4, h124, h164, h1a4, h1a5, h125, h34d, h4d6, h4d4, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_unsignedLs (top10 : BitVec 10) (rt rn : A64Reg5) (uimm12 : BitVec 12)
    (htop : top10 = 0x0e5#10 ∨ top10 = 0x3e5#10 ∨ top10 = 0x3e4#10) :
    decodeA64 (pack_10_12_5_5 top10 uimm12 rn rt) =
    if top10 == 0x0e5#10 then some (.ldrbU8 rt rn uimm12)
    else if top10 == 0x3e5#10 then some (.ldrU64 rt rn uimm12)
    else some (.strU64 rt rn uimm12) := by
  obtain ⟨hrt, hrn, himm, ht10, ht9, ht8⟩ := extract_pack_10_12_5_5 top10 uimm12 rn rt
  unfold decodeA64; dsimp only
  rcases htop with rfl | rfl | rfl <;>
  · have hret := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3597c0#22) (by rw [ht8]; decide))
    have h458 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x458#11) (by rw [ht8]; decide))
    have h658 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x658#11) (by rw [ht8]; decide))
    have h758 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x758#11) (by rw [ht8]; decide))
    have h450 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x450#11) (by rw [ht8]; decide))
    have h550 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x550#11) (by rw [ht8]; decide))
    have h650 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x650#11) (by rw [ht8]; decide))
    have h4d6 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d6#11) (by rw [ht8]; decide))
    have h4d4 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d4#11) (by rw [ht8]; decide))
    simp [hrt, hrn, himm, ht10, ht9, ht8, hret, h458, h658, h758, h450, h550, h650,
      h4d6, h4d4, bv5ToReg5_reg5ToBv5]

private theorem decodeA64_ret (rn : A64Reg5) :
    decodeA64 (pack_22_5_5 0x3597c0#22 rn 0#5) = some (.ret rn) := by
  obtain ⟨hlow, hrn, ht22, _⟩ := extract_pack_22_5_5 0x3597c0#22 rn 0#5
  unfold decodeA64; dsimp only
  simp [hlow, hrn, ht22, bv5ToReg5_reg5ToBv5]

/-- Universal symbolic roundtrip across ALL 26 `Aarch64PureSem.A64Instr` constructors:
    for ANY `inst : A64Instr` and `w : UInt32`, if `encodeA64Pure inst = some w`, then BOTH
    `decodeA64 w = some inst` AND `fetchDecodeA64 (word32ToLeBytes w) 0 = some inst`. -/
theorem a64Pure_symbolic_roundtrip (inst : A64Instr) (w : UInt32)
    (henc : encodeA64Pure inst = some w) :
    decodeA64 w = some inst ∧ fetchDecodeA64 (word32ToLeBytes w) 0 = some inst := by
  have hdec : decodeA64 w = some inst := by
    cases inst with
    | addReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_dpReg 0x458#11 rd rn rm (by simp)
    | subReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_dpReg 0x658#11 rd rn rm (by simp)
    | subsReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_dpReg 0x758#11 rd rn rm (by simp)
    | addImm rd rn imm12 =>
      injection henc with hw; subst hw
      simpa using decodeA64_addSubImm 0x244#10 rd rn imm12 (by simp)
    | subImm rd rn imm12 =>
      injection henc with hw; subst hw
      simpa using decodeA64_addSubImm 0x344#10 rd rn imm12 (by simp)
    | subsImm rd rn imm12 =>
      injection henc with hw; subst hw
      simpa using decodeA64_addSubImm 0x3c4#10 rd rn imm12 (by simp)
    | andReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_dpReg 0x450#11 rd rn rm (by simp)
    | orrReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_dpReg 0x550#11 rd rn rm (by simp)
    | eorReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_dpReg 0x650#11 rd rn rm (by simp)
    | andImm rd rn imm =>
      unfold encodeA64Pure at henc; dsimp only at henc
      cases hbm : encodeBitMask64 imm with
      | none => rw [hbm] at henc; cases henc
      | some p =>
        rw [hbm] at henc; injection henc with hw; subst hw
        simpa using decodeA64_logicalImm 0x124#9 rd rn p.1 p.2 imm
          (decodeBitMask64_of_encodeBitMask64 hbm) (by simp)
    | orrImm rd rn imm =>
      unfold encodeA64Pure at henc; dsimp only at henc
      cases hbm : encodeBitMask64 imm with
      | none => rw [hbm] at henc; cases henc
      | some p =>
        rw [hbm] at henc; injection henc with hw; subst hw
        simpa using decodeA64_logicalImm 0x164#9 rd rn p.1 p.2 imm
          (decodeBitMask64_of_encodeBitMask64 hbm) (by simp)
    | eorImm rd rn imm =>
      unfold encodeA64Pure at henc; dsimp only at henc
      cases hbm : encodeBitMask64 imm with
      | none => rw [hbm] at henc; cases henc
      | some p =>
        rw [hbm] at henc; injection henc with hw; subst hw
        simpa using decodeA64_logicalImm 0x1a4#9 rd rn p.1 p.2 imm
          (decodeBitMask64_of_encodeBitMask64 hbm) (by simp)
    | lslReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_shiftReg 0x08#6 rd rn rm (by simp)
    | lsrReg rd rn rm =>
      injection henc with hw; subst hw
      simpa using decodeA64_shiftReg 0x09#6 rd rn rm (by simp)
    | lslImm rd rn shamt =>
      unfold encodeA64Pure at henc; dsimp only at henc
      split at henc
      · rename_i hsh; injection henc with hw; subst hw
        exact decodeA64_lslImm rd rn shamt hsh.1 hsh.2
      · cases henc
    | lsrImm rd rn shamt =>
      unfold encodeA64Pure at henc; dsimp only at henc
      split at henc
      · rename_i hsh; injection henc with hw; subst hw
        exact decodeA64_lsrImm rd rn shamt hsh
      · cases henc
    | movz rd imm16 hw =>
      unfold encodeA64Pure at henc; dsimp only at henc
      split at henc
      · rename_i hhw; injection henc with hwEq; subst hwEq
        simpa using decodeA64_movWide 0x1a5#9 rd imm16 hw hhw (by simp)
      · cases henc
    | movn rd imm16 hw =>
      unfold encodeA64Pure at henc; dsimp only at henc
      split at henc
      · rename_i hhw; injection henc with hwEq; subst hwEq
        simpa using decodeA64_movWide 0x125#9 rd imm16 hw hhw (by simp)
      · cases henc
    | csinc rd rn rm cond =>
      injection henc with hw; subst hw
      exact decodeA64_csinc rd rn rm cond
    | bCond cond imm19 =>
      injection henc with hw; subst hw
      exact decodeA64_bCond cond imm19
    | cbz rt imm19 =>
      injection henc with hw; subst hw
      simpa using decodeA64_cbz_cbnz 0xb4#8 rt imm19 (by simp)
    | cbnz rt imm19 =>
      injection henc with hw; subst hw
      simpa using decodeA64_cbz_cbnz 0xb5#8 rt imm19 (by simp)
    | ldrbU8 rt rn uimm12 =>
      injection henc with hw; subst hw
      simpa using decodeA64_unsignedLs 0x0e5#10 rt rn uimm12 (by simp)
    | ldrU64 rt rn uimm12 =>
      injection henc with hw; subst hw
      simpa using decodeA64_unsignedLs 0x3e5#10 rt rn uimm12 (by simp)
    | strU64 rt rn uimm12 =>
      injection henc with hw; subst hw
      simpa using decodeA64_unsignedLs 0x3e4#10 rt rn uimm12 (by simp)
    | ret rn =>
      injection henc with hw; subst hw
      exact decodeA64_ret rn
  refine ⟨hdec, ?_⟩
  unfold fetchDecodeA64
  rw [fetchWord32Le_word32ToLeBytes]
  exact hdec

/-! ## 4. Active AArch64 LAP Extensions (`LapA64ExtInst`, 33 Constructors → 58/58 Rust `A64Inst`) -/

/-- Addressing mode for 64-bit `LDP` / `STP` (mirrors `aarch64_typed.rs::A64PairMode`). -/
inductive LapA64PairMode where
  | signedOffset
  | preIndex
  | postIndex
  deriving DecidableEq, Repr

/-- ARMv8-A 4-bit `CRm` barrier domain option (mirrors `aarch64_typed.rs::A64BarrierOpt`). -/
inductive LapA64BarrierOpt where
  | oshld | oshst | osh | nshld | nshst | nsh | ishld | ishst | ish | ld | st | sy
  deriving DecidableEq, Repr

/-- 4-bit `CRm` encoding of `LapA64BarrierOpt` (rejects reserved `0, 4, 8, 12`). -/
def encodeBarrierOpt : LapA64BarrierOpt → BitVec 4
  | .oshld => 0x1#4 | .oshst => 0x2#4 | .osh   => 0x3#4
  | .nshld => 0x5#4 | .nshst => 0x6#4 | .nsh   => 0x7#4
  | .ishld => 0x9#4 | .ishst => 0xa#4 | .ish   => 0xb#4
  | .ld    => 0xd#4 | .st    => 0xe#4 | .sy    => 0xf#4

/-- Fail-closed 4-bit `CRm` barrier domain decoder. -/
def decodeBarrierOpt (crm : BitVec 4) : Option LapA64BarrierOpt :=
  if crm == 0x1#4 then some .oshld
  else if crm == 0x2#4 then some .oshst
  else if crm == 0x3#4 then some .osh
  else if crm == 0x5#4 then some .nshld
  else if crm == 0x6#4 then some .nshst
  else if crm == 0x7#4 then some .nsh
  else if crm == 0x9#4 then some .ishld
  else if crm == 0xa#4 then some .ishst
  else if crm == 0xb#4 then some .ish
  else if crm == 0xd#4 then some .ld
  else if crm == 0xe#4 then some .st
  else if crm == 0xf#4 then some .sy
  else none

theorem decodeBarrierOpt_encode (opt : LapA64BarrierOpt) :
    decodeBarrierOpt (encodeBarrierOpt opt) = some opt := by
  cases opt <;> rfl

/-- All 33 remaining Rust `crates/noble-isa-lap/src/aarch64_typed.rs::A64Inst` constructors
    (completing 58/58 coverage together with `Aarch64PureSem.A64Instr`). -/
inductive LapA64ExtInst where
  -- Branches & PC-relative (4)
  | b       (imm26 : BitVec 26)
  | bl      (imm26 : BitVec 26)
  | adr     (rd : A64Reg5) (imm21 : BitVec 21)
  | adrp    (rd : A64Reg5) (imm21 : BitVec 21)
  -- Sub-64-bit unsigned-offset loads & stores (6)
  | ldrU8   (rt rn : A64Reg5) (uimm12 : BitVec 12)
  | ldrU16  (rt rn : A64Reg5) (uimm12 : BitVec 12)
  | ldrU32  (rt rn : A64Reg5) (uimm12 : BitVec 12)
  | strU8   (rt rn : A64Reg5) (uimm12 : BitVec 12)
  | strU16  (rt rn : A64Reg5) (uimm12 : BitVec 12)
  | strU32  (rt rn : A64Reg5) (uimm12 : BitVec 12)
  -- Load / Store Pair (2)
  | ldp     (rt1 rt2 rn : A64Reg5) (simm7 : BitVec 7) (mode : LapA64PairMode)
  | stp     (rt1 rt2 rn : A64Reg5) (simm7 : BitVec 7) (mode : LapA64PairMode)
  -- Flag-setting ALU & Shifts & Mul/Div & MOVK (10)
  | addsReg (rd rn rm : A64Reg5)
  | andsReg (rd rn rm : A64Reg5)
  | addsImm (rd rn : A64Reg5) (imm12 : BitVec 12)
  | andsImm (rd rn : A64Reg5) (immr imms : BitVec 6)
  | asrReg  (rd rn rm : A64Reg5)
  | asrImm  (rd rn : A64Reg5) (shamt : BitVec 6)
  | mul     (rd rn rm : A64Reg5)
  | udiv    (rd rn rm : A64Reg5)
  | sdiv    (rd rn rm : A64Reg5)
  | movk    (rd : A64Reg5) (imm16 : BitVec 16) (hw : BitVec 2)
  -- Register branches, exceptions, hints & barriers (11)
  | br      (rn : A64Reg5)
  | blr     (rn : A64Reg5)
  | svc     (imm16 : BitVec 16)
  | hvc     (imm16 : BitVec 16)
  | brk     (imm16 : BitVec 16)
  | nop
  | wfe
  | wfi
  | dmb     (opt : LapA64BarrierOpt)
  | dsb     (opt : LapA64BarrierOpt)
  | isb     (opt : LapA64BarrierOpt)
  deriving DecidableEq, Repr

/-- Operand validity predicate for `LapA64ExtInst` (`imms < 63` on `andsImm`). -/
def ValidLapA64Ext : LapA64ExtInst → Prop
  | .andsImm _ _ _ imms => imms.toNat < 63
  | _ => True

/-- Bit-exact 32-bit ARMv8-A encoder for all 33 `LapA64ExtInst` constructors
    (matches `crates/noble-isa-lap/src/aarch64_typed.rs::encode_word` bit-for-bit). -/
def encodeLapA64Ext : LapA64ExtInst → UInt32
  | .b imm26  => pack_6_26 0x05#6 imm26
  | .bl imm26 => pack_6_26 0x25#6 imm26
  | .adr rd imm21  => pack_1_2_5_19_5 0#1 (imm21.extractLsb' 0 2) 0x10#5 (imm21.extractLsb' 2 19) rd
  | .adrp rd imm21 => pack_1_2_5_19_5 1#1 (imm21.extractLsb' 0 2) 0x10#5 (imm21.extractLsb' 2 19) rd
  | .ldrU8 rt rn uimm12  => pack_10_12_5_5 0x0e5#10 uimm12 rn rt
  | .ldrU16 rt rn uimm12 => pack_10_12_5_5 0x1e5#10 uimm12 rn rt
  | .ldrU32 rt rn uimm12 => pack_10_12_5_5 0x2e5#10 uimm12 rn rt
  | .strU8 rt rn uimm12  => pack_10_12_5_5 0x0e4#10 uimm12 rn rt
  | .strU16 rt rn uimm12 => pack_10_12_5_5 0x1e4#10 uimm12 rn rt
  | .strU32 rt rn uimm12 => pack_10_12_5_5 0x2e4#10 uimm12 rn rt
  | .ldp rt1 rt2 rn simm7 .signedOffset => pack_10_7_5_5_5 0x2a5#10 simm7 rt2 rn rt1
  | .ldp rt1 rt2 rn simm7 .preIndex     => pack_10_7_5_5_5 0x2a7#10 simm7 rt2 rn rt1
  | .ldp rt1 rt2 rn simm7 .postIndex    => pack_10_7_5_5_5 0x2a3#10 simm7 rt2 rn rt1
  | .stp rt1 rt2 rn simm7 .signedOffset => pack_10_7_5_5_5 0x2a4#10 simm7 rt2 rn rt1
  | .stp rt1 rt2 rn simm7 .preIndex     => pack_10_7_5_5_5 0x2a6#10 simm7 rt2 rn rt1
  | .stp rt1 rt2 rn simm7 .postIndex    => pack_10_7_5_5_5 0x2a2#10 simm7 rt2 rn rt1
  | .addsReg rd rn rm => pack_11_5_6_5_5 0x558#11 rm 0#6 rn rd
  | .andsReg rd rn rm => pack_11_5_6_5_5 0x750#11 rm 0#6 rn rd
  | .addsImm rd rn imm12 => pack_10_12_5_5 0x2c4#10 imm12 rn rd
  | .andsImm rd rn immr imms => pack_10_6_6_5_5 0x3c9#10 immr imms rn rd
  | .asrReg rd rn rm => pack_11_5_6_5_5 0x4d6#11 rm 0x0a#6 rn rd
  | .asrImm rd rn shamt => pack_10_6_6_5_5 0x24d#10 shamt 63#6 rn rd
  | .mul rd rn rm  => pack_11_5_6_5_5 0x4d8#11 rm 0x1f#6 rn rd
  | .udiv rd rn rm => pack_11_5_6_5_5 0x4d6#11 rm 0x02#6 rn rd
  | .sdiv rd rn rm => pack_11_5_6_5_5 0x4d6#11 rm 0x03#6 rn rd
  | .movk rd imm16 hw => pack_9_2_16_5 0x1e5#9 hw imm16 rd
  | .br rn  => pack_22_5_5 0x3587c0#22 rn 0#5
  | .blr rn => pack_22_5_5 0x358fc0#22 rn 0#5
  | .svc imm16 => pack_11_16_5 0x6a0#11 imm16 0x01#5
  | .hvc imm16 => pack_11_16_5 0x6a0#11 imm16 0x02#5
  | .brk imm16 => pack_11_16_5 0x6a1#11 imm16 0x00#5
  | .nop => 0xd503201f
  | .wfe => 0xd503205f
  | .wfi => 0xd503207f
  | .dmb opt => pack_20_4_8 0xd5033#20 (encodeBarrierOpt opt) 0xbf#8
  | .dsb opt => pack_20_4_8 0xd5033#20 (encodeBarrierOpt opt) 0x9f#8
  | .isb opt => pack_20_4_8 0xd5033#20 (encodeBarrierOpt opt) 0xdf#8

/-- Independent fail-closed 32-bit ARMv8-A decoder for all 33 `LapA64ExtInst` constructors
    (matches `crates/noble-isa-lap/src/aarch64_typed.rs::decode_word` bit-for-bit). -/
def decodeLapA64Ext (w : UInt32) : Option LapA64ExtInst :=
  let bv : BitVec 32 := w.toBitVec
  let rd     := bv5ToReg5 (bv.extractLsb' 0 5)
  let rn     := bv5ToReg5 (bv.extractLsb' 5 5)
  let rt2    := bv5ToReg5 (bv.extractLsb' 10 5)
  let rm     := bv5ToReg5 (bv.extractLsb' 16 5)
  let imm12  := bv.extractLsb' 10 12
  let imm16  := bv.extractLsb' 5 16
  let hw     := bv.extractLsb' 21 2
  let simm7  := bv.extractLsb' 15 7
  let immr   := bv.extractLsb' 16 6
  let imms   := bv.extractLsb' 10 6
  let top6   := bv.extractLsb' 26 6
  let top9   := bv.extractLsb' 23 9
  let top10  := bv.extractLsb' 22 10
  let top11  := bv.extractLsb' 21 11
  let top20  := bv.extractLsb' 12 20
  let top22  := bv.extractLsb' 10 22
  -- 1. Exact-word hints
  if w == 0xd503201f then some .nop
  else if w == 0xd503205f then some .wfe
  else if w == 0xd503207f then some .wfi
  -- 2. Barriers (DMB, DSB, ISB)
  else if top20 == 0xd5033#20 && bv.extractLsb' 0 8 == 0xbf#8 then
    match decodeBarrierOpt (bv.extractLsb' 8 4) with
    | some opt => some (.dmb opt)
    | none => none
  else if top20 == 0xd5033#20 && bv.extractLsb' 0 8 == 0x9f#8 then
    match decodeBarrierOpt (bv.extractLsb' 8 4) with
    | some opt => some (.dsb opt)
    | none => none
  else if top20 == 0xd5033#20 && bv.extractLsb' 0 8 == 0xdf#8 then
    match decodeBarrierOpt (bv.extractLsb' 8 4) with
    | some opt => some (.isb opt)
    | none => none
  -- 3. Exceptions (SVC, HVC, BRK)
  else if top11 == 0x6a0#11 && bv.extractLsb' 0 5 == 0x01#5 then some (.svc imm16)
  else if top11 == 0x6a0#11 && bv.extractLsb' 0 5 == 0x02#5 then some (.hvc imm16)
  else if top11 == 0x6a1#11 && bv.extractLsb' 0 5 == 0x00#5 then some (.brk imm16)
  -- 4. Register branches (BR, BLR)
  else if top22 == 0x3587c0#22 && bv.extractLsb' 0 5 == 0#5 then some (.br rn)
  else if top22 == 0x358fc0#22 && bv.extractLsb' 0 5 == 0#5 then some (.blr rn)
  -- 5. Unconditional PC-relative branches (B, BL)
  else if top6 == 0x05#6 then some (.b (bv.extractLsb' 0 26))
  else if top6 == 0x25#6 then some (.bl (bv.extractLsb' 0 26))
  -- 6. PC-relative addressing (ADR, ADRP)
  else if bv.extractLsb' 24 5 == 0x10#5 then
    let imm21 : BitVec 21 := (bv.extractLsb' 5 19) ++ (bv.extractLsb' 29 2)
    if bv.extractLsb' 31 1 == 0#1 then some (.adr rd imm21)
    else some (.adrp rd imm21)
  -- 7. Sub-64-bit unsigned-offset loads & stores
  else if top10 == 0x0e5#10 then some (.ldrU8 rd rn imm12)
  else if top10 == 0x1e5#10 then some (.ldrU16 rd rn imm12)
  else if top10 == 0x2e5#10 then some (.ldrU32 rd rn imm12)
  else if top10 == 0x0e4#10 then some (.strU8 rd rn imm12)
  else if top10 == 0x1e4#10 then some (.strU16 rd rn imm12)
  else if top10 == 0x2e4#10 then some (.strU32 rd rn imm12)
  -- 8. Load / Store Pair (64-bit)
  else if top10 == 0x2a5#10 then some (.ldp rd rt2 rn simm7 .signedOffset)
  else if top10 == 0x2a7#10 then some (.ldp rd rt2 rn simm7 .preIndex)
  else if top10 == 0x2a3#10 then some (.ldp rd rt2 rn simm7 .postIndex)
  else if top10 == 0x2a4#10 then some (.stp rd rt2 rn simm7 .signedOffset)
  else if top10 == 0x2a6#10 then some (.stp rd rt2 rn simm7 .preIndex)
  else if top10 == 0x2a2#10 then some (.stp rd rt2 rn simm7 .postIndex)
  -- 9. Flag-setting ALU, ASR, MUL, UDIV, SDIV, MOVK
  else if top11 == 0x558#11 && imms == 0#6 then some (.addsReg rd rn rm)
  else if top11 == 0x750#11 && imms == 0#6 then some (.andsReg rd rn rm)
  else if top10 == 0x2c4#10 then some (.addsImm rd rn imm12)
  else if top10 == 0x3c9#10 then
    if imms.toNat < 63 then some (.andsImm rd rn immr imms) else none
  else if top11 == 0x4d6#11 && imms == 0x0a#6 then some (.asrReg rd rn rm)
  else if top10 == 0x24d#10 && imms == 63#6 then some (.asrImm rd rn immr)
  else if top11 == 0x4d8#11 && imms == 0x1f#6 then some (.mul rd rn rm)
  else if top11 == 0x4d6#11 && imms == 0x02#6 then some (.udiv rd rn rm)
  else if top11 == 0x4d6#11 && imms == 0x03#6 then some (.sdiv rd rn rm)
  else if top9 == 0x1e5#9 then some (.movk rd imm16 hw)
  else none

/-! ### Factored Per-Group Roundtrip Lemmas for All 33 `LapA64ExtInst` Constructors -/

private theorem bv32_top8_ne_implies_top6_ne {bv : BitVec 32} {c : BitVec 6}
    (h : bv.extractLsb' 26 6 ≠ c) : bv.extractLsb' 26 6 ≠ c := h

private theorem bv32_top8_ne_implies_top20_ne {bv : BitVec 32} {c : BitVec 20}
    (h : bv.extractLsb' 24 8 ≠ c.extractLsb' 12 8) : bv.extractLsb' 12 20 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 12 20).extractLsb' 12 8 = bv.extractLsb' 24 8 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 12 + (12 + i) = 24 + i by omega, show 12 + i < 20 by omega]
  rw [← h1, heq]

private theorem bv32_top8_ne_implies_w_ne {w c : UInt32}
    (h : w.toBitVec.extractLsb' 24 8 ≠ c.toBitVec.extractLsb' 24 8) : w ≠ c := by
  intro heq; subst heq; exact h rfl

private theorem bv32_top8_ne_implies_mid5_ne {bv : BitVec 32} {c : BitVec 5}
    (h : (bv.extractLsb' 24 8).extractLsb' 0 5 ≠ c) : bv.extractLsb' 24 5 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 24 8).extractLsb' 0 5 = bv.extractLsb' 24 5 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show i < 8 by omega]
  rw [h1, heq]

private theorem bv32_top8_ne_implies_top6_ne' {bv : BitVec 32} {c : BitVec 6}
    (h : (bv.extractLsb' 24 8).extractLsb' 2 6 ≠ c) : bv.extractLsb' 26 6 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 24 8).extractLsb' 2 6 = bv.extractLsb' 26 6 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 24 + (2 + i) = 26 + i by omega, show 2 + i < 8 by omega]
  rw [h1, heq]

private theorem extract_pack_6_26 (top6 : BitVec 6) (imm26 : BitVec 26) :
    let bv := (pack_6_26 top6 imm26).toBitVec
    bv.extractLsb' 0 26 = imm26 ∧
    bv.extractLsb' 26 6 = top6 := by
  dsimp only [pack_6_26, UInt32.toBitVec_ofBitVec]
  exact ⟨bv_extractLsb'_append_right _ _, bv_extractLsb'_append_left _ _⟩

private theorem extract_pack_1_2_5_19_5 (op : BitVec 1) (immlo : BitVec 2) (mid5 : BitVec 5)
    (immhi : BitVec 19) (rd : A64Reg5) :
    let bv := (pack_1_2_5_19_5 op immlo mid5 immhi rd).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rd ∧
    bv.extractLsb' 5 19 = immhi ∧
    bv.extractLsb' 24 5 = mid5 ∧
    bv.extractLsb' 29 2 = immlo ∧
    bv.extractLsb' 31 1 = op := by
  dsimp only [pack_1_2_5_19_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 19 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 24 5 (by omega), bv_extractLsb'_append_hi _ _ 19 5 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 29 2 (by omega), bv_extractLsb'_append_hi _ _ 24 2 (by omega),
        bv_extractLsb'_append_hi _ _ 5 2 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 31 1 (by omega), bv_extractLsb'_append_hi _ _ 26 1 (by omega),
        bv_extractLsb'_append_hi _ _ 7 1 (by omega), bv_extractLsb'_append_hi _ _ 2 1 (by omega)]
    exact bv_extractLsb'_self _

private theorem extract_pack_10_7_5_5_5 (top10 : BitVec 10) (simm7 : BitVec 7)
    (rt2 rn rt1 : A64Reg5) :
    let bv := (pack_10_7_5_5_5 top10 simm7 rt2 rn rt1).toBitVec
    bv.extractLsb' 0 5 = reg5ToBv5 rt1 ∧
    bv.extractLsb' 5 5 = reg5ToBv5 rn ∧
    bv.extractLsb' 10 5 = reg5ToBv5 rt2 ∧
    bv.extractLsb' 15 7 = simm7 ∧
    bv.extractLsb' 22 10 = top10 ∧
    bv.extractLsb' 24 8 = top10.extractLsb' 2 8 := by
  dsimp only [pack_10_7_5_5_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 5 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 10 5 (by omega), bv_extractLsb'_append_hi _ _ 5 5 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 15 7 (by omega), bv_extractLsb'_append_hi _ _ 10 7 (by omega),
        bv_extractLsb'_append_hi _ _ 5 7 (by omega)]
    exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 22 10 (by omega), bv_extractLsb'_append_hi _ _ 17 10 (by omega),
        bv_extractLsb'_append_hi _ _ 12 10 (by omega), bv_extractLsb'_append_hi _ _ 7 10 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega),
        bv_extractLsb'_append_hi _ _ 14 8 (by omega), bv_extractLsb'_append_hi _ _ 9 8 (by omega)]

private theorem extract_pack_11_16_5 (top11 : BitVec 11) (imm16 : BitVec 16) (low5 : BitVec 5) :
    let bv := (pack_11_16_5 top11 imm16 low5).toBitVec
    bv.extractLsb' 0 5 = low5 ∧
    bv.extractLsb' 5 16 = imm16 ∧
    bv.extractLsb' 21 11 = top11 ∧
    bv.extractLsb' 24 8 = top11.extractLsb' 3 8 := by
  dsimp only [pack_11_16_5, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 5 16 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 21 11 (by omega), bv_extractLsb'_append_hi _ _ 16 11 (by omega)]
    exact bv_extractLsb'_self _
  · rw [bv_extractLsb'_append_hi _ _ 24 8 (by omega), bv_extractLsb'_append_hi _ _ 19 8 (by omega)]

private theorem extract_pack_20_4_8 (top20 : BitVec 20) (crm : BitVec 4) (low8 : BitVec 8) :
    let bv := (pack_20_4_8 top20 crm low8).toBitVec
    bv.extractLsb' 0 8 = low8 ∧
    bv.extractLsb' 8 4 = crm ∧
    bv.extractLsb' 12 20 = top20 := by
  dsimp only [pack_20_4_8, UInt32.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_⟩
  · exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 8 4 (by omega)]; exact bv_extractLsb'_append_right _ _
  · rw [bv_extractLsb'_append_hi _ _ 12 20 (by omega), bv_extractLsb'_append_hi _ _ 4 20 (by omega)]
    exact bv_extractLsb'_self _

private theorem decodeLapA64Ext_hints :
    decodeLapA64Ext (encodeLapA64Ext .nop) = some .nop ∧
    decodeLapA64Ext (encodeLapA64Ext .wfe) = some .wfe ∧
    decodeLapA64Ext (encodeLapA64Ext .wfi) = some .wfi := by
  decide

private theorem decodeLapA64Ext_barriers (opt : LapA64BarrierOpt) :
    decodeLapA64Ext (encodeLapA64Ext (.dmb opt)) = some (.dmb opt) ∧
    decodeLapA64Ext (encodeLapA64Ext (.dsb opt)) = some (.dsb opt) ∧
    decodeLapA64Ext (encodeLapA64Ext (.isb opt)) = some (.isb opt) := by
  cases opt <;> decide

private theorem decodeLapA64Ext_exc (imm16 : BitVec 16) :
    decodeLapA64Ext (encodeLapA64Ext (.svc imm16)) = some (.svc imm16) ∧
    decodeLapA64Ext (encodeLapA64Ext (.hvc imm16)) = some (.hvc imm16) ∧
    decodeLapA64Ext (encodeLapA64Ext (.brk imm16)) = some (.brk imm16) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨hlow, himm, ht11, ht8⟩ := extract_pack_11_16_5 0x6a0#11 imm16 0x01#5
    revert hlow himm ht11 ht8
    generalize pack_11_16_5 0x6a0#11 imm16 0x01#5 = w
    intro hlow himm ht11 ht8
    have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, ht11, hlow, himm,
      Bool.false_and, Bool.and_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨hlow, himm, ht11, ht8⟩ := extract_pack_11_16_5 0x6a0#11 imm16 0x02#5
    revert hlow himm ht11 ht8
    generalize pack_11_16_5 0x6a0#11 imm16 0x02#5 = w
    intro hlow himm ht11 ht8
    have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have hne1 : (0x02#5 == 0x01#5) = false := by decide
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, ht11, hlow, himm, hne1,
      Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨hlow, himm, ht11, ht8⟩ := extract_pack_11_16_5 0x6a1#11 imm16 0x00#5
    revert hlow himm ht11 ht8
    generalize pack_11_16_5 0x6a1#11 imm16 0x00#5 = w
    intro hlow himm ht11 ht8
    have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have hne0 : (0x6a1#11 == 0x6a0#11) = false := by decide
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, ht11, hlow, himm, hne0,
      Bool.false_and, Bool.and_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

private theorem decodeLapA64Ext_br_blr (rn : A64Reg5) :
    decodeLapA64Ext (encodeLapA64Ext (.br rn)) = some (.br rn) ∧
    decodeLapA64Ext (encodeLapA64Ext (.blr rn)) = some (.blr rn) := by
  refine ⟨?_, ?_⟩
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨hlow, hrn, ht22, ht8⟩ := extract_pack_22_5_5 0x3587c0#22 rn 0#5
    revert hlow hrn ht22 ht8
    generalize pack_22_5_5 0x3587c0#22 rn 0#5 = w
    intro hlow hrn ht22 ht8
    have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
    have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, ht22, hlow, hrn,
      Bool.false_and, Bool.and_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      bv5ToReg5_reg5ToBv5]
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨hlow, hrn, ht22, ht8⟩ := extract_pack_22_5_5 0x358fc0#22 rn 0#5
    revert hlow hrn ht22 ht8
    generalize pack_22_5_5 0x358fc0#22 rn 0#5 = w
    intro hlow hrn ht22 ht8
    have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
    have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
    have hnebr : (0x358fc0#22 == 0x3587c0#22) = false := by decide
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, ht22, hlow, hrn, hnebr,
      Bool.false_and, Bool.and_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      bv5ToReg5_reg5ToBv5]

private theorem bv32_top6_ne_implies_top20_ne {bv : BitVec 32} {c : BitVec 20}
    (h : bv.extractLsb' 26 6 ≠ c.extractLsb' 14 6) : bv.extractLsb' 12 20 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 12 20).extractLsb' 14 6 = bv.extractLsb' 26 6 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 12 + (14 + i) = 26 + i by omega, show 14 + i < 20 by omega]
  rw [← h1, heq]

private theorem bv32_top6_ne_implies_top22_ne {bv : BitVec 32} {c : BitVec 22}
    (h : bv.extractLsb' 26 6 ≠ c.extractLsb' 16 6) : bv.extractLsb' 10 22 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 10 22).extractLsb' 16 6 = bv.extractLsb' 26 6 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 10 + (16 + i) = 26 + i by omega, show 16 + i < 22 by omega]
  rw [← h1, heq]

private theorem bv32_top6_ne_implies_top11_ne {bv : BitVec 32} {c : BitVec 11}
    (h : bv.extractLsb' 26 6 ≠ c.extractLsb' 5 6) : bv.extractLsb' 21 11 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 21 11).extractLsb' 5 6 = bv.extractLsb' 26 6 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 21 + (5 + i) = 26 + i by omega, show 5 + i < 11 by omega]
  rw [← h1, heq]

private theorem bv32_top6_ne_implies_w_ne {w c : UInt32}
    (h : w.toBitVec.extractLsb' 26 6 ≠ c.toBitVec.extractLsb' 26 6) : w ≠ c := by
  intro heq; subst heq; exact h rfl

private theorem decodeLapA64Ext_b_bl (imm26 : BitVec 26) :
    decodeLapA64Ext (encodeLapA64Ext (.b imm26)) = some (.b imm26) ∧
    decodeLapA64Ext (encodeLapA64Ext (.bl imm26)) = some (.bl imm26) := by
  refine ⟨?_, ?_⟩
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨himm, ht6⟩ := extract_pack_6_26 0x05#6 imm26
    revert himm ht6
    generalize pack_6_26 0x05#6 imm26 = w
    intro himm ht6
    have hnop := beq_false_of_ne (bv32_top6_ne_implies_w_ne (c := 0xd503201f) (by rw [ht6]; decide))
    have hwfe := beq_false_of_ne (bv32_top6_ne_implies_w_ne (c := 0xd503205f) (by rw [ht6]; decide))
    have hwfi := beq_false_of_ne (bv32_top6_ne_implies_w_ne (c := 0xd503207f) (by rw [ht6]; decide))
    have hbar := beq_false_of_ne (bv32_top6_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht6]; decide))
    have h6a0 := beq_false_of_ne (bv32_top6_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht6]; decide))
    have h6a1 := beq_false_of_ne (bv32_top6_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht6]; decide))
    have hbr  := beq_false_of_ne (bv32_top6_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht6]; decide))
    have hblr := beq_false_of_ne (bv32_top6_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht6]; decide))
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, ht6, himm,
      Bool.false_and, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  · unfold encodeLapA64Ext; dsimp only
    obtain ⟨himm, ht6⟩ := extract_pack_6_26 0x25#6 imm26
    revert himm ht6
    generalize pack_6_26 0x25#6 imm26 = w
    intro himm ht6
    have hnop := beq_false_of_ne (bv32_top6_ne_implies_w_ne (c := 0xd503201f) (by rw [ht6]; decide))
    have hwfe := beq_false_of_ne (bv32_top6_ne_implies_w_ne (c := 0xd503205f) (by rw [ht6]; decide))
    have hwfi := beq_false_of_ne (bv32_top6_ne_implies_w_ne (c := 0xd503207f) (by rw [ht6]; decide))
    have hbar := beq_false_of_ne (bv32_top6_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht6]; decide))
    have h6a0 := beq_false_of_ne (bv32_top6_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht6]; decide))
    have h6a1 := beq_false_of_ne (bv32_top6_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht6]; decide))
    have hbr  := beq_false_of_ne (bv32_top6_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht6]; decide))
    have hblr := beq_false_of_ne (bv32_top6_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht6]; decide))
    have hneb : (0x25#6 == 0x05#6) = false := by decide
    unfold decodeLapA64Ext; dsimp only
    simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, ht6, himm, hneb,
      Bool.false_and, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

private theorem bv32_mid5_ne_implies_w_ne {w c : UInt32}
    (h : w.toBitVec.extractLsb' 24 5 ≠ c.toBitVec.extractLsb' 24 5) : w ≠ c := by
  intro heq; subst heq; exact h rfl

private theorem bv32_mid5_ne_implies_top20_ne {bv : BitVec 32} {c : BitVec 20}
    (h : bv.extractLsb' 24 5 ≠ c.extractLsb' 12 5) : bv.extractLsb' 12 20 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 12 20).extractLsb' 12 5 = bv.extractLsb' 24 5 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 12 + (12 + i) = 24 + i by omega, show 12 + i < 20 by omega]
  rw [← h1, heq]

private theorem bv32_mid5_ne_implies_top22_ne {bv : BitVec 32} {c : BitVec 22}
    (h : bv.extractLsb' 24 5 ≠ c.extractLsb' 14 5) : bv.extractLsb' 10 22 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 10 22).extractLsb' 14 5 = bv.extractLsb' 24 5 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 10 + (14 + i) = 24 + i by omega, show 14 + i < 22 by omega]
  rw [← h1, heq]

private theorem bv32_mid5_ne_implies_top11_ne {bv : BitVec 32} {c : BitVec 11}
    (h : bv.extractLsb' 24 5 ≠ c.extractLsb' 3 5) : bv.extractLsb' 21 11 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 21 11).extractLsb' 3 5 = bv.extractLsb' 24 5 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 21 + (3 + i) = 24 + i by omega, show 3 + i < 11 by omega]
  rw [← h1, heq]

private theorem bv32_mid5_ne_implies_top6_ne {bv : BitVec 32} {c : BitVec 6}
    (h : (bv.extractLsb' 24 5).extractLsb' 2 3 ≠ c.extractLsb' 0 3) : bv.extractLsb' 26 6 ≠ c := by
  intro heq; apply h
  have h1 : (bv.extractLsb' 24 5).extractLsb' 2 3 = (bv.extractLsb' 26 6).extractLsb' 0 3 := by
    ext i hi; simp [BitVec.getElem_extractLsb', show 24 + (2 + i) = 26 + i by omega, show 2 + i < 5 by omega, show i < 6 by omega]
  rw [h1, heq]

private theorem decodeLapA64Ext_adr_adrp (rd : A64Reg5) (imm21 : BitVec 21) :
    decodeLapA64Ext (encodeLapA64Ext (.adr rd imm21)) = some (.adr rd imm21) ∧
    decodeLapA64Ext (encodeLapA64Ext (.adrp rd imm21)) = some (.adrp rd imm21) := by
  have hrecon : (imm21.extractLsb' 2 19) ++ (imm21.extractLsb' 0 2) = imm21 := by
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb', Nat.zero_add]
    split
    · rfl
    · simp only [show 2 + (i - 2) = i by omega]
      exact BitVec.getLsbD_eq_getElem (by omega)
  refine ⟨?_, ?_⟩
  · unfold encodeLapA64Ext decodeLapA64Ext; dsimp only
    obtain ⟨hrd, hhi, hmid, hlo, hop⟩ :=
      extract_pack_1_2_5_19_5 0#1 (imm21.extractLsb' 0 2) 0x10#5 (imm21.extractLsb' 2 19) rd
    have hnop := beq_false_of_ne (bv32_mid5_ne_implies_w_ne (c := 0xd503201f) (by rw [hmid]; decide))
    have hwfe := beq_false_of_ne (bv32_mid5_ne_implies_w_ne (c := 0xd503205f) (by rw [hmid]; decide))
    have hwfi := beq_false_of_ne (bv32_mid5_ne_implies_w_ne (c := 0xd503207f) (by rw [hmid]; decide))
    have hbar := beq_false_of_ne (bv32_mid5_ne_implies_top20_ne (c := 0xd5033#20) (by rw [hmid]; decide))
    have h6a0 := beq_false_of_ne (bv32_mid5_ne_implies_top11_ne (c := 0x6a0#11) (by rw [hmid]; decide))
    have h6a1 := beq_false_of_ne (bv32_mid5_ne_implies_top11_ne (c := 0x6a1#11) (by rw [hmid]; decide))
    have hbr  := beq_false_of_ne (bv32_mid5_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [hmid]; decide))
    have hblr := beq_false_of_ne (bv32_mid5_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [hmid]; decide))
    have hb   := beq_false_of_ne (bv32_mid5_ne_implies_top6_ne (c := 0x05#6) (by rw [hmid]; decide))
    have hbl  := beq_false_of_ne (bv32_mid5_ne_implies_top6_ne (c := 0x25#6) (by rw [hmid]; decide))
    simp [hrd, hhi, hmid, hlo, hop, hrecon, hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl,
      bv5ToReg5_reg5ToBv5]
  · unfold encodeLapA64Ext decodeLapA64Ext; dsimp only
    obtain ⟨hrd, hhi, hmid, hlo, hop⟩ :=
      extract_pack_1_2_5_19_5 1#1 (imm21.extractLsb' 0 2) 0x10#5 (imm21.extractLsb' 2 19) rd
    have hnop := beq_false_of_ne (bv32_mid5_ne_implies_w_ne (c := 0xd503201f) (by rw [hmid]; decide))
    have hwfe := beq_false_of_ne (bv32_mid5_ne_implies_w_ne (c := 0xd503205f) (by rw [hmid]; decide))
    have hwfi := beq_false_of_ne (bv32_mid5_ne_implies_w_ne (c := 0xd503207f) (by rw [hmid]; decide))
    have hbar := beq_false_of_ne (bv32_mid5_ne_implies_top20_ne (c := 0xd5033#20) (by rw [hmid]; decide))
    have h6a0 := beq_false_of_ne (bv32_mid5_ne_implies_top11_ne (c := 0x6a0#11) (by rw [hmid]; decide))
    have h6a1 := beq_false_of_ne (bv32_mid5_ne_implies_top11_ne (c := 0x6a1#11) (by rw [hmid]; decide))
    have hbr  := beq_false_of_ne (bv32_mid5_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [hmid]; decide))
    have hblr := beq_false_of_ne (bv32_mid5_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [hmid]; decide))
    have hb   := beq_false_of_ne (bv32_mid5_ne_implies_top6_ne (c := 0x05#6) (by rw [hmid]; decide))
    have hbl  := beq_false_of_ne (bv32_mid5_ne_implies_top6_ne (c := 0x25#6) (by rw [hmid]; decide))
    simp [hrd, hhi, hmid, hlo, hop, hrecon, hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl,
      bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_subLs (top10 : BitVec 10) (rt rn : A64Reg5) (uimm12 : BitVec 12)
    (htop : top10 = 0x0e5#10 ∨ top10 = 0x1e5#10 ∨ top10 = 0x2e5#10 ∨
            top10 = 0x0e4#10 ∨ top10 = 0x1e4#10 ∨ top10 = 0x2e4#10) :
    decodeLapA64Ext (pack_10_12_5_5 top10 uimm12 rn rt) =
    if top10 == 0x0e5#10 then some (.ldrU8 rt rn uimm12)
    else if top10 == 0x1e5#10 then some (.ldrU16 rt rn uimm12)
    else if top10 == 0x2e5#10 then some (.ldrU32 rt rn uimm12)
    else if top10 == 0x0e4#10 then some (.strU8 rt rn uimm12)
    else if top10 == 0x1e4#10 then some (.strU16 rt rn uimm12)
    else some (.strU32 rt rn uimm12) := by
  obtain ⟨hrt, hrn, himm, ht10, _, ht8⟩ := extract_pack_10_12_5_5 top10 uimm12 rn rt
  unfold decodeLapA64Ext; dsimp only
  rcases htop with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
    have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
    have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
    have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
    have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
    have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
    have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
    simp [hrt, hrn, himm, ht10, hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl, hadr,
      bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_pair (top10 : BitVec 10) (rt1 rt2 rn : A64Reg5) (simm7 : BitVec 7)
    (htop : top10 = 0x2a5#10 ∨ top10 = 0x2a7#10 ∨ top10 = 0x2a3#10 ∨
            top10 = 0x2a4#10 ∨ top10 = 0x2a6#10 ∨ top10 = 0x2a2#10) :
    decodeLapA64Ext (pack_10_7_5_5_5 top10 simm7 rt2 rn rt1) =
    if top10 == 0x2a5#10 then some (.ldp rt1 rt2 rn simm7 .signedOffset)
    else if top10 == 0x2a7#10 then some (.ldp rt1 rt2 rn simm7 .preIndex)
    else if top10 == 0x2a3#10 then some (.ldp rt1 rt2 rn simm7 .postIndex)
    else if top10 == 0x2a4#10 then some (.stp rt1 rt2 rn simm7 .signedOffset)
    else if top10 == 0x2a6#10 then some (.stp rt1 rt2 rn simm7 .preIndex)
    else some (.stp rt1 rt2 rn simm7 .postIndex) := by
  obtain ⟨hrt1, hrn, hrt2, hs7, ht10, ht8⟩ := extract_pack_10_7_5_5_5 top10 simm7 rt2 rn rt1
  unfold decodeLapA64Ext; dsimp only
  rcases htop with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
    have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
    have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
    have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
    have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
    have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
    have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
    simp [hrt1, hrn, hrt2, hs7, ht10, hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl, hadr,
      bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_dp11 (top11 : BitVec 11) (op6 : BitVec 6) (rd rn rm : A64Reg5)
    (htop : (top11 = 0x558#11 ∧ op6 = 0#6) ∨ (top11 = 0x750#11 ∧ op6 = 0#6) ∨
            (top11 = 0x4d6#11 ∧ op6 = 0x0a#6) ∨ (top11 = 0x4d8#11 ∧ op6 = 0x1f#6) ∨
            (top11 = 0x4d6#11 ∧ op6 = 0x02#6) ∨ (top11 = 0x4d6#11 ∧ op6 = 0x03#6)) :
    decodeLapA64Ext (pack_11_5_6_5_5 top11 rm op6 rn rd) =
    if top11 == 0x558#11 then some (.addsReg rd rn rm)
    else if top11 == 0x750#11 then some (.andsReg rd rn rm)
    else if top11 == 0x4d8#11 then some (.mul rd rn rm)
    else if op6 == 0x0a#6 then some (.asrReg rd rn rm)
    else if op6 == 0x02#6 then some (.udiv rd rn rm)
    else some (.sdiv rd rn rm) := by
  obtain ⟨hrd, hrn, hop6, hrm, ht11, ht10, _, ht8, _⟩ := extract_pack_11_5_6_5_5 top11 rm op6 rn rd
  unfold decodeLapA64Ext; dsimp only
  rcases htop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
    have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
    have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
    have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
    have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
    have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
    have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
    have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
    have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
    simp [hrd, hrn, hop6, hrm, ht11, ht10, hnop, hwfe, hwfi, hbar, hbr, hblr, hb, hbl, hadr,
      bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_addsImm (rd rn : A64Reg5) (imm12 : BitVec 12) :
    decodeLapA64Ext (encodeLapA64Ext (.addsImm rd rn imm12)) = some (.addsImm rd rn imm12) := by
  unfold encodeLapA64Ext; dsimp only
  obtain ⟨hrd, hrn, himm, ht10, _, ht8⟩ := extract_pack_10_12_5_5 0x2c4#10 imm12 rn rd
  revert hrd hrn himm ht10 ht8
  generalize pack_10_12_5_5 0x2c4#10 imm12 rn rd = w
  intro hrd hrn himm ht10 ht8
  have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
  have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
  have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
  have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
  have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
  have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
  have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
  have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
  have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
  have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
  have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
  have h0e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e5#10) (by rw [ht8]; decide))
  have h1e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e5#10) (by rw [ht8]; decide))
  have h2e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e5#10) (by rw [ht8]; decide))
  have h0e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e4#10) (by rw [ht8]; decide))
  have h1e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e4#10) (by rw [ht8]; decide))
  have h2e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e4#10) (by rw [ht8]; decide))
  have h2a5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a5#10) (by rw [ht8]; decide))
  have h2a7 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a7#10) (by rw [ht8]; decide))
  have h2a3 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a3#10) (by rw [ht8]; decide))
  have h2a4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a4#10) (by rw [ht8]; decide))
  have h2a6 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a6#10) (by rw [ht8]; decide))
  have h2a2 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a2#10) (by rw [ht8]; decide))
  have h558 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x558#11) (by rw [ht8]; decide))
  have h750 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x750#11) (by rw [ht8]; decide))
  unfold decodeLapA64Ext; dsimp only
  simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl, hadr,
    h0e5, h1e5, h2e5, h0e4, h1e4, h2e4, h2a5, h2a7, h2a3, h2a4, h2a6, h2a2,
    h558, h750, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [ht10, hrd, hrn, himm, beq_self_eq_true, ↓reduceIte, bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_andsImm (rd rn : A64Reg5) (immr imms : BitVec 6)
    (himms : imms.toNat < 63) :
    decodeLapA64Ext (encodeLapA64Ext (.andsImm rd rn immr imms)) = some (.andsImm rd rn immr imms) := by
  unfold encodeLapA64Ext; dsimp only
  obtain ⟨hrd, hrn, hms, hmr, ht10, _, ht8⟩ := extract_pack_10_6_6_5_5 0x3c9#10 immr imms rn rd
  revert hrd hrn hms hmr ht10 ht8
  generalize pack_10_6_6_5_5 0x3c9#10 immr imms rn rd = w
  intro hrd hrn hms hmr ht10 ht8
  have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
  have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
  have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
  have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
  have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
  have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
  have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
  have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
  have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
  have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
  have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
  have h0e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e5#10) (by rw [ht8]; decide))
  have h1e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e5#10) (by rw [ht8]; decide))
  have h2e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e5#10) (by rw [ht8]; decide))
  have h0e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e4#10) (by rw [ht8]; decide))
  have h1e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e4#10) (by rw [ht8]; decide))
  have h2e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e4#10) (by rw [ht8]; decide))
  have h2a5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a5#10) (by rw [ht8]; decide))
  have h2a7 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a7#10) (by rw [ht8]; decide))
  have h2a3 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a3#10) (by rw [ht8]; decide))
  have h2a4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a4#10) (by rw [ht8]; decide))
  have h2a6 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a6#10) (by rw [ht8]; decide))
  have h2a2 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a2#10) (by rw [ht8]; decide))
  have h558 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x558#11) (by rw [ht8]; decide))
  have h750 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x750#11) (by rw [ht8]; decide))
  have h2c4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2c4#10) (by rw [ht8]; decide))
  unfold decodeLapA64Ext; dsimp only
  simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl, hadr,
    h0e5, h1e5, h2e5, h0e4, h1e4, h2e4, h2a5, h2a7, h2a3, h2a4, h2a6, h2a2,
    h558, h750, h2c4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [ht10, hrd, hrn, hms, hmr, himms, beq_self_eq_true, ↓reduceIte, bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_asrImm (rd rn : A64Reg5) (shamt : BitVec 6) :
    decodeLapA64Ext (encodeLapA64Ext (.asrImm rd rn shamt)) = some (.asrImm rd rn shamt) := by
  unfold encodeLapA64Ext; dsimp only
  obtain ⟨hrd, hrn, hms, hmr, ht10, _, ht8⟩ := extract_pack_10_6_6_5_5 0x24d#10 shamt 63#6 rn rd
  revert hrd hrn hms hmr ht10 ht8
  generalize pack_10_6_6_5_5 0x24d#10 shamt 63#6 rn rd = w
  intro hrd hrn hms hmr ht10 ht8
  have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
  have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
  have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
  have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
  have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
  have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
  have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
  have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
  have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
  have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
  have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
  have h0e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e5#10) (by rw [ht8]; decide))
  have h1e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e5#10) (by rw [ht8]; decide))
  have h2e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e5#10) (by rw [ht8]; decide))
  have h0e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e4#10) (by rw [ht8]; decide))
  have h1e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e4#10) (by rw [ht8]; decide))
  have h2e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e4#10) (by rw [ht8]; decide))
  have h2a5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a5#10) (by rw [ht8]; decide))
  have h2a7 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a7#10) (by rw [ht8]; decide))
  have h2a3 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a3#10) (by rw [ht8]; decide))
  have h2a4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a4#10) (by rw [ht8]; decide))
  have h2a6 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a6#10) (by rw [ht8]; decide))
  have h2a2 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a2#10) (by rw [ht8]; decide))
  have h558 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x558#11) (by rw [ht8]; decide))
  have h750 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x750#11) (by rw [ht8]; decide))
  have h2c4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2c4#10) (by rw [ht8]; decide))
  have h3c9 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x3c9#10) (by rw [ht8]; decide))
  have h4d6 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d6#11) (by rw [ht8]; decide))
  unfold decodeLapA64Ext; dsimp only
  simp only [hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl, hadr,
    h0e5, h1e5, h2e5, h0e4, h1e4, h2e4, h2a5, h2a7, h2a3, h2a4, h2a6, h2a2,
    h558, h750, h2c4, h3c9, h4d6, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [ht10, hrd, hrn, hms, hmr, Bool.and_true, beq_self_eq_true, ↓reduceIte,
    bv5ToReg5_reg5ToBv5]

private theorem decodeLapA64Ext_movk (rd : A64Reg5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decodeLapA64Ext (encodeLapA64Ext (.movk rd imm16 hw)) = some (.movk rd imm16 hw) := by
  unfold encodeLapA64Ext decodeLapA64Ext; dsimp only
  obtain ⟨hrd, himm, hhw, ht9, ht8⟩ := extract_pack_9_2_16_5 0x1e5#9 hw imm16 rd
  have hnop := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503201f) (by rw [ht8]; decide))
  have hwfe := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503205f) (by rw [ht8]; decide))
  have hwfi := beq_false_of_ne (bv32_top8_ne_implies_w_ne (c := 0xd503207f) (by rw [ht8]; decide))
  have hbar := beq_false_of_ne (bv32_top8_ne_implies_top20_ne (c := 0xd5033#20) (by rw [ht8]; decide))
  have h6a0 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a0#11) (by rw [ht8]; decide))
  have h6a1 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x6a1#11) (by rw [ht8]; decide))
  have hbr  := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x3587c0#22) (by rw [ht8]; decide))
  have hblr := beq_false_of_ne (bv32_top8_ne_implies_top22_ne (c := 0x358fc0#22) (by rw [ht8]; decide))
  have hb   := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x05#6) (by rw [ht8]; decide))
  have hbl  := beq_false_of_ne (bv32_top8_ne_implies_top6_ne' (c := 0x25#6) (by rw [ht8]; decide))
  have hadr := beq_false_of_ne (bv32_top8_ne_implies_mid5_ne (c := 0x10#5) (by rw [ht8]; decide))
  have h0e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e5#10) (by rw [ht8]; decide))
  have h1e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e5#10) (by rw [ht8]; decide))
  have h2e5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e5#10) (by rw [ht8]; decide))
  have h0e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x0e4#10) (by rw [ht8]; decide))
  have h1e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x1e4#10) (by rw [ht8]; decide))
  have h2e4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2e4#10) (by rw [ht8]; decide))
  have h2a5 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a5#10) (by rw [ht8]; decide))
  have h2a7 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a7#10) (by rw [ht8]; decide))
  have h2a3 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a3#10) (by rw [ht8]; decide))
  have h2a4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a4#10) (by rw [ht8]; decide))
  have h2a6 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a6#10) (by rw [ht8]; decide))
  have h2a2 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2a2#10) (by rw [ht8]; decide))
  have h558 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x558#11) (by rw [ht8]; decide))
  have h750 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x750#11) (by rw [ht8]; decide))
  have h2c4 := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x2c4#10) (by rw [ht8]; decide))
  have h3c9 := beq_false_of_ne (bv32_top9_ne_implies_top10_ne (c := 0x3c9#10) (by rw [ht9]; decide))
  have h4d6 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d6#11) (by rw [ht8]; decide))
  have h24d := beq_false_of_ne (bv32_top8_ne_implies_top10_ne (c := 0x24d#10) (by rw [ht8]; decide))
  have h4d8 := beq_false_of_ne (bv32_top8_ne_implies_top11_ne (c := 0x4d8#11) (by rw [ht8]; decide))
  simp [hrd, himm, hhw, ht9, hnop, hwfe, hwfi, hbar, h6a0, h6a1, hbr, hblr, hb, hbl, hadr,
    h0e5, h1e5, h2e5, h0e4, h1e4, h2e4, h2a5, h2a7, h2a3, h2a4, h2a6, h2a2,
    h558, h750, h2c4, h3c9, h4d6, h24d, h4d8, bv5ToReg5_reg5ToBv5]

/-- Universal symbolic encode/decode roundtrip across ALL 33 `LapA64ExtInst` constructors
    (completing 58/58 Rust `A64Inst` coverage). -/
theorem lapA64Ext_symbolic_roundtrip (inst : LapA64ExtInst) (hvalid : ValidLapA64Ext inst) :
    decodeLapA64Ext (encodeLapA64Ext inst) = some inst := by
  cases inst with
  | b imm26 => exact (decodeLapA64Ext_b_bl imm26).1
  | bl imm26 => exact (decodeLapA64Ext_b_bl imm26).2
  | adr rd imm21 => exact (decodeLapA64Ext_adr_adrp rd imm21).1
  | adrp rd imm21 => exact (decodeLapA64Ext_adr_adrp rd imm21).2
  | ldrU8 rt rn uimm12 => simpa [encodeLapA64Ext] using decodeLapA64Ext_subLs 0x0e5#10 rt rn uimm12 (by simp)
  | ldrU16 rt rn uimm12 => simpa [encodeLapA64Ext] using decodeLapA64Ext_subLs 0x1e5#10 rt rn uimm12 (by simp)
  | ldrU32 rt rn uimm12 => simpa [encodeLapA64Ext] using decodeLapA64Ext_subLs 0x2e5#10 rt rn uimm12 (by simp)
  | strU8 rt rn uimm12 => simpa [encodeLapA64Ext] using decodeLapA64Ext_subLs 0x0e4#10 rt rn uimm12 (by simp)
  | strU16 rt rn uimm12 => simpa [encodeLapA64Ext] using decodeLapA64Ext_subLs 0x1e4#10 rt rn uimm12 (by simp)
  | strU32 rt rn uimm12 => simpa [encodeLapA64Ext] using decodeLapA64Ext_subLs 0x2e4#10 rt rn uimm12 (by simp)
  | ldp rt1 rt2 rn simm7 mode =>
    cases mode
    · simpa [encodeLapA64Ext] using decodeLapA64Ext_pair 0x2a5#10 rt1 rt2 rn simm7 (by simp)
    · simpa [encodeLapA64Ext] using decodeLapA64Ext_pair 0x2a7#10 rt1 rt2 rn simm7 (by simp)
    · simpa [encodeLapA64Ext] using decodeLapA64Ext_pair 0x2a3#10 rt1 rt2 rn simm7 (by simp)
  | stp rt1 rt2 rn simm7 mode =>
    cases mode
    · simpa [encodeLapA64Ext] using decodeLapA64Ext_pair 0x2a4#10 rt1 rt2 rn simm7 (by simp)
    · simpa [encodeLapA64Ext] using decodeLapA64Ext_pair 0x2a6#10 rt1 rt2 rn simm7 (by simp)
    · simpa [encodeLapA64Ext] using decodeLapA64Ext_pair 0x2a2#10 rt1 rt2 rn simm7 (by simp)
  | addsReg rd rn rm => simpa [encodeLapA64Ext] using decodeLapA64Ext_dp11 0x558#11 0#6 rd rn rm (by simp)
  | andsReg rd rn rm => simpa [encodeLapA64Ext] using decodeLapA64Ext_dp11 0x750#11 0#6 rd rn rm (by simp)
  | addsImm rd rn imm12 => exact decodeLapA64Ext_addsImm rd rn imm12
  | andsImm rd rn immr imms => exact decodeLapA64Ext_andsImm rd rn immr imms hvalid
  | asrReg rd rn rm => simpa [encodeLapA64Ext] using decodeLapA64Ext_dp11 0x4d6#11 0x0a#6 rd rn rm (by simp)
  | asrImm rd rn shamt => exact decodeLapA64Ext_asrImm rd rn shamt
  | mul rd rn rm => simpa [encodeLapA64Ext] using decodeLapA64Ext_dp11 0x4d8#11 0x1f#6 rd rn rm (by simp)
  | udiv rd rn rm => simpa [encodeLapA64Ext] using decodeLapA64Ext_dp11 0x4d6#11 0x02#6 rd rn rm (by simp)
  | sdiv rd rn rm => simpa [encodeLapA64Ext] using decodeLapA64Ext_dp11 0x4d6#11 0x03#6 rd rn rm (by simp)
  | movk rd imm16 hw => exact decodeLapA64Ext_movk rd imm16 hw
  | br rn => exact (decodeLapA64Ext_br_blr rn).1
  | blr rn => exact (decodeLapA64Ext_br_blr rn).2
  | svc imm16 => exact (decodeLapA64Ext_exc imm16).1
  | hvc imm16 => exact (decodeLapA64Ext_exc imm16).2.1
  | brk imm16 => exact (decodeLapA64Ext_exc imm16).2.2
  | nop => exact decodeLapA64Ext_hints.1
  | wfe => exact decodeLapA64Ext_hints.2.1
  | wfi => exact decodeLapA64Ext_hints.2.2
  | dmb opt => exact (decodeLapA64Ext_barriers opt).1
  | dsb opt => exact (decodeLapA64Ext_barriers opt).2.1
  | isb opt => exact (decodeLapA64Ext_barriers opt).2.2

/-- Byte-level fetch + decode roundtrip for all 33 `LapA64ExtInst` constructors. -/
theorem lapA64Ext_bytes_roundtrip (inst : LapA64ExtInst) (hvalid : ValidLapA64Ext inst) :
    (match fetchWord32Le (word32ToLeBytes (encodeLapA64Ext inst)) 0 with
     | some w => decodeLapA64Ext w
     | none => none) = some inst := by
  rw [fetchWord32Le_word32ToLeBytes]
  exact lapA64Ext_symbolic_roundtrip inst hvalid

/-! ## 5. Fail-Closed Negative Controls, Rust LAP Inventory & Master Certificate -/

/-- Fail-closed negative controls for x86-64 / VEX2 / EVEX-512 decoders:
    1. Invalid EVEX `p0` reserved bits (`0x00` instead of `0x10`).
    2. Invalid EVEX `p1` bit 2 = 0 (must be 1).
    3. Invalid EVEX `p2` non-512-bit / bad `V'` (`0x00` instead of `0x48`).
    4. Architecturally forbidden EVEX zeroing-masking with `k0` (`#UD`).
    5. Non-canonical 3-byte VEX (`0xC4`) where 2-byte VEX (`0xC5`) applies.
    6. Truncated VEX2 (`[0xc5]` and `[0xc5, 0xf8]`).
    7. Truncated EVEX (`[0x62, 0xf1, 0xfd]`). -/
theorem lap_x86_negative_controls :
    decodeLapX86Ext [0x62, 0xe1, 0xfd, 0x48, 0xdb, 0xc0] = none ∧
    decodeLapX86Ext [0x62, 0xf1, 0xf9, 0x48, 0xdb, 0xc0] = none ∧
    decodeLapX86Ext [0x62, 0xf1, 0xfd, 0x08, 0xdb, 0xc0] = none ∧
    decodeLapX86Ext [0x62, 0xf1, 0x7f, 0xc8, 0x6f, 0x04, 0x07] = none ∧
    decodeLapX86Ext [0xc4, 0xe1, 0x7d, 0xef, 0xc0] = none ∧
    decodeLapX86Ext [0xc5] = none ∧
    decodeLapX86Ext [0xc5, 0xf8] = none ∧
    decodeLapX86Ext [0x62, 0xf1, 0xfd] = none := by
  decide

/-- Fail-closed negative controls for AArch64 (`decodeA64` and `decodeLapA64Ext`):
    1. All-zero word `0x00000000` rejected by both decoders.
    2. All-ones word `0xffffffff` rejected by both decoders.
    3. Invalid condition code `cond = 0xf` (`B.NV` `0x5400000f`, `CSINC` `0x9a9ff7e9`) rejected.
    4. Reserved barrier `CRm = 0x0` (`0xd50330bf`) rejected.
    5. Invalid `andsImm` with `imms = 63` (`0xf240fc20`) rejected. -/
theorem lap_a64_negative_controls :
    decodeA64 0x00000000 = none ∧
    decodeA64 0xffffffff = none ∧
    decodeLapA64Ext 0x00000000 = none ∧
    decodeLapA64Ext 0xffffffff = none ∧
    decodeCond 0xf#4 = none ∧
    decodeA64 0x5400000f = none ∧
    decodeA64 0x9a9ff7e9 = none ∧
    decodeLapA64Ext 0xd50330bf = none ∧
    decodeLapA64Ext 0xf240fc20 = none := by
  decide

/-- Exact CamelCase Rust `RegAllocInst` base variant inventory (27/27 base `X86Inst` constructors). -/
def coveredX86BaseTags : List String :=
  [ "PushReg", "PopReg", "MovRR", "MovImm64", "MovImm32Z", "MovImm32S", "XorSelf32",
    "AluRR", "AluRI8", "AluRI32", "ImulRR", "ShiftCl", "ShiftImm8",
    "CmpRR", "CmpRI8", "CmpRI32", "TestSelf", "IncReg", "SetccAl", "MovzxAl",
    "LoadSpill", "StoreSpill", "LoadMemIdx", "StoreMemIdx",
    "JccRel32", "JmpRel32", "Ret" ]

/-- Exact CamelCase Rust `RegAllocInst`/`SuperoptTypedInst`/`Avx2TypedInst` extension inventory
    (30 extension constructors: 20 `RegAllocInst` ext + 5 VEX2/AVX2 + 5 EVEX-512 AVX-512BW). -/
def coveredX86ExtTags : List String :=
  [ "CallRel32", "JccRel8", "JmpRel8", "Int3",
    "Bswap16Reg", "Bswap32Reg", "Bswap64Reg",
    "LoadSpillNeg128", "StoreSpillNeg128", "LoadSpill32", "StoreSpill32",
    "ShiftOne", "LoadMemDisp", "StoreMemDisp",
    "LoadMemIdxSubForcedRex", "StoreMemIdxSubForcedRex",
    "LoadMemIdxSubCompact", "StoreMemIdxSubCompact",
    "CmpSpillImm8", "CmpSpillImm32",
    "Vzeroupper", "VmovdquLoad", "VmovdquStore", "Vpxor", "Vpaddd",
    "Vmovdqu8ZmmLoadIdx", "VpandqZmm", "VpshufbZmm", "VptestmbZmm", "VpcmpeqbZmm" ]

/-- Exact CamelCase Rust `A64Inst` inventory mirrored by `Aarch64PureSem.A64Instr` (26 constructors). -/
def coveredA64PureTags : List String :=
  [ "AddReg", "SubReg", "SubsReg",
    "AddImm", "SubImm", "SubsImm",
    "AndReg", "OrrReg", "EorReg",
    "AndImm", "OrrImm", "EorImm",
    "LslReg", "LsrReg", "LslImm", "LsrImm",
    "Movz", "Movn", "Csinc",
    "BCond", "Cbz", "Cbnz",
    "LdrU8", "LdrU64", "StrU64", "Ret" ]

/-- Exact CamelCase Rust `A64Inst` inventory covered by `LapA64ExtInst` (33 constructors;
    union with `coveredA64PureTags` covers 58/58 Rust `A64Inst` constructors). -/
def coveredA64ExtTags : List String :=
  [ "B", "Bl", "Adr", "Adrp",
    "LdrU8", "LdrU16", "LdrU32", "StrU8", "StrU16", "StrU32",
    "Ldp", "Stp",
    "AddsReg", "AndsReg", "AddsImm", "AndsImm",
    "AsrReg", "AsrImm", "Mul", "Udiv", "Sdiv", "Movk",
    "Br", "Blr", "Svc", "Hvc", "Brk",
    "Nop", "Wfe", "Wfi", "Dmb", "Dsb", "Isb" ]

/-- Exact inventory cardinality witnesses. -/
theorem lap_inventory_counts :
    coveredX86BaseTags.length = 27 ∧
    coveredX86ExtTags.length = 30 ∧
    coveredA64PureTags.length = 26 ∧
    coveredA64ExtTags.length = 33 := by
  decide

/-- Master Symbolic LAP Roundtrip Certificate bundling:
    1. Universal roundtrip over all 27 base `X86_64RegAllocSem.X86Inst` constructors,
    2. RIP-relative `jmpRel32`/`jccRel32` target preservation & `sext32` preservation,
    3. Universal roundtrip over all 30 `LapX86ExtInst` constructors (47/47 `RegAllocInst` + VEX2 + EVEX-512),
    4. Universal roundtrip over all 26 `Aarch64PureSem.A64Instr` constructors (word + LE bytes),
    5. Universal roundtrip over all 33 `LapA64ExtInst` constructors (58/58 Rust `A64Inst`),
    6. Fail-closed negative controls on both x86-64/VEX/EVEX and AArch64. -/
theorem noble_lap_symbolic_roundtrip_master_certificate :
    (∀ inst : X86Inst, ValidX86BaseInst inst →
      decodePrefix (encodeInst inst) = some (inst, (encodeInst inst).length)) ∧
    (∀ inst : LapX86ExtInst, ValidLapX86Ext inst →
      decodeLapX86Ext (encodeLapX86Ext inst) = some inst) ∧
    (∀ (inst : A64Instr) (w : UInt32), encodeA64Pure inst = some w →
      decodeA64 w = some inst ∧ fetchDecodeA64 (word32ToLeBytes w) 0 = some inst) ∧
    (∀ inst : LapA64ExtInst, ValidLapA64Ext inst →
      decodeLapA64Ext (encodeLapA64Ext inst) = some inst) ∧
    (∀ imm32 : BitVec 32, (BitVec.signExtend 64 imm32).toInt = imm32.toInt) ∧
    (decodeLapX86Ext [0x62, 0xe1, 0xfd, 0x48, 0xdb, 0xc0] = none ∧
     decodeLapX86Ext [0x62, 0xf1, 0x7f, 0xc8, 0x6f, 0x04, 0x07] = none ∧
     decodeLapX86Ext [0xc5] = none ∧
     decodeA64 0x00000000 = none ∧
     decodeA64 0xffffffff = none ∧
     decodeA64 0x5400000f = none ∧
     decodeLapA64Ext 0x00000000 = none ∧
     decodeLapA64Ext 0xffffffff = none) :=
  ⟨x86Base_symbolic_roundtrip,
   lapX86Ext_symbolic_roundtrip,
   a64Pure_symbolic_roundtrip,
   lapA64Ext_symbolic_roundtrip,
   sext32_toInt_eq,
   ⟨lap_x86_negative_controls.1,
    lap_x86_negative_controls.2.2.2.1,
    lap_x86_negative_controls.2.2.2.2.2.1,
    lap_a64_negative_controls.1,
    lap_a64_negative_controls.2.1,
    lap_a64_negative_controls.2.2.2.2.2.1,
    lap_a64_negative_controls.2.2.1,
    lap_a64_negative_controls.2.2.2.1⟩⟩

end NobleLapSymbolicRoundtrip
