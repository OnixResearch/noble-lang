import NobleNativeRefineExt
import NobleNativeRefineWalk
import X86_64Avx2Sem

/-!
# Extended `NobleNativeRefine` Decoder, Symbolic `loadBE`/`storeBE`, Linked `call_sw` & Closed-Form `validateBound_run` (`NobleNativeRefineExt2`)

Non-breaking extension to `NobleNativeRefine` / `NobleNativeRefineExt` closing the remaining
decoder, big-endian, linked `call_sw`, and closed-form fuel gaps in pure Lean 4.35:

1. **Exact x86-64 Byte Decoder & Machine Layer (`Ext2Inst`, `encodeExt2Inst`, `decodeExt2Inst`):**
   - `imul r64, r64, imm32` (`0x48+RB 0x69 /r id`) AND memory-source
     `imul r64, [base+disp], imm32` (`0x48+RB 0x69 modrm_mem id`)
   - `rol r64, imm8` (`0x48+B 0xC1 /0 ib`) AND `rol r64, cl` (`0x48+B 0xD3 /0`)
   - Complete 32-bit zero-extending ALU ops: `add32`, `sub32`, `and32`, `or32`, `xor32`,
     **`shl32Imm8`** (`[REX] 0xC1 /4 ib`), **`shr32Imm8`** (`[REX] 0xC1 /5 ib`),
     **`shl32Cl`** (`[REX] 0xD3 /4`), **`shr32Cl`** (`[REX] 0xD3 /5`), each with
     proved upper-32-bit zero-extension (`(res >>> 32) = 0#64`)
   - `bswap r32` (`[0x41] 0x0F 0xC8+rd`) AND `bswap r64` (`0x48/0x49 0x0F 0xC8+rd`)
   - AVX2 lane match: **`vpcmpeqb ymm, ymm, ymm`** (`VEX.256.66.0F.WIG 74 /r`) AND
     **`vpmovmskb r32/r64, ymm`** (`VEX.256.66.0F.WIG D7 /r`) alongside `vmovdquLoad`,
     `vmovdquStore`, and `vzeroupper`, with exact 32-lane match bitmask theorem
   - Linked `callRel32` (`0xE8 rel32`) and all base `X86_64ScalarSuperoptSem.Inst` instructions
   - Every encoding has a factored top-level `private theorem` roundtrip (8 MiB `nanoda_bin`
     stack safe) and bit-exact `llvm-mc 21.1.8 --triple=x86_64 --disassemble` parity.

2. **Symbolic `loadBE`/`storeBE` (`mov`+`bswap`) & Linked `call_sw` (`CalleeRegionContract`):**
   - `CalleeRegionContract` carries **concrete** `peakStackFn : Nat → Nat` and
     `stepBoundFn : Nat → Nat` (NEVER unconstrained existentials `∃ peakFn` or `∃ N`!)
   - Symbolic execution (`Sym2State`, `sym2Step`) matches `mov`+`bswap` sequences to
     `loadBE32`/`loadBE64` and `bswap`+`mov` sequences to `storeBE32`/`storeBE64`, and steps
     across verified `call_sw` sites with caller stack headroom check
     `callerFrame + 8 + c.peakStackFn S ≤ a.sp.toNat`, full SysV caller-saved havoc,
     callee-saved preservation, and exact `1 + c.stepBoundFn S + 1` inclusive cost.

3. **Closed-Form `validateBound_run` (`ResourceUnit.InclusiveNativeInstructions`):**
   - Eliminates existential `∃ N` fuel completely: statically derives
     `derivedInclusiveBound P S` (`ResourceUnit.InclusiveNativeInstructions`) and
     `derivedPeakStack P S`, proving deterministic termination, exact return value `rax`,
     explicit non-default `stackMem0` return address, `ExtHeapFootprint` & read-only region
     preservation, and System V callee-saved & `rsp` restoration.

4. **Constructive Non-Vacuity Witnesses & Fail-Closed Negative Controls:**
   - Witness 1: `imul [rdi+8], imm32` + `rol imm8/cl` + all 7 32-bit zero-extending ALU/shift ops
   - Witness 2: `loadBE64` (`mov`+`bswap64`) + `storeBE32` (`bswap32`+`mov`) wire framing
   - Witness 3: AVX2 `vmovdqu` + `vpcmpeqb` + `vpmovmskb` + `vzeroupper` 32-byte lane match
   - Witness 4: Linked `call_sw` caller → `CalleeRegionContract` callee with concrete `peakStackFn`
     and `stepBoundFn`, verified by `validateBound_run`
   - Negative Controls 1–5: stack-headroom overflow, omitted `bswap64` on `loadBE64`, stale-flag
     consumption after `rol64Cl`/`shl32Imm8`/`vpmovmskb`, read-only `storeBE32` fault, and
     mismatched `call_sw` target rejection.

Zero core types (`Region`, `Layout`, `Call`, `Cpu`, `Mem`, `X86Flags`, `Gpr`, `AluOp`, `ShiftOp`,
`CondCode`, `RegFile`, `Buf`, `FinalMem`, `Returned`, `ImageBound`) are re-declared here.
Axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native axioms).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleNativeExt2

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le evalAluOp evalShiftOp evalCond
  flagsOfSub flagsOfTest u32ToLeBytes leBytesToU32 applyRel32)
open X86_64ScalarSuperoptSem (W Address Width Inst)
open NobleNative (Layout Region Call Cpu Buf w apart locate total disjoint valid entry
  put requireB arith save inFrame readSlot effective loadBytes writeBytes loadAt storeAt
  callerVisibleMem w_toNat writeBytes_size writeBytes_get_of_lt writeBytes_get_of_le
  writeBytes_get_written loadBytes_congr_on roundtrip8 preserve locate_range)
open NobleNativeExt (ExtAlu32Op ExtDispKind ExtHeapFootprint ExtYmmFile
  bswap32 bswap64 rol64 imulImm32 evalAlu32 evalAlu32_upper_zero bswap32_upper_zero
  bswap32_involution bswap64_involution loadBE32 loadBE64 storeBE32 storeBE64
  locateIdx offsetRegionIdx locateIdx_snd locateIdx_range writeBytes_footprint
  regionsWritable encodeVex256 encodeDispTail decodeDispTail
  ymmIsExt ymmLow3 ymmEnc ymmOfExtLow3 loadBytes256 writeBytes256
  loadBytes256_writeBytes256_roundtrip writeBytes256_footprint)
open X86_64Avx2Sem (Ymm YmmReg getLane8 ofLaneFn getLane8_ofLaneFn
  avx2Pcmpeqb avx2Pmovmskb avx2PmovmskbAux getLsbD_avx2PmovmskbAux)

/-! ============================================================================
    SECTION 1: 32-Bit Zero-Extending Shifts & AVX2 Lane-Match Semantics
    ============================================================================ -/

/-- Exact x86-64 32-bit shift-left (`shl r32, imm8/cl`), count masked mod 32,
    zero-extending bits 32..63 of the 64-bit destination register. -/
def shl32 (v : W) (n : Nat) : W :=
  (v.setWidth 32 <<< (n % 32)).setWidth 64

/-- Exact x86-64 32-bit logical shift-right (`shr r32, imm8/cl`), count masked mod 32,
    zero-extending bits 32..63 of the 64-bit destination register. -/
def shr32 (v : W) (n : Nat) : W :=
  (v.setWidth 32 >>> (n % 32)).setWidth 64

private theorem zext32_upper_zero2 (v : BitVec 32) : (v.setWidth 64 >>> (32 : Nat)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases hlt : 32 + i < 64
  · simp [hlt]
  · simp [hlt]

theorem shl32_upper_zero (v : W) (n : Nat) : (shl32 v n >>> (32 : Nat)) = 0#64 :=
  zext32_upper_zero2 _

theorem shr32_upper_zero (v : W) (n : Nat) : (shr32 v n >>> (32 : Nat)) = 0#64 :=
  zext32_upper_zero2 _

/-- Complete 32-bit zero-extending binary ALU enum covering all 7 ops (`add`, `sub`, `and`, `or`,
    `xor`, `shl`, `shr`). -/
inductive Ext2Alu32Op where
  | add32 | sub32 | and32 | or32 | xor32 | shl32 | shr32
  deriving DecidableEq, Repr

def evalExt2Alu32 : Ext2Alu32Op → W → W → W
  | .add32, x, y => evalAlu32 .add32 x y
  | .sub32, x, y => evalAlu32 .sub32 x y
  | .and32, x, y => evalAlu32 .and32 x y
  | .or32,  x, y => evalAlu32 .or32  x y
  | .xor32, x, y => evalAlu32 .xor32 x y
  | .shl32, x, y => shl32 x y.toNat
  | .shr32, x, y => shr32 x y.toNat

theorem evalExt2Alu32_upper_zero (op : Ext2Alu32Op) (x y : W) :
    (evalExt2Alu32 op x y >>> (32 : Nat)) = 0#64 := by
  cases op with
  | add32 => exact evalAlu32_upper_zero .add32 x y
  | sub32 => exact evalAlu32_upper_zero .sub32 x y
  | and32 => exact evalAlu32_upper_zero .and32 x y
  | or32  => exact evalAlu32_upper_zero .or32  x y
  | xor32 => exact evalAlu32_upper_zero .xor32 x y
  | shl32 => exact shl32_upper_zero x y.toNat
  | shr32 => exact shr32_upper_zero x y.toNat

/-- 256-bit AVX2 `vpcmpeqb`: byte lane `k ∈ [0..31]` is `0xFF` iff `getLane8 a k == getLane8 b k`. -/
def vpcmpeqb256 (a b : Ymm) : Ymm := avx2Pcmpeqb a b true

/-- 256-bit AVX2 `vpmovmskb` writing a zero-extended 32-bit bitmask into a 64-bit GPR. -/
def vpmovmskb256 (v : Ymm) : W := (avx2Pmovmskb v true).setWidth 64

theorem vpmovmskb256_upper_zero (v : Ymm) : (vpmovmskb256 v >>> (32 : Nat)) = 0#64 :=
  zext32_upper_zero2 _

/-- Exact lane-level characterization of `vpcmpeqb256`. -/
theorem getLane8_vpcmpeqb256 (a b : Ymm) (k : Nat) (hk : k < 32) :
    getLane8 (vpcmpeqb256 a b) k = if getLane8 a k == getLane8 b k then 0xFF#8 else 0x00#8 := by
  unfold vpcmpeqb256 avx2Pcmpeqb
  rw [getLane8_ofLaneFn _ k hk]
  rfl

/-- Exact 32-lane match bitmask theorem for `vpmovmskb256 (vpcmpeqb256 a b)`:
bit `k < 32` is `true` iff byte lane `k` of `a` equals byte lane `k` of `b`, and
bits `32..63` are strictly zero! -/
theorem vpmovmskb256_vpcmpeqb256_bit (a b : Ymm) (k : Nat) (hk : k < 64) :
    (vpmovmskb256 (vpcmpeqb256 a b)).getLsbD k =
      if k < 32 then (getLane8 a k == getLane8 b k) else false := by
  unfold vpmovmskb256 avx2Pmovmskb
  rw [BitVec.getLsbD_setWidth]
  by_cases h32 : k < 32
  · simp only [hk, h32, decide_true, ↓reduceIte, Bool.true_and]
    rw [getLsbD_avx2PmovmskbAux _ 32 k (Nat.le_refl _) h32]
    simp only [h32, ↓reduceIte, getLane8_vpcmpeqb256 a b k h32]
    cases (getLane8 a k == getLane8 b k) <;> decide
  · simp only [hk, h32, decide_true, Bool.true_and, ↓reduceIte]
    exact BitVec.getLsbD_of_ge (avx2PmovmskbAux (vpcmpeqb256 a b) 32) k (by omega)

/-! ============================================================================
    SECTION 2: Extended x86-64 Instruction Set, Encoder & Prefix-Free Decoder
    ============================================================================ -/

/-- Extended x86-64 instruction set closing all superopt decoder gaps:
    - `imulRegImm32` (`0x48+RB 0x69 /r id`) and `imulMemImm32` (`0x48+RB 0x69 modrm_mem id`)
    - `rol64Imm8` (`0x48+B 0xC1 /0 ib`) and `rol64Cl` (`0x48+B 0xD3 /0`)
    - 32-bit zero-extending ALU: `alu32RR` (`add`/`sub`/`and`/`or`/`xor`),
      `shl32Imm8` (`0xC1 /4 ib`), `shr32Imm8` (`0xC1 /5 ib`),
      `shl32Cl` (`0xD3 /4`), `shr32Cl` (`0xD3 /5`)
    - `bswap32` (`[0x41] 0x0F 0xC8+r`) and `bswap64` (`0x48/0x49 0x0F 0xC8+r`)
    - AVX2 lane match & 256-bit loads/stores: `vmovdquLoad`, `vmovdquStore`,
      `vpcmpeqb`, `vpmovmskb`, `vzeroupper`
    - Linked `callRel32` (`0xE8 rel32`) and all base `X86_64ScalarSuperoptSem.Inst`. -/
inductive Ext2Inst where
  | base         (inst : Inst)
  | imulRegImm32 (dst src : Gpr) (imm : BitVec 32)
  | imulMemImm32 (dst base : Gpr) (disp : ExtDispKind) (imm : BitVec 32)
  | rol64Imm8    (r : Gpr) (imm : UInt8)
  | rol64Cl      (r : Gpr)
  | alu32RR      (op : ExtAlu32Op) (dst src : Gpr)
  | shl32Imm8    (r : Gpr) (imm : UInt8)
  | shr32Imm8    (r : Gpr) (imm : UInt8)
  | shl32Cl      (r : Gpr)
  | shr32Cl      (r : Gpr)
  | bswap32      (r : Gpr)
  | bswap64      (r : Gpr)
  | vmovdquLoad  (dst : YmmReg) (base : Gpr) (disp : ExtDispKind)
  | vmovdquStore (base : Gpr) (disp : ExtDispKind) (src : YmmReg)
  | vpcmpeqb     (dst src1 src2 : YmmReg)
  | vpmovmskb    (dst : Gpr) (src : YmmReg)
  | vzeroupper
  | callRel32    (rel : BitVec 32)
  deriving DecidableEq, Repr

/-- Exact x86-64 byte encoder for all extended `Ext2Inst` variants (verified against `llvm-mc 21.1.8`). -/
def encodeExt2Only : Ext2Inst → Option (List UInt8)
  | .base _ => none
  | .imulRegImm32 dst src imm =>
    let rex : UInt8 := (0x48 : UInt8) ||| (if dst.isExt then 0x04 else 0) ||| (if src.isExt then 0x01 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3
    some ([rex, 0x69, modrm] ++ u32ToLeBytes imm)
  | .imulMemImm32 dst base disp imm =>
    let rex : UInt8 := (0x48 : UInt8) ||| (if dst.isExt then 0x04 else 0) ||| (if base.isExt then 0x01 else 0)
    some ([rex, 0x69] ++ encodeDispTail dst.low3 base disp ++ u32ToLeBytes imm)
  | .rol64Imm8 r imm =>
    some [if r.isExt then 0x49 else 0x48, 0xC1, (0xC0 : UInt8) ||| r.low3, imm]
  | .rol64Cl r =>
    some [if r.isExt then 0x49 else 0x48, 0xD3, (0xC0 : UInt8) ||| r.low3]
  | .alu32RR op dst src =>
    let opc := NobleNativeExt.alu32Opcode op
    let modrm : UInt8 := (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3
    if src.isExt || dst.isExt then
      let rex : UInt8 := (0x40 : UInt8) ||| (if src.isExt then 0x04 else 0) ||| (if dst.isExt then 0x01 else 0)
      some [rex, opc, modrm]
    else
      some [opc, modrm]
  | .shl32Imm8 r imm =>
    if r.isExt then some [0x41, 0xC1, (0xE0 : UInt8) ||| r.low3, imm]
    else some [0xC1, (0xE0 : UInt8) ||| r.low3, imm]
  | .shr32Imm8 r imm =>
    if r.isExt then some [0x41, 0xC1, (0xE8 : UInt8) ||| r.low3, imm]
    else some [0xC1, (0xE8 : UInt8) ||| r.low3, imm]
  | .shl32Cl r =>
    if r.isExt then some [0x41, 0xD3, (0xE0 : UInt8) ||| r.low3]
    else some [0xD3, (0xE0 : UInt8) ||| r.low3]
  | .shr32Cl r =>
    if r.isExt then some [0x41, 0xD3, (0xE8 : UInt8) ||| r.low3]
    else some [0xD3, (0xE8 : UInt8) ||| r.low3]
  | .bswap32 r =>
    if r.isExt then some [0x41, 0x0F, 0xC8 + r.low3]
    else some [0x0F, 0xC8 + r.low3]
  | .bswap64 r =>
    some [if r.isExt then 0x49 else 0x48, 0x0F, 0xC8 + r.low3]
  | .vmovdquLoad dst base disp =>
    some (encodeVex256 (ymmIsExt dst) base.isExt 0 2 ++ [0x6F] ++ encodeDispTail (ymmLow3 dst) base disp)
  | .vmovdquStore base disp src =>
    some (encodeVex256 (ymmIsExt src) base.isExt 0 2 ++ [0x7F] ++ encodeDispTail (ymmLow3 src) base disp)
  | .vpcmpeqb dst src1 src2 =>
    let vex := encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 1
    let modrm : UInt8 := (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2
    some (vex ++ [0x74, modrm])
  | .vpmovmskb dst src =>
    let vex := encodeVex256 dst.isExt (ymmIsExt src) 0 1
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| ymmLow3 src
    some (vex ++ [0xD7, modrm])
  | .vzeroupper =>
    some [0xC5, 0xF8, 0x77]
  | .callRel32 rel =>
    some (0xE8 :: u32ToLeBytes rel)

/-- Prefix-free VEX 2-byte (`0xC5`) decoder for `vmovdqu`, `vpcmpeqb`, `vpmovmskb`, `vzeroupper`. -/
def decodeExt2Vex2 (b1 : UInt8) (rest : List UInt8) : Option (Ext2Inst × Nat) :=
  if b1 == 0xF8 then
    match rest with
    | 0x77 :: _ => some (.vzeroupper, 3)
    | _ => none
  else
    let rExt : Bool := (b1 &&& 0x80) == 0
    let lBit : Bool := (b1 &&& 0x04) != 0
    let pp : UInt8 := b1 &&& 0x03
    let vvvv : UInt8 := (0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)
    if !lBit then none
    else match rest with
    | 0x6F :: tail =>
      if pp == 2 && vvvv == 0 then
        match decodeDispTail false tail with
        | some (regLow3, base, disp, tailLen) =>
          match ymmOfExtLow3 rExt regLow3 with
          | some dst => some (.vmovdquLoad dst base disp, 3 + tailLen)
          | none => none
        | none => none
      else none
    | 0x7F :: tail =>
      if pp == 2 && vvvv == 0 then
        match decodeDispTail false tail with
        | some (regLow3, base, disp, tailLen) =>
          match ymmOfExtLow3 rExt regLow3 with
          | some src => some (.vmovdquStore base disp src, 3 + tailLen)
          | none => none
        | none => none
      else none
    | 0x74 :: modrm :: _ =>
      if pp == 1 && (modrm >>> 6) == 3 then
        match ymmOfExtLow3 rExt ((modrm >>> 3) &&& 7), ymmOfExtLow3 false (modrm &&& 7) with
        | some dst, some src2 =>
          some (.vpcmpeqb dst (YmmReg.fromNat vvvv.toNat) src2, 4)
        | _, _ => none
      else none
    | 0xD7 :: modrm :: _ =>
      if pp == 1 && vvvv == 0 && (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7), ymmOfExtLow3 false (modrm &&& 7) with
        | some dst, some src => some (.vpmovmskb dst src, 4)
        | _, _ => none
      else none
    | _ => none

/-- Prefix-free VEX 3-byte (`0xC4`, `bExt = true`, `map = 0F`, `W = 0`, `L = 1`) decoder. -/
def decodeExt2Vex3 (b1 : UInt8) (rest : List UInt8) : Option (Ext2Inst × Nat) :=
  if (b1 &&& 0x7F) != 0x41 then none
  else
    let rExt : Bool := (b1 &&& 0x80) == 0
    match rest with
    | b2 :: tail0 =>
      if (b2 &&& 0x80) != 0 then none
      else if (b2 &&& 0x04) == 0 then none
      else
        let pp : UInt8 := b2 &&& 0x03
        let vvvv : UInt8 := (0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)
        match tail0 with
        | 0x6F :: tail =>
          if pp == 2 && vvvv == 0 then
            match decodeDispTail true tail with
            | some (regLow3, base, disp, tailLen) =>
              match ymmOfExtLow3 rExt regLow3 with
              | some dst => some (.vmovdquLoad dst base disp, 4 + tailLen)
              | none => none
            | none => none
          else none
        | 0x7F :: tail =>
          if pp == 2 && vvvv == 0 then
            match decodeDispTail true tail with
            | some (regLow3, base, disp, tailLen) =>
              match ymmOfExtLow3 rExt regLow3 with
              | some src => some (.vmovdquStore base disp src, 4 + tailLen)
              | none => none
            | none => none
          else none
        | 0x74 :: modrm :: _ =>
          if pp == 1 && (modrm >>> 6) == 3 then
            match ymmOfExtLow3 rExt ((modrm >>> 3) &&& 7), ymmOfExtLow3 true (modrm &&& 7) with
            | some dst, some src2 =>
              some (.vpcmpeqb dst (YmmReg.fromNat vvvv.toNat) src2, 5)
            | _, _ => none
          else none
        | 0xD7 :: modrm :: _ =>
          if pp == 1 && vvvv == 0 && (modrm >>> 6) == 3 then
            match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7), ymmOfExtLow3 true (modrm &&& 7) with
            | some dst, some src => some (.vpmovmskb dst src, 5)
            | _, _ => none
          else none
        | _ => none
    | _ => none

/-- Prefix-free first-byte-dispatched decoder for all extended `Ext2Inst` opcodes. -/
def decodeExt2Only (bs : List UInt8) : Option (Ext2Inst × Nat) :=
  match bs with
  | [] => none
  | b0 :: tail =>
    if b0 == 0xE8 then
      match tail with
      | i0 :: i1 :: i2 :: i3 :: _ => some (.callRel32 (leBytesToU32 i0 i1 i2 i3), 5)
      | _ => none
    else if b0 == 0xC5 then
      match tail with
      | b1 :: rest => decodeExt2Vex2 b1 rest
      | _ => none
    else if b0 == 0xC4 then
      match tail with
      | b1 :: rest => decodeExt2Vex3 b1 rest
      | _ => none
    else if b0 == 0x0F then
      match tail with
      | op :: _ =>
        if 0xC8 ≤ op && op ≤ 0xCF then
          (Gpr.ofExtLow3 false (op - 0xC8)).map fun r => (.bswap32 r, 2)
        else none
      | _ => none
    else if b0 == 0xC1 then
      match tail with
      | modrm :: imm :: _ =>
        if 0xE0 ≤ modrm && modrm ≤ 0xE7 then
          (Gpr.ofExtLow3 false (modrm &&& 7)).map fun r => (.shl32Imm8 r imm, 3)
        else if 0xE8 ≤ modrm && modrm ≤ 0xEF then
          (Gpr.ofExtLow3 false (modrm &&& 7)).map fun r => (.shr32Imm8 r imm, 3)
        else none
      | _ => none
    else if b0 == 0xD3 then
      match tail with
      | modrm :: _ =>
        if 0xE0 ≤ modrm && modrm ≤ 0xE7 then
          (Gpr.ofExtLow3 false (modrm &&& 7)).map fun r => (.shl32Cl r, 2)
        else if 0xE8 ≤ modrm && modrm ≤ 0xEF then
          (Gpr.ofExtLow3 false (modrm &&& 7)).map fun r => (.shr32Cl r, 2)
        else none
      | _ => none
    else if b0 == 0x41 then
      match tail with
      | 0x0F :: op :: _ =>
        if 0xC8 ≤ op && op ≤ 0xCF then
          (Gpr.ofExtLow3 true (op - 0xC8)).map fun r => (.bswap32 r, 3)
        else none
      | 0xC1 :: modrm :: imm :: _ =>
        if 0xE0 ≤ modrm && modrm ≤ 0xE7 then
          (Gpr.ofExtLow3 true (modrm &&& 7)).map fun r => (.shl32Imm8 r imm, 4)
        else if 0xE8 ≤ modrm && modrm ≤ 0xEF then
          (Gpr.ofExtLow3 true (modrm &&& 7)).map fun r => (.shr32Imm8 r imm, 4)
        else none
      | 0xD3 :: modrm :: _ =>
        if 0xE0 ≤ modrm && modrm ≤ 0xE7 then
          (Gpr.ofExtLow3 true (modrm &&& 7)).map fun r => (.shl32Cl r, 3)
        else if 0xE8 ≤ modrm && modrm ≤ 0xEF then
          (Gpr.ofExtLow3 true (modrm &&& 7)).map fun r => (.shr32Cl r, 3)
        else none
      | opc :: modrm :: _ =>
        match NobleNativeExt.alu32OfOpcode? opc with
        | some op =>
          if (modrm >>> 6) == 3 then
            match Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 true (modrm &&& 7) with
            | some src, some dst => some (.alu32RR op dst src, 3)
            | _, _ => none
          else none
        | none => none
      | _ => none
    else if b0 == 0x44 || b0 == 0x45 then
      let bExt := (b0 &&& 0x01) != 0
      match tail with
      | opc :: modrm :: _ =>
        match NobleNativeExt.alu32OfOpcode? opc with
        | some op =>
          if (modrm >>> 6) == 3 then
            match Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bExt (modrm &&& 7) with
            | some src, some dst => some (.alu32RR op dst src, 3)
            | _, _ => none
          else none
        | none => none
      | _ => none
    else if b0 == 0x48 || b0 == 0x49 || b0 == 0x4C || b0 == 0x4D then
      let rExt := (b0 &&& 0x04) != 0
      let bExt := (b0 &&& 0x01) != 0
      match tail with
      | [] => none
      | op :: rest =>
        if op == 0x69 then
          match rest with
          | modrm :: i0 :: i1 :: i2 :: i3 :: _ =>
            if (modrm >>> 6) == 3 then
              match Gpr.ofExtLow3 rExt ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bExt (modrm &&& 7) with
              | some dst, some src => some (.imulRegImm32 dst src (leBytesToU32 i0 i1 i2 i3), 7)
              | _, _ => none
            else
              match decodeDispTail bExt rest with
              | some (regLow3, base, disp, tailLen) =>
                match rest.drop tailLen with
                | j0 :: j1 :: j2 :: j3 :: _ =>
                  match Gpr.ofExtLow3 rExt regLow3 with
                  | some dst => some (.imulMemImm32 dst base disp (leBytesToU32 j0 j1 j2 j3), 2 + tailLen + 4)
                  | none => none
                | _ => none
              | none => none
          | _ => none
        else if !rExt && op == 0x0F then
          match rest with
          | op2 :: _ =>
            if 0xC8 ≤ op2 && op2 ≤ 0xCF then
              (Gpr.ofExtLow3 bExt (op2 - 0xC8)).map fun r => (.bswap64 r, 3)
            else none
          | _ => none
        else if !rExt && op == 0xC1 then
          match rest with
          | modrm :: imm :: _ =>
            if 0xC0 ≤ modrm && modrm ≤ 0xC7 then
              (Gpr.ofExtLow3 bExt (modrm &&& 7)).map fun r => (.rol64Imm8 r imm, 4)
            else none
          | _ => none
        else if !rExt && op == 0xD3 then
          match rest with
          | modrm :: _ =>
            if 0xC0 ≤ modrm && modrm ≤ 0xC7 then
              (Gpr.ofExtLow3 bExt (modrm &&& 7)).map fun r => (.rol64Cl r, 3)
            else none
          | _ => none
        else none
    else
      match NobleNativeExt.alu32OfOpcode? b0, tail with
      | some op, modrm :: _ =>
        if (modrm >>> 6) == 3 then
          match Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 false (modrm &&& 7) with
          | some src, some dst => some (.alu32RR op dst src, 2)
          | _, _ => none
        else none
      | _, _ => none

/-- Full `Ext2Inst` decoder: tries `decodeExt2Only` first, then falls back to the base
    `X86_64ScalarSuperoptSem.decodeOne` decoder. -/
def decodeExt2Inst (bs : List UInt8) : Option (Ext2Inst × Nat) :=
  match decodeExt2Only bs with
  | some p => some p
  | none => (X86_64ScalarSuperoptSem.decode bs).map fun (i, n) => (.base i, n)

/-! ### Factored Per-Instruction Encode/Decode Roundtrip Lemmas (8 MiB `nanoda_bin` Safe) -/

private theorem ext2_leBytesToU32_u32ToLeBytes (v : BitVec 32) :
    leBytesToU32
      (UInt8.ofBitVec (v.extractLsb' 0 8))
      (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8))
      (UInt8.ofBitVec (v.extractLsb' 24 8)) = v := by
  unfold leBytesToU32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  by_cases h0 : i < 8
  · simp [h0, show i < 16 by omega, show i < 24 by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
            show i < 24 by omega, show i - 8 < 32 by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
              show 16 + (i - 16) = i by omega, show i - 16 < 32 by omega]
      · simp [h0, h1, h2, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
              show i - 24 < 32 by omega]

private theorem modrm_fin8 :
    ∀ a b : Fin 8,
      let m : UInt8 := (0xC0 : UInt8) ||| (UInt8.ofNat a.val <<< 3) ||| UInt8.ofNat b.val
      (m >>> 6) = 3 ∧ ((m >>> 3) &&& 7) = UInt8.ofNat a.val ∧ (m &&& 7) = UInt8.ofNat b.val := by
  decide

private theorem gpr_low3_lt8 (r : Gpr) : r.low3.toNat < 8 := by cases r <;> decide
private theorem ymm_low3_lt8 (y : YmmReg) : (ymmLow3 y).toNat < 8 := by cases y <;> decide
private theorem ymm_enc_lt16 (y : YmmReg) : (ymmEnc y).toNat < 16 := by cases y <;> decide
private theorem ymm_fromNat_enc (y : YmmReg) : YmmReg.fromNat (ymmEnc y).toNat = y := by cases y <;> rfl
private theorem ymm_ofExtLow3_eq (y : YmmReg) : ymmOfExtLow3 (ymmIsExt y) (ymmLow3 y) = some y := by
  cases y <;> rfl

private theorem ext2_modrm_decode (reg rm : UInt8) (hreg : reg.toNat < 8) (hrm : rm.toNat < 8) :
    let m : UInt8 := (0xC0 : UInt8) ||| (reg <<< 3) ||| rm
    (m >>> 6) = 3 ∧ ((m >>> 3) &&& 7) = reg ∧ (m &&& 7) = rm := by
  have h := modrm_fin8 ⟨reg.toNat, hreg⟩ ⟨rm.toNat, hrm⟩
  simpa [UInt8.ofNat_toNat] using h

private theorem decode_encode_bswap64 (r : Gpr) (rest : List UInt8) :
    decodeExt2Only ([if r.isExt then 0x49 else 0x48, 0x0F, 0xC8 + r.low3] ++ rest) =
      some (.bswap64 r, 3) := by
  cases r <;> rfl

private theorem decode_encode_bswap32 (r : Gpr) (rest : List UInt8) :
    decodeExt2Only ((if r.isExt then [0x41, 0x0F, 0xC8 + r.low3] else [0x0F, 0xC8 + r.low3]) ++ rest) =
      some (.bswap32 r, if r.isExt then 3 else 2) := by
  cases r <;> rfl

private theorem decode_encode_rol64Imm8 (r : Gpr) (imm : UInt8) (rest : List UInt8) :
    decodeExt2Only ([if r.isExt then 0x49 else 0x48, 0xC1, 0xC0 ||| r.low3, imm] ++ rest) =
      some (.rol64Imm8 r imm, 4) := by
  cases r <;> rfl

private theorem decode_encode_rol64Cl (r : Gpr) (rest : List UInt8) :
    decodeExt2Only ([if r.isExt then 0x49 else 0x48, 0xD3, 0xC0 ||| r.low3] ++ rest) =
      some (.rol64Cl r, 3) := by
  cases r <;> rfl

private theorem decode_encode_shl32Imm8 (r : Gpr) (imm : UInt8) (rest : List UInt8) :
    decodeExt2Only ((if r.isExt then [0x41, 0xC1, 0xE0 ||| r.low3, imm] else [0xC1, 0xE0 ||| r.low3, imm]) ++ rest) =
      some (.shl32Imm8 r imm, if r.isExt then 4 else 3) := by
  cases r <;> rfl

private theorem decode_encode_shr32Imm8 (r : Gpr) (imm : UInt8) (rest : List UInt8) :
    decodeExt2Only ((if r.isExt then [0x41, 0xC1, 0xE8 ||| r.low3, imm] else [0xC1, 0xE8 ||| r.low3, imm]) ++ rest) =
      some (.shr32Imm8 r imm, if r.isExt then 4 else 3) := by
  cases r <;> rfl

private theorem decode_encode_shl32Cl (r : Gpr) (rest : List UInt8) :
    decodeExt2Only ((if r.isExt then [0x41, 0xD3, 0xE0 ||| r.low3] else [0xD3, 0xE0 ||| r.low3]) ++ rest) =
      some (.shl32Cl r, if r.isExt then 3 else 2) := by
  cases r <;> rfl

private theorem decode_encode_shr32Cl (r : Gpr) (rest : List UInt8) :
    decodeExt2Only ((if r.isExt then [0x41, 0xD3, 0xE8 ||| r.low3] else [0xD3, 0xE8 ||| r.low3]) ++ rest) =
      some (.shr32Cl r, if r.isExt then 3 else 2) := by
  cases r <;> rfl

private theorem decode_encode_callRel32 (rel : BitVec 32) (rest : List UInt8) :
    decodeExt2Only ((0xE8 :: u32ToLeBytes rel) ++ rest) = some (.callRel32 rel, 5) := by
  simp only [u32ToLeBytes, List.cons_append, decodeExt2Only, ext2_leBytesToU32_u32ToLeBytes,
    beq_self_eq_true, ↓reduceIte]

private theorem decode_encode_vzeroupper (rest : List UInt8) :
    decodeExt2Only ([0xC5, 0xF8, 0x77] ++ rest) = some (.vzeroupper, 3) := rfl

private theorem decodeExt2Only_vex2 (b1 : UInt8) (tail : List UInt8) :
    decodeExt2Only (0xC5 :: b1 :: tail) = decodeExt2Vex2 b1 tail := rfl

private theorem decodeExt2Only_vex3 (b1 : UInt8) (tail : List UInt8) :
    decodeExt2Only (0xC4 :: b1 :: tail) = decodeExt2Vex3 b1 tail := rfl

private theorem decodeExt2Only_69_reg (rE bE : Bool) (m b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (hm : (m >>> 6) = 3) :
    let rex : UInt8 := (0x48 : UInt8) ||| (if rE then 0x04 else 0) ||| (if bE then 0x01 else 0)
    decodeExt2Only (rex :: 0x69 :: m :: b0 :: b1 :: b2 :: b3 :: rest) =
      (match Gpr.ofExtLow3 rE ((m >>> 3) &&& 7), Gpr.ofExtLow3 bE (m &&& 7) with
       | some dst, some src => some (.imulRegImm32 dst src (leBytesToU32 b0 b1 b2 b3), 7)
       | _, _ => none) := by
  cases rE <;> cases bE
  · change decodeExt2Only (0x48 :: 0x69 :: m :: b0 :: b1 :: b2 :: b3 :: rest) = _
    simp only [decodeExt2Only, hm, beq_self_eq_true, ↓reduceIte]; rfl
  · change decodeExt2Only (0x49 :: 0x69 :: m :: b0 :: b1 :: b2 :: b3 :: rest) = _
    simp only [decodeExt2Only, hm, beq_self_eq_true, ↓reduceIte]; rfl
  · change decodeExt2Only (0x4C :: 0x69 :: m :: b0 :: b1 :: b2 :: b3 :: rest) = _
    simp only [decodeExt2Only, hm, beq_self_eq_true, ↓reduceIte]; rfl
  · change decodeExt2Only (0x4D :: 0x69 :: m :: b0 :: b1 :: b2 :: b3 :: rest) = _
    simp only [decodeExt2Only, hm, beq_self_eq_true, ↓reduceIte]; rfl

private theorem decodeExt2Only_69_mem (rE bE : Bool) (m a0 a1 a2 a3 : UInt8) (rest : List UInt8)
    (hm : (m >>> 6) ≠ 3) :
    let rex : UInt8 := (0x48 : UInt8) ||| (if rE then 0x04 else 0) ||| (if bE then 0x01 else 0)
    decodeExt2Only (rex :: 0x69 :: m :: a0 :: a1 :: a2 :: a3 :: rest) =
      (match decodeDispTail bE (m :: a0 :: a1 :: a2 :: a3 :: rest) with
       | some (regLow3, base, disp, tailLen) =>
         match (m :: a0 :: a1 :: a2 :: a3 :: rest).drop tailLen with
         | b0 :: b1 :: b2 :: b3 :: _ =>
           match Gpr.ofExtLow3 rE regLow3 with
           | some dst => some (.imulMemImm32 dst base disp (leBytesToU32 b0 b1 b2 b3), 2 + tailLen + 4)
           | none => none
         | _ => none
       | none => none) := by
  have hmf : ((m >>> 6) == 3) = false := beq_eq_false_iff_ne.mpr hm
  cases rE <;> cases bE
  · change decodeExt2Only (0x48 :: 0x69 :: m :: a0 :: a1 :: a2 :: a3 :: rest) = _
    simp only [decodeExt2Only, hmf, Bool.false_eq_true, ↓reduceIte]; rfl
  · change decodeExt2Only (0x49 :: 0x69 :: m :: a0 :: a1 :: a2 :: a3 :: rest) = _
    simp only [decodeExt2Only, hmf, Bool.false_eq_true, ↓reduceIte]; rfl
  · change decodeExt2Only (0x4C :: 0x69 :: m :: a0 :: a1 :: a2 :: a3 :: rest) = _
    simp only [decodeExt2Only, hmf, Bool.false_eq_true, ↓reduceIte]; rfl
  · change decodeExt2Only (0x4D :: 0x69 :: m :: a0 :: a1 :: a2 :: a3 :: rest) = _
    simp only [decodeExt2Only, hmf, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem decode_encode_imulRegImm32 (dst src : Gpr) (imm : BitVec 32) (rest : List UInt8) :
    let rex : UInt8 := (0x48 : UInt8) ||| (if dst.isExt then 0x04 else 0) ||| (if src.isExt then 0x01 else 0)
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3
    decodeExt2Only (([rex, 0x69, modrm] ++ u32ToLeBytes imm) ++ rest) =
      some (.imulRegImm32 dst src imm, 7) := by
  intro rex modrm
  have hm := ext2_modrm_decode dst.low3 src.low3 (gpr_low3_lt8 dst) (gpr_low3_lt8 src)
  have hd : Gpr.ofExtLow3 dst.isExt dst.low3 = some dst := X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
  have hs : Gpr.ofExtLow3 src.isExt src.low3 = some src := X86_64RegAllocSem.Gpr.ofExtLow3_eq src
  simp only [u32ToLeBytes, List.cons_append, List.nil_append]
  rw [decodeExt2Only_69_reg dst.isExt src.isExt modrm _ _ _ _ rest hm.1]
  simp only [modrm, hm.2.1, hm.2.2, hd, hs, ext2_leBytesToU32_u32ToLeBytes]

private theorem ext2_modrm_mem_fin8_decode :
    ∀ (m : Fin 3) (r b : Fin 8),
      let modrm : UInt8 := (UInt8.ofNat m.val <<< 6) ||| ((UInt8.ofNat r.val &&& 7) <<< 3) ||| UInt8.ofNat b.val
      (modrm >>> 6) = UInt8.ofNat m.val ∧ ((modrm >>> 3) &&& 7) = UInt8.ofNat r.val ∧
      (modrm &&& 7) = UInt8.ofNat b.val ∧ (modrm >>> 6) ≠ 3 := by
  decide

private theorem encodeDispTail_nonempty_modNot3 (regLow3 : UInt8) (hreg : regLow3.toNat < 8)
    (base : Gpr) (disp : ExtDispKind) :
    ∃ modrm tl, encodeDispTail regLow3 base disp = modrm :: tl ∧ (modrm >>> 6) ≠ 3 := by
  cases disp with
  | zero =>
    refine ⟨((regLow3 &&& 7) <<< 3) ||| base.low3, _, rfl, ?_⟩
    have h := (ext2_modrm_mem_fin8_decode ⟨0, by decide⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, gpr_low3_lt8 base⟩).2.2.2
    simpa [UInt8.ofNat_toNat] using h
  | disp8 d =>
    refine ⟨(0x40 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3, _, rfl, ?_⟩
    have h := (ext2_modrm_mem_fin8_decode ⟨1, by decide⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, gpr_low3_lt8 base⟩).2.2.2
    simpa [UInt8.ofNat_toNat, show ((1 : UInt8) <<< 6) = (0x40 : UInt8) from rfl] using h
  | disp32 d =>
    refine ⟨(0x80 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3, _, rfl, ?_⟩
    have h := (ext2_modrm_mem_fin8_decode ⟨2, by decide⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, gpr_low3_lt8 base⟩).2.2.2
    simpa [UInt8.ofNat_toNat, show ((2 : UInt8) <<< 6) = (0x80 : UInt8) from rfl] using h

private theorem decodeDispTail_encodeDispTail2 (regLow3 : UInt8) (hreg : regLow3.toNat < 8)
    (base : Gpr) (disp : ExtDispKind) (hnoRbpZero : ¬ (base.low3 = 5 ∧ disp = .zero))
    (rest : List UInt8) :
    decodeDispTail base.isExt (encodeDispTail regLow3 base disp ++ rest) =
      some (regLow3, base, disp, (encodeDispTail regLow3 base disp).length) := by
  have hb8 := gpr_low3_lt8 base
  cases disp with
  | zero =>
    have hne5 : (base.low3 == 5) = false := beq_eq_false_iff_ne.mpr (fun h => hnoRbpZero ⟨h, rfl⟩)
    obtain ⟨h1, h2, h3, _⟩ := ext2_modrm_mem_fin8_decode ⟨0, by decide⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, hb8⟩
    have hm' :
        let modrm := ((regLow3 &&& 7) <<< 3) ||| base.low3
        (modrm >>> 6) = 0 ∧ ((modrm >>> 3) &&& 7) = regLow3 ∧ (modrm &&& 7) = base.low3 := by
      simpa [UInt8.ofNat_toNat] using And.intro h1 (And.intro h2 h3)
    rcases hm' with ⟨hmod, hrg, hrm⟩
    cases h4 : (base.low3 == 4)
    · simp only [encodeDispTail, h4, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append,
        List.nil_append, decodeDispTail, hmod, hrg, hrm, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hne5,
        List.length_singleton]
      rfl
    · simp only [encodeDispTail, h4, ↓reduceIte, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hne5,
        List.length_cons, List.length_nil]
      rfl
  | disp8 d =>
    obtain ⟨h1, h2, h3, _⟩ := ext2_modrm_mem_fin8_decode ⟨1, by decide⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, hb8⟩
    have hm' :
        let modrm := (0x40 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3
        (modrm >>> 6) = 1 ∧ ((modrm >>> 3) &&& 7) = regLow3 ∧ (modrm &&& 7) = base.low3 := by
      simpa [UInt8.ofNat_toNat, show ((1 : UInt8) <<< 6) = (0x40 : UInt8) from rfl] using
        And.intro h1 (And.intro h2 h3)
    rcases hm' with ⟨hmod, hrg, hrm⟩
    cases h4 : (base.low3 == 4)
    · simp only [encodeDispTail, h4, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append,
        List.nil_append, decodeDispTail, hmod, hrg, hrm, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        List.length_cons, List.length_nil]
      rfl
    · simp only [encodeDispTail, h4, ↓reduceIte, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, X86_64RegAllocSem.Gpr.ofExtLow3_eq,
        List.length_cons, List.length_nil]
      rfl
  | disp32 d =>
    obtain ⟨h1, h2, h3, _⟩ := ext2_modrm_mem_fin8_decode ⟨2, by decide⟩ ⟨regLow3.toNat, hreg⟩ ⟨base.low3.toNat, hb8⟩
    have hm' :
        let modrm := (0x80 : UInt8) ||| ((regLow3 &&& 7) <<< 3) ||| base.low3
        (modrm >>> 6) = 2 ∧ ((modrm >>> 3) &&& 7) = regLow3 ∧ (modrm &&& 7) = base.low3 := by
      simpa [UInt8.ofNat_toNat, show ((2 : UInt8) <<< 6) = (0x80 : UInt8) from rfl] using
        And.intro h1 (And.intro h2 h3)
    rcases hm' with ⟨hmod, hrg, hrm⟩
    have hle := ext2_leBytesToU32_u32ToLeBytes d
    cases h4 : (base.low3 == 4)
    · simp only [encodeDispTail, h4, Bool.false_eq_true, ↓reduceIte, u32ToLeBytes, List.append_nil,
        List.cons_append, List.nil_append, decodeDispTail, hmod, hrg, hrm,
        X86_64RegAllocSem.Gpr.ofExtLow3_eq, hle, List.length_cons, List.length_nil]
      rfl
    · simp only [encodeDispTail, h4, ↓reduceIte, u32ToLeBytes, List.cons_append, List.nil_append,
        decodeDispTail, hmod, hrg, hrm, X86_64RegAllocSem.Gpr.ofExtLow3_eq, hle,
        List.length_cons, List.length_nil]
      rfl

private theorem decode_encode_imulMemImm32 (dst base : Gpr) (disp : ExtDispKind)
    (hnoRbpZero : ¬ (base.low3 = 5 ∧ disp = .zero)) (imm : BitVec 32) (rest : List UInt8) :
    let rex : UInt8 := (0x48 : UInt8) ||| (if dst.isExt then 0x04 else 0) ||| (if base.isExt then 0x01 else 0)
    let bs := [rex, 0x69] ++ encodeDispTail dst.low3 base disp ++ u32ToLeBytes imm
    decodeExt2Only (bs ++ rest) = some (.imulMemImm32 dst base disp imm, bs.length) := by
  intro rex bs
  obtain ⟨modrm, tl, hdt_eq, hnot3⟩ := encodeDispTail_nonempty_modNot3 dst.low3 (gpr_low3_lt8 dst) base disp
  have htail := decodeDispTail_encodeDispTail2 dst.low3 (gpr_low3_lt8 dst) base disp hnoRbpZero
    (u32ToLeBytes imm ++ rest)
  have hdrop : (encodeDispTail dst.low3 base disp ++ (u32ToLeBytes imm ++ rest)).drop
      (encodeDispTail dst.low3 base disp).length = u32ToLeBytes imm ++ rest := by
    rw [List.drop_left]
  have hd : Gpr.ofExtLow3 dst.isExt dst.low3 = some dst := X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
  have hnot3b : ((modrm >>> 6) == 3) = false := beq_eq_false_iff_ne.mpr hnot3
  have hlen : bs.length = 2 + (encodeDispTail dst.low3 base disp).length + 4 := by
    simp [bs, u32ToLeBytes]; omega
  rw [hlen]
  have hcons : bs ++ rest = rex :: 0x69 :: (encodeDispTail dst.low3 base disp ++ (u32ToLeBytes imm ++ rest)) := by
    simp [bs, List.append_assoc]
  rw [hcons]
  have h5 : ∃ a0 a1 a2 a3 tr, encodeDispTail dst.low3 base disp ++ (u32ToLeBytes imm ++ rest) =
      modrm :: a0 :: a1 :: a2 :: a3 :: tr := by
    rw [hdt_eq]
    let i0 := UInt8.ofBitVec (imm.extractLsb' 0 8)
    let i1 := UInt8.ofBitVec (imm.extractLsb' 8 8)
    let i2 := UInt8.ofBitVec (imm.extractLsb' 16 8)
    let i3 := UInt8.ofBitVec (imm.extractLsb' 24 8)
    cases tl with
    | nil => exact ⟨i0, i1, i2, i3, rest, by simp [u32ToLeBytes, i0, i1, i2, i3]⟩
    | cons t0 tl' =>
      cases tl' with
      | nil => exact ⟨t0, i0, i1, i2, i3 :: rest, by simp [u32ToLeBytes, i0, i1, i2, i3]⟩
      | cons t1 tl'' =>
        cases tl'' with
        | nil => exact ⟨t0, t1, i0, i1, i2 :: i3 :: rest, by simp [u32ToLeBytes, i0, i1, i2, i3]⟩
        | cons t2 tl''' =>
          cases tl''' with
          | nil => exact ⟨t0, t1, t2, i0, i1 :: i2 :: i3 :: rest, by simp [u32ToLeBytes, i0, i1, i2, i3]⟩
          | cons t3 tl'''' =>
            exact ⟨t0, t1, t2, t3, tl'''' ++ (u32ToLeBytes imm ++ rest), by simp⟩
  obtain ⟨a0, a1, a2, a3, tr, h5eq⟩ := h5
  rw [h5eq, decodeExt2Only_69_mem dst.isExt base.isExt modrm a0 a1 a2 a3 tr hnot3]
  rw [← h5eq, htail]; simp only; rw [hdrop]
  simp only [u32ToLeBytes, List.cons_append, List.nil_append, hd, ext2_leBytesToU32_u32ToLeBytes]

private theorem decodeExt2Only_alu32_norex (op : ExtAlu32Op) (m : UInt8) (rest : List UInt8)
    (hm : (m >>> 6) = 3) :
    decodeExt2Only (NobleNativeExt.alu32Opcode op :: m :: rest) =
      (match Gpr.ofExtLow3 false ((m >>> 3) &&& 7), Gpr.ofExtLow3 false (m &&& 7) with
       | some src, some dst => some (.alu32RR op dst src, 2)
       | _, _ => none) := by
  cases op <;> (dsimp only [NobleNativeExt.alu32Opcode, decodeExt2Only, NobleNativeExt.alu32OfOpcode?]; simp only [hm, beq_self_eq_true, ↓reduceIte]; rfl)

private theorem decodeExt2Only_alu32_rex (rE bE : Bool) (op : ExtAlu32Op) (m : UInt8) (rest : List UInt8)
    (h1 : rE || bE = true) (hm : (m >>> 6) = 3) :
    let rex : UInt8 := (0x40 : UInt8) ||| (if rE then 0x04 else 0) ||| (if bE then 0x01 else 0)
    decodeExt2Only (rex :: NobleNativeExt.alu32Opcode op :: m :: rest) =
      (match Gpr.ofExtLow3 rE ((m >>> 3) &&& 7), Gpr.ofExtLow3 bE (m &&& 7) with
       | some src, some dst => some (.alu32RR op dst src, 3)
       | _, _ => none) := by
  cases rE <;> cases bE
  · cases h1
  · cases op <;> (change (if (m >>> 6 == 3) = true then _ else none) = _; simp only [hm, beq_self_eq_true, ↓reduceIte])
  · cases op <;> (change decodeExt2Only (0x44 :: _ :: m :: rest) = _; dsimp only [NobleNativeExt.alu32Opcode, decodeExt2Only, NobleNativeExt.alu32OfOpcode?]; simp only [hm, beq_self_eq_true, ↓reduceIte]; rfl)
  · cases op <;> (change decodeExt2Only (0x45 :: _ :: m :: rest) = _; dsimp only [NobleNativeExt.alu32Opcode, decodeExt2Only, NobleNativeExt.alu32OfOpcode?]; simp only [hm, beq_self_eq_true, ↓reduceIte]; rfl)

private theorem decode_encode_alu32RR (op : ExtAlu32Op) (dst src : Gpr) (rest : List UInt8) :
    let opc := NobleNativeExt.alu32Opcode op
    let modrm : UInt8 := (0xC0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3
    let bs :=
      if src.isExt || dst.isExt then
        [(0x40 : UInt8) ||| (if src.isExt then 0x04 else 0) ||| (if dst.isExt then 0x01 else 0), opc, modrm]
      else [opc, modrm]
    decodeExt2Only (bs ++ rest) = some (.alu32RR op dst src, bs.length) := by
  intro opc modrm bs
  have hm := ext2_modrm_decode src.low3 dst.low3 (gpr_low3_lt8 src) (gpr_low3_lt8 dst)
  have hd : Gpr.ofExtLow3 dst.isExt dst.low3 = some dst := X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
  have hs : Gpr.ofExtLow3 src.isExt src.low3 = some src := X86_64RegAllocSem.Gpr.ofExtLow3_eq src
  by_cases hre : (src.isExt || dst.isExt) = true
  · simp only [bs, hre, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    have hstep := decodeExt2Only_alu32_rex src.isExt dst.isExt op modrm rest hre hm.1
    rw [show opc = NobleNativeExt.alu32Opcode op from rfl]
    rw [hstep]
    simp only [modrm, hm.2.1, hm.2.2, hs, hd]
  · have hsf : src.isExt = false := by cases h1 : src.isExt <;> simp_all
    have hdf : dst.isExt = false := by cases h2 : dst.isExt <;> simp_all
    simp only [bs, Bool.eq_false_iff.mpr hre, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil]
    rw [show opc = NobleNativeExt.alu32Opcode op from rfl]
    rw [decodeExt2Only_alu32_norex op modrm rest hm.1]
    rw [hsf] at hs; rw [hdf] at hd
    simp only [modrm, hm.2.1, hm.2.2, hs, hd]

private theorem vex2_b1_ok :
    ∀ (rExt : Bool) (v : Fin 16) (pp : Fin 4),
      let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) |||
        ((((0x0F : UInt8) - UInt8.ofNat v.val) <<< 3) ||| 0x04 ||| UInt8.ofNat pp.val)
      (pp.val = 1 ∨ pp.val = 2) →
      b1 ≠ 0xF8 ∧ ((b1 &&& 0x80) == 0) = rExt ∧ ((b1 &&& 0x04) != 0) = true ∧
      (b1 &&& 0x03) = UInt8.ofNat pp.val ∧
      ((0x0F : UInt8) - ((b1 >>> 3) &&& 0x0F)) = UInt8.ofNat v.val := by
  decide

private theorem vex3_b1_b2_ok :
    ∀ (rExt : Bool) (v : Fin 16) (pp : Fin 4),
      let b1 : UInt8 := (if rExt then (0x00 : UInt8) else 0x80) ||| 0x41
      let b2 : UInt8 := ((((0x0F : UInt8) - UInt8.ofNat v.val) <<< 3) ||| 0x04 ||| UInt8.ofNat pp.val)
      (b1 &&& 0x7F) = 0x41 ∧ ((b1 &&& 0x80) == 0) = rExt ∧
      (b2 &&& 0x80) = 0 ∧ ((b2 &&& 0x04) != 0) = true ∧
      (b2 &&& 0x03) = UInt8.ofNat pp.val ∧
      ((0x0F : UInt8) - ((b2 >>> 3) &&& 0x0F)) = UInt8.ofNat v.val := by
  decide

private theorem decode_encode_vpcmpeqb (dst src1 src2 : YmmReg) (rest : List UInt8) :
    let vex := encodeVex256 (ymmIsExt dst) (ymmIsExt src2) (ymmEnc src1) 1
    let modrm : UInt8 := (0xC0 : UInt8) ||| (ymmLow3 dst <<< 3) ||| ymmLow3 src2
    decodeExt2Only ((vex ++ [0x74, modrm]) ++ rest) = some (.vpcmpeqb dst src1 src2, vex.length + 2) := by
  intro vex modrm
  have hm := ext2_modrm_decode (ymmLow3 dst) (ymmLow3 src2) (ymm_low3_lt8 dst) (ymm_low3_lt8 src2)
  have hmask : ymmEnc src1 &&& 0x0F = ymmEnc src1 := by cases src1 <;> rfl
  cases hb : ymmIsExt src2
  · have hsrc2 : ymmOfExtLow3 false (ymmLow3 src2) = some src2 := by rw [← hb]; exact ymm_ofExtLow3_eq src2
    have hv := vex2_b1_ok (ymmIsExt dst) ⟨(ymmEnc src1).toNat, ymm_enc_lt16 src1⟩ ⟨1, by decide⟩ (Or.inl rfl)
    simp only [UInt8.ofNat_toNat, show UInt8.ofNat 1 = (1 : UInt8) from rfl] at hv
    rcases hv with ⟨hneq, hr, hL, hpp, hvvvv⟩
    simp only [vex, encodeVex256, hb, Bool.not_false, ↓reduceIte, hmask,
      show (1 : UInt8) &&& 3 = 1 from rfl,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil, decodeExt2Only_vex2,
      decodeExt2Vex2, beq_eq_false_iff_ne.mpr hneq, Bool.false_eq_true, hL, Bool.not_true,
      hpp, beq_self_eq_true, modrm, hm.1, hm.2.1, hm.2.2, hr, hvvvv, ymm_ofExtLow3_eq, hsrc2,
      ymm_fromNat_enc, Bool.and_self]
  · have hsrc2 : ymmOfExtLow3 true (ymmLow3 src2) = some src2 := by rw [← hb]; exact ymm_ofExtLow3_eq src2
    have hv := vex3_b1_b2_ok (ymmIsExt dst) ⟨(ymmEnc src1).toNat, ymm_enc_lt16 src1⟩ ⟨1, by decide⟩
    simp only [UInt8.ofNat_toNat, show UInt8.ofNat 1 = (1 : UInt8) from rfl] at hv
    rcases hv with ⟨hb1, hr, hW, hL, hpp, hvvvv⟩
    have hL0 : (((((0x0F : UInt8) - ymmEnc src1) <<< 3) ||| 0x04 ||| 1) &&& 4 == 0) = false := by
      cases h : (((((0x0F : UInt8) - ymmEnc src1) <<< 3) ||| 0x04 ||| 1) &&& 4 == 0) <;> simp_all
    simp only [vex, encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmask,
      show (1 : UInt8) &&& 3 = 1 from rfl,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil, decodeExt2Only_vex3,
      decodeExt2Vex3, hb1, bne_self_eq_false, hW, hL0, hpp, beq_self_eq_true, modrm, hm.1, hm.2.1,
      hm.2.2, hr, hvvvv, ymm_ofExtLow3_eq, hsrc2, ymm_fromNat_enc, Bool.and_self]

private theorem decode_encode_vpmovmskb (dst : Gpr) (src : YmmReg) (rest : List UInt8) :
    let vex := encodeVex256 dst.isExt (ymmIsExt src) 0 1
    let modrm : UInt8 := (0xC0 : UInt8) ||| (dst.low3 <<< 3) ||| ymmLow3 src
    decodeExt2Only ((vex ++ [0xD7, modrm]) ++ rest) = some (.vpmovmskb dst src, vex.length + 2) := by
  intro vex modrm
  have hm := ext2_modrm_decode dst.low3 (ymmLow3 src) (gpr_low3_lt8 dst) (ymm_low3_lt8 src)
  have hd : Gpr.ofExtLow3 dst.isExt dst.low3 = some dst := X86_64RegAllocSem.Gpr.ofExtLow3_eq dst
  cases hb : ymmIsExt src
  · have hsrc : ymmOfExtLow3 false (ymmLow3 src) = some src := by rw [← hb]; exact ymm_ofExtLow3_eq src
    have hv := vex2_b1_ok dst.isExt ⟨0, by decide⟩ ⟨1, by decide⟩ (Or.inl rfl)
    simp only [show UInt8.ofNat 0 = (0 : UInt8) from rfl, show UInt8.ofNat 1 = (1 : UInt8) from rfl] at hv
    rcases hv with ⟨hneq, hr, hL, hpp, hvvvv⟩
    simp only [vex, encodeVex256, hb, Bool.not_false, ↓reduceIte,
      show (0 : UInt8) &&& 0x0F = 0 from rfl, show (1 : UInt8) &&& 3 = 1 from rfl,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      decodeExt2Only_vex2, decodeExt2Vex2, beq_eq_false_iff_ne.mpr hneq, Bool.false_eq_true, hL,
      Bool.not_true, hpp, hvvvv, beq_self_eq_true, modrm, hm.1, hm.2.1, hm.2.2, hr, hd, hsrc, Bool.and_self]
  · have hsrc : ymmOfExtLow3 true (ymmLow3 src) = some src := by rw [← hb]; exact ymm_ofExtLow3_eq src
    have hv := vex3_b1_b2_ok dst.isExt ⟨0, by decide⟩ ⟨1, by decide⟩
    simp only [show UInt8.ofNat 0 = (0 : UInt8) from rfl, show UInt8.ofNat 1 = (1 : UInt8) from rfl] at hv
    rcases hv with ⟨hb1, hr, hW, _, hpp, hvvvv⟩
    have hL0 : (((((0x0F : UInt8) - 0) <<< 3) ||| 0x04 ||| 1) &&& 4 == 0) = false := by decide
    simp only [vex, encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (0 : UInt8) &&& 0x0F = 0 from rfl, show (1 : UInt8) &&& 3 = 1 from rfl,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      decodeExt2Only_vex3, decodeExt2Vex3, hb1, bne_self_eq_false, hW, hL0, hpp, hvvvv,
      beq_self_eq_true, modrm, hm.1, hm.2.1, hm.2.2, hr, hd, hsrc, Bool.and_self]

private theorem decode_encode_vmovdquLoad (dst : YmmReg) (base : Gpr) (disp : ExtDispKind)
    (hnoRbpZero : ¬ (base.low3 = 5 ∧ disp = .zero)) (rest : List UInt8) :
    let vex := encodeVex256 (ymmIsExt dst) base.isExt 0 2
    let bs := vex ++ [0x6F] ++ encodeDispTail (ymmLow3 dst) base disp
    decodeExt2Only (bs ++ rest) = some (.vmovdquLoad dst base disp, bs.length) := by
  intro vex bs
  have hdt := decodeDispTail_encodeDispTail2 (ymmLow3 dst) (ymm_low3_lt8 dst) base disp hnoRbpZero rest
  cases hb : base.isExt
  · have hv := vex2_b1_ok (ymmIsExt dst) ⟨0, by decide⟩ ⟨2, by decide⟩ (Or.inr rfl)
    simp only [show UInt8.ofNat 0 = (0 : UInt8) from rfl, show UInt8.ofNat 2 = (2 : UInt8) from rfl] at hv
    rcases hv with ⟨hneq, hr, hL, hpp, hvvvv⟩
    rw [hb] at hdt
    simp only [bs, vex, encodeVex256, hb, Bool.not_false, ↓reduceIte,
      show (0 : UInt8) &&& 0x0F = 0 from rfl, show (2 : UInt8) &&& 3 = 2 from rfl,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      decodeExt2Only_vex2, decodeExt2Vex2, beq_eq_false_iff_ne.mpr hneq,
      Bool.false_eq_true, hL, Bool.not_true, hpp, hvvvv, beq_self_eq_true, Bool.and_self,
      hdt, hr, ymm_ofExtLow3_eq]
    congr 1; congr 1; omega
  · have hv := vex3_b1_b2_ok (ymmIsExt dst) ⟨0, by decide⟩ ⟨2, by decide⟩
    simp only [show UInt8.ofNat 0 = (0 : UInt8) from rfl, show UInt8.ofNat 2 = (2 : UInt8) from rfl] at hv
    rcases hv with ⟨hb1, hr, hW, _, hpp, hvvvv⟩
    have hL0 : (((((0x0F : UInt8) - 0) <<< 3) ||| 0x04 ||| 2) &&& 4 == 0) = false := by decide
    rw [hb] at hdt
    simp only [bs, vex, encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (0 : UInt8) &&& 0x0F = 0 from rfl, show (2 : UInt8) &&& 3 = 2 from rfl,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      decodeExt2Only_vex3, decodeExt2Vex3, hb1, bne_self_eq_false, hW, hL0,
      hpp, hvvvv, beq_self_eq_true, Bool.and_self, hdt, hr, ymm_ofExtLow3_eq]
    congr 1; congr 1; omega

private theorem decode_encode_vmovdquStore (base : Gpr) (disp : ExtDispKind) (src : YmmReg)
    (hnoRbpZero : ¬ (base.low3 = 5 ∧ disp = .zero)) (rest : List UInt8) :
    let vex := encodeVex256 (ymmIsExt src) base.isExt 0 2
    let bs := vex ++ [0x7F] ++ encodeDispTail (ymmLow3 src) base disp
    decodeExt2Only (bs ++ rest) = some (.vmovdquStore base disp src, bs.length) := by
  intro vex bs
  have hdt := decodeDispTail_encodeDispTail2 (ymmLow3 src) (ymm_low3_lt8 src) base disp hnoRbpZero rest
  cases hb : base.isExt
  · have hv := vex2_b1_ok (ymmIsExt src) ⟨0, by decide⟩ ⟨2, by decide⟩ (Or.inr rfl)
    simp only [show UInt8.ofNat 0 = (0 : UInt8) from rfl, show UInt8.ofNat 2 = (2 : UInt8) from rfl] at hv
    rcases hv with ⟨hneq, hr, hL, hpp, hvvvv⟩
    rw [hb] at hdt
    simp only [bs, vex, encodeVex256, hb, Bool.not_false, ↓reduceIte,
      show (0 : UInt8) &&& 0x0F = 0 from rfl, show (2 : UInt8) &&& 3 = 2 from rfl,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      decodeExt2Only_vex2, decodeExt2Vex2, beq_eq_false_iff_ne.mpr hneq,
      Bool.false_eq_true, hL, Bool.not_true, hpp, hvvvv, beq_self_eq_true, Bool.and_self,
      hdt, hr, ymm_ofExtLow3_eq]
    congr 1; congr 1; omega
  · have hv := vex3_b1_b2_ok (ymmIsExt src) ⟨0, by decide⟩ ⟨2, by decide⟩
    simp only [show UInt8.ofNat 0 = (0 : UInt8) from rfl, show UInt8.ofNat 2 = (2 : UInt8) from rfl] at hv
    rcases hv with ⟨hb1, hr, hW, _, hpp, hvvvv⟩
    have hL0 : (((((0x0F : UInt8) - 0) <<< 3) ||| 0x04 ||| 2) &&& 4 == 0) = false := by decide
    rw [hb] at hdt
    simp only [bs, vex, encodeVex256, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (0 : UInt8) &&& 0x0F = 0 from rfl, show (2 : UInt8) &&& 3 = 2 from rfl,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      decodeExt2Only_vex3, decodeExt2Vex3, hb1, bne_self_eq_false, hW, hL0,
      hpp, hvvvv, beq_self_eq_true, Bool.and_self, hdt, hr, ymm_ofExtLow3_eq]
    congr 1; congr 1; omega

/-- Public exact byte-level roundtrip theorem for all extended `Ext2Inst` variants. -/
theorem decodeExt2Inst_encodeExt2Only {inst : Ext2Inst} {bs : List UInt8} (rest : List UInt8)
    (hnoRbpZero : ∀ d b disp, (inst = .imulMemImm32 d b disp 0 ∨
      (∃ imm, inst = .imulMemImm32 d b disp imm) ∨
      (∃ y, inst = .vmovdquLoad y b disp) ∨ (∃ y, inst = .vmovdquStore b disp y)) →
      ¬ (b.low3 = 5 ∧ disp = .zero))
    (henc : encodeExt2Only inst = some bs) :
    decodeExt2Inst (bs ++ rest) = some (inst, bs.length) := by
  have hwrap : decodeExt2Only (bs ++ rest) = some (inst, bs.length) →
      decodeExt2Inst (bs ++ rest) = some (inst, bs.length) := fun h => by
    simp only [decodeExt2Inst, h]
  apply hwrap
  cases inst with
  | base _ => cases henc
  | imulRegImm32 dst src imm =>
    cases henc; exact decode_encode_imulRegImm32 dst src imm rest
  | imulMemImm32 dst base disp imm =>
    cases henc
    exact decode_encode_imulMemImm32 dst base disp (hnoRbpZero dst base disp (Or.inr (Or.inl ⟨imm, rfl⟩))) imm rest
  | rol64Imm8 r imm =>
    cases henc; exact decode_encode_rol64Imm8 r imm rest
  | rol64Cl r =>
    cases henc; exact decode_encode_rol64Cl r rest
  | alu32RR op dst src =>
    have h := decode_encode_alu32RR op dst src rest
    simp only [encodeExt2Only] at henc
    split at henc <;> cases henc <;> simpa [*] using h
  | shl32Imm8 r imm =>
    have h := decode_encode_shl32Imm8 r imm rest
    simp only [encodeExt2Only] at henc
    split at henc <;> cases henc <;> simpa [*] using h
  | shr32Imm8 r imm =>
    have h := decode_encode_shr32Imm8 r imm rest
    simp only [encodeExt2Only] at henc
    split at henc <;> cases henc <;> simpa [*] using h
  | shl32Cl r =>
    have h := decode_encode_shl32Cl r rest
    simp only [encodeExt2Only] at henc
    split at henc <;> cases henc <;> simpa [*] using h
  | shr32Cl r =>
    have h := decode_encode_shr32Cl r rest
    simp only [encodeExt2Only] at henc
    split at henc <;> cases henc <;> simpa [*] using h
  | bswap32 r =>
    have h := decode_encode_bswap32 r rest
    simp only [encodeExt2Only] at henc
    split at henc <;> cases henc <;> simpa [*] using h
  | bswap64 r =>
    cases henc; exact decode_encode_bswap64 r rest
  | vmovdquLoad dst base disp =>
    cases henc
    exact decode_encode_vmovdquLoad dst base disp (hnoRbpZero .rax base disp (Or.inr (Or.inr (Or.inl ⟨dst, rfl⟩)))) rest
  | vmovdquStore base disp src =>
    cases henc
    exact decode_encode_vmovdquStore base disp src (hnoRbpZero .rax base disp (Or.inr (Or.inr (Or.inr ⟨src, rfl⟩)))) rest
  | vpcmpeqb dst src1 src2 =>
    cases henc; simpa [List.length_append] using decode_encode_vpcmpeqb dst src1 src2 rest
  | vpmovmskb dst src =>
    cases henc; simpa [List.length_append] using decode_encode_vpmovmskb dst src rest
  | vzeroupper =>
    cases henc; exact decode_encode_vzeroupper rest
  | callRel32 rel =>
    cases henc; exact decode_encode_callRel32 rel rest

/-- Decode an entire raw byte buffer into `(pc, inst, len)` triples. -/
def decodeExt2ProgLoop : Nat → Nat → List UInt8 → Option (List (Nat × Ext2Inst × Nat))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bs =>
    match decodeExt2Inst bs with
    | none => none
    | some (inst, len) =>
      if len == 0 || bs.length < len then none
      else
        (decodeExt2ProgLoop fuel (pc + len) (bs.drop len)).map fun rest =>
          (pc, inst, len) :: rest

def decodeExt2Prog (bs : List UInt8) : Option (List (Nat × Ext2Inst × Nat)) :=
  decodeExt2ProgLoop bs.length 0 bs

/-! ============================================================================
    SECTION 3: `CalleeRegionContract`, `ResourceUnit`, and Extended Machine State
    ============================================================================ -/

/-- Explicit resource accounting unit (`ResourceUnit::InclusiveNativeInstructions`). -/
inductive ResourceUnit where
  | InclusiveNativeInstructions
  deriving DecidableEq, Repr

/-- Certified linked callee contract for `call_sw` carrying **concrete** `peakStackFn` and
    `stepBoundFn` (NEVER unconstrained existentials `∃ peakFn` or `∃ N`!). -/
structure CalleeRegionContract where
  calleeId             : Nat
  targetPC             : Nat
  arity                : Nat
  writableRegions      : List Nat
  peakStackFn          : Nat → Nat
  stepBoundFn          : Nat → Nat
  execSpec             : W → W → W → W → Buf → Option (W × Buf)
  calleeSavedPreserved : Bool
  framePreserved       : Bool

/-- Semantic certification predicate for a `CalleeRegionContract`. -/
structure CalleeRegionCertified (rs : List Region) (c : CalleeRegionContract) : Prop where
  arity_le4      : c.arity ≤ 4
  saved_ok       : c.calleeSavedPreserved = true
  frame_ok       : c.framePreserved = true
  writable_ok    : regionsWritable rs c.writableRegions = true
  spec_footprint : ∀ a0 a1 a2 a3 h0 rv h1,
    h0.size = total rs →
    c.execSpec a0 a1 a2 a3 h0 = some (rv, h1) →
    ExtHeapFootprint rs c.writableRegions h0 h1

/-- Extended CPU + 256-bit YMM state for `Ext2Inst`. -/
structure Ext2State where
  cpu : Cpu
  ymm : ExtYmmFile

def Ext2State.setYmm (st : Ext2State) (r : YmmReg) (v : Ymm) : Ext2State :=
  { st with ymm := fun q => if q == r then v else st.ymm q }

def findCallee2ByPC : List CalleeRegionContract → Nat → Nat → Option (Nat × CalleeRegionContract)
  | [], _, _ => none
  | c :: cs, idx, target =>
    if c.targetPC == target then some (idx, c) else findCallee2ByPC cs (idx + 1) target

/-- Exact single-step execution for `Ext2Inst` with:
    - region-checked `imulMemImm32` (`loadAt 8`),
    - exact 32-bit zero-extending ALU & shifts,
    - exact `bswap32`/`bswap64` and `rol64Imm8`/`rol64Cl`,
    - exact AVX2 `vmovdquLoad`/`vmovdquStore`/`vpcmpeqb`/`vpmovmskb`/`vzeroupper`,
    - linked `callRel32` checking caller stack headroom `L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat`,
      full SysV caller-saved havoc, and exact `1 + c.stepBoundFn S + 1` inclusive instruction charge,
    - strict restricted-flag discipline (`flags := none` on every non-flag-setting op!). -/
def stepExt2Inst (L : Layout) (a : Call) (callees : List CalleeRegionContract) (S : Nat)
    (havoc : Nat → Gpr → W) (callIdx : Nat) (st : Ext2State) (nextPC : Nat) :
    Ext2Inst → Ext2State × Nat × Nat
  | .base i =>
    ({ st with cpu := NobleNative.step L a {st.cpu with pc := nextPC} i }, 1, callIdx)
  | .imulRegImm32 dst src imm =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} dst (imulImm32 (st.cpu.r src) imm) }, 1, callIdx)
  | .imulMemImm32 dst base disp imm =>
    let addr := st.cpu.r base + disp.toW
    match loadAt a st.cpu addr 8 with
    | some v =>
      ({ st with cpu := arith {st.cpu with pc := nextPC} dst (imulImm32 v imm) }, 1, callIdx)
    | none =>
      ({ st with cpu := {st.cpu with pc := nextPC, ok := false} }, 1, callIdx)
  | .rol64Imm8 r imm =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (rol64 (st.cpu.r r) imm.toNat) }, 1, callIdx)
  | .rol64Cl r =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (rol64 (st.cpu.r r) (st.cpu.r .rcx).toNat) }, 1, callIdx)
  | .alu32RR op dst src =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} dst (evalAlu32 op (st.cpu.r dst) (st.cpu.r src)) }, 1, callIdx)
  | .shl32Imm8 r imm =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (shl32 (st.cpu.r r) imm.toNat) }, 1, callIdx)
  | .shr32Imm8 r imm =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (shr32 (st.cpu.r r) imm.toNat) }, 1, callIdx)
  | .shl32Cl r =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (shl32 (st.cpu.r r) (st.cpu.r .rcx).toNat) }, 1, callIdx)
  | .shr32Cl r =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (shr32 (st.cpu.r r) (st.cpu.r .rcx).toNat) }, 1, callIdx)
  | .bswap32 r =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (bswap32 (st.cpu.r r)) }, 1, callIdx)
  | .bswap64 r =>
    ({ st with cpu := arith {st.cpu with pc := nextPC} r (bswap64 (st.cpu.r r)) }, 1, callIdx)
  | .vmovdquLoad dst base disp =>
    let addr := st.cpu.r base + disp.toW
    match locate a.regions 0 addr.toNat 32 with
    | some (o, _) =>
      match loadBytes256 st.cpu.heap o with
      | some v =>
        ({ cpu := {st.cpu with pc := nextPC}, ymm := fun q => if q == dst then v else st.ymm q }, 1, callIdx)
      | none =>
        ({ st with cpu := {st.cpu with pc := nextPC, ok := false} }, 1, callIdx)
    | none =>
      ({ st with cpu := {st.cpu with pc := nextPC, ok := false} }, 1, callIdx)
  | .vmovdquStore base disp src =>
    let addr := st.cpu.r base + disp.toW
    match locate a.regions 0 addr.toNat 32 with
    | some (o, true) =>
      ({ st with cpu := {st.cpu with pc := nextPC, heap := writeBytes256 o (st.ymm src) st.cpu.heap} }, 1, callIdx)
    | _ =>
      ({ st with cpu := {st.cpu with pc := nextPC, ok := false} }, 1, callIdx)
  | .vpcmpeqb dst src1 src2 =>
    let res := vpcmpeqb256 (st.ymm src1) (st.ymm src2)
    ({ cpu := {st.cpu with pc := nextPC}, ymm := fun q => if q == dst then res else st.ymm q }, 1, callIdx)
  | .vpmovmskb dst src =>
    let mask := vpmovmskb256 (st.ymm src)
    ({ st with cpu := arith {st.cpu with pc := nextPC} dst mask }, 1, callIdx)
  | .vzeroupper =>
    ({ cpu := {st.cpu with pc := nextPC},
       ymm := fun q => (st.ymm q) &&& ((1#256 <<< 128) - 1#256) }, 1, callIdx)
  | .callRel32 rel =>
    match applyRel32 nextPC rel with
    | none => ({ st with cpu := {st.cpu with ok := false} }, 1, callIdx)
    | some target =>
      match findCallee2ByPC callees 0 target with
      | none => ({ st with cpu := {st.cpu with ok := false} }, 1, callIdx)
      | some (_, c) =>
        if st.cpu.ok && (st.cpu.r .rsp == a.sp - w L.frame) &&
           decide (L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) &&
           c.calleeSavedPreserved && c.framePreserved &&
           decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions then
          match c.execSpec (st.cpu.r .rdi) (st.cpu.r .rsi) (st.cpu.r .rdx) (st.cpu.r .rcx) st.cpu.heap with
          | none => ({ st with cpu := {st.cpu with ok := false} }, 1, callIdx)
          | some (rv, h') =>
            let r' : RegFile := fun q =>
              if q == .rax then rv
              else if q.isSysVPreserved then st.cpu.r q
              else havoc callIdx q
            ({ st with cpu := { st.cpu with pc := nextPC, r := r', flags := none, heap := h', ok := true } },
             1 + c.stepBoundFn S + 1,
             callIdx + 1)
        else ({ st with cpu := {st.cpu with ok := false} }, 1, callIdx)

/-- Restricted flag invariant theorem: `imul`, `rol`, `alu32`, `shl32`, `shr32`, `bswap`,
    `vpmovmskb`, and `callRel32` ALL clear `flags := none` (zero stale flags!). -/
theorem stepExt2_clears_flags (L : Layout) (a : Call) (callees : List CalleeRegionContract) (S : Nat)
    (havoc : Nat → Gpr → W) (callIdx : Nat) (st : Ext2State) (nextPC : Nat) (inst : Ext2Inst)
    (hflag : match inst with
      | .imulRegImm32 .. | .imulMemImm32 .. | .rol64Imm8 .. | .rol64Cl ..
      | .alu32RR .. | .shl32Imm8 .. | .shr32Imm8 .. | .shl32Cl .. | .shr32Cl ..
      | .bswap32 .. | .bswap64 .. | .vpmovmskb .. | .callRel32 .. => True
      | _ => False) :
    (stepExt2Inst L a callees S havoc callIdx st nextPC inst).1.cpu.ok = true →
    (stepExt2Inst L a callees S havoc callIdx st nextPC inst).1.cpu.flags = none := by
  cases inst with
  | base _ => exact False.elim hflag
  | vmovdquLoad _ _ _ => exact False.elim hflag
  | vmovdquStore _ _ _ => exact False.elim hflag
  | vpcmpeqb _ _ _ => exact False.elim hflag
  | vzeroupper => exact False.elim hflag
  | imulRegImm32 _ _ _ => intro _; rfl
  | imulMemImm32 _ base disp _ =>
    dsimp only [stepExt2Inst]
    cases loadAt a st.cpu (st.cpu.r base + disp.toW) 8 with
    | none => intro h; cases h
    | some _ => intro _; rfl
  | rol64Imm8 _ _ => intro _; rfl
  | rol64Cl _ => intro _; rfl
  | alu32RR _ _ _ => intro _; rfl
  | shl32Imm8 _ _ => intro _; rfl
  | shr32Imm8 _ _ => intro _; rfl
  | shl32Cl _ => intro _; rfl
  | shr32Cl _ => intro _; rfl
  | bswap32 _ => intro _; rfl
  | bswap64 _ => intro _; rfl
  | vpmovmskb _ _ => intro _; rfl
  | callRel32 rel =>
    dsimp only [stepExt2Inst]
    cases applyRel32 nextPC rel with
    | none => intro h; cases h
    | some target =>
      dsimp only
      cases findCallee2ByPC callees 0 target with
      | none => intro h; cases h
      | some p =>
        dsimp only
        split
        · cases p.2.execSpec (st.cpu.r .rdi) (st.cpu.r .rsi) (st.cpu.r .rdx) (st.cpu.r .rcx) st.cpu.heap with
          | none => intro h; cases h
          | some _ => intro _; rfl
        · intro h; cases h

/-- Extended program bundle with raw machine bytes and linked `CalleeRegionContract`s. -/
structure Ext2Prog where
  layout    : Layout
  codeBytes : List UInt8
  callees   : List CalleeRegionContract

def findExt2AtPC (decoded : List (Nat × Ext2Inst × Nat)) (pc : Nat) : Option (Ext2Inst × Nat) :=
  match decoded.find? (fun p => p.1 == pc) with
  | some (_, inst, len) => some (inst, len)
  | none => none

/-- Deterministic execution of a decoded `Ext2Prog` accumulating exact
    `ResourceUnit.InclusiveNativeInstructions`. -/
def execExt2Run (L : Layout) (a : Call) (callees : List CalleeRegionContract) (S : Nat)
    (havoc : Nat → Gpr → W) (decoded : List (Nat × Ext2Inst × Nat)) :
    Nat → Nat → Nat → Ext2State → Option (Ext2State × Nat)
  | 0, accInsns, _, st =>
    if st.cpu.ok && st.cpu.returned.isSome then some (st, accInsns) else none
  | fuel + 1, accInsns, callIdx, st =>
    if !st.cpu.ok then none
    else if st.cpu.returned.isSome then some (st, accInsns)
    else
      match findExt2AtPC decoded st.cpu.pc with
      | none => none
      | some (inst, len) =>
        let (st', cost, callIdx') := stepExt2Inst L a callees S havoc callIdx st (st.cpu.pc + len) inst
        if st'.cpu.ok then execExt2Run L a callees S havoc decoded fuel (accInsns + cost) callIdx' st'
        else none

def execExt2Prog (P : Ext2Prog) (a : Call) (S : Nat) (ymm0 : ExtYmmFile)
    (havoc : Nat → Gpr → W) (fuel : Nat) : Option (Ext2State × Nat) :=
  match decodeExt2Prog P.codeBytes with
  | none => none
  | some decoded => execExt2Run P.layout a P.callees S havoc decoded fuel 0 0 ⟨entry a, ymm0⟩

/-- Exact computable inclusive native instruction bound (`ResourceUnit.InclusiveNativeInstructions`)
    for a decoded instruction stream at input measure `S` (ZERO existential `∃ N`!). -/
def sumExt2InstBounds (callees : List CalleeRegionContract) (S : Nat) :
    List (Nat × Ext2Inst × Nat) → Nat
  | [] => 0
  | (pc, .callRel32 rel, len) :: rest =>
    let cost := match applyRel32 (pc + len) rel with
      | some target =>
        match findCallee2ByPC callees 0 target with
        | some (_, c) => 1 + c.stepBoundFn S + 1
        | none => 0
      | none => 0
    cost + sumExt2InstBounds callees S rest
  | _ :: rest => 1 + sumExt2InstBounds callees S rest

/-- Exact computable peak stack bytes required across the caller frame and all linked callees. -/
def maxExt2PeakStack (L : Layout) (callees : List CalleeRegionContract) (S : Nat) :
    List (Nat × Ext2Inst × Nat) → Nat
  | [] => L.frame
  | (pc, .callRel32 rel, len) :: rest =>
    let cPeak := match applyRel32 (pc + len) rel with
      | some target =>
        match findCallee2ByPC callees 0 target with
        | some (_, c) => L.frame + 8 + c.peakStackFn S
        | none => L.frame
      | none => L.frame
    max cPeak (maxExt2PeakStack L callees S rest)
  | _ :: rest => maxExt2PeakStack L callees S rest

def derivedInclusiveBound (P : Ext2Prog) (S : Nat) : Nat :=
  match decodeExt2Prog P.codeBytes with
  | none => 0
  | some decoded => sumExt2InstBounds P.callees S decoded

def derivedPeakStack (P : Ext2Prog) (S : Nat) : Nat :=
  match decodeExt2Prog P.codeBytes with
  | none => P.layout.frame
  | some decoded => maxExt2PeakStack P.layout P.callees S decoded

def ext2StepFuel (P : Ext2Prog) : Nat :=
  match decodeExt2Prog P.codeBytes with
  | none => 0
  | some decoded => decoded.length

/-! ============================================================================
    SECTION 4: Source Specification IR (`Ext2SpecStmt`) & Symbolic Validator
    ============================================================================ -/

/-- Source specification statements covering `imulMemImm32`, `rol64`, `rol64Cl`,
    all 7 32-bit zero-extending ALU/shift ops, big-endian `loadBE32`/`loadBE64`/`storeBE32`/`storeBE64`,
    AVX2 32-byte `vpcmpeqb`+`vpmovmskb` lane match, and linked `callSW`. -/
inductive Ext2SpecStmt where
  | nop
  | setConst      (dst : Nat) (imm : W)
  | copy          (dst src : Nat)
  | imulImm32     (dst src : Nat) (imm : BitVec 32)
  | imulMemImm32  (dst base : Nat) (disp : W) (imm : BitVec 32)
  | rol64         (dst src : Nat) (n : Nat)
  | rol64Cl       (dst src amt : Nat)
  | alu32         (op : Ext2Alu32Op) (dst lhs rhs : Nat)
  | alu32Imm      (op : Ext2Alu32Op) (dst src : Nat) (imm : Nat)
  | bswap32       (dst src : Nat)
  | bswap64       (dst src : Nat)
  | loadBE32      (dst base : Nat) (disp : W)
  | loadBE64      (dst base : Nat) (disp : W)
  | storeBE32     (base : Nat) (disp : W) (val : Nat)
  | storeBE64     (base : Nat) (disp : W) (val : Nat)
  | avx2Match32   (dst baseA : Nat) (dispA : W) (baseB : Nat) (dispB : W)
  | callSW        (dst calleeIdx : Nat) (args : List Nat)
  | seq           (s1 s2 : Ext2SpecStmt)
  deriving DecidableEq, Repr

structure Ext2SpecProg where
  retSlot             : Nat
  allowedWriteRegions : List Nat
  body                : Ext2SpecStmt
  deriving DecidableEq, Repr

def updSlot2 (env : Nat → W) (k : Nat) (v : W) : Nat → W :=
  fun i => if i == k then v else env i

def initSlot2 (a0 a1 a2 a3 : W) : Nat → W
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => 0#64

def getArg2 (env : Nat → W) (args : List Nat) (i : Nat) : W :=
  match args[i]? with | some s => env s | none => 0#64

/-- Fail-closed concrete source evaluator for `Ext2SpecStmt`. -/
def evalExt2SpecStmt (a : Call) (callees : List CalleeRegionContract) (allowed : List Nat) :
    Ext2SpecStmt → (Nat → W) → Buf → Option ((Nat → W) × Buf)
  | .nop, env, h => some (env, h)
  | .setConst dst imm, env, h => some (updSlot2 env dst imm, h)
  | .copy dst src, env, h => some (updSlot2 env dst (env src), h)
  | .imulImm32 dst src imm, env, h => some (updSlot2 env dst (imulImm32 (env src) imm), h)
  | .imulMemImm32 dst base disp imm, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | some (_, o, _) => (loadBytes h o 8).map fun v => (updSlot2 env dst (imulImm32 v imm), h)
    | none => none
  | .rol64 dst src n, env, h => some (updSlot2 env dst (rol64 (env src) n), h)
  | .rol64Cl dst src amt, env, h => some (updSlot2 env dst (rol64 (env src) (env amt).toNat), h)
  | .alu32 op dst lhs rhs, env, h => some (updSlot2 env dst (evalExt2Alu32 op (env lhs) (env rhs)), h)
  | .alu32Imm op dst src imm, env, h => some (updSlot2 env dst (evalExt2Alu32 op (env src) (w imm)), h)
  | .bswap32 dst src, env, h => some (updSlot2 env dst (bswap32 (env src)), h)
  | .bswap64 dst src, env, h => some (updSlot2 env dst (bswap64 (env src)), h)
  | .loadBE32 dst base disp, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | some (_, o, _) => (loadBytes h o 4).map fun v => (updSlot2 env dst (bswap32 v), h)
    | none => none
  | .loadBE64 dst base disp, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | some (_, o, _) => (loadBytes h o 8).map fun v => (updSlot2 env dst (bswap64 v), h)
    | none => none
  | .storeBE32 base disp val, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap32 (env val)) 4 h) else none
    | _ => none
  | .storeBE64 base disp val, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap64 (env val)) 8 h) else none
    | _ => none
  | .avx2Match32 dst baseA dispA baseB dispB, env, h =>
    match locateIdx a.regions 0 0 (env baseA + dispA).toNat 32,
          locateIdx a.regions 0 0 (env baseB + dispB).toNat 32 with
    | some (_, oA, _), some (_, oB, _) =>
      match loadBytes256 h oA, loadBytes256 h oB with
      | some vA, some vB => some (updSlot2 env dst (vpmovmskb256 (vpcmpeqb256 vA vB)), h)
      | _, _ => none
    | _, _ => none
  | .callSW dst cIdx args, env, h =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         regionsWritable a.regions c.writableRegions &&
         c.writableRegions.all allowed.contains then
        (c.execSpec (getArg2 env args 0) (getArg2 env args 1)
          (getArg2 env args 2) (getArg2 env args 3) h).map fun (rv, h') => (updSlot2 env dst rv, h')
      else none
  | .seq s1 s2, env, h =>
    match evalExt2SpecStmt a callees allowed s1 env h with
    | none => none
    | some (env1, h1) => evalExt2SpecStmt a callees allowed s2 env1 h1

def evalExt2SpecProg (spec : Ext2SpecProg) (a : Call) (callees : List CalleeRegionContract) :
    Option (W × Buf) :=
  let env0 := initSlot2 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
  (evalExt2SpecStmt a callees spec.allowedWriteRegions spec.body env0 a.heap0).map fun (env1, h1) =>
    (env1 spec.retSlot, h1)

/-! ### Symbolic Value Algebra & Straight-Line Validator (`validateBoundExt2`) -/

/-- Symbolic scalar expression over initial SysV arguments and memory/call effects. -/
inductive Sym2Val where
  | arg         (idx : Nat)
  | lit         (v : W)
  | imulImm32   (x : Sym2Val) (imm : BitVec 32)
  | rol64       (x : Sym2Val) (n : Nat)
  | rol64Cl     (x amt : Sym2Val)
  | alu32       (op : Ext2Alu32Op) (x y : Sym2Val)
  | bswap32     (x : Sym2Val)
  | bswap64     (x : Sym2Val)
  | loadVal     (id : Nat)
  | avxMatchVal (id : Nat)
  | callRet     (id : Nat)
  deriving DecidableEq, Repr

/-- Symbolic YMM vector expression tracking `vmovdquLoad` and `vpcmpeqb` lanes. -/
inductive Sym2Ymm where
  | undef
  | load256  (id : Nat)
  | pcmpeqb  (a b : Sym2Ymm)
  deriving DecidableEq, Repr

/-- Recorded memory/call effect trace (checked in exact program order between native and source!). -/
inductive Sym2Effect where
  | loadLE    (id : Nat) (addr : Sym2Val) (disp : W) (width : Nat)
  | load256   (id : Nat) (addr : Sym2Val) (disp : W)
  | storeLE   (addr : Sym2Val) (disp : W) (val : Sym2Val) (width : Nat)
  | callSite  (id : Nat) (calleeIdx : Nat) (a0 a1 a2 a3 : Sym2Val)
  deriving DecidableEq, Repr

/-- Symbolic machine state for `Ext2Inst`. -/
structure Sym2State where
  regs    : Gpr → Option Sym2Val
  ymms    : YmmReg → Sym2Ymm
  effects : List Sym2Effect
  nextId  : Nat
  vzeroed : Bool

def Sym2State.init : Sym2State :=
  { regs := fun
      | .rdi => some (.arg 0) | .rsi => some (.arg 1)
      | .rdx => some (.arg 2) | .rcx => some (.arg 3)
      | _ => none
    ymms := fun _ => .undef
    effects := []
    nextId := 0
    vzeroed := false }

def Sym2State.setReg (st : Sym2State) (r : Gpr) (v : Option Sym2Val) : Sym2State :=
  { st with regs := fun q => if q == r then v else st.regs q }

def Sym2State.setYmm (st : Sym2State) (y : YmmReg) (v : Sym2Ymm) : Sym2State :=
  { st with ymms := fun q => if q == y then v else st.ymms q }

/-- Symbolic step for one decoded `Ext2Inst` (supporting `mov` + `bswap` for `loadBE`/`storeBE`,
    `imul`, `rol`, 32-bit ALU/shifts, AVX2 `vmovdqu`/`vpcmpeqb`/`vpmovmskb`/`vzeroupper`,
    and linked `callRel32`!). Returns `some (nextState, returned)` on valid step, `none` on reject. -/
def sym2StepInst (callees : List CalleeRegionContract) (allowed : List Nat)
    (st : Sym2State) (pc len : Nat) : Ext2Inst → Option (Sym2State × Bool)
  | .base (.reg (.movRR dst src)) =>
    if dst.isSysVPreserved || dst == .rsp then none
    else (st.regs src).map fun v => (st.setReg dst (some v), false)
  | .base (.reg (.movImm32Z dst imm)) =>
    if dst.isSysVPreserved || dst == .rsp then none
    else some (st.setReg dst (some (.lit (imm.setWidth 64))), false)
  | .base (.reg (.movImm32S dst imm)) =>
    if dst.isSysVPreserved || dst == .rsp then none
    else some (st.setReg dst (some (.lit (imm.signExtend 64))), false)
  | .base (.reg (.movImm64 dst imm)) =>
    if dst.isSysVPreserved || dst == .rsp then none
    else some (st.setReg dst (some (.lit imm)), false)
  | .base (.load false dst ⟨base, none, disp⟩) =>
    if dst.isSysVPreserved || dst == .rsp || base == .rbp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setReg dst (some (.loadVal id)) with
         effects := st.effects ++ [.loadLE id b disp 8], nextId := id + 1 }, false)
  | .base (.loadZ .w32 dst ⟨base, none, disp⟩) =>
    if dst.isSysVPreserved || dst == .rsp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setReg dst (some (.loadVal id)) with
         effects := st.effects ++ [.loadLE id b disp 4], nextId := id + 1 }, false)
  | .base (.store false ⟨base, none, disp⟩ src) =>
    if base == .rbp then none
    else match st.regs base, st.regs src with
    | some b, some v =>
      some ({ st with effects := st.effects ++ [.storeLE b disp v 8] }, false)
    | _, _ => none
  | .base (.storeN .w32 ⟨base, none, disp⟩ src) =>
    match st.regs base, st.regs src with
    | some b, some v =>
      some ({ st with effects := st.effects ++ [.storeLE b disp v 4] }, false)
    | _, _ => none
  | .base (.reg .ret) => some (st, true)
  | .imulRegImm32 dst src imm =>
    if dst.isSysVPreserved || dst == .rsp then none
    else (st.regs src).map fun v => (st.setReg dst (some (.imulImm32 v imm)), false)
  | .imulMemImm32 dst base disp imm =>
    if dst.isSysVPreserved || dst == .rsp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setReg dst (some (.imulImm32 (.loadVal id) imm)) with
         effects := st.effects ++ [.loadLE id b disp.toW 8], nextId := id + 1 }, false)
  | .rol64Imm8 r imm =>
    if r.isSysVPreserved || r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.rol64 v imm.toNat)), false)
  | .rol64Cl r =>
    if r.isSysVPreserved || r == .rsp then none
    else match st.regs r, st.regs .rcx with
    | some v, some amt => some (st.setReg r (some (.rol64Cl v amt)), false)
    | _, _ => none
  | .alu32RR op dst src =>
    if dst.isSysVPreserved || dst == .rsp then none
    else match st.regs dst, st.regs src with
    | some lhs, some rhs =>
      let op2 : Ext2Alu32Op := match op with
        | .add32 => .add32 | .sub32 => .sub32 | .and32 => .and32 | .or32 => .or32 | .xor32 => .xor32
      some (st.setReg dst (some (.alu32 op2 lhs rhs)), false)
    | _, _ => none
  | .shl32Imm8 r imm =>
    if r.isSysVPreserved || r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.alu32 .shl32 v (.lit (w imm.toNat)))), false)
  | .shr32Imm8 r imm =>
    if r.isSysVPreserved || r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.alu32 .shr32 v (.lit (w imm.toNat)))), false)
  | .shl32Cl r =>
    if r.isSysVPreserved || r == .rsp then none
    else match st.regs r, st.regs .rcx with
    | some v, some amt => some (st.setReg r (some (.alu32 .shl32 v amt)), false)
    | _, _ => none
  | .shr32Cl r =>
    if r.isSysVPreserved || r == .rsp then none
    else match st.regs r, st.regs .rcx with
    | some v, some amt => some (st.setReg r (some (.alu32 .shr32 v amt)), false)
    | _, _ => none
  | .bswap32 r =>
    if r.isSysVPreserved || r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.bswap32 v)), false)
  | .bswap64 r =>
    if r.isSysVPreserved || r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.bswap64 v)), false)
  | .vmovdquLoad dst base disp =>
    (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setYmm dst (.load256 id) with
         effects := st.effects ++ [.load256 id b disp.toW], nextId := id + 1, vzeroed := false }, false)
  | .vpcmpeqb dst src1 src2 =>
    some ({ st.setYmm dst (.pcmpeqb (st.ymms src1) (st.ymms src2)) with vzeroed := false }, false)
  | .vpmovmskb dst src =>
    if dst.isSysVPreserved || dst == .rsp then none
    else match st.ymms src with
    | .pcmpeqb (.load256 idA) (.load256 idB) =>
      if idB == idA + 1 then some (st.setReg dst (some (.avxMatchVal idA)), false)
      else none
    | _ => none
  | .vzeroupper =>
    some ({ st with ymms := fun _ => .undef, vzeroed := true }, false)
  | .callRel32 rel =>
    match applyRel32 (pc + len) rel with
    | none => none
    | some target =>
      match findCallee2ByPC callees 0 target with
      | none => none
      | some (cIdx, c) =>
        if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
           c.writableRegions.all allowed.contains &&
           (st.regs .rdi).isSome && (st.regs .rsi).isSome &&
           (st.regs .rdx).isSome && (st.regs .rcx).isSome then
          let a0 := (st.regs .rdi).getD (.lit 0#64)
          let a1 := (st.regs .rsi).getD (.lit 0#64)
          let a2 := (st.regs .rdx).getD (.lit 0#64)
          let a3 := (st.regs .rcx).getD (.lit 0#64)
          let id := st.nextId
          let regs' : Gpr → Option Sym2Val := fun q =>
            if q == .rax then some (.callRet id)
            else if q.isSysVPreserved then st.regs q
            else none
          some ({ st with
            regs := regs',
            effects := st.effects ++ [.callSite id cIdx a0 a1 a2 a3],
            nextId := id + 1 }, false)
        else none
  | _ => none

/-- Execute a decoded instruction list symbolically until `ret`. -/
def sym2ExecNative (callees : List CalleeRegionContract) (allowed : List Nat) :
    List (Nat × Ext2Inst × Nat) → Sym2State → Option Sym2State
  | [], _ => none
  | [(pc, inst, len)], st =>
    match sym2StepInst callees allowed st pc len inst with
    | some (st', true) => some st'
    | _ => none
  | (pc, inst, len) :: rest, st =>
    match sym2StepInst callees allowed st pc len inst with
    | some (st', false) => sym2ExecNative callees allowed rest st'
    | _ => none

/-- Symbolic execution of the source `Ext2SpecStmt` producing the canonical `Sym2Val` and
    effect trace (matching `loadBE` → `loadLE`+`bswap`, `storeBE` → `bswap`+`storeLE`,
    `avx2Match32` → `load256`+`load256`+`avxMatchVal`, and `callSW` → `callSite`). -/
def sym2ExecSpec (callees : List CalleeRegionContract) (allowed : List Nat) :
    Ext2SpecStmt → (Nat → Option Sym2Val) → List Sym2Effect → Nat →
    Option ((Nat → Option Sym2Val) × List Sym2Effect × Nat)
  | .nop, env, effs, nid => some (env, effs, nid)
  | .setConst dst imm, env, effs, nid =>
    some (fun k => if k == dst then some (.lit imm) else env k, effs, nid)
  | .copy dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some v else env k, effs, nid)
  | .imulImm32 dst src imm, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.imulImm32 v imm) else env k, effs, nid)
  | .imulMemImm32 dst base disp imm, env, effs, nid =>
    (env base).map fun b =>
      (fun k => if k == dst then some (.imulImm32 (.loadVal nid) imm) else env k,
       effs ++ [.loadLE nid b disp 8], nid + 1)
  | .rol64 dst src n, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.rol64 v n) else env k, effs, nid)
  | .rol64Cl dst src amt, env, effs, nid =>
    match env src, env amt with
    | some v, some a => some (fun k => if k == dst then some (.rol64Cl v a) else env k, effs, nid)
    | _, _ => none
  | .alu32 op dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.alu32 op x y) else env k, effs, nid)
    | _, _ => none
  | .alu32Imm op dst src imm, env, effs, nid =>
    (env src).map fun x =>
      (fun k => if k == dst then some (.alu32 op x (.lit (w imm))) else env k, effs, nid)
  | .bswap32 dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.bswap32 v) else env k, effs, nid)
  | .bswap64 dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.bswap64 v) else env k, effs, nid)
  | .loadBE32 dst base disp, env, effs, nid =>
    (env base).map fun b =>
      (fun k => if k == dst then some (.bswap32 (.loadVal nid)) else env k,
       effs ++ [.loadLE nid b disp 4], nid + 1)
  | .loadBE64 dst base disp, env, effs, nid =>
    (env base).map fun b =>
      (fun k => if k == dst then some (.bswap64 (.loadVal nid)) else env k,
       effs ++ [.loadLE nid b disp 8], nid + 1)
  | .storeBE32 base disp val, env, effs, nid =>
    match env base, env val with
    | some b, some v => some (env, effs ++ [.storeLE b disp (.bswap32 v) 4], nid)
    | _, _ => none
  | .storeBE64 base disp val, env, effs, nid =>
    match env base, env val with
    | some b, some v => some (env, effs ++ [.storeLE b disp (.bswap64 v) 8], nid)
    | _, _ => none
  | .avx2Match32 dst baseA dispA baseB dispB, env, effs, nid =>
    match env baseA, env baseB with
    | some bA, some bB =>
      some (fun k => if k == dst then some (.avxMatchVal nid) else env k,
            effs ++ [.load256 nid bA dispA, .load256 (nid + 1) bB dispB], nid + 2)
    | _, _ => none
  | .callSW dst cIdx args, env, effs, nid =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         c.writableRegions.all allowed.contains &&
         args.all (fun s => (env s).isSome) then
        let g (i : Nat) : Sym2Val :=
          match args[i]? with | some s => (env s).getD (.lit 0#64) | none => .lit 0#64
        some (fun k => if k == dst then some (.callRet nid) else env k,
              effs ++ [.callSite nid cIdx (g 0) (g 1) (g 2) (g 3)], nid + 1)
      else none
  | .seq s1 s2, env, effs, nid =>
    match sym2ExecSpec callees allowed s1 env effs nid with
    | none => none
    | some (env1, effs1, nid1) => sym2ExecSpec callees allowed s2 env1 effs1 nid1

def initSym2SpecEnv : Nat → Option Sym2Val
  | 0 => some (.arg 0) | 1 => some (.arg 1) | 2 => some (.arg 2) | 3 => some (.arg 3) | _ => none

/-- Decidable closed-form translation validator (`validateBoundExt2`):
    checks that `P.codeBytes` decodes completely, every PC is strictly advancing (zero overlap),
    `P.layout.frame = 0` (leaf/caller-frame convention), symbolic native execution matches
    the source `Ext2SpecProg`'s return value AND exact effect trace (loads, `loadBE`/`storeBE`
    via `mov`+`bswap`, AVX2 `vpcmpeqb`+`vpmovmskb`, and linked `call_sw`). -/
def decodedStrictPCs : Nat → List (Nat × Ext2Inst × Nat) → Bool
  | _, [] => true
  | cur, (pc, _, len) :: rest => (pc == cur) && (0 < len) && decodedStrictPCs (cur + len) rest

def validateBoundExt2 (P : Ext2Prog) (spec : Ext2SpecProg) : Bool :=
  if P.layout.frame != 0 then false
  else match decodeExt2Prog P.codeBytes with
  | none => false
  | some decoded =>
    if !decodedStrictPCs 0 decoded then false
    else match sym2ExecNative P.callees spec.allowedWriteRegions decoded Sym2State.init,
               sym2ExecSpec P.callees spec.allowedWriteRegions spec.body initSym2SpecEnv [] 0 with
    | some natSt, some (specEnv, specEffs, _) =>
      match natSt.regs .rax, specEnv spec.retSlot with
      | some natRet, some specRet =>
        (natRet == specRet) && (natSt.effects == specEffs)
      | _, _ => false
    | _, _ => false

/-! ============================================================================
    SECTION 5: Closed-Form Soundness Theorem (`validateBound_run`)
    ============================================================================ -/

/-- Concrete evaluation context mapping symbolic IDs (`loadVal`, `load256`, `callRet`)
    to concrete values produced along the execution trace. -/
structure Sym2EvalCtx where
  a       : Call
  loads   : Nat → W
  loads256 : Nat → Ymm
  calls   : Nat → W

def Sym2Val.eval (ctx : Sym2EvalCtx) : Sym2Val → W
  | .arg 0 => ctx.a.regs .rdi
  | .arg 1 => ctx.a.regs .rsi
  | .arg 2 => ctx.a.regs .rdx
  | .arg 3 => ctx.a.regs .rcx
  | .arg _ => 0#64
  | .lit v => v
  | .imulImm32 x imm => NobleNativeExt.imulImm32 (x.eval ctx) imm
  | .rol64 x n => NobleNativeExt.rol64 (x.eval ctx) n
  | .rol64Cl x amt => NobleNativeExt.rol64 (x.eval ctx) (amt.eval ctx).toNat
  | .alu32 op x y => evalExt2Alu32 op (x.eval ctx) (y.eval ctx)
  | .bswap32 x => NobleNativeExt.bswap32 (x.eval ctx)
  | .bswap64 x => NobleNativeExt.bswap64 (x.eval ctx)
  | .loadVal id => ctx.loads id
  | .avxMatchVal id => vpmovmskb256 (vpcmpeqb256 (ctx.loads256 id) (ctx.loads256 (id + 1)))
  | .callRet id => ctx.calls id

def Sym2Ymm.eval (ctx : Sym2EvalCtx) : Sym2Ymm → Option Ymm
  | .undef => none
  | .load256 id => some (ctx.loads256 id)
  | .pcmpeqb a b =>
    match a.eval ctx, b.eval ctx with
    | some va, some vb => some (vpcmpeqb256 va vb)
    | _, _ => none

/-- Concrete execution of an effect trace against heap `h0`, checking every `loadLE`/`load256`/
    `storeLE`/`callSite` agrees with `ctx` and yields final heap `hFin`. -/
def replayEffects (a : Call) (callees : List CalleeRegionContract) (allowed : List Nat)
    (ctx : Sym2EvalCtx) : List Sym2Effect → Buf → Option Buf
  | [], h => some h
  | .loadLE id base disp wd :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
    | some (_, o, _) =>
      match loadBytes h o wd with
      | some v => if v == ctx.loads id then replayEffects a callees allowed ctx rest h else none
      | none => none
    | none => none
  | .load256 id base disp :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
    | some (_, o, _) =>
      match loadBytes256 h o with
      | some v => if v == ctx.loads256 id then replayEffects a callees allowed ctx rest h else none
      | none => none
    | none => none
  | .storeLE base disp val wd :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
    | some (ridx, o, true) =>
      if allowed.contains ridx then
        replayEffects a callees allowed ctx rest (writeBytes o (val.eval ctx) wd h)
      else none
    | _ => none
  | .callSite id cIdx a0 a1 a2 a3 :: rest, h =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         regionsWritable a.regions c.writableRegions &&
         c.writableRegions.all allowed.contains then
        match c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h with
        | some (rv, h') =>
          if rv == ctx.calls id then replayEffects a callees allowed ctx rest h' else none
        | none => none
      else none

private theorem replayEffects_append (a : Call) (callees : List CalleeRegionContract)
    (allowed : List Nat) (ctx : Sym2EvalCtx) :
    ∀ (e1 e2 : List Sym2Effect) (h0 h2 : Buf),
      replayEffects a callees allowed ctx (e1 ++ e2) h0 = some h2 ↔
      ∃ h1, replayEffects a callees allowed ctx e1 h0 = some h1 ∧
            replayEffects a callees allowed ctx e2 h1 = some h2
  | [], e2, h0, h2 => by simp [replayEffects]
  | eff :: e1, e2, h0, h2 => by
    cases eff with
    | loadLE id base disp wd =>
      simp only [List.cons_append, replayEffects]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes h0 o wd with
        | none => simp
        | some v => simp only; split <;> simp [replayEffects_append]
    | load256 id base disp =>
      simp only [List.cons_append, replayEffects]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes256 h0 o with
        | none => simp
        | some v => simp only; split <;> simp [replayEffects_append]
    | storeLE base disp val wd =>
      simp only [List.cons_append, replayEffects]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => simp
        | true => simp only; split <;> simp [replayEffects_append]
    | callSite id cIdx a0 a1 a2 a3 =>
      simp only [List.cons_append, replayEffects]
      cases callees[cIdx]? with
      | none => simp
      | some c =>
        simp only; split
        · cases c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h0 with
          | none => simp
          | some rh => rcases rh with ⟨rv, h1⟩; simp only; split <;> simp [replayEffects_append]
        · simp


/-- Structural freshness: every symbolic ID referenced in `v` is `< nid`. -/
def Sym2Val.fresh (nid : Nat) : Sym2Val → Prop
  | .arg _ | .lit _ => True
  | .imulImm32 x _ | .rol64 x _ | .bswap32 x | .bswap64 x => x.fresh nid
  | .rol64Cl x y | .alu32 _ x y => x.fresh nid ∧ y.fresh nid
  | .loadVal id | .callRet id => id < nid
  | .avxMatchVal id => id + 1 < nid

def Sym2Effect.fresh (nid : Nat) : Sym2Effect → Prop
  | .loadLE id b _ _ => id < nid ∧ b.fresh nid
  | .load256 id b _ => id < nid ∧ b.fresh nid
  | .storeLE b _ v _ => b.fresh nid ∧ v.fresh nid
  | .callSite id _ a0 a1 a2 a3 => id < nid ∧ a0.fresh nid ∧ a1.fresh nid ∧ a2.fresh nid ∧ a3.fresh nid

private theorem Sym2Val.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {v : Sym2Val}, v.fresh n1 → v.fresh n2
  | .arg _, _ => trivial
  | .lit _, _ => trivial
  | .imulImm32 v _, h => Sym2Val.fresh_mono hle (v := v) h
  | .rol64 v _, h => Sym2Val.fresh_mono hle (v := v) h
  | .bswap32 v, h => Sym2Val.fresh_mono hle (v := v) h
  | .bswap64 v, h => Sym2Val.fresh_mono hle (v := v) h
  | .rol64Cl v1 v2, ⟨h1, h2⟩ => ⟨Sym2Val.fresh_mono hle (v := v1) h1, Sym2Val.fresh_mono hle (v := v2) h2⟩
  | .alu32 _ v1 v2, ⟨h1, h2⟩ => ⟨Sym2Val.fresh_mono hle (v := v1) h1, Sym2Val.fresh_mono hle (v := v2) h2⟩
  | .loadVal _, h => Nat.lt_of_lt_of_le h hle
  | .callRet _, h => Nat.lt_of_lt_of_le h hle
  | .avxMatchVal _, h => Nat.lt_of_lt_of_le h hle

private theorem Sym2Effect.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {e : Sym2Effect}, e.fresh n1 → e.fresh n2
  | .loadLE _ _ _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Sym2Val.fresh_mono hle h2⟩
  | .load256 _ _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Sym2Val.fresh_mono hle h2⟩
  | .storeLE _ _ _ _, ⟨h1, h2⟩ => ⟨Sym2Val.fresh_mono hle h1, Sym2Val.fresh_mono hle h2⟩
  | .callSite _ _ _ _ _ _, ⟨h0, h1, h2, h3, h4⟩ =>
    ⟨Nat.lt_of_lt_of_le h0 hle, Sym2Val.fresh_mono hle h1, Sym2Val.fresh_mono hle h2,
      Sym2Val.fresh_mono hle h3, Sym2Val.fresh_mono hle h4⟩

private theorem Sym2Val.eval_congr_lt {ctx0 ctx1 : Sym2EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
      ctx1.calls i = ctx0.calls i) :
    ∀ {v : Sym2Val}, v.fresh nid → v.eval ctx1 = v.eval ctx0
  | .arg i, _ => by cases i with | zero => simp [Sym2Val.eval, ha] | succ i =>
      cases i with | zero => simp [Sym2Val.eval, ha] | succ i =>
        cases i with | zero => simp [Sym2Val.eval, ha] | succ i =>
          cases i <;> simp [Sym2Val.eval, ha]
  | .lit _, _ => rfl
  | .imulImm32 v _, h => by simp [Sym2Val.eval, Sym2Val.eval_congr_lt ha hagree (v := v) h]
  | .rol64 v _, h => by simp [Sym2Val.eval, Sym2Val.eval_congr_lt ha hagree (v := v) h]
  | .rol64Cl v1 v2, ⟨h1, h2⟩ => by
      simp [Sym2Val.eval, Sym2Val.eval_congr_lt ha hagree (v := v1) h1,
        Sym2Val.eval_congr_lt ha hagree (v := v2) h2]
  | .alu32 _ v1 v2, ⟨h1, h2⟩ => by
      simp [Sym2Val.eval, Sym2Val.eval_congr_lt ha hagree (v := v1) h1,
        Sym2Val.eval_congr_lt ha hagree (v := v2) h2]
  | .bswap32 v, h => by simp [Sym2Val.eval, Sym2Val.eval_congr_lt ha hagree (v := v) h]
  | .bswap64 v, h => by simp [Sym2Val.eval, Sym2Val.eval_congr_lt ha hagree (v := v) h]
  | .loadVal id, h => (hagree id h).1
  | .callRet id, h => (hagree id h).2.2
  | .avxMatchVal id, h => by
    have hlt : id + 1 < nid := h
    simp only [Sym2Val.eval, (hagree id (by omega)).2.1, (hagree (id + 1) hlt).2.1]

private theorem replayEffects_congr_lt {a : Call} {callees : List CalleeRegionContract}
    {allowed : List Nat} {ctx0 ctx1 : Sym2EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
      ctx1.calls i = ctx0.calls i) :
    ∀ {effs : List Sym2Effect} (h : Buf),
      (∀ e ∈ effs, e.fresh nid) →
      replayEffects a callees allowed ctx1 effs h = replayEffects a callees allowed ctx0 effs h
  | [], _, _ => rfl
  | eff :: rest, h, hfr => by
    have h0 := hfr eff List.mem_cons_self
    have hr : ∀ e ∈ rest, e.fresh nid := fun e he => hfr e (List.mem_cons_of_mem _ he)
    cases eff with
    | loadLE id b disp wd =>
      simp only [replayEffects, Sym2Val.eval_congr_lt ha hagree h0.2, (hagree id h0.1).1]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat wd with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes h o wd with
        | none => rfl
        | some v =>
          simp only
          split
          · exact replayEffects_congr_lt ha hagree h hr
          · rfl
    | load256 id b disp =>
      simp only [replayEffects, Sym2Val.eval_congr_lt ha hagree h0.2, (hagree id h0.1).2.1]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat 32 with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes256 h o with
        | none => rfl
        | some v =>
          simp only
          split
          · exact replayEffects_congr_lt ha hagree h hr
          · rfl
    | storeLE b disp v wd =>
      simp only [replayEffects, Sym2Val.eval_congr_lt ha hagree h0.1, Sym2Val.eval_congr_lt ha hagree h0.2]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat wd with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => rfl
        | true =>
          simp only
          split
          · exact replayEffects_congr_lt ha hagree _ hr
          · rfl
    | callSite id cIdx a0 a1 a2 a3 =>
      simp only [replayEffects,
        Sym2Val.eval_congr_lt ha hagree h0.2.1, Sym2Val.eval_congr_lt ha hagree h0.2.2.1,
        Sym2Val.eval_congr_lt ha hagree h0.2.2.2.1, Sym2Val.eval_congr_lt ha hagree h0.2.2.2.2,
        (hagree id h0.1).2.2]
      cases callees[cIdx]? with
      | none => rfl
      | some c =>
        cases hcond : (c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
            regionsWritable a.regions c.writableRegions && c.writableRegions.all allowed.contains)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        · simp only [hcond, ↓reduceIte]
          cases c.execSpec (a0.eval ctx0) (a1.eval ctx0) (a2.eval ctx0) (a3.eval ctx0) h with
          | none => rfl
          | some rh =>
            simp only
            split
            · exact replayEffects_congr_lt ha hagree rh.2 hr
            · rfl

/-- Exact soundness of symbolic source execution (`sym2ExecSpec`) with respect to concrete
    evaluation (`evalExt2SpecStmt`). -/
private theorem sym2ExecSpec_sound (a : Call) (callees : List CalleeRegionContract) (allowed : List Nat) :
    ∀ (s : Ext2SpecStmt) (envC envC' : Nat → W) (envS envS' : Nat → Option Sym2Val)
      (effs0 effs' : List Sym2Effect) (nid0 nid' : Nat) (h0 h' : Buf) (ctx0 : Sym2EvalCtx),
      ctx0.a = a →
      (∀ k v, envS k = some v → v.eval ctx0 = envC k ∧ v.fresh nid0) →
      sym2ExecSpec callees allowed s envS effs0 nid0 = some (envS', effs', nid') →
      evalExt2SpecStmt a callees allowed s envC h0 = some (envC', h') →
      ∃ ctx1 : Sym2EvalCtx, ∃ newEffs : List Sym2Effect,
        ctx1.a = a ∧
        effs' = effs0 ++ newEffs ∧
        nid0 ≤ nid' ∧
        (∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
          ctx1.calls i = ctx0.calls i) ∧
        (∀ e ∈ newEffs, e.fresh nid') ∧
        (∀ k v, envS' k = some v → v.eval ctx1 = envC' k ∧ v.fresh nid') ∧
        replayEffects a callees allowed ctx1 newEffs h0 = some h' := by
  intro s
  induction s with
  | nop =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    cases hs; cases he
    exact ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
      (fun _ h => by cases h), hrel, rfl⟩
  | setConst dst imm =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    cases hs; cases he
    refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
      (fun _ h => by cases h), ?_, rfl⟩
    intro k v hk; by_cases hkd : k == dst
    · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
      exact ⟨by simp [updSlot2, hkd, Sym2Val.eval], trivial⟩
    · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
      simpa [updSlot2, hkd] using hrel k v hk
  | copy dst src =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        simpa [updSlot2, hkd] using hrel src sv hsrc
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot2, hkd] using hrel k v hk
  | imulImm32 dst src imm =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot2, hkd] using hrel k v hk
  | rol64 dst src n =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot2, hkd] using hrel k v hk
  | rol64Cl dst src amt =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs
    cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      cases hamt : envS amt with
      | none => rw [hsrc, hamt] at hs; cases hs
      | some av =>
        rw [hsrc, hamt] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel src sv hsrc).1, (hrel amt av hamt).1],
            ⟨(hrel src sv hsrc).2, (hrel amt av hamt).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot2, hkd] using hrel k v hk
  | alu32 op dst lhs rhs =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
            ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot2, hkd] using hrel k v hk
  | alu32Imm op dst src imm =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs
    cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel src sv hsrc).1], ⟨(hrel src sv hsrc).2, trivial⟩⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot2, hkd] using hrel k v hk
  | bswap32 dst src =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot2, hkd] using hrel k v hk
  | bswap64 dst src =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot2, hkd] using hrel k v hk
  | imulMemImm32 dst base disp imm =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 8 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym2EvalCtx := { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
              ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
          have hbv := Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 8], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym2Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, ctx1], by simp [Sym2Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot2, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym2Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | loadBE32 dst base disp =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 4 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 4 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym2EvalCtx := { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
              ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
          have hbv := Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 4], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym2Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, ctx1], by simp [Sym2Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot2, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym2Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | loadBE64 dst base disp =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 8 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym2EvalCtx := { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
              ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
          have hbv := Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 8], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym2Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, ctx1], by simp [Sym2Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot2, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym2Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | storeBE32 base disp val =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      cases hv : envS val with
      | none => rw [hb, hv] at hs; cases hs
      | some vv =>
        rw [hb, hv] at hs; cases hs
        cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 4 with
        | none => rw [hloc] at he; cases he
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => rw [hloc] at he; cases he
          | true =>
            rw [hloc] at he; simp only at he
            split at he
            · rename_i hallow; cases he
              refine ⟨ctx0, [.storeLE bv disp (.bswap32 vv) 4], ha, rfl, Nat.le_refl _,
                fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, hrel, ?_⟩
              · intro e he'; simp at he'; subst he'
                exact ⟨(hrel base bv hb).2, (hrel val vv hv).2⟩
              · simp only [replayEffects, (hrel base bv hb).1, (hrel val vv hv).1, hloc, hallow,
                  ↓reduceIte, Sym2Val.eval]
            · cases he
  | storeBE64 base disp val =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      cases hv : envS val with
      | none => rw [hb, hv] at hs; cases hs
      | some vv =>
        rw [hb, hv] at hs; cases hs
        cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
        | none => rw [hloc] at he; cases he
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => rw [hloc] at he; cases he
          | true =>
            rw [hloc] at he; simp only at he
            split at he
            · rename_i hallow; cases he
              refine ⟨ctx0, [.storeLE bv disp (.bswap64 vv) 8], ha, rfl, Nat.le_refl _,
                fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, hrel, ?_⟩
              · intro e he'; simp at he'; subst he'
                exact ⟨(hrel base bv hb).2, (hrel val vv hv).2⟩
              · simp only [replayEffects, (hrel base bv hb).1, (hrel val vv hv).1, hloc, hallow,
                  ↓reduceIte, Sym2Val.eval]
            · cases he
  | avx2Match32 dst baseA dispA baseB dispB =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hbA : envS baseA with
    | none => rw [hbA] at hs; cases hs
    | some bAv =>
      cases hbB : envS baseB with
      | none => rw [hbA, hbB] at hs; cases hs
      | some bBv =>
        rw [hbA, hbB] at hs; cases hs
        cases hlocA : locateIdx a.regions 0 0 (envC baseA + dispA).toNat 32 with
        | none => rw [hlocA] at he; cases he
        | some pA =>
          rcases pA with ⟨ridxA, oA, wrA⟩
          cases hlocB : locateIdx a.regions 0 0 (envC baseB + dispB).toNat 32 with
          | none => rw [hlocA, hlocB] at he; cases he
          | some pB =>
            rcases pB with ⟨ridxB, oB, wrB⟩
            rw [hlocA, hlocB] at he; simp only at he
            cases hlA : loadBytes256 h0 oA with
            | none => rw [hlA] at he; cases he
            | some vA =>
              cases hlB : loadBytes256 h0 oB with
              | none => rw [hlA, hlB] at he; cases he
              | some vB =>
                rw [hlA, hlB] at he; cases he
                let ctx1 : Sym2EvalCtx :=
                  { ctx0 with loads256 := fun i =>
                      if i < nid0 then ctx0.loads256 i else if i == nid0 then vA else vB }
                have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
                    ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
                have hbAv := Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel baseA bAv hbA).2
                have hbBv := Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel baseB bBv hbB).2
                have hne : (nid0 + 1 == nid0) = false := by simp [beq_eq_false_iff_ne]
                refine ⟨ctx1, [.load256 nid0 bAv dispA, .load256 (nid0 + 1) bBv dispB], ha, rfl,
                  by omega, hag, ?_, ?_, ?_⟩
                · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                  rcases he' with rfl | rfl
                  · exact ⟨by omega, Sym2Val.fresh_mono (by omega) (hrel baseA bAv hbA).2⟩
                  · exact ⟨by omega, Sym2Val.fresh_mono (by omega) (hrel baseB bBv hbB).2⟩
                · intro k v hk; by_cases hkd : k == dst
                  · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
                    exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, ctx1, show ¬ (nid0 + 1 < nid0) by omega, hne],
                           by simp [Sym2Val.fresh]⟩
                  · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
                    exact ⟨by simp only [updSlot2, hkd, Bool.false_eq_true, ↓reduceIte]
                              rw [Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                           Sym2Val.fresh_mono (by omega) (hrel k v hk).2⟩
                · simp only [replayEffects, hbAv, hbBv, (hrel baseA bAv hbA).1, (hrel baseB bBv hbB).1,
                    hlocA, hlocB, hlA, hlB, ctx1, Nat.lt_irrefl, beq_self_eq_true,
                    show ¬ (nid0 + 1 < nid0) by omega, hne, Bool.false_eq_true, ↓reduceIte]
  | callSW dst cIdx args =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hc : callees[cIdx]? with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs he; simp only at hs he
      split at hs
      · rename_i hcondS
        split at he
        · rename_i hcondE
          cases hs
          cases hsp : c.execSpec (getArg2 envC args 0) (getArg2 envC args 1)
              (getArg2 envC args 2) (getArg2 envC args 3) h0 with
          | none => rw [hsp] at he; cases he
          | some rh =>
            rw [hsp] at he; cases he
            simp only [Bool.and_eq_true, List.all_eq_true] at hcondS
            have hargs_def : ∀ s ∈ args, (envS s).isSome = true := hcondS.2
            let ctx1 : Sym2EvalCtx :=
              { ctx0 with calls := fun i => if i < nid0 then ctx0.calls i else rh.1 }
            have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
                ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
            let g (i : Nat) : Sym2Val :=
              match args[i]? with | some s => (envS s).getD (.lit 0#64) | none => .lit 0#64
            have hg_ok : ∀ i, (g i).eval ctx1 = getArg2 envC args i ∧ (g i).fresh nid0 := by
              intro i; simp only [g, getArg2]
              cases hget : args[i]? with
              | none => exact ⟨rfl, trivial⟩
              | some s =>
                have hmem : s ∈ args := List.mem_of_getElem? hget
                have hdef := hargs_def s hmem
                cases hes : envS s with
                | none => rw [hes] at hdef; cases hdef
                | some sv =>
                  simp only [hes, Option.getD_some]
                  exact ⟨(Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel s sv hes).2).trans (hrel s sv hes).1,
                    (hrel s sv hes).2⟩
            refine ⟨ctx1, [.callSite nid0 cIdx (g 0) (g 1) (g 2) (g 3)], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
            · intro e he'; simp at he'; subst he'
              exact ⟨by omega, Sym2Val.fresh_mono (by omega) (hg_ok 0).2, Sym2Val.fresh_mono (by omega) (hg_ok 1).2,
                Sym2Val.fresh_mono (by omega) (hg_ok 2).2, Sym2Val.fresh_mono (by omega) (hg_ok 3).2⟩
            · intro k v hk; by_cases hkd : k == dst
              · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
                exact ⟨by simp [updSlot2, hkd, Sym2Val.eval, ctx1], by simp [Sym2Val.fresh]⟩
              · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
                exact ⟨by simp only [updSlot2, hkd, Bool.false_eq_true, ↓reduceIte]
                          rw [Sym2Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                       Sym2Val.fresh_mono (by omega) (hrel k v hk).2⟩
            · simp only [replayEffects, hc, hcondE, ↓reduceIte, (hg_ok 0).1, (hg_ok 1).1,
                (hg_ok 2).1, (hg_ok 3).1, hsp, ctx1, Nat.lt_irrefl, beq_self_eq_true]
        · cases he
      · cases hs
  | seq s1 s2 ih1 ih2 =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym2ExecSpec] at hs; simp only [evalExt2SpecStmt] at he
    cases hs1 : sym2ExecSpec callees allowed s1 envS effs0 nid0 with
    | none => rw [hs1] at hs; cases hs
    | some p1 =>
      rcases p1 with ⟨envS1, effs1, nid1⟩
      rw [hs1] at hs
      cases he1 : evalExt2SpecStmt a callees allowed s1 envC h0 with
      | none => rw [he1] at he; cases he
      | some q1 =>
        rcases q1 with ⟨envC1, h1⟩
        rw [he1] at he
        obtain ⟨ctx1, new1, ha1, heffs1, hle1, hag1, hfr1, hrel1, hrep1⟩ :=
          ih1 envC envC1 envS envS1 effs0 effs1 nid0 nid1 h0 h1 ctx0 ha hrel hs1 he1
        obtain ⟨ctx2, new2, ha2, heffs2, hle2, hag2, hfr2, hrel2, hrep2⟩ :=
          ih2 envC1 envC' envS1 envS' effs1 effs' nid1 nid' h1 h' ctx1 ha1 hrel1 hs he
        have hag12 : ∀ i < nid0, ctx2.loads i = ctx0.loads i ∧ ctx2.loads256 i = ctx0.loads256 i ∧
            ctx2.calls i = ctx0.calls i := fun i hi => by
          have a1 := hag1 i hi
          have a2 := hag2 i (by omega)
          exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩
        have hrep1' : replayEffects a callees allowed ctx2 new1 h0 = some h1 := by
          rw [replayEffects_congr_lt (ctx0 := ctx1) (nid := nid1) (ha2.trans ha1.symm) hag2 h0 hfr1]
          exact hrep1
        refine ⟨ctx2, new1 ++ new2, ha2, by rw [heffs2, heffs1, List.append_assoc], by omega, hag12, ?_, hrel2, ?_⟩
        · intro e he'; rcases List.mem_append.mp he' with h | h
          · exact Sym2Effect.fresh_mono hle2 (hfr1 e h)
          · exact hfr2 e h
        · exact (replayEffects_append a callees allowed ctx2 new1 new2 h0 h').mpr ⟨h1, hrep1', hrep2⟩

/-- Agreement between a concrete `Ext2State` and a symbolic `Sym2State` relative to `ctx`. -/
private structure Sym2Rel (a : Call) (ctx : Sym2EvalCtx) (sym : Sym2State) (st : Ext2State) : Prop where
  ok     : st.cpu.ok = true
  live   : st.cpu.returned = none
  rsp    : st.cpu.r .rsp = a.sp
  saved  : ∀ r : Gpr, r.isSysVPreserved = true → st.cpu.r r = a.regs r
  regs   : ∀ r v, sym.regs r = some v → st.cpu.r r = v.eval ctx
  ymms   : ∀ y v, (sym.ymms y).eval ctx = some v → st.ymm y = v

private theorem findCallee2ByPC_getElem :
    ∀ (cs : List CalleeRegionContract) (base target idx : Nat) (c : CalleeRegionContract),
      findCallee2ByPC cs base target = some (idx, c) →
      base ≤ idx ∧ cs[idx - base]? = some c ∧ c.targetPC = target
  | [], _, _, _, _, h => by cases h
  | c' :: cs, base, target, idx, c, h => by
    simp only [findCallee2ByPC] at h
    split at h
    · rename_i heq; cases h; rw [beq_iff_eq] at heq; exact ⟨Nat.le_refl _, by simp, heq⟩
    · obtain ⟨hle, hget, ht⟩ := findCallee2ByPC_getElem cs (base + 1) target idx c h
      refine ⟨by omega, ?_, ht⟩
      rw [show idx - base = (idx - (base + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact hget

private theorem findExt2AtPC_cons_self (pc : Nat) (inst : Ext2Inst) (len : Nat)
    (tl : List (Nat × Ext2Inst × Nat)) :
    findExt2AtPC ((pc, inst, len) :: tl) pc = some (inst, len) := by
  simp [findExt2AtPC]

private theorem decodedStrictPCs_find :
    ∀ (cur : Nat) (l : List (Nat × Ext2Inst × Nat)),
      decodedStrictPCs cur l = true →
      (∀ p ∈ l, cur ≤ p.1) ∧
      (∀ p ∈ l, findExt2AtPC l p.1 = some (p.2.1, p.2.2))
  | _, [], _ => ⟨(fun _ h => by cases h), fun _ h => by cases h⟩
  | cur, (pc, inst, len) :: tl, h => by
    simp only [decodedStrictPCs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hlen⟩, htl⟩ := h
    obtain ⟨hge, hfind⟩ := decodedStrictPCs_find (pc + len) tl htl
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.le_refl _
      · have := hge p hm; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact findExt2AtPC_cons_self pc inst len tl
      · have hgt : p.1 ≥ pc + len := hge p hm
        have hne : (pc == p.1) = false := beq_eq_false_iff_ne.mpr (by omega)
        simpa [findExt2AtPC, List.find?, hne] using hfind p hm

/-- Footprint preservation of `replayEffects` under `CalleeRegionCertified`. -/
private theorem replayEffects_footprint (a : Call) (callees : List CalleeRegionContract)
    (allowed : List Nat) (ctx : Sym2EvalCtx)
    (hcert : ∀ c ∈ callees, CalleeRegionCertified a.regions c) :
    ∀ (effs : List Sym2Effect) (h0 h1 : Buf),
      h0.size = total a.regions →
      replayEffects a callees allowed ctx effs h0 = some h1 →
      ExtHeapFootprint a.regions allowed h0 h1
  | [], h0, h1, _, hr => by cases hr; exact ExtHeapFootprint.refl _ _ _
  | eff :: rest, h0, h1, hsz, hr => by
    cases eff with
    | loadLE id b disp wd =>
      simp only [replayEffects] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat wd with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at hr; simp only at hr
        cases hl : loadBytes h0 o wd with
        | none => rw [hl] at hr; cases hr
        | some v =>
          rw [hl] at hr; simp only at hr
          split at hr
          · exact replayEffects_footprint a callees allowed ctx hcert rest h0 h1 hsz hr
          · cases hr
    | load256 id b disp =>
      simp only [replayEffects] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat 32 with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at hr; simp only at hr
        cases hl : loadBytes256 h0 o with
        | none => rw [hl] at hr; cases hr
        | some v =>
          rw [hl] at hr; simp only at hr
          split at hr
          · exact replayEffects_footprint a callees allowed ctx hcert rest h0 h1 hsz hr
          · cases hr
    | storeLE b disp v wd =>
      simp only [replayEffects] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat wd with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => rw [hloc] at hr; cases hr
        | true =>
          rw [hloc] at hr; simp only at hr
          split at hr
          · rename_i hallow
            have hfp1 := writeBytes_footprint (h := h0) (v := v.eval ctx) hloc (List.contains_iff_mem.mp hallow)
            have hfp2 := replayEffects_footprint a callees allowed ctx hcert rest _ h1
              (by rw [writeBytes_size]; exact hsz) hr
            exact hfp1.trans hfp2
          · cases hr
    | callSite id cIdx a0 a1 a2 a3 =>
      simp only [replayEffects] at hr
      cases hc : callees[cIdx]? with
      | none => rw [hc] at hr; cases hr
      | some c =>
        rw [hc] at hr; simp only at hr
        split at hr
        · rename_i hcond
          simp only [Bool.and_eq_true, List.all_eq_true] at hcond
          cases hsp : c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h0 with
          | none => rw [hsp] at hr; cases hr
          | some rh =>
            rw [hsp] at hr; simp only at hr
            split at hr
            · have hmem : c ∈ callees := List.mem_of_getElem? hc
              have hfp1 := ((hcert c hmem).spec_footprint _ _ _ _ h0 rh.1 rh.2 hsz hsp).mono
                (fun x hx => List.contains_iff_mem.mp (hcond.2 x hx))
              have hfp2 := replayEffects_footprint a callees allowed ctx hcert rest rh.2 h1
                (hfp1.1.trans hsz) hr
              exact hfp1.trans hfp2
            · cases hr
        · cases hr

private theorem sym2StepInst_effects_append (callees : List CalleeRegionContract) (allowed : List Nat)
    (st st' : Sym2State) (pc len : Nat) (inst : Ext2Inst) (ret : Bool)
    (hstep : sym2StepInst callees allowed st pc len inst = some (st', ret)) :
    ∃ stepEffs, st'.effects = st.effects ++ stepEffs ∧
      (match inst with
        | .base (.load false _ ⟨_, none, _⟩) | .base (.loadZ .w32 _ ⟨_, none, _⟩)
        | .imulMemImm32 .. | .vmovdquLoad .. | .base (.store false ⟨_, none, _⟩ _)
        | .base (.storeN .w32 ⟨_, none, _⟩ _) | .callRel32 .. => stepEffs.length = 1
        | _ => stepEffs = []) := by
  cases inst with
  | base i =>
    cases i with
    | reg ri =>
      cases ri with
      | movRR dst src =>
        simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
        cases h : st.regs src with
        | none => simp [h] at hstep
        | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
      | movImm32Z dst imm =>
        simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
        cases hstep; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
      | movImm32S dst imm =>
        simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
        cases hstep; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
      | movImm64 dst imm =>
        simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
        cases hstep; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
      | ret =>
        simp only [sym2StepInst] at hstep; cases hstep; exact ⟨[], by simp, rfl⟩
      | _ => simp only [sym2StepInst] at hstep; cases hstep
    | load b dst addr =>
      rcases addr with ⟨base, idx, disp⟩
      cases b <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      split at hstep
      · cases hstep
      · cases h : st.regs base with
        | none => simp [h] at hstep
        | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl, rfl⟩
    | loadZ wd dst addr =>
      rcases addr with ⟨base, idx, disp⟩
      cases wd <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      split at hstep
      · cases hstep
      · cases h : st.regs base with
        | none => simp [h] at hstep
        | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl, rfl⟩
    | store b addr src =>
      rcases addr with ⟨base, idx, disp⟩
      cases b <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      split at hstep
      · cases hstep
      · cases h1 : st.regs base with
        | none => simp [h1] at hstep
        | some _ =>
          cases h2 : st.regs src with
          | none => simp [h1, h2] at hstep
          | some _ => simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hstep
                      rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl, rfl⟩
    | storeN wd addr src =>
      rcases addr with ⟨base, idx, disp⟩
      cases wd <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      cases h1 : st.regs base with
      | none => simp [h1] at hstep
      | some _ =>
        cases h2 : st.regs src with
        | none => simp [h1, h2] at hstep
        | some _ => simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl, rfl⟩
    | lea _ _ => simp only [sym2StepInst] at hstep; cases hstep
    | imul _ _ => simp only [sym2StepInst] at hstep; cases hstep
    | cmpSlot _ _ => simp only [sym2StepInst] at hstep; cases hstep
    | mov32 _ _ => simp only [sym2StepInst] at hstep; cases hstep
  | imulRegImm32 dst src imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs src with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | imulMemImm32 dst base disp imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs base with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl, rfl⟩
  | rol64Imm8 r imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs r with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | rol64Cl r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h1 : st.regs r <;> cases h2 : st.regs .rcx <;> simp [h1, h2] at hstep
    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | alu32RR op dst src =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h1 : st.regs dst <;> cases h2 : st.regs src <;> simp [h1, h2] at hstep
    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | shl32Imm8 r imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs r with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | shr32Imm8 r imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs r with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | bswap32 r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs r with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | bswap64 r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.regs r with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | shl32Cl r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h1 : st.regs r <;> cases h2 : st.regs .rcx <;> simp [h1, h2] at hstep
    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | shr32Cl r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h1 : st.regs r <;> cases h2 : st.regs .rcx <;> simp [h1, h2] at hstep
    rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
  | vmovdquLoad dst base disp =>
    simp only [sym2StepInst] at hstep
    cases h : st.regs base with
    | none => simp [h] at hstep
    | some _ => simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl, rfl⟩
  | vmovdquStore _ _ _ => cases hstep
  | vpcmpeqb _ _ _ => cases hstep; exact ⟨[], by simp [Sym2State.setYmm], rfl⟩
  | vpmovmskb dst src =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    cases h : st.ymms src with
    | pcmpeqb y1 y2 =>
      cases y1 with
      | load256 id1 =>
        cases y2 with
        | load256 id2 =>
          simp only [h] at hstep
          split at hstep
          · cases hstep; exact ⟨[], by simp [Sym2State.setReg], rfl⟩
          · cases hstep
        | _ => simp [h] at hstep
      | _ => simp [h] at hstep
    | _ => simp [h] at hstep
  | vzeroupper => cases hstep; exact ⟨[], by simp, rfl⟩
  | callRel32 rel =>
    simp only [sym2StepInst] at hstep
    cases hr : applyRel32 (pc + len) rel with
    | none => simp [hr] at hstep
    | some target =>
      cases hf : findCallee2ByPC callees 0 target with
      | none => simp [hr, hf] at hstep
      | some p =>
        simp only [hr, hf] at hstep
        split at hstep
        · cases hstep; exact ⟨[_], rfl, rfl⟩
        · cases hstep

private def peakInstOk (L : Layout) (callees : List CalleeRegionContract) (S : Nat) (a : Call)
    (pc len : Nat) : Ext2Inst → Prop
  | .callRel32 rel =>
    match applyRel32 (pc + len) rel with
    | some target =>
      match findCallee2ByPC callees 0 target with
      | some (_, c) => L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat
      | none => True
    | none => True
  | _ => True

private def instCostExt2 (callees : List CalleeRegionContract) (S : Nat) (pc len : Nat) : Ext2Inst → Nat
  | .callRel32 rel =>
    match applyRel32 (pc + len) rel with
    | some target =>
      match findCallee2ByPC callees 0 target with
      | some (_, c) => 1 + c.stepBoundFn S + 1
      | none => 0
    | none => 0
  | _ => 1

/-- Single-step concrete/symbolic correspondence for `stepExt2Inst`. -/
private theorem sym2StepInst_sound {L : Layout} {a : Call} {callees : List CalleeRegionContract}
    {allowed : List Nat} {S : Nat} {havoc : Nat → Gpr → W} {callIdx pc len : Nat}
    {ctx : Sym2EvalCtx} {sym sym' : Sym2State} {st : Ext2State} {inst : Ext2Inst} {ret : Bool}
    {stepEffs restEffs : List Sym2Effect} {hFin : Buf}
    (hL0 : L.frame = 0) (_ha : ctx.a = a)
    (hpeak : peakInstOk L callees S a pc len inst)
    (hrel : Sym2Rel a ctx sym st)
    (hstep : sym2StepInst callees allowed sym pc len inst = some (sym', ret))
    (heffs : sym'.effects = sym.effects ++ stepEffs)
    (hrep : replayEffects a callees allowed ctx (stepEffs ++ restEffs) st.cpu.heap = some hFin) :
    let (st', cost, _) := stepExt2Inst L a callees S havoc callIdx st (pc + len) inst
    st'.cpu.ok = true ∧
    cost = instCostExt2 callees S pc len inst ∧
    (ret = false →
      st'.cpu.pc = pc + len ∧
      Sym2Rel a ctx sym' st' ∧
      replayEffects a callees allowed ctx restEffs st'.cpu.heap = some hFin) ∧
    (ret = true →
      st'.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      st'.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → st'.cpu.r r = a.regs r) ∧
      (∀ v, sym'.regs .rax = some v → st'.cpu.r .rax = v.eval ctx) ∧
      replayEffects a callees allowed ctx restEffs st'.cpu.heap = some hFin) := by
  have hput_rel : ∀ (dst : Gpr) (sv : Sym2Val) (cv : W) (f : Option X86Flags)
      (effs' : List Sym2Effect) (nid' : Nat),
      (dst.isSysVPreserved || dst == .rsp) = false → cv = sv.eval ctx →
      Sym2Rel a ctx { sym.setReg dst (some sv) with effects := effs', nextId := nid' }
        { st with cpu := { put {st.cpu with pc := pc + len} dst cv with flags := f } } := by
    intro dst sv cv f _ _ hnot hcv
    have hnotP : dst.isSysVPreserved = false := by simp only [Bool.or_eq_false_iff] at hnot; exact hnot.1
    have hnotSp : dst ≠ .rsp := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot; exact hnot.2
    refine ⟨hrel.ok, hrel.live, ?_, ?_, ?_, hrel.ymms⟩
    · simp only [put, updateReg_ne _ _ (Ne.symm hnotSp)]; exact hrel.rsp
    · intro r hr
      have hne : r ≠ dst := fun h => by subst h; rw [hnotP] at hr; cases hr
      simp only [put, updateReg_ne _ _ hne]; exact hrel.saved r hr
    · intro r v hv
      simp only [Sym2State.setReg] at hv
      by_cases hrd : r = dst
      · subst hrd; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
        subst hv; simp only [put, updateReg_eq, hcv]
      · have hbf : (r == dst) = false := beq_eq_false_iff_ne.mpr hrd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hv
        simp only [put, updateReg_ne _ _ hrd]; exact hrel.regs r v hv
  have hput_rel_arith : ∀ (dst : Gpr) (sv : Sym2Val) (cv : W)
      (effs' : List Sym2Effect) (nid' : Nat),
      (dst.isSysVPreserved || dst == .rsp) = false → cv = sv.eval ctx →
      Sym2Rel a ctx { sym.setReg dst (some sv) with effects := effs', nextId := nid' }
        { st with cpu := arith {st.cpu with pc := pc + len} dst cv } :=
    fun dst sv cv effs' nid' hnot hcv => hput_rel dst sv cv none effs' nid' hnot hcv
  have hnil_step : sym'.effects = sym.effects → stepEffs = [] := fun h => by
    have hlen := congrArg List.length (heffs.symm.trans h)
    simp only [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hsing_step : ∀ e, sym'.effects = sym.effects ++ [e] → stepEffs = [e] := fun e h =>
    List.append_cancel_left (heffs.symm.trans h)
  have heff_addr : ∀ (base : Gpr) (disp : W),
      effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩ = st.cpu.r base + disp := by
    intro base disp
    simp only [effective]
    by_cases h0 : disp == 0#64
    · rw [beq_iff_eq] at h0; subst h0; simp
    · simp [h0]
  cases inst with
  | base i =>
    cases i with
    | reg ri =>
      cases ri with
      | movRR dst src =>
        simp only [sym2StepInst] at hstep
        split at hstep; · cases hstep
        rename_i hnot
        cases hsrc : sym.regs src with
        | none => simp [hsrc] at hstep
        | some sv =>
          simp only [hsrc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hse : stepEffs = [] := hnil_step rfl; subst hse
          exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst sv (st.cpu.r src) st.cpu.flags
            sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) (hrel.regs src sv hsrc), hrep⟩,
            fun h => by cases h⟩
      | movImm32Z dst imm =>
        simp only [sym2StepInst] at hstep
        split at hstep; · cases hstep
        rename_i hnot; cases hstep
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.lit (imm.setWidth 64)) (imm.setWidth 64)
          st.cpu.flags sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) rfl, hrep⟩,
          fun h => by cases h⟩
      | movImm32S dst imm =>
        simp only [sym2StepInst] at hstep
        split at hstep; · cases hstep
        rename_i hnot; cases hstep
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.lit (imm.signExtend 64)) (imm.signExtend 64)
          st.cpu.flags sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) rfl, hrep⟩,
          fun h => by cases h⟩
      | movImm64 dst imm =>
        simp only [sym2StepInst] at hstep
        split at hstep; · cases hstep
        rename_i hnot; cases hstep
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.lit imm) imm st.cpu.flags
          sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) rfl, hrep⟩,
          fun h => by cases h⟩
      | ret =>
        simp only [sym2StepInst] at hstep
        cases hstep
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        have hok_ret : (st.cpu.ok && (st.cpu.r .rsp == a.sp)) = true := by
          rw [hrel.ok, hrel.rsp]; simp
        refine ⟨hok_ret, rfl, (fun h => by cases h), fun _ => ⟨?_, ?_, ?_, ?_, hrep⟩⟩
        · simp [NobleNative.step, NobleNative.regOp, hrel.rsp]
        · simp [NobleNative.step, NobleNative.regOp, put, updateReg_eq, hrel.rsp]
        · intro r hr hne
          simp [NobleNative.step, NobleNative.regOp, put, updateReg_ne _ _ hne, hrel.saved r hr]
        · intro v hv
          simp [NobleNative.step, NobleNative.regOp, put,
            updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.rsp), hrel.regs .rax v hv]
      | _ => simp only [sym2StepInst] at hstep; cases hstep
    | load b dst addr =>
      rcases addr with ⟨base, idx, disp⟩
      cases b <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      split at hstep; · cases hstep
      rename_i hnot
      have hnotF : (dst.isSysVPreserved || dst == .rsp || base == .rbp) = false :=
        Bool.eq_false_iff.mpr hnot
      have hnotDst : (dst.isSysVPreserved || dst == .rsp) = false := by
        simp only [Bool.or_eq_false_iff] at hnotF ⊢; exact hnotF.1
      have hnotRbp : (base == .rbp) = false := by
        simp only [Bool.or_eq_false_iff] at hnotF; exact hnotF.2
      cases hb : sym.regs base with
      | none => simp [hb] at hstep
      | some bv =>
        simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse : stepEffs = [.loadLE sym.nextId bv disp 8] := hsing_step _ rfl
        subst hse
        simp only [List.cons_append, List.nil_append, replayEffects] at hrep
        cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 8 with
        | none => rw [hloc] at hrep; cases hrep
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          rw [hloc] at hrep; simp only at hrep
          cases hl : loadBytes st.cpu.heap o 8 with
          | none => rw [hl] at hrep; cases hrep
          | some lv =>
            rw [hl] at hrep; simp only at hrep
            split at hrep
            · rename_i heql; rw [beq_iff_eq] at heql
              have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 8 = some (o, wr) := by
                have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 8
                rw [hloc] at this; exact this.symm
              have hloadAt : loadAt a {st.cpu with pc := pc + len}
                  (effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩) 8 = some lv := by
                rw [heff_addr, hrel.regs base bv hb]
                simp only [loadAt, hloc', hl]
              have hcpu : NobleNative.step L a {st.cpu with pc := pc + len} (.load false dst ⟨base, none, disp⟩) =
                  put {st.cpu with pc := pc + len} dst lv := by
                simp only [NobleNative.step, hnotRbp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [hloadAt]
                simp only [Option.isSome_some, Option.getD_some, requireB, hrel.ok, Bool.and_true, put]
              have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len)
                  (.base (.load false dst ⟨base, none, disp⟩)) =
                  ({ st with cpu := put {st.cpu with pc := pc + len} dst lv }, 1, callIdx) := by
                simp only [stepExt2Inst, hcpu]
              rw [hst_eq]; dsimp only
              refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
              exact hput_rel dst (.loadVal sym.nextId) lv st.cpu.flags
                (sym.effects ++ [.loadLE sym.nextId bv disp 8]) (sym.nextId + 1) hnotDst heql
            · cases hrep
    | loadZ wd dst addr =>
      rcases addr with ⟨base, idx, disp⟩
      cases wd <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      split at hstep; · cases hstep
      rename_i hnot
      cases hb : sym.regs base with
      | none => simp [hb] at hstep
      | some bv =>
        simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse : stepEffs = [.loadLE sym.nextId bv disp 4] := hsing_step _ rfl
        subst hse
        simp only [List.cons_append, List.nil_append, replayEffects] at hrep
        cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 4 with
        | none => rw [hloc] at hrep; cases hrep
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          rw [hloc] at hrep; simp only at hrep
          cases hl : loadBytes st.cpu.heap o 4 with
          | none => rw [hl] at hrep; cases hrep
          | some lv =>
            rw [hl] at hrep; simp only at hrep
            split at hrep
            · rename_i heql; rw [beq_iff_eq] at heql
              have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 4 = some (o, wr) := by
                have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 4
                rw [hloc] at this; exact this.symm
              have hloadAt : loadAt a {st.cpu with pc := pc + len}
                  (effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩) 4 = some lv := by
                rw [heff_addr, hrel.regs base bv hb]
                simp only [loadAt, hloc', hl]
              have hcpu : NobleNative.step L a {st.cpu with pc := pc + len} (.loadZ .w32 dst ⟨base, none, disp⟩) =
                  put {st.cpu with pc := pc + len} dst lv := by
                simp only [NobleNative.step, Width.bytes]
                rw [hloadAt]
                simp only [Option.isSome_some, Option.getD_some, requireB, hrel.ok, Bool.and_true, put]
              have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len)
                  (.base (.loadZ .w32 dst ⟨base, none, disp⟩)) =
                  ({ st with cpu := put {st.cpu with pc := pc + len} dst lv }, 1, callIdx) := by
                simp only [stepExt2Inst, hcpu]
              rw [hst_eq]; dsimp only
              refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
              exact hput_rel dst (.loadVal sym.nextId) lv st.cpu.flags
                (sym.effects ++ [.loadLE sym.nextId bv disp 4]) (sym.nextId + 1) (Bool.eq_false_iff.mpr hnot) heql
            · cases hrep
    | store b addr src =>
      rcases addr with ⟨base, idx, disp⟩
      cases b <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      split at hstep; · cases hstep
      rename_i hnotRbp
      cases hb : sym.regs base with
      | none => simp [hb] at hstep
      | some bv =>
        cases hv : sym.regs src with
        | none => simp [hb, hv] at hstep
        | some vv =>
          simp only [hb, hv, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hse : stepEffs = [.storeLE bv disp vv 8] := hsing_step _ rfl
          subst hse
          simp only [List.cons_append, List.nil_append, replayEffects] at hrep
          cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 8 with
          | none => rw [hloc] at hrep; cases hrep
          | some p =>
            rcases p with ⟨ridx, o, wr⟩
            cases wr with
            | false => rw [hloc] at hrep; cases hrep
            | true =>
              rw [hloc] at hrep; simp only at hrep
              split at hrep
              · have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 8 = some (o, true) := by
                  have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 8
                  rw [hloc] at this; exact this.symm
                have hcpu : NobleNative.step L a {st.cpu with pc := pc + len} (.store false ⟨base, none, disp⟩ src) =
                    {st.cpu with pc := pc + len, heap := writeBytes o (vv.eval ctx) 8 st.cpu.heap} := by
                  simp only [NobleNative.step, Bool.eq_false_iff.mpr hnotRbp,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte, storeAt, heff_addr,
                    hrel.regs base bv hb, hrel.regs src vv hv, hloc']
                have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len)
                    (.base (.store false ⟨base, none, disp⟩ src)) =
                    ({ st with cpu := {st.cpu with pc := pc + len, heap := writeBytes o (vv.eval ctx) 8 st.cpu.heap} },
                     1, callIdx) := by
                  simp only [stepExt2Inst, hcpu]
                rw [hst_eq]; dsimp only
                refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
                exact ⟨hrel.ok, hrel.live, hrel.rsp, hrel.saved, hrel.regs, hrel.ymms⟩
              · cases hrep
    | storeN wd addr src =>
      rcases addr with ⟨base, idx, disp⟩
      cases wd <;> cases idx <;> simp only [sym2StepInst] at hstep <;> try cases hstep
      cases hb : sym.regs base with
      | none => simp [hb] at hstep
      | some bv =>
        cases hv : sym.regs src with
        | none => simp [hb, hv] at hstep
        | some vv =>
          simp only [hb, hv, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hse : stepEffs = [.storeLE bv disp vv 4] := hsing_step _ rfl
          subst hse
          simp only [List.cons_append, List.nil_append, replayEffects] at hrep
          cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 4 with
          | none => rw [hloc] at hrep; cases hrep
          | some p =>
            rcases p with ⟨ridx, o, wr⟩
            cases wr with
            | false => rw [hloc] at hrep; cases hrep
            | true =>
              rw [hloc] at hrep; simp only at hrep
              split at hrep
              · have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 4 = some (o, true) := by
                  have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 4
                  rw [hloc] at this; exact this.symm
                have hcpu : NobleNative.step L a {st.cpu with pc := pc + len} (.storeN .w32 ⟨base, none, disp⟩ src) =
                    {st.cpu with pc := pc + len, heap := writeBytes o (vv.eval ctx) 4 st.cpu.heap} := by
                  simp only [NobleNative.step, Width.bytes, storeAt, heff_addr,
                    hrel.regs base bv hb, hrel.regs src vv hv, hloc']
                have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len)
                    (.base (.storeN .w32 ⟨base, none, disp⟩ src)) =
                    ({ st with cpu := {st.cpu with pc := pc + len, heap := writeBytes o (vv.eval ctx) 4 st.cpu.heap} },
                     1, callIdx) := by
                  simp only [stepExt2Inst, hcpu]
                rw [hst_eq]; dsimp only
                refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
                exact ⟨hrel.ok, hrel.live, hrel.rsp, hrel.saved, hrel.regs, hrel.ymms⟩
              · cases hrep
    | lea _ _ => simp only [sym2StepInst] at hstep; cases hstep
    | imul _ _ => simp only [sym2StepInst] at hstep; cases hstep
    | cmpSlot _ _ => simp only [sym2StepInst] at hstep; cases hstep
    | mov32 _ _ => simp only [sym2StepInst] at hstep; cases hstep
  | imulRegImm32 dst src imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hsrc : sym.regs src with
    | none => simp [hsrc] at hstep
    | some sv =>
      simp only [hsrc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [] := hnil_step rfl; subst hse
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith dst (.imulImm32 sv imm) (imulImm32 (st.cpu.r src) imm)
        sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) (by simp [Sym2Val.eval, hrel.regs src sv hsrc]), hrep⟩,
        fun h => by cases h⟩
  | imulMemImm32 dst base disp imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hb : sym.regs base with
    | none => simp [hb] at hstep
    | some bv =>
      simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [.loadLE sym.nextId bv disp.toW 8] := hsing_step _ rfl
      subst hse
      simp only [List.cons_append, List.nil_append, replayEffects] at hrep
      cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 8 with
      | none => rw [hloc] at hrep; cases hrep
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at hrep; simp only at hrep
        cases hl : loadBytes st.cpu.heap o 8 with
        | none => rw [hl] at hrep; cases hrep
        | some lv =>
          rw [hl] at hrep; simp only at hrep
          split at hrep
          · rename_i heql; rw [beq_iff_eq] at heql
            have hloc' : locate a.regions 0 (bv.eval ctx + disp.toW).toNat 8 = some (o, wr) := by
              have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 8
              rw [hloc] at this; exact this.symm
            have hloadAt : loadAt a st.cpu (st.cpu.r base + disp.toW) 8 = some lv := by
              rw [hrel.regs base bv hb]; simp only [loadAt, hloc', hl]
            have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len) (.imulMemImm32 dst base disp imm) =
                ({ st with cpu := arith {st.cpu with pc := pc + len} dst (imulImm32 lv imm) }, 1, callIdx) := by
              simp only [stepExt2Inst, hloadAt]
            rw [hst_eq]; dsimp only
            refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
            exact hput_rel_arith dst (.imulImm32 (.loadVal sym.nextId) imm) (imulImm32 lv imm)
              (sym.effects ++ [.loadLE sym.nextId bv disp.toW 8]) (sym.nextId + 1)
              (Bool.eq_false_iff.mpr hnot) (by simp [Sym2Val.eval, heql])
          · cases hrep
  | rol64Imm8 r imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [] := hnil_step rfl; subst hse
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.rol64 rv imm.toNat) (rol64 (st.cpu.r r) imm.toNat)
        sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) (by simp [Sym2Val.eval, hrel.regs r rv hr]), hrep⟩,
        fun h => by cases h⟩
  | rol64Cl r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      cases hc : sym.regs .rcx with
      | none => simp [hr, hc] at hstep
      | some cv =>
        simp only [hr, hc, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.rol64Cl rv cv)
          (rol64 (st.cpu.r r) (st.cpu.r .rcx).toNat) sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot)
          (by simp [Sym2Val.eval, hrel.regs r rv hr, hrel.regs .rcx cv hc]), hrep⟩,
          fun h => by cases h⟩
  | alu32RR op dst src =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hd : sym.regs dst with
    | none => simp [hd] at hstep
    | some dv =>
      cases hs : sym.regs src with
      | none => simp [hd, hs] at hstep
      | some sv =>
        simp only [hd, hs, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        cases op <;> exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith dst _ (evalAlu32 _ (st.cpu.r dst) (st.cpu.r src))
          sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot)
          (by simp [Sym2Val.eval, evalExt2Alu32, hrel.regs dst dv hd, hrel.regs src sv hs]), hrep⟩,
          fun h => by cases h⟩
  | shl32Imm8 r imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [] := hnil_step rfl; subst hse
      have hlt : imm.toNat < 2 ^ 64 := Nat.lt_trans imm.toBitVec.isLt (by decide)
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.alu32 .shl32 rv (.lit (w imm.toNat)))
        (shl32 (st.cpu.r r) imm.toNat) sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot)
        (by simp [Sym2Val.eval, evalExt2Alu32, hrel.regs r rv hr, w_toNat _ hlt]), hrep⟩,
        fun h => by cases h⟩
  | shr32Imm8 r imm =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [] := hnil_step rfl; subst hse
      have hlt : imm.toNat < 2 ^ 64 := Nat.lt_trans imm.toBitVec.isLt (by decide)
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.alu32 .shr32 rv (.lit (w imm.toNat)))
        (shr32 (st.cpu.r r) imm.toNat) sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot)
        (by simp [Sym2Val.eval, evalExt2Alu32, hrel.regs r rv hr, w_toNat _ hlt]), hrep⟩,
        fun h => by cases h⟩
  | shl32Cl r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      cases hc : sym.regs .rcx with
      | none => simp [hr, hc] at hstep
      | some cv =>
        simp only [hr, hc, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.alu32 .shl32 rv cv)
          (shl32 (st.cpu.r r) (st.cpu.r .rcx).toNat) sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot)
          (by simp [Sym2Val.eval, evalExt2Alu32, hrel.regs r rv hr, hrel.regs .rcx cv hc]), hrep⟩,
          fun h => by cases h⟩
  | shr32Cl r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      cases hc : sym.regs .rcx with
      | none => simp [hr, hc] at hstep
      | some cv =>
        simp only [hr, hc, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse : stepEffs = [] := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.alu32 .shr32 rv cv)
          (shr32 (st.cpu.r r) (st.cpu.r .rcx).toNat) sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot)
          (by simp [Sym2Val.eval, evalExt2Alu32, hrel.regs r rv hr, hrel.regs .rcx cv hc]), hrep⟩,
          fun h => by cases h⟩
  | bswap32 r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [] := hnil_step rfl; subst hse
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.bswap32 rv) (bswap32 (st.cpu.r r))
        sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) (by simp [Sym2Val.eval, hrel.regs r rv hr]), hrep⟩,
        fun h => by cases h⟩
  | bswap64 r =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hr : sym.regs r with
    | none => simp [hr] at hstep
    | some rv =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [] := hnil_step rfl; subst hse
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith r (.bswap64 rv) (bswap64 (st.cpu.r r))
        sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) (by simp [Sym2Val.eval, hrel.regs r rv hr]), hrep⟩,
        fun h => by cases h⟩
  | vmovdquLoad dst base disp =>
    simp only [sym2StepInst] at hstep
    cases hb : sym.regs base with
    | none => simp [hb] at hstep
    | some bv =>
      simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hse : stepEffs = [.load256 sym.nextId bv disp.toW] := hsing_step _ rfl
      subst hse
      simp only [List.cons_append, List.nil_append, replayEffects] at hrep
      cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32 with
      | none => rw [hloc] at hrep; cases hrep
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at hrep; simp only at hrep
        cases hl : loadBytes256 st.cpu.heap o with
        | none => rw [hl] at hrep; cases hrep
        | some v256 =>
          rw [hl] at hrep; simp only at hrep
          split at hrep
          · rename_i heqv; rw [beq_iff_eq] at heqv
            have hloc' : locate a.regions 0 (bv.eval ctx + disp.toW).toNat 32 = some (o, wr) := by
              have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32
              rw [hloc] at this; exact this.symm
            have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len) (.vmovdquLoad dst base disp) =
                ({ cpu := {st.cpu with pc := pc + len}, ymm := fun q => if q == dst then v256 else st.ymm q }, 1, callIdx) := by
              simp only [stepExt2Inst, hrel.regs base bv hb, hloc', hl]
            rw [hst_eq]; dsimp only
            refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
            refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.saved, hrel.regs, ?_⟩
            intro y v hy
            simp only [Sym2State.setYmm] at hy
            by_cases hyd : y = dst
            · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym2Ymm.eval, Option.some.injEq] at hy ⊢
              rw [← hy, heqv]
            · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢
              exact hrel.ymms y v hy
          · cases hrep
  | vmovdquStore _ _ _ => simp only [sym2StepInst] at hstep; cases hstep
  | vpcmpeqb dst src1 src2 =>
    simp only [sym2StepInst] at hstep; cases hstep
    have hse : stepEffs = [] := hnil_step rfl; subst hse
    refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
    refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.saved, hrel.regs, ?_⟩
    intro y v hy
    simp only [Sym2State.setYmm] at hy
    by_cases hyd : y = dst
    · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym2Ymm.eval] at hy ⊢
      cases h1 : (sym.ymms src1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym.ymms src2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 =>
          rw [h1, h2] at hy; cases hy
          rw [hrel.ymms src1 v1 h1, hrel.ymms src2 v2 h2]
    · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      exact hrel.ymms y v hy
  | vpmovmskb dst src =>
    simp only [sym2StepInst] at hstep; split at hstep; · cases hstep
    rename_i hnot
    cases hy : sym.ymms src with
    | pcmpeqb y1 y2 =>
      cases y1 with
      | load256 idA =>
        cases y2 with
        | load256 idB =>
          simp only [hy] at hstep
          split at hstep
          · rename_i hid; rw [beq_iff_eq] at hid; subst hid
            cases hstep
            have hse : stepEffs = [] := hnil_step rfl; subst hse
            have hysrc : st.ymm src = vpcmpeqb256 (ctx.loads256 idA) (ctx.loads256 (idA + 1)) :=
              hrel.ymms src _ (by simp [hy, Sym2Ymm.eval])
            exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel_arith dst (.avxMatchVal idA) (vpmovmskb256 (st.ymm src))
              sym.effects sym.nextId (Bool.eq_false_iff.mpr hnot) (by simp [Sym2Val.eval, hysrc]), hrep⟩,
              fun h => by cases h⟩
          · cases hstep
        | _ => simp [hy] at hstep
      | _ => simp [hy] at hstep
    | _ => simp [hy] at hstep
  | vzeroupper =>
    simp only [sym2StepInst] at hstep; cases hstep
    have hse : stepEffs = [] := hnil_step rfl; subst hse
    exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.rsp, hrel.saved, hrel.regs,
      fun _ _ h => by cases h⟩, hrep⟩, fun h => by cases h⟩
  | callRel32 rel =>
    simp only [sym2StepInst] at hstep
    cases hr : applyRel32 (pc + len) rel with
    | none => simp [hr] at hstep
    | some target =>
      cases hf : findCallee2ByPC callees 0 target with
      | none => simp [hr, hf] at hstep
      | some cp =>
        rcases cp with ⟨cIdx, c⟩
        simp only [hr, hf] at hstep
        split at hstep
        · rename_i hcondS
          cases hstep
          have hgetC := (findCallee2ByPC_getElem callees 0 target cIdx c hf).2.1
          simp only [Nat.sub_zero] at hgetC
          let a0S := (sym.regs .rdi).getD (.lit 0#64)
          let a1S := (sym.regs .rsi).getD (.lit 0#64)
          let a2S := (sym.regs .rdx).getD (.lit 0#64)
          let a3S := (sym.regs .rcx).getD (.lit 0#64)
          have hse : stepEffs = [.callSite sym.nextId cIdx a0S a1S a2S a3S] := hsing_step _ rfl
          subst hse
          simp only [List.cons_append, List.nil_append, replayEffects, hgetC] at hrep
          split at hrep
          · rename_i hcondR
            cases hsp : c.execSpec (a0S.eval ctx) (a1S.eval ctx) (a2S.eval ctx) (a3S.eval ctx) st.cpu.heap with
            | none => rw [hsp] at hrep; cases hrep
            | some rh =>
              rw [hsp] at hrep; simp only at hrep
              split at hrep
              · rename_i hrv; rw [beq_iff_eq] at hrv
                have hrsp0 : (st.cpu.r .rsp == a.sp - w L.frame) = true := by
                  rw [hrel.rsp, hL0]; simp [w]
                have hpk : decide (L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) = true := by
                  simp only [peakInstOk, hr, hf] at hpeak; exact decide_eq_true hpeak
                simp only [Bool.and_eq_true] at hcondS hcondR
                have hrdi := hcondS.1.1.1.2
                have hrsi := hcondS.1.1.2
                have hrdx := hcondS.1.2
                have hrcx := hcondS.2
                have hregArg : ∀ (r : Gpr), (sym.regs r).isSome = true →
                    ((sym.regs r).getD (.lit 0#64)).eval ctx = st.cpu.r r := by
                  intro r hdef
                  cases hrr : sym.regs r with
                  | none => rw [hrr] at hdef; cases hdef
                  | some v => simp [hrel.regs r v hrr]
                have ha0 : a0S.eval ctx = st.cpu.r .rdi := hregArg .rdi hrdi
                have ha1 : a1S.eval ctx = st.cpu.r .rsi := hregArg .rsi hrsi
                have ha2 : a2S.eval ctx = st.cpu.r .rdx := hregArg .rdx hrdx
                have ha3 : a3S.eval ctx = st.cpu.r .rcx := hregArg .rcx hrcx
                have hsp' : c.execSpec (st.cpu.r .rdi) (st.cpu.r .rsi) (st.cpu.r .rdx)
                    (st.cpu.r .rcx) st.cpu.heap = some rh := by
                  rw [← ha0, ← ha1, ← ha2, ← ha3]; exact hsp
                have hcondStep : (st.cpu.ok && (st.cpu.r .rsp == a.sp - w L.frame) &&
                    decide (L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) &&
                    c.calleeSavedPreserved && c.framePreserved &&
                    decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions) = true := by
                  simp [hrel.ok, hrsp0, hpk, hcondR.1.1.1.1, hcondR.1.1.1.2, hcondR.1.1.2, hcondR.1.2]
                have hst_eq : stepExt2Inst L a callees S havoc callIdx st (pc + len) (.callRel32 rel) =
                    ({ cpu := { pc := pc + len,
                                r := fun q =>
                                  if q == .rax then rh.1
                                  else if q.isSysVPreserved then st.cpu.r q
                                  else havoc callIdx q,
                                flags := none, stack := st.cpu.stack, heap := rh.2,
                                returned := st.cpu.returned, ok := true },
                       ymm := st.ymm }, 1 + c.stepBoundFn S + 1, callIdx + 1) := by
                  simp only [stepExt2Inst, hr, hf, hcondStep, ↓reduceIte, hsp']
                rw [hst_eq]; dsimp only
                refine ⟨rfl, by simp only [instCostExt2, hr, hf], fun _ => ⟨rfl, ?_, hrep⟩,
                  fun h => by cases h⟩
                refine ⟨rfl, hrel.live, ?_, ?_, ?_, hrel.ymms⟩
                · simp [Gpr.isSysVPreserved, hrel.rsp]
                · intro r hrP
                  have hneRax : (r == .rax) = false := by cases r <;> simp [Gpr.isSysVPreserved] at hrP ⊢
                  simp [hneRax, hrP, hrel.saved r hrP]
                · intro r v hv
                  by_cases hrax : r = .rax
                  · subst hrax
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
                    subst hv; simp [Sym2Val.eval, hrv]
                  · have hneRax : (r == .rax) = false := beq_eq_false_iff_ne.mpr hrax
                    simp only [hneRax, Bool.false_eq_true, ↓reduceIte] at hv
                    split at hv
                    · rename_i hrP
                      simp [hneRax, hrP, hrel.regs r v hv]
                    · cases hv
              · cases hrep
          · cases hrep
        · cases hstep


private def remHeadOk (st : Ext2State) : List (Nat × Ext2Inst × Nat) → Prop
  | [] => True
  | p :: tl => decodedStrictPCs p.1 (p :: tl) = true ∧ st.cpu.pc = p.1

/-- Full native symbolic execution soundness (`sym2ExecNative_sound`) with exact closed-form
    `ResourceUnit.InclusiveNativeInstructions` accounting (`accInsns + sumExt2InstBounds`)
    and concrete `peakStackFn` headroom enforcement! -/
private theorem sym2ExecNative_sound {L : Layout} {a : Call} {callees : List CalleeRegionContract}
    {allowed : List Nat} {S : Nat} {havoc : Nat → Gpr → W}
    {allDecoded : List (Nat × Ext2Inst × Nat)} {ctx : Sym2EvalCtx} {hFin : Buf}
    (hL0 : L.frame = 0) (ha : ctx.a = a)
    (hfind : ∀ p ∈ allDecoded, findExt2AtPC allDecoded p.1 = some (p.2.1, p.2.2)) :
    ∀ (rem : List (Nat × Ext2Inst × Nat)) (accInsns callIdx : Nat)
      (sym symFin : Sym2State) (st : Ext2State) (remEffs : List Sym2Effect),
      (∀ p ∈ rem, p ∈ allDecoded) →
      remHeadOk st rem →
      maxExt2PeakStack L callees S rem ≤ a.sp.toNat →
      Sym2Rel a ctx sym st →
      sym2ExecNative callees allowed rem sym = some symFin →
      symFin.effects = sym.effects ++ remEffs →
      replayEffects a callees allowed ctx remEffs st.cpu.heap = some hFin →
      ∃ stFin insns,
        execExt2Run L a callees S havoc allDecoded rem.length accInsns callIdx st = some (stFin, insns) ∧
        insns = accInsns + sumExt2InstBounds callees S rem ∧
        stFin.cpu.ok = true ∧
        stFin.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
        stFin.cpu.r .rsp = a.sp + 8#64 ∧
        (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → stFin.cpu.r r = a.regs r) ∧
        (∀ v, symFin.regs .rax = some v → stFin.cpu.r .rax = v.eval ctx) ∧
        stFin.cpu.heap = hFin := by
  intro rem
  induction rem with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ hex _ _; cases hex
  | cons hd tl ih =>
    rcases hd with ⟨pc, inst, len⟩
    intro accInsns callIdx sym symFin st remEffs hsub hpc hpeak hrel hex heffs hrep
    have hf0 := hfind (pc, inst, len) (hsub _ List.mem_cons_self)
    obtain ⟨hstrict, hpc0⟩ := hpc
    simp only [decodedStrictPCs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstrict
    obtain ⟨⟨_, _⟩, hstrictTl⟩ := hstrict
    have hpeakInst : peakInstOk L callees S a pc len inst := by
      cases inst with
      | callRel32 rel =>
        simp only [peakInstOk]
        simp only [maxExt2PeakStack] at hpeak
        cases hr : applyRel32 (pc + len) rel with
        | none => trivial
        | some target =>
          rw [hr] at hpeak; simp only at hpeak ⊢
          cases hf : findCallee2ByPC callees 0 target with
          | none => simp only
          | some p =>
            rcases p with ⟨idx, c⟩
            rw [hf] at hpeak; simp only at hpeak ⊢
            exact Nat.le_trans (Nat.le_max_left _ _) hpeak
      | _ => trivial
    have hpeakTl : maxExt2PeakStack L callees S tl ≤ a.sp.toNat := by
      cases inst <;> simp only [maxExt2PeakStack] at hpeak
      · exact hpeak
      all_goals try exact hpeak
      exact Nat.le_trans (Nat.le_max_right _ _) hpeak
    cases tl with
    | nil =>
      simp only [sym2ExecNative] at hex
      cases hst : sym2StepInst callees allowed sym pc len inst with
      | none => rw [hst] at hex; cases hex
      | some p =>
        rcases p with ⟨sym1, ret⟩
        rw [hst] at hex
        cases ret with
        | false => cases hex
        | true =>
          cases hex
          obtain ⟨stepEffs, hse, _⟩ := sym2StepInst_effects_append callees allowed sym symFin pc len inst true hst
          have hremEq : remEffs = stepEffs := List.append_cancel_left (heffs.symm.trans hse)
          rw [hremEq] at hrep
          have hrep' : replayEffects a callees allowed ctx (stepEffs ++ []) st.cpu.heap = some hFin := by
            simpa using hrep
          have hsnd := sym2StepInst_sound (L := L) (S := S) (havoc := havoc) (callIdx := callIdx)
            hL0 ha hpeakInst hrel hst hse hrep'
          rcases hstepEq : stepExt2Inst L a callees S havoc callIdx st (pc + len) inst with ⟨st1, cost, callIdx1⟩
          rw [hstepEq] at hsnd
          obtain ⟨hok1, hcost1, _, hret1⟩ := hsnd
          obtain ⟨hreturned, hrsp, hsaved, hrax, hrepNil⟩ := hret1 rfl
          simp only [replayEffects, Option.some.injEq] at hrepNil
          refine ⟨st1, accInsns + cost, ?_, ?_, hok1, hreturned, hrsp, hsaved, hrax, hrepNil⟩
          · simp only [List.length_cons, List.length_nil, execExt2Run, hrel.ok, hrel.live,
              Option.isSome_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc0, hf0,
              hstepEq, hok1, hreturned, Option.isSome_some, Bool.and_self]
          · rw [hcost1]; cases inst <;> simp [sumExt2InstBounds, instCostExt2]
    | cons hd2 tl2 =>
      simp only [sym2ExecNative] at hex
      cases hst : sym2StepInst callees allowed sym pc len inst with
      | none => rw [hst] at hex; cases hex
      | some p =>
        rcases p with ⟨sym1, ret⟩
        rw [hst] at hex
        cases ret with
        | true => cases hex
        | false =>
          obtain ⟨stepEffs, hse, _⟩ := sym2StepInst_effects_append callees allowed sym sym1 pc len inst false hst
          -- Extract suffix of effects produced by the tail
          have hsubEff : ∀ l s0 sF, sym2ExecNative callees allowed l s0 = some sF →
              ∃ tailEffs, sF.effects = s0.effects ++ tailEffs := by
            intro l; induction l with
            | nil => intro _ _ h; cases h
            | cons x xs ihx =>
              rcases x with ⟨px, ix, lx⟩
              intro s0 sF hx
              cases xs with
              | nil =>
                simp only [sym2ExecNative] at hx
                cases hsx : sym2StepInst callees allowed s0 px lx ix with
                | none => rw [hsx] at hx; cases hx
                | some q =>
                  rcases q with ⟨s1, rx⟩; rw [hsx] at hx
                  cases rx with
                  | false => cases hx
                  | true =>
                    cases hx
                    obtain ⟨ef, hef, _⟩ := sym2StepInst_effects_append callees allowed s0 sF px lx ix true hsx
                    exact ⟨ef, hef⟩
              | cons y ys =>
                simp only [sym2ExecNative] at hx
                cases hsx : sym2StepInst callees allowed s0 px lx ix with
                | none => rw [hsx] at hx; cases hx
                | some q =>
                  rcases q with ⟨s1, rx⟩; rw [hsx] at hx
                  cases rx with
                  | true => cases hx
                  | false =>
                    obtain ⟨ef1, hef1, _⟩ := sym2StepInst_effects_append callees allowed s0 s1 px lx ix false hsx
                    obtain ⟨ef2, hef2⟩ := ihx s1 sF hx
                    exact ⟨ef1 ++ ef2, by rw [hef2, hef1, List.append_assoc]⟩
          obtain ⟨tailEffs, hte⟩ := hsubEff (hd2 :: tl2) sym1 symFin hex
          have hremEq : remEffs = stepEffs ++ tailEffs :=
            List.append_cancel_left (by rw [← heffs, hte, hse, List.append_assoc])
          subst hremEq
          have hsnd := sym2StepInst_sound (L := L) (S := S) (havoc := havoc) (callIdx := callIdx)
            hL0 ha hpeakInst hrel hst hse hrep
          rcases hstepEq : stepExt2Inst L a callees S havoc callIdx st (pc + len) inst with ⟨st1, cost, callIdx1⟩
          rw [hstepEq] at hsnd
          obtain ⟨hok1, hcost1, hcont1, _⟩ := hsnd
          obtain ⟨hpc1, hrel1, hrep1⟩ := hcont1 rfl
          have hhd2pc : hd2.1 = pc + len := by
            rcases hd2 with ⟨pc2, inst2, len2⟩
            simp only [decodedStrictPCs, Bool.and_eq_true, beq_iff_eq] at hstrictTl
            exact hstrictTl.1.1
          have hsubTl : ∀ p ∈ hd2 :: tl2, p ∈ allDecoded := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
          obtain ⟨stFin, insns, hexTl, hinsnsTl, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩ :=
            ih (accInsns + cost) callIdx1 sym1 symFin st1 tailEffs hsubTl
              ⟨by rw [hhd2pc]; exact hstrictTl, by rw [hpc1, hhd2pc]⟩
              hpeakTl hrel1 hex hte hrep1
          refine ⟨stFin, insns, ?_, ?_, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩
          · change execExt2Run L a callees S havoc allDecoded ((hd2 :: tl2).length + 1) accInsns callIdx st = _
            simp only [execExt2Run, hrel.ok, hrel.live, Option.isSome_none,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc0, hf0, hstepEq, hok1, hexTl]
          · rw [hinsnsTl, hcost1]
            cases inst <;> simp [sumExt2InstBounds, instCostExt2, Nat.add_assoc]

/-- **Closed-Form `validateBound_run` Theorem (Eliminating Existential `∃ N` Fuel & `∃ peakFn`):**
    For ANY `Ext2Prog` `P` and `Ext2SpecProg` `spec` accepted by `validateBoundExt2 P spec = true`,
    for EVERY call `a` with valid disjoint regions (`a.heap0.size = total a.regions`), concrete
    stack headroom `derivedPeakStack P S ≤ a.sp.toNat`, certified `CalleeRegionContract`s,
    arbitrary initial `a.stackMem0 : Mem`, arbitrary `ymm0`, and arbitrary SysV `havoc`,
    whenever `evalExt2SpecProg spec a P.callees = some (rv, hSpec)`:
    1. `execExt2Prog P a S ymm0 havoc (ext2StepFuel P)` terminates deterministically at exact
       fuel `ext2StepFuel P` (NO existential `∃ N`!) with exact `ResourceUnit.InclusiveNativeInstructions`
       count `insns = derivedInclusiveBound P S`.
    2. Returns `u.cpu.r .rax = rv` to exact `readMem64Le a.stackMem0 a.sp` with `u.cpu.ok = true`.
    3. Restores `rsp = a.sp + 8` and all System V callee-saved registers (`rbx, rbp, r12..r15`).
    4. Leaves exact final heap `u.cpu.heap = hSpec`, satisfying `ExtHeapFootprint` and preserving
       every read-only region byte-for-byte. -/
theorem validateBound_run {P : Ext2Prog} {spec : Ext2SpecProg} {a : Call} {S : Nat}
    {ymm0 : ExtYmmFile} {havoc : Nat → Gpr → W} {rv : W} {hSpec : Buf}
    (hval : validateBoundExt2 P spec = true)
    (hsz : a.heap0.size = total a.regions)
    (hpeak : derivedPeakStack P S ≤ a.sp.toNat)
    (hcert : ∀ c ∈ P.callees, CalleeRegionCertified a.regions c)
    (heval : evalExt2SpecProg spec a P.callees = some (rv, hSpec)) :
    ∃ u insns,
      execExt2Prog P a S ymm0 havoc (ext2StepFuel P) = some (u, insns) ∧
      insns = derivedInclusiveBound P S ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = hSpec ∧
      ExtHeapFootprint a.regions spec.allowedWriteRegions a.heap0 u.cpu.heap ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a u.cpu.heap p = callerVisibleMem a a.heap0 p) := by
  unfold validateBoundExt2 at hval
  by_cases hfr : P.layout.frame != 0
  · simp [hfr] at hval
  have hL0 : P.layout.frame = 0 := by simpa using hfr
  simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hval
  cases hdec : decodeExt2Prog P.codeBytes with
  | none => rw [hdec] at hval; cases hval
  | some decoded =>
    rw [hdec] at hval
    by_cases hst : decodedStrictPCs 0 decoded = false
    · simp [hst] at hval
    have hstrict : decodedStrictPCs 0 decoded = true := by
      cases h : decodedStrictPCs 0 decoded <;> simp_all
    simp only [hstrict, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
    cases hnat : sym2ExecNative P.callees spec.allowedWriteRegions decoded Sym2State.init with
    | none => rw [hnat] at hval; cases hval
    | some natSt =>
      cases hsp : sym2ExecSpec P.callees spec.allowedWriteRegions spec.body initSym2SpecEnv [] 0 with
      | none => rw [hnat, hsp] at hval; cases hval
      | some spRes =>
        rcases spRes with ⟨specEnv, specEffs, nidFin⟩
        rw [hnat, hsp] at hval; simp only at hval
        cases hnr : natSt.regs .rax with
        | none => rw [hnr] at hval; cases hval
        | some natRet =>
          cases hsr : specEnv spec.retSlot with
          | none => rw [hnr, hsr] at hval; cases hval
          | some specRet =>
            rw [hnr, hsr] at hval; simp only at hval
            simp only [Bool.and_eq_true, beq_iff_eq] at hval
            obtain ⟨hretEq, heffEq⟩ := hval
            simp only [evalExt2SpecProg] at heval
            cases hev : evalExt2SpecStmt a P.callees spec.allowedWriteRegions spec.body
                (initSlot2 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)) a.heap0 with
            | none => rw [hev] at heval; cases heval
            | some cRes =>
              rcases cRes with ⟨envCFin, hFin⟩
              rw [hev] at heval
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              let ctx0 : Sym2EvalCtx := ⟨a, fun _ => 0#64, fun _ => 0#256, fun _ => 0#64⟩
              have hrel0 : ∀ k v, initSym2SpecEnv k = some v →
                  v.eval ctx0 = initSlot2 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) k ∧
                  v.fresh 0 := by
                intro k v hk
                cases k with
                | zero => cases hk; exact ⟨rfl, trivial⟩
                | succ k => cases k with
                  | zero => cases hk; exact ⟨rfl, trivial⟩
                  | succ k => cases k with
                    | zero => cases hk; exact ⟨rfl, trivial⟩
                    | succ k => cases k with
                      | zero => cases hk; exact ⟨rfl, trivial⟩
                      | succ _ => cases hk
              obtain ⟨ctx1, newEffs, ha1, heffs1, _, _, _, hrelFin, hrep1⟩ :=
                sym2ExecSpec_sound a P.callees spec.allowedWriteRegions spec.body
                  _ envCFin initSym2SpecEnv specEnv [] specEffs 0 nidFin a.heap0 hFin ctx0
                  rfl hrel0 hsp hev
              have hspecEffs : specEffs = newEffs := by simpa using heffs1
              have hnatEffs : natSt.effects = Sym2State.init.effects ++ newEffs := by
                simp only [Sym2State.init, List.nil_append, heffEq, hspecEffs]
              have hrelInit : Sym2Rel a ctx1 Sym2State.init ⟨entry a, ymm0⟩ := by
                refine ⟨rfl, rfl, rfl, fun _ _ => rfl, ?_, fun y _ h => by cases h⟩
                intro r v hv
                cases r <;> simp only [Sym2State.init] at hv <;> try cases hv
                all_goals simp [entry, Sym2Val.eval, ha1]
              have hfindAll := (decodedStrictPCs_find 0 decoded hstrict).2
              have hpeakDec : maxExt2PeakStack P.layout P.callees S decoded ≤ a.sp.toNat := by
                simpa [derivedPeakStack, hdec] using hpeak
              have hpcInit : remHeadOk ⟨entry a, ymm0⟩ decoded := by
                match decoded, hstrict with
                | [], _ => trivial
                | (pc0, i0, l0) :: tl, hst' =>
                  simp only [decodedStrictPCs, Bool.and_eq_true, beq_iff_eq] at hst'
                  obtain ⟨⟨hpc0, hl0⟩, htl⟩ := hst'
                  subst hpc0
                  rw [Nat.zero_add] at htl
                  exact ⟨by simp [decodedStrictPCs, hl0, htl], rfl⟩
              obtain ⟨stFin, insns, hexRun, hinsns, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩ :=
                sym2ExecNative_sound (L := P.layout) (a := a) (callees := P.callees)
                  (allowed := spec.allowedWriteRegions) (S := S) (havoc := havoc)
                  (allDecoded := decoded) (ctx := ctx1) (hFin := hFin)
                  hL0 ha1 hfindAll decoded 0 0 Sym2State.init natSt ⟨entry a, ymm0⟩ newEffs
                  (fun _ hp => hp) hpcInit hpeakDec hrelInit hnat hnatEffs hrep1
              have hfp := replayEffects_footprint a P.callees spec.allowedWriteRegions ctx1 hcert
                newEffs a.heap0 hFin hsz hrep1
              refine ⟨stFin, insns, ?_, ?_, hokF, hretF, ?_, hrspF, hsavedF, hheapF,
                by rwa [hheapF], ?_⟩
              · simp only [execExt2Prog, ext2StepFuel, hdec, hexRun]
              · simp only [derivedInclusiveBound, hdec, hinsns, Nat.zero_add]
              · rw [hraxF natRet hnr, hretEq, (hrelFin spec.retSlot specRet hsr).1]
              · intro p o hloc
                rw [hheapF]
                have hli := locateIdx_snd a.regions 0 0 p.toNat 1
                cases h : locateIdx a.regions 0 0 p.toNat 1 with
                | none => rw [h] at hli; rw [hloc] at hli; cases hli
                | some q =>
                  rcases q with ⟨ridx, o', wr'⟩
                  rw [h] at hli; simp only [Option.map_some] at hli
                  rw [hloc] at hli; cases hli
                  exact hfp.preserves_callerVisibleMem h (Or.inl rfl)

/-! ============================================================================
    SECTION 6: Constructive Non-Vacuity Witnesses & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Helper to assemble a concrete `Ext2Prog` from a list of `Ext2Inst`s (using `encodeExt2Only`
    for extended ops and `X86_64RegAllocSem.encodeInst` / explicit bytes for base ops). -/
def assembleExt2 (chunks : List (List UInt8)) : List UInt8 := chunks.flatten

/-! ### Witness 1: `imul r64, [rdi+8], imm32` + `rol r64, 7` + `rol r64, cl` + 32-bit zero-extending ALU/shifts -/

/-- Concrete x86-64 machine bytes verified bit-exact by `llvm-mc 21.1.8`:
    - `imulq $0x12345678, 8(%rdi), %rax` (`48 69 47 08 78 56 34 12`)
    - `rolq $7, %rax`                    (`48 C1 C0 07`)
    - `rolq %cl, %rax`                   (`48 D3 C0`)
    - `addl %esi, %eax`                  (`01 F0`)
    - `subl %edx, %eax`                  (`29 D0`)
    - `andl %esi, %eax`                  (`21 F0`)
    - `orl  %edx, %eax`                  (`09 D0`)
    - `xorl %esi, %eax`                  (`31 F0`)
    - `shll $5, %eax`                    (`C1 E0 05`)
    - `shrl $3, %eax`                    (`C1 E8 03`)
    - `shll %cl, %eax`                   (`D3 E0`)
    - `shrl %cl, %eax`                   (`D3 E8`)
    - `retq`                             (`C3`) -/
def witness1Bytes : List UInt8 :=
  [0x48, 0x69, 0x47, 0x08, 0x78, 0x56, 0x34, 0x12,
   0x48, 0xC1, 0xC0, 0x07,
   0x48, 0xD3, 0xC0,
   0x01, 0xF0,
   0x29, 0xD0,
   0x21, 0xF0,
   0x09, 0xD0,
   0x31, 0xF0,
   0xC1, 0xE0, 0x05,
   0xC1, 0xE8, 0x03,
   0xD3, 0xE0,
   0xD3, 0xE8,
   0xC3]

def witness1Prog : Ext2Prog := ⟨⟨[], [], 0⟩, witness1Bytes, []⟩

def witness1Spec : Ext2SpecProg :=
  ⟨10, [],
   .seq (.imulMemImm32 10 0 8#64 0x12345678#32)
   (.seq (.rol64 10 10 7)
   (.seq (.rol64Cl 10 10 3)
   (.seq (.alu32 .add32 10 10 1)
   (.seq (.alu32 .sub32 10 10 2)
   (.seq (.alu32 .and32 10 10 1)
   (.seq (.alu32 .or32  10 10 2)
   (.seq (.alu32 .xor32 10 10 1)
   (.seq (.alu32Imm .shl32 10 10 5)
   (.seq (.alu32Imm .shr32 10 10 3)
   (.seq (.alu32 .shl32 10 10 3)
         (.alu32 .shr32 10 10 3)))))))))))⟩

theorem witness1_validates : validateBoundExt2 witness1Prog witness1Spec = true := by
  decide +kernel

theorem witness1_bound : derivedInclusiveBound witness1Prog 0 = 13 ∧ ext2StepFuel witness1Prog = 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem witness1_e2e (a : Call) (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W) {rv : W} {hSpec : Buf}
    (hsz : a.heap0.size = total a.regions)
    (heval : evalExt2SpecProg witness1Spec a [] = some (rv, hSpec)) :
    ∃ u,
      execExt2Prog witness1Prog a 0 ymm0 havoc 13 = some (u, 13) ∧
      u.cpu.r .rax = rv ∧
      (u.cpu.r .rax >>> (32 : Nat)) = 0#64 ∧
      u.cpu.heap = a.heap0 := by
  obtain ⟨u, insns, hex, hi, _, _, hrax, _, _, hheap, hfp, _⟩ :=
    validateBound_run witness1_validates hsz (Nat.zero_le _) (fun _ h => by cases h) heval
  have h13 : insns = 13 := hi.trans witness1_bound.1
  have hfuel : ext2StepFuel witness1Prog = 13 := witness1_bound.2
  rw [h13, hfuel] at hex
  have hzero32 : (rv >>> (32 : Nat)) = 0#64 := by
    simp only [evalExt2SpecProg, witness1Spec, evalExt2SpecStmt, initSlot2] at heval
    cases hloc : locateIdx a.regions 0 0 (a.regs .rdi + 8#64).toNat 8 with
    | none => rw [hloc] at heval; cases heval
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      rw [hloc] at heval; simp only at heval
      cases hl : loadBytes a.heap0 o 8 with
      | none => rw [hl] at heval; cases heval
      | some lv =>
        rw [hl] at heval
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
          updSlot2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at heval
        rw [← heval.1]
        exact evalExt2Alu32_upper_zero .shr32 _ _
  have hheapEq : hSpec = a.heap0 := by
    simp only [evalExt2SpecProg, witness1Spec, evalExt2SpecStmt, initSlot2] at heval
    cases hloc : locateIdx a.regions 0 0 (a.regs .rdi + 8#64).toNat 8 with
    | none => rw [hloc] at heval; cases heval
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      rw [hloc] at heval; simp only at heval
      cases hl : loadBytes a.heap0 o 8 with
      | none => rw [hl] at heval; cases heval
      | some lv =>
        rw [hl] at heval
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
        exact heval.2.symm
  exact ⟨u, hex, hrax, by rw [hrax, hzero32], by rw [hheap, hheapEq]⟩

/-! ### Witness 2: Big-Endian `loadBE64` (`mov`+`bswap64`) + `storeBE32` (`bswap32`+`mov`) -/

/-- Concrete x86-64 machine bytes verified bit-exact by `llvm-mc 21.1.8`:
    - `movq (%rdi), %rax`    (`48 8B 07`)
    - `bswapq %rax`          (`48 0F C8`)
    - `movq %rax, %rcx`      (`48 89 C1`)
    - `bswapl %ecx`          (`0F C9`)
    - `movl %ecx, (%rsi)`    (`89 0E`)
    - `retq`                 (`C3`) -/
def witness2Bytes : List UInt8 :=
  [0x48, 0x8B, 0x07,
   0x48, 0x0F, 0xC8,
   0x48, 0x89, 0xC1,
   0x0F, 0xC9,
   0x89, 0x0E,
   0xC3]

def witness2Prog : Ext2Prog := ⟨⟨[], [], 0⟩, witness2Bytes, []⟩

def witness2Spec : Ext2SpecProg :=
  ⟨10, [1],
   .seq (.loadBE64 10 0 0#64)
        (.storeBE32 1 0#64 10)⟩

theorem witness2_validates : validateBoundExt2 witness2Prog witness2Spec = true := by
  decide +kernel

theorem witness2_bound : derivedInclusiveBound witness2Prog 0 = 6 := by
  decide +kernel

theorem witness2_e2e (a : Call) (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W) {rv : W} {hSpec : Buf}
    (hsz : a.heap0.size = total a.regions)
    (heval : evalExt2SpecProg witness2Spec a [] = some (rv, hSpec)) :
    ∃ u,
      execExt2Prog witness2Prog a 0 ymm0 havoc 6 = some (u, 6) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.heap = hSpec ∧
      ExtHeapFootprint a.regions [1] a.heap0 u.cpu.heap := by
  obtain ⟨u, insns, hex, hi, _, _, hrax, _, _, hheap, hfp, _⟩ :=
    validateBound_run witness2_validates hsz (Nat.zero_le _) (fun _ h => by cases h) heval
  have h6 : insns = 6 := hi.trans witness2_bound
  have hf6 : ext2StepFuel witness2Prog = 6 := by decide +kernel
  rw [h6, hf6] at hex
  exact ⟨u, hex, hrax, hheap, hfp⟩

/-! ### Witness 3: AVX2 `vmovdqu` + `vpcmpeqb` + `vpmovmskb` + `vzeroupper` 32-Byte Lane Match -/

/-- Concrete x86-64 AVX2 machine bytes verified bit-exact by `llvm-mc 21.1.8`:
    - `vmovdqu (%rdi), %ymm0`         (`C5 FE 6F 07`)
    - `vmovdqu (%rsi), %ymm1`         (`C5 FE 6F 0E`)
    - `vpcmpeqb %ymm1, %ymm0, %ymm2`  (`C5 FD 74 D1`)
    - `vpmovmskb %ymm2, %eax`         (`C5 FD D7 C2`)
    - `vzeroupper`                    (`C5 F8 77`)
    - `retq`                          (`C3`) -/
def witness3Bytes : List UInt8 :=
  [0xC5, 0xFE, 0x6F, 0x07,
   0xC5, 0xFE, 0x6F, 0x0E,
   0xC5, 0xFD, 0x74, 0xD1,
   0xC5, 0xFD, 0xD7, 0xC2,
   0xC5, 0xF8, 0x77,
   0xC3]

def witness3Prog : Ext2Prog := ⟨⟨[], [], 0⟩, witness3Bytes, []⟩

def witness3Spec : Ext2SpecProg :=
  ⟨10, [], .avx2Match32 10 0 0#64 1 0#64⟩

theorem witness3_validates : validateBoundExt2 witness3Prog witness3Spec = true := by
  decide +kernel

theorem witness3_bound : derivedInclusiveBound witness3Prog 0 = 6 := by
  decide +kernel

theorem witness3_e2e (a : Call) (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W)
    {rA oA rB oB : Nat} {wrA wrB : Bool} {vA vB : Ymm}
    (hsz : a.heap0.size = total a.regions)
    (hlocA : locateIdx a.regions 0 0 (a.regs .rdi).toNat 32 = some (rA, oA, wrA))
    (hlocB : locateIdx a.regions 0 0 (a.regs .rsi).toNat 32 = some (rB, oB, wrB))
    (hlA : loadBytes256 a.heap0 oA = some vA)
    (hlB : loadBytes256 a.heap0 oB = some vB) :
    ∃ u,
      execExt2Prog witness3Prog a 0 ymm0 havoc 6 = some (u, 6) ∧
      u.cpu.r .rax = vpmovmskb256 (vpcmpeqb256 vA vB) ∧
      (∀ k, k < 32 → (u.cpu.r .rax).getLsbD k = (getLane8 vA k == getLane8 vB k)) ∧
      (u.cpu.r .rax >>> (32 : Nat)) = 0#64 ∧
      u.cpu.heap = a.heap0 := by
  have heval : evalExt2SpecProg witness3Spec a [] = some (vpmovmskb256 (vpcmpeqb256 vA vB), a.heap0) := by
    simp [evalExt2SpecProg, witness3Spec, evalExt2SpecStmt, initSlot2, hlocA, hlocB, hlA, hlB, updSlot2]
  obtain ⟨u, insns, hex, hi, _, _, hrax, _, _, hheap, _, _⟩ :=
    validateBound_run witness3_validates hsz (Nat.zero_le _) (fun _ h => by cases h) heval
  have h6 : insns = 6 := hi.trans witness3_bound
  have hf6 : ext2StepFuel witness3Prog = 6 := by decide +kernel
  rw [h6, hf6] at hex
  refine ⟨u, hex, hrax, fun k hk => ?_, ?_, hheap⟩
  · rw [hrax, vpmovmskb256_vpcmpeqb256_bit vA vB k (by omega)]
    simp [hk]
  · rw [hrax]; exact vpmovmskb256_upper_zero _

/-! ### Witness 4: Linked `call_sw` Caller → Certified `CalleeRegionContract` (Concrete `peakStackFn` & `stepBoundFn`) -/

/-- Certified callee contract at target PC `0x100` with concrete `peakStackFn S = 64 + 8 * S`
    and concrete `stepBoundFn S = 12 + 4 * S` (ZERO existentials!). -/
def witness4Callee : CalleeRegionContract where
  calleeId := 1
  targetPC := 0x100
  arity := 2
  writableRegions := []
  peakStackFn := fun S => 64 + 8 * S
  stepBoundFn := fun S => 12 + 4 * S
  execSpec := fun a0 a1 _ _ h => some (bswap64 a0 ^^^ a1, h)
  calleeSavedPreserved := true
  framePreserved := true

theorem witness4Callee_certified (rs : List Region) : CalleeRegionCertified rs witness4Callee where
  arity_le4 := by decide
  saved_ok := rfl
  frame_ok := rfl
  writable_ok := rfl
  spec_footprint := fun _ _ _ _ _ _ _ _ h => by
    cases h; exact ExtHeapFootprint.refl _ _ _

/-- Caller bytes (`0x00 .. 0x05`):
    - `callq 0x100` (`E8 FB 00 00 00`, nextPC = 5, 5 + 0xFB = 0x100!)
    - `retq`        (`C3`) -/
def witness4Bytes : List UInt8 := [0xE8, 0xFB, 0x00, 0x00, 0x00, 0xC3]

def witness4Prog : Ext2Prog := ⟨⟨[], [], 0⟩, witness4Bytes, [witness4Callee]⟩

def witness4Spec : Ext2SpecProg := ⟨10, [], .callSW 10 0 [0, 1, 2, 3]⟩

theorem witness4_validates : validateBoundExt2 witness4Prog witness4Spec = true := by
  decide +kernel

theorem witness4_closed_form_bounds (S : Nat) :
    derivedInclusiveBound witness4Prog S = 15 + 4 * S ∧
    derivedPeakStack witness4Prog S = 72 + 8 * S := by
  have hdec : decodeExt2Prog witness4Bytes = some [(0, .callRel32 0xFB#32, 5), (5, .base (.reg .ret), 1)] := by
    decide +kernel
  have happ : applyRel32 5 0xFB#32 = some 0x100 := by decide
  constructor
  · simp only [derivedInclusiveBound, witness4Prog, hdec, sumExt2InstBounds, happ, findCallee2ByPC,
      witness4Callee, beq_self_eq_true, ↓reduceIte]
    change (1 + (12 + 4 * S) + 1) + (1 + 0) = 15 + 4 * S
    omega
  · simp only [derivedPeakStack, witness4Prog, hdec, maxExt2PeakStack, happ, findCallee2ByPC,
      witness4Callee, beq_self_eq_true, ↓reduceIte, Layout.frame, Layout.top, Layout.pushes,
      List.length_nil, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
    change max (8 + (64 + 8 * S)) 0 = 72 + 8 * S
    omega

theorem witness4_e2e (a : Call) (S : Nat) (ymm0 : ExtYmmFile) (havoc : Nat → Gpr → W)
    (hsz : a.heap0.size = total a.regions)
    (hsp : 72 + 8 * S ≤ a.sp.toNat) :
    ∃ u,
      execExt2Prog witness4Prog a S ymm0 havoc 2 = some (u, 15 + 4 * S) ∧
      u.cpu.r .rax = bswap64 (a.regs .rdi) ^^^ a.regs .rsi ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = a.heap0 := by
  have heval : evalExt2SpecProg witness4Spec a [witness4Callee] =
      some (bswap64 (a.regs .rdi) ^^^ a.regs .rsi, a.heap0) := by
    simp [evalExt2SpecProg, witness4Spec, evalExt2SpecStmt, witness4Callee, regionsWritable,
      initSlot2, getArg2, updSlot2]
  have hpeak : derivedPeakStack witness4Prog S ≤ a.sp.toNat := by
    rw [(witness4_closed_form_bounds S).2]; exact hsp
  have hcert : ∀ c ∈ witness4Prog.callees, CalleeRegionCertified a.regions c := by
    intro c hc; simp [witness4Prog] at hc; subst hc; exact witness4Callee_certified a.regions
  obtain ⟨u, insns, hex, hi, _, _, hrax, hrsp, hsaved, hheap, _, _⟩ :=
    validateBound_run witness4_validates hsz hpeak hcert heval
  have hins : insns = 15 + 4 * S := hi.trans (witness4_closed_form_bounds S).1
  have hfuel : ext2StepFuel witness4Prog = 2 := by decide +kernel
  rw [hins, hfuel] at hex
  exact ⟨u, hex, hrax, hrsp, hsaved, hheap⟩

/-! ### Fail-Closed Negative Controls 1–5 -/

/-- Negative Control 1 (Stack Headroom Overflow): calling `witness4Callee` (`peakStackFn 10 = 144`)
    when `a.sp = 0x80` (`128 < 152`) faults fail-closed (`ok = false`)! -/
theorem neg1_callee_stack_overflow_faults (ymm0 : ExtYmmFile) :
    let tightCall : Call :=
      { regs := fun | .rsp => 0x80#64 | _ => 0#64
        stackMem0 := fun _ => 0x55, regions := [], heap0 := #[] }
    (stepExt2Inst ⟨[], [], 0⟩ tightCall [witness4Callee] 10 (fun _ _ => 0#64) 0
      ⟨entry tightCall, ymm0⟩ 5 (.callRel32 0xFB#32)).1.cpu.ok = false := by
  have happ : applyRel32 5 0xFB#32 = some 0x100 := by decide
  simp [stepExt2Inst, entry, Call.sp, witness4Callee, happ, findCallee2ByPC, Layout.frame, Layout.top, Layout.pushes]

/-- Negative Control 2 (Missing `bswap64` on `loadBE64`): omitting `bswap64` in `witness2Bytes`
    is rejected fail-closed (`validateBoundExt2 = false`)! -/
def neg2BadEndianBytes : List UInt8 :=
  [0x48, 0x8B, 0x07,
   0x48, 0x89, 0xC1,
   0x0F, 0xC9,
   0x89, 0x0E,
   0xC3]

theorem neg2_missing_bswap64_rejected :
    validateBoundExt2 ⟨⟨[], [], 0⟩, neg2BadEndianBytes, []⟩ witness2Spec = false := by
  decide +kernel

/-- Negative Control 3 (Stale-Flag Clearing): `rol64Cl`, `shl32Imm8`, and `vpmovmskb` ALL clear
    `flags := none` even when flags were previously set! -/
theorem neg3_stale_flags_cleared (ymm0 : ExtYmmFile) :
    let c : Call := { regs := fun _ => 0#64, stackMem0 := fun _ => 0, regions := [], heap0 := #[] }
    let dirtySt : Ext2State := ⟨{ entry c with flags := some .zero }, ymm0⟩
    (stepExt2Inst ⟨[], [], 0⟩ c [] 0 (fun _ _ => 0#64) 0 dirtySt 3 (.rol64Cl .rax)).1.cpu.flags = none ∧
    (stepExt2Inst ⟨[], [], 0⟩ c [] 0 (fun _ _ => 0#64) 0 dirtySt 3 (.shl32Imm8 .rax 5)).1.cpu.flags = none ∧
    (stepExt2Inst ⟨[], [], 0⟩ c [] 0 (fun _ _ => 0#64) 0 dirtySt 4 (.vpmovmskb .rax .ymm0)).1.cpu.flags = none :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 4 (Read-Only Region Write Fault): `storeN .w32` (backend of `storeBE32`)
    to a read-only region faults (`ok = false`) and leaves heap bytes completely unchanged! -/
theorem neg4_storeBE32_ro_faults (ymm0 : ExtYmmFile) :
    let roCall : Call :=
      { regs := fun | .rsi => 0x1000#64 | .rcx => 0x12345678#64 | .rsp => 0x8008#64 | _ => 0#64
        stackMem0 := fun _ => 0x55
        regions := [⟨0x1000#64, 16, false⟩]
        heap0 := Array.replicate 16 (some 0xAA) }
    let st1 := (stepExt2Inst ⟨[], [], 0⟩ roCall [] 0 (fun _ _ => 0#64) 0 ⟨entry roCall, ymm0⟩ 2
      (.base (.storeN .w32 ⟨.rsi, none, 0#64⟩ .rcx))).1
    st1.cpu.ok = false ∧ st1.cpu.heap = roCall.heap0 := ⟨rfl, rfl⟩

/-- Negative Control 5 (Mismatched `call_sw` Target): calling offset `+0xFC` (`target = 0x101 ≠ 0x100`)
    is rejected fail-closed (`validateBoundExt2 = false`)! -/
theorem neg5_wrong_call_target_rejected :
    validateBoundExt2 ⟨⟨[], [], 0⟩, [0xE8, 0xFC, 0x00, 0x00, 0x00, 0xC3], [witness4Callee]⟩
      witness4Spec = false := by
  decide +kernel

end NobleNativeExt2

