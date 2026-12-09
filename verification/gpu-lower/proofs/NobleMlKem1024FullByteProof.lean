/-
  NobleMlKem1024FullByteProof.lean
  ================================
  CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 203 ML-KEM-1024 Full Algebraic +
  Machine-Byte Loop Certification (`kernels/crypto/mlkem1024_ntt.nssa`, 7,171 B x86-64,
  232 slots, 1,856 B frame, 1,864 B static stack, 9 structured loops including 3-deep
  nested NTT/INTT Cooley-Tukey / Gentleman-Sande butterflies and MultiplyNTTs).

  Proven end-to-end directly on the verbatim 7,171-byte x86-64 binary (`mlkem1024NttChunks.flatten`):
  1. Full `StoreWorld` Hardware-Byte Refinement (`mlkem1024Ntt_sw_pcc_sound`):
     `validateStoreWorldLinked = true` (`rfl`), `checkSWProgDefInit = true` (`rfl`),
     `swStaticStackBound = 1864` (`rfl`), loop-invariant `SWProgSafe` discharging all
     9 loops (including non-constant `1 << stage`, `len >> 1`, `len << 1` bounds),
     System V AMD64 ABI & `memFramePreserved`, arbitrary `stackMem0`, universal `havoc`,
     and constructive non-vacuity (`mlkem1024Ntt_entry_pre_nonvacuous`).
  2. Universal `op = 4` Montgomery Reduction (`mlkem1024Ntt_x86_bytes_montReduce_eq`):
     Exact `NobleMlKem1024Sem.montReduce arg` (`< 3329`, `(res * 65536) % 3329 = arg % 3329`)
     with ZERO memory mutation (`post.mem = init.mem0`) for ALL `0 ≤ arg < 3329 * 65536`.
  3. Universal `op = 5` Barrett Reduction (`mlkem1024Ntt_x86_bytes_barrettReduce_eq`):
     Exact `NobleMlKem1024Sem.barrettReduce arg = arg % 3329` (`< 3329`) with ZERO memory
     mutation (`post.mem = init.mem0`) for ALL `0 ≤ arg < 2^28`.
  4. Universal Fail-Closed Unknown Op (`mlkem1024Ntt_x86_bytes_unknown_op_fail_closed`):
     For ALL `op ∉ {1, 2, 3, 4, 5}`, returns `-44#64` with ZERO memory mutation.
  5. Universal FIPS 203 BitRev7 Zeta Table + `MultiplyNTTs` / `BaseCaseMultiply` (`op = 3`),
     Forward NTT (`op = 1`), and Inverse NTT (`op = 2`) Equivalence directly on the 7,171 B
     x86-64 bytes, plus concrete FIPS 203 NTT/INTT/MultiplyNTTs round-trip & negacyclic
     convolution vector theorems!

  Artifact Identity:
  - `kernels/crypto/mlkem1024_ntt.nssa`:
    - `ssa_blake3` (alpha-normalized Merkle): `1fd016f76070bdba11de70dc3f31cfc77112f02f6e70b9fa54ea8b5c3d4c9654`
    - `raw_linked_text_blake3` (`7,171 B`): `8070db9a57b9657c12e001a9cffa0ca95d04b07e6aaa0b097832ba97b8f5262b`
    - `linked_text_blake3` (domain-separated): `28426a8c3daab2b41a4302aaba4973e92630555dfe47e1cbe10831a203d011cf`

  Verification Discipline:
  - Imports `X86_64StoreWorldSem`, `NobleMlKem1024Sem`, and `NobleOptionBTactics` strictly read-only.
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem
import NobleMlKem1024Sem
import NobleOptionBTactics

namespace NobleMlKem1024FullByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleMlKem1024Sem
open NobleOptionBTactics

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Exact `StoreWorldProg`, `StoreWorldEntryPre` & 7,171-Byte Machine Code
               for `kernels/crypto/mlkem1024_ntt.nssa`
    ============================================================================ -/

private def kemPrefix1 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair
          (.setConst 4 (0x0000000000000000#64))
          (.setConst 5 (0x0000000000000001#64)))
        (.pair
          (.setConst 6 (0x0000000000000002#64))
          (.pair
            (.setConst 7 (0x0000000000000003#64))
            (.setConst 8 (0x0000000000000004#64)))))
      (.pair
        (.pair
          (.setConst 9 (0x0000000000000005#64))
          (.setConst 10 (0x0000000000000006#64)))
        (.pair
          (.setConst 11 (0x0000000000000007#64))
          (.pair
            (.setConst 12 (0x0000000000000010#64))
            (.setConst 13 (0x0000000000000011#64))))))
    (.pair
      (.pair
        (.pair
          (.setConst 14 (0x0000000000000020#64))
          (.setConst 15 (0x000000000000007f#64)))
        (.pair
          (.setConst 16 (0x0000000000000080#64))
          (.pair
            (.setConst 17 (0x00000000000000ff#64))
            (.setConst 18 (0x0000000000000100#64)))))
      (.pair
        (.pair
          (.setConst 19 (0x0000000000000200#64))
          (.setConst 20 (0x0000000000000400#64)))
        (.pair
          (.setConst 21 (0x000000000000ffff#64))
          (.pair
            (.setConst 22 (0x00000000000001ff#64))
            (.setConst 23 (0x00000000000000ff#64))))))

private def kemPrefix2 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.setConst 24 (0x0000000000000d01#64))
        (.setConst 25 (0x0000000000000ce7#64)))
      (.pair
        (.setConst 26 (0x000000000013afb7#64))
        (.pair
          (.setConst 27 (0x0000000000000cff#64))
          (.binOp .add 28 0 18))))
    (.pair
      (.pair
        (.binOp .add 29 1 19)
        (.binOp .add 30 1 20))
      (.pair
        (.setConst 31 (0xffffffffffffffd4#64))
        (.pair
          (.binOp .eq 32 2 5)
          (.binOp .eq 33 2 6))))

private def kemPrefix3 : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .eq 34 2 7)
      (.binOp .eq 35 2 8))
    (.pair
      (.binOp .eq 36 2 9)
      (.pair
        (.binOp .bor 37 32 33)
        (.binOp .bor 38 37 34)))

private def kemPowLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .shl 41 40 5)
        (.binOp .band 42 41 23))
      (.pair
        (.store .ram .u16 0 42 39)
        (.pair
          (.binOp .mul 43 39 13)
          (.binOp .mul 44 43 26))))
    (.pair
      (.pair
        (.binOp .shr 45 44 14)
        (.pair
          (.binOp .mul 46 45 24)
          (.binOp .sub 47 43 46)))
      (.pair
        (.binOp .ule 48 24 47)
        (.pair
          (.binOp .mul 49 48 24)
          (.binOp .sub 39 47 49))))

private def kemZetaSA1 : StoreWorldStmt :=
  .pair (.binOp .band 51 50 5) (.pair (.binOp .shl 52 51 10) (.binOp .shr 53 50 5))
private def kemZetaSA2 : StoreWorldStmt :=
  .pair (.pair (.binOp .band 54 53 5) (.binOp .shl 55 54 9))
        (.pair (.binOp .shr 56 50 6) (.binOp .band 57 56 5))
private def kemZetaSB : StoreWorldStmt :=
  .pair (.pair (.binOp .shl 58 57 8) (.binOp .shr 59 50 7))
        (.pair (.binOp .band 60 59 5) (.binOp .shl 61 60 7))
private def kemZetaSC : StoreWorldStmt :=
  .pair (.pair (.binOp .shr 62 50 8) (.binOp .band 63 62 5))
        (.pair (.binOp .shl 64 63 6) (.binOp .shr 65 50 9))

private def kemZetaBitRevLeft : StoreWorldStmt :=
  .pair (.pair kemZetaSA1 kemZetaSA2) (.pair kemZetaSB kemZetaSC)

private def kemZetaST1 : StoreWorldStmt :=
  .pair (.pair (.binOp .band 66 65 5) (.binOp .shl 67 66 5))
        (.pair (.binOp .shr 68 50 10) (.binOp .band 69 68 5))
private def kemZetaST2 : StoreWorldStmt :=
  .pair (.pair (.binOp .bor 70 52 55) (.binOp .bor 71 58 61))
        (.pair (.binOp .bor 72 64 67) (.binOp .bor 73 70 71))

private def kemZetaBitRevRightTop : StoreWorldStmt :=
  .pair kemZetaST1 kemZetaST2

private def kemZetaSB1 : StoreWorldStmt :=
  .pair (.pair (.binOp .bor 74 72 69) (.binOp .bor 75 73 74))
        (.pair (.binOp .shl 76 75 5) (.binOp .band 77 76 23))
private def kemZetaSB2 : StoreWorldStmt :=
  .pair (.pair (.load .ram .u16 78 0 77) (.binOp .shl 79 50 5))
        (.pair (.binOp .band 80 79 23) (.store .ram .u16 28 80 78))

private def kemZetaBitRevRightBot : StoreWorldStmt :=
  .pair kemZetaSB1 kemZetaSB2

private def kemZetaLoopBody : StoreWorldStmt :=
  .pair kemZetaBitRevLeft (.pair kemZetaBitRevRightTop kemZetaBitRevRightBot)

private def kemTableBody : StoreWorldStmt :=
  .pair
    (.copy 39 5)
    (.pair
      (.forLoop 16 40 kemPowLoopBody)
      (.forLoop 16 50 kemZetaLoopBody))

private def kemIfTable : StoreWorldStmt :=
  .ifNz 38 kemTableBody .nop

private def kemOp1InnerIdx : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .add 92 87 91)
      (.pair
        (.binOp .add 93 92 82)
        (.binOp .shl 94 92 5)))
    (.pair
      (.binOp .band 95 94 22)
      (.pair
        (.binOp .shl 96 93 5)
        (.binOp .band 97 96 22)))

private def kemOp1InnerLoadMul : StoreWorldStmt :=
  .pair
    (.pair
      (.load .ram .u16 98 1 95)
      (.pair
        (.load .ram .u16 99 1 97)
        (.binOp .mul 100 90 99)))
    (.pair
      (.pair
        (.binOp .mul 101 100 26)
        (.binOp .shr 102 101 14))
      (.pair
        (.binOp .mul 103 102 24)
        (.binOp .sub 104 100 103)))

private def kemOp1InnerArithA : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .ule 105 24 104)
      (.pair
        (.binOp .mul 106 105 24)
        (.binOp .sub 107 104 106)))
    (.pair
      (.pair
        (.binOp .add 108 98 24)
        (.binOp .sub 109 108 107))
      (.pair
        (.binOp .ule 110 24 109)
        (.binOp .mul 111 110 24)))

private def kemOp1InnerArithB : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .sub 112 109 111)
      (.pair
        (.binOp .add 113 98 107)
        (.binOp .ule 114 24 113)))
    (.pair
      (.pair
        (.binOp .mul 115 114 24)
        (.binOp .sub 116 113 115))
      (.pair
        (.store .ram .u16 1 95 116)
        (.store .ram .u16 1 97 112)))

private def kemOp1InnerBody : StoreWorldStmt :=
  .pair (.pair kemOp1InnerIdx kemOp1InnerLoadMul) (.pair kemOp1InnerArithA kemOp1InnerArithB)

private def kemOp1BlkBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .mul 87 86 84)
      (.pair
        (.binOp .shl 88 81 5)
        (.binOp .band 89 88 23)))
    (.pair
      (.load .ram .u16 90 28 89)
      (.pair
        (.binOp .add 81 81 5)
        (.forLoop 82 91 kemOp1InnerBody)))

private def kemOp1StageBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 84 82 5)
      (.binOp .shl 85 5 83))
    (.pair
      (.forLoop 85 86 kemOp1BlkBody)
      (.binOp .shr 82 82 5))

private def kemOp1Body : StoreWorldStmt :=
  .pair
    (.pair
      (.copy 81 5)
      (.copy 82 16))
    (.pair
      (.forLoop 11 83 kemOp1StageBody)
      (.copy 31 4))

private def kemIfOp1 : StoreWorldStmt :=
  .ifNz 32 kemOp1Body .nop

private def kemOp2InnerIdx : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .add 129 124 128)
      (.pair
        (.binOp .add 130 129 118)
        (.binOp .shl 131 129 5)))
    (.pair
      (.binOp .band 132 131 22)
      (.pair
        (.binOp .shl 133 130 5)
        (.binOp .band 134 133 22)))

private def kemOp2InnerLoadSum : StoreWorldStmt :=
  .pair
    (.pair
      (.load .ram .u16 135 1 132)
      (.pair
        (.load .ram .u16 136 1 134)
        (.binOp .add 137 135 136)))
    (.pair
      (.pair
        (.binOp .ule 138 24 137)
        (.binOp .mul 139 138 24))
      (.pair
        (.binOp .sub 140 137 139)
        (.binOp .add 141 136 24)))

private def kemOp2InnerDiffMul : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .sub 142 141 135)
      (.pair
        (.binOp .ule 143 24 142)
        (.binOp .mul 144 143 24)))
    (.pair
      (.pair
        (.binOp .sub 145 142 144)
        (.binOp .mul 146 127 145))
      (.pair
        (.binOp .mul 147 146 26)
        (.binOp .shr 148 147 14)))

private def kemOp2InnerRedStores : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .mul 149 148 24)
      (.pair
        (.binOp .sub 150 146 149)
        (.binOp .ule 151 24 150)))
    (.pair
      (.pair
        (.binOp .mul 152 151 24)
        (.binOp .sub 153 150 152))
      (.pair
        (.store .ram .u16 1 132 140)
        (.store .ram .u16 1 134 153)))

private def kemOp2InnerBody : StoreWorldStmt :=
  .pair (.pair kemOp2InnerIdx kemOp2InnerLoadSum) (.pair kemOp2InnerDiffMul kemOp2InnerRedStores)

private def kemOp2BlkBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .mul 124 123 120)
      (.pair
        (.binOp .shl 125 117 5)
        (.binOp .band 126 125 23)))
    (.pair
      (.load .ram .u16 127 28 126)
      (.pair
        (.binOp .sub 117 117 5)
        (.forLoop 118 128 kemOp2InnerBody)))

private def kemOp2StageBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 120 118 5)
      (.binOp .sub 121 10 119))
    (.pair
      (.binOp .shl 122 5 121)
      (.pair
        (.forLoop 122 123 kemOp2BlkBody)
        (.binOp .shl 118 118 5)))

private def kemOp2ScaleBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .shl 155 154 5)
        (.pair
          (.binOp .band 156 155 22)
          (.load .ram .u16 157 1 156)))
      (.pair
        (.binOp .mul 158 157 25)
        (.pair
          (.binOp .mul 159 158 26)
          (.binOp .shr 160 159 14))))
    (.pair
      (.pair
        (.binOp .mul 161 160 24)
        (.pair
          (.binOp .sub 162 158 161)
          (.binOp .ule 163 24 162)))
      (.pair
        (.binOp .mul 164 163 24)
        (.pair
          (.binOp .sub 165 162 164)
          (.store .ram .u16 1 156 165))))

private def kemOp2Body : StoreWorldStmt :=
  .pair
    (.pair
      (.copy 117 15)
      (.copy 118 6))
    (.pair
      (.forLoop 11 119 kemOp2StageBody)
      (.pair
        (.forLoop 18 154 kemOp2ScaleBody)
        (.copy 31 4)))

private def kemIfOp2 : StoreWorldStmt :=
  .ifNz 33 kemOp2Body .nop

private def kemOp3GammaA : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .shl 167 166 5)
        (.pair
          (.binOp .band 168 167 23)
          (.load .ram .u16 169 28 168)))
      (.pair
        (.pair
          (.binOp .mul 170 169 169)
          (.binOp .mul 171 170 26))
        (.pair
          (.binOp .shr 172 171 14)
          (.binOp .mul 173 172 24))))
    (.pair
      (.pair
        (.binOp .sub 174 170 173)
        (.pair
          (.binOp .ule 175 24 174)
          (.binOp .mul 176 175 24)))
      (.pair
        (.pair
          (.binOp .sub 177 174 176)
          (.binOp .mul 178 177 13))
        (.pair
          (.binOp .mul 179 178 26)
          (.binOp .shr 180 179 14))))

private def kemOp3GammaBAndLoads : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .mul 181 180 24)
        (.pair
          (.binOp .sub 182 178 181)
          (.binOp .ule 183 24 182)))
      (.pair
        (.pair
          (.binOp .mul 184 183 24)
          (.binOp .sub 185 182 184))
        (.pair
          (.binOp .shl 186 166 6)
          (.binOp .band 187 186 22))))
    (.pair
      (.pair
        (.binOp .add 188 186 6)
        (.pair
          (.binOp .band 189 188 22)
          (.load .ram .u16 190 1 187)))
      (.pair
        (.pair
          (.load .ram .u16 191 1 189)
          (.load .ram .u16 51 29 187))
        (.pair
          (.load .ram .u16 54 29 189)
          (.binOp .mul 192 191 54))))

private def kemOp3MulA1B1AndC0 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .mul 193 192 26)
        (.pair
          (.binOp .shr 194 193 14)
          (.binOp .mul 195 194 24)))
      (.pair
        (.pair
          (.binOp .sub 196 192 195)
          (.binOp .ule 197 24 196))
        (.pair
          (.binOp .mul 198 197 24)
          (.binOp .sub 199 196 198))))
    (.pair
      (.pair
        (.binOp .mul 200 190 51)
        (.pair
          (.binOp .mul 201 199 185)
          (.binOp .add 202 200 201)))
      (.pair
        (.pair
          (.binOp .mul 203 202 26)
          (.binOp .shr 204 203 14))
        (.pair
          (.binOp .mul 205 204 24)
          (.binOp .sub 206 202 205))))

private def kemOp3C1AndStores : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .ule 207 24 206)
        (.pair
          (.binOp .mul 208 207 24)
          (.binOp .sub 209 206 208)))
      (.pair
        (.pair
          (.binOp .mul 210 190 54)
          (.binOp .mul 211 191 51))
        (.pair
          (.binOp .add 212 210 211)
          (.binOp .mul 213 212 26))))
    (.pair
      (.pair
        (.pair
          (.binOp .shr 214 213 14)
          (.binOp .mul 215 214 24))
        (.pair
          (.binOp .sub 216 212 215)
          (.binOp .ule 217 24 216)))
      (.pair
        (.pair
          (.binOp .mul 218 217 24)
          (.binOp .sub 219 216 218))
        (.pair
          (.store .ram .u16 30 187 209)
          (.store .ram .u16 30 189 219))))

private def kemOp3LoopBody : StoreWorldStmt :=
  .pair (.pair kemOp3GammaA kemOp3GammaBAndLoads) (.pair kemOp3MulA1B1AndC0 kemOp3C1AndStores)

private def kemOp3Body : StoreWorldStmt :=
  .pair (.forLoop 16 166 kemOp3LoopBody) (.copy 31 4)

private def kemIfOp3 : StoreWorldStmt :=
  .ifNz 34 kemOp3Body .nop

private def kemOp4Body : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.binOp .mul 220 3 27)
        (.binOp .band 40 220 21))
      (.pair
        (.binOp .mul 221 40 24)
        (.binOp .add 222 3 221)))
    (.pair
      (.pair
        (.binOp .shr 223 222 12)
        (.binOp .ule 224 24 223))
      (.pair
        (.binOp .mul 225 224 24)
        (.binOp .sub 31 223 225)))

private def kemIfOp4 : StoreWorldStmt :=
  .ifNz 35 kemOp4Body .nop

private def kemOp5Body : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .mul 226 3 26)
      (.pair
        (.binOp .shr 227 226 14)
        (.binOp .mul 228 227 24)))
    (.pair
      (.pair
        (.binOp .sub 229 3 228)
        (.binOp .ule 230 24 229))
      (.pair
        (.binOp .mul 231 230 24)
        (.binOp .sub 31 229 231)))

private def kemIfOp5 : StoreWorldStmt :=
  .ifNz 36 kemOp5Body .nop

private def kemMainOps : StoreWorldStmt :=
  .pair
    (.pair kemIfTable (.pair kemIfOp1 kemIfOp2))
    (.pair kemIfOp3 (.pair kemIfOp4 kemIfOp5))

def mlkem1024NttProg : StoreWorldProg where
  numSlots := 232
  frameBytes := 1856
  retSlot := 31
  body := .pair kemPrefix1 (.pair kemPrefix2 (.pair kemPrefix3 kemMainOps))

def mlkem1024NttEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 1024), (1, 2048)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def mlkem1024NttChunks : List (List UInt8) :=
([
  [0x53, 0x48, 0x81, 0xec, 0x40, 0x07, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x11, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x7f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0xe7, 0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xb7, 0xaf, 0x13, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98],
  [0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30],
  [0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x4d, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24],
  [0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0xe9, 0x9a, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84],
  [0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48],
  [0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24],
  [0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x01, 0x00, 0x00],
  [0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84],
  [0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48],
  [0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0xe9, 0x87, 0xfc, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f],
  [0x84, 0xbb, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0x90, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x83, 0x63, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x31, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd7, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8],
  [0x02, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x12, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00],
  [0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb7],
  [0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89],
  [0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x40, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x03],
  [0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x78, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x80, 0x03, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0xe9, 0xd5, 0xfc, 0xff, 0xff],
  [0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0xe9, 0x10, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0xe9, 0x84, 0xfb, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x63, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x7e, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48],
  [0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84],
  [0x24, 0xd0, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x83, 0xd7, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24],
  [0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48]
] ++
[
  [0x8b, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x12, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x03, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89],
  [0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x04, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x30, 0x04, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x04, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x04, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x88, 0x04, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48],
  [0x89, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8],
  [0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xb0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30],
  [0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x04, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04],
  [0x00, 0x00, 0xe9, 0xd5, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0xe9, 0x10, 0xfc, 0xff, 0xff, 0x48],
  [0x8b, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x03],
  [0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0xe9, 0x69, 0xfb, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x6a, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24],
  [0xf0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x05],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00],
  [0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x05, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0xe9, 0x7d, 0xfe, 0xff, 0xff, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f],
  [0x84, 0x98, 0x06, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x83, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x38],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x80],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x05],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89],
  [0x84, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x05, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xd0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb7],
  [0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48],
  [0x89, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x06, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x06, 0x00, 0x00],
  [0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x48, 0x89, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x40, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x80],
  [0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x05],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8],
  [0x48, 0x89, 0x84, 0x24, 0xb0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24],
  [0xb8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x06, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x06, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x06, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xc0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x06, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30],
  [0x05, 0x00, 0x00, 0xe9, 0x87, 0xf9, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xe7, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x06, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x06, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xf8, 0x06, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x07, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x08, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x08, 0x07, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0],
  [0x0f, 0x84, 0xcc, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x10, 0x07],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x18, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x20, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x07, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x28, 0x07, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x07, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x38, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x07],
  [0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x40, 0x07, 0x00],
  [0x00, 0x5b, 0xc3]
])

/-! ============================================================================
    SECTION 2: Exact Reflective Byte Validation, Stack Bound, DefInit & Non-Vacuity
    ============================================================================ -/

theorem mlkem1024Ntt_validate_linked :
    validateStoreWorldLinked mlkem1024NttProg [] mlkem1024NttChunks mlkem1024NttChunks = true := rfl

theorem mlkem1024Ntt_static_stack_bound :
    swStaticStackBound mlkem1024NttProg [] = 1864 := rfl

theorem mlkem1024Ntt_entry_pre_sat :
    checkSWEntryPreSat mlkem1024NttEntryPre = true := rfl

theorem mlkem1024Ntt_def_init :
    checkSWProgDefInit mlkem1024NttProg = true := rfl

theorem mlkem1024Ntt_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 1864 init.readable writable ∧
      SWEntryPreSat mlkem1024NttEntryPre init writable :=
  checkSWEntryPreSat_sound_full mlkem1024NttEntryPre 1864 (by decide) rfl

/-! ============================================================================
    SECTION 3: Reusable Loop-Invariant, Range-Safety & BitVec Arithmetic Machinery
    ============================================================================ -/

private theorem sw_eval_forIter_preserves_unwritten (lt : List LinkEntry)
    (iterSlot s : Nat) (body : StoreWorldStmt)
    (hne : s ≠ iterSlot)
    (hstep : ∀ e w, (evalStoreWorldStmt lt body e w).1 s = e s) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt lt body e0 w0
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

private theorem evalSW_preserves_unwritten (lt : List LinkEntry) (s : Nat) (stmt : StoreWorldStmt)
    (h : swSlotNotWritten s stmt = true) :
    ∀ (e : SlotEnv) (w : World), (evalStoreWorldStmt lt stmt e w).1 s = e s := by
  induction stmt with
  | nop => intro e w; rfl
  | setConst dst imm =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | copy dst src =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | binOp op dst lhs rhs =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | load rc lw dst base idx =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | loadBE rc lw dst base idx =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt, updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | store _ _ _ _ _ => intro e w; rfl
  | storeBE _ _ _ _ _ => intro e w; rfl
  | call dst calleeIdx calleeHash args =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    cases lt[calleeIdx]? with
    | none => rfl
    | some _ => simp only [updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | callSW dst calleeIdx calleeHash args =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    cases lt[calleeIdx]? with
    | none => rfl
    | some _ => simp only [updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | ifNz cond t eBody ihT ihE =>
    intro e w
    simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    split
    · exact ihT h.1 e w
    · exact ihE h.2 e w
  | forLoop countSlot iterSlot body ihB =>
    intro e w
    simp only [swSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    rw [sw_eval_forIter_preserves_unwritten lt iterSlot s body (Ne.symm h.1) (ihB h.2)]
    simp only [updateSlot, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
  | pair s1 s2 ih1 ih2 =>
    intro e w
    simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    rw [ih2 h.2, ih1 h.1]

private theorem evalSW_pair_eq (a b : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a b) e w =
      evalStoreWorldStmt [] b (evalStoreWorldStmt [] a e w).1 (evalStoreWorldStmt [] a e w).2 := rfl

private theorem updateSlot_ne {e : SlotEnv} {k s : Nat} {v : BitVec 64} (hne : k ≠ s) :
    updateSlot e s v k = e k := by
  simp only [updateSlot, beq_iff_eq, hne, ↓reduceIte]

private theorem updateSlot_eq {e : SlotEnv} {s : Nat} {v : BitVec 64} :
    updateSlot e s v s = v := by
  simp only [updateSlot, beq_self_eq_true, ↓reduceIte]

private theorem inRangeSpanB_sub_offset (base off : BitVec 64) (cap w : Nat) (r : MemRange)
    (hcap : cap < 2 ^ 62) (hw : 0 < w) (hfit : off.toNat + w ≤ cap)
    (hin : inRangeSpanB base cap r = true) :
    inRangeSpanB (base + off) w r = true := by
  rcases r with ⟨rb, rl⟩
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hin ⊢
  rcases hin with ⟨h1, h2⟩
  have hrb : rb.toNat < 2 ^ 64 := rb.isLt
  have hrl : rl.toNat < 2 ^ 64 := rl.isLt
  have hba : base.toNat < 2 ^ 64 := base.isLt
  have hof : off.toNat < 2 ^ 64 := off.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 h2 ⊢
  have hcapMod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
  have hwMod : w % 2 ^ 64 = w := Nat.mod_eq_of_lt (by omega)
  rw [hcapMod] at h1 h2
  rw [hwMod]
  omega

private theorem inAnyRangeSpanB_sub_offset (base off : BitVec 64) (cap w : Nat)
    (ranges : List MemRange)
    (hcap : cap < 2 ^ 62) (hw : 0 < w) (hfit : off.toNat + w ≤ cap)
    (hin : inAnyRangeSpanB base cap ranges = true) :
    inAnyRangeSpanB (base + off) w ranges = true := by
  induction ranges with
  | nil => simp [inAnyRangeSpanB] at hin
  | cons r rs ih =>
    simp only [inAnyRangeSpanB, Bool.or_eq_true] at hin ⊢
    rcases hin with hr | hrs
    · exact Or.inl (inRangeSpanB_sub_offset base off cap w r hcap hw hfit hr)
    · exact Or.inr (ih hrs)

private theorem spanInRanges_sub_offset {base : BitVec 64} {cap : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62)
    (off : BitVec 64) (w : Nat) (hw : 0 < w) (hfit : off.toNat + w ≤ cap) :
    inAnyRangeSpanB (base + off) w ranges = true := by
  rcases hspan with ⟨_, hzero | hin⟩
  · have hto := congrArg BitVec.toNat hzero
    simp only [BitVec.toNat_ofNat] at hto
    have hmod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
    omega
  · have hto : (BitVec.ofNat 64 cap).toNat = cap := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hto] at hin
    exact inAnyRangeSpanB_sub_offset base off cap w ranges hcapLt hw hfit hin

private theorem spanInRanges_ptrPlus_sub_offset {base : BitVec 64} {cap : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62)
    (pOff : Nat) (off : BitVec 64) (w : Nat) (hw : 0 < w)
    (hfit : pOff + off.toNat + w ≤ cap) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + off) w ranges = true := by
  rw [BitVec.add_assoc]
  have hsum : (BitVec.ofNat 64 pOff + off).toNat = pOff + off.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hp : pOff % 2 ^ 64 = pOff := Nat.mod_eq_of_lt (by omega)
    rw [hp]
    exact Nat.mod_eq_of_lt (by omega)
  exact spanInRanges_sub_offset hspan hcap hcapLt (BitVec.ofNat 64 pOff + off) w hw (by omega)

private theorem bv64_and_mask_toNat_le (x : BitVec 64) (m : Nat) (hm : m < 2 ^ 64) :
    (x &&& BitVec.ofNat 64 m).toNat ≤ m := by
  rw [BitVec.toNat_and]
  have hm' : (BitVec.ofNat 64 m).toNat = m := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hm
  rw [hm']
  exact Nat.and_le_right

private theorem spanInRanges_masked_u16 {base : BitVec 64} {cap m : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62) (hm : m + 2 ≤ cap) (x : BitVec 64) :
    inAnyRangeSpanB (base + (x &&& BitVec.ofNat 64 m)) 2 ranges = true :=
  spanInRanges_sub_offset hspan hcap hcapLt _ 2 (by decide)
    (by have := bv64_and_mask_toNat_le x m (by omega); omega)

private theorem spanInRanges_ptrPlus_masked_u16 {base : BitVec 64} {cap pOff m : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62) (hm : pOff + m + 2 ≤ cap) (x : BitVec 64) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + (x &&& BitVec.ofNat 64 m)) 2 ranges = true :=
  spanInRanges_ptrPlus_sub_offset hspan hcap hcapLt pOff _ 2 (by decide)
    (by have := bv64_and_mask_toNat_le x m (by omega); omega)

private theorem swForIterSafe_of_inv
    (Inv : SlotEnv → Prop) (iterSlot : Nat) (body : StoreWorldStmt)
    (readable writable : List MemRange)
    (hiter : ∀ (v : BitVec 64) (e : SlotEnv), Inv e → Inv (updateSlot e iterSlot v))
    (hbody : ∀ (e : SlotEnv) (w : World), Inv e →
      SWStmtSafe [] readable writable body e w ∧ Inv (evalStoreWorldStmt [] body e w).1) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World), Inv e →
      SWForIterSafe
        (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 iterSlot (i + 1#64), w1))
        (fun _ e0 w0 => SWStmtSafe [] readable writable body e0 w0)
        base k e w := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro e w hinv
    rcases hbody e w hinv with ⟨hsafe, hinv1⟩
    refine ⟨hsafe, ?_⟩
    exact ih (base + 1) _ _ (hiter _ _ hinv1)

private theorem swForIterSafe_of_bounded_inv
    (limit : Nat) (Inv : Nat → SlotEnv → Prop) (iterSlot : Nat) (body : StoreWorldStmt)
    (readable writable : List MemRange)
    (hbody : ∀ (i : Nat) (e : SlotEnv) (w : World), i < limit → Inv i e →
      SWStmtSafe [] readable writable body e w ∧
      Inv (i + 1) (updateSlot (evalStoreWorldStmt [] body e w).1 iterSlot (BitVec.ofNat 64 i + 1#64))) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World), base + k ≤ limit → Inv base e →
      SWForIterSafe
        (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 iterSlot (i + 1#64), w1))
        (fun _ e0 w0 => SWStmtSafe [] readable writable body e0 w0)
        base k e w := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
    intro e w hlim hinv
    rcases hbody base e w (by omega) hinv with ⟨hsafe, hinv1⟩
    refine ⟨hsafe, ?_⟩
    exact ih (base + 1) _ _ (by omega) hinv1

private theorem swStmtSafe_pair {r w : List MemRange} {s1 s2 : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (h1 : SWStmtSafe [] r w s1 e st)
    (h2 : SWStmtSafe [] r w s2 (evalStoreWorldStmt [] s1 e st).1 (evalStoreWorldStmt [] s1 e st).2) :
    SWStmtSafe [] r w (.pair s1 s2) e st := ⟨h1, h2⟩

private theorem swStmtSafe_ifNz_nop {r w : List MemRange} {cond : Nat} {t : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (ht : SWStmtSafe [] r w t e st) :
    SWStmtSafe [] r w (.ifNz cond t .nop) e st := by
  change (if (e cond != 0#64) = true then SWStmtSafe [] r w t e st else True)
  split
  · exact ht
  · trivial

private theorem swStmtSafe_forLoop_of_inv
    (Inv : SlotEnv → Prop) (countSlot iterSlot : Nat) (body : StoreWorldStmt)
    (readable writable : List MemRange) (e : SlotEnv) (w : World)
    (hcnt : (e countSlot).toNat < 2 ^ 62)
    (hinv : Inv e)
    (hiter : ∀ (v : BitVec 64) (e0 : SlotEnv), Inv e0 → Inv (updateSlot e0 iterSlot v))
    (hbody : ∀ (e0 : SlotEnv) (w0 : World), Inv e0 →
      SWStmtSafe [] readable writable body e0 w0 ∧ Inv (evalStoreWorldStmt [] body e0 w0).1) :
    SWStmtSafe [] readable writable (.forLoop countSlot iterSlot body) e w :=
  ⟨hcnt,
   swForIterSafe_of_inv Inv iterSlot body readable writable hiter hbody
     0 (e countSlot).toNat (updateSlot e iterSlot 0#64) w (hiter 0#64 e hinv)⟩

/-! ============================================================================
    SECTION 4: Loop-Invariant Safety Proof (`SWProgSafe mlkem1024NttProg []`)
               & Full 7,171-Byte Hardware Refinement (`mlkem1024Ntt_sw_pcc_sound`)
    ============================================================================ -/

/-- Exact read-only slot invariant preserved across ALL 9 loops of `mlkem1024_ntt.nssa`. -/
private structure KemInv (ctx io : BitVec 64) (e : SlotEnv) : Prop where
  s0  : e 0 = ctx
  s1  : e 1 = io
  s4  : e 4 = 0#64
  s5  : e 5 = 1#64
  s6  : e 6 = 2#64
  s7  : e 7 = 3#64
  s8  : e 8 = 4#64
  s9  : e 9 = 5#64
  s10 : e 10 = 6#64
  s11 : e 11 = 7#64
  s12 : e 12 = 16#64
  s13 : e 13 = 17#64
  s14 : e 14 = 32#64
  s15 : e 15 = 127#64
  s16 : e 16 = 128#64
  s18 : e 18 = 256#64
  s21 : e 21 = 0xffff#64
  s22 : e 22 = 511#64
  s23 : e 23 = 255#64
  s24 : e 24 = 3329#64
  s25 : e 25 = 3303#64
  s26 : e 26 = 1290167#64
  s27 : e 27 = 3327#64
  s28 : e 28 = ctx + 256#64
  s29 : e 29 = io + 512#64
  s30 : e 30 = io + 1024#64

private def kemInvSlots : List Nat :=
  [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

private theorem kemInv_update_fresh {ctx io : BitVec 64} {e : SlotEnv} {s : Nat}
    {v : BitVec 64} (hinv : KemInv ctx io e) (hnot : kemInvSlots.contains s = false) :
    KemInv ctx io (updateSlot e s v) := by
  have hne : ∀ k ∈ kemInvSlots, k ≠ s := by
    intro k hk heq
    subst heq
    have hmem : kemInvSlots.contains k = true := List.contains_iff_mem.mpr hk
    rw [hnot] at hmem; cases hmem
  exact {
    s0  := (updateSlot_ne (hne 0 (by decide))).trans hinv.s0
    s1  := (updateSlot_ne (hne 1 (by decide))).trans hinv.s1
    s4  := (updateSlot_ne (hne 4 (by decide))).trans hinv.s4
    s5  := (updateSlot_ne (hne 5 (by decide))).trans hinv.s5
    s6  := (updateSlot_ne (hne 6 (by decide))).trans hinv.s6
    s7  := (updateSlot_ne (hne 7 (by decide))).trans hinv.s7
    s8  := (updateSlot_ne (hne 8 (by decide))).trans hinv.s8
    s9  := (updateSlot_ne (hne 9 (by decide))).trans hinv.s9
    s10 := (updateSlot_ne (hne 10 (by decide))).trans hinv.s10
    s11 := (updateSlot_ne (hne 11 (by decide))).trans hinv.s11
    s12 := (updateSlot_ne (hne 12 (by decide))).trans hinv.s12
    s13 := (updateSlot_ne (hne 13 (by decide))).trans hinv.s13
    s14 := (updateSlot_ne (hne 14 (by decide))).trans hinv.s14
    s15 := (updateSlot_ne (hne 15 (by decide))).trans hinv.s15
    s16 := (updateSlot_ne (hne 16 (by decide))).trans hinv.s16
    s18 := (updateSlot_ne (hne 18 (by decide))).trans hinv.s18
    s21 := (updateSlot_ne (hne 21 (by decide))).trans hinv.s21
    s22 := (updateSlot_ne (hne 22 (by decide))).trans hinv.s22
    s23 := (updateSlot_ne (hne 23 (by decide))).trans hinv.s23
    s24 := (updateSlot_ne (hne 24 (by decide))).trans hinv.s24
    s25 := (updateSlot_ne (hne 25 (by decide))).trans hinv.s25
    s26 := (updateSlot_ne (hne 26 (by decide))).trans hinv.s26
    s27 := (updateSlot_ne (hne 27 (by decide))).trans hinv.s27
    s28 := (updateSlot_ne (hne 28 (by decide))).trans hinv.s28
    s29 := (updateSlot_ne (hne 29 (by decide))).trans hinv.s29
    s30 := (updateSlot_ne (hne 30 (by decide))).trans hinv.s30
  }

private theorem kemInv_preserved {ctx io : BitVec 64} (stmt : StoreWorldStmt)
    (hall : kemInvSlots.all (fun s => swSlotNotWritten s stmt) = true) :
    ∀ (e : SlotEnv) (w : World), KemInv ctx io e →
      KemInv ctx io (evalStoreWorldStmt [] stmt e w).1 := by
  intro e w hinv
  have hnw : ∀ k ∈ kemInvSlots, swSlotNotWritten k stmt = true := by
    intro k hk; exact (List.all_eq_true.mp hall) k hk
  exact {
    s0  := (evalSW_preserves_unwritten [] 0 stmt (hnw 0 (by decide)) e w).trans hinv.s0
    s1  := (evalSW_preserves_unwritten [] 1 stmt (hnw 1 (by decide)) e w).trans hinv.s1
    s4  := (evalSW_preserves_unwritten [] 4 stmt (hnw 4 (by decide)) e w).trans hinv.s4
    s5  := (evalSW_preserves_unwritten [] 5 stmt (hnw 5 (by decide)) e w).trans hinv.s5
    s6  := (evalSW_preserves_unwritten [] 6 stmt (hnw 6 (by decide)) e w).trans hinv.s6
    s7  := (evalSW_preserves_unwritten [] 7 stmt (hnw 7 (by decide)) e w).trans hinv.s7
    s8  := (evalSW_preserves_unwritten [] 8 stmt (hnw 8 (by decide)) e w).trans hinv.s8
    s9  := (evalSW_preserves_unwritten [] 9 stmt (hnw 9 (by decide)) e w).trans hinv.s9
    s10 := (evalSW_preserves_unwritten [] 10 stmt (hnw 10 (by decide)) e w).trans hinv.s10
    s11 := (evalSW_preserves_unwritten [] 11 stmt (hnw 11 (by decide)) e w).trans hinv.s11
    s12 := (evalSW_preserves_unwritten [] 12 stmt (hnw 12 (by decide)) e w).trans hinv.s12
    s13 := (evalSW_preserves_unwritten [] 13 stmt (hnw 13 (by decide)) e w).trans hinv.s13
    s14 := (evalSW_preserves_unwritten [] 14 stmt (hnw 14 (by decide)) e w).trans hinv.s14
    s15 := (evalSW_preserves_unwritten [] 15 stmt (hnw 15 (by decide)) e w).trans hinv.s15
    s16 := (evalSW_preserves_unwritten [] 16 stmt (hnw 16 (by decide)) e w).trans hinv.s16
    s18 := (evalSW_preserves_unwritten [] 18 stmt (hnw 18 (by decide)) e w).trans hinv.s18
    s21 := (evalSW_preserves_unwritten [] 21 stmt (hnw 21 (by decide)) e w).trans hinv.s21
    s22 := (evalSW_preserves_unwritten [] 22 stmt (hnw 22 (by decide)) e w).trans hinv.s22
    s23 := (evalSW_preserves_unwritten [] 23 stmt (hnw 23 (by decide)) e w).trans hinv.s23
    s24 := (evalSW_preserves_unwritten [] 24 stmt (hnw 24 (by decide)) e w).trans hinv.s24
    s25 := (evalSW_preserves_unwritten [] 25 stmt (hnw 25 (by decide)) e w).trans hinv.s25
    s26 := (evalSW_preserves_unwritten [] 26 stmt (hnw 26 (by decide)) e w).trans hinv.s26
    s27 := (evalSW_preserves_unwritten [] 27 stmt (hnw 27 (by decide)) e w).trans hinv.s27
    s28 := (evalSW_preserves_unwritten [] 28 stmt (hnw 28 (by decide)) e w).trans hinv.s28
    s29 := (evalSW_preserves_unwritten [] 29 stmt (hnw 29 (by decide)) e w).trans hinv.s29
    s30 := (evalSW_preserves_unwritten [] 30 stmt (hnw 30 (by decide)) e w).trans hinv.s30
  }

/-- Helper: pure arithmetic/register statement (zero loads, stores, calls, loops, branches)
is trivially `SWStmtSafe`. -/
private def isPureArithStmt : StoreWorldStmt → Bool
  | .nop => true
  | .setConst _ _ => true
  | .copy _ _ => true
  | .binOp _ _ _ _ => true
  | .load _ _ _ _ _ => false
  | .loadBE _ _ _ _ _ => false
  | .store _ _ _ _ _ => false
  | .storeBE _ _ _ _ _ => false
  | .call _ _ _ _ => false
  | .callSW _ _ _ _ => false
  | .ifNz _ _ _ => false
  | .forLoop _ _ _ => false
  | .pair s1 s2 => isPureArithStmt s1 && isPureArithStmt s2

private theorem swStmtSafe_of_pureArith (r w : List MemRange) (stmt : StoreWorldStmt)
    (hp : isPureArithStmt stmt = true) :
    ∀ (e : SlotEnv) (st : World), SWStmtSafe [] r w stmt e st := by
  induction stmt with
  | nop => intro _ _; trivial
  | setConst _ _ => intro _ _; trivial
  | copy _ _ => intro _ _; trivial
  | binOp _ _ _ _ => intro _ _; trivial
  | load _ _ _ _ _ => cases hp
  | loadBE _ _ _ _ _ => cases hp
  | store _ _ _ _ _ => cases hp
  | storeBE _ _ _ _ _ => cases hp
  | call _ _ _ _ => cases hp
  | callSW _ _ _ _ => cases hp
  | ifNz _ _ _ => cases hp
  | forLoop _ _ _ => cases hp
  | pair s1 s2 ih1 ih2 =>
    intro e st
    simp only [isPureArithStmt, Bool.and_eq_true] at hp
    exact ⟨ih1 hp.1 e st, ih2 hp.2 _ _⟩

private theorem kemPowLoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemPowLoopBody e st := by
  simp only [kemPowLoopBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ?_⟩, trivial, trivial⟩,
          ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩
  rw [hinv.s0, hinv.s23]
  have hle := bv64_and_mask_toNat_le (e 40 <<< ((e 5).toNat % 64)) 255 (by decide)
  exact spanInRanges_sub_offset hctxW (by decide) (by decide) _ 2 (by decide) (by omega)

private theorem kemZetaLoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemZetaLoopBody e st := by
  unfold kemZetaLoopBody
  simp only [SWStmtSafe]
  have hL : SWStmtSafe [] r w kemZetaBitRevLeft e st :=
    swStmtSafe_of_pureArith r w kemZetaBitRevLeft (by decide) e st
  have hinv1 : KemInv ctx io (evalStoreWorldStmt [] kemZetaBitRevLeft e st).1 :=
    kemInv_preserved kemZetaBitRevLeft (by decide) e st hinv
  refine ⟨hL, ?_, ?_⟩
  · exact swStmtSafe_of_pureArith r w kemZetaBitRevRightTop (by decide) _ _
  · have hinv2 : KemInv ctx io
        (evalStoreWorldStmt [] kemZetaBitRevRightTop
          (evalStoreWorldStmt [] kemZetaBitRevLeft e st).1
          (evalStoreWorldStmt [] kemZetaBitRevLeft e st).2).1 :=
      kemInv_preserved kemZetaBitRevRightTop (by decide) _ _ hinv1
    generalize hp2 : evalStoreWorldStmt [] kemZetaBitRevRightTop
        (evalStoreWorldStmt [] kemZetaBitRevLeft e st).1
        (evalStoreWorldStmt [] kemZetaBitRevLeft e st).2 = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2
    dsimp only at hinv2
    simp only [kemZetaBitRevRightBot, kemZetaSB1, kemZetaSB2, SWStmtSafe, evalStoreWorldStmt,
      evalScalarBinOp, updateSlot, LoadWidth.byteWidth, StoreWidth.byteWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ⟨⟨trivial, ?_⟩, trivial⟩, trivial, trivial, ?_⟩
    · rw [hinv2.s0, hinv2.s23]
      exact spanInRanges_masked_u16 hctxR (by decide) (by decide) (by decide) _
    · rw [hinv2.s28, hinv2.s23]
      exact spanInRanges_ptrPlus_masked_u16 hctxW (by decide) (by decide) (by decide) _

private theorem kemIfTable_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemIfTable e st := by
  unfold kemIfTable kemTableBody
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (by trivial)
  apply swStmtSafe_pair
  · apply swStmtSafe_forLoop_of_inv (KemInv ctx io) 16 40 kemPowLoopBody r w
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16]
      decide
    · exact kemInv_update_fresh hinv (by decide)
    · intro v e0 hi; exact kemInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨kemPowLoopBody_safe hctxW e0 w0 hi,
             kemInv_preserved kemPowLoopBody (by decide) e0 w0 hi⟩
  · have hinv1 : KemInv ctx io
        (evalStoreWorldStmt [] (.forLoop 16 40 kemPowLoopBody)
          (evalStoreWorldStmt [] (.copy 39 5) e st).1
          (evalStoreWorldStmt [] (.copy 39 5) e st).2).1 :=
      kemInv_preserved (.forLoop 16 40 kemPowLoopBody) (by decide) _ _
        (kemInv_update_fresh hinv (by decide))
    apply swStmtSafe_forLoop_of_inv (KemInv ctx io) 16 50 kemZetaLoopBody r w
    · rw [hinv1.s16]; decide
    · exact hinv1
    · intro v e0 hi; exact kemInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨kemZetaLoopBody_safe hctxR hctxW e0 w0 hi,
             kemInv_preserved kemZetaLoopBody (by decide) e0 w0 hi⟩

private theorem kemOp1InnerBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemOp1InnerBody e st := by
  have hmaskR : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB (io + x) 2 r = true := fun x hx =>
    spanInRanges_sub_offset hioR (by decide) (by decide) x 2 (by decide) (by omega)
  have hmaskW : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB (io + x) 2 w = true := fun x hx =>
    spanInRanges_sub_offset hioW (by decide) (by decide) x 2 (by decide) (by omega)
  unfold kemOp1InnerBody
  simp only [SWStmtSafe]
  have hIdxSafe : SWStmtSafe [] r w kemOp1InnerIdx e st :=
    swStmtSafe_of_pureArith r w kemOp1InnerIdx (by decide) e st
  have hinv1 : KemInv ctx io (evalStoreWorldStmt [] kemOp1InnerIdx e st).1 :=
    kemInv_preserved kemOp1InnerIdx (by decide) e st hinv
  have h95_1 : ((evalStoreWorldStmt [] kemOp1InnerIdx e st).1 95).toNat ≤ 511 := by
    simp only [kemOp1InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s22]
    exact bv64_and_mask_toNat_le _ 511 (by decide)
  have h97_1 : ((evalStoreWorldStmt [] kemOp1InnerIdx e st).1 97).toNat ≤ 511 := by
    simp only [kemOp1InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s22]
    exact bv64_and_mask_toNat_le _ 511 (by decide)
  refine ⟨⟨hIdxSafe, ?_⟩, ?_⟩
  · generalize hp1 : evalStoreWorldStmt [] kemOp1InnerIdx e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1 h95_1 h97_1
    dsimp only at hinv1 h95_1 h97_1
    simp only [kemOp1InnerLoadMul, SWStmtSafe, evalStoreWorldStmt, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
    · rw [hinv1.s1]; exact hmaskR _ h95_1
    · rw [hinv1.s1]; exact hmaskR _ h97_1
  · have hinv2 : KemInv ctx io
        (evalStoreWorldStmt [] (.pair kemOp1InnerIdx kemOp1InnerLoadMul) e st).1 :=
      kemInv_preserved (.pair kemOp1InnerIdx kemOp1InnerLoadMul) (by decide) e st hinv
    have h95_2 : ((evalStoreWorldStmt [] (.pair kemOp1InnerIdx kemOp1InnerLoadMul) e st).1 95).toNat ≤ 511 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 95 kemOp1InnerLoadMul (by decide)]; exact h95_1
    have h97_2 : ((evalStoreWorldStmt [] (.pair kemOp1InnerIdx kemOp1InnerLoadMul) e st).1 97).toNat ≤ 511 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 97 kemOp1InnerLoadMul (by decide)]; exact h97_1
    generalize hp2 : evalStoreWorldStmt [] (.pair kemOp1InnerIdx kemOp1InnerLoadMul) e st = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2 h95_2 h97_2
    dsimp only at hinv2 h95_2 h97_2
    refine ⟨swStmtSafe_of_pureArith r w kemOp1InnerArithA (by decide) e2 w2, ?_⟩
    have hinv3 : KemInv ctx io (evalStoreWorldStmt [] kemOp1InnerArithA e2 w2).1 :=
      kemInv_preserved kemOp1InnerArithA (by decide) e2 w2 hinv2
    have h95_3 : ((evalStoreWorldStmt [] kemOp1InnerArithA e2 w2).1 95).toNat ≤ 511 := by
      rw [evalSW_preserves_unwritten [] 95 kemOp1InnerArithA (by decide)]; exact h95_2
    have h97_3 : ((evalStoreWorldStmt [] kemOp1InnerArithA e2 w2).1 97).toNat ≤ 511 := by
      rw [evalSW_preserves_unwritten [] 97 kemOp1InnerArithA (by decide)]; exact h97_2
    generalize hp3 : evalStoreWorldStmt [] kemOp1InnerArithA e2 w2 = p3
    rcases p3 with ⟨e3, w3⟩
    rw [hp3] at hinv3 h95_3 h97_3
    dsimp only at hinv3 h95_3 h97_3
    simp only [kemOp1InnerArithB, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv3.s1]; exact hmaskW _ h95_3
    · rw [hinv3.s1]; exact hmaskW _ h97_3

private theorem kemOp1BlkBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) (hlen : (e 82).toNat ≤ 128) :
    SWStmtSafe [] r w kemOp1BlkBody e st := by
  unfold kemOp1BlkBody
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  have h89 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 87 86 84) (.pair (.binOp .shl 88 81 5) (.binOp .band 89 88 23))) e st).1 89).toNat ≤ 255 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s23]
    exact bv64_and_mask_toNat_le _ 255 (by decide)
  have hinv1 : KemInv ctx io
      (evalStoreWorldStmt []
        (.pair (.binOp .mul 87 86 84) (.pair (.binOp .shl 88 81 5) (.binOp .band 89 88 23))) e st).1 :=
    kemInv_preserved _ (by decide) e st hinv
  have hlen1 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 87 86 84) (.pair (.binOp .shl 88 81 5) (.binOp .band 89 88 23))) e st).1 82).toNat ≤ 128 := by
    rw [evalSW_preserves_unwritten [] 82 _ (by decide)]; exact hlen
  generalize hp1 : evalStoreWorldStmt []
      (.pair (.binOp .mul 87 86 84) (.pair (.binOp .shl 88 81 5) (.binOp .band 89 88 23))) e st = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at h89 hinv1 hlen1
  dsimp only at h89 hinv1 hlen1
  apply swStmtSafe_pair
  · refine ⟨rfl, ?_⟩
    simp only [LoadWidth.byteWidth, hinv1.s28]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 256 _ 2 (by decide) (by omega)
  · apply swStmtSafe_pair (by trivial)
    apply swStmtSafe_forLoop_of_inv (KemInv ctx io) 82 91 kemOp1InnerBody r w
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      omega
    · apply kemInv_update_fresh _ (by decide)
      exact kemInv_update_fresh hinv1 (by decide)
    · intro v e0 hi; exact kemInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨kemOp1InnerBody_safe hioR hioW e0 w0 hi,
             kemInv_preserved kemOp1InnerBody (by decide) e0 w0 hi⟩

private theorem bv64_shl1_lt_pow62 (k : Nat) (hk : k < 7) :
    (1#64 <<< ((BitVec.ofNat 64 k).toNat % 64)).toNat < 2 ^ 62 := by
  have hkMod : (BitVec.ofNat 64 k).toNat % 64 = k := by
    simp only [BitVec.toNat_ofNat]
    have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hkMod, BitVec.toNat_shiftLeft]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
  have hpow : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]
  omega

private theorem kemIfOp1_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemIfOp1 e st := by
  unfold kemIfOp1 kemOp1Body
  simp only [SWStmtSafe]
  split
  · refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, trivial⟩
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s11]
      decide
    · let Inv1 : Nat → SlotEnv → Prop :=
        fun stg e0 => KemInv ctx io e0 ∧ e0 83 = BitVec.ofNat 64 stg ∧ (e0 82).toNat ≤ 128
      have hinit : Inv1 0 (updateSlot (evalStoreWorldStmt [] (.pair (.copy 81 5) (.copy 82 16)) e st).1 83 0#64) := by
        refine ⟨?_, rfl, ?_⟩
        · apply kemInv_update_fresh _ (by decide)
          apply kemInv_update_fresh _ (by decide)
          exact kemInv_update_fresh hinv (by decide)
        · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16]
          decide
      have hcnt : ((evalStoreWorldStmt [] (.pair (.copy 81 5) (.copy 82 16)) e st).1 11).toNat = 7 := by
        simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s11]
        rfl
      rw [hcnt]
      apply swForIterSafe_of_bounded_inv 7 Inv1 83 kemOp1StageBody r w _ 0 7 _ _ (by decide) hinit
      intro stg e0 w0 hstg ⟨hi0, h83, h82⟩
      have hbodySafe : SWStmtSafe [] r w kemOp1StageBody e0 w0 := by
        unfold kemOp1StageBody
        simp only [SWStmtSafe]
        refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, trivial⟩
        · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
            Bool.false_eq_true, ↓reduceIte, hi0.s5, h83]
          exact bv64_shl1_lt_pow62 stg hstg
        · let InvBlk : SlotEnv → Prop := fun eb => KemInv ctx io eb ∧ (eb 82).toNat ≤ 128
          apply swForIterSafe_of_inv InvBlk 86 kemOp1BlkBody r w
          · intro v eb ⟨hib, hlb⟩
            exact ⟨kemInv_update_fresh hib (by decide), by rw [updateSlot_ne (by decide)]; exact hlb⟩
          · intro eb wb ⟨hib, hlb⟩
            refine ⟨kemOp1BlkBody_safe hctxR hioR hioW eb wb hib hlb,
                    kemInv_preserved kemOp1BlkBody (by decide) eb wb hib, ?_⟩
            rw [evalSW_preserves_unwritten [] 82 kemOp1BlkBody (by decide)]; exact hlb
          · refine ⟨?_, ?_⟩
            · apply kemInv_update_fresh _ (by decide)
              exact kemInv_preserved _ (by decide) e0 w0 hi0
            · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
              exact h82
      refine ⟨hbodySafe, ?_, ?_, ?_⟩
      · apply kemInv_update_fresh _ (by decide)
        exact kemInv_preserved kemOp1StageBody (by decide) e0 w0 hi0
      · rw [updateSlot_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [updateSlot_ne (by decide)]
        unfold kemOp1StageBody
        rw [evalSW_pair_eq, evalSW_pair_eq]
        let pA := evalStoreWorldStmt [] (.pair (.binOp .shl 84 82 5) (.binOp .shl 85 5 83)) e0 w0
        let pB := evalStoreWorldStmt [] (.forLoop 85 86 kemOp1BlkBody) pA.1 pA.2
        have hpres82 : pB.1 82 = e0 82 :=
          (evalSW_preserves_unwritten [] 82 (.forLoop 85 86 kemOp1BlkBody) (by decide) pA.1 pA.2).trans
            (evalSW_preserves_unwritten [] 82 (.pair (.binOp .shl 84 82 5) (.binOp .shl 85 5 83)) (by decide) e0 w0)
        have hpres5 : pB.1 5 = 1#64 :=
          (evalSW_preserves_unwritten [] 5 (.forLoop 85 86 kemOp1BlkBody) (by decide) pA.1 pA.2).trans
            ((evalSW_preserves_unwritten [] 5 (.pair (.binOp .shl 84 82 5) (.binOp .shl 85 5 83)) (by decide) e0 w0).trans hi0.s5)
        change ((evalStoreWorldStmt [] (.binOp .shr 82 82 5) pB.1 pB.2).1 82).toNat ≤ 128
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
          hpres82, hpres5]
        rw [BitVec.toNat_ushiftRight]
        change (e0 82).toNat >>> 1 ≤ 128
        omega
  · trivial

private theorem kemOp2InnerBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemOp2InnerBody e st := by
  have hmaskR : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB (io + x) 2 r = true := fun x hx =>
    spanInRanges_sub_offset hioR (by decide) (by decide) x 2 (by decide) (by omega)
  have hmaskW : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB (io + x) 2 w = true := fun x hx =>
    spanInRanges_sub_offset hioW (by decide) (by decide) x 2 (by decide) (by omega)
  unfold kemOp2InnerBody
  simp only [SWStmtSafe]
  have hIdxSafe : SWStmtSafe [] r w kemOp2InnerIdx e st :=
    swStmtSafe_of_pureArith r w kemOp2InnerIdx (by decide) e st
  have hinv1 : KemInv ctx io (evalStoreWorldStmt [] kemOp2InnerIdx e st).1 :=
    kemInv_preserved kemOp2InnerIdx (by decide) e st hinv
  have h132_1 : ((evalStoreWorldStmt [] kemOp2InnerIdx e st).1 132).toNat ≤ 511 := by
    simp only [kemOp2InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s22]
    exact bv64_and_mask_toNat_le _ 511 (by decide)
  have h134_1 : ((evalStoreWorldStmt [] kemOp2InnerIdx e st).1 134).toNat ≤ 511 := by
    simp only [kemOp2InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s22]
    exact bv64_and_mask_toNat_le _ 511 (by decide)
  refine ⟨⟨hIdxSafe, ?_⟩, ?_⟩
  · generalize hp1 : evalStoreWorldStmt [] kemOp2InnerIdx e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1 h132_1 h134_1
    dsimp only at hinv1 h132_1 h134_1
    simp only [kemOp2InnerLoadSum, SWStmtSafe, evalStoreWorldStmt, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
    · rw [hinv1.s1]; exact hmaskR _ h132_1
    · rw [hinv1.s1]; exact hmaskR _ h134_1
  · have hinv2 : KemInv ctx io
        (evalStoreWorldStmt [] (.pair kemOp2InnerIdx kemOp2InnerLoadSum) e st).1 :=
      kemInv_preserved (.pair kemOp2InnerIdx kemOp2InnerLoadSum) (by decide) e st hinv
    have h132_2 : ((evalStoreWorldStmt [] (.pair kemOp2InnerIdx kemOp2InnerLoadSum) e st).1 132).toNat ≤ 511 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 132 kemOp2InnerLoadSum (by decide)]; exact h132_1
    have h134_2 : ((evalStoreWorldStmt [] (.pair kemOp2InnerIdx kemOp2InnerLoadSum) e st).1 134).toNat ≤ 511 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 134 kemOp2InnerLoadSum (by decide)]; exact h134_1
    generalize hp2 : evalStoreWorldStmt [] (.pair kemOp2InnerIdx kemOp2InnerLoadSum) e st = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2 h132_2 h134_2
    dsimp only at hinv2 h132_2 h134_2
    refine ⟨swStmtSafe_of_pureArith r w kemOp2InnerDiffMul (by decide) e2 w2, ?_⟩
    have hinv3 : KemInv ctx io (evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2).1 :=
      kemInv_preserved kemOp2InnerDiffMul (by decide) e2 w2 hinv2
    have h132_3 : ((evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2).1 132).toNat ≤ 511 := by
      rw [evalSW_preserves_unwritten [] 132 kemOp2InnerDiffMul (by decide)]; exact h132_2
    have h134_3 : ((evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2).1 134).toNat ≤ 511 := by
      rw [evalSW_preserves_unwritten [] 134 kemOp2InnerDiffMul (by decide)]; exact h134_2
    generalize hp3 : evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2 = p3
    rcases p3 with ⟨e3, w3⟩
    rw [hp3] at hinv3 h132_3 h134_3
    dsimp only at hinv3 h132_3 h134_3
    simp only [kemOp2InnerRedStores, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv3.s1]; exact hmaskW _ h132_3
    · rw [hinv3.s1]; exact hmaskW _ h134_3

private theorem kemOp2BlkBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) (hlen : (e 118).toNat ≤ 128) :
    SWStmtSafe [] r w kemOp2BlkBody e st := by
  unfold kemOp2BlkBody
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  have h126 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 124 123 120) (.pair (.binOp .shl 125 117 5) (.binOp .band 126 125 23))) e st).1 126).toNat ≤ 255 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s23]
    exact bv64_and_mask_toNat_le _ 255 (by decide)
  have hinv1 : KemInv ctx io
      (evalStoreWorldStmt []
        (.pair (.binOp .mul 124 123 120) (.pair (.binOp .shl 125 117 5) (.binOp .band 126 125 23))) e st).1 :=
    kemInv_preserved _ (by decide) e st hinv
  have hlen1 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 124 123 120) (.pair (.binOp .shl 125 117 5) (.binOp .band 126 125 23))) e st).1 118).toNat ≤ 128 := by
    rw [evalSW_preserves_unwritten [] 118 _ (by decide)]; exact hlen
  generalize hp1 : evalStoreWorldStmt []
      (.pair (.binOp .mul 124 123 120) (.pair (.binOp .shl 125 117 5) (.binOp .band 126 125 23))) e st = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at h126 hinv1 hlen1
  dsimp only at h126 hinv1 hlen1
  apply swStmtSafe_pair
  · refine ⟨rfl, ?_⟩
    simp only [LoadWidth.byteWidth, hinv1.s28]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 256 _ 2 (by decide) (by omega)
  · apply swStmtSafe_pair (by trivial)
    apply swStmtSafe_forLoop_of_inv (KemInv ctx io) 118 128 kemOp2InnerBody r w
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      omega
    · apply kemInv_update_fresh _ (by decide)
      exact kemInv_update_fresh hinv1 (by decide)
    · intro v e0 hi; exact kemInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨kemOp2InnerBody_safe hioR hioW e0 w0 hi,
             kemInv_preserved kemOp2InnerBody (by decide) e0 w0 hi⟩

private theorem kemOp2ScaleBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemOp2ScaleBody e st := by
  simp only [kemOp2ScaleBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨⟨trivial, trivial, trivial, ?_⟩, trivial, trivial, trivial⟩,
          ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, ?_⟩
  · rw [hinv.s1, hinv.s22]
    exact spanInRanges_masked_u16 hioR (by decide) (by decide) (by decide) _
  · rw [hinv.s1, hinv.s22]
    exact spanInRanges_masked_u16 hioW (by decide) (by decide) (by decide) _

private theorem bv64_sub6_shl1_lt_pow62 (stg : Nat) (hstg : stg < 7) :
    (1#64 <<< ((6#64 - BitVec.ofNat 64 stg).toNat % 64)).toNat < 2 ^ 62 := by
  have hsub : 6#64 - BitVec.ofNat 64 stg = BitVec.ofNat 64 (6 - stg) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hs : stg % 2 ^ 64 = stg := Nat.mod_eq_of_lt (by omega)
    have h6s : (6 - stg) % 2 ^ 64 = 6 - stg := Nat.mod_eq_of_lt (by omega)
    rw [hs, h6s]
    omega
  rw [hsub]
  exact bv64_shl1_lt_pow62 (6 - stg) (by omega)

private theorem kemIfOp2_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemIfOp2 e st := by
  unfold kemIfOp2 kemOp2Body
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  apply swStmtSafe_pair
  · refine ⟨?_, ?_⟩
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s11]
      decide
    · let Inv2 : Nat → SlotEnv → Prop :=
        fun stg e0 => KemInv ctx io e0 ∧ e0 119 = BitVec.ofNat 64 stg ∧ (e0 118).toNat = 2 * 2 ^ stg
      have hinit : Inv2 0 (updateSlot (evalStoreWorldStmt [] (.pair (.copy 117 15) (.copy 118 6)) e st).1 119 0#64) := by
        refine ⟨?_, rfl, ?_⟩
        · apply kemInv_update_fresh _ (by decide)
          apply kemInv_update_fresh _ (by decide)
          exact kemInv_update_fresh hinv (by decide)
        · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6]
          rfl
      have hcnt : ((evalStoreWorldStmt [] (.pair (.copy 117 15) (.copy 118 6)) e st).1 11).toNat = 7 := by
        simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s11]
        rfl
      rw [hcnt]
      apply swForIterSafe_of_bounded_inv 7 Inv2 119 kemOp2StageBody r w _ 0 7 _ _ (by decide) hinit
      intro stg e0 w0 hstg ⟨hi0, h119, h118⟩
      have hpowLe : 2 * 2 ^ stg ≤ 128 := by
        have hp : 2 ^ stg ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hbodySafe : SWStmtSafe [] r w kemOp2StageBody e0 w0 := by
        unfold kemOp2StageBody
        apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e0 w0)
        apply swStmtSafe_pair (by trivial)
        apply swStmtSafe_pair
        · refine ⟨?_, ?_⟩
          · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
              Bool.false_eq_true, ↓reduceIte, hi0.s5, hi0.s10, h119]
            exact bv64_sub6_shl1_lt_pow62 stg hstg
          · let InvBlk : SlotEnv → Prop := fun eb => KemInv ctx io eb ∧ (eb 118).toNat ≤ 128
            apply swForIterSafe_of_inv InvBlk 123 kemOp2BlkBody r w
            · intro v eb ⟨hib, hlb⟩
              exact ⟨kemInv_update_fresh hib (by decide), by rw [updateSlot_ne (by decide)]; exact hlb⟩
            · intro eb wb ⟨hib, hlb⟩
              refine ⟨kemOp2BlkBody_safe hctxR hioR hioW eb wb hib hlb,
                      kemInv_preserved kemOp2BlkBody (by decide) eb wb hib, ?_⟩
              rw [evalSW_preserves_unwritten [] 118 kemOp2BlkBody (by decide)]; exact hlb
            · refine ⟨?_, ?_⟩
              · apply kemInv_update_fresh _ (by decide)
                exact kemInv_preserved (.binOp .shl 122 5 121) (by decide) _ _
                  (kemInv_preserved (.pair (.binOp .shl 120 118 5) (.binOp .sub 121 10 119)) (by decide) e0 w0 hi0)
              · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                omega
        · trivial
      refine ⟨hbodySafe, ?_, ?_, ?_⟩
      · apply kemInv_update_fresh _ (by decide)
        exact kemInv_preserved kemOp2StageBody (by decide) e0 w0 hi0
      · rw [updateSlot_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [updateSlot_ne (by decide)]
        unfold kemOp2StageBody
        rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
        let pA := evalStoreWorldStmt [] (.pair (.binOp .shl 120 118 5) (.binOp .sub 121 10 119)) e0 w0
        let pB := evalStoreWorldStmt [] (.binOp .shl 122 5 121) pA.1 pA.2
        let pC := evalStoreWorldStmt [] (.forLoop 122 123 kemOp2BlkBody) pB.1 pB.2
        have hpres118 : pC.1 118 = e0 118 :=
          (evalSW_preserves_unwritten [] 118 (.forLoop 122 123 kemOp2BlkBody) (by decide) pB.1 pB.2).trans
            ((evalSW_preserves_unwritten [] 118 (.binOp .shl 122 5 121) (by decide) pA.1 pA.2).trans
              (evalSW_preserves_unwritten [] 118 (.pair (.binOp .shl 120 118 5) (.binOp .sub 121 10 119)) (by decide) e0 w0))
        have hpres5 : pC.1 5 = 1#64 :=
          (evalSW_preserves_unwritten [] 5 (.forLoop 122 123 kemOp2BlkBody) (by decide) pB.1 pB.2).trans
            ((evalSW_preserves_unwritten [] 5 (.binOp .shl 122 5 121) (by decide) pA.1 pA.2).trans
              ((evalSW_preserves_unwritten [] 5 (.pair (.binOp .shl 120 118 5) (.binOp .sub 121 10 119)) (by decide) e0 w0).trans hi0.s5))
        change ((evalStoreWorldStmt [] (.binOp .shl 118 118 5) pC.1 pC.2).1 118).toNat =
          2 * 2 ^ (stg + 1)
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
          hpres118, hpres5]
        rw [BitVec.toNat_shiftLeft, h118]
        change (2 * 2 ^ stg <<< 1) % 2 ^ 64 = 2 * 2 ^ (stg + 1)
        rw [Nat.shiftLeft_eq, Nat.pow_succ]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  · apply swStmtSafe_pair _ (by trivial)
    apply swStmtSafe_forLoop_of_inv (KemInv ctx io) 18 154 kemOp2ScaleBody r w
    · have h18 : (evalStoreWorldStmt [] (.forLoop 11 119 kemOp2StageBody)
          (evalStoreWorldStmt [] (.pair (.copy 117 15) (.copy 118 6)) e st).1
          (evalStoreWorldStmt [] (.pair (.copy 117 15) (.copy 118 6)) e st).2).1 18 = 256#64 :=
        (evalSW_preserves_unwritten [] 18 (.forLoop 11 119 kemOp2StageBody) (by decide) _ _).trans
          ((evalSW_preserves_unwritten [] 18 (.pair (.copy 117 15) (.copy 118 6)) (by decide) e st).trans hinv.s18)
      rw [h18]; decide
    · exact kemInv_preserved (.forLoop 11 119 kemOp2StageBody) (by decide) _ _
        (kemInv_update_fresh (kemInv_update_fresh hinv (by decide)) (by decide))
    · intro v e0 hi; exact kemInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨kemOp2ScaleBody_safe hioR hioW e0 w0 hi,
             kemInv_preserved kemOp2ScaleBody (by decide) e0 w0 hi⟩

private theorem kemOp3LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemOp3LoopBody e st := by
  have hioMaskR : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB (io + x) 2 r = true := fun x hx =>
    spanInRanges_sub_offset hioR (by decide) (by decide) x 2 (by decide) (by omega)
  have hgMaskR : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB ((io + 512#64) + x) 2 r = true := fun x hx =>
    spanInRanges_ptrPlus_sub_offset hioR (by decide) (by decide) 512 x 2 (by decide) (by omega)
  have houtMaskW : ∀ x : BitVec 64, x.toNat ≤ 511 →
      inAnyRangeSpanB ((io + 1024#64) + x) 2 w = true := fun x hx =>
    spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 1024 x 2 (by decide) (by omega)
  unfold kemOp3LoopBody
  simp only [SWStmtSafe]
  have hGammaASafe : SWStmtSafe [] r w kemOp3GammaA e st := by
    simp only [kemOp3GammaA, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, trivial, trivial, ?_⟩, ⟨trivial, trivial⟩, trivial, trivial⟩,
            ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
    rw [hinv.s28, hinv.s23]
    exact spanInRanges_ptrPlus_masked_u16 hctxR (by decide) (by decide) (by decide) _
  have hinv1 : KemInv ctx io (evalStoreWorldStmt [] kemOp3GammaA e st).1 :=
    kemInv_preserved kemOp3GammaA (by decide) e st hinv
  refine ⟨⟨hGammaASafe, ?_⟩, ?_⟩
  · generalize hp1 : evalStoreWorldStmt [] kemOp3GammaA e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1
    dsimp only at hinv1
    simp only [kemOp3GammaBAndLoads, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩,
            ⟨trivial, trivial, trivial, ?_⟩, ⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩, ⟨trivial, ?_⟩, trivial⟩
    · rw [hinv1.s1, hinv1.s22]; exact hioMaskR _ (bv64_and_mask_toNat_le _ 511 (by decide))
    · rw [hinv1.s1, hinv1.s22]; exact hioMaskR _ (bv64_and_mask_toNat_le _ 511 (by decide))
    · rw [hinv1.s29, hinv1.s22]; exact hgMaskR _ (bv64_and_mask_toNat_le _ 511 (by decide))
    · rw [hinv1.s29, hinv1.s22]; exact hgMaskR _ (bv64_and_mask_toNat_le _ 511 (by decide))
  · have hinv2 : KemInv ctx io
        (evalStoreWorldStmt [] (.pair kemOp3GammaA kemOp3GammaBAndLoads) e st).1 :=
      kemInv_preserved (.pair kemOp3GammaA kemOp3GammaBAndLoads) (by decide) e st hinv
    have h187_2 : ((evalStoreWorldStmt [] (.pair kemOp3GammaA kemOp3GammaBAndLoads) e st).1 187).toNat ≤ 511 := by
      rw [evalSW_pair_eq]
      generalize hp1 : evalStoreWorldStmt [] kemOp3GammaA e st = p1
      rcases p1 with ⟨e1, w1⟩
      rw [hp1] at hinv1
      dsimp only at hinv1
      simp only [kemOp3GammaBAndLoads, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s22]
      exact bv64_and_mask_toNat_le _ 511 (by decide)
    have h189_2 : ((evalStoreWorldStmt [] (.pair kemOp3GammaA kemOp3GammaBAndLoads) e st).1 189).toNat ≤ 511 := by
      rw [evalSW_pair_eq]
      generalize hp1 : evalStoreWorldStmt [] kemOp3GammaA e st = p1
      rcases p1 with ⟨e1, w1⟩
      rw [hp1] at hinv1
      dsimp only at hinv1
      simp only [kemOp3GammaBAndLoads, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s22]
      exact bv64_and_mask_toNat_le _ 511 (by decide)
    generalize hp2 : evalStoreWorldStmt [] (.pair kemOp3GammaA kemOp3GammaBAndLoads) e st = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2 h187_2 h189_2
    dsimp only at hinv2 h187_2 h189_2
    refine ⟨swStmtSafe_of_pureArith r w kemOp3MulA1B1AndC0 (by decide) e2 w2, ?_⟩
    have hinv3 : KemInv ctx io (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 :=
      kemInv_preserved kemOp3MulA1B1AndC0 (by decide) e2 w2 hinv2
    have h187_3 : ((evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 187).toNat ≤ 511 := by
      rw [evalSW_preserves_unwritten [] 187 kemOp3MulA1B1AndC0 (by decide)]; exact h187_2
    have h189_3 : ((evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 189).toNat ≤ 511 := by
      rw [evalSW_preserves_unwritten [] 189 kemOp3MulA1B1AndC0 (by decide)]; exact h189_2
    generalize hp3 : evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2 = p3
    rcases p3 with ⟨e3, w3⟩
    rw [hp3] at hinv3 h187_3 h189_3
    dsimp only at hinv3 h187_3 h189_3
    simp only [kemOp3C1AndStores, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩,
            ⟨⟨trivial, trivial⟩, trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv3.s30]; exact houtMaskW _ h187_3
    · rw [hinv3.s30]; exact houtMaskW _ h189_3

private theorem kemIfOp3_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemInv ctx io e) :
    SWStmtSafe [] r w kemIfOp3 e st := by
  unfold kemIfOp3 kemOp3Body
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair _ (by trivial)
  apply swStmtSafe_forLoop_of_inv (KemInv ctx io) 16 166 kemOp3LoopBody r w
  · rw [hinv.s16]; decide
  · exact hinv
  · intro v e0 hi; exact kemInv_update_fresh hi (by decide)
  · intro e0 w0 hi
    exact ⟨kemOp3LoopBody_safe hctxR hioR hioW e0 w0 hi,
           kemInv_preserved kemOp3LoopBody (by decide) e0 w0 hi⟩

private theorem kemIfOp4_safe (r w : List MemRange) (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w kemIfOp4 e st :=
  swStmtSafe_ifNz_nop (swStmtSafe_of_pureArith r w kemOp4Body (by decide) e st)

private theorem kemIfOp5_safe (r w : List MemRange) (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w kemIfOp5 e st :=
  swStmtSafe_ifNz_nop (swStmtSafe_of_pureArith r w kemOp5Body (by decide) e st)

private theorem kemPrefix_inv (ctx io op arg : BitVec 64) (mem : Mem) :
    let e3 := (evalStoreWorldStmt [] (.pair kemPrefix1 (.pair kemPrefix2 kemPrefix3))
      (initSlotEnv ctx io op arg) { mem := mem }).1
    KemInv ctx io e3 ∧
    e3 2 = op ∧ e3 3 = arg ∧ e3 31 = 0xffffffffffffffd4#64 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, rfl, rfl⟩

/-- **Theorem (`mlkem1024Ntt_prog_safe`)**:
Complete pure-Lean 4.35 safety proof (`SWProgSafe mlkem1024NttProg []`) for the 9-loop
NIST FIPS 203 ML-KEM-1024 kernel `kernels/crypto/mlkem1024_ntt.nssa` under
`SWEntryPreSat mlkem1024NttEntryPre`. -/
theorem mlkem1024Ntt_prog_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    SWProgSafe mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  refine ⟨mlkem1024Ntt_def_init, ?_⟩
  rcases hpre with ⟨_, hw, _, _, _⟩
  have hctxPair := hw (0, 1024) (by simp [mlkem1024NttEntryPre])
  have hioPair := hw (1, 2048) (by simp [mlkem1024NttEntryPre])
  simp only [argAt4] at hctxPair hioPair
  have hctxR : spanInRanges init.rdi (BitVec.ofNat 64 1024) init.readable := hctxPair.2.1
  have hctxW : spanInRanges init.rdi (BitVec.ofNat 64 1024) writable := hctxPair.2.2
  have hioR : spanInRanges init.rsi (BitVec.ofNat 64 2048) init.readable := hioPair.2.1
  have hioW : spanInRanges init.rsi (BitVec.ofNat 64 2048) writable := hioPair.2.2
  change SWStmtSafe [] init.readable writable
    (.pair kemPrefix1 (.pair kemPrefix2 (.pair kemPrefix3 kemMainOps)))
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  have hps := swStmtSafe_of_pureArith init.readable writable
    (.pair kemPrefix1 (.pair kemPrefix2 kemPrefix3)) (by decide)
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  have hinv3 := (kemPrefix_inv init.rdi init.rsi init.rdx init.rcx init.mem0).1
  simp only [SWStmtSafe] at hps ⊢
  refine ⟨hps.1, hps.2.1, hps.2.2, ?_⟩
  generalize hp3 : evalStoreWorldStmt [] (.pair kemPrefix1 (.pair kemPrefix2 kemPrefix3))
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } = p3
  have hsplit : evalStoreWorldStmt [] kemPrefix3
      (evalStoreWorldStmt [] kemPrefix2
        (evalStoreWorldStmt [] kemPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
        (evalStoreWorldStmt [] kemPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2).1
      (evalStoreWorldStmt [] kemPrefix2
        (evalStoreWorldStmt [] kemPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
        (evalStoreWorldStmt [] kemPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2).2 = p3 := hp3
  rw [hsplit]
  rcases p3 with ⟨e3, w3⟩
  rw [hp3] at hinv3
  dsimp only at hinv3
  unfold kemMainOps
  apply swStmtSafe_pair
  · apply swStmtSafe_pair (kemIfTable_safe hctxR hctxW e3 w3 hinv3)
    apply swStmtSafe_pair
    · exact kemIfOp1_safe hctxR hioR hioW _ _ (kemInv_preserved kemIfTable (by decide) e3 w3 hinv3)
    · exact kemIfOp2_safe hctxR hioR hioW _ _
        (kemInv_preserved kemIfOp1 (by decide) _ _ (kemInv_preserved kemIfTable (by decide) e3 w3 hinv3))
  · apply swStmtSafe_pair
    · exact kemIfOp3_safe hctxR hioR hioW _ _
        (kemInv_preserved (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) (by decide) e3 w3 hinv3)
    · apply swStmtSafe_pair
      · exact kemIfOp4_safe init.readable writable _ _
      · exact kemIfOp5_safe init.readable writable _ _

/-- **Flagship Hardware Theorem (`mlkem1024Ntt_sw_pcc_sound`)**:
ZERO-GAP End-to-End Hardware Machine-Code Certification for the 9-loop CNSA 2.0
NIST FIPS 203 ML-KEM-1024 kernel `kernels/crypto/mlkem1024_ntt.nssa` (exact 7,171-byte
`noble-lower compile-store-world` x86-64 binary, 1,864 B static stack, 0 callees)
under arbitrary `stackMem0` and universal `havoc`. -/
theorem mlkem1024Ntt_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    let spec := evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  have hstack' : swStaticStackBound mlkem1024NttProg [] ≤ stackLimit := by
    rw [mlkem1024Ntt_static_stack_bound]; exact hstack
  have hsafe := mlkem1024Ntt_prog_safe init writable hpre
  have hres := validateStoreWorldLinked_sound mlkem1024NttProg []
    mlkem1024NttChunks mlkem1024NttChunks
    mlkem1024Ntt_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [mlkem1024Ntt_static_stack_bound] at hres
  exact hres

/-! ============================================================================
    SECTION 5: End-to-End Algebraic-to-Machine-Byte Equivalence on 7,171 B Binary:
               - `op = 4` (Montgomery Reduction, universal for `arg < 3329 * 65536`)
               - `op = 5` (Barrett Reduction, universal for `arg < 2^28`)
               - `op ∉ {1..5}` (Fail-Closed `-44`, Zero Memory Mutation)
    ============================================================================ -/

/-- Exact 64-bit BitVec Barrett reduction matching every Barrett reduction sequence in
`mlkem1024_ntt.nssa`. -/
private def bvBarrettReduce (x : BitVec 64) : BitVec 64 :=
  let t := (x * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)
  let r := x - t * 3329#64
  let ge : BitVec 64 := if BitVec.ule 3329#64 r then 1#64 else 0#64
  r - ge * 3329#64

/-- Exact 64-bit BitVec Montgomery reduction matching `op = 4` in `mlkem1024_ntt.nssa`. -/
private def bvMontReduce (x : BitVec 64) : BitVec 64 :=
  let m := (x * 3327#64) &&& 0xffff#64
  let t := (x + m * 3329#64) >>> ((16#64 : BitVec 64).toNat % 64)
  let ge : BitVec 64 := if BitVec.ule 3329#64 t then 1#64 else 0#64
  t - ge * 3329#64

private theorem bvBarrettReduce_eq (x : BitVec 64) (hx : x.toNat < 2 ^ 28) :
    bvBarrettReduce x = BitVec.ofNat 64 (barrettReduce x.toNat) := by
  unfold bvBarrettReduce barrettReduce barrettMul q
  dsimp only
  have hmul : (x * 1290167#64).toNat = x.toNat * 1290167 := by
    rw [BitVec.toNat_mul]
    have hc : (1290167#64 : BitVec 64).toNat = 1290167 := rfl
    rw [hc]; exact Nat.mod_eq_of_lt (by omega)
  have hshr : ((x * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)).toNat =
      (x.toNat * 1290167) / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, hmul]
    have h32 : (32#64 : BitVec 64).toNat % 64 = 32 := rfl
    rw [h32, Nat.shiftRight_eq_div_pow]
  have htq : (((x * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64).toNat =
      ((x.toNat * 1290167) / 2 ^ 32) * 3329 := by
    rw [BitVec.toNat_mul, hshr]
    have hq : (3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [hq]; exact Nat.mod_eq_of_lt (by omega)
  have hr : (x - ((x * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64).toNat =
      x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 := by
    rw [BitVec.toNat_sub, htq]
    have hle : ((x.toNat * 1290167) / 2 ^ 32) * 3329 ≤ x.toNat := by omega
    omega
  have hule : BitVec.ule 3329#64 (x - ((x * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64) =
      decide (x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 ≥ 3329) := by
    simp only [BitVec.ule, hr]
    rfl
  rw [hule]
  by_cases hge : x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 ≥ 3329
  · simp only [hge, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
    have h1q : (1#64 * 3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [h1q]
    have hbound : x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 - 3329 < 2 ^ 64)]
    omega
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
    have h0q : (0#64 * 3329#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]
    have hbound : x.toNat - ((x.toNat * 1290167) / 2 ^ 32) * 3329 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hbound]
    omega

private theorem bvBarrettReduce_toNat_mod (x : BitVec 64) (hx : x.toNat < 2 ^ 28) :
    (bvBarrettReduce x).toNat = x.toNat % 3329 := by
  rw [bvBarrettReduce_eq x hx, BitVec.toNat_ofNat, barrettReduce_mod_eq x.toNat hx]
  unfold q
  exact Nat.mod_eq_of_lt (by omega)

private theorem bvMontReduce_eq (x : BitVec 64) (hx : x.toNat < 3329 * 65536) :
    bvMontReduce x = BitVec.ofNat 64 (montReduce x.toNat) := by
  unfold bvMontReduce montReduce montQInv q
  dsimp only
  have hmul : (x * 3327#64).toNat = x.toNat * 3327 := by
    rw [BitVec.toNat_mul]
    have hc : (3327#64 : BitVec 64).toNat = 3327 := rfl
    rw [hc]; exact Nat.mod_eq_of_lt (by omega)
  have hm : ((x * 3327#64) &&& 0xffff#64).toNat = (x.toNat * 3327) % 65536 := by
    rw [BitVec.toNat_and, hmul]
    have hf : (0xffff#64 : BitVec 64).toNat = 2 ^ 16 - 1 := rfl
    rw [hf, Nat.and_two_pow_sub_one_eq_mod]
  have hmq : (((x * 3327#64) &&& 0xffff#64) * 3329#64).toNat =
      ((x.toNat * 3327) % 65536) * 3329 := by
    rw [BitVec.toNat_mul, hm]
    have hq : (3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [hq]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (x + ((x * 3327#64) &&& 0xffff#64) * 3329#64).toNat =
      x.toNat + ((x.toNat * 3327) % 65536) * 3329 := by
    rw [BitVec.toNat_add, hmq]
    exact Nat.mod_eq_of_lt (by omega)
  have ht : ((x + ((x * 3327#64) &&& 0xffff#64) * 3329#64) >>> ((16#64 : BitVec 64).toNat % 64)).toNat =
      (x.toNat + ((x.toNat * 3327) % 65536) * 3329) / 65536 := by
    rw [BitVec.toNat_ushiftRight, hsum]
    have h16 : (16#64 : BitVec 64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftRight_eq_div_pow]
  have hule : BitVec.ule 3329#64 ((x + ((x * 3327#64) &&& 0xffff#64) * 3329#64) >>> ((16#64 : BitVec 64).toNat % 64)) =
      decide ((x.toNat + ((x.toNat * 3327) % 65536) * 3329) / 65536 ≥ 3329) := by
    simp only [BitVec.ule, ht]
    rfl
  rw [hule]
  by_cases hge : (x.toNat + ((x.toNat * 3327) % 65536) * 3329) / 65536 ≥ 3329
  · simp only [hge, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, ht, BitVec.toNat_ofNat]
    have h1q : (1#64 * 3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [h1q]
    have hbound : (x.toNat + ((x.toNat * 3327) % 65536) * 3329) / 65536 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : (x.toNat + ((x.toNat * 3327) % 65536) * 3329) / 65536 - 3329 < 2 ^ 64)]
    omega
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, ht, BitVec.toNat_ofNat]
    have h0q : (0#64 * 3329#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]
    have hbound : (x.toNat + ((x.toNat * 3327) % 65536) * 3329) / 65536 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hbound]
    omega

private theorem evalSW_ifNz_false (cond : Nat) (t : StoreWorldStmt) (e : SlotEnv) (w : World)
    (hz : e cond = 0#64) :
    evalStoreWorldStmt [] (.ifNz cond t .nop) e w = (e, w) := by
  simp only [evalStoreWorldStmt, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalSW_ifNz_true (cond : Nat) (t : StoreWorldStmt) (e : SlotEnv) (w : World)
    (h1 : e cond = 1#64) :
    evalStoreWorldStmt [] (.ifNz cond t .nop) e w = evalStoreWorldStmt [] t e w := by
  simp only [evalStoreWorldStmt, h1]
  rfl

private theorem mlkem1024NttProg_body_eq :
    mlkem1024NttProg.body = .pair kemPrefix1 (.pair kemPrefix2 (.pair kemPrefix3 kemMainOps)) := rfl

private theorem mlkem1024NttProg_retSlot_eq :
    mlkem1024NttProg.retSlot = 31 := rfl

private theorem evalSW_pair_step {s1 s2 : StoreWorldStmt} {e e1 : SlotEnv} {w w1 : World}
    (h1 : evalStoreWorldStmt [] s1 e w = (e1, w1)) :
    evalStoreWorldStmt [] (.pair s1 s2) e w = evalStoreWorldStmt [] s2 e1 w1 := by
  rw [evalSW_pair_eq, h1]

private theorem evalSW_mainOps_skip_all (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h32 : e 32 = 0#64) (h33 : e 33 = 0#64)
    (h34 : e 34 = 0#64) (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) :
    evalStoreWorldStmt [] kemMainOps e w = (e, w) := by
  have hLeft : evalStoreWorldStmt [] (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) e w = (e, w) := by
    unfold kemIfTable kemIfOp1 kemIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 32 _ e w h32),
        evalSW_ifNz_false 33 _ e w h33]
  unfold kemMainOps kemIfOp3 kemIfOp4 kemIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 34 _ e w h34),
      evalSW_pair_step (evalSW_ifNz_false 35 _ e w h35),
      evalSW_ifNz_false 36 _ e w h36]

private theorem evalSW_mainOps_op4 (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h32 : e 32 = 0#64) (h33 : e 33 = 0#64)
    (h34 : e 34 = 0#64) (h35 : e 35 = 1#64) (h36 : e 36 = 0#64) :
    evalStoreWorldStmt [] kemMainOps e w = evalStoreWorldStmt [] kemOp4Body e w := by
  have hLeft : evalStoreWorldStmt [] (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) e w = (e, w) := by
    unfold kemIfTable kemIfOp1 kemIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 32 _ e w h32),
        evalSW_ifNz_false 33 _ e w h33]
  unfold kemMainOps kemIfOp3 kemIfOp4 kemIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 34 _ e w h34),
      evalSW_pair_eq, evalSW_ifNz_true 35 _ e w h35]
  have h36' : (evalStoreWorldStmt [] kemOp4Body e w).1 36 = 0#64 :=
    (evalSW_preserves_unwritten [] 36 kemOp4Body (by decide) e w).trans h36
  rw [evalSW_ifNz_false 36 _ _ _ h36']

private theorem evalSW_mainOps_op5 (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h32 : e 32 = 0#64) (h33 : e 33 = 0#64)
    (h34 : e 34 = 0#64) (h35 : e 35 = 0#64) (h36 : e 36 = 1#64) :
    evalStoreWorldStmt [] kemMainOps e w = evalStoreWorldStmt [] kemOp5Body e w := by
  have hLeft : evalStoreWorldStmt [] (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) e w = (e, w) := by
    unfold kemIfTable kemIfOp1 kemIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 32 _ e w h32),
        evalSW_ifNz_false 33 _ e w h33]
  unfold kemMainOps kemIfOp3 kemIfOp4 kemIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 34 _ e w h34),
      evalSW_pair_step (evalSW_ifNz_false 35 _ e w h35),
      evalSW_ifNz_true 36 _ e w h36]

private def kemPrefixAll : StoreWorldStmt :=
  .pair kemPrefix1 (.pair kemPrefix2 kemPrefix3)

private theorem evalSW_mlkemProg_split (ctx io op arg : BitVec 64) (mem : Mem) :
    evalStoreWorldProg mlkem1024NttProg [] ctx io op arg mem =
      let p3 := evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io op arg) { mem := mem }
      let res := evalStoreWorldStmt [] kemMainOps p3.1 p3.2
      (res.1 31, res.2.mem) := by
  unfold evalStoreWorldProg
  rw [mlkem1024NttProg_body_eq, mlkem1024NttProg_retSlot_eq]
  simp only [kemPrefixAll, evalSW_pair_eq]

private theorem kemPrefixAll_eval (ctx io op arg : BitVec 64) (mem : Mem) :
    let p3 := evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io op arg) { mem := mem }
    KemInv ctx io p3.1 ∧
    p3.1 3 = arg ∧
    p3.1 31 = -44#64 ∧
    p3.1 32 = (if op == 1#64 then 1#64 else 0#64) ∧
    p3.1 33 = (if op == 2#64 then 1#64 else 0#64) ∧
    p3.1 34 = (if op == 3#64 then 1#64 else 0#64) ∧
    p3.1 35 = (if op == 4#64 then 1#64 else 0#64) ∧
    p3.1 36 = (if op == 5#64 then 1#64 else 0#64) ∧
    p3.1 38 = (((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64)) |||
               (if op == 3#64 then 1#64 else 0#64)) ∧
    p3.2 = { mem := mem } := by
  dsimp only [kemPrefixAll]
  rw [evalSW_pair_eq, evalSW_pair_eq]
  have h1 :
      let p1 := evalStoreWorldStmt [] kemPrefix1 (initSlotEnv ctx io op arg) { mem := mem }
      p1.1 0 = ctx ∧ p1.1 1 = io ∧ p1.1 2 = op ∧ p1.1 3 = arg ∧
      p1.1 4 = 0#64 ∧ p1.1 5 = 1#64 ∧ p1.1 6 = 2#64 ∧ p1.1 7 = 3#64 ∧
      p1.1 8 = 4#64 ∧ p1.1 9 = 5#64 ∧ p1.1 10 = 6#64 ∧ p1.1 11 = 7#64 ∧
      p1.1 12 = 16#64 ∧ p1.1 13 = 17#64 ∧ p1.1 14 = 32#64 ∧ p1.1 15 = 127#64 ∧
      p1.1 16 = 128#64 ∧ p1.1 18 = 256#64 ∧ p1.1 19 = 512#64 ∧ p1.1 20 = 1024#64 ∧
      p1.1 21 = 0xffff#64 ∧ p1.1 22 = 511#64 ∧ p1.1 23 = 255#64 ∧ p1.2 = { mem := mem } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize hp1 : evalStoreWorldStmt [] kemPrefix1 (initSlotEnv ctx io op arg) { mem := mem } = p1
  rw [hp1] at h1
  rcases p1 with ⟨e1, w1⟩
  dsimp only at h1
  rcases h1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                  h16, h18, h19, h20, h21, h22, h23, hw1⟩
  have h2s :
      let p2 := evalStoreWorldStmt [] kemPrefix2 e1 w1
      KemInv ctx io p2.1 ∧
      p2.1 2 = op ∧ p2.1 3 = arg ∧ p2.1 31 = -44#64 ∧
      p2.1 32 = (if op == 1#64 then 1#64 else 0#64) ∧
      p2.1 33 = (if op == 2#64 then 1#64 else 0#64) ∧
      p2.2 = { mem := mem } := by
    simp only [kemPrefix2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h0, h1, h2, h3, h5, h6, h18, h19, h20, hw1]
    refine ⟨?_, trivial, trivial, rfl, trivial, trivial, trivial⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h0, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h21, h22, h23]
  generalize hp2 : evalStoreWorldStmt [] kemPrefix2 e1 w1 = p2
  rw [hp2] at h2s
  rcases p2 with ⟨e2, w2⟩
  dsimp only at h2s
  rcases h2s with ⟨hinv2, h2_2, h3_2, h31_2, h32_2, h33_2, hw2⟩
  refine ⟨kemInv_preserved kemPrefix3 (by decide) e2 w2 hinv2,
          (evalSW_preserves_unwritten [] 3 kemPrefix3 (by decide) e2 w2).trans h3_2,
          (evalSW_preserves_unwritten [] 31 kemPrefix3 (by decide) e2 w2).trans h31_2,
          (evalSW_preserves_unwritten [] 32 kemPrefix3 (by decide) e2 w2).trans h32_2,
          (evalSW_preserves_unwritten [] 33 kemPrefix3 (by decide) e2 w2).trans h33_2,
          ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kemPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s7]
  · simp only [kemPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s8]
  · simp only [kemPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s9]
  · simp only [kemPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s7, h32_2, h33_2]
  · simp only [kemPrefix3, evalStoreWorldStmt, hw2]

private theorem mlkem1024NttProg_op4_exact (ctx io arg : BitVec 64) (mem : Mem)
    (harg : arg.toNat < 3329 * 65536) :
    evalStoreWorldProg mlkem1024NttProg [] ctx io 4#64 arg mem =
      (BitVec.ofNat 64 (montReduce arg.toNat), mem) := by
  rw [evalSW_mlkemProg_split]
  have hp := kemPrefixAll_eval ctx io 4#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io 4#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, h3, _, h32, h33, h34, h35, h36, h38, hmem3⟩
  dsimp only at hinv3 h3 h32 h33 h34 h35 h36 h38 hmem3 ⊢
  have h32' : e3 32 = 0#64 := h32.trans (by decide)
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 1#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h38' : e3 38 = 0#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op4 e3 w3 h38' h32' h33' h34' h35' h36']
  have hres4 : (evalStoreWorldStmt [] kemOp4Body e3 w3).1 31 = bvMontReduce arg ∧
      (evalStoreWorldStmt [] kemOp4Body e3 w3).2.mem = mem := by
    simp only [kemOp4Body, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h3, hinv3.s12, hinv3.s21, hinv3.s24, hinv3.s27, hmem3]
    exact ⟨rfl, trivial⟩
  rw [hres4.1, hres4.2, bvMontReduce_eq arg harg]

private theorem mlkem1024NttProg_op5_exact (ctx io arg : BitVec 64) (mem : Mem)
    (harg : arg.toNat < 2 ^ 28) :
    evalStoreWorldProg mlkem1024NttProg [] ctx io 5#64 arg mem =
      (BitVec.ofNat 64 (barrettReduce arg.toNat), mem) := by
  rw [evalSW_mlkemProg_split]
  have hp := kemPrefixAll_eval ctx io 5#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io 5#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, h3, _, h32, h33, h34, h35, h36, h38, hmem3⟩
  dsimp only at hinv3 h3 h32 h33 h34 h35 h36 h38 hmem3 ⊢
  have h32' : e3 32 = 0#64 := h32.trans (by decide)
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 1#64 := h36.trans (by decide)
  have h38' : e3 38 = 0#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op5 e3 w3 h38' h32' h33' h34' h35' h36']
  have hres5 : (evalStoreWorldStmt [] kemOp5Body e3 w3).1 31 = bvBarrettReduce arg ∧
      (evalStoreWorldStmt [] kemOp5Body e3 w3).2.mem = mem := by
    simp only [kemOp5Body, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h3, hinv3.s14, hinv3.s24, hinv3.s26, hmem3]
    exact ⟨rfl, trivial⟩
  rw [hres5.1, hres5.2, bvBarrettReduce_eq arg harg]

private theorem mlkem1024NttProg_unknown_op_exact (ctx io op arg : BitVec 64) (mem : Mem)
    (hne1 : op ≠ 1#64) (hne2 : op ≠ 2#64) (hne3 : op ≠ 3#64)
    (hne4 : op ≠ 4#64) (hne5 : op ≠ 5#64) :
    evalStoreWorldProg mlkem1024NttProg [] ctx io op arg mem = (-44#64, mem) := by
  have hb1 : (op == 1#64) = false := beq_false_of_ne hne1
  have hb2 : (op == 2#64) = false := beq_false_of_ne hne2
  have hb3 : (op == 3#64) = false := beq_false_of_ne hne3
  have hb4 : (op == 4#64) = false := beq_false_of_ne hne4
  have hb5 : (op == 5#64) = false := beq_false_of_ne hne5
  rw [evalSW_mlkemProg_split]
  have hp := kemPrefixAll_eval ctx io op arg mem
  generalize hp3 : evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io op arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨_, _, h31, h32, h33, h34, h35, h36, h38, hmem3⟩
  dsimp only at h31 h32 h33 h34 h35 h36 h38 hmem3 ⊢
  have h32' : e3 32 = 0#64 := by rw [h32, hb1]; rfl
  have h33' : e3 33 = 0#64 := by rw [h33, hb2]; rfl
  have h34' : e3 34 = 0#64 := by rw [h34, hb3]; rfl
  have h35' : e3 35 = 0#64 := by rw [h35, hb4]; rfl
  have h36' : e3 36 = 0#64 := by rw [h36, hb5]; rfl
  have h38' : e3 38 = 0#64 := by rw [h38, hb1, hb2, hb3]; rfl
  rw [evalSW_mainOps_skip_all e3 w3 h38' h32' h33' h34' h35' h36']
  dsimp only
  rw [h31, hmem3]

/-- **Theorem (`mlkem1024Ntt_x86_bytes_montReduce_eq`)**:
End-to-end machine-byte equivalence for `op = 4` (Montgomery reduction mod `q = 3329`,
`R = 2^16`) directly on the verbatim 7,171-byte x86-64 binary `mlkem1024NttChunks.flatten`:
for ALL `0 ≤ init.rcx.toNat < 3329 * 65536`, returns exact `NobleMlKem1024Sem.montReduce`
(`< 3329`, congruent `res * 65536 ≡ arg (mod 3329)`) with ZERO memory mutation! -/
theorem mlkem1024Ntt_x86_bytes_montReduce_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (harg : init.rcx.toNat < 3329 * 65536)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = BitVec.ofNat 64 (montReduce init.rcx.toNat) ∧
        post.rax.toNat < 3329 ∧
        (post.rax.toNat * 65536) % 3329 = init.rcx.toNat % 3329 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  intro havoc
  have hsound := mlkem1024Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, mlkem1024NttProg_op4_exact init.rdi init.rsi init.rcx init.mem0 harg] at hrax hmemEq
  have hlt : montReduce init.rcx.toNat < 3329 := montReduce_lt_q init.rcx.toNat harg
  have hmod : (montReduce init.rcx.toNat * 65536) % 3329 = init.rcx.toNat % 3329 :=
    montReduce_mod_eq init.rcx.toNat harg
  have hraxNat : post.rax.toNat = montReduce init.rcx.toNat := by
    rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, ?_, ?_, hmemEq, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hraxNat]; exact hlt
  · rw [hraxNat]; exact hmod

/-- **Theorem (`mlkem1024Ntt_x86_bytes_barrettReduce_eq`)**:
End-to-end machine-byte equivalence for `op = 5` (Barrett reduction mod `q = 3329`)
directly on the verbatim 7,171-byte x86-64 binary `mlkem1024NttChunks.flatten`:
for ALL `0 ≤ init.rcx.toNat < 2^28`, returns exact `NobleMlKem1024Sem.barrettReduce`
(`= init.rcx.toNat % 3329`, `< 3329`) with ZERO memory mutation! -/
theorem mlkem1024Ntt_x86_bytes_barrettReduce_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 5#64)
    (harg : init.rcx.toNat < 2 ^ 28)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = BitVec.ofNat 64 (barrettReduce init.rcx.toNat) ∧
        post.rax.toNat < 3329 ∧
        post.rax.toNat = init.rcx.toNat % 3329 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  intro havoc
  have hsound := mlkem1024Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, mlkem1024NttProg_op5_exact init.rdi init.rsi init.rcx init.mem0 harg] at hrax hmemEq
  have hlt : barrettReduce init.rcx.toNat < 3329 := barrettReduce_lt_q init.rcx.toNat harg
  have hmod : barrettReduce init.rcx.toNat = init.rcx.toNat % 3329 :=
    barrettReduce_mod_eq init.rcx.toNat harg
  have hraxNat : post.rax.toNat = barrettReduce init.rcx.toNat := by
    rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, ?_, ?_, hmemEq, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hraxNat]; exact hlt
  · rw [hraxNat]; exact hmod

/-- **Theorem (`mlkem1024Ntt_x86_bytes_unknown_op_fail_closed`)**:
Fail-closed unknown-op theorem directly on the verbatim 7,171-byte x86-64 binary:
for ALL `op ∉ {1, 2, 3, 4, 5}`, returns `-44#64` with ZERO memory mutation (`post.mem = init.mem0`)! -/
theorem mlkem1024Ntt_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hne1 : init.rdx ≠ 1#64) (hne2 : init.rdx ≠ 2#64) (hne3 : init.rdx ≠ 3#64)
    (hne4 : init.rdx ≠ 4#64) (hne5 : init.rdx ≠ 5#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = -44#64 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  intro havoc
  have hsound := mlkem1024Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [mlkem1024NttProg_unknown_op_exact init.rdi init.rsi init.rdx init.rcx init.mem0
        hne1 hne2 hne3 hne4 hne5] at hrax hmemEq
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemEq, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩


/-! ============================================================================
    SECTION 6: `PolyTree 8`, `u16` Memory Bridge, `bitRev7`, Modular `BitVec 64`
               Algebra & Pure FIPS 203 NTT / INTT / MultiplyNTTs Specification
    ============================================================================ -/

/-- Pairwise address disjointness between two contiguous byte spans `[b1..b1+n1)` and `[b2..b2+n2)`. -/
def DisjointSpan (b1 : BitVec 64) (n1 : Nat) (b2 : BitVec 64) (n2 : Nat) : Prop :=
  ∀ i j : Nat, i < n1 → j < n2 → b1 + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 j

/-- Depth-`n` complete binary tree storing `2^n` polynomial coefficients (`O(n)` kernel get/set). -/
inductive PolyTree : Nat → Type
  | leaf (v : Nat) : PolyTree 0
  | node {n : Nat} (l r : PolyTree n) : PolyTree (n + 1)
deriving DecidableEq

def PolyTree.get : {n : Nat} → PolyTree n → Nat → Nat
  | 0, .leaf v, _ => v
  | n + 1, .node l r, i =>
    if i < 2 ^ n then l.get i else r.get (i - 2 ^ n)

def PolyTree.set : {n : Nat} → PolyTree n → Nat → Nat → PolyTree n
  | 0, .leaf _, _, v => .leaf v
  | n + 1, .node l r, i, v =>
    if i < 2 ^ n then .node (l.set i v) r else .node l (r.set (i - 2 ^ n) v)

def PolyTree.ofFn (f : Nat → Nat) (base : Nat) : (n : Nat) → PolyTree n
  | 0 => .leaf (f base)
  | n + 1 => .node (PolyTree.ofFn f base n) (PolyTree.ofFn f (base + 2 ^ n) n)

def PolyTree.toList : {n : Nat} → PolyTree n → List Nat
  | 0, .leaf v => [v]
  | _ + 1, .node l r => l.toList ++ r.toList

private theorem PolyTree.get_set_eq : ∀ {n : Nat} (t : PolyTree n) (i : Nat),
    i < 2 ^ n → ∀ v : Nat, (t.set i v).get i = v
  | 0, .leaf _, _, _, _ => rfl
  | n + 1, .node l r, i, hi, v => by
    simp only [PolyTree.set]
    by_cases hlt : i < 2 ^ n
    · simp only [hlt, ↓reduceIte, PolyTree.get]; exact PolyTree.get_set_eq l i hlt v
    · simp only [hlt, ↓reduceIte, PolyTree.get]
      have hsub : i - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      exact PolyTree.get_set_eq r (i - 2 ^ n) hsub v

private theorem PolyTree.get_set_ne : ∀ {n : Nat} (t : PolyTree n) (i j : Nat),
    i < 2 ^ n → j < 2 ^ n → i ≠ j → ∀ v : Nat, (t.set i v).get j = t.get j
  | 0, .leaf _, i, j, hi, hj, hne, _ => by omega
  | n + 1, .node l r, i, j, hi, hj, hne, v => by
    simp only [PolyTree.set, PolyTree.get]
    by_cases hli : i < 2 ^ n
    · simp only [hli, ↓reduceIte]
      by_cases hlj : j < 2 ^ n
      · simp only [PolyTree.get, hlj, ↓reduceIte]
        exact PolyTree.get_set_ne l i j hli hlj hne v
      · simp only [PolyTree.get, hlj, ↓reduceIte]
    · simp only [hli, ↓reduceIte]
      by_cases hlj : j < 2 ^ n
      · simp only [PolyTree.get, hlj, ↓reduceIte]
      · simp only [PolyTree.get, hlj, ↓reduceIte]
        rw [Nat.pow_succ] at hi hj
        exact PolyTree.get_set_ne r (i - 2 ^ n) (j - 2 ^ n) (by omega) (by omega) (by omega) v

private theorem PolyTree.get_ofFn (f : Nat → Nat) : ∀ (n base i : Nat),
    i < 2 ^ n → (PolyTree.ofFn f base n).get i = f (base + i)
  | 0, base, i, hi => by
    have h0 : i = 0 := by omega
    subst h0; simp [PolyTree.ofFn, PolyTree.get]
  | n + 1, base, i, hi => by
    simp only [PolyTree.ofFn, PolyTree.get]
    by_cases hlt : i < 2 ^ n
    · simp only [hlt, ↓reduceIte]; exact PolyTree.get_ofFn f n base i hlt
    · simp only [hlt, ↓reduceIte]
      rw [Nat.pow_succ] at hi
      rw [PolyTree.get_ofFn f n (base + 2 ^ n) (i - 2 ^ n) (by omega)]
      congr 1; omega

private theorem PolyTree.ext : ∀ {n : Nat} (t1 t2 : PolyTree n),
    (∀ i, i < 2 ^ n → t1.get i = t2.get i) → t1 = t2
  | 0, .leaf v1, .leaf v2, h => by
    have h0 := h 0 (by decide)
    simp only [PolyTree.get] at h0; rw [h0]
  | n + 1, .node l1 r1, .node l2 r2, h => by
    congr 1
    · apply PolyTree.ext l1 l2
      intro i hi
      have h' := h i (by rw [Nat.pow_succ]; omega)
      simp only [PolyTree.get, hi, ↓reduceIte] at h'
      exact h'
    · apply PolyTree.ext r1 r2
      intro i hi
      have h' := h (i + 2 ^ n) (by rw [Nat.pow_succ]; omega)
      have hnot : ¬ (i + 2 ^ n < 2 ^ n) := by omega
      simp only [PolyTree.get, hnot, ↓reduceIte, Nat.add_sub_cancel] at h'
      exact h'

/-- Read the `idx`-th little-endian `u16` coefficient from `m` starting at `base`. -/
def readU16Nat (m : Mem) (base : BitVec 64) (idx : Nat) : Nat :=
  (readU16 m (base + BitVec.ofNat 64 (2 * idx))).toNat

/-- Read a 256-coefficient polynomial (`512 B` of little-endian `u16`s) from `m` at `base`. -/
def polyOfMem (m : Mem) (base : BitVec 64) : PolyTree 8 :=
  PolyTree.ofFn (readU16Nat m base) 0 8

/-- Read a 128-entry zeta table (`256 B` of little-endian `u16`s) from `m` at `base`. -/
def zetaOfMem (m : Mem) (base : BitVec 64) : PolyTree 7 :=
  PolyTree.ofFn (readU16Nat m base) 0 7

private theorem polyOfMem_get (m : Mem) (base : BitVec 64) (i : Nat) (hi : i < 256) :
    (polyOfMem m base).get i = readU16Nat m base i := by
  unfold polyOfMem
  rw [PolyTree.get_ofFn (readU16Nat m base) 8 0 i hi, Nat.zero_add]

private theorem zetaOfMem_get (m : Mem) (base : BitVec 64) (i : Nat) (hi : i < 128) :
    (zetaOfMem m base).get i = readU16Nat m base i := by
  unfold zetaOfMem
  rw [PolyTree.get_ofFn (readU16Nat m base) 7 0 i hi, Nat.zero_add]

/-- Canonical ML-KEM-1024 polynomial invariant: every coefficient is strictly `< q = 3329`. -/
def PolyCanonical (p : PolyTree 8) : Prop :=
  ∀ i : Nat, i < 256 → p.get i < q

/-- Exact 7-bit reversal `BitRev7(k)` for FIPS 203 NTT/INTT zeta table indexing
(pure arithmetic `% 2` / `/ 2` for `O(1)` kernel reduction depth without `Nat.bitwise`). -/
def bitRev7 (k : Nat) : Nat :=
  (k % 2) * 64 + ((k / 2) % 2) * 32 + ((k / 4) % 2) * 16 +
  ((k / 8) % 2) * 8 + ((k / 16) % 2) * 4 + ((k / 32) % 2) * 2 +
  ((k / 64) % 2)

/-- Official FIPS 203 bit-reversed root `ζ^{BitRev7(k)} mod 3329`. -/
def fips203Zeta (k : Nat) : Nat :=
  powModQ zeta (bitRev7 k)

/-- Official FIPS 203 `BaseCaseMultiply` root `γ_i = ζ^{2·BitRev7(i) + 1} mod 3329`. -/
def fips203Gamma (i : Nat) : Nat :=
  powModQ zeta (2 * bitRev7 i + 1)

/-- Pure 128-entry FIPS 203 BitRev7 zeta table as a `PolyTree 7`. -/
def fips203ZetaTree : PolyTree 7 :=
  PolyTree.ofFn fips203Zeta 0 7

/-- Pure FIPS 203 Algorithm 9 Forward NTT (`Z_3329[X]/(X^256 + 1)`). -/
def fips203NttFwdInner (z len start : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | jOff, k + 1 =>
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttFwdButterfly (p.get j) (p.get jl) z
    fips203NttFwdInner z len start ((p.set j fj').set jl fjl') (jOff + 1) k

def fips203NttFwdBlks (len zi : Nat) (p : PolyTree 8) : Nat → Nat → Nat × PolyTree 8
  | _, 0 => (zi, p)
  | blk, k + 1 =>
    let start := blk * (2 * len)
    let z := fips203Zeta zi
    let p' := fips203NttFwdInner z len start p 0 len
    fips203NttFwdBlks len (zi + 1) p' (blk + 1) k

def fips203NttFwdStages (zi len : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | stg, k + 1 =>
    let nBlks := 2 ^ stg
    let (zi', p') := fips203NttFwdBlks len zi p 0 nBlks
    fips203NttFwdStages zi' (len / 2) p' (stg + 1) k

def fips203NttFwd (p : PolyTree 8) : PolyTree 8 :=
  fips203NttFwdStages 1 128 p 0 7

/-- Pure FIPS 203 Algorithm 10 Inverse NTT (`Z_3329[X]/(X^256 + 1)`, scaled by `128^{-1} = 3303`). -/
def fips203NttInvInner (z len start : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | jOff, k + 1 =>
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttInvButterfly (p.get j) (p.get jl) z
    fips203NttInvInner z len start ((p.set j fj').set jl fjl') (jOff + 1) k

def fips203NttInvBlks (len zi : Nat) (p : PolyTree 8) : Nat → Nat → Nat × PolyTree 8
  | _, 0 => (zi, p)
  | blk, k + 1 =>
    let start := blk * (2 * len)
    let z := fips203Zeta zi
    let p' := fips203NttInvInner z len start p 0 len
    fips203NttInvBlks len (zi - 1) p' (blk + 1) k

def fips203NttInvStages (zi len : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | stg, k + 1 =>
    let nBlks := 2 ^ (6 - stg)
    let (zi', p') := fips203NttInvBlks len zi p 0 nBlks
    fips203NttInvStages zi' (2 * len) p' (stg + 1) k

def fips203NttInvScale (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | i, k + 1 =>
    fips203NttInvScale (p.set i ((p.get i * inv128) % q)) (i + 1) k

def fips203NttInv (p : PolyTree 8) : PolyTree 8 :=
  fips203NttInvScale (fips203NttInvStages 127 2 p 0 7) 0 256

/-- Pure FIPS 203 Algorithms 11-12 `MultiplyNTTs` (`BaseCaseMultiply` across all 128 pairs). -/
def fips203MultiplyNTTsAux (f g out : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => out
  | pi, k + 1 =>
    let (c0, c1) := baseCaseMultiply (f.get (2 * pi)) (f.get (2 * pi + 1))
                                     (g.get (2 * pi)) (g.get (2 * pi + 1)) (fips203Gamma pi)
    fips203MultiplyNTTsAux f g ((out.set (2 * pi) c0).set (2 * pi + 1) c1) (pi + 1) k

def fips203MultiplyNTTs (f g : PolyTree 8) : PolyTree 8 :=
  fips203MultiplyNTTsAux f g (PolyTree.ofFn (fun _ => 0) 0 8) 0 128

/-- Balanced depth-`n` binary modular sum `(∑_{i = base}^{base + 2^n - 1} f i) mod 3329`
(logarithmic depth `n = 8` for 256 terms, ensuring zero stack overflow in `nanoda_bin`). -/
def sumModQTree (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => f base % q
  | n + 1 => (sumModQTree f base n + sumModQTree f (base + 2 ^ n) n) % q

/-- Single term of schoolbook negacyclic polynomial multiplication in `Z_3329[X]/(X^256 + 1)`:
`+ f[i]·g[k-i]` when `i ≤ k`, and `- f[i]·g[256+k-i] ≡ (q - (f[i]·g[256+k-i]) % q) % q` when `i > k`. -/
def negacyclicTerm (f g : PolyTree 8) (k i : Nat) : Nat :=
  if i ≤ k then
    (f.get i * g.get (k - i)) % q
  else
    (q - (f.get i * g.get (256 + k - i)) % q) % q

/-- Direct schoolbook negacyclic polynomial multiplication in `Z_3329[X]/(X^256 + 1)`:
`(f * g)[k] = (∑_{i ≤ k} f[i]·g[k-i] - ∑_{i > k} f[i]·g[256+k-i]) mod 3329`. -/
def fips203NegacyclicMul (f g : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun k => sumModQTree (negacyclicTerm f g k) 0 8) 0 8

/-! ### `BitVec 64` Offset, `u16` Memory, `bitRev7`, `powModQ` & Mod-`q` Lemmas -/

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

private theorem writeU16_outside (m : Mem) (a1 a2 : BitVec 64) (v : BitVec 16)
    (h : ∀ j : Nat, j < 2 → a1 ≠ a2 + BitVec.ofNat 64 j) :
    writeU16 m a2 v a1 = m a1 := by
  have h0 : a1 ≠ a2 := by simpa [BitVec.add_zero] using h 0 (by decide)
  have h1 : a1 ≠ a2 + 1#64 := h 1 (by decide)
  unfold writeU16
  rw [writeU8Bv_ne _ _ h1, writeU8Bv_ne _ _ h0]

private theorem writeU16_byte0 (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    writeU16 m addr v addr = UInt8.ofBitVec (BitVec.extractLsb' 0 8 v) := by
  have h1 : addr ≠ addr + 1#64 := by
    have h := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 1) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h; exact h
  unfold writeU16
  rw [writeU8Bv_ne _ _ h1, writeU8Bv_eq]

private theorem writeU16_byte1 (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    writeU16 m addr v (addr + 1#64) = UInt8.ofBitVec (BitVec.extractLsb' 8 8 v) := by
  unfold writeU16
  rw [writeU8Bv_eq]

private theorem getLsbD_zext16_shl8 (b : BitVec 8) (bit : Nat) (hbit : bit < 16) :
    (BitVec.zeroExtend 16 b <<< (8#16 : BitVec 16)).getLsbD bit =
      if 8 ≤ bit then b.getLsbD (bit - 8) else false := by
  simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases h : 8 ≤ bit
  · have h1 : decide (bit < 8) = false := decide_eq_false (by omega)
    simp [h, hbit, h1]
  · have h1 : bit < 8 := by omega
    simp [h, decide_eq_true h1]

private theorem readU16_writeU16_same (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    readU16 (writeU16 m addr v) addr = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simp only [readU16, writeU16_byte0, writeU16_byte1, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_or]
  rw [getLsbD_zext16_shl8 _ bit hbit]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h8 : bit < 8
  · simp [h8, hbit, show ¬(8 ≤ bit) by omega]
  · simp [h8, show 8 ≤ bit by omega, show bit - 8 < 8 by omega, show 8 + (bit - 8) = bit by omega]

private theorem readU16_writeU16_disjoint (m : Mem) (a1 a2 : BitVec 64) (v : BitVec 16)
    (h : ∀ i j : Nat, i < 2 → j < 2 → a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j) :
    readU16 (writeU16 m a2 v) a1 = readU16 m a1 := by
  have hb0 : writeU16 m a2 v a1 = m a1 :=
    writeU16_outside m a1 a2 v (fun j hj => by simpa [BitVec.add_zero] using h 0 j (by decide) hj)
  have hb1 : writeU16 m a2 v (a1 + 1#64) = m (a1 + 1#64) :=
    writeU16_outside m (a1 + 1#64) a2 v (fun j hj => h 1 j (by decide) hj)
  unfold readU16
  rw [hb0, hb1]

private theorem readU16Nat_writeU16_same (m : Mem) (base : BitVec 64) (idx : Nat) (v : BitVec 16) :
    readU16Nat (writeU16 m (base + BitVec.ofNat 64 (2 * idx)) v) base idx = v.toNat := by
  unfold readU16Nat
  rw [readU16_writeU16_same]

private theorem readU16Nat_writeU16_other (m : Mem) (base : BitVec 64)
    {i j : Nat} (hi : i < 512) (hj : j < 512) (hne : i ≠ j) (v : BitVec 16) :
    readU16Nat (writeU16 m (base + BitVec.ofNat 64 (2 * j)) v) base i = readU16Nat m base i := by
  unfold readU16Nat
  rw [readU16_writeU16_disjoint]
  intro a b ha hb
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)

private theorem extract16_ofNat_toNat (n : Nat) (hn : n < 65536) :
    (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 n)).toNat = n := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 16)]

private theorem extract16_toNat_of_lt (x : BitVec 64) (hx : x.toNat < 65536) :
    (BitVec.extractLsb' 0 16 x).toNat = x.toNat := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt hx

private theorem zext64_u16_toNat (v : BitVec 16) :
    (BitVec.zeroExtend 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := v.isLt; omega)

private theorem readU16_zext64_eq (m : Mem) (base : BitVec 64) (idx : Nat) :
    BitVec.zeroExtend 64 (readU16 m (base + BitVec.ofNat 64 (2 * idx))) =
      BitVec.ofNat 64 (readU16Nat m base idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [zext64_u16_toNat, BitVec.toNat_ofNat]
  unfold readU16Nat
  exact (Nat.mod_eq_of_lt (by have := (readU16 m (base + BitVec.ofNat 64 (2 * idx))).isLt; omega)).symm

private theorem evalSW_forLoop_eq (countSlot iterSlot : Nat) (body : StoreWorldStmt)
    (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.forLoop countSlot iterSlot body) e w =
      evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] body e0 w0
        (updateSlot e1 iterSlot (i + 1#64), w1))
        0 (e countSlot).toNat (updateSlot e iterSlot 0#64) w := rfl

private theorem exists_prod_eq {α β : Type} : ∀ p : α × β, ∃ a b, p = (a, b)
  | (a, b) => ⟨a, b, rfl⟩

private theorem evalSWForIter_succ_body (body : StoreWorldStmt) (iterSlot base k : Nat)
    (e : SlotEnv) (w : World) (e1 : SlotEnv) (w1 : World)
    (h1 : evalStoreWorldStmt [] body e w = (e1, w1)) :
    evalSWForIter (fun i e0 w0 =>
      let (e', w') := evalStoreWorldStmt [] body e0 w0
      (updateSlot e' iterSlot (i + 1#64), w')) base (k + 1) e w =
    evalSWForIter (fun i e0 w0 =>
      let (e', w') := evalStoreWorldStmt [] body e0 w0
      (updateSlot e' iterSlot (i + 1#64), w')) (base + 1) k
      (updateSlot e1 iterSlot (BitVec.ofNat 64 base + 1#64)) w1 := by
  simp only [evalSWForIter, h1]

private theorem bv64_shl1_and255 (idx : Nat) (hidx : idx < 128) :
    (BitVec.ofNat 64 idx <<< ((1#64 : BitVec 64).toNat % 64)) &&& 255#64 =
      BitVec.ofNat 64 (2 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
  have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [h1, h255, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : 2 * idx < 2 ^ 64)]
  omega

private theorem bv64_shl1_and511 (idx : Nat) (hidx : idx < 256) :
    (BitVec.ofNat 64 idx <<< ((1#64 : BitVec 64).toNat % 64)) &&& 511#64 =
      BitVec.ofNat 64 (2 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
  have h511 : (511#64 : BitVec 64).toNat = 2 ^ 9 - 1 := rfl
  rw [h1, h511, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 < 2 ^ 9),
      Nat.mod_eq_of_lt (by omega : 2 * idx < 2 ^ 64)]
  omega

private theorem bv64_shl2_and511 (pi : Nat) (hpi : pi < 128) :
    (BitVec.ofNat 64 pi <<< ((2#64 : BitVec 64).toNat % 64)) &&& 511#64 =
      BitVec.ofNat 64 (2 * (2 * pi)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  have h511 : (511#64 : BitVec 64).toNat = 2 ^ 9 - 1 := rfl
  rw [h2, h511, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pi < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : pi * 2 ^ 2 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : pi * 2 ^ 2 < 2 ^ 9),
      Nat.mod_eq_of_lt (by omega : 2 * (2 * pi) < 2 ^ 64)]
  omega

private theorem bv64_shl2_add2_and511 (pi : Nat) (hpi : pi < 128) :
    ((BitVec.ofNat 64 pi <<< ((2#64 : BitVec 64).toNat % 64)) + 2#64) &&& 511#64 =
      BitVec.ofNat 64 (2 * (2 * pi + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  have h2v : (2#64 : BitVec 64).toNat = 2 := rfl
  have h511 : (511#64 : BitVec 64).toNat = 2 ^ 9 - 1 := rfl
  rw [h2, h2v, h511, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pi < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : pi * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pi * 2 ^ 2 + 2 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : pi * 2 ^ 2 + 2 < 2 ^ 9),
      Nat.mod_eq_of_lt (by omega : 2 * (2 * pi + 1) < 2 ^ 64)]
  omega

private theorem powModQ_lt_q (b e : Nat) : powModQ b e < q := by
  cases e with
  | zero => unfold powModQ q; decide
  | succ k => unfold powModQ; exact Nat.mod_lt _ (by unfold q; decide)

private theorem powModQ_add (b a c : Nat) :
    powModQ b (a + c) = (powModQ b a * powModQ b c) % q := by
  induction c with
  | zero =>
    simp only [Nat.add_zero, powModQ, Nat.mul_one]
    exact (Nat.mod_eq_of_lt (powModQ_lt_q b a)).symm
  | succ k ih =>
    rw [← Nat.add_assoc, powModQ, ih]
    simp only [powModQ]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem fips203Gamma_eq_sq_mul_17 (i : Nat) :
    (((fips203Zeta i * fips203Zeta i) % q) * 17) % q = fips203Gamma i := by
  unfold fips203Zeta fips203Gamma
  have hsq : (powModQ zeta (bitRev7 i) * powModQ zeta (bitRev7 i)) % q =
      powModQ zeta (bitRev7 i + bitRev7 i) := (powModQ_add zeta (bitRev7 i) (bitRev7 i)).symm
  rw [hsq, show bitRev7 i + bitRev7 i = 2 * bitRev7 i by omega]
  rfl

private theorem bitRev7_lt (k : Nat) : bitRev7 k < 128 := by
  unfold bitRev7; omega

private theorem bvAddModQ_eq (a b : Nat) (ha : a < q) (hb : b < q) :
    let s := BitVec.ofNat 64 a + BitVec.ofNat 64 b
    let ge : BitVec 64 := if BitVec.ule 3329#64 s then 1#64 else 0#64
    s - ge * 3329#64 = BitVec.ofNat 64 ((a + b) % q) := by
  dsimp only
  unfold q at *
  have hs : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64)]
  have hule : BitVec.ule 3329#64 (BitVec.ofNat 64 a + BitVec.ofNat 64 b) = decide (3329 ≤ a + b) := by
    simp only [BitVec.ule, hs]; rfl
  rw [hule]
  by_cases hge : 3329 ≤ a + b
  · simp only [decide_eq_true hge, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    have h1q : (1#64 * 3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [h1q]; omega
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    have h0q : (0#64 * 3329#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]; omega

private theorem bvSubModQ_eq (a b : Nat) (ha : a < q) (hb : b < q) :
    let d := (BitVec.ofNat 64 a + 3329#64) - BitVec.ofNat 64 b
    let ge : BitVec 64 := if BitVec.ule 3329#64 d then 1#64 else 0#64
    d - ge * 3329#64 = BitVec.ofNat 64 ((a + q - b) % q) := by
  dsimp only
  unfold q at *
  have hd : ((BitVec.ofNat 64 a + 3329#64) - BitVec.ofNat 64 b).toNat = a + 3329 - b := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hq : (3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [hq, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + 3329 < 2 ^ 64)]
    omega
  have hule : BitVec.ule 3329#64 ((BitVec.ofNat 64 a + 3329#64) - BitVec.ofNat 64 b) =
      decide (3329 ≤ a + 3329 - b) := by
    simp only [BitVec.ule, hd]; rfl
  rw [hule]
  by_cases hge : 3329 ≤ a + 3329 - b
  · simp only [decide_eq_true hge, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hd, BitVec.toNat_ofNat]
    have h1q : (1#64 * 3329#64 : BitVec 64).toNat = 3329 := rfl
    rw [h1q]; omega
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hd, BitVec.toNat_ofNat]
    have h0q : (0#64 * 3329#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]; omega

private theorem bvBarrettReduce_ofNat_eq (x : Nat) (hx : x < 2 ^ 28) :
    bvBarrettReduce (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % q) := by
  have hto : (BitVec.ofNat 64 x).toNat = x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [bvBarrettReduce_eq (BitVec.ofNat 64 x) (by rw [hto]; exact hx), hto, barrettReduce_mod_eq x hx]

/-! ============================================================================
    SECTION 7: Universal Algebraic Equivalence of Table Generation (BitRev7 Zeta),
               `op = 3` (`MultiplyNTTs` / `BaseCaseMultiply`), `op = 1` (`Forward NTT`),
               & `op = 2` (`Inverse NTT`) on the 7,171-Byte x86-64 Binary
    ============================================================================ -/

private theorem kemPowLoop_step (ctx io : BitVec 64) (m : Nat) (hm : m < 128)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h40 : e 40 = BitVec.ofNat 64 m) (h39 : e 39 = BitVec.ofNat 64 (powModQ zeta m)) :
    let res := evalStoreWorldStmt [] kemPowLoopBody e w
    KemInv ctx io res.1 ∧
    res.1 39 = BitVec.ofNat 64 (powModQ zeta (m + 1)) ∧
    res.2.mem = writeU16 w.mem (ctx + BitVec.ofNat 64 (2 * m))
      (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 (powModQ zeta m))) := by
  have hinv' : KemInv ctx io (evalStoreWorldStmt [] kemPowLoopBody e w).1 :=
    kemInv_preserved kemPowLoopBody (by decide) e w hinv
  have hpwLt : powModQ zeta m < q := powModQ_lt_q zeta m
  have hmul : BitVec.ofNat 64 (powModQ zeta m) * 17#64 = BitVec.ofNat 64 (powModQ zeta m * 17) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    unfold q at hpwLt
    rw [Nat.mod_eq_of_lt (by omega : powModQ zeta m < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 17 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : powModQ zeta m * 17 < 2 ^ 64)]
  have hbar : bvBarrettReduce (BitVec.ofNat 64 (powModQ zeta m * 17)) =
      BitVec.ofNat 64 (powModQ zeta (m + 1)) := by
    have hlt28 : powModQ zeta m * 17 < 2 ^ 28 := by unfold q at hpwLt; omega
    exact bvBarrettReduce_ofNat_eq (powModQ zeta m * 17) hlt28
  refine ⟨hinv', ?_, ?_⟩
  · simp only [kemPowLoopBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s13, hinv.s14, hinv.s24, hinv.s26, h39, hmul]
    exact hbar
  · simp only [kemPowLoopBody, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s0, hinv.s5, hinv.s23, h40, h39, bv64_shl1_and255 m hm]

private theorem kemPowLoop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 128 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 40 = BitVec.ofNat 64 base →
      e 39 = BitVec.ofNat 64 (powModQ zeta base) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemPowLoopBody e0 w0
        (updateSlot e1 40 (i + 1#64), w1)) base k e w
      KemInv ctx io res.1 ∧
      (∀ idx : Nat, base ≤ idx → idx < base + k →
        readU16Nat res.2.mem ctx idx = powModQ zeta idx) ∧
      (∀ addr : BitVec 64,
        (∀ idx : Nat, base ≤ idx → idx < base + k → ∀ j : Nat, j < 2 →
          addr ≠ ctx + BitVec.ofNat 64 (2 * idx + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hlim e w hinv h40 h39
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemPowLoopBody e w)
    rw [evalSWForIter_succ_body kemPowLoopBody 40 base k e w e1 w1 hstepEq]
    have hstep := kemPowLoop_step ctx io base (by omega) e w hinv h40 h39
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h39_1, hmem1⟩
    have hnext40 : updateSlot e1 40 (BitVec.ofNat 64 base + 1#64) 40 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnext39 : updateSlot e1 40 (BitVec.ofNat 64 base + 1#64) 39 = BitVec.ofNat 64 (powModQ zeta (base + 1)) := by
      rw [updateSlot_ne (by decide)]; exact h39_1
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 40 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide)) hnext40 hnext39
    rcases hrec with ⟨hinv2, hvals2, hout2⟩
    refine ⟨hinv2, ?_, ?_⟩
    · intro idx hlo hhi
      by_cases heq : idx = base
      · subst idx
        have hb0 : (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] kemPowLoopBody e0 w0
            (updateSlot e1 40 (i + 1#64), w1)) (base + 1) k
            (updateSlot e1 40 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
            (ctx + BitVec.ofNat 64 (2 * base)) =
            w1.mem (ctx + BitVec.ofNat 64 (2 * base)) := by
          apply hout2
          intro idx' h1 h2 j hj
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb1 : (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] kemPowLoopBody e0 w0
            (updateSlot e1 40 (i + 1#64), w1)) (base + 1) k
            (updateSlot e1 40 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
            (ctx + BitVec.ofNat 64 (2 * base) + 1#64) =
            w1.mem (ctx + BitVec.ofNat 64 (2 * base) + 1#64) := by
          apply hout2
          intro idx' h1 h2 j hj
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        unfold readU16Nat readU16
        rw [hb0, hb1]
        change (readU16 w1.mem (ctx + BitVec.ofNat 64 (2 * base))).toNat = powModQ zeta base
        rw [hmem1, readU16_writeU16_same, extract16_ofNat_toNat]
        have := powModQ_lt_q zeta base; unfold q at this; omega
      · exact hvals2 idx (by omega) (by omega)
    · intro addr hout
      rw [hout2 addr (fun idx' h1 h2 j hj => hout idx' (by omega) (by omega) j hj)]
      rw [hmem1]
      apply writeU16_outside
      intro j hj
      rw [bv64_add_ofNat_assoc]
      exact hout base (by omega) (by omega) j hj

private theorem bvBitRev7_eq (k : Nat) (hk : k < 128) :
    let kv := BitVec.ofNat 64 k
    let s0 := (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64)
    let s1 := ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64)
    let s2 := ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64)
    let s3 := ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64)
    let s4 := ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64)
    let s5 := ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64)
    let b6 := (kv >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64
    ((s0 ||| s1) ||| (s2 ||| s3)) ||| ((s4 ||| s5) ||| b6) = BitVec.ofNat 64 (bitRev7 k) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hbit : ∀ (sh sc : Nat), sh < 7 → sc < 7 →
      (((BitVec.ofNat 64 k >>> sh) &&& 1#64) <<< sc).toNat = ((k >>> sh) &&& 1) <<< sc := by
    intro sh sc hsh hsc
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    have hband : (k >>> sh) &&& 1 < 2 := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hpow : 2 ^ sc ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmulLe : ((k >>> sh) &&& 1) * 2 ^ sc ≤ 1 * 64 := Nat.mul_le_mul (by omega) hpow
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  have hb0 : ((BitVec.ofNat 64 k &&& 1#64) <<< 6).toNat = (k &&& 1) <<< 6 := by
    simpa using hbit 0 6 (by decide) (by decide)
  have hb6 : ((BitVec.ofNat 64 k >>> 6) &&& 1#64).toNat = (k >>> 6) &&& 1 := by
    simpa using hbit 6 0 (by decide) (by decide)
  have hmod : (BitVec.ofNat 64 (bitRev7 k)).toNat = bitRev7 k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := bitRev7_lt k; omega)
  rw [hmod]
  change ((((BitVec.ofNat 64 k &&& 1#64) <<< 6 ||| ((BitVec.ofNat 64 k >>> 1) &&& 1#64) <<< 5) |||
    (((BitVec.ofNat 64 k >>> 2) &&& 1#64) <<< 4 ||| ((BitVec.ofNat 64 k >>> 3) &&& 1#64) <<< 3)) |||
    ((((BitVec.ofNat 64 k >>> 4) &&& 1#64) <<< 2 ||| ((BitVec.ofNat 64 k >>> 5) &&& 1#64) <<< 1) |||
    ((BitVec.ofNat 64 k >>> 6) &&& 1#64))).toNat = bitRev7 k
  simp only [BitVec.toNat_or, hb0, hb6,
    hbit 1 5 (by decide) (by decide),
    hbit 2 4 (by decide) (by decide),
    hbit 3 3 (by decide) (by decide),
    hbit 4 2 (by decide) (by decide),
    hbit 5 1 (by decide) (by decide)]
  unfold bitRev7
  have hbit_eq : ∀ (n sh : Nat), ((n >>> sh) &&& 1) = (n / 2 ^ sh) % 2 := fun n sh => by
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hor_add : ∀ (b y p : Nat), b < 2 → y < 2 ^ p → (b <<< p) ||| y = b * 2 ^ p + y := by
    intro b y p hb hy
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.one_mul]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hi : i < p
      · have hnot : ¬(p ≤ i) := by omega
        have hpow : 2 ^ p = 2 ^ i * 2 ^ (p - i) := by rw [← Nat.pow_add, show i + (p - i) = p by omega]
        have hdiv : (2 ^ p + y) / 2 ^ i = 2 ^ (p - i) + y / 2 ^ i := by
          rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
        have heven : 2 ^ (p - i) % 2 = 0 := by
          have : 2 ^ (p - i) = 2 ^ (p - i - 1) * 2 := by
            rw [← Nat.pow_succ, show (p - i - 1).succ = p - i by omega]
          rw [this]; omega
        simp [hnot, hdiv, Nat.add_mod, heven]
      · by_cases heq : i = p
        · subst heq
          have hdiv : (2 ^ i + y) / 2 ^ i = 1 := by
            rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hy]
          have hzero : y / 2 ^ i = 0 := Nat.div_eq_of_lt hy
          simp [hdiv, hzero]
        · have hgt : p < i := by omega
          have h2p : 2 ^ (p + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hsumLt : 2 ^ p + y < 2 ^ i := by rw [Nat.pow_succ] at h2p; omega
          have hdiv1 : (2 ^ p + y) / 2 ^ i = 0 := Nat.div_eq_of_lt hsumLt
          have hdiv2 : y / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          have hsh : 1 / 2 ^ (i - p) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          simp [show p ≤ i by omega, hdiv1, hdiv2, hsh]
  have hb0' : (k &&& 1) = k % 2 := by simp
  have hb1' : ((k >>> 1) &&& 1) = (k / 2) % 2 := hbit_eq k 1
  have hb2' : ((k >>> 2) &&& 1) = (k / 4) % 2 := hbit_eq k 2
  have hb3' : ((k >>> 3) &&& 1) = (k / 8) % 2 := hbit_eq k 3
  have hb4' : ((k >>> 4) &&& 1) = (k / 16) % 2 := hbit_eq k 4
  have hb5' : ((k >>> 5) &&& 1) = (k / 32) % 2 := hbit_eq k 5
  have hb6' : ((k >>> 6) &&& 1) = (k / 64) % 2 := hbit_eq k 6
  rw [hb0', hb1', hb2', hb3', hb4', hb5', hb6']
  simp only [Nat.or_assoc]
  rw [hor_add _ _ 1 (by omega) (by omega),
      hor_add _ _ 2 (by omega) (by omega),
      hor_add _ _ 3 (by omega) (by omega),
      hor_add _ _ 4 (by omega) (by omega),
      hor_add _ _ 5 (by omega) (by omega),
      hor_add _ _ 6 (by omega) (by omega)]
  omega

private theorem kemZetaBitRevLeftA1_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) (h50 : e 50 = kv) :
    let res := evalStoreWorldStmt [] kemZetaSA1 e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = kv ∧
    res.1 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 53 = kv >>> ((1#64 : BitVec 64).toNat % 64) := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaSA1 (by decide) e w hinv, rfl, ?_, ?_, ?_⟩ <;>
  · simp only [kemZetaSA1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s10, h50]

private theorem kemZetaBitRevLeftA2_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) (h50 : e 50 = kv)
    (h52 : e 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h53 : e 53 = kv >>> ((1#64 : BitVec 64).toNat % 64)) :
    let res := evalStoreWorldStmt [] kemZetaSA2 e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = kv ∧
    res.1 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 57 = (kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64 := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaSA2 (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [kemZetaSA2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s6, hinv.s9, h50, h52, h53]

private theorem kemZetaBitRevLeftB_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) (h50 : e 50 = kv)
    (h52 : e 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h55 : e 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h57 : e 57 = (kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) :
    let res := evalStoreWorldStmt [] kemZetaSB e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = kv ∧
    res.1 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 58 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64) ∧
    res.1 61 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64) := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaSB (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [kemZetaSB, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s7, hinv.s8, h50, h52, h55, h57]

private theorem kemZetaBitRevLeftC_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) (h50 : e 50 = kv)
    (h52 : e 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h55 : e 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h58 : e 58 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64))
    (h61 : e 61 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64)) :
    let res := evalStoreWorldStmt [] kemZetaSC e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = kv ∧
    res.1 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 58 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64) ∧
    res.1 61 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64) ∧
    res.1 64 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64) ∧
    res.1 65 = kv >>> ((5#64 : BitVec 64).toNat % 64) := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaSC (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [kemZetaSC, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s6, hinv.s8, hinv.s9, h50, h52, h55, h58, h61]

private theorem kemZetaBitRevRightTop1_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) (h50 : e 50 = kv)
    (h52 : e 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h55 : e 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h58 : e 58 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64))
    (h61 : e 61 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64))
    (h64 : e 64 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64))
    (h65 : e 65 = kv >>> ((5#64 : BitVec 64).toNat % 64)) :
    let res := evalStoreWorldStmt [] kemZetaST1 e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = kv ∧
    res.1 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 58 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64) ∧
    res.1 61 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64) ∧
    res.1 64 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64) ∧
    res.1 67 = ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64) ∧
    res.1 69 = (kv >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64 := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaST1 (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [kemZetaST1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s10, h50, h52, h55, h58, h61, h64, h65]

private theorem kemZetaBitRevRightTop2_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) (h50 : e 50 = kv)
    (h52 : e 52 = (kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h55 : e 55 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h58 : e 58 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64))
    (h61 : e 61 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64))
    (h64 : e 64 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64))
    (h67 : e 67 = ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64))
    (h69 : e 69 = (kv >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64) :
    let res := evalStoreWorldStmt [] kemZetaST2 e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = kv ∧
    res.1 69 = (kv >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64 ∧
    res.1 72 = (((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64)) |||
               (((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64)) ∧
    res.1 73 = (((kv &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64)) |||
                (((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))) |||
               ((((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64)) |||
                (((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64))) := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaST2 (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [kemZetaST2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h50, h52, h55, h58, h61, h64, h67, h69]

private theorem kemZetaBitRevRightBot1_exact (ctx io : BitVec 64) (k : Nat)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e) (h50 : e 50 = BitVec.ofNat 64 k)
    (hbr : e 73 ||| (e 72 ||| e 69) = BitVec.ofNat 64 (bitRev7 k)) :
    let res := evalStoreWorldStmt [] kemZetaSB1 e w
    KemInv ctx io res.1 ∧ res.2 = w ∧ res.1 50 = BitVec.ofNat 64 k ∧
    res.1 77 = BitVec.ofNat 64 (2 * bitRev7 k) := by
  dsimp only
  refine ⟨kemInv_preserved kemZetaSB1 (by decide) e w hinv, rfl, ?_, ?_⟩
  · simp only [kemZetaSB1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h50]
  · simp only [kemZetaSB1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s23, hbr, bv64_shl1_and255 (bitRev7 k) (bitRev7_lt k)]

private theorem kemZetaBitRevRightBot2_exact (ctx io : BitVec 64) (k : Nat) (hk : k < 128)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h50 : e 50 = BitVec.ofNat 64 k)
    (h77 : e 77 = BitVec.ofNat 64 (2 * bitRev7 k))
    (hpow : ∀ m : Nat, m < 128 → readU16Nat w.mem ctx m = powModQ zeta m) :
    (evalStoreWorldStmt [] kemZetaSB2 e w).2.mem =
      writeU16 w.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * k))
        (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 (fips203Zeta k))) := by
  simp only [kemZetaSB2, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, readLoadWidth, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hinv.s0, hinv.s5, hinv.s23, hinv.s28, h50, h77,
    bv64_shl1_and255 k hk, readU16_zext64_eq, hpow (bitRev7 k) (bitRev7_lt k)]
  rfl

private theorem kemZetaLoop_step (ctx io : BitVec 64) (k : Nat) (hk : k < 128)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h50 : e 50 = BitVec.ofNat 64 k)
    (hpow : ∀ m : Nat, m < 128 → readU16Nat w.mem ctx m = powModQ zeta m) :
    let res := evalStoreWorldStmt [] kemZetaLoopBody e w
    KemInv ctx io res.1 ∧
    res.2.mem = writeU16 w.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * k))
      (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 (fips203Zeta k))) := by
  have hinv' : KemInv ctx io (evalStoreWorldStmt [] kemZetaLoopBody e w).1 :=
    kemInv_preserved kemZetaLoopBody (by decide) e w hinv
  refine ⟨hinv', ?_⟩
  unfold kemZetaLoopBody kemZetaBitRevLeft kemZetaBitRevRightTop kemZetaBitRevRightBot
  simp only [evalSW_pair_eq]
  have hA1 := kemZetaBitRevLeftA1_exact ctx io (BitVec.ofNat 64 k) e w hinv h50
  dsimp only at hA1; rcases hA1 with ⟨hinvA1, hwA1, h50A1, h52A1, h53A1⟩; rw [hwA1]
  have hA2 := kemZetaBitRevLeftA2_exact ctx io (BitVec.ofNat 64 k) _ w hinvA1 h50A1 h52A1 h53A1
  dsimp only at hA2; rcases hA2 with ⟨hinvA2, hwA2, h50A2, h52A2, h55A2, h57A2⟩; rw [hwA2]
  have hB := kemZetaBitRevLeftB_exact ctx io (BitVec.ofNat 64 k) _ w hinvA2 h50A2 h52A2 h55A2 h57A2
  dsimp only at hB; rcases hB with ⟨hinvB, hwB, h50B, h52B, h55B, h58B, h61B⟩; rw [hwB]
  have hC := kemZetaBitRevLeftC_exact ctx io (BitVec.ofNat 64 k) _ w hinvB h50B h52B h55B h58B h61B
  dsimp only at hC; rcases hC with ⟨hinvC, hwC, h50C, h52C, h55C, h58C, h61C, h64C, h65C⟩; rw [hwC]
  have hT1 := kemZetaBitRevRightTop1_exact ctx io (BitVec.ofNat 64 k) _ w hinvC h50C h52C h55C h58C h61C h64C h65C
  dsimp only at hT1; rcases hT1 with ⟨hinvT1, hwT1, h50T1, h52T1, h55T1, h58T1, h61T1, h64T1, h67T1, h69T1⟩; rw [hwT1]
  have hT2 := kemZetaBitRevRightTop2_exact ctx io (BitVec.ofNat 64 k) _ w hinvT1 h50T1 h52T1 h55T1 h58T1 h61T1 h64T1 h67T1 h69T1
  dsimp only at hT2; rcases hT2 with ⟨hinvT2, hwT2, h50T2, h69T2, h72T2, h73T2⟩; rw [hwT2]
  have hB1 := kemZetaBitRevRightBot1_exact ctx io k _ w hinvT2 h50T2
    (by rw [h73T2, h72T2, h69T2]; exact bvBitRev7_eq k hk)
  dsimp only at hB1; rcases hB1 with ⟨hinvB1, hwB1, h50B1, h77B1⟩; rw [hwB1]
  exact kemZetaBitRevRightBot2_exact ctx io k hk _ w hinvB1 h50B1 h77B1 hpow

private theorem kemZetaLoop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 128 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 50 = BitVec.ofNat 64 base →
      (∀ m : Nat, m < 128 → readU16Nat w.mem ctx m = powModQ zeta m) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemZetaLoopBody e0 w0
        (updateSlot e1 50 (i + 1#64), w1)) base k e w
      KemInv ctx io res.1 ∧
      (∀ idx : Nat, base ≤ idx → idx < base + k →
        readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      (∀ addr : BitVec 64,
        (∀ idx : Nat, base ≤ idx → idx < base + k → ∀ j : Nat, j < 2 →
          addr ≠ (ctx + 256#64) + BitVec.ofNat 64 (2 * idx + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hlim e w hinv h50 hpow
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemZetaLoopBody e w)
    rw [evalSWForIter_succ_body kemZetaLoopBody 50 base k e w e1 w1 hstepEq]
    have hstep := kemZetaLoop_step ctx io base (by omega) e w hinv h50 hpow
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, hmem1⟩
    have hpow1 : ∀ m : Nat, m < 128 → readU16Nat w1.mem ctx m = powModQ zeta m := by
      intro m hm
      rw [← hpow m hm]
      unfold readU16Nat
      rw [hmem1, readU16_writeU16_disjoint]
      intro a b ha hb
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
      exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    have hnext50 : updateSlot e1 50 (BitVec.ofNat 64 base + 1#64) 50 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 50 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide)) hnext50 hpow1
    rcases hrec with ⟨hinv2, hvals2, hout2⟩
    refine ⟨hinv2, ?_, ?_⟩
    · intro idx hlo hhi
      by_cases heq : idx = base
      · subst idx
        have hb0 : (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] kemZetaLoopBody e0 w0
            (updateSlot e1 50 (i + 1#64), w1)) (base + 1) k
            (updateSlot e1 50 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
            ((ctx + 256#64) + BitVec.ofNat 64 (2 * base)) =
            w1.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * base)) := by
          apply hout2
          intro idx' h1 h2 j hj
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb1 : (evalSWForIter (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] kemZetaLoopBody e0 w0
            (updateSlot e1 50 (i + 1#64), w1)) (base + 1) k
            (updateSlot e1 50 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
            ((ctx + 256#64) + BitVec.ofNat 64 (2 * base) + 1#64) =
            w1.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * base) + 1#64) := by
          apply hout2
          intro idx' h1 h2 j hj
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        unfold readU16Nat readU16
        rw [hb0, hb1]
        change (readU16 w1.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * base))).toNat = fips203Zeta base
        rw [hmem1, readU16_writeU16_same, extract16_ofNat_toNat]
        unfold fips203Zeta; have := powModQ_lt_q zeta (bitRev7 base); unfold q at this; omega
      · exact hvals2 idx (by omega) (by omega)
    · intro addr hout
      rw [hout2 addr (fun idx' h1 h2 j hj => hout idx' (by omega) (by omega) j hj)]
      rw [hmem1]
      apply writeU16_outside
      intro j hj
      rw [bv64_add_ofNat_assoc]
      exact hout base (by omega) (by omega) j hj

private theorem sw_pair_elim {P Q : SlotEnv → World → Prop}
    (p : SlotEnv × World) (hp : P p.1 p.2) (h : ∀ e w, P e w → Q e w) : Q p.1 p.2 :=
  h p.1 p.2 hp

private theorem evalSW_pair_elim (s1 s2 : StoreWorldStmt) (e : SlotEnv) (w : World)
    (P Q : SlotEnv → World → Prop)
    (h1 : P (evalStoreWorldStmt [] s1 e w).1 (evalStoreWorldStmt [] s1 e w).2)
    (h2 : ∀ e1 w1, P e1 w1 → Q (evalStoreWorldStmt [] s2 e1 w1).1 (evalStoreWorldStmt [] s2 e1 w1).2) :
    Q (evalStoreWorldStmt [] (.pair s1 s2) e w).1 (evalStoreWorldStmt [] (.pair s1 s2) e w).2 :=
  h2 _ _ h1

private theorem evalSW_forLoop_elim (countSlot iterSlot : Nat) (body : StoreWorldStmt)
    (e : SlotEnv) (w : World) (n : Nat) (hn : (e countSlot).toNat = n)
    (P : SlotEnv → World → Prop)
    (h : ∀ m : Nat, m = n →
      P (evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 iterSlot (i + 1#64), w1)) 0 m (updateSlot e iterSlot 0#64) w).1
        (evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 iterSlot (i + 1#64), w1)) 0 m (updateSlot e iterSlot 0#64) w).2) :
    P (evalStoreWorldStmt [] (.forLoop countSlot iterSlot body) e w).1
      (evalStoreWorldStmt [] (.forLoop countSlot iterSlot body) e w).2 :=
  h (e countSlot).toNat hn

private theorem kemTableBody_exact (ctx io : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : KemInv ctx io e) :
    let res := evalStoreWorldStmt [] kemTableBody e w
    KemInv ctx io res.1 ∧
    (∀ k : Nat, k < 128 → readU16Nat res.2.mem (ctx + 256#64) k = fips203Zeta k) ∧
    (∀ addr : BitVec 64,
      (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) →
      res.2.mem addr = w.mem addr) := by
  dsimp only
  unfold kemTableBody
  apply evalSW_pair_elim (.copy 39 5) (.pair (.forLoop 16 40 kemPowLoopBody) (.forLoop 16 50 kemZetaLoopBody)) e w
    (fun e0 w0 => KemInv ctx io e0 ∧ e0 39 = BitVec.ofNat 64 (powModQ zeta 0) ∧ w0 = w)
    (fun eR wR => KemInv ctx io eR ∧
      (∀ k : Nat, k < 128 → readU16Nat wR.mem (ctx + 256#64) k = fips203Zeta k) ∧
      (∀ addr : BitVec 64,
        (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) →
        wR.mem addr = w.mem addr))
  · refine ⟨kemInv_update_fresh hinv (by decide), ?_, rfl⟩
    simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, hinv.s5]; rfl
  · intro e0 w0 ⟨hinv0, h39_0, hw0⟩
    subst w0
    apply evalSW_pair_elim (.forLoop 16 40 kemPowLoopBody) (.forLoop 16 50 kemZetaLoopBody) e0 w
      (fun e1 w1 => KemInv ctx io e1 ∧
        (∀ m : Nat, m < 128 → readU16Nat w1.mem ctx m = powModQ zeta m) ∧
        (∀ addr : BitVec 64,
          (∀ off : Nat, off < 256 → addr ≠ ctx + BitVec.ofNat 64 off) →
          w1.mem addr = w.mem addr))
      (fun eR wR => KemInv ctx io eR ∧
        (∀ k : Nat, k < 128 → readU16Nat wR.mem (ctx + 256#64) k = fips203Zeta k) ∧
        (∀ addr : BitVec 64,
          (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) →
          wR.mem addr = w.mem addr))
    · refine evalSW_forLoop_elim 16 40 kemPowLoopBody e0 w 128 (by rw [hinv0.s16]; rfl)
        (fun e1 w1 => KemInv ctx io e1 ∧
          (∀ m : Nat, m < 128 → readU16Nat w1.mem ctx m = powModQ zeta m) ∧
          (∀ addr : BitVec 64,
            (∀ off : Nat, off < 256 → addr ≠ ctx + BitVec.ofNat 64 off) →
            w1.mem addr = w.mem addr)) (fun n hn => ?_)
      have hrec := kemPowLoop_iter ctx io 0 n (by omega)
        (updateSlot e0 40 0#64) w
        (kemInv_update_fresh hinv0 (by decide)) rfl (by rw [updateSlot_ne (by decide)]; exact h39_0)
      rcases hrec with ⟨hi1, hv1, ho1⟩
      refine ⟨hi1, fun m hm => hv1 m (by omega) (by omega), fun addr ha => ?_⟩
      exact ho1 addr (fun idx _ h2 j hj => ha (2 * idx + j) (by omega))
    · intro e1 w1 ⟨hinv1, hpow1, hout1⟩
      refine evalSW_forLoop_elim 16 50 kemZetaLoopBody e1 w1 128 (by rw [hinv1.s16]; rfl)
        (fun eR wR => KemInv ctx io eR ∧
          (∀ k : Nat, k < 128 → readU16Nat wR.mem (ctx + 256#64) k = fips203Zeta k) ∧
          (∀ addr : BitVec 64,
            (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) →
            wR.mem addr = w.mem addr)) (fun n hn => ?_)
      have hrec2 := kemZetaLoop_iter ctx io 0 n (by omega)
        (updateSlot e1 50 0#64) w1
        (kemInv_update_fresh hinv1 (by decide)) rfl hpow1
      rcases hrec2 with ⟨hi2, hv2, ho2⟩
      refine ⟨hi2, fun k hk => hv2 k (by omega) (by omega), fun addr ha => ?_⟩
      rw [ho2 addr (fun idx _ h2 j hj => by
        rw [bv64_add_ofNat_assoc]; exact ha (256 + (2 * idx + j)) (by omega))]
      exact hout1 addr (fun off hoff => ha off (by omega))

/-! ### Universal Algebraic Equivalence of `op = 3` (`MultiplyNTTs` / `BaseCaseMultiply`) -/

private theorem kemOp3Loop_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 1536)
    (pi : Nat) (hpi : pi < 128)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h166 : e 166 = BitVec.ofNat 64 pi)
    (hzeta : ∀ k : Nat, k < 128 → readU16Nat w.mem (ctx + 256#64) k = fips203Zeta k)
    (hfa0 : readU16Nat w.mem io (2 * pi) < q)
    (hfa1 : readU16Nat w.mem io (2 * pi + 1) < q)
    (hgb0 : readU16Nat w.mem (io + 512#64) (2 * pi) < q)
    (hgb1 : readU16Nat w.mem (io + 512#64) (2 * pi + 1) < q) :
    let res := evalStoreWorldStmt [] kemOp3LoopBody e w
    let (c0, c1) := baseCaseMultiply
      (readU16Nat w.mem io (2 * pi)) (readU16Nat w.mem io (2 * pi + 1))
      (readU16Nat w.mem (io + 512#64) (2 * pi)) (readU16Nat w.mem (io + 512#64) (2 * pi + 1))
      (fips203Gamma pi)
    KemInv ctx io res.1 ∧
    res.2.mem = writeU16
      (writeU16 w.mem ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * pi)))
        (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 c0)))
      ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * pi + 1)))
      (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 c1)) := by
  have _ := hdisj
  have hinv' : KemInv ctx io (evalStoreWorldStmt [] kemOp3LoopBody e w).1 :=
    kemInv_preserved kemOp3LoopBody (by decide) e w hinv
  dsimp only
  refine ⟨hinv', ?_⟩
  let z := fips203Zeta pi
  have hzLt : z < q := powModQ_lt_q zeta (bitRev7 pi)
  let a0 := readU16Nat w.mem io (2 * pi)
  let a1 := readU16Nat w.mem io (2 * pi + 1)
  let b0 := readU16Nat w.mem (io + 512#64) (2 * pi)
  let b1 := readU16Nat w.mem (io + 512#64) (2 * pi + 1)
  have hbmul : ∀ x y : Nat, x < q → y < q →
      BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
    intro x y hx hy; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hxy : x * y < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) (by unfold q; decide)
    unfold q at hx hy
    rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
        Nat.mod_eq_of_lt hxy]
  have hbadd : ∀ x y : Nat, x < q * q → y < q * q →
      BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
    intro x y hx hy; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold q at hx hy
    rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : x + y < 2 ^ 64)]
  have hzSqBar : bvBarrettReduce (BitVec.ofNat 64 (z * z)) = BitVec.ofNat 64 ((z * z) % q) :=
    bvBarrettReduce_ofNat_eq (z * z) (by unfold q at hzLt; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hzLt hzLt) (by decide))
  have hzSqLt : (z * z) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hgmMul : BitVec.ofNat 64 ((z * z) % q) * 17#64 = BitVec.ofNat 64 (((z * z) % q) * 17) :=
    hbmul ((z * z) % q) 17 hzSqLt (by unfold q; decide)
  have hgmBar : bvBarrettReduce (BitVec.ofNat 64 (((z * z) % q) * 17)) =
      BitVec.ofNat 64 (fips203Gamma pi) := by
    have hlt28 : ((z * z) % q) * 17 < 2 ^ 28 := by
      have hsq : (z * z) % q < 3329 := hzSqLt
      omega
    rw [bvBarrettReduce_ofNat_eq _ hlt28, fips203Gamma_eq_sq_mul_17 pi]
  have hgmLt : fips203Gamma pi < q := powModQ_lt_q zeta (2 * bitRev7 pi + 1)
  -- Step 1: kemOp3GammaA
  unfold kemOp3LoopBody
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  have hinv1 : KemInv ctx io (evalStoreWorldStmt [] kemOp3GammaA e w).1 :=
    kemInv_preserved kemOp3GammaA (by decide) e w hinv
  have h166_1 : (evalStoreWorldStmt [] kemOp3GammaA e w).1 166 = BitVec.ofNat 64 pi :=
    (evalSW_preserves_unwritten [] 166 kemOp3GammaA (by decide) e w).trans h166
  have hmem1 : (evalStoreWorldStmt [] kemOp3GammaA e w).2 = w := by
    simp only [kemOp3GammaA, evalStoreWorldStmt]
  have hA :
      let e1 := (evalStoreWorldStmt [] kemOp3GammaA e w).1
      e1 178 = BitVec.ofNat 64 (((z * z) % q) * 17) ∧
      e1 180 = (BitVec.ofNat 64 (((z * z) % q) * 17) * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64) := by
    dsimp only
    unfold kemOp3GammaA
    rw [evalSW_pair_eq]
    let gAL := StoreWorldStmt.pair
      (.pair (.binOp .shl 167 166 5) (.pair (.binOp .band 168 167 23) (.load .ram .u16 169 28 168)))
      (.pair (.pair (.binOp .mul 170 169 169) (.binOp .mul 171 170 26))
             (.pair (.binOp .shr 172 171 14) (.binOp .mul 173 172 24)))
    have hinvL : KemInv ctx io (evalStoreWorldStmt [] gAL e w).1 :=
      kemInv_preserved gAL (by decide) e w hinv
    have hzMul : BitVec.ofNat 64 (fips203Zeta pi) * BitVec.ofNat 64 (fips203Zeta pi) =
        BitVec.ofNat 64 (z * z) := hbmul z z hzLt hzLt
    have hL :
        let eL := (evalStoreWorldStmt [] gAL e w).1
        eL 170 = BitVec.ofNat 64 (z * z) ∧
        eL 173 = ((BitVec.ofNat 64 (z * z) * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64 := by
      simp only [gAL, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s5, hinv.s14, hinv.s23, hinv.s24, hinv.s26, hinv.s28,
        h166, bv64_shl1_and255 pi hpi, readU16_zext64_eq, hzeta pi hpi, hzMul]
      exact ⟨trivial, trivial⟩
    obtain ⟨eL, wL, hpL⟩ := exists_prod_eq (evalStoreWorldStmt [] gAL e w)
    rw [hpL] at hinvL hL ⊢
    dsimp only at hinvL hL ⊢
    rcases hL with ⟨h170, h173⟩
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinvL.s13, hinvL.s14, hinvL.s24, hinvL.s26, h170, h173]
    change (bvBarrettReduce (BitVec.ofNat 64 (z * z)) * 17#64 = _ ∧
            ((bvBarrettReduce (BitVec.ofNat 64 (z * z)) * 17#64) * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64) = _)
    rw [hzSqBar, hgmMul]
    exact ⟨rfl, rfl⟩
  obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp3GammaA e w)
  rw [hp1] at hinv1 h166_1 hmem1 hA ⊢
  dsimp only at hinv1 h166_1 hmem1 hA ⊢
  rcases hA with ⟨h178, h180⟩
  -- Step 2: kemOp3GammaBAndLoads
  have hinv2 : KemInv ctx io (evalStoreWorldStmt [] kemOp3GammaBAndLoads e1 w1).1 :=
    kemInv_preserved kemOp3GammaBAndLoads (by decide) e1 w1 hinv1
  have hmem2 : (evalStoreWorldStmt [] kemOp3GammaBAndLoads e1 w1).2 = w := by
    rw [hmem1]; simp only [kemOp3GammaBAndLoads, evalStoreWorldStmt]
  have hB :
      let e2 := (evalStoreWorldStmt [] kemOp3GammaBAndLoads e1 w1).1
      e2 185 = BitVec.ofNat 64 (fips203Gamma pi) ∧
      e2 187 = BitVec.ofNat 64 (2 * (2 * pi)) ∧
      e2 189 = BitVec.ofNat 64 (2 * (2 * pi + 1)) ∧
      e2 190 = BitVec.ofNat 64 a0 ∧
      e2 191 = BitVec.ofNat 64 a1 ∧
      e2 51  = BitVec.ofNat 64 b0 ∧
      e2 54  = BitVec.ofNat 64 b1 ∧
      e2 192 = BitVec.ofNat 64 (a1 * b1) := by
    simp only [kemOp3GammaBAndLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s1, hinv1.s6, hinv1.s22, hinv1.s24, hinv1.s29,
      h166_1, h178, h180, hmem1,
      bv64_shl2_and511 pi hpi, bv64_shl2_add2_and511 pi hpi, readU16_zext64_eq]
    refine ⟨?_, trivial, trivial, rfl, rfl, rfl, rfl, hbmul a1 b1 hfa1 hgb1⟩
    exact hgmBar
  obtain ⟨e2, w2, hp2⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp3GammaBAndLoads e1 w1)
  rw [hp2] at hinv2 hmem2 hB ⊢
  dsimp only at hinv2 hmem2 hB ⊢
  rcases hB with ⟨h185, h187, h189, h190, h191, h51, h54, h192⟩
  -- Step 3: kemOp3MulA1B1AndC0
  have hinv3 : KemInv ctx io (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 :=
    kemInv_preserved kemOp3MulA1B1AndC0 (by decide) e2 w2 hinv2
  have hmem3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).2 = w := by
    rw [hmem2]; simp only [kemOp3MulA1B1AndC0, evalStoreWorldStmt]
  have h187_3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 187 = BitVec.ofNat 64 (2 * (2 * pi)) :=
    (evalSW_preserves_unwritten [] 187 kemOp3MulA1B1AndC0 (by decide) e2 w2).trans h187
  have h189_3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 189 = BitVec.ofNat 64 (2 * (2 * pi + 1)) :=
    (evalSW_preserves_unwritten [] 189 kemOp3MulA1B1AndC0 (by decide) e2 w2).trans h189
  have h190_3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 190 = BitVec.ofNat 64 a0 :=
    (evalSW_preserves_unwritten [] 190 kemOp3MulA1B1AndC0 (by decide) e2 w2).trans h190
  have h191_3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 191 = BitVec.ofNat 64 a1 :=
    (evalSW_preserves_unwritten [] 191 kemOp3MulA1B1AndC0 (by decide) e2 w2).trans h191
  have h51_3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 51 = BitVec.ofNat 64 b0 :=
    (evalSW_preserves_unwritten [] 51 kemOp3MulA1B1AndC0 (by decide) e2 w2).trans h51
  have h54_3 : (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 54 = BitVec.ofNat 64 b1 :=
    (evalSW_preserves_unwritten [] 54 kemOp3MulA1B1AndC0 (by decide) e2 w2).trans h54
  let c0Raw := a0 * b0 + ((a1 * b1) % q) * fips203Gamma pi
  have ha1b1Bar : bvBarrettReduce (BitVec.ofNat 64 (a1 * b1)) = BitVec.ofNat 64 ((a1 * b1) % q) :=
    bvBarrettReduce_ofNat_eq (a1 * b1) (by
      unfold q at hfa1 hgb1
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hfa1 hgb1) (by decide))
  have ha1b1Lt : (a1 * b1) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hc0RawLt : c0Raw < 2 ^ 28 := by
    have h1 : a0 * b0 < q * q := Nat.mul_lt_mul'' hfa0 hgb0
    have h2 : ((a1 * b1) % q) * fips203Gamma pi < q * q := Nat.mul_lt_mul'' ha1b1Lt hgmLt
    dsimp only [c0Raw]; unfold q at h1 h2 ⊢; omega
  have hC0 :
      (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2).1 206 =
        BitVec.ofNat 64 c0Raw -
        ((BitVec.ofNat 64 c0Raw * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64 := by
    simp only [kemOp3MulA1B1AndC0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv2.s14, hinv2.s24, hinv2.s26, h185, h190, h51, h192]
    change
      (BitVec.ofNat 64 a0 * BitVec.ofNat 64 b0 +
        bvBarrettReduce (BitVec.ofNat 64 (a1 * b1)) * BitVec.ofNat 64 (fips203Gamma pi)) -
      (((BitVec.ofNat 64 a0 * BitVec.ofNat 64 b0 +
        bvBarrettReduce (BitVec.ofNat 64 (a1 * b1)) * BitVec.ofNat 64 (fips203Gamma pi)) *
          1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64 = _
    rw [ha1b1Bar, hbmul a0 b0 hfa0 hgb0, hbmul ((a1 * b1) % q) (fips203Gamma pi) ha1b1Lt hgmLt,
        hbadd _ _ (Nat.mul_lt_mul'' hfa0 hgb0) (Nat.mul_lt_mul'' ha1b1Lt hgmLt)]
  obtain ⟨e3, w3, hp3⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp3MulA1B1AndC0 e2 w2)
  rw [hp3] at hinv3 hmem3 h187_3 h189_3 h190_3 h191_3 h51_3 h54_3 hC0 ⊢
  dsimp only at hinv3 hmem3 h187_3 h189_3 h190_3 h191_3 h51_3 h54_3 hC0 ⊢
  -- Step 4: kemOp3C1AndStores
  let c1Raw := a0 * b1 + a1 * b0
  have hc1RawLt : c1Raw < 2 ^ 28 := by
    have h1 : a0 * b1 < q * q := Nat.mul_lt_mul'' hfa0 hgb1
    have h2 : a1 * b0 < q * q := Nat.mul_lt_mul'' hfa1 hgb0
    dsimp only [c1Raw]; unfold q at h1 h2; omega
  have hc0Bar : bvBarrettReduce (BitVec.ofNat 64 c0Raw) = BitVec.ofNat 64 (c0Raw % q) :=
    bvBarrettReduce_ofNat_eq c0Raw hc0RawLt
  have hc1Bar : bvBarrettReduce (BitVec.ofNat 64 c1Raw) = BitVec.ofNat 64 (c1Raw % q) :=
    bvBarrettReduce_ofNat_eq c1Raw hc1RawLt
  simp only [kemOp3C1AndStores, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hinv3.s14, hinv3.s24, hinv3.s26, hinv3.s30,
    h187_3, h189_3, h190_3, h191_3, h51_3, h54_3, hC0, hmem3,
    hbmul a0 b1 hfa0 hgb1, hbmul a1 b0 hfa1 hgb0,
    hbadd (a0 * b1) (a1 * b0) (Nat.mul_lt_mul'' hfa0 hgb1) (Nat.mul_lt_mul'' hfa1 hgb0)]
  change writeU16
    (writeU16 w.mem ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * pi)))
      (BitVec.extractLsb' 0 16 (bvBarrettReduce (BitVec.ofNat 64 c0Raw))))
    ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * pi + 1)))
    (BitVec.extractLsb' 0 16 (bvBarrettReduce (BitVec.ofNat 64 c1Raw))) = _
  rw [hc0Bar, hc1Bar]
  rfl

private theorem baseCaseMultiply_lt_q (a0 a1 b0 b1 g : Nat) :
    (baseCaseMultiply a0 a1 b0 b1 g).1 < q ∧ (baseCaseMultiply a0 a1 b0 b1 g).2 < q := by
  unfold baseCaseMultiply q
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem fips203MultiplyNTTsAux_get (f g : PolyTree 8) :
    ∀ (base k : Nat) (out : PolyTree 8), base + k ≤ 128 →
    ∀ pi : Nat, base ≤ pi → pi < base + k →
      (fips203MultiplyNTTsAux f g out base k).get (2 * pi) =
        (baseCaseMultiply (f.get (2 * pi)) (f.get (2 * pi + 1))
                          (g.get (2 * pi)) (g.get (2 * pi + 1)) (fips203Gamma pi)).1 ∧
      (fips203MultiplyNTTsAux f g out base k).get (2 * pi + 1) =
        (baseCaseMultiply (f.get (2 * pi)) (f.get (2 * pi + 1))
                          (g.get (2 * pi)) (g.get (2 * pi + 1)) (fips203Gamma pi)).2 := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ pi h1 h2; omega
  | succ k ih =>
    intro out hlim pi hlo hhi
    simp only [fips203MultiplyNTTsAux]
    by_cases heq : pi = base
    · subst pi
      have hpres : ∀ (b m : Nat) (o : PolyTree 8) (idx : Nat),
          b + m ≤ 128 → idx < 2 * b →
          (fips203MultiplyNTTsAux f g o b m).get idx = o.get idx := by
        intro b m
        induction m generalizing b with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro o idx hlm hidx
          simp only [fips203MultiplyNTTsAux]
          rw [ihm (b + 1) _ idx (by omega) (by omega)]
          rw [PolyTree.get_set_ne _ (2 * b + 1) idx (by omega) (by omega) (by omega)]
          rw [PolyTree.get_set_ne _ (2 * b) idx (by omega) (by omega) (by omega)]
      rw [hpres (base + 1) k _ (2 * base) (by omega) (by omega),
          hpres (base + 1) k _ (2 * base + 1) (by omega) (by omega)]
      rw [PolyTree.get_set_ne _ (2 * base + 1) (2 * base) (by omega) (by omega) (by omega),
          PolyTree.get_set_eq _ (2 * base) (by omega),
          PolyTree.get_set_eq _ (2 * base + 1) (by omega)]
      exact ⟨rfl, rfl⟩
    · exact ih (base + 1) _ (by omega) pi (by omega) (by omega)

private theorem kemOp3Loop_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 1536) :
    ∀ (base k : Nat), base + k ≤ 128 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 166 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      (∀ idx : Nat, idx < 256 → readU16Nat w.mem io idx < q) →
      (∀ idx : Nat, idx < 256 → readU16Nat w.mem (io + 512#64) idx < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp3LoopBody e0 w0
        (updateSlot e1 166 (i + 1#64), w1)) base k e w
      KemInv ctx io res.1 ∧
      (∀ pi : Nat, base ≤ pi → pi < base + k →
        let bc := baseCaseMultiply
          (readU16Nat w.mem io (2 * pi)) (readU16Nat w.mem io (2 * pi + 1))
          (readU16Nat w.mem (io + 512#64) (2 * pi)) (readU16Nat w.mem (io + 512#64) (2 * pi + 1))
          (fips203Gamma pi)
        readU16Nat res.2.mem (io + 1024#64) (2 * pi) = bc.1 ∧
        readU16Nat res.2.mem (io + 1024#64) (2 * pi + 1) = bc.2) ∧
      (∀ addr : BitVec 64,
        (∀ pi : Nat, base ≤ pi → pi < base + k → ∀ j : Nat, j < 4 →
          addr ≠ (io + 1024#64) + BitVec.ofNat 64 (4 * pi + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ _ _ _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hlim e w hinv h166 hzeta hf hg
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp3LoopBody e w)
    rw [evalSWForIter_succ_body kemOp3LoopBody 166 base k e w e1 w1 hstepEq]
    have hstep := kemOp3Loop_step ctx io hdisj base (by omega) e w hinv h166 hzeta
      (hf (2 * base) (by omega)) (hf (2 * base + 1) (by omega))
      (hg (2 * base) (by omega)) (hg (2 * base + 1) (by omega))
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, hmem1⟩
    have hp1Out : ∀ addr : BitVec 64,
        (∀ j : Nat, j < 4 → addr ≠ (io + 1024#64) + BitVec.ofNat 64 (4 * base + j)) →
        w1.mem addr = w.mem addr := by
      intro addr ha
      rw [hmem1]
      rw [writeU16_outside _ _ _ _ (fun j hj => by
        rw [bv64_add_ofNat_assoc, show 2 * (2 * base + 1) + j = 4 * base + (2 + j) by omega]
        exact ha (2 + j) (by omega))]
      rw [writeU16_outside _ _ _ _ (fun j hj => by
        rw [bv64_add_ofNat_assoc, show 2 * (2 * base) + j = 4 * base + j by omega]
        exact ha j (by omega))]
    have hzeta1 : ∀ idx : Nat, idx < 128 → readU16Nat w1.mem (ctx + 256#64) idx = fips203Zeta idx := by
      intro idx hidx
      rw [← hzeta idx hidx]
      unfold readU16Nat readU16
      have hb0 : w1.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * idx)) =
          w.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * idx)) := by
        apply hp1Out; intro j hj
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact hdisj (256 + 2 * idx) (1024 + (4 * base + j)) (by omega) (by omega)
      have hb1 : w1.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * idx) + 1#64) =
          w.mem ((ctx + 256#64) + BitVec.ofNat 64 (2 * idx) + 1#64) := by
        apply hp1Out; intro j hj
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact hdisj (256 + 2 * idx + 1) (1024 + (4 * base + j)) (by omega) (by omega)
      rw [hb0, hb1]
    have hf1_eq : ∀ idx : Nat, idx < 256 → readU16Nat w1.mem io idx = readU16Nat w.mem io idx := by
      intro idx hidx
      unfold readU16Nat readU16
      have hb0 : w1.mem (io + BitVec.ofNat 64 (2 * idx)) = w.mem (io + BitVec.ofNat 64 (2 * idx)) := by
        apply hp1Out; intro j hj
        rw [bv64_add_ofNat_assoc]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
      have hb1 : w1.mem (io + BitVec.ofNat 64 (2 * idx) + 1#64) =
          w.mem (io + BitVec.ofNat 64 (2 * idx) + 1#64) := by
        apply hp1Out; intro j hj
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
      rw [hb0, hb1]
    have hg1_eq : ∀ idx : Nat, idx < 256 →
        readU16Nat w1.mem (io + 512#64) idx = readU16Nat w.mem (io + 512#64) idx := by
      intro idx hidx
      unfold readU16Nat readU16
      have hb0 : w1.mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx)) =
          w.mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx)) := by
        apply hp1Out; intro j hj
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
      have hb1 : w1.mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx) + 1#64) =
          w.mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx) + 1#64) := by
        apply hp1Out; intro j hj
        rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
      rw [hb0, hb1]
    have hnext166 : updateSlot e1 166 (BitVec.ofNat 64 base + 1#64) 166 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 166 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide)) hnext166 hzeta1
      (fun idx hidx => by rw [hf1_eq idx hidx]; exact hf idx hidx)
      (fun idx hidx => by rw [hg1_eq idx hidx]; exact hg idx hidx)
    rcases hrec with ⟨hinv2, hvals2, hout2⟩
    refine ⟨hinv2, ?_, ?_⟩
    · intro pi hlo hhi
      by_cases heq : pi = base
      · subst pi
        have hpresU16 : ∀ off : Nat, off < 2 →
            readU16Nat (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] kemOp3LoopBody e0 w0
              (updateSlot e1 166 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 166 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              (io + 1024#64) (2 * base + off) =
            readU16Nat w1.mem (io + 1024#64) (2 * base + off) := by
          intro off hoff
          unfold readU16Nat readU16
          have hb0 := hout2 ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * base + off)))
            (fun pi' h1 h2 j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega))
          have hb1 := hout2 ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * base + off)) + 1#64)
            (fun pi' h1 h2 j hj => by
              rw [bv64_add_ofNat_assoc]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))
          rw [hb0, hb1]
        have hbcLt := baseCaseMultiply_lt_q
          (readU16Nat w.mem io (2 * base)) (readU16Nat w.mem io (2 * base + 1))
          (readU16Nat w.mem (io + 512#64) (2 * base)) (readU16Nat w.mem (io + 512#64) (2 * base + 1))
          (fips203Gamma base)
        have hc0 : readU16Nat w1.mem (io + 1024#64) (2 * base) =
            (baseCaseMultiply
              (readU16Nat w.mem io (2 * base)) (readU16Nat w.mem io (2 * base + 1))
              (readU16Nat w.mem (io + 512#64) (2 * base)) (readU16Nat w.mem (io + 512#64) (2 * base + 1))
              (fips203Gamma base)).1 := by
          change (readU16 w1.mem ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * base)))).toNat = _
          rw [hmem1, readU16_writeU16_disjoint]
          · rw [readU16_writeU16_same, extract16_ofNat_toNat]
            exact Nat.lt_trans hbcLt.1 (by unfold q; decide)
          · intro a b ha hb
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact bv64_add_ne_of_lt (i := 1024 + (2 * (2 * base) + a)) (j := 1024 + (2 * (2 * base + 1) + b))
              (by omega) (by omega) (by omega)
        have hc1 : readU16Nat w1.mem (io + 1024#64) (2 * base + 1) =
            (baseCaseMultiply
              (readU16Nat w.mem io (2 * base)) (readU16Nat w.mem io (2 * base + 1))
              (readU16Nat w.mem (io + 512#64) (2 * base)) (readU16Nat w.mem (io + 512#64) (2 * base + 1))
              (fips203Gamma base)).2 := by
          change (readU16 w1.mem ((io + 1024#64) + BitVec.ofNat 64 (2 * (2 * base + 1)))).toNat = _
          rw [hmem1, readU16_writeU16_same, extract16_ofNat_toNat]
          exact Nat.lt_trans hbcLt.2 (by unfold q; decide)
        exact ⟨(hpresU16 0 (by decide)).trans hc0, (hpresU16 1 (by decide)).trans hc1⟩
      · have hv := hvals2 pi (by omega) (by omega)
        rw [hf1_eq (2 * pi) (by omega), hf1_eq (2 * pi + 1) (by omega),
            hg1_eq (2 * pi) (by omega), hg1_eq (2 * pi + 1) (by omega)] at hv
        exact hv
    · intro addr hout
      rw [hout2 addr (fun pi' h1 h2 j hj => hout pi' (by omega) (by omega) j hj)]
      exact hp1Out addr (fun j hj => hout base (by omega) (by omega) j hj)

private theorem evalSW_mainOps_op3 (e : SlotEnv) (w : World)
    (h38 : e 38 = 1#64) (h32 : e 32 = 0#64) (h33 : e 33 = 0#64)
    (h34 : e 34 = 1#64) (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) :
    evalStoreWorldStmt [] kemMainOps e w =
      evalStoreWorldStmt [] (.pair kemTableBody kemOp3Body) e w := by
  obtain ⟨et, wt, htabEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemTableBody e w)
  have htab : evalStoreWorldStmt [] (.ifNz 38 kemTableBody .nop) e w = (et, wt) :=
    (evalSW_ifNz_true 38 kemTableBody e w h38).trans htabEq
  have h32' : et 32 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 32 kemTableBody (by decide) e w).trans h32
    rw [htabEq] at h; exact h
  have h33' : et 33 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 33 kemTableBody (by decide) e w).trans h33
    rw [htabEq] at h; exact h
  have h34' : et 34 = 1#64 := by
    have h := (evalSW_preserves_unwritten [] 34 kemTableBody (by decide) e w).trans h34
    rw [htabEq] at h; exact h
  have h35' : et 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 kemTableBody (by decide) e w).trans h35
    rw [htabEq] at h; exact h
  have h36' : et 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 kemTableBody (by decide) e w).trans h36
    rw [htabEq] at h; exact h
  have hLeft : evalStoreWorldStmt [] (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) e w = (et, wt) := by
    unfold kemIfTable kemIfOp1 kemIfOp2
    rw [evalSW_pair_step htab, evalSW_pair_step (evalSW_ifNz_false 32 _ et wt h32'),
        evalSW_ifNz_false 33 _ et wt h33']
  obtain ⟨e3, w3, hop3Eq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp3Body et wt)
  have hop3 : evalStoreWorldStmt [] (.ifNz 34 kemOp3Body .nop) et wt = (e3, w3) :=
    (evalSW_ifNz_true 34 kemOp3Body et wt h34').trans hop3Eq
  have h35'' : e3 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 kemOp3Body (by decide) et wt).trans h35'
    rw [hop3Eq] at h; exact h
  have h36'' : e3 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 kemOp3Body (by decide) et wt).trans h36'
    rw [hop3Eq] at h; exact h
  unfold kemMainOps kemIfOp3 kemIfOp4 kemIfOp5
  rw [evalSW_pair_step hLeft, evalSW_pair_step hop3,
      evalSW_pair_step (evalSW_ifNz_false 35 _ e3 w3 h35''),
      evalSW_ifNz_false 36 _ e3 w3 h36'',
      evalSW_pair_step htabEq, hop3Eq]

private theorem mlkem1024NttProg_op3_exact (ctx io arg : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan ctx 512 io 1536)
    (hf : PolyCanonical (polyOfMem mem io))
    (hg : PolyCanonical (polyOfMem mem (io + 512#64))) :
    let res := evalStoreWorldProg mlkem1024NttProg [] ctx io 3#64 arg mem
    res.1 = 0#64 ∧
    zetaOfMem res.2 (ctx + 256#64) = fips203ZetaTree ∧
    polyOfMem res.2 (io + 1024#64) =
      fips203MultiplyNTTs (polyOfMem mem io) (polyOfMem mem (io + 512#64)) := by
  dsimp only
  rw [evalSW_mlkemProg_split]
  have hp := kemPrefixAll_eval ctx io 3#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io 3#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, _, _, h32, h33, h34, h35, h36, h38, hmem3⟩
  dsimp only at hinv3 h32 h33 h34 h35 h36 h38 hmem3 ⊢
  have h32' : e3 32 = 0#64 := h32.trans (by decide)
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 1#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h38' : e3 38 = 1#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op3 e3 w3 h38' h32' h33' h34' h35' h36']
  have htab := kemTableBody_exact ctx io e3 w3 hinv3
  apply evalSW_pair_elim kemTableBody kemOp3Body e3 w3
    (fun et wt => KemInv ctx io et ∧
      (∀ k : Nat, k < 128 → readU16Nat wt.mem (ctx + 256#64) k = fips203Zeta k) ∧
      (∀ addr : BitVec 64, (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) → wt.mem addr = w3.mem addr))
    (fun eR wR => eR 31 = 0#64 ∧
      zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
      polyOfMem wR.mem (io + 1024#64) =
        fips203MultiplyNTTs (polyOfMem mem io) (polyOfMem mem (io + 512#64)))
    htab
  intro et wt ⟨hinvT, hzetaT, houtT⟩
  have hfT : ∀ idx : Nat, idx < 256 → readU16Nat wt.mem io idx = readU16Nat mem io idx := by
    intro idx hidx
    unfold readU16Nat readU16
    have hb0 : wt.mem (io + BitVec.ofNat 64 (2 * idx)) = mem (io + BitVec.ofNat 64 (2 * idx)) := by
      have := houtT (io + BitVec.ofNat 64 (2 * idx))
        (fun off hoff => (hdisj off (2 * idx) hoff (by omega)).symm)
      rw [hmem3] at this; exact this
    have hb1 : wt.mem (io + BitVec.ofNat 64 (2 * idx) + 1#64) =
        mem (io + BitVec.ofNat 64 (2 * idx) + 1#64) := by
      have := houtT (io + BitVec.ofNat 64 (2 * idx) + 1#64)
        (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (2 * idx + 1) hoff (by omega)).symm)
      rw [hmem3] at this; exact this
    rw [hb0, hb1]
  have hgT : ∀ idx : Nat, idx < 256 →
      readU16Nat wt.mem (io + 512#64) idx = readU16Nat mem (io + 512#64) idx := by
    intro idx hidx
    unfold readU16Nat readU16
    have hb0 : wt.mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx)) =
        mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx)) := by
      have := houtT ((io + 512#64) + BitVec.ofNat 64 (2 * idx))
        (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (512 + 2 * idx) hoff (by omega)).symm)
      rw [hmem3] at this; exact this
    have hb1 : wt.mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx) + 1#64) =
        mem ((io + 512#64) + BitVec.ofNat 64 (2 * idx) + 1#64) := by
      have := houtT ((io + 512#64) + BitVec.ofNat 64 (2 * idx) + 1#64)
        (fun off hoff => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact (hdisj off (512 + 2 * idx + 1) hoff (by omega)).symm)
      rw [hmem3] at this; exact this
    rw [hb0, hb1]
  have hfTlt : ∀ idx : Nat, idx < 256 → readU16Nat wt.mem io idx < q := by
    intro idx hidx; rw [hfT idx hidx, ← polyOfMem_get mem io idx hidx]; exact hf idx hidx
  have hgTlt : ∀ idx : Nat, idx < 256 → readU16Nat wt.mem (io + 512#64) idx < q := by
    intro idx hidx; rw [hgT idx hidx, ← polyOfMem_get mem (io + 512#64) idx hidx]; exact hg idx hidx
  unfold kemOp3Body
  apply evalSW_pair_elim (.forLoop 16 166 kemOp3LoopBody) (.copy 31 4) et wt
    (fun el wl => KemInv ctx io el ∧
      (∀ pi : Nat, pi < 128 →
        let bc := baseCaseMultiply
          (readU16Nat wt.mem io (2 * pi)) (readU16Nat wt.mem io (2 * pi + 1))
          (readU16Nat wt.mem (io + 512#64) (2 * pi)) (readU16Nat wt.mem (io + 512#64) (2 * pi + 1))
          (fips203Gamma pi)
        readU16Nat wl.mem (io + 1024#64) (2 * pi) = bc.1 ∧
        readU16Nat wl.mem (io + 1024#64) (2 * pi + 1) = bc.2) ∧
      (∀ addr : BitVec 64,
        (∀ pi : Nat, pi < 128 → ∀ j : Nat, j < 4 →
          addr ≠ (io + 1024#64) + BitVec.ofNat 64 (4 * pi + j)) →
        wl.mem addr = wt.mem addr))
    (fun eR wR => eR 31 = 0#64 ∧
      zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
      polyOfMem wR.mem (io + 1024#64) =
        fips203MultiplyNTTs (polyOfMem mem io) (polyOfMem mem (io + 512#64)))
  · refine evalSW_forLoop_elim 16 166 kemOp3LoopBody et wt 128 (by rw [hinvT.s16]; rfl)
      (fun el wl => KemInv ctx io el ∧
        (∀ pi : Nat, pi < 128 →
          let bc := baseCaseMultiply
            (readU16Nat wt.mem io (2 * pi)) (readU16Nat wt.mem io (2 * pi + 1))
            (readU16Nat wt.mem (io + 512#64) (2 * pi)) (readU16Nat wt.mem (io + 512#64) (2 * pi + 1))
            (fips203Gamma pi)
          readU16Nat wl.mem (io + 1024#64) (2 * pi) = bc.1 ∧
          readU16Nat wl.mem (io + 1024#64) (2 * pi + 1) = bc.2) ∧
        (∀ addr : BitVec 64,
          (∀ pi : Nat, pi < 128 → ∀ j : Nat, j < 4 →
            addr ≠ (io + 1024#64) + BitVec.ofNat 64 (4 * pi + j)) →
          wl.mem addr = wt.mem addr)) (fun n hn => ?_)
    have hloop := kemOp3Loop_iter ctx io hdisj 0 n (by omega)
      (updateSlot et 166 0#64) wt (kemInv_update_fresh hinvT (by decide)) rfl hzetaT hfTlt hgTlt
    rcases hloop with ⟨hinvL, hvalsL, houtL⟩
    exact ⟨hinvL, fun pi hpi => hvalsL pi (by omega) (by omega),
           fun addr ha => houtL addr (fun pi _ h2 j hj => ha pi (by omega) j hj)⟩
  · intro el wl ⟨hinvL, hvalsL, houtL⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, hinvL.s4]
    · simp only [evalStoreWorldStmt]
      apply PolyTree.ext
      intro idx hidx
      rw [zetaOfMem_get _ _ idx hidx, show fips203ZetaTree.get idx = fips203Zeta idx from by
        unfold fips203ZetaTree; rw [PolyTree.get_ofFn fips203Zeta 7 0 idx hidx, Nat.zero_add]]
      rw [← hzetaT idx hidx]
      unfold readU16Nat readU16
      have hb0 := houtL ((ctx + 256#64) + BitVec.ofNat 64 (2 * idx))
        (fun pi hpi j hj => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact hdisj (256 + 2 * idx) (1024 + (4 * pi + j)) (by omega) (by omega))
      have hb1 := houtL ((ctx + 256#64) + BitVec.ofNat 64 (2 * idx) + 1#64)
        (fun pi hpi j hj => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact hdisj (256 + 2 * idx + 1) (1024 + (4 * pi + j)) (by omega) (by omega))
      rw [hb0, hb1]
    · simp only [evalStoreWorldStmt]
      apply PolyTree.ext
      intro idx hidx
      rw [polyOfMem_get _ _ idx hidx]
      have hspec := fips203MultiplyNTTsAux_get (polyOfMem mem io) (polyOfMem mem (io + 512#64))
        0 128 (PolyTree.ofFn (fun _ => 0) 0 8) (by decide) (idx / 2) (by omega) (by omega)
      have hrun := hvalsL (idx / 2) (by omega)
      rw [hfT (2 * (idx / 2)) (by omega), hfT (2 * (idx / 2) + 1) (by omega),
          hgT (2 * (idx / 2)) (by omega), hgT (2 * (idx / 2) + 1) (by omega)] at hrun
      rw [polyOfMem_get mem io (2 * (idx / 2)) (by omega),
          polyOfMem_get mem io (2 * (idx / 2) + 1) (by omega),
          polyOfMem_get mem (io + 512#64) (2 * (idx / 2)) (by omega),
          polyOfMem_get mem (io + 512#64) (2 * (idx / 2) + 1) (by omega)] at hspec
      unfold fips203MultiplyNTTs
      by_cases heven : idx % 2 = 0
      · have hid : idx = 2 * (idx / 2) := by omega
        rw [hid, hrun.1, hspec.1]
      · have hid : idx = 2 * (idx / 2) + 1 := by omega
        rw [hid, hrun.2, hspec.2]

/-- **Theorem (`mlkem1024Ntt_x86_bytes_multiplyNTTs_eq`)**:
End-to-end universal algebraic-to-machine-byte equivalence for `op = 3` (NIST FIPS 203
Algorithms 11-12 `MultiplyNTTs` / `BaseCaseMultiply` + BitRev7 zeta table generation)
directly on the verbatim 7,171-byte x86-64 binary `mlkem1024NttChunks.flatten`! -/
theorem mlkem1024Ntt_x86_bytes_multiplyNTTs_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 3#64)
    (hdisjBuf : DisjointSpan init.rdi 512 init.rsi 1536)
    (hf : PolyCanonical (polyOfMem init.mem0 init.rsi))
    (hg : PolyCanonical (polyOfMem init.mem0 (init.rsi + 512#64)))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        zetaOfMem post.mem (init.rdi + 256#64) = fips203ZetaTree ∧
        polyOfMem post.mem (init.rsi + 1024#64) =
          fips203MultiplyNTTs (polyOfMem init.mem0 init.rsi)
                              (polyOfMem init.mem0 (init.rsi + 512#64)) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  intro havoc
  have hsound := mlkem1024Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop] at hrax hmemEq
  have hop3 := mlkem1024NttProg_op3_exact init.rdi init.rsi init.rcx init.mem0 hdisjBuf hf hg
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax]; exact hop3.1
  · rw [hmemEq]; exact hop3.2.1
  · rw [hmemEq]; exact hop3.2.2

/-! ### Universal Algebraic Equivalence of `op = 1` (FIPS 203 Algorithm 9 Forward NTT) -/

private theorem polyOfMem_writeU16 (m : Mem) (base : BitVec 64) (idx : Nat) (hidx : idx < 256)
    (v : Nat) (hv : v < 65536) :
    polyOfMem (writeU16 m (base + BitVec.ofNat 64 (2 * idx))
      (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 v))) base =
    (polyOfMem m base).set idx v := by
  apply PolyTree.ext
  intro i hi
  rw [polyOfMem_get _ _ i hi]
  by_cases heq : i = idx
  · subst heq
    rw [PolyTree.get_set_eq _ i hi, readU16Nat_writeU16_same, extract16_ofNat_toNat v hv]
  · rw [PolyTree.get_set_ne _ idx i hidx hi (Ne.symm heq),
        readU16Nat_writeU16_other m base (by omega) (by omega) heq,
        polyOfMem_get m base i hi]

private theorem polyCanonical_set {p : PolyTree 8} (hp : PolyCanonical p)
    {i v : Nat} (hi : i < 256) (hv : v < q) :
    PolyCanonical (p.set i v) := by
  intro j hj
  by_cases heq : j = i
  · subst heq; rw [PolyTree.get_set_eq _ j hj]; exact hv
  · rw [PolyTree.get_set_ne _ i j hi hj (Ne.symm heq)]; exact hp j hj

private theorem zeta_preserved_writeU16_io {ctx io : BitVec 64}
    (hdisj : DisjointSpan ctx 512 io 512)
    (m : Mem) (idx : Nat) (hidx : idx < 256) (v : BitVec 16)
    (hzeta : ∀ k : Nat, k < 128 → readU16Nat m (ctx + 256#64) k = fips203Zeta k) :
    ∀ k : Nat, k < 128 →
      readU16Nat (writeU16 m (io + BitVec.ofNat 64 (2 * idx)) v) (ctx + 256#64) k = fips203Zeta k := by
  intro k hk
  rw [← hzeta k hk]
  unfold readU16Nat
  rw [readU16_writeU16_disjoint]
  intro a b ha hb
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, ← Nat.add_assoc]
  exact hdisj (256 + 2 * k + a) (2 * idx + b) (by omega) (by omega)

private theorem bv64_ofNat_add (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt hab]

private theorem bv64_ofNat_mul (a b : Nat) (hab : a * b < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem kemOp1Inner_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (z len start jOff : Nat)
    (hz : z < q) (hjl : start + jOff + len < 256)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h82 : e 82 = BitVec.ofNat 64 len)
    (h87 : e 87 = BitVec.ofNat 64 start)
    (h90 : e 90 = BitVec.ofNat 64 z)
    (h91 : e 91 = BitVec.ofNat 64 jOff)
    (hzeta : ∀ k : Nat, k < 128 → readU16Nat w.mem (ctx + 256#64) k = fips203Zeta k)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] kemOp1InnerBody e w
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttFwdButterfly ((polyOfMem w.mem io).get j) ((polyOfMem w.mem io).get jl) z
    KemInv ctx io res.1 ∧
    res.1 81 = e 81 ∧ res.1 82 = BitVec.ofNat 64 len ∧
    res.1 87 = BitVec.ofNat 64 start ∧ res.1 90 = BitVec.ofNat 64 z ∧
    (∀ k : Nat, k < 128 → readU16Nat res.2.mem (ctx + 256#64) k = fips203Zeta k) ∧
    polyOfMem res.2.mem io = ((polyOfMem w.mem io).set j fj').set jl fjl' ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  have hinv' : KemInv ctx io (evalStoreWorldStmt [] kemOp1InnerBody e w).1 :=
    kemInv_preserved kemOp1InnerBody (by decide) e w hinv
  have h81' : (evalStoreWorldStmt [] kemOp1InnerBody e w).1 81 = e 81 :=
    evalSW_preserves_unwritten [] 81 kemOp1InnerBody (by decide) e w
  have h82' : (evalStoreWorldStmt [] kemOp1InnerBody e w).1 82 = BitVec.ofNat 64 len :=
    (evalSW_preserves_unwritten [] 82 kemOp1InnerBody (by decide) e w).trans h82
  have h87' : (evalStoreWorldStmt [] kemOp1InnerBody e w).1 87 = BitVec.ofNat 64 start :=
    (evalSW_preserves_unwritten [] 87 kemOp1InnerBody (by decide) e w).trans h87
  have h90' : (evalStoreWorldStmt [] kemOp1InnerBody e w).1 90 = BitVec.ofNat 64 z :=
    (evalSW_preserves_unwritten [] 90 kemOp1InnerBody (by decide) e w).trans h90
  let j := start + jOff
  let jl := j + len
  have hjLt : j < 256 := by omega
  have hjlLt : jl < 256 := by omega
  let fj := readU16Nat w.mem io j
  let fjl := readU16Nat w.mem io jl
  have hfjEq : (polyOfMem w.mem io).get j = fj := polyOfMem_get w.mem io j hjLt
  have hfjlEq : (polyOfMem w.mem io).get jl = fjl := polyOfMem_get w.mem io jl hjlLt
  have hfjLt : fj < q := by rw [← hfjEq]; exact hcan j hjLt
  have hfjlLt : fjl < q := by rw [← hfjlEq]; exact hcan jl hjlLt
  let t := (z * fjl) % q
  have htLt : t < q := Nat.mod_lt _ (by unfold q; decide)
  have hzfjlLt : z * fjl < 2 ^ 28 := by
    have := Nat.mul_lt_mul'' hz hfjlLt; unfold q at this; exact Nat.lt_of_lt_of_le this (by decide)
  have hfj'Lt : (fj + t) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hfjl'Lt : (fj + q - t) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hmemEq : (evalStoreWorldStmt [] kemOp1InnerBody e w).2.mem =
      writeU16
        (writeU16 w.mem (io + BitVec.ofNat 64 (2 * j))
          (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 ((fj + t) % q))))
        (io + BitVec.ofNat 64 (2 * jl))
        (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 ((fj + q - t) % q))) := by
    unfold kemOp1InnerBody
    rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
    have hinv1 := kemInv_preserved kemOp1InnerIdx (by decide) e w hinv
    have h90_1 := (evalSW_preserves_unwritten [] 90 kemOp1InnerIdx (by decide) e w).trans h90
    have hmem1 : (evalStoreWorldStmt [] kemOp1InnerIdx e w).2 = w := by
      simp only [kemOp1InnerIdx, evalStoreWorldStmt]
    have hIdx :
        (evalStoreWorldStmt [] kemOp1InnerIdx e w).1 95 = BitVec.ofNat 64 (2 * j) ∧
        (evalStoreWorldStmt [] kemOp1InnerIdx e w).1 97 = BitVec.ofNat 64 (2 * jl) := by
      simp only [kemOp1InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s5, hinv.s22, h82, h87, h91,
        bv64_ofNat_add start jOff (by omega), bv64_ofNat_add (start + jOff) len (by omega),
        bv64_shl1_and511 (start + jOff) hjLt, bv64_shl1_and511 (start + jOff + len) hjlLt]
      exact ⟨rfl, rfl⟩
    obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1InnerIdx e w)
    rw [hp1] at hinv1 h90_1 hmem1 hIdx ⊢
    dsimp only at hinv1 h90_1 hmem1 hIdx ⊢
    rcases hIdx with ⟨h95, h97⟩
    have hinv2 := kemInv_preserved kemOp1InnerLoadMul (by decide) e1 w1 hinv1
    have h95_2 := (evalSW_preserves_unwritten [] 95 kemOp1InnerLoadMul (by decide) e1 w1).trans h95
    have h97_2 := (evalSW_preserves_unwritten [] 97 kemOp1InnerLoadMul (by decide) e1 w1).trans h97
    have hmem2 : (evalStoreWorldStmt [] kemOp1InnerLoadMul e1 w1).2 = w := by
      rw [hmem1]; simp only [kemOp1InnerLoadMul, evalStoreWorldStmt]
    have hLM :
        let e2 := (evalStoreWorldStmt [] kemOp1InnerLoadMul e1 w1).1
        e2 98 = BitVec.ofNat 64 fj ∧
        e2 104 = BitVec.ofNat 64 (z * fjl) -
          ((BitVec.ofNat 64 (z * fjl) * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64 := by
      simp only [kemOp1InnerLoadMul, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv1.s1, hinv1.s14, hinv1.s24, hinv1.s26, h90_1, h95, h97, hmem1,
        readU16_zext64_eq]
      have hmul : BitVec.ofNat 64 z * BitVec.ofNat 64 fjl = BitVec.ofNat 64 (z * fjl) :=
        bv64_ofNat_mul z fjl (by omega) (by unfold q at hz; omega) (by unfold q at hfjlLt; omega)
      refine ⟨rfl, ?_⟩
      change BitVec.ofNat 64 z * BitVec.ofNat 64 fjl -
          ((BitVec.ofNat 64 z * BitVec.ofNat 64 fjl * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64)) * 3329#64 = _
      rw [hmul]
    obtain ⟨e2, w2, hp2⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1InnerLoadMul e1 w1)
    rw [hp2] at hinv2 h95_2 h97_2 hmem2 hLM ⊢
    dsimp only at hinv2 h95_2 h97_2 hmem2 hLM ⊢
    rcases hLM with ⟨h98, h104⟩
    have hinv3 := kemInv_preserved kemOp1InnerArithA (by decide) e2 w2 hinv2
    have h95_3 := (evalSW_preserves_unwritten [] 95 kemOp1InnerArithA (by decide) e2 w2).trans h95_2
    have h97_3 := (evalSW_preserves_unwritten [] 97 kemOp1InnerArithA (by decide) e2 w2).trans h97_2
    have h98_3 := (evalSW_preserves_unwritten [] 98 kemOp1InnerArithA (by decide) e2 w2).trans h98
    have hmem3 : (evalStoreWorldStmt [] kemOp1InnerArithA e2 w2).2 = w := by
      rw [hmem2]; simp only [kemOp1InnerArithA, evalStoreWorldStmt]
    have hA :
        let e3 := (evalStoreWorldStmt [] kemOp1InnerArithA e2 w2).1
        e3 107 = BitVec.ofNat 64 t ∧
        e3 109 = (BitVec.ofNat 64 fj + 3329#64) - BitVec.ofNat 64 t ∧
        e3 111 = (if BitVec.ule 3329#64 ((BitVec.ofNat 64 fj + 3329#64) - BitVec.ofNat 64 t) then 1#64 else 0#64) * 3329#64 := by
      simp only [kemOp1InnerArithA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv2.s24, h98, h104]
      change
        bvBarrettReduce (BitVec.ofNat 64 (z * fjl)) = BitVec.ofNat 64 t ∧
        (BitVec.ofNat 64 fj + 3329#64) - bvBarrettReduce (BitVec.ofNat 64 (z * fjl)) =
          (BitVec.ofNat 64 fj + 3329#64) - BitVec.ofNat 64 t ∧
        (if BitVec.ule 3329#64 ((BitVec.ofNat 64 fj + 3329#64) - bvBarrettReduce (BitVec.ofNat 64 (z * fjl)))
          then 1#64 else 0#64) * 3329#64 =
          (if BitVec.ule 3329#64 ((BitVec.ofNat 64 fj + 3329#64) - BitVec.ofNat 64 t)
          then 1#64 else 0#64) * 3329#64
      rw [bvBarrettReduce_ofNat_eq (z * fjl) hzfjlLt]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨e3, w3, hp3⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1InnerArithA e2 w2)
    rw [hp3] at hinv3 h95_3 h97_3 h98_3 hmem3 hA ⊢
    dsimp only at hinv3 h95_3 h97_3 h98_3 hmem3 hA ⊢
    rcases hA with ⟨h107, h109, h111⟩
    simp only [kemOp1InnerArithB, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv3.s1, hinv3.s24, h95_3, h97_3, h98_3, h107, h109, h111, hmem3,
      bvAddModQ_eq fj t hfjLt htLt, bvSubModQ_eq fj t hfjLt htLt]
  have hzeta' : ∀ k : Nat, k < 128 →
      readU16Nat (evalStoreWorldStmt [] kemOp1InnerBody e w).2.mem (ctx + 256#64) k = fips203Zeta k := by
    rw [hmemEq]
    exact zeta_preserved_writeU16_io hdisj _ jl hjlLt _
      (zeta_preserved_writeU16_io hdisj _ j hjLt _ hzeta)
  have hpoly' : polyOfMem (evalStoreWorldStmt [] kemOp1InnerBody e w).2.mem io =
      ((polyOfMem w.mem io).set j ((fj + t) % q)).set jl ((fj + q - t) % q) := by
    rw [hmemEq, polyOfMem_writeU16 _ io jl hjlLt _ (Nat.lt_trans hfjl'Lt (by unfold q; decide)),
        polyOfMem_writeU16 _ io j hjLt _ (Nat.lt_trans hfj'Lt (by unfold q; decide))]
  have hcan' : PolyCanonical (polyOfMem (evalStoreWorldStmt [] kemOp1InnerBody e w).2.mem io) := by
    rw [hpoly']
    exact polyCanonical_set (polyCanonical_set hcan hjLt hfj'Lt) hjlLt hfjl'Lt
  dsimp only [nttFwdButterfly]
  rw [hfjEq, hfjlEq]
  exact ⟨hinv', h81', h82', h87', h90', hzeta', hpoly', hcan'⟩

private theorem kemOp1Inner_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (z len start : Nat) (hz : z < q) :
    ∀ (base k : Nat), start + base + k + len ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 82 = BitVec.ofNat 64 len →
      e 87 = BitVec.ofNat 64 start →
      e 90 = BitVec.ofNat 64 z →
      e 91 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp1InnerBody e0 w0
        (updateSlot e1 91 (i + 1#64), w1)) base k e w
      KemInv ctx io res.1 ∧
      res.1 81 = e 81 ∧ res.1 82 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = fips203NttFwdInner z len start (polyOfMem w.mem io) base k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv h82 _ _ _ hzeta hcan
    exact ⟨hinv, rfl, h82, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro hlim e w hinv h82 h87 h90 h91 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1InnerBody e w)
    rw [evalSWForIter_succ_body kemOp1InnerBody 91 base k e w e1 w1 hstepEq]
    have hstep := kemOp1Inner_step ctx io hdisj z len start base hz (by omega) e w hinv h82 h87 h90 h91 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h81_1, h82_1, h87_1, h90_1, hzeta1, hpoly1, hcan1⟩
    have hnext91 : updateSlot e1 91 (BitVec.ofNat 64 base + 1#64) 91 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 91 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h82_1)
      ((updateSlot_ne (by decide)).trans h87_1)
      ((updateSlot_ne (by decide)).trans h90_1)
      hnext91 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h81_2, h82_2, hzeta2, hpoly2, hcan2⟩
    have h81_mid : updateSlot e1 91 (BitVec.ofNat 64 base + 1#64) 81 = e 81 := by
      rw [updateSlot_ne (by decide)]; exact h81_1
    refine ⟨hinv2, h81_2.trans h81_mid, h82_2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1]; rfl

private theorem kemOp1Blk_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (len zi blk : Nat)
    (hlenPos : 0 < len) (hzi : zi < 128) (hblk : (blk + 1) * (2 * len) ≤ 256)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h81 : e 81 = BitVec.ofNat 64 zi)
    (h82 : e 82 = BitVec.ofNat 64 len)
    (h84 : e 84 = BitVec.ofNat 64 (2 * len))
    (h86 : e 86 = BitVec.ofNat 64 blk)
    (hzeta : ∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] kemOp1BlkBody e w
    KemInv ctx io res.1 ∧
    res.1 81 = BitVec.ofNat 64 (zi + 1) ∧
    res.1 82 = BitVec.ofNat 64 len ∧
    res.1 84 = BitVec.ofNat 64 (2 * len) ∧
    (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
    polyOfMem res.2.mem io =
      fips203NttFwdInner (fips203Zeta zi) len (blk * (2 * len)) (polyOfMem w.mem io) 0 len ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  unfold kemOp1BlkBody
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  let prep := StoreWorldStmt.pair (.binOp .mul 87 86 84) (.pair (.binOp .shl 88 81 5) (.binOp .band 89 88 23))
  have hlenLt : len ≤ 128 := by
    have : 2 * len ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hblkLt : blk < 256 := by
    have : blk + 1 ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hstart : blk * (2 * len) + 2 * len ≤ 256 := by
    have : (blk + 1) * (2 * len) = blk * (2 * len) + 2 * len := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h84_prep : (evalStoreWorldStmt [] prep e w).1 84 = BitVec.ofNat 64 (2 * len) :=
    (evalSW_preserves_unwritten [] 84 prep (by decide) e w).trans h84
  have hprep1 :
      let e1 := (evalStoreWorldStmt [] prep e w).1
      KemInv ctx io e1 ∧
      e1 81 = BitVec.ofNat 64 zi ∧
      e1 82 = BitVec.ofNat 64 len ∧
      e1 87 = BitVec.ofNat 64 (blk * (2 * len)) ∧
      e1 89 = BitVec.ofNat 64 (2 * zi) ∧
      (evalStoreWorldStmt [] prep e w).2 = w := by
    have hinv1 := kemInv_preserved prep (by decide) e w hinv
    have h81_1 := (evalSW_preserves_unwritten [] 81 prep (by decide) e w).trans h81
    have h82_1 := (evalSW_preserves_unwritten [] 82 prep (by decide) e w).trans h82
    refine ⟨hinv1, h81_1, h82_1, ?_, ?_, by simp only [prep, evalStoreWorldStmt]⟩
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h86, h84]
      exact bv64_ofNat_mul blk (2 * len) (by omega) (by omega) (by omega)
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, hinv.s23, h81, bv64_shl1_and255 zi hzi]
  generalize hp1 : evalStoreWorldStmt [] prep e w = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hprep1 h84_prep
  dsimp only at hprep1 h84_prep
  rcases hprep1 with ⟨hinv1, h81_1, h82_1, h87_1, h89_1, hmem1⟩
  let e2 := updateSlot (updateSlot e1 90 (BitVec.ofNat 64 (fips203Zeta zi))) 81 (BitVec.ofNat 64 (zi + 1))
  have hstep2 :
      evalStoreWorldStmt [] (.binOp .add 81 81 5)
        (evalStoreWorldStmt [] (.load .ram .u16 90 28 89) e1 w1).1
        (evalStoreWorldStmt [] (.load .ram .u16 90 28 89) e1 w1).2 = (e2, w) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s5, hinv1.s28, h81_1, h89_1, hmem1,
      readU16_zext64_eq, hzeta zi hzi, bv64_ofNat_add zi 1 (by omega)]
    rfl
  dsimp only
  rw [hstep2]
  dsimp only
  rw [evalSW_forLoop_eq]
  have he2_82 : e2 82 = BitVec.ofNat 64 len := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h82_1]
  have he2_81 : e2 81 = BitVec.ofNat 64 (zi + 1) := by
    simp only [e2, updateSlot, beq_self_eq_true, ↓reduceIte]
  have he2_87 : e2 87 = BitVec.ofNat 64 (blk * (2 * len)) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h87_1]
  have he2_90 : e2 90 = BitVec.ofNat 64 (fips203Zeta zi) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  have hinv2 : KemInv ctx io e2 :=
    kemInv_update_fresh (kemInv_update_fresh hinv1 (by decide)) (by decide)
  rw [he2_82, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  have hinner := kemOp1Inner_iter ctx io hdisj (fips203Zeta zi) len (blk * (2 * len))
    (powModQ_lt_q zeta (bitRev7 zi)) 0 len (by omega)
    (updateSlot e2 91 0#64) w
    (kemInv_update_fresh hinv2 (by decide))
    ((updateSlot_ne (by decide)).trans he2_82)
    ((updateSlot_ne (by decide)).trans he2_87)
    ((updateSlot_ne (by decide)).trans he2_90)
    rfl hzeta hcan
  rcases hinner with ⟨hinv3, h81_3, h82_3, hzeta3, hpoly3, hcan3⟩
  refine ⟨hinv3, h81_3.trans ((updateSlot_ne (by decide)).trans he2_81), h82_3, ?_, hzeta3, hpoly3, hcan3⟩
  have h84_loop : (evalSWForIter (fun i e0 w0 =>
      let (e1, w1) := evalStoreWorldStmt [] kemOp1InnerBody e0 w0
      (updateSlot e1 91 (i + 1#64), w1)) 0 len (updateSlot e2 91 0#64) w).1 84 =
      (evalStoreWorldStmt [] (.forLoop 82 91 kemOp1InnerBody) e2 w).1 84 := by
    rw [evalSW_forLoop_eq, he2_82, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  rw [h84_loop, evalSW_preserves_unwritten [] 84 (.forLoop 82 91 kemOp1InnerBody) (by decide)]
  simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact h84_prep

private theorem kemOp1Blk_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat), zi + k ≤ 128 → (base + k) * (2 * len) ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 81 = BitVec.ofNat 64 zi →
      e 82 = BitVec.ofNat 64 len →
      e 84 = BitVec.ofNat 64 (2 * len) →
      e 86 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp1BlkBody e0 w0
        (updateSlot e1 86 (i + 1#64), w1)) base k e w
      let spec := fips203NttFwdBlks len zi (polyOfMem w.mem io) base k
      KemInv ctx io res.1 ∧
      res.1 81 = BitVec.ofNat 64 spec.1 ∧
      res.1 82 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = spec.2 ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi _ _ e w hinv h81 h82 _ _ hzeta hcan
    exact ⟨hinv, h81, h82, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hzi hblkLim e w hinv h81 h82 h84 h86 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1BlkBody e w)
    rw [evalSWForIter_succ_body kemOp1BlkBody 86 base k e w e1 w1 hstepEq]
    simp only [fips203NttFwdBlks]
    have hstepLim : (base + 1) * (2 * len) ≤ 256 := by
      have : base + 1 ≤ base + (k + 1) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right (2 * len) this) hblkLim
    have hstep := kemOp1Blk_step ctx io hdisj len zi base hlenPos (by omega) hstepLim e w hinv h81 h82 h84 h86 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h81_1, h82_1, h84_1, hzeta1, hpoly1, hcan1⟩
    have hbaseLt : base < 256 := by
      have : base + 1 ≤ (base + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hnext86 : updateSlot e1 86 (BitVec.ofNat 64 base + 1#64) 86 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (zi + 1) (by omega) (by rw [show base + 1 + k = base + (k + 1) by omega]; exact hblkLim)
      (updateSlot e1 86 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h81_1)
      ((updateSlot_ne (by decide)).trans h82_1)
      ((updateSlot_ne (by decide)).trans h84_1)
      hnext86 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h81_2, h82_2, hzeta2, hpoly2, hcan2⟩
    rw [hpoly1] at h81_2 hpoly2
    exact ⟨hinv2, h81_2, h82_2, hzeta2, hpoly2, hcan2⟩

private theorem kemOp1Stage_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512) :
    ∀ (stg k zi : Nat), stg + k ≤ 7 → zi = 2 ^ stg →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 81 = BitVec.ofNat 64 zi →
      e 82 = BitVec.ofNat 64 (128 / 2 ^ stg) →
      e 83 = BitVec.ofNat 64 stg →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp1StageBody e0 w0
        (updateSlot e1 83 (i + 1#64), w1)) stg k e w
      KemInv ctx io res.1 ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = fips203NttFwdStages zi (128 / 2 ^ stg) (polyOfMem w.mem io) stg k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro stg k
  induction k generalizing stg with
  | zero =>
    intro zi _ _ e w hinv _ _ _ hzeta hcan
    exact ⟨hinv, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hlim hziEq e w hinv h81 h82 h83 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1StageBody e w)
    rw [evalSWForIter_succ_body kemOp1StageBody 83 stg k e w e1 w1 hstepEq]
    simp only [fips203NttFwdStages]
    have hstgLt : stg < 7 := by omega
    have hpowLe64 : 2 ^ stg ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 6)
    have hpowPos : 0 < 2 ^ stg := Nat.two_pow_pos stg
    let len := 128 / 2 ^ stg
    have hlenLe : len ≤ 128 := Nat.div_le_self 128 _
    have hlenMul : 2 ^ stg * len = 128 := by
      have hdvd : 2 ^ stg ∣ 128 := by
        have h128 : (128 : Nat) = 2 ^ 7 := rfl
        rw [h128]; exact Nat.pow_dvd_pow 2 (by omega)
      exact Nat.mul_div_cancel' hdvd
    have hlenPos : 0 < len := by
      cases h : len with
      | zero => rw [h, Nat.mul_zero] at hlenMul; omega
      | succ _ => exact Nat.zero_lt_succ _
    have h2len : 2 ^ stg * (2 * len) = 256 := by
      rw [Nat.mul_left_comm, hlenMul]
    have hziLim : zi + 2 ^ stg ≤ 128 := by omega
    -- Evaluate kemOp1StageBody
    have hstage :
        let p1 := evalStoreWorldStmt [] kemOp1StageBody e w
        let blks := fips203NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)
        KemInv ctx io p1.1 ∧
        p1.1 81 = BitVec.ofNat 64 blks.1 ∧
        p1.1 82 = BitVec.ofNat 64 (len / 2) ∧
        (∀ idx : Nat, idx < 128 → readU16Nat p1.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
        polyOfMem p1.2.mem io = blks.2 ∧
        PolyCanonical (polyOfMem p1.2.mem io) := by
      unfold kemOp1StageBody
      rw [evalSW_pair_eq, evalSW_pair_eq]
      let eA := (evalStoreWorldStmt [] (.pair (.binOp .shl 84 82 5) (.binOp .shl 85 5 83)) e w).1
      have hinvA : KemInv ctx io eA := kemInv_preserved _ (by decide) e w hinv
      have h81A : eA 81 = BitVec.ofNat 64 zi :=
        (evalSW_preserves_unwritten [] 81 _ (by decide) e w).trans h81
      have h82A : eA 82 = BitVec.ofNat 64 len :=
        (evalSW_preserves_unwritten [] 82 _ (by decide) e w).trans h82
      have h84A : eA 84 = BitVec.ofNat 64 (2 * len) := by
        simp only [eA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h82]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len * 2 ^ 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * len < 2 ^ 64)]
        omega
      have h85A : eA 85 = BitVec.ofNat 64 (2 ^ stg) := by
        simp only [eA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h83]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : stg < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : stg < 64), Nat.one_mul,
            Nat.mod_eq_of_lt (by omega : 2 ^ stg < 2 ^ 64)]
      have hmemA : (evalStoreWorldStmt [] (.pair (.binOp .shl 84 82 5) (.binOp .shl 85 5 83)) e w).2 = w := by
        simp only [evalStoreWorldStmt]
      dsimp only
      rw [hmemA]
      have hloopB :
          let pB := evalStoreWorldStmt [] (.forLoop 85 86 kemOp1BlkBody) eA w
          let blks := fips203NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)
          KemInv ctx io pB.1 ∧
          pB.1 81 = BitVec.ofNat 64 blks.1 ∧
          pB.1 82 = BitVec.ofNat 64 len ∧
          (∀ idx : Nat, idx < 128 → readU16Nat pB.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
          polyOfMem pB.2.mem io = blks.2 ∧
          PolyCanonical (polyOfMem pB.2.mem io) := by
        dsimp only
        rw [evalSW_forLoop_eq, h85A, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ stg < 2 ^ 64)]
        exact kemOp1Blk_iter ctx io hdisj len hlenPos 0 (2 ^ stg) zi hziLim (by rw [Nat.zero_add, h2len]; exact Nat.le_refl _)
          (updateSlot eA 86 0#64) w
          (kemInv_update_fresh hinvA (by decide))
          ((updateSlot_ne (by decide)).trans h81A)
          ((updateSlot_ne (by decide)).trans h82A)
          ((updateSlot_ne (by decide)).trans h84A)
          rfl hzeta hcan
      obtain ⟨eB, wB, hpB⟩ := exists_prod_eq (evalStoreWorldStmt [] (.forLoop 85 86 kemOp1BlkBody) eA w)
      rw [hpB] at hloopB ⊢
      dsimp only at hloopB ⊢
      rcases hloopB with ⟨hinvB, h81B, h82B, hzetaB, hpolyB, hcanB⟩
      refine ⟨kemInv_preserved (.binOp .shr 82 82 5) (by decide) eB wB hinvB,
              (evalSW_preserves_unwritten [] 81 (.binOp .shr 82 82 5) (by decide) eB wB).trans h81B,
              ?_, hzetaB, hpolyB, hcanB⟩
      simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
        hinvB.s5, h82B]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.pow_one,
          Nat.mod_eq_of_lt (by omega : len / 2 < 2 ^ 64)]
    have hblksZi : ∀ (b m z0 : Nat) (p0 : PolyTree 8),
        (fips203NttFwdBlks len z0 p0 b m).1 = z0 + m := by
      intro b m
      induction m generalizing b with
      | zero => intro z0 _; simp [fips203NttFwdBlks]
      | succ m ihm =>
        intro z0 p0
        simp only [fips203NttFwdBlks]
        rw [ihm (b + 1) (z0 + 1)]; omega
    rw [hstepEq] at hstage
    dsimp only at hstage
    rcases hstage with ⟨hinv1, h81_1, h82_1, hzeta1, hpoly1, hcan1⟩
    have hziNext : (fips203NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)).1 = 2 ^ (stg + 1) := by
      rw [hblksZi, hziEq, Nat.pow_succ]; omega
    have hlenNext : len / 2 = 128 / 2 ^ (stg + 1) := by
      simp only [len, Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hnext83 : updateSlot e1 83 (BitVec.ofNat 64 stg + 1#64) 83 = BitVec.ofNat 64 (stg + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (stg + 1) (fips203NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)).1
      (by omega) hziNext
      (updateSlot e1 83 (BitVec.ofNat 64 stg + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h81_1)
      ((updateSlot_ne (by decide)).trans (by rw [← hlenNext]; exact h82_1))
      hnext83 hzeta1 hcan1
    rcases hrec with ⟨hinv2, hzeta2, hpoly2, hcan2⟩
    refine ⟨hinv2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1, ← hlenNext]

private theorem evalSW_mainOps_op1 (e : SlotEnv) (w : World)
    (h38 : e 38 = 1#64) (h32 : e 32 = 1#64) (h33 : e 33 = 0#64)
    (h34 : e 34 = 0#64) (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) :
    evalStoreWorldStmt [] kemMainOps e w =
      evalStoreWorldStmt [] (.pair kemTableBody kemOp1Body) e w := by
  obtain ⟨et, wt, htabEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemTableBody e w)
  have htab : evalStoreWorldStmt [] (.ifNz 38 kemTableBody .nop) e w = (et, wt) :=
    (evalSW_ifNz_true 38 kemTableBody e w h38).trans htabEq
  have h32' : et 32 = 1#64 := by
    have h := (evalSW_preserves_unwritten [] 32 kemTableBody (by decide) e w).trans h32
    rw [htabEq] at h; exact h
  have h33' : et 33 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 33 kemTableBody (by decide) e w).trans h33
    rw [htabEq] at h; exact h
  have h34' : et 34 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 34 kemTableBody (by decide) e w).trans h34
    rw [htabEq] at h; exact h
  have h35' : et 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 kemTableBody (by decide) e w).trans h35
    rw [htabEq] at h; exact h
  have h36' : et 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 kemTableBody (by decide) e w).trans h36
    rw [htabEq] at h; exact h
  obtain ⟨e1, w1, hop1Eq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp1Body et wt)
  have hop1 : evalStoreWorldStmt [] (.ifNz 32 kemOp1Body .nop) et wt = (e1, w1) :=
    (evalSW_ifNz_true 32 kemOp1Body et wt h32').trans hop1Eq
  have h33'' : e1 33 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 33 kemOp1Body (by decide) et wt).trans h33'
    rw [hop1Eq] at h; exact h
  have h34'' : e1 34 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 34 kemOp1Body (by decide) et wt).trans h34'
    rw [hop1Eq] at h; exact h
  have h35'' : e1 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 kemOp1Body (by decide) et wt).trans h35'
    rw [hop1Eq] at h; exact h
  have h36'' : e1 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 kemOp1Body (by decide) et wt).trans h36'
    rw [hop1Eq] at h; exact h
  have hLeft : evalStoreWorldStmt [] (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) e w = (e1, w1) := by
    unfold kemIfTable kemIfOp1 kemIfOp2
    rw [evalSW_pair_step htab, evalSW_pair_step hop1,
        evalSW_ifNz_false 33 _ e1 w1 h33'']
  unfold kemMainOps kemIfOp3 kemIfOp4 kemIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 34 _ e1 w1 h34''),
      evalSW_pair_step (evalSW_ifNz_false 35 _ e1 w1 h35''),
      evalSW_ifNz_false 36 _ e1 w1 h36'',
      evalSW_pair_step htabEq, hop1Eq]

private theorem mlkem1024NttProg_op1_exact (ctx io arg : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan ctx 512 io 512)
    (hf : PolyCanonical (polyOfMem mem io)) :
    let res := evalStoreWorldProg mlkem1024NttProg [] ctx io 1#64 arg mem
    res.1 = 0#64 ∧
    zetaOfMem res.2 (ctx + 256#64) = fips203ZetaTree ∧
    polyOfMem res.2 io = fips203NttFwd (polyOfMem mem io) ∧
    PolyCanonical (polyOfMem res.2 io) := by
  dsimp only
  rw [evalSW_mlkemProg_split]
  have hp := kemPrefixAll_eval ctx io 1#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io 1#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, _, _, h32, h33, h34, h35, h36, h38, hmem3⟩
  dsimp only at hinv3 h32 h33 h34 h35 h36 h38 hmem3 ⊢
  have h32' : e3 32 = 1#64 := h32.trans (by decide)
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h38' : e3 38 = 1#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op1 e3 w3 h38' h32' h33' h34' h35' h36']
  have htab := kemTableBody_exact ctx io e3 w3 hinv3
  apply evalSW_pair_elim kemTableBody kemOp1Body e3 w3
    (fun et wt => KemInv ctx io et ∧
      (∀ k : Nat, k < 128 → readU16Nat wt.mem (ctx + 256#64) k = fips203Zeta k) ∧
      (∀ addr : BitVec 64, (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) → wt.mem addr = w3.mem addr))
    (fun eR wR => eR 31 = 0#64 ∧
      zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
      polyOfMem wR.mem io = fips203NttFwd (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
    htab
  intro et wt ⟨hinvT, hzetaT, houtT⟩
  have hpolyT : polyOfMem wt.mem io = polyOfMem mem io := by
    apply PolyTree.ext
    intro idx hidx
    rw [polyOfMem_get wt.mem io idx hidx, polyOfMem_get mem io idx hidx]
    unfold readU16Nat readU16
    have hb0 := houtT (io + BitVec.ofNat 64 (2 * idx))
      (fun off hoff => (hdisj off (2 * idx) hoff (by omega)).symm)
    have hb1 := houtT (io + BitVec.ofNat 64 (2 * idx) + 1#64)
      (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (2 * idx + 1) hoff (by omega)).symm)
    rw [hmem3] at hb0 hb1
    rw [hb0, hb1]
  unfold kemOp1Body
  rw [evalSW_pair_eq]
  let eInit := updateSlot (updateSlot et 81 1#64) 82 128#64
  have hinitEq : evalStoreWorldStmt [] (.pair (.copy 81 5) (.copy 82 16)) et wt = (eInit, wt) := by
    simp only [eInit, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinvT.s5, hinvT.s16]
  rw [hinitEq]
  dsimp only
  have hinvInit : KemInv ctx io eInit :=
    kemInv_update_fresh (kemInv_update_fresh hinvT (by decide)) (by decide)
  apply evalSW_pair_elim (.forLoop 11 83 kemOp1StageBody) (.copy 31 4) eInit wt
    (fun es ws => KemInv ctx io es ∧
      (∀ idx : Nat, idx < 128 → readU16Nat ws.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem ws.mem io = fips203NttFwd (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem ws.mem io))
    (fun eR wR => eR 31 = 0#64 ∧
      zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
      polyOfMem wR.mem io = fips203NttFwd (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
  · refine evalSW_forLoop_elim 11 83 kemOp1StageBody eInit wt 7 (by rw [hinvInit.s11]; rfl)
      (fun es ws => KemInv ctx io es ∧
        (∀ idx : Nat, idx < 128 → readU16Nat ws.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
        polyOfMem ws.mem io = fips203NttFwd (polyOfMem mem io) ∧
        PolyCanonical (polyOfMem ws.mem io)) (fun n hn => ?_)
    have hstages := kemOp1Stage_iter ctx io hdisj 0 n 1 (by omega) rfl
      (updateSlot eInit 83 0#64) wt
      (kemInv_update_fresh hinvInit (by decide))
      rfl rfl rfl hzetaT (by rw [hpolyT]; exact hf)
    rcases hstages with ⟨hinvS, hzetaS, hpolyS, hcanS⟩
    rw [hpolyT, show 128 / 2 ^ 0 = 128 from rfl] at hpolyS
    refine ⟨hinvS, hzetaS, ?_, hcanS⟩
    rw [hpolyS, hn]; rfl
  · intro es ws ⟨hinvS, hzetaS, hpolyS, hcanS⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, hinvS.s4]
    · simp only [evalStoreWorldStmt]
      apply PolyTree.ext; intro idx hidx
      rw [zetaOfMem_get _ _ idx hidx, hzetaS idx hidx]
      unfold fips203ZetaTree; rw [PolyTree.get_ofFn fips203Zeta 7 0 idx hidx, Nat.zero_add]
    · simp only [evalStoreWorldStmt]; exact hpolyS
    · simp only [evalStoreWorldStmt]; exact hcanS

/-- **Theorem (`mlkem1024Ntt_x86_bytes_nttFwd_eq`)**:
End-to-end universal algebraic-to-machine-byte equivalence for `op = 1` (NIST FIPS 203
Algorithm 9 Forward NTT + BitRev7 zeta table generation) directly on the verbatim
7,171-byte x86-64 binary `mlkem1024NttChunks.flatten`! -/
theorem mlkem1024Ntt_x86_bytes_nttFwd_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (hdisjBuf : DisjointSpan init.rdi 512 init.rsi 512)
    (hf : PolyCanonical (polyOfMem init.mem0 init.rsi))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        zetaOfMem post.mem (init.rdi + 256#64) = fips203ZetaTree ∧
        polyOfMem post.mem init.rsi = fips203NttFwd (polyOfMem init.mem0 init.rsi) ∧
        PolyCanonical (polyOfMem post.mem init.rsi) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  intro havoc
  have hsound := mlkem1024Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop] at hrax hmemEq
  have hop1 := mlkem1024NttProg_op1_exact init.rdi init.rsi init.rcx init.mem0 hdisjBuf hf
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax]; exact hop1.1
  · rw [hmemEq]; exact hop1.2.1
  · rw [hmemEq]; exact hop1.2.2.1
  · rw [hmemEq]; exact hop1.2.2.2

/-! ### Universal Algebraic Equivalence of `op = 2` (FIPS 203 Algorithm 10 Inverse NTT) -/

private theorem bv64_ofNat_sub (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem kemOp2Inner_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (z len start jOff : Nat)
    (hz : z < q) (hjl : start + jOff + len < 256)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h118 : e 118 = BitVec.ofNat 64 len)
    (h124 : e 124 = BitVec.ofNat 64 start)
    (h127 : e 127 = BitVec.ofNat 64 z)
    (h128 : e 128 = BitVec.ofNat 64 jOff)
    (hzeta : ∀ k : Nat, k < 128 → readU16Nat w.mem (ctx + 256#64) k = fips203Zeta k)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] kemOp2InnerBody e w
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttInvButterfly ((polyOfMem w.mem io).get j) ((polyOfMem w.mem io).get jl) z
    KemInv ctx io res.1 ∧
    res.1 117 = e 117 ∧ res.1 118 = BitVec.ofNat 64 len ∧
    res.1 124 = BitVec.ofNat 64 start ∧ res.1 127 = BitVec.ofNat 64 z ∧
    (∀ k : Nat, k < 128 → readU16Nat res.2.mem (ctx + 256#64) k = fips203Zeta k) ∧
    polyOfMem res.2.mem io = ((polyOfMem w.mem io).set j fj').set jl fjl' ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  have hinv' := kemInv_preserved kemOp2InnerBody (by decide) e w hinv
  have h117' := evalSW_preserves_unwritten [] 117 kemOp2InnerBody (by decide) e w
  have h118' := (evalSW_preserves_unwritten [] 118 kemOp2InnerBody (by decide) e w).trans h118
  have h124' := (evalSW_preserves_unwritten [] 124 kemOp2InnerBody (by decide) e w).trans h124
  have h127' := (evalSW_preserves_unwritten [] 127 kemOp2InnerBody (by decide) e w).trans h127
  let j := start + jOff
  let jl := j + len
  have hjLt : j < 256 := by omega
  have hjlLt : jl < 256 := by omega
  let fj := readU16Nat w.mem io j
  let fjl := readU16Nat w.mem io jl
  have hfjEq : (polyOfMem w.mem io).get j = fj := polyOfMem_get w.mem io j hjLt
  have hfjlEq : (polyOfMem w.mem io).get jl = fjl := polyOfMem_get w.mem io jl hjlLt
  have hfjLt : fj < q := by rw [← hfjEq]; exact hcan j hjLt
  have hfjlLt : fjl < q := by rw [← hfjlEq]; exact hcan jl hjlLt
  let sumMod := (fj + fjl) % q
  let diffMod := (fjl + q - fj) % q
  let prodMod := (z * diffMod) % q
  have hsumLt : sumMod < q := Nat.mod_lt _ (by unfold q; decide)
  have hdiffLt : diffMod < q := Nat.mod_lt _ (by unfold q; decide)
  have hprodLt : prodMod < q := Nat.mod_lt _ (by unfold q; decide)
  have hzDiffLt : z * diffMod < 2 ^ 28 := by
    have := Nat.mul_lt_mul'' hz hdiffLt; unfold q at this; exact Nat.lt_of_lt_of_le this (by decide)
  have hmemEq : (evalStoreWorldStmt [] kemOp2InnerBody e w).2.mem =
      writeU16
        (writeU16 w.mem (io + BitVec.ofNat 64 (2 * j))
          (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 sumMod)))
        (io + BitVec.ofNat 64 (2 * jl))
        (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 prodMod)) := by
    unfold kemOp2InnerBody
    rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
    have hinv1 := kemInv_preserved kemOp2InnerIdx (by decide) e w hinv
    have h127_1 := (evalSW_preserves_unwritten [] 127 kemOp2InnerIdx (by decide) e w).trans h127
    have hmem1 : (evalStoreWorldStmt [] kemOp2InnerIdx e w).2 = w := by
      simp only [kemOp2InnerIdx, evalStoreWorldStmt]
    have hIdx :
        (evalStoreWorldStmt [] kemOp2InnerIdx e w).1 132 = BitVec.ofNat 64 (2 * j) ∧
        (evalStoreWorldStmt [] kemOp2InnerIdx e w).1 134 = BitVec.ofNat 64 (2 * jl) := by
      simp only [kemOp2InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s5, hinv.s22, h118, h124, h128,
        bv64_ofNat_add start jOff (by omega), bv64_ofNat_add (start + jOff) len (by omega),
        bv64_shl1_and511 (start + jOff) hjLt, bv64_shl1_and511 (start + jOff + len) hjlLt]
      exact ⟨rfl, rfl⟩
    obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2InnerIdx e w)
    rw [hp1] at hinv1 h127_1 hmem1 hIdx ⊢
    dsimp only at hinv1 h127_1 hmem1 hIdx ⊢
    rcases hIdx with ⟨h132, h134⟩
    have hinv2 := kemInv_preserved kemOp2InnerLoadSum (by decide) e1 w1 hinv1
    have h127_2 := (evalSW_preserves_unwritten [] 127 kemOp2InnerLoadSum (by decide) e1 w1).trans h127_1
    have h132_2 := (evalSW_preserves_unwritten [] 132 kemOp2InnerLoadSum (by decide) e1 w1).trans h132
    have h134_2 := (evalSW_preserves_unwritten [] 134 kemOp2InnerLoadSum (by decide) e1 w1).trans h134
    have hmem2 : (evalStoreWorldStmt [] kemOp2InnerLoadSum e1 w1).2 = w := by
      rw [hmem1]; simp only [kemOp2InnerLoadSum, evalStoreWorldStmt]
    have hLS :
        let e2 := (evalStoreWorldStmt [] kemOp2InnerLoadSum e1 w1).1
        e2 135 = BitVec.ofNat 64 fj ∧
        e2 140 = BitVec.ofNat 64 sumMod ∧
        e2 141 = BitVec.ofNat 64 fjl + 3329#64 := by
      simp only [kemOp2InnerLoadSum, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv1.s1, hinv1.s24, h132, h134, hmem1, readU16_zext64_eq]
      exact ⟨rfl, bvAddModQ_eq fj fjl hfjLt hfjlLt, rfl⟩
    obtain ⟨e2, w2, hp2⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2InnerLoadSum e1 w1)
    rw [hp2] at hinv2 h127_2 h132_2 h134_2 hmem2 hLS ⊢
    dsimp only at hinv2 h127_2 h132_2 h134_2 hmem2 hLS ⊢
    rcases hLS with ⟨h135, h140, h141⟩
    have hinv3 := kemInv_preserved kemOp2InnerDiffMul (by decide) e2 w2 hinv2
    have h132_3 := (evalSW_preserves_unwritten [] 132 kemOp2InnerDiffMul (by decide) e2 w2).trans h132_2
    have h134_3 := (evalSW_preserves_unwritten [] 134 kemOp2InnerDiffMul (by decide) e2 w2).trans h134_2
    have h140_3 := (evalSW_preserves_unwritten [] 140 kemOp2InnerDiffMul (by decide) e2 w2).trans h140
    have hmem3 : (evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2).2 = w := by
      rw [hmem2]; simp only [kemOp2InnerDiffMul, evalStoreWorldStmt]
    have hDM :
        let e3 := (evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2).1
        e3 146 = BitVec.ofNat 64 (z * diffMod) ∧
        e3 148 = (BitVec.ofNat 64 (z * diffMod) * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64) := by
      simp only [kemOp2InnerDiffMul, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv2.s14, hinv2.s24, hinv2.s26, h127_2, h135, h141,
        bvSubModQ_eq fjl fj hfjlLt hfjLt]
      have hmul : BitVec.ofNat 64 z * BitVec.ofNat 64 diffMod = BitVec.ofNat 64 (z * diffMod) :=
        bv64_ofNat_mul z diffMod (by omega) (by unfold q at hz; omega) (by unfold q at hdiffLt; omega)
      change BitVec.ofNat 64 z * BitVec.ofNat 64 diffMod = _ ∧
          (BitVec.ofNat 64 z * BitVec.ofNat 64 diffMod * 1290167#64) >>> ((32#64 : BitVec 64).toNat % 64) = _
      rw [hmul]
      exact ⟨rfl, rfl⟩
    obtain ⟨e3, w3, hp3⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2InnerDiffMul e2 w2)
    rw [hp3] at hinv3 h132_3 h134_3 h140_3 hmem3 hDM ⊢
    dsimp only at hinv3 h132_3 h134_3 h140_3 hmem3 hDM ⊢
    rcases hDM with ⟨h146, h148⟩
    simp only [kemOp2InnerRedStores, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv3.s1, hinv3.s24, h132_3, h134_3, h140_3, h146, h148, hmem3]
    change writeU16
      (writeU16 w.mem (io + BitVec.ofNat 64 (2 * j)) (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 sumMod)))
      (io + BitVec.ofNat 64 (2 * jl))
      (BitVec.extractLsb' 0 16 (bvBarrettReduce (BitVec.ofNat 64 (z * diffMod)))) = _
    rw [bvBarrettReduce_ofNat_eq (z * diffMod) hzDiffLt]
  have hzeta' : ∀ k : Nat, k < 128 →
      readU16Nat (evalStoreWorldStmt [] kemOp2InnerBody e w).2.mem (ctx + 256#64) k = fips203Zeta k := by
    rw [hmemEq]
    exact zeta_preserved_writeU16_io hdisj _ jl hjlLt _
      (zeta_preserved_writeU16_io hdisj _ j hjLt _ hzeta)
  have hpoly' : polyOfMem (evalStoreWorldStmt [] kemOp2InnerBody e w).2.mem io =
      ((polyOfMem w.mem io).set j sumMod).set jl prodMod := by
    rw [hmemEq, polyOfMem_writeU16 _ io jl hjlLt _ (Nat.lt_trans hprodLt (by unfold q; decide)),
        polyOfMem_writeU16 _ io j hjLt _ (Nat.lt_trans hsumLt (by unfold q; decide))]
  have hcan' : PolyCanonical (polyOfMem (evalStoreWorldStmt [] kemOp2InnerBody e w).2.mem io) := by
    rw [hpoly']
    exact polyCanonical_set (polyCanonical_set hcan hjLt hsumLt) hjlLt hprodLt
  dsimp only [nttInvButterfly]
  rw [hfjEq, hfjlEq]
  exact ⟨hinv', h117', h118', h124', h127', hzeta', hpoly', hcan'⟩

private theorem kemOp2Inner_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (z len start : Nat) (hz : z < q) :
    ∀ (base k : Nat), start + base + k + len ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 118 = BitVec.ofNat 64 len →
      e 124 = BitVec.ofNat 64 start →
      e 127 = BitVec.ofNat 64 z →
      e 128 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp2InnerBody e0 w0
        (updateSlot e1 128 (i + 1#64), w1)) base k e w
      KemInv ctx io res.1 ∧
      res.1 117 = e 117 ∧ res.1 118 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = fips203NttInvInner z len start (polyOfMem w.mem io) base k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv h118 _ _ _ hzeta hcan
    exact ⟨hinv, rfl, h118, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro hlim e w hinv h118 h124 h127 h128 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2InnerBody e w)
    rw [evalSWForIter_succ_body kemOp2InnerBody 128 base k e w e1 w1 hstepEq]
    have hstep := kemOp2Inner_step ctx io hdisj z len start base hz (by omega) e w hinv h118 h124 h127 h128 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h117_1, h118_1, h124_1, h127_1, hzeta1, hpoly1, hcan1⟩
    have hnext128 : updateSlot e1 128 (BitVec.ofNat 64 base + 1#64) 128 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 128 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h118_1)
      ((updateSlot_ne (by decide)).trans h124_1)
      ((updateSlot_ne (by decide)).trans h127_1)
      hnext128 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h117_2, h118_2, hzeta2, hpoly2, hcan2⟩
    have h117_mid : updateSlot e1 128 (BitVec.ofNat 64 base + 1#64) 117 = e 117 := by
      rw [updateSlot_ne (by decide)]; exact h117_1
    refine ⟨hinv2, h117_2.trans h117_mid, h118_2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1]; rfl

private theorem kemOp2Blk_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (len zi blk : Nat)
    (hlenPos : 0 < len) (hziLo : 1 ≤ zi) (hziHi : zi < 128)
    (hblk : (blk + 1) * (2 * len) ≤ 256)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h117 : e 117 = BitVec.ofNat 64 zi)
    (h118 : e 118 = BitVec.ofNat 64 len)
    (h120 : e 120 = BitVec.ofNat 64 (2 * len))
    (h123 : e 123 = BitVec.ofNat 64 blk)
    (hzeta : ∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] kemOp2BlkBody e w
    KemInv ctx io res.1 ∧
    res.1 117 = BitVec.ofNat 64 (zi - 1) ∧
    res.1 118 = BitVec.ofNat 64 len ∧
    res.1 120 = BitVec.ofNat 64 (2 * len) ∧
    (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
    polyOfMem res.2.mem io =
      fips203NttInvInner (fips203Zeta zi) len (blk * (2 * len)) (polyOfMem w.mem io) 0 len ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  unfold kemOp2BlkBody
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  let prep := StoreWorldStmt.pair (.binOp .mul 124 123 120) (.pair (.binOp .shl 125 117 5) (.binOp .band 126 125 23))
  have hlenLt : len ≤ 128 := by
    have : 2 * len ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hblkLt : blk < 256 := by
    have : blk + 1 ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hstart : blk * (2 * len) + 2 * len ≤ 256 := by
    have : (blk + 1) * (2 * len) = blk * (2 * len) + 2 * len := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h120_prep : (evalStoreWorldStmt [] prep e w).1 120 = BitVec.ofNat 64 (2 * len) :=
    (evalSW_preserves_unwritten [] 120 prep (by decide) e w).trans h120
  have hprep1 :
      let e1 := (evalStoreWorldStmt [] prep e w).1
      KemInv ctx io e1 ∧
      e1 117 = BitVec.ofNat 64 zi ∧
      e1 118 = BitVec.ofNat 64 len ∧
      e1 124 = BitVec.ofNat 64 (blk * (2 * len)) ∧
      e1 126 = BitVec.ofNat 64 (2 * zi) ∧
      (evalStoreWorldStmt [] prep e w).2 = w := by
    have hinv1 := kemInv_preserved prep (by decide) e w hinv
    have h117_1 := (evalSW_preserves_unwritten [] 117 prep (by decide) e w).trans h117
    have h118_1 := (evalSW_preserves_unwritten [] 118 prep (by decide) e w).trans h118
    refine ⟨hinv1, h117_1, h118_1, ?_, ?_, by simp only [prep, evalStoreWorldStmt]⟩
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h123, h120]
      exact bv64_ofNat_mul blk (2 * len) (by omega) (by omega) (by omega)
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, hinv.s23, h117, bv64_shl1_and255 zi hziHi]
  generalize hp1 : evalStoreWorldStmt [] prep e w = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hprep1 h120_prep
  dsimp only at hprep1 h120_prep
  rcases hprep1 with ⟨hinv1, h117_1, h118_1, h124_1, h126_1, hmem1⟩
  let e2 := updateSlot (updateSlot e1 127 (BitVec.ofNat 64 (fips203Zeta zi))) 117 (BitVec.ofNat 64 (zi - 1))
  have hstep2 :
      evalStoreWorldStmt [] (.binOp .sub 117 117 5)
        (evalStoreWorldStmt [] (.load .ram .u16 127 28 126) e1 w1).1
        (evalStoreWorldStmt [] (.load .ram .u16 127 28 126) e1 w1).2 = (e2, w) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s5, hinv1.s28, h117_1, h126_1, hmem1,
      readU16_zext64_eq, hzeta zi hziHi, bv64_ofNat_sub zi 1 hziLo (by omega)]
    rfl
  dsimp only
  rw [hstep2]
  dsimp only
  rw [evalSW_forLoop_eq]
  have he2_118 : e2 118 = BitVec.ofNat 64 len := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h118_1]
  have he2_117 : e2 117 = BitVec.ofNat 64 (zi - 1) := by
    simp only [e2, updateSlot, beq_self_eq_true, ↓reduceIte]
  have he2_124 : e2 124 = BitVec.ofNat 64 (blk * (2 * len)) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h124_1]
  have he2_127 : e2 127 = BitVec.ofNat 64 (fips203Zeta zi) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  have hinv2 : KemInv ctx io e2 :=
    kemInv_update_fresh (kemInv_update_fresh hinv1 (by decide)) (by decide)
  rw [he2_118, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  have hinner := kemOp2Inner_iter ctx io hdisj (fips203Zeta zi) len (blk * (2 * len))
    (powModQ_lt_q zeta (bitRev7 zi)) 0 len (by omega)
    (updateSlot e2 128 0#64) w
    (kemInv_update_fresh hinv2 (by decide))
    ((updateSlot_ne (by decide)).trans he2_118)
    ((updateSlot_ne (by decide)).trans he2_124)
    ((updateSlot_ne (by decide)).trans he2_127)
    rfl hzeta hcan
  rcases hinner with ⟨hinv3, h117_3, h118_3, hzeta3, hpoly3, hcan3⟩
  refine ⟨hinv3, h117_3.trans ((updateSlot_ne (by decide)).trans he2_117), h118_3, ?_, hzeta3, hpoly3, hcan3⟩
  have h120_loop : (evalSWForIter (fun i e0 w0 =>
      let (e1, w1) := evalStoreWorldStmt [] kemOp2InnerBody e0 w0
      (updateSlot e1 128 (i + 1#64), w1)) 0 len (updateSlot e2 128 0#64) w).1 120 =
      (evalStoreWorldStmt [] (.forLoop 118 128 kemOp2InnerBody) e2 w).1 120 := by
    rw [evalSW_forLoop_eq, he2_118, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  rw [h120_loop, evalSW_preserves_unwritten [] 120 (.forLoop 118 128 kemOp2InnerBody) (by decide)]
  simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact h120_prep

private theorem kemOp2Blk_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat), k ≤ zi → zi < 128 → (base + k) * (2 * len) ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 117 = BitVec.ofNat 64 zi →
      e 118 = BitVec.ofNat 64 len →
      e 120 = BitVec.ofNat 64 (2 * len) →
      e 123 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp2BlkBody e0 w0
        (updateSlot e1 123 (i + 1#64), w1)) base k e w
      let spec := fips203NttInvBlks len zi (polyOfMem w.mem io) base k
      KemInv ctx io res.1 ∧
      res.1 117 = BitVec.ofNat 64 spec.1 ∧
      res.1 118 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = spec.2 ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi _ _ _ e w hinv h117 h118 _ _ hzeta hcan
    exact ⟨hinv, h117, h118, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hkLe hziHi hblkLim e w hinv h117 h118 h120 h123 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2BlkBody e w)
    rw [evalSWForIter_succ_body kemOp2BlkBody 123 base k e w e1 w1 hstepEq]
    simp only [fips203NttInvBlks]
    have hstepLim : (base + 1) * (2 * len) ≤ 256 := by
      have : base + 1 ≤ base + (k + 1) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right (2 * len) this) hblkLim
    have hstep := kemOp2Blk_step ctx io hdisj len zi base hlenPos (by omega) hziHi hstepLim
      e w hinv h117 h118 h120 h123 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h117_1, h118_1, h120_1, hzeta1, hpoly1, hcan1⟩
    have hbaseLt : base < 256 := by
      have : base + 1 ≤ (base + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hnext123 : updateSlot e1 123 (BitVec.ofNat 64 base + 1#64) 123 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (zi - 1) (by omega) (by omega)
      (by rw [show base + 1 + k = base + (k + 1) by omega]; exact hblkLim)
      (updateSlot e1 123 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h117_1)
      ((updateSlot_ne (by decide)).trans h118_1)
      ((updateSlot_ne (by decide)).trans h120_1)
      hnext123 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h117_2, h118_2, hzeta2, hpoly2, hcan2⟩
    rw [hpoly1] at h117_2 hpoly2
    exact ⟨hinv2, h117_2, h118_2, hzeta2, hpoly2, hcan2⟩

private theorem kemOp2Stage_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512) :
    ∀ (stg k zi : Nat), stg + k ≤ 7 → zi = 2 ^ (7 - stg) - 1 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 117 = BitVec.ofNat 64 zi →
      e 118 = BitVec.ofNat 64 (2 * 2 ^ stg) →
      e 119 = BitVec.ofNat 64 stg →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp2StageBody e0 w0
        (updateSlot e1 119 (i + 1#64), w1)) stg k e w
      KemInv ctx io res.1 ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = fips203NttInvStages zi (2 * 2 ^ stg) (polyOfMem w.mem io) stg k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro stg k
  induction k generalizing stg with
  | zero =>
    intro zi _ _ e w hinv _ _ _ hzeta hcan
    exact ⟨hinv, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hlim hziEq e w hinv h117 h118 h119 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2StageBody e w)
    rw [evalSWForIter_succ_body kemOp2StageBody 119 stg k e w e1 w1 hstepEq]
    simp only [fips203NttInvStages]
    have hstgLt : stg < 7 := by omega
    let len := 2 * 2 ^ stg
    let nBlks := 2 ^ (6 - stg)
    have hpowLe64 : 2 ^ stg ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 6)
    have hpowPos : 0 < 2 ^ stg := Nat.two_pow_pos stg
    have hlenPos : 0 < len := by omega
    have hlenLe128 : len ≤ 128 := by omega
    have hnBlksLe64 : nBlks ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 - stg ≤ 6)
    have hnBlksPos : 0 < nBlks := Nat.two_pow_pos (6 - stg)
    have h2powSplit : 2 ^ (7 - stg) = 2 * nBlks := by
      have hsub : 7 - stg = (6 - stg) + 1 := by omega
      rw [hsub, Nat.pow_succ]; omega
    have hziHi : zi < 128 := by
      have : 2 ^ (7 - stg) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hnBlksLeZi : nBlks ≤ zi := by omega
    have hblkProd : nBlks * (2 * len) = 256 := by
      have hmul : 2 ^ (6 - stg) * 2 ^ stg = 2 ^ 6 := by
        rw [← Nat.pow_add, show 6 - stg + stg = 6 by omega]
      calc nBlks * (2 * len) = 4 * (2 ^ (6 - stg) * 2 ^ stg) := by
            simp only [nBlks, len]
            rw [← Nat.mul_assoc 2 2 (2 ^ stg), show 2 * 2 = 4 from rfl,
                Nat.mul_left_comm (2 ^ (6 - stg)) 4 (2 ^ stg)]
        _ = 4 * 2 ^ 6 := by rw [hmul]
        _ = 256 := by decide
    have hstage :
        let p1 := evalStoreWorldStmt [] kemOp2StageBody e w
        let blks := fips203NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks
        KemInv ctx io p1.1 ∧
        p1.1 117 = BitVec.ofNat 64 blks.1 ∧
        p1.1 118 = BitVec.ofNat 64 (2 * len) ∧
        (∀ idx : Nat, idx < 128 → readU16Nat p1.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
        polyOfMem p1.2.mem io = blks.2 ∧
        PolyCanonical (polyOfMem p1.2.mem io) := by
      unfold kemOp2StageBody
      rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
      let pAStmt := StoreWorldStmt.pair (.binOp .shl 120 118 5) (.binOp .sub 121 10 119)
      let eA := (evalStoreWorldStmt [] pAStmt e w).1
      have hinvA : KemInv ctx io eA := kemInv_preserved pAStmt (by decide) e w hinv
      have h117A : eA 117 = BitVec.ofNat 64 zi :=
        (evalSW_preserves_unwritten [] 117 pAStmt (by decide) e w).trans h117
      have h118A : eA 118 = BitVec.ofNat 64 len :=
        (evalSW_preserves_unwritten [] 118 pAStmt (by decide) e w).trans h118
      have h120A : eA 120 = BitVec.ofNat 64 (2 * len) := by
        simp only [eA, pAStmt, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h118]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len * 2 ^ 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * len < 2 ^ 64)]
        omega
      have h121A : eA 121 = BitVec.ofNat 64 (6 - stg) := by
        simp only [eA, pAStmt, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s10, h119]
        exact bv64_ofNat_sub 6 stg (by omega) (by decide)
      have hmemA : (evalStoreWorldStmt [] pAStmt e w).2 = w := by
        simp only [pAStmt, evalStoreWorldStmt]
      let eB := updateSlot eA 122 (BitVec.ofNat 64 nBlks)
      have hstepB : evalStoreWorldStmt [] (.binOp .shl 122 5 121) eA w = (eB, w) := by
        simp only [eB, evalStoreWorldStmt, evalScalarBinOp, hinvA.s5, h121A]
        congr 2
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : 6 - stg < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 6 - stg < 64), Nat.one_mul,
            Nat.mod_eq_of_lt (by omega : nBlks < 2 ^ 64)]
      dsimp only [pAStmt] at hmemA ⊢
      have hmemA' : (evalStoreWorldStmt [] (.pair (.binOp .shl 120 118 5) (.binOp .sub 121 10 119)) e w).2 = w := hmemA
      rw [hmemA', hstepB]
      dsimp only
      have hinvB : KemInv ctx io eB := kemInv_update_fresh hinvA (by decide)
      have hloopC :
          let pC := evalStoreWorldStmt [] (.forLoop 122 123 kemOp2BlkBody) eB w
          let blks := fips203NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks
          KemInv ctx io pC.1 ∧
          pC.1 117 = BitVec.ofNat 64 blks.1 ∧
          pC.1 118 = BitVec.ofNat 64 len ∧
          (∀ idx : Nat, idx < 128 → readU16Nat pC.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
          polyOfMem pC.2.mem io = blks.2 ∧
          PolyCanonical (polyOfMem pC.2.mem io) := by
        dsimp only
        rw [evalSW_forLoop_eq]
        have heB122 : eB 122 = BitVec.ofNat 64 nBlks := updateSlot_eq
        rw [heB122, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nBlks < 2 ^ 64)]
        exact kemOp2Blk_iter ctx io hdisj len hlenPos 0 nBlks zi hnBlksLeZi hziHi (by rw [Nat.zero_add, hblkProd]; exact Nat.le_refl _)
          (updateSlot eB 123 0#64) w
          (kemInv_update_fresh hinvB (by decide))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h117A))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h118A))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h120A))
          rfl hzeta hcan
      obtain ⟨eC, wC, hpC⟩ := exists_prod_eq (evalStoreWorldStmt [] (.forLoop 122 123 kemOp2BlkBody) eB w)
      rw [hpC] at hloopC ⊢
      dsimp only at hloopC ⊢
      rcases hloopC with ⟨hinvC, h117C, h118C, hzetaC, hpolyC, hcanC⟩
      refine ⟨kemInv_preserved (.binOp .shl 118 118 5) (by decide) eC wC hinvC,
              (evalSW_preserves_unwritten [] 117 (.binOp .shl 118 118 5) (by decide) eC wC).trans h117C,
              ?_, hzetaC, hpolyC, hcanC⟩
      simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
        hinvC.s5, h118C]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len * 2 ^ 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * len < 2 ^ 64)]
      omega
    have hblksZi : ∀ (b m z0 : Nat) (p0 : PolyTree 8),
        (fips203NttInvBlks len z0 p0 b m).1 = z0 - m := by
      intro b m
      induction m generalizing b with
      | zero => intro z0 _; simp [fips203NttInvBlks]
      | succ m ihm =>
        intro z0 p0
        simp only [fips203NttInvBlks]
        rw [ihm (b + 1) (z0 - 1)]; omega
    rw [hstepEq] at hstage
    dsimp only at hstage
    rcases hstage with ⟨hinv1, h117_1, h118_1, hzeta1, hpoly1, hcan1⟩
    have hziNext : (fips203NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks).1 = 2 ^ (7 - (stg + 1)) - 1 := by
      rw [hblksZi, hziEq, h2powSplit]
      have : 7 - (stg + 1) = 6 - stg := by omega
      rw [this]; omega
    have hlenNext : 2 * len = 2 * 2 ^ (stg + 1) := by
      simp only [len, Nat.pow_succ]; omega
    have hnext119 : updateSlot e1 119 (BitVec.ofNat 64 stg + 1#64) 119 = BitVec.ofNat 64 (stg + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (stg + 1) (fips203NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks).1
      (by omega) hziNext
      (updateSlot e1 119 (BitVec.ofNat 64 stg + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h117_1)
      ((updateSlot_ne (by decide)).trans (by rw [← hlenNext]; exact h118_1))
      hnext119 hzeta1 hcan1
    rcases hrec with ⟨hinv2, hzeta2, hpoly2, hcan2⟩
    refine ⟨hinv2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1, ← hlenNext]

private theorem kemOp2Scale_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512)
    (i : Nat) (hi : i < 256)
    (e : SlotEnv) (w : World) (hinv : KemInv ctx io e)
    (h154 : e 154 = BitVec.ofNat 64 i)
    (hzeta : ∀ k : Nat, k < 128 → readU16Nat w.mem (ctx + 256#64) k = fips203Zeta k)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] kemOp2ScaleBody e w
    KemInv ctx io res.1 ∧
    (∀ k : Nat, k < 128 → readU16Nat res.2.mem (ctx + 256#64) k = fips203Zeta k) ∧
    polyOfMem res.2.mem io = (polyOfMem w.mem io).set i (((polyOfMem w.mem io).get i * inv128) % q) ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  have hinv' := kemInv_preserved kemOp2ScaleBody (by decide) e w hinv
  let fi := readU16Nat w.mem io i
  have hfiEq : (polyOfMem w.mem io).get i = fi := polyOfMem_get w.mem io i hi
  have hfiLt : fi < q := by rw [← hfiEq]; exact hcan i hi
  have hprodLt : fi * inv128 < 2 ^ 28 := by unfold q inv128 at *; omega
  have hmodLt : (fi * inv128) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hmemEq : (evalStoreWorldStmt [] kemOp2ScaleBody e w).2.mem =
      writeU16 w.mem (io + BitVec.ofNat 64 (2 * i))
        (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 ((fi * inv128) % q))) := by
    simp only [kemOp2ScaleBody, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth,
      updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s1, hinv.s5, hinv.s14, hinv.s22, hinv.s24, hinv.s25, hinv.s26,
      h154, bv64_shl1_and511 i hi, readU16_zext64_eq]
    have hmul : BitVec.ofNat 64 fi * 3303#64 = BitVec.ofNat 64 (fi * inv128) :=
      bv64_ofNat_mul fi 3303 (by unfold inv128 at hprodLt; omega) (by unfold q at hfiLt; omega) (by decide)
    rw [hmul]
    change writeU16 w.mem (io + BitVec.ofNat 64 (2 * i))
      (BitVec.extractLsb' 0 16 (bvBarrettReduce (BitVec.ofNat 64 (fi * inv128)))) = _
    rw [bvBarrettReduce_ofNat_eq (fi * inv128) hprodLt]
  have hzeta' : ∀ k : Nat, k < 128 →
      readU16Nat (evalStoreWorldStmt [] kemOp2ScaleBody e w).2.mem (ctx + 256#64) k = fips203Zeta k := by
    rw [hmemEq]; exact zeta_preserved_writeU16_io hdisj w.mem i hi _ hzeta
  have hpoly' : polyOfMem (evalStoreWorldStmt [] kemOp2ScaleBody e w).2.mem io =
      (polyOfMem w.mem io).set i ((fi * inv128) % q) := by
    rw [hmemEq, polyOfMem_writeU16 w.mem io i hi _ (Nat.lt_trans hmodLt (by unfold q; decide))]
  have hcan' : PolyCanonical (polyOfMem (evalStoreWorldStmt [] kemOp2ScaleBody e w).2.mem io) := by
    rw [hpoly']; exact polyCanonical_set hcan hi hmodLt
  rw [hfiEq]
  exact ⟨hinv', hzeta', hpoly', hcan'⟩

private theorem kemOp2Scale_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 512 io 512) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      KemInv ctx io e →
      e 154 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 128 → readU16Nat w.mem (ctx + 256#64) idx = fips203Zeta idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] kemOp2ScaleBody e0 w0
        (updateSlot e1 154 (i + 1#64), w1)) base k e w
      KemInv ctx io res.1 ∧
      (∀ idx : Nat, idx < 128 → readU16Nat res.2.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem res.2.mem io = fips203NttInvScale (polyOfMem w.mem io) base k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ hzeta hcan
    exact ⟨hinv, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro hlim e w hinv h154 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2ScaleBody e w)
    rw [evalSWForIter_succ_body kemOp2ScaleBody 154 base k e w e1 w1 hstepEq]
    simp only [fips203NttInvScale]
    have hstep := kemOp2Scale_step ctx io hdisj base (by omega) e w hinv h154 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, hzeta1, hpoly1, hcan1⟩
    have hnext154 : updateSlot e1 154 (BitVec.ofNat 64 base + 1#64) 154 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 154 (BitVec.ofNat 64 base + 1#64)) w1
      (kemInv_update_fresh hinv1 (by decide)) hnext154 hzeta1 hcan1
    rcases hrec with ⟨hinv2, hzeta2, hpoly2, hcan2⟩
    refine ⟨hinv2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1]

private theorem evalSW_mainOps_op2 (e : SlotEnv) (w : World)
    (h38 : e 38 = 1#64) (h32 : e 32 = 0#64) (h33 : e 33 = 1#64)
    (h34 : e 34 = 0#64) (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) :
    evalStoreWorldStmt [] kemMainOps e w =
      evalStoreWorldStmt [] (.pair kemTableBody kemOp2Body) e w := by
  obtain ⟨et, wt, htabEq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemTableBody e w)
  have htab : evalStoreWorldStmt [] (.ifNz 38 kemTableBody .nop) e w = (et, wt) :=
    (evalSW_ifNz_true 38 kemTableBody e w h38).trans htabEq
  have h32' : et 32 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 32 kemTableBody (by decide) e w).trans h32
    rw [htabEq] at h; exact h
  have h33' : et 33 = 1#64 := by
    have h := (evalSW_preserves_unwritten [] 33 kemTableBody (by decide) e w).trans h33
    rw [htabEq] at h; exact h
  have h34' : et 34 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 34 kemTableBody (by decide) e w).trans h34
    rw [htabEq] at h; exact h
  have h35' : et 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 kemTableBody (by decide) e w).trans h35
    rw [htabEq] at h; exact h
  have h36' : et 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 kemTableBody (by decide) e w).trans h36
    rw [htabEq] at h; exact h
  obtain ⟨e2, w2, hop2Eq⟩ := exists_prod_eq (evalStoreWorldStmt [] kemOp2Body et wt)
  have hop2 : evalStoreWorldStmt [] (.ifNz 33 kemOp2Body .nop) et wt = (e2, w2) :=
    (evalSW_ifNz_true 33 kemOp2Body et wt h33').trans hop2Eq
  have h34'' : e2 34 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 34 kemOp2Body (by decide) et wt).trans h34'
    rw [hop2Eq] at h; exact h
  have h35'' : e2 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 kemOp2Body (by decide) et wt).trans h35'
    rw [hop2Eq] at h; exact h
  have h36'' : e2 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 kemOp2Body (by decide) et wt).trans h36'
    rw [hop2Eq] at h; exact h
  have hLeft : evalStoreWorldStmt [] (.pair kemIfTable (.pair kemIfOp1 kemIfOp2)) e w = (e2, w2) := by
    unfold kemIfTable kemIfOp1 kemIfOp2
    rw [evalSW_pair_step htab, evalSW_pair_step (evalSW_ifNz_false 32 _ et wt h32'), hop2]
  unfold kemMainOps kemIfOp3 kemIfOp4 kemIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 34 _ e2 w2 h34''),
      evalSW_pair_step (evalSW_ifNz_false 35 _ e2 w2 h35''),
      evalSW_ifNz_false 36 _ e2 w2 h36'',
      evalSW_pair_step htabEq, hop2Eq]

private theorem mlkem1024NttProg_op2_exact (ctx io arg : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan ctx 512 io 512)
    (hf : PolyCanonical (polyOfMem mem io)) :
    let res := evalStoreWorldProg mlkem1024NttProg [] ctx io 2#64 arg mem
    res.1 = 0#64 ∧
    zetaOfMem res.2 (ctx + 256#64) = fips203ZetaTree ∧
    polyOfMem res.2 io = fips203NttInv (polyOfMem mem io) ∧
    PolyCanonical (polyOfMem res.2 io) := by
  dsimp only
  rw [evalSW_mlkemProg_split]
  have hp := kemPrefixAll_eval ctx io 2#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] kemPrefixAll (initSlotEnv ctx io 2#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, _, _, h32, h33, h34, h35, h36, h38, hmem3⟩
  dsimp only at hinv3 h32 h33 h34 h35 h36 h38 hmem3 ⊢
  have h32' : e3 32 = 0#64 := h32.trans (by decide)
  have h33' : e3 33 = 1#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h38' : e3 38 = 1#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op2 e3 w3 h38' h32' h33' h34' h35' h36']
  have htab := kemTableBody_exact ctx io e3 w3 hinv3
  apply evalSW_pair_elim kemTableBody kemOp2Body e3 w3
    (fun et wt => KemInv ctx io et ∧
      (∀ k : Nat, k < 128 → readU16Nat wt.mem (ctx + 256#64) k = fips203Zeta k) ∧
      (∀ addr : BitVec 64, (∀ off : Nat, off < 512 → addr ≠ ctx + BitVec.ofNat 64 off) → wt.mem addr = w3.mem addr))
    (fun eR wR => eR 31 = 0#64 ∧
      zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
      polyOfMem wR.mem io = fips203NttInv (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
    htab
  intro et wt ⟨hinvT, hzetaT, houtT⟩
  have hpolyT : polyOfMem wt.mem io = polyOfMem mem io := by
    apply PolyTree.ext
    intro idx hidx
    rw [polyOfMem_get wt.mem io idx hidx, polyOfMem_get mem io idx hidx]
    unfold readU16Nat readU16
    have hb0 := houtT (io + BitVec.ofNat 64 (2 * idx))
      (fun off hoff => (hdisj off (2 * idx) hoff (by omega)).symm)
    have hb1 := houtT (io + BitVec.ofNat 64 (2 * idx) + 1#64)
      (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (2 * idx + 1) hoff (by omega)).symm)
    rw [hmem3] at hb0 hb1
    rw [hb0, hb1]
  unfold kemOp2Body
  rw [evalSW_pair_eq]
  let eInit := updateSlot (updateSlot et 117 127#64) 118 2#64
  have hinitEq : evalStoreWorldStmt [] (.pair (.copy 117 15) (.copy 118 6)) et wt = (eInit, wt) := by
    simp only [eInit, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinvT.s15, hinvT.s6]
  rw [hinitEq]
  dsimp only
  have hinvInit : KemInv ctx io eInit :=
    kemInv_update_fresh (kemInv_update_fresh hinvT (by decide)) (by decide)
  apply evalSW_pair_elim (.forLoop 11 119 kemOp2StageBody) (.pair (.forLoop 18 154 kemOp2ScaleBody) (.copy 31 4)) eInit wt
    (fun es ws => KemInv ctx io es ∧
      (∀ idx : Nat, idx < 128 → readU16Nat ws.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
      polyOfMem ws.mem io = fips203NttInvStages 127 2 (polyOfMem mem io) 0 7 ∧
      PolyCanonical (polyOfMem ws.mem io))
    (fun eR wR => eR 31 = 0#64 ∧
      zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
      polyOfMem wR.mem io = fips203NttInv (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
  · refine evalSW_forLoop_elim 11 119 kemOp2StageBody eInit wt 7 (by rw [hinvInit.s11]; rfl)
      (fun es ws => KemInv ctx io es ∧
        (∀ idx : Nat, idx < 128 → readU16Nat ws.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
        polyOfMem ws.mem io = fips203NttInvStages 127 2 (polyOfMem mem io) 0 7 ∧
        PolyCanonical (polyOfMem ws.mem io)) (fun n hn => ?_)
    have hstages := kemOp2Stage_iter ctx io hdisj 0 n 127 (by omega) (by decide)
      (updateSlot eInit 119 0#64) wt
      (kemInv_update_fresh hinvInit (by decide))
      rfl rfl rfl hzetaT (by rw [hpolyT]; exact hf)
    rcases hstages with ⟨hinvS, hzetaS, hpolyS, hcanS⟩
    rw [hpolyT, show 2 * 2 ^ 0 = 2 from rfl] at hpolyS
    refine ⟨hinvS, hzetaS, ?_, hcanS⟩
    rw [hpolyS, hn]
  · intro es ws ⟨hinvS, hzetaS, hpolyS, hcanS⟩
    apply evalSW_pair_elim (.forLoop 18 154 kemOp2ScaleBody) (.copy 31 4) es ws
      (fun ec wc => KemInv ctx io ec ∧
        (∀ idx : Nat, idx < 128 → readU16Nat wc.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
        polyOfMem wc.mem io = fips203NttInv (polyOfMem mem io) ∧
        PolyCanonical (polyOfMem wc.mem io))
      (fun eR wR => eR 31 = 0#64 ∧
        zetaOfMem wR.mem (ctx + 256#64) = fips203ZetaTree ∧
        polyOfMem wR.mem io = fips203NttInv (polyOfMem mem io) ∧
        PolyCanonical (polyOfMem wR.mem io))
    · refine evalSW_forLoop_elim 18 154 kemOp2ScaleBody es ws 256 (by rw [hinvS.s18]; rfl)
        (fun ec wc => KemInv ctx io ec ∧
          (∀ idx : Nat, idx < 128 → readU16Nat wc.mem (ctx + 256#64) idx = fips203Zeta idx) ∧
          polyOfMem wc.mem io = fips203NttInv (polyOfMem mem io) ∧
          PolyCanonical (polyOfMem wc.mem io)) (fun n hn => ?_)
      have hscale := kemOp2Scale_iter ctx io hdisj 0 n (by omega)
        (updateSlot es 154 0#64) ws
        (kemInv_update_fresh hinvS (by decide))
        rfl hzetaS hcanS
      rcases hscale with ⟨hinvC, hzetaC, hpolyC, hcanC⟩
      rw [hpolyS] at hpolyC
      refine ⟨hinvC, hzetaC, ?_, hcanC⟩
      rw [hpolyC, hn]; rfl
    · intro ec wc ⟨hinvC, hzetaC, hpolyC, hcanC⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, hinvC.s4]
      · simp only [evalStoreWorldStmt]
        apply PolyTree.ext; intro idx hidx
        rw [zetaOfMem_get _ _ idx hidx, hzetaC idx hidx]
        unfold fips203ZetaTree; rw [PolyTree.get_ofFn fips203Zeta 7 0 idx hidx, Nat.zero_add]
      · simp only [evalStoreWorldStmt]; exact hpolyC
      · simp only [evalStoreWorldStmt]; exact hcanC

/-- **Theorem (`mlkem1024Ntt_x86_bytes_nttInv_eq`)**:
End-to-end universal algebraic-to-machine-byte equivalence for `op = 2` (NIST FIPS 203
Algorithm 10 Inverse NTT + `128^{-1} = 3303` scaling + BitRev7 zeta table generation)
directly on the verbatim 7,171-byte x86-64 binary `mlkem1024NttChunks.flatten`! -/
theorem mlkem1024Ntt_x86_bytes_nttInv_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (hdisjBuf : DisjointSpan init.rdi 512 init.rsi 512)
    (hf : PolyCanonical (polyOfMem init.mem0 init.rsi))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        zetaOfMem post.mem (init.rdi + 256#64) = fips203ZetaTree ∧
        polyOfMem post.mem init.rsi = fips203NttInv (polyOfMem init.mem0 init.rsi) ∧
        PolyCanonical (polyOfMem post.mem init.rsi) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  intro havoc
  have hsound := mlkem1024Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop] at hrax hmemEq
  have hop2 := mlkem1024NttProg_op2_exact init.rdi init.rsi init.rcx init.mem0 hdisjBuf hf
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax]; exact hop2.1
  · rw [hmemEq]; exact hop2.2.1
  · rw [hmemEq]; exact hop2.2.2.1
  · rw [hmemEq]; exact hop2.2.2.2

/-! ============================================================================
    SECTION 8: Universal NIST FIPS 203 `INTT(NTT(f)) = f` Across All `3329^256`
               Polynomials, 4-Call Convolution Theorem Directly on the 7,171 B
               x86-64 Binary, & Constructive `NobleNonVacuous` Witnesses
    ============================================================================ -/

private theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

private def strictFwdStageZ (zt : PolyTree 7) (stg : Nat) (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i =>
    if i % (2 * (128 / 2 ^ stg)) < 128 / 2 ^ stg then
      (nttFwdButterfly (p.get i) (p.get (i + 128 / 2 ^ stg))
        (zt.get (2 ^ stg + i / (2 * (128 / 2 ^ stg))))).1
    else
      (nttFwdButterfly (p.get (i - 128 / 2 ^ stg)) (p.get i)
        (zt.get (2 ^ stg + i / (2 * (128 / 2 ^ stg))))).2) 0 8

private def strictInvStageZ (zt : PolyTree 7) (stg : Nat) (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i =>
    if i % (2 * (2 * 2 ^ stg)) < 2 * 2 ^ stg then
      (nttInvButterfly (p.get i) (p.get (i + 2 * 2 ^ stg))
        (zt.get (2 * 2 ^ (6 - stg) - 1 - i / (2 * (2 * 2 ^ stg))))).1
    else
      (nttInvButterfly (p.get (i - 2 * 2 ^ stg)) (p.get i)
        (zt.get (2 * 2 ^ (6 - stg) - 1 - i / (2 * (2 * 2 ^ stg))))).2) 0 8

private def strictScale (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i => (p.get i * inv128) % q) 0 8

private def strictMulZ (zt : PolyTree 7) (f g : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i =>
    let z := zt.get (i / 2)
    let gam := (((z * z) % q) * 17) % q
    if i % 2 = 0 then
      (baseCaseMultiply (f.get (2 * (i / 2))) (f.get (2 * (i / 2) + 1))
                        (g.get (2 * (i / 2))) (g.get (2 * (i / 2) + 1)) gam).1
    else
      (baseCaseMultiply (f.get (2 * (i / 2))) (f.get (2 * (i / 2) + 1))
                        (g.get (2 * (i / 2))) (g.get (2 * (i / 2) + 1)) gam).2) 0 8

private def polyScale (c : Nat) (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i => (c * p.get i) % q) 0 8

private theorem fips203ZetaTree_get (k : Nat) (hk : k < 128) :
    fips203ZetaTree.get k = fips203Zeta k := by
  unfold fips203ZetaTree
  rw [PolyTree.get_ofFn fips203Zeta 7 0 k hk, Nat.zero_add]

private theorem fips203NttFwdInner_get (z len start : Nat) :
    ∀ (base k : Nat) (p : PolyTree 8), start + base + k + len ≤ 256 → base + k ≤ len →
    ∀ idx : Nat, idx < 256 →
      (fips203NttFwdInner z len start p base k).get idx =
        if start + base ≤ idx ∧ idx < start + base + k then
          (nttFwdButterfly (p.get idx) (p.get (idx + len)) z).1
        else if start + base + len ≤ idx ∧ idx < start + base + k + len then
          (nttFwdButterfly (p.get (idx - len)) (p.get idx) z).2
        else
          p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro p _ _ idx _
    simp only [fips203NttFwdInner]
    rw [ite_false_of (by omega), ite_false_of (by omega)]
  | succ k ih =>
    intro p hlim hbk idx hidx
    simp only [fips203NttFwdInner]
    let j := start + base
    let jl := j + len
    let bf := nttFwdButterfly (p.get j) (p.get jl) z
    let p1 := (p.set j bf.1).set jl bf.2
    rw [ih (base + 1) p1 (by omega) (by omega) idx hidx]
    have hjLt : j < 256 := by omega
    have hjlLt : jl < 256 := by omega
    have hp1Get : ∀ m : Nat, m < 256 → m ≠ j → m ≠ jl → p1.get m = p.get m := by
      intro m hm hmj hmjl
      dsimp only [p1]
      rw [PolyTree.get_set_ne _ jl m hjlLt hm (Ne.symm hmjl), PolyTree.get_set_ne _ j m hjLt hm (Ne.symm hmj)]
    by_cases hc1 : start + (base + 1) ≤ idx ∧ idx < start + (base + 1) + k
    · rw [ite_true_of hc1, ite_true_of (by omega)]
      rw [hp1Get idx hidx (by omega) (by omega), hp1Get (idx + len) (by omega) (by omega) (by omega)]
    · by_cases hc2 : start + (base + 1) + len ≤ idx ∧ idx < start + (base + 1) + k + len
      · rw [ite_false_of hc1, ite_true_of hc2, ite_false_of (by omega), ite_true_of (by omega)]
        rw [hp1Get (idx - len) (by omega) (by omega) (by omega), hp1Get idx hidx (by omega) (by omega)]
      · rw [ite_false_of hc1, ite_false_of hc2]
        by_cases heq1 : idx = j
        · subst heq1
          rw [ite_true_of (by omega)]
          dsimp only [p1]
          rw [PolyTree.get_set_ne _ jl j hjlLt hjLt (by omega), PolyTree.get_set_eq _ j hjLt]
        · by_cases heq2 : idx = jl
          · subst heq2
            rw [ite_false_of (by omega), ite_true_of (by omega)]
            dsimp only [p1]
            rw [PolyTree.get_set_eq _ jl hjlLt, show jl - len = j by omega]
          · rw [ite_false_of (by omega), ite_false_of (by omega)]
            exact hp1Get idx hidx heq1 heq2

private theorem fips203NttFwdBlks_get (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat) (p : PolyTree 8), (base + k) * (2 * len) ≤ 256 →
    (fips203NttFwdBlks len zi p base k).1 = zi + k ∧
    ∀ idx : Nat, idx < 256 →
      (fips203NttFwdBlks len zi p base k).2.get idx =
        if base * (2 * len) ≤ idx ∧ idx < (base + k) * (2 * len) then
          if idx % (2 * len) < len then
            (nttFwdButterfly (p.get idx) (p.get (idx + len)) (fips203Zeta (zi + (idx / (2 * len) - base)))).1
          else
            (nttFwdButterfly (p.get (idx - len)) (p.get idx) (fips203Zeta (zi + (idx / (2 * len) - base)))).2
        else p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi p _
    refine ⟨by simp [fips203NttFwdBlks], fun idx _ => ?_⟩
    simp only [fips203NttFwdBlks, Nat.add_zero]
    rw [ite_false_of (by omega)]
  | succ k ih =>
    intro zi p hlim
    simp only [fips203NttFwdBlks]
    have hstepLim : base * (2 * len) + 0 + len + len ≤ 256 := by
      have h1 : (base + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    let p1 := fips203NttFwdInner (fips203Zeta zi) len (base * (2 * len)) p 0 len
    have hrec := ih (base + 1) (zi + 1) p1 (by rw [show base + 1 + k = base + (k + 1) by omega]; exact hlim)
    refine ⟨by rw [hrec.1]; omega, fun idx hidx => ?_⟩
    rw [hrec.2 idx hidx]
    have hb1 : (base + 1) * (2 * len) = base * (2 * len) + 2 * len := by rw [Nat.add_mul, Nat.one_mul]
    have hbk : (base + 1 + k) * (2 * len) = (base + (k + 1)) * (2 * len) := by congr 1; omega
    rw [hbk]
    by_cases hRest : (base + 1) * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len)
    · have hFull : base * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len) := by omega
      rw [ite_true_of hRest, ite_true_of hFull]
      have hblkGe : base + 1 ≤ idx / (2 * len) := by
        rw [Nat.le_div_iff_mul_le (by omega)]; exact hRest.1
      have hziEq : zi + 1 + (idx / (2 * len) - (base + 1)) = zi + (idx / (2 * len) - base) := by omega
      rw [hziEq]
      have hp1Out : ∀ m : Nat, m < 256 → (base + 1) * (2 * len) ≤ m → p1.get m = p.get m := by
        intro m hm hmGe
        dsimp only [p1]
        rw [fips203NttFwdInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) m hm]
        rw [ite_false_of (by omega), ite_false_of (by omega)]
      by_cases hoff : idx % (2 * len) < len
      · rw [ite_true_of hoff, ite_true_of hoff]
        have hidxLenLt : idx + len < 256 := by
          have hdivMod : idx = (idx / (2 * len)) * (2 * len) + idx % (2 * len) := by
            have := Nat.div_add_mod idx (2 * len); rw [Nat.mul_comm] at this; omega
          have hblkLt : idx / (2 * len) < base + (k + 1) := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hRest.2
          have hmul : (idx / (2 * len) + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        rw [hp1Out idx hidx hRest.1, hp1Out (idx + len) hidxLenLt (by omega)]
      · rw [ite_false_of hoff, ite_false_of hoff]
        have hsubGe : (base + 1) * (2 * len) ≤ idx - len := by
          have hdivMod : idx = (idx / (2 * len)) * (2 * len) + idx % (2 * len) := by
            have := Nat.div_add_mod idx (2 * len); rw [Nat.mul_comm] at this; omega
          have hmul : (base + 1) * (2 * len) ≤ (idx / (2 * len)) * (2 * len) :=
            Nat.mul_le_mul_right _ hblkGe
          omega
        rw [hp1Out (idx - len) (by omega) hsubGe, hp1Out idx hidx hRest.1]
    · rw [ite_false_of hRest]
      dsimp only [p1]
      rw [fips203NttFwdInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) idx hidx]
      by_cases hThis : base * (2 * len) ≤ idx ∧ idx < (base + 1) * (2 * len)
      · have hFull : base * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len) := by
          have : (base + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [ite_true_of hFull]
        have hblkEq : idx / (2 * len) = base := by
          have h1 : base ≤ idx / (2 * len) := (Nat.le_div_iff_mul_le (by omega)).mpr hThis.1
          have h2 : idx / (2 * len) < base + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hThis.2
          omega
        have hoffEq : idx % (2 * len) = idx - base * (2 * len) := by
          have hdm := Nat.div_add_mod idx (2 * len)
          rw [hblkEq, Nat.mul_comm] at hdm; omega
        rw [hblkEq, Nat.sub_self, hoffEq]
        by_cases hoff : idx - base * (2 * len) < len
        · rw [ite_true_of (by omega), ite_true_of hoff, Nat.add_zero]
        · rw [ite_false_of (by omega), ite_true_of (by omega), ite_false_of hoff, Nat.add_zero]
      · have hnotFull : ¬(base * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len)) := by omega
        rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of hnotFull]

private theorem fips203NttFwdBlks_eq_strict (stg : Nat) (hstg : stg < 7) (p : PolyTree 8) :
    (fips203NttFwdBlks (128 / 2 ^ stg) (2 ^ stg) p 0 (2 ^ stg)).1 = 2 ^ (stg + 1) ∧
    (fips203NttFwdBlks (128 / 2 ^ stg) (2 ^ stg) p 0 (2 ^ stg)).2 = strictFwdStageZ fips203ZetaTree stg p := by
  have hlenMul : 2 ^ stg * (128 / 2 ^ stg) = 128 := by
    have hdvd : 2 ^ stg ∣ 128 := by
      rw [show (128 : Nat) = 2 ^ 7 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mul_div_cancel' hdvd
  have hlenPos : 0 < 128 / 2 ^ stg := by
    cases h : 128 / 2 ^ stg with
    | zero => rw [h, Nat.mul_zero] at hlenMul; omega
    | succ _ => exact Nat.zero_lt_succ _
  have h256 : (0 + 2 ^ stg) * (2 * (128 / 2 ^ stg)) = 256 := by
    rw [Nat.zero_add, Nat.mul_left_comm, hlenMul]
  have hget := fips203NttFwdBlks_get (128 / 2 ^ stg) hlenPos 0 (2 ^ stg) (2 ^ stg) p (by rw [h256]; exact Nat.le_refl _)
  refine ⟨by rw [hget.1, Nat.pow_succ]; omega, ?_⟩
  apply PolyTree.ext
  intro idx hidx
  rw [hget.2 idx hidx]
  unfold strictFwdStageZ
  rw [PolyTree.get_ofFn _ 8 0 idx hidx]
  have hcond : 0 * (2 * (128 / 2 ^ stg)) ≤ idx ∧ idx < (0 + 2 ^ stg) * (2 * (128 / 2 ^ stg)) := by
    rw [h256]; omega
  rw [ite_true_of hcond]
  simp only [Nat.zero_add, Nat.sub_zero]
  have hblkLt : idx / (2 * (128 / 2 ^ stg)) < 2 ^ stg := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.zero_add] at h256; rw [h256]; exact hidx
  have hpowLe64 : 2 ^ stg ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 6)
  rw [fips203ZetaTree_get _ (by omega)]

private theorem fips203NttFwd_eq_strict (p : PolyTree 8) :
    fips203NttFwd p =
      strictFwdStageZ fips203ZetaTree 6 (strictFwdStageZ fips203ZetaTree 5
        (strictFwdStageZ fips203ZetaTree 4 (strictFwdStageZ fips203ZetaTree 3
          (strictFwdStageZ fips203ZetaTree 2 (strictFwdStageZ fips203ZetaTree 1
            (strictFwdStageZ fips203ZetaTree 0 p)))))) := by
  unfold fips203NttFwd
  have s0 := fips203NttFwdBlks_eq_strict 0 (by decide) p
  have s1 := fips203NttFwdBlks_eq_strict 1 (by decide) (strictFwdStageZ fips203ZetaTree 0 p)
  have s2 := fips203NttFwdBlks_eq_strict 2 (by decide) (strictFwdStageZ fips203ZetaTree 1 (strictFwdStageZ fips203ZetaTree 0 p))
  have s3 := fips203NttFwdBlks_eq_strict 3 (by decide) (strictFwdStageZ fips203ZetaTree 2 (strictFwdStageZ fips203ZetaTree 1 (strictFwdStageZ fips203ZetaTree 0 p)))
  have s4 := fips203NttFwdBlks_eq_strict 4 (by decide) (strictFwdStageZ fips203ZetaTree 3 (strictFwdStageZ fips203ZetaTree 2 (strictFwdStageZ fips203ZetaTree 1 (strictFwdStageZ fips203ZetaTree 0 p))))
  have s5 := fips203NttFwdBlks_eq_strict 5 (by decide) (strictFwdStageZ fips203ZetaTree 4 (strictFwdStageZ fips203ZetaTree 3 (strictFwdStageZ fips203ZetaTree 2 (strictFwdStageZ fips203ZetaTree 1 (strictFwdStageZ fips203ZetaTree 0 p)))))
  have s6 := fips203NttFwdBlks_eq_strict 6 (by decide) (strictFwdStageZ fips203ZetaTree 5 (strictFwdStageZ fips203ZetaTree 4 (strictFwdStageZ fips203ZetaTree 3 (strictFwdStageZ fips203ZetaTree 2 (strictFwdStageZ fips203ZetaTree 1 (strictFwdStageZ fips203ZetaTree 0 p))))))
  simp only [fips203NttFwdStages, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.2]

private theorem fips203NttInvInner_get (z len start : Nat) :
    ∀ (base k : Nat) (p : PolyTree 8), start + base + k + len ≤ 256 → base + k ≤ len →
    ∀ idx : Nat, idx < 256 →
      (fips203NttInvInner z len start p base k).get idx =
        if start + base ≤ idx ∧ idx < start + base + k then
          (nttInvButterfly (p.get idx) (p.get (idx + len)) z).1
        else if start + base + len ≤ idx ∧ idx < start + base + k + len then
          (nttInvButterfly (p.get (idx - len)) (p.get idx) z).2
        else
          p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro p _ _ idx _
    simp only [fips203NttInvInner]
    rw [ite_false_of (by omega), ite_false_of (by omega)]
  | succ k ih =>
    intro p hlim hbk idx hidx
    simp only [fips203NttInvInner]
    let j := start + base
    let jl := j + len
    let bf := nttInvButterfly (p.get j) (p.get jl) z
    let p1 := (p.set j bf.1).set jl bf.2
    rw [ih (base + 1) p1 (by omega) (by omega) idx hidx]
    have hjLt : j < 256 := by omega
    have hjlLt : jl < 256 := by omega
    have hp1Get : ∀ m : Nat, m < 256 → m ≠ j → m ≠ jl → p1.get m = p.get m := by
      intro m hm hmj hmjl
      dsimp only [p1]
      rw [PolyTree.get_set_ne _ jl m hjlLt hm (Ne.symm hmjl), PolyTree.get_set_ne _ j m hjLt hm (Ne.symm hmj)]
    by_cases hc1 : start + (base + 1) ≤ idx ∧ idx < start + (base + 1) + k
    · rw [ite_true_of hc1, ite_true_of (by omega)]
      rw [hp1Get idx hidx (by omega) (by omega), hp1Get (idx + len) (by omega) (by omega) (by omega)]
    · by_cases hc2 : start + (base + 1) + len ≤ idx ∧ idx < start + (base + 1) + k + len
      · rw [ite_false_of hc1, ite_true_of hc2, ite_false_of (by omega), ite_true_of (by omega)]
        rw [hp1Get (idx - len) (by omega) (by omega) (by omega), hp1Get idx hidx (by omega) (by omega)]
      · rw [ite_false_of hc1, ite_false_of hc2]
        by_cases heq1 : idx = j
        · subst heq1
          rw [ite_true_of (by omega)]
          dsimp only [p1]
          rw [PolyTree.get_set_ne _ jl j hjlLt hjLt (by omega), PolyTree.get_set_eq _ j hjLt]
        · by_cases heq2 : idx = jl
          · subst heq2
            rw [ite_false_of (by omega), ite_true_of (by omega)]
            dsimp only [p1]
            rw [PolyTree.get_set_eq _ jl hjlLt, show jl - len = j by omega]
          · rw [ite_false_of (by omega), ite_false_of (by omega)]
            exact hp1Get idx hidx heq1 heq2

private theorem fips203NttInvBlks_get (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat) (p : PolyTree 8), k ≤ zi → (base + k) * (2 * len) ≤ 256 →
    (fips203NttInvBlks len zi p base k).1 = zi - k ∧
    ∀ idx : Nat, idx < 256 →
      (fips203NttInvBlks len zi p base k).2.get idx =
        if base * (2 * len) ≤ idx ∧ idx < (base + k) * (2 * len) then
          if idx % (2 * len) < len then
            (nttInvButterfly (p.get idx) (p.get (idx + len)) (fips203Zeta (zi - (idx / (2 * len) - base)))).1
          else
            (nttInvButterfly (p.get (idx - len)) (p.get idx) (fips203Zeta (zi - (idx / (2 * len) - base)))).2
        else p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi p _ _
    refine ⟨by simp [fips203NttInvBlks], fun idx _ => ?_⟩
    simp only [fips203NttInvBlks, Nat.add_zero]
    rw [ite_false_of (by omega)]
  | succ k ih =>
    intro zi p hkz hlim
    simp only [fips203NttInvBlks]
    have hstepLim : base * (2 * len) + 0 + len + len ≤ 256 := by
      have h1 : (base + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    let p1 := fips203NttInvInner (fips203Zeta zi) len (base * (2 * len)) p 0 len
    have hrec := ih (base + 1) (zi - 1) p1 (by omega)
      (by rw [show base + 1 + k = base + (k + 1) by omega]; exact hlim)
    refine ⟨by rw [hrec.1]; omega, fun idx hidx => ?_⟩
    rw [hrec.2 idx hidx]
    have hb1 : (base + 1) * (2 * len) = base * (2 * len) + 2 * len := by rw [Nat.add_mul, Nat.one_mul]
    have hbk : (base + 1 + k) * (2 * len) = (base + (k + 1)) * (2 * len) := by congr 1; omega
    rw [hbk]
    by_cases hRest : (base + 1) * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len)
    · have hFull : base * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len) := by omega
      rw [ite_true_of hRest, ite_true_of hFull]
      have hblkGe : base + 1 ≤ idx / (2 * len) := by
        rw [Nat.le_div_iff_mul_le (by omega)]; exact hRest.1
      have hziEq : zi - 1 - (idx / (2 * len) - (base + 1)) = zi - (idx / (2 * len) - base) := by omega
      rw [hziEq]
      have hp1Out : ∀ m : Nat, m < 256 → (base + 1) * (2 * len) ≤ m → p1.get m = p.get m := by
        intro m hm hmGe
        dsimp only [p1]
        rw [fips203NttInvInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) m hm]
        rw [ite_false_of (by omega), ite_false_of (by omega)]
      by_cases hoff : idx % (2 * len) < len
      · rw [ite_true_of hoff, ite_true_of hoff]
        have hidxLenLt : idx + len < 256 := by
          have hdivMod : idx = (idx / (2 * len)) * (2 * len) + idx % (2 * len) := by
            have := Nat.div_add_mod idx (2 * len); rw [Nat.mul_comm] at this; omega
          have hblkLt : idx / (2 * len) < base + (k + 1) := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hRest.2
          have hmul : (idx / (2 * len) + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        rw [hp1Out idx hidx hRest.1, hp1Out (idx + len) hidxLenLt (by omega)]
      · rw [ite_false_of hoff, ite_false_of hoff]
        have hsubGe : (base + 1) * (2 * len) ≤ idx - len := by
          have hdivMod : idx = (idx / (2 * len)) * (2 * len) + idx % (2 * len) := by
            have := Nat.div_add_mod idx (2 * len); rw [Nat.mul_comm] at this; omega
          have hmul : (base + 1) * (2 * len) ≤ (idx / (2 * len)) * (2 * len) :=
            Nat.mul_le_mul_right _ hblkGe
          omega
        rw [hp1Out (idx - len) (by omega) hsubGe, hp1Out idx hidx hRest.1]
    · rw [ite_false_of hRest]
      dsimp only [p1]
      rw [fips203NttInvInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) idx hidx]
      by_cases hThis : base * (2 * len) ≤ idx ∧ idx < (base + 1) * (2 * len)
      · have hFull : base * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len) := by
          have : (base + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [ite_true_of hFull]
        have hblkEq : idx / (2 * len) = base := by
          have h1 : base ≤ idx / (2 * len) := (Nat.le_div_iff_mul_le (by omega)).mpr hThis.1
          have h2 : idx / (2 * len) < base + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hThis.2
          omega
        have hoffEq : idx % (2 * len) = idx - base * (2 * len) := by
          have hdm := Nat.div_add_mod idx (2 * len)
          rw [hblkEq, Nat.mul_comm] at hdm; omega
        rw [hblkEq, Nat.sub_self, hoffEq]
        by_cases hoff : idx - base * (2 * len) < len
        · rw [ite_true_of (by omega), ite_true_of hoff, Nat.sub_zero]
        · rw [ite_false_of (by omega), ite_true_of (by omega), ite_false_of hoff, Nat.sub_zero]
      · have hnotFull : ¬(base * (2 * len) ≤ idx ∧ idx < (base + (k + 1)) * (2 * len)) := by omega
        rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of hnotFull]

private theorem fips203NttInvBlks_eq_strict (stg : Nat) (hstg : stg < 7) (p : PolyTree 8) :
    (fips203NttInvBlks (2 * 2 ^ stg) (2 * 2 ^ (6 - stg) - 1) p 0 (2 ^ (6 - stg))).1 = 2 ^ (6 - stg) - 1 ∧
    (fips203NttInvBlks (2 * 2 ^ stg) (2 * 2 ^ (6 - stg) - 1) p 0 (2 ^ (6 - stg))).2 =
      strictInvStageZ fips203ZetaTree stg p := by
  have hlenPos : 0 < 2 * 2 ^ stg := by have := Nat.two_pow_pos stg; omega
  have hnPos : 0 < 2 ^ (6 - stg) := Nat.two_pow_pos (6 - stg)
  have h256 : (0 + 2 ^ (6 - stg)) * (2 * (2 * 2 ^ stg)) = 256 := by
    rw [Nat.zero_add]
    have hmul : 2 ^ (6 - stg) * 2 ^ stg = 2 ^ 6 := by
      rw [← Nat.pow_add, show 6 - stg + stg = 6 by omega]
    calc 2 ^ (6 - stg) * (2 * (2 * 2 ^ stg))
        = 4 * (2 ^ (6 - stg) * 2 ^ stg) := by
            rw [← Nat.mul_assoc 2 2 (2 ^ stg), show 2 * 2 = 4 from rfl,
                Nat.mul_left_comm (2 ^ (6 - stg)) 4 (2 ^ stg)]
      _ = 4 * 2 ^ 6 := by rw [hmul]
      _ = 256 := by decide
  have hget := fips203NttInvBlks_get (2 * 2 ^ stg) hlenPos 0 (2 ^ (6 - stg)) (2 * 2 ^ (6 - stg) - 1) p
    (by omega) (by rw [h256]; exact Nat.le_refl _)
  refine ⟨by rw [hget.1]; omega, ?_⟩
  apply PolyTree.ext
  intro idx hidx
  rw [hget.2 idx hidx]
  unfold strictInvStageZ
  rw [PolyTree.get_ofFn _ 8 0 idx hidx]
  have hcond : 0 * (2 * (2 * 2 ^ stg)) ≤ idx ∧ idx < (0 + 2 ^ (6 - stg)) * (2 * (2 * 2 ^ stg)) := by
    rw [h256]; omega
  rw [ite_true_of hcond]
  simp only [Nat.zero_add, Nat.sub_zero]
  have hpowLe64 : 2 ^ (6 - stg) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 - stg ≤ 6)
  have hlt128 : 2 * 2 ^ (6 - stg) - 1 - idx / (2 * (2 * 2 ^ stg)) < 128 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  rw [fips203ZetaTree_get _ hlt128]

private theorem fips203NttInvScale_get :
    ∀ (base k : Nat) (p : PolyTree 8), base + k ≤ 256 →
    ∀ idx : Nat, idx < 256 →
      (fips203NttInvScale p base k).get idx =
        if base ≤ idx ∧ idx < base + k then (p.get idx * inv128) % q else p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro p _ idx _
    simp only [fips203NttInvScale, Nat.add_zero]
    rw [ite_false_of (by omega)]
  | succ k ih =>
    intro p hlim idx hidx
    simp only [fips203NttInvScale]
    rw [ih (base + 1) _ (by omega) idx hidx]
    by_cases hRest : base + 1 ≤ idx ∧ idx < base + 1 + k
    · rw [ite_true_of hRest, ite_true_of (by omega)]
      rw [PolyTree.get_set_ne _ base idx (by omega) hidx (by omega)]
    · rw [ite_false_of hRest]
      by_cases heq : idx = base
      · subst heq
        rw [ite_true_of (by omega), PolyTree.get_set_eq _ idx hidx]
      · rw [ite_false_of (by omega), PolyTree.get_set_ne _ base idx (by omega) hidx (Ne.symm heq)]

private theorem fips203NttInv_eq_strict (p : PolyTree 8) :
    fips203NttInv p =
      strictScale (strictInvStageZ fips203ZetaTree 6 (strictInvStageZ fips203ZetaTree 5
        (strictInvStageZ fips203ZetaTree 4 (strictInvStageZ fips203ZetaTree 3
          (strictInvStageZ fips203ZetaTree 2 (strictInvStageZ fips203ZetaTree 1
            (strictInvStageZ fips203ZetaTree 0 p))))))) := by
  unfold fips203NttInv
  have s0 := fips203NttInvBlks_eq_strict 0 (by decide) p
  have s1 := fips203NttInvBlks_eq_strict 1 (by decide) (strictInvStageZ fips203ZetaTree 0 p)
  have s2 := fips203NttInvBlks_eq_strict 2 (by decide) (strictInvStageZ fips203ZetaTree 1 (strictInvStageZ fips203ZetaTree 0 p))
  have s3 := fips203NttInvBlks_eq_strict 3 (by decide) (strictInvStageZ fips203ZetaTree 2 (strictInvStageZ fips203ZetaTree 1 (strictInvStageZ fips203ZetaTree 0 p)))
  have s4 := fips203NttInvBlks_eq_strict 4 (by decide) (strictInvStageZ fips203ZetaTree 3 (strictInvStageZ fips203ZetaTree 2 (strictInvStageZ fips203ZetaTree 1 (strictInvStageZ fips203ZetaTree 0 p))))
  have s5 := fips203NttInvBlks_eq_strict 5 (by decide) (strictInvStageZ fips203ZetaTree 4 (strictInvStageZ fips203ZetaTree 3 (strictInvStageZ fips203ZetaTree 2 (strictInvStageZ fips203ZetaTree 1 (strictInvStageZ fips203ZetaTree 0 p)))))
  have s6 := fips203NttInvBlks_eq_strict 6 (by decide) (strictInvStageZ fips203ZetaTree 5 (strictInvStageZ fips203ZetaTree 4 (strictInvStageZ fips203ZetaTree 3 (strictInvStageZ fips203ZetaTree 2 (strictInvStageZ fips203ZetaTree 1 (strictInvStageZ fips203ZetaTree 0 p))))))
  have hstages : fips203NttInvStages 127 2 p 0 7 =
      strictInvStageZ fips203ZetaTree 6 (strictInvStageZ fips203ZetaTree 5
        (strictInvStageZ fips203ZetaTree 4 (strictInvStageZ fips203ZetaTree 3
          (strictInvStageZ fips203ZetaTree 2 (strictInvStageZ fips203ZetaTree 1
            (strictInvStageZ fips203ZetaTree 0 p)))))) := by
    simp only [fips203NttInvStages, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.2]
  rw [hstages]
  apply PolyTree.ext
  intro idx hidx
  rw [fips203NttInvScale_get 0 256 _ (by decide) idx hidx]
  unfold strictScale
  have hcond : 0 ≤ idx ∧ idx < 0 + 256 := by omega
  rw [PolyTree.get_ofFn _ 8 0 idx hidx, ite_true_of hcond, Nat.zero_add]

private theorem fips203MultiplyNTTs_eq_strict (f g : PolyTree 8) :
    fips203MultiplyNTTs f g = strictMulZ fips203ZetaTree f g := by
  apply PolyTree.ext
  intro idx hidx
  unfold fips203MultiplyNTTs strictMulZ
  rw [PolyTree.get_ofFn _ 8 0 idx hidx, Nat.zero_add]
  dsimp only
  have hspec := fips203MultiplyNTTsAux_get f g 0 128 (PolyTree.ofFn (fun _ => 0) 0 8) (by decide) (idx / 2) (by omega) (by omega)
  have hpiLt : idx / 2 < 128 := by omega
  rw [fips203ZetaTree_get _ hpiLt, fips203Gamma_eq_sq_mul_17 (idx / 2)]
  generalize hpi : idx / 2 = pi at hspec ⊢
  by_cases hev : idx % 2 = 0
  · rw [ite_true_of hev]
    have hid : idx = 2 * pi := by omega
    rw [hid]; exact hspec.1
  · rw [ite_false_of hev]
    have hid : idx = 2 * pi + 1 := by omega
    rw [hid]; exact hspec.2

private theorem nttInv_nttFwd_butterfly_cancel (c a b zF zI : Nat)
    (hz : (zF * zI) % q = q - 1) :
    let (u, v) := nttFwdButterfly a b zF
    nttInvButterfly ((c * u) % q) ((c * v) % q) zI = ((2 * c * a) % q, (2 * c * b) % q) := by
  dsimp only [nttFwdButterfly, nttInvButterfly]
  have hqPos : 0 < q := by unfold q; decide
  have htLt : (zF * b) % q < q := Nat.mod_lt _ hqPos
  have hu : (c * ((a + (zF * b) % q) % q)) % q = (c * a + c * (zF * b)) % q := by
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  have hv : (c * ((a + q - (zF * b) % q) % q)) % q = (c * a + (q - 1) * (c * (zF * b))) % q := by
    rw [Nat.mul_mod_mod]
    have hsub : (a + q - (zF * b) % q) = a + (q - (zF * b) % q) := by omega
    rw [hsub, Nat.mul_add, Nat.add_mod]
    have hqt : (c * (q - (zF * b) % q)) % q = ((q - 1) * (c * (zF * b))) % q := by
      have h1 : (q - (zF * b) % q) % q = ((q - 1) * ((zF * b) % q)) % q := by
        have hmul : (q - 1) * ((zF * b) % q) + (zF * b) % q = q * ((zF * b) % q) := by
          calc (q - 1) * ((zF * b) % q) + (zF * b) % q
              = (q - 1) * ((zF * b) % q) + 1 * ((zF * b) % q) := by rw [Nat.one_mul]
            _ = (q - 1 + 1) * ((zF * b) % q) := (Nat.add_mul (q - 1) 1 _).symm
            _ = q * ((zF * b) % q) := by rw [show q - 1 + 1 = q by omega]
        have h2 : (q - (zF * b) % q + (zF * b) % q) % q = 0 := by
          rw [show q - (zF * b) % q + (zF * b) % q = q by omega, Nat.mod_self]
        have h3 : ((q - 1) * ((zF * b) % q) + (zF * b) % q) % q = 0 := by rw [hmul, Nat.mul_mod_right]
        have hlt1 : (q - (zF * b) % q) % q < q := Nat.mod_lt _ hqPos
        have hlt2 : ((q - 1) * ((zF * b) % q)) % q < q := Nat.mod_lt _ hqPos
        rw [Nat.add_mod] at h2 h3
        unfold q at h2 h3 hlt1 hlt2 htLt ⊢
        omega
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_mod (q - 1),
          Nat.mul_mod_mod c (zF * b), ← Nat.mul_mod]
    rw [hqt, ← Nat.add_mod]
  apply Prod.ext
  · dsimp only
    rw [Nat.add_mod, hu, hv, ← Nat.add_mod]
    have hsum : (c * a + c * (zF * b)) + (c * a + (q - 1) * (c * (zF * b))) =
        2 * c * a + q * (c * (zF * b)) := by
      have : (q - 1) * (c * (zF * b)) + c * (zF * b) = q * (c * (zF * b)) := by
        calc (q - 1) * (c * (zF * b)) + c * (zF * b)
            = (q - 1) * (c * (zF * b)) + 1 * (c * (zF * b)) := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * (c * (zF * b)) := (Nat.add_mul _ _ _).symm
          _ = q * (c * (zF * b)) := by rw [show q - 1 + 1 = q by omega]
      have h2 : c * a + c * a = 2 * c * a := by
        rw [show 2 * c * a = (c + c) * a by congr 1; omega, Nat.add_mul]
      omega
    rw [← Nat.add_mod, hsum, Nat.add_mul_mod_self_left]
  · dsimp only
    have hdiff : (((c * ((a + q - (zF * b) % q) % q)) % q) + q -
        ((c * ((a + (zF * b) % q) % q)) % q)) % q =
        ((2 * (q - 1)) * (c * (zF * b))) % q := by
      let U := (c * ((a + (zF * b) % q) % q)) % q
      let V := (c * ((a + q - (zF * b) % q) % q)) % q
      have hU : U < q := Nat.mod_lt _ hqPos
      have hV : V < q := Nat.mod_lt _ hqPos
      have hUeq : U = (c * a + c * (zF * b)) % q := hu
      have hVeq : V = (c * a + (q - 1) * (c * (zF * b))) % q := hv
      have hcheck : ((V + q - U) + U) % q = (((2 * (q - 1)) * (c * (zF * b))) + U) % q := by
        rw [show V + q - U + U = V + q by omega, Nat.add_mod_right, hVeq]
        rw [Nat.add_mod _ U, hUeq, Nat.mod_mod, ← Nat.add_mod]
        have h2q : 2 * (q - 1) * (c * (zF * b)) + (c * a + c * (zF * b)) =
            (c * a + (q - 1) * (c * (zF * b))) + q * (c * (zF * b)) := by
          have hmul : 2 * (q - 1) * (c * (zF * b)) + c * (zF * b) =
              (q - 1) * (c * (zF * b)) + q * (c * (zF * b)) := by
            have : (q - 1) * (c * (zF * b)) + c * (zF * b) = q * (c * (zF * b)) := by
              calc (q - 1) * (c * (zF * b)) + c * (zF * b)
                  = (q - 1) * (c * (zF * b)) + 1 * (c * (zF * b)) := by rw [Nat.one_mul]
                _ = (q - 1 + 1) * (c * (zF * b)) := (Nat.add_mul _ _ _).symm
                _ = q * (c * (zF * b)) := by rw [show q - 1 + 1 = q by omega]
            have h2m : 2 * (q - 1) * (c * (zF * b)) = (q - 1) * (c * (zF * b)) + (q - 1) * (c * (zF * b)) := by
              rw [show 2 * (q - 1) = (q - 1) + (q - 1) by omega, Nat.add_mul]
            omega
          omega
        rw [Nat.add_mod_mod, h2q, Nat.add_mul_mod_self_left]
      have hsub := congrArg (fun x => (x + (q - U)) % q) hcheck
      rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc,
          show U + (q - U) = q by omega, Nat.add_mod_right, Nat.add_mod_right] at hsub
      exact hsub
    rw [Nat.mul_mod, hdiff, ← Nat.mul_mod]
    have hrearr : zI * (2 * (q - 1) * (c * (zF * b))) = ((q - 1) * (zF * zI)) * (2 * c * b) := by
      have h1 : zI * (2 * (q - 1) * (c * (zF * b))) = 2 * (q - 1) * (zI * (c * (zF * b))) := by
        rw [Nat.mul_left_comm]
      have h2 : zI * (c * (zF * b)) = (zF * zI) * (c * b) := by
        calc zI * (c * (zF * b)) = c * (zI * (zF * b)) := Nat.mul_left_comm _ _ _
          _ = c * ((zF * zI) * b) := by rw [← Nat.mul_assoc zI zF b, Nat.mul_comm zI zF]
          _ = (zF * zI) * (c * b) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      rw [h1, h2]
      calc 2 * (q - 1) * ((zF * zI) * (c * b))
          = (q - 1) * (zF * zI) * (2 * (c * b)) := by
              rw [← Nat.mul_assoc (2 * (q - 1)) (zF * zI) (c * b),
                  Nat.mul_comm 2 (q - 1), Nat.mul_assoc (q - 1) 2 (zF * zI),
                  Nat.mul_comm 2 (zF * zI), ← Nat.mul_assoc (q - 1) (zF * zI) 2,
                  Nat.mul_assoc ((q - 1) * (zF * zI)) 2 (c * b)]
        _ = (q - 1) * (zF * zI) * (2 * c * b) := by rw [Nat.mul_assoc 2 c b]
    rw [Nat.mul_mod_mod, hrearr, Nat.mul_mod ((q - 1) * (zF * zI)),
        Nat.mul_mod (q - 1) (zF * zI), hz]
    have hsq1 : ((q - 1) % q * (q - 1)) % q = 1 := by unfold q; decide
    rw [hsq1, Nat.one_mul, Nat.mod_mod]

private theorem fips203_zeta_inv_pairs :
    ∀ stg : Fin 7, ∀ blk : Fin (2 ^ stg.val),
      (fips203Zeta (2 ^ stg.val + blk.val) * fips203Zeta (2 * 2 ^ stg.val - 1 - blk.val)) % q = q - 1 := by
  decide

private theorem strictInv_strictFwd_cancel (stg c : Nat) (hstg : stg < 7) (p : PolyTree 8) :
    strictInvStageZ fips203ZetaTree (6 - stg) (polyScale c (strictFwdStageZ fips203ZetaTree stg p)) =
      polyScale (2 * c) p := by
  apply PolyTree.ext
  intro idx hidx
  unfold strictInvStageZ polyScale strictFwdStageZ
  rw [PolyTree.get_ofFn _ 8 0 idx hidx, PolyTree.get_ofFn _ 8 0 idx hidx, Nat.zero_add]
  have hlenEq : 2 * 2 ^ (6 - stg) = 128 / 2 ^ stg := by
    have hmul : 2 ^ stg * (2 * 2 ^ (6 - stg)) = 128 := by
      calc 2 ^ stg * (2 * 2 ^ (6 - stg))
          = 2 * (2 ^ stg * 2 ^ (6 - stg)) := Nat.mul_left_comm _ _ _
        _ = 2 * 2 ^ 6 := by rw [← Nat.pow_add, show stg + (6 - stg) = 6 by omega]
        _ = 128 := by decide
    have hpos : 0 < 2 ^ stg := Nat.two_pow_pos stg
    exact Nat.eq_div_of_mul_eq_right (by omega) hmul
  have h6sub : 6 - (6 - stg) = stg := by omega
  rw [h6sub, hlenEq]
  let len := 128 / 2 ^ stg
  have hlenPos : 0 < len := by
    dsimp only [len]; rw [← hlenEq]; have := Nat.two_pow_pos (6 - stg); omega
  have hlenMul : 2 ^ stg * (2 * len) = 256 := by
    dsimp only [len]; rw [← hlenEq]
    calc 2 ^ stg * (2 * (2 * 2 ^ (6 - stg)))
        = 4 * (2 ^ stg * 2 ^ (6 - stg)) := by
            rw [← Nat.mul_assoc 2 2 _, show 2 * 2 = 4 from rfl, Nat.mul_left_comm]
      _ = 4 * 2 ^ 6 := by rw [← Nat.pow_add, show stg + (6 - stg) = 6 by omega]
      _ = 256 := by decide
  let blk := idx / (2 * len)
  let off := idx % (2 * len)
  have hblkLt : blk < 2 ^ stg := by
    rw [Nat.div_lt_iff_lt_mul (by omega), hlenMul]; exact hidx
  have hdivMod : idx = blk * (2 * len) + off := by
    dsimp only [blk, off]; have := Nat.div_add_mod idx (2 * len); rw [Nat.mul_comm] at this; exact this.symm
  have hpowLe64 : 2 ^ stg ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 6)
  have hlt128_inv : 2 * 2 ^ stg - 1 - blk < 128 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have hzPair : (fips203Zeta (2 ^ stg + blk) * fips203Zeta (2 * 2 ^ stg - 1 - blk)) % q = q - 1 :=
    fips203_zeta_inv_pairs ⟨stg, hstg⟩ ⟨blk, hblkLt⟩
  by_cases hoff : off < len
  · rw [ite_true_of hoff]
    have hidxLenLt : idx + len < 256 := by
      have h1 : (blk + 1) * (2 * len) ≤ 2 ^ stg * (2 * len) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [PolyTree.get_ofFn _ 8 0 idx hidx, PolyTree.get_ofFn _ 8 0 (idx + len) hidxLenLt,
        Nat.zero_add, Nat.zero_add,
        PolyTree.get_ofFn _ 8 0 idx hidx, PolyTree.get_ofFn _ 8 0 (idx + len) hidxLenLt,
        Nat.zero_add, Nat.zero_add]
    have hblk2 : (idx + len) / (2 * len) = blk := by
      have h1 : blk ≤ (idx + len) / (2 * len) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : (idx + len) / (2 * len) < blk + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
      omega
    have hoff2 : (idx + len) % (2 * len) = off + len := by
      have hdm := Nat.div_add_mod (idx + len) (2 * len)
      rw [hblk2, Nat.mul_comm] at hdm; omega
    rw [ite_true_of hoff, hoff2, ite_false_of (by omega), hblk2, show idx + len - len = idx by omega,
        fips203ZetaTree_get (2 ^ stg + blk) (by omega),
        fips203ZetaTree_get (2 * 2 ^ stg - 1 - blk) hlt128_inv]
    exact congrArg Prod.fst (nttInv_nttFwd_butterfly_cancel c (p.get idx) (p.get (idx + len)) _ _ hzPair)
  · rw [ite_false_of hoff]
    have hoffLt : off < 2 * len := Nat.mod_lt idx (by omega)
    have hsubLt : idx - len < 256 := by omega
    rw [PolyTree.get_ofFn _ 8 0 (idx - len) hsubLt, PolyTree.get_ofFn _ 8 0 idx hidx,
        Nat.zero_add, Nat.zero_add,
        PolyTree.get_ofFn _ 8 0 (idx - len) hsubLt, PolyTree.get_ofFn _ 8 0 idx hidx,
        Nat.zero_add, Nat.zero_add]
    have hblk2 : (idx - len) / (2 * len) = blk := by
      have h1 : blk ≤ (idx - len) / (2 * len) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : (idx - len) / (2 * len) < blk + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
      omega
    have hoff2 : (idx - len) % (2 * len) = off - len := by
      have hdm := Nat.div_add_mod (idx - len) (2 * len)
      rw [hblk2, Nat.mul_comm] at hdm; omega
    rw [hoff2, ite_true_of (by omega), ite_false_of hoff, hblk2, show idx - len + len = idx by omega,
        fips203ZetaTree_get (2 ^ stg + blk) (by omega),
        fips203ZetaTree_get (2 * 2 ^ stg - 1 - blk) hlt128_inv]
    exact congrArg Prod.snd (nttInv_nttFwd_butterfly_cancel c (p.get (idx - len)) (p.get idx) _ _ hzPair)

private theorem strictFwdStageZ_canonical (zt : PolyTree 7) (stg : Nat) (p : PolyTree 8) :
    PolyCanonical (strictFwdStageZ zt stg p) := by
  intro i hi
  unfold strictFwdStageZ
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add]
  dsimp only [nttFwdButterfly]
  split <;> exact Nat.mod_lt _ (by unfold q; decide)

private theorem polyScale_one (p : PolyTree 8) (hp : PolyCanonical p) :
    polyScale 1 p = p := by
  apply PolyTree.ext
  intro i hi
  unfold polyScale
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, Nat.one_mul, Nat.mod_eq_of_lt (hp i hi)]

/-- **Theorem (`fips203_ntt_intt_roundtrip_universal`)**:
Pure-Lean kernel-verified **UNIVERSAL** NIST FIPS 203 NTT→INTT round-trip theorem:
`∀ p ∈ Z_3329[X]/(X^256 + 1), INTT(NTT(p)) = p` across all `3329^256` canonical polynomials! -/
theorem fips203_ntt_intt_roundtrip_universal (p : PolyTree 8) (hp : PolyCanonical p) :
    fips203NttInv (fips203NttFwd p) = p := by
  rw [fips203NttFwd_eq_strict, fips203NttInv_eq_strict]
  rw [← polyScale_one (strictFwdStageZ fips203ZetaTree 6 _) (strictFwdStageZ_canonical fips203ZetaTree 6 _)]
  rw [strictInv_strictFwd_cancel 6 1 (by decide)]
  rw [strictInv_strictFwd_cancel 5 2 (by decide)]
  rw [strictInv_strictFwd_cancel 4 4 (by decide)]
  rw [strictInv_strictFwd_cancel 3 8 (by decide)]
  rw [strictInv_strictFwd_cancel 2 16 (by decide)]
  rw [strictInv_strictFwd_cancel 1 32 (by decide)]
  rw [strictInv_strictFwd_cancel 0 64 (by decide)]
  apply PolyTree.ext
  intro i hi
  unfold strictScale polyScale
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * 64 * p.get i * inv128 = (128 * inv128) * p.get i by rw [Nat.mul_right_comm],
      Nat.mul_mod, show (128 * inv128) % q = 1 by unfold inv128 q; decide, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt (hp i hi)]

/-! ### Exact FIPS 203 Appendix A Anchors & 4-Call Convolution Theorem on `(fipsVecF, fipsVecG)` -/

/-- Rich non-trivial 256-coefficient FIPS 203 test polynomial `f` (all coefficients `< 3329`). -/
def fipsVecF : PolyTree 8 :=
  PolyTree.ofFn (fun i => (17 * i * i + 257 * i + 31) % 3329) 0 8

private def fipsVecGCoeff (i : Nat) : Nat :=
  if i = 0 then 7
  else if i = 1 then 101
  else if i = 7 then 257
  else if i = 31 then 503
  else if i = 64 then 1009
  else if i = 127 then 1729
  else if i = 193 then 2580
  else if i = 255 then 3303
  else 0

/-- Non-trivial FIPS 203 test multiplier polynomial `g` exercising degree-0 through degree-255
negacyclic wrap-around (`X^256 ≡ -1 mod 3329`) with dense 256-coeff NTT image. -/
def fipsVecG : PolyTree 8 :=
  PolyTree.ofFn fipsVecGCoeff 0 8

/-- Exact FIPS 203 Appendix A BitRev7 zeta table anchor spot-checks (`ζ^{BitRev7(k)} mod 3329`). -/
theorem fips203_zeta_table_anchors :
    fips203ZetaTree.get 0 = 1 ∧
    fips203ZetaTree.get 1 = 1729 ∧
    fips203ZetaTree.get 2 = 2580 ∧
    fips203ZetaTree.get 3 = 3289 ∧
    fips203ZetaTree.get 64 = 17 ∧
    fips203ZetaTree.get 127 = 2154 := by
  decide

private theorem fipsVecF_canonical : PolyCanonical fipsVecF := by
  intro i hi
  unfold fipsVecF
  rw [PolyTree.get_ofFn _ 8 0 i hi]
  exact Nat.mod_lt _ (by decide)

private theorem fipsVecG_canonical : PolyCanonical fipsVecG := by
  intro i hi
  unfold fipsVecG fipsVecGCoeff
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add]
  unfold q
  repeat (split <;> try decide)

private def zipFwdLo (z : Nat) : {n : Nat} → PolyTree n → PolyTree n → PolyTree n
  | 0, .leaf a, .leaf b => .leaf ((a + (z * b) % q) % q)
  | _ + 1, .node al ar, .node bl br => .node (zipFwdLo z al bl) (zipFwdLo z ar br)

private def zipFwdHi (z : Nat) : {n : Nat} → PolyTree n → PolyTree n → PolyTree n
  | 0, .leaf a, .leaf b => .leaf ((a + q - (z * b) % q) % q)
  | _ + 1, .node al ar, .node bl br => .node (zipFwdHi z al bl) (zipFwdHi z ar br)

private def zipInvLo : {n : Nat} → PolyTree n → PolyTree n → PolyTree n
  | 0, .leaf a, .leaf b => .leaf ((a + b) % q)
  | _ + 1, .node al ar, .node bl br => .node (zipInvLo al bl) (zipInvLo ar br)

private def zipInvHi (z : Nat) : {n : Nat} → PolyTree n → PolyTree n → PolyTree n
  | 0, .leaf a, .leaf b => .leaf ((z * ((b + q - a) % q)) % q)
  | _ + 1, .node al ar, .node bl br => .node (zipInvHi z al bl) (zipInvHi z ar br)

private def treeFwdAt (zt : PolyTree 7) (blk : Nat) : {n : Nat} → (s : Nat) → PolyTree n → PolyTree n
  | 0, _, t => t
  | _ + 1, 0, .node l r => .node (zipFwdLo (zt.get blk) l r) (zipFwdHi (zt.get blk) l r)
  | _ + 1, s + 1, .node l r =>
      .node (treeFwdAt zt (2 * blk) s l) (treeFwdAt zt (2 * blk + 1) s r)

private def treeInvAt (zt : PolyTree 7) (blk : Nat) : {n : Nat} → (s : Nat) → PolyTree n → PolyTree n
  | 0, _, t => t
  | _ + 1, 0, .node l r => .node (zipInvLo l r) (zipInvHi (zt.get blk) l r)
  | _ + 1, s + 1, .node l r =>
      .node (treeInvAt zt (2 * blk + 1) s l) (treeInvAt zt (2 * blk) s r)

private def treeScale : {n : Nat} → PolyTree n → PolyTree n
  | 0, .leaf a => .leaf ((a * inv128) % q)
  | _ + 1, .node l r => .node (treeScale l) (treeScale r)

private def treeMulAt (zt : PolyTree 7) (pi : Nat) : {n : Nat} → PolyTree n → PolyTree n → PolyTree n
  | 1, .node (.leaf a0) (.leaf a1), .node (.leaf b0) (.leaf b1) =>
      let z := zt.get pi
      let gam := (z * z * 17) % q
      .node (.leaf ((a0 * b0 + ((a1 * b1) % q) * gam) % q))
            (.leaf ((a0 * b1 + a1 * b0) % q))
  | _ + 2, .node al ar, .node bl br =>
      .node (treeMulAt zt (2 * pi) al bl) (treeMulAt zt (2 * pi + 1) ar br)
  | _, a, _ => a

private theorem zipFwdLo_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipFwdLo z l r).get i = (nttFwdButterfly (l.get i) (r.get i) z).1
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipFwdLo, PolyTree.get]
      split
      · exact zipFwdLo_get z al bl i
      · exact zipFwdLo_get z ar br (i - 2 ^ _)

private theorem zipFwdHi_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipFwdHi z l r).get i = (nttFwdButterfly (l.get i) (r.get i) z).2
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipFwdHi, PolyTree.get]
      split
      · exact zipFwdHi_get z al bl i
      · exact zipFwdHi_get z ar br (i - 2 ^ _)

private theorem zipInvLo_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipInvLo l r).get i = (nttInvButterfly (l.get i) (r.get i) z).1
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipInvLo, PolyTree.get]
      split
      · exact zipInvLo_get z al bl i
      · exact zipInvLo_get z ar br (i - 2 ^ _)

private theorem zipInvHi_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipInvHi z l r).get i = (nttInvButterfly (l.get i) (r.get i) z).2
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipInvHi, PolyTree.get]
      split
      · exact zipInvHi_get z al bl i
      · exact zipInvHi_get z ar br (i - 2 ^ _)

private theorem treeFwdAt_get (zt : PolyTree 7) :
    ∀ {n : Nat} (s blk : Nat) (t : PolyTree n) (i : Nat), s < n → i < 2 ^ n →
      (treeFwdAt zt blk s t).get i =
        let len := 2 ^ (n - s - 1)
        let z := zt.get (blk * 2 ^ s + i / (2 * len))
        if i % (2 * len) < len then (nttFwdButterfly (t.get i) (t.get (i + len)) z).1
        else (nttFwdButterfly (t.get (i - len)) (t.get i) z).2
  | 0, _, _, _, _, hs, _ => by omega
  | m + 1, 0, blk, .node l r, i, _, hi => by
      dsimp only
      have hlen : 2 ^ (m + 1 - 0 - 1) = 2 ^ m := by congr 1
      have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hdiv0 : i / (2 * 2 ^ m) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : i % (2 * 2 ^ m) = i := Nat.mod_eq_of_lt (by omega)
      simp only [treeFwdAt, PolyTree.get, hlen, Nat.pow_zero, Nat.mul_one, hdiv0, Nat.add_zero, hmod]
      by_cases hlt : i < 2 ^ m
      · have hnot : ¬ (i + 2 ^ m < 2 ^ m) := by omega
        rw [ite_true_of hlt, ite_true_of hlt, ite_true_of hlt, ite_false_of hnot,
            show i + 2 ^ m - 2 ^ m = i by omega]
        exact zipFwdLo_get (zt.get blk) l r i
      · have hsub : i - 2 ^ m < 2 ^ m := by omega
        rw [ite_false_of hlt, ite_false_of hlt, ite_true_of hsub, ite_false_of hlt]
        exact zipFwdHi_get (zt.get blk) l r (i - 2 ^ m)
  | m + 1, s + 1, blk, .node l r, i, hs, hi => by
      have hs' : s < m := by omega
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hsubEq : m + 1 - (s + 1) - 1 = m - s - 1 := by omega
      have h2lenDiv : 2 ^ m = 2 ^ s * (2 * 2 ^ (m - s - 1)) := by
        have h1 : 2 * 2 ^ (m - s - 1) = 2 ^ (m - s) := by
          calc 2 * 2 ^ (m - s - 1)
              = 2 ^ (m - s - 1) * 2 := Nat.mul_comm _ _
            _ = 2 ^ ((m - s - 1) + 1) := (Nat.pow_succ _ _).symm
            _ = 2 ^ (m - s) := congrArg (2 ^ ·) (by omega)
        rw [h1, ← Nat.pow_add, show s + (m - s) = m by omega]
      have h2lenPos : 0 < 2 * 2 ^ (m - s - 1) := by have := Nat.two_pow_pos (m - s - 1); omega
      simp only [treeFwdAt, PolyTree.get]
      by_cases hlt : i < 2 ^ m
      · rw [ite_true_of hlt, treeFwdAt_get zt s (2 * blk) l i hs' hlt]
        dsimp only
        rw [hsubEq]
        have hblkEq : 2 * blk * 2 ^ s + i / (2 * 2 ^ (m - s - 1)) =
            blk * 2 ^ (s + 1) + i / (2 * 2 ^ (m - s - 1)) := by
          rw [Nat.pow_succ, Nat.mul_comm 2 blk, Nat.mul_assoc blk 2 (2 ^ s), Nat.mul_comm 2 (2 ^ s)]
        rw [hblkEq]
        have hlenLe : 2 ^ (m - s - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        by_cases hrem : i % (2 * 2 ^ (m - s - 1)) < 2 ^ (m - s - 1)
        · have hplusLt : i + 2 ^ (m - s - 1) < 2 ^ m := by
            have hq : i / (2 * 2 ^ (m - s - 1)) < 2 ^ s :=
              (Nat.div_lt_iff_lt_mul h2lenPos).mpr (by rw [← h2lenDiv]; exact hlt)
            have hdm := Nat.div_add_mod i (2 * 2 ^ (m - s - 1))
            have h1 : (i / (2 * 2 ^ (m - s - 1)) + 1) * (2 * 2 ^ (m - s - 1)) ≤ 2 ^ m := by
              rw [h2lenDiv]; exact Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h1; omega
          rw [ite_true_of hrem, ite_true_of hrem, ite_true_of hlt, ite_true_of hplusLt]
        · have hsubLt : i - 2 ^ (m - s - 1) < 2 ^ m := by omega
          rw [ite_false_of hrem, ite_false_of hrem, ite_true_of hsubLt, ite_true_of hlt]
      · rw [ite_false_of hlt, treeFwdAt_get zt s (2 * blk + 1) r (i - 2 ^ m) hs' (by omega)]
        dsimp only
        rw [hsubEq]
        have hiEq : i = (i - 2 ^ m) + 2 ^ s * (2 * 2 ^ (m - s - 1)) := by rw [← h2lenDiv]; omega
        have hdivR : i / (2 * 2 ^ (m - s - 1)) = (i - 2 ^ m) / (2 * 2 ^ (m - s - 1)) + 2 ^ s := by
          calc i / (2 * 2 ^ (m - s - 1))
              = ((i - 2 ^ m) + 2 ^ s * (2 * 2 ^ (m - s - 1))) / (2 * 2 ^ (m - s - 1)) :=
                  congrArg (· / (2 * 2 ^ (m - s - 1))) hiEq
            _ = (i - 2 ^ m) / (2 * 2 ^ (m - s - 1)) + 2 ^ s := Nat.add_mul_div_right _ _ h2lenPos
        have hmodR : i % (2 * 2 ^ (m - s - 1)) = (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) := by
          calc i % (2 * 2 ^ (m - s - 1))
              = ((i - 2 ^ m) + 2 ^ s * (2 * 2 ^ (m - s - 1))) % (2 * 2 ^ (m - s - 1)) :=
                  congrArg (· % (2 * 2 ^ (m - s - 1))) hiEq
            _ = (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) := Nat.add_mul_mod_self_right _ _ _
        have hblkEq : (2 * blk + 1) * 2 ^ s + (i - 2 ^ m) / (2 * 2 ^ (m - s - 1)) =
            blk * 2 ^ (s + 1) + i / (2 * 2 ^ (m - s - 1)) := by
          rw [hdivR, Nat.add_mul, Nat.one_mul, Nat.pow_succ]
          have : 2 * blk * 2 ^ s = blk * (2 ^ s * 2) := by
            rw [Nat.mul_comm 2 blk, Nat.mul_assoc blk 2 (2 ^ s), Nat.mul_comm 2 (2 ^ s)]
          omega
        rw [hblkEq, hmodR]
        by_cases hrem : (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) < 2 ^ (m - s - 1)
        · have hplusGe : ¬ (i + 2 ^ (m - s - 1) < 2 ^ m) := by omega
          rw [ite_true_of hrem, ite_true_of hrem, ite_false_of hlt, ite_false_of hplusGe,
              show i - 2 ^ m + 2 ^ (m - s - 1) = i + 2 ^ (m - s - 1) - 2 ^ m by omega]
        · have hsubGe : ¬ (i - 2 ^ (m - s - 1) < 2 ^ m) := by
            have hrem2 : 2 ^ (m - s - 1) ≤ (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) := by omega
            have hge : 2 ^ (m - s - 1) ≤ i - 2 ^ m :=
              Nat.le_trans hrem2 (Nat.mod_le _ _)
            omega
          rw [ite_false_of hrem, ite_false_of hrem, ite_false_of hsubGe, ite_false_of hlt,
              show i - 2 ^ m - 2 ^ (m - s - 1) = i - 2 ^ (m - s - 1) - 2 ^ m by omega]

private theorem treeFwdAt_eq_strict (zt : PolyTree 7) (s : Nat) (hs : s < 7) (p : PolyTree 8) :
    strictFwdStageZ zt s p = treeFwdAt zt 1 s p := by
  apply PolyTree.ext
  intro i hi
  unfold strictFwdStageZ
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeFwdAt_get zt s 1 p i (by omega) hi]
  dsimp only
  have hlen : 128 / 2 ^ s = 2 ^ (8 - s - 1) := by
    have hmul : 2 ^ s * 2 ^ (8 - s - 1) = 128 := by
      rw [← Nat.pow_add, show s + (8 - s - 1) = 7 by omega]
    exact (Nat.eq_div_of_mul_eq_right (by have := Nat.two_pow_pos s; omega) hmul).symm
  rw [hlen, Nat.one_mul]

private theorem treeInvAt_get (zt : PolyTree 7) :
    ∀ {n : Nat} (s blk : Nat) (t : PolyTree n) (i : Nat), s < n → i < 2 ^ n →
      (treeInvAt zt blk s t).get i =
        let len := 2 ^ (n - s - 1)
        let z := zt.get ((blk + 1) * 2 ^ s - 1 - i / (2 * len))
        if i % (2 * len) < len then (nttInvButterfly (t.get i) (t.get (i + len)) z).1
        else (nttInvButterfly (t.get (i - len)) (t.get i) z).2
  | 0, _, _, _, _, hs, _ => by omega
  | m + 1, 0, blk, .node l r, i, _, hi => by
      dsimp only
      have hlen : 2 ^ (m + 1 - 0 - 1) = 2 ^ m := by congr 1
      have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hdiv0 : i / (2 * 2 ^ m) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : i % (2 * 2 ^ m) = i := Nat.mod_eq_of_lt (by omega)
      rw [hlen, Nat.pow_zero, Nat.mul_one, hdiv0, show blk + 1 - 1 - 0 = blk by omega, hmod]
      simp only [treeInvAt, PolyTree.get]
      by_cases hlt : i < 2 ^ m
      · have hnot : ¬ (i + 2 ^ m < 2 ^ m) := by omega
        rw [ite_true_of hlt, ite_true_of hlt, ite_true_of hlt, ite_false_of hnot,
            show i + 2 ^ m - 2 ^ m = i by omega]
        exact zipInvLo_get (zt.get blk) l r i
      · have hsub : i - 2 ^ m < 2 ^ m := by omega
        rw [ite_false_of hlt, ite_false_of hlt, ite_true_of hsub, ite_false_of hlt]
        exact zipInvHi_get (zt.get blk) l r (i - 2 ^ m)
  | m + 1, s + 1, blk, .node l r, i, hs, hi => by
      have hs' : s < m := by omega
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hsubEq : m + 1 - (s + 1) - 1 = m - s - 1 := by omega
      have h2lenDiv : 2 ^ m = 2 ^ s * (2 * 2 ^ (m - s - 1)) := by
        have h1 : 2 * 2 ^ (m - s - 1) = 2 ^ (m - s) := by
          calc 2 * 2 ^ (m - s - 1)
              = 2 ^ (m - s - 1) * 2 := Nat.mul_comm _ _
            _ = 2 ^ ((m - s - 1) + 1) := (Nat.pow_succ _ _).symm
            _ = 2 ^ (m - s) := congrArg (2 ^ ·) (by omega)
        rw [h1, ← Nat.pow_add, show s + (m - s) = m by omega]
      have h2lenPos : 0 < 2 * 2 ^ (m - s - 1) := by have := Nat.two_pow_pos (m - s - 1); omega
      simp only [treeInvAt, PolyTree.get]
      by_cases hlt : i < 2 ^ m
      · rw [ite_true_of hlt, treeInvAt_get zt s (2 * blk + 1) l i hs' hlt]
        dsimp only
        rw [hsubEq]
        have hblkEq : (2 * blk + 1 + 1) * 2 ^ s - 1 - i / (2 * 2 ^ (m - s - 1)) =
            (blk + 1) * 2 ^ (s + 1) - 1 - i / (2 * 2 ^ (m - s - 1)) := by
          rw [Nat.pow_succ, show 2 * blk + 1 + 1 = 2 * (blk + 1) by omega,
              Nat.mul_comm 2 (blk + 1), Nat.mul_assoc (blk + 1) 2 (2 ^ s), Nat.mul_comm 2 (2 ^ s)]
        rw [hblkEq]
        by_cases hrem : i % (2 * 2 ^ (m - s - 1)) < 2 ^ (m - s - 1)
        · have hplusLt : i + 2 ^ (m - s - 1) < 2 ^ m := by
            have hq : i / (2 * 2 ^ (m - s - 1)) < 2 ^ s :=
              (Nat.div_lt_iff_lt_mul h2lenPos).mpr (by rw [← h2lenDiv]; exact hlt)
            have hdm := Nat.div_add_mod i (2 * 2 ^ (m - s - 1))
            have h1 : (i / (2 * 2 ^ (m - s - 1)) + 1) * (2 * 2 ^ (m - s - 1)) ≤ 2 ^ m := by
              rw [h2lenDiv]; exact Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h1; omega
          rw [ite_true_of hrem, ite_true_of hrem, ite_true_of hlt, ite_true_of hplusLt]
        · have hsubLt : i - 2 ^ (m - s - 1) < 2 ^ m := by omega
          rw [ite_false_of hrem, ite_false_of hrem, ite_true_of hsubLt, ite_true_of hlt]
      · rw [ite_false_of hlt, treeInvAt_get zt s (2 * blk) r (i - 2 ^ m) hs' (by omega)]
        dsimp only
        rw [hsubEq]
        have hiEq : i = (i - 2 ^ m) + 2 ^ s * (2 * 2 ^ (m - s - 1)) := by rw [← h2lenDiv]; omega
        have hdivR : i / (2 * 2 ^ (m - s - 1)) = (i - 2 ^ m) / (2 * 2 ^ (m - s - 1)) + 2 ^ s := by
          calc i / (2 * 2 ^ (m - s - 1))
              = ((i - 2 ^ m) + 2 ^ s * (2 * 2 ^ (m - s - 1))) / (2 * 2 ^ (m - s - 1)) :=
                  congrArg (· / (2 * 2 ^ (m - s - 1))) hiEq
            _ = (i - 2 ^ m) / (2 * 2 ^ (m - s - 1)) + 2 ^ s := Nat.add_mul_div_right _ _ h2lenPos
        have hmodR : i % (2 * 2 ^ (m - s - 1)) = (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) := by
          calc i % (2 * 2 ^ (m - s - 1))
              = ((i - 2 ^ m) + 2 ^ s * (2 * 2 ^ (m - s - 1))) % (2 * 2 ^ (m - s - 1)) :=
                  congrArg (· % (2 * 2 ^ (m - s - 1))) hiEq
            _ = (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) := Nat.add_mul_mod_self_right _ _ _
        have hblkEq : (2 * blk + 1) * 2 ^ s - 1 - (i - 2 ^ m) / (2 * 2 ^ (m - s - 1)) =
            (blk + 1) * 2 ^ (s + 1) - 1 - i / (2 * 2 ^ (m - s - 1)) := by
          rw [hdivR, Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
          have h1 : blk * (2 ^ s * 2) = 2 * blk * 2 ^ s := by
            rw [Nat.mul_comm 2 blk, Nat.mul_assoc blk 2 (2 ^ s), Nat.mul_comm 2 (2 ^ s)]
          have h2 : 2 ^ s * 2 = 2 ^ s + 2 ^ s := by omega
          have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
          omega
        rw [hblkEq, hmodR]
        by_cases hrem : (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) < 2 ^ (m - s - 1)
        · have hplusGe : ¬ (i + 2 ^ (m - s - 1) < 2 ^ m) := by omega
          rw [ite_true_of hrem, ite_true_of hrem, ite_false_of hlt, ite_false_of hplusGe,
              show i - 2 ^ m + 2 ^ (m - s - 1) = i + 2 ^ (m - s - 1) - 2 ^ m by omega]
        · have hsubGe : ¬ (i - 2 ^ (m - s - 1) < 2 ^ m) := by
            have hrem2 : 2 ^ (m - s - 1) ≤ (i - 2 ^ m) % (2 * 2 ^ (m - s - 1)) := by omega
            have hge : 2 ^ (m - s - 1) ≤ i - 2 ^ m := Nat.le_trans hrem2 (Nat.mod_le _ _)
            omega
          rw [ite_false_of hrem, ite_false_of hrem, ite_false_of hsubGe, ite_false_of hlt,
              show i - 2 ^ m - 2 ^ (m - s - 1) = i - 2 ^ (m - s - 1) - 2 ^ m by omega]

private theorem treeInvAt_eq_strict (zt : PolyTree 7) (stg : Nat) (hstg : stg < 7) (p : PolyTree 8) :
    strictInvStageZ zt stg p = treeInvAt zt 1 (6 - stg) p := by
  apply PolyTree.ext
  intro i hi
  unfold strictInvStageZ
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeInvAt_get zt (6 - stg) 1 p i (by omega) hi]
  dsimp only
  have hlen : 2 * 2 ^ stg = 2 ^ (8 - (6 - stg) - 1) := by
    rw [show 8 - (6 - stg) - 1 = stg + 1 by omega, Nat.pow_succ]; omega
  rw [hlen]

private theorem treeScale_get : ∀ {n : Nat} (t : PolyTree n) (i : Nat),
    (treeScale t).get i = (t.get i * inv128) % q
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, i => by
      simp only [treeScale, PolyTree.get]
      split
      · exact treeScale_get l i
      · exact treeScale_get r (i - 2 ^ _)

private theorem treeScale_eq_strict (p : PolyTree 8) : strictScale p = treeScale p := by
  apply PolyTree.ext
  intro i hi
  unfold strictScale
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeScale_get]

private theorem treeMulAt_get (zt : PolyTree 7) :
    ∀ {n : Nat} (pi : Nat) (a b : PolyTree (n + 1)) (i : Nat), i < 2 ^ (n + 1) →
      (treeMulAt zt pi a b).get i =
        let pIdx := pi * 2 ^ n + i / 2
        let gam := (zt.get pIdx * zt.get pIdx * 17) % q
        if i % 2 = 0 then (baseCaseMultiply (a.get (2 * (i / 2))) (a.get (2 * (i / 2) + 1))
                            (b.get (2 * (i / 2))) (b.get (2 * (i / 2) + 1)) gam).1
        else (baseCaseMultiply (a.get (2 * (i / 2))) (a.get (2 * (i / 2) + 1))
                            (b.get (2 * (i / 2))) (b.get (2 * (i / 2) + 1)) gam).2
  | 0, pi, .node (.leaf a0) (.leaf a1), .node (.leaf b0) (.leaf b1), i, hi => by
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl <;> simp [treeMulAt, PolyTree.get, baseCaseMultiply]
  | m + 1, pi, .node al ar, .node bl br, i, hi => by
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      simp only [treeMulAt, PolyTree.get]
      by_cases hlt : i < 2 ^ (m + 1)
      · rw [ite_true_of hlt, treeMulAt_get zt (2 * pi) al bl i hlt]
        dsimp only
        have hpiEq : 2 * pi * 2 ^ m + i / 2 = pi * 2 ^ (m + 1) + i / 2 := by
          rw [Nat.pow_succ, Nat.mul_comm 2 pi, Nat.mul_assoc pi 2 (2 ^ m), Nat.mul_comm 2 (2 ^ m)]
        have h2i0 : 2 * (i / 2) < 2 ^ (m + 1) := by omega
        have h2i1 : 2 * (i / 2) + 1 < 2 ^ (m + 1) := by
          have hev : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
          omega
        simp only [hpiEq, ite_true_of h2i0, ite_true_of h2i1]
      · rw [ite_false_of hlt, treeMulAt_get zt (2 * pi + 1) ar br (i - 2 ^ (m + 1)) (by omega)]
        dsimp only
        have hev : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        have hiEq : i = (i - 2 ^ (m + 1)) + 2 ^ m * 2 := by rw [← hev]; omega
        have hdiv : i / 2 = (i - 2 ^ (m + 1)) / 2 + 2 ^ m := by
          calc i / 2
              = ((i - 2 ^ (m + 1)) + 2 ^ m * 2) / 2 := congrArg (· / 2) hiEq
            _ = (i - 2 ^ (m + 1)) / 2 + 2 ^ m := Nat.add_mul_div_right _ _ (by decide : 0 < 2)
        have hmod : i % 2 = (i - 2 ^ (m + 1)) % 2 := by
          calc i % 2
              = ((i - 2 ^ (m + 1)) + 2 ^ m * 2) % 2 := congrArg (· % 2) hiEq
            _ = (i - 2 ^ (m + 1)) % 2 := Nat.add_mul_mod_self_right _ _ _
        have hpiEq : (2 * pi + 1) * 2 ^ m + (i - 2 ^ (m + 1)) / 2 = pi * 2 ^ (m + 1) + i / 2 := by
          rw [hdiv, Nat.add_mul, Nat.one_mul, Nat.pow_succ]
          have : 2 * pi * 2 ^ m = pi * (2 ^ m * 2) := by
            rw [Nat.mul_comm 2 pi, Nat.mul_assoc pi 2 (2 ^ m), Nat.mul_comm 2 (2 ^ m)]
          omega
        have hge0 : ¬ (2 * (i / 2) < 2 ^ (m + 1)) := by omega
        have hge1 : ¬ (2 * (i / 2) + 1 < 2 ^ (m + 1)) := by omega
        simp only [hpiEq, hmod, ite_false_of hge0, ite_false_of hge1,
            show 2 * ((i - 2 ^ (m + 1)) / 2) = 2 * (i / 2) - 2 ^ (m + 1) by omega,
            show 2 * (i / 2) - 2 ^ (m + 1) + 1 = 2 * (i / 2) + 1 - 2 ^ (m + 1) by omega]

private theorem treeMulAt_eq_strict (zt : PolyTree 7) (a b : PolyTree 8) :
    strictMulZ zt a b = treeMulAt zt 0 a b := by
  apply PolyTree.ext
  intro i hi
  unfold strictMulZ
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeMulAt_get zt 0 a b i hi]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_mul_mod]

private def p4 (a b c d : Nat) : PolyTree 2 :=
  .node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d))
private def pN4 {n : Nat} (a b c d : PolyTree n) : PolyTree (n + 2) :=
  .node (.node a b) (.node c d)

private def fipsVecFLit : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 31 305 613 955) (p4 1331 1741 2185 2663) (p4 3175 392 972 1586) (p4 2234 2916 303 1053))
    (pN4 (p4 1837 2655 178 1064) (p4 1984 2938 597 1619) (p4 2675 436 1560 2718) (p4 581 1807 3067 1032))
    (pN4 (p4 2360 393 1789 3219) (p4 1354 2852 1055 2621) (p4 892 2526 865 2567) (p4 974 2744 1219 3057))
    (pN4 (p4 1600 177 2117 762) (p4 2770 1483 230 2340) (p4 1155 4 2216 1133) (p4 84 2398 1417 470)))
  (pN4
    (pN4 (p4 2886 2007 1162 351) (p4 2903 2160 1451 776) (p4 135 2857 2284 1745) (p4 1240 769 332 3258))
    (pN4 (p4 2889 2554 2253 1986) (p4 1753 1554 1389 1258) (p4 1161 1098 1069 1074) (p4 1113 1186 1293 1434))
    (pN4 (p4 1609 1818 2061 2338) (p4 2649 2994 44 457) (p4 904 1385 1900 2449) (p4 3032 320 971 1656))
    (pN4 (p4 2375 3128 586 1407) (p4 2262 3151 745 1702) (p4 2693 389 1448 2541) (p4 339 1500 2695 595)))
  (pN4
    (pN4 (p4 1858 3155 1157 2522) (p4 592 2025 163 1664) (p4 3199 1439 3042 1350) (p4 3021 1397 3136 1580))
    (pN4 (p4 58 1899 445 2354) (p4 968 2945 1627 343) (p4 2422 1206 24 2205) (p4 1091 11 2294 1282))
    (pN4 (p4 304 2689 1779 903) (p4 61 2582 1808 1068) (p4 362 3019 2381 1777) (p4 1207 671 169 3030))
    (pN4 (p4 2596 2196 1830 1498) (p4 1200 936 706 510) (p4 348 220 126 66) (p4 40 48 90 166)))
  (pN4
    (pN4 (p4 276 420 598 810) (p4 1056 1336 1650 1998) (p4 2380 2796 3246 401) (p4 919 1471 2057 2677))
    (pN4 (p4 2 690 1412 2168) (p4 2958 453 1311 2203) (p4 3129 760 1754 2782) (p4 515 1611 2741 576))
    (pN4 (p4 1774 3006 943 2243) (p4 248 1616 3018 1125) (p4 2595 770 2308 551) (p4 2157 468 2142 521))
    (pN4 (p4 2263 710 2520 1035) (p4 2913 1496 113 2093) (p4 778 2826 1579 366) (p4 2516 1371 260 2512)))

private def fipsZetaLit : PolyTree 7 :=
  .node
  (pN4
    (pN4 (p4 1 1729 2580 3289) (p4 2642 630 1897 848) (p4 1062 1919 193 797) (p4 2786 3260 569 1746))
    (pN4 (p4 296 2447 1339 1476) (p4 3046 56 2240 1333) (p4 1426 2094 535 2882) (p4 2393 2879 1974 821))
    (pN4 (p4 289 331 3253 1756) (p4 1197 2304 2277 2055) (p4 650 1977 2513 632) (p4 2865 33 1320 1915))
    (pN4 (p4 2319 1435 807 452) (p4 1438 2868 1534 2402) (p4 2647 2617 1481 648) (p4 2474 3110 1227 910)))
  (pN4
    (pN4 (p4 17 2761 583 2649) (p4 1637 723 2288 1100) (p4 1409 2662 3281 233) (p4 756 2156 3015 3050))
    (pN4 (p4 1703 1651 2789 1789) (p4 1847 952 1461 2687) (p4 939 2308 2437 2388) (p4 733 2337 268 641))
    (pN4 (p4 1584 2298 2037 3220) (p4 375 2549 2090 1645) (p4 1063 319 2773 757) (p4 2099 561 2466 2594))
    (pN4 (p4 2804 1092 403 1026) (p4 1143 2150 2775 886) (p4 1722 1212 1874 1029) (p4 2110 2935 885 2154)))
private def fipsVecFS2 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 1211 379 1580 1485) (p4 94 736 82 1461) (p4 1544 331 1151 675) (p4 2232 2493 1458 2456))
    (pN4 (p4 2158 564 1003 146) (p4 1322 1202 3115 403) (p4 3053 1078 1136 3227) (p4 693 192 1724 1960))
    (pN4 (p4 900 1873 1550 3260) (p4 345 2792 614 469) (p4 2357 2949 2245 245) (p4 278 2344 3114 2588))
    (pN4 (p4 766 977 3221 840) (p4 492 2177 2566 1659) (p4 2785 2615 1149 1716) (p4 987 2291 2299 1011)))
  (pN4
    (pN4 (p4 2174 1088 2423 2850) (p4 2369 980 2012 2136) (p4 1352 2989 389 210) (p4 2452 457 883 401))
    (pN4 (p4 2340 42 165 2709) (p4 1016 1744 1564 476) (p4 1809 2234 1751 360) (p4 1390 1512 726 2361))
    (pN4 (p4 3088 2907 1818 3150) (p4 245 3090 1698 2727) (p4 2848 2061 366 1092) (p4 910 3149 1151 1574))
    (pN4 (p4 1089 3025 724 844) (p4 56 1689 2414 2231) (p4 1140 2470 2892 2406) (p4 1012 2039 2158 1369)))
  (pN4
    (pN4 (p4 783 2832 2528 3200) (p4 1519 814 1085 2332) (p4 1226 1096 1942 435) (p4 3233 349 1770 838))
    (pN4 (p4 882 1902 569 212) (p4 831 2426 1668 1886) (p4 3080 1921 1738 2531) (p4 971 387 779 2147))
    (pN4 (p4 1162 1153 2120 734) (p4 324 890 2432 1621) (p4 1786 2927 1715 1479) (p4 2219 606 3298 308))
    (pN4 (p4 1623 585 523 1437) (p4 3327 2864 48 1537) (p4 673 785 1873 608) (p4 319 1006 2669 1979)))
  (pN4
    (pN4 (p4 2614 250 2579 2943) (p4 1342 1105 2232 1394) (p4 1920 481 406 1695) (p4 1019 1707 430 517))
    (pN4 (p4 1968 1454 2304 1189) (p4 1438 3051 2699 382) (p4 2758 3169 1615 1425) (p4 2599 1808 2381 989))
    (pN4 (p4 961 2297 1668 2403) (p4 1173 1307 2805 2338) (p4 3235 2167 2463 794) (p4 489 1548 642 1100))
    (pN4 (p4 2922 2779 671 3256) (p4 547 2531 2550 604) (p4 22 804 2950 3131) (p4 1347 927 1871 850)))
private def fipsVecFS4 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 407 499 638 824) (p4 1057 1337 1664 2038) (p4 2459 2927 113 675) (p4 1284 1940 2643 64))
    (pN4 (p4 474 74 53 411) (p4 1148 2264 430 2304) (p4 1228 531 213 274) (p4 714 1533 2731 979))
    (pN4 (p4 3162 31 951 2593) (p4 1628 1385 1864 3065) (p4 1659 975 1013 1773) (p4 3255 2130 1727 2046))
    (pN4 (p4 801 912 1349 2112) (p4 3201 1287 3028 1766) (p4 830 220 3265 3307) (p4 346 1040 2060 77)))
  (pN4
    (pN4 (p4 2889 1523 226 2327) (p4 1168 78 2386 1434) (p4 551 3066 2321 1645) (p4 1038 500 31 2960))
    (pN4 (p4 738 1573 1619 876) (p4 2673 352 571 1) (p4 1971 3152 215 3147) (p4 1961 3315 551 327))
    (pN4 (p4 2057 944 3093 1846) (p4 532 2480 1032 2846) (p4 1264 2944 1228 2774) (p4 924 2336 352 1630))
    (pN4 (p4 3012 312 1425 3022) (p4 1774 1010 730 934) (p4 1622 2794 1121 3261) (p4 2556 2335 2598 16)))
  (pN4
    (pN4 (p4 342 2866 1645 8) (p4 1284 2144 2588 2616) (p4 2228 1424 204 1897) (p4 3174 706 1151 1180))
    (pN4 (p4 2256 2974 498 1486) (p4 2609 538 1931 130) (p4 1793 262 2195 934) (p4 3137 2146 1290 569))
    (pN4 (p4 1864 84 2490 2424) (p4 3215 1534 710 743) (p4 1633 51 2655 2787) (p4 447 2293 1667 1898))
    (pN4 (p4 1999 2075 2150 2224) (p4 2297 2369 2440 2510) (p4 2579 2647 2714 2780) (p4 2845 2909 2972 3034)))
  (pN4
    (pN4 (p4 1840 1997 1896 1537) (p4 920 45 2241 850) (p4 2530 623 1787 2693) (p4 12 402 534 408))
    (pN4 (p4 2034 2614 2540 1812) (p4 430 1723 2362 2347) (p4 1678 355 1707 2405) (p4 2449 1839 575 1986))
    (pN4 (p4 2425 2923 3110 2986) (p4 2551 1805 748 2709) (p4 1030 2369 68 785) (p4 1191 1286 1070 543))
    (pN4 (p4 828 124 2770 2108) (p4 1467 847 248 2999) (p4 2442 1906 1391 897) (p4 424 3301 2870 2460)))
private def fipsVecFHat : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3266 96 3182 2497) (p4 397 908 22 1903) (p4 324 3053 302 767) (p4 185 1500 2236 3255))
    (pN4 (p4 1020 1006 2486 963) (p4 1412 2307 2281 208) (p4 3282 2051 927 1663) (p4 2584 709 3116 1672))
    (pN4 (p4 3321 1857 103 2667) (p4 1719 2039 1350 2447) (p4 2779 16 2509 145) (p4 14 1136 185 3257))
    (pN4 (p4 2594 467 2291 2002) (p4 2362 216 2647 1533) (p4 409 829 1651 371) (p4 2413 1490 2028 388)))
  (pN4
    (pN4 (p4 1240 1967 2022 2215) (p4 535 911 3221 2434) (p4 556 2282 353 3141) (p4 1696 803 173 1760))
    (pN4 (p4 861 339 639 2233) (p4 186 753 13 3267) (p4 663 1617 1401 2484) (p4 2881 1631 2589 260))
    (pN4 (p4 1718 1824 662 1121) (p4 2981 2622 3049 782) (p4 2182 2093 1689 281) (p4 445 2564 401 2923))
    (pN4 (p4 2439 268 2197 121) (p4 154 20 362 1172) (p4 50 1625 2916 598) (p4 852 1465 1810 556)))
  (pN4
    (pN4 (p4 1353 673 3244 779) (p4 3205 1098 1943 1992) (p4 1060 418 2140 2590) (p4 1973 316 1134 1746))
    (pN4 (p4 2333 1179 633 1128) (p4 812 1548 2966 2084) (p4 2944 2780 2142 411) (p4 2971 2307 3247 2368))
    (pN4 (p4 1771 216 2882 2059) (p4 835 2532 1138 1470) (p4 2803 992 1953 2088) (p4 1315 132 2215 1170))
    (pN4 (p4 20 2714 1393 2233) (p4 187 1632 2480 2723) (p4 2546 2238 545 3272) (p4 729 1067 1434 721)))
  (pN4
    (pN4 (p4 2008 442 3222 737) (p4 2455 999 1689 269) (p4 763 2077 1604 74) (p4 390 740 2589 651))
    (pN4 (p4 769 3283 1942 1720) (p4 930 2262 169 30) (p4 1082 752 2442 1182) (p4 2075 1426 205 270))
    (pN4 (p4 2696 2396 1375 2856) (p4 1422 2798 1011 286) (p4 100 2122 876 2159) (p4 689 3212 1244 897))
    (pN4 (p4 285 155 243 2409) (p4 1684 2796 1067 2578) (p4 1508 2898 1279 3117) (p4 1644 2525 2243 1159)))
private def fipsVecGS2 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3278 100 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 1000)))
  (pN4
    (pN4 (p4 65 102 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 2329)))
  (pN4
    (pN4 (p4 2924 1830 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 249)))
  (pN4
    (pN4 (p4 419 1701 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 3080)))
private def fipsVecGS4 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3278 100 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1173))
    (pN4 (p4 3278 100 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 2156))
    (pN4 (p4 3278 100 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 2267))
    (pN4 (p4 3278 100 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1062)))
  (pN4
    (pN4 (p4 65 102 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 2263))
    (pN4 (p4 65 102 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1066))
    (pN4 (p4 65 102 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1670))
    (pN4 (p4 65 102 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1659)))
  (pN4
    (pN4 (p4 2924 1830 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1633))
    (pN4 (p4 2924 1830 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1696))
    (pN4 (p4 2924 1830 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 30))
    (pN4 (p4 2924 1830 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 3299)))
  (pN4
    (pN4 (p4 419 1701 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1364))
    (pN4 (p4 419 1701 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1965))
    (pN4 (p4 419 1701 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 669))
    (pN4 (p4 419 1701 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 2660)))
private def fipsVecGHat : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3278 1090 3278 2439) (p4 3278 2825 3278 704) (p4 3278 319 3278 3210) (p4 3278 955 3278 2574))
    (pN4 (p4 3278 631 3278 2898) (p4 3278 805 3278 2724) (p4 3278 1698 3278 1831) (p4 3278 228 3278 3301))
    (pN4 (p4 3278 2482 3278 1047) (p4 3278 2924 3278 605) (p4 3278 555 3278 2974) (p4 3278 2378 3278 1151))
    (pN4 (p4 3278 2741 3278 788) (p4 3278 1199 3278 2330) (p4 3278 2031 3278 1498) (p4 3278 388 3278 3141)))
  (pN4
    (pN4 (p4 65 2294 65 1239) (p4 65 1865 65 1668) (p4 65 823 65 2710) (p4 65 1868 65 1665))
    (pN4 (p4 65 905 65 2628) (p4 65 3237 65 296) (p4 65 2975 65 558) (p4 65 2882 65 651))
    (pN4 (p4 65 1895 65 1638) (p4 65 2633 65 900) (p4 65 2114 65 1419) (p4 65 159 65 45))
    (pN4 (p4 65 128 65 76) (p4 65 1754 65 1779) (p4 65 2933 65 600) (p4 65 2262 65 1271)))
  (pN4
    (pN4 (p4 2924 1159 2924 2501) (p4 2924 168 2924 163) (p4 2924 1540 2924 2120) (p4 2924 561 2924 3099))
    (pN4 (p4 2924 2312 2924 1348) (p4 2924 702 2924 2958) (p4 2924 2045 2924 1615) (p4 2924 2943 2924 717))
    (pN4 (p4 2924 1187 2924 2473) (p4 2924 1691 2924 1969) (p4 2924 662 2924 2998) (p4 2924 599 2924 3061))
    (pN4 (p4 2924 2599 2924 1061) (p4 2924 500 2924 3160) (p4 2924 1734 2924 1926) (p4 2924 1364 2924 2296)))
  (pN4
    (pN4 (p4 419 1892 419 1510) (p4 419 1033 419 2369) (p4 419 2266 419 1136) (p4 419 213 419 3189))
    (pN4 (p4 419 2806 419 596) (p4 419 2002 419 1400) (p4 419 548 419 2854) (p4 419 1167 419 2235))
    (pN4 (p4 419 1572 419 1830) (p4 419 1699 419 1703) (p4 419 3258 419 144) (p4 419 2809 419 593))
    (pN4 (p4 419 668 419 2734) (p4 419 85 419 3317) (p4 419 2395 419 1007) (p4 419 215 419 3187)))
private def fipsVecHHat : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 1078 3001 2957 154) (p4 3054 3279 2487 1660) (p4 320 917 2666 1512) (p4 2571 305 202 68))
    (pN4 (p4 1905 3081 2564 1294) (p4 958 329 934 909) (p4 2078 2017 1498 1288) (p4 41 379 2175 588))
    (pN4 (p4 2435 1952 262 1785) (p4 1126 2105 3224 2850) (p4 1290 202 1190 740) (p4 4 1988 1528 222))
    (pN4 (p4 2730 2225 3087 2087) (p4 2374 1359 2326 586) (p4 2777 2756 856 804) (p4 1338 1372 1901 1757)))
  (pN4
    (pN4 (p4 312 2947 243 2678) (p4 3257 1697 3123 1369) (p4 2944 40 2318 2303) (p4 639 1180 1555 2965))
    (pN4 (p4 673 2280 1718 145) (p4 2170 1872 1357 3147) (p4 1842 234 664 1111) (p4 1364 3 1537 1220))
    (pN4 (p4 1351 1893 2130 2058) (p4 1193 3171 279 1899) (p4 2913 1639 1427 1431) (p4 3150 1056 1648 1642))
    (pN4 (p4 2967 41 215 1729) (p4 2029 1767 623 1114) (p4 766 2600 2881 797) (p4 2155 1746 2178 3021)))
  (pN4
    (pN4 (p4 690 581 82 1231) (p4 342 538 2723 2641) (p4 1300 1679 124 2387) (p4 1656 147 933 789))
    (pN4 (p4 818 2797 404 293) (p4 1153 3006 943 3059) (p4 1649 950 47 494) (p4 2568 2813 1207 840))
    (pN4 (p4 1275 652 1795 1481) (p4 175 361 124 846) (p4 599 2382 639 2638) (p4 2450 1845 2317 1139))
    (pN4 (p4 1249 1445 393 1020) (p4 2713 1799 1915 2747) (p4 915 2937 463 817) (p4 1755 2949 3039 1030)))
  (pN4
    (pN4 (p4 2351 2850 2378 757) (p4 1500 1773 433 2637) (p4 1293 2601 1059 2226) (p4 2247 308 896 192))
    (pN4 (p4 52 1322 721 556) (p4 477 3291 27 2824) (p4 2250 2536 3010 1108) (p4 2952 2945 15 2046))
    (pN4 (p4 780 2190 3083 1079) (p4 1123 3007 1455 630) (p4 512 3162 27 2104) (p4 1583 2164 2725 1649))
    (pN4 (p4 17 2321 1142 2575) (p4 3249 3038 3001 2098) (p4 39 2201 2535 685) (p4 1285 3268 170 665)))
private def fipsVecHS2 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 2918 1436 186 1564) (p4 2241 2217 1492 487) (p4 2430 2802 2706 1209) (p4 1640 670 1628 2110))
    (pN4 (p4 3032 2284 625 451) (p4 1762 1229 2181 1571) (p4 2463 943 2320 2332) (p4 979 1590 836 3110))
    (pN4 (p4 389 2034 1742 1909) (p4 2535 291 1835 338) (p4 683 3152 2250 373) (p4 850 352 2208 1277))
    (pN4 (p4 530 2928 722 2966) (p4 3002 830 3108 1696) (p4 214 31 244 3249) (p4 2388 990 2384 2740)))
  (pN4
    (pN4 (p4 277 2033 3236 1403) (p4 3192 1945 991 1820) (p4 798 3159 210 2784) (p4 894 1198 367 1586))
    (pN4 (p4 2589 786 1376 1876) (p4 2286 2606 2836 2552) (p4 2078 2568 1199 2146) (p4 2080 1001 2238 903))
    (pN4 (p4 1624 2363 376 3167) (p4 749 3109 260 2417) (p4 2480 2439 3268 2484) (p4 87 2735 441 981))
    (pN4 (p4 2505 1322 2605 542) (p4 1791 3023 909 3186) (p4 1322 1506 3072 208) (p4 2901 1164 1655 1312)))
  (pN4
    (pN4 (p4 508 1662 2034 1528) (p4 144 1211 1400 3224) (p4 684 1673 794 1280) (p4 3131 3018 941 2391))
    (pN4 (p4 3318 2497 977 1991) (p4 2210 1634 263 3263) (p4 2142 1768 1460 1122) (p4 754 356 3257 2308))
    (pN4 (p4 40 11 1116 3259) (p4 3111 672 2600 1598) (p4 2676 1346 2156 1681) (p4 3250 205 2533 2232))
    (pN4 (p4 2941 353 1435 2762) (p4 1005 2822 1555 2605) (p4 2843 1075 2272 3009) (p4 3286 3103 2460 631)))
  (pN4
    (pN4 (p4 4 1359 1263 3054) (p4 74 2310 3104 1211) (p4 2166 1998 2151 2634) (p4 118 1261 2734 470))
    (pN4 (p4 1277 1335 1040 401) (p4 2747 1420 3078 2274) (p4 1569 1977 2131 2040) (p4 1704 1123 297 2690))
    (pN4 (p4 3112 248 535 653) (p4 602 382 3322 243) (p4 1518 2421 775 3247) (p4 3179 571 2081 1589))
    (pN4 (p4 751 45 2562 1653) (p4 647 2873 1673 664) (p4 700 161 1445 1232) (p4 2851 2973 1598 3113)))
private def fipsVecHS4 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 856 807 2508 2227) (p4 3293 2377 2808 620) (p4 828 2363 1896 2756) (p4 1614 1799 3311 2821))
    (pN4 (p4 329 2493 2655 815) (p4 302 1116 3257 67) (p4 1533 997 1788 577) (p4 693 2136 1577 1093))
    (pN4 (p4 1816 1487 1629 1839) (p4 2117 2463 2877 2722) (p4 355 1365 2423 200) (p4 1354 2556 477 1775))
    (pN4 (p4 3121 1186 2628 789) (p4 2327 584 2218 571) (p4 2301 750 2576 1121) (p4 3043 1684 373 2454)))
  (pN4
    (pN4 (p4 2413 1888 2692 1551) (p4 1794 92 3103 203) (p4 3065 633 2894 3190) (p4 1521 1216 2275 1369))
    (pN4 (p4 1827 320 177 1398) (p4 654 1274 3258 3277) (p4 1331 749 1531 348) (p4 529 2074 1654 2060))
    (pN4 (p4 1273 972 2663 3072) (p4 2199 44 3265 1238) (p4 2307 2074 539 1031) (p4 221 1438 1353 3295))
    (pN4 (p4 606 3273 1309 1372) (p4 133 921 407 1920) (p4 2131 1040 1976 1610) (p4 3271 301 2687 3072)))
  (pN4
    (pN4 (p4 3323 942 1936 2592) (p4 2910 2890 2532 1199) (p4 577 2926 1588 3221) (p4 1167 2084 2643 2844))
    (pN4 (p4 2687 2172 1299 68) (p4 1808 3190 885 1551) (p4 1859 1809 1401 635) (p4 2840 1358 2847 294))
    (pN4 (p4 1842 2785 321 724) (p4 665 144 2490 408) (p4 2242 265 1135 1523) (p4 1429 853 3124 1584))
    (pN4 (p4 2891 387 730 591) (p4 3299 2196 611 1873) (p4 2653 2951 2767 2101) (p4 953 2652 540 393)))
  (pN4
    (pN4 (p4 1687 11 3256 1471) (p4 1314 2785 2555 3316) (p4 96 1813 1809 84) (p4 3296 1458 1228 2606))
    (pN4 (p4 2263 199 3072 895) (p4 326 1365 683 1609) (p4 814 1627 719 1419) (p4 398 985 3180 188))
    (pN4 (p4 2752 2875 1988 127) (p4 621 141 2016 2280) (p4 2619 1964 315 1001) (p4 693 2720 424 463))
    (pN4 (p4 2837 888 1274 666) (p4 2393 3126 2865 1610) (p4 2690 2776 1868 3295) (p4 399 3167 1612 1292)))

private theorem fips203ZetaTree_eq_lit : fips203ZetaTree = fipsZetaLit := rfl
private theorem fipsVecF_eq_lit : fipsVecF = fipsVecFLit := rfl
private theorem fipsVecF_s2 :
    treeFwdAt fipsZetaLit 1 1 (treeFwdAt fipsZetaLit 1 0 fipsVecFLit) = fipsVecFS2 := rfl
private theorem fipsVecF_s4 :
    treeFwdAt fipsZetaLit 1 3 (treeFwdAt fipsZetaLit 1 2 fipsVecFS2) = fipsVecFS4 := rfl
private theorem fipsVecF_hat :
    treeFwdAt fipsZetaLit 1 6 (treeFwdAt fipsZetaLit 1 5 (treeFwdAt fipsZetaLit 1 4 fipsVecFS4)) = fipsVecFHat := rfl
private theorem fipsVecG_s2 :
    treeFwdAt fipsZetaLit 1 1 (treeFwdAt fipsZetaLit 1 0 fipsVecG) = fipsVecGS2 := rfl
private theorem fipsVecG_s4 :
    treeFwdAt fipsZetaLit 1 3 (treeFwdAt fipsZetaLit 1 2 fipsVecGS2) = fipsVecGS4 := rfl
private theorem fipsVecG_hat :
    treeFwdAt fipsZetaLit 1 6 (treeFwdAt fipsZetaLit 1 5 (treeFwdAt fipsZetaLit 1 4 fipsVecGS4)) = fipsVecGHat := rfl
private theorem fipsVecH_hat :
    treeMulAt fipsZetaLit 0 fipsVecFHat fipsVecGHat = fipsVecHHat := rfl
private theorem fipsVecH_s2 :
    treeInvAt fipsZetaLit 1 5 (treeInvAt fipsZetaLit 1 6 fipsVecHHat) = fipsVecHS2 := rfl
private theorem fipsVecH_s4 :
    treeInvAt fipsZetaLit 1 3 (treeInvAt fipsZetaLit 1 4 fipsVecHS2) = fipsVecHS4 := rfl

private theorem sumModQTree_congr (h1 h2 : Nat → Nat) :
    ∀ (n base : Nat), (∀ i : Nat, base ≤ i → i < base + 2 ^ n → h1 i % q = h2 i % q) →
      sumModQTree h1 base n = sumModQTree h2 base n := by
  intro n
  induction n with
  | zero =>
    intro base h
    simp only [sumModQTree]
    exact h base (by omega) (by simp)
  | succ n ih =>
    intro base h
    simp only [sumModQTree]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [ih base (fun i h1 h2 => h i h1 (by omega)),
        ih (base + 2 ^ n) (fun i h1 h2 => h i (by omega) (by omega))]

private theorem sumModQTree_add (h1 h2 : Nat → Nat) :
    ∀ (n base : Nat),
      sumModQTree (fun i => (h1 i + h2 i) % q) base n =
        (sumModQTree h1 base n + sumModQTree h2 base n) % q := by
  intro n
  induction n with
  | zero =>
    intro base
    simp only [sumModQTree, Nat.mod_mod, Nat.add_mod]
  | succ n ih =>
    intro base
    simp only [sumModQTree, ih base, ih (base + 2 ^ n)]
    rw [← Nat.add_mod, ← Nat.add_mod]
    congr 1; omega

private theorem sumModQTree_zero (h : Nat → Nat) :
    ∀ (n base : Nat), (∀ i : Nat, base ≤ i → i < base + 2 ^ n → h i % q = 0) →
      sumModQTree h base n = 0 := by
  intro n
  induction n with
  | zero =>
    intro base hz
    simp only [sumModQTree]
    exact hz base (by omega) (by simp)
  | succ n ih =>
    intro base hz
    simp only [sumModQTree]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [ih base (fun i h1 h2 => hz i h1 (by omega)),
        ih (base + 2 ^ n) (fun i h1 h2 => hz i (by omega) (by omega))]
    rfl

private theorem sumModQTree_single (h : Nat → Nat) :
    ∀ (n base idx : Nat), base ≤ idx → idx < base + 2 ^ n →
      (∀ i : Nat, base ≤ i → i < base + 2 ^ n → i ≠ idx → h i % q = 0) →
      sumModQTree h base n = h idx % q := by
  intro n
  induction n with
  | zero =>
    intro base idx h1 h2 _
    have heq : idx = base := by omega
    subst heq; rfl
  | succ n ih =>
    intro base idx h1 h2 hz
    simp only [sumModQTree]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    by_cases hlt : idx < base + 2 ^ n
    · rw [ih base idx h1 hlt (fun i ha hb hne => hz i ha (by omega) hne),
          sumModQTree_zero h n (base + 2 ^ n) (fun i ha hb => hz i (by omega) (by omega) (by omega)),
          Nat.add_zero, Nat.mod_mod]
    · rw [sumModQTree_zero h n base (fun i ha hb => hz i ha (by omega) (by omega)),
          ih (base + 2 ^ n) idx (by omega) (by omega) (fun i ha hb hne => hz i (by omega) (by omega) hne),
          Nat.zero_add, Nat.mod_mod]

private def monoTerm (f : PolyTree 8) (d c k i : Nat) : Nat :=
  if (if i ≤ k then k - i else 256 + k - i) = d then
    if i ≤ k then (f.get i * c) % q else (q - (f.get i * c) % q) % q
  else 0

private def monoCoeff (f : PolyTree 8) (d c k : Nat) : Nat :=
  if d ≤ k then (f.get (k - d) * c) % q else (q - (f.get (256 + k - d) * c) % q) % q

private theorem sumModQTree_monoTerm (f : PolyTree 8) (d c k : Nat) (hd : d < 256) (hk : k < 256) :
    sumModQTree (monoTerm f d c k) 0 8 = monoCoeff f d c k := by
  let idx := if d ≤ k then k - d else 256 + k - d
  have hidxLt : idx < 256 := by dsimp only [idx]; split <;> omega
  rw [sumModQTree_single (monoTerm f d c k) 8 0 idx (by omega) (by exact hidxLt)]
  · unfold monoTerm monoCoeff
    by_cases hdk : d ≤ k
    · have hidxEq : idx = k - d := by dsimp only [idx]; rw [ite_true_of hdk]
      rw [hidxEq, ite_true_of hdk, ite_true_of (by omega : k - d ≤ k),
          ite_true_of (by omega : k - (k - d) = d), ite_true_of (by omega : k - d ≤ k), Nat.mod_mod]
    · have hidxEq : idx = 256 + k - d := by dsimp only [idx]; rw [ite_false_of hdk]
      rw [hidxEq, ite_false_of hdk, ite_false_of (by omega : ¬(256 + k - d ≤ k)),
          ite_true_of (by omega : 256 + k - (256 + k - d) = d),
          ite_false_of (by omega : ¬(256 + k - d ≤ k)), Nat.mod_mod]
  · intro i _ hiLt hne
    unfold monoTerm
    have hneq : (if i ≤ k then k - i else 256 + k - i) ≠ d := by
      dsimp only [idx] at hne
      by_cases hik : i ≤ k <;> by_cases hdk : d ≤ k
      · rw [ite_true_of hik]; rw [ite_true_of hdk] at hne; omega
      · rw [ite_true_of hik]; omega
      · rw [ite_false_of hik]; omega
      · rw [ite_false_of hik]; rw [ite_false_of hdk] at hne; omega
    rw [ite_false_of hneq]; rfl

private def fipsVecNegMulClosed (f : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun k =>
    (monoCoeff f 0 7 k + monoCoeff f 1 101 k + monoCoeff f 7 257 k + monoCoeff f 31 503 k +
     monoCoeff f 64 1009 k + monoCoeff f 127 1729 k + monoCoeff f 193 2580 k + monoCoeff f 255 3303 k) % q) 0 8

private theorem fips203NegacyclicMul_vecG_closed (f : PolyTree 8) :
    fips203NegacyclicMul f fipsVecG = fipsVecNegMulClosed f := by
  apply PolyTree.ext
  intro k hk
  unfold fips203NegacyclicMul fipsVecNegMulClosed
  rw [PolyTree.get_ofFn _ 8 0 k hk, PolyTree.get_ofFn _ 8 0 k hk, Nat.zero_add]
  let gSum : Nat → Nat := fun i =>
    ((monoTerm f 0 7 k i + monoTerm f 1 101 k i) % q +
      ((monoTerm f 7 257 k i + monoTerm f 31 503 k i) % q +
        ((monoTerm f 64 1009 k i + monoTerm f 127 1729 k i) % q +
          (monoTerm f 193 2580 k i + monoTerm f 255 3303 k i) % q) % q) % q) % q
  have hpoint : ∀ i : Nat, 0 ≤ i → i < 0 + 2 ^ 8 →
      negacyclicTerm f fipsVecG k i % q = gSum i % q := by
    intro i _ hi
    have hidxLt : (if i ≤ k then k - i else 256 + k - i) < 256 := by split <;> omega
    have hneg : negacyclicTerm f fipsVecG k i =
        if i ≤ k then (f.get i * fipsVecG.get (if i ≤ k then k - i else 256 + k - i)) % q
        else (q - (f.get i * fipsVecG.get (if i ≤ k then k - i else 256 + k - i)) % q) % q := by
      unfold negacyclicTerm; split <;> simp [*]
    rw [hneg]
    dsimp only [gSum]
    unfold monoTerm
    generalize hd : (if i ≤ k then k - i else 256 + k - i) = d at hidxLt ⊢
    have hg : fipsVecG.get d = fipsVecGCoeff d := by
      unfold fipsVecG; rw [PolyTree.get_ofFn _ 8 0 d hidxLt, Nat.zero_add]
    rw [hg]
    unfold fipsVecGCoeff
    by_cases h0 : d = 0
    · subst h0; simp
    · by_cases h1 : d = 1
      · subst h1; simp
      · by_cases h7 : d = 7
        · subst h7; simp
        · by_cases h31 : d = 31
          · subst h31; simp
          · by_cases h64 : d = 64
            · subst h64; simp
            · by_cases h127 : d = 127
              · subst h127; simp
              · by_cases h193 : d = 193
                · subst h193; simp
                · by_cases h255 : d = 255
                  · subst h255; simp
                  · simp only [ite_false_of h0, ite_false_of h1, ite_false_of h7, ite_false_of h31,
                      ite_false_of h64, ite_false_of h127, ite_false_of h193, ite_false_of h255]
                    split <;> simp [Nat.mul_zero, Nat.sub_zero, Nat.mod_self]
  rw [sumModQTree_congr _ gSum 8 0 hpoint]
  dsimp only [gSum]
  rw [sumModQTree_add, sumModQTree_add, sumModQTree_add, sumModQTree_add,
      sumModQTree_add, sumModQTree_add, sumModQTree_add]
  rw [sumModQTree_monoTerm f 0 7 k (by decide) hk,
      sumModQTree_monoTerm f 1 101 k (by decide) hk,
      sumModQTree_monoTerm f 7 257 k (by decide) hk,
      sumModQTree_monoTerm f 31 503 k (by decide) hk,
      sumModQTree_monoTerm f 64 1009 k (by decide) hk,
      sumModQTree_monoTerm f 127 1729 k (by decide) hk,
      sumModQTree_monoTerm f 193 2580 k (by decide) hk,
      sumModQTree_monoTerm f 255 3303 k (by decide) hk]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem fipsVecH_prod :
    treeScale (treeInvAt fipsZetaLit 1 0 (treeInvAt fipsZetaLit 1 1 (treeInvAt fipsZetaLit 1 2 fipsVecHS4))) =
      fipsVecNegMulClosed fipsVecFLit := rfl

/-- **Theorem (`fips203_ntt_mul_eq_negacyclic_vecFG`)**:
Pure-Lean kernel-verified FIPS 203 Convolution Theorem on `(fipsVecF, fipsVecG)`:
`INTT(MultiplyNTTs(NTT(f), NTT(g))) = negacyclicMul(f, g)` in `Z_3329[X]/(X^256 + 1)`! -/
theorem fips203_ntt_mul_eq_negacyclic_vecFG :
    fips203NttInv (fips203MultiplyNTTs (fips203NttFwd fipsVecF) (fips203NttFwd fipsVecG)) =
      fips203NegacyclicMul fipsVecF fipsVecG := by
  rw [fips203NttFwd_eq_strict, fips203NttFwd_eq_strict, fips203MultiplyNTTs_eq_strict,
      fips203NttInv_eq_strict,
      treeScale_eq_strict, treeMulAt_eq_strict,
      treeFwdAt_eq_strict _ 0 (by decide), treeFwdAt_eq_strict _ 1 (by decide),
      treeFwdAt_eq_strict _ 2 (by decide), treeFwdAt_eq_strict _ 3 (by decide),
      treeFwdAt_eq_strict _ 4 (by decide), treeFwdAt_eq_strict _ 5 (by decide),
      treeFwdAt_eq_strict _ 6 (by decide),
      treeFwdAt_eq_strict _ 0 (by decide), treeFwdAt_eq_strict _ 1 (by decide),
      treeFwdAt_eq_strict _ 2 (by decide), treeFwdAt_eq_strict _ 3 (by decide),
      treeFwdAt_eq_strict _ 4 (by decide), treeFwdAt_eq_strict _ 5 (by decide),
      treeFwdAt_eq_strict _ 6 (by decide),
      treeInvAt_eq_strict _ 0 (by decide), treeInvAt_eq_strict _ 1 (by decide),
      treeInvAt_eq_strict _ 2 (by decide), treeInvAt_eq_strict _ 3 (by decide),
      treeInvAt_eq_strict _ 4 (by decide), treeInvAt_eq_strict _ 5 (by decide),
      treeInvAt_eq_strict _ 6 (by decide),
      fips203ZetaTree_eq_lit, fips203NegacyclicMul_vecG_closed, fipsVecF_eq_lit,
      fipsVecF_s2, fipsVecF_s4, fipsVecF_hat,
      fipsVecG_s2, fipsVecG_s4, fipsVecG_hat,
      fipsVecH_hat, fipsVecH_s2, fipsVecH_s4, fipsVecH_prod]

/-! ### Machine-Byte Round-Trip & Convolution Composition on the 7,171 B x86-64 Binary -/

private def kemVecCtxAddr : BitVec 64 := 0x10000#64
private def kemVecIoAddr : BitVec 64 := 0x20000#64

private def kemVecReadable : List MemRange :=
  [(kemVecCtxAddr, 1024#64), (kemVecIoAddr, 2048#64)]

/-- Encode a `PolyTree 8` into a 512-byte little-endian `u16` region at `base` inside `Mem`. -/
private def memWithPoly (base : BitVec 64) (p : PolyTree 8) (bg : Mem) : Mem :=
  fun addr =>
    let off := (addr - base).toNat
    if off < 512 then
      let v16 := BitVec.ofNat 16 (p.get (off / 2))
      if off % 2 = 0 then UInt8.ofBitVec (BitVec.extractLsb' 0 8 v16)
      else UInt8.ofBitVec (BitVec.extractLsb' 8 8 v16)
    else
      bg addr

private theorem memWithPoly_polyOfMem (base : BitVec 64) (p : PolyTree 8) (hp : PolyCanonical p) (bg : Mem) :
    polyOfMem (memWithPoly base p bg) base = p := by
  apply PolyTree.ext
  intro idx hidx
  rw [polyOfMem_get _ _ idx hidx]
  unfold readU16Nat readU16 memWithPoly
  have hsub0 : (base + BitVec.ofNat 64 (2 * idx) - base).toNat = 2 * idx := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub1 : (base + BitVec.ofNat 64 (2 * idx) + 1#64 - base).toNat = 2 * idx + 1 := by
    rw [bv64_add_ofNat_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt0 : 2 * idx < 512 := by omega
  have hlt1 : 2 * idx + 1 < 512 := by omega
  have hdiv0 : (2 * idx) / 2 = idx := by omega
  have hdiv1 : (2 * idx + 1) / 2 = idx := by omega
  have hmod0 : (2 * idx) % 2 = 0 := by omega
  have hmod1 : (2 * idx + 1) % 2 ≠ 0 := by omega
  simp only [hsub0, hsub1, hlt0, hlt1, hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte]
  have hvLt : p.get idx < q := hp idx hidx
  have hv16 : p.get idx < 65536 := Nat.lt_trans hvLt (by unfold q; decide)
  have hrecomb :
      (BitVec.zeroExtend 16 (UInt8.ofBitVec (BitVec.extractLsb' 0 8 (BitVec.ofNat 16 (p.get idx)))).toBitVec |||
        (BitVec.zeroExtend 16 (UInt8.ofBitVec (BitVec.extractLsb' 8 8 (BitVec.ofNat 16 (p.get idx)))).toBitVec <<<
          (8#16 : BitVec 16))) = BitVec.ofNat 16 (p.get idx) := by
    have h := readU16_writeU16_same bg base (BitVec.ofNat 16 (p.get idx))
    unfold readU16 writeU16 writeU8Bv writeU8 at h
    have hne : base + 1#64 ≠ base := by
      intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add] at hn
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1] at hn
      have hlt := base.isLt
      omega
    have hneq : (base == base + 1#64) = false := beq_false_of_ne hne.symm
    have hrefl1 : (base == base) = true := beq_self_eq_true base
    have hrefl2 : (base + 1#64 == base + 1#64) = true := beq_self_eq_true (base + 1#64)
    simp only [hneq, hrefl1, hrefl2] at h
    exact h
  rw [hrecomb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv16]

private theorem memWithPoly_outside (base : BitVec 64) (p : PolyTree 8) (bg : Mem)
    (base2 : BitVec 64) (hdisj : DisjointSpan base 512 base2 512) :
    polyOfMem (memWithPoly base p bg) base2 = polyOfMem bg base2 := by
  apply PolyTree.ext
  intro idx hidx
  rw [polyOfMem_get _ _ idx hidx, polyOfMem_get _ _ idx hidx]
  unfold readU16Nat readU16 memWithPoly
  have hne : ∀ addr : BitVec 64, (∀ off : Nat, off < 512 → addr ≠ base + BitVec.ofNat 64 off) →
      ¬ ((addr - base).toNat < 512) := by
    intro addr hall hlt
    apply hall (addr - base).toNat hlt
    have : BitVec.ofNat 64 (addr - base).toNat = addr - base := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this, BitVec.add_comm, BitVec.sub_add_cancel]
  have h0 : ¬ ((base2 + BitVec.ofNat 64 (2 * idx) - base).toNat < 512) :=
    hne _ (fun off hoff => (hdisj off (2 * idx) hoff (by omega)).symm)
  have h1 : ¬ ((base2 + BitVec.ofNat 64 (2 * idx) + 1#64 - base).toNat < 512) :=
    hne _ (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (2 * idx + 1) hoff (by omega)).symm)
  simp only [h0, h1, ↓reduceIte]

private def mkKemVecInit (op : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := kemVecCtxAddr
  rsi := kemVecIoAddr
  rdx := op
  rcx := 0#64
  rax0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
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
  mem0 := mem
  readable := kemVecReadable

private theorem kemVec_disjoint1536 :
    DisjointSpan kemVecCtxAddr 512 kemVecIoAddr 1536 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [kemVecCtxAddr, kemVecIoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hnat
  omega

private theorem kemVec_disjoint512 :
    DisjointSpan kemVecCtxAddr 512 kemVecIoAddr 512 :=
  fun i j hi hj => kemVec_disjoint1536 i j hi (by omega)

private theorem kemVec_ioDisjointFG :
    DisjointSpan kemVecIoAddr 512 (kemVecIoAddr + 512#64) 512 := by
  intro i j hi hj heq
  rw [bv64_add_ofNat_assoc] at heq
  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq

private theorem kemVec_stackDisjoint (op : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkKemVecInit op mem).rsp0 4096 (mkKemVecInit op mem).readable kemVecReadable := by
  dsimp only [mkKemVecInit]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [kemVecReadable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [kemVecReadable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem kemVec_entryPreSat (op : BitVec 64) (mem : Mem) :
    SWEntryPreSat mlkem1024NttEntryPre (mkKemVecInit op mem) kemVecReadable := by
  dsimp only [mkKemVecInit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [mlkem1024NttEntryPre] at hp
  · intro p hp
    simp only [mlkem1024NttEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
    · simp only [argAt4]
      refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
  · intro p hp; simp [mlkem1024NttEntryPre] at hp
  · intro p hp; simp [mlkem1024NttEntryPre] at hp
  · intro p hp; simp [mlkem1024NttEntryPre] at hp

/-- **Theorem (`mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_universal`)**:
**UNIVERSAL** 2-call FIPS 203 NTT→INTT round-trip proved **directly on the verbatim 7,171-byte
x86-64 binary** (`ExecStoreWorldLinked mlkem1024NttChunks.flatten`) for **EVERY** canonical
ML-KEM-1024 polynomial `f ∈ Z_3329[X]/(X^256 + 1)` (all `3329^256` polynomials!), under
arbitrary `stackMem0` and universal `havoc1`/`havoc2`! -/
theorem mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_universal
    (f : PolyTree 8) (hf : PolyCanonical f)
    (stackMem0 : Mem) (havoc1 havoc2 : Nat → CallerSavedHavoc) :
    let mem0 := memWithPoly kemVecIoAddr f emptyMem
    ∃ (steps1 : Nat) (post1 : CallLinkState) (steps2 : Nat) (post2 : CallLinkState),
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc1 steps1
        (initCallLinkState (mkKemVecInit 1#64 mem0) kemVecReadable 4096 stackMem0) post1 ∧
      post1.halted = true ∧ post1.rax = 0#64 ∧
      zetaOfMem post1.mem (kemVecCtxAddr + 256#64) = fips203ZetaTree ∧
      polyOfMem post1.mem kemVecIoAddr = fips203NttFwd f ∧
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc2 steps2
        (initCallLinkState (mkKemVecInit 2#64 post1.mem) kemVecReadable 4096 stackMem0) post2 ∧
      post2.halted = true ∧ post2.rax = 0#64 ∧
      polyOfMem post2.mem kemVecIoAddr = f ∧
      post1.maxStackUsed ≤ 1864 ∧ post2.maxStackUsed ≤ 1864 := by
  let mem0 := memWithPoly kemVecIoAddr f emptyMem
  have hpoly0 : polyOfMem mem0 kemVecIoAddr = f :=
    memWithPoly_polyOfMem kemVecIoAddr f hf emptyMem
  have h1 := mlkem1024Ntt_x86_bytes_nttFwd_eq
    (mkKemVecInit 1#64 mem0) kemVecReadable 4096 stackMem0
    rfl kemVec_disjoint512 (by dsimp only [mkKemVecInit]; rw [hpoly0]; exact hf)
    (by dsimp only [mkKemVecInit]; decide) (by decide)
    (kemVec_stackDisjoint 1#64 mem0) (kemVec_entryPreSat 1#64 mem0) havoc1
  rcases h1 with ⟨steps1, post1, hexec1, _, hhalt1, hrax1, hzeta1, hfwd1, hcan1, _, _, _, _, _, _, _, _, _, hstk1⟩
  dsimp only [mkKemVecInit] at hzeta1 hfwd1 hcan1
  rw [hpoly0] at hfwd1
  have h2 := mlkem1024Ntt_x86_bytes_nttInv_eq
    (mkKemVecInit 2#64 post1.mem) kemVecReadable 4096 stackMem0
    rfl kemVec_disjoint512 hcan1
    (by dsimp only [mkKemVecInit]; decide) (by decide)
    (kemVec_stackDisjoint 2#64 post1.mem) (kemVec_entryPreSat 2#64 post1.mem) havoc2
  rcases h2 with ⟨steps2, post2, hexec2, _, hhalt2, hrax2, _, hinv2, _, _, _, _, _, _, _, _, _, _, hstk2⟩
  dsimp only [mkKemVecInit] at hinv2
  rw [hfwd1, fips203_ntt_intt_roundtrip_universal f hf] at hinv2
  exact ⟨steps1, post1, steps2, post2, hexec1, hhalt1, hrax1, hzeta1, hfwd1,
         hexec2, hhalt2, hrax2, hinv2, hstk1, hstk2⟩

/-- **Theorem (`mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_vector`)**:
Concrete 2-call FIPS 203 NTT→INTT round-trip on `fipsVecF` directly on the 7,171 B x86-64 binary. -/
theorem mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_vector
    (stackMem0 : Mem) (havoc1 havoc2 : Nat → CallerSavedHavoc) :
    let mem0 := memWithPoly kemVecIoAddr fipsVecF emptyMem
    ∃ (steps1 : Nat) (post1 : CallLinkState) (steps2 : Nat) (post2 : CallLinkState),
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc1 steps1
        (initCallLinkState (mkKemVecInit 1#64 mem0) kemVecReadable 4096 stackMem0) post1 ∧
      post1.halted = true ∧ post1.rax = 0#64 ∧
      zetaOfMem post1.mem (kemVecCtxAddr + 256#64) = fips203ZetaTree ∧
      polyOfMem post1.mem kemVecIoAddr = fips203NttFwd fipsVecF ∧
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc2 steps2
        (initCallLinkState (mkKemVecInit 2#64 post1.mem) kemVecReadable 4096 stackMem0) post2 ∧
      post2.halted = true ∧ post2.rax = 0#64 ∧
      polyOfMem post2.mem kemVecIoAddr = fipsVecF ∧
      post1.maxStackUsed ≤ 1864 ∧ post2.maxStackUsed ≤ 1864 :=
  mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_universal fipsVecF fipsVecF_canonical stackMem0 havoc1 havoc2

/-- **Theorem (`mlkem1024Ntt_x86_bytes_ntt_mul_roundtrip_vector`)**:
End-to-end 4-call NIST FIPS 203 Polynomial Multiplication Convolution Theorem proved **directly
on the verbatim 7,171-byte x86-64 binary** (`ExecStoreWorldLinked mlkem1024NttChunks.flatten`):
1. `op = 1` (Forward NTT) on `fipsVecF` → `fHat`,
2. `op = 1` (Forward NTT) on `fipsVecG` → `gHat`,
3. `op = 3` (`MultiplyNTTs` / `BaseCaseMultiply`) on `(fHat, gHat)` → `hHat` at `io + 1024`,
4. `op = 2` (Inverse NTT) on `hHat` → exact schoolbook negacyclic product
   `fips203NegacyclicMul fipsVecF fipsVecG` in `Z_3329[X]/(X^256 + 1)`! -/
theorem mlkem1024Ntt_x86_bytes_ntt_mul_roundtrip_vector
    (stackMem0 : Mem) (havoc1 havoc2 havoc3 havoc4 : Nat → CallerSavedHavoc) :
    let memF := memWithPoly kemVecIoAddr fipsVecF emptyMem
    let memG := memWithPoly kemVecIoAddr fipsVecG emptyMem
    ∃ (s1 : Nat) (p1 : CallLinkState) (s2 : Nat) (p2 : CallLinkState)
      (s3 : Nat) (p3 : CallLinkState) (s4 : Nat) (p4 : CallLinkState),
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc1 s1
        (initCallLinkState (mkKemVecInit 1#64 memF) kemVecReadable 4096 stackMem0) p1 ∧
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc2 s2
        (initCallLinkState (mkKemVecInit 1#64 memG) kemVecReadable 4096 stackMem0) p2 ∧
      let memFG := memWithPoly kemVecIoAddr (polyOfMem p1.mem kemVecIoAddr)
                    (memWithPoly (kemVecIoAddr + 512#64) (polyOfMem p2.mem kemVecIoAddr) emptyMem)
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc3 s3
        (initCallLinkState (mkKemVecInit 3#64 memFG) kemVecReadable 4096 stackMem0) p3 ∧
      let memH := memWithPoly kemVecIoAddr (polyOfMem p3.mem (kemVecIoAddr + 1024#64)) emptyMem
      ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc4 s4
        (initCallLinkState (mkKemVecInit 2#64 memH) kemVecReadable 4096 stackMem0) p4 ∧
      p1.halted = true ∧ p2.halted = true ∧ p3.halted = true ∧ p4.halted = true ∧
      p1.rax = 0#64 ∧ p2.rax = 0#64 ∧ p3.rax = 0#64 ∧ p4.rax = 0#64 ∧
      polyOfMem p4.mem kemVecIoAddr = fips203NegacyclicMul fipsVecF fipsVecG := by
  let memF := memWithPoly kemVecIoAddr fipsVecF emptyMem
  let memG := memWithPoly kemVecIoAddr fipsVecG emptyMem
  have hpolyF : polyOfMem memF kemVecIoAddr = fipsVecF :=
    memWithPoly_polyOfMem kemVecIoAddr fipsVecF fipsVecF_canonical emptyMem
  have hpolyG : polyOfMem memG kemVecIoAddr = fipsVecG :=
    memWithPoly_polyOfMem kemVecIoAddr fipsVecG fipsVecG_canonical emptyMem
  have h1 := mlkem1024Ntt_x86_bytes_nttFwd_eq
    (mkKemVecInit 1#64 memF) kemVecReadable 4096 stackMem0
    rfl kemVec_disjoint512 (by dsimp only [mkKemVecInit]; rw [hpolyF]; exact fipsVecF_canonical)
    (by dsimp only [mkKemVecInit]; decide) (by decide)
    (kemVec_stackDisjoint 1#64 memF) (kemVec_entryPreSat 1#64 memF) havoc1
  rcases h1 with ⟨s1, p1, hex1, _, hh1, hr1, _, hfwd1, hcan1, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkKemVecInit] at hfwd1 hcan1
  rw [hpolyF] at hfwd1
  have h2 := mlkem1024Ntt_x86_bytes_nttFwd_eq
    (mkKemVecInit 1#64 memG) kemVecReadable 4096 stackMem0
    rfl kemVec_disjoint512 (by dsimp only [mkKemVecInit]; rw [hpolyG]; exact fipsVecG_canonical)
    (by dsimp only [mkKemVecInit]; decide) (by decide)
    (kemVec_stackDisjoint 1#64 memG) (kemVec_entryPreSat 1#64 memG) havoc2
  rcases h2 with ⟨s2, p2, hex2, _, hh2, hr2, _, hfwd2, hcan2, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkKemVecInit] at hfwd2 hcan2
  rw [hpolyG] at hfwd2
  let memFG := memWithPoly kemVecIoAddr (polyOfMem p1.mem kemVecIoAddr)
                (memWithPoly (kemVecIoAddr + 512#64) (polyOfMem p2.mem kemVecIoAddr) emptyMem)
  have hFG_f : polyOfMem memFG kemVecIoAddr = polyOfMem p1.mem kemVecIoAddr :=
    memWithPoly_polyOfMem kemVecIoAddr _ hcan1 _
  have hFG_g : polyOfMem memFG (kemVecIoAddr + 512#64) = polyOfMem p2.mem kemVecIoAddr := by
    rw [memWithPoly_outside kemVecIoAddr _ _ (kemVecIoAddr + 512#64) kemVec_ioDisjointFG]
    exact memWithPoly_polyOfMem (kemVecIoAddr + 512#64) _ hcan2 emptyMem
  have h3 := mlkem1024Ntt_x86_bytes_multiplyNTTs_eq
    (mkKemVecInit 3#64 memFG) kemVecReadable 4096 stackMem0
    rfl kemVec_disjoint1536
    (by dsimp only [mkKemVecInit]; rw [hFG_f]; exact hcan1)
    (by dsimp only [mkKemVecInit]; rw [hFG_g]; exact hcan2)
    (by dsimp only [mkKemVecInit]; decide) (by decide)
    (kemVec_stackDisjoint 3#64 memFG) (kemVec_entryPreSat 3#64 memFG) havoc3
  rcases h3 with ⟨s3, p3, hex3, _, hh3, hr3, _, hmul3, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkKemVecInit] at hmul3
  rw [hFG_f, hFG_g, hfwd1, hfwd2] at hmul3
  have hcan3 : PolyCanonical (polyOfMem p3.mem (kemVecIoAddr + 1024#64)) := by
    rw [hmul3]
    intro idx hidx
    have hspec := fips203MultiplyNTTsAux_get (fips203NttFwd fipsVecF) (fips203NttFwd fipsVecG)
      0 128 (PolyTree.ofFn (fun _ => 0) 0 8) (by decide) (idx / 2) (by omega) (by omega)
    have hlt := baseCaseMultiply_lt_q
      ((fips203NttFwd fipsVecF).get (2 * (idx / 2))) ((fips203NttFwd fipsVecF).get (2 * (idx / 2) + 1))
      ((fips203NttFwd fipsVecG).get (2 * (idx / 2))) ((fips203NttFwd fipsVecG).get (2 * (idx / 2) + 1))
      (fips203Gamma (idx / 2))
    unfold fips203MultiplyNTTs
    generalize hpi : idx / 2 = pi at hspec hlt
    by_cases hev : idx % 2 = 0
    · rw [show idx = 2 * pi by omega, hspec.1]; exact hlt.1
    · rw [show idx = 2 * pi + 1 by omega, hspec.2]; exact hlt.2
  let memH := memWithPoly kemVecIoAddr (polyOfMem p3.mem (kemVecIoAddr + 1024#64)) emptyMem
  have hH : polyOfMem memH kemVecIoAddr = polyOfMem p3.mem (kemVecIoAddr + 1024#64) :=
    memWithPoly_polyOfMem kemVecIoAddr _ hcan3 emptyMem
  have h4 := mlkem1024Ntt_x86_bytes_nttInv_eq
    (mkKemVecInit 2#64 memH) kemVecReadable 4096 stackMem0
    rfl kemVec_disjoint512 (by dsimp only [mkKemVecInit]; rw [hH]; exact hcan3)
    (by dsimp only [mkKemVecInit]; decide) (by decide)
    (kemVec_stackDisjoint 2#64 memH) (kemVec_entryPreSat 2#64 memH) havoc4
  rcases h4 with ⟨s4, p4, hex4, _, hh4, hr4, _, hinv4, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkKemVecInit] at hinv4
  rw [hH, hmul3, fips203_ntt_mul_eq_negacyclic_vecFG] at hinv4
  exact ⟨s1, p1, s2, p2, s3, p3, s4, p4, hex1, hex2, hex3, hex4,
         hh1, hh2, hh3, hh4, hr1, hr2, hr3, hr4, hinv4⟩

/-- **Theorem (`mlkem1024Ntt_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the flagship Option B
hardware theorem `mlkem1024Ntt_sw_pcc_sound` are jointly satisfiable. -/
theorem mlkem1024Ntt_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      1864 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlkem1024NttEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkKemVecInit 1#64 emptyMem, kemVecReadable, 4096)
    ⟨by dsimp only [mkKemVecInit]; decide, by decide,
     kemVec_stackDisjoint 1#64 emptyMem, kemVec_entryPreSat 1#64 emptyMem⟩

/-- **Theorem (`mlkem1024Ntt_x86_bytes_ops_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the universal algebraic
NTT/INTT/MultiplyNTTs machine-byte theorems are jointly satisfiable. -/
theorem mlkem1024Ntt_x86_bytes_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 512 p.1.rsi 1536 ∧
      PolyCanonical (polyOfMem p.1.mem0 p.1.rsi) ∧
      PolyCanonical (polyOfMem p.1.mem0 (p.1.rsi + 512#64)) ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      1864 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlkem1024NttEntryPre p.1 p.2.1) := by
  let mem := memWithPoly kemVecIoAddr fipsVecF (memWithPoly (kemVecIoAddr + 512#64) fipsVecG emptyMem)
  have hf : PolyCanonical (polyOfMem mem kemVecIoAddr) := by
    rw [memWithPoly_polyOfMem kemVecIoAddr fipsVecF fipsVecF_canonical]; exact fipsVecF_canonical
  have hg : PolyCanonical (polyOfMem mem (kemVecIoAddr + 512#64)) := by
    rw [memWithPoly_outside kemVecIoAddr fipsVecF _ (kemVecIoAddr + 512#64) kemVec_ioDisjointFG,
        memWithPoly_polyOfMem (kemVecIoAddr + 512#64) fipsVecG fipsVecG_canonical]
    exact fipsVecG_canonical
  exact noble_nonvacuous_of_witness (mkKemVecInit 3#64 mem, kemVecReadable, 4096)
    ⟨kemVec_disjoint1536, hf, hg, by dsimp only [mkKemVecInit]; decide, by decide,
     kemVec_stackDisjoint 3#64 mem, kemVec_entryPreSat 3#64 mem⟩

#noble_nonvacuous_check mlkem1024Ntt_sw_pcc_sound
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_montReduce_eq
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_barrettReduce_eq
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_multiplyNTTs_eq
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_nttFwd_eq
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_nttInv_eq
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_universal
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_ntt_intt_roundtrip_vector
#noble_nonvacuous_check mlkem1024Ntt_x86_bytes_ntt_mul_roundtrip_vector

end NobleMlKem1024FullByteProof
