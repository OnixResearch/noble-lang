/-
  NobleMlDsa87FullByteProof.lean
  ==============================
  CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 204 ML-DSA-87 Full Algebraic +
  Machine-Byte Loop Certification (`kernels/crypto/ml_dsa87_ntt.nssa`, 6,390 B x86-64,
  210 slots, 1,680 B frame, 1,688 B static stack, 9 structured loops including 3-deep
  nested 8-stage NTT/INTT Cooley-Tukey / Gentleman-Sande butterflies and Pointwise
  MultiplyNTT).

  Proven end-to-end directly on the verbatim 6,390-byte x86-64 binary (`mlDsa87NttChunks.flatten`):
  1. Full `StoreWorld` Hardware-Byte Refinement (`mlDsa87Ntt_sw_pcc_sound`):
     `validateStoreWorldLinked = true` (`rfl`), `checkSWProgDefInit = true` (`rfl`),
     `swStaticStackBound = 1688` (`rfl`), loop-invariant `SWProgSafe` discharging all
     9 loops (including non-constant `1 << stage`, `len >> 1`, `len << 1` bounds),
     System V AMD64 ABI & `memFramePreserved`, arbitrary `stackMem0`, universal `havoc`,
     and constructive non-vacuity (`mlDsa87Ntt_entry_pre_nonvacuous`).
  2. Universal `op = 4` Montgomery Reduction (`mlDsa87Ntt_x86_bytes_montReduce_eq`):
     Exact `NobleMlDsa87Sem.montReduce arg` (`< 8380417`, `(res * 2^32) % 8380417 = arg % 8380417`)
     with ZERO memory mutation (`post.mem = init.mem0`) for ALL `0 ≤ arg < 8380417 * 2^32`.
  3. Universal `op = 5` Barrett Reduction (`mlDsa87Ntt_x86_bytes_barrettReduce_eq`):
     Exact `NobleMlDsa87Sem.barrettReduce arg = arg % 8380417` (`< 8380417`) with ZERO memory
     mutation (`post.mem = init.mem0`) for ALL `0 ≤ arg < 2^32`.
  4. Universal Fail-Closed Unknown Op (`mlDsa87Ntt_x86_bytes_unknown_op_fail_closed`):
     For ALL `op ∉ {1, 2, 3, 4, 5}`, returns `-44#64` with ZERO memory mutation.
  5. Universal FIPS 204 BitRev8 Montgomery Zeta Table + `MultiplyNTT` (`op = 3`, Alg 45),
     Forward NTT (`op = 1`, Alg 41), and Inverse NTT (`op = 2`, Alg 42) Equivalence directly on
     the 6,390 B x86-64 bytes, plus universal `INTT(NTT(f)) = f` across all `8380417^256`
     canonical polynomials, Appendix B zeta anchors, and 4-call Negacyclic Convolution Theorem
     directly on the verbatim 6,390 B x86-64 binary!

  Artifact Identity:
  - `kernels/crypto/ml_dsa87_ntt.nssa`:
    - `ssa_blake3` (alpha-normalized Merkle): `5fd3ed0e30362091027af782f2ff064edaa405fd54f4cd1d4b8ba972e99b907c`
    - `raw_ssa_blake3` (raw file): `26538857cafd5d825b66153313c2b8b7ed3b2014257ead5bfffe660b2a6b3b06`
    - `raw_linked_text_blake3` (`6,390 B`): `f6f0271c69d8559720bbfe0cdc309dffdb9524b95475d26ba60136eddae09fd4`
    - `linked_text_blake3` (domain-separated): `203a25cbbdb64aaf5e94ad81c3c8d4dbb5cafba888c7e9b2239d79306043afbc`

  Verification Discipline:
  - Imports `X86_64StoreWorldSem`, `NobleMlDsa87Sem`, and `NobleOptionBTactics` strictly read-only.
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem
import NobleMlDsa87Sem
import NobleOptionBTactics

namespace NobleMlDsa87FullByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleMlDsa87Sem
open NobleOptionBTactics

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Exact `StoreWorldProg`, `StoreWorldEntryPre` & 6,390-Byte Machine Code
               for `kernels/crypto/ml_dsa87_ntt.nssa`
    ============================================================================ -/

private def dsaPrefix1 : StoreWorldStmt :=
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
            (.setConst 12 (0x0000000000000008#64))
            (.setConst 13 (0x0000000000000020#64))))))
    (.pair
      (.pair
        (.pair
          (.setConst 14 (0x0000000000000036#64))
          (.setConst 15 (0x0000000000000080#64)))
        (.pair
          (.setConst 16 (0x00000000000000ff#64))
          (.pair
            (.setConst 17 (0x0000000000000100#64))
            (.setConst 18 (0x0000000000000400#64)))))
      (.pair
        (.pair
          (.setConst 19 (0x0000000000000800#64))
          (.setConst 20 (0x00000000ffffffff#64)))
        (.pair
          (.setConst 21 (0x00000000000003ff#64))
          (.pair
            (.setConst 22 (0x00000000007fe001#64))
            (.setConst 23 (0x00000000fc7fdfff#64))))))

private def dsaPrefix2 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.setConst 24 (0x00000000003ffe00#64))
        (.setConst 25 (0x00000000002419ff#64)))
      (.pair
        (.setConst 26 (0x00000000001fea93#64))
        (.pair
          (.setConst 27 (0x0000000000003ffe#64))
          (.setConst 28 (0x0000000080200701#64)))))
    (.pair
      (.pair
        (.binOp .add 29 0 18)
        (.pair
          (.binOp .add 30 1 18)
          (.binOp .add 31 1 19)))
      (.pair
        (.setConst 32 (0xffffffffffffffd4#64))
        (.pair
          (.binOp .eq 33 2 5)
          (.binOp .eq 34 2 6))))

private def dsaPrefix3 : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .eq 35 2 7)
      (.binOp .eq 36 2 8))
    (.pair
      (.binOp .eq 37 2 9)
      (.binOp .bor 38 33 34))

private def dsaPowStore : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 41 40 6) (.binOp .band 42 41 21))
    (.store .ram .u32 0 42 39)

private def dsaPowMontA : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 43 39 26) (.binOp .mul 44 43 23))
    (.pair (.binOp .band 45 44 20) (.pair (.binOp .mul 46 45 22) (.binOp .add 47 43 46)))

private def dsaPowMontB : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 48 47 13) (.binOp .ule 49 22 48))
    (.pair (.binOp .mul 50 49 22) (.binOp .sub 39 48 50))

private def dsaPowLoopBody : StoreWorldStmt :=
  .pair dsaPowStore (.pair dsaPowMontA dsaPowMontB)

private def dsaZetaS1 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .band 52 51 5) (.binOp .shl 53 52 11))
    (.pair (.binOp .shr 54 51 5) (.pair (.binOp .band 55 54 5) (.binOp .shl 56 55 10)))

private def dsaZetaS2 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 57 51 6) (.pair (.binOp .band 58 57 5) (.binOp .shl 59 58 9)))
    (.pair (.binOp .shr 60 51 7) (.pair (.binOp .band 61 60 5) (.binOp .shl 62 61 8)))

private def dsaZetaS3 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 63 51 8) (.pair (.binOp .band 64 63 5) (.binOp .shl 65 64 7)))
    (.pair (.binOp .shr 66 51 9) (.pair (.binOp .band 67 66 5) (.binOp .shl 68 67 6)))

private def dsaZetaS4 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 69 51 10) (.pair (.binOp .band 70 69 5) (.binOp .shl 71 70 5)))
    (.pair (.binOp .shr 72 51 11) (.binOp .band 73 72 5))

private def dsaZetaOr : StoreWorldStmt :=
  .pair
    (.pair (.pair (.binOp .bor 74 53 56) (.binOp .bor 75 59 62))
           (.pair (.binOp .bor 76 65 68) (.binOp .bor 77 71 73)))
    (.pair (.pair (.binOp .bor 78 74 75) (.binOp .bor 79 76 77))
           (.binOp .bor 80 78 79))

private def dsaZetaMem : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 81 80 6) (.pair (.binOp .band 82 81 21) (.load .ram .u32 83 0 82)))
    (.pair (.binOp .shl 84 51 6) (.pair (.binOp .band 85 84 21) (.store .ram .u32 29 85 83)))

private def dsaZetaLoopBody : StoreWorldStmt :=
  .pair (.pair dsaZetaS1 dsaZetaS2) (.pair (.pair dsaZetaS3 dsaZetaS4) (.pair dsaZetaOr dsaZetaMem))

private def dsaTableBody : StoreWorldStmt :=
  .pair
    (.copy 39 24)
    (.pair
      (.forLoop 17 40 dsaPowLoopBody)
      (.forLoop 17 51 dsaZetaLoopBody))

private def dsaIfTable : StoreWorldStmt :=
  .ifNz 38 dsaTableBody .nop

private def dsaOp1InnerIdx : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 97 92 96) (.pair (.binOp .add 98 97 87) (.binOp .shl 99 97 6)))
    (.pair (.binOp .band 100 99 21) (.pair (.binOp .shl 101 98 6) (.binOp .band 102 101 21)))

private def dsaOp1InnerLoadMul : StoreWorldStmt :=
  .pair
    (.pair (.load .ram .u32 103 1 100) (.pair (.load .ram .u32 104 1 102) (.binOp .mul 105 95 104)))
    (.pair (.pair (.binOp .mul 106 105 23) (.binOp .band 107 106 20))
           (.pair (.binOp .mul 108 107 22) (.binOp .add 109 105 108)))

private def dsaOp1InnerMontFin : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 110 109 13) (.binOp .ule 111 22 110))
    (.pair (.binOp .mul 112 111 22) (.binOp .sub 113 110 112))

private def dsaOp1InnerSub : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 114 103 22) (.binOp .sub 115 114 113))
    (.pair (.binOp .ule 116 22 115) (.pair (.binOp .mul 117 116 22) (.binOp .sub 118 115 117)))

private def dsaOp1InnerAddStores : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 119 103 113) (.pair (.binOp .ule 120 22 119) (.binOp .mul 121 120 22)))
    (.pair (.binOp .sub 122 119 121) (.pair (.store .ram .u32 1 100 122) (.store .ram .u32 1 102 118)))

private def dsaOp1InnerBody : StoreWorldStmt :=
  .pair (.pair dsaOp1InnerIdx dsaOp1InnerLoadMul)
        (.pair dsaOp1InnerMontFin (.pair dsaOp1InnerSub dsaOp1InnerAddStores))

private def dsaOp1BlkBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 92 91 89) (.pair (.binOp .shl 93 86 6) (.binOp .band 94 93 21)))
    (.pair (.load .ram .u32 95 29 94) (.pair (.binOp .add 86 86 5) (.forLoop 87 96 dsaOp1InnerBody)))

private def dsaOp1StageBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 89 87 5) (.binOp .shl 90 5 88))
    (.pair (.forLoop 90 91 dsaOp1BlkBody) (.binOp .shr 87 87 5))

private def dsaOp1Body : StoreWorldStmt :=
  .pair
    (.pair (.copy 86 5) (.copy 87 15))
    (.pair (.forLoop 12 88 dsaOp1StageBody) (.copy 32 4))

private def dsaIfOp1 : StoreWorldStmt :=
  .ifNz 33 dsaOp1Body .nop

private def dsaOp2InnerIdx : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 135 130 134) (.pair (.binOp .add 136 135 124) (.binOp .shl 137 135 6)))
    (.pair (.binOp .band 138 137 21) (.pair (.binOp .shl 139 136 6) (.binOp .band 140 139 21)))

private def dsaOp2InnerLoadSum : StoreWorldStmt :=
  .pair
    (.pair (.load .ram .u32 141 1 138) (.pair (.load .ram .u32 142 1 140) (.binOp .add 143 141 142)))
    (.pair (.binOp .ule 144 22 143) (.pair (.binOp .mul 145 144 22) (.binOp .sub 146 143 145)))

private def dsaOp2InnerDiff : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 147 142 22) (.binOp .sub 148 147 141))
    (.pair (.binOp .ule 149 22 148) (.pair (.binOp .mul 150 149 22) (.binOp .sub 151 148 150)))

private def dsaOp2InnerMontA : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 152 133 151) (.binOp .mul 153 152 23))
    (.pair (.binOp .band 154 153 20) (.pair (.binOp .mul 155 154 22) (.binOp .add 156 152 155)))

private def dsaOp2InnerMontBStores : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 157 156 13) (.pair (.binOp .ule 158 22 157) (.binOp .mul 159 158 22)))
    (.pair (.binOp .sub 160 157 159) (.pair (.store .ram .u32 1 138 146) (.store .ram .u32 1 140 160)))

private def dsaOp2InnerBody : StoreWorldStmt :=
  .pair (.pair dsaOp2InnerIdx dsaOp2InnerLoadSum)
        (.pair dsaOp2InnerDiff (.pair dsaOp2InnerMontA dsaOp2InnerMontBStores))

private def dsaOp2BlkBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 130 129 126) (.pair (.binOp .shl 131 123 6) (.binOp .band 132 131 21)))
    (.pair (.load .ram .u32 133 29 132) (.pair (.binOp .sub 123 123 5) (.forLoop 124 134 dsaOp2InnerBody)))

private def dsaOp2StageBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 126 124 5) (.binOp .sub 127 11 125))
    (.pair (.binOp .shl 128 5 127) (.pair (.forLoop 128 129 dsaOp2BlkBody) (.binOp .shl 124 124 5)))

private def dsaOp2ScaleLoadA : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 162 161 6) (.pair (.binOp .band 163 162 21) (.load .ram .u32 164 1 163)))
    (.pair (.pair (.binOp .mul 165 164 27) (.binOp .mul 166 165 23))
           (.pair (.binOp .band 167 166 20) (.pair (.binOp .mul 168 167 22) (.binOp .add 169 165 168))))

private def dsaOp2ScaleFinStore : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 170 169 13) (.binOp .ule 171 22 170))
    (.pair (.binOp .mul 172 171 22) (.pair (.binOp .sub 173 170 172) (.store .ram .u32 1 163 173)))

private def dsaOp2ScaleBody : StoreWorldStmt :=
  .pair dsaOp2ScaleLoadA dsaOp2ScaleFinStore

private def dsaOp2Body : StoreWorldStmt :=
  .pair
    (.pair (.copy 123 16) (.copy 124 5))
    (.pair (.forLoop 12 125 dsaOp2StageBody) (.pair (.forLoop 17 161 dsaOp2ScaleBody) (.copy 32 4)))

private def dsaIfOp2 : StoreWorldStmt :=
  .ifNz 34 dsaOp2Body .nop

private def dsaOp3Load : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shl 175 174 6) (.binOp .band 176 175 21))
    (.pair (.load .ram .u32 177 1 176) (.load .ram .u32 178 30 176))

private def dsaOp3MontA1 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 179 177 25) (.binOp .mul 180 179 23))
    (.pair (.binOp .band 181 180 20) (.pair (.binOp .mul 182 181 22) (.binOp .add 183 179 182)))

private def dsaOp3MontA2 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 184 183 13) (.binOp .ule 185 22 184))
    (.pair (.binOp .mul 186 185 22) (.binOp .sub 187 184 186))

private def dsaOp3MontB1 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 188 187 178) (.binOp .mul 189 188 23))
    (.pair (.binOp .band 190 189 20) (.pair (.binOp .mul 191 190 22) (.binOp .add 192 188 191)))

private def dsaOp3MontB2Store : StoreWorldStmt :=
  .pair
    (.pair (.binOp .shr 193 192 13) (.binOp .ule 194 22 193))
    (.pair (.binOp .mul 195 194 22) (.pair (.binOp .sub 196 193 195) (.store .ram .u32 31 176 196)))

private def dsaOp3LoopBody : StoreWorldStmt :=
  .pair dsaOp3Load (.pair (.pair dsaOp3MontA1 dsaOp3MontA2) (.pair dsaOp3MontB1 dsaOp3MontB2Store))

private def dsaOp3Body : StoreWorldStmt :=
  .pair (.forLoop 17 174 dsaOp3LoopBody) (.copy 32 4)

private def dsaIfOp3 : StoreWorldStmt :=
  .ifNz 35 dsaOp3Body .nop

private def dsaOp4Body : StoreWorldStmt :=
  .pair
    (.pair (.pair (.binOp .mul 197 3 23) (.binOp .band 198 197 20))
           (.pair (.binOp .mul 199 198 22) (.binOp .add 200 3 199)))
    (.pair (.pair (.binOp .shr 201 200 13) (.binOp .ule 202 22 201))
           (.pair (.binOp .mul 203 202 22) (.binOp .sub 32 201 203)))

private def dsaIfOp4 : StoreWorldStmt :=
  .ifNz 36 dsaOp4Body .nop

private def dsaOp5Body : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 204 3 28) (.pair (.binOp .shr 205 204 14) (.binOp .mul 206 205 22)))
    (.pair (.pair (.binOp .sub 207 3 206) (.binOp .ule 208 22 207))
           (.pair (.binOp .mul 209 208 22) (.binOp .sub 32 207 209)))

private def dsaIfOp5 : StoreWorldStmt :=
  .ifNz 37 dsaOp5Body .nop

private def dsaMainOps : StoreWorldStmt :=
  .pair
    (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2))
    (.pair dsaIfOp3 (.pair dsaIfOp4 dsaIfOp5))

def mlDsa87NttProg : StoreWorldProg where
  numSlots := 210
  frameBytes := 1680
  retSlot := 32
  body := .pair dsaPrefix1 (.pair dsaPrefix2 (.pair dsaPrefix3 dsaMainOps))

def mlDsa87NttEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 2048), (1, 4096)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def mlDsa87NttChunks : List (List UInt8) :=
([
  [0x53, 0x48, 0x81, 0xec, 0x90, 0x06, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x36, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x03, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0xfe, 0x3f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0xff, 0x19, 0x24, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x93, 0xea, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xfe, 0x3f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x07, 0x20, 0x80, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xd4, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x8b],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x67, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x38, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00],
  [0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0xe9, 0x80, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xc9, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48],
  [0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24],
  [0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89],
  [0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01],
  [0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x78, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x98, 0x01, 0x00, 0x00, 0xe9, 0x1e, 0xfc, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xce, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x31],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x76, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xea, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0],
  [0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x83, 0x27, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x03, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x70],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x03],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x03, 0x00, 0x00],
  [0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89]
] ++
[
  [0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24],
  [0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0xe9, 0xc0, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00],
  [0xe9, 0xfd, 0xfb, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0xe9, 0x71, 0xfb, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x8e, 0x06, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x31, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x91, 0x04, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xea, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00],
  [0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x04, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x27, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38],
  [0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48],
  [0x89, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x04, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x04, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78],
  [0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x04, 0x00],
  [0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0xa8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x05, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x04],
  [0x00, 0x00, 0xe9, 0xc0, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0xe9, 0xfd, 0xfb, 0xff, 0xff, 0x48],
  [0x8b, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x03],
  [0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0xe9, 0x56, 0xfb, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x82, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x05, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x28, 0x05],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x05, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0xe9, 0x65, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd3, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9b, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x80, 0x05, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x05, 0x00],
  [0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24],
  [0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x05, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0],
  [0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x48],
  [0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89],
  [0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0xe9, 0x4c, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xe7, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x38, 0x06, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1],
  [0x48, 0x89, 0x84, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00],
  [0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xcc, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84],
  [0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00],
  [0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x90, 0x06, 0x00, 0x00, 0x5b, 0xc3]
])
/-! ============================================================================
    SECTION 2: Exact Reflective Byte Validation, Stack Bound, DefInit & Non-Vacuity
    ============================================================================ -/

theorem mlDsa87Ntt_validate_linked :
    validateStoreWorldLinked mlDsa87NttProg [] mlDsa87NttChunks mlDsa87NttChunks = true := rfl

theorem mlDsa87Ntt_static_stack_bound :
    swStaticStackBound mlDsa87NttProg [] = 1688 := rfl

theorem mlDsa87Ntt_entry_pre_sat :
    checkSWEntryPreSat mlDsa87NttEntryPre = true := rfl

theorem mlDsa87Ntt_def_init :
    checkSWProgDefInit mlDsa87NttProg = true := rfl

theorem mlDsa87Ntt_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 1688 init.readable writable ∧
      SWEntryPreSat mlDsa87NttEntryPre init writable :=
  checkSWEntryPreSat_sound_full mlDsa87NttEntryPre 1688 (by decide) rfl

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

private theorem bv64_shl2_and1023_le (x : BitVec 64) :
    ((x <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64).toNat ≤ 1020 := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  have h1023 : (1023#64 : BitVec 64).toNat = 2 ^ 10 - 1 := rfl
  rw [h2, h1023, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem spanInRanges_shl2_u32 {base : BitVec 64} {cap : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62) (hfit : 1024 ≤ cap) (x : BitVec 64) :
    inAnyRangeSpanB (base + ((x <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64)) 4 ranges = true :=
  spanInRanges_sub_offset hspan hcap hcapLt _ 4 (by decide)
    (by have := bv64_shl2_and1023_le x; omega)

private theorem spanInRanges_ptrPlus_shl2_u32 {base : BitVec 64} {cap pOff : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62) (hfit : pOff + 1024 ≤ cap) (x : BitVec 64) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + ((x <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64)) 4 ranges = true :=
  spanInRanges_ptrPlus_sub_offset hspan hcap hcapLt pOff _ 4 (by decide)
    (by have := bv64_shl2_and1023_le x; omega)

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
    SECTION 4: Loop-Invariant Safety Proof (`SWProgSafe mlDsa87NttProg []`)
               & Full 6,390-Byte Hardware Refinement (`mlDsa87Ntt_sw_pcc_sound`)
    ============================================================================ -/

/-- Exact read-only slot invariant preserved across ALL 9 loops of `ml_dsa87_ntt.nssa`. -/
private structure DsaInv (ctx io : BitVec 64) (e : SlotEnv) : Prop where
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
  s12 : e 12 = 8#64
  s13 : e 13 = 32#64
  s14 : e 14 = 54#64
  s15 : e 15 = 128#64
  s16 : e 16 = 255#64
  s17 : e 17 = 256#64
  s18 : e 18 = 1024#64
  s19 : e 19 = 2048#64
  s20 : e 20 = 0xffffffff#64
  s21 : e 21 = 1023#64
  s22 : e 22 = 8380417#64
  s23 : e 23 = 4236238847#64
  s24 : e 24 = 4193792#64
  s25 : e 25 = 2365951#64
  s26 : e 26 = 2091667#64
  s27 : e 27 = 16382#64
  s28 : e 28 = 2149582593#64
  s29 : e 29 = ctx + 1024#64
  s30 : e 30 = io + 1024#64
  s31 : e 31 = io + 2048#64

private def dsaInvSlots : List Nat :=
  [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

private theorem dsaInv_update_fresh {ctx io : BitVec 64} {e : SlotEnv} {s : Nat}
    {v : BitVec 64} (hinv : DsaInv ctx io e) (hnot : dsaInvSlots.contains s = false) :
    DsaInv ctx io (updateSlot e s v) := by
  have hne : ∀ k ∈ dsaInvSlots, k ≠ s := by
    intro k hk heq
    subst heq
    have hmem : dsaInvSlots.contains k = true := List.contains_iff_mem.mpr hk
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
    s17 := (updateSlot_ne (hne 17 (by decide))).trans hinv.s17
    s18 := (updateSlot_ne (hne 18 (by decide))).trans hinv.s18
    s19 := (updateSlot_ne (hne 19 (by decide))).trans hinv.s19
    s20 := (updateSlot_ne (hne 20 (by decide))).trans hinv.s20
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
    s31 := (updateSlot_ne (hne 31 (by decide))).trans hinv.s31
  }

private theorem dsaInv_preserved {ctx io : BitVec 64} (stmt : StoreWorldStmt)
    (hall : dsaInvSlots.all (fun s => swSlotNotWritten s stmt) = true) :
    ∀ (e : SlotEnv) (w : World), DsaInv ctx io e →
      DsaInv ctx io (evalStoreWorldStmt [] stmt e w).1 := by
  intro e w hinv
  have hnw : ∀ k ∈ dsaInvSlots, swSlotNotWritten k stmt = true := by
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
    s17 := (evalSW_preserves_unwritten [] 17 stmt (hnw 17 (by decide)) e w).trans hinv.s17
    s18 := (evalSW_preserves_unwritten [] 18 stmt (hnw 18 (by decide)) e w).trans hinv.s18
    s19 := (evalSW_preserves_unwritten [] 19 stmt (hnw 19 (by decide)) e w).trans hinv.s19
    s20 := (evalSW_preserves_unwritten [] 20 stmt (hnw 20 (by decide)) e w).trans hinv.s20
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
    s31 := (evalSW_preserves_unwritten [] 31 stmt (hnw 31 (by decide)) e w).trans hinv.s31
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

private theorem dsaPowLoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaPowLoopBody e st := by
  unfold dsaPowLoopBody
  apply swStmtSafe_pair
  · simp only [dsaPowStore, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
    rw [hinv.s0, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hctxW (by decide) (by decide) (by decide) _
  · exact swStmtSafe_of_pureArith r w (.pair dsaPowMontA dsaPowMontB) (by decide) _ _

private theorem dsaZetaLoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaZetaLoopBody e st := by
  unfold dsaZetaLoopBody
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w (.pair dsaZetaS1 dsaZetaS2) (by decide) e st)
  have hinv1 := dsaInv_preserved (.pair dsaZetaS1 dsaZetaS2) (by decide) e st hinv
  generalize hp1 : evalStoreWorldStmt [] (.pair dsaZetaS1 dsaZetaS2) e st = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hinv1
  dsimp only at hinv1
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w (.pair dsaZetaS3 dsaZetaS4) (by decide) e1 w1)
  have hinv2 := dsaInv_preserved (.pair dsaZetaS3 dsaZetaS4) (by decide) e1 w1 hinv1
  generalize hp2 : evalStoreWorldStmt [] (.pair dsaZetaS3 dsaZetaS4) e1 w1 = p2
  rcases p2 with ⟨e2, w2⟩
  rw [hp2] at hinv2
  dsimp only at hinv2
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w dsaZetaOr (by decide) e2 w2)
  have hinv3 := dsaInv_preserved dsaZetaOr (by decide) e2 w2 hinv2
  generalize hp3 : evalStoreWorldStmt [] dsaZetaOr e2 w2 = p3
  rcases p3 with ⟨e3, w3⟩
  rw [hp3] at hinv3
  dsimp only at hinv3
  simp only [dsaZetaMem, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨trivial, trivial, trivial, ?_⟩, trivial, trivial, trivial, ?_⟩
  · rw [hinv3.s0, hinv3.s6, hinv3.s21]
    exact spanInRanges_shl2_u32 hctxR (by decide) (by decide) (by decide) _
  · rw [hinv3.s29, hinv3.s6, hinv3.s21]
    exact spanInRanges_ptrPlus_shl2_u32 hctxW (by decide) (by decide) (by decide) _

private theorem dsaIfTable_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaIfTable e st := by
  unfold dsaIfTable dsaTableBody
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (by trivial)
  apply swStmtSafe_pair
  · apply swStmtSafe_forLoop_of_inv (DsaInv ctx io) 17 40 dsaPowLoopBody r w
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s17]
      decide
    · exact dsaInv_update_fresh hinv (by decide)
    · intro v e0 hi; exact dsaInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨dsaPowLoopBody_safe hctxW e0 w0 hi,
             dsaInv_preserved dsaPowLoopBody (by decide) e0 w0 hi⟩
  · have hinv1 : DsaInv ctx io
        (evalStoreWorldStmt [] (.forLoop 17 40 dsaPowLoopBody)
          (evalStoreWorldStmt [] (.copy 39 24) e st).1
          (evalStoreWorldStmt [] (.copy 39 24) e st).2).1 :=
      dsaInv_preserved (.forLoop 17 40 dsaPowLoopBody) (by decide) _ _
        (dsaInv_update_fresh hinv (by decide))
    apply swStmtSafe_forLoop_of_inv (DsaInv ctx io) 17 51 dsaZetaLoopBody r w
    · rw [hinv1.s17]; decide
    · exact hinv1
    · intro v e0 hi; exact dsaInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨dsaZetaLoopBody_safe hctxR hctxW e0 w0 hi,
             dsaInv_preserved dsaZetaLoopBody (by decide) e0 w0 hi⟩

private theorem dsaOp1InnerBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaOp1InnerBody e st := by
  have hmaskR : ∀ x : BitVec 64, x.toNat ≤ 1020 →
      inAnyRangeSpanB (io + x) 4 r = true := fun x hx =>
    spanInRanges_sub_offset hioR (by decide) (by decide) x 4 (by decide) (by omega)
  have hmaskW : ∀ x : BitVec 64, x.toNat ≤ 1020 →
      inAnyRangeSpanB (io + x) 4 w = true := fun x hx =>
    spanInRanges_sub_offset hioW (by decide) (by decide) x 4 (by decide) (by omega)
  unfold dsaOp1InnerBody
  simp only [SWStmtSafe]
  have hIdxSafe := swStmtSafe_of_pureArith r w dsaOp1InnerIdx (by decide) e st
  have hinv1 := dsaInv_preserved dsaOp1InnerIdx (by decide) e st hinv
  have h100_1 : ((evalStoreWorldStmt [] dsaOp1InnerIdx e st).1 100).toNat ≤ 1020 := by
    simp only [dsaOp1InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    exact bv64_shl2_and1023_le _
  have h102_1 : ((evalStoreWorldStmt [] dsaOp1InnerIdx e st).1 102).toNat ≤ 1020 := by
    simp only [dsaOp1InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    exact bv64_shl2_and1023_le _
  refine ⟨⟨hIdxSafe, ?_⟩, ?_⟩
  · generalize hp1 : evalStoreWorldStmt [] dsaOp1InnerIdx e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1 h100_1 h102_1
    dsimp only at hinv1 h100_1 h102_1
    simp only [dsaOp1InnerLoadMul, SWStmtSafe, evalStoreWorldStmt, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
    · rw [hinv1.s1]; exact hmaskR _ h100_1
    · rw [hinv1.s1]; exact hmaskR _ h102_1
  · have hinv2 := dsaInv_preserved (.pair dsaOp1InnerIdx dsaOp1InnerLoadMul) (by decide) e st hinv
    have h100_2 : ((evalStoreWorldStmt [] (.pair dsaOp1InnerIdx dsaOp1InnerLoadMul) e st).1 100).toNat ≤ 1020 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 100 dsaOp1InnerLoadMul (by decide)]; exact h100_1
    have h102_2 : ((evalStoreWorldStmt [] (.pair dsaOp1InnerIdx dsaOp1InnerLoadMul) e st).1 102).toNat ≤ 1020 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 102 dsaOp1InnerLoadMul (by decide)]; exact h102_1
    generalize hp2 : evalStoreWorldStmt [] (.pair dsaOp1InnerIdx dsaOp1InnerLoadMul) e st = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2 h100_2 h102_2
    dsimp only at hinv2 h100_2 h102_2
    refine ⟨swStmtSafe_of_pureArith r w dsaOp1InnerMontFin (by decide) e2 w2, ?_⟩
    have hinv3 := dsaInv_preserved dsaOp1InnerMontFin (by decide) e2 w2 hinv2
    have h100_3 : ((evalStoreWorldStmt [] dsaOp1InnerMontFin e2 w2).1 100).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 100 dsaOp1InnerMontFin (by decide)]; exact h100_2
    have h102_3 : ((evalStoreWorldStmt [] dsaOp1InnerMontFin e2 w2).1 102).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 102 dsaOp1InnerMontFin (by decide)]; exact h102_2
    generalize hp3 : evalStoreWorldStmt [] dsaOp1InnerMontFin e2 w2 = p3
    rcases p3 with ⟨e3, w3⟩
    rw [hp3] at hinv3 h100_3 h102_3
    dsimp only at hinv3 h100_3 h102_3
    refine ⟨swStmtSafe_of_pureArith r w dsaOp1InnerSub (by decide) e3 w3, ?_⟩
    have hinv4 := dsaInv_preserved dsaOp1InnerSub (by decide) e3 w3 hinv3
    have h100_4 : ((evalStoreWorldStmt [] dsaOp1InnerSub e3 w3).1 100).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 100 dsaOp1InnerSub (by decide)]; exact h100_3
    have h102_4 : ((evalStoreWorldStmt [] dsaOp1InnerSub e3 w3).1 102).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 102 dsaOp1InnerSub (by decide)]; exact h102_3
    generalize hp4 : evalStoreWorldStmt [] dsaOp1InnerSub e3 w3 = p4
    rcases p4 with ⟨e4, w4⟩
    rw [hp4] at hinv4 h100_4 h102_4
    dsimp only at hinv4 h100_4 h102_4
    simp only [dsaOp1InnerAddStores, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv4.s1]; exact hmaskW _ h100_4
    · rw [hinv4.s1]; exact hmaskW _ h102_4

private theorem dsaOp1BlkBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) (hlen : (e 87).toNat ≤ 128) :
    SWStmtSafe [] r w dsaOp1BlkBody e st := by
  unfold dsaOp1BlkBody
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  have h94 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 92 91 89) (.pair (.binOp .shl 93 86 6) (.binOp .band 94 93 21))) e st).1 94).toNat ≤ 1020 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    exact bv64_shl2_and1023_le _
  have hinv1 := dsaInv_preserved
    (.pair (.binOp .mul 92 91 89) (.pair (.binOp .shl 93 86 6) (.binOp .band 94 93 21)))
    (by decide) e st hinv
  have hlen1 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 92 91 89) (.pair (.binOp .shl 93 86 6) (.binOp .band 94 93 21))) e st).1 87).toNat ≤ 128 := by
    rw [evalSW_preserves_unwritten [] 87 _ (by decide)]; exact hlen
  generalize hp1 : evalStoreWorldStmt []
      (.pair (.binOp .mul 92 91 89) (.pair (.binOp .shl 93 86 6) (.binOp .band 94 93 21))) e st = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at h94 hinv1 hlen1
  dsimp only at h94 hinv1 hlen1
  apply swStmtSafe_pair
  · refine ⟨rfl, ?_⟩
    simp only [LoadWidth.byteWidth, hinv1.s29]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 1024 _ 4 (by decide) (by omega)
  · apply swStmtSafe_pair (by trivial)
    apply swStmtSafe_forLoop_of_inv (DsaInv ctx io) 87 96 dsaOp1InnerBody r w
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      omega
    · apply dsaInv_update_fresh _ (by decide)
      exact dsaInv_update_fresh hinv1 (by decide)
    · intro v e0 hi; exact dsaInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨dsaOp1InnerBody_safe hioR hioW e0 w0 hi,
             dsaInv_preserved dsaOp1InnerBody (by decide) e0 w0 hi⟩

private theorem bv64_shl1_lt_pow62 (k : Nat) (hk : k < 8) :
    (1#64 <<< ((BitVec.ofNat 64 k).toNat % 64)).toNat < 2 ^ 62 := by
  have hkMod : (BitVec.ofNat 64 k).toNat % 64 = k := by
    simp only [BitVec.toNat_ofNat]
    have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hkMod, BitVec.toNat_shiftLeft]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
  have hpow : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]
  omega

private theorem dsaIfOp1_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaIfOp1 e st := by
  unfold dsaIfOp1 dsaOp1Body
  simp only [SWStmtSafe]
  split
  · refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, trivial⟩
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s12]
      decide
    · let Inv1 : Nat → SlotEnv → Prop :=
        fun stg e0 => DsaInv ctx io e0 ∧ e0 88 = BitVec.ofNat 64 stg ∧ (e0 87).toNat ≤ 128
      have hinit : Inv1 0 (updateSlot (evalStoreWorldStmt [] (.pair (.copy 86 5) (.copy 87 15)) e st).1 88 0#64) := by
        refine ⟨?_, rfl, ?_⟩
        · apply dsaInv_update_fresh _ (by decide)
          apply dsaInv_update_fresh _ (by decide)
          exact dsaInv_update_fresh hinv (by decide)
        · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s15]
          decide
      have hcnt : ((evalStoreWorldStmt [] (.pair (.copy 86 5) (.copy 87 15)) e st).1 12).toNat = 8 := by
        simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s12]
        rfl
      rw [hcnt]
      apply swForIterSafe_of_bounded_inv 8 Inv1 88 dsaOp1StageBody r w _ 0 8 _ _ (by decide) hinit
      intro stg e0 w0 hstg ⟨hi0, h88, h87⟩
      have hbodySafe : SWStmtSafe [] r w dsaOp1StageBody e0 w0 := by
        unfold dsaOp1StageBody
        simp only [SWStmtSafe]
        refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, trivial⟩
        · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
            Bool.false_eq_true, ↓reduceIte, hi0.s5, h88]
          exact bv64_shl1_lt_pow62 stg hstg
        · let InvBlk : SlotEnv → Prop := fun eb => DsaInv ctx io eb ∧ (eb 87).toNat ≤ 128
          apply swForIterSafe_of_inv InvBlk 91 dsaOp1BlkBody r w
          · intro v eb ⟨hib, hlb⟩
            exact ⟨dsaInv_update_fresh hib (by decide), by rw [updateSlot_ne (by decide)]; exact hlb⟩
          · intro eb wb ⟨hib, hlb⟩
            refine ⟨dsaOp1BlkBody_safe hctxR hioR hioW eb wb hib hlb,
                    dsaInv_preserved dsaOp1BlkBody (by decide) eb wb hib, ?_⟩
            rw [evalSW_preserves_unwritten [] 87 dsaOp1BlkBody (by decide)]; exact hlb
          · refine ⟨?_, ?_⟩
            · apply dsaInv_update_fresh _ (by decide)
              exact dsaInv_preserved _ (by decide) e0 w0 hi0
            · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
              exact h87
      refine ⟨hbodySafe, ?_, ?_, ?_⟩
      · apply dsaInv_update_fresh _ (by decide)
        exact dsaInv_preserved dsaOp1StageBody (by decide) e0 w0 hi0
      · rw [updateSlot_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [updateSlot_ne (by decide)]
        unfold dsaOp1StageBody
        rw [evalSW_pair_eq, evalSW_pair_eq]
        let pA := evalStoreWorldStmt [] (.pair (.binOp .shl 89 87 5) (.binOp .shl 90 5 88)) e0 w0
        let pB := evalStoreWorldStmt [] (.forLoop 90 91 dsaOp1BlkBody) pA.1 pA.2
        have hpres87 : pB.1 87 = e0 87 :=
          (evalSW_preserves_unwritten [] 87 (.forLoop 90 91 dsaOp1BlkBody) (by decide) pA.1 pA.2).trans
            (evalSW_preserves_unwritten [] 87 (.pair (.binOp .shl 89 87 5) (.binOp .shl 90 5 88)) (by decide) e0 w0)
        have hpres5 : pB.1 5 = 1#64 :=
          (evalSW_preserves_unwritten [] 5 (.forLoop 90 91 dsaOp1BlkBody) (by decide) pA.1 pA.2).trans
            ((evalSW_preserves_unwritten [] 5 (.pair (.binOp .shl 89 87 5) (.binOp .shl 90 5 88)) (by decide) e0 w0).trans hi0.s5)
        change ((evalStoreWorldStmt [] (.binOp .shr 87 87 5) pB.1 pB.2).1 87).toNat ≤ 128
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
          hpres87, hpres5]
        rw [BitVec.toNat_ushiftRight]
        change (e0 87).toNat >>> 1 ≤ 128
        omega
  · trivial

private theorem dsaOp2InnerBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaOp2InnerBody e st := by
  have hmaskR : ∀ x : BitVec 64, x.toNat ≤ 1020 →
      inAnyRangeSpanB (io + x) 4 r = true := fun x hx =>
    spanInRanges_sub_offset hioR (by decide) (by decide) x 4 (by decide) (by omega)
  have hmaskW : ∀ x : BitVec 64, x.toNat ≤ 1020 →
      inAnyRangeSpanB (io + x) 4 w = true := fun x hx =>
    spanInRanges_sub_offset hioW (by decide) (by decide) x 4 (by decide) (by omega)
  unfold dsaOp2InnerBody
  simp only [SWStmtSafe]
  have hIdxSafe := swStmtSafe_of_pureArith r w dsaOp2InnerIdx (by decide) e st
  have hinv1 := dsaInv_preserved dsaOp2InnerIdx (by decide) e st hinv
  have h138_1 : ((evalStoreWorldStmt [] dsaOp2InnerIdx e st).1 138).toNat ≤ 1020 := by
    simp only [dsaOp2InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    exact bv64_shl2_and1023_le _
  have h140_1 : ((evalStoreWorldStmt [] dsaOp2InnerIdx e st).1 140).toNat ≤ 1020 := by
    simp only [dsaOp2InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    exact bv64_shl2_and1023_le _
  refine ⟨⟨hIdxSafe, ?_⟩, ?_⟩
  · generalize hp1 : evalStoreWorldStmt [] dsaOp2InnerIdx e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1 h138_1 h140_1
    dsimp only at hinv1 h138_1 h140_1
    simp only [dsaOp2InnerLoadSum, SWStmtSafe, evalStoreWorldStmt, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, trivial⟩, trivial, trivial, trivial⟩
    · rw [hinv1.s1]; exact hmaskR _ h138_1
    · rw [hinv1.s1]; exact hmaskR _ h140_1
  · have hinv2 := dsaInv_preserved (.pair dsaOp2InnerIdx dsaOp2InnerLoadSum) (by decide) e st hinv
    have h138_2 : ((evalStoreWorldStmt [] (.pair dsaOp2InnerIdx dsaOp2InnerLoadSum) e st).1 138).toNat ≤ 1020 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 138 dsaOp2InnerLoadSum (by decide)]; exact h138_1
    have h140_2 : ((evalStoreWorldStmt [] (.pair dsaOp2InnerIdx dsaOp2InnerLoadSum) e st).1 140).toNat ≤ 1020 := by
      rw [evalSW_pair_eq, evalSW_preserves_unwritten [] 140 dsaOp2InnerLoadSum (by decide)]; exact h140_1
    generalize hp2 : evalStoreWorldStmt [] (.pair dsaOp2InnerIdx dsaOp2InnerLoadSum) e st = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2 h138_2 h140_2
    dsimp only at hinv2 h138_2 h140_2
    refine ⟨swStmtSafe_of_pureArith r w dsaOp2InnerDiff (by decide) e2 w2, ?_⟩
    have hinv3 := dsaInv_preserved dsaOp2InnerDiff (by decide) e2 w2 hinv2
    have h138_3 : ((evalStoreWorldStmt [] dsaOp2InnerDiff e2 w2).1 138).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 138 dsaOp2InnerDiff (by decide)]; exact h138_2
    have h140_3 : ((evalStoreWorldStmt [] dsaOp2InnerDiff e2 w2).1 140).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 140 dsaOp2InnerDiff (by decide)]; exact h140_2
    generalize hp3 : evalStoreWorldStmt [] dsaOp2InnerDiff e2 w2 = p3
    rcases p3 with ⟨e3, w3⟩
    rw [hp3] at hinv3 h138_3 h140_3
    dsimp only at hinv3 h138_3 h140_3
    refine ⟨swStmtSafe_of_pureArith r w dsaOp2InnerMontA (by decide) e3 w3, ?_⟩
    have hinv4 := dsaInv_preserved dsaOp2InnerMontA (by decide) e3 w3 hinv3
    have h138_4 : ((evalStoreWorldStmt [] dsaOp2InnerMontA e3 w3).1 138).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 138 dsaOp2InnerMontA (by decide)]; exact h138_3
    have h140_4 : ((evalStoreWorldStmt [] dsaOp2InnerMontA e3 w3).1 140).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 140 dsaOp2InnerMontA (by decide)]; exact h140_3
    generalize hp4 : evalStoreWorldStmt [] dsaOp2InnerMontA e3 w3 = p4
    rcases p4 with ⟨e4, w4⟩
    rw [hp4] at hinv4 h138_4 h140_4
    dsimp only at hinv4 h138_4 h140_4
    simp only [dsaOp2InnerMontBStores, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv4.s1]; exact hmaskW _ h138_4
    · rw [hinv4.s1]; exact hmaskW _ h140_4

private theorem dsaOp2BlkBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) (hlen : (e 124).toNat ≤ 128) :
    SWStmtSafe [] r w dsaOp2BlkBody e st := by
  unfold dsaOp2BlkBody
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  have h132 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 130 129 126) (.pair (.binOp .shl 131 123 6) (.binOp .band 132 131 21))) e st).1 132).toNat ≤ 1020 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    exact bv64_shl2_and1023_le _
  have hinv1 := dsaInv_preserved
    (.pair (.binOp .mul 130 129 126) (.pair (.binOp .shl 131 123 6) (.binOp .band 132 131 21)))
    (by decide) e st hinv
  have hlen1 : ((evalStoreWorldStmt []
      (.pair (.binOp .mul 130 129 126) (.pair (.binOp .shl 131 123 6) (.binOp .band 132 131 21))) e st).1 124).toNat ≤ 128 := by
    rw [evalSW_preserves_unwritten [] 124 _ (by decide)]; exact hlen
  generalize hp1 : evalStoreWorldStmt []
      (.pair (.binOp .mul 130 129 126) (.pair (.binOp .shl 131 123 6) (.binOp .band 132 131 21))) e st = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at h132 hinv1 hlen1
  dsimp only at h132 hinv1 hlen1
  apply swStmtSafe_pair
  · refine ⟨rfl, ?_⟩
    simp only [LoadWidth.byteWidth, hinv1.s29]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 1024 _ 4 (by decide) (by omega)
  · apply swStmtSafe_pair (by trivial)
    apply swStmtSafe_forLoop_of_inv (DsaInv ctx io) 124 134 dsaOp2InnerBody r w
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      omega
    · apply dsaInv_update_fresh _ (by decide)
      exact dsaInv_update_fresh hinv1 (by decide)
    · intro v e0 hi; exact dsaInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨dsaOp2InnerBody_safe hioR hioW e0 w0 hi,
             dsaInv_preserved dsaOp2InnerBody (by decide) e0 w0 hi⟩

private theorem dsaOp2ScaleBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaOp2ScaleBody e st := by
  unfold dsaOp2ScaleBody
  apply swStmtSafe_pair
  · simp only [dsaOp2ScaleLoadA, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial, trivial, ?_⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
    rw [hinv.s1, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · have hinv1 := dsaInv_preserved dsaOp2ScaleLoadA (by decide) e st hinv
    have h163_1 : ((evalStoreWorldStmt [] dsaOp2ScaleLoadA e st).1 163).toNat ≤ 1020 := by
      simp only [dsaOp2ScaleLoadA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
      exact bv64_shl2_and1023_le _
    generalize hp1 : evalStoreWorldStmt [] dsaOp2ScaleLoadA e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1 h163_1
    dsimp only at hinv1 h163_1
    simp only [dsaOp2ScaleFinStore, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, ?_⟩
    rw [hinv1.s1]
    exact spanInRanges_sub_offset hioW (by decide) (by decide) _ 4 (by decide) (by omega)

private theorem bv64_sub7_shl1_lt_pow62 (stg : Nat) (hstg : stg < 8) :
    (1#64 <<< ((7#64 - BitVec.ofNat 64 stg).toNat % 64)).toNat < 2 ^ 62 := by
  have hsub : 7#64 - BitVec.ofNat 64 stg = BitVec.ofNat 64 (7 - stg) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hs : stg % 2 ^ 64 = stg := Nat.mod_eq_of_lt (by omega)
    have h7s : (7 - stg) % 2 ^ 64 = 7 - stg := Nat.mod_eq_of_lt (by omega)
    rw [hs, h7s]
    omega
  rw [hsub]
  exact bv64_shl1_lt_pow62 (7 - stg) (by omega)

private theorem dsaIfOp2_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaIfOp2 e st := by
  unfold dsaIfOp2 dsaOp2Body
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  apply swStmtSafe_pair
  · refine ⟨?_, ?_⟩
    · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s12]
      decide
    · let Inv2 : Nat → SlotEnv → Prop :=
        fun stg e0 => DsaInv ctx io e0 ∧ e0 125 = BitVec.ofNat 64 stg ∧ (e0 124).toNat = 2 ^ stg
      have hinit : Inv2 0 (updateSlot (evalStoreWorldStmt [] (.pair (.copy 123 16) (.copy 124 5)) e st).1 125 0#64) := by
        refine ⟨?_, rfl, ?_⟩
        · apply dsaInv_update_fresh _ (by decide)
          apply dsaInv_update_fresh _ (by decide)
          exact dsaInv_update_fresh hinv (by decide)
        · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5]
          rfl
      have hcnt : ((evalStoreWorldStmt [] (.pair (.copy 123 16) (.copy 124 5)) e st).1 12).toNat = 8 := by
        simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s12]
        rfl
      rw [hcnt]
      apply swForIterSafe_of_bounded_inv 8 Inv2 125 dsaOp2StageBody r w _ 0 8 _ _ (by decide) hinit
      intro stg e0 w0 hstg ⟨hi0, h125, h124⟩
      have hpowLe : 2 ^ stg ≤ 128 := by
        have hp : 2 ^ stg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hbodySafe : SWStmtSafe [] r w dsaOp2StageBody e0 w0 := by
        unfold dsaOp2StageBody
        apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e0 w0)
        apply swStmtSafe_pair (by trivial)
        apply swStmtSafe_pair
        · refine ⟨?_, ?_⟩
          · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
              Bool.false_eq_true, ↓reduceIte, hi0.s5, hi0.s11, h125]
            exact bv64_sub7_shl1_lt_pow62 stg hstg
          · let InvBlk : SlotEnv → Prop := fun eb => DsaInv ctx io eb ∧ (eb 124).toNat ≤ 128
            apply swForIterSafe_of_inv InvBlk 129 dsaOp2BlkBody r w
            · intro v eb ⟨hib, hlb⟩
              exact ⟨dsaInv_update_fresh hib (by decide), by rw [updateSlot_ne (by decide)]; exact hlb⟩
            · intro eb wb ⟨hib, hlb⟩
              refine ⟨dsaOp2BlkBody_safe hctxR hioR hioW eb wb hib hlb,
                      dsaInv_preserved dsaOp2BlkBody (by decide) eb wb hib, ?_⟩
              rw [evalSW_preserves_unwritten [] 124 dsaOp2BlkBody (by decide)]; exact hlb
            · refine ⟨?_, ?_⟩
              · apply dsaInv_update_fresh _ (by decide)
                exact dsaInv_preserved (.binOp .shl 128 5 127) (by decide) _ _
                  (dsaInv_preserved (.pair (.binOp .shl 126 124 5) (.binOp .sub 127 11 125)) (by decide) e0 w0 hi0)
              · simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                omega
        · trivial
      refine ⟨hbodySafe, ?_, ?_, ?_⟩
      · apply dsaInv_update_fresh _ (by decide)
        exact dsaInv_preserved dsaOp2StageBody (by decide) e0 w0 hi0
      · rw [updateSlot_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [updateSlot_ne (by decide)]
        unfold dsaOp2StageBody
        rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
        let pA := evalStoreWorldStmt [] (.pair (.binOp .shl 126 124 5) (.binOp .sub 127 11 125)) e0 w0
        let pB := evalStoreWorldStmt [] (.binOp .shl 128 5 127) pA.1 pA.2
        let pC := evalStoreWorldStmt [] (.forLoop 128 129 dsaOp2BlkBody) pB.1 pB.2
        have hpres124 : pC.1 124 = e0 124 :=
          (evalSW_preserves_unwritten [] 124 (.forLoop 128 129 dsaOp2BlkBody) (by decide) pB.1 pB.2).trans
            ((evalSW_preserves_unwritten [] 124 (.binOp .shl 128 5 127) (by decide) pA.1 pA.2).trans
              (evalSW_preserves_unwritten [] 124 (.pair (.binOp .shl 126 124 5) (.binOp .sub 127 11 125)) (by decide) e0 w0))
        have hpres5 : pC.1 5 = 1#64 :=
          (evalSW_preserves_unwritten [] 5 (.forLoop 128 129 dsaOp2BlkBody) (by decide) pB.1 pB.2).trans
            ((evalSW_preserves_unwritten [] 5 (.binOp .shl 128 5 127) (by decide) pA.1 pA.2).trans
              ((evalSW_preserves_unwritten [] 5 (.pair (.binOp .shl 126 124 5) (.binOp .sub 127 11 125)) (by decide) e0 w0).trans hi0.s5))
        change ((evalStoreWorldStmt [] (.binOp .shl 124 124 5) pC.1 pC.2).1 124).toNat = 2 ^ (stg + 1)
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
          hpres124, hpres5]
        rw [BitVec.toNat_shiftLeft, h124]
        change (2 ^ stg <<< 1) % 2 ^ 64 = 2 ^ (stg + 1)
        rw [Nat.shiftLeft_eq, Nat.pow_succ]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  · apply swStmtSafe_pair _ (by trivial)
    apply swStmtSafe_forLoop_of_inv (DsaInv ctx io) 17 161 dsaOp2ScaleBody r w
    · have h17 : (evalStoreWorldStmt [] (.forLoop 12 125 dsaOp2StageBody)
          (evalStoreWorldStmt [] (.pair (.copy 123 16) (.copy 124 5)) e st).1
          (evalStoreWorldStmt [] (.pair (.copy 123 16) (.copy 124 5)) e st).2).1 17 = 256#64 :=
        (evalSW_preserves_unwritten [] 17 (.forLoop 12 125 dsaOp2StageBody) (by decide) _ _).trans
          ((evalSW_preserves_unwritten [] 17 (.pair (.copy 123 16) (.copy 124 5)) (by decide) e st).trans hinv.s17)
      rw [h17]; decide
    · exact dsaInv_preserved (.forLoop 12 125 dsaOp2StageBody) (by decide) _ _
        (dsaInv_update_fresh (dsaInv_update_fresh hinv (by decide)) (by decide))
    · intro v e0 hi; exact dsaInv_update_fresh hi (by decide)
    · intro e0 w0 hi
      exact ⟨dsaOp2ScaleBody_safe hioR hioW e0 w0 hi,
             dsaInv_preserved dsaOp2ScaleBody (by decide) e0 w0 hi⟩

private theorem dsaOp3LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaOp3LoopBody e st := by
  unfold dsaOp3LoopBody
  apply swStmtSafe_pair
  · simp only [dsaOp3Load, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv.s1, hinv.s6, hinv.s21]
      exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
    · rw [hinv.s30, hinv.s6, hinv.s21]
      exact spanInRanges_ptrPlus_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · have hinv1 := dsaInv_preserved dsaOp3Load (by decide) e st hinv
    have h176_1 : ((evalStoreWorldStmt [] dsaOp3Load e st).1 176).toNat ≤ 1020 := by
      simp only [dsaOp3Load, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
      exact bv64_shl2_and1023_le _
    generalize hp1 : evalStoreWorldStmt [] dsaOp3Load e st = p1
    rcases p1 with ⟨e1, w1⟩
    rw [hp1] at hinv1 h176_1
    dsimp only at hinv1 h176_1
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w (.pair dsaOp3MontA1 dsaOp3MontA2) (by decide) e1 w1)
    have hinv2 := dsaInv_preserved (.pair dsaOp3MontA1 dsaOp3MontA2) (by decide) e1 w1 hinv1
    have h176_2 : ((evalStoreWorldStmt [] (.pair dsaOp3MontA1 dsaOp3MontA2) e1 w1).1 176).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 176 (.pair dsaOp3MontA1 dsaOp3MontA2) (by decide)]; exact h176_1
    generalize hp2 : evalStoreWorldStmt [] (.pair dsaOp3MontA1 dsaOp3MontA2) e1 w1 = p2
    rcases p2 with ⟨e2, w2⟩
    rw [hp2] at hinv2 h176_2
    dsimp only at hinv2 h176_2
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w dsaOp3MontB1 (by decide) e2 w2)
    have hinv3 := dsaInv_preserved dsaOp3MontB1 (by decide) e2 w2 hinv2
    have h176_3 : ((evalStoreWorldStmt [] dsaOp3MontB1 e2 w2).1 176).toNat ≤ 1020 := by
      rw [evalSW_preserves_unwritten [] 176 dsaOp3MontB1 (by decide)]; exact h176_2
    generalize hp3 : evalStoreWorldStmt [] dsaOp3MontB1 e2 w2 = p3
    rcases p3 with ⟨e3, w3⟩
    rw [hp3] at hinv3 h176_3
    dsimp only at hinv3 h176_3
    simp only [dsaOp3MontB2Store, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, ?_⟩
    rw [hinv3.s31]
    exact spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 2048 _ 4 (by decide) (by omega)

private theorem dsaIfOp3_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaInv ctx io e) :
    SWStmtSafe [] r w dsaIfOp3 e st := by
  unfold dsaIfOp3 dsaOp3Body
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair _ (by trivial)
  apply swStmtSafe_forLoop_of_inv (DsaInv ctx io) 17 174 dsaOp3LoopBody r w
  · rw [hinv.s17]; decide
  · exact hinv
  · intro v e0 hi; exact dsaInv_update_fresh hi (by decide)
  · intro e0 w0 hi
    exact ⟨dsaOp3LoopBody_safe hioR hioW e0 w0 hi,
           dsaInv_preserved dsaOp3LoopBody (by decide) e0 w0 hi⟩

private theorem dsaIfOp4_safe (r w : List MemRange) (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w dsaIfOp4 e st :=
  swStmtSafe_ifNz_nop (swStmtSafe_of_pureArith r w dsaOp4Body (by decide) e st)

private theorem dsaIfOp5_safe (r w : List MemRange) (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w dsaIfOp5 e st :=
  swStmtSafe_ifNz_nop (swStmtSafe_of_pureArith r w dsaOp5Body (by decide) e st)

private theorem dsaPrefix_inv (ctx io op arg : BitVec 64) (mem : Mem) :
    let e3 := (evalStoreWorldStmt [] (.pair dsaPrefix1 (.pair dsaPrefix2 dsaPrefix3))
      (initSlotEnv ctx io op arg) { mem := mem }).1
    DsaInv ctx io e3 ∧
    e3 2 = op ∧ e3 3 = arg ∧ e3 32 = 0xffffffffffffffd4#64 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, rfl, rfl⟩

/-- **Theorem (`mlDsa87Ntt_prog_safe`)**:
Complete pure-Lean 4.35 safety proof (`SWProgSafe mlDsa87NttProg []`) for the 9-loop
NIST FIPS 204 ML-DSA-87 kernel `kernels/crypto/ml_dsa87_ntt.nssa` under
`SWEntryPreSat mlDsa87NttEntryPre`. -/
theorem mlDsa87Ntt_prog_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    SWProgSafe mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  refine ⟨mlDsa87Ntt_def_init, ?_⟩
  rcases hpre with ⟨_, hw, _, _, _⟩
  have hctxPair := hw (0, 2048) (by simp [mlDsa87NttEntryPre])
  have hioPair := hw (1, 4096) (by simp [mlDsa87NttEntryPre])
  simp only [argAt4] at hctxPair hioPair
  have hctxR : spanInRanges init.rdi (BitVec.ofNat 64 2048) init.readable := hctxPair.2.1
  have hctxW : spanInRanges init.rdi (BitVec.ofNat 64 2048) writable := hctxPair.2.2
  have hioR : spanInRanges init.rsi (BitVec.ofNat 64 4096) init.readable := hioPair.2.1
  have hioW : spanInRanges init.rsi (BitVec.ofNat 64 4096) writable := hioPair.2.2
  change SWStmtSafe [] init.readable writable
    (.pair dsaPrefix1 (.pair dsaPrefix2 (.pair dsaPrefix3 dsaMainOps)))
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  have hps := swStmtSafe_of_pureArith init.readable writable
    (.pair dsaPrefix1 (.pair dsaPrefix2 dsaPrefix3)) (by decide)
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  have hinv3 := (dsaPrefix_inv init.rdi init.rsi init.rdx init.rcx init.mem0).1
  simp only [SWStmtSafe] at hps ⊢
  refine ⟨hps.1, hps.2.1, hps.2.2, ?_⟩
  generalize hp3 : evalStoreWorldStmt [] (.pair dsaPrefix1 (.pair dsaPrefix2 dsaPrefix3))
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } = p3
  have hsplit : evalStoreWorldStmt [] dsaPrefix3
      (evalStoreWorldStmt [] dsaPrefix2
        (evalStoreWorldStmt [] dsaPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
        (evalStoreWorldStmt [] dsaPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2).1
      (evalStoreWorldStmt [] dsaPrefix2
        (evalStoreWorldStmt [] dsaPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
        (evalStoreWorldStmt [] dsaPrefix1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2).2 = p3 := hp3
  rw [hsplit]
  rcases p3 with ⟨e3, w3⟩
  rw [hp3] at hinv3
  dsimp only at hinv3
  unfold dsaMainOps
  apply swStmtSafe_pair
  · apply swStmtSafe_pair (dsaIfTable_safe hctxR hctxW e3 w3 hinv3)
    apply swStmtSafe_pair
    · exact dsaIfOp1_safe hctxR hioR hioW _ _ (dsaInv_preserved dsaIfTable (by decide) e3 w3 hinv3)
    · exact dsaIfOp2_safe hctxR hioR hioW _ _
        (dsaInv_preserved dsaIfOp1 (by decide) _ _ (dsaInv_preserved dsaIfTable (by decide) e3 w3 hinv3))
  · apply swStmtSafe_pair
    · exact dsaIfOp3_safe hioR hioW _ _
        (dsaInv_preserved (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) (by decide) e3 w3 hinv3)
    · apply swStmtSafe_pair
      · exact dsaIfOp4_safe init.readable writable _ _
      · exact dsaIfOp5_safe init.readable writable _ _

/-- **Flagship Hardware Theorem (`mlDsa87Ntt_sw_pcc_sound`)**:
ZERO-GAP End-to-End Hardware Machine-Code Certification for the 9-loop CNSA 2.0
NIST FIPS 204 ML-DSA-87 kernel `kernels/crypto/ml_dsa87_ntt.nssa` (exact 6,390-byte
`noble-lower compile-store-world` x86-64 binary, 1,688 B static stack, 0 callees)
under arbitrary `stackMem0` and universal `havoc`. -/
theorem mlDsa87Ntt_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    let spec := evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  have hstack' : swStaticStackBound mlDsa87NttProg [] ≤ stackLimit := by
    rw [mlDsa87Ntt_static_stack_bound]; exact hstack
  have hsafe := mlDsa87Ntt_prog_safe init writable hpre
  have hres := validateStoreWorldLinked_sound mlDsa87NttProg []
    mlDsa87NttChunks mlDsa87NttChunks
    mlDsa87Ntt_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [mlDsa87Ntt_static_stack_bound] at hres
  exact hres

/-! ============================================================================
    SECTION 5: End-to-End Algebraic-to-Machine-Byte Equivalence on 6,390 B Binary:
               - `op = 4` (Montgomery Reduction, universal for `arg < 8380417 * 2^32`)
               - `op = 5` (Barrett Reduction, universal for `arg < 2^32`)
               - `op ∉ {1..5}` (Fail-Closed `-44`, Zero Memory Mutation)
    ============================================================================ -/

/-- Exact 64-bit BitVec Montgomery reduction (`R = 2^32`, `(-q)^{-1} mod 2^32 = 4236238847`)
matching every Montgomery reduction sequence in `ml_dsa87_ntt.nssa`. -/
private def bvMontReduce (x : BitVec 64) : BitVec 64 :=
  let m := (x * 4236238847#64) &&& 0xffffffff#64
  let t := (x + m * 8380417#64) >>> ((32#64 : BitVec 64).toNat % 64)
  let ge : BitVec 64 := if BitVec.ule 8380417#64 t then 1#64 else 0#64
  t - ge * 8380417#64

/-- Exact 64-bit BitVec Barrett reduction (`M54 = 2149582593`) matching `op = 5` in
`ml_dsa87_ntt.nssa`. -/
private def bvBarrettReduce (x : BitVec 64) : BitVec 64 :=
  let t := (x * 2149582593#64) >>> ((54#64 : BitVec 64).toNat % 64)
  let r := x - t * 8380417#64
  let ge : BitVec 64 := if BitVec.ule 8380417#64 r then 1#64 else 0#64
  r - ge * 8380417#64

private theorem bvMontReduce_eq (x : BitVec 64) (hx : x.toNat < 8380417 * (2 ^ 32)) :
    bvMontReduce x = BitVec.ofNat 64 (montReduce x.toNat) := by
  unfold bvMontReduce montReduce montQInv q
  dsimp only
  have hm : ((x * 4236238847#64) &&& 0xffffffff#64).toNat = (x.toNat * 4236238847) % (2 ^ 32) := by
    rw [BitVec.toNat_and, BitVec.toNat_mul]
    have hc : (4236238847#64 : BitVec 64).toNat = 4236238847 := rfl
    have hf : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
    rw [hc, hf, Nat.and_two_pow_sub_one_eq_mod]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hpow, Nat.mod_mul_right_mod]
  have hmq : (((x * 4236238847#64) &&& 0xffffffff#64) * 8380417#64).toNat =
      ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417 := by
    rw [BitVec.toNat_mul, hm]
    have hq : (8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [hq]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (x + ((x * 4236238847#64) &&& 0xffffffff#64) * 8380417#64).toNat =
      x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417 := by
    rw [BitVec.toNat_add, hmq]
    exact Nat.mod_eq_of_lt (by omega)
  have ht : ((x + ((x * 4236238847#64) &&& 0xffffffff#64) * 8380417#64) >>> ((32#64 : BitVec 64).toNat % 64)).toNat =
      (x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) := by
    rw [BitVec.toNat_ushiftRight, hsum]
    have h32 : (32#64 : BitVec 64).toNat % 64 = 32 := rfl
    rw [h32, Nat.shiftRight_eq_div_pow]
  have hule : BitVec.ule 8380417#64 ((x + ((x * 4236238847#64) &&& 0xffffffff#64) * 8380417#64) >>> ((32#64 : BitVec 64).toNat % 64)) =
      decide ((x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) ≥ 8380417) := by
    simp only [BitVec.ule, ht]; rfl
  rw [hule]
  by_cases hge : (x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) ≥ 8380417
  · simp only [hge, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, ht, BitVec.toNat_ofNat]
    have h1q : (1#64 * 8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [h1q]
    have hbound : (x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : (x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) - 8380417 < 2 ^ 64)]
    omega
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, ht, BitVec.toNat_ofNat]
    have h0q : (0#64 * 8380417#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]
    have hbound : (x.toNat + ((x.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hbound]
    omega

private theorem bvBarrettReduce_eq (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    bvBarrettReduce x = BitVec.ofNat 64 (barrettReduce x.toNat) := by
  unfold bvBarrettReduce barrettReduce barrettM54 q
  dsimp only
  have hmul : (x * 2149582593#64).toNat = x.toNat * 2149582593 := by
    rw [BitVec.toNat_mul]
    have hc : (2149582593#64 : BitVec 64).toNat = 2149582593 := rfl
    rw [hc]; exact Nat.mod_eq_of_lt (by omega)
  have hshr : ((x * 2149582593#64) >>> ((54#64 : BitVec 64).toNat % 64)).toNat =
      (x.toNat * 2149582593) / 2 ^ 54 := by
    rw [BitVec.toNat_ushiftRight, hmul]
    have h54 : (54#64 : BitVec 64).toNat % 64 = 54 := rfl
    rw [h54, Nat.shiftRight_eq_div_pow]
  have htq : (((x * 2149582593#64) >>> ((54#64 : BitVec 64).toNat % 64)) * 8380417#64).toNat =
      ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 := by
    rw [BitVec.toNat_mul, hshr]
    have hq : (8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [hq]; exact Nat.mod_eq_of_lt (by omega)
  have hr : (x - ((x * 2149582593#64) >>> ((54#64 : BitVec 64).toNat % 64)) * 8380417#64).toNat =
      x.toNat - ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 := by
    rw [BitVec.toNat_sub, htq]
    have hle : ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 ≤ x.toNat := by omega
    omega
  have hule : BitVec.ule 8380417#64 (x - ((x * 2149582593#64) >>> ((54#64 : BitVec 64).toNat % 64)) * 8380417#64) =
      decide (x.toNat - ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 ≥ 8380417) := by
    simp only [BitVec.ule, hr]; rfl
  rw [hule]
  by_cases hge : x.toNat - ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 ≥ 8380417
  · simp only [hge, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
    have h1q : (1#64 * 8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [h1q]
    have hbound : x.toNat - ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : x.toNat - ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 - 8380417 < 2 ^ 64)]
    omega
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
    have h0q : (0#64 * 8380417#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]
    have hbound : x.toNat - ((x.toNat * 2149582593) / 2 ^ 54) * 8380417 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hbound]
    omega

private theorem evalSW_ifNz_false (cond : Nat) (t : StoreWorldStmt) (e : SlotEnv) (w : World)
    (hz : e cond = 0#64) :
    evalStoreWorldStmt [] (.ifNz cond t .nop) e w = (e, w) := by
  simp only [evalStoreWorldStmt, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalSW_ifNz_true (cond : Nat) (t : StoreWorldStmt) (e : SlotEnv) (w : World)
    (h1 : e cond = 1#64) :
    evalStoreWorldStmt [] (.ifNz cond t .nop) e w = evalStoreWorldStmt [] t e w := by
  simp only [evalStoreWorldStmt, h1]; rfl

private theorem mlDsa87NttProg_body_eq :
    mlDsa87NttProg.body = .pair dsaPrefix1 (.pair dsaPrefix2 (.pair dsaPrefix3 dsaMainOps)) := rfl

private theorem mlDsa87NttProg_retSlot_eq :
    mlDsa87NttProg.retSlot = 32 := rfl

private theorem evalSW_pair_step {s1 s2 : StoreWorldStmt} {e e1 : SlotEnv} {w w1 : World}
    (h1 : evalStoreWorldStmt [] s1 e w = (e1, w1)) :
    evalStoreWorldStmt [] (.pair s1 s2) e w = evalStoreWorldStmt [] s2 e1 w1 := by
  rw [evalSW_pair_eq, h1]

private theorem evalSW_mainOps_skip_all (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64)
    (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) :
    evalStoreWorldStmt [] dsaMainOps e w = (e, w) := by
  have hLeft : evalStoreWorldStmt [] (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) e w = (e, w) := by
    unfold dsaIfTable dsaIfOp1 dsaIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 33 _ e w h33),
        evalSW_ifNz_false 34 _ e w h34]
  unfold dsaMainOps dsaIfOp3 dsaIfOp4 dsaIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 35 _ e w h35),
      evalSW_pair_step (evalSW_ifNz_false 36 _ e w h36),
      evalSW_ifNz_false 37 _ e w h37]

private theorem evalSW_mainOps_op4 (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64)
    (h35 : e 35 = 0#64) (h36 : e 36 = 1#64) (h37 : e 37 = 0#64) :
    evalStoreWorldStmt [] dsaMainOps e w = evalStoreWorldStmt [] dsaOp4Body e w := by
  have hLeft : evalStoreWorldStmt [] (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) e w = (e, w) := by
    unfold dsaIfTable dsaIfOp1 dsaIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 33 _ e w h33),
        evalSW_ifNz_false 34 _ e w h34]
  unfold dsaMainOps dsaIfOp3 dsaIfOp4 dsaIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 35 _ e w h35),
      evalSW_pair_eq, evalSW_ifNz_true 36 _ e w h36]
  have h37' : (evalStoreWorldStmt [] dsaOp4Body e w).1 37 = 0#64 :=
    (evalSW_preserves_unwritten [] 37 dsaOp4Body (by decide) e w).trans h37
  rw [evalSW_ifNz_false 37 _ _ _ h37']

private theorem evalSW_mainOps_op5 (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64)
    (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) (h37 : e 37 = 1#64) :
    evalStoreWorldStmt [] dsaMainOps e w = evalStoreWorldStmt [] dsaOp5Body e w := by
  have hLeft : evalStoreWorldStmt [] (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) e w = (e, w) := by
    unfold dsaIfTable dsaIfOp1 dsaIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 33 _ e w h33),
        evalSW_ifNz_false 34 _ e w h34]
  unfold dsaMainOps dsaIfOp3 dsaIfOp4 dsaIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 35 _ e w h35),
      evalSW_pair_step (evalSW_ifNz_false 36 _ e w h36),
      evalSW_ifNz_true 37 _ e w h37]

private def dsaPrefixAll : StoreWorldStmt :=
  .pair dsaPrefix1 (.pair dsaPrefix2 dsaPrefix3)

private theorem evalSW_mldsaProg_split (ctx io op arg : BitVec 64) (mem : Mem) :
    evalStoreWorldProg mlDsa87NttProg [] ctx io op arg mem =
      let p3 := evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io op arg) { mem := mem }
      let res := evalStoreWorldStmt [] dsaMainOps p3.1 p3.2
      (res.1 32, res.2.mem) := by
  unfold evalStoreWorldProg
  rw [mlDsa87NttProg_body_eq, mlDsa87NttProg_retSlot_eq]
  simp only [dsaPrefixAll, evalSW_pair_eq]

private theorem dsaPrefixAll_eval (ctx io op arg : BitVec 64) (mem : Mem) :
    let p3 := evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io op arg) { mem := mem }
    DsaInv ctx io p3.1 ∧
    p3.1 3 = arg ∧
    p3.1 32 = -44#64 ∧
    p3.1 33 = (if op == 1#64 then 1#64 else 0#64) ∧
    p3.1 34 = (if op == 2#64 then 1#64 else 0#64) ∧
    p3.1 35 = (if op == 3#64 then 1#64 else 0#64) ∧
    p3.1 36 = (if op == 4#64 then 1#64 else 0#64) ∧
    p3.1 37 = (if op == 5#64 then 1#64 else 0#64) ∧
    p3.1 38 = ((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64)) ∧
    p3.2 = { mem := mem } := by
  dsimp only [dsaPrefixAll]
  rw [evalSW_pair_eq, evalSW_pair_eq]
  have h1 :
      let p1 := evalStoreWorldStmt [] dsaPrefix1 (initSlotEnv ctx io op arg) { mem := mem }
      p1.1 0 = ctx ∧ p1.1 1 = io ∧ p1.1 2 = op ∧ p1.1 3 = arg ∧
      p1.1 4 = 0#64 ∧ p1.1 5 = 1#64 ∧ p1.1 6 = 2#64 ∧ p1.1 7 = 3#64 ∧
      p1.1 8 = 4#64 ∧ p1.1 9 = 5#64 ∧ p1.1 10 = 6#64 ∧ p1.1 11 = 7#64 ∧
      p1.1 12 = 8#64 ∧ p1.1 13 = 32#64 ∧ p1.1 14 = 54#64 ∧ p1.1 15 = 128#64 ∧
      p1.1 16 = 255#64 ∧ p1.1 17 = 256#64 ∧ p1.1 18 = 1024#64 ∧ p1.1 19 = 2048#64 ∧
      p1.1 20 = 0xffffffff#64 ∧ p1.1 21 = 1023#64 ∧ p1.1 22 = 8380417#64 ∧ p1.1 23 = 4236238847#64 ∧
      p1.2 = { mem := mem } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize hp1 : evalStoreWorldStmt [] dsaPrefix1 (initSlotEnv ctx io op arg) { mem := mem } = p1
  rw [hp1] at h1
  rcases p1 with ⟨e1, w1⟩
  dsimp only at h1
  rcases h1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                  h16, h17, h18, h19, h20, h21, h22, h23, hw1⟩
  have h2s :
      let p2 := evalStoreWorldStmt [] dsaPrefix2 e1 w1
      DsaInv ctx io p2.1 ∧
      p2.1 2 = op ∧ p2.1 3 = arg ∧ p2.1 32 = -44#64 ∧
      p2.1 33 = (if op == 1#64 then 1#64 else 0#64) ∧
      p2.1 34 = (if op == 2#64 then 1#64 else 0#64) ∧
      p2.2 = { mem := mem } := by
    simp only [dsaPrefix2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h0, h1, h2, h3, h5, h6, h18, h19, hw1]
    refine ⟨?_, trivial, trivial, rfl, trivial, trivial, trivial⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h0, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
  generalize hp2 : evalStoreWorldStmt [] dsaPrefix2 e1 w1 = p2
  rw [hp2] at h2s
  rcases p2 with ⟨e2, w2⟩
  dsimp only at h2s
  rcases h2s with ⟨hinv2, h2_2, h3_2, h32_2, h33_2, h34_2, hw2⟩
  refine ⟨dsaInv_preserved dsaPrefix3 (by decide) e2 w2 hinv2,
          (evalSW_preserves_unwritten [] 3 dsaPrefix3 (by decide) e2 w2).trans h3_2,
          (evalSW_preserves_unwritten [] 32 dsaPrefix3 (by decide) e2 w2).trans h32_2,
          (evalSW_preserves_unwritten [] 33 dsaPrefix3 (by decide) e2 w2).trans h33_2,
          (evalSW_preserves_unwritten [] 34 dsaPrefix3 (by decide) e2 w2).trans h34_2,
          ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dsaPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s7]
  · simp only [dsaPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s8]
  · simp only [dsaPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2_2, hinv2.s9]
  · simp only [dsaPrefix3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h33_2, h34_2]
  · simp only [dsaPrefix3, evalStoreWorldStmt, hw2]

private theorem mlDsa87NttProg_op4_exact (ctx io arg : BitVec 64) (mem : Mem)
    (harg : arg.toNat < 8380417 * (2 ^ 32)) :
    evalStoreWorldProg mlDsa87NttProg [] ctx io 4#64 arg mem =
      (BitVec.ofNat 64 (montReduce arg.toNat), mem) := by
  rw [evalSW_mldsaProg_split]
  have hp := dsaPrefixAll_eval ctx io 4#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io 4#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, h3, _, h33, h34, h35, h36, h37, h38, hmem3⟩
  dsimp only at hinv3 h3 h33 h34 h35 h36 h37 h38 hmem3 ⊢
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 1#64 := h36.trans (by decide)
  have h37' : e3 37 = 0#64 := h37.trans (by decide)
  have h38' : e3 38 = 0#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op4 e3 w3 h38' h33' h34' h35' h36' h37']
  have hres4 : (evalStoreWorldStmt [] dsaOp4Body e3 w3).1 32 = bvMontReduce arg ∧
      (evalStoreWorldStmt [] dsaOp4Body e3 w3).2.mem = mem := by
    simp only [dsaOp4Body, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h3, hinv3.s13, hinv3.s20, hinv3.s22, hinv3.s23, hmem3]
    exact ⟨rfl, trivial⟩
  rw [hres4.1, hres4.2, bvMontReduce_eq arg harg]

private theorem mlDsa87NttProg_op5_exact (ctx io arg : BitVec 64) (mem : Mem)
    (harg : arg.toNat < 2 ^ 32) :
    evalStoreWorldProg mlDsa87NttProg [] ctx io 5#64 arg mem =
      (BitVec.ofNat 64 (barrettReduce arg.toNat), mem) := by
  rw [evalSW_mldsaProg_split]
  have hp := dsaPrefixAll_eval ctx io 5#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io 5#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, h3, _, h33, h34, h35, h36, h37, h38, hmem3⟩
  dsimp only at hinv3 h3 h33 h34 h35 h36 h37 h38 hmem3 ⊢
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h37' : e3 37 = 1#64 := h37.trans (by decide)
  have h38' : e3 38 = 0#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op5 e3 w3 h38' h33' h34' h35' h36' h37']
  have hres5 : (evalStoreWorldStmt [] dsaOp5Body e3 w3).1 32 = bvBarrettReduce arg ∧
      (evalStoreWorldStmt [] dsaOp5Body e3 w3).2.mem = mem := by
    simp only [dsaOp5Body, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h3, hinv3.s14, hinv3.s22, hinv3.s28, hmem3]
    exact ⟨rfl, trivial⟩
  rw [hres5.1, hres5.2, bvBarrettReduce_eq arg harg]

private theorem mlDsa87NttProg_unknown_op_exact (ctx io op arg : BitVec 64) (mem : Mem)
    (hne1 : op ≠ 1#64) (hne2 : op ≠ 2#64) (hne3 : op ≠ 3#64)
    (hne4 : op ≠ 4#64) (hne5 : op ≠ 5#64) :
    evalStoreWorldProg mlDsa87NttProg [] ctx io op arg mem = (-44#64, mem) := by
  have hb1 : (op == 1#64) = false := beq_false_of_ne hne1
  have hb2 : (op == 2#64) = false := beq_false_of_ne hne2
  have hb3 : (op == 3#64) = false := beq_false_of_ne hne3
  have hb4 : (op == 4#64) = false := beq_false_of_ne hne4
  have hb5 : (op == 5#64) = false := beq_false_of_ne hne5
  rw [evalSW_mldsaProg_split]
  have hp := dsaPrefixAll_eval ctx io op arg mem
  generalize hp3 : evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io op arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨_, _, h32, h33, h34, h35, h36, h37, h38, hmem3⟩
  dsimp only at h32 h33 h34 h35 h36 h37 h38 hmem3 ⊢
  have h33' : e3 33 = 0#64 := by rw [h33, hb1]; rfl
  have h34' : e3 34 = 0#64 := by rw [h34, hb2]; rfl
  have h35' : e3 35 = 0#64 := by rw [h35, hb3]; rfl
  have h36' : e3 36 = 0#64 := by rw [h36, hb4]; rfl
  have h37' : e3 37 = 0#64 := by rw [h37, hb5]; rfl
  have h38' : e3 38 = 0#64 := by rw [h38, hb1, hb2]; rfl
  rw [evalSW_mainOps_skip_all e3 w3 h38' h33' h34' h35' h36' h37']
  dsimp only
  rw [h32, hmem3]

/-- **Theorem (`mlDsa87Ntt_x86_bytes_montReduce_eq`)**:
End-to-end machine-byte equivalence for `op = 4` (Montgomery reduction mod `q = 8380417`,
`R = 2^32`) directly on the verbatim 6,390-byte x86-64 binary `mlDsa87NttChunks.flatten`:
for ALL `0 ≤ init.rcx.toNat < 8380417 * 2^32`, returns exact `NobleMlDsa87Sem.montReduce`
(`< 8380417`, congruent `(res * 2^32) % 8380417 = arg % 8380417`) with ZERO memory mutation! -/
theorem mlDsa87Ntt_x86_bytes_montReduce_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (harg : init.rcx.toNat < 8380417 * (2 ^ 32))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = BitVec.ofNat 64 (montReduce init.rcx.toNat) ∧
        post.rax.toNat < 8380417 ∧
        (post.rax.toNat * (2 ^ 32)) % 8380417 = init.rcx.toNat % 8380417 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  intro havoc
  have hsound := mlDsa87Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, mlDsa87NttProg_op4_exact init.rdi init.rsi init.rcx init.mem0 harg] at hrax hmemEq
  have hlt : montReduce init.rcx.toNat < 8380417 := montReduce_lt_q init.rcx.toNat harg
  have hmod : (montReduce init.rcx.toNat * (2 ^ 32)) % 8380417 = init.rcx.toNat % 8380417 :=
    montReduce_mod_eq init.rcx.toNat harg
  have hraxNat : post.rax.toNat = montReduce init.rcx.toNat := by
    rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, ?_, ?_, hmemEq, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hraxNat]; exact hlt
  · rw [hraxNat]; exact hmod

/-- **Theorem (`mlDsa87Ntt_x86_bytes_barrettReduce_eq`)**:
End-to-end machine-byte equivalence for `op = 5` (Barrett reduction mod `q = 8380417`)
directly on the verbatim 6,390-byte x86-64 binary `mlDsa87NttChunks.flatten`:
for ALL `0 ≤ init.rcx.toNat < 2^32`, returns exact `NobleMlDsa87Sem.barrettReduce`
(`= init.rcx.toNat % 8380417`, `< 8380417`) with ZERO memory mutation! -/
theorem mlDsa87Ntt_x86_bytes_barrettReduce_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 5#64)
    (harg : init.rcx.toNat < 2 ^ 32)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = BitVec.ofNat 64 (barrettReduce init.rcx.toNat) ∧
        post.rax.toNat < 8380417 ∧
        post.rax.toNat = init.rcx.toNat % 8380417 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  intro havoc
  have hsound := mlDsa87Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, mlDsa87NttProg_op5_exact init.rdi init.rsi init.rcx init.mem0 harg] at hrax hmemEq
  have hlt : barrettReduce init.rcx.toNat < 8380417 := barrettReduce_lt_q init.rcx.toNat harg
  have hmod : barrettReduce init.rcx.toNat = init.rcx.toNat % 8380417 :=
    barrettReduce_mod_eq init.rcx.toNat harg
  have hraxNat : post.rax.toNat = barrettReduce init.rcx.toNat := by
    rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, ?_, ?_, hmemEq, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hraxNat]; exact hlt
  · rw [hraxNat]; exact hmod

/-- **Theorem (`mlDsa87Ntt_x86_bytes_unknown_op_fail_closed`)**:
End-to-end fail-closed machine-byte equivalence for ALL unknown ops `op ∉ {1, 2, 3, 4, 5}`
directly on the verbatim 6,390-byte x86-64 binary `mlDsa87NttChunks.flatten`:
returns `-44#64` with ZERO memory mutation (`post.mem = init.mem0`)! -/
theorem mlDsa87Ntt_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hne1 : init.rdx ≠ 1#64) (hne2 : init.rdx ≠ 2#64) (hne3 : init.rdx ≠ 3#64)
    (hne4 : init.rdx ≠ 4#64) (hne5 : init.rdx ≠ 5#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = -44#64 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  intro havoc
  have hsound := mlDsa87Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [mlDsa87NttProg_unknown_op_exact init.rdi init.rsi init.rdx init.rcx init.mem0
        hne1 hne2 hne3 hne4 hne5] at hrax hmemEq
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemEq, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-! ============================================================================
    SECTION 6: `PolyTree 8`, `u32` Memory Bridge, `bitRev8`, Montgomery `BitVec 64`
               Algebra & Pure FIPS 204 NTT / INTT / MultiplyNTT Specification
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

/-- Read the `idx`-th little-endian `u32` coefficient from `m` starting at `base`. -/
def readU32Nat (m : Mem) (base : BitVec 64) (idx : Nat) : Nat :=
  (readU32 m (base + BitVec.ofNat 64 (4 * idx))).toNat

/-- Read a 256-coefficient polynomial (`1,024 B` of little-endian `u32`s) from `m` at `base`. -/
def polyOfMem (m : Mem) (base : BitVec 64) : PolyTree 8 :=
  PolyTree.ofFn (readU32Nat m base) 0 8

/-- Read a 256-entry Montgomery zeta table (`1,024 B` of little-endian `u32`s) from `m` at `base`. -/
def zetaMontOfMem (m : Mem) (base : BitVec 64) : PolyTree 8 :=
  PolyTree.ofFn (readU32Nat m base) 0 8

private theorem polyOfMem_get (m : Mem) (base : BitVec 64) (i : Nat) (hi : i < 256) :
    (polyOfMem m base).get i = readU32Nat m base i := by
  unfold polyOfMem
  rw [PolyTree.get_ofFn (readU32Nat m base) 8 0 i hi, Nat.zero_add]

private theorem zetaMontOfMem_get (m : Mem) (base : BitVec 64) (i : Nat) (hi : i < 256) :
    (zetaMontOfMem m base).get i = readU32Nat m base i := by
  unfold zetaMontOfMem
  rw [PolyTree.get_ofFn (readU32Nat m base) 8 0 i hi, Nat.zero_add]

/-- Canonical ML-DSA-87 polynomial invariant: every coefficient is strictly `< q = 8380417`. -/
def PolyCanonical (p : PolyTree 8) : Prop :=
  ∀ i : Nat, i < 256 → p.get i < q

/-- Exact 8-bit reversal `BitRev8(k)` for FIPS 204 NTT/INTT zeta table indexing
(pure arithmetic `% 2` / `/ 2` for `O(1)` kernel reduction depth without `Nat.bitwise`). -/
def bitRev8 (k : Nat) : Nat :=
  (k % 2) * 128 + ((k / 2) % 2) * 64 + ((k / 4) % 2) * 32 +
  ((k / 8) % 2) * 16 + ((k / 16) % 2) * 8 + ((k / 32) % 2) * 4 +
  ((k / 64) % 2) * 2 + ((k / 128) % 2)

/-- Official FIPS 204 Appendix B bit-reversed root `ζ^{BitRev8(k)} mod 8380417`. -/
def fips204Zeta (k : Nat) : Nat :=
  powModQ zeta (bitRev8 k)

/-- Montgomery-domain FIPS 204 bit-reversed root `(ζ^{BitRev8(k)} * 2^32) mod 8380417`. -/
def fips204ZetaMont (k : Nat) : Nat :=
  (fips204Zeta k * (2 ^ 32)) % q

/-- Pure 256-entry FIPS 204 Appendix B BitRev8 zeta table as a `PolyTree 8`. -/
def fips204ZetaTree : PolyTree 8 :=
  PolyTree.ofFn fips204Zeta 0 8

/-- Pure 256-entry Montgomery-domain FIPS 204 BitRev8 zeta table as a `PolyTree 8`. -/
def fips204ZetaMontTree : PolyTree 8 :=
  PolyTree.ofFn fips204ZetaMont 0 8

/-- Pure FIPS 204 Algorithm 41 Forward NTT (`Z_8380417[X]/(X^256 + 1)`, 8 stages). -/
def fips204NttFwdInner (z len start : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | jOff, k + 1 =>
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttFwdButterfly (p.get j) (p.get jl) z
    fips204NttFwdInner z len start ((p.set j fj').set jl fjl') (jOff + 1) k

def fips204NttFwdBlks (len zi : Nat) (p : PolyTree 8) : Nat → Nat → Nat × PolyTree 8
  | _, 0 => (zi, p)
  | blk, k + 1 =>
    let start := blk * (2 * len)
    let z := fips204Zeta zi
    let p' := fips204NttFwdInner z len start p 0 len
    fips204NttFwdBlks len (zi + 1) p' (blk + 1) k

def fips204NttFwdStages (zi len : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | stg, k + 1 =>
    let nBlks := 2 ^ stg
    let (zi', p') := fips204NttFwdBlks len zi p 0 nBlks
    fips204NttFwdStages zi' (len / 2) p' (stg + 1) k

def fips204NttFwd (p : PolyTree 8) : PolyTree 8 :=
  fips204NttFwdStages 1 128 p 0 8

/-- Pure FIPS 204 Algorithm 42 Inverse NTT (`Z_8380417[X]/(X^256 + 1)`, 8 stages + `256^{-1}` scaling). -/
def fips204NttInvInner (z len start : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | jOff, k + 1 =>
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttInvButterfly (p.get j) (p.get jl) z
    fips204NttInvInner z len start ((p.set j fj').set jl fjl') (jOff + 1) k

def fips204NttInvBlks (len zi : Nat) (p : PolyTree 8) : Nat → Nat → Nat × PolyTree 8
  | _, 0 => (zi, p)
  | blk, k + 1 =>
    let start := blk * (2 * len)
    let z := fips204Zeta zi
    let p' := fips204NttInvInner z len start p 0 len
    fips204NttInvBlks len (zi - 1) p' (blk + 1) k

def fips204NttInvStages (zi len : Nat) (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | stg, k + 1 =>
    let nBlks := 2 ^ (7 - stg)
    let (zi', p') := fips204NttInvBlks len zi p 0 nBlks
    fips204NttInvStages zi' (2 * len) p' (stg + 1) k

def fips204NttInvScale (p : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => p
  | i, k + 1 =>
    fips204NttInvScale (p.set i ((p.get i * inv256) % q)) (i + 1) k

def fips204NttInv (p : PolyTree 8) : PolyTree 8 :=
  fips204NttInvScale (fips204NttInvStages 255 1 p 0 8) 0 256

/-- Pure FIPS 204 Algorithm 45 Pointwise `MultiplyNTT` (`out[i] = (f[i] * g[i]) mod 8380417`). -/
def fips204MultiplyNTTsAux (f g out : PolyTree 8) : Nat → Nat → PolyTree 8
  | _, 0 => out
  | i, k + 1 =>
    fips204MultiplyNTTsAux f g (out.set i ((f.get i * g.get i) % q)) (i + 1) k

def fips204MultiplyNTTs (f g : PolyTree 8) : PolyTree 8 :=
  fips204MultiplyNTTsAux f g (PolyTree.ofFn (fun _ => 0) 0 8) 0 256

/-- Balanced depth-`n` binary modular sum `(∑_{i = base}^{base + 2^n - 1} f i) mod 8380417`
(logarithmic depth `n = 8` for 256 terms, ensuring zero stack overflow in `nanoda_bin`). -/
def sumModQTree (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => f base % q
  | n + 1 => (sumModQTree f base n + sumModQTree f (base + 2 ^ n) n) % q

/-- Single term of schoolbook negacyclic polynomial multiplication in `Z_8380417[X]/(X^256 + 1)`:
`+ f[i]·g[k-i]` when `i ≤ k`, and `- f[i]·g[256+k-i] ≡ (q - (f[i]·g[256+k-i]) % q) % q` when `i > k`. -/
def negacyclicTerm (f g : PolyTree 8) (k i : Nat) : Nat :=
  if i ≤ k then
    (f.get i * g.get (k - i)) % q
  else
    (q - (f.get i * g.get (256 + k - i)) % q) % q

/-- Direct schoolbook negacyclic polynomial multiplication in `Z_8380417[X]/(X^256 + 1)`:
`(f * g)[k] = (∑_{i ≤ k} f[i]·g[k-i] - ∑_{i > k} f[i]·g[256+k-i]) mod 8380417`. -/
def fips204NegacyclicMul (f g : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun k => sumModQTree (negacyclicTerm f g k) 0 8) 0 8

/-! ### `BitVec 64` Offset, `u32` Memory, `bitRev8`, `powModQ` & Montgomery Mod-`q` Lemmas -/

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
    have := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 1) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at this; exact this
  have h2 : addr ≠ addr + 2#64 := by
    have := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 2) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at this; exact this
  have h3 : addr ≠ addr + 3#64 := by
    have := bv64_add_ne_of_lt (base := addr) (i := 0) (j := 3) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at this; exact this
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

private theorem getLsbD_zext32_shl (b : BitVec 8) (sh : Nat) (hsh : sh < 32) (bit : Nat) (hbit : bit < 32) :
    (BitVec.zeroExtend 32 b <<< (BitVec.ofNat 32 sh)).getLsbD bit =
      if sh ≤ bit then (bit - sh < 8) && b.getLsbD (bit - sh) else false := by
  simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
  by_cases h : sh ≤ bit
  · have h1 : decide (bit < sh) = false := decide_eq_false (by omega)
    by_cases h8 : bit - sh < 8
    · simp [h, hbit, h1, h8]
    · have hlt : b.toNat < 2 ^ (bit - sh) :=
        Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have htb : b.getLsbD (bit - sh) = false := by
        simp only [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]
      simp [h, hbit, h1, h8, htb]
  · have h1 : bit < sh := by omega
    simp [h, decide_eq_true h1]

private theorem readU32_writeU32_same (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    readU32 (writeU32 m addr v) addr = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simp only [readU32, writeU32_byte0, writeU32_byte1, writeU32_byte2, writeU32_byte3,
    UInt8.toBitVec_ofBitVec, BitVec.getLsbD_or]
  rw [getLsbD_zext32_shl _ 8 (by decide) bit hbit,
      getLsbD_zext32_shl _ 16 (by decide) bit hbit,
      getLsbD_zext32_shl _ 24 (by decide) bit hbit]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h8 : bit < 8
  · simp [h8, hbit, show ¬(8 ≤ bit) by omega, show ¬(16 ≤ bit) by omega, show ¬(24 ≤ bit) by omega]
  · by_cases h16 : bit < 16
    · simp [h8, show 8 ≤ bit by omega, show bit - 8 < 8 by omega,
            show ¬(16 ≤ bit) by omega, show ¬(24 ≤ bit) by omega, show 8 + (bit - 8) = bit by omega]
    · by_cases h24 : bit < 24
      · simp [h8, show 8 ≤ bit by omega, show ¬(bit - 8 < 8) by omega,
              show 16 ≤ bit by omega, show bit - 16 < 8 by omega,
              show ¬(24 ≤ bit) by omega, show 16 + (bit - 16) = bit by omega]
      · simp [h8, show 8 ≤ bit by omega, show ¬(bit - 8 < 8) by omega,
              show 16 ≤ bit by omega, show ¬(bit - 16 < 8) by omega,
              show 24 ≤ bit by omega, show bit - 24 < 8 by omega, show 24 + (bit - 24) = bit by omega]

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

private theorem readU32Nat_writeU32_same (m : Mem) (base : BitVec 64) (idx : Nat) (v : BitVec 32) :
    readU32Nat (writeU32 m (base + BitVec.ofNat 64 (4 * idx)) v) base idx = v.toNat := by
  unfold readU32Nat
  rw [readU32_writeU32_same]

private theorem readU32Nat_writeU32_other (m : Mem) (base : BitVec 64)
    {i j : Nat} (hi : i < 512) (hj : j < 512) (hne : i ≠ j) (v : BitVec 32) :
    readU32Nat (writeU32 m (base + BitVec.ofNat 64 (4 * j)) v) base i = readU32Nat m base i := by
  unfold readU32Nat
  rw [readU32_writeU32_disjoint]
  intro a b ha hb
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)

private theorem extract32_ofNat_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)).toNat = n := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem zext64_u32_toNat (v : BitVec 32) :
    (BitVec.zeroExtend 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := v.isLt; omega)

private theorem readU32_zext64_eq (m : Mem) (base : BitVec 64) (idx : Nat) :
    BitVec.zeroExtend 64 (readU32 m (base + BitVec.ofNat 64 (4 * idx))) =
      BitVec.ofNat 64 (readU32Nat m base idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [zext64_u32_toNat, BitVec.toNat_ofNat]
  unfold readU32Nat
  exact (Nat.mod_eq_of_lt (by have := (readU32 m (base + BitVec.ofNat 64 (4 * idx))).isLt; omega)).symm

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

private theorem bv64_shl2_and1023 (idx : Nat) (hidx : idx < 256) :
    (BitVec.ofNat 64 idx <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 =
      BitVec.ofNat 64 (4 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  have h1023 : (1023#64 : BitVec 64).toNat = 2 ^ 10 - 1 := rfl
  rw [h2, h1023, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx * 2 ^ 2 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : idx * 2 ^ 2 < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64)]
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

private theorem bitRev8_lt (k : Nat) : bitRev8 k < 256 := by
  unfold bitRev8; omega

private theorem bvAddModQ_eq (a b : Nat) (ha : a < q) (hb : b < q) :
    let s := BitVec.ofNat 64 a + BitVec.ofNat 64 b
    let ge : BitVec 64 := if BitVec.ule 8380417#64 s then 1#64 else 0#64
    s - ge * 8380417#64 = BitVec.ofNat 64 ((a + b) % q) := by
  dsimp only
  unfold q at *
  have hs : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64)]
  have hule : BitVec.ule 8380417#64 (BitVec.ofNat 64 a + BitVec.ofNat 64 b) = decide (8380417 ≤ a + b) := by
    simp only [BitVec.ule, hs]; rfl
  rw [hule]
  by_cases hge : 8380417 ≤ a + b
  · simp only [decide_eq_true hge, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    have h1q : (1#64 * 8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [h1q]; omega
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    have h0q : (0#64 * 8380417#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]; omega

private theorem bvSubModQ_eq (a b : Nat) (ha : a < q) (hb : b < q) :
    let d := (BitVec.ofNat 64 a + 8380417#64) - BitVec.ofNat 64 b
    let ge : BitVec 64 := if BitVec.ule 8380417#64 d then 1#64 else 0#64
    d - ge * 8380417#64 = BitVec.ofNat 64 ((a + q - b) % q) := by
  dsimp only
  unfold q at *
  have hd : ((BitVec.ofNat 64 a + 8380417#64) - BitVec.ofNat 64 b).toNat = a + 8380417 - b := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hq : (8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [hq, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + 8380417 < 2 ^ 64)]
    omega
  have hule : BitVec.ule 8380417#64 ((BitVec.ofNat 64 a + 8380417#64) - BitVec.ofNat 64 b) =
      decide (8380417 ≤ a + 8380417 - b) := by
    simp only [BitVec.ule, hd]; rfl
  rw [hule]
  by_cases hge : 8380417 ≤ a + 8380417 - b
  · simp only [decide_eq_true hge, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hd, BitVec.toNat_ofNat]
    have h1q : (1#64 * 8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [h1q]; omega
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hd, BitVec.toNat_ofNat]
    have h0q : (0#64 * 8380417#64 : BitVec 64).toNat = 0 := rfl
    rw [h0q]; omega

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

private theorem bv64_ofNat_sub (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

/-- Universal Montgomery multiplication cancellation mod `q = 8380417`:
`montReduce (((a * 2^32) % q) * b) = (a * b) % q` for ALL `a : Nat` and `b < q`! -/
private theorem montReduce_mul_mont (a b : Nat) (hb : b < q) :
    montReduce (((a * (2 ^ 32)) % q) * b) = (a * b) % q := by
  have hlt1 : (a * (2 ^ 32)) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hprodLt : ((a * (2 ^ 32)) % q) * b < q * (2 ^ 32) := by
    have h1 := Nat.mul_lt_mul'' hlt1 hb
    have h2 : q * q ≤ q * (2 ^ 32) := Nat.mul_le_mul_left q (by unfold q; decide)
    exact Nat.lt_of_lt_of_le h1 h2
  have hrLt : montReduce (((a * (2 ^ 32)) % q) * b) < q := montReduce_lt_q _ hprodLt
  have hmod : (montReduce (((a * (2 ^ 32)) % q) * b) * (2 ^ 32)) % q = (((a * (2 ^ 32)) % q) * b) % q :=
    montReduce_mod_eq _ hprodLt
  have hrhs : (((a * (2 ^ 32)) % q) * b) % q = (((a * b) % q) * (2 ^ 32)) % q := by
    rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_right_comm]
  rw [hrhs] at hmod
  have hinv : ((2 ^ 32) * 8265825) % q = 1 := by unfold q; decide
  have hstep := congrArg (fun x => (x * 8265825) % q) hmod
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_assoc] at hstep
  rw [Nat.mul_mod _ ((2 ^ 32) * 8265825), Nat.mul_mod ((a * b) % q) ((2 ^ 32) * 8265825),
      hinv, Nat.mul_one, Nat.mul_one, Nat.mod_mod, Nat.mod_mod,
      Nat.mod_eq_of_lt hrLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (by unfold q; decide))] at hstep
  exact hstep

private theorem bvMontReduce_ofNat_eq (x : Nat) (hx : x < 8380417 * (2 ^ 32)) :
    bvMontReduce (BitVec.ofNat 64 x) = BitVec.ofNat 64 (montReduce x) := by
  have hto : (BitVec.ofNat 64 x).toNat = x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [bvMontReduce_eq (BitVec.ofNat 64 x) (by rw [hto]; exact hx), hto]

private theorem bvMontMul_eq (a b : Nat) (hb : b < q) :
    bvMontReduce (BitVec.ofNat 64 ((a * (2 ^ 32)) % q) * BitVec.ofNat 64 b) =
      BitVec.ofNat 64 ((a * b) % q) := by
  have haR : (a * (2 ^ 32)) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hprodLt : ((a * (2 ^ 32)) % q) * b < 8380417 * (2 ^ 32) := by
    have h1 := Nat.mul_lt_mul'' haR hb
    unfold q at h1
    exact Nat.lt_of_lt_of_le h1 (by decide)
  have hmul : BitVec.ofNat 64 ((a * (2 ^ 32)) % q) * BitVec.ofNat 64 b =
      BitVec.ofNat 64 (((a * (2 ^ 32)) % q) * b) :=
    bv64_ofNat_mul _ b (by omega) (by unfold q at haR ⊢; omega) (by unfold q at hb; omega)
  rw [hmul, bvMontReduce_ofNat_eq _ hprodLt, montReduce_mul_mont a b hb]

private theorem bvMontMul_comm_eq (a b : Nat) (ha : a < q) :
    bvMontReduce (BitVec.ofNat 64 a * BitVec.ofNat 64 ((b * (2 ^ 32)) % q)) =
      BitVec.ofNat 64 ((a * b) % q) := by
  rw [BitVec.mul_comm, bvMontMul_eq b a ha, Nat.mul_comm]

private theorem bvBitRev8_eq (k : Nat) (hk : k < 256) :
    let kv := BitVec.ofNat 64 k
    let s0 := (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64)
    let s1 := ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64)
    let s2 := ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64)
    let s3 := ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64)
    let s4 := ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64)
    let s5 := ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64)
    let s6 := ((kv >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64)
    let b7 := (kv >>> ((7#64 : BitVec 64).toNat % 64)) &&& 1#64
    ((s0 ||| s1) ||| (s2 ||| s3)) ||| ((s4 ||| s5) ||| (s6 ||| b7)) = BitVec.ofNat 64 (bitRev8 k) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hbit : ∀ (sh sc : Nat), sh < 8 → sc < 8 →
      (((BitVec.ofNat 64 k >>> sh) &&& 1#64) <<< sc).toNat = ((k >>> sh) &&& 1) <<< sc := by
    intro sh sc hsh hsc
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    have hband : (k >>> sh) &&& 1 < 2 := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hpow : 2 ^ sc ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmulLe : ((k >>> sh) &&& 1) * 2 ^ sc ≤ 1 * 128 := Nat.mul_le_mul (by omega) hpow
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  have hb0 : ((BitVec.ofNat 64 k &&& 1#64) <<< 7).toNat = (k &&& 1) <<< 7 := by
    simpa using hbit 0 7 (by decide) (by decide)
  have hb7 : ((BitVec.ofNat 64 k >>> 7) &&& 1#64).toNat = (k >>> 7) &&& 1 := by
    simpa using hbit 7 0 (by decide) (by decide)
  have hmod : (BitVec.ofNat 64 (bitRev8 k)).toNat = bitRev8 k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := bitRev8_lt k; omega)
  rw [hmod]
  change ((((BitVec.ofNat 64 k &&& 1#64) <<< 7 ||| ((BitVec.ofNat 64 k >>> 1) &&& 1#64) <<< 6) |||
    (((BitVec.ofNat 64 k >>> 2) &&& 1#64) <<< 5 ||| ((BitVec.ofNat 64 k >>> 3) &&& 1#64) <<< 4)) |||
    ((((BitVec.ofNat 64 k >>> 4) &&& 1#64) <<< 3 ||| ((BitVec.ofNat 64 k >>> 5) &&& 1#64) <<< 2) |||
    (((BitVec.ofNat 64 k >>> 6) &&& 1#64) <<< 1 ||| ((BitVec.ofNat 64 k >>> 7) &&& 1#64)))).toNat = bitRev8 k
  simp only [BitVec.toNat_or, hb0, hb7,
    hbit 1 6 (by decide) (by decide),
    hbit 2 5 (by decide) (by decide),
    hbit 3 4 (by decide) (by decide),
    hbit 4 3 (by decide) (by decide),
    hbit 5 2 (by decide) (by decide),
    hbit 6 1 (by decide) (by decide)]
  unfold bitRev8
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
  have hb7' : ((k >>> 7) &&& 1) = (k / 128) % 2 := hbit_eq k 7
  rw [hb0', hb1', hb2', hb3', hb4', hb5', hb6', hb7']
  simp only [Nat.or_assoc]
  rw [hor_add _ _ 1 (by omega) (by omega),
      hor_add _ _ 2 (by omega) (by omega),
      hor_add _ _ 3 (by omega) (by omega),
      hor_add _ _ 4 (by omega) (by omega),
      hor_add _ _ 5 (by omega) (by omega),
      hor_add _ _ 6 (by omega) (by omega),
      hor_add _ _ 7 (by omega) (by omega)]
  omega

/-! ============================================================================
    SECTION 7: Universal Algebraic Equivalence of Table Generation (BitRev8
               Montgomery Zeta), `op = 3` (`MultiplyNTT`, Alg 45), `op = 1`
               (`Forward NTT`, Alg 41), & `op = 2` (`Inverse NTT`, Alg 42)
               Directly on the 6,390-Byte x86-64 Binary
    ============================================================================ -/

private theorem powZetaMont_step (m : Nat) :
    ((powModQ zeta m * ((zeta * (2 ^ 32)) % q)) % q) = (powModQ zeta (m + 1) * (2 ^ 32)) % q := by
  rw [show powModQ zeta (m + 1) = (powModQ zeta m * zeta) % q from rfl]
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

private theorem dsaPowLoop_step (ctx io : BitVec 64) (m : Nat) (hm : m < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h40 : e 40 = BitVec.ofNat 64 m)
    (h39 : e 39 = BitVec.ofNat 64 ((powModQ zeta m * (2 ^ 32)) % q)) :
    let res := evalStoreWorldStmt [] dsaPowLoopBody e w
    DsaInv ctx io res.1 ∧
    res.1 39 = BitVec.ofNat 64 ((powModQ zeta (m + 1) * (2 ^ 32)) % q) ∧
    res.2.mem = writeU32 w.mem (ctx + BitVec.ofNat 64 (4 * m))
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 ((powModQ zeta m * (2 ^ 32)) % q))) := by
  have hinv' := dsaInv_preserved dsaPowLoopBody (by decide) e w hinv
  have hzetaRLt : (zeta * (2 ^ 32)) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hzetaRVal : (2091667#64 : BitVec 64) = BitVec.ofNat 64 ((zeta * (2 ^ 32)) % q) := by
    unfold zeta q; decide
  refine ⟨hinv', ?_, ?_⟩
  · simp only [dsaPowLoopBody, dsaPowStore, dsaPowMontA, dsaPowMontB, evalStoreWorldStmt,
      evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s13, hinv.s20, hinv.s22, hinv.s23, hinv.s26, h39, hzetaRVal]
    change bvMontReduce (BitVec.ofNat 64 ((powModQ zeta m * (2 ^ 32)) % q) *
                         BitVec.ofNat 64 ((zeta * (2 ^ 32)) % q)) = _
    rw [bvMontMul_eq (powModQ zeta m) ((zeta * (2 ^ 32)) % q) hzetaRLt, powZetaMont_step m]
  · simp only [dsaPowLoopBody, dsaPowStore, dsaPowMontA, dsaPowMontB, evalStoreWorldStmt,
      evalScalarBinOp, writeStoreWidth, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s0, hinv.s6, hinv.s21, h40, h39, bv64_shl2_and1023 m hm]

private theorem dsaPowLoop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 40 = BitVec.ofNat 64 base →
      e 39 = BitVec.ofNat 64 ((powModQ zeta base * (2 ^ 32)) % q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaPowLoopBody e0 w0
        (updateSlot e1 40 (i + 1#64), w1)) base k e w
      DsaInv ctx io res.1 ∧
      (∀ idx : Nat, base ≤ idx → idx < base + k →
        readU32Nat res.2.mem ctx idx = (powModQ zeta idx * (2 ^ 32)) % q) ∧
      (∀ addr : BitVec 64,
        (∀ idx : Nat, base ≤ idx → idx < base + k → ∀ j : Nat, j < 4 →
          addr ≠ ctx + BitVec.ofNat 64 (4 * idx + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hlim e w hinv h40 h39
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaPowLoopBody e w)
    rw [evalSWForIter_succ_body dsaPowLoopBody 40 base k e w e1 w1 hstepEq]
    have hstep := dsaPowLoop_step ctx io base (by omega) e w hinv h40 h39
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h39_1, hmem1⟩
    have hnext40 : updateSlot e1 40 (BitVec.ofNat 64 base + 1#64) 40 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnext39 : updateSlot e1 40 (BitVec.ofNat 64 base + 1#64) 39 =
        BitVec.ofNat 64 ((powModQ zeta (base + 1) * (2 ^ 32)) % q) := by
      rw [updateSlot_ne (by decide)]; exact h39_1
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 40 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide)) hnext40 hnext39
    rcases hrec with ⟨hinv2, hvals2, hout2⟩
    refine ⟨hinv2, ?_, ?_⟩
    · intro idx hlo hhi
      by_cases heq : idx = base
      · subst idx
        have hbyte : ∀ j : Nat, j < 4 →
            (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] dsaPowLoopBody e0 w0
              (updateSlot e1 40 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 40 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              (ctx + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) =
            w1.mem (ctx + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) := by
          intro j hj
          apply hout2
          intro idx' h1 h2 j' hj'
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb0 := hbyte 0 (by decide); simp only [BitVec.add_zero] at hb0
        have hb1 := hbyte 1 (by decide)
        have hb2 := hbyte 2 (by decide)
        have hb3 := hbyte 3 (by decide)
        unfold readU32Nat readU32
        rw [hb0, hb1, hb2, hb3]
        change (readU32 w1.mem (ctx + BitVec.ofNat 64 (4 * base))).toNat = _
        rw [hmem1, readU32_writeU32_same, extract32_ofNat_toNat]
        have := Nat.mod_lt (powModQ zeta base * (2 ^ 32)) (by unfold q; decide : 0 < q)
        unfold q at this ⊢; omega
      · exact hvals2 idx (by omega) (by omega)
    · intro addr hout
      rw [hout2 addr (fun idx' h1 h2 j hj => hout idx' (by omega) (by omega) j hj)]
      rw [hmem1]
      apply writeU32_outside
      intro j hj
      rw [bv64_add_ofNat_assoc]
      exact hout base (by omega) (by omega) j hj

private theorem dsaZetaS1_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : DsaInv ctx io e) (h51 : e 51 = kv) :
    let res := evalStoreWorldStmt [] dsaZetaS1 e w
    DsaInv ctx io res.1 ∧ res.2 = w ∧ res.1 51 = kv ∧
    res.1 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64) ∧
    res.1 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) := by
  dsimp only
  refine ⟨dsaInv_preserved dsaZetaS1 (by decide) e w hinv, rfl, ?_, ?_, ?_⟩ <;>
  · simp only [dsaZetaS1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s10, hinv.s11, h51]

private theorem dsaZetaS2_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : DsaInv ctx io e) (h51 : e 51 = kv)
    (h53 : e 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64))
    (h56 : e 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64)) :
    let res := evalStoreWorldStmt [] dsaZetaS2 e w
    DsaInv ctx io res.1 ∧ res.2 = w ∧ res.1 51 = kv ∧
    res.1 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64) ∧
    res.1 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 59 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 62 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64) := by
  dsimp only
  refine ⟨dsaInv_preserved dsaZetaS2 (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [dsaZetaS2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s6, hinv.s7, hinv.s8, hinv.s9, h51, h53, h56]

private theorem dsaZetaS3_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : DsaInv ctx io e) (h51 : e 51 = kv)
    (h53 : e 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64))
    (h56 : e 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h59 : e 59 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h62 : e 62 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64)) :
    let res := evalStoreWorldStmt [] dsaZetaS3 e w
    DsaInv ctx io res.1 ∧ res.2 = w ∧ res.1 51 = kv ∧
    res.1 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64) ∧
    res.1 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 59 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 62 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64) ∧
    res.1 65 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64) ∧
    res.1 68 = ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64) := by
  dsimp only
  refine ⟨dsaInv_preserved dsaZetaS3 (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [dsaZetaS3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s6, hinv.s7, hinv.s8, hinv.s9, h51, h53, h56, h59, h62]

private theorem dsaZetaS4_exact (ctx io kv : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : DsaInv ctx io e) (h51 : e 51 = kv)
    (h53 : e 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64))
    (h56 : e 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h59 : e 59 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h62 : e 62 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64))
    (h65 : e 65 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64))
    (h68 : e 68 = ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64)) :
    let res := evalStoreWorldStmt [] dsaZetaS4 e w
    DsaInv ctx io res.1 ∧ res.2 = w ∧ res.1 51 = kv ∧
    res.1 53 = (kv &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64) ∧
    res.1 56 = ((kv >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64) ∧
    res.1 59 = ((kv >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64) ∧
    res.1 62 = ((kv >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64) ∧
    res.1 65 = ((kv >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64) ∧
    res.1 68 = ((kv >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64) ∧
    res.1 71 = ((kv >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64) ∧
    res.1 73 = (kv >>> ((7#64 : BitVec 64).toNat % 64)) &&& 1#64 := by
  dsimp only
  refine ⟨dsaInv_preserved dsaZetaS4 (by decide) e w hinv, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [dsaZetaS4, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s10, hinv.s11, h51, h53, h56, h59, h62, h65, h68]

private theorem dsaZetaOr_exact (ctx io : BitVec 64) (k : Nat) (hk : k < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e) (h51 : e 51 = BitVec.ofNat 64 k)
    (h53 : e 53 = (BitVec.ofNat 64 k &&& 1#64) <<< ((7#64 : BitVec 64).toNat % 64))
    (h56 : e 56 = ((BitVec.ofNat 64 k >>> ((1#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((6#64 : BitVec 64).toNat % 64))
    (h59 : e 59 = ((BitVec.ofNat 64 k >>> ((2#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((5#64 : BitVec 64).toNat % 64))
    (h62 : e 62 = ((BitVec.ofNat 64 k >>> ((3#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((4#64 : BitVec 64).toNat % 64))
    (h65 : e 65 = ((BitVec.ofNat 64 k >>> ((4#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((3#64 : BitVec 64).toNat % 64))
    (h68 : e 68 = ((BitVec.ofNat 64 k >>> ((5#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((2#64 : BitVec 64).toNat % 64))
    (h71 : e 71 = ((BitVec.ofNat 64 k >>> ((6#64 : BitVec 64).toNat % 64)) &&& 1#64) <<< ((1#64 : BitVec 64).toNat % 64))
    (h73 : e 73 = (BitVec.ofNat 64 k >>> ((7#64 : BitVec 64).toNat % 64)) &&& 1#64) :
    let res := evalStoreWorldStmt [] dsaZetaOr e w
    DsaInv ctx io res.1 ∧ res.2 = w ∧ res.1 51 = BitVec.ofNat 64 k ∧
    res.1 80 = BitVec.ofNat 64 (bitRev8 k) := by
  dsimp only
  refine ⟨dsaInv_preserved dsaZetaOr (by decide) e w hinv, rfl, ?_, ?_⟩
  · simp only [dsaZetaOr, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h51]
  · simp only [dsaZetaOr, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h53, h56, h59, h62, h65, h68, h71, h73]
    exact bvBitRev8_eq k hk

private theorem dsaZetaMem_exact (ctx io : BitVec 64) (k : Nat) (hk : k < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h51 : e 51 = BitVec.ofNat 64 k)
    (h80 : e 80 = BitVec.ofNat 64 (bitRev8 k))
    (hpow : ∀ m : Nat, m < 256 → readU32Nat w.mem ctx m = (powModQ zeta m * (2 ^ 32)) % q) :
    (evalStoreWorldStmt [] dsaZetaMem e w).2.mem =
      writeU32 w.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * k))
        (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (fips204ZetaMont k))) := by
  simp only [dsaZetaMem, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, readLoadWidth, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hinv.s0, hinv.s6, hinv.s21, hinv.s29, h51, h80,
    bv64_shl2_and1023 (bitRev8 k) (bitRev8_lt k), bv64_shl2_and1023 k hk,
    readU32_zext64_eq, hpow (bitRev8 k) (bitRev8_lt k)]
  rfl

private theorem dsaZetaLoop_step (ctx io : BitVec 64) (k : Nat) (hk : k < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h51 : e 51 = BitVec.ofNat 64 k)
    (hpow : ∀ m : Nat, m < 256 → readU32Nat w.mem ctx m = (powModQ zeta m * (2 ^ 32)) % q) :
    let res := evalStoreWorldStmt [] dsaZetaLoopBody e w
    DsaInv ctx io res.1 ∧
    res.2.mem = writeU32 w.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * k))
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (fips204ZetaMont k))) := by
  have hinv' := dsaInv_preserved dsaZetaLoopBody (by decide) e w hinv
  refine ⟨hinv', ?_⟩
  unfold dsaZetaLoopBody
  simp only [evalSW_pair_eq]
  have h1 := dsaZetaS1_exact ctx io (BitVec.ofNat 64 k) e w hinv h51
  dsimp only at h1; rcases h1 with ⟨hi1, hw1, h51_1, h53_1, h56_1⟩; rw [hw1]
  have h2 := dsaZetaS2_exact ctx io (BitVec.ofNat 64 k) _ w hi1 h51_1 h53_1 h56_1
  dsimp only at h2; rcases h2 with ⟨hi2, hw2, h51_2, h53_2, h56_2, h59_2, h62_2⟩; rw [hw2]
  have h3 := dsaZetaS3_exact ctx io (BitVec.ofNat 64 k) _ w hi2 h51_2 h53_2 h56_2 h59_2 h62_2
  dsimp only at h3; rcases h3 with ⟨hi3, hw3, h51_3, h53_3, h56_3, h59_3, h62_3, h65_3, h68_3⟩; rw [hw3]
  have h4 := dsaZetaS4_exact ctx io (BitVec.ofNat 64 k) _ w hi3 h51_3 h53_3 h56_3 h59_3 h62_3 h65_3 h68_3
  dsimp only at h4; rcases h4 with ⟨hi4, hw4, h51_4, h53_4, h56_4, h59_4, h62_4, h65_4, h68_4, h71_4, h73_4⟩; rw [hw4]
  have h5 := dsaZetaOr_exact ctx io k hk _ w hi4 h51_4 h53_4 h56_4 h59_4 h62_4 h65_4 h68_4 h71_4 h73_4
  dsimp only at h5; rcases h5 with ⟨hi5, hw5, h51_5, h80_5⟩; rw [hw5]
  exact dsaZetaMem_exact ctx io k hk _ w hi5 h51_5 h80_5 hpow

private theorem dsaZetaLoop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 51 = BitVec.ofNat 64 base →
      (∀ m : Nat, m < 256 → readU32Nat w.mem ctx m = (powModQ zeta m * (2 ^ 32)) % q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaZetaLoopBody e0 w0
        (updateSlot e1 51 (i + 1#64), w1)) base k e w
      DsaInv ctx io res.1 ∧
      (∀ idx : Nat, base ≤ idx → idx < base + k →
        readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      (∀ addr : BitVec 64,
        (∀ idx : Nat, base ≤ idx → idx < base + k → ∀ j : Nat, j < 4 →
          addr ≠ (ctx + 1024#64) + BitVec.ofNat 64 (4 * idx + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hlim e w hinv h51 hpow
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaZetaLoopBody e w)
    rw [evalSWForIter_succ_body dsaZetaLoopBody 51 base k e w e1 w1 hstepEq]
    have hstep := dsaZetaLoop_step ctx io base (by omega) e w hinv h51 hpow
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, hmem1⟩
    have hpow1 : ∀ m : Nat, m < 256 → readU32Nat w1.mem ctx m = (powModQ zeta m * (2 ^ 32)) % q := by
      intro m hm
      rw [← hpow m hm]
      unfold readU32Nat
      rw [hmem1, readU32_writeU32_disjoint]
      intro a b ha hb
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
      exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    have hnext51 : updateSlot e1 51 (BitVec.ofNat 64 base + 1#64) 51 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 51 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide)) hnext51 hpow1
    rcases hrec with ⟨hinv2, hvals2, hout2⟩
    refine ⟨hinv2, ?_, ?_⟩
    · intro idx hlo hhi
      by_cases heq : idx = base
      · subst idx
        have hbyte : ∀ j : Nat, j < 4 →
            (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] dsaZetaLoopBody e0 w0
              (updateSlot e1 51 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 51 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              ((ctx + 1024#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) =
            w1.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) := by
          intro j hj
          apply hout2
          intro idx' h1 h2 j' hj'
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb0 := hbyte 0 (by decide); simp only [BitVec.add_zero] at hb0
        have hb1 := hbyte 1 (by decide)
        have hb2 := hbyte 2 (by decide)
        have hb3 := hbyte 3 (by decide)
        unfold readU32Nat readU32
        rw [hb0, hb1, hb2, hb3]
        change (readU32 w1.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * base))).toNat = fips204ZetaMont base
        rw [hmem1, readU32_writeU32_same, extract32_ofNat_toNat]
        unfold fips204ZetaMont
        have := Nat.mod_lt (fips204Zeta base * (2 ^ 32)) (by unfold q; decide : 0 < q)
        unfold q at this ⊢; omega
      · exact hvals2 idx (by omega) (by omega)
    · intro addr hout
      rw [hout2 addr (fun idx' h1 h2 j hj => hout idx' (by omega) (by omega) j hj)]
      rw [hmem1]
      apply writeU32_outside
      intro j hj
      rw [bv64_add_ofNat_assoc]
      exact hout base (by omega) (by omega) j hj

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

private theorem dsaTableBody_exact (ctx io : BitVec 64) (e : SlotEnv) (w : World)
    (hinv : DsaInv ctx io e) :
    let res := evalStoreWorldStmt [] dsaTableBody e w
    DsaInv ctx io res.1 ∧
    (∀ k : Nat, k < 256 → readU32Nat res.2.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
    (∀ addr : BitVec 64,
      (∀ off : Nat, off < 2048 → addr ≠ ctx + BitVec.ofNat 64 off) →
      res.2.mem addr = w.mem addr) := by
  dsimp only
  unfold dsaTableBody
  apply evalSW_pair_elim (.copy 39 24) (.pair (.forLoop 17 40 dsaPowLoopBody) (.forLoop 17 51 dsaZetaLoopBody)) e w
    (fun e0 w0 => DsaInv ctx io e0 ∧ e0 39 = BitVec.ofNat 64 ((powModQ zeta 0 * (2 ^ 32)) % q) ∧ w0 = w)
    (fun eR wR => DsaInv ctx io eR ∧
      (∀ k : Nat, k < 256 → readU32Nat wR.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
      (∀ addr : BitVec 64,
        (∀ off : Nat, off < 2048 → addr ≠ ctx + BitVec.ofNat 64 off) →
        wR.mem addr = w.mem addr))
  · refine ⟨dsaInv_update_fresh hinv (by decide), ?_, rfl⟩
    simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, hinv.s24]
    unfold powModQ q; decide
  · intro e0 w0 ⟨hinv0, h39_0, hw0⟩
    subst w0
    apply evalSW_pair_elim (.forLoop 17 40 dsaPowLoopBody) (.forLoop 17 51 dsaZetaLoopBody) e0 w
      (fun e1 w1 => DsaInv ctx io e1 ∧
        (∀ m : Nat, m < 256 → readU32Nat w1.mem ctx m = (powModQ zeta m * (2 ^ 32)) % q) ∧
        (∀ addr : BitVec 64,
          (∀ off : Nat, off < 1024 → addr ≠ ctx + BitVec.ofNat 64 off) →
          w1.mem addr = w.mem addr))
      (fun eR wR => DsaInv ctx io eR ∧
        (∀ k : Nat, k < 256 → readU32Nat wR.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
        (∀ addr : BitVec 64,
          (∀ off : Nat, off < 2048 → addr ≠ ctx + BitVec.ofNat 64 off) →
          wR.mem addr = w.mem addr))
    · refine evalSW_forLoop_elim 17 40 dsaPowLoopBody e0 w 256 (by rw [hinv0.s17]; rfl)
        (fun e1 w1 => DsaInv ctx io e1 ∧
          (∀ m : Nat, m < 256 → readU32Nat w1.mem ctx m = (powModQ zeta m * (2 ^ 32)) % q) ∧
          (∀ addr : BitVec 64,
            (∀ off : Nat, off < 1024 → addr ≠ ctx + BitVec.ofNat 64 off) →
            w1.mem addr = w.mem addr)) (fun n hn => ?_)
      have hrec := dsaPowLoop_iter ctx io 0 n (by omega)
        (updateSlot e0 40 0#64) w
        (dsaInv_update_fresh hinv0 (by decide)) rfl (by rw [updateSlot_ne (by decide)]; exact h39_0)
      rcases hrec with ⟨hi1, hv1, ho1⟩
      refine ⟨hi1, fun m hm => hv1 m (by omega) (by omega), fun addr ha => ?_⟩
      exact ho1 addr (fun idx _ h2 j hj => ha (4 * idx + j) (by omega))
    · intro e1 w1 ⟨hinv1, hpow1, hout1⟩
      refine evalSW_forLoop_elim 17 51 dsaZetaLoopBody e1 w1 256 (by rw [hinv1.s17]; rfl)
        (fun eR wR => DsaInv ctx io eR ∧
          (∀ k : Nat, k < 256 → readU32Nat wR.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
          (∀ addr : BitVec 64,
            (∀ off : Nat, off < 2048 → addr ≠ ctx + BitVec.ofNat 64 off) →
            wR.mem addr = w.mem addr)) (fun n hn => ?_)
      have hrec2 := dsaZetaLoop_iter ctx io 0 n (by omega)
        (updateSlot e1 51 0#64) w1
        (dsaInv_update_fresh hinv1 (by decide)) rfl hpow1
      rcases hrec2 with ⟨hi2, hv2, ho2⟩
      refine ⟨hi2, fun k hk => hv2 k (by omega) (by omega), fun addr ha => ?_⟩
      rw [ho2 addr (fun idx _ h2 j hj => by
        rw [bv64_add_ofNat_assoc]; exact ha (1024 + (4 * idx + j)) (by omega))]
      exact hout1 addr (fun off hoff => ha off (by omega))

/-! ### Universal Algebraic Equivalence of `op = 3` (FIPS 204 Algorithm 45 Pointwise `MultiplyNTT`) -/

private theorem dsaOp3Loop_step (ctx io : BitVec 64)
    (pi : Nat) (hpi : pi < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h174 : e 174 = BitVec.ofNat 64 pi)
    (hfa : readU32Nat w.mem io pi < q)
    (hgb : readU32Nat w.mem (io + 1024#64) pi < q) :
    let res := evalStoreWorldStmt [] dsaOp3LoopBody e w
    let c := (readU32Nat w.mem io pi * readU32Nat w.mem (io + 1024#64) pi) % q
    DsaInv ctx io res.1 ∧
    res.2.mem = writeU32 w.mem ((io + 2048#64) + BitVec.ofNat 64 (4 * pi))
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c)) := by
  have hinv' := dsaInv_preserved dsaOp3LoopBody (by decide) e w hinv
  dsimp only
  refine ⟨hinv', ?_⟩
  let av := readU32Nat w.mem io pi
  let bv := readU32Nat w.mem (io + 1024#64) pi
  have hr2Val : (2365951#64 : BitVec 64) = BitVec.ofNat 64 (((2 ^ 32) * (2 ^ 32)) % q) := by
    unfold q; decide
  have haMont : bvMontReduce (BitVec.ofNat 64 av * 2365951#64) =
      BitVec.ofNat 64 ((av * (2 ^ 32)) % q) := by
    rw [hr2Val, bvMontMul_comm_eq av (2 ^ 32) hfa]
  unfold dsaOp3LoopBody
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  have hinv1 := dsaInv_preserved dsaOp3Load (by decide) e w hinv
  have hL :
      let p1 := evalStoreWorldStmt [] dsaOp3Load e w
      p1.1 176 = BitVec.ofNat 64 (4 * pi) ∧
      p1.1 177 = BitVec.ofNat 64 av ∧
      p1.1 178 = BitVec.ofNat 64 bv ∧
      p1.2 = w := by
    simp only [dsaOp3Load, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s1, hinv.s6, hinv.s21, hinv.s30, h174,
      bv64_shl2_and1023 pi hpi, readU32_zext64_eq]
    exact ⟨trivial, rfl, rfl, trivial⟩
  obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp3Load e w)
  rw [hp1] at hinv1 hL ⊢
  dsimp only at hinv1 hL ⊢
  rcases hL with ⟨h176_1, h177_1, h178_1, hw1⟩
  have hinv2 := dsaInv_preserved dsaOp3MontA1 (by decide) e1 w1 hinv1
  have h176_2 := (evalSW_preserves_unwritten [] 176 dsaOp3MontA1 (by decide) e1 w1).trans h176_1
  have h178_2 := (evalSW_preserves_unwritten [] 178 dsaOp3MontA1 (by decide) e1 w1).trans h178_1
  have hA1 :
      let p2 := evalStoreWorldStmt [] dsaOp3MontA1 e1 w1
      p2.1 183 = (BitVec.ofNat 64 av * 2365951#64) +
                 (((BitVec.ofNat 64 av * 2365951#64) * 4236238847#64) &&& 0xffffffff#64) * 8380417#64 ∧
      p2.2 = w := by
    simp only [dsaOp3MontA1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s20, hinv1.s22, hinv1.s23, hinv1.s25, h177_1, hw1]
    exact ⟨trivial, trivial⟩
  obtain ⟨e2, w2, hp2⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp3MontA1 e1 w1)
  rw [hp2] at hinv2 h176_2 h178_2 hA1 ⊢
  dsimp only at hinv2 h176_2 h178_2 hA1 ⊢
  rcases hA1 with ⟨h183_2, hw2⟩
  have hinv3 := dsaInv_preserved dsaOp3MontA2 (by decide) e2 w2 hinv2
  have h176_3 := (evalSW_preserves_unwritten [] 176 dsaOp3MontA2 (by decide) e2 w2).trans h176_2
  have h178_3 := (evalSW_preserves_unwritten [] 178 dsaOp3MontA2 (by decide) e2 w2).trans h178_2
  have hA2 :
      let p3 := evalStoreWorldStmt [] dsaOp3MontA2 e2 w2
      p3.1 187 = BitVec.ofNat 64 ((av * (2 ^ 32)) % q) ∧
      p3.2 = w := by
    simp only [dsaOp3MontA2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv2.s13, hinv2.s22, h183_2, hw2]
    exact ⟨haMont, trivial⟩
  obtain ⟨e3, w3, hp3⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp3MontA2 e2 w2)
  rw [hp3] at hinv3 h176_3 h178_3 hA2 ⊢
  dsimp only at hinv3 h176_3 h178_3 hA2 ⊢
  rcases hA2 with ⟨h187_3, hw3⟩
  have hinv4 := dsaInv_preserved dsaOp3MontB1 (by decide) e3 w3 hinv3
  have h176_4 := (evalSW_preserves_unwritten [] 176 dsaOp3MontB1 (by decide) e3 w3).trans h176_3
  have hB1 :
      let p4 := evalStoreWorldStmt [] dsaOp3MontB1 e3 w3
      p4.1 192 = (BitVec.ofNat 64 ((av * (2 ^ 32)) % q) * BitVec.ofNat 64 bv) +
                 (((BitVec.ofNat 64 ((av * (2 ^ 32)) % q) * BitVec.ofNat 64 bv) * 4236238847#64) &&& 0xffffffff#64) * 8380417#64 ∧
      p4.2 = w := by
    simp only [dsaOp3MontB1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv3.s20, hinv3.s22, hinv3.s23, h178_3, h187_3, hw3]
    exact ⟨trivial, trivial⟩
  obtain ⟨e4, w4, hp4⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp3MontB1 e3 w3)
  rw [hp4] at hinv4 h176_4 hB1 ⊢
  dsimp only at hinv4 h176_4 hB1 ⊢
  rcases hB1 with ⟨h192_4, hw4⟩
  simp only [dsaOp3MontB2Store, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hinv4.s13, hinv4.s22, hinv4.s31, h176_4, h192_4, hw4]
  change writeU32 w.mem ((io + 2048#64) + BitVec.ofNat 64 (4 * pi))
    (BitVec.extractLsb' 0 32 (bvMontReduce (BitVec.ofNat 64 ((av * (2 ^ 32)) % q) * BitVec.ofNat 64 bv))) = _
  rw [bvMontMul_eq av bv hgb]

private theorem fips204MultiplyNTTsAux_get (f g : PolyTree 8) :
    ∀ (base k : Nat) (out : PolyTree 8), base + k ≤ 256 →
    ∀ i : Nat, base ≤ i → i < base + k →
      (fips204MultiplyNTTsAux f g out base k).get i = (f.get i * g.get i) % q := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ i h1 h2; omega
  | succ k ih =>
    intro out hlim i hlo hhi
    simp only [fips204MultiplyNTTsAux]
    by_cases heq : i = base
    · subst i
      have hpres : ∀ (b m : Nat) (o : PolyTree 8) (idx : Nat),
          b + m ≤ 256 → idx < b →
          (fips204MultiplyNTTsAux f g o b m).get idx = o.get idx := by
        intro b m
        induction m generalizing b with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro o idx hlm hidx
          simp only [fips204MultiplyNTTsAux]
          rw [ihm (b + 1) _ idx (by omega) (by omega)]
          rw [PolyTree.get_set_ne _ b idx (by omega) (by omega) (by omega)]
      rw [hpres (base + 1) k _ base (by omega) (by omega),
          PolyTree.get_set_eq _ base (by omega)]
    · exact ih (base + 1) _ (by omega) i (by omega) (by omega)

private theorem dsaOp3Loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 174 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem io idx < q) →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (io + 1024#64) idx < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp3LoopBody e0 w0
        (updateSlot e1 174 (i + 1#64), w1)) base k e w
      DsaInv ctx io res.1 ∧
      (∀ pi : Nat, base ≤ pi → pi < base + k →
        readU32Nat res.2.mem (io + 2048#64) pi =
          (readU32Nat w.mem io pi * readU32Nat w.mem (io + 1024#64) pi) % q) ∧
      (∀ addr : BitVec 64,
        (∀ pi : Nat, base ≤ pi → pi < base + k → ∀ j : Nat, j < 4 →
          addr ≠ (io + 2048#64) + BitVec.ofNat 64 (4 * pi + j)) →
        res.2.mem addr = w.mem addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ _ _
    exact ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro hlim e w hinv h174 hf hg
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp3LoopBody e w)
    rw [evalSWForIter_succ_body dsaOp3LoopBody 174 base k e w e1 w1 hstepEq]
    have hstep := dsaOp3Loop_step ctx io base (by omega) e w hinv h174
      (hf base (by omega)) (hg base (by omega))
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, hmem1⟩
    have hp1Out : ∀ addr : BitVec 64,
        (∀ j : Nat, j < 4 → addr ≠ (io + 2048#64) + BitVec.ofNat 64 (4 * base + j)) →
        w1.mem addr = w.mem addr := by
      intro addr ha
      rw [hmem1]
      apply writeU32_outside
      intro j hj
      rw [bv64_add_ofNat_assoc]
      exact ha j hj
    have hf1_eq : ∀ idx : Nat, idx < 256 → readU32Nat w1.mem io idx = readU32Nat w.mem io idx := by
      intro idx hidx
      unfold readU32Nat
      rw [hmem1, readU32_writeU32_disjoint]
      intro a b ha hb
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
      exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    have hg1_eq : ∀ idx : Nat, idx < 256 →
        readU32Nat w1.mem (io + 1024#64) idx = readU32Nat w.mem (io + 1024#64) idx := by
      intro idx hidx
      unfold readU32Nat
      rw [hmem1, readU32_writeU32_disjoint]
      intro a b ha hb
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
      exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    have hnext174 : updateSlot e1 174 (BitVec.ofNat 64 base + 1#64) 174 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 174 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide)) hnext174
      (fun idx hidx => by rw [hf1_eq idx hidx]; exact hf idx hidx)
      (fun idx hidx => by rw [hg1_eq idx hidx]; exact hg idx hidx)
    rcases hrec with ⟨hinv2, hvals2, hout2⟩
    refine ⟨hinv2, ?_, ?_⟩
    · intro pi hlo hhi
      by_cases heq : pi = base
      · subst pi
        have hbyte : ∀ j : Nat, j < 4 →
            (evalSWForIter (fun i e0 w0 =>
              let (e1, w1) := evalStoreWorldStmt [] dsaOp3LoopBody e0 w0
              (updateSlot e1 174 (i + 1#64), w1)) (base + 1) k
              (updateSlot e1 174 (BitVec.ofNat 64 base + 1#64)) w1).2.mem
              ((io + 2048#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) =
            w1.mem ((io + 2048#64) + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 j) := by
          intro j hj
          apply hout2
          intro pi' h1 h2 j' hj'
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        have hb0 := hbyte 0 (by decide); simp only [BitVec.add_zero] at hb0
        have hb1 := hbyte 1 (by decide)
        have hb2 := hbyte 2 (by decide)
        have hb3 := hbyte 3 (by decide)
        unfold readU32Nat readU32
        rw [hb0, hb1, hb2, hb3]
        change (readU32 w1.mem ((io + 2048#64) + BitVec.ofNat 64 (4 * base))).toNat = _
        have hmodLt : (readU32Nat w.mem io base * readU32Nat w.mem (io + 1024#64) base) % q < 2 ^ 32 := by
          have := Nat.mod_lt (readU32Nat w.mem io base * readU32Nat w.mem (io + 1024#64) base) (by unfold q; decide : 0 < q)
          unfold q at this ⊢; omega
        rw [hmem1, readU32_writeU32_same, extract32_ofNat_toNat _ hmodLt]
        rfl
      · have hv := hvals2 pi (by omega) (by omega)
        rw [hf1_eq pi (by omega), hg1_eq pi (by omega)] at hv
        exact hv
    · intro addr hout
      rw [hout2 addr (fun pi' h1 h2 j hj => hout pi' (by omega) (by omega) j hj)]
      exact hp1Out addr (fun j hj => hout base (by omega) (by omega) j hj)

private theorem evalSW_mainOps_op3 (e : SlotEnv) (w : World)
    (h38 : e 38 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64)
    (h35 : e 35 = 1#64) (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) :
    evalStoreWorldStmt [] dsaMainOps e w = evalStoreWorldStmt [] dsaOp3Body e w := by
  have hLeft : evalStoreWorldStmt [] (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) e w = (e, w) := by
    unfold dsaIfTable dsaIfOp1 dsaIfOp2
    rw [evalSW_pair_step (evalSW_ifNz_false 38 _ e w h38),
        evalSW_pair_step (evalSW_ifNz_false 33 _ e w h33),
        evalSW_ifNz_false 34 _ e w h34]
  obtain ⟨e3, w3, hop3Eq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp3Body e w)
  have hop3 : evalStoreWorldStmt [] (.ifNz 35 dsaOp3Body .nop) e w = (e3, w3) :=
    (evalSW_ifNz_true 35 dsaOp3Body e w h35).trans hop3Eq
  have h36' : e3 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 dsaOp3Body (by decide) e w).trans h36
    rw [hop3Eq] at h; exact h
  have h37' : e3 37 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 37 dsaOp3Body (by decide) e w).trans h37
    rw [hop3Eq] at h; exact h
  unfold dsaMainOps dsaIfOp3 dsaIfOp4 dsaIfOp5
  rw [evalSW_pair_step hLeft, evalSW_pair_step hop3,
      evalSW_pair_step (evalSW_ifNz_false 36 _ e3 w3 h36'),
      evalSW_ifNz_false 37 _ e3 w3 h37', hop3Eq]

private theorem mlDsa87NttProg_op3_exact (ctx io arg : BitVec 64) (mem : Mem)
    (hf : PolyCanonical (polyOfMem mem io))
    (hg : PolyCanonical (polyOfMem mem (io + 1024#64))) :
    let res := evalStoreWorldProg mlDsa87NttProg [] ctx io 3#64 arg mem
    res.1 = 0#64 ∧
    polyOfMem res.2 (io + 2048#64) =
      fips204MultiplyNTTs (polyOfMem mem io) (polyOfMem mem (io + 1024#64)) ∧
    PolyCanonical (polyOfMem res.2 (io + 2048#64)) := by
  dsimp only
  rw [evalSW_mldsaProg_split]
  have hp := dsaPrefixAll_eval ctx io 3#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io 3#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, _, _, h33, h34, h35, h36, h37, h38, hmem3⟩
  dsimp only at hinv3 h33 h34 h35 h36 h37 h38 hmem3 ⊢
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 1#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h37' : e3 37 = 0#64 := h37.trans (by decide)
  have h38' : e3 38 = 0#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op3 e3 w3 h38' h33' h34' h35' h36' h37']
  have hfLt : ∀ idx : Nat, idx < 256 → readU32Nat w3.mem io idx < q := by
    intro idx hidx; rw [hmem3, ← polyOfMem_get mem io idx hidx]; exact hf idx hidx
  have hgLt : ∀ idx : Nat, idx < 256 → readU32Nat w3.mem (io + 1024#64) idx < q := by
    intro idx hidx; rw [hmem3, ← polyOfMem_get mem (io + 1024#64) idx hidx]; exact hg idx hidx
  unfold dsaOp3Body
  apply evalSW_pair_elim (.forLoop 17 174 dsaOp3LoopBody) (.copy 32 4) e3 w3
    (fun el wl => DsaInv ctx io el ∧
      (∀ pi : Nat, pi < 256 →
        readU32Nat wl.mem (io + 2048#64) pi =
          (readU32Nat mem io pi * readU32Nat mem (io + 1024#64) pi) % q))
    (fun eR wR => eR 32 = 0#64 ∧
      polyOfMem wR.mem (io + 2048#64) =
        fips204MultiplyNTTs (polyOfMem mem io) (polyOfMem mem (io + 1024#64)) ∧
      PolyCanonical (polyOfMem wR.mem (io + 2048#64)))
  · refine evalSW_forLoop_elim 17 174 dsaOp3LoopBody e3 w3 256 (by rw [hinv3.s17]; rfl)
      (fun el wl => DsaInv ctx io el ∧
        (∀ pi : Nat, pi < 256 →
          readU32Nat wl.mem (io + 2048#64) pi =
            (readU32Nat mem io pi * readU32Nat mem (io + 1024#64) pi) % q)) (fun n hn => ?_)
    have hloop := dsaOp3Loop_iter ctx io 0 n (by omega)
      (updateSlot e3 174 0#64) w3 (dsaInv_update_fresh hinv3 (by decide)) rfl hfLt hgLt
    rcases hloop with ⟨hinvL, hvalsL, _⟩
    refine ⟨hinvL, fun pi hpi => ?_⟩
    have hv := hvalsL pi (by omega) (by omega)
    rw [show w3.mem = mem by rw [hmem3]] at hv; exact hv
  · intro el wl ⟨hinvL, hvalsL⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, hinvL.s4]
    · simp only [evalStoreWorldStmt]
      apply PolyTree.ext
      intro idx hidx
      rw [polyOfMem_get _ _ idx hidx, hvalsL idx hidx]
      unfold fips204MultiplyNTTs
      rw [fips204MultiplyNTTsAux_get _ _ 0 256 _ (by decide) idx (by omega) (by omega),
          polyOfMem_get mem io idx hidx, polyOfMem_get mem (io + 1024#64) idx hidx]
    · simp only [evalStoreWorldStmt]
      intro idx hidx
      rw [polyOfMem_get _ _ idx hidx, hvalsL idx hidx]
      exact Nat.mod_lt _ (by unfold q; decide)

/-- **Theorem (`mlDsa87Ntt_x86_bytes_multiplyNTTs_eq`)**:
End-to-end universal algebraic-to-machine-byte equivalence for `op = 3` (NIST FIPS 204
Algorithm 45 pointwise `MultiplyNTT`) directly on the verbatim 6,390-byte x86-64 binary
`mlDsa87NttChunks.flatten`! -/
theorem mlDsa87Ntt_x86_bytes_multiplyNTTs_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 3#64)
    (hf : PolyCanonical (polyOfMem init.mem0 init.rsi))
    (hg : PolyCanonical (polyOfMem init.mem0 (init.rsi + 1024#64)))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        polyOfMem post.mem (init.rsi + 2048#64) =
          fips204MultiplyNTTs (polyOfMem init.mem0 init.rsi)
                              (polyOfMem init.mem0 (init.rsi + 1024#64)) ∧
        PolyCanonical (polyOfMem post.mem (init.rsi + 2048#64)) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  intro havoc
  have hsound := mlDsa87Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop] at hrax hmemEq
  have hop3 := mlDsa87NttProg_op3_exact init.rdi init.rsi init.rcx init.mem0 hf hg
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax]; exact hop3.1
  · rw [hmemEq]; exact hop3.2.1
  · rw [hmemEq]; exact hop3.2.2

/-! ### Universal Algebraic Equivalence of `op = 1` (FIPS 204 Algorithm 41 Forward NTT) -/

private theorem polyOfMem_writeU32 (m : Mem) (base : BitVec 64) (idx : Nat) (hidx : idx < 256)
    (v : Nat) (hv : v < 2 ^ 32) :
    polyOfMem (writeU32 m (base + BitVec.ofNat 64 (4 * idx))
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))) base =
    (polyOfMem m base).set idx v := by
  apply PolyTree.ext
  intro i hi
  rw [polyOfMem_get _ _ i hi]
  by_cases heq : i = idx
  · subst heq
    rw [PolyTree.get_set_eq _ i hi, readU32Nat_writeU32_same, extract32_ofNat_toNat v hv]
  · rw [PolyTree.get_set_ne _ idx i hidx hi (Ne.symm heq),
        readU32Nat_writeU32_other m base (by omega) (by omega) heq,
        polyOfMem_get m base i hi]

private theorem polyCanonical_set {p : PolyTree 8} (hp : PolyCanonical p)
    {i v : Nat} (hi : i < 256) (hv : v < q) :
    PolyCanonical (p.set i v) := by
  intro j hj
  by_cases heq : j = i
  · subst heq; rw [PolyTree.get_set_eq _ j hj]; exact hv
  · rw [PolyTree.get_set_ne _ i j hi hj (Ne.symm heq)]; exact hp j hj

private theorem zetaMont_preserved_writeU32_io {ctx io : BitVec 64}
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (m : Mem) (idx : Nat) (hidx : idx < 256) (v : BitVec 32)
    (hzeta : ∀ k : Nat, k < 256 → readU32Nat m (ctx + 1024#64) k = fips204ZetaMont k) :
    ∀ k : Nat, k < 256 →
      readU32Nat (writeU32 m (io + BitVec.ofNat 64 (4 * idx)) v) (ctx + 1024#64) k = fips204ZetaMont k := by
  intro k hk
  rw [← hzeta k hk]
  unfold readU32Nat
  rw [readU32_writeU32_disjoint]
  intro a b ha hb
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, ← Nat.add_assoc]
  exact hdisj (1024 + 4 * k + a) (4 * idx + b) (by omega) (by omega)

private theorem dsaOp1Inner_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (z len start jOff : Nat)
    (hjl : start + jOff + len < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h87 : e 87 = BitVec.ofNat 64 len)
    (h92 : e 92 = BitVec.ofNat 64 start)
    (h95 : e 95 = BitVec.ofNat 64 ((z * (2 ^ 32)) % q))
    (h96 : e 96 = BitVec.ofNat 64 jOff)
    (hzeta : ∀ k : Nat, k < 256 → readU32Nat w.mem (ctx + 1024#64) k = fips204ZetaMont k)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] dsaOp1InnerBody e w
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttFwdButterfly ((polyOfMem w.mem io).get j) ((polyOfMem w.mem io).get jl) z
    DsaInv ctx io res.1 ∧
    res.1 86 = e 86 ∧ res.1 87 = BitVec.ofNat 64 len ∧
    res.1 92 = BitVec.ofNat 64 start ∧ res.1 95 = BitVec.ofNat 64 ((z * (2 ^ 32)) % q) ∧
    (∀ k : Nat, k < 256 → readU32Nat res.2.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
    polyOfMem res.2.mem io = ((polyOfMem w.mem io).set j fj').set jl fjl' ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  have hinv' := dsaInv_preserved dsaOp1InnerBody (by decide) e w hinv
  have h86' := evalSW_preserves_unwritten [] 86 dsaOp1InnerBody (by decide) e w
  have h87' := (evalSW_preserves_unwritten [] 87 dsaOp1InnerBody (by decide) e w).trans h87
  have h92' := (evalSW_preserves_unwritten [] 92 dsaOp1InnerBody (by decide) e w).trans h92
  have h95' := (evalSW_preserves_unwritten [] 95 dsaOp1InnerBody (by decide) e w).trans h95
  let j := start + jOff
  let jl := j + len
  have hjLt : j < 256 := by omega
  have hjlLt : jl < 256 := by omega
  let fj := readU32Nat w.mem io j
  let fjl := readU32Nat w.mem io jl
  have hfjEq : (polyOfMem w.mem io).get j = fj := polyOfMem_get w.mem io j hjLt
  have hfjlEq : (polyOfMem w.mem io).get jl = fjl := polyOfMem_get w.mem io jl hjlLt
  have hfjLt : fj < q := by rw [← hfjEq]; exact hcan j hjLt
  have hfjlLt : fjl < q := by rw [← hfjlEq]; exact hcan jl hjlLt
  let t := (z * fjl) % q
  have htLt : t < q := Nat.mod_lt _ (by unfold q; decide)
  have hfj'Lt : (fj + t) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hfjl'Lt : (fj + q - t) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hmemEq : (evalStoreWorldStmt [] dsaOp1InnerBody e w).2.mem =
      writeU32
        (writeU32 w.mem (io + BitVec.ofNat 64 (4 * j))
          (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 ((fj + t) % q))))
        (io + BitVec.ofNat 64 (4 * jl))
        (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 ((fj + q - t) % q))) := by
    unfold dsaOp1InnerBody
    rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
    have hinv1 := dsaInv_preserved dsaOp1InnerIdx (by decide) e w hinv
    have h95_1 := (evalSW_preserves_unwritten [] 95 dsaOp1InnerIdx (by decide) e w).trans h95
    have hIdx :
        let p1 := evalStoreWorldStmt [] dsaOp1InnerIdx e w
        p1.1 100 = BitVec.ofNat 64 (4 * j) ∧
        p1.1 102 = BitVec.ofNat 64 (4 * jl) ∧
        p1.2 = w := by
      simp only [dsaOp1InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s6, hinv.s21, h87, h92, h96,
        bv64_ofNat_add start jOff (by omega), bv64_ofNat_add (start + jOff) len (by omega),
        bv64_shl2_and1023 (start + jOff) hjLt, bv64_shl2_and1023 (start + jOff + len) hjlLt]
      exact ⟨rfl, rfl, trivial⟩
    obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1InnerIdx e w)
    rw [hp1] at hinv1 h95_1 hIdx ⊢
    dsimp only at hinv1 h95_1 hIdx ⊢
    rcases hIdx with ⟨h100_1, h102_1, hw1⟩
    have hinv2 := dsaInv_preserved dsaOp1InnerLoadMul (by decide) e1 w1 hinv1
    have h100_2 := (evalSW_preserves_unwritten [] 100 dsaOp1InnerLoadMul (by decide) e1 w1).trans h100_1
    have h102_2 := (evalSW_preserves_unwritten [] 102 dsaOp1InnerLoadMul (by decide) e1 w1).trans h102_1
    have hLM :
        let p2 := evalStoreWorldStmt [] dsaOp1InnerLoadMul e1 w1
        p2.1 103 = BitVec.ofNat 64 fj ∧
        p2.1 109 = (BitVec.ofNat 64 ((z * (2 ^ 32)) % q) * BitVec.ofNat 64 fjl) +
                   (((BitVec.ofNat 64 ((z * (2 ^ 32)) % q) * BitVec.ofNat 64 fjl) * 4236238847#64) &&& 0xffffffff#64) * 8380417#64 ∧
        p2.2 = w := by
      simp only [dsaOp1InnerLoadMul, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv1.s1, hinv1.s20, hinv1.s22, hinv1.s23, h95_1, h100_1, h102_1, hw1, readU32_zext64_eq]
      exact ⟨rfl, rfl, trivial⟩
    obtain ⟨e2, w2, hp2⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1InnerLoadMul e1 w1)
    rw [hp2] at hinv2 h100_2 h102_2 hLM ⊢
    dsimp only at hinv2 h100_2 h102_2 hLM ⊢
    rcases hLM with ⟨h103_2, h109_2, hw2⟩
    have hinv3 := dsaInv_preserved dsaOp1InnerMontFin (by decide) e2 w2 hinv2
    have h100_3 := (evalSW_preserves_unwritten [] 100 dsaOp1InnerMontFin (by decide) e2 w2).trans h100_2
    have h102_3 := (evalSW_preserves_unwritten [] 102 dsaOp1InnerMontFin (by decide) e2 w2).trans h102_2
    have h103_3 := (evalSW_preserves_unwritten [] 103 dsaOp1InnerMontFin (by decide) e2 w2).trans h103_2
    have hMF :
        let p3 := evalStoreWorldStmt [] dsaOp1InnerMontFin e2 w2
        p3.1 113 = BitVec.ofNat 64 t ∧ p3.2 = w := by
      simp only [dsaOp1InnerMontFin, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv2.s13, hinv2.s22, h109_2, hw2]
      exact ⟨bvMontMul_eq z fjl hfjlLt, trivial⟩
    obtain ⟨e3, w3, hp3⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1InnerMontFin e2 w2)
    rw [hp3] at hinv3 h100_3 h102_3 h103_3 hMF ⊢
    dsimp only at hinv3 h100_3 h102_3 h103_3 hMF ⊢
    rcases hMF with ⟨h113_3, hw3⟩
    have hinv4 := dsaInv_preserved dsaOp1InnerSub (by decide) e3 w3 hinv3
    have h100_4 := (evalSW_preserves_unwritten [] 100 dsaOp1InnerSub (by decide) e3 w3).trans h100_3
    have h102_4 := (evalSW_preserves_unwritten [] 102 dsaOp1InnerSub (by decide) e3 w3).trans h102_3
    have h103_4 := (evalSW_preserves_unwritten [] 103 dsaOp1InnerSub (by decide) e3 w3).trans h103_3
    have h113_4 := (evalSW_preserves_unwritten [] 113 dsaOp1InnerSub (by decide) e3 w3).trans h113_3
    have hSub :
        let p4 := evalStoreWorldStmt [] dsaOp1InnerSub e3 w3
        p4.1 118 = BitVec.ofNat 64 ((fj + q - t) % q) ∧ p4.2 = w := by
      simp only [dsaOp1InnerSub, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv3.s22, h103_3, h113_3, hw3, bvSubModQ_eq fj t hfjLt htLt]
      exact ⟨trivial, trivial⟩
    obtain ⟨e4, w4, hp4⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1InnerSub e3 w3)
    rw [hp4] at hinv4 h100_4 h102_4 h103_4 h113_4 hSub ⊢
    dsimp only at hinv4 h100_4 h102_4 h103_4 h113_4 hSub ⊢
    rcases hSub with ⟨h118_4, hw4⟩
    simp only [dsaOp1InnerAddStores, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv4.s1, hinv4.s22, h100_4, h102_4, h103_4, h113_4, h118_4, hw4,
      bvAddModQ_eq fj t hfjLt htLt]
  have hzeta' : ∀ k : Nat, k < 256 →
      readU32Nat (evalStoreWorldStmt [] dsaOp1InnerBody e w).2.mem (ctx + 1024#64) k = fips204ZetaMont k := by
    rw [hmemEq]
    exact zetaMont_preserved_writeU32_io hdisj _ jl hjlLt _
      (zetaMont_preserved_writeU32_io hdisj _ j hjLt _ hzeta)
  have hpoly' : polyOfMem (evalStoreWorldStmt [] dsaOp1InnerBody e w).2.mem io =
      ((polyOfMem w.mem io).set j ((fj + t) % q)).set jl ((fj + q - t) % q) := by
    rw [hmemEq, polyOfMem_writeU32 _ io jl hjlLt _ (Nat.lt_trans hfjl'Lt (by unfold q; decide)),
        polyOfMem_writeU32 _ io j hjLt _ (Nat.lt_trans hfj'Lt (by unfold q; decide))]
  have hcan' : PolyCanonical (polyOfMem (evalStoreWorldStmt [] dsaOp1InnerBody e w).2.mem io) := by
    rw [hpoly']
    exact polyCanonical_set (polyCanonical_set hcan hjLt hfj'Lt) hjlLt hfjl'Lt
  dsimp only [nttFwdButterfly]
  rw [hfjEq, hfjlEq]
  exact ⟨hinv', h86', h87', h92', h95', hzeta', hpoly', hcan'⟩

private theorem dsaOp1Inner_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (z len start : Nat) :
    ∀ (base k : Nat), start + base + k + len ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 87 = BitVec.ofNat 64 len →
      e 92 = BitVec.ofNat 64 start →
      e 95 = BitVec.ofNat 64 ((z * (2 ^ 32)) % q) →
      e 96 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp1InnerBody e0 w0
        (updateSlot e1 96 (i + 1#64), w1)) base k e w
      DsaInv ctx io res.1 ∧
      res.1 86 = e 86 ∧ res.1 87 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = fips204NttFwdInner z len start (polyOfMem w.mem io) base k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv h87 _ _ _ hzeta hcan
    exact ⟨hinv, rfl, h87, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro hlim e w hinv h87 h92 h95 h96 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1InnerBody e w)
    rw [evalSWForIter_succ_body dsaOp1InnerBody 96 base k e w e1 w1 hstepEq]
    have hstep := dsaOp1Inner_step ctx io hdisj z len start base (by omega) e w hinv h87 h92 h95 h96 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h86_1, h87_1, h92_1, h95_1, hzeta1, hpoly1, hcan1⟩
    have hnext96 : updateSlot e1 96 (BitVec.ofNat 64 base + 1#64) 96 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 96 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h87_1)
      ((updateSlot_ne (by decide)).trans h92_1)
      ((updateSlot_ne (by decide)).trans h95_1)
      hnext96 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h86_2, h87_2, hzeta2, hpoly2, hcan2⟩
    have h86_mid : updateSlot e1 96 (BitVec.ofNat 64 base + 1#64) 86 = e 86 := by
      rw [updateSlot_ne (by decide)]; exact h86_1
    refine ⟨hinv2, h86_2.trans h86_mid, h87_2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1]; rfl

private theorem dsaOp1Blk_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (len zi blk : Nat)
    (hlenPos : 0 < len) (hzi : zi < 256) (hblk : (blk + 1) * (2 * len) ≤ 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h86 : e 86 = BitVec.ofNat 64 zi)
    (h87 : e 87 = BitVec.ofNat 64 len)
    (h89 : e 89 = BitVec.ofNat 64 (2 * len))
    (h91 : e 91 = BitVec.ofNat 64 blk)
    (hzeta : ∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] dsaOp1BlkBody e w
    DsaInv ctx io res.1 ∧
    res.1 86 = BitVec.ofNat 64 (zi + 1) ∧
    res.1 87 = BitVec.ofNat 64 len ∧
    res.1 89 = BitVec.ofNat 64 (2 * len) ∧
    (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
    polyOfMem res.2.mem io =
      fips204NttFwdInner (fips204Zeta zi) len (blk * (2 * len)) (polyOfMem w.mem io) 0 len ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  unfold dsaOp1BlkBody
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  let prep := StoreWorldStmt.pair (.binOp .mul 92 91 89) (.pair (.binOp .shl 93 86 6) (.binOp .band 94 93 21))
  have hlenLt : len ≤ 128 := by
    have : 2 * len ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hblkLt : blk < 256 := by
    have : blk + 1 ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hstart : blk * (2 * len) + 2 * len ≤ 256 := by
    have : (blk + 1) * (2 * len) = blk * (2 * len) + 2 * len := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h89_prep : (evalStoreWorldStmt [] prep e w).1 89 = BitVec.ofNat 64 (2 * len) :=
    (evalSW_preserves_unwritten [] 89 prep (by decide) e w).trans h89
  have hprep1 :
      let e1 := (evalStoreWorldStmt [] prep e w).1
      DsaInv ctx io e1 ∧
      e1 86 = BitVec.ofNat 64 zi ∧
      e1 87 = BitVec.ofNat 64 len ∧
      e1 92 = BitVec.ofNat 64 (blk * (2 * len)) ∧
      e1 94 = BitVec.ofNat 64 (4 * zi) ∧
      (evalStoreWorldStmt [] prep e w).2 = w := by
    have hinv1 := dsaInv_preserved prep (by decide) e w hinv
    have h86_1 := (evalSW_preserves_unwritten [] 86 prep (by decide) e w).trans h86
    have h87_1 := (evalSW_preserves_unwritten [] 87 prep (by decide) e w).trans h87
    refine ⟨hinv1, h86_1, h87_1, ?_, ?_, by simp only [prep, evalStoreWorldStmt]⟩
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h91, h89]
      exact bv64_ofNat_mul blk (2 * len) (by omega) (by omega) (by omega)
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, h86, bv64_shl2_and1023 zi hzi]
  generalize hp1 : evalStoreWorldStmt [] prep e w = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hprep1 h89_prep
  dsimp only at hprep1 h89_prep
  rcases hprep1 with ⟨hinv1, h86_1, h87_1, h92_1, h94_1, hmem1⟩
  let e2 := updateSlot (updateSlot e1 95 (BitVec.ofNat 64 (fips204ZetaMont zi))) 86 (BitVec.ofNat 64 (zi + 1))
  have hstep2 :
      evalStoreWorldStmt [] (.binOp .add 86 86 5)
        (evalStoreWorldStmt [] (.load .ram .u32 95 29 94) e1 w1).1
        (evalStoreWorldStmt [] (.load .ram .u32 95 29 94) e1 w1).2 = (e2, w) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s5, hinv1.s29, h86_1, h94_1, hmem1,
      readU32_zext64_eq, hzeta zi hzi, bv64_ofNat_add zi 1 (by omega)]
    rfl
  dsimp only
  rw [hstep2]
  dsimp only
  rw [evalSW_forLoop_eq]
  have he2_87 : e2 87 = BitVec.ofNat 64 len := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h87_1]
  have he2_86 : e2 86 = BitVec.ofNat 64 (zi + 1) := by
    simp only [e2, updateSlot, beq_self_eq_true, ↓reduceIte]
  have he2_92 : e2 92 = BitVec.ofNat 64 (blk * (2 * len)) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h92_1]
  have he2_95 : e2 95 = BitVec.ofNat 64 ((fips204Zeta zi * (2 ^ 32)) % q) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rfl
  have hinv2 : DsaInv ctx io e2 :=
    dsaInv_update_fresh (dsaInv_update_fresh hinv1 (by decide)) (by decide)
  rw [he2_87, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  have hinner := dsaOp1Inner_iter ctx io hdisj (fips204Zeta zi) len (blk * (2 * len))
    0 len (by omega)
    (updateSlot e2 96 0#64) w
    (dsaInv_update_fresh hinv2 (by decide))
    ((updateSlot_ne (by decide)).trans he2_87)
    ((updateSlot_ne (by decide)).trans he2_92)
    ((updateSlot_ne (by decide)).trans he2_95)
    rfl hzeta hcan
  rcases hinner with ⟨hinv3, h86_3, h87_3, hzeta3, hpoly3, hcan3⟩
  refine ⟨hinv3, h86_3.trans ((updateSlot_ne (by decide)).trans he2_86), h87_3, ?_, hzeta3, hpoly3, hcan3⟩
  have h89_loop : (evalSWForIter (fun i e0 w0 =>
      let (e1, w1) := evalStoreWorldStmt [] dsaOp1InnerBody e0 w0
      (updateSlot e1 96 (i + 1#64), w1)) 0 len (updateSlot e2 96 0#64) w).1 89 =
      (evalStoreWorldStmt [] (.forLoop 87 96 dsaOp1InnerBody) e2 w).1 89 := by
    rw [evalSW_forLoop_eq, he2_87, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  rw [h89_loop, evalSW_preserves_unwritten [] 89 (.forLoop 87 96 dsaOp1InnerBody) (by decide)]
  simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact h89_prep

private theorem dsaOp1Blk_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat), zi + k ≤ 256 → (base + k) * (2 * len) ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 86 = BitVec.ofNat 64 zi →
      e 87 = BitVec.ofNat 64 len →
      e 89 = BitVec.ofNat 64 (2 * len) →
      e 91 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp1BlkBody e0 w0
        (updateSlot e1 91 (i + 1#64), w1)) base k e w
      let spec := fips204NttFwdBlks len zi (polyOfMem w.mem io) base k
      DsaInv ctx io res.1 ∧
      res.1 86 = BitVec.ofNat 64 spec.1 ∧
      res.1 87 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = spec.2 ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi _ _ e w hinv h86 h87 _ _ hzeta hcan
    exact ⟨hinv, h86, h87, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hzi hblkLim e w hinv h86 h87 h89 h91 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1BlkBody e w)
    rw [evalSWForIter_succ_body dsaOp1BlkBody 91 base k e w e1 w1 hstepEq]
    simp only [fips204NttFwdBlks]
    have hstepLim : (base + 1) * (2 * len) ≤ 256 := by
      have : base + 1 ≤ base + (k + 1) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right (2 * len) this) hblkLim
    have hstep := dsaOp1Blk_step ctx io hdisj len zi base hlenPos (by omega) hstepLim e w hinv h86 h87 h89 h91 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h86_1, h87_1, h89_1, hzeta1, hpoly1, hcan1⟩
    have hbaseLt : base < 256 := by
      have : base + 1 ≤ (base + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hnext91 : updateSlot e1 91 (BitVec.ofNat 64 base + 1#64) 91 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (zi + 1) (by omega) (by rw [show base + 1 + k = base + (k + 1) by omega]; exact hblkLim)
      (updateSlot e1 91 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h86_1)
      ((updateSlot_ne (by decide)).trans h87_1)
      ((updateSlot_ne (by decide)).trans h89_1)
      hnext91 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h86_2, h87_2, hzeta2, hpoly2, hcan2⟩
    rw [hpoly1] at h86_2 hpoly2
    exact ⟨hinv2, h86_2, h87_2, hzeta2, hpoly2, hcan2⟩

private theorem dsaOp1Stage_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024) :
    ∀ (stg k zi : Nat), stg + k ≤ 8 → zi = 2 ^ stg →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 86 = BitVec.ofNat 64 zi →
      e 87 = BitVec.ofNat 64 (128 / 2 ^ stg) →
      e 88 = BitVec.ofNat 64 stg →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp1StageBody e0 w0
        (updateSlot e1 88 (i + 1#64), w1)) stg k e w
      DsaInv ctx io res.1 ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = fips204NttFwdStages zi (128 / 2 ^ stg) (polyOfMem w.mem io) stg k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro stg k
  induction k generalizing stg with
  | zero =>
    intro zi _ _ e w hinv _ _ _ hzeta hcan
    exact ⟨hinv, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hlim hziEq e w hinv h86 h87 h88 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1StageBody e w)
    rw [evalSWForIter_succ_body dsaOp1StageBody 88 stg k e w e1 w1 hstepEq]
    simp only [fips204NttFwdStages]
    have hstgLt : stg < 8 := by omega
    have hpowLe128 : 2 ^ stg ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 7)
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
    have hziLim : zi + 2 ^ stg ≤ 256 := by omega
    have hstage :
        let p1 := evalStoreWorldStmt [] dsaOp1StageBody e w
        let blks := fips204NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)
        DsaInv ctx io p1.1 ∧
        p1.1 86 = BitVec.ofNat 64 blks.1 ∧
        p1.1 87 = BitVec.ofNat 64 (len / 2) ∧
        (∀ idx : Nat, idx < 256 → readU32Nat p1.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
        polyOfMem p1.2.mem io = blks.2 ∧
        PolyCanonical (polyOfMem p1.2.mem io) := by
      unfold dsaOp1StageBody
      rw [evalSW_pair_eq, evalSW_pair_eq]
      let eA := (evalStoreWorldStmt [] (.pair (.binOp .shl 89 87 5) (.binOp .shl 90 5 88)) e w).1
      have hinvA : DsaInv ctx io eA := dsaInv_preserved _ (by decide) e w hinv
      have h86A : eA 86 = BitVec.ofNat 64 zi :=
        (evalSW_preserves_unwritten [] 86 _ (by decide) e w).trans h86
      have h87A : eA 87 = BitVec.ofNat 64 len :=
        (evalSW_preserves_unwritten [] 87 _ (by decide) e w).trans h87
      have h89A : eA 89 = BitVec.ofNat 64 (2 * len) := by
        simp only [eA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h87]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len * 2 ^ 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * len < 2 ^ 64)]
        omega
      have h90A : eA 90 = BitVec.ofNat 64 (2 ^ stg) := by
        simp only [eA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h88]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : stg < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : stg < 64), Nat.one_mul,
            Nat.mod_eq_of_lt (by omega : 2 ^ stg < 2 ^ 64)]
      have hmemA : (evalStoreWorldStmt [] (.pair (.binOp .shl 89 87 5) (.binOp .shl 90 5 88)) e w).2 = w := by
        simp only [evalStoreWorldStmt]
      dsimp only
      rw [hmemA]
      have hloopB :
          let pB := evalStoreWorldStmt [] (.forLoop 90 91 dsaOp1BlkBody) eA w
          let blks := fips204NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)
          DsaInv ctx io pB.1 ∧
          pB.1 86 = BitVec.ofNat 64 blks.1 ∧
          pB.1 87 = BitVec.ofNat 64 len ∧
          (∀ idx : Nat, idx < 256 → readU32Nat pB.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
          polyOfMem pB.2.mem io = blks.2 ∧
          PolyCanonical (polyOfMem pB.2.mem io) := by
        dsimp only
        rw [evalSW_forLoop_eq, h90A, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ stg < 2 ^ 64)]
        exact dsaOp1Blk_iter ctx io hdisj len hlenPos 0 (2 ^ stg) zi hziLim (by rw [Nat.zero_add, h2len]; exact Nat.le_refl _)
          (updateSlot eA 91 0#64) w
          (dsaInv_update_fresh hinvA (by decide))
          ((updateSlot_ne (by decide)).trans h86A)
          ((updateSlot_ne (by decide)).trans h87A)
          ((updateSlot_ne (by decide)).trans h89A)
          rfl hzeta hcan
      obtain ⟨eB, wB, hpB⟩ := exists_prod_eq (evalStoreWorldStmt [] (.forLoop 90 91 dsaOp1BlkBody) eA w)
      rw [hpB] at hloopB ⊢
      dsimp only at hloopB ⊢
      rcases hloopB with ⟨hinvB, h86B, h87B, hzetaB, hpolyB, hcanB⟩
      refine ⟨dsaInv_preserved (.binOp .shr 87 87 5) (by decide) eB wB hinvB,
              (evalSW_preserves_unwritten [] 86 (.binOp .shr 87 87 5) (by decide) eB wB).trans h86B,
              ?_, hzetaB, hpolyB, hcanB⟩
      simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
        hinvB.s5, h87B]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.pow_one,
          Nat.mod_eq_of_lt (by omega : len / 2 < 2 ^ 64)]
    have hblksZi : ∀ (b m z0 : Nat) (p0 : PolyTree 8),
        (fips204NttFwdBlks len z0 p0 b m).1 = z0 + m := by
      intro b m
      induction m generalizing b with
      | zero => intro z0 _; simp [fips204NttFwdBlks]
      | succ m ihm =>
        intro z0 p0
        simp only [fips204NttFwdBlks]
        rw [ihm (b + 1) (z0 + 1)]; omega
    rw [hstepEq] at hstage
    dsimp only at hstage
    rcases hstage with ⟨hinv1, h86_1, h87_1, hzeta1, hpoly1, hcan1⟩
    have hziNext : (fips204NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)).1 = 2 ^ (stg + 1) := by
      rw [hblksZi, hziEq, Nat.pow_succ]; omega
    have hlenNext : len / 2 = 128 / 2 ^ (stg + 1) := by
      simp only [len, Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hnext88 : updateSlot e1 88 (BitVec.ofNat 64 stg + 1#64) 88 = BitVec.ofNat 64 (stg + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (stg + 1) (fips204NttFwdBlks len zi (polyOfMem w.mem io) 0 (2 ^ stg)).1
      (by omega) hziNext
      (updateSlot e1 88 (BitVec.ofNat 64 stg + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h86_1)
      ((updateSlot_ne (by decide)).trans (by rw [← hlenNext]; exact h87_1))
      hnext88 hzeta1 hcan1
    rcases hrec with ⟨hinv2, hzeta2, hpoly2, hcan2⟩
    refine ⟨hinv2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1, ← hlenNext]

private theorem evalSW_mainOps_op1 (e : SlotEnv) (w : World)
    (h38 : e 38 = 1#64) (h33 : e 33 = 1#64) (h34 : e 34 = 0#64)
    (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) :
    evalStoreWorldStmt [] dsaMainOps e w =
      evalStoreWorldStmt [] (.pair dsaTableBody dsaOp1Body) e w := by
  obtain ⟨et, wt, htabEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaTableBody e w)
  have htab : evalStoreWorldStmt [] (.ifNz 38 dsaTableBody .nop) e w = (et, wt) :=
    (evalSW_ifNz_true 38 dsaTableBody e w h38).trans htabEq
  have h33' : et 33 = 1#64 := by
    have h := (evalSW_preserves_unwritten [] 33 dsaTableBody (by decide) e w).trans h33
    rw [htabEq] at h; exact h
  have h34' : et 34 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 34 dsaTableBody (by decide) e w).trans h34
    rw [htabEq] at h; exact h
  have h35' : et 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 dsaTableBody (by decide) e w).trans h35
    rw [htabEq] at h; exact h
  have h36' : et 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 dsaTableBody (by decide) e w).trans h36
    rw [htabEq] at h; exact h
  have h37' : et 37 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 37 dsaTableBody (by decide) e w).trans h37
    rw [htabEq] at h; exact h
  obtain ⟨e1, w1, hop1Eq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp1Body et wt)
  have hop1 : evalStoreWorldStmt [] (.ifNz 33 dsaOp1Body .nop) et wt = (e1, w1) :=
    (evalSW_ifNz_true 33 dsaOp1Body et wt h33').trans hop1Eq
  have h34'' : e1 34 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 34 dsaOp1Body (by decide) et wt).trans h34'
    rw [hop1Eq] at h; exact h
  have h35'' : e1 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 dsaOp1Body (by decide) et wt).trans h35'
    rw [hop1Eq] at h; exact h
  have h36'' : e1 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 dsaOp1Body (by decide) et wt).trans h36'
    rw [hop1Eq] at h; exact h
  have h37'' : e1 37 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 37 dsaOp1Body (by decide) et wt).trans h37'
    rw [hop1Eq] at h; exact h
  have hLeft : evalStoreWorldStmt [] (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) e w = (e1, w1) := by
    unfold dsaIfTable dsaIfOp1 dsaIfOp2
    rw [evalSW_pair_step htab, evalSW_pair_step hop1,
        evalSW_ifNz_false 34 _ e1 w1 h34'']
  unfold dsaMainOps dsaIfOp3 dsaIfOp4 dsaIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 35 _ e1 w1 h35''),
      evalSW_pair_step (evalSW_ifNz_false 36 _ e1 w1 h36''),
      evalSW_ifNz_false 37 _ e1 w1 h37'',
      evalSW_pair_step htabEq, hop1Eq]

private theorem mlDsa87NttProg_op1_exact (ctx io arg : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (hf : PolyCanonical (polyOfMem mem io)) :
    let res := evalStoreWorldProg mlDsa87NttProg [] ctx io 1#64 arg mem
    res.1 = 0#64 ∧
    zetaMontOfMem res.2 (ctx + 1024#64) = fips204ZetaMontTree ∧
    polyOfMem res.2 io = fips204NttFwd (polyOfMem mem io) ∧
    PolyCanonical (polyOfMem res.2 io) := by
  dsimp only
  rw [evalSW_mldsaProg_split]
  have hp := dsaPrefixAll_eval ctx io 1#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io 1#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, _, _, h33, h34, h35, h36, h37, h38, hmem3⟩
  dsimp only at hinv3 h33 h34 h35 h36 h37 h38 hmem3 ⊢
  have h33' : e3 33 = 1#64 := h33.trans (by decide)
  have h34' : e3 34 = 0#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h37' : e3 37 = 0#64 := h37.trans (by decide)
  have h38' : e3 38 = 1#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op1 e3 w3 h38' h33' h34' h35' h36' h37']
  have htab := dsaTableBody_exact ctx io e3 w3 hinv3
  apply evalSW_pair_elim dsaTableBody dsaOp1Body e3 w3
    (fun et wt => DsaInv ctx io et ∧
      (∀ k : Nat, k < 256 → readU32Nat wt.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
      (∀ addr : BitVec 64, (∀ off : Nat, off < 2048 → addr ≠ ctx + BitVec.ofNat 64 off) → wt.mem addr = w3.mem addr))
    (fun eR wR => eR 32 = 0#64 ∧
      zetaMontOfMem wR.mem (ctx + 1024#64) = fips204ZetaMontTree ∧
      polyOfMem wR.mem io = fips204NttFwd (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
    htab
  intro et wt ⟨hinvT, hzetaT, houtT⟩
  have hpolyT : polyOfMem wt.mem io = polyOfMem mem io := by
    apply PolyTree.ext
    intro idx hidx
    rw [polyOfMem_get wt.mem io idx hidx, polyOfMem_get mem io idx hidx]
    unfold readU32Nat readU32
    have hbyte : ∀ j : Nat, j < 4 →
        wt.mem (io + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) =
        mem (io + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) := by
      intro j hj
      have hb := houtT (io + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j)
        (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (4 * idx + j) hoff (by omega)).symm)
      rw [hmem3] at hb; exact hb
    have hb0 := hbyte 0 (by decide); simp only [BitVec.add_zero] at hb0
    rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
  unfold dsaOp1Body
  rw [evalSW_pair_eq]
  let eInit := updateSlot (updateSlot et 86 1#64) 87 128#64
  have hinitEq : evalStoreWorldStmt [] (.pair (.copy 86 5) (.copy 87 15)) et wt = (eInit, wt) := by
    simp only [eInit, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinvT.s5, hinvT.s15]
  rw [hinitEq]
  dsimp only
  have hinvInit : DsaInv ctx io eInit :=
    dsaInv_update_fresh (dsaInv_update_fresh hinvT (by decide)) (by decide)
  apply evalSW_pair_elim (.forLoop 12 88 dsaOp1StageBody) (.copy 32 4) eInit wt
    (fun es ws => DsaInv ctx io es ∧
      (∀ idx : Nat, idx < 256 → readU32Nat ws.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem ws.mem io = fips204NttFwd (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem ws.mem io))
    (fun eR wR => eR 32 = 0#64 ∧
      zetaMontOfMem wR.mem (ctx + 1024#64) = fips204ZetaMontTree ∧
      polyOfMem wR.mem io = fips204NttFwd (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
  · refine evalSW_forLoop_elim 12 88 dsaOp1StageBody eInit wt 8 (by rw [hinvInit.s12]; rfl)
      (fun es ws => DsaInv ctx io es ∧
        (∀ idx : Nat, idx < 256 → readU32Nat ws.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
        polyOfMem ws.mem io = fips204NttFwd (polyOfMem mem io) ∧
        PolyCanonical (polyOfMem ws.mem io)) (fun n hn => ?_)
    have hstages := dsaOp1Stage_iter ctx io hdisj 0 n 1 (by omega) rfl
      (updateSlot eInit 88 0#64) wt
      (dsaInv_update_fresh hinvInit (by decide))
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
      rw [zetaMontOfMem_get _ _ idx hidx, hzetaS idx hidx]
      unfold fips204ZetaMontTree; rw [PolyTree.get_ofFn fips204ZetaMont 8 0 idx hidx, Nat.zero_add]
    · simp only [evalStoreWorldStmt]; exact hpolyS
    · simp only [evalStoreWorldStmt]; exact hcanS

/-- **Theorem (`mlDsa87Ntt_x86_bytes_nttFwd_eq`)**:
End-to-end universal algebraic-to-machine-byte equivalence for `op = 1` (NIST FIPS 204
Algorithm 41 Forward NTT + BitRev8 Montgomery zeta table generation) directly on the
verbatim 6,390-byte x86-64 binary `mlDsa87NttChunks.flatten`! -/
theorem mlDsa87Ntt_x86_bytes_nttFwd_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (hdisjBuf : DisjointSpan init.rdi 2048 init.rsi 1024)
    (hf : PolyCanonical (polyOfMem init.mem0 init.rsi))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        zetaMontOfMem post.mem (init.rdi + 1024#64) = fips204ZetaMontTree ∧
        polyOfMem post.mem init.rsi = fips204NttFwd (polyOfMem init.mem0 init.rsi) ∧
        PolyCanonical (polyOfMem post.mem init.rsi) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  intro havoc
  have hsound := mlDsa87Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop] at hrax hmemEq
  have hop1 := mlDsa87NttProg_op1_exact init.rdi init.rsi init.rcx init.mem0 hdisjBuf hf
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax]; exact hop1.1
  · rw [hmemEq]; exact hop1.2.1
  · rw [hmemEq]; exact hop1.2.2.1
  · rw [hmemEq]; exact hop1.2.2.2

/-! ### Universal Algebraic Equivalence of `op = 2` (FIPS 204 Algorithm 42 Inverse NTT) -/

private theorem dsaOp2Inner_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (z len start jOff : Nat)
    (hjl : start + jOff + len < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h124 : e 124 = BitVec.ofNat 64 len)
    (h130 : e 130 = BitVec.ofNat 64 start)
    (h133 : e 133 = BitVec.ofNat 64 ((z * (2 ^ 32)) % q))
    (h134 : e 134 = BitVec.ofNat 64 jOff)
    (hzeta : ∀ k : Nat, k < 256 → readU32Nat w.mem (ctx + 1024#64) k = fips204ZetaMont k)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] dsaOp2InnerBody e w
    let j := start + jOff
    let jl := j + len
    let (fj', fjl') := nttInvButterfly ((polyOfMem w.mem io).get j) ((polyOfMem w.mem io).get jl) z
    DsaInv ctx io res.1 ∧
    res.1 123 = e 123 ∧ res.1 124 = BitVec.ofNat 64 len ∧
    res.1 130 = BitVec.ofNat 64 start ∧ res.1 133 = BitVec.ofNat 64 ((z * (2 ^ 32)) % q) ∧
    (∀ k : Nat, k < 256 → readU32Nat res.2.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
    polyOfMem res.2.mem io = ((polyOfMem w.mem io).set j fj').set jl fjl' ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  have hinv' := dsaInv_preserved dsaOp2InnerBody (by decide) e w hinv
  have h123' := evalSW_preserves_unwritten [] 123 dsaOp2InnerBody (by decide) e w
  have h124' := (evalSW_preserves_unwritten [] 124 dsaOp2InnerBody (by decide) e w).trans h124
  have h130' := (evalSW_preserves_unwritten [] 130 dsaOp2InnerBody (by decide) e w).trans h130
  have h133' := (evalSW_preserves_unwritten [] 133 dsaOp2InnerBody (by decide) e w).trans h133
  let j := start + jOff
  let jl := j + len
  have hjLt : j < 256 := by omega
  have hjlLt : jl < 256 := by omega
  let fj := readU32Nat w.mem io j
  let fjl := readU32Nat w.mem io jl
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
  have hmemEq : (evalStoreWorldStmt [] dsaOp2InnerBody e w).2.mem =
      writeU32
        (writeU32 w.mem (io + BitVec.ofNat 64 (4 * j))
          (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 sumMod)))
        (io + BitVec.ofNat 64 (4 * jl))
        (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 prodMod)) := by
    unfold dsaOp2InnerBody
    rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
    have hinv1 := dsaInv_preserved dsaOp2InnerIdx (by decide) e w hinv
    have h133_1 := (evalSW_preserves_unwritten [] 133 dsaOp2InnerIdx (by decide) e w).trans h133
    have hIdx :
        let p1 := evalStoreWorldStmt [] dsaOp2InnerIdx e w
        p1.1 138 = BitVec.ofNat 64 (4 * j) ∧
        p1.1 140 = BitVec.ofNat 64 (4 * jl) ∧
        p1.2 = w := by
      simp only [dsaOp2InnerIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s6, hinv.s21, h124, h130, h134,
        bv64_ofNat_add start jOff (by omega), bv64_ofNat_add (start + jOff) len (by omega),
        bv64_shl2_and1023 (start + jOff) hjLt, bv64_shl2_and1023 (start + jOff + len) hjlLt]
      exact ⟨rfl, rfl, trivial⟩
    obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2InnerIdx e w)
    rw [hp1] at hinv1 h133_1 hIdx ⊢
    dsimp only at hinv1 h133_1 hIdx ⊢
    rcases hIdx with ⟨h138_1, h140_1, hw1⟩
    have hinv2 := dsaInv_preserved dsaOp2InnerLoadSum (by decide) e1 w1 hinv1
    have h133_2 := (evalSW_preserves_unwritten [] 133 dsaOp2InnerLoadSum (by decide) e1 w1).trans h133_1
    have h138_2 := (evalSW_preserves_unwritten [] 138 dsaOp2InnerLoadSum (by decide) e1 w1).trans h138_1
    have h140_2 := (evalSW_preserves_unwritten [] 140 dsaOp2InnerLoadSum (by decide) e1 w1).trans h140_1
    have hLS :
        let p2 := evalStoreWorldStmt [] dsaOp2InnerLoadSum e1 w1
        p2.1 141 = BitVec.ofNat 64 fj ∧
        p2.1 142 = BitVec.ofNat 64 fjl ∧
        p2.1 146 = BitVec.ofNat 64 sumMod ∧
        p2.2 = w := by
      simp only [dsaOp2InnerLoadSum, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv1.s1, hinv1.s22, h138_1, h140_1, hw1, readU32_zext64_eq]
      exact ⟨rfl, rfl, bvAddModQ_eq fj fjl hfjLt hfjlLt, trivial⟩
    obtain ⟨e2, w2, hp2⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2InnerLoadSum e1 w1)
    rw [hp2] at hinv2 h133_2 h138_2 h140_2 hLS ⊢
    dsimp only at hinv2 h133_2 h138_2 h140_2 hLS ⊢
    rcases hLS with ⟨h141_2, h142_2, h146_2, hw2⟩
    have hinv3 := dsaInv_preserved dsaOp2InnerDiff (by decide) e2 w2 hinv2
    have h133_3 := (evalSW_preserves_unwritten [] 133 dsaOp2InnerDiff (by decide) e2 w2).trans h133_2
    have h138_3 := (evalSW_preserves_unwritten [] 138 dsaOp2InnerDiff (by decide) e2 w2).trans h138_2
    have h140_3 := (evalSW_preserves_unwritten [] 140 dsaOp2InnerDiff (by decide) e2 w2).trans h140_2
    have h146_3 := (evalSW_preserves_unwritten [] 146 dsaOp2InnerDiff (by decide) e2 w2).trans h146_2
    have hDiff :
        let p3 := evalStoreWorldStmt [] dsaOp2InnerDiff e2 w2
        p3.1 151 = BitVec.ofNat 64 diffMod ∧ p3.2 = w := by
      simp only [dsaOp2InnerDiff, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv2.s22, h141_2, h142_2, hw2, bvSubModQ_eq fjl fj hfjlLt hfjLt]
      exact ⟨rfl, trivial⟩
    obtain ⟨e3, w3, hp3⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2InnerDiff e2 w2)
    rw [hp3] at hinv3 h133_3 h138_3 h140_3 h146_3 hDiff ⊢
    dsimp only at hinv3 h133_3 h138_3 h140_3 h146_3 hDiff ⊢
    rcases hDiff with ⟨h151_3, hw3⟩
    have hinv4 := dsaInv_preserved dsaOp2InnerMontA (by decide) e3 w3 hinv3
    have h138_4 := (evalSW_preserves_unwritten [] 138 dsaOp2InnerMontA (by decide) e3 w3).trans h138_3
    have h140_4 := (evalSW_preserves_unwritten [] 140 dsaOp2InnerMontA (by decide) e3 w3).trans h140_3
    have h146_4 := (evalSW_preserves_unwritten [] 146 dsaOp2InnerMontA (by decide) e3 w3).trans h146_3
    have hMA :
        let p4 := evalStoreWorldStmt [] dsaOp2InnerMontA e3 w3
        p4.1 156 = (BitVec.ofNat 64 ((z * (2 ^ 32)) % q) * BitVec.ofNat 64 diffMod) +
                   (((BitVec.ofNat 64 ((z * (2 ^ 32)) % q) * BitVec.ofNat 64 diffMod) * 4236238847#64) &&& 0xffffffff#64) * 8380417#64 ∧
        p4.2 = w := by
      simp only [dsaOp2InnerMontA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv3.s20, hinv3.s22, hinv3.s23, h133_3, h151_3, hw3]
      exact ⟨trivial, trivial⟩
    obtain ⟨e4, w4, hp4⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2InnerMontA e3 w3)
    rw [hp4] at hinv4 h138_4 h140_4 h146_4 hMA ⊢
    dsimp only at hinv4 h138_4 h140_4 h146_4 hMA ⊢
    rcases hMA with ⟨h156_4, hw4⟩
    simp only [dsaOp2InnerMontBStores, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv4.s1, hinv4.s13, hinv4.s22, h138_4, h140_4, h146_4, h156_4, hw4]
    change writeU32
      (writeU32 w.mem (io + BitVec.ofNat 64 (4 * j)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 sumMod)))
      (io + BitVec.ofNat 64 (4 * jl))
      (BitVec.extractLsb' 0 32 (bvMontReduce (BitVec.ofNat 64 ((z * (2 ^ 32)) % q) * BitVec.ofNat 64 diffMod))) = _
    rw [bvMontMul_eq z diffMod hdiffLt]
  have hzeta' : ∀ k : Nat, k < 256 →
      readU32Nat (evalStoreWorldStmt [] dsaOp2InnerBody e w).2.mem (ctx + 1024#64) k = fips204ZetaMont k := by
    rw [hmemEq]
    exact zetaMont_preserved_writeU32_io hdisj _ jl hjlLt _
      (zetaMont_preserved_writeU32_io hdisj _ j hjLt _ hzeta)
  have hpoly' : polyOfMem (evalStoreWorldStmt [] dsaOp2InnerBody e w).2.mem io =
      ((polyOfMem w.mem io).set j sumMod).set jl prodMod := by
    rw [hmemEq, polyOfMem_writeU32 _ io jl hjlLt _ (Nat.lt_trans hprodLt (by unfold q; decide)),
        polyOfMem_writeU32 _ io j hjLt _ (Nat.lt_trans hsumLt (by unfold q; decide))]
  have hcan' : PolyCanonical (polyOfMem (evalStoreWorldStmt [] dsaOp2InnerBody e w).2.mem io) := by
    rw [hpoly']
    exact polyCanonical_set (polyCanonical_set hcan hjLt hsumLt) hjlLt hprodLt
  dsimp only [nttInvButterfly]
  rw [hfjEq, hfjlEq]
  exact ⟨hinv', h123', h124', h130', h133', hzeta', hpoly', hcan'⟩

private theorem dsaOp2Inner_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (z len start : Nat) :
    ∀ (base k : Nat), start + base + k + len ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 124 = BitVec.ofNat 64 len →
      e 130 = BitVec.ofNat 64 start →
      e 133 = BitVec.ofNat 64 ((z * (2 ^ 32)) % q) →
      e 134 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp2InnerBody e0 w0
        (updateSlot e1 134 (i + 1#64), w1)) base k e w
      DsaInv ctx io res.1 ∧
      res.1 123 = e 123 ∧ res.1 124 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = fips204NttInvInner z len start (polyOfMem w.mem io) base k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv h124 _ _ _ hzeta hcan
    exact ⟨hinv, rfl, h124, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro hlim e w hinv h124 h130 h133 h134 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2InnerBody e w)
    rw [evalSWForIter_succ_body dsaOp2InnerBody 134 base k e w e1 w1 hstepEq]
    have hstep := dsaOp2Inner_step ctx io hdisj z len start base (by omega) e w hinv h124 h130 h133 h134 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h123_1, h124_1, h130_1, h133_1, hzeta1, hpoly1, hcan1⟩
    have hnext134 : updateSlot e1 134 (BitVec.ofNat 64 base + 1#64) 134 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 134 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h124_1)
      ((updateSlot_ne (by decide)).trans h130_1)
      ((updateSlot_ne (by decide)).trans h133_1)
      hnext134 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h123_2, h124_2, hzeta2, hpoly2, hcan2⟩
    have h123_mid : updateSlot e1 134 (BitVec.ofNat 64 base + 1#64) 123 = e 123 := by
      rw [updateSlot_ne (by decide)]; exact h123_1
    refine ⟨hinv2, h123_2.trans h123_mid, h124_2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1]; rfl

private theorem dsaOp2Blk_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (len zi blk : Nat)
    (hlenPos : 0 < len) (hziPos : 1 ≤ zi) (hzi : zi < 256) (hblk : (blk + 1) * (2 * len) ≤ 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h123 : e 123 = BitVec.ofNat 64 zi)
    (h124 : e 124 = BitVec.ofNat 64 len)
    (h126 : e 126 = BitVec.ofNat 64 (2 * len))
    (h129 : e 129 = BitVec.ofNat 64 blk)
    (hzeta : ∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] dsaOp2BlkBody e w
    DsaInv ctx io res.1 ∧
    res.1 123 = BitVec.ofNat 64 (zi - 1) ∧
    res.1 124 = BitVec.ofNat 64 len ∧
    res.1 126 = BitVec.ofNat 64 (2 * len) ∧
    (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
    polyOfMem res.2.mem io =
      fips204NttInvInner (fips204Zeta zi) len (blk * (2 * len)) (polyOfMem w.mem io) 0 len ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  unfold dsaOp2BlkBody
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  let prep := StoreWorldStmt.pair (.binOp .mul 130 129 126) (.pair (.binOp .shl 131 123 6) (.binOp .band 132 131 21))
  have hlenLt : len ≤ 128 := by
    have : 2 * len ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hblkLt : blk < 256 := by
    have : blk + 1 ≤ (blk + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hstart : blk * (2 * len) + 2 * len ≤ 256 := by
    have : (blk + 1) * (2 * len) = blk * (2 * len) + 2 * len := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h126_prep : (evalStoreWorldStmt [] prep e w).1 126 = BitVec.ofNat 64 (2 * len) :=
    (evalSW_preserves_unwritten [] 126 prep (by decide) e w).trans h126
  have hprep1 :
      let e1 := (evalStoreWorldStmt [] prep e w).1
      DsaInv ctx io e1 ∧
      e1 123 = BitVec.ofNat 64 zi ∧
      e1 124 = BitVec.ofNat 64 len ∧
      e1 130 = BitVec.ofNat 64 (blk * (2 * len)) ∧
      e1 132 = BitVec.ofNat 64 (4 * zi) ∧
      (evalStoreWorldStmt [] prep e w).2 = w := by
    have hinv1 := dsaInv_preserved prep (by decide) e w hinv
    have h123_1 := (evalSW_preserves_unwritten [] 123 prep (by decide) e w).trans h123
    have h124_1 := (evalSW_preserves_unwritten [] 124 prep (by decide) e w).trans h124
    refine ⟨hinv1, h123_1, h124_1, ?_, ?_, by simp only [prep, evalStoreWorldStmt]⟩
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h129, h126]
      exact bv64_ofNat_mul blk (2 * len) (by omega) (by omega) (by omega)
    · simp only [prep, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, h123, bv64_shl2_and1023 zi hzi]
  generalize hp1 : evalStoreWorldStmt [] prep e w = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hprep1 h126_prep
  dsimp only at hprep1 h126_prep
  rcases hprep1 with ⟨hinv1, h123_1, h124_1, h130_1, h132_1, hmem1⟩
  let e2 := updateSlot (updateSlot e1 133 (BitVec.ofNat 64 (fips204ZetaMont zi))) 123 (BitVec.ofNat 64 (zi - 1))
  have hstep2 :
      evalStoreWorldStmt [] (.binOp .sub 123 123 5)
        (evalStoreWorldStmt [] (.load .ram .u32 133 29 132) e1 w1).1
        (evalStoreWorldStmt [] (.load .ram .u32 133 29 132) e1 w1).2 = (e2, w) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s5, hinv1.s29, h123_1, h132_1, hmem1,
      readU32_zext64_eq, hzeta zi hzi, bv64_ofNat_sub zi 1 hziPos (by omega)]
    rfl
  dsimp only
  rw [hstep2]
  dsimp only
  rw [evalSW_forLoop_eq]
  have he2_124 : e2 124 = BitVec.ofNat 64 len := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h124_1]
  have he2_123 : e2 123 = BitVec.ofNat 64 (zi - 1) := by
    simp only [e2, updateSlot, beq_self_eq_true, ↓reduceIte]
  have he2_130 : e2 130 = BitVec.ofNat 64 (blk * (2 * len)) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h130_1]
  have he2_133 : e2 133 = BitVec.ofNat 64 ((fips204Zeta zi * (2 ^ 32)) % q) := by
    simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rfl
  have hinv2 : DsaInv ctx io e2 :=
    dsaInv_update_fresh (dsaInv_update_fresh hinv1 (by decide)) (by decide)
  rw [he2_124, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  have hinner := dsaOp2Inner_iter ctx io hdisj (fips204Zeta zi) len (blk * (2 * len))
    0 len (by omega)
    (updateSlot e2 134 0#64) w
    (dsaInv_update_fresh hinv2 (by decide))
    ((updateSlot_ne (by decide)).trans he2_124)
    ((updateSlot_ne (by decide)).trans he2_130)
    ((updateSlot_ne (by decide)).trans he2_133)
    rfl hzeta hcan
  rcases hinner with ⟨hinv3, h123_3, h124_3, hzeta3, hpoly3, hcan3⟩
  refine ⟨hinv3, h123_3.trans ((updateSlot_ne (by decide)).trans he2_123), h124_3, ?_, hzeta3, hpoly3, hcan3⟩
  have h126_loop : (evalSWForIter (fun i e0 w0 =>
      let (e1, w1) := evalStoreWorldStmt [] dsaOp2InnerBody e0 w0
      (updateSlot e1 134 (i + 1#64), w1)) 0 len (updateSlot e2 134 0#64) w).1 126 =
      (evalStoreWorldStmt [] (.forLoop 124 134 dsaOp2InnerBody) e2 w).1 126 := by
    rw [evalSW_forLoop_eq, he2_124, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  rw [h126_loop, evalSW_preserves_unwritten [] 126 (.forLoop 124 134 dsaOp2InnerBody) (by decide)]
  simp only [e2, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact h126_prep

private theorem dsaOp2Blk_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat), k ≤ zi → zi < 256 → (base + k) * (2 * len) ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 123 = BitVec.ofNat 64 zi →
      e 124 = BitVec.ofNat 64 len →
      e 126 = BitVec.ofNat 64 (2 * len) →
      e 129 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp2BlkBody e0 w0
        (updateSlot e1 129 (i + 1#64), w1)) base k e w
      let spec := fips204NttInvBlks len zi (polyOfMem w.mem io) base k
      DsaInv ctx io res.1 ∧
      res.1 123 = BitVec.ofNat 64 spec.1 ∧
      res.1 124 = BitVec.ofNat 64 len ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = spec.2 ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi _ _ _ e w hinv h123 h124 _ _ hzeta hcan
    exact ⟨hinv, h123, h124, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hkz hzi hblkLim e w hinv h123 h124 h126 h129 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2BlkBody e w)
    rw [evalSWForIter_succ_body dsaOp2BlkBody 129 base k e w e1 w1 hstepEq]
    simp only [fips204NttInvBlks]
    have hstepLim : (base + 1) * (2 * len) ≤ 256 := by
      have : base + 1 ≤ base + (k + 1) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right (2 * len) this) hblkLim
    have hstep := dsaOp2Blk_step ctx io hdisj len zi base hlenPos (by omega) hzi hstepLim e w hinv h123 h124 h126 h129 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, h123_1, h124_1, h126_1, hzeta1, hpoly1, hcan1⟩
    have hbaseLt : base < 256 := by
      have : base + 1 ≤ (base + 1) * (2 * len) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hnext129 : updateSlot e1 129 (BitVec.ofNat 64 base + 1#64) 129 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (zi - 1) (by omega) (by omega)
      (by rw [show base + 1 + k = base + (k + 1) by omega]; exact hblkLim)
      (updateSlot e1 129 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h123_1)
      ((updateSlot_ne (by decide)).trans h124_1)
      ((updateSlot_ne (by decide)).trans h126_1)
      hnext129 hzeta1 hcan1
    rcases hrec with ⟨hinv2, h123_2, h124_2, hzeta2, hpoly2, hcan2⟩
    rw [hpoly1] at h123_2 hpoly2
    exact ⟨hinv2, h123_2, h124_2, hzeta2, hpoly2, hcan2⟩

private theorem dsaOp2Stage_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024) :
    ∀ (stg k zi : Nat), stg + k ≤ 8 → (k > 0 → zi = 2 * 2 ^ (7 - stg) - 1) →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 123 = BitVec.ofNat 64 zi →
      e 124 = BitVec.ofNat 64 (2 ^ stg) →
      e 125 = BitVec.ofNat 64 stg →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp2StageBody e0 w0
        (updateSlot e1 125 (i + 1#64), w1)) stg k e w
      DsaInv ctx io res.1 ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = fips204NttInvStages zi (2 ^ stg) (polyOfMem w.mem io) stg k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro stg k
  induction k generalizing stg with
  | zero =>
    intro zi _ _ e w hinv _ _ _ hzeta hcan
    exact ⟨hinv, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro zi hlim hziEq e w hinv h123 h124 h125 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2StageBody e w)
    rw [evalSWForIter_succ_body dsaOp2StageBody 125 stg k e w e1 w1 hstepEq]
    simp only [fips204NttInvStages]
    have hstgLt : stg < 8 := by omega
    have hziVal : zi = 2 * 2 ^ (7 - stg) - 1 := hziEq (by omega)
    let len := 2 ^ stg
    let nBlks := 2 ^ (7 - stg)
    have hlenPos : 0 < len := Nat.two_pow_pos stg
    have hpowLe128 : len ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 7)
    have hnBlksPos : 0 < nBlks := Nat.two_pow_pos (7 - stg)
    have hnBlksLe128 : nBlks ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 - stg ≤ 7)
    have h256 : nBlks * (2 * len) = 256 := by
      calc nBlks * (2 * len)
          = 2 * (2 ^ (7 - stg) * 2 ^ stg) := Nat.mul_left_comm _ _ _
        _ = 2 * 2 ^ 7 := by rw [← Nat.pow_add, show 7 - stg + stg = 7 by omega]
        _ = 256 := by decide
    have hstage :
        let p1 := evalStoreWorldStmt [] dsaOp2StageBody e w
        let blks := fips204NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks
        DsaInv ctx io p1.1 ∧
        p1.1 123 = BitVec.ofNat 64 blks.1 ∧
        p1.1 124 = BitVec.ofNat 64 (2 * len) ∧
        (∀ idx : Nat, idx < 256 → readU32Nat p1.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
        polyOfMem p1.2.mem io = blks.2 ∧
        PolyCanonical (polyOfMem p1.2.mem io) := by
      unfold dsaOp2StageBody
      rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
      let sA := StoreWorldStmt.pair (.binOp .shl 126 124 5) (.binOp .sub 127 11 125)
      let eA := (evalStoreWorldStmt [] sA e w).1
      have hinvA : DsaInv ctx io eA := dsaInv_preserved sA (by decide) e w hinv
      have h123A : eA 123 = BitVec.ofNat 64 zi :=
        (evalSW_preserves_unwritten [] 123 sA (by decide) e w).trans h123
      have h124A : eA 124 = BitVec.ofNat 64 len :=
        (evalSW_preserves_unwritten [] 124 sA (by decide) e w).trans h124
      have h126A : eA 126 = BitVec.ofNat 64 (2 * len) := by
        simp only [eA, sA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h124]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len * 2 ^ 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * len < 2 ^ 64)]
        omega
      have h127A : eA 127 = BitVec.ofNat 64 (7 - stg) := by
        simp only [eA, sA, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s11, h125]
        exact bv64_ofNat_sub 7 stg (by omega) (by decide)
      have hmemA : (evalStoreWorldStmt [] sA e w).2 = w := by simp only [sA, evalStoreWorldStmt]
      dsimp only
      rw [hmemA]
      let eB := updateSlot eA 128 (BitVec.ofNat 64 nBlks)
      have hstepB : evalStoreWorldStmt [] (.binOp .shl 128 5 127) eA w = (eB, w) := by
        simp only [eB, evalStoreWorldStmt, evalScalarBinOp, hinvA.s5, h127A]
        congr 1; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : 7 - stg < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 7 - stg < 64), Nat.one_mul,
            Nat.mod_eq_of_lt (by omega : nBlks < 2 ^ 64)]
      rw [hstepB]
      dsimp only
      have hinvB : DsaInv ctx io eB := dsaInv_update_fresh hinvA (by decide)
      have hloopC :
          let pC := evalStoreWorldStmt [] (.forLoop 128 129 dsaOp2BlkBody) eB w
          let blks := fips204NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks
          DsaInv ctx io pC.1 ∧
          pC.1 123 = BitVec.ofNat 64 blks.1 ∧
          pC.1 124 = BitVec.ofNat 64 len ∧
          (∀ idx : Nat, idx < 256 → readU32Nat pC.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
          polyOfMem pC.2.mem io = blks.2 ∧
          PolyCanonical (polyOfMem pC.2.mem io) := by
        dsimp only
        rw [evalSW_forLoop_eq]
        have h128B : (eB 128).toNat = nBlks := by
          simp only [eB, updateSlot, beq_self_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h128B]
        exact dsaOp2Blk_iter ctx io hdisj len hlenPos 0 nBlks zi (by omega) (by omega)
          (by rw [Nat.zero_add, h256]; exact Nat.le_refl _)
          (updateSlot eB 129 0#64) w
          (dsaInv_update_fresh hinvB (by decide))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h123A))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h124A))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h126A))
          rfl hzeta hcan
      obtain ⟨eC, wC, hpC⟩ := exists_prod_eq (evalStoreWorldStmt [] (.forLoop 128 129 dsaOp2BlkBody) eB w)
      rw [hpC] at hloopC ⊢
      dsimp only at hloopC ⊢
      rcases hloopC with ⟨hinvC, h123C, h124C, hzetaC, hpolyC, hcanC⟩
      refine ⟨dsaInv_preserved (.binOp .shl 124 124 5) (by decide) eC wC hinvC,
              (evalSW_preserves_unwritten [] 123 (.binOp .shl 124 124 5) (by decide) eC wC).trans h123C,
              ?_, hzetaC, hpolyC, hcanC⟩
      simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
        hinvC.s5, h124C]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len * 2 ^ 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * len < 2 ^ 64)]
      omega
    have hblksZi : ∀ (b m z0 : Nat) (p0 : PolyTree 8),
        (fips204NttInvBlks len z0 p0 b m).1 = z0 - m := by
      intro b m
      induction m generalizing b with
      | zero => intro z0 _; simp [fips204NttInvBlks]
      | succ m ihm =>
        intro z0 p0
        simp only [fips204NttInvBlks]
        rw [ihm (b + 1) (z0 - 1)]; omega
    rw [hstepEq] at hstage
    dsimp only at hstage
    rcases hstage with ⟨hinv1, h123_1, h124_1, hzeta1, hpoly1, hcan1⟩
    have hziNext : k > 0 → (fips204NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks).1 = 2 * 2 ^ (7 - (stg + 1)) - 1 := by
      intro hkPos
      rw [hblksZi, hziVal]
      have hpow : 2 ^ (7 - stg) = 2 * 2 ^ (7 - (stg + 1)) := by
        have : 7 - stg = (7 - (stg + 1)) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      dsimp only [nBlks]; omega
    have hlenNext : 2 * len = 2 ^ (stg + 1) := by
      dsimp only [len]; rw [Nat.pow_succ]; omega
    have hnext125 : updateSlot e1 125 (BitVec.ofNat 64 stg + 1#64) 125 = BitVec.ofNat 64 (stg + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (stg + 1) (fips204NttInvBlks len zi (polyOfMem w.mem io) 0 nBlks).1
      (by omega) hziNext
      (updateSlot e1 125 (BitVec.ofNat 64 stg + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide))
      ((updateSlot_ne (by decide)).trans h123_1)
      ((updateSlot_ne (by decide)).trans (by rw [← hlenNext]; exact h124_1))
      hnext125 hzeta1 hcan1
    rcases hrec with ⟨hinv2, hzeta2, hpoly2, hcan2⟩
    refine ⟨hinv2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1, ← hlenNext]

private theorem dsaOp2Scale_step (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (fi : Nat) (hfi : fi < 256)
    (e : SlotEnv) (w : World) (hinv : DsaInv ctx io e)
    (h161 : e 161 = BitVec.ofNat 64 fi)
    (hzeta : ∀ k : Nat, k < 256 → readU32Nat w.mem (ctx + 1024#64) k = fips204ZetaMont k)
    (hcan : PolyCanonical (polyOfMem w.mem io)) :
    let res := evalStoreWorldStmt [] dsaOp2ScaleBody e w
    let sf := ((polyOfMem w.mem io).get fi * inv256) % q
    DsaInv ctx io res.1 ∧
    (∀ k : Nat, k < 256 → readU32Nat res.2.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
    polyOfMem res.2.mem io = (polyOfMem w.mem io).set fi sf ∧
    PolyCanonical (polyOfMem res.2.mem io) := by
  have hinv' := dsaInv_preserved dsaOp2ScaleBody (by decide) e w hinv
  let fv := readU32Nat w.mem io fi
  have hfvEq : (polyOfMem w.mem io).get fi = fv := polyOfMem_get w.mem io fi hfi
  have hfvLt : fv < q := by rw [← hfvEq]; exact hcan fi hfi
  let sf := (fv * inv256) % q
  have hsfLt : sf < q := Nat.mod_lt _ (by unfold q; decide)
  have hinvRVal : (16382#64 : BitVec 64) = BitVec.ofNat 64 ((inv256 * (2 ^ 32)) % q) := by
    unfold inv256 q; decide
  have hmemEq : (evalStoreWorldStmt [] dsaOp2ScaleBody e w).2.mem =
      writeU32 w.mem (io + BitVec.ofNat 64 (4 * fi))
        (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 sf)) := by
    unfold dsaOp2ScaleBody
    rw [evalSW_pair_eq]
    have hinv1 := dsaInv_preserved dsaOp2ScaleLoadA (by decide) e w hinv
    have hLA :
        let p1 := evalStoreWorldStmt [] dsaOp2ScaleLoadA e w
        p1.1 163 = BitVec.ofNat 64 (4 * fi) ∧
        p1.1 169 = (BitVec.ofNat 64 fv * 16382#64) +
                   (((BitVec.ofNat 64 fv * 16382#64) * 4236238847#64) &&& 0xffffffff#64) * 8380417#64 ∧
        p1.2 = w := by
      simp only [dsaOp2ScaleLoadA, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s1, hinv.s6, hinv.s20, hinv.s21, hinv.s22, hinv.s23, hinv.s27, h161,
        bv64_shl2_and1023 fi hfi, readU32_zext64_eq]
      exact ⟨trivial, rfl, trivial⟩
    obtain ⟨e1, w1, hp1⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2ScaleLoadA e w)
    rw [hp1] at hinv1 hLA ⊢
    dsimp only at hinv1 hLA ⊢
    rcases hLA with ⟨h163_1, h169_1, hw1⟩
    simp only [dsaOp2ScaleFinStore, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv1.s1, hinv1.s13, hinv1.s22, h163_1, h169_1, hw1]
    change writeU32 w.mem (io + BitVec.ofNat 64 (4 * fi))
      (BitVec.extractLsb' 0 32 (bvMontReduce (BitVec.ofNat 64 fv * 16382#64))) = _
    rw [hinvRVal, bvMontMul_comm_eq fv inv256 hfvLt]
  have hzeta' : ∀ k : Nat, k < 256 →
      readU32Nat (evalStoreWorldStmt [] dsaOp2ScaleBody e w).2.mem (ctx + 1024#64) k = fips204ZetaMont k := by
    rw [hmemEq]; exact zetaMont_preserved_writeU32_io hdisj _ fi hfi _ hzeta
  have hpoly' : polyOfMem (evalStoreWorldStmt [] dsaOp2ScaleBody e w).2.mem io =
      (polyOfMem w.mem io).set fi sf := by
    rw [hmemEq, polyOfMem_writeU32 _ io fi hfi _ (Nat.lt_trans hsfLt (by unfold q; decide))]
  have hcan' : PolyCanonical (polyOfMem (evalStoreWorldStmt [] dsaOp2ScaleBody e w).2.mem io) := by
    rw [hpoly']; exact polyCanonical_set hcan hfi hsfLt
  rw [hfvEq]
  exact ⟨hinv', hzeta', hpoly', hcan'⟩

private theorem dsaOp2Scale_iter (ctx io : BitVec 64)
    (hdisj : DisjointSpan ctx 2048 io 1024) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      DsaInv ctx io e →
      e 161 = BitVec.ofNat 64 base →
      (∀ idx : Nat, idx < 256 → readU32Nat w.mem (ctx + 1024#64) idx = fips204ZetaMont idx) →
      PolyCanonical (polyOfMem w.mem io) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] dsaOp2ScaleBody e0 w0
        (updateSlot e1 161 (i + 1#64), w1)) base k e w
      DsaInv ctx io res.1 ∧
      (∀ idx : Nat, idx < 256 → readU32Nat res.2.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem res.2.mem io = fips204NttInvScale (polyOfMem w.mem io) base k ∧
      PolyCanonical (polyOfMem res.2.mem io) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro _ e w hinv _ hzeta hcan
    exact ⟨hinv, hzeta, rfl, hcan⟩
  | succ k ih =>
    intro hlim e w hinv h161 hzeta hcan
    dsimp only
    obtain ⟨e1, w1, hstepEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2ScaleBody e w)
    rw [evalSWForIter_succ_body dsaOp2ScaleBody 161 base k e w e1 w1 hstepEq]
    have hstep := dsaOp2Scale_step ctx io hdisj base (by omega) e w hinv h161 hzeta hcan
    rw [hstepEq] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hinv1, hzeta1, hpoly1, hcan1⟩
    have hnext161 : updateSlot e1 161 (BitVec.ofNat 64 base + 1#64) 161 = BitVec.ofNat 64 (base + 1) := by
      rw [updateSlot_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrec := ih (base + 1) (by omega)
      (updateSlot e1 161 (BitVec.ofNat 64 base + 1#64)) w1
      (dsaInv_update_fresh hinv1 (by decide)) hnext161 hzeta1 hcan1
    rcases hrec with ⟨hinv2, hzeta2, hpoly2, hcan2⟩
    refine ⟨hinv2, hzeta2, ?_, hcan2⟩
    rw [hpoly2, hpoly1]; rfl

private theorem evalSW_mainOps_op2 (e : SlotEnv) (w : World)
    (h38 : e 38 = 1#64) (h33 : e 33 = 0#64) (h34 : e 34 = 1#64)
    (h35 : e 35 = 0#64) (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) :
    evalStoreWorldStmt [] dsaMainOps e w =
      evalStoreWorldStmt [] (.pair dsaTableBody dsaOp2Body) e w := by
  obtain ⟨et, wt, htabEq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaTableBody e w)
  have htab : evalStoreWorldStmt [] (.ifNz 38 dsaTableBody .nop) e w = (et, wt) :=
    (evalSW_ifNz_true 38 dsaTableBody e w h38).trans htabEq
  have h33' : et 33 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 33 dsaTableBody (by decide) e w).trans h33
    rw [htabEq] at h; exact h
  have h34' : et 34 = 1#64 := by
    have h := (evalSW_preserves_unwritten [] 34 dsaTableBody (by decide) e w).trans h34
    rw [htabEq] at h; exact h
  have h35' : et 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 dsaTableBody (by decide) e w).trans h35
    rw [htabEq] at h; exact h
  have h36' : et 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 dsaTableBody (by decide) e w).trans h36
    rw [htabEq] at h; exact h
  have h37' : et 37 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 37 dsaTableBody (by decide) e w).trans h37
    rw [htabEq] at h; exact h
  obtain ⟨e2, w2, hop2Eq⟩ := exists_prod_eq (evalStoreWorldStmt [] dsaOp2Body et wt)
  have hop2 : evalStoreWorldStmt [] (.ifNz 34 dsaOp2Body .nop) et wt = (e2, w2) :=
    (evalSW_ifNz_true 34 dsaOp2Body et wt h34').trans hop2Eq
  have h35'' : e2 35 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 35 dsaOp2Body (by decide) et wt).trans h35'
    rw [hop2Eq] at h; exact h
  have h36'' : e2 36 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 36 dsaOp2Body (by decide) et wt).trans h36'
    rw [hop2Eq] at h; exact h
  have h37'' : e2 37 = 0#64 := by
    have h := (evalSW_preserves_unwritten [] 37 dsaOp2Body (by decide) et wt).trans h37'
    rw [hop2Eq] at h; exact h
  have hLeft : evalStoreWorldStmt [] (.pair dsaIfTable (.pair dsaIfOp1 dsaIfOp2)) e w = (e2, w2) := by
    unfold dsaIfTable dsaIfOp1 dsaIfOp2
    rw [evalSW_pair_step htab, evalSW_pair_step (evalSW_ifNz_false 33 _ et wt h33'), hop2]
  unfold dsaMainOps dsaIfOp3 dsaIfOp4 dsaIfOp5
  rw [evalSW_pair_step hLeft,
      evalSW_pair_step (evalSW_ifNz_false 35 _ e2 w2 h35''),
      evalSW_pair_step (evalSW_ifNz_false 36 _ e2 w2 h36''),
      evalSW_ifNz_false 37 _ e2 w2 h37'',
      evalSW_pair_step htabEq, hop2Eq]

private theorem mlDsa87NttProg_op2_exact (ctx io arg : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan ctx 2048 io 1024)
    (hf : PolyCanonical (polyOfMem mem io)) :
    let res := evalStoreWorldProg mlDsa87NttProg [] ctx io 2#64 arg mem
    res.1 = 0#64 ∧
    zetaMontOfMem res.2 (ctx + 1024#64) = fips204ZetaMontTree ∧
    polyOfMem res.2 io = fips204NttInv (polyOfMem mem io) ∧
    PolyCanonical (polyOfMem res.2 io) := by
  dsimp only
  rw [evalSW_mldsaProg_split]
  have hp := dsaPrefixAll_eval ctx io 2#64 arg mem
  generalize hp3 : evalStoreWorldStmt [] dsaPrefixAll (initSlotEnv ctx io 2#64 arg) { mem := mem } = p3
  rw [hp3] at hp
  rcases p3 with ⟨e3, w3⟩
  rcases hp with ⟨hinv3, _, _, h33, h34, h35, h36, h37, h38, hmem3⟩
  dsimp only at hinv3 h33 h34 h35 h36 h37 h38 hmem3 ⊢
  have h33' : e3 33 = 0#64 := h33.trans (by decide)
  have h34' : e3 34 = 1#64 := h34.trans (by decide)
  have h35' : e3 35 = 0#64 := h35.trans (by decide)
  have h36' : e3 36 = 0#64 := h36.trans (by decide)
  have h37' : e3 37 = 0#64 := h37.trans (by decide)
  have h38' : e3 38 = 1#64 := h38.trans (by decide)
  rw [evalSW_mainOps_op2 e3 w3 h38' h33' h34' h35' h36' h37']
  have htab := dsaTableBody_exact ctx io e3 w3 hinv3
  apply evalSW_pair_elim dsaTableBody dsaOp2Body e3 w3
    (fun et wt => DsaInv ctx io et ∧
      (∀ k : Nat, k < 256 → readU32Nat wt.mem (ctx + 1024#64) k = fips204ZetaMont k) ∧
      (∀ addr : BitVec 64, (∀ off : Nat, off < 2048 → addr ≠ ctx + BitVec.ofNat 64 off) → wt.mem addr = w3.mem addr))
    (fun eR wR => eR 32 = 0#64 ∧
      zetaMontOfMem wR.mem (ctx + 1024#64) = fips204ZetaMontTree ∧
      polyOfMem wR.mem io = fips204NttInv (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
    htab
  intro et wt ⟨hinvT, hzetaT, houtT⟩
  have hpolyT : polyOfMem wt.mem io = polyOfMem mem io := by
    apply PolyTree.ext
    intro idx hidx
    rw [polyOfMem_get wt.mem io idx hidx, polyOfMem_get mem io idx hidx]
    unfold readU32Nat readU32
    have hbyte : ∀ j : Nat, j < 4 →
        wt.mem (io + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) =
        mem (io + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j) := by
      intro j hj
      have hb := houtT (io + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 j)
        (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (4 * idx + j) hoff (by omega)).symm)
      rw [hmem3] at hb; exact hb
    have hb0 := hbyte 0 (by decide); simp only [BitVec.add_zero] at hb0
    rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
  unfold dsaOp2Body
  rw [evalSW_pair_eq]
  let eInit := updateSlot (updateSlot et 123 255#64) 124 1#64
  have hinitEq : evalStoreWorldStmt [] (.pair (.copy 123 16) (.copy 124 5)) et wt = (eInit, wt) := by
    simp only [eInit, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinvT.s16, hinvT.s5]
  rw [hinitEq]
  dsimp only
  have hinvInit : DsaInv ctx io eInit :=
    dsaInv_update_fresh (dsaInv_update_fresh hinvT (by decide)) (by decide)
  apply evalSW_pair_elim (.forLoop 12 125 dsaOp2StageBody) (.pair (.forLoop 17 161 dsaOp2ScaleBody) (.copy 32 4)) eInit wt
    (fun es ws => DsaInv ctx io es ∧
      (∀ idx : Nat, idx < 256 → readU32Nat ws.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
      polyOfMem ws.mem io = fips204NttInvStages 255 1 (polyOfMem mem io) 0 8 ∧
      PolyCanonical (polyOfMem ws.mem io))
    (fun eR wR => eR 32 = 0#64 ∧
      zetaMontOfMem wR.mem (ctx + 1024#64) = fips204ZetaMontTree ∧
      polyOfMem wR.mem io = fips204NttInv (polyOfMem mem io) ∧
      PolyCanonical (polyOfMem wR.mem io))
  · refine evalSW_forLoop_elim 12 125 dsaOp2StageBody eInit wt 8 (by rw [hinvInit.s12]; rfl)
      (fun es ws => DsaInv ctx io es ∧
        (∀ idx : Nat, idx < 256 → readU32Nat ws.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
        polyOfMem ws.mem io = fips204NttInvStages 255 1 (polyOfMem mem io) 0 8 ∧
        PolyCanonical (polyOfMem ws.mem io)) (fun n hn => ?_)
    have hstages := dsaOp2Stage_iter ctx io hdisj 0 n 255 (by omega) (fun _ => by decide)
      (updateSlot eInit 125 0#64) wt
      (dsaInv_update_fresh hinvInit (by decide))
      rfl rfl rfl hzetaT (by rw [hpolyT]; exact hf)
    rcases hstages with ⟨hinvS, hzetaS, hpolyS, hcanS⟩
    rw [hpolyT, show 2 ^ 0 = 1 from rfl] at hpolyS
    refine ⟨hinvS, hzetaS, ?_, hcanS⟩
    rw [hpolyS, hn]
  · intro es ws ⟨hinvS, hzetaS, hpolyS, hcanS⟩
    apply evalSW_pair_elim (.forLoop 17 161 dsaOp2ScaleBody) (.copy 32 4) es ws
      (fun ec wc => DsaInv ctx io ec ∧
        (∀ idx : Nat, idx < 256 → readU32Nat wc.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
        polyOfMem wc.mem io = fips204NttInv (polyOfMem mem io) ∧
        PolyCanonical (polyOfMem wc.mem io))
      (fun eR wR => eR 32 = 0#64 ∧
        zetaMontOfMem wR.mem (ctx + 1024#64) = fips204ZetaMontTree ∧
        polyOfMem wR.mem io = fips204NttInv (polyOfMem mem io) ∧
        PolyCanonical (polyOfMem wR.mem io))
    · refine evalSW_forLoop_elim 17 161 dsaOp2ScaleBody es ws 256 (by rw [hinvS.s17]; rfl)
        (fun ec wc => DsaInv ctx io ec ∧
          (∀ idx : Nat, idx < 256 → readU32Nat wc.mem (ctx + 1024#64) idx = fips204ZetaMont idx) ∧
          polyOfMem wc.mem io = fips204NttInv (polyOfMem mem io) ∧
          PolyCanonical (polyOfMem wc.mem io)) (fun n hn => ?_)
      have hscale := dsaOp2Scale_iter ctx io hdisj 0 n (by omega)
        (updateSlot es 161 0#64) ws
        (dsaInv_update_fresh hinvS (by decide))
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
        rw [zetaMontOfMem_get _ _ idx hidx, hzetaC idx hidx]
        unfold fips204ZetaMontTree; rw [PolyTree.get_ofFn fips204ZetaMont 8 0 idx hidx, Nat.zero_add]
      · simp only [evalStoreWorldStmt]; exact hpolyC
      · simp only [evalStoreWorldStmt]; exact hcanC

/-- **Theorem (`mlDsa87Ntt_x86_bytes_nttInv_eq`)**:
End-to-end universal algebraic-to-machine-byte equivalence for `op = 2` (NIST FIPS 204
Algorithm 42 Inverse NTT + `256^{-1} = 8347681` scaling + BitRev8 Montgomery zeta table
generation) directly on the verbatim 6,390-byte x86-64 binary `mlDsa87NttChunks.flatten`! -/
theorem mlDsa87Ntt_x86_bytes_nttInv_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (hdisjBuf : DisjointSpan init.rdi 2048 init.rsi 1024)
    (hf : PolyCanonical (polyOfMem init.mem0 init.rsi))
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1688 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87NttProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        zetaMontOfMem post.mem (init.rdi + 1024#64) = fips204ZetaMontTree ∧
        polyOfMem post.mem init.rsi = fips204NttInv (polyOfMem init.mem0 init.rsi) ∧
        PolyCanonical (polyOfMem post.mem init.rsi) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1688 := by
  intro havoc
  have hsound := mlDsa87Ntt_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop] at hrax hmemEq
  have hop2 := mlDsa87NttProg_op2_exact init.rdi init.rsi init.rcx init.mem0 hdisjBuf hf
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · rw [hrax]; exact hop2.1
  · rw [hmemEq]; exact hop2.2.1
  · rw [hmemEq]; exact hop2.2.2.1
  · rw [hmemEq]; exact hop2.2.2.2


/-! ============================================================================
    SECTION 8: Universal `INTT(NTT(f)) = f` Across All `8380417^256` Canonical
               Polynomials, 4-Call Convolution Theorem Directly on the 6,390 B
               x86-64 Binary, & Constructive `NobleNonVacuous` Witnesses
    ============================================================================ -/

private theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

private def fastPowModQ (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    let half := fastPowModQ b fuel (e / 2)
    let sq := (half * half) % q
    if e % 2 = 0 then sq else (sq * b) % q

private theorem fastPowModQ_eq_powModQ (b : Nat) :
    ∀ (fuel e : Nat), e < 2 ^ fuel → fastPowModQ b fuel e = powModQ b e
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; rfl
  | fuel + 1, e, he => by
    simp only [fastPowModQ]
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    have hhalf : e / 2 < 2 ^ fuel := by omega
    rw [fastPowModQ_eq_powModQ b fuel (e / 2) hhalf, ← powModQ_add b (e / 2) (e / 2)]
    by_cases hev : e % 2 = 0
    · rw [ite_true_of hev, show e / 2 + e / 2 = e by omega]
    · have hodd : (e / 2 + e / 2) + 1 = e := by omega
      rw [ite_false_of hev]
      exact congrArg (powModQ b) hodd

private theorem bitRev8_lt_256 (k : Nat) : bitRev8 k < 256 := by
  unfold bitRev8
  have h0 : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 : (k / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : (k / 4) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : (k / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h4 : (k / 16) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h5 : (k / 32) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h6 : (k / 64) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h7 : (k / 128) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private def strictFwdStageZ (zt : PolyTree 8) (stg : Nat) (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i =>
    if i % (2 * (128 / 2 ^ stg)) < 128 / 2 ^ stg then
      (nttFwdButterfly (p.get i) (p.get (i + 128 / 2 ^ stg))
        (zt.get (2 ^ stg + i / (2 * (128 / 2 ^ stg))))).1
    else
      (nttFwdButterfly (p.get (i - 128 / 2 ^ stg)) (p.get i)
        (zt.get (2 ^ stg + i / (2 * (128 / 2 ^ stg))))).2) 0 8

private def strictInvStageZ (zt : PolyTree 8) (stg : Nat) (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i =>
    if i % (2 * (2 ^ stg)) < 2 ^ stg then
      (nttInvButterfly (p.get i) (p.get (i + 2 ^ stg))
        (zt.get (2 * 2 ^ (7 - stg) - 1 - i / (2 * (2 ^ stg))))).1
    else
      (nttInvButterfly (p.get (i - 2 ^ stg)) (p.get i)
        (zt.get (2 * 2 ^ (7 - stg) - 1 - i / (2 * (2 ^ stg))))).2) 0 8

private def strictScale (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i => (p.get i * inv256) % q) 0 8

private def strictMul (f g : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i => (f.get i * g.get i) % q) 0 8

private def polyScale (c : Nat) (p : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun i => (c * p.get i) % q) 0 8

private theorem fips204ZetaTree_get (k : Nat) (hk : k < 256) :
    fips204ZetaTree.get k = fips204Zeta k := by
  unfold fips204ZetaTree
  rw [PolyTree.get_ofFn fips204Zeta 8 0 k hk, Nat.zero_add]

private theorem fips204NttFwdInner_get (z len start : Nat) :
    ∀ (base k : Nat) (p : PolyTree 8), start + base + k + len ≤ 256 → base + k ≤ len →
    ∀ idx : Nat, idx < 256 →
      (fips204NttFwdInner z len start p base k).get idx =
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
    simp only [fips204NttFwdInner]
    rw [ite_false_of (by omega), ite_false_of (by omega)]
  | succ k ih =>
    intro p hlim hbk idx hidx
    simp only [fips204NttFwdInner]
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

private theorem fips204NttFwdBlks_get (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat) (p : PolyTree 8), (base + k) * (2 * len) ≤ 256 →
    (fips204NttFwdBlks len zi p base k).1 = zi + k ∧
    ∀ idx : Nat, idx < 256 →
      (fips204NttFwdBlks len zi p base k).2.get idx =
        if base * (2 * len) ≤ idx ∧ idx < (base + k) * (2 * len) then
          if idx % (2 * len) < len then
            (nttFwdButterfly (p.get idx) (p.get (idx + len)) (fips204Zeta (zi + (idx / (2 * len) - base)))).1
          else
            (nttFwdButterfly (p.get (idx - len)) (p.get idx) (fips204Zeta (zi + (idx / (2 * len) - base)))).2
        else p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi p _
    refine ⟨by simp [fips204NttFwdBlks], fun idx _ => ?_⟩
    simp only [fips204NttFwdBlks, Nat.add_zero]
    rw [ite_false_of (by omega)]
  | succ k ih =>
    intro zi p hlim
    simp only [fips204NttFwdBlks]
    have hstepLim : base * (2 * len) + 0 + len + len ≤ 256 := by
      have h1 : (base + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    let p1 := fips204NttFwdInner (fips204Zeta zi) len (base * (2 * len)) p 0 len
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
        rw [fips204NttFwdInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) m hm]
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
      rw [fips204NttFwdInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) idx hidx]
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

private theorem fips204NttFwdBlks_eq_strict (stg : Nat) (hstg : stg < 8) (p : PolyTree 8) :
    (fips204NttFwdBlks (128 / 2 ^ stg) (2 ^ stg) p 0 (2 ^ stg)).1 = 2 ^ (stg + 1) ∧
    (fips204NttFwdBlks (128 / 2 ^ stg) (2 ^ stg) p 0 (2 ^ stg)).2 = strictFwdStageZ fips204ZetaTree stg p := by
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
  have hget := fips204NttFwdBlks_get (128 / 2 ^ stg) hlenPos 0 (2 ^ stg) (2 ^ stg) p (by rw [h256]; exact Nat.le_refl _)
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
  have hpowLe128 : 2 ^ stg ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 7)
  rw [fips204ZetaTree_get _ (by omega)]

private theorem fips204NttFwdStages_step (zi len zi' len' stg k : Nat) (hstg : stg < 8)
    (hzi : zi = 2 ^ stg) (hlen : len = 128 / 2 ^ stg)
    (hzi' : 2 ^ (stg + 1) = zi') (hlen' : len / 2 = len') (p : PolyTree 8) :
    fips204NttFwdStages zi len p stg (k + 1) =
      fips204NttFwdStages zi' len' (strictFwdStageZ fips204ZetaTree stg p) (stg + 1) k := by
  subst hzi; subst hlen; subst hzi'; subst hlen'
  have hs := fips204NttFwdBlks_eq_strict stg hstg p
  conv => lhs; unfold fips204NttFwdStages
  dsimp only
  rw [hs.1, hs.2]

private theorem fips204NttFwd_eq_strict (p : PolyTree 8) :
    fips204NttFwd p =
      strictFwdStageZ fips204ZetaTree 7 (strictFwdStageZ fips204ZetaTree 6
        (strictFwdStageZ fips204ZetaTree 5 (strictFwdStageZ fips204ZetaTree 4
          (strictFwdStageZ fips204ZetaTree 3 (strictFwdStageZ fips204ZetaTree 2
            (strictFwdStageZ fips204ZetaTree 1 (strictFwdStageZ fips204ZetaTree 0 p))))))) := by
  unfold fips204NttFwd
  refine (fips204NttFwdStages_step 1 128 2 64 0 7 (by decide) rfl rfl rfl rfl p).trans ?_
  refine (fips204NttFwdStages_step 2 64 4 32 1 6 (by decide) rfl rfl rfl rfl _).trans ?_
  refine (fips204NttFwdStages_step 4 32 8 16 2 5 (by decide) rfl rfl rfl rfl _).trans ?_
  refine (fips204NttFwdStages_step 8 16 16 8 3 4 (by decide) rfl rfl rfl rfl _).trans ?_
  refine (fips204NttFwdStages_step 16 8 32 4 4 3 (by decide) rfl rfl rfl rfl _).trans ?_
  refine (fips204NttFwdStages_step 32 4 64 2 5 2 (by decide) rfl rfl rfl rfl _).trans ?_
  refine (fips204NttFwdStages_step 64 2 128 1 6 1 (by decide) rfl rfl rfl rfl _).trans ?_
  exact fips204NttFwdStages_step 128 1 256 0 7 0 (by decide) rfl rfl rfl rfl _

private theorem fips204NttInvInner_get (z len start : Nat) :
    ∀ (base k : Nat) (p : PolyTree 8), start + base + k + len ≤ 256 → base + k ≤ len →
    ∀ idx : Nat, idx < 256 →
      (fips204NttInvInner z len start p base k).get idx =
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
    simp only [fips204NttInvInner]
    rw [ite_false_of (by omega), ite_false_of (by omega)]
  | succ k ih =>
    intro p hlim hbk idx hidx
    simp only [fips204NttInvInner]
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

private theorem fips204NttInvBlks_get (len : Nat) (hlenPos : 0 < len) :
    ∀ (base k zi : Nat) (p : PolyTree 8), k ≤ zi → (base + k) * (2 * len) ≤ 256 →
    (fips204NttInvBlks len zi p base k).1 = zi - k ∧
    ∀ idx : Nat, idx < 256 →
      (fips204NttInvBlks len zi p base k).2.get idx =
        if base * (2 * len) ≤ idx ∧ idx < (base + k) * (2 * len) then
          if idx % (2 * len) < len then
            (nttInvButterfly (p.get idx) (p.get (idx + len)) (fips204Zeta (zi - (idx / (2 * len) - base)))).1
          else
            (nttInvButterfly (p.get (idx - len)) (p.get idx) (fips204Zeta (zi - (idx / (2 * len) - base)))).2
        else p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro zi p _ _
    refine ⟨by simp [fips204NttInvBlks], fun idx _ => ?_⟩
    simp only [fips204NttInvBlks, Nat.add_zero]
    rw [ite_false_of (by omega)]
  | succ k ih =>
    intro zi p hkz hlim
    simp only [fips204NttInvBlks]
    have hstepLim : base * (2 * len) + 0 + len + len ≤ 256 := by
      have h1 : (base + 1) * (2 * len) ≤ (base + (k + 1)) * (2 * len) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    let p1 := fips204NttInvInner (fips204Zeta zi) len (base * (2 * len)) p 0 len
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
        rw [fips204NttInvInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) m hm]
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
      rw [fips204NttInvInner_get _ len (base * (2 * len)) 0 len p hstepLim (by omega) idx hidx]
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

private theorem fips204NttInvBlks_eq_strict (stg : Nat) (hstg : stg < 8) (p : PolyTree 8) :
    (fips204NttInvBlks (2 ^ stg) (2 * 2 ^ (7 - stg) - 1) p 0 (2 ^ (7 - stg))).1 = 2 ^ (7 - stg) - 1 ∧
    (fips204NttInvBlks (2 ^ stg) (2 * 2 ^ (7 - stg) - 1) p 0 (2 ^ (7 - stg))).2 =
      strictInvStageZ fips204ZetaTree stg p := by
  have hlenPos : 0 < 2 ^ stg := Nat.two_pow_pos stg
  have hnPos : 0 < 2 ^ (7 - stg) := Nat.two_pow_pos (7 - stg)
  have h256 : (0 + 2 ^ (7 - stg)) * (2 * (2 ^ stg)) = 256 := by
    rw [Nat.zero_add]
    have hmul : 2 ^ (7 - stg) * 2 ^ stg = 2 ^ 7 := by
      rw [← Nat.pow_add, show 7 - stg + stg = 7 by omega]
    calc 2 ^ (7 - stg) * (2 * 2 ^ stg)
        = 2 * (2 ^ (7 - stg) * 2 ^ stg) := Nat.mul_left_comm _ _ _
      _ = 2 * 2 ^ 7 := by rw [hmul]
      _ = 256 := by decide
  have hget := fips204NttInvBlks_get (2 ^ stg) hlenPos 0 (2 ^ (7 - stg)) (2 * 2 ^ (7 - stg) - 1) p
    (by omega) (by rw [h256]; exact Nat.le_refl _)
  refine ⟨by rw [hget.1]; omega, ?_⟩
  apply PolyTree.ext
  intro idx hidx
  rw [hget.2 idx hidx]
  unfold strictInvStageZ
  rw [PolyTree.get_ofFn _ 8 0 idx hidx]
  have hcond : 0 * (2 * 2 ^ stg) ≤ idx ∧ idx < (0 + 2 ^ (7 - stg)) * (2 * 2 ^ stg) := by
    rw [h256]; omega
  rw [ite_true_of hcond]
  simp only [Nat.zero_add, Nat.sub_zero]
  have hpowLe128 : 2 ^ (7 - stg) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 - stg ≤ 7)
  have hlt256 : 2 * 2 ^ (7 - stg) - 1 - idx / (2 * 2 ^ stg) < 256 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  rw [fips204ZetaTree_get _ hlt256]

private theorem fips204NttInvScale_get :
    ∀ (base k : Nat) (p : PolyTree 8), base + k ≤ 256 →
    ∀ idx : Nat, idx < 256 →
      (fips204NttInvScale p base k).get idx =
        if base ≤ idx ∧ idx < base + k then (p.get idx * inv256) % q else p.get idx := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro p _ idx _
    simp only [fips204NttInvScale, Nat.add_zero]
    rw [ite_false_of (by omega)]
  | succ k ih =>
    intro p hlim idx hidx
    simp only [fips204NttInvScale]
    rw [ih (base + 1) _ (by omega) idx hidx]
    by_cases hRest : base + 1 ≤ idx ∧ idx < base + 1 + k
    · rw [ite_true_of hRest, ite_true_of (by omega)]
      rw [PolyTree.get_set_ne _ base idx (by omega) hidx (by omega)]
    · rw [ite_false_of hRest]
      by_cases heq : idx = base
      · subst heq
        rw [ite_true_of (by omega), PolyTree.get_set_eq _ idx hidx]
      · rw [ite_false_of (by omega), PolyTree.get_set_ne _ base idx (by omega) hidx (Ne.symm heq)]

private theorem fips204NttInvStages_step (zi len zi' len' stg k : Nat) (hstg : stg < 8)
    (hzi : zi = 2 * 2 ^ (7 - stg) - 1) (hlen : len = 2 ^ stg)
    (hzi' : 2 ^ (7 - stg) - 1 = zi') (hlen' : 2 * len = len') (p : PolyTree 8) :
    fips204NttInvStages zi len p stg (k + 1) =
      fips204NttInvStages zi' len' (strictInvStageZ fips204ZetaTree stg p) (stg + 1) k := by
  subst hzi; subst hlen; subst hzi'; subst hlen'
  have hs := fips204NttInvBlks_eq_strict stg hstg p
  conv => lhs; unfold fips204NttInvStages
  dsimp only
  rw [hs.1, hs.2]

private theorem fips204NttInv_eq_strict (p : PolyTree 8) :
    fips204NttInv p =
      strictScale (strictInvStageZ fips204ZetaTree 7 (strictInvStageZ fips204ZetaTree 6
        (strictInvStageZ fips204ZetaTree 5 (strictInvStageZ fips204ZetaTree 4
          (strictInvStageZ fips204ZetaTree 3 (strictInvStageZ fips204ZetaTree 2
            (strictInvStageZ fips204ZetaTree 1 (strictInvStageZ fips204ZetaTree 0 p)))))))) := by
  unfold fips204NttInv
  have hstages : fips204NttInvStages 255 1 p 0 8 =
      strictInvStageZ fips204ZetaTree 7 (strictInvStageZ fips204ZetaTree 6
        (strictInvStageZ fips204ZetaTree 5 (strictInvStageZ fips204ZetaTree 4
          (strictInvStageZ fips204ZetaTree 3 (strictInvStageZ fips204ZetaTree 2
            (strictInvStageZ fips204ZetaTree 1 (strictInvStageZ fips204ZetaTree 0 p))))))) := by
    refine (fips204NttInvStages_step 255 1 127 2 0 7 (by decide) rfl rfl rfl rfl p).trans ?_
    refine (fips204NttInvStages_step 127 2 63 4 1 6 (by decide) rfl rfl rfl rfl _).trans ?_
    refine (fips204NttInvStages_step 63 4 31 8 2 5 (by decide) rfl rfl rfl rfl _).trans ?_
    refine (fips204NttInvStages_step 31 8 15 16 3 4 (by decide) rfl rfl rfl rfl _).trans ?_
    refine (fips204NttInvStages_step 15 16 7 32 4 3 (by decide) rfl rfl rfl rfl _).trans ?_
    refine (fips204NttInvStages_step 7 32 3 64 5 2 (by decide) rfl rfl rfl rfl _).trans ?_
    refine (fips204NttInvStages_step 3 64 1 128 6 1 (by decide) rfl rfl rfl rfl _).trans ?_
    exact fips204NttInvStages_step 1 128 0 256 7 0 (by decide) rfl rfl rfl rfl _
  rw [hstages]
  apply PolyTree.ext
  intro idx hidx
  rw [fips204NttInvScale_get 0 256 _ (by decide) idx hidx]
  unfold strictScale
  have hcond : 0 ≤ idx ∧ idx < 0 + 256 := by omega
  rw [PolyTree.get_ofFn _ 8 0 idx hidx, ite_true_of hcond, Nat.zero_add]

private theorem fips204MultiplyNTTs_eq_strict (f g : PolyTree 8) :
    fips204MultiplyNTTs f g = strictMul f g := by
  apply PolyTree.ext
  intro idx hidx
  unfold fips204MultiplyNTTs strictMul
  rw [PolyTree.get_ofFn _ 8 0 idx hidx, Nat.zero_add]
  exact fips204MultiplyNTTsAux_get f g 0 256 (PolyTree.ofFn (fun _ => 0) 0 8) (by decide) idx (by omega) hidx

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

private theorem bitRev8_inv_pair_sum :
    ∀ stg : Fin 8, ∀ blk : Fin (2 ^ stg.val),
      bitRev8 (2 ^ stg.val + blk.val) + bitRev8 (2 * 2 ^ stg.val - 1 - blk.val) = 256 := by
  decide

private theorem fips204_zeta_inv_pairs :
    ∀ stg : Fin 8, ∀ blk : Fin (2 ^ stg.val),
      (fips204Zeta (2 ^ stg.val + blk.val) * fips204Zeta (2 * 2 ^ stg.val - 1 - blk.val)) % q = q - 1 := by
  intro stg blk
  unfold fips204Zeta
  rw [← powModQ_add, bitRev8_inv_pair_sum stg blk, zeta_256_eq_neg_one]

private theorem strictInv_strictFwd_cancel (stg c : Nat) (hstg : stg < 8) (p : PolyTree 8) :
    strictInvStageZ fips204ZetaTree (7 - stg) (polyScale c (strictFwdStageZ fips204ZetaTree stg p)) =
      polyScale (2 * c) p := by
  apply PolyTree.ext
  intro idx hidx
  unfold strictInvStageZ polyScale strictFwdStageZ
  rw [PolyTree.get_ofFn _ 8 0 idx hidx, PolyTree.get_ofFn _ 8 0 idx hidx, Nat.zero_add]
  have hlenEq : 2 ^ (7 - stg) = 128 / 2 ^ stg := by
    have hmul : 2 ^ stg * 2 ^ (7 - stg) = 128 := by
      rw [← Nat.pow_add, show stg + (7 - stg) = 7 by omega]
    have hpos : 0 < 2 ^ stg := Nat.two_pow_pos stg
    exact Nat.eq_div_of_mul_eq_right (by omega) hmul
  have h7sub : 7 - (7 - stg) = stg := by omega
  rw [h7sub, hlenEq]
  let len := 128 / 2 ^ stg
  have hlenPos : 0 < len := by
    dsimp only [len]; rw [← hlenEq]; exact Nat.two_pow_pos (7 - stg)
  have hlenMul : 2 ^ stg * (2 * len) = 256 := by
    dsimp only [len]; rw [← hlenEq]
    calc 2 ^ stg * (2 * 2 ^ (7 - stg))
        = 2 * (2 ^ stg * 2 ^ (7 - stg)) := Nat.mul_left_comm _ _ _
      _ = 2 * 2 ^ 7 := by rw [← Nat.pow_add, show stg + (7 - stg) = 7 by omega]
      _ = 256 := by decide
  let blk := idx / (2 * len)
  let off := idx % (2 * len)
  have hblkLt : blk < 2 ^ stg := by
    rw [Nat.div_lt_iff_lt_mul (by omega), hlenMul]; exact hidx
  have hdivMod : idx = blk * (2 * len) + off := by
    dsimp only [blk, off]; have := Nat.div_add_mod idx (2 * len); rw [Nat.mul_comm] at this; exact this.symm
  have hpowLe128 : 2 ^ stg ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stg ≤ 7)
  have hlt256_inv : 2 * 2 ^ stg - 1 - blk < 256 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have hzPair : (fips204Zeta (2 ^ stg + blk) * fips204Zeta (2 * 2 ^ stg - 1 - blk)) % q = q - 1 :=
    fips204_zeta_inv_pairs ⟨stg, hstg⟩ ⟨blk, hblkLt⟩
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
        fips204ZetaTree_get (2 ^ stg + blk) (by omega),
        fips204ZetaTree_get (2 * 2 ^ stg - 1 - blk) hlt256_inv]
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
        fips204ZetaTree_get (2 ^ stg + blk) (by omega),
        fips204ZetaTree_get (2 * 2 ^ stg - 1 - blk) hlt256_inv]
    exact congrArg Prod.snd (nttInv_nttFwd_butterfly_cancel c (p.get (idx - len)) (p.get idx) _ _ hzPair)

private theorem strictFwdStageZ_canonical (zt : PolyTree 8) (stg : Nat) (p : PolyTree 8) :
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

/-- **Theorem (`fips204_ntt_intt_roundtrip_universal`)**:
Pure-Lean kernel-verified **UNIVERSAL** NIST FIPS 204 NTT→INTT round-trip theorem:
`∀ p ∈ Z_8380417[X]/(X^256 + 1), INTT(NTT(p)) = p` across all `8380417^256` canonical polynomials! -/
theorem fips204_ntt_intt_roundtrip_universal (p : PolyTree 8) (hp : PolyCanonical p) :
    fips204NttInv (fips204NttFwd p) = p := by
  rw [fips204NttFwd_eq_strict, fips204NttInv_eq_strict]
  rw [← polyScale_one (strictFwdStageZ fips204ZetaTree 7 _) (strictFwdStageZ_canonical fips204ZetaTree 7 _)]
  rw [strictInv_strictFwd_cancel 7 1 (by decide)]
  rw [strictInv_strictFwd_cancel 6 2 (by decide)]
  rw [strictInv_strictFwd_cancel 5 4 (by decide)]
  rw [strictInv_strictFwd_cancel 4 8 (by decide)]
  rw [strictInv_strictFwd_cancel 3 16 (by decide)]
  rw [strictInv_strictFwd_cancel 2 32 (by decide)]
  rw [strictInv_strictFwd_cancel 1 64 (by decide)]
  rw [strictInv_strictFwd_cancel 0 128 (by decide)]
  apply PolyTree.ext
  intro i hi
  unfold strictScale polyScale
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * 128 * p.get i * inv256 = (256 * inv256) * p.get i by rw [Nat.mul_right_comm],
      Nat.mul_mod, inv256_mul_256_mod_q, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt (hp i hi)]

/-! ### Exact FIPS 204 Appendix B Anchors & 4-Call Convolution Theorem on `(fips204VecF, fips204VecG)` -/

/-- Rich non-trivial 256-coefficient FIPS 204 test polynomial `f` (all coefficients `< 8380417`). -/
def fips204VecF : PolyTree 8 :=
  PolyTree.ofFn (fun i => (1753 * i * i + 257 * i + 31) % 8380417) 0 8

private def fips204VecGCoeff (i : Nat) : Nat :=
  if i = 0 then 7
  else if i = 1 then 101
  else if i = 7 then 257
  else if i = 31 then 503
  else if i = 64 then 1009
  else if i = 127 then 1753
  else if i = 193 then 2580
  else if i = 255 then 8347681
  else 0

/-- Non-trivial FIPS 204 test multiplier polynomial `g` exercising degree-0 through degree-255
negacyclic wrap-around (`X^256 ≡ -1 mod 8380417`) with dense 256-coeff NTT image. -/
def fips204VecG : PolyTree 8 :=
  PolyTree.ofFn fips204VecGCoeff 0 8

private def fips204ZetaFastTree : PolyTree 8 :=
  PolyTree.ofFn (fun k => fastPowModQ zeta 8 (bitRev8 k)) 0 8

private theorem fips204ZetaTree_eq_fast : fips204ZetaTree = fips204ZetaFastTree := by
  apply PolyTree.ext
  intro k hk
  unfold fips204ZetaTree fips204ZetaFastTree fips204Zeta
  rw [PolyTree.get_ofFn _ 8 0 k hk, PolyTree.get_ofFn _ 8 0 k hk, Nat.zero_add]
  exact (fastPowModQ_eq_powModQ zeta 8 (bitRev8 k) (bitRev8_lt_256 k)).symm

/-- Exact FIPS 204 Appendix B BitRev8 zeta table anchor spot-checks (`ζ^{BitRev8(k)} mod 8380417`). -/
theorem fips204_zeta_table_anchors :
    fips204ZetaTree.get 0 = 1 ∧
    fips204ZetaTree.get 1 = 4808194 ∧
    fips204ZetaTree.get 2 = 3765607 ∧
    fips204ZetaTree.get 3 = 3761513 ∧
    fips204ZetaTree.get 4 = 5178923 ∧
    fips204ZetaTree.get 128 = 1753 ∧
    fips204ZetaTree.get 255 = 7648983 := by
  rw [fips204ZetaTree_eq_fast]
  decide

private theorem fips204VecF_canonical : PolyCanonical fips204VecF := by
  intro i hi
  unfold fips204VecF
  rw [PolyTree.get_ofFn _ 8 0 i hi]
  exact Nat.mod_lt _ (by decide)

private theorem fips204VecG_canonical : PolyCanonical fips204VecG := by
  intro i hi
  unfold fips204VecG fips204VecGCoeff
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

private def treeFwdAt (zt : PolyTree 8) (blk : Nat) : {n : Nat} → (s : Nat) → PolyTree n → PolyTree n
  | 0, _, t => t
  | _ + 1, 0, .node l r => .node (zipFwdLo (zt.get blk) l r) (zipFwdHi (zt.get blk) l r)
  | _ + 1, s + 1, .node l r =>
      .node (treeFwdAt zt (2 * blk) s l) (treeFwdAt zt (2 * blk + 1) s r)

private def treeInvAt (zt : PolyTree 8) (blk : Nat) : {n : Nat} → (s : Nat) → PolyTree n → PolyTree n
  | 0, _, t => t
  | _ + 1, 0, .node l r => .node (zipInvLo l r) (zipInvHi (zt.get blk) l r)
  | _ + 1, s + 1, .node l r =>
      .node (treeInvAt zt (2 * blk + 1) s l) (treeInvAt zt (2 * blk) s r)

private def treeScale : {n : Nat} → PolyTree n → PolyTree n
  | 0, .leaf a => .leaf ((a * inv256) % q)
  | _ + 1, .node l r => .node (treeScale l) (treeScale r)

private def treeMul : {n : Nat} → PolyTree n → PolyTree n → PolyTree n
  | 0, .leaf a, .leaf b => .leaf ((a * b) % q)
  | _ + 1, .node al ar, .node bl br => .node (treeMul al bl) (treeMul ar br)

private theorem zipFwdLo_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipFwdLo z l r).get i = (nttFwdButterfly (l.get i) (r.get i) z).1
  | 0, .leaf _, .leaf _, _ => by simp only [zipFwdLo, PolyTree.get, nttFwdButterfly]
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipFwdLo, PolyTree.get]
      split
      · exact zipFwdLo_get z al bl i
      · exact zipFwdLo_get z ar br (i - 2 ^ _)

private theorem zipFwdHi_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipFwdHi z l r).get i = (nttFwdButterfly (l.get i) (r.get i) z).2
  | 0, .leaf _, .leaf _, _ => by simp only [zipFwdHi, PolyTree.get, nttFwdButterfly]
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipFwdHi, PolyTree.get]
      split
      · exact zipFwdHi_get z al bl i
      · exact zipFwdHi_get z ar br (i - 2 ^ _)

private theorem zipInvLo_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipInvLo l r).get i = (nttInvButterfly (l.get i) (r.get i) z).1
  | 0, .leaf _, .leaf _, _ => by simp only [zipInvLo, PolyTree.get, nttInvButterfly]
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipInvLo, PolyTree.get]
      split
      · exact zipInvLo_get z al bl i
      · exact zipInvLo_get z ar br (i - 2 ^ _)

private theorem zipInvHi_get (z : Nat) : ∀ {n : Nat} (l r : PolyTree n) (i : Nat),
    (zipInvHi z l r).get i = (nttInvButterfly (l.get i) (r.get i) z).2
  | 0, .leaf _, .leaf _, _ => by simp only [zipInvHi, PolyTree.get, nttInvButterfly]
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [zipInvHi, PolyTree.get]
      split
      · exact zipInvHi_get z al bl i
      · exact zipInvHi_get z ar br (i - 2 ^ _)

private theorem treeFwdAt_get (zt : PolyTree 8) :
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

private theorem treeFwdAt_eq_strict (zt : PolyTree 8) (s : Nat) (hs : s < 8) (p : PolyTree 8) :
    strictFwdStageZ zt s p = treeFwdAt zt 1 s p := by
  apply PolyTree.ext
  intro i hi
  unfold strictFwdStageZ
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeFwdAt_get zt s 1 p i hs hi]
  dsimp only
  have hlen : 128 / 2 ^ s = 2 ^ (8 - s - 1) := by
    have hmul : 2 ^ s * 2 ^ (8 - s - 1) = 128 := by
      rw [← Nat.pow_add, show s + (8 - s - 1) = 7 by omega]
    exact (Nat.eq_div_of_mul_eq_right (by have := Nat.two_pow_pos s; omega) hmul).symm
  rw [hlen, Nat.one_mul]

private theorem treeInvAt_get (zt : PolyTree 8) :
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
            have hge : 2 ^ (m - s - 1) ≤ i - 2 ^ m :=
              Nat.le_trans hrem2 (Nat.mod_le _ _)
            omega
          rw [ite_false_of hrem, ite_false_of hrem, ite_false_of hsubGe, ite_false_of hlt,
              show i - 2 ^ m - 2 ^ (m - s - 1) = i - 2 ^ (m - s - 1) - 2 ^ m by omega]

private theorem treeInvAt_eq_strict (zt : PolyTree 8) (stg : Nat) (hstg : stg < 8) (p : PolyTree 8) :
    strictInvStageZ zt stg p = treeInvAt zt 1 (7 - stg) p := by
  apply PolyTree.ext
  intro i hi
  unfold strictInvStageZ
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeInvAt_get zt (7 - stg) 1 p i (by omega) hi]
  dsimp only
  have hlen : 2 ^ stg = 2 ^ (8 - (7 - stg) - 1) := by
    rw [show 8 - (7 - stg) - 1 = stg by omega]
  rw [hlen]

private theorem treeScale_get : ∀ {n : Nat} (t : PolyTree n) (i : Nat),
    (treeScale t).get i = (t.get i * inv256) % q
  | 0, .leaf _, _ => by simp only [treeScale, PolyTree.get]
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

private theorem treeMul_get : ∀ {n : Nat} (a b : PolyTree n) (i : Nat),
    (treeMul a b).get i = (a.get i * b.get i) % q
  | 0, .leaf _, .leaf _, _ => by simp only [treeMul, PolyTree.get]
  | _ + 1, .node al ar, .node bl br, i => by
      simp only [treeMul, PolyTree.get]
      split
      · exact treeMul_get al bl i
      · exact treeMul_get ar br (i - 2 ^ _)

private theorem treeMul_eq_strict (a b : PolyTree 8) :
    strictMul a b = treeMul a b := by
  apply PolyTree.ext
  intro i hi
  unfold strictMul
  rw [PolyTree.get_ofFn _ 8 0 i hi, Nat.zero_add, treeMul_get]

private abbrev p4 (a b c d : Nat) : PolyTree 2 :=
  .node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d))

private abbrev pN4 {n : Nat} (a b c d : PolyTree n) : PolyTree (n + 2) :=
  .node (.node a b) (.node c d)
private def fips204VecFLit : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 31 2041 7557 16579) (p4 29107 45141 64681 87727) (p4 114279 144337 177901 214971) (p4 255547 299629 347217 398311))
    (pN4 (p4 452911 511017 572629 637747) (p4 706371 778501 854137 933279) (p4 1015927 1102081 1191741 1284907) (p4 1381579 1481757 1585441 1692631))
    (pN4 (p4 1803327 1917529 2035237 2156451) (p4 2281171 2409397 2541129 2676367) (p4 2815111 2957361 3103117 3252379) (p4 3405147 3561421 3721201 3884487))
    (pN4 (p4 4051279 4221577 4395381 4572691) (p4 4753507 4937829 5125657 5316991) (p4 5511831 5710177 5912029 6117387) (p4 6326251 6538621 6754497 6973879)))
  (pN4
    (pN4 (p4 7196767 7423161 7653061 7886467) (p4 8123379 8363797 227304 474734) (p4 725670 980112 1238060 1499514) (p4 1764474 2032940 2304912 2580390))
    (pN4 (p4 2859374 3141864 3427860 3717362) (p4 4010370 4306884 4606904 4910430) (p4 5217462 5528000 5842044 6159594) (p4 6480650 6805212 7133280 7464854))
    (pN4 (p4 7799934 8138520 100195 445793) (p4 794897 1147507 1503623 1863245) (p4 2226373 2593007 2963147 3336793) (p4 3713945 4094603 4478767 4866437))
    (pN4 (p4 5257613 5652295 6050483 6452177) (p4 6857377 7266083 7678295 8094013) (p4 132820 555550 981786 1411528) (p4 1844776 2281530 2721790 3165556)))
  (pN4
    (pN4 (p4 3612828 4063606 4517890 4975680) (p4 5436976 5901778 6370086 6841900) (p4 7317220 7796046 8278378 383799) (p4 873143 1365993 1862349 2362211))
    (pN4 (p4 2865579 3372453 3882833 4396719) (p4 4914111 5435009 5959413 6487323) (p4 7018739 7553661 8092089 253606) (p4 799046 1347992 1900444 2456402))
    (pN4 (p4 3015866 3578836 4145312 4715294) (p4 5288782 5865776 6446276 7030282) (p4 7617794 8208812 422919 1020949) (p4 1622485 2227527 2836075 3448129))
    (pN4 (p4 4063689 4682755 5305327 5931405) (p4 6560989 7194079 7830675 90360) (p4 733968 1381082 2031702 2685828) (p4 3343460 4004598 4669242 5337392)))
  (pN4
    (pN4 (p4 6009048 6684210 7362878 8045052) (p4 350315 1039501 1732193 2428391) (p4 3128095 3831305 4538021 5248243) (p4 5961971 6679205 7399945 8124191))
    (pN4 (p4 471526 1202784 1937548 2675818) (p4 3417594 4162876 4911664 5663958) (p4 6419758 7179064 7941876 327777) (p4 1097601 1870931 2647767 3428109))
    (pN4 (p4 4211957 4999311 5790171 6584537) (p4 7382409 8183787 608254 1416644) (p4 2228540 3043942 3862850 4685264) (p4 5511184 6340610 7173542 8009980))
    (pN4 (p4 469507 1312957 2159913 3010375) (p4 3864343 4721817 5582797 6447283) (p4 7315275 8186773 681360 1559870) (p4 2441886 3327408 4216436 5108970)))
private def fips204VecGLit : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 7 101 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0)))
  (pN4
    (pN4 (p4 1009 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 1753)))
  (pN4
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0)))
  (pN4
    (pN4 (p4 0 2580 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 8347681)))
private def fips204ZetaLit : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 1 4808194 3765607 3761513) (p4 5178923 5496691 5234739 5178987) (p4 7778734 3542485 2682288 2129892) (p4 3764867 7375178 557458 7159240))
    (pN4 (p4 5010068 4317364 2663378 6705802) (p4 4855975 7946292 676590 7044481) (p4 5152541 1714295 2453983 1460718) (p4 7737789 4795319 2815639 2283733))
    (pN4 (p4 3602218 3182878 2740543 4793971) (p4 5269599 2101410 3704823 1159875) (p4 394148 928749 1095468 4874037) (p4 2071829 4361428 3241972 2156050))
    (pN4 (p4 3415069 1759347 7562881 4805951) (p4 3756790 6444618 6663429 4430364) (p4 5483103 3192354 556856 3870317) (p4 2917338 1853806 3345963 1858416)))
  (pN4
    (pN4 (p4 3073009 1277625 5744944 3852015) (p4 4183372 5157610 5258977 8106357) (p4 2508980 2028118 1937570 4564692) (p4 2811291 5396636 7270901 4158088))
    (pN4 (p4 1528066 482649 1148858 5418153) (p4 7814814 169688 2462444 5046034) (p4 4213992 4892034 1987814 5183169) (p4 1736313 235407 5130263 3258457))
    (pN4 (p4 5801164 1787943 5989328 6125690) (p4 3482206 4197502 7080401 6018354) (p4 7062739 2461387 3035980 621164) (p4 3901472 7153756 2925816 3374250))
    (pN4 (p4 1356448 5604662 2683270 5601629) (p4 4912752 2312838 7727142 7921254) (p4 348812 8052569 1011223 6026202) (p4 4561790 6458164 6143691 1744507)))
  (pN4
    (pN4 (p4 1753 6444997 5720892 6924527) (p4 2660408 6600190 8321269 2772600) (p4 1182243 87208 636927 4415111) (p4 4423672 6084020 5095502 4663471))
    (pN4 (p4 8352605 822541 1009365 5926272) (p4 6400920 1596822 4423473 4620952) (p4 6695264 4969849 2678278 4611469) (p4 4829411 635956 8129971 5925040))
    (pN4 (p4 4234153 6607829 2192938 6653329) (p4 2387513 4768667 8111961 5199961) (p4 3747250 2296099 1239911 4541938) (p4 3195676 2642980 1254190 8368000))
    (pN4 (p4 2998219 141835 8291116 2513018) (p4 7025525 613238 7070156 6161950) (p4 7921677 6458423 4040196 4908348) (p4 2039144 6500539 7561656 6201452)))
  (pN4
    (pN4 (p4 6757063 2105286 6006015 6346610) (p4 586241 7200804 527981 5637006) (p4 6903432 1994046 2491325 6987258) (p4 507927 7192532 7655613 6545891))
    (pN4 (p4 5346675 8041997 2647994 3009748) (p4 5767564 4148469 749577 4357667) (p4 3980599 2569011 6764887 1723229) (p4 1665318 2028038 1163598 5011144))
    (pN4 (p4 3994671 8368538 7009900 3020393) (p4 3363542 214880 545376 7609976) (p4 3105558 7277073 508145 7826699) (p4 860144 3430436 140244 6866265))
    (pN4 (p4 6195333 3123762 2358373 6187330) (p4 5365997 6663603 2926054 7987710) (p4 8077412 3531229 4405932 4606686) (p4 1900052 7598542 1054478 7648983)))
private def fips204VecFS2 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 264867 1175273 6748349 223261) (p4 6741260 1161095 243600 3988775) (p4 4016203 325884 1298235 6933256) (p4 470113 7050057 1531837 676287))
    (pN4 (p4 4483407 4572780 944406 1978702) (p4 7675668 1274470 7916359 2460084) (p4 1666479 5535544 5686862 2120433) (p4 3216674 595168 2636332 959749))
    (pN4 (p4 3945836 3214176 7145186 7358449) (p4 3853965 5012151 2452590 4555699) (p4 2941061 5989093 5319378 931916) (p4 1207124 6145002 7365133 4867517))
    (pN4 (p4 7032571 5479878 209438 7982085) (p4 3656568 3993721 613127 1895203) (p4 7839949 1686531 195783 3367705) (p4 2821880 6938725 7337823 4019174)))
  (pN4
    (pN4 (p4 4400656 5146714 1875851 2968484) (p4 44196 1483404 7286108 691474) (p4 6840753 592694 7088548 1187064) (p4 8029493 2474584 1283171 4455254))
    (pN4 (p4 3610416 7129074 6630811 2115627) (p4 1963939 6175747 6370634 2548600) (p4 3090062 7995020 502640 5754173) (p4 6988785 4206476 5787663 3351929))
    (pN4 (p4 5279691 3190532 5464869 3722285) (p4 6343197 4947188 7914675 6865241) (p4 1798886 1096027 4756664 4400380) (p4 27175 17466 4371253 4708119))
    (pN4 (p4 1028064 1711505 6758442 7788458) (p4 4801553 6178144 3537814 5260980) (p4 2967225 5036966 3089786 5506102) (p4 3905497 6668388 5414358 143407)))
  (pN4
    (pN4 (p4 2100097 3302928 149275 1019555) (p4 5913768 6451497 2632742 2837920) (p4 7067031 6939658 2455801 1995877) (p4 5559886 4767411 7998869 6873843))
    (pN4 (p4 1392333 8315173 2501112 710984) (p4 2944789 822110 2723364 268134) (p4 1836837 7429473 285208 5545293) (p4 6448894 2996011 3567061 8162044))
    (pN4 (p4 20126 4282558 4188506 8118387) (p4 7691784 2908697 2149543 5414322) (p4 4322617 7254845 5830589 49849) (p4 6673459 560168 6851227 405385))
    (pN4 (p4 6363893 7965917 5211457 6480930) (p4 3393919 4330841 911279 1515650) (p4 6143954 6415774 2331110 2270379) (p4 6233581 5840299 1090533 364700)))
  (pN4
    (pN4 (p4 1614921 7144083 8017587 4235433) (p4 4178038 7845402 6857108 1213156) (p4 7674380 1099529 6629854 7504521) (p4 3723530 3667298 7335825 6348694))
    (pN4 (p4 705905 7168292 594604 6126092) (p4 7001922 3222094 3167025 6836715) (p4 5850747 209121 6672671 100146) (p4 5632797 6509790 2731125 2677219))
    (pN4 (p4 6348072 5363267 8103221 6187517) (p4 7996572 5149969 6028125 2250623) (p4 2197880 5869896 4886254 7627371) (p4 5712830 7523048 4677608 5556927))
    (pN4 (p4 1780588 1729008 5402187 4419708) (p4 7161988 5248610 7059991 4215714) (p4 5096196 1321020 1270603 4944945) (p4 3963629 6707072 4794857 6607401)))
private def fips204VecFS4 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 1836186 2229858 606438 5346343) (p4 8069156 394460 7463506 4135043) (p4 7169905 8187675 7188353 4171939) (p4 7518850 468252 8161396 5457031))
    (pN4 (p4 5220508 4516805 4388815 4836538) (p4 5859974 7459123 1253568 4004143) (p4 7330431 2852015 7329729 4002739) (p4 1251462 7456315 5856464 4832326))
    (pN4 (p4 5291420 1781473 7037011 4297200) (p4 1942457 8353199 6768592 5569053) (p4 4754582 4325179 4280844 4621577) (p4 5347378 6458247 7954184 1454772))
    (pN4 (p4 5472188 4553373 6580715 3173797) (p4 2713036 5198432 2249568 2246861) (p4 5190311 2699501 3154848 6556352) (p4 4523596 5436997 916138 7721853)))
  (pN4
    (pN4 (p4 736134 5814990 8016793 7341543) (p4 3789240 5740301 4814309 1011264) (p4 2711583 1534849 5861479 7311056) (p4 5883580 1579051 2777886 1099668))
    (pN4 (p4 6143184 6278805 5689773 4376088) (p4 2337750 7955176 4467532 255235) (p4 3698702 6417516 31260 1300768) (p4 1845623 1665825 761374 7512687))
    (pN4 (p4 5605628 5449967 212586 6654319) (p4 8014332 4292625 3869615 6745302) (p4 4539269 5631933 1642877 952518) (p4 3560856 1087474 1912789 6036801))
    (pN4 (p4 5117678 3043094 1964669 1882403) (p4 2796296 4706348 7612559 3134512) (p4 8033041 5547312 4057742 3564331) (p4 4067079 5565986 8061052 3171860)))
  (pN4
    (pN4 (p4 7297060 1678815 3451840 4235718) (p4 4030449 2836033 652470 5860177) (p4 1698320 4927733 7167999 38701) (p4 300673 7953915 6237593 3532124))
    (pN4 (p4 5173148 7276312 6087791 1607585) (p4 2216111 7913369 1938525 1052413) (p4 5255033 6165968 3785218 6493200) (p4 5909497 2034109 3247453 1169112))
    (pN4 (p4 553556 3381955 6942019 2853331) (p4 7876725 5251367 3357674 2195646) (p4 1765283 2066585 3099552 4864184) (p4 7360481 2208026 6167653 2478528))
    (pN4 (p4 3757041 874630 876284 3762003) (p4 1151370 1424802 4582299 2243444) (p4 2788654 6217929 4150852 4967840) (p4 288476 6873594 7962360 3554774)))
  (pN4
    (pN4 (p4 210856 4538424 5926847 4376125) (p4 8266675 837663 7230340 2303455) (p4 2817842 393084 3409598 3486967) (p4 625191 3204687 2845038 7926661))
    (pN4 (p4 5322681 3997431 2294125 212763) (p4 6133762 3296288 80758 4867589) (p4 895947 4926666 198912 3473519) (p4 6370070 508148 2648587 4410970))
    (pN4 (p4 7525118 2372105 5030808 7120810) (p4 261694 1214294 1598193 1413391) (p4 659888 7718101 5827196 3367590) (p4 339283 5122692 956983 4602990))
    (pN4 (p4 1781446 907538 2057734 5232034) (p4 2050021 892112 1758307 4648606) (p4 1182592 8121099 322876 2929174) (p4 7559576 5833665 6131858 73738)))
private def fips204VecFS6 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 723371 3320856 7153715 3841531) (p4 5189323 705266 910642 5805451) (p4 6836064 2330170 1063589 3036321) (p4 2976403 2563140 1678223 321652))
    (pN4 (p4 1449241 6443520 6972177 3035212) (p4 2848583 1426656 1505113 3083954) (p4 4367032 4568344 5834549 8165647) (p4 3836759 5628700 3243421 5061339))
    (pN4 (p4 2452731 4668668 4540053 2066886) (p4 6208316 6220963 6904037 8257538) (p4 5119170 3664808 7532985 8343284) (p4 7385463 951870 790552 6901509))
    (pN4 (p4 7575417 3803283 364260 5638765) (p4 7324031 1971351 7537491 7261617) (p4 7118837 2325715 1453508 4502216) (p4 8250884 1732726 206767 3673007)))
  (pN4
    (pN4 (p4 5642093 5669126 4611321 2468678) (p4 6259970 901832 6363719 5884797) (p4 1653492 4617139 3096290 5471362) (p4 6149815 3691446 1235008 7160918))
    (pN4 (p4 2246514 3435257 3377931 2074536) (p4 4583588 6031981 2296861 1758645) (p4 5191261 2417123 3304564 7853584) (p4 4170956 4850442 5399319 5817587))
    (pN4 (p4 478927 5409132 6315513 3198070) (p4 6976348 7454614 4049678 5141957) (p4 7649195 265292 4052986 2251443) (p4 7318042 290413 3193001 7645389))
    (pN4 (p4 5705159 5225134 2544930 6044964) (p4 794485 7704611 4765535 357674) (p4 3207809 7733621 7896806 3697364) (p4 2382842 8269844 1031822 5810027)))
  (pN4
    (pN4 (p4 2647813 5558284 4839957 492832) (p4 2782010 6169470 5546152 912056) (p4 6198293 940414 5538749 3232464) (p4 799290 2427509 6262919 3925103))
    (pN4 (p4 7128455 6897426 5123609 1807004) (p4 4988416 1489029 3585891 2898585) (p4 1977958 6500030 6531899 2073565) (p4 6597763 5838346 729348 8031603))
    (pN4 (p4 1617924 3449403 5418503 7525224) (p4 5165622 5720104 2620019 4245784) (p4 1085802 7940525 3224939 3699878) (p4 2725293 4798205 8124198 4322855))
    (pN4 (p4 830973 1602953 2380014 3162156) (p4 950792 7208989 1197860 8058656) (p4 7576967 1231247 833348 6383270) (p4 5669432 1835748 7474331 5824347)))
  (pN4
    (pN4 (p4 6853800 4642784 5826998 2026025) (p4 1099829 4303405 3593078 7349265) (p4 1973517 3391578 2278248 7013944) (p4 7677112 5815929 3628647 1115266))
    (pN4 (p4 6809806 287194 4260153 1967849) (p4 5836715 5740783 329324 6363172) (p4 1218143 2630018 3378478 3463523) (p4 7426060 7331729 1208545 5817342))
    (pN4 (p4 5288369 281997 7840274 2821949) (p4 3173842 6767381 922622 2400399) (p4 6318054 7548218 7285010 5528430) (p4 6939790 3271241 4075326 971628))
    (pN4 (p4 1999957 4577417 7633543 2787918) (p4 3384963 565332 2893817 1990001) (p4 7070476 3985111 4597742 527952) (p4 3050805 2882709 1486251 7241848)))
private def fips204VecFHat : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 7572067 2891085 5341776 3849390) (p4 3984011 1020081 7766180 7987020) (p4 7113131 8228038 2979850 642820) (p4 6109381 7486191 7904104 7166770))
    (pN4 (p4 3379015 4567138 7029051 7582594) (p4 4512277 3990132 7640840 3631500) (p4 494253 3634564 7634317 5704994) (p4 5925994 5969716 4091522 7740221))
    (pN4 (p4 3473392 2527381 6180633 6009935) (p4 7538776 4595372 2496485 1822214) (p4 4199230 5082582 6477594 4717274) (p4 6189563 4338846 7808593 2824433))
    (pN4 (p4 8050063 7089878 4585250 2196060) (p4 6133256 2083223 2481083 1837728) (p4 988629 3575579 850100 6300206) (p4 416951 7746498 7068143 1011110)))
  (pN4
    (pN4 (p4 1381044 4651302 5249721 2905888) (p4 5379433 4800684 8350917 6508846) (p4 6249018 4727796 6975089 5422899) (p4 5155729 804956 220844 1656897))
    (pN4 (p4 1065852 2547710 590855 4781639) (p4 179978 3998679 4736064 1039214) (p4 2970330 4414947 4456430 542920) (p4 911979 936342 7745671 7089832))
    (pN4 (p4 2872689 3664254 5374529 6765070) (p4 7910856 4330122 5737666 1546331) (p4 131429 1178763 7083592 5442162) (p4 1397870 1693251 6543870 2876343))
    (pN4 (p4 7360439 247458 8094348 7118391) (p4 3032824 6869060 5119486 4917404) (p4 1217848 5527003 4636513 1449872) (p4 7858373 4771742 3668923 1612747)))
  (pN4
    (pN4 (p4 250212 4527989 1823445 3989606) (p4 1513056 3663630 4229874 1721480) (p4 7390067 1448069 721507 6853112) (p4 3259515 2089936 7907454 6701089))
    (pN4 (p4 7012391 3985629 1976320 7159063) (p4 4616422 2189513 976438 3790874) (p4 1996941 5240383 273861 400647) (p4 1620210 4370848 5284482 6735095))
    (pN4 (p4 4553670 131005 7472385 2695053) (p4 3910798 4375140 693583 3302550) (p4 6185478 5853949 7544379 1520236) (p4 590108 1821140 2262083 6227841))
    (pN4 (p4 1101800 3503941 6769303 329265) (p4 3570552 6108668 5569499 5315283) (p4 5263884 7107 7884916 391127) (p4 3262219 7687193 7292877 4435439)))
  (pN4
    (pN4 (p4 7929421 6094368 1138029 3872965) (p4 3477635 154724 7278653 1868721) (p4 4401070 880746 232379 2379873) (p4 1785509 8329920 7354859 4857743))
    (pN4 (p4 360479 366742 2656857 7094312) (p4 4963604 2532675 1161075 6309089) (p4 4419990 5968887 1652103 1212009) (p4 2983943 576234 723786 279026))
    (pN4 (p4 296328 2249749 2082054 8144928) (p4 994445 2960306 8144153 596464) (p4 1619513 6266691 5645791 3359804) (p4 5001097 2692276 1081412 2223541))
    (pN4 (p4 1025757 5630439 4154209 5569840) (p4 269715 6562904 1460127 5247106) (p4 5163129 3341361 3671033 7725964) (p4 7929999 6471452 1507660 4674526)))
private def fips204VecGS2 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3168569 180755 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 2298305)))
  (pN4
    (pN4 (p4 5211862 8199864 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 6082112)))
  (pN4
    (pN4 (p4 7418140 2362858 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 3567428)))
  (pN4
    (pN4 (p4 962291 6017761 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 503))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0))
    (pN4 (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 0) (p4 0 0 0 4812989)))
private def fips204VecGS4 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3168569 180755 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 6005147))
    (pN4 (p4 3168569 180755 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 2375270))
    (pN4 (p4 3168569 180755 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 4161218))
    (pN4 (p4 3168569 180755 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 4219199)))
  (pN4
    (pN4 (p4 5211862 8199864 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 1973744))
    (pN4 (p4 5211862 8199864 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 6406673))
    (pN4 (p4 5211862 8199864 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 5045404))
    (pN4 (p4 5211862 8199864 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 3335013)))
  (pN4
    (pN4 (p4 7418140 2362858 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 41860))
    (pN4 (p4 7418140 2362858 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 8338557))
    (pN4 (p4 7418140 2362858 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 4234272))
    (pN4 (p4 7418140 2362858 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 4146145)))
  (pN4
    (pN4 (p4 962291 6017761 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 4086856))
    (pN4 (p4 962291 6017761 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 4293561))
    (pN4 (p4 962291 6017761 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 320356))
    (pN4 (p4 962291 6017761 0 0) (p4 0 0 0 257) (p4 0 0 0 0) (p4 0 0 0 8060061)))
private def fips204VecGS6 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 3168569 180755 0 289838) (p4 3168569 180755 0 8090579) (p4 3168569 180755 0 789169) (p4 3168569 180755 0 7591248))
    (pN4 (p4 3168569 180755 0 4677658) (p4 3168569 180755 0 3702759) (p4 3168569 180755 0 8100100) (p4 3168569 180755 0 280317))
    (pN4 (p4 3168569 180755 0 1703440) (p4 3168569 180755 0 6676977) (p4 3168569 180755 0 3912282) (p4 3168569 180755 0 4468135))
    (pN4 (p4 3168569 180755 0 5831227) (p4 3168569 180755 0 2549190) (p4 3168569 180755 0 4454811) (p4 3168569 180755 0 3925606)))
  (pN4
    (pN4 (p4 5211862 8199864 0 3529225) (p4 5211862 8199864 0 4851192) (p4 5211862 8199864 0 5911855) (p4 5211862 8199864 0 2468562))
    (pN4 (p4 5211862 8199864 0 649158) (p4 5211862 8199864 0 7731259) (p4 5211862 8199864 0 8221333) (p4 5211862 8199864 0 159084))
    (pN4 (p4 5211862 8199864 0 2822899) (p4 5211862 8199864 0 5557518) (p4 5211862 8199864 0 7247702) (p4 5211862 8199864 0 1132715))
    (pN4 (p4 5211862 8199864 0 7074844) (p4 5211862 8199864 0 1305573) (p4 5211862 8199864 0 6721381) (p4 5211862 8199864 0 1659036)))
  (pN4
    (pN4 (p4 7418140 2362858 0 2187231) (p4 7418140 2362858 0 6193186) (p4 7418140 2362858 0 3824310) (p4 7418140 2362858 0 4556107))
    (pN4 (p4 7418140 2362858 0 3172271) (p4 7418140 2362858 0 5208146) (p4 7418140 2362858 0 7314330) (p4 7418140 2362858 0 1066087))
    (pN4 (p4 7418140 2362858 0 4213333) (p4 7418140 2362858 0 4167084) (p4 7418140 2362858 0 6559540) (p4 7418140 2362858 0 1820877))
    (pN4 (p4 7418140 2362858 0 3193904) (p4 7418140 2362858 0 5186513) (p4 7418140 2362858 0 706788) (p4 7418140 2362858 0 7673629)))
  (pN4
    (pN4 (p4 962291 6017761 0 1324615) (p4 962291 6017761 0 7055802) (p4 962291 6017761 0 387493) (p4 962291 6017761 0 7992924))
    (pN4 (p4 962291 6017761 0 1670770) (p4 962291 6017761 0 6709647) (p4 962291 6017761 0 826759) (p4 962291 6017761 0 7553658))
    (pN4 (p4 962291 6017761 0 5263630) (p4 962291 6017761 0 3116787) (p4 962291 6017761 0 949514) (p4 962291 6017761 0 7430903))
    (pN4 (p4 962291 6017761 0 5213179) (p4 962291 6017761 0 3167238) (p4 962291 6017761 0 1964066) (p4 962291 6017761 0 6416351)))
private def fips204VecGHat : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 2031634 4305504 1492653 4844485) (p4 2609051 3728087 6089506 247632) (p4 413281 5923857 2335578 4001560) (p4 7587165 7130390 7694955 7022600))
    (pN4 (p4 781081 5556057 4493550 1843588) (p4 7125160 7592395 1554393 4782745) (p4 3714609 2622529 6246038 91100) (p4 3822447 2514691 5906026 431112))
    (pN4 (p4 3100731 3236407 1683583 4653555) (p4 715884 5621254 1890895 4446243) (p4 6664632 8052923 3379385 2957753) (p4 6872497 7845058 7742811 6974744))
    (pN4 (p4 8054219 6663336 3078197 3258941) (p4 5634328 702810 7838607 6878948) (p4 4515939 1821199 5611302 725836) (p4 1243268 5093870 7805291 6912264)))
  (pN4
    (pN4 (p4 1228327 814980 7928097 2495627) (p4 597615 1445692 898423 1144884) (p4 7208107 3215617 3661149 6762575) (p4 3750413 6673311 2029958 13349))
    (pN4 (p4 8370429 2053295 572916 1470391) (p4 206586 1836721 16719 2026588) (p4 2111592 8312132 4037572 6386152) (p4 4342890 6080834 516515 1526792))
    (pN4 (p4 3123881 7299843 5457216 4966508) (p4 4542043 5881681 4710917 5712807) (p4 7226691 3197033 3348863 7074861) (p4 5932443 4491281 3552845 6870879))
    (pN4 (p4 6992757 3430967 2948248 7475476) (p4 5975275 4448449 5953935 4469789) (p4 8294048 2129676 6720638 3703086) (p4 83202 1960105 2521720 7902004)))
  (pN4
    (pN4 (p4 4993407 1462456 5066921 1388942) (p4 2610618 3845245 7053792 7782488) (p4 1279750 5176113 667753 5788110) (p4 5644337 811526 3342414 3113449))
    (pN4 (p4 2595171 3860692 1543785 4912078) (p4 8025533 6810747 617750 5838113) (p4 8241064 6595216 7959722 6876558) (p4 1502644 4953219 1379422 5076441))
    (pN4 (p4 4453474 2002389 1323418 5132445) (p4 333308 6122555 2832096 3623767) (p4 5010496 1445367 4595401 1860462) (p4 2616648 3839215 4140792 2315071))
    (pN4 (p4 327649 6128214 5093095 1362768) (p4 394631 6061232 7480714 7355566) (p4 4559277 1896586 7677567 7158713) (p4 7937443 6898837 4680016 1775847)))
  (pN4
    (pN4 (p4 2794501 7510498 8218805 2086194) (p4 1054579 870003 460054 1464528) (p4 7386752 2918247 244094 1680488) (p4 7763818 2541181 3769030 6535969))
    (pN4 (p4 2730283 7574716 7267004 3037995) (p4 7987519 2317480 2128142 8176857) (p4 7265347 3039652 4658506 5646493) (p4 4491714 5813285 3084393 7220606))
    (pN4 (p4 7005338 3299661 1530091 394491) (p4 7373062 2931937 6129628 4175371) (p4 754280 1170302 825852 1098730) (p4 8208586 2096413 5003086 5301913))
    (pN4 (p4 6350423 3954576 1936480 8368519) (p4 1465360 459222 8090913 2214086) (p4 956064 968518 2657351 7647648) (p4 5271638 5033361 5623725 4681274)))
private def fips204VecHHat : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 5453922 2194651 4303750 7075742) (p4 5265951 1284617 6481437 4661721) (p4 5695883 70101 3958144 5985637) (p4 7508667 1483391 1795703 2090553))
    (pN4 (p4 6167737 4910141 2708066 6839580) (p4 5147601 3898662 7151048 6909162) (p4 26968 5663645 4953143 5012728) (p4 139670 7658567 4587084 4475526))
    (pN4 (p4 3244087 2970970 5217070 8055258) (p4 1134988 6158190 2672979 3455576) (p4 3866030 3315032 6264415 203273) (p4 5138944 1826261 8371759 1725758))
    (pN4 (p4 5412306 1753102 4482850 4136962) (p4 806213 824228 1969489 2576903) (p4 4905051 5477711 952132 7699494) (p4 2761916 7780242 7682755 985465)))
  (pN4
    (pN4 (p4 1243831 4082350 3832562 1939992) (p4 1326091 1071442 3780471 6847464) (p4 5511472 797104 8293610 6130423) (p4 2063228 138571 2017554 1997590))
    (pN4 (p4 5780231 1445961 99299 2402444) (p4 5405296 2699848 4074200 1166813) (p4 3091718 2465263 7809361 6761766) (p4 5883442 1155258 2843684 7454639))
    (pN4 (p4 3693235 6398611 6245907 6439160) (p4 7971292 7337070 7654610 816830) (p4 2210744 4771951 2057348 4367200) (p4 1116979 6355379 708734 3651085))
    (pN4 (p4 5663933 185616 2809768 982957) (p4 1238711 3383374 1773350 2860172) (p4 6680272 2563261 7553384 2749772) (p4 596423 112554 7759143 721428)))
  (pN4
    (pN4 (p4 7503422 5438843 1248268 6866861) (p4 2240662 6919014 3584614 1903105) (p4 3572078 7615167 6670858 7615572) (p4 3503111 229459 1808113 6562360))
    (pN4 (p4 1694600 2341568 5036512 3569182) (p4 1794699 4521407 5680508 840057) (p4 407729 6329287 2019521 1863859) (p4 3892570 7592337 990711 4446133))
    (pN4 (p4 5557535 7538428 4002339 6199822) (p4 1819187 4470572 7699338 448166) (p4 5475194 1049407 5269076 854034) (p4 4705317 8004085 6348002 6794069))
    (pN4 (p4 445091 844367 2941465 7518506) (p4 713600 5645005 7778013 6897588) (p4 2263948 3326166 6268998 1576515) (p4 7386506 4808485 7577638 7668537)))
  (pN4
    (pN4 (p4 5378800 4505931 5869151 3565919) (p4 2753125 4086318 1826155 1448998) (p4 5683645 2380447 3657370 3515199) (p4 697816 7308564 7907506 1431350))
    (pN4 (p4 5132660 726861 7513055 4497601) (p4 8375261 5863459 41868 3987576) (p4 412153 4675668 8177828 964731) (p4 8129777 565867 6328519 758786))
    (pN4 (p4 6605879 2134821 368534 7011763) (p4 2383537 414162 1051561 8066169) (p4 3162052 203140 323893 2423339) (p4 1221407 3741075 22232 3405855))
    (pN4 (p4 1656532 1968228 4377263 2381316) (p4 726263 5676229 4006889 6499692) (p4 6640831 3205112 7185150 1887949) (p4 8045177 6847483 4605009 1666149)))
private def fips204VecHS2 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 2267231 5237455 5350968 1544509) (p4 932892 3525560 6101163 7007570) (p4 7329348 1855536 3186119 3479388) (p4 4497897 3338050 4277933 4063446))
    (pN4 (p4 3864690 5387640 5272090 3284682) (p4 6345639 7042595 7579262 5473606) (p4 7276067 4616491 6719300 6333877) (p4 100013 5523729 649834 6774387))
    (pN4 (p4 2726551 3146542 1356383 4224224) (p4 5041316 7322034 2932980 7431863) (p4 5268333 6762261 1242714 4185084) (p4 301888 3048541 7880135 4986303))
    (pN4 (p4 7404803 7541695 857149 1859744) (p4 6176833 8330921 8072724 4939105) (p4 2273554 4042412 4006135 4194867) (p4 2449544 2692437 6730131 1436673)))
  (pN4
    (pN4 (p4 2718318 1766113 3649925 1669910) (p4 4645051 3433334 8053135 6630846) (p4 3971775 8006051 6766466 7007695) (p4 6216943 602582 234108 4924645))
    (pN4 (p4 1347518 2659572 5166841 780550) (p4 4965740 1316093 822067 1379402) (p4 3367274 6513813 5305913 2187396) (p4 576189 7235503 6185863 1551246))
    (pN4 (p4 6016079 1207958 4355798 4434204) (p4 7018968 3208254 5328892 5832825) (p4 5026826 6177355 6227726 125242) (p4 3451760 6815794 270487 3816752))
    (pN4 (p4 1261857 334600 4686754 979143) (p4 875190 1200967 6796195 4046181) (p4 2785855 4635023 1415133 8065113) (p4 809131 6093174 2772593 7617510)))
  (pN4
    (pN4 (p4 4296560 6635255 5208974 1263567) (p4 6266978 5681844 7968350 5487059) (p4 332424 4011015 4260943 5666185) (p4 3722626 4576043 8011335 3050938))
    (pN4 (p4 4261445 3627358 8308332 8320661) (p4 4456254 1761096 1379377 6901216) (p4 2239979 7122275 5922559 2740360) (p4 160917 5627498 1561236 2610266))
    (pN4 (p4 6537290 1620911 8049123 1917748) (p4 6056846 5079239 8322658 8156443) (p4 4267294 411654 4585402 1918639) (p4 710222 1710277 6052827 5453350))
    (pN4 (p4 3369012 7459998 1541999 1224287) (p4 4273372 7528188 6002597 2834991) (p4 5055210 2873532 186153 3955699) (p4 2299915 4364406 7434279 6533738)))
  (pN4
    (pN4 (p4 2558967 621144 8067868 6116780) (p4 1734179 867956 1805510 53526) (p4 6856244 1904126 5804740 850970) (p4 584402 7996797 6811269 8220094))
    (pN4 (p4 1109343 650031 2674442 7260585) (p4 1507330 6758497 8050399 7170604) (p4 5849963 664773 1811826 3006452) (p4 7402532 5652275 6107535 157725))
    (pN4 (p4 7740580 8211981 4054684 52256) (p4 3535012 4076246 4618364 2243376) (p4 6112424 3192144 1615755 7652293) (p4 10152 7311315 1799542 4212625))
    (pN4 (p4 2002922 4306603 4790554 383829) (p4 148239 545143 2973621 3989779) (p4 2158208 5464706 1056691 1101249) (p4 4402984 2953321 6009703 3270621)))
private def fips204VecHS4 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 6646951 5576184 2155349 7714496) (p4 5492791 3870651 2848076 6445176) (p4 1295272 437026 3870438 3215091) (p4 6851402 6398954 1857747 3733907))
    (pN4 (p4 825575 5809621 3459652 5105718) (p4 2367402 3625121 498458 5387940) (p4 4926888 3773547 1927917 7770415) (p4 4540207 617710 4383341 5330974))
    (pN4 (p4 4957671 3518544 5031795 4066640) (p4 623079 3081529 3061573 4583321) (p4 2660511 1951388 2455952 4174203) (p4 7106141 2871349 8230661 4505016))
    (pN4 (p4 1543900 5846631 2905305 4049972) (p4 900215 1836451 6858680 3226178) (p4 2713517 1598525 8261619 5941965) (p4 3019980 7876081 3749434 938683)))
  (pN4
    (pN4 (p4 791253 5427663 1942800 3472262) (p4 1635632 4813327 4624930 5090551) (p4 1223928 6063723 2849102 8340899) (p4 5778280 3541662 1631045 5741233))
    (pN4 (p4 1876304 964147 719850 5898594) (p4 8119962 7383954 3690570 1059920) (p4 2886159 5447115 362371 4392761) (p4 777451 6277275 4131399 5405853))
    (pN4 (p4 4752799 648527 7802486 5828606) (p4 3107304 8018997 3802851 2859393) (p4 202361 490000 3722310 1518874) (p4 2260109 5946015 4196175 7306010))
    (pN4 (p4 5732033 3883347 7290258 3947113) (p4 2234329 2151906 3699844 2517836) (p4 2000037 6804692 170967 7240113) (p4 2870879 3824099 1719356 3022063)))
  (pN4
    (pN4 (p4 6238171 4143323 308351 7087332) (p4 7719432 2204651 7303823 1895807) (p4 6135592 7920589 7250798 4126219) (p4 6927269 7273531 5165005 7135211))
    (pN4 (p4 2738178 1377393 410670 3811669) (p4 3199973 6955999 6699330 6450076) (p4 1221975 4053689 6564801 374894) (p4 2244802 3794108 5022812 7777811))
    (pN4 (p4 810818 441664 1868759 685346) (p4 5271842 7247830 6613310 7388392) (p4 4586814 2866821 2228413 2671590) (p4 4196352 6802699 2110214 4283659))
    (pN4 (p4 6617092 5465290 6784611 6168298) (p4 3616351 7509187 1085972 5127650) (p4 6267542 783476 5436286 3465138) (p4 3250449 4792219 8090448 7360791)))
  (pN4
    (pN4 (p4 3353375 3009606 5728553 6860953) (p4 6406806 4366112 738871 7925610) (p4 4179233 2538402 3003117 5573378) (p4 1868768 269704 776186 1383116))
    (pN4 (p4 7488751 5345159 1883368 834532) (p4 2198651 5975725 3785337 8028014) (p4 5337077 370771 1509513 372886) (p4 5341307 8034359 71625 219037))
    (pN4 (p4 637334 6030852 3707928 5780133) (p4 3867050 6349096 4845854 3377434) (p4 5337991 7005353 8379520 1080075) (p4 1867852 2362434 2563821 2527099))
    (pN4 (p4 331936 4889356 6450152 365061) (p4 3394917 7159303 3277802 4150941) (p4 4792458 1480181 2594527 8135496) (p4 1342254 7356052 1035639 7467180)))
private def fips204VecHS6 : PolyTree 8 :=
  pN4
  (pN4
    (pN4 (p4 5593680 3990146 5171684 4175992) (p4 1003070 4033335 4886370 2881781) (p4 3215771 7760486 8135509 4340840) (p4 4756896 1003260 1460349 6128163))
    (pN4 (p4 6626285 2954715 3493870 8243750) (p4 443521 5234434 5855655 2307184) (p4 2969438 7842417 165287 5079299) (p4 5823619 2398247 3183600 3000194))
    (pN4 (p4 5333261 2955681 4247871 829414) (p4 1080727 5001810 4212246 7092452) (p4 5262011 7101340 4230022 5028474) (p4 1116279 873854 4301199 3017897))
    (pN4 (p4 5404365 3080186 4425777 1060721) (p4 1365435 5339919 4603756 7537363) (p4 5760323 7653053 4835136 5686989) (p4 1828195 1639171 5119917 7148382)))
  (pN4
    (pN4 (p4 4771972 2543267 994560 2385741) (p4 6716810 5607350 7437778 3147283) (p4 6312485 2044696 7104750 4731813) (p4 3306302 2828217 3297558 4714325))
    (pN4 (p4 7078518 2009720 6268765 3094819) (p4 868299 7969622 7637954 8253712) (p4 1436479 3947089 7405125 3430170) (p4 402641 6702955 5570278 205543))
    (pN4 (p4 2474399 5149726 8231524 3339376) (p4 7234116 3154910 7862592 4596328) (p4 1736535 7663630 5616779 3976399) (p4 2742490 1915052 1494085 1479589))
    (pN4 (p4 1871564 2670010 3874927 5486315) (p4 7504174 1548087 4378888 7616160) (p4 2879486 6929700 3005968 7869124) (p4 4758334 2054015 8136584 2986841)))
  (pN4
    (pN4 (p4 8023842 3047253 991974 991811) (p4 3046764 7156833 4941601 4101091) (p4 1451089 7244158 4719464 2257424) (p4 8238455 5901723 3627645 1416221))
    (pN4 (p4 7647868 5561752 3538290 1577482) (p4 8059745 6224245 4451399 2741207) (p4 1093669 7889202 6366972 4907396) (p4 3510474 2176206 904592 2896565))
    (pN4 (p4 3256940 3139014 2542787 1468259) (p4 8295847 6264717 3755286 767554) (p4 5681938 1737604 5695386 794450) (p4 3795630 6318509 8363087 1548947))
    (pN4 (p4 2636923 3246598 3377972 3031045) (p4 2205817 902288 7500875 5240744) (p4 2502312 7665996 3970962 8178044) (p4 3526408 6776888 1168650 7462069)))
  (pN4
    (pN4 (p4 3430979 2514139 1009167 5460262) (p4 7487007 7089402 4267447 6721165) (p4 2885925 3014290 7106260 6781418) (p4 2039764 1261715 4447271 3216015))
    (pN4 (p4 5948364 4263901 6543043 4405373) (p4 6231308 3640431 5013159 1969075) (p4 2888596 7771722 8238036 4287538) (p4 4300645 8277357 7837257 6181278))
    (pN4 (p4 6794652 2450259 1528516 4029423) (p4 1572563 2538353 6926793 6357466) (p4 830372 7106345 44134 4784990) (p4 4568079 7773818 6021790 7692412))
    (pN4 (p4 4405267 4540772 8098927 6699315) (p4 341936 5787624 6275545 1805699) (p4 758503 3133957 551644 1391981) (p4 5654968 4960188 7688058 1458620)))

private theorem fips204ZetaFastTree_eq_lit : fips204ZetaFastTree = fips204ZetaLit := rfl
private theorem fips204ZetaTree_eq_lit : fips204ZetaTree = fips204ZetaLit :=
  fips204ZetaTree_eq_fast.trans fips204ZetaFastTree_eq_lit
private theorem fips204VecF_eq_lit : fips204VecF = fips204VecFLit := rfl
private theorem fips204VecG_eq_lit : fips204VecG = fips204VecGLit := rfl

private theorem fips204VecF_s2 :
    treeFwdAt fips204ZetaLit 1 1 (treeFwdAt fips204ZetaLit 1 0 fips204VecFLit) = fips204VecFS2 := rfl
private theorem fips204VecF_s4 :
    treeFwdAt fips204ZetaLit 1 3 (treeFwdAt fips204ZetaLit 1 2 fips204VecFS2) = fips204VecFS4 := rfl
private theorem fips204VecF_s6 :
    treeFwdAt fips204ZetaLit 1 5 (treeFwdAt fips204ZetaLit 1 4 fips204VecFS4) = fips204VecFS6 := rfl
private theorem fips204VecF_hat :
    treeFwdAt fips204ZetaLit 1 7 (treeFwdAt fips204ZetaLit 1 6 fips204VecFS6) = fips204VecFHat := rfl

private theorem fips204VecG_s2 :
    treeFwdAt fips204ZetaLit 1 1 (treeFwdAt fips204ZetaLit 1 0 fips204VecGLit) = fips204VecGS2 := rfl
private theorem fips204VecG_s4 :
    treeFwdAt fips204ZetaLit 1 3 (treeFwdAt fips204ZetaLit 1 2 fips204VecGS2) = fips204VecGS4 := rfl
private theorem fips204VecG_s6 :
    treeFwdAt fips204ZetaLit 1 5 (treeFwdAt fips204ZetaLit 1 4 fips204VecGS4) = fips204VecGS6 := rfl
private theorem fips204VecG_hat :
    treeFwdAt fips204ZetaLit 1 7 (treeFwdAt fips204ZetaLit 1 6 fips204VecGS6) = fips204VecGHat := rfl

private theorem fips204VecH_hat :
    treeMul fips204VecFHat fips204VecGHat = fips204VecHHat := rfl
private theorem fips204VecH_s2 :
    treeInvAt fips204ZetaLit 1 6 (treeInvAt fips204ZetaLit 1 7 fips204VecHHat) = fips204VecHS2 := rfl
private theorem fips204VecH_s4 :
    treeInvAt fips204ZetaLit 1 4 (treeInvAt fips204ZetaLit 1 5 fips204VecHS2) = fips204VecHS4 := rfl
private theorem fips204VecH_s6 :
    treeInvAt fips204ZetaLit 1 2 (treeInvAt fips204ZetaLit 1 3 fips204VecHS4) = fips204VecHS6 := rfl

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

private def fips204VecNegMulClosed (f : PolyTree 8) : PolyTree 8 :=
  PolyTree.ofFn (fun k =>
    (monoCoeff f 0 7 k + monoCoeff f 1 101 k + monoCoeff f 7 257 k + monoCoeff f 31 503 k +
     monoCoeff f 64 1009 k + monoCoeff f 127 1753 k + monoCoeff f 193 2580 k + monoCoeff f 255 8347681 k) % q) 0 8

private theorem fips204NegacyclicMul_vecG_closed (f : PolyTree 8) :
    fips204NegacyclicMul f fips204VecG = fips204VecNegMulClosed f := by
  apply PolyTree.ext
  intro k hk
  unfold fips204NegacyclicMul fips204VecNegMulClosed
  rw [PolyTree.get_ofFn _ 8 0 k hk, PolyTree.get_ofFn _ 8 0 k hk, Nat.zero_add]
  let gSum : Nat → Nat := fun i =>
    ((monoTerm f 0 7 k i + monoTerm f 1 101 k i) % q +
      ((monoTerm f 7 257 k i + monoTerm f 31 503 k i) % q +
        ((monoTerm f 64 1009 k i + monoTerm f 127 1753 k i) % q +
          (monoTerm f 193 2580 k i + monoTerm f 255 8347681 k i) % q) % q) % q) % q
  have hpoint : ∀ i : Nat, 0 ≤ i → i < 0 + 2 ^ 8 →
      negacyclicTerm f fips204VecG k i % q = gSum i % q := by
    intro i _ hi
    have hidxLt : (if i ≤ k then k - i else 256 + k - i) < 256 := by split <;> omega
    have hneg : negacyclicTerm f fips204VecG k i =
        if i ≤ k then (f.get i * fips204VecG.get (if i ≤ k then k - i else 256 + k - i)) % q
        else (q - (f.get i * fips204VecG.get (if i ≤ k then k - i else 256 + k - i)) % q) % q := by
      unfold negacyclicTerm; split <;> simp [*]
    rw [hneg]
    dsimp only [gSum]
    unfold monoTerm
    generalize hd : (if i ≤ k then k - i else 256 + k - i) = d at hidxLt ⊢
    have hg : fips204VecG.get d = fips204VecGCoeff d := by
      unfold fips204VecG; rw [PolyTree.get_ofFn _ 8 0 d hidxLt, Nat.zero_add]
    rw [hg]
    unfold fips204VecGCoeff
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
      sumModQTree_monoTerm f 127 1753 k (by decide) hk,
      sumModQTree_monoTerm f 193 2580 k (by decide) hk,
      sumModQTree_monoTerm f 255 8347681 k (by decide) hk]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem fips204VecH_prod :
    treeScale (treeInvAt fips204ZetaLit 1 0 (treeInvAt fips204ZetaLit 1 1 fips204VecHS6)) =
      fips204VecNegMulClosed fips204VecFLit := rfl

/-- **Theorem (`fips204_ntt_mul_eq_negacyclic_vecFG`)**:
Pure-Lean kernel-verified FIPS 204 Convolution Theorem on `(fips204VecF, fips204VecG)`:
`INTT(MultiplyNTT(NTT(f), NTT(g))) = negacyclicMul(f, g)` in `Z_8380417[X]/(X^256 + 1)`! -/
theorem fips204_ntt_mul_eq_negacyclic_vecFG :
    fips204NttInv (fips204MultiplyNTTs (fips204NttFwd fips204VecF) (fips204NttFwd fips204VecG)) =
      fips204NegacyclicMul fips204VecF fips204VecG := by
  rw [fips204NttFwd_eq_strict, fips204NttFwd_eq_strict, fips204MultiplyNTTs_eq_strict,
      fips204NttInv_eq_strict,
      treeScale_eq_strict, treeMul_eq_strict,
      treeFwdAt_eq_strict _ 0 (by decide), treeFwdAt_eq_strict _ 1 (by decide),
      treeFwdAt_eq_strict _ 2 (by decide), treeFwdAt_eq_strict _ 3 (by decide),
      treeFwdAt_eq_strict _ 4 (by decide), treeFwdAt_eq_strict _ 5 (by decide),
      treeFwdAt_eq_strict _ 6 (by decide), treeFwdAt_eq_strict _ 7 (by decide),
      treeFwdAt_eq_strict _ 0 (by decide), treeFwdAt_eq_strict _ 1 (by decide),
      treeFwdAt_eq_strict _ 2 (by decide), treeFwdAt_eq_strict _ 3 (by decide),
      treeFwdAt_eq_strict _ 4 (by decide), treeFwdAt_eq_strict _ 5 (by decide),
      treeFwdAt_eq_strict _ 6 (by decide), treeFwdAt_eq_strict _ 7 (by decide),
      treeInvAt_eq_strict _ 0 (by decide), treeInvAt_eq_strict _ 1 (by decide),
      treeInvAt_eq_strict _ 2 (by decide), treeInvAt_eq_strict _ 3 (by decide),
      treeInvAt_eq_strict _ 4 (by decide), treeInvAt_eq_strict _ 5 (by decide),
      treeInvAt_eq_strict _ 6 (by decide), treeInvAt_eq_strict _ 7 (by decide),
      fips204ZetaTree_eq_lit, fips204NegacyclicMul_vecG_closed,
      fips204VecF_eq_lit, fips204VecG_eq_lit,
      fips204VecF_s2, fips204VecF_s4, fips204VecF_s6, fips204VecF_hat,
      fips204VecG_s2, fips204VecG_s4, fips204VecG_s6, fips204VecG_hat,
      fips204VecH_hat, fips204VecH_s2, fips204VecH_s4, fips204VecH_s6, fips204VecH_prod]

/-! ### Machine-Byte Round-Trip & Convolution Composition on the 6,390 B x86-64 Binary -/

private def dsaZeroMem : Mem := fun _ => 0

private def dsaVecCtxAddr : BitVec 64 := 0x10000#64
private def dsaVecIoAddr : BitVec 64 := 0x20000#64

private def dsaVecReadable : List MemRange :=
  [(dsaVecCtxAddr, 2048#64), (dsaVecIoAddr, 4096#64)]

/-- Encode a `PolyTree 8` into a 1,024-byte little-endian `u32` region at `base` inside `Mem`. -/
private def memWithPoly (base : BitVec 64) (p : PolyTree 8) (bg : Mem) : Mem :=
  fun addr =>
    let off := (addr - base).toNat
    if off < 1024 then
      let v32 := BitVec.ofNat 32 (p.get (off / 4))
      if off % 4 = 0 then UInt8.ofBitVec (BitVec.extractLsb' 0 8 v32)
      else if off % 4 = 1 then UInt8.ofBitVec (BitVec.extractLsb' 8 8 v32)
      else if off % 4 = 2 then UInt8.ofBitVec (BitVec.extractLsb' 16 8 v32)
      else UInt8.ofBitVec (BitVec.extractLsb' 24 8 v32)
    else
      bg addr

private theorem memWithPoly_polyOfMem (base : BitVec 64) (p : PolyTree 8) (hp : PolyCanonical p) (bg : Mem) :
    polyOfMem (memWithPoly base p bg) base = p := by
  apply PolyTree.ext
  intro idx hidx
  rw [polyOfMem_get _ _ idx hidx]
  unfold readU32Nat
  have hsub0 : (base + BitVec.ofNat 64 (4 * idx) - base).toNat = 4 * idx := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub1 : (base + BitVec.ofNat 64 (4 * idx) + 1#64 - base).toNat = 4 * idx + 1 := by
    rw [bv64_add_ofNat_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub2 : (base + BitVec.ofNat 64 (4 * idx) + 2#64 - base).toNat = 4 * idx + 2 := by
    rw [bv64_add_ofNat_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub3 : (base + BitVec.ofNat 64 (4 * idx) + 3#64 - base).toNat = 4 * idx + 3 := by
    rw [bv64_add_ofNat_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  let a := base + BitVec.ofNat 64 (4 * idx)
  let v32 := BitVec.ofNat 32 (p.get idx)
  have hbyte0 : memWithPoly base p bg a = writeU32 bg a v32 a := by
    rw [writeU32_byte0]
    unfold memWithPoly
    dsimp only [a, v32]
    rw [hsub0, ite_true_of (by omega), ite_true_of (by omega), show (4 * idx) / 4 = idx by omega]
  have hbyte1 : memWithPoly base p bg (a + 1#64) = writeU32 bg a v32 (a + 1#64) := by
    rw [writeU32_byte1]
    unfold memWithPoly
    dsimp only [a, v32]
    rw [hsub1, ite_true_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show (4 * idx + 1) / 4 = idx by omega]
  have hbyte2 : memWithPoly base p bg (a + 2#64) = writeU32 bg a v32 (a + 2#64) := by
    rw [writeU32_byte2]
    unfold memWithPoly
    dsimp only [a, v32]
    rw [hsub2, ite_true_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_true_of (by omega), show (4 * idx + 2) / 4 = idx by omega]
  have hbyte3 : memWithPoly base p bg (a + 3#64) = writeU32 bg a v32 (a + 3#64) := by
    rw [writeU32_byte3]
    unfold memWithPoly
    dsimp only [a, v32]
    rw [hsub3, ite_true_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_false_of (by omega), show (4 * idx + 3) / 4 = idx by omega]
  have hreadEq : readU32 (memWithPoly base p bg) a = readU32 (writeU32 bg a v32) a := by
    unfold readU32
    rw [hbyte0, hbyte1, hbyte2, hbyte3]
  change (readU32 (memWithPoly base p bg) a).toNat = p.get idx
  rw [hreadEq, readU32_writeU32_same]
  dsimp only [v32]
  have hvLt : p.get idx < q := hp idx hidx
  have hv32 : p.get idx < 2 ^ 32 := Nat.lt_trans hvLt (by unfold q; decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]

private theorem memWithPoly_outside (base : BitVec 64) (p : PolyTree 8) (bg : Mem)
    (base2 : BitVec 64) (hdisj : DisjointSpan base 1024 base2 1024) :
    polyOfMem (memWithPoly base p bg) base2 = polyOfMem bg base2 := by
  apply PolyTree.ext
  intro idx hidx
  rw [polyOfMem_get _ _ idx hidx, polyOfMem_get _ _ idx hidx]
  unfold readU32Nat readU32 memWithPoly
  have hne : ∀ addr : BitVec 64, (∀ off : Nat, off < 1024 → addr ≠ base + BitVec.ofNat 64 off) →
      ¬ ((addr - base).toNat < 1024) := by
    intro addr hall hlt
    apply hall (addr - base).toNat hlt
    have : BitVec.ofNat 64 (addr - base).toNat = addr - base := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this, BitVec.add_comm, BitVec.sub_add_cancel]
  have h0 : ¬ ((base2 + BitVec.ofNat 64 (4 * idx) - base).toNat < 1024) :=
    hne _ (fun off hoff => (hdisj off (4 * idx) hoff (by omega)).symm)
  have h1 : ¬ ((base2 + BitVec.ofNat 64 (4 * idx) + 1#64 - base).toNat < 1024) :=
    hne _ (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (4 * idx + 1) hoff (by omega)).symm)
  have h2 : ¬ ((base2 + BitVec.ofNat 64 (4 * idx) + 2#64 - base).toNat < 1024) :=
    hne _ (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (4 * idx + 2) hoff (by omega)).symm)
  have h3 : ¬ ((base2 + BitVec.ofNat 64 (4 * idx) + 3#64 - base).toNat < 1024) :=
    hne _ (fun off hoff => by rw [bv64_add_ofNat_assoc]; exact (hdisj off (4 * idx + 3) hoff (by omega)).symm)
  simp only [h0, h1, h2, h3, ↓reduceIte]

private def mkDsaVecInit (op : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := dsaVecCtxAddr
  rsi := dsaVecIoAddr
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
  readable := dsaVecReadable

private theorem dsaVec_disjoint2048_1024 :
    DisjointSpan dsaVecCtxAddr 2048 dsaVecIoAddr 1024 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [dsaVecCtxAddr, dsaVecIoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hnat
  omega

private theorem dsaVec_ioDisjointFG :
    DisjointSpan dsaVecIoAddr 1024 (dsaVecIoAddr + 1024#64) 1024 := by
  intro i j hi hj heq
  rw [bv64_add_ofNat_assoc] at heq
  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq

private theorem dsaVec_stackDisjoint (op : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkDsaVecInit op mem).rsp0 4096 (mkDsaVecInit op mem).readable dsaVecReadable := by
  dsimp only [mkDsaVecInit]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [dsaVecReadable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [dsaVecReadable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem dsaVec_entryPreSat (op : BitVec 64) (mem : Mem) :
    SWEntryPreSat mlDsa87NttEntryPre (mkDsaVecInit op mem) dsaVecReadable := by
  dsimp only [mkDsaVecInit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [mlDsa87NttEntryPre] at hp
  · intro p hp
    simp only [mlDsa87NttEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
    · simp only [argAt4]
      refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
  · intro p hp; simp [mlDsa87NttEntryPre] at hp
  · intro p hp; simp [mlDsa87NttEntryPre] at hp
  · intro p hp; simp [mlDsa87NttEntryPre] at hp

/-- **Theorem (`mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_universal`)**:
**UNIVERSAL** 2-call FIPS 204 NTT→INTT round-trip proved **directly on the verbatim 6,390-byte
x86-64 binary** (`ExecStoreWorldLinked mlDsa87NttChunks.flatten`) for **EVERY** canonical
ML-DSA-87 polynomial `f ∈ Z_8380417[X]/(X^256 + 1)` (all `8380417^256` polynomials!), under
arbitrary `stackMem0` and universal `havoc1`/`havoc2`! -/
theorem mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_universal
    (f : PolyTree 8) (hf : PolyCanonical f)
    (stackMem0 : Mem) (havoc1 havoc2 : Nat → CallerSavedHavoc) :
    let mem0 := memWithPoly dsaVecIoAddr f dsaZeroMem
    ∃ (steps1 : Nat) (post1 : CallLinkState) (steps2 : Nat) (post2 : CallLinkState),
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc1 steps1
        (initCallLinkState (mkDsaVecInit 1#64 mem0) dsaVecReadable 4096 stackMem0) post1 ∧
      post1.halted = true ∧ post1.rax = 0#64 ∧
      zetaMontOfMem post1.mem (dsaVecCtxAddr + 1024#64) = fips204ZetaMontTree ∧
      polyOfMem post1.mem dsaVecIoAddr = fips204NttFwd f ∧
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc2 steps2
        (initCallLinkState (mkDsaVecInit 2#64 post1.mem) dsaVecReadable 4096 stackMem0) post2 ∧
      post2.halted = true ∧ post2.rax = 0#64 ∧
      polyOfMem post2.mem dsaVecIoAddr = f ∧
      post1.maxStackUsed ≤ 1688 ∧ post2.maxStackUsed ≤ 1688 := by
  let mem0 := memWithPoly dsaVecIoAddr f dsaZeroMem
  have hpoly0 : polyOfMem mem0 dsaVecIoAddr = f :=
    memWithPoly_polyOfMem dsaVecIoAddr f hf dsaZeroMem
  have h1 := mlDsa87Ntt_x86_bytes_nttFwd_eq
    (mkDsaVecInit 1#64 mem0) dsaVecReadable 4096 stackMem0
    rfl dsaVec_disjoint2048_1024 (by dsimp only [mkDsaVecInit]; rw [hpoly0]; exact hf)
    (by dsimp only [mkDsaVecInit]; decide) (by decide)
    (dsaVec_stackDisjoint 1#64 mem0) (dsaVec_entryPreSat 1#64 mem0) havoc1
  rcases h1 with ⟨steps1, post1, hexec1, _, hhalt1, hrax1, hzeta1, hfwd1, hcan1, _, _, _, _, _, _, _, _, _, hstk1⟩
  dsimp only [mkDsaVecInit] at hzeta1 hfwd1 hcan1
  rw [hpoly0] at hfwd1
  have h2 := mlDsa87Ntt_x86_bytes_nttInv_eq
    (mkDsaVecInit 2#64 post1.mem) dsaVecReadable 4096 stackMem0
    rfl dsaVec_disjoint2048_1024 hcan1
    (by dsimp only [mkDsaVecInit]; decide) (by decide)
    (dsaVec_stackDisjoint 2#64 post1.mem) (dsaVec_entryPreSat 2#64 post1.mem) havoc2
  rcases h2 with ⟨steps2, post2, hexec2, _, hhalt2, hrax2, _, hinv2, _, _, _, _, _, _, _, _, _, _, hstk2⟩
  dsimp only [mkDsaVecInit] at hinv2
  rw [hfwd1, fips204_ntt_intt_roundtrip_universal f hf] at hinv2
  exact ⟨steps1, post1, steps2, post2, hexec1, hhalt1, hrax1, hzeta1, hfwd1,
         hexec2, hhalt2, hrax2, hinv2, hstk1, hstk2⟩

/-- **Theorem (`mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_vector`)**:
Concrete 2-call FIPS 204 NTT→INTT round-trip on `fips204VecF` directly on the 6,390 B x86-64 binary. -/
theorem mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_vector
    (stackMem0 : Mem) (havoc1 havoc2 : Nat → CallerSavedHavoc) :
    let mem0 := memWithPoly dsaVecIoAddr fips204VecF dsaZeroMem
    ∃ (steps1 : Nat) (post1 : CallLinkState) (steps2 : Nat) (post2 : CallLinkState),
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc1 steps1
        (initCallLinkState (mkDsaVecInit 1#64 mem0) dsaVecReadable 4096 stackMem0) post1 ∧
      post1.halted = true ∧ post1.rax = 0#64 ∧
      zetaMontOfMem post1.mem (dsaVecCtxAddr + 1024#64) = fips204ZetaMontTree ∧
      polyOfMem post1.mem dsaVecIoAddr = fips204NttFwd fips204VecF ∧
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc2 steps2
        (initCallLinkState (mkDsaVecInit 2#64 post1.mem) dsaVecReadable 4096 stackMem0) post2 ∧
      post2.halted = true ∧ post2.rax = 0#64 ∧
      polyOfMem post2.mem dsaVecIoAddr = fips204VecF ∧
      post1.maxStackUsed ≤ 1688 ∧ post2.maxStackUsed ≤ 1688 :=
  mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_universal fips204VecF fips204VecF_canonical stackMem0 havoc1 havoc2

/-- **Theorem (`mlDsa87Ntt_x86_bytes_ntt_mul_roundtrip_vector`)**:
End-to-end 4-call NIST FIPS 204 Polynomial Multiplication Convolution Theorem proved **directly
on the verbatim 6,390-byte x86-64 binary** (`ExecStoreWorldLinked mlDsa87NttChunks.flatten`):
1. `op = 1` (Forward NTT) on `fips204VecF` → `fHat`,
2. `op = 1` (Forward NTT) on `fips204VecG` → `gHat`,
3. `op = 3` (Algorithm 45 pointwise `MultiplyNTT`) on `(fHat, gHat)` → `hHat` at `io + 2048`,
4. `op = 2` (Inverse NTT) on `hHat` → exact schoolbook negacyclic product
   `fips204NegacyclicMul fips204VecF fips204VecG` in `Z_8380417[X]/(X^256 + 1)`! -/
theorem mlDsa87Ntt_x86_bytes_ntt_mul_roundtrip_vector
    (stackMem0 : Mem) (havoc1 havoc2 havoc3 havoc4 : Nat → CallerSavedHavoc) :
    let memF := memWithPoly dsaVecIoAddr fips204VecF dsaZeroMem
    let memG := memWithPoly dsaVecIoAddr fips204VecG dsaZeroMem
    ∃ (s1 : Nat) (p1 : CallLinkState) (s2 : Nat) (p2 : CallLinkState)
      (s3 : Nat) (p3 : CallLinkState) (s4 : Nat) (p4 : CallLinkState),
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc1 s1
        (initCallLinkState (mkDsaVecInit 1#64 memF) dsaVecReadable 4096 stackMem0) p1 ∧
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc2 s2
        (initCallLinkState (mkDsaVecInit 1#64 memG) dsaVecReadable 4096 stackMem0) p2 ∧
      let memFG := memWithPoly dsaVecIoAddr (polyOfMem p1.mem dsaVecIoAddr)
                    (memWithPoly (dsaVecIoAddr + 1024#64) (polyOfMem p2.mem dsaVecIoAddr) dsaZeroMem)
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc3 s3
        (initCallLinkState (mkDsaVecInit 3#64 memFG) dsaVecReadable 4096 stackMem0) p3 ∧
      let memH := memWithPoly dsaVecIoAddr (polyOfMem p3.mem (dsaVecIoAddr + 2048#64)) dsaZeroMem
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc4 s4
        (initCallLinkState (mkDsaVecInit 2#64 memH) dsaVecReadable 4096 stackMem0) p4 ∧
      p1.halted = true ∧ p2.halted = true ∧ p3.halted = true ∧ p4.halted = true ∧
      p1.rax = 0#64 ∧ p2.rax = 0#64 ∧ p3.rax = 0#64 ∧ p4.rax = 0#64 ∧
      polyOfMem p4.mem dsaVecIoAddr = fips204NegacyclicMul fips204VecF fips204VecG := by
  let memF := memWithPoly dsaVecIoAddr fips204VecF dsaZeroMem
  let memG := memWithPoly dsaVecIoAddr fips204VecG dsaZeroMem
  have hpolyF : polyOfMem memF dsaVecIoAddr = fips204VecF :=
    memWithPoly_polyOfMem dsaVecIoAddr fips204VecF fips204VecF_canonical dsaZeroMem
  have hpolyG : polyOfMem memG dsaVecIoAddr = fips204VecG :=
    memWithPoly_polyOfMem dsaVecIoAddr fips204VecG fips204VecG_canonical dsaZeroMem
  have h1 := mlDsa87Ntt_x86_bytes_nttFwd_eq
    (mkDsaVecInit 1#64 memF) dsaVecReadable 4096 stackMem0
    rfl dsaVec_disjoint2048_1024 (by dsimp only [mkDsaVecInit]; rw [hpolyF]; exact fips204VecF_canonical)
    (by dsimp only [mkDsaVecInit]; decide) (by decide)
    (dsaVec_stackDisjoint 1#64 memF) (dsaVec_entryPreSat 1#64 memF) havoc1
  rcases h1 with ⟨s1, p1, hex1, _, hh1, hr1, _, hfwd1, hcan1, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkDsaVecInit] at hfwd1 hcan1
  rw [hpolyF] at hfwd1
  have h2 := mlDsa87Ntt_x86_bytes_nttFwd_eq
    (mkDsaVecInit 1#64 memG) dsaVecReadable 4096 stackMem0
    rfl dsaVec_disjoint2048_1024 (by dsimp only [mkDsaVecInit]; rw [hpolyG]; exact fips204VecG_canonical)
    (by dsimp only [mkDsaVecInit]; decide) (by decide)
    (dsaVec_stackDisjoint 1#64 memG) (dsaVec_entryPreSat 1#64 memG) havoc2
  rcases h2 with ⟨s2, p2, hex2, _, hh2, hr2, _, hfwd2, hcan2, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkDsaVecInit] at hfwd2 hcan2
  rw [hpolyG] at hfwd2
  let memFG := memWithPoly dsaVecIoAddr (polyOfMem p1.mem dsaVecIoAddr)
                (memWithPoly (dsaVecIoAddr + 1024#64) (polyOfMem p2.mem dsaVecIoAddr) dsaZeroMem)
  have hFG_f : polyOfMem memFG dsaVecIoAddr = polyOfMem p1.mem dsaVecIoAddr :=
    memWithPoly_polyOfMem dsaVecIoAddr _ hcan1 _
  have hFG_g : polyOfMem memFG (dsaVecIoAddr + 1024#64) = polyOfMem p2.mem dsaVecIoAddr := by
    rw [memWithPoly_outside dsaVecIoAddr _ _ (dsaVecIoAddr + 1024#64) dsaVec_ioDisjointFG]
    exact memWithPoly_polyOfMem (dsaVecIoAddr + 1024#64) _ hcan2 dsaZeroMem
  have h3 := mlDsa87Ntt_x86_bytes_multiplyNTTs_eq
    (mkDsaVecInit 3#64 memFG) dsaVecReadable 4096 stackMem0
    rfl
    (by dsimp only [mkDsaVecInit]; rw [hFG_f]; exact hcan1)
    (by dsimp only [mkDsaVecInit]; rw [hFG_g]; exact hcan2)
    (by dsimp only [mkDsaVecInit]; decide) (by decide)
    (dsaVec_stackDisjoint 3#64 memFG) (dsaVec_entryPreSat 3#64 memFG) havoc3
  rcases h3 with ⟨s3, p3, hex3, _, hh3, hr3, hmul3, hcan3, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkDsaVecInit] at hmul3 hcan3
  rw [hFG_f, hFG_g, hfwd1, hfwd2] at hmul3
  let memH := memWithPoly dsaVecIoAddr (polyOfMem p3.mem (dsaVecIoAddr + 2048#64)) dsaZeroMem
  have hH : polyOfMem memH dsaVecIoAddr = polyOfMem p3.mem (dsaVecIoAddr + 2048#64) :=
    memWithPoly_polyOfMem dsaVecIoAddr _ hcan3 dsaZeroMem
  have h4 := mlDsa87Ntt_x86_bytes_nttInv_eq
    (mkDsaVecInit 2#64 memH) dsaVecReadable 4096 stackMem0
    rfl dsaVec_disjoint2048_1024 (by dsimp only [mkDsaVecInit]; rw [hH]; exact hcan3)
    (by dsimp only [mkDsaVecInit]; decide) (by decide)
    (dsaVec_stackDisjoint 2#64 memH) (dsaVec_entryPreSat 2#64 memH) havoc4
  rcases h4 with ⟨s4, p4, hex4, _, hh4, hr4, _, hinv4, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkDsaVecInit] at hinv4
  rw [hH, hmul3, fips204_ntt_mul_eq_negacyclic_vecFG] at hinv4
  exact ⟨s1, p1, s2, p2, s3, p3, s4, p4, hex1, hex2, hex3, hex4,
         hh1, hh2, hh3, hh4, hr1, hr2, hr3, hr4, hinv4⟩

/-- **Theorem (`mlDsa87Ntt_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the flagship Option B
hardware theorem `mlDsa87Ntt_sw_pcc_sound` are jointly satisfiable. -/
theorem mlDsa87Ntt_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      1688 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlDsa87NttEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkDsaVecInit 1#64 dsaZeroMem, dsaVecReadable, 4096)
    ⟨by dsimp only [mkDsaVecInit]; decide, by decide,
     dsaVec_stackDisjoint 1#64 dsaZeroMem, dsaVec_entryPreSat 1#64 dsaZeroMem⟩

/-- **Theorem (`mlDsa87Ntt_x86_bytes_ops_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the universal algebraic
NTT/INTT/MultiplyNTT machine-byte theorems are jointly satisfiable. -/
theorem mlDsa87Ntt_x86_bytes_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 2048 p.1.rsi 1024 ∧
      PolyCanonical (polyOfMem p.1.mem0 p.1.rsi) ∧
      PolyCanonical (polyOfMem p.1.mem0 (p.1.rsi + 1024#64)) ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      1688 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlDsa87NttEntryPre p.1 p.2.1) := by
  let mem := memWithPoly dsaVecIoAddr fips204VecF (memWithPoly (dsaVecIoAddr + 1024#64) fips204VecG dsaZeroMem)
  have hf : PolyCanonical (polyOfMem mem dsaVecIoAddr) := by
    rw [memWithPoly_polyOfMem dsaVecIoAddr fips204VecF fips204VecF_canonical]; exact fips204VecF_canonical
  have hg : PolyCanonical (polyOfMem mem (dsaVecIoAddr + 1024#64)) := by
    rw [memWithPoly_outside dsaVecIoAddr fips204VecF _ (dsaVecIoAddr + 1024#64) dsaVec_ioDisjointFG,
        memWithPoly_polyOfMem (dsaVecIoAddr + 1024#64) fips204VecG fips204VecG_canonical]
    exact fips204VecG_canonical
  exact noble_nonvacuous_of_witness (mkDsaVecInit 3#64 mem, dsaVecReadable, 4096)
    ⟨dsaVec_disjoint2048_1024, hf, hg, by dsimp only [mkDsaVecInit]; decide, by decide,
     dsaVec_stackDisjoint 3#64 mem, dsaVec_entryPreSat 3#64 mem⟩

#noble_nonvacuous_check mlDsa87Ntt_sw_pcc_sound
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_montReduce_eq
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_barrettReduce_eq
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_multiplyNTTs_eq
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_nttFwd_eq
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_nttInv_eq
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_universal
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_ntt_intt_roundtrip_vector
#noble_nonvacuous_check mlDsa87Ntt_x86_bytes_ntt_mul_roundtrip_vector

end NobleMlDsa87FullByteProof
