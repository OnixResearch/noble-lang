/-
  NobleMlDsa87PolyFullByteProof.lean
  ==================================
  CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 204 ML-DSA-87 Polynomial
  Decomposition, Hint, Norm & Weight Full Algebraic + Machine-Byte Certification
  (`kernels/crypto/ml_dsa87_poly.nssa`, 5,185 B x86-64, 153 slots, 1,232 B frame,
  1,240 B static stack, 0 callees).

  Proven end-to-end directly on the verbatim 5,185-byte x86-64 binary
  (`mlDsa87PolyChunks.flatten`):
  1. Full `StoreWorld` Hardware-Byte Refinement (`mlDsa87Poly_sw_pcc_sound`):
     `validateStoreWorldLinked = true` (`rfl`), `checkSWProgDefInit = true` (`rfl`),
     `swStaticStackBound = 1240` (`rfl`), `checkSWEntryPreSat = true` (`rfl`),
     loop-invariant `SWProgSafe` discharging all 9 loops (Ops 1..8 + Op 6 scrub),
     System V AMD64 ABI & `memFramePreserved`, arbitrary `stackMem0`, universal `havoc`,
     and constructive non-vacuity (`mlDsa87Poly_entry_pre_nonvacuous`,
     `mlDsa87Poly_sw_pcc_sound_nonvacuous`, `mlDsa87Poly_x86_bytes_ops_nonvacuous`).
  2. Universal `op = 1` `Power2Round` (FIPS 204 Algorithm 35, `d = 13`):
     exact `(r1, r0)` equivalence, universal exact reconstruction `r1 * 2^13 + r0 = r`,
     and centered bounds `-4096 < r0 ≤ 4096 ∧ r1 < 1024` directly on verbatim x86-64 bytes.
  3. Universal `op = 2` `Decompose` (FIPS 204 Algorithm 36, `γ₂ = 261888`):
     exact division-free reciprocal `M44 = 33587233` equivalence to `decomposeExact`,
     signed centered bounds `-261888 ≤ r0 ≤ 261888 ∧ r1 < 16`, modular reconstruction
     `(r1 * 523776 + r0) % q = r`, and exact `r - r0_raw = q - 1` wraparound (`r1 = 0, r0 = -1`).
  4. Universal `op = 3` `HighBits` (Alg 37) and `op = 4` `LowBits` (Alg 38).
  5. Universal `op = 5` `MakeHint` (Alg 39, exact per-coeff bit and return count) and
     `op = 6` `UseHint` (Alg 40, both valid execution and fail-closed `-55` with full
     zero-scrub of `r1'` when any `h[i] > 1`).
  6. Universal 2-call Hardware Composition Theorem
     (`mlDsa87Poly_x86_bytes_useHint_makeHint_eq_highBits`):
     `UseHint(MakeHint(z, r), r) = HighBits((r + z) mod q)` directly on the verbatim
     5,185-byte x86-64 binary for ALL canonical `r` and `|z^±| ≤ γ₂`!
  7. Universal `op = 7` Centered Infinity-Norm Check (`||z||_∞ < 524168` & `z[i] < q`,
     including exact `max_norm` write-out and fail-closed `0` scrub + `-55` on out-of-range).
  8. Universal `op = 8` Hint-Weight Check (`sum(h) ≤ 75` & `h[i] ∈ {0, 1}`).
  9. Universal Fail-Closed Unknown Op (`op ∉ {1..8}`): returns `-44#64` with ZERO
     memory mutation (`post.mem = init.mem0`).

  Artifact Identity (`kernels/crypto/ml_dsa87_poly.nssa`):
  - `raw_ssa_blake3` (raw file): `6a6ac502eb3604ddf69653177a5cbc5d5f71b30b228a9beb26c0b6d03a57f894`
  - `ssa_blake3` (alpha-normalized Merkle): `e0687c9bb6ed6f4c002de09b4e85afc32553329cf1787f2d721918f282309d32`
  - `raw_linked_text_blake3` (`5,185 B`): `c094b5b4312958cdcf1a514760d3220f5db041a040d7d4f9033633ca81c9524c`
  - `linked_text_blake3` (domain-separated): `c7ad062bb3be7a0ec760f95ca85ed6e1d640e5ad6b7f7a2335ee263cbd1fab50`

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

namespace NobleMlDsa87PolyFullByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleMlDsa87Sem
open NobleOptionBTactics

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Exact `StoreWorldProg`, `StoreWorldEntryPre` & 5,185-Byte Machine Code
               for `kernels/crypto/ml_dsa87_poly.nssa`
    ============================================================================ -/

private def polyPrefix1 : StoreWorldStmt :=
  (.pair (.pair (.pair (.setConst 4 (0x0000000000000000#64)) (.pair (.setConst 5 (0x0000000000000001#64)) (.setConst 6 (0x0000000000000002#64)))) (.pair (.setConst 7 (0x0000000000000003#64)) (.pair (.setConst 8 (0x0000000000000004#64)) (.setConst 9 (0x0000000000000005#64))))) (.pair (.pair (.setConst 10 (0x0000000000000006#64)) (.pair (.setConst 11 (0x0000000000000007#64)) (.setConst 12 (0x0000000000000008#64)))) (.pair (.setConst 13 (0x000000000000000d#64)) (.pair (.setConst 14 (0x000000000000000f#64)) (.setConst 15 (0x0000000000000010#64))))))

private def polyPrefix2 : StoreWorldStmt :=
  (.pair (.pair (.pair (.setConst 16 (0x000000000000002c#64)) (.pair (.setConst 17 (0x000000000000004b#64)) (.setConst 18 (0x0000000000000100#64)))) (.pair (.setConst 19 (0x0000000000000400#64)) (.pair (.setConst 20 (0x0000000000000800#64)) (.setConst 21 (0x00000000000003ff#64))))) (.pair (.pair (.setConst 22 (0x00000000007fe001#64)) (.pair (.setConst 23 (0x00000000003ff000#64)) (.setConst 24 (0x0000000000000fff#64)))) (.pair (.setConst 25 (0x000000000003feff#64)) (.pair (.setConst 26 (0x000000000007fe00#64)) (.setConst 27 (0x0000000002008021#64))))))

private def polyPrefix3 : StoreWorldStmt :=
  (.pair (.pair (.pair (.setConst 28 (0x000000000007ff88#64)) (.pair (.binOp .add 29 1 19) (.binOp .add 30 1 20))) (.pair (.setConst 31 (0xffffffffffffffd4#64)) (.pair (.binOp .eq 32 2 5) (.binOp .eq 33 2 6)))) (.pair (.pair (.binOp .eq 34 2 7) (.pair (.binOp .eq 35 2 8) (.binOp .eq 36 2 9))) (.pair (.binOp .eq 37 2 10) (.pair (.binOp .eq 38 2 11) (.binOp .eq 39 2 12)))))

private def polyPrefixAll : StoreWorldStmt :=
  .pair polyPrefix1 (.pair polyPrefix2 polyPrefix3)

private def polyOp1IdxLoad : StoreWorldStmt :=
  (.pair (.binOp .shl 41 40 6) (.pair (.binOp .band 42 41 21) (.load .ram .u32 43 1 42)))

private def polyOp1Arith : StoreWorldStmt :=
  (.pair (.pair (.binOp .add 44 43 24) (.binOp .shr 45 44 13)) (.pair (.binOp .shl 46 45 13) (.binOp .sub 47 43 46)))

private def polyOp1Stores : StoreWorldStmt :=
  (.pair (.store .ram .u32 29 42 45) (.store .ram .u32 30 42 47))

private def polyOp1LoopBody : StoreWorldStmt :=
  .pair polyOp1IdxLoad (.pair polyOp1Arith polyOp1Stores)

private def polyOp1Body : StoreWorldStmt :=
  .pair (.forLoop 18 40 polyOp1LoopBody) (.copy 31 4)

private def polyIfOp1 : StoreWorldStmt :=
  .ifNz 32 polyOp1Body .nop

private def polyOp2IdxLoad : StoreWorldStmt :=
  (.pair (.binOp .shl 49 48 6) (.pair (.binOp .band 50 49 21) (.load .ram .u32 51 1 50)))

private def polyOp2ArithL : StoreWorldStmt :=
  (.pair (.pair (.binOp .add 52 51 25) (.binOp .mul 53 52 27)) (.pair (.binOp .shr 54 53 16) (.binOp .mul 55 54 26)))

private def polyOp2ArithR : StoreWorldStmt :=
  (.pair (.pair (.binOp .sub 56 51 55) (.binOp .eq 57 54 15)) (.pair (.binOp .band 58 54 14) (.binOp .sub 59 56 57)))

private def polyOp2Arith : StoreWorldStmt :=
  .pair polyOp2ArithL polyOp2ArithR

private def polyOp2Stores : StoreWorldStmt :=
  (.pair (.store .ram .u32 29 50 58) (.store .ram .u32 30 50 59))

private def polyOp2LoopBody : StoreWorldStmt :=
  .pair polyOp2IdxLoad (.pair polyOp2Arith polyOp2Stores)

private def polyOp2Body : StoreWorldStmt :=
  .pair (.forLoop 18 48 polyOp2LoopBody) (.copy 31 4)

private def polyIfOp2 : StoreWorldStmt :=
  .ifNz 33 polyOp2Body .nop

private def polyOp3IdxLoad : StoreWorldStmt :=
  (.pair (.binOp .shl 61 60 6) (.pair (.binOp .band 62 61 21) (.load .ram .u32 63 1 62)))

private def polyOp3Arith : StoreWorldStmt :=
  (.pair (.pair (.binOp .add 64 63 25) (.binOp .mul 65 64 27)) (.pair (.binOp .shr 66 65 16) (.binOp .band 67 66 14)))

private def polyOp3Store : StoreWorldStmt :=
  (.store .ram .u32 29 62 67)

private def polyOp3LoopBody : StoreWorldStmt :=
  .pair polyOp3IdxLoad (.pair polyOp3Arith polyOp3Store)

private def polyOp3Body : StoreWorldStmt :=
  .pair (.forLoop 18 60 polyOp3LoopBody) (.copy 31 4)

private def polyIfOp3 : StoreWorldStmt :=
  .ifNz 34 polyOp3Body .nop

private def polyOp4IdxLoad : StoreWorldStmt :=
  (.pair (.binOp .shl 69 68 6) (.pair (.binOp .band 70 69 21) (.load .ram .u32 71 1 70)))

private def polyOp4Arith : StoreWorldStmt :=
  (.pair (.pair (.binOp .add 72 71 25) (.pair (.binOp .mul 73 72 27) (.binOp .shr 74 73 16))) (.pair (.pair (.binOp .mul 75 74 26) (.binOp .sub 76 71 75)) (.pair (.binOp .eq 77 74 15) (.binOp .sub 78 76 77))))

private def polyOp4Store : StoreWorldStmt :=
  (.store .ram .u32 30 70 78)

private def polyOp4LoopBody : StoreWorldStmt :=
  .pair polyOp4IdxLoad (.pair polyOp4Arith polyOp4Store)

private def polyOp4Body : StoreWorldStmt :=
  .pair (.forLoop 18 68 polyOp4LoopBody) (.copy 31 4)

private def polyIfOp4 : StoreWorldStmt :=
  .ifNz 35 polyOp4Body .nop

private def polyOp5IdxLoads : StoreWorldStmt :=
  (.pair (.pair (.binOp .shl 81 80 6) (.binOp .band 82 81 21)) (.pair (.load .ram .u32 83 1 82) (.load .ram .u32 84 29 82)))

private def polyOp5A1 : StoreWorldStmt :=
  (.pair (.binOp .add 85 84 25) (.pair (.binOp .mul 86 85 27) (.binOp .shr 87 86 16)))

private def polyOp5A2 : StoreWorldStmt :=
  (.pair (.binOp .band 88 87 14) (.pair (.binOp .add 89 84 83) (.binOp .ule 90 22 89)))

private def polyOp5B1 : StoreWorldStmt :=
  (.pair (.binOp .mul 91 90 22) (.pair (.binOp .sub 92 89 91) (.binOp .add 93 92 25)))

private def polyOp5B2 : StoreWorldStmt :=
  (.pair (.pair (.binOp .mul 94 93 27) (.binOp .shr 95 94 16)) (.pair (.binOp .band 96 95 14) (.binOp .ne 97 88 96)))

private def polyOp5Arith : StoreWorldStmt :=
  .pair (.pair polyOp5A1 polyOp5A2) (.pair polyOp5B1 polyOp5B2)

private def polyOp5StoreAcc : StoreWorldStmt :=
  (.pair (.store .ram .u32 30 82 97) (.binOp .add 79 79 97))

private def polyOp5LoopBody : StoreWorldStmt :=
  .pair polyOp5IdxLoads (.pair polyOp5Arith polyOp5StoreAcc)

private def polyOp5Body : StoreWorldStmt :=
  .pair (.setConst 79 (0x0000000000000000#64)) (.pair (.forLoop 18 80 polyOp5LoopBody) (.copy 31 79))

private def polyIfOp5 : StoreWorldStmt :=
  .ifNz 36 polyOp5Body .nop

private def polyOp6IdxLoads : StoreWorldStmt :=
  (.pair (.pair (.binOp .shl 100 99 6) (.binOp .band 101 100 21)) (.pair (.load .ram .u32 102 1 101) (.load .ram .u32 103 30 101)))

private def polyOp6A1 : StoreWorldStmt :=
  (.pair (.pair (.binOp .ult 104 5 103) (.binOp .bor 98 98 104)) (.pair (.binOp .band 105 103 5) (.binOp .add 106 102 25)))

private def polyOp6A2 : StoreWorldStmt :=
  (.pair (.pair (.binOp .mul 107 106 27) (.binOp .shr 108 107 16)) (.pair (.binOp .mul 109 108 26) (.binOp .sub 110 102 109)))

private def polyOp6B1 : StoreWorldStmt :=
  (.pair (.pair (.binOp .eq 111 108 15) (.binOp .band 112 108 14)) (.pair (.binOp .sub 113 110 111) (.binOp .slt 114 4 113)))

private def polyOp6B2 : StoreWorldStmt :=
  (.pair (.pair (.binOp .mul 115 114 6) (.binOp .add 116 14 115)) (.pair (.binOp .mul 117 105 116) (.pair (.binOp .add 118 112 117) (.binOp .band 119 118 14))))

private def polyOp6Arith : StoreWorldStmt :=
  .pair (.pair polyOp6A1 polyOp6A2) (.pair polyOp6B1 polyOp6B2)

private def polyOp6Store : StoreWorldStmt :=
  (.store .ram .u32 29 101 119)

private def polyOp6LoopBody : StoreWorldStmt :=
  .pair polyOp6IdxLoads (.pair polyOp6Arith polyOp6Store)

private def polyOp6ScrubBody : StoreWorldStmt :=
  (.pair (.binOp .shl 121 120 6) (.pair (.binOp .band 122 121 21) (.store .ram .u32 29 122 4)))

private def polyOp6ScrubIf : StoreWorldStmt :=
  .ifNz 98 (.pair (.forLoop 18 120 polyOp6ScrubBody) (.setConst 31 (0xffffffffffffffc9#64))) (.copy 31 4)

private def polyOp6Body : StoreWorldStmt :=
  .pair (.setConst 98 (0x0000000000000000#64)) (.pair (.forLoop 18 99 polyOp6LoopBody) polyOp6ScrubIf)

private def polyIfOp6 : StoreWorldStmt :=
  .ifNz 37 polyOp6Body .nop

private def polyOp7IdxLoad : StoreWorldStmt :=
  (.pair (.binOp .shl 126 125 6) (.pair (.binOp .band 127 126 21) (.load .ram .u32 128 1 127)))

private def polyOp7Arith : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .ule 129 22 128) (.pair (.binOp .bor 124 124 129) (.binOp .ult 130 23 128))) (.pair (.binOp .sub 131 4 130) (.pair (.binOp .sub 132 22 128) (.binOp .bxor 133 128 132)))) (.pair (.pair (.binOp .band 134 133 131) (.pair (.binOp .bxor 135 128 134) (.binOp .ult 136 123 135))) (.pair (.pair (.binOp .sub 137 4 136) (.binOp .bxor 138 123 135)) (.pair (.binOp .band 139 138 137) (.binOp .bxor 123 123 139)))))

private def polyOp7LoopBody : StoreWorldStmt :=
  .pair polyOp7IdxLoad polyOp7Arith

private def polyOp7PostArith : StoreWorldStmt :=
  (.pair (.binOp .ult 140 123 28) (.pair (.binOp .eq 141 124 4) (.binOp .band 142 140 141)))

private def polyOp7PostIfs : StoreWorldStmt :=
  .pair (.ifNz 141 (.store .ram .u32 29 4 123) (.store .ram .u32 29 4 4)) (.ifNz 142 (.copy 31 4) (.setConst 31 (0xffffffffffffffc9#64)))

private def polyOp7Post : StoreWorldStmt :=
  .pair polyOp7PostArith polyOp7PostIfs

private def polyOp7Body : StoreWorldStmt :=
  .pair (.pair (.setConst 123 (0x0000000000000000#64)) (.setConst 124 (0x0000000000000000#64))) (.pair (.forLoop 18 125 polyOp7LoopBody) polyOp7Post)

private def polyIfOp7 : StoreWorldStmt :=
  .ifNz 38 polyOp7Body .nop

private def polyOp8IdxLoad : StoreWorldStmt :=
  (.pair (.binOp .shl 146 145 6) (.pair (.binOp .band 147 146 21) (.load .ram .u32 148 30 147)))

private def polyOp8Arith : StoreWorldStmt :=
  (.pair (.binOp .ult 149 5 148) (.pair (.binOp .bor 144 144 149) (.binOp .add 143 143 148)))

private def polyOp8LoopBody : StoreWorldStmt :=
  .pair polyOp8IdxLoad polyOp8Arith

private def polyOp8PostTail : StoreWorldStmt :=
  (.pair (.pair (.binOp .ule 150 143 17) (.binOp .eq 151 144 4)) (.pair (.binOp .band 152 150 151) (.ifNz 152 (.copy 31 4) (.setConst 31 (0xffffffffffffffc9#64)))))

private def polyOp8Post : StoreWorldStmt :=
  .pair (.store .ram .u32 29 4 143) polyOp8PostTail

private def polyOp8Body : StoreWorldStmt :=
  .pair (.pair (.setConst 143 (0x0000000000000000#64)) (.setConst 144 (0x0000000000000000#64))) (.pair (.forLoop 18 145 polyOp8LoopBody) polyOp8Post)

private def polyIfOp8 : StoreWorldStmt :=
  .ifNz 39 polyOp8Body .nop

private def polyMainOps : StoreWorldStmt :=
  .pair
    (.pair (.pair polyIfOp1 polyIfOp2) (.pair polyIfOp3 polyIfOp4))
    (.pair (.pair polyIfOp5 polyIfOp6) (.pair polyIfOp7 polyIfOp8))

def mlDsa87PolyProg : StoreWorldProg where
  numSlots := 153
  frameBytes := 1232
  retSlot := 31
  body := .pair polyPrefixAll polyMainOps

def mlDsa87PolyEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 64), (1, 4096)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def mlDsa87PolyChunks : List (List UInt8) :=
([
  [0x53, 0x48, 0x81, 0xec, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x2c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x4b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x03, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x00, 0xf0, 0x3f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0xff, 0xfe, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0xfe, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x21, 0x80, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x88, 0xff, 0x07, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x43, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x0b, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48],
  [0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0xe9, 0xdc, 0xfe, 0xff],
  [0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x85],
  [0xc0, 0x0f, 0x84, 0xb8, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84],
  [0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0x67, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x29, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xf1, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0xe9],
  [0xf6, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00],
  [0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x82, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x4a, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0],
  [0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0xe9, 0x9d, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x74, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x2a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c]
] ++
[
  [0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24],
  [0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0xe9, 0xbd, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24],
  [0x78, 0x02, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x81, 0x03],
  [0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x83, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x9c, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x03, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0xe9, 0x64, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xa3, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x69, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xd0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0xe9, 0x7e, 0xff, 0xff, 0xff, 0x48, 0xb8, 0xc9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0c, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xdd, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x03, 0x00],
  [0x00, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x09],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48],
  [0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x04, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x04],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x40, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48],
  [0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0xe9, 0x0a, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48],
  [0x85, 0xc0, 0x0f, 0x84, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00],
  [0x89, 0x04, 0x0f, 0xe9, 0x1b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0xf8, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xbf, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x04, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xc1, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x04, 0x00, 0x00, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48],
  [0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x04, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0xe9, 0x26, 0xff, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc9, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xd0, 0x04, 0x00, 0x00, 0x5b],
  [0xc3]
])

/-! ============================================================================
    SECTION 2: Exact Reflective Byte Validation, Stack Bound, DefInit & Non-Vacuity
    ============================================================================ -/

theorem mlDsa87Poly_validate_linked :
    validateStoreWorldLinked mlDsa87PolyProg [] mlDsa87PolyChunks mlDsa87PolyChunks = true := rfl

theorem mlDsa87Poly_static_stack_bound :
    swStaticStackBound mlDsa87PolyProg [] = 1240 := rfl

theorem mlDsa87Poly_entry_pre_sat :
    checkSWEntryPreSat mlDsa87PolyEntryPre = true := rfl

theorem mlDsa87Poly_def_init :
    checkSWProgDefInit mlDsa87PolyProg = true := rfl

theorem mlDsa87Poly_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 1240 init.readable writable ∧
      SWEntryPreSat mlDsa87PolyEntryPre init writable :=
  checkSWEntryPreSat_sound_full mlDsa87PolyEntryPre 1240 (by decide) rfl

/-! ============================================================================
    SECTION 3: Reusable Loop-Invariant Safety Machinery & Flagship Hardware
               Machine-Byte Refinement (`mlDsa87Poly_sw_pcc_sound`)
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

private theorem evalSW_pureArith_mem (stmt : StoreWorldStmt) (hp : isPureArithStmt stmt = true) :
    ∀ (e : SlotEnv) (st : World), (evalStoreWorldStmt [] stmt e st).2 = st := by
  induction stmt with
  | nop => intro _ _; rfl
  | setConst _ _ => intro _ _; rfl
  | copy _ _ => intro _ _; rfl
  | binOp _ _ _ _ => intro _ _; rfl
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
    simp only [evalStoreWorldStmt]
    rw [ih2 hp.2, ih1 hp.1]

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

private theorem swStmtSafe_pair {r w : List MemRange} {s1 s2 : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (h1 : SWStmtSafe [] r w s1 e st)
    (h2 : SWStmtSafe [] r w s2 (evalStoreWorldStmt [] s1 e st).1 (evalStoreWorldStmt [] s1 e st).2) :
    SWStmtSafe [] r w (.pair s1 s2) e st := ⟨h1, h2⟩

private theorem swStmtSafe_ifNz {r w : List MemRange} {cond : Nat} {t eB : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (ht : SWStmtSafe [] r w t e st) (he : SWStmtSafe [] r w eB e st) :
    SWStmtSafe [] r w (.ifNz cond t eB) e st := by
  change (if (e cond != 0#64) = true then SWStmtSafe [] r w t e st else SWStmtSafe [] r w eB e st)
  split
  · exact ht
  · exact he

private theorem swStmtSafe_ifNz_nop {r w : List MemRange} {cond : Nat} {t : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (ht : SWStmtSafe [] r w t e st) :
    SWStmtSafe [] r w (.ifNz cond t .nop) e st :=
  swStmtSafe_ifNz ht trivial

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

/-- Exact read-only slot invariant preserved across ALL 8 operations of `ml_dsa87_poly.nssa`. -/
private structure PolyInv (ctx io : BitVec 64) (e : SlotEnv) : Prop where
  s0  : e 0  = ctx
  s1  : e 1  = io
  s4  : e 4  = 0#64
  s5  : e 5  = 1#64
  s6  : e 6  = 2#64
  s7  : e 7  = 3#64
  s8  : e 8  = 4#64
  s9  : e 9  = 5#64
  s10 : e 10 = 6#64
  s11 : e 11 = 7#64
  s12 : e 12 = 8#64
  s13 : e 13 = 13#64
  s14 : e 14 = 15#64
  s15 : e 15 = 16#64
  s16 : e 16 = 44#64
  s17 : e 17 = 75#64
  s18 : e 18 = 256#64
  s19 : e 19 = 1024#64
  s20 : e 20 = 2048#64
  s21 : e 21 = 1023#64
  s22 : e 22 = 8380417#64
  s23 : e 23 = 4190208#64
  s24 : e 24 = 4095#64
  s25 : e 25 = 261887#64
  s26 : e 26 = 523776#64
  s27 : e 27 = 33587233#64
  s28 : e 28 = 524168#64
  s29 : e 29 = io + 1024#64
  s30 : e 30 = io + 2048#64

private def polyInvSlotsNotWritten (stmt : StoreWorldStmt) : Bool :=
  swSlotNotWritten 0 stmt && swSlotNotWritten 1 stmt &&
  swSlotNotWritten 4 stmt && swSlotNotWritten 5 stmt &&
  swSlotNotWritten 6 stmt && swSlotNotWritten 7 stmt &&
  swSlotNotWritten 8 stmt && swSlotNotWritten 9 stmt &&
  swSlotNotWritten 10 stmt && swSlotNotWritten 11 stmt &&
  swSlotNotWritten 12 stmt && swSlotNotWritten 13 stmt &&
  swSlotNotWritten 14 stmt && swSlotNotWritten 15 stmt &&
  swSlotNotWritten 16 stmt && swSlotNotWritten 17 stmt &&
  swSlotNotWritten 18 stmt && swSlotNotWritten 19 stmt &&
  swSlotNotWritten 20 stmt && swSlotNotWritten 21 stmt &&
  swSlotNotWritten 22 stmt && swSlotNotWritten 23 stmt &&
  swSlotNotWritten 24 stmt && swSlotNotWritten 25 stmt &&
  swSlotNotWritten 26 stmt && swSlotNotWritten 27 stmt &&
  swSlotNotWritten 28 stmt && swSlotNotWritten 29 stmt &&
  swSlotNotWritten 30 stmt

private theorem polyInv_preserved {ctx io : BitVec 64} (stmt : StoreWorldStmt)
    (h : polyInvSlotsNotWritten stmt = true) (e : SlotEnv) (w : World)
    (hinv : PolyInv ctx io e) :
    PolyInv ctx io (evalStoreWorldStmt [] stmt e w).1 := by
  simp only [polyInvSlotsNotWritten, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
    h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩,
    h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩
  exact
    { s0  := by rw [evalSW_preserves_unwritten [] 0 stmt h0]; exact hinv.s0
      s1  := by rw [evalSW_preserves_unwritten [] 1 stmt h1]; exact hinv.s1
      s4  := by rw [evalSW_preserves_unwritten [] 4 stmt h4]; exact hinv.s4
      s5  := by rw [evalSW_preserves_unwritten [] 5 stmt h5]; exact hinv.s5
      s6  := by rw [evalSW_preserves_unwritten [] 6 stmt h6]; exact hinv.s6
      s7  := by rw [evalSW_preserves_unwritten [] 7 stmt h7]; exact hinv.s7
      s8  := by rw [evalSW_preserves_unwritten [] 8 stmt h8]; exact hinv.s8
      s9  := by rw [evalSW_preserves_unwritten [] 9 stmt h9]; exact hinv.s9
      s10 := by rw [evalSW_preserves_unwritten [] 10 stmt h10]; exact hinv.s10
      s11 := by rw [evalSW_preserves_unwritten [] 11 stmt h11]; exact hinv.s11
      s12 := by rw [evalSW_preserves_unwritten [] 12 stmt h12]; exact hinv.s12
      s13 := by rw [evalSW_preserves_unwritten [] 13 stmt h13]; exact hinv.s13
      s14 := by rw [evalSW_preserves_unwritten [] 14 stmt h14]; exact hinv.s14
      s15 := by rw [evalSW_preserves_unwritten [] 15 stmt h15]; exact hinv.s15
      s16 := by rw [evalSW_preserves_unwritten [] 16 stmt h16]; exact hinv.s16
      s17 := by rw [evalSW_preserves_unwritten [] 17 stmt h17]; exact hinv.s17
      s18 := by rw [evalSW_preserves_unwritten [] 18 stmt h18]; exact hinv.s18
      s19 := by rw [evalSW_preserves_unwritten [] 19 stmt h19]; exact hinv.s19
      s20 := by rw [evalSW_preserves_unwritten [] 20 stmt h20]; exact hinv.s20
      s21 := by rw [evalSW_preserves_unwritten [] 21 stmt h21]; exact hinv.s21
      s22 := by rw [evalSW_preserves_unwritten [] 22 stmt h22]; exact hinv.s22
      s23 := by rw [evalSW_preserves_unwritten [] 23 stmt h23]; exact hinv.s23
      s24 := by rw [evalSW_preserves_unwritten [] 24 stmt h24]; exact hinv.s24
      s25 := by rw [evalSW_preserves_unwritten [] 25 stmt h25]; exact hinv.s25
      s26 := by rw [evalSW_preserves_unwritten [] 26 stmt h26]; exact hinv.s26
      s27 := by rw [evalSW_preserves_unwritten [] 27 stmt h27]; exact hinv.s27
      s28 := by rw [evalSW_preserves_unwritten [] 28 stmt h28]; exact hinv.s28
      s29 := by rw [evalSW_preserves_unwritten [] 29 stmt h29]; exact hinv.s29
      s30 := by rw [evalSW_preserves_unwritten [] 30 stmt h30]; exact hinv.s30 }

private theorem polyInv_update_fresh {ctx io : BitVec 64} {e : SlotEnv} {s : Nat} {v : BitVec 64}
    (hinv : PolyInv ctx io e) (hs : 31 ≤ s) : PolyInv ctx io (updateSlot e s v) :=
  { s0  := by simp [updateSlot, show (0 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s0
    s1  := by simp [updateSlot, show (1 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s1
    s4  := by simp [updateSlot, show (4 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s4
    s5  := by simp [updateSlot, show (5 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s5
    s6  := by simp [updateSlot, show (6 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s6
    s7  := by simp [updateSlot, show (7 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s7
    s8  := by simp [updateSlot, show (8 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s8
    s9  := by simp [updateSlot, show (9 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s9
    s10 := by simp [updateSlot, show (10 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s10
    s11 := by simp [updateSlot, show (11 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s11
    s12 := by simp [updateSlot, show (12 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s12
    s13 := by simp [updateSlot, show (13 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s13
    s14 := by simp [updateSlot, show (14 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s14
    s15 := by simp [updateSlot, show (15 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s15
    s16 := by simp [updateSlot, show (16 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s16
    s17 := by simp [updateSlot, show (17 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s17
    s18 := by simp [updateSlot, show (18 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s18
    s19 := by simp [updateSlot, show (19 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s19
    s20 := by simp [updateSlot, show (20 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s20
    s21 := by simp [updateSlot, show (21 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s21
    s22 := by simp [updateSlot, show (22 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s22
    s23 := by simp [updateSlot, show (23 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s23
    s24 := by simp [updateSlot, show (24 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s24
    s25 := by simp [updateSlot, show (25 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s25
    s26 := by simp [updateSlot, show (26 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s26
    s27 := by simp [updateSlot, show (27 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s27
    s28 := by simp [updateSlot, show (28 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s28
    s29 := by simp [updateSlot, show (29 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s29
    s30 := by simp [updateSlot, show (30 == s) = false from beq_false_of_ne (by omega)]; exact hinv.s30 }

private theorem polyOp1LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp1LoopBody e st := by
  unfold polyOp1LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp1IdxLoad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [hinv.s1, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · let p1 := evalStoreWorldStmt [] polyOp1IdxLoad e st
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp1Arith (by decide) p1.1 p1.2)
    have h42 : (evalStoreWorldStmt [] polyOp1Arith p1.1 p1.2).1 42 =
        (e 40 <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 := by
      rw [evalSW_preserves_unwritten [] 42 polyOp1Arith (by decide)]
      dsimp only [p1, polyOp1IdxLoad, evalStoreWorldStmt, evalScalarBinOp]
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    have hinv2 := polyInv_preserved polyOp1Arith (by decide) p1.1 p1.2
      (polyInv_preserved polyOp1IdxLoad (by decide) e st hinv)
    dsimp only [polyOp1Stores, SWStmtSafe, evalStoreWorldStmt, StoreWidth.byteWidth]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · rw [hinv2.s29, h42]
      exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _
    · rw [hinv2.s30, h42]
      exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyIfOp1_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp1 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp1Body
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 40 polyOp1LoopBody r w e st
      (by rw [hinv.s18]; decide) hinv
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp1LoopBody_safe hioR hioW e0 w0 hi,
                        polyInv_preserved polyOp1LoopBody (by decide) e0 w0 hi⟩)
  · trivial

private theorem polyOp2LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp2LoopBody e st := by
  unfold polyOp2LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp2IdxLoad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [hinv.s1, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · let p1 := evalStoreWorldStmt [] polyOp2IdxLoad e st
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp2Arith (by decide) p1.1 p1.2)
    have h50 : (evalStoreWorldStmt [] polyOp2Arith p1.1 p1.2).1 50 =
        (e 48 <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 := by
      rw [evalSW_preserves_unwritten [] 50 polyOp2Arith (by decide)]
      dsimp only [p1, polyOp2IdxLoad, evalStoreWorldStmt, evalScalarBinOp]
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    have hinv2 := polyInv_preserved polyOp2Arith (by decide) p1.1 p1.2
      (polyInv_preserved polyOp2IdxLoad (by decide) e st hinv)
    dsimp only [polyOp2Stores, SWStmtSafe, evalStoreWorldStmt, StoreWidth.byteWidth]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · rw [hinv2.s29, h50]
      exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _
    · rw [hinv2.s30, h50]
      exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyIfOp2_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp2 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp2Body
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 48 polyOp2LoopBody r w e st
      (by rw [hinv.s18]; decide) hinv
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp2LoopBody_safe hioR hioW e0 w0 hi,
                        polyInv_preserved polyOp2LoopBody (by decide) e0 w0 hi⟩)
  · trivial

private theorem polyOp3LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp3LoopBody e st := by
  unfold polyOp3LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp3IdxLoad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [hinv.s1, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · let p1 := evalStoreWorldStmt [] polyOp3IdxLoad e st
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp3Arith (by decide) p1.1 p1.2)
    have h62 : (evalStoreWorldStmt [] polyOp3Arith p1.1 p1.2).1 62 =
        (e 60 <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 := by
      rw [evalSW_preserves_unwritten [] 62 polyOp3Arith (by decide)]
      dsimp only [p1, polyOp3IdxLoad, evalStoreWorldStmt, evalScalarBinOp]
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    have hinv2 := polyInv_preserved polyOp3Arith (by decide) p1.1 p1.2
      (polyInv_preserved polyOp3IdxLoad (by decide) e st hinv)
    dsimp only [polyOp3Store, SWStmtSafe, StoreWidth.byteWidth]
    refine ⟨rfl, ?_⟩
    rw [hinv2.s29, h62]
    exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyIfOp3_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp3 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp3Body
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 60 polyOp3LoopBody r w e st
      (by rw [hinv.s18]; decide) hinv
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp3LoopBody_safe hioR hioW e0 w0 hi,
                        polyInv_preserved polyOp3LoopBody (by decide) e0 w0 hi⟩)
  · trivial

private theorem polyOp4LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp4LoopBody e st := by
  unfold polyOp4LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp4IdxLoad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [hinv.s1, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · let p1 := evalStoreWorldStmt [] polyOp4IdxLoad e st
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp4Arith (by decide) p1.1 p1.2)
    have h70 : (evalStoreWorldStmt [] polyOp4Arith p1.1 p1.2).1 70 =
        (e 68 <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 := by
      rw [evalSW_preserves_unwritten [] 70 polyOp4Arith (by decide)]
      dsimp only [p1, polyOp4IdxLoad, evalStoreWorldStmt, evalScalarBinOp]
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    have hinv2 := polyInv_preserved polyOp4Arith (by decide) p1.1 p1.2
      (polyInv_preserved polyOp4IdxLoad (by decide) e st hinv)
    dsimp only [polyOp4Store, SWStmtSafe, StoreWidth.byteWidth]
    refine ⟨rfl, ?_⟩
    rw [hinv2.s30, h70]
    exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyIfOp4_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp4 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp4Body
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 68 polyOp4LoopBody r w e st
      (by rw [hinv.s18]; decide) hinv
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp4LoopBody_safe hioR hioW e0 w0 hi,
                        polyInv_preserved polyOp4LoopBody (by decide) e0 w0 hi⟩)
  · trivial

private theorem polyOp5LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp5LoopBody e st := by
  unfold polyOp5LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp5IdxLoads, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv.s1, hinv.s6, hinv.s21]
      exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
    · rw [hinv.s29, hinv.s6, hinv.s21]
      exact spanInRanges_ptrPlus_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · let p1 := evalStoreWorldStmt [] polyOp5IdxLoads e st
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp5Arith (by decide) p1.1 p1.2)
    have h82 : (evalStoreWorldStmt [] polyOp5Arith p1.1 p1.2).1 82 =
        (e 80 <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 := by
      rw [evalSW_preserves_unwritten [] 82 polyOp5Arith (by decide)]
      dsimp only [p1, polyOp5IdxLoads, evalStoreWorldStmt, evalScalarBinOp]
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    have hinv2 := polyInv_preserved polyOp5Arith (by decide) p1.1 p1.2
      (polyInv_preserved polyOp5IdxLoads (by decide) e st hinv)
    dsimp only [polyOp5StoreAcc, SWStmtSafe, StoreWidth.byteWidth]
    refine ⟨⟨rfl, ?_⟩, trivial⟩
    rw [hinv2.s30, h82]
    exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyIfOp5_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp5 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp5Body
  refine swStmtSafe_pair (by trivial) ?_
  let p1 := evalStoreWorldStmt [] (.setConst 79 (0x0000000000000000#64)) e st
  have hinv1 := polyInv_preserved (.setConst 79 (0x0000000000000000#64)) (by decide) e st hinv
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 80 polyOp5LoopBody r w p1.1 p1.2
      (by rw [hinv1.s18]; decide) hinv1
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp5LoopBody_safe hioR hioW e0 w0 hi,
                        polyInv_preserved polyOp5LoopBody (by decide) e0 w0 hi⟩)
  · trivial

private theorem polyOp6LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp6LoopBody e st := by
  unfold polyOp6LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp6IdxLoads, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [hinv.s1, hinv.s6, hinv.s21]
      exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
    · rw [hinv.s30, hinv.s6, hinv.s21]
      exact spanInRanges_ptrPlus_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · let p1 := evalStoreWorldStmt [] polyOp6IdxLoads e st
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp6Arith (by decide) p1.1 p1.2)
    have h101 : (evalStoreWorldStmt [] polyOp6Arith p1.1 p1.2).1 101 =
        (e 99 <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 := by
      rw [evalSW_preserves_unwritten [] 101 polyOp6Arith (by decide)]
      dsimp only [p1, polyOp6IdxLoads, evalStoreWorldStmt, evalScalarBinOp]
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21]
    have hinv2 := polyInv_preserved polyOp6Arith (by decide) p1.1 p1.2
      (polyInv_preserved polyOp6IdxLoads (by decide) e st hinv)
    dsimp only [polyOp6Store, SWStmtSafe, StoreWidth.byteWidth]
    refine ⟨rfl, ?_⟩
    rw [hinv2.s29, h101]
    exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyOp6ScrubBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp6ScrubBody e st := by
  dsimp only [polyOp6ScrubBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, StoreWidth.byteWidth]
  simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [hinv.s29, hinv.s6, hinv.s21]
  exact spanInRanges_ptrPlus_shl2_u32 hioW (by decide) (by decide) (by decide) _

private theorem polyIfOp6_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp6 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp6Body
  refine swStmtSafe_pair (by trivial) ?_
  let p1 := evalStoreWorldStmt [] (.setConst 98 (0x0000000000000000#64)) e st
  have hinv1 := polyInv_preserved (.setConst 98 (0x0000000000000000#64)) (by decide) e st hinv
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 99 polyOp6LoopBody r w p1.1 p1.2
      (by rw [hinv1.s18]; decide) hinv1
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp6LoopBody_safe hioR hioW e0 w0 hi,
                        polyInv_preserved polyOp6LoopBody (by decide) e0 w0 hi⟩)
  · let p2 := evalStoreWorldStmt [] (.forLoop 18 99 polyOp6LoopBody) p1.1 p1.2
    have hinv2 := polyInv_preserved (.forLoop 18 99 polyOp6LoopBody) (by decide) p1.1 p1.2 hinv1
    unfold polyOp6ScrubIf
    apply swStmtSafe_ifNz
    · apply swStmtSafe_pair
      · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 120 polyOp6ScrubBody r w p2.1 p2.2
          (by rw [hinv2.s18]; decide) hinv2
          (fun _ _ hi => polyInv_update_fresh hi (by decide))
          (fun e0 w0 hi => ⟨polyOp6ScrubBody_safe hioW e0 w0 hi,
                            polyInv_preserved polyOp6ScrubBody (by decide) e0 w0 hi⟩)
      · trivial
    · trivial

private theorem polyOp7LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp7LoopBody e st := by
  unfold polyOp7LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp7IdxLoad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [hinv.s1, hinv.s6, hinv.s21]
    exact spanInRanges_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · exact swStmtSafe_of_pureArith r w polyOp7Arith (by decide) _ _

private theorem polyIfOp7_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp7 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp7Body
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  let p1 := evalStoreWorldStmt [] (.pair (.setConst 123 (0x0000000000000000#64)) (.setConst 124 (0x0000000000000000#64))) e st
  have hinv1 := polyInv_preserved (.pair (.setConst 123 (0x0000000000000000#64)) (.setConst 124 (0x0000000000000000#64))) (by decide) e st hinv
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 125 polyOp7LoopBody r w p1.1 p1.2
      (by rw [hinv1.s18]; decide) hinv1
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp7LoopBody_safe hioR e0 w0 hi,
                        polyInv_preserved polyOp7LoopBody (by decide) e0 w0 hi⟩)
  · let p2 := evalStoreWorldStmt [] (.forLoop 18 125 polyOp7LoopBody) p1.1 p1.2
    have hinv2 := polyInv_preserved (.forLoop 18 125 polyOp7LoopBody) (by decide) p1.1 p1.2 hinv1
    unfold polyOp7Post
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp7PostArith (by decide) p2.1 p2.2)
    have hinv3 := polyInv_preserved polyOp7PostArith (by decide) p2.1 p2.2 hinv2
    unfold polyOp7PostIfs
    apply swStmtSafe_pair
    · apply swStmtSafe_ifNz
      · dsimp only [SWStmtSafe, StoreWidth.byteWidth]
        refine ⟨rfl, ?_⟩
        rw [hinv3.s29, hinv3.s4]
        exact spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 1024 0#64 4 (by decide) (by decide)
      · dsimp only [SWStmtSafe, StoreWidth.byteWidth]
        refine ⟨rfl, ?_⟩
        rw [hinv3.s29, hinv3.s4]
        exact spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 1024 0#64 4 (by decide) (by decide)
    · apply swStmtSafe_ifNz <;> trivial

private theorem polyOp8LoopBody_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyOp8LoopBody e st := by
  unfold polyOp8LoopBody
  apply swStmtSafe_pair
  · dsimp only [polyOp8IdxLoad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, LoadWidth.byteWidth]
    simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [hinv.s30, hinv.s6, hinv.s21]
    exact spanInRanges_ptrPlus_shl2_u32 hioR (by decide) (by decide) (by decide) _
  · exact swStmtSafe_of_pureArith r w polyOp8Arith (by decide) _ _

private theorem polyIfOp8_safe {ctx io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : PolyInv ctx io e) :
    SWStmtSafe [] r w polyIfOp8 e st := by
  apply swStmtSafe_ifNz_nop
  unfold polyOp8Body
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) e st)
  let p1 := evalStoreWorldStmt [] (.pair (.setConst 143 (0x0000000000000000#64)) (.setConst 144 (0x0000000000000000#64))) e st
  have hinv1 := polyInv_preserved (.pair (.setConst 143 (0x0000000000000000#64)) (.setConst 144 (0x0000000000000000#64))) (by decide) e st hinv
  apply swStmtSafe_pair
  · exact swStmtSafe_forLoop_of_inv (PolyInv ctx io) 18 145 polyOp8LoopBody r w p1.1 p1.2
      (by rw [hinv1.s18]; decide) hinv1
      (fun _ _ hi => polyInv_update_fresh hi (by decide))
      (fun e0 w0 hi => ⟨polyOp8LoopBody_safe hioR e0 w0 hi,
                        polyInv_preserved polyOp8LoopBody (by decide) e0 w0 hi⟩)
  · let p2 := evalStoreWorldStmt [] (.forLoop 18 145 polyOp8LoopBody) p1.1 p1.2
    have hinv2 := polyInv_preserved (.forLoop 18 145 polyOp8LoopBody) (by decide) p1.1 p1.2 hinv1
    unfold polyOp8Post
    apply swStmtSafe_pair
    · dsimp only [SWStmtSafe, StoreWidth.byteWidth]
      refine ⟨rfl, ?_⟩
      rw [hinv2.s29, hinv2.s4]
      exact spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 1024 0#64 4 (by decide) (by decide)
    · unfold polyOp8PostTail
      apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) _ _)
      apply swStmtSafe_pair (swStmtSafe_of_pureArith r w _ (by decide) _ _)
      apply swStmtSafe_ifNz <;> trivial

private theorem polyPrefix_eval (ctx io op arg : BitVec 64) (mem : Mem) :
    let res := evalStoreWorldStmt [] polyPrefixAll (initSlotEnv ctx io op arg) { mem := mem }
    PolyInv ctx io res.1 ∧
    res.1 31 = -44#64 ∧
    res.1 32 = (if op == 1#64 then 1#64 else 0#64) ∧
    res.1 33 = (if op == 2#64 then 1#64 else 0#64) ∧
    res.1 34 = (if op == 3#64 then 1#64 else 0#64) ∧
    res.1 35 = (if op == 4#64 then 1#64 else 0#64) ∧
    res.1 36 = (if op == 5#64 then 1#64 else 0#64) ∧
    res.1 37 = (if op == 6#64 then 1#64 else 0#64) ∧
    res.1 38 = (if op == 7#64 then 1#64 else 0#64) ∧
    res.1 39 = (if op == 8#64 then 1#64 else 0#64) ∧
    res.2 = { mem := mem } := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem swStmtSafe_pair_poly (ctx : BitVec 64) {io : BitVec 64} {r w : List MemRange}
    {s1 s2 : StoreWorldStmt}
    (hpres : polyInvSlotsNotWritten s1 = true)
    (hs1 : ∀ e wd, PolyInv ctx io e → SWStmtSafe [] r w s1 e wd)
    (hs2 : ∀ e wd, PolyInv ctx io e → SWStmtSafe [] r w s2 e wd) :
    ∀ e wd, PolyInv ctx io e → SWStmtSafe [] r w (.pair s1 s2) e wd :=
  fun e wd hinv =>
    swStmtSafe_pair (hs1 e wd hinv) (hs2 _ _ (polyInv_preserved s1 hpres e wd hinv))

/-- **Theorem (`mlDsa87Poly_prog_safe`)**:
Complete pure-Lean 4.35 safety proof (`SWProgSafe mlDsa87PolyProg []`) for all 9 loops
of `kernels/crypto/ml_dsa87_poly.nssa` under `SWEntryPreSat mlDsa87PolyEntryPre`. -/
theorem mlDsa87Poly_prog_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    SWProgSafe mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  refine ⟨mlDsa87Poly_def_init, ?_⟩
  rcases hpre with ⟨_, hw, _, _, _⟩
  have hioPair := hw (1, 4096) (by simp [mlDsa87PolyEntryPre])
  simp only [argAt4] at hioPair
  have hioR : spanInRanges init.rsi (BitVec.ofNat 64 4096) init.readable := hioPair.2.1
  have hioW : spanInRanges init.rsi (BitVec.ofNat 64 4096) writable := hioPair.2.2
  change SWStmtSafe [] init.readable writable (.pair polyPrefixAll polyMainOps)
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  apply swStmtSafe_pair (swStmtSafe_of_pureArith init.readable writable polyPrefixAll (by decide) _ _)
  have hinv0 := (polyPrefix_eval init.rdi init.rsi init.rdx init.rcx init.mem0).1
  have h12 := swStmtSafe_pair_poly init.rdi (by decide : polyInvSlotsNotWritten polyIfOp1 = true)
    (polyIfOp1_safe hioR hioW) (polyIfOp2_safe hioR hioW)
  have h34 := swStmtSafe_pair_poly init.rdi (by decide : polyInvSlotsNotWritten polyIfOp3 = true)
    (polyIfOp3_safe hioR hioW) (polyIfOp4_safe hioR hioW)
  have h56 := swStmtSafe_pair_poly init.rdi (by decide : polyInvSlotsNotWritten polyIfOp5 = true)
    (polyIfOp5_safe hioR hioW) (polyIfOp6_safe hioR hioW)
  have h78 := swStmtSafe_pair_poly init.rdi (by decide : polyInvSlotsNotWritten polyIfOp7 = true)
    (polyIfOp7_safe hioR hioW) (polyIfOp8_safe hioR hioW)
  have h14 := swStmtSafe_pair_poly init.rdi (by decide : polyInvSlotsNotWritten (.pair polyIfOp1 polyIfOp2) = true) h12 h34
  have h58 := swStmtSafe_pair_poly init.rdi (by decide : polyInvSlotsNotWritten (.pair polyIfOp5 polyIfOp6) = true) h56 h78
  have hall := swStmtSafe_pair_poly init.rdi
    (by decide : polyInvSlotsNotWritten (.pair (.pair polyIfOp1 polyIfOp2) (.pair polyIfOp3 polyIfOp4)) = true)
    h14 h58
  unfold polyMainOps
  exact hall _ _ hinv0

/-- **Flagship Hardware Theorem (`mlDsa87Poly_sw_pcc_sound`)**:
ZERO-GAP End-to-End Hardware Machine-Code Certification for CNSA 2.0 NIST FIPS 204
ML-DSA-87 Polynomial Decomposition, Hint, Norm & Weight kernel
`kernels/crypto/ml_dsa87_poly.nssa` (exact 5,185-byte `noble-lower compile-store-world`
x86-64 binary, 1,240 B static stack, 0 callees) under arbitrary `stackMem0` and
universal `havoc`. -/
theorem mlDsa87Poly_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    let spec := evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  have hstack' : swStaticStackBound mlDsa87PolyProg [] ≤ stackLimit := by
    rw [mlDsa87Poly_static_stack_bound]; exact hstack
  have hsafe := mlDsa87Poly_prog_safe init writable hpre
  have hres := validateStoreWorldLinked_sound mlDsa87PolyProg []
    mlDsa87PolyChunks mlDsa87PolyChunks
    mlDsa87Poly_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [mlDsa87Poly_static_stack_bound] at hres
  exact hres

/-! ============================================================================
    SECTION 4: `u32`/`i32` Memory Bridge, Pure FIPS 204 Polynomial Specs &
               BitVec 64 Algebraic Equivalence Lemmas
    ============================================================================ -/

/-- Read the `idx`-th little-endian `u32` coefficient from `m` starting at `base`. -/
def readU32Nat (m : Mem) (base : BitVec 64) (idx : Nat) : Nat :=
  (readU32 m (base + BitVec.ofNat 64 (4 * idx))).toNat

/-- Signed two's-complement `i32` decoding of a `u32` value `v < 2^32`. -/
def i32OfU32 (v : Nat) : Int :=
  if v < 2 ^ 31 then (v : Int) else (v : Int) - (2 ^ 32 : Int)

/-- Exact signed centered low-order remainder `r0 ∈ [-261888, 261888]` of FIPS 204
Algorithm 36 `Decompose(r)` (`γ₂ = 261888`), including the `r - r0_raw = q - 1`
wraparound branch (`r0 = r - q ∈ [-261888, -1]`). -/
def decomposeR0Int (r : Nat) : Int :=
  let k : Nat := (261887 + r) / 523776
  if k = 16 then
    (r : Int) - (q : Int)
  else
    (r : Int) - ((k * 523776 : Nat) : Int)

/-- Centered absolute magnitude `|v^±| = min(v, q - v)` for `v ∈ [0, q)`. -/
def centeredAbsQ (v : Nat) : Nat :=
  if v ≤ 4190208 then v else 8380417 - v

/-- Exact count of `1`-hints produced by `MakeHint(z[i], r[i])` over `i ∈ [base, base + k)`. -/
def polyMakeHintCountAux (m : Mem) (io : BitVec 64) : Nat → Nat → Nat
  | _, 0 => 0
  | base, k + 1 =>
    (if makeHint (readU32Nat m io base) (readU32Nat m (io + 1024#64) base) then 1 else 0) +
    polyMakeHintCountAux m io (base + 1) k

/-- Exact total hint count produced by `MakeHint(z, r)` across all 256 coefficients. -/
def polyMakeHintCount (m : Mem) (io : BitVec 64) : Nat :=
  polyMakeHintCountAux m io 0 256

/-- Centered infinity-norm `max_{i ∈ [base, base + k)} |z[i]^±|` over a polynomial slice. -/
def polyMaxNormAux (m : Mem) (baseAddr : BitVec 64) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | idx, k + 1, acc =>
    let mag := centeredAbsQ (readU32Nat m baseAddr idx)
    polyMaxNormAux m baseAddr (idx + 1) k (if acc < mag then mag else acc)

/-- Centered infinity-norm `‖z‖_∞ = max_{i < 256} |z[i]^±|`. -/
def polyMaxNorm (m : Mem) (baseAddr : BitVec 64) : Nat :=
  polyMaxNormAux m baseAddr 0 256 0

/-- Exact sum of hint words `∑_{i ∈ [idx, idx + k)} h[i]`. -/
def polyHintSumAux (m : Mem) (baseAddr : BitVec 64) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | idx, k + 1, acc =>
    polyHintSumAux m baseAddr (idx + 1) k (acc + readU32Nat m baseAddr idx)

/-- Exact total hint weight `∑_{i < 256} h[i]`. -/
def polyHintSum (m : Mem) (baseAddr : BitVec 64) : Nat :=
  polyHintSumAux m baseAddr 0 256 0

private theorem polyMaxNormAux_lt_iff (m : Mem) (baseAddr : BitVec 64) (B : Nat) :
    ∀ (idx k acc : Nat),
      polyMaxNormAux m baseAddr idx k acc < B ↔
        acc < B ∧ (∀ i : Nat, idx ≤ i → i < idx + k → centeredAbsQ (readU32Nat m baseAddr i) < B)
  | idx, 0, acc => by
    simp only [polyMaxNormAux, Nat.add_zero]
    exact ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩
  | idx, k + 1, acc => by
    simp only [polyMaxNormAux]
    rw [polyMaxNormAux_lt_iff m baseAddr B (idx + 1) k]
    constructor
    · rintro ⟨hstep, hrest⟩
      have hacc : acc < B := by split at hstep <;> omega
      have hcur : centeredAbsQ (readU32Nat m baseAddr idx) < B := by split at hstep <;> omega
      refine ⟨hacc, fun i hi1 hi2 => ?_⟩
      by_cases heq : i = idx
      · rw [heq]; exact hcur
      · exact hrest i (by omega) (by omega)
    · rintro ⟨hacc, hall⟩
      have hcur : centeredAbsQ (readU32Nat m baseAddr idx) < B := hall idx (by omega) (by omega)
      refine ⟨by split <;> omega, fun i hi1 hi2 => hall i (by omega) (by omega)⟩

/-- **Theorem (`polyMaxNorm_lt_iff`)**:
`polyMaxNorm m base < B` iff every coefficient `i < 256` satisfies `|z[i]^±| < B` (for `0 < B`). -/
theorem polyMaxNorm_lt_iff (m : Mem) (baseAddr : BitVec 64) (B : Nat) (hB : 0 < B) :
    polyMaxNorm m baseAddr < B ↔
      ∀ i : Nat, i < 256 → centeredAbsQ (readU32Nat m baseAddr i) < B := by
  unfold polyMaxNorm
  rw [polyMaxNormAux_lt_iff]
  exact ⟨fun ⟨_, hall⟩ i hi => hall i (Nat.zero_le i) hi,
         fun hall => ⟨hB, fun i _ hi => hall i hi⟩⟩

private theorem polyMakeHintCountAux_le (m : Mem) (io : BitVec 64) :
    ∀ (base k : Nat), polyMakeHintCountAux m io base k ≤ k
  | _, 0 => Nat.le_refl 0
  | base, k + 1 => by
    simp only [polyMakeHintCountAux]
    have ih := polyMakeHintCountAux_le m io (base + 1) k
    split <;> omega

private theorem polyMakeHintCount_le (m : Mem) (io : BitVec 64) :
    polyMakeHintCount m io ≤ 256 :=
  polyMakeHintCountAux_le m io 0 256

private theorem polyHintSumAux_add (m : Mem) (baseAddr : BitVec 64) :
    ∀ (idx k acc d : Nat),
      polyHintSumAux m baseAddr idx k (acc + d) = polyHintSumAux m baseAddr idx k acc + d
  | _, 0, _, _ => rfl
  | idx, k + 1, acc, d => by
    simp only [polyHintSumAux]
    have hcomm : acc + d + readU32Nat m baseAddr idx = acc + readU32Nat m baseAddr idx + d := by omega
    rw [hcomm]
    exact polyHintSumAux_add m baseAddr (idx + 1) k (acc + readU32Nat m baseAddr idx) d

private theorem polyHintSumAux_lt_u64 (m : Mem) (baseAddr : BitVec 64) :
    ∀ (idx k acc : Nat),
      polyHintSumAux m baseAddr idx k acc ≤ acc + k * 2 ^ 32
  | _, 0, acc => by simp [polyHintSumAux]
  | idx, k + 1, acc => by
    simp only [polyHintSumAux]
    have hle := polyHintSumAux_lt_u64 m baseAddr (idx + 1) k (acc + readU32Nat m baseAddr idx)
    have hcur : readU32Nat m baseAddr idx < 2 ^ 32 := (readU32 m _).isLt
    have hmul : (k + 1) * 2 ^ 32 = 2 ^ 32 + k * 2 ^ 32 := by omega
    omega

private theorem polyHintSum_lt_u64 (m : Mem) (baseAddr : BitVec 64) :
    polyHintSum m baseAddr < 2 ^ 64 := by
  have h := polyHintSumAux_lt_u64 m baseAddr 0 256 0
  unfold polyHintSum
  omega

private theorem polyHintSumAux_le_of_bits (m : Mem) (baseAddr : BitVec 64) :
    ∀ (idx k acc : Nat),
      (∀ i : Nat, idx ≤ i → i < idx + k → readU32Nat m baseAddr i ≤ 1) →
      polyHintSumAux m baseAddr idx k acc ≤ acc + k
  | _, 0, acc, _ => by simp [polyHintSumAux]
  | idx, k + 1, acc, hbits => by
    simp only [polyHintSumAux]
    have hcur : readU32Nat m baseAddr idx ≤ 1 := hbits idx (by omega) (by omega)
    have hrest := polyHintSumAux_le_of_bits m baseAddr (idx + 1) k
      (acc + readU32Nat m baseAddr idx) (fun i h1 h2 => hbits i (by omega) (by omega))
    omega

/-! ### `u32` Memory Read/Write Disjointness & Round-Trip Lemmas -/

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

private theorem readU32Nat_writeU32_io_disjoint (m : Mem) (io : BitVec 64)
    {off1 off2 i j : Nat} (hi : i < 256) (hj : j < 256)
    (hlim1 : off1 + 1024 < 2 ^ 64) (hlim2 : off2 + 1024 < 2 ^ 64)
    (hsep : off1 + 4 * i + 4 ≤ off2 + 4 * j ∨ off2 + 4 * j + 4 ≤ off1 + 4 * i) (v : BitVec 32) :
    readU32Nat (writeU32 m ((io + BitVec.ofNat 64 off2) + BitVec.ofNat 64 (4 * j)) v)
      (io + BitVec.ofNat 64 off1) i =
      readU32Nat m (io + BitVec.ofNat 64 off1) i := by
  unfold readU32Nat
  rw [readU32_writeU32_disjoint]
  intro a b ha hb
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
  exact bv64_add_ne_of_lt (by omega) (by omega) (by rcases hsep with h1 | h2 <;> omega)

private theorem readU32Nat_writeU32_io0_vs_slot (m : Mem) (io : BitVec 64)
    {off2 i j : Nat} (hi : i < 256) (hj : j < 256)
    (hoff : 1024 ≤ off2) (hlim2 : off2 + 1024 < 2 ^ 64) (v : BitVec 32) :
    readU32Nat (writeU32 m ((io + BitVec.ofNat 64 off2) + BitVec.ofNat 64 (4 * j)) v) io i =
      readU32Nat m io i := by
  have h0 : io = io + BitVec.ofNat 64 0 := (BitVec.add_zero io).symm
  conv => lhs; arg 2; rw [h0]
  conv => rhs; arg 2; rw [h0]
  exact readU32Nat_writeU32_io_disjoint m io hi hj (by omega) hlim2 (Or.inl (by omega)) v

private theorem bv64_shl2_and1023_eq (i : Nat) (hi : i < 256) :
    (BitVec.ofNat 64 i <<< ((2#64 : BitVec 64).toNat % 64)) &&& 1023#64 =
      BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  have h1023 : (1023#64 : BitVec 64).toNat = 2 ^ 10 - 1 := rfl
  rw [h2, BitVec.toNat_and, h1023, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 2 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 2 < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64)]
  omega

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

private theorem i32OfU32_bv64_sub (r s : Nat)
    (hr : r < 2 ^ 30) (hs : s < 2 ^ 30) :
    i32OfU32 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r - BitVec.ofNat 64 s)).toNat =
      (r : Int) - (s : Int) := by
  unfold i32OfU32
  simp only [BitVec.extractLsb', BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
  by_cases hle : s ≤ r
  · have hsub : (2 ^ 64 - s + r) % 2 ^ 64 = r - s := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega : r - s < 2 ^ 32)]
    have hlt : r - s < 2 ^ 31 := by omega
    simp only [hlt, ↓reduceIte]
    omega
  · have hsub : (2 ^ 64 - s + r) % 2 ^ 64 = 2 ^ 64 + r - s := by omega
    have hmod32 : (2 ^ 64 + r - s) % 2 ^ 32 = 2 ^ 32 + r - s := by omega
    rw [hsub, hmod32]
    have hnotlt : ¬ (2 ^ 32 + r - s < 2 ^ 31) := by omega
    simp only [hnotlt, ↓reduceIte]
    omega

/-! ### Exact Algebraic & `BitVec 64` Bridges for FIPS 204 Algorithms 35–40 -/

private theorem bv_power2Round_r1_eq (r : Nat) (hr : r < q) :
    ((BitVec.ofNat 64 r + 4095#64) >>> ((13#64 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 ((power2Round r).1) := by
  unfold power2Round q at *
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have h13 : (13#64 : BitVec 64).toNat % 64 = 13 := rfl
  have h4095 : (4095#64 : BitVec 64).toNat = 4095 := rfl
  rw [h13, BitVec.toNat_ushiftRight, BitVec.toNat_add, h4095, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : r + 4095 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (r + 4095) / 8192 < 2 ^ 64)]

private theorem bv_power2Round_r0_eq (r : Nat) (hr : r < q) :
    let r1Bv := (BitVec.ofNat 64 r + 4095#64) >>> ((13#64 : BitVec 64).toNat % 64)
    let r0Bv := BitVec.ofNat 64 r - (r1Bv <<< ((13#64 : BitVec 64).toNat % 64))
    i32OfU32 (BitVec.extractLsb' 0 32 r0Bv).toNat = (power2Round r).2 := by
  dsimp only
  rw [bv_power2Round_r1_eq r hr]
  have hlt1 : (power2Round r).1 < 1024 := by
    have h := (power2Round_r0_bounds r hr).2.2
    exact h
  have hsh : BitVec.ofNat 64 (power2Round r).1 <<< ((13#64 : BitVec 64).toNat % 64) =
      BitVec.ofNat 64 ((power2Round r).1 * 8192) := by
    apply BitVec.eq_of_toNat_eq
    have h13 : (13#64 : BitVec 64).toNat % 64 = 13 := rfl
    rw [h13, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (power2Round r).1 < 2 ^ 64),
        Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : (power2Round r).1 * 2 ^ 13 < 2 ^ 64)]
  rw [hsh]
  have hsub := i32OfU32_bv64_sub r ((power2Round r).1 * 8192) (by unfold q at hr; omega) (by omega)
  rw [hsub]
  unfold power2Round
  dsimp only
  omega

private theorem nat_decompose_m44_div (k rem : Nat) (hk : k ≤ 16) (hrem : rem < 523776) :
    (523776 * k + rem) * 33587233 / 17592186044416 = k := by
  have hmul : (523776 * k + rem) * 33587233 = 17592186551808 * k + rem * 33587233 := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  rw [hmul]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Exact division-free `M44 = 33587233` quotient identity in 64-bit `BitVec` arithmetic
for ALL `r < 8380417`! -/
private theorem bv_decompose_k_eq (r : Nat) (hr : r < q) :
    (((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 ((261887 + r) / 523776) := by
  unfold q at hr
  apply BitVec.eq_of_toNat_eq
  have h44 : (44#64 : BitVec 64).toNat % 64 = 44 := rfl
  have hg : (261887#64 : BitVec 64).toNat = 261887 := rfl
  have hm : (33587233#64 : BitVec 64).toNat = 33587233 := rfl
  rw [h44, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_add, hg, hm,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : r + 261887 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (r + 261887) * 33587233 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (261887 + r) / 523776 < 2 ^ 64)]
  have hpow : (2 : Nat) ^ 44 = 17592186044416 := rfl
  have hrew : r + 261887 = 523776 * ((261887 + r) / 523776) + (261887 + r) % 523776 := by
    have hdm := Nat.div_add_mod (261887 + r) 523776; omega
  rw [hpow, hrew]
  exact nat_decompose_m44_div _ _ (by omega) (Nat.mod_lt _ (by decide))

private theorem bv_decompose_r1_eq (r : Nat) (hr : r < q) :
    let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    (kBv &&& 15#64) = BitVec.ofNat 64 (decomposeExact r).1 := by
  dsimp only
  rw [bv_decompose_k_eq r hr]
  unfold decomposeExact q at *
  dsimp only
  have hle : (261887 + r) / 523776 ≤ 16 := by omega
  apply BitVec.eq_of_toNat_eq
  have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [BitVec.toNat_and, h15, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (261887 + r) / 523776 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod]
  by_cases h16 : (261887 + r) / 523776 = 16
  · simp [h16]
  · simp only [h16, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (261887 + r) / 523776 < 2 ^ 4),
        Nat.mod_eq_of_lt (by omega : (261887 + r) / 523776 < 2 ^ 64)]

private theorem bv_decompose_r0_sub_form (r : Nat) (hr : r < q) :
    let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    let r0Raw := BitVec.ofNat 64 r - kBv * 523776#64
    let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
    r0Raw - wrap =
      BitVec.ofNat 64 r -
        BitVec.ofNat 64 (((261887 + r) / 523776) * 523776 +
          (if (261887 + r) / 523776 = 16 then 1 else 0)) := by
  dsimp only
  rw [bv_decompose_k_eq r hr]
  have hkmul : BitVec.ofNat 64 ((261887 + r) / 523776) * 523776#64 =
      BitVec.ofNat 64 (((261887 + r) / 523776) * 523776) := by
    apply BitVec.eq_of_toNat_eq
    unfold q at hr
    have hle : (261887 + r) / 523776 ≤ 16 := by omega
    have h523 : (523776#64 : BitVec 64).toNat = 523776 := rfl
    rw [BitVec.toNat_mul, h523, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (261887 + r) / 523776 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ((261887 + r) / 523776) * 523776 < 2 ^ 64)]
  have hwrap : (if BitVec.ofNat 64 ((261887 + r) / 523776) == 16#64 then 1#64 else 0#64) =
      BitVec.ofNat 64 (if (261887 + r) / 523776 = 16 then 1 else 0) := by
    unfold q at hr
    have hle : (261887 + r) / 523776 ≤ 16 := by omega
    by_cases h16 : (261887 + r) / 523776 = 16
    · rw [h16]; decide
    · have hne : BitVec.ofNat 64 ((261887 + r) / 523776) ≠ 16#64 := by
        intro heq
        have hn := congrArg BitVec.toNat heq
        have h16n : (16#64 : BitVec 64).toNat = 16 := rfl
        rw [h16n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (261887 + r) / 523776 < 2 ^ 64)] at hn
        exact h16 hn
      rw [beq_false_of_ne hne]; simp [h16]
  rw [hkmul, hwrap, BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  unfold q at hr
  have hle : (261887 + r) / 523776 ≤ 16 := by omega
  have hif : (if (261887 + r) / 523776 = 16 then 1 else 0) ≤ 1 := by split <;> decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ((261887 + r) / 523776) * 523776 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (if (261887 + r) / 523776 = 16 then 1 else 0) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ((261887 + r) / 523776) * 523776 + (if (261887 + r) / 523776 = 16 then 1 else 0) < 2 ^ 64)]

private theorem bv_decompose_r0_i32_eq (r : Nat) (hr : r < q) :
    let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    let r0Raw := BitVec.ofNat 64 r - kBv * 523776#64
    let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
    i32OfU32 (BitVec.extractLsb' 0 32 (r0Raw - wrap)).toNat = decomposeR0Int r := by
  dsimp only
  rw [bv_decompose_r0_sub_form r hr]
  unfold decomposeR0Int q at *
  dsimp only
  have hle : (261887 + r) / 523776 ≤ 16 := by omega
  have hsub := i32OfU32_bv64_sub r
    (((261887 + r) / 523776) * 523776 + (if (261887 + r) / 523776 = 16 then 1 else 0))
    (by omega) (by split <;> omega)
  rw [hsub]
  split <;> omega

/-- **Theorem (`decomposeR0Int_props`)**:
Exact centered bounds, exact modular reconstruction `(r1 * 2γ₂ + r0) % q = r`,
exact `lowBits` residue equivalence, and `q - 1` wraparound for `decomposeR0Int`. -/
theorem decomposeR0Int_props (r : Nat) (hr : r < q) :
    (-261888 : Int) ≤ decomposeR0Int r ∧
    decomposeR0Int r ≤ 261888 ∧
    ((decomposeR0Int r) % (q : Int)).toNat = lowBits r ∧
    (((decomposeExact r).1 : Int) * 523776 + decomposeR0Int r) % (q : Int) = (r : Int) ∧
    (r = q - 1 → (decomposeExact r).1 = 0 ∧ decomposeR0Int r = -1) := by
  unfold decomposeR0Int lowBits decomposeExact q at *
  dsimp only
  have hdiv : (261887 + r) / 523776 * 523776 ≤ 261887 + r := Nat.div_mul_le_self _ _
  have hrem : (261887 + r) % 523776 < 523776 := Nat.mod_lt _ (by decide)
  have hdm := Nat.div_add_mod (261887 + r) 523776
  by_cases h16 : (261887 + r) / 523776 = 16
  · simp only [h16, ↓reduceIte]
    have hrmod : r % 8380417 = r := Nat.mod_eq_of_lt hr
    rw [hrmod]
    refine ⟨by omega, by omega, by omega, by omega, fun hqm1 => ⟨trivial, by omega⟩⟩
  · simp only [h16, ↓reduceIte]
    have hle16 : (261887 + r) / 523776 ≤ 16 := by omega
    have hlt16 : (261887 + r) / 523776 < 16 := Nat.lt_of_le_of_ne hle16 h16
    refine ⟨by omega, by omega, ?_, ?_, fun hqm1 => by omega⟩
    · by_cases hmr : (261887 + r) / 523776 * 523776 ≤ r
      · omega
      · omega
    · omega

private theorem bv_decompose_r0_slt_zero_iff (r : Nat) (hr : r < q) :
    let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    let r0Raw := BitVec.ofNat 64 r - kBv * 523776#64
    let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
    BitVec.slt 0#64 (r0Raw - wrap) = decide (0 < lowBits r ∧ lowBits r ≤ gamma2) := by
  dsimp only
  rw [bv_decompose_r0_sub_form r hr]
  have hprops := decomposeR0Int_props r hr
  have hlow := hprops.2.2.1
  have hlo := hprops.1
  have hhi := hprops.2.1
  have hr0_def : decomposeR0Int r =
      (r : Int) - (((261887 + r) / 523776 * 523776 +
        (if (261887 + r) / 523776 = 16 then 1 else 0) : Nat) : Int) := by
    unfold decomposeR0Int q; dsimp only; split <;> omega
  have htoInt : (BitVec.ofNat 64 r -
      BitVec.ofNat 64 (((261887 + r) / 523776) * 523776 +
        (if (261887 + r) / 523776 = 16 then 1 else 0))).toInt = decomposeR0Int r := by
    unfold q at hr
    have hs_lt : ((261887 + r) / 523776) * 523776 + (if (261887 + r) / 523776 = 16 then 1 else 0) < 2 ^ 64 := by
      have hle : (261887 + r) / 523776 ≤ 16 := by omega
      split <;> omega
    rw [hr0_def, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt hs_lt]
    generalize hs_def : ((261887 + r) / 523776) * 523776 + (if (261887 + r) / 523776 = 16 then 1 else 0) = s at hr0_def hs_lt ⊢
    have hs_bound : -261888 ≤ (r : Int) - (s : Int) ∧ (r : Int) - (s : Int) ≤ 261888 := by
      rw [← hr0_def]; exact ⟨hlo, hhi⟩
    by_cases hsr : s ≤ r
    · have hsub : (2 ^ 64 - s + r) % 2 ^ 64 = r - s := by omega
      have hcond : 2 * (r - s) < 2 ^ 64 := by omega
      simp only [hsub, hcond, ↓reduceIte]; omega
    · have hsub : (2 ^ 64 - s + r) % 2 ^ 64 = 2 ^ 64 + r - s := by omega
      have hcond : ¬ (2 * (2 ^ 64 + r - s) < 2 ^ 64) := by omega
      simp only [hsub, hcond, ↓reduceIte]; omega
  rw [BitVec.slt, htoInt]
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  rw [h0]
  unfold gamma2 q at *
  by_cases hpos : 0 < decomposeR0Int r
  · have hlow_eq : lowBits r = (decomposeR0Int r).toNat := by
      rw [← hlow]; omega
    have hrhs : 0 < lowBits r ∧ lowBits r ≤ 261888 := by omega
    simp [hpos, hrhs]
  · have hnrhs : ¬ (0 < lowBits r ∧ lowBits r ≤ 261888) := by
      rw [← hlow]; omega
    simp [hpos, hnrhs]

private theorem bv_addModQ_eq (r z : Nat) (hr : r < q) (hz : z < q) :
    let raw := BitVec.ofNat 64 r + BitVec.ofNat 64 z
    let ge : BitVec 64 := if BitVec.ule 8380417#64 raw then 1#64 else 0#64
    raw - ge * 8380417#64 = BitVec.ofNat 64 ((r + z) % q) := by
  dsimp only
  unfold q at *
  apply BitVec.eq_of_toNat_eq
  have hraw : (BitVec.ofNat 64 r + BitVec.ofNat 64 z).toNat = r + z := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hule : BitVec.ule 8380417#64 (BitVec.ofNat 64 r + BitVec.ofNat 64 z) = decide (8380417 ≤ r + z) := by
    rw [BitVec.ule, hraw]; rfl
  rw [hule]
  by_cases hge : 8380417 ≤ r + z
  · simp only [hge, decide_true, ↓reduceIte]
    have hmul : (1#64 : BitVec 64) * 8380417#64 = 8380417#64 := by decide
    have hq : (8380417#64 : BitVec 64).toNat = 8380417 := rfl
    rw [hmul, BitVec.toNat_sub, hraw, hq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (r + z) % 8380417 < 2 ^ 64)]
    omega
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmul : (0#64 : BitVec 64) * 8380417#64 = 0#64 := by decide
    rw [hmul, BitVec.sub_zero, hraw, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (r + z) % 8380417 < 2 ^ 64)]
    omega

private theorem bv_useHint_eq (r h : Nat) (hr : r < q) (hh : h ≤ 1) :
    let hbit := BitVec.ofNat 64 h &&& 1#64
    let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    let r0Raw := BitVec.ofNat 64 r - kBv * 523776#64
    let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
    let r1 := kBv &&& 15#64
    let r0 := r0Raw - wrap
    let r0Pos : BitVec 64 := if BitVec.slt 0#64 r0 then 1#64 else 0#64
    let delta := 15#64 + r0Pos * 2#64
    let adj := hbit * delta
    (r1 + adj) &&& 15#64 = BitVec.ofNat 64 (useHint (h == 1) r) := by
  dsimp only
  rw [bv_decompose_r1_eq r hr, bv_decompose_r0_slt_zero_iff r hr]
  have hr1_lt : (decomposeExact r).1 < 16 := (decompose_bounds r hr).1
  unfold useHint lowBits
  dsimp only
  have hh_cases : h = 0 ∨ h = 1 := by omega
  rcases hh_cases with rfl | rfl
  · have hband0 : BitVec.ofNat 64 0 &&& 1#64 = 0#64 := by decide
    rw [hband0]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hmul0 : ∀ x : BitVec 64, 0#64 * x = 0#64 := fun x => by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hmul0, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, h15, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (decomposeExact r).1 < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : (decomposeExact r).1 < 2 ^ 4)]
  · have hband1 : BitVec.ofNat 64 1 &&& 1#64 = 1#64 := by decide
    rw [hband1]
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hpos : 0 < (decomposeExact r).2 ∧ (decomposeExact r).2 ≤ gamma2
    · simp only [hpos, and_self, decide_true, ↓reduceIte]
      have h17 : (1#64 : BitVec 64) * (15#64 + 1#64 * 2#64) = 17#64 := by decide
      rw [h17]
      apply BitVec.eq_of_toNat_eq
      have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
      have h17n : (17#64 : BitVec 64).toNat = 17 := rfl
      rw [BitVec.toNat_and, h15, BitVec.toNat_add, h17n, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (decomposeExact r).1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (decomposeExact r).1 + 17 < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : ((decomposeExact r).1 + 1) % 16 < 2 ^ 64)]
      omega
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h15v : (1#64 : BitVec 64) * (15#64 + 0#64 * 2#64) = 15#64 := by decide
      rw [h15v]
      apply BitVec.eq_of_toNat_eq
      have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
      rw [BitVec.toNat_and, BitVec.toNat_add, h15, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (decomposeExact r).1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (decomposeExact r).1 + (2 ^ 4 - 1) < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : ((decomposeExact r).1 + 15) % 16 < 2 ^ 64)]

/-- Constant-time branchless XOR-mask select exactness in `BitVec 64` (used in Op 7). -/
private theorem bv64_ct_select (a b : BitVec 64) (cond : Bool) :
    let c : BitVec 64 := if cond then 1#64 else 0#64
    a ^^^ ((a ^^^ b) &&& (0#64 - c)) = if cond then b else a := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : BitVec 64) - 0#64 = 0#64 := by decide
    rw [h0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp
  · simp only [↓reduceIte]
    have h1 : (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 := by decide
    rw [h1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true,
      Bool.and_true]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

/-! ============================================================================
    SECTION 5: Universal Machine-Byte Equivalences Directly on 5,185 B Binary
               (`mlDsa87PolyChunks.flatten`):
               Ops 1..8 (Power2Round, Decompose, HighBits, LowBits, MakeHint,
               UseHint valid + invalid scrub, 2-call UseHint∘MakeHint=HighBits,
               CheckNorm, CheckHintWt) & Fail-Closed Unknown Op (`-44`)
    ============================================================================ -/

private theorem evalSW_pair_eq (a b : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a b) e w =
      let p := evalStoreWorldStmt [] a e w
      evalStoreWorldStmt [] b p.1 p.2 := rfl

private theorem evalSW_pair4_eq (a1 a2 b1 b2 : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair (.pair a1 a2) (.pair b1 b2)) e w =
      let p1 := evalStoreWorldStmt [] a1 e w
      let p2 := evalStoreWorldStmt [] a2 p1.1 p1.2
      let p3 := evalStoreWorldStmt [] b1 p2.1 p2.2
      evalStoreWorldStmt [] b2 p3.1 p3.2 := rfl

private theorem evalSW_pair_forLoop_then (cntSlot iterSlot : Nat)
    (body after : StoreWorldStmt) (e : SlotEnv) (w : World) (n : Nat)
    (hcnt : (e cntSlot).toNat = n) :
    evalStoreWorldStmt [] (.pair (.forLoop cntSlot iterSlot body) after) e w =
      let pL := evalSWForIter (fun iv ev wv =>
        let (e1, w1) := evalStoreWorldStmt [] body ev wv
        (updateSlot e1 iterSlot (iv + 1#64), w1)) 0 n (updateSlot e iterSlot 0#64) w
      evalStoreWorldStmt [] after pL.1 pL.2 := by
  subst hcnt; rfl

private theorem evalSW_copy_eq (dst src : Nat) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.copy dst src) e w = (updateSlot e dst (e src), w) := rfl

private theorem evalSW_setConst_eq (dst : Nat) (imm : BitVec 64) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.setConst dst imm) e w = (updateSlot e dst imm, w) := rfl

private theorem evalSW_pair_two_setConst (s1 : Nat) (v1 : BitVec 64) (s2 : Nat) (v2 : BitVec 64)
    (rest : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair (.pair (.setConst s1 v1) (.setConst s2 v2)) rest) e w =
      evalStoreWorldStmt [] rest (updateSlot (updateSlot e s1 v1) s2 v2) w := rfl

private theorem updateSlot_self (e : SlotEnv) (s : Nat) (v : BitVec 64) :
    updateSlot e s v s = v := by simp [updateSlot]

private theorem snd_if_same {α β : Type} (c : Prop) [Decidable c] (a b : α) (w : β) :
    (if c then (a, w) else (b, w)).2 = w := by split <;> rfl

private theorem evalSW_ifNz_skip {c : Nat} {t : StoreWorldStmt} {e : SlotEnv} {w : World}
    (h : e c = 0#64) :
    evalStoreWorldStmt [] (.ifNz c t .nop) e w = (e, w) := by
  simp [evalStoreWorldStmt, h]

private theorem evalSW_ifNz_take {c : Nat} {t : StoreWorldStmt} {e : SlotEnv} {w : World}
    (h : e c = 1#64) :
    evalStoreWorldStmt [] (.ifNz c t .nop) e w = evalStoreWorldStmt [] t e w := by
  simp [evalStoreWorldStmt, h]

private theorem evalSW_ifNz_true {c : Nat} {t f : StoreWorldStmt} {e : SlotEnv} {w : World}
    (h : e c = 1#64) :
    evalStoreWorldStmt [] (.ifNz c t f) e w = evalStoreWorldStmt [] t e w := by
  simp [evalStoreWorldStmt, h]

private theorem evalSW_ifNz_false {c : Nat} {t f : StoreWorldStmt} {e : SlotEnv} {w : World}
    (h : e c = 0#64) :
    evalStoreWorldStmt [] (.ifNz c t f) e w = evalStoreWorldStmt [] f e w := by
  simp [evalStoreWorldStmt, h]

private theorem evalSW_polyProg_split (ctx io op arg : BitVec 64) (mem : Mem) :
    evalStoreWorldProg mlDsa87PolyProg [] ctx io op arg mem =
      let p0 := evalStoreWorldStmt [] polyPrefixAll (initSlotEnv ctx io op arg) { mem := mem }
      let pf := evalStoreWorldStmt [] polyMainOps p0.1 p0.2
      (pf.1 31, pf.2.mem) := by
  unfold evalStoreWorldProg mlDsa87PolyProg
  dsimp only
  rw [evalSW_pair_eq]

private theorem evalSW_polyMainOps_skip_all (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = (e, w) := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_skip h34]; dsimp only
  rw [evalSW_ifNz_skip h35]; dsimp only
  rw [evalSW_ifNz_skip h36]; dsimp only
  rw [evalSW_ifNz_skip h37]; dsimp only
  rw [evalSW_ifNz_skip h38]; dsimp only
  rw [evalSW_ifNz_skip h39]

private theorem evalSW_polyMainOps_op1 (e : SlotEnv) (w : World)
    (h32 : e 32 = 1#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp1Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_take h32]
  have q33 : (evalStoreWorldStmt [] polyOp1Body e w).1 33 = 0#64 := by rw [evalSW_preserves_unwritten [] 33 polyOp1Body (by decide)]; exact h33
  have q34 : (evalStoreWorldStmt [] polyOp1Body e w).1 34 = 0#64 := by rw [evalSW_preserves_unwritten [] 34 polyOp1Body (by decide)]; exact h34
  have q35 : (evalStoreWorldStmt [] polyOp1Body e w).1 35 = 0#64 := by rw [evalSW_preserves_unwritten [] 35 polyOp1Body (by decide)]; exact h35
  have q36 : (evalStoreWorldStmt [] polyOp1Body e w).1 36 = 0#64 := by rw [evalSW_preserves_unwritten [] 36 polyOp1Body (by decide)]; exact h36
  have q37 : (evalStoreWorldStmt [] polyOp1Body e w).1 37 = 0#64 := by rw [evalSW_preserves_unwritten [] 37 polyOp1Body (by decide)]; exact h37
  have q38 : (evalStoreWorldStmt [] polyOp1Body e w).1 38 = 0#64 := by rw [evalSW_preserves_unwritten [] 38 polyOp1Body (by decide)]; exact h38
  have q39 : (evalStoreWorldStmt [] polyOp1Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp1Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q33, evalSW_ifNz_skip q34, evalSW_ifNz_skip q35,
      evalSW_ifNz_skip q36, evalSW_ifNz_skip q37, evalSW_ifNz_skip q38, evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op2 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 1#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp2Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_take h33]
  have q34 : (evalStoreWorldStmt [] polyOp2Body e w).1 34 = 0#64 := by rw [evalSW_preserves_unwritten [] 34 polyOp2Body (by decide)]; exact h34
  have q35 : (evalStoreWorldStmt [] polyOp2Body e w).1 35 = 0#64 := by rw [evalSW_preserves_unwritten [] 35 polyOp2Body (by decide)]; exact h35
  have q36 : (evalStoreWorldStmt [] polyOp2Body e w).1 36 = 0#64 := by rw [evalSW_preserves_unwritten [] 36 polyOp2Body (by decide)]; exact h36
  have q37 : (evalStoreWorldStmt [] polyOp2Body e w).1 37 = 0#64 := by rw [evalSW_preserves_unwritten [] 37 polyOp2Body (by decide)]; exact h37
  have q38 : (evalStoreWorldStmt [] polyOp2Body e w).1 38 = 0#64 := by rw [evalSW_preserves_unwritten [] 38 polyOp2Body (by decide)]; exact h38
  have q39 : (evalStoreWorldStmt [] polyOp2Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp2Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q34, evalSW_ifNz_skip q35, evalSW_ifNz_skip q36,
      evalSW_ifNz_skip q37, evalSW_ifNz_skip q38, evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op3 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 1#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp3Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_take h34]
  have q35 : (evalStoreWorldStmt [] polyOp3Body e w).1 35 = 0#64 := by rw [evalSW_preserves_unwritten [] 35 polyOp3Body (by decide)]; exact h35
  have q36 : (evalStoreWorldStmt [] polyOp3Body e w).1 36 = 0#64 := by rw [evalSW_preserves_unwritten [] 36 polyOp3Body (by decide)]; exact h36
  have q37 : (evalStoreWorldStmt [] polyOp3Body e w).1 37 = 0#64 := by rw [evalSW_preserves_unwritten [] 37 polyOp3Body (by decide)]; exact h37
  have q38 : (evalStoreWorldStmt [] polyOp3Body e w).1 38 = 0#64 := by rw [evalSW_preserves_unwritten [] 38 polyOp3Body (by decide)]; exact h38
  have q39 : (evalStoreWorldStmt [] polyOp3Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp3Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q35, evalSW_ifNz_skip q36, evalSW_ifNz_skip q37,
      evalSW_ifNz_skip q38, evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op4 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 1#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp4Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_skip h34]; dsimp only
  rw [evalSW_ifNz_take h35]
  have q36 : (evalStoreWorldStmt [] polyOp4Body e w).1 36 = 0#64 := by rw [evalSW_preserves_unwritten [] 36 polyOp4Body (by decide)]; exact h36
  have q37 : (evalStoreWorldStmt [] polyOp4Body e w).1 37 = 0#64 := by rw [evalSW_preserves_unwritten [] 37 polyOp4Body (by decide)]; exact h37
  have q38 : (evalStoreWorldStmt [] polyOp4Body e w).1 38 = 0#64 := by rw [evalSW_preserves_unwritten [] 38 polyOp4Body (by decide)]; exact h38
  have q39 : (evalStoreWorldStmt [] polyOp4Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp4Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q36, evalSW_ifNz_skip q37, evalSW_ifNz_skip q38, evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op5 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 1#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp5Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_skip h34]; dsimp only
  rw [evalSW_ifNz_skip h35]; dsimp only
  rw [evalSW_ifNz_take h36]
  have q37 : (evalStoreWorldStmt [] polyOp5Body e w).1 37 = 0#64 := by rw [evalSW_preserves_unwritten [] 37 polyOp5Body (by decide)]; exact h37
  have q38 : (evalStoreWorldStmt [] polyOp5Body e w).1 38 = 0#64 := by rw [evalSW_preserves_unwritten [] 38 polyOp5Body (by decide)]; exact h38
  have q39 : (evalStoreWorldStmt [] polyOp5Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp5Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q37, evalSW_ifNz_skip q38, evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op6 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 1#64) (h38 : e 38 = 0#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp6Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_skip h34]; dsimp only
  rw [evalSW_ifNz_skip h35]; dsimp only
  rw [evalSW_ifNz_skip h36]; dsimp only
  rw [evalSW_ifNz_take h37]
  have q38 : (evalStoreWorldStmt [] polyOp6Body e w).1 38 = 0#64 := by rw [evalSW_preserves_unwritten [] 38 polyOp6Body (by decide)]; exact h38
  have q39 : (evalStoreWorldStmt [] polyOp6Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp6Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q38, evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op7 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 1#64) (h39 : e 39 = 0#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp7Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_skip h34]; dsimp only
  rw [evalSW_ifNz_skip h35]; dsimp only
  rw [evalSW_ifNz_skip h36]; dsimp only
  rw [evalSW_ifNz_skip h37]; dsimp only
  rw [evalSW_ifNz_take h38]
  have q39 : (evalStoreWorldStmt [] polyOp7Body e w).1 39 = 0#64 := by rw [evalSW_preserves_unwritten [] 39 polyOp7Body (by decide)]; exact h39
  rw [evalSW_ifNz_skip q39]

private theorem evalSW_polyMainOps_op8 (e : SlotEnv) (w : World)
    (h32 : e 32 = 0#64) (h33 : e 33 = 0#64) (h34 : e 34 = 0#64) (h35 : e 35 = 0#64)
    (h36 : e 36 = 0#64) (h37 : e 37 = 0#64) (h38 : e 38 = 0#64) (h39 : e 39 = 1#64) :
    evalStoreWorldStmt [] polyMainOps e w = evalStoreWorldStmt [] polyOp8Body e w := by
  unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5 polyIfOp6 polyIfOp7 polyIfOp8
  simp only [evalSW_pair_eq]
  rw [evalSW_ifNz_skip h32]; dsimp only
  rw [evalSW_ifNz_skip h33]; dsimp only
  rw [evalSW_ifNz_skip h34]; dsimp only
  rw [evalSW_ifNz_skip h35]; dsimp only
  rw [evalSW_ifNz_skip h36]; dsimp only
  rw [evalSW_ifNz_skip h37]; dsimp only
  rw [evalSW_ifNz_skip h38]; dsimp only
  rw [evalSW_ifNz_take h39]

/-! ### Unknown `op ∉ {1..8}`: Fail-Closed `-44` with ZERO Memory Mutation -/

private theorem mlDsa87PolyProg_unknown_op_exact (ctx io op arg : BitVec 64) (mem : Mem)
    (hne1 : op ≠ 1#64) (hne2 : op ≠ 2#64) (hne3 : op ≠ 3#64) (hne4 : op ≠ 4#64)
    (hne5 : op ≠ 5#64) (hne6 : op ≠ 6#64) (hne7 : op ≠ 7#64) (hne8 : op ≠ 8#64) :
    evalStoreWorldProg mlDsa87PolyProg [] ctx io op arg mem = (-44#64, mem) := by
  rw [evalSW_polyProg_split]
  have hp := polyPrefix_eval ctx io op arg mem
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv ctx io op arg) { mem := mem } = p0
  rw [hp0] at hp
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨_, h31, h32, h33, h34, h35, h36, h37, h38, h39, hmem⟩
  dsimp only at h31 h32 h33 h34 h35 h36 h37 h38 h39 hmem ⊢
  rw [evalSW_polyMainOps_skip_all e0 w0
    (by rw [h32, beq_false_of_ne hne1]; rfl)
    (by rw [h33, beq_false_of_ne hne2]; rfl)
    (by rw [h34, beq_false_of_ne hne3]; rfl)
    (by rw [h35, beq_false_of_ne hne4]; rfl)
    (by rw [h36, beq_false_of_ne hne5]; rfl)
    (by rw [h37, beq_false_of_ne hne6]; rfl)
    (by rw [h38, beq_false_of_ne hne7]; rfl)
    (by rw [h39, beq_false_of_ne hne8]; rfl)]
  dsimp only
  rw [h31, hmem]

/-- **Theorem (`mlDsa87Poly_x86_bytes_unknown_op_fail_closed`)**:
End-to-end fail-closed machine-byte equivalence for ALL unknown ops `op ∉ {1..8}`
directly on the verbatim 5,185-byte x86-64 binary `mlDsa87PolyChunks.flatten`:
returns `-44#64` with ZERO memory mutation (`post.mem = init.mem0`)! -/
theorem mlDsa87Poly_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hne1 : init.rdx ≠ 1#64) (hne2 : init.rdx ≠ 2#64) (hne3 : init.rdx ≠ 3#64) (hne4 : init.rdx ≠ 4#64)
    (hne5 : init.rdx ≠ 5#64) (hne6 : init.rdx ≠ 6#64) (hne7 : init.rdx ≠ 7#64) (hne8 : init.rdx ≠ 8#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = -44#64 ∧
        post.mem = init.mem0 ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [mlDsa87PolyProg_unknown_op_exact init.rdi init.rsi init.rdx init.rcx init.mem0
        hne1 hne2 hne3 hne4 hne5 hne6 hne7 hne8] at hrax hmemEq
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemEq, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-! ### Op 1: `Power2Round` (FIPS 204 Algorithm 35, `d = 13`) -/

private theorem polyOp1_step {ctx io : BitVec 64} {e : SlotEnv} {w : World} {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 40 = BitVec.ofNat 64 i)
    (hr : readU32Nat w.mem io i < q) :
    let res := evalStoreWorldStmt [] polyOp1LoopBody e w
    let r := readU32Nat w.mem io i
    PolyInv ctx io res.1 ∧
    readU32Nat res.2.mem (io + 1024#64) i = (power2Round r).1 ∧
    i32OfU32 (readU32Nat res.2.mem (io + 2048#64) i) = (power2Round r).2 ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
    (∀ j : Nat, j < 256 → j ≠ i →
      readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j ∧
      readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) := by
  have hinv_out := polyInv_preserved polyOp1LoopBody (by decide) e w hinv
  have hmem : (evalStoreWorldStmt [] polyOp1LoopBody e w).2.mem =
      let r := readU32Nat w.mem io i
      let r1Bv := (BitVec.ofNat 64 r + 4095#64) >>> ((13#64 : BitVec 64).toNat % 64)
      let r0Bv := BitVec.ofNat 64 r - (r1Bv <<< ((13#64 : BitVec 64).toNat % 64))
      writeU32
        (writeU32 w.mem ((io + 1024#64) + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 r1Bv))
        ((io + 2048#64) + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 r0Bv) := by
    simp only [polyOp1LoopBody, polyOp1IdxLoad, polyOp1Arith, polyOp1Stores,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s1, hinv.s6, hinv.s13, hinv.s21, hinv.s24, hinv.s29, hinv.s30, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]
  refine ⟨hinv_out, ?_, ?_, ?_, ?_⟩
  · rw [hmem]
    dsimp only
    rw [readU32Nat_writeU32_io_disjoint _ io hi hi (by decide) (by decide) (by omega),
        readU32Nat_writeU32_same, bv_power2Round_r1_eq _ hr]
    exact extract32_ofNat_toNat _ (by have hlt : (power2Round (readU32Nat w.mem io i)).1 < 1024 := (power2Round_r0_bounds _ hr).2.2; omega)
  · rw [hmem]
    dsimp only
    rw [readU32Nat_writeU32_same]
    exact bv_power2Round_r0_eq _ hr
  · intro j hj
    rw [hmem]
    dsimp only
    rw [readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide),
        readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide)]
  · intro j hj hne
    rw [hmem]
    dsimp only
    constructor
    · rw [readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega),
          readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega)]
    · rw [readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega),
          readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega)]

private theorem polyOp1_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 40 = BitVec.ofNat 64 base →
      (∀ j : Nat, j < 256 → readU32Nat w.mem io j < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp1LoopBody e0 w0
        (updateSlot e1 40 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
      (∀ j : Nat, base ≤ j → j < base + k →
        readU32Nat res.2.mem (io + 1024#64) j = (power2Round (readU32Nat w.mem io j)).1 ∧
        i32OfU32 (readU32Nat res.2.mem (io + 2048#64) j) = (power2Round (readU32Nat w.mem io j)).2) ∧
      (∀ j : Nat, j < base →
        readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j ∧
        readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j)
  | _, 0, _, _, _, hinv, _, _ =>
    ⟨hinv, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => ⟨rfl, rfl⟩⟩
  | base, k + 1, hlim, e, w, hinv, hiter, hcan => by
    simp only [evalSWForIter]
    have hst := polyOp1_step hinv (by omega : base < 256) hiter (hcan base (by omega))
    rcases hst with ⟨hinv1, hr1, hr0, hio1, hother1⟩
    let r1 := evalStoreWorldStmt [] polyOp1LoopBody e w
    have hiter1 : updateSlot r1.1 40 (BitVec.ofNat 64 base + 1#64) 40 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hcan1 : ∀ j : Nat, j < 256 → readU32Nat r1.2.mem io j < q := by
      intro j hj; rw [hio1 j hj]; exact hcan j hj
    have ih := polyOp1_loop_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 40 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1 hcan1
    rcases ih with ⟨hinvF, hioF, hdoneF, hprevF⟩
    refine ⟨hinvF, ?_, ?_, ?_⟩
    · intro j hj; rw [hioF j hj, hio1 j hj]
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq
        have hp := hprevF j (by omega)
        rw [hp.1, hp.2]; exact ⟨hr1, hr0⟩
      · have hd := hdoneF j (by omega) (by omega)
        rw [hio1 j (by omega)] at hd; exact hd
    · intro j hj
      have hp := hprevF j (by omega)
      have ho := hother1 j (by omega) (by omega)
      rw [hp.1, hp.2, ho.1, ho.2]; exact ⟨rfl, rfl⟩

/-- **Theorem (`mlDsa87Poly_x86_bytes_power2Round_eq`)**:
End-to-end universal machine-byte equivalence for `op = 1` (FIPS 204 Algorithm 35
`Power2Round`, `d = 13`) directly on the verbatim 5,185-byte x86-64 binary:
for ALL canonical polynomials `r[i] < q`, returns `0`, computes exact `(r1, r0)`,
and satisfies universal reconstruction `r1 * 2^13 + r0 = r` and centered bounds
`-4096 < r0 ≤ 4096 ∧ r1 < 1024` directly on the x86-64 output bytes! -/
theorem mlDsa87Poly_x86_bytes_power2Round_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (hcan : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i : Nat, i < 256 →
          let r := readU32Nat init.mem0 init.rsi i
          let r1 := readU32Nat post.mem (init.rsi + 1024#64) i
          let r0 := i32OfU32 (readU32Nat post.mem (init.rsi + 2048#64) i)
          r1 = (power2Round r).1 ∧
          r0 = (power2Round r).2 ∧
          (r1 : Int) * 8192 + r0 = (r : Int) ∧
          (-4096 : Int) < r0 ∧ r0 ≤ 4096 ∧ r1 < 1024 ∧
          readU32Nat post.mem init.rsi i = r) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 1#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 1#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op1 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  have hcnt : (e0 18).toNat = 256 := by rw [hinv0.s18]; rfl
  have hloop := polyOp1_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e0 40 0#64) w0 (polyInv_update_fresh hinv0 (by decide))
    (by simp [updateSlot]) (by rw [hw0]; exact hcan)
  unfold polyOp1Body at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 40 polyOp1LoopBody (.copy 31 4) e0 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e1, w1) := evalStoreWorldStmt [] polyOp1LoopBody ev wv
      (updateSlot e1 40 (iv + 1#64), w1)) 0 256 (updateSlot e0 40 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvF, hioF, hdoneF, _⟩
  dsimp only at hrax hmemEq
  rw [evalSW_copy_eq] at hrax hmemEq
  have hrax0 : post.rax = 0#64 := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; exact hinvF.s4
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax0, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  have hd := hdoneF i (Nat.zero_le i) hi
  have hio := hioF i hi
  rw [hw0] at hd hio
  have hrec := power2Round_reconstruct (readU32Nat init.mem0 init.rsi i) (hcan i hi)
  have hbnd := power2Round_r0_bounds (readU32Nat init.mem0 init.rsi i) (hcan i hi)
  dsimp only at hrec hbnd ⊢
  rw [hd.1, hd.2]
  exact ⟨rfl, rfl, hrec, hbnd.1, hbnd.2.1, hbnd.2.2, hio⟩

/-! ### Op 2: `Decompose` (FIPS 204 Algorithm 36, `γ₂ = 261888`, `M44 = 33587233`, Exact `q - 1` Wraparound) -/

private theorem evalSW_polyOp2_idxLoad {ctx io : BitVec 64} {e : SlotEnv} (w : World) {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 48 = BitVec.ofNat 64 i) :
    let p := evalStoreWorldStmt [] polyOp2IdxLoad e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧
    p.1 50 = BitVec.ofNat 64 (4 * i) ∧
    p.1 51 = BitVec.ofNat 64 (readU32Nat w.mem io i) := by
  refine ⟨polyInv_preserved polyOp2IdxLoad (by decide) e w hinv, ?_, ?_, ?_⟩
  · simp only [polyOp2IdxLoad, evalStoreWorldStmt]
  · simp only [polyOp2IdxLoad, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, hiter, bv64_shl2_and1023_eq i hi]
  · simp only [polyOp2IdxLoad, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s1, hinv.s6, hinv.s21, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]

private theorem evalSW_polyOp2_arithL {ctx io : BitVec 64} {e : SlotEnv} (w : World) {r : BitVec 64}
    (hinv : PolyInv ctx io e) (h51 : e 51 = r) :
    let p := evalStoreWorldStmt [] polyOp2ArithL e w
    let kBv := ((r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    PolyInv ctx io p.1 ∧ p.2 = w ∧
    p.1 50 = e 50 ∧ p.1 51 = r ∧ p.1 54 = kBv ∧ p.1 55 = kBv * 523776#64 := by
  refine ⟨polyInv_preserved polyOp2ArithL (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp2ArithL, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 50 polyOp2ArithL (by decide)]
  · rw [evalSW_preserves_unwritten [] 51 polyOp2ArithL (by decide)]; exact h51
  · simp only [polyOp2ArithL, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16, hinv.s25, hinv.s27, h51]
  · simp only [polyOp2ArithL, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16, hinv.s25, hinv.s26, hinv.s27, h51]

private theorem evalSW_polyOp2_arithR {ctx io : BitVec 64} {e : SlotEnv} (w : World) {r kBv : BitVec 64}
    (hinv : PolyInv ctx io e) (h51 : e 51 = r) (h54 : e 54 = kBv) (h55 : e 55 = kBv * 523776#64) :
    let p := evalStoreWorldStmt [] polyOp2ArithR e w
    let r0Raw := r - kBv * 523776#64
    let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
    PolyInv ctx io p.1 ∧ p.2 = w ∧
    p.1 50 = e 50 ∧ p.1 58 = kBv &&& 15#64 ∧ p.1 59 = r0Raw - wrap := by
  refine ⟨polyInv_preserved polyOp2ArithR (by decide) e w hinv, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp2ArithR, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 50 polyOp2ArithR (by decide)]
  · simp only [polyOp2ArithR, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s14, h54]
  · simp only [polyOp2ArithR, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s15, h51, h54, h55]

private theorem polyOp2_step {ctx io : BitVec 64} {e : SlotEnv} {w : World} {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 48 = BitVec.ofNat 64 i)
    (hr : readU32Nat w.mem io i < q) :
    let res := evalStoreWorldStmt [] polyOp2LoopBody e w
    let r := readU32Nat w.mem io i
    PolyInv ctx io res.1 ∧
    readU32Nat res.2.mem (io + 1024#64) i = (decomposeExact r).1 ∧
    i32OfU32 (readU32Nat res.2.mem (io + 2048#64) i) = decomposeR0Int r ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
    (∀ j : Nat, j < 256 → j ≠ i →
      readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j ∧
      readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) := by
  have hinv_out := polyInv_preserved polyOp2LoopBody (by decide) e w hinv
  have hmem : (evalStoreWorldStmt [] polyOp2LoopBody e w).2.mem =
      let r := readU32Nat w.mem io i
      let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
      let r0Raw := BitVec.ofNat 64 r - kBv * 523776#64
      let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
      let r1Bv := kBv &&& 15#64
      let r0Bv := r0Raw - wrap
      writeU32
        (writeU32 w.mem ((io + 1024#64) + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 r1Bv))
        ((io + 2048#64) + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 r0Bv) := by
    unfold polyOp2LoopBody polyOp2Arith
    rw [evalSW_pair_eq]
    have h1 := evalSW_polyOp2_idxLoad w hinv hi hiter
    generalize hp1 : evalStoreWorldStmt [] polyOp2IdxLoad e w = p1 at h1 ⊢
    rcases h1 with ⟨hinv1, hw1, h50_1, h51_1⟩
    dsimp only; rw [evalSW_pair_eq, evalSW_pair_eq]
    have h2 := evalSW_polyOp2_arithL p1.2 hinv1 h51_1
    generalize hp2 : evalStoreWorldStmt [] polyOp2ArithL p1.1 p1.2 = p2 at h2 ⊢
    rcases h2 with ⟨hinv2, hw2, h50_2, h51_2, h54_2, h55_2⟩
    dsimp only
    have h3 := evalSW_polyOp2_arithR p2.2 hinv2 h51_2 h54_2 h55_2
    generalize hp3 : evalStoreWorldStmt [] polyOp2ArithR p2.1 p2.2 = p3 at h3 ⊢
    rcases h3 with ⟨hinv3, hw3, h50_3, h58_3, h59_3⟩
    simp only [polyOp2Stores, evalStoreWorldStmt, writeStoreWidth, hinv3.s29, hinv3.s30,
      h50_3, h50_2, h50_1, h58_3, h59_3, hw3, hw2, hw1]
  refine ⟨hinv_out, ?_, ?_, ?_, ?_⟩
  · rw [hmem]; dsimp only
    rw [readU32Nat_writeU32_io_disjoint _ io hi hi (by decide) (by decide) (by omega),
        readU32Nat_writeU32_same, bv_decompose_r1_eq _ hr]
    exact extract32_ofNat_toNat _ (by have hlt : (decomposeExact (readU32Nat w.mem io i)).1 < 16 := (decompose_bounds _ hr).1; omega)
  · rw [hmem]; dsimp only
    rw [readU32Nat_writeU32_same]
    exact bv_decompose_r0_i32_eq _ hr
  · intro j hj
    rw [hmem]; dsimp only
    rw [readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide),
        readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide)]
  · intro j hj hne
    rw [hmem]; dsimp only
    constructor
    · rw [readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega),
          readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega)]
    · rw [readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega),
          readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega)]

private theorem polyOp2_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 48 = BitVec.ofNat 64 base →
      (∀ j : Nat, j < 256 → readU32Nat w.mem io j < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp2LoopBody e0 w0
        (updateSlot e1 48 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
      (∀ j : Nat, base ≤ j → j < base + k →
        readU32Nat res.2.mem (io + 1024#64) j = (decomposeExact (readU32Nat w.mem io j)).1 ∧
        i32OfU32 (readU32Nat res.2.mem (io + 2048#64) j) = decomposeR0Int (readU32Nat w.mem io j)) ∧
      (∀ j : Nat, j < base →
        readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j ∧
        readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j)
  | _, 0, _, _, _, hinv, _, _ =>
    ⟨hinv, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => ⟨rfl, rfl⟩⟩
  | base, k + 1, hlim, e, w, hinv, hiter, hcan => by
    simp only [evalSWForIter]
    have hst := polyOp2_step hinv (by omega : base < 256) hiter (hcan base (by omega))
    rcases hst with ⟨hinv1, hr1, hr0, hio1, hother1⟩
    let r1 := evalStoreWorldStmt [] polyOp2LoopBody e w
    have hiter1 : updateSlot r1.1 48 (BitVec.ofNat 64 base + 1#64) 48 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hcan1 : ∀ j : Nat, j < 256 → readU32Nat r1.2.mem io j < q := by
      intro j hj; rw [hio1 j hj]; exact hcan j hj
    have ih := polyOp2_loop_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 48 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1 hcan1
    rcases ih with ⟨hinvF, hioF, hdoneF, hprevF⟩
    refine ⟨hinvF, ?_, ?_, ?_⟩
    · intro j hj; rw [hioF j hj, hio1 j hj]
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq; have hp := hprevF j (by omega); rw [hp.1, hp.2]; exact ⟨hr1, hr0⟩
      · have hd := hdoneF j (by omega) (by omega); rw [hio1 j (by omega)] at hd; exact hd
    · intro j hj
      have hp := hprevF j (by omega); have ho := hother1 j (by omega) (by omega)
      rw [hp.1, hp.2, ho.1, ho.2]; exact ⟨rfl, rfl⟩

/-- **Theorem (`mlDsa87Poly_x86_bytes_decompose_eq`)**:
End-to-end universal machine-byte equivalence for `op = 2` (FIPS 204 Algorithm 36
`Decompose`, `γ₂ = 261888`) directly on the verbatim 5,185-byte x86-64 binary:
proves division-free reciprocal `M44 = 33587233` exactness, centered bounds,
exact modular reconstruction `(r1 * 523776 + r0) % q = r`, `lowBits` residue match,
AND the critical `r - r0_raw = q - 1` wraparound (`r = q - 1 → r1 = 0 ∧ r0 = -1`)! -/
theorem mlDsa87Poly_x86_bytes_decompose_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (hcan : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i : Nat, i < 256 →
          let r := readU32Nat init.mem0 init.rsi i
          let r1 := readU32Nat post.mem (init.rsi + 1024#64) i
          let r0 := i32OfU32 (readU32Nat post.mem (init.rsi + 2048#64) i)
          r1 = (decomposeExact r).1 ∧
          r0 = decomposeR0Int r ∧
          (r0 % (q : Int)).toNat = (decomposeExact r).2 ∧
          r1 < 16 ∧ (-261888 : Int) ≤ r0 ∧ r0 ≤ 261888 ∧
          ((r1 : Int) * 523776 + r0) % (q : Int) = (r : Int) ∧
          (r = q - 1 → r1 = 0 ∧ r0 = -1) ∧
          readU32Nat post.mem init.rsi i = r) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 2#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 2#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op2 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  have hcnt : (e0 18).toNat = 256 := by rw [hinv0.s18]; rfl
  have hloop := polyOp2_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e0 48 0#64) w0 (polyInv_update_fresh hinv0 (by decide))
    (by simp [updateSlot]) (by rw [hw0]; exact hcan)
  unfold polyOp2Body at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 48 polyOp2LoopBody (.copy 31 4) e0 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e1, w1) := evalStoreWorldStmt [] polyOp2LoopBody ev wv
      (updateSlot e1 48 (iv + 1#64), w1)) 0 256 (updateSlot e0 48 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvF, hioF, hdoneF, _⟩
  dsimp only at hrax hmemEq
  rw [evalSW_copy_eq] at hrax hmemEq
  have hrax0 : post.rax = 0#64 := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; exact hinvF.s4
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax0, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  have hd := hdoneF i (Nat.zero_le i) hi
  have hio := hioF i hi
  rw [hw0] at hd hio
  have hbnd := (decompose_bounds (readU32Nat init.mem0 init.rsi i) (hcan i hi)).1
  have hpr := decomposeR0Int_props (readU32Nat init.mem0 init.rsi i) (hcan i hi)
  dsimp only
  rw [hd.1, hd.2]
  exact ⟨rfl, rfl, hpr.2.2.1, hbnd, hpr.1, hpr.2.1, hpr.2.2.2.1, hpr.2.2.2.2, hio⟩

/-! ### Op 3: `HighBits` (FIPS 204 Algorithm 37) -/

private theorem polyOp3_step {ctx io : BitVec 64} {e : SlotEnv} {w : World} {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 60 = BitVec.ofNat 64 i)
    (hr : readU32Nat w.mem io i < q) :
    let res := evalStoreWorldStmt [] polyOp3LoopBody e w
    PolyInv ctx io res.1 ∧
    readU32Nat res.2.mem (io + 1024#64) i = highBits (readU32Nat w.mem io i) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) ∧
    (∀ j : Nat, j < 256 → j ≠ i →
      readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j) := by
  have hinv_out := polyInv_preserved polyOp3LoopBody (by decide) e w hinv
  have hmem : (evalStoreWorldStmt [] polyOp3LoopBody e w).2.mem =
      let r := readU32Nat w.mem io i
      let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
      let r1Bv := kBv &&& 15#64
      writeU32 w.mem ((io + 1024#64) + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 r1Bv) := by
    simp only [polyOp3LoopBody, polyOp3IdxLoad, polyOp3Arith, polyOp3Store,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s1, hinv.s6, hinv.s14, hinv.s16, hinv.s21, hinv.s25, hinv.s27, hinv.s29, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]
  refine ⟨hinv_out, ?_, ?_, ?_, ?_⟩
  · rw [hmem]; dsimp only
    rw [readU32Nat_writeU32_same, bv_decompose_r1_eq _ hr]
    exact extract32_ofNat_toNat _ (by have hlt : (decomposeExact (readU32Nat w.mem io i)).1 < 16 := (decompose_bounds _ hr).1; omega)
  · intro j hj; rw [hmem]; dsimp only
    exact readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide) _
  · intro j hj; rw [hmem]; dsimp only
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _
  · intro j hj hne; rw [hmem]; dsimp only
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _

private theorem polyOp3_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 60 = BitVec.ofNat 64 base →
      (∀ j : Nat, j < 256 → readU32Nat w.mem io j < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp3LoopBody e0 w0
        (updateSlot e1 60 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) ∧
      (∀ j : Nat, base ≤ j → j < base + k →
        readU32Nat res.2.mem (io + 1024#64) j = highBits (readU32Nat w.mem io j)) ∧
      (∀ j : Nat, j < base →
        readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j)
  | _, 0, _, _, _, hinv, _, _ =>
    ⟨hinv, fun _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | base, k + 1, hlim, e, w, hinv, hiter, hcan => by
    simp only [evalSWForIter]
    have hst := polyOp3_step hinv (by omega : base < 256) hiter (hcan base (by omega))
    rcases hst with ⟨hinv1, hr1, hio1, hc1, hother1⟩
    let r1 := evalStoreWorldStmt [] polyOp3LoopBody e w
    have hiter1 : updateSlot r1.1 60 (BitVec.ofNat 64 base + 1#64) 60 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hcan1 : ∀ j : Nat, j < 256 → readU32Nat r1.2.mem io j < q := by
      intro j hj; rw [hio1 j hj]; exact hcan j hj
    have ih := polyOp3_loop_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 60 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1 hcan1
    rcases ih with ⟨hinvF, hioF, hcF, hdoneF, hprevF⟩
    refine ⟨hinvF, fun j hj => by rw [hioF j hj, hio1 j hj], fun j hj => by rw [hcF j hj, hc1 j hj], ?_, ?_⟩
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq; rw [hprevF j (by omega)]; exact hr1
      · have hd := hdoneF j (by omega) (by omega); rw [hio1 j (by omega)] at hd; exact hd
    · intro j hj; rw [hprevF j (by omega), hother1 j (by omega) (by omega)]

/-- **Theorem (`mlDsa87Poly_x86_bytes_highBits_eq`)**:
End-to-end universal machine-byte equivalence for `op = 3` (FIPS 204 Algorithm 37
`HighBits`) directly on the verbatim 5,185-byte x86-64 binary. -/
theorem mlDsa87Poly_x86_bytes_highBits_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 3#64)
    (hcan : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i : Nat, i < 256 →
          readU32Nat post.mem (init.rsi + 1024#64) i = highBits (readU32Nat init.mem0 init.rsi i) ∧
          readU32Nat post.mem (init.rsi + 1024#64) i < 16 ∧
          readU32Nat post.mem init.rsi i = readU32Nat init.mem0 init.rsi i ∧
          readU32Nat post.mem (init.rsi + 2048#64) i = readU32Nat init.mem0 (init.rsi + 2048#64) i) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 3#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 3#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op3 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  have hcnt : (e0 18).toNat = 256 := by rw [hinv0.s18]; rfl
  have hloop := polyOp3_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e0 60 0#64) w0 (polyInv_update_fresh hinv0 (by decide))
    (by simp [updateSlot]) (by rw [hw0]; exact hcan)
  unfold polyOp3Body at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 60 polyOp3LoopBody (.copy 31 4) e0 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e1, w1) := evalStoreWorldStmt [] polyOp3LoopBody ev wv
      (updateSlot e1 60 (iv + 1#64), w1)) 0 256 (updateSlot e0 60 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvF, hioF, hcF, hdoneF, _⟩
  dsimp only at hrax hmemEq
  rw [evalSW_copy_eq] at hrax hmemEq
  have hrax0 : post.rax = 0#64 := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; exact hinvF.s4
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax0, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  have hd := hdoneF i (Nat.zero_le i) hi
  have hio := hioF i hi
  have hc := hcF i hi
  rw [hw0] at hd hio hc
  exact ⟨hd, by rw [hd]; exact (decompose_bounds _ (hcan i hi)).1, hio, hc⟩

/-! ### Op 4: `LowBits` (FIPS 204 Algorithm 38) -/

private theorem polyOp4_step {ctx io : BitVec 64} {e : SlotEnv} {w : World} {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 68 = BitVec.ofNat 64 i)
    (hr : readU32Nat w.mem io i < q) :
    let res := evalStoreWorldStmt [] polyOp4LoopBody e w
    PolyInv ctx io res.1 ∧
    i32OfU32 (readU32Nat res.2.mem (io + 2048#64) i) = decomposeR0Int (readU32Nat w.mem io i) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j) ∧
    (∀ j : Nat, j < 256 → j ≠ i →
      readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) := by
  have hinv_out := polyInv_preserved polyOp4LoopBody (by decide) e w hinv
  have hmem : (evalStoreWorldStmt [] polyOp4LoopBody e w).2.mem =
      let r := readU32Nat w.mem io i
      let kBv := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
      let r0Raw := BitVec.ofNat 64 r - kBv * 523776#64
      let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
      let r0Bv := r0Raw - wrap
      writeU32 w.mem ((io + 2048#64) + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 r0Bv) := by
    simp only [polyOp4LoopBody, polyOp4IdxLoad, polyOp4Arith, polyOp4Store,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s1, hinv.s6, hinv.s15, hinv.s16, hinv.s21, hinv.s25, hinv.s26, hinv.s27, hinv.s30, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]
  refine ⟨hinv_out, ?_, ?_, ?_, ?_⟩
  · rw [hmem]; dsimp only
    rw [readU32Nat_writeU32_same]
    exact bv_decompose_r0_i32_eq _ hr
  · intro j hj; rw [hmem]; dsimp only
    exact readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide) _
  · intro j hj; rw [hmem]; dsimp only
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _
  · intro j hj hne; rw [hmem]; dsimp only
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _

private theorem polyOp4_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 68 = BitVec.ofNat 64 base →
      (∀ j : Nat, j < 256 → readU32Nat w.mem io j < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp4LoopBody e0 w0
        (updateSlot e1 68 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j) ∧
      (∀ j : Nat, base ≤ j → j < base + k →
        i32OfU32 (readU32Nat res.2.mem (io + 2048#64) j) = decomposeR0Int (readU32Nat w.mem io j)) ∧
      (∀ j : Nat, j < base →
        readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j)
  | _, 0, _, _, _, hinv, _, _ =>
    ⟨hinv, fun _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | base, k + 1, hlim, e, w, hinv, hiter, hcan => by
    simp only [evalSWForIter]
    have hst := polyOp4_step hinv (by omega : base < 256) hiter (hcan base (by omega))
    rcases hst with ⟨hinv1, hr0, hio1, hb1, hother1⟩
    let r1 := evalStoreWorldStmt [] polyOp4LoopBody e w
    have hiter1 : updateSlot r1.1 68 (BitVec.ofNat 64 base + 1#64) 68 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hcan1 : ∀ j : Nat, j < 256 → readU32Nat r1.2.mem io j < q := by
      intro j hj; rw [hio1 j hj]; exact hcan j hj
    have ih := polyOp4_loop_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 68 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1 hcan1
    rcases ih with ⟨hinvF, hioF, hbF, hdoneF, hprevF⟩
    refine ⟨hinvF, fun j hj => by rw [hioF j hj, hio1 j hj], fun j hj => by rw [hbF j hj, hb1 j hj], ?_, ?_⟩
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq; rw [hprevF j (by omega)]; exact hr0
      · have hd := hdoneF j (by omega) (by omega); rw [hio1 j (by omega)] at hd; exact hd
    · intro j hj; rw [hprevF j (by omega), hother1 j (by omega) (by omega)]

/-- **Theorem (`mlDsa87Poly_x86_bytes_lowBits_eq`)**:
End-to-end universal machine-byte equivalence for `op = 4` (FIPS 204 Algorithm 38
`LowBits`) directly on the verbatim 5,185-byte x86-64 binary. -/
theorem mlDsa87Poly_x86_bytes_lowBits_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (hcan : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i : Nat, i < 256 →
          let r := readU32Nat init.mem0 init.rsi i
          let r0 := i32OfU32 (readU32Nat post.mem (init.rsi + 2048#64) i)
          r0 = decomposeR0Int r ∧
          (r0 % (q : Int)).toNat = lowBits r ∧
          (-261888 : Int) ≤ r0 ∧ r0 ≤ 261888 ∧
          readU32Nat post.mem init.rsi i = r ∧
          readU32Nat post.mem (init.rsi + 1024#64) i = readU32Nat init.mem0 (init.rsi + 1024#64) i) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 4#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 4#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op4 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  have hcnt : (e0 18).toNat = 256 := by rw [hinv0.s18]; rfl
  have hloop := polyOp4_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e0 68 0#64) w0 (polyInv_update_fresh hinv0 (by decide))
    (by simp [updateSlot]) (by rw [hw0]; exact hcan)
  unfold polyOp4Body at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 68 polyOp4LoopBody (.copy 31 4) e0 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e1, w1) := evalStoreWorldStmt [] polyOp4LoopBody ev wv
      (updateSlot e1 68 (iv + 1#64), w1)) 0 256 (updateSlot e0 68 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvF, hioF, hbF, hdoneF, _⟩
  dsimp only at hrax hmemEq
  rw [evalSW_copy_eq] at hrax hmemEq
  have hrax0 : post.rax = 0#64 := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; exact hinvF.s4
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax0, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  have hd := hdoneF i (Nat.zero_le i) hi
  have hio := hioF i hi
  have hb := hbF i hi
  rw [hw0] at hd hio hb
  have hpr := decomposeR0Int_props (readU32Nat init.mem0 init.rsi i) (hcan i hi)
  dsimp only
  rw [hd]
  exact ⟨rfl, hpr.2.2.1, hpr.1, hpr.2.1, hio, hb⟩

/-! ### Op 5: `MakeHint` (FIPS 204 Algorithm 39) -/

private theorem evalSW_polyOp5_idxLoads {ctx io : BitVec 64} {e : SlotEnv} (w : World) {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 80 = BitVec.ofNat 64 i) :
    let p := evalStoreWorldStmt [] polyOp5IdxLoads e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 79 = e 79 ∧
    p.1 82 = BitVec.ofNat 64 (4 * i) ∧
    p.1 83 = BitVec.ofNat 64 (readU32Nat w.mem io i) ∧
    p.1 84 = BitVec.ofNat 64 (readU32Nat w.mem (io + 1024#64) i) := by
  refine ⟨polyInv_preserved polyOp5IdxLoads (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp5IdxLoads, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 79 polyOp5IdxLoads (by decide)]
  · simp only [polyOp5IdxLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, hiter, bv64_shl2_and1023_eq i hi]
  · simp only [polyOp5IdxLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s1, hinv.s6, hinv.s21, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]
  · simp only [polyOp5IdxLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, hinv.s29, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]

private theorem evalSW_polyOp5_A1 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {r : BitVec 64}
    (hinv : PolyInv ctx io e) (h84 : e 84 = r) :
    let p := evalStoreWorldStmt [] polyOp5A1 e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 79 = e 79 ∧ p.1 82 = e 82 ∧ p.1 83 = e 83 ∧ p.1 84 = r ∧
    p.1 87 = ((r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64) := by
  refine ⟨polyInv_preserved polyOp5A1 (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp5A1, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 79 polyOp5A1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 82 polyOp5A1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 83 polyOp5A1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 84 polyOp5A1 (by decide)]; exact h84
  · simp only [polyOp5A1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16, hinv.s25, hinv.s27, h84]

private theorem evalSW_polyOp5_A2 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {z r kr : BitVec 64}
    (hinv : PolyInv ctx io e) (h83 : e 83 = z) (h84 : e 84 = r) (h87 : e 87 = kr) :
    let p := evalStoreWorldStmt [] polyOp5A2 e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 79 = e 79 ∧ p.1 82 = e 82 ∧
    p.1 88 = kr &&& 15#64 ∧ p.1 89 = r + z ∧
    p.1 90 = (if BitVec.ule 8380417#64 (r + z) then 1#64 else 0#64) := by
  refine ⟨polyInv_preserved polyOp5A2 (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp5A2, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 79 polyOp5A2 (by decide)]
  · rw [evalSW_preserves_unwritten [] 82 polyOp5A2 (by decide)]
  · simp only [polyOp5A2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s14, h87]
  · simp only [polyOp5A2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h83, h84]
  · simp only [polyOp5A2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s22, h83, h84]

private theorem evalSW_polyOp5_B1 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {rzRaw rzGe : BitVec 64}
    (hinv : PolyInv ctx io e) (h89 : e 89 = rzRaw) (h90 : e 90 = rzGe) :
    let p := evalStoreWorldStmt [] polyOp5B1 e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 79 = e 79 ∧ p.1 82 = e 82 ∧ p.1 88 = e 88 ∧
    p.1 93 = (rzRaw - rzGe * 8380417#64) + 261887#64 := by
  refine ⟨polyInv_preserved polyOp5B1 (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp5B1, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 79 polyOp5B1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 82 polyOp5B1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 88 polyOp5B1 (by decide)]
  · simp only [polyOp5B1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s22, hinv.s25, h89, h90]

private theorem evalSW_polyOp5_B2 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {r1 rzP : BitVec 64}
    (hinv : PolyInv ctx io e) (h88 : e 88 = r1) (h93 : e 93 = rzP) :
    let p := evalStoreWorldStmt [] polyOp5B2 e w
    let v1 := ((rzP * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)) &&& 15#64
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 79 = e 79 ∧ p.1 82 = e 82 ∧
    p.1 97 = (if r1 != v1 then 1#64 else 0#64) := by
  refine ⟨polyInv_preserved polyOp5B2 (by decide) e w hinv, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp5B2, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 79 polyOp5B2 (by decide)]
  · rw [evalSW_preserves_unwritten [] 82 polyOp5B2 (by decide)]
  · simp only [polyOp5B2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s14, hinv.s16, hinv.s27, h88, h93]

private theorem polyOp5_step {ctx io : BitVec 64} {e : SlotEnv} {w : World} {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 80 = BitVec.ofNat 64 i)
    (hz : readU32Nat w.mem io i < q)
    (hr : readU32Nat w.mem (io + 1024#64) i < q) :
    let res := evalStoreWorldStmt [] polyOp5LoopBody e w
    let z := readU32Nat w.mem io i
    let r := readU32Nat w.mem (io + 1024#64) i
    let hb : Nat := if makeHint z r then 1 else 0
    PolyInv ctx io res.1 ∧
    res.1 79 = e 79 + BitVec.ofNat 64 hb ∧
    readU32Nat res.2.mem (io + 2048#64) i = hb ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j) ∧
    (∀ j : Nat, j < 256 → j ≠ i →
      readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) := by
  have hinv_out := polyInv_preserved polyOp5LoopBody (by decide) e w hinv
  let z := readU32Nat w.mem io i
  let r := readU32Nat w.mem (io + 1024#64) i
  have hrz_lt : (r + z) % q < q := Nat.mod_lt _ (by unfold q; decide)
  have hhb :
      let kr := ((BitVec.ofNat 64 r + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
      let r1 := kr &&& 15#64
      let rzRaw := BitVec.ofNat 64 r + BitVec.ofNat 64 z
      let rzGe : BitVec 64 := if BitVec.ule 8380417#64 rzRaw then 1#64 else 0#64
      let rz := rzRaw - rzGe * 8380417#64
      let kv := ((rz + 261887#64) * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
      let v1 := kv &&& 15#64
      (if r1 != v1 then 1#64 else 0#64) = BitVec.ofNat 64 (if makeHint z r then 1 else 0) := by
    dsimp only
    rw [bv_decompose_r1_eq r hr, bv_addModQ_eq r z hr hz, bv_decompose_r1_eq ((r + z) % q) hrz_lt]
    have hr1_lt : (decomposeExact r).1 < 16 := (decompose_bounds r hr).1
    have hv1_lt : (decomposeExact ((r + z) % q)).1 < 16 := (decompose_bounds _ hrz_lt).1
    unfold makeHint highBits
    by_cases heq : (decomposeExact r).1 = (decomposeExact ((r + z) % q)).1
    · rw [heq]; simp
    · have hne : BitVec.ofNat 64 (decomposeExact r).1 ≠ BitVec.ofNat 64 (decomposeExact ((r + z) % q)).1 := by
        intro hbv
        have hn := congrArg BitVec.toNat hbv
        simp only [BitVec.toNat_ofNat] at hn
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
        exact heq hn
      have hbne1 : (BitVec.ofNat 64 (decomposeExact r).1 != BitVec.ofNat 64 (decomposeExact ((r + z) % q)).1) = true := by
        simp [bne, beq_false_of_ne hne]
      have hbne2 : ((decomposeExact r).1 != (decomposeExact ((r + z) % q)).1) = true := by
        simp [bne, beq_false_of_ne heq]
      rw [hbne1, hbne2]; rfl
  have heval :
      (evalStoreWorldStmt [] polyOp5LoopBody e w).1 79 = e 79 + BitVec.ofNat 64 (if makeHint z r then 1 else 0) ∧
      (evalStoreWorldStmt [] polyOp5LoopBody e w).2.mem =
        writeU32 w.mem ((io + 2048#64) + BitVec.ofNat 64 (4 * i))
          (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (if makeHint z r then 1 else 0))) := by
    unfold polyOp5LoopBody polyOp5Arith
    rw [evalSW_pair_eq]
    have h1 := evalSW_polyOp5_idxLoads w hinv hi hiter
    generalize hp1 : evalStoreWorldStmt [] polyOp5IdxLoads e w = p1 at h1 ⊢
    rcases h1 with ⟨hinv1, hw1, h79_1, h82_1, h83_1, h84_1⟩
    dsimp only; rw [evalSW_pair_eq, evalSW_pair4_eq]
    have h2 := evalSW_polyOp5_A1 p1.2 hinv1 h84_1
    generalize hp2 : evalStoreWorldStmt [] polyOp5A1 p1.1 p1.2 = p2 at h2 ⊢
    rcases h2 with ⟨hinv2, hw2, h79_2, h82_2, h83_2, h84_2, h87_2⟩
    dsimp only
    have h3 := evalSW_polyOp5_A2 p2.2 hinv2 (by rw [h83_2, h83_1]) h84_2 h87_2
    generalize hp3 : evalStoreWorldStmt [] polyOp5A2 p2.1 p2.2 = p3 at h3 ⊢
    rcases h3 with ⟨hinv3, hw3, h79_3, h82_3, h88_3, h89_3, h90_3⟩
    have h4 := evalSW_polyOp5_B1 p3.2 hinv3 h89_3 h90_3
    generalize hp4 : evalStoreWorldStmt [] polyOp5B1 p3.1 p3.2 = p4 at h4 ⊢
    rcases h4 with ⟨hinv4, hw4, h79_4, h82_4, h88_4, h93_4⟩
    have h5 := evalSW_polyOp5_B2 p4.2 hinv4 (by rw [h88_4, h88_3]) h93_4
    generalize hp5 : evalStoreWorldStmt [] polyOp5B2 p4.1 p4.2 = p5 at h5 ⊢
    rcases h5 with ⟨hinv5, hw5, h79_5, h82_5, h97_5⟩
    simp only [polyOp5StoreAcc, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      beq_self_eq_true, ↓reduceIte, hinv5.s30, h79_5, h79_4, h79_3, h79_2, h79_1,
      h82_5, h82_4, h82_3, h82_2, h82_1, h97_5, hw5, hw4, hw3, hw2, hw1]
    dsimp only [z, r] at hhb ⊢
    rw [hhb]
    exact ⟨rfl, rfl⟩
  refine ⟨hinv_out, heval.1, ?_, ?_, ?_, ?_⟩
  · rw [heval.2, readU32Nat_writeU32_same]
    exact extract32_ofNat_toNat _ (by split <;> decide)
  · intro j hj; rw [heval.2]
    exact readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide) _
  · intro j hj; rw [heval.2]
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _
  · intro j hj hne; rw [heval.2]
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _

private theorem polyOp5_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World) (acc : Nat),
      PolyInv ctx io e →
      e 80 = BitVec.ofNat 64 base →
      e 79 = BitVec.ofNat 64 acc →
      (∀ j : Nat, j < 256 → readU32Nat w.mem io j < q) →
      (∀ j : Nat, j < 256 → readU32Nat w.mem (io + 1024#64) j < q) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp5LoopBody e0 w0
        (updateSlot e1 80 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      res.1 79 = BitVec.ofNat 64 (acc + polyMakeHintCountAux w.mem io base k) ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j) ∧
      (∀ j : Nat, base ≤ j → j < base + k →
        readU32Nat res.2.mem (io + 2048#64) j =
          if makeHint (readU32Nat w.mem io j) (readU32Nat w.mem (io + 1024#64) j) then 1 else 0) ∧
      (∀ j : Nat, j < base →
        readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j)
  | _, 0, _, _, _, _, hinv, _, hacc, _, _ =>
    ⟨hinv, by simp [evalSWForIter, polyMakeHintCountAux, hacc], fun _ _ => rfl, fun _ _ => rfl,
     fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | base, k + 1, hlim, e, w, acc, hinv, hiter, hacc, hz, hr => by
    simp only [evalSWForIter, polyMakeHintCountAux]
    have hst := polyOp5_step hinv (by omega : base < 256) hiter (hz base (by omega)) (hr base (by omega))
    rcases hst with ⟨hinv1, h79, hh1, hio1, hb1, hother1⟩
    let r1 := evalStoreWorldStmt [] polyOp5LoopBody e w
    have hiter1 : updateSlot r1.1 80 (BitVec.ofNat 64 base + 1#64) 80 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h79' : updateSlot r1.1 80 (BitVec.ofNat 64 base + 1#64) 79 =
        BitVec.ofNat 64 (acc + if makeHint (readU32Nat w.mem io base) (readU32Nat w.mem (io + 1024#64) base) then 1 else 0) := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [h79, hacc]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hz1 : ∀ j : Nat, j < 256 → readU32Nat r1.2.mem io j < q := fun j hj => by rw [hio1 j hj]; exact hz j hj
    have hr1 : ∀ j : Nat, j < 256 → readU32Nat r1.2.mem (io + 1024#64) j < q := fun j hj => by rw [hb1 j hj]; exact hr j hj
    have ih := polyOp5_loop_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 80 (BitVec.ofNat 64 base + 1#64)) r1.2
      (acc + if makeHint (readU32Nat w.mem io base) (readU32Nat w.mem (io + 1024#64) base) then 1 else 0)
      (polyInv_update_fresh hinv1 (by decide)) hiter1 h79' hz1 hr1
    rcases ih with ⟨hinvF, hcntF, hioF, hbF, hdoneF, hprevF⟩
    have hcntEq : polyMakeHintCountAux r1.2.mem io (base + 1) k =
        polyMakeHintCountAux w.mem io (base + 1) k := by
      clear hinvF hcntF hioF hbF hdoneF hprevF hiter1 h79' hz1 hr1 hinv1 h79 hh1 hother1
      have aux : ∀ b n, b + n ≤ 256 → polyMakeHintCountAux r1.2.mem io b n = polyMakeHintCountAux w.mem io b n := by
        intro b n
        induction n generalizing b with
        | zero => intro _; rfl
        | succ n ih2 =>
          intro hbn
          simp only [polyMakeHintCountAux]
          rw [hio1 b (by omega), hb1 b (by omega), ih2 (b + 1) (by omega)]
      exact aux (base + 1) k (by omega)
    refine ⟨hinvF, ?_, fun j hj => by rw [hioF j hj, hio1 j hj], fun j hj => by rw [hbF j hj, hb1 j hj], ?_, ?_⟩
    · rw [hcntF, hcntEq]; congr 1; omega
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq; rw [hprevF j (by omega)]; exact hh1
      · have hd := hdoneF j (by omega) (by omega); rw [hio1 j (by omega), hb1 j (by omega)] at hd; exact hd
    · intro j hj; rw [hprevF j (by omega), hother1 j (by omega) (by omega)]

/-- **Theorem (`mlDsa87Poly_x86_bytes_makeHint_eq`)**:
End-to-end universal machine-byte equivalence for `op = 5` (FIPS 204 Algorithm 39
`MakeHint`) directly on the verbatim 5,185-byte x86-64 binary:
returns the exact hint count (`≤ 256`) and writes exact `makeHint z[i] r[i] ∈ {0, 1}`
to `io[2048..3072)` while preserving both input polynomials! -/
theorem mlDsa87Poly_x86_bytes_makeHint_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 5#64)
    (hz : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q)
    (hr : ∀ i : Nat, i < 256 → readU32Nat init.mem0 (init.rsi + 1024#64) i < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = BitVec.ofNat 64 (polyMakeHintCount init.mem0 init.rsi) ∧
        post.rax.toNat ≤ 256 ∧
        (∀ i : Nat, i < 256 →
          readU32Nat post.mem (init.rsi + 2048#64) i =
            (if makeHint (readU32Nat init.mem0 init.rsi i) (readU32Nat init.mem0 (init.rsi + 1024#64) i) then 1 else 0) ∧
          readU32Nat post.mem (init.rsi + 2048#64) i ≤ 1 ∧
          readU32Nat post.mem init.rsi i = readU32Nat init.mem0 init.rsi i ∧
          readU32Nat post.mem (init.rsi + 1024#64) i = readU32Nat init.mem0 (init.rsi + 1024#64) i) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 5#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 5#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op5 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  let e1 := updateSlot e0 79 0#64
  have hinv1 : PolyInv init.rdi init.rsi e1 := polyInv_update_fresh hinv0 (by decide)
  have hcnt : (e1 18).toNat = 256 := by rw [hinv1.s18]; rfl
  have hloop := polyOp5_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e1 80 0#64) w0 0 (polyInv_update_fresh hinv1 (by decide))
    (by simp [updateSlot]) (by simp [e1, updateSlot])
    (by rw [hw0]; exact hz) (by rw [hw0]; exact hr)
  unfold polyOp5Body at hrax hmemEq
  rw [evalSW_pair_eq, evalSW_setConst_eq] at hrax hmemEq
  dsimp only at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 80 polyOp5LoopBody (.copy 31 79) e1 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e', w') := evalStoreWorldStmt [] polyOp5LoopBody ev wv
      (updateSlot e' 80 (iv + 1#64), w')) 0 256 (updateSlot e1 80 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨_, hcntF, hioF, hbF, hdoneF, _⟩
  rw [hw0, Nat.zero_add] at hcntF
  dsimp only at hrax hmemEq
  rw [evalSW_copy_eq] at hrax hmemEq
  have hraxEq : post.rax = BitVec.ofNat 64 (polyMakeHintCount init.mem0 init.rsi) := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; exact hcntF
  have hraxLe : post.rax.toNat ≤ 256 := by
    have hc := polyMakeHintCount_le init.mem0 init.rsi
    rw [hraxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hc
  refine ⟨steps, post, hexec, hsteps, hhalt, hraxEq, hraxLe, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  have hd := hdoneF i (Nat.zero_le i) hi
  have hio := hioF i hi
  have hb := hbF i hi
  rw [hw0] at hd hio hb
  exact ⟨hd, by rw [hd]; split <;> decide, hio, hb⟩

/-! ### Op 6: `UseHint` (FIPS 204 Algorithm 40, Valid + Fail-Closed Scrub) &
        2-Call Hardware Composition `UseHint(MakeHint(z, r), r) = HighBits((r + z) mod q)` -/

private theorem evalSW_polyOp6_idxLoads {ctx io : BitVec 64} {e : SlotEnv} (w : World) {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 99 = BitVec.ofNat 64 i) :
    let p := evalStoreWorldStmt [] polyOp6IdxLoads e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 98 = e 98 ∧
    p.1 101 = BitVec.ofNat 64 (4 * i) ∧
    p.1 102 = BitVec.ofNat 64 (readU32Nat w.mem io i) ∧
    p.1 103 = BitVec.ofNat 64 (readU32Nat w.mem (io + 2048#64) i) := by
  refine ⟨polyInv_preserved polyOp6IdxLoads (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp6IdxLoads, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 98 polyOp6IdxLoads (by decide)]
  · simp only [polyOp6IdxLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, hiter, bv64_shl2_and1023_eq i hi]
  · simp only [polyOp6IdxLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s1, hinv.s6, hinv.s21, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]
  · simp only [polyOp6IdxLoads, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s21, hinv.s30, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]

private theorem evalSW_polyOp6_A1 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {r h : BitVec 64}
    (hinv : PolyInv ctx io e) (h102 : e 102 = r) (h103 : e 103 = h) :
    let p := evalStoreWorldStmt [] polyOp6A1 e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 101 = e 101 ∧ p.1 102 = r ∧
    p.1 98 = (e 98 ||| (if BitVec.ult 1#64 h then 1#64 else 0#64)) ∧
    p.1 105 = h &&& 1#64 ∧ p.1 106 = r + 261887#64 := by
  refine ⟨polyInv_preserved polyOp6A1 (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp6A1, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 101 polyOp6A1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 102 polyOp6A1 (by decide)]; exact h102
  · simp only [polyOp6A1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h103]
  · simp only [polyOp6A1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s5, h103]
  · simp only [polyOp6A1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s25, h102]

private theorem evalSW_polyOp6_A2 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {r rP : BitVec 64}
    (hinv : PolyInv ctx io e) (h102 : e 102 = r) (h106 : e 106 = rP) :
    let p := evalStoreWorldStmt [] polyOp6A2 e w
    let kBv := (rP * 33587233#64) >>> ((44#64 : BitVec 64).toNat % 64)
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 98 = e 98 ∧ p.1 101 = e 101 ∧ p.1 105 = e 105 ∧
    p.1 108 = kBv ∧ p.1 110 = r - kBv * 523776#64 := by
  refine ⟨polyInv_preserved polyOp6A2 (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp6A2, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 98 polyOp6A2 (by decide)]
  · rw [evalSW_preserves_unwritten [] 101 polyOp6A2 (by decide)]
  · rw [evalSW_preserves_unwritten [] 105 polyOp6A2 (by decide)]
  · simp only [polyOp6A2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16, hinv.s27, h106]
  · simp only [polyOp6A2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16, hinv.s26, hinv.s27, h102, h106]

private theorem evalSW_polyOp6_B1 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {kBv r0Raw : BitVec 64}
    (hinv : PolyInv ctx io e) (h108 : e 108 = kBv) (h110 : e 110 = r0Raw) :
    let p := evalStoreWorldStmt [] polyOp6B1 e w
    let wrap : BitVec 64 := if kBv == 16#64 then 1#64 else 0#64
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 98 = e 98 ∧ p.1 101 = e 101 ∧ p.1 105 = e 105 ∧
    p.1 112 = kBv &&& 15#64 ∧
    p.1 114 = (if BitVec.slt 0#64 (r0Raw - wrap) then 1#64 else 0#64) := by
  refine ⟨polyInv_preserved polyOp6B1 (by decide) e w hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp6B1, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 98 polyOp6B1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 101 polyOp6B1 (by decide)]
  · rw [evalSW_preserves_unwritten [] 105 polyOp6B1 (by decide)]
  · simp only [polyOp6B1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s14, h108]
  · simp only [polyOp6B1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s4, hinv.s15, h108, h110]

private theorem evalSW_polyOp6_B2 {ctx io : BitVec 64} {e : SlotEnv} (w : World) {hbit r1 r0Pos : BitVec 64}
    (hinv : PolyInv ctx io e) (h105 : e 105 = hbit) (h112 : e 112 = r1) (h114 : e 114 = r0Pos) :
    let p := evalStoreWorldStmt [] polyOp6B2 e w
    PolyInv ctx io p.1 ∧ p.2 = w ∧ p.1 98 = e 98 ∧ p.1 101 = e 101 ∧
    p.1 119 = (r1 + hbit * (15#64 + r0Pos * 2#64)) &&& 15#64 := by
  refine ⟨polyInv_preserved polyOp6B2 (by decide) e w hinv, ?_, ?_, ?_, ?_⟩
  · simp only [polyOp6B2, evalStoreWorldStmt]
  · rw [evalSW_preserves_unwritten [] 98 polyOp6B2 (by decide)]
  · rw [evalSW_preserves_unwritten [] 101 polyOp6B2 (by decide)]
  · simp only [polyOp6B2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s6, hinv.s14, h105, h112, h114]

private theorem polyOp6_step_valid {ctx io : BitVec 64} {e : SlotEnv} {w : World} {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 99 = BitVec.ofNat 64 i)
    (hbad : e 98 = 0#64)
    (hr : readU32Nat w.mem io i < q)
    (hh : readU32Nat w.mem (io + 2048#64) i ≤ 1) :
    let res := evalStoreWorldStmt [] polyOp6LoopBody e w
    PolyInv ctx io res.1 ∧
    res.1 98 = 0#64 ∧
    readU32Nat res.2.mem (io + 1024#64) i =
      useHint (readU32Nat w.mem (io + 2048#64) i == 1) (readU32Nat w.mem io i) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) ∧
    (∀ j : Nat, j < 256 → j ≠ i →
      readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j) := by
  have hinv_out := polyInv_preserved polyOp6LoopBody (by decide) e w hinv
  let r := readU32Nat w.mem io i
  let h := readU32Nat w.mem (io + 2048#64) i
  have hnotgt1 : BitVec.ult 1#64 (BitVec.ofNat 64 h) = false := by
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.ult, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : h < 2 ^ 64)]
    exact decide_eq_false (by omega)
  have huse := bv_useHint_eq r h hr hh
  have heval :
      (evalStoreWorldStmt [] polyOp6LoopBody e w).1 98 = 0#64 ∧
      (evalStoreWorldStmt [] polyOp6LoopBody e w).2.mem =
        writeU32 w.mem ((io + 1024#64) + BitVec.ofNat 64 (4 * i))
          (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (useHint (h == 1) r))) := by
    unfold polyOp6LoopBody polyOp6Arith
    rw [evalSW_pair_eq]
    have h1 := evalSW_polyOp6_idxLoads w hinv hi hiter
    generalize hp1 : evalStoreWorldStmt [] polyOp6IdxLoads e w = p1 at h1 ⊢
    rcases h1 with ⟨hinv1, hw1, h98_1, h101_1, h102_1, h103_1⟩
    dsimp only; rw [evalSW_pair_eq, evalSW_pair4_eq]
    have h2 := evalSW_polyOp6_A1 p1.2 hinv1 h102_1 h103_1
    generalize hp2 : evalStoreWorldStmt [] polyOp6A1 p1.1 p1.2 = p2 at h2 ⊢
    rcases h2 with ⟨hinv2, hw2, h101_2, h102_2, h98_2, h105_2, h106_2⟩
    dsimp only
    have h3 := evalSW_polyOp6_A2 p2.2 hinv2 h102_2 h106_2
    generalize hp3 : evalStoreWorldStmt [] polyOp6A2 p2.1 p2.2 = p3 at h3 ⊢
    rcases h3 with ⟨hinv3, hw3, h98_3, h101_3, h105_3, h108_3, h110_3⟩
    have h4 := evalSW_polyOp6_B1 p3.2 hinv3 h108_3 h110_3
    generalize hp4 : evalStoreWorldStmt [] polyOp6B1 p3.1 p3.2 = p4 at h4 ⊢
    rcases h4 with ⟨hinv4, hw4, h98_4, h101_4, h105_4, h112_4, h114_4⟩
    have h5 := evalSW_polyOp6_B2 p4.2 hinv4 (by rw [h105_4, h105_3, h105_2]) h112_4 h114_4
    generalize hp5 : evalStoreWorldStmt [] polyOp6B2 p4.1 p4.2 = p5 at h5 ⊢
    rcases h5 with ⟨hinv5, hw5, h98_5, h101_5, h119_5⟩
    simp only [polyOp6Store, evalStoreWorldStmt, writeStoreWidth,
      hinv5.s29, h98_5, h98_4, h98_3, h98_2, h98_1, hbad,
      h101_5, h101_4, h101_3, h101_2, h101_1, h119_5, hw5, hw4, hw3, hw2, hw1]
    dsimp only [r, h] at hnotgt1 huse ⊢
    rw [hnotgt1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hor0 : (0#64 : BitVec 64) ||| 0#64 = 0#64 := rfl
    rw [hor0, huse]
    exact ⟨rfl, rfl⟩
  refine ⟨hinv_out, heval.1, ?_, ?_, ?_, ?_⟩
  · rw [heval.2, readU32Nat_writeU32_same]
    apply extract32_ofNat_toNat
    unfold useHint; dsimp only; split
    · split <;> omega
    · have hlt : (decomposeExact r).1 < 16 := (decompose_bounds r hr).1; omega
  · intro j hj; rw [heval.2]
    exact readU32Nat_writeU32_io0_vs_slot _ io hj hi (by decide) (by decide) _
  · intro j hj; rw [heval.2]
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _
  · intro j hj hne; rw [heval.2]
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) _

private theorem polyOp6_loop_valid_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 99 = BitVec.ofNat 64 base →
      e 98 = 0#64 →
      (∀ j : Nat, j < 256 → readU32Nat w.mem io j < q) →
      (∀ j : Nat, j < 256 → readU32Nat w.mem (io + 2048#64) j ≤ 1) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp6LoopBody e0 w0
        (updateSlot e1 99 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      res.1 98 = 0#64 ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem io j = readU32Nat w.mem io j) ∧
      (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) ∧
      (∀ j : Nat, base ≤ j → j < base + k →
        readU32Nat res.2.mem (io + 1024#64) j =
          useHint (readU32Nat w.mem (io + 2048#64) j == 1) (readU32Nat w.mem io j)) ∧
      (∀ j : Nat, j < base →
        readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j)
  | _, 0, _, _, _, hinv, _, hbad, _, _ =>
    ⟨hinv, hbad, fun _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | base, k + 1, hlim, e, w, hinv, hiter, hbad, hr, hh => by
    simp only [evalSWForIter]
    have hst := polyOp6_step_valid hinv (by omega : base < 256) hiter hbad
      (hr base (by omega)) (hh base (by omega))
    rcases hst with ⟨hinv1, hbad1, hval1, hio1, hc1, hother1⟩
    let r1 := evalStoreWorldStmt [] polyOp6LoopBody e w
    have hiter1 : updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64) 99 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hbad1' : updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64) 98 = 0#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hbad1
    have ih := polyOp6_loop_valid_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1 hbad1'
      (fun j hj => by rw [hio1 j hj]; exact hr j hj)
      (fun j hj => by rw [hc1 j hj]; exact hh j hj)
    rcases ih with ⟨hinvF, hbadF, hioF, hcF, hdoneF, hprevF⟩
    refine ⟨hinvF, hbadF, fun j hj => by rw [hioF j hj, hio1 j hj], fun j hj => by rw [hcF j hj, hc1 j hj], ?_, ?_⟩
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq; rw [hprevF j (by omega)]; exact hval1
      · have hd := hdoneF j (by omega) (by omega); rw [hio1 j (by omega), hc1 j (by omega)] at hd; exact hd
    · intro j hj; rw [hprevF j (by omega), hother1 j (by omega) (by omega)]

/-- **Theorem (`mlDsa87Poly_x86_bytes_useHint_eq`)**:
End-to-end universal machine-byte equivalence for `op = 6` (FIPS 204 Algorithm 40
`UseHint`) on valid hints (`∀ i < 256, h[i] ≤ 1`) directly on the verbatim 5,185-byte
x86-64 binary: returns `0` and computes exact `useHint (h[i] == 1) r[i] < 16`! -/
theorem mlDsa87Poly_x86_bytes_useHint_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 6#64)
    (hr : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q)
    (hh : ∀ i : Nat, i < 256 → readU32Nat init.mem0 (init.rsi + 2048#64) i ≤ 1)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i : Nat, i < 256 →
          readU32Nat post.mem (init.rsi + 1024#64) i =
            useHint (readU32Nat init.mem0 (init.rsi + 2048#64) i == 1) (readU32Nat init.mem0 init.rsi i) ∧
          readU32Nat post.mem (init.rsi + 1024#64) i < 16 ∧
          readU32Nat post.mem init.rsi i = readU32Nat init.mem0 init.rsi i ∧
          readU32Nat post.mem (init.rsi + 2048#64) i = readU32Nat init.mem0 (init.rsi + 2048#64) i) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 6#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 6#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op6 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  let e1 := updateSlot e0 98 0#64
  have hinv1 : PolyInv init.rdi init.rsi e1 := polyInv_update_fresh hinv0 (by decide)
  have hcnt : (e1 18).toNat = 256 := by rw [hinv1.s18]; rfl
  have hloop := polyOp6_loop_valid_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e1 99 0#64) w0 (polyInv_update_fresh hinv1 (by decide))
    (by simp [updateSlot]) (by simp [e1, updateSlot])
    (by rw [hw0]; exact hr) (by rw [hw0]; exact hh)
  unfold polyOp6Body at hrax hmemEq
  rw [evalSW_pair_eq, evalSW_setConst_eq] at hrax hmemEq
  dsimp only at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 99 polyOp6LoopBody polyOp6ScrubIf e1 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e', w') := evalStoreWorldStmt [] polyOp6LoopBody ev wv
      (updateSlot e' 99 (iv + 1#64), w')) 0 256 (updateSlot e1 99 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvF, hbadF, hioF, hcF, hdoneF, _⟩
  unfold polyOp6ScrubIf at hrax hmemEq
  rw [evalSW_ifNz_false hbadF, evalSW_copy_eq] at hrax hmemEq
  have hrax0 : post.rax = 0#64 := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; exact hinvF.s4
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax0, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  have hd := hdoneF i (Nat.zero_le i) hi
  have hio := hioF i hi
  have hc := hcF i hi
  rw [hw0] at hd hio hc
  refine ⟨hd, ?_, hio, hc⟩
  rw [hd]; unfold useHint; dsimp only; split
  · split <;> omega
  · exact (decompose_bounds _ (hr i hi)).1

/-! ### Op 6 Fail-Closed Invalid Hint (`∃ j < 256, 1 < h[j]`) -> `-55` + Full Zero Scrub -/

private theorem polyOp6_step_bad_monotone {ctx io : BitVec 64} {e : SlotEnv} (w : World) {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 99 = BitVec.ofNat 64 i)
    (hbad_bits : e 98 = 0#64 ∨ e 98 = 1#64) :
    let res := evalStoreWorldStmt [] polyOp6LoopBody e w
    PolyInv ctx io res.1 ∧
    (res.1 98 = 0#64 ∨ res.1 98 = 1#64) ∧
    (e 98 = 1#64 ∨ 1 < readU32Nat w.mem (io + 2048#64) i → res.1 98 = 1#64) ∧
    (∀ j : Nat, j < 256 → readU32Nat res.2.mem (io + 2048#64) j = readU32Nat w.mem (io + 2048#64) j) := by
  have hinv_out := polyInv_preserved polyOp6LoopBody (by decide) e w hinv
  have hstep :
      (evalStoreWorldStmt [] polyOp6LoopBody e w).1 98 =
        (e 98 ||| (if BitVec.ult 1#64 (BitVec.ofNat 64 (readU32Nat w.mem (io + 2048#64) i)) then 1#64 else 0#64)) ∧
      ∃ v : BitVec 32,
        (evalStoreWorldStmt [] polyOp6LoopBody e w).2.mem =
          writeU32 w.mem ((io + 1024#64) + BitVec.ofNat 64 (4 * i)) v := by
    unfold polyOp6LoopBody polyOp6Arith
    rw [evalSW_pair_eq]
    have h1 := evalSW_polyOp6_idxLoads w hinv hi hiter
    generalize hp1 : evalStoreWorldStmt [] polyOp6IdxLoads e w = p1 at h1 ⊢
    rcases h1 with ⟨hinv1, hw1, h98_1, h101_1, h102_1, h103_1⟩
    dsimp only; rw [evalSW_pair_eq, evalSW_pair4_eq]
    have h2 := evalSW_polyOp6_A1 p1.2 hinv1 h102_1 h103_1
    generalize hp2 : evalStoreWorldStmt [] polyOp6A1 p1.1 p1.2 = p2 at h2 ⊢
    rcases h2 with ⟨hinv2, hw2, h101_2, _, h98_2, _, _⟩
    dsimp only
    have hinv3 := polyInv_preserved polyOp6A2 (by decide) p2.1 p2.2 hinv2
    have h98_3 : (evalStoreWorldStmt [] polyOp6A2 p2.1 p2.2).1 98 = p2.1 98 :=
      evalSW_preserves_unwritten [] 98 polyOp6A2 (by decide) p2.1 p2.2
    have h101_3 : (evalStoreWorldStmt [] polyOp6A2 p2.1 p2.2).1 101 = p2.1 101 :=
      evalSW_preserves_unwritten [] 101 polyOp6A2 (by decide) p2.1 p2.2
    have hw3 : (evalStoreWorldStmt [] polyOp6A2 p2.1 p2.2).2 = p2.2 := by
      simp only [polyOp6A2, evalStoreWorldStmt]
    generalize hp3 : evalStoreWorldStmt [] polyOp6A2 p2.1 p2.2 = p3 at hinv3 h98_3 h101_3 hw3 ⊢
    have hinv4 := polyInv_preserved polyOp6B1 (by decide) p3.1 p3.2 hinv3
    have h98_4 : (evalStoreWorldStmt [] polyOp6B1 p3.1 p3.2).1 98 = p3.1 98 :=
      evalSW_preserves_unwritten [] 98 polyOp6B1 (by decide) p3.1 p3.2
    have h101_4 : (evalStoreWorldStmt [] polyOp6B1 p3.1 p3.2).1 101 = p3.1 101 :=
      evalSW_preserves_unwritten [] 101 polyOp6B1 (by decide) p3.1 p3.2
    have hw4 : (evalStoreWorldStmt [] polyOp6B1 p3.1 p3.2).2 = p3.2 := by
      simp only [polyOp6B1, evalStoreWorldStmt]
    generalize hp4 : evalStoreWorldStmt [] polyOp6B1 p3.1 p3.2 = p4 at hinv4 h98_4 h101_4 hw4 ⊢
    have hinv5 := polyInv_preserved polyOp6B2 (by decide) p4.1 p4.2 hinv4
    have h98_5 : (evalStoreWorldStmt [] polyOp6B2 p4.1 p4.2).1 98 = p4.1 98 :=
      evalSW_preserves_unwritten [] 98 polyOp6B2 (by decide) p4.1 p4.2
    have h101_5 : (evalStoreWorldStmt [] polyOp6B2 p4.1 p4.2).1 101 = p4.1 101 :=
      evalSW_preserves_unwritten [] 101 polyOp6B2 (by decide) p4.1 p4.2
    have hw5 : (evalStoreWorldStmt [] polyOp6B2 p4.1 p4.2).2 = p4.2 := by
      simp only [polyOp6B2, evalStoreWorldStmt]
    generalize hp5 : evalStoreWorldStmt [] polyOp6B2 p4.1 p4.2 = p5 at hinv5 h98_5 h101_5 hw5 ⊢
    simp only [polyOp6Store, evalStoreWorldStmt, writeStoreWidth,
      hinv5.s29, h98_5, h98_4, h98_3, h98_2, h98_1, h101_5, h101_4, h101_3, h101_2, h101_1,
      hw5, hw4, hw3, hw2, hw1]
    exact ⟨trivial, _, rfl⟩
  have h98 := hstep.1
  have hmem_c : ∀ j : Nat, j < 256 →
      readU32Nat (evalStoreWorldStmt [] polyOp6LoopBody e w).2.mem (io + 2048#64) j =
      readU32Nat w.mem (io + 2048#64) j := by
    intro j hj
    rcases hstep.2 with ⟨v, hv⟩
    rw [hv]
    exact readU32Nat_writeU32_io_disjoint _ io hj hi (by decide) (by decide) (by omega) v
  refine ⟨hinv_out, ?_, ?_, hmem_c⟩
  · rw [h98]
    rcases hbad_bits with h | h <;> rw [h] <;> split
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · intro htrig
    rw [h98]
    rcases htrig with h1 | hgt1
    · rw [h1]; split <;> decide
    · have hult : BitVec.ult 1#64 (BitVec.ofNat 64 (readU32Nat w.mem (io + 2048#64) i)) = true := by
        have hlt : readU32Nat w.mem (io + 2048#64) i < 2 ^ 32 := (readU32 _ _).isLt
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.ult, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true hgt1
      rw [hult]; simp only [↓reduceIte]
      rcases hbad_bits with h | h <;> rw [h] <;> decide

private theorem polyOp6_loop_bad_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 99 = BitVec.ofNat 64 base →
      (e 98 = 0#64 ∨ e 98 = 1#64) →
      (e 98 = 1#64 ∨ ∃ j : Nat, base ≤ j ∧ j < base + k ∧ 1 < readU32Nat w.mem (io + 2048#64) j) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp6LoopBody e0 w0
        (updateSlot e1 99 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧ res.1 98 = 1#64
  | _, 0, _, _, _, hinv, _, _, htrig => by
    rcases htrig with h1 | ⟨_, h1, h2, _⟩
    · exact ⟨hinv, h1⟩
    · omega
  | base, k + 1, hlim, e, w, hinv, hiter, hbits, htrig => by
    simp only [evalSWForIter]
    have hst := polyOp6_step_bad_monotone w hinv (by omega : base < 256) hiter hbits
    rcases hst with ⟨hinv1, hbits1, hmon1, hc1⟩
    let r1 := evalStoreWorldStmt [] polyOp6LoopBody e w
    have hiter1 : updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64) 99 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hbits1' : updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64) 98 = 0#64 ∨
        updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64) 98 = 1#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hbits1
    have htrig1 : updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64) 98 = 1#64 ∨
        ∃ j : Nat, base + 1 ≤ j ∧ j < base + 1 + k ∧ 1 < readU32Nat r1.2.mem (io + 2048#64) j := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rcases htrig with h1 | ⟨j, hj1, hj2, hgt⟩
      · exact Or.inl (hmon1 (Or.inl h1))
      · by_cases heq : j = base
        · subst heq; exact Or.inl (hmon1 (Or.inr hgt))
        · exact Or.inr ⟨j, by omega, by omega, by rw [hc1 j (by omega)]; exact hgt⟩
    exact polyOp6_loop_bad_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 99 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1 hbits1' htrig1

private theorem polyOp6_scrub_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World),
      PolyInv ctx io e →
      e 120 = BitVec.ofNat 64 base →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp6ScrubBody e0 w0
        (updateSlot e1 120 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      (∀ j : Nat, base ≤ j → j < base + k → readU32Nat res.2.mem (io + 1024#64) j = 0) ∧
      (∀ j : Nat, j < base → readU32Nat res.2.mem (io + 1024#64) j = readU32Nat w.mem (io + 1024#64) j)
  | _, 0, _, _, _, hinv, _ => ⟨hinv, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | base, k + 1, hlim, e, w, hinv, hiter => by
    simp only [evalSWForIter]
    have hinv1 := polyInv_preserved polyOp6ScrubBody (by decide) e w hinv
    have hmem1 : (evalStoreWorldStmt [] polyOp6ScrubBody e w).2.mem =
        writeU32 w.mem ((io + 1024#64) + BitVec.ofNat 64 (4 * base)) 0#32 := by
      simp only [polyOp6ScrubBody, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s4, hinv.s6, hinv.s21, hinv.s29, hiter, bv64_shl2_and1023_eq base (by omega)]
      rfl
    let r1 := evalStoreWorldStmt [] polyOp6ScrubBody e w
    have hiter1 : updateSlot r1.1 120 (BitVec.ofNat 64 base + 1#64) 120 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have ih := polyOp6_scrub_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 120 (BitVec.ofNat 64 base + 1#64)) r1.2
      (polyInv_update_fresh hinv1 (by decide)) hiter1
    rcases ih with ⟨hinvF, hdoneF, hprevF⟩
    refine ⟨hinvF, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases heq : j = base
      · subst heq; rw [hprevF j (by omega), hmem1, readU32Nat_writeU32_same]; rfl
      · exact hdoneF j (by omega) (by omega)
    · intro j hj
      rw [hprevF j (by omega), hmem1]
      exact readU32Nat_writeU32_io_disjoint _ io (by omega) (by omega) (by decide) (by decide) (by omega) _

/-- **Theorem (`mlDsa87Poly_x86_bytes_useHint_invalid_scrub`)**:
Fail-closed rejection for `op = 6` (`UseHint`) directly on the verbatim 5,185-byte
x86-64 binary: if ANY hint word satisfies `h[j] > 1`, returns `-55#64` AND scrubs ALL
256 output coefficients `io[1024..2048)` to `0`! -/
theorem mlDsa87Poly_x86_bytes_useHint_invalid_scrub
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 6#64)
    (hbad : ∃ j : Nat, j < 256 ∧ 1 < readU32Nat init.mem0 (init.rsi + 2048#64) j)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        post.rax = -55#64 ∧
        (∀ i : Nat, i < 256 → readU32Nat post.mem (init.rsi + 1024#64) i = 0) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 6#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 6#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op6 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  let e1 := updateSlot e0 98 0#64
  have hinv1 : PolyInv init.rdi init.rsi e1 := polyInv_update_fresh hinv0 (by decide)
  have hcnt : (e1 18).toNat = 256 := by rw [hinv1.s18]; rfl
  rcases hbad with ⟨j0, hj0, hgt0⟩
  have hloop := polyOp6_loop_bad_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e1 99 0#64) w0 (polyInv_update_fresh hinv1 (by decide))
    (by simp [updateSlot]) (Or.inl (by simp [e1, updateSlot]))
    (Or.inr ⟨j0, Nat.zero_le j0, hj0, by rw [hw0]; exact hgt0⟩)
  unfold polyOp6Body at hrax hmemEq
  rw [evalSW_pair_eq, evalSW_setConst_eq] at hrax hmemEq
  dsimp only at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 99 polyOp6LoopBody polyOp6ScrubIf e1 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e', w') := evalStoreWorldStmt [] polyOp6LoopBody ev wv
      (updateSlot e' 99 (iv + 1#64), w')) 0 256 (updateSlot e1 99 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvL, hbadL⟩
  have hcntL : (pL.1 18).toNat = 256 := by rw [hinvL.s18]; rfl
  have hscrub := polyOp6_scrub_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot pL.1 120 0#64) pL.2 (polyInv_update_fresh hinvL (by decide)) (by simp [updateSlot])
  unfold polyOp6ScrubIf at hrax hmemEq
  rw [evalSW_ifNz_true hbadL] at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 120 polyOp6ScrubBody (.setConst 31 (0xffffffffffffffc9#64)) pL.1 pL.2 256 hcntL] at hrax hmemEq
  generalize hpS : evalSWForIter (fun iv ev wv =>
      let (e', w') := evalStoreWorldStmt [] polyOp6ScrubBody ev wv
      (updateSlot e' 120 (iv + 1#64), w')) 0 256 (updateSlot pL.1 120 0#64) pL.2 = pS at hscrub hrax hmemEq
  rw [evalSW_setConst_eq] at hrax hmemEq
  have hraxBad : post.rax = -55#64 := by
    rw [hrax]; dsimp only; rw [updateSlot_self]; rfl
  refine ⟨steps, post, hexec, hsteps, hhalt, hraxBad, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  intro i hi
  rw [hmemEq]
  exact hscrub.2.1 i (Nat.zero_le i) hi

/-- **Theorem (`mlDsa87Poly_x86_bytes_useHint_makeHint_eq_highBits`)**:
Universal 2-Call Hardware Composition Theorem directly on the verbatim 5,185-byte
x86-64 binary `mlDsa87PolyChunks.flatten` (lifting FIPS 204 Lemma 3 /
`NobleMlDsa87Sem.makeHint_useHint_exact` onto live x86-64 execution!):
For ALL canonical polynomials `r` (`r[i] < q`) and ALL small perturbations `z`
(`|z[i]^±| ≤ γ₂ = 261888`), executing Call 1 (`op = 5`, `MakeHint(z, r)` -> `h` in
`io[2048..3072)`) followed by Call 2 (`op = 6`, `UseHint(h, r)` with `r` in
`io[0..1024)` and Call 1's exact output hint bytes `h` in `io[2048..3072)`)
deterministically returns `0` and recovers exact `HighBits((r[i] + z[i]) mod q)`
for ALL 256 coefficients! -/
theorem mlDsa87Poly_x86_bytes_useHint_makeHint_eq_highBits
    (init1 init2 : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 stackMem1 : Mem)
    (hop1 : init1.rdx = 5#64)
    (hop2 : init2.rdx = 6#64)
    (hz : ∀ i : Nat, i < 256 →
      readU32Nat init1.mem0 init1.rsi i ≤ gamma2 ∨
      (q - gamma2 ≤ readU32Nat init1.mem0 init1.rsi i ∧ readU32Nat init1.mem0 init1.rsi i < q))
    (hr : ∀ i : Nat, i < 256 → readU32Nat init1.mem0 (init1.rsi + 1024#64) i < q)
    (halign1 : init1.rsp0.toNat % 16 = 8)
    (halign2 : init2.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj1 : StackMemDisjoint init1.rsp0 stackLimit init1.readable writable)
    (hdisj2 : StackMemDisjoint init2.rsp0 stackLimit init2.readable writable)
    (hpre1 : SWEntryPreSat mlDsa87PolyEntryPre init1 writable)
    (hpre2 : SWEntryPreSat mlDsa87PolyEntryPre init2 writable)
    (hcopyR : ∀ i : Nat, i < 256 →
      readU32Nat init2.mem0 init2.rsi i = readU32Nat init1.mem0 (init1.rsi + 1024#64) i)
    (hlinkH : ∀ (m1 : Mem) (i : Nat), i < 256 →
      (readU32Nat m1 (init1.rsi + 2048#64) i =
        if makeHint (readU32Nat init1.mem0 init1.rsi i) (readU32Nat init1.mem0 (init1.rsi + 1024#64) i)
        then 1 else 0) →
      readU32Nat init2.mem0 (init2.rsi + 2048#64) i = readU32Nat m1 (init1.rsi + 2048#64) i) :
    ∀ (havoc1 havoc2 : Nat → CallerSavedHavoc),
      ∃ (s1 s2 : Nat) (post1 post2 : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc1 s1
          (initCallLinkState init1 writable stackLimit stackMem0) post1 ∧
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc2 s2
          (initCallLinkState init2 writable stackLimit stackMem1) post2 ∧
        post1.halted = true ∧ post2.halted = true ∧
        post1.rax = BitVec.ofNat 64 (polyMakeHintCount init1.mem0 init1.rsi) ∧
        post2.rax = 0#64 ∧
        (∀ i : Nat, i < 256 →
          readU32Nat post2.mem (init2.rsi + 1024#64) i =
            highBits ((readU32Nat init1.mem0 (init1.rsi + 1024#64) i +
                       readU32Nat init1.mem0 init1.rsi i) % q)) := by
  intro havoc1 havoc2
  have hzLt : ∀ i : Nat, i < 256 → readU32Nat init1.mem0 init1.rsi i < q := by
    intro i hi
    rcases hz i hi with h1 | ⟨_, h2⟩
    · unfold gamma2 q at *; omega
    · exact h2
  have h1 := mlDsa87Poly_x86_bytes_makeHint_eq init1 writable stackLimit stackMem0
    hop1 hzLt hr halign1 hstack hdisj1 hpre1 havoc1
  rcases h1 with ⟨s1, post1, hex1, _, hh1, hrax1, _, hmem1, _⟩
  have hr2 : ∀ i : Nat, i < 256 → readU32Nat init2.mem0 init2.rsi i < q := by
    intro i hi; rw [hcopyR i hi]; exact hr i hi
  have hh2_eq : ∀ i : Nat, i < 256 →
      readU32Nat init2.mem0 (init2.rsi + 2048#64) i =
        if makeHint (readU32Nat init1.mem0 init1.rsi i) (readU32Nat init1.mem0 (init1.rsi + 1024#64) i)
        then 1 else 0 := by
    intro i hi
    have hmh := (hmem1 i hi).1
    rw [hlinkH post1.mem i hi hmh, hmh]
  have hh2_le1 : ∀ i : Nat, i < 256 → readU32Nat init2.mem0 (init2.rsi + 2048#64) i ≤ 1 := by
    intro i hi; rw [hh2_eq i hi]; split <;> decide
  have h2 := mlDsa87Poly_x86_bytes_useHint_eq init2 writable stackLimit stackMem1
    hop2 hr2 hh2_le1 halign2 hstack hdisj2 hpre2 havoc2
  rcases h2 with ⟨s2, post2, hex2, _, hh2, hrax2, hmem2, _⟩
  refine ⟨s1, s2, post1, post2, hex1, hex2, hh1, hh2, hrax1, hrax2, ?_⟩
  intro i hi
  have hu := (hmem2 i hi).1
  rw [hcopyR i hi, hh2_eq i hi] at hu
  have hbool : ((if makeHint (readU32Nat init1.mem0 init1.rsi i) (readU32Nat init1.mem0 (init1.rsi + 1024#64) i)
      then 1 else 0) == 1) =
      makeHint (readU32Nat init1.mem0 init1.rsi i) (readU32Nat init1.mem0 (init1.rsi + 1024#64) i) := by
    cases makeHint (readU32Nat init1.mem0 init1.rsi i) (readU32Nat init1.mem0 (init1.rsi + 1024#64) i) <;> rfl
  rw [hbool] at hu
  rw [hu]
  exact makeHint_useHint_exact
    (readU32Nat init1.mem0 (init1.rsi + 1024#64) i)
    (readU32Nat init1.mem0 init1.rsi i)
    (hr i hi) (hz i hi)

/-! ### Op 7: Centered Infinity-Norm Check (`‖z‖_∞ < 524168` & `z[i] < q`) -/

private theorem polyOp7_step {ctx io : BitVec 64} {e : SlotEnv} (w : World) {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 125 = BitVec.ofNat 64 i)
    (hbad_bits : e 124 = 0#64 ∨ e 124 = 1#64) (acc : Nat) (hacc_lt : acc ≤ 4190208)
    (hacc : e 124 = 0#64 → e 123 = BitVec.ofNat 64 acc) :
    let res := evalStoreWorldStmt [] polyOp7LoopBody e w
    let zv := readU32Nat w.mem io i
    let mag := centeredAbsQ zv
    PolyInv ctx io res.1 ∧
    res.2 = w ∧
    (res.1 124 = 0#64 ∨ res.1 124 = 1#64) ∧
    (res.1 124 = 0#64 ↔ (e 124 = 0#64 ∧ zv < q)) ∧
    (res.1 124 = 0#64 → res.1 123 = BitVec.ofNat 64 (if acc < mag then mag else acc)) := by
  have hinv_out := polyInv_preserved polyOp7LoopBody (by decide) e w hinv
  let zv := readU32Nat w.mem io i
  have hzv_lt32 : zv < 2 ^ 32 := (readU32 _ _).isLt
  have hmem : (evalStoreWorldStmt [] polyOp7LoopBody e w).2 = w := by
    simp only [polyOp7LoopBody, polyOp7IdxLoad, polyOp7Arith, evalStoreWorldStmt]
  have h124 : (evalStoreWorldStmt [] polyOp7LoopBody e w).1 124 =
      e 124 ||| (if BitVec.ule 8380417#64 (BitVec.ofNat 64 zv) then 1#64 else 0#64) := by
    simp only [polyOp7LoopBody, polyOp7IdxLoad, polyOp7Arith,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s1, hinv.s6, hinv.s21, hinv.s22, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]; rfl
  have hule_eq : BitVec.ule 8380417#64 (BitVec.ofNat 64 zv) = decide (q ≤ zv) := by
    have hq64 : (8380417#64 : BitVec 64).toNat = q := rfl
    rw [BitVec.ule, hq64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : zv < 2 ^ 64)]
  refine ⟨hinv_out, hmem, ?_, ?_, ?_⟩
  · rw [h124, hule_eq]
    rcases hbad_bits with h | h <;> rw [h] <;> by_cases hq : q ≤ zv <;> simp [hq]
  · rw [h124, hule_eq]
    dsimp only [zv]
    rcases hbad_bits with h0 | h1
    · rw [h0]
      by_cases hq : q ≤ readU32Nat w.mem io i
      · simp [hq, show ¬(readU32Nat w.mem io i < q) by omega]
      · simp [hq, show readU32Nat w.mem io i < q by omega]
    · rw [h1]
      by_cases hq : q ≤ readU32Nat w.mem io i <;> simp [hq]
  · intro hok
    have hprev : e 124 = 0#64 ∧ zv < q := by
      rw [h124, hule_eq] at hok
      rcases hbad_bits with h0 | h1
      · by_cases hq : q ≤ zv
        · rw [h0] at hok; simp [hq] at hok
        · exact ⟨h0, by omega⟩
      · rw [h1] at hok; by_cases hq : q ≤ zv <;> simp [hq] at hok
    have h123_prev : e 123 = BitVec.ofNat 64 acc := hacc hprev.1
    have h123_eval : (evalStoreWorldStmt [] polyOp7LoopBody e w).1 123 =
        let bvZ := BitVec.ofNat 64 zv
        let gtH : BitVec 64 := if BitVec.ult 4190208#64 bvZ then 1#64 else 0#64
        let magBv := bvZ ^^^ ((bvZ ^^^ (8380417#64 - bvZ)) &&& (0#64 - gtH))
        let isGt : BitVec 64 := if BitVec.ult (BitVec.ofNat 64 acc) magBv then 1#64 else 0#64
        BitVec.ofNat 64 acc ^^^ ((BitVec.ofNat 64 acc ^^^ magBv) &&& (0#64 - isGt)) := by
      simp only [polyOp7LoopBody, polyOp7IdxLoad, polyOp7Arith,
        evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinv.s1, hinv.s4, hinv.s6, hinv.s21, hinv.s22, hinv.s23, hiter, h123_prev,
        bv64_shl2_and1023_eq i hi, readU32_zext64_eq]; rfl
    rw [h123_eval]
    dsimp only
    rw [bv64_ct_select (BitVec.ofNat 64 zv) (8380417#64 - BitVec.ofNat 64 zv) (BitVec.ult 4190208#64 (BitVec.ofNat 64 zv))]
    have hmagBv : (if BitVec.ult 4190208#64 (BitVec.ofNat 64 zv) = true
        then 8380417#64 - BitVec.ofNat 64 zv else BitVec.ofNat 64 zv) =
        BitVec.ofNat 64 (centeredAbsQ zv) := by
      have hzvq : zv < 8380417 := hprev.2
      have hult : BitVec.ult 4190208#64 (BitVec.ofNat 64 zv) = decide (4190208 < zv) := by
        have hh64 : (4190208#64 : BitVec 64).toNat = 4190208 := rfl
        rw [BitVec.ult, hh64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : zv < 2 ^ 64)]
      rw [hult]
      unfold centeredAbsQ
      by_cases hgt : 4190208 < zv
      · simp only [hgt, decide_true, ↓reduceIte, show ¬(zv ≤ 4190208) by omega]
        apply BitVec.eq_of_toNat_eq
        have hq : (8380417#64 : BitVec 64).toNat = 8380417 := rfl
        rw [BitVec.toNat_sub, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : zv < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8380417 - zv < 2 ^ 64)]
        omega
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, show zv ≤ 4190208 by omega]
    rw [hmagBv]
    rw [bv64_ct_select (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (centeredAbsQ zv))
        (BitVec.ult (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (centeredAbsQ zv)))]
    have hmag_le : centeredAbsQ zv ≤ 4190208 := by
      have hzvq : zv < 8380417 := hprev.2
      unfold centeredAbsQ; split <;> omega
    have hult2 : BitVec.ult (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (centeredAbsQ zv)) =
        decide (acc < centeredAbsQ zv) := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : centeredAbsQ zv < 2 ^ 64)]
    rw [hult2]
    dsimp only [zv]
    by_cases hlt : acc < centeredAbsQ (readU32Nat w.mem io i) <;> simp [hlt]

private theorem polyOp7_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World) (acc : Nat),
      PolyInv ctx io e →
      e 125 = BitVec.ofNat 64 base →
      (e 124 = 0#64 ∨ e 124 = 1#64) →
      acc ≤ 4190208 →
      (e 124 = 0#64 → e 123 = BitVec.ofNat 64 acc) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp7LoopBody e0 w0
        (updateSlot e1 125 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      res.2 = w ∧
      (res.1 124 = 0#64 ∨ res.1 124 = 1#64) ∧
      (res.1 124 = 0#64 ↔ (e 124 = 0#64 ∧ ∀ j : Nat, base ≤ j → j < base + k → readU32Nat w.mem io j < q)) ∧
      (res.1 124 = 0#64 → res.1 123 = BitVec.ofNat 64 (polyMaxNormAux w.mem io base k acc))
  | _, 0, _, _, _, _, hinv, _, hbits, _, hacc =>
    ⟨hinv, rfl, hbits,
     ⟨fun h0 => ⟨h0, fun _ h1 h2 => by omega⟩, fun h => h.1⟩,
     fun h0 => hacc h0⟩
  | base, k + 1, hlim, e, w, acc, hinv, hiter, hbits, hacc_le, hacc => by
    simp only [evalSWForIter, polyMaxNormAux]
    have hst := polyOp7_step w hinv (by omega : base < 256) hiter hbits acc hacc_le hacc
    rcases hst with ⟨hinv1, hw1, hbits1, hiff1, h123_1⟩
    let r1 := evalStoreWorldStmt [] polyOp7LoopBody e w
    have hiter1 : updateSlot r1.1 125 (BitVec.ofNat 64 base + 1#64) 125 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h124_upd : updateSlot r1.1 125 (BitVec.ofNat 64 base + 1#64) 124 = r1.1 124 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have h123_upd : updateSlot r1.1 125 (BitVec.ofNat 64 base + 1#64) 123 = r1.1 123 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    let nextAcc := if acc < centeredAbsQ (readU32Nat w.mem io base) then centeredAbsQ (readU32Nat w.mem io base) else acc
    by_cases hbase_lt : readU32Nat w.mem io base < q
    · have hnext_le : nextAcc ≤ 4190208 := by
        have hmag_le : centeredAbsQ (readU32Nat w.mem io base) ≤ 4190208 := by
          unfold centeredAbsQ q at *; split <;> omega
        dsimp only [nextAcc]; split <;> omega
      have ih := polyOp7_loop_iter ctx io (base + 1) k (by omega)
        (updateSlot r1.1 125 (BitVec.ofNat 64 base + 1#64)) r1.2 nextAcc
        (polyInv_update_fresh hinv1 (by decide)) hiter1
        (by rw [h124_upd]; exact hbits1) hnext_le
        (fun h0 => by rw [h123_upd]; exact h123_1 (by rwa [h124_upd] at h0))
      rcases ih with ⟨hinvF, hwF, hbitsF, hiffF, h123F⟩
      rw [hw1] at hwF hiffF h123F ⊢
      refine ⟨hinvF, hwF, hbitsF, ?_, h123F⟩
      rw [hiffF, h124_upd, hiff1]
      constructor
      · rintro ⟨⟨h0, hlt0⟩, hrest⟩
        refine ⟨h0, fun j hj1 hj2 => ?_⟩
        by_cases heq : j = base
        · subst heq; exact hlt0
        · exact hrest j (by omega) (by omega)
      · rintro ⟨h0, hall⟩
        exact ⟨⟨h0, hall base (by omega) (by omega)⟩, fun j hj1 hj2 => hall j (by omega) (by omega)⟩
    · -- base coeff >= q, so r1.1 124 = 1#64 permanently!
      have hr1_one : r1.1 124 = 1#64 := by
        rcases hbits1 with h0 | h1
        · exact absurd (hiff1.mp h0).2 hbase_lt
        · exact h1
      have ih := polyOp7_loop_iter ctx io (base + 1) k (by omega)
        (updateSlot r1.1 125 (BitVec.ofNat 64 base + 1#64)) r1.2 0
        (polyInv_update_fresh hinv1 (by decide)) hiter1
        (by rw [h124_upd]; exact Or.inr hr1_one) (by decide)
        (fun h0 => by rw [h124_upd, hr1_one] at h0; cases h0)
      rcases ih with ⟨hinvF, hwF, hbitsF, hiffF, _⟩
      rw [hw1] at hwF hiffF
      have hres_ne0 : (evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] polyOp7LoopBody e0 w0
          (updateSlot e1 125 (i + 1#64), w1)) (base + 1) k
          (updateSlot r1.1 125 (BitVec.ofNat 64 base + 1#64)) r1.2).1 124 ≠ 0#64 := by
        intro h0
        have h := (hiffF.mp h0).1
        rw [h124_upd, hr1_one] at h; cases h
      refine ⟨hinvF, hwF, hbitsF, ?_, fun h0 => absurd h0 hres_ne0⟩
      constructor
      · intro h0; exact absurd h0 hres_ne0
      · rintro ⟨_, hall⟩; exact absurd (hall base (by omega) (by omega)) hbase_lt

/-- **Theorem (`mlDsa87Poly_x86_bytes_checkNorm_eq`)**:
End-to-end universal machine-byte equivalence for `op = 7` (Centered Infinity-Norm Check,
`‖z‖_∞ < 524168` and all `z[i] < q`) directly on the verbatim 5,185-byte x86-64 binary:
- When all `z[i] < q`: writes exact `polyMaxNorm` to `io[1024..1028)` and returns `0` iff
  `∀ i < 256, centeredAbsQ z[i] < 524168` (else `-55`).
- When any `z[j] ≥ q`: writes `0` to `io[1024..1028)` and returns `-55` fail-closed! -/
theorem mlDsa87Poly_x86_bytes_checkNorm_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 7#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        ((∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q) →
          readU32Nat post.mem (init.rsi + 1024#64) 0 = polyMaxNorm init.mem0 init.rsi ∧
          post.rax = (if polyMaxNorm init.mem0 init.rsi < normBound then 0#64 else -55#64)) ∧
        ((∃ j : Nat, j < 256 ∧ q ≤ readU32Nat init.mem0 init.rsi j) →
          readU32Nat post.mem (init.rsi + 1024#64) 0 = 0 ∧
          post.rax = -55#64) ∧
        (post.rax = 0#64 ↔
          ((∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q) ∧
           (∀ i : Nat, i < 256 → centeredAbsQ (readU32Nat init.mem0 init.rsi i) < normBound))) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 7#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 7#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op7 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  let e1 := updateSlot (updateSlot e0 123 0#64) 124 0#64
  have hinv1 : PolyInv init.rdi init.rsi e1 :=
    polyInv_update_fresh (polyInv_update_fresh hinv0 (by decide)) (by decide)
  have hcnt : (e1 18).toNat = 256 := by rw [hinv1.s18]; rfl
  have hloop := polyOp7_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e1 125 0#64) w0 0 (polyInv_update_fresh hinv1 (by decide))
    (by simp [updateSlot]) (Or.inl (by simp [e1, updateSlot])) (by decide)
    (fun _ => by simp [e1, updateSlot])
  unfold polyOp7Body at hrax hmemEq
  rw [evalSW_pair_two_setConst] at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 125 polyOp7LoopBody polyOp7Post e1 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e', w') := evalStoreWorldStmt [] polyOp7LoopBody ev wv
      (updateSlot e' 125 (iv + 1#64), w')) 0 256 (updateSlot e1 125 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvL, hwL, hbitsL, hiffL, h123L⟩
  have hL_post_eq : (post.rax, post.mem) =
      let r := evalStoreWorldStmt [] polyOp7Post pL.1 pL.2
      (r.1 31, r.2.mem) := by
    apply Prod.ext
    · exact hrax
    · exact hmemEq
  have hcan_case : (∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q) →
      readU32Nat post.mem (init.rsi + 1024#64) 0 = polyMaxNorm init.mem0 init.rsi ∧
      post.rax = (if polyMaxNorm init.mem0 init.rsi < normBound then 0#64 else -55#64) := by
    intro hcan
    have h124_0 : pL.1 124 = 0#64 :=
      hiffL.mpr ⟨by simp [e1, updateSlot], fun j _ hj => by rw [hw0]; exact hcan j hj⟩
    have h123_eq : pL.1 123 = BitVec.ofNat 64 (polyMaxNorm init.mem0 init.rsi) := by
      have h := h123L h124_0
      rw [hw0] at h; exact h
    have hmax_lt : polyMaxNorm init.mem0 init.rsi < 2 ^ 32 := by
      have hlt : polyMaxNorm init.mem0 init.rsi < 4190209 := by
        rw [polyMaxNorm_lt_iff _ _ _ (by decide)]
        intro i hi
        have hq := hcan i hi
        unfold centeredAbsQ q at *; split <;> omega
      omega
    have hult : BitVec.ult (BitVec.ofNat 64 (polyMaxNorm init.mem0 init.rsi)) 524168#64 =
        decide (polyMaxNorm init.mem0 init.rsi < normBound) := by
      have hb64 : (524168#64 : BitVec 64).toNat = normBound := rfl
      rw [BitVec.ult, hb64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : polyMaxNorm init.mem0 init.rsi < 2 ^ 64)]
    have hpost_rax : post.rax = (evalStoreWorldStmt [] polyOp7Post pL.1 pL.2).1 31 := congrArg Prod.fst hL_post_eq
    have hpost_mem : post.mem = (evalStoreWorldStmt [] polyOp7Post pL.1 pL.2).2.mem := congrArg Prod.snd hL_post_eq
    constructor
    · rw [hpost_mem]
      simp only [polyOp7Post, polyOp7PostArith, polyOp7PostIfs,
        evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinvL.s4, hinvL.s28, hinvL.s29, h124_0, h123_eq, beq_self_eq_true]
      have h1ne0 : ((1#64 : BitVec 64) != 0#64) = true := rfl
      rw [h1ne0]
      simp only [↓reduceIte]
      have hsame := readU32Nat_writeU32_same pL.2.mem (init.rsi + 1024#64) 0
        (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (polyMaxNorm init.mem0 init.rsi)))
      simp only [Nat.mul_zero] at hsame
      rw [snd_if_same, hsame]
      exact extract32_ofNat_toNat _ hmax_lt
    · rw [hpost_rax]
      simp only [polyOp7Post, polyOp7PostArith, polyOp7PostIfs,
        evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinvL.s4, hinvL.s28, hinvL.s29, h124_0, h123_eq, hult, beq_self_eq_true]
      by_cases hlt : polyMaxNorm init.mem0 init.rsi < normBound
      · simp [hlt, hinvL.s4]
      · simp [hlt]
  have hbad_case : (∃ j : Nat, j < 256 ∧ q ≤ readU32Nat init.mem0 init.rsi j) →
      readU32Nat post.mem (init.rsi + 1024#64) 0 = 0 ∧
      post.rax = -55#64 := by
    rintro ⟨j, hj, hge⟩
    have h124_1 : pL.1 124 = 1#64 := by
      rcases hbitsL with h0 | h1
      · have hlt := (hiffL.mp h0).2 j (Nat.zero_le j) hj
        rw [hw0] at hlt; dsimp only at hlt; omega
      · exact h1
    have hpost_rax : post.rax = (evalStoreWorldStmt [] polyOp7Post pL.1 pL.2).1 31 := congrArg Prod.fst hL_post_eq
    have hpost_mem : post.mem = (evalStoreWorldStmt [] polyOp7Post pL.1 pL.2).2.mem := congrArg Prod.snd hL_post_eq
    constructor
    · rw [hpost_mem]
      simp only [polyOp7Post, polyOp7PostArith, polyOp7PostIfs,
        evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinvL.s4, hinvL.s28, hinvL.s29, h124_1]
      have h0eq : ((1#64 : BitVec 64) == 0#64) = false := rfl
      rw [h0eq]; simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      have hsame := readU32Nat_writeU32_same pL.2.mem (init.rsi + 1024#64) 0 (BitVec.extractLsb' 0 32 0#64)
      simp only [Nat.mul_zero] at hsame
      rw [snd_if_same, hsame]; rfl
    · rw [hpost_rax]
      simp only [polyOp7Post, polyOp7PostArith, polyOp7PostIfs,
        evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hinvL.s4, hinvL.s28, hinvL.s29, h124_1]
      have h0eq : ((1#64 : BitVec 64) == 0#64) = false := rfl
      rw [h0eq]; simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      have hand0 : ∀ x : BitVec 64, x &&& 0#64 = 0#64 := fun x => by apply BitVec.eq_of_toNat_eq; simp
      rw [hand0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, updateSlot, beq_self_eq_true]
      rfl
  refine ⟨steps, post, hexec, hsteps, hhalt, hcan_case, hbad_case, ?_, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  by_cases hcan : ∀ i : Nat, i < 256 → readU32Nat init.mem0 init.rsi i < q
  · have hcc := (hcan_case hcan).2
    rw [hcc]
    by_cases hlt : polyMaxNorm init.mem0 init.rsi < normBound
    · simp only [hlt, ↓reduceIte, true_iff]
      exact ⟨hcan, (polyMaxNorm_lt_iff init.mem0 init.rsi normBound (by decide)).mp hlt⟩
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h0; cases h0
      · rintro ⟨_, hall⟩
        exact absurd ((polyMaxNorm_lt_iff init.mem0 init.rsi normBound (by decide)).mpr hall) hlt
  · have hex : ∃ j : Nat, j < 256 ∧ q ≤ readU32Nat init.mem0 init.rsi j := by
      apply Classical.byContradiction
      intro hno
      apply hcan; intro i hi
      apply Classical.byContradiction
      intro hnge; exact hno ⟨i, hi, by omega⟩
    have hbc := (hbad_case hex).2
    rw [hbc]
    constructor
    · intro h0; cases h0
    · rintro ⟨hc, _⟩; exact absurd hc hcan

/-! ### Op 8: Hint-Weight Check (`∑ h[i] ≤ 75` & `h[i] ∈ {0, 1}`) -/

private theorem polyOp8_step {ctx io : BitVec 64} {e : SlotEnv} (w : World) {i : Nat}
    (hinv : PolyInv ctx io e) (hi : i < 256) (hiter : e 145 = BitVec.ofNat 64 i)
    (hbad_bits : e 144 = 0#64 ∨ e 144 = 1#64) (acc : Nat)
    (hacc : e 143 = BitVec.ofNat 64 acc) :
    let res := evalStoreWorldStmt [] polyOp8LoopBody e w
    let hv := readU32Nat w.mem (io + 2048#64) i
    PolyInv ctx io res.1 ∧
    res.2 = w ∧
    res.1 143 = BitVec.ofNat 64 (acc + hv) ∧
    (res.1 144 = 0#64 ∨ res.1 144 = 1#64) ∧
    (res.1 144 = 0#64 ↔ (e 144 = 0#64 ∧ hv ≤ 1)) := by
  have hinv_out := polyInv_preserved polyOp8LoopBody (by decide) e w hinv
  let hv := readU32Nat w.mem (io + 2048#64) i
  have hhv_lt32 : hv < 2 ^ 32 := (readU32 _ _).isLt
  have hmem : (evalStoreWorldStmt [] polyOp8LoopBody e w).2 = w := by
    simp only [polyOp8LoopBody, polyOp8IdxLoad, polyOp8Arith, evalStoreWorldStmt]
  have h143 : (evalStoreWorldStmt [] polyOp8LoopBody e w).1 143 =
      BitVec.ofNat 64 acc + BitVec.ofNat 64 hv := by
    simp only [polyOp8LoopBody, polyOp8IdxLoad, polyOp8Arith,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s6, hinv.s21, hinv.s30, hiter, hacc,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]; rfl
  have h144 : (evalStoreWorldStmt [] polyOp8LoopBody e w).1 144 =
      e 144 ||| (if BitVec.ult 1#64 (BitVec.ofNat 64 hv) then 1#64 else 0#64) := by
    simp only [polyOp8LoopBody, polyOp8IdxLoad, polyOp8Arith,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s5, hinv.s6, hinv.s21, hinv.s30, hiter,
      bv64_shl2_and1023_eq i hi, readU32_zext64_eq]; rfl
  have hult : BitVec.ult 1#64 (BitVec.ofNat 64 hv) = decide (1 < hv) := by
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.ult, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hv < 2 ^ 64)]
  refine ⟨hinv_out, hmem, ?_, ?_, ?_⟩
  · rw [h143]; apply BitVec.eq_of_toNat_eq; dsimp only [hv]; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  · rw [h144, hult]
    rcases hbad_bits with h | h <;> rw [h] <;> by_cases hgt : 1 < hv <;> simp [hgt]
  · rw [h144, hult]
    dsimp only [hv]
    rcases hbad_bits with h0 | h1
    · rw [h0]
      by_cases hgt : 1 < readU32Nat w.mem (io + 2048#64) i
      · simp [hgt, show ¬(readU32Nat w.mem (io + 2048#64) i ≤ 1) by omega]
      · simp [hgt, show readU32Nat w.mem (io + 2048#64) i ≤ 1 by omega]
    · rw [h1]
      by_cases hgt : 1 < readU32Nat w.mem (io + 2048#64) i <;> simp [hgt]

private theorem polyOp8_loop_iter (ctx io : BitVec 64) :
    ∀ (base k : Nat), base + k ≤ 256 →
    ∀ (e : SlotEnv) (w : World) (acc : Nat),
      PolyInv ctx io e →
      e 145 = BitVec.ofNat 64 base →
      (e 144 = 0#64 ∨ e 144 = 1#64) →
      e 143 = BitVec.ofNat 64 acc →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp8LoopBody e0 w0
        (updateSlot e1 145 (i + 1#64), w1)) base k e w
      PolyInv ctx io res.1 ∧
      res.2 = w ∧
      res.1 143 = BitVec.ofNat 64 (polyHintSumAux w.mem (io + 2048#64) base k acc) ∧
      (res.1 144 = 0#64 ∨ res.1 144 = 1#64) ∧
      (res.1 144 = 0#64 ↔
        (e 144 = 0#64 ∧ ∀ j : Nat, base ≤ j → j < base + k → readU32Nat w.mem (io + 2048#64) j ≤ 1))
  | _, 0, _, _, _, _, hinv, _, hbits, hacc =>
    ⟨hinv, rfl, hacc, hbits, ⟨fun h0 => ⟨h0, fun _ h1 h2 => by omega⟩, fun h => h.1⟩⟩
  | base, k + 1, hlim, e, w, acc, hinv, hiter, hbits, hacc => by
    simp only [evalSWForIter, polyHintSumAux]
    have hst := polyOp8_step w hinv (by omega : base < 256) hiter hbits acc hacc
    rcases hst with ⟨hinv1, hw1, h143_1, hbits1, hiff1⟩
    let r1 := evalStoreWorldStmt [] polyOp8LoopBody e w
    have hiter1 : updateSlot r1.1 145 (BitVec.ofNat 64 base + 1#64) 145 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h144_upd : updateSlot r1.1 145 (BitVec.ofNat 64 base + 1#64) 144 = r1.1 144 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have h143_upd : updateSlot r1.1 145 (BitVec.ofNat 64 base + 1#64) 143 = r1.1 143 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have ih := polyOp8_loop_iter ctx io (base + 1) k (by omega)
      (updateSlot r1.1 145 (BitVec.ofNat 64 base + 1#64)) r1.2
      (acc + readU32Nat w.mem (io + 2048#64) base)
      (polyInv_update_fresh hinv1 (by decide)) hiter1
      (by rw [h144_upd]; exact hbits1) (by rw [h143_upd]; exact h143_1)
    rcases ih with ⟨hinvF, hwF, h143F, hbitsF, hiffF⟩
    rw [hw1] at hwF h143F hiffF ⊢
    refine ⟨hinvF, hwF, h143F, hbitsF, ?_⟩
    rw [hiffF, h144_upd, hiff1]
    constructor
    · rintro ⟨⟨h0, hle0⟩, hrest⟩
      refine ⟨h0, fun j hj1 hj2 => ?_⟩
      by_cases heq : j = base
      · subst heq; exact hle0
      · exact hrest j (by omega) (by omega)
    · rintro ⟨h0, hall⟩
      exact ⟨⟨h0, hall base (by omega) (by omega)⟩, fun j hj1 hj2 => hall j (by omega) (by omega)⟩

/-- **Theorem (`mlDsa87Poly_x86_bytes_checkHintWt_eq`)**:
End-to-end universal machine-byte equivalence for `op = 8` (Hint-Weight Check:
`∑_{i<256} h[i] ≤ ω = 75` and every `h[i] ∈ {0, 1}`) directly on the verbatim
5,185-byte x86-64 binary: writes `polyHintSum % 2^32` to `io[1024..1028)` (exact
`polyHintSum` whenever all `h[i] ≤ 1`) and returns `0#64` iff
`(∀ i < 256, h[i] ≤ 1) ∧ polyHintSum ≤ 75`, else `-55#64`! -/
theorem mlDsa87Poly_x86_bytes_checkHintWt_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 8#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1240 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlDsa87PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlDsa87PolyProg [] init ∧
        post.halted = true ∧
        readU32Nat post.mem (init.rsi + 1024#64) 0 =
          (polyHintSum init.mem0 (init.rsi + 2048#64)) % (2 ^ 32) ∧
        ((∀ i : Nat, i < 256 → readU32Nat init.mem0 (init.rsi + 2048#64) i ≤ 1) →
          readU32Nat post.mem (init.rsi + 1024#64) 0 = polyHintSum init.mem0 (init.rsi + 2048#64)) ∧
        (post.rax = 0#64 ↔
          ((∀ i : Nat, i < 256 → readU32Nat init.mem0 (init.rsi + 2048#64) i ≤ 1) ∧
           polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound)) ∧
        (post.rax = 0#64 ∨ post.rax = -55#64) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1240 := by
  intro havoc
  have hsound := mlDsa87Poly_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [hop, evalSW_polyProg_split] at hrax hmemEq
  have hp := polyPrefix_eval init.rdi init.rsi 8#64 init.rcx init.mem0
  generalize hp0 : evalStoreWorldStmt [] polyPrefixAll (initSlotEnv init.rdi init.rsi 8#64 init.rcx) { mem := init.mem0 } = p0
  rw [hp0] at hp hrax hmemEq
  rcases p0 with ⟨e0, w0⟩
  rcases hp with ⟨hinv0, _, h32, h33, h34, h35, h36, h37, h38, h39, hw0⟩
  dsimp only at hinv0 h32 h33 h34 h35 h36 h37 h38 h39 hw0 hrax hmemEq
  rw [evalSW_polyMainOps_op8 e0 w0 h32 h33 h34 h35 h36 h37 h38 h39] at hrax hmemEq
  let e1 := updateSlot (updateSlot e0 143 0#64) 144 0#64
  have hinv1 : PolyInv init.rdi init.rsi e1 :=
    polyInv_update_fresh (polyInv_update_fresh hinv0 (by decide)) (by decide)
  have hcnt : (e1 18).toNat = 256 := by rw [hinv1.s18]; rfl
  have hloop := polyOp8_loop_iter init.rdi init.rsi 0 256 (by decide)
    (updateSlot e1 145 0#64) w0 0 (polyInv_update_fresh hinv1 (by decide))
    (by simp [updateSlot]) (Or.inl (by simp [e1, updateSlot])) (by simp [e1, updateSlot])
  unfold polyOp8Body at hrax hmemEq
  rw [evalSW_pair_two_setConst] at hrax hmemEq
  rw [evalSW_pair_forLoop_then 18 145 polyOp8LoopBody polyOp8Post e1 w0 256 hcnt] at hrax hmemEq
  generalize hpL : evalSWForIter (fun iv ev wv =>
      let (e', w') := evalStoreWorldStmt [] polyOp8LoopBody ev wv
      (updateSlot e' 145 (iv + 1#64), w')) 0 256 (updateSlot e1 145 0#64) w0 = pL at hloop hrax hmemEq
  rcases hloop with ⟨hinvL, hwL, h143L, hbitsL, hiffL⟩
  rw [hw0] at h143L hiffL
  have hsum_lt64 : polyHintSum init.mem0 (init.rsi + 2048#64) < 2 ^ 64 :=
    polyHintSum_lt_u64 init.mem0 (init.rsi + 2048#64)
  have hpost_rax : post.rax = (evalStoreWorldStmt [] polyOp8Post pL.1 pL.2).1 31 := hrax
  have hpost_mem : post.mem = (evalStoreWorldStmt [] polyOp8Post pL.1 pL.2).2.mem := hmemEq
  have h143_eq : pL.1 143 = BitVec.ofNat 64 (polyHintSum init.mem0 (init.rsi + 2048#64)) := h143L
  have hmem_wt : readU32Nat post.mem (init.rsi + 1024#64) 0 =
      (polyHintSum init.mem0 (init.rsi + 2048#64)) % (2 ^ 32) := by
    rw [hpost_mem]
    simp only [polyOp8Post, polyOp8PostTail, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinvL.s4, hinvL.s29, h143_eq]
    have hsame := readU32Nat_writeU32_same pL.2.mem (init.rsi + 1024#64) 0
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (polyHintSum init.mem0 (init.rsi + 2048#64))))
    simp only [Nat.mul_zero] at hsame
    rw [snd_if_same, hsame]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt hsum_lt64]
  have hmem_wt_exact :
      (∀ i : Nat, i < 256 → readU32Nat init.mem0 (init.rsi + 2048#64) i ≤ 1) →
      readU32Nat post.mem (init.rsi + 1024#64) 0 = polyHintSum init.mem0 (init.rsi + 2048#64) := by
    intro hbits
    rw [hmem_wt]
    have hle := polyHintSumAux_le_of_bits init.mem0 (init.rsi + 2048#64) 0 256 0
      (fun i _ hi => hbits i hi)
    unfold polyHintSum at *
    exact Nat.mod_eq_of_lt (by omega)
  have hule75 : BitVec.ule (BitVec.ofNat 64 (polyHintSum init.mem0 (init.rsi + 2048#64))) 75#64 =
      decide (polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound) := by
    have hb64 : (75#64 : BitVec 64).toNat = omegaBound := rfl
    rw [BitVec.ule, hb64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt64]
  have hrax_eval : post.rax =
      if (((if decide (polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound) = true then 1#64 else 0#64) &&&
           (if pL.1 144 == 0#64 then 1#64 else 0#64)) != 0#64) = true
      then 0#64 else -55#64 := by
    rw [hpost_rax]
    simp only [polyOp8Post, polyOp8PostTail, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinvL.s4, hinvL.s17, h143_eq, hule75]
    cases (((if decide (polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound) = true then 1#64 else 0#64) &&&
        (if pL.1 144 == 0#64 then 1#64 else 0#64)) != 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact updateSlot_self _ 31 _
    · simp only [↓reduceIte]; exact updateSlot_self _ 31 0#64
  have hrax_cases : post.rax = 0#64 ∨ post.rax = -55#64 := by
    rw [hrax_eval]
    cases (((if decide (polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound) = true then 1#64 else 0#64) &&&
        (if pL.1 144 == 0#64 then 1#64 else 0#64)) != 0#64)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hrax_iff : post.rax = 0#64 ↔
      ((∀ i : Nat, i < 256 → readU32Nat init.mem0 (init.rsi + 2048#64) i ≤ 1) ∧
       polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound) := by
    rw [hrax_eval]
    by_cases hwt : polyHintSum init.mem0 (init.rsi + 2048#64) ≤ omegaBound
    · rcases hbitsL with h0 | h1
      · have hall := (hiffL.mp h0).2
        simp only [hwt, decide_true, h0, beq_self_eq_true, ↓reduceIte]
        have h1ok : ((1#64 : BitVec 64) &&& 1#64 != 0#64) = true := rfl
        rw [h1ok]; simp only [↓reduceIte, true_iff]
        exact ⟨fun i hi => hall i (Nat.zero_le i) hi, trivial⟩
      · simp only [hwt, decide_true, h1, ↓reduceIte]
        have h0eq : ((1#64 : BitVec 64) == 0#64) = false := rfl
        rw [h0eq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h0ok : ((1#64 : BitVec 64) &&& 0#64 != 0#64) = false := rfl
        rw [h0ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro heq; cases heq
        · rintro ⟨hall, _⟩
          have h0 := hiffL.mpr ⟨by simp [e1, updateSlot], fun j _ hj => hall j hj⟩
          rw [h1] at h0; cases h0
    · simp only [hwt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0and : ∀ x : BitVec 64, ((0#64 : BitVec 64) &&& x != 0#64) = false := by
        intro x; have : (0#64 : BitVec 64) &&& x = 0#64 := by apply BitVec.eq_of_toNat_eq; simp
        rw [this]; rfl
      rw [h0and]; simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro heq; cases heq
      · rintro ⟨_, hle⟩; exact False.elim hle
  exact ⟨steps, post, hexec, hsteps, hhalt, hmem_wt, hmem_wt_exact, hrax_iff, hrax_cases, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-! ============================================================================
    SECTION 6: Constructive Non-Vacuity Witnesses & `#noble_nonvacuous_check`
    ============================================================================ -/

private def polyVecCtxAddr : BitVec 64 := 0x0000000010000000#64
private def polyVecIoAddr  : BitVec 64 := 0x0000000020000000#64
private def polyVecRsp0    : BitVec 64 := 0x0000000030001ff8#64
private def polyVecRetAddr : BitVec 64 := 0x0000000040000000#64

private def polyVecRanges : List MemRange :=
  [(polyVecCtxAddr, 64#64), (polyVecIoAddr, 4096#64)]

private def polyZeroMem : Mem := fun _ => 0

private def mkPolyVecInit (op : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := polyVecCtxAddr
  rsi := polyVecIoAddr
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
  rsp0 := polyVecRsp0
  retAddr := polyVecRetAddr
  mem0 := mem
  readable := polyVecRanges

private theorem polyVec_stackDisjoint (op : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkPolyVecInit op mem).rsp0 4096 (mkPolyVecInit op mem).readable polyVecRanges := by
  dsimp only [mkPolyVecInit]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [polyVecRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [polyVecRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem polyVec_entryPreSat (op : BitVec 64) (mem : Mem) :
    SWEntryPreSat mlDsa87PolyEntryPre (mkPolyVecInit op mem) polyVecRanges := by
  dsimp only [mkPolyVecInit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [mlDsa87PolyEntryPre] at hp
  · intro p hp
    simp only [mlDsa87PolyEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
    · simp only [argAt4]
      refine ⟨by decide, ?_, ?_⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inr (by decide)⟩
  · intro p hp; simp [mlDsa87PolyEntryPre] at hp
  · intro p hp; simp [mlDsa87PolyEntryPre] at hp
  · intro p hp; simp [mlDsa87PolyEntryPre] at hp

private theorem polyZeroMem_readU32Nat (base : BitVec 64) (i : Nat) :
    readU32Nat polyZeroMem base i = 0 := by
  unfold readU32Nat readU32 polyZeroMem; rfl

/-- **Theorem (`mlDsa87Poly_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the flagship Option B
hardware theorem `mlDsa87Poly_sw_pcc_sound` are jointly satisfiable. -/
theorem mlDsa87Poly_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      1240 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlDsa87PolyEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkPolyVecInit 1#64 polyZeroMem, polyVecRanges, 4096)
    ⟨by dsimp only [mkPolyVecInit, polyVecRsp0]; decide, by decide,
     polyVec_stackDisjoint 1#64 polyZeroMem, polyVec_entryPreSat 1#64 polyZeroMem⟩

/-- **Theorem (`mlDsa87Poly_x86_bytes_ops_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the universal
FIPS 204 ML-DSA-87 Polynomial machine-byte theorems are jointly satisfiable. -/
theorem mlDsa87Poly_x86_bytes_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      (∀ i : Nat, i < 256 → readU32Nat p.1.mem0 p.1.rsi i < q) ∧
      (∀ i : Nat, i < 256 → readU32Nat p.1.mem0 (p.1.rsi + 1024#64) i < q) ∧
      (∀ i : Nat, i < 256 → readU32Nat p.1.mem0 (p.1.rsi + 2048#64) i ≤ 1) ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      1240 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlDsa87PolyEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkPolyVecInit 1#64 polyZeroMem, polyVecRanges, 4096)
    ⟨fun i _ => by dsimp only [mkPolyVecInit]; rw [polyZeroMem_readU32Nat]; unfold q; decide,
     fun i _ => by dsimp only [mkPolyVecInit]; rw [polyZeroMem_readU32Nat]; unfold q; decide,
     fun i _ => by dsimp only [mkPolyVecInit]; rw [polyZeroMem_readU32Nat]; decide,
     by dsimp only [mkPolyVecInit, polyVecRsp0]; decide, by decide,
     polyVec_stackDisjoint 1#64 polyZeroMem, polyVec_entryPreSat 1#64 polyZeroMem⟩

#noble_nonvacuous_check mlDsa87Poly_sw_pcc_sound
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_power2Round_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_decompose_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_highBits_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_lowBits_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_makeHint_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_useHint_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_useHint_invalid_scrub
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_useHint_makeHint_eq_highBits
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_checkNorm_eq
#noble_nonvacuous_check mlDsa87Poly_x86_bytes_checkHintWt_eq

end NobleMlDsa87PolyFullByteProof
