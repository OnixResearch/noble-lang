/-
  NobleMlKem1024PolyFullByteProof.lean
  ====================================
  CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 203 ML-KEM-1024 Polynomial Codec & Sampling
  Full Algebraic + Verbatim Machine-Byte Certification
  (`kernels/crypto/mlkem1024_poly.nssa`, 4,644 B x86-64, 147 slots, 1,184 B frame,
  1,192 B static stack, 0 callees, 6 structured loops).

  Proven end-to-end directly on the verbatim 4,644-byte x86-64 binary
  (`ExecStoreWorldLinked mlkem1024PolyChunks.flatten`):
  1. Full `StoreWorld` Hardware-Byte Refinement (`mlkem1024Poly_sw_pcc_sound`):
     `validateStoreWorldLinked = true` (`rfl`), `checkSWProgDefInit = true` (`rfl`),
     `checkSWEntryPreSat = true` (`rfl`), `swStaticStackBound = 1192` (`rfl`),
     loop-invariant `SWProgSafe` discharging all 6 loops, System V AMD64 ABI &
     `memFramePreserved`, arbitrary `stackMem0`, universal `havoc`, and constructive
     non-vacuity (`mlkem1024Poly_entry_pre_nonvacuous`, `mlkem1024Poly_sw_pcc_sound_nonvacuous`,
     `mlkem1024Poly_x86_bytes_ops_nonvacuous`).
  2. Universal `op = 1` FIPS 203 `Compress_d` (`d ∈ {1, 5, 11}`) directly on verbatim bytes:
     - `mlkem1024Poly_x86_bytes_compress_eq`: exact division-free reciprocal equivalence
       `((x * 2^(d+1) + 3329) * 10321340) >> 36 = (x * 2^(d+1) + 3329) / 6658` for ALL
       `0 ≤ x < 3329`, returning `0` and preserving all memory outside `io[0..512)`.
     - `mlkem1024Poly_x86_bytes_compress_invalid_d`: invalid `d ∉ {1, 5, 11}` returns `-1`
       with ZERO memory mutation.
  3. Universal `op = 2` FIPS 203 `Decompress_d` (`d ∈ {1, 5, 11}`) directly on verbatim bytes:
     - `mlkem1024Poly_x86_bytes_decompress_eq`: exact `decompress d y < 3329` for ALL
       `y < 2^d`, returning `0` and preserving all memory outside `io[0..512)`.
     - `mlkem1024Poly_x86_bytes_decompress_invalid_d`: invalid `d ∉ {1, 5, 11}` returns `-1`
       with ZERO memory mutation.
  4. Universal `op = 3` FIPS 203 `ByteEncode_12` directly on verbatim bytes:
     - `mlkem1024Poly_x86_bytes_encode12_eq`: exact 128-pair 384-byte encoding into
       `io[512..896)`, returning `384`, preserving `io[0..512)` and all outside memory.
  5. Universal `op = 4` FIPS 203 `ByteDecode_12` + §7.2 Modulus Check + Zero-Scrub:
     - `mlkem1024Poly_x86_bytes_decode12_valid_eq`: when all 256 decoded 12-bit coeffs `< 3329`,
       returns `0` with exact decoded polynomial in `io[0..512)`.
     - `mlkem1024Poly_x86_bytes_decode12_reject_scrub`: when ANY decoded coeff `≥ 3329`,
       returns `-22` AND scrubs ALL 512 bytes of `io[0..512)` to `0`!
  6. Universal `op = 5` FIPS 203 `SamplePolyCBD_2` (Algorithm 8, `η = 2`):
     - `mlkem1024Poly_x86_bytes_cbd2_eq`: returns `0`, produces exact 256 CBD_2 coefficients
       all strictly in `{0, 1, 2, 3327, 3328} ⊂ [0, 3329)`.
  7. Universal Fail-Closed Unknown Op (`op ∉ {1..5}`):
     - `mlkem1024Poly_x86_bytes_unknown_op_fail_closed`: returns `-44` with ZERO memory mutation.
  8. Universal Multi-Call Roundtrip Theorems Directly on the Verbatim 4,644 B Binary:
     - `mlkem1024Poly_x86_bytes_encode_decode_roundtrip_universal`:
       `ByteDecode_12(ByteEncode_12(f)) = f` across ALL `3329^256` canonical polynomials!
     - `mlkem1024Poly_x86_bytes_decompress_compress_d1_roundtrip_universal`:
       `Compress_1(Decompress_1(b)) = b` across ALL `2^256` message bit-vectors!

  Artifact Identity:
  - `kernels/crypto/mlkem1024_poly.nssa`:
    - `raw_ssa_blake3`: `8ee5e3aa3c0da9659f0214dce32e9442ed43a93ec32f46045abc8b4c3328e944`
    - `ssa_blake3` (alpha-normalized Merkle): `5f6ba8f48d3e850a7bb21bf3d7577881041cb92f0e356b01e0ae2f63c8fcdc78`
    - `raw_linked_text_blake3` (`4,644 B`): `f9abc0dc5f25230ccd8fc505a30f12d1063848e9d584c8ca21a7be4fcd464846`
    - `linked_text_blake3` (domain-separated): `a2a1315e3fc6dc13141f02d80321e7836e77778526f5112787eee2a5ae57fcb8`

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

namespace NobleMlKem1024PolyFullByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleMlKem1024Sem
open NobleOptionBTactics

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Exact `StoreWorldProg`, `StoreWorldEntryPre` & 4,644-Byte Machine Code
               for `kernels/crypto/mlkem1024_poly.nssa`
    ============================================================================ -/

private def polyPrefix1 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.setConst 4 (0x0000000000000000#64))
        (.pair
          (.setConst 5 (0x0000000000000001#64))
          (.setConst 6 (0x0000000000000002#64))))
      (.pair
        (.pair
          (.setConst 7 (0x0000000000000003#64))
          (.setConst 8 (0x0000000000000004#64)))
        (.pair
          (.setConst 9 (0x0000000000000005#64))
          (.setConst 10 (0x0000000000000008#64)))))
    (.pair
      (.pair
        (.pair
          (.setConst 11 (0x000000000000000b#64))
          (.setConst 12 (0x000000000000000c#64)))
        (.pair
          (.setConst 13 (0x0000000000000024#64))
          (.setConst 14 (0x0000000000000080#64))))
      (.pair
        (.pair
          (.setConst 15 (0x0000000000000100#64))
          (.setConst 16 (0x0000000000000180#64)))
        (.pair
          (.setConst 17 (0x0000000000000200#64))
          (.setConst 18 (0x000000000000000f#64)))))

private def polyPrefix2 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.setConst 19 (0x00000000000000ff#64))
        (.setConst 20 (0x00000000000001ff#64)))
      (.pair
        (.setConst 21 (0x0000000000000d01#64))
        (.setConst 22 (0x00000000009d7dbc#64))))
    (.pair
      (.pair
        (.binOp .add 23 1 17)
        (.setConst 24 (0xffffffffffffffd4#64)))
      (.pair
        (.binOp .eq 25 2 5)
        (.binOp .eq 26 2 6)))

private def polyPrefix3 : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .eq 27 2 7)
      (.binOp .eq 28 2 8))
    (.binOp .eq 29 2 9)

private def polyPrefix : StoreWorldStmt :=
  .pair polyPrefix1 (.pair polyPrefix2 polyPrefix3)

private def polyOp1Check : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .eq 30 3 5)
      (.pair (.binOp .eq 31 3 9) (.binOp .eq 32 3 11)))
    (.pair
      (.binOp .bor 33 30 31)
      (.binOp .bor 34 33 32))

private def polyOp1LoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .shl 39 38 5) (.binOp .band 40 39 20))
      (.pair (.load .ram .u16 41 1 40) (.binOp .shl 42 41 35)))
    (.pair
      (.pair (.binOp .add 43 42 21) (.binOp .mul 44 43 22))
      (.pair
        (.binOp .shr 45 44 13)
        (.pair (.binOp .band 46 45 37) (.store .ram .u16 1 40 46))))

private def polyOp1ValidBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 35 3 5) (.binOp .shl 36 5 3))
    (.pair
      (.binOp .sub 37 36 5)
      (.pair (.forLoop 15 38 polyOp1LoopBody) (.copy 24 4)))

private def polyOp1Body : StoreWorldStmt :=
  .pair polyOp1Check (.ifNz 34 polyOp1ValidBody (.setConst 24 (0xffffffffffffffff#64)))

private def polyIfOp1 : StoreWorldStmt :=
  .ifNz 25 polyOp1Body .nop

private def polyOp2Check : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .eq 47 3 5)
      (.pair (.binOp .eq 48 3 9) (.binOp .eq 49 3 11)))
    (.pair
      (.binOp .bor 50 47 48)
      (.binOp .bor 51 50 49))

private def polyOp2LoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 55 54 5)
      (.pair (.binOp .band 56 55 20) (.load .ram .u16 57 1 56)))
    (.pair
      (.pair (.binOp .mul 58 57 21) (.binOp .add 59 58 53))
      (.pair (.binOp .shr 60 59 3) (.store .ram .u16 1 56 60)))

private def polyOp2ValidBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .sub 52 3 5) (.binOp .shl 53 5 52))
    (.pair (.forLoop 15 54 polyOp2LoopBody) (.copy 24 4))

private def polyOp2Body : StoreWorldStmt :=
  .pair polyOp2Check (.ifNz 51 polyOp2ValidBody (.setConst 24 (0xffffffffffffffff#64)))

private def polyIfOp2 : StoreWorldStmt :=
  .ifNz 26 polyOp2Body .nop

private def polyOp3LoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair (.binOp .shl 62 61 6) (.binOp .band 63 62 20))
        (.pair (.binOp .add 64 62 6) (.pair (.binOp .band 65 64 20) (.load .ram .u16 66 1 63))))
      (.pair
        (.pair (.load .ram .u16 67 1 65) (.pair (.binOp .band 68 66 19) (.binOp .shr 69 66 10)))
        (.pair (.binOp .band 70 69 18) (.pair (.binOp .band 71 67 18) (.binOp .shl 72 71 8)))))
    (.pair
      (.pair
        (.pair (.binOp .bor 73 70 72) (.pair (.binOp .shr 74 67 8) (.binOp .band 75 74 19)))
        (.pair (.binOp .mul 76 61 7) (.pair (.binOp .band 77 76 20) (.binOp .add 78 76 5))))
      (.pair
        (.pair (.binOp .band 79 78 20) (.pair (.binOp .add 80 76 6) (.binOp .band 81 80 20)))
        (.pair (.store .ram .u8 23 77 68) (.pair (.store .ram .u8 23 79 73) (.store .ram .u8 23 81 75)))))

private def polyOp3Body : StoreWorldStmt :=
  .pair (.forLoop 14 61 polyOp3LoopBody) (.copy 24 16)

private def polyIfOp3 : StoreWorldStmt :=
  .ifNz 27 polyOp3Body .nop

private def polyOp4LoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair (.binOp .mul 84 83 7) (.pair (.binOp .band 85 84 20) (.binOp .add 86 84 5)))
        (.pair (.binOp .band 87 86 20) (.pair (.binOp .add 88 84 6) (.binOp .band 89 88 20))))
      (.pair
        (.pair (.load .ram .u8 90 23 85) (.pair (.load .ram .u8 91 23 87) (.load .ram .u8 92 23 89)))
        (.pair (.binOp .band 93 91 18) (.pair (.binOp .shl 94 93 10) (.binOp .bor 95 90 94)))))
    (.pair
      (.pair
        (.pair (.binOp .shr 96 91 8) (.pair (.binOp .shl 97 92 8) (.binOp .bor 98 96 97)))
        (.pair (.binOp .shl 99 83 6) (.pair (.binOp .band 100 99 20) (.binOp .add 101 99 6))))
      (.pair
        (.pair (.binOp .band 102 101 20) (.pair (.store .ram .u16 1 100 95) (.store .ram .u16 1 102 98)))
        (.pair
          (.pair (.binOp .ule 103 21 95) (.binOp .ule 104 21 98))
          (.pair (.binOp .bor 105 103 104) (.binOp .bor 82 82 105)))))

private def polyOp4ScrubLoopBody : StoreWorldStmt :=
  .pair (.binOp .shl 107 106 5) (.pair (.binOp .band 108 107 20) (.store .ram .u16 1 108 4))

private def polyOp4ScrubBranch : StoreWorldStmt :=
  .pair (.forLoop 15 106 polyOp4ScrubLoopBody) (.setConst 24 (0xffffffffffffffea#64))

private def polyOp4Body : StoreWorldStmt :=
  .pair
    (.setConst 82 (0x0000000000000000#64))
    (.pair (.forLoop 14 83 polyOp4LoopBody) (.ifNz 82 polyOp4ScrubBranch (.copy 24 4)))

private def polyIfOp4 : StoreWorldStmt :=
  .ifNz 28 polyOp4Body .nop

private def polyOp5LowNibble : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair (.binOp .band 110 109 20) (.load .ram .u8 111 23 110))
        (.pair (.binOp .band 112 111 5) (.binOp .shr 113 111 5)))
      (.pair
        (.pair (.binOp .band 114 113 5) (.binOp .add 115 112 114))
        (.pair (.binOp .shr 116 111 6) (.pair (.binOp .band 117 116 5) (.binOp .shr 118 111 7)))))
    (.pair
      (.pair
        (.pair (.binOp .band 119 118 5) (.binOp .add 120 117 119))
        (.pair (.binOp .add 121 115 21) (.pair (.binOp .sub 122 121 120) (.binOp .ule 123 21 122))))
      (.pair
        (.pair (.binOp .mul 124 123 21) (.binOp .sub 125 122 124))
        (.pair (.binOp .shr 126 111 8) (.pair (.binOp .band 127 126 5) (.binOp .shr 128 111 9)))))

private def polyOp5HighNibbleAndStores : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair (.binOp .band 129 128 5) (.binOp .add 130 127 129))
        (.pair (.setConst 131 (0x0000000000000006#64)) (.pair (.setConst 132 (0x0000000000000007#64)) (.binOp .shr 133 111 131))))
      (.pair
        (.pair (.binOp .band 134 133 5) (.binOp .shr 135 111 132))
        (.pair (.binOp .band 136 135 5) (.pair (.binOp .add 137 134 136) (.binOp .add 138 130 21)))))
    (.pair
      (.pair
        (.pair (.binOp .sub 139 138 137) (.binOp .ule 140 21 139))
        (.pair (.binOp .mul 141 140 21) (.pair (.binOp .sub 142 139 141) (.binOp .shl 143 109 6))))
      (.pair
        (.pair (.binOp .band 144 143 20) (.binOp .add 145 143 6))
        (.pair (.binOp .band 146 145 20) (.pair (.store .ram .u16 1 144 125) (.store .ram .u16 1 146 142)))))

private def polyOp5LoopBody : StoreWorldStmt :=
  .pair polyOp5LowNibble polyOp5HighNibbleAndStores

private def polyOp5Body : StoreWorldStmt :=
  .pair (.forLoop 14 109 polyOp5LoopBody) (.copy 24 4)

private def polyIfOp5 : StoreWorldStmt :=
  .ifNz 29 polyOp5Body .nop

private def polyMainOps : StoreWorldStmt :=
  .pair
    (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3))
    (.pair polyIfOp4 polyIfOp5)

def mlkem1024PolyProg : StoreWorldProg where
  numSlots := 147
  frameBytes := 1184
  retSlot := 24
  body := .pair polyPrefix polyMainOps

def mlkem1024PolyEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 64), (1, 1024)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def mlkem1024PolyChunks : List (List UInt8) :=
([
  [0x53, 0x48, 0x81, 0xec, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0c, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x24, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x80, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x0d, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xbc, 0x7d, 0x9d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0],
  [0x0f, 0x84, 0x5c, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x28, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0x0f, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48],
  [0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0xd8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0b, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x88, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x47, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd9, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48],
  [0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1],
  [0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01],
  [0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0xe9, 0x0e, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xc2, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x8a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00]
] ++
[
  [0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00],
  [0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0xe9, 0x5d, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24],
  [0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd1, 0x03],
  [0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd2, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xc8, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48],
  [0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x98, 0x02, 0x00, 0x00, 0xe9, 0x15, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xa4, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x6a, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03],
  [0x00, 0x00, 0xe9, 0x7d, 0xff, 0xff, 0xff, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x6f, 0x04, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0x37, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x03, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89],
  [0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00],
  [0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89],
  [0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x07, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48],
  [0x89, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8],
  [0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x29],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48],
  [0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48],
  [0x89, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x04],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x04],
  [0x00, 0x00, 0x66, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0xe9, 0xb0, 0xfb, 0xff, 0xff, 0x48, 0x8b],
  [0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xa0, 0x04],
  [0x00, 0x00, 0x5b, 0xc3]
])

/-! ============================================================================
    SECTION 2: Exact Reflective Byte Validation, Stack Bound, DefInit & Non-Vacuity
    ============================================================================ -/

theorem mlkem1024Poly_validate_linked :
    validateStoreWorldLinked mlkem1024PolyProg [] mlkem1024PolyChunks mlkem1024PolyChunks = true := rfl

theorem mlkem1024Poly_static_stack_bound :
    swStaticStackBound mlkem1024PolyProg [] = 1192 := rfl

theorem mlkem1024Poly_entry_pre_sat :
    checkSWEntryPreSat mlkem1024PolyEntryPre = true := rfl

theorem mlkem1024Poly_def_init :
    checkSWProgDefInit mlkem1024PolyProg = true := rfl

theorem mlkem1024Poly_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 1192 init.readable writable ∧
      SWEntryPreSat mlkem1024PolyEntryPre init writable :=
  checkSWEntryPreSat_sound_full mlkem1024PolyEntryPre 1192 (by decide) rfl

/-! ============================================================================
    SECTION 3: Reusable Loop-Invariant, Range-Safety & BitVec / Memory Machinery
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
  | store rc sw base idx val => intro e w; rfl
  | storeBE rc sw base idx val => intro e w; rfl
  | call dst ci ch args =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    cases lt[ci]? with
    | none => rfl
    | some _ => simp only [updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | callSW dst ci ch args =>
    intro e w
    simp only [swSlotNotWritten, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    cases lt[ci]? with
    | none => rfl
    | some _ => simp only [updateSlot, beq_iff_eq, Ne.symm h, ↓reduceIte]
  | ifNz cond t f iht ihf =>
    intro e w
    simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    split
    · exact iht h.1 e w
    · exact ihf h.2 e w
  | forLoop cnt it b ihb =>
    intro e w
    simp only [swSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
    simp only [evalStoreWorldStmt]
    rw [sw_eval_forIter_preserves_unwritten lt it s b (Ne.symm h.1) (ihb h.2)]
    simp only [updateSlot, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
  | pair s1 s2 ih1 ih2 =>
    intro e w
    simp only [swSlotNotWritten, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    rw [ih2 h.2, ih1 h.1]

private def swIsPureArith : StoreWorldStmt → Bool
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
  | .pair a b => swIsPureArith a && swIsPureArith b
  | .ifNz _ _ _ => false
  | .forLoop _ _ _ => false

private theorem swStmtSafe_of_pureArith (readable writable : List MemRange)
    (stmt : StoreWorldStmt) (hp : swIsPureArith stmt = true) :
    ∀ (e : SlotEnv) (w : World), SWStmtSafe [] readable writable stmt e w := by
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
  | pair a b iha ihb =>
    intro e w
    simp only [swIsPureArith, Bool.and_eq_true] at hp
    exact ⟨iha hp.1 e w, ihb hp.2 _ _⟩
  | ifNz _ _ _ _ _ => cases hp
  | forLoop _ _ _ _ => cases hp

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

private theorem spanInRanges_io_u16 {io : BitVec 64} {ranges : List MemRange}
    (hspan : spanInRanges io (BitVec.ofNat 64 1024) ranges) (x : BitVec 64) :
    True ∧ inAnyRangeSpanB (io + (x &&& 511#64)) 2 ranges = true :=
  ⟨trivial, spanInRanges_sub_offset hspan (by decide) (by decide) _ 2 (by decide)
    (by have := bv64_and_mask_toNat_le x 511 (by decide); omega)⟩

private theorem spanInRanges_pbytes_u8 {io : BitVec 64} {ranges : List MemRange}
    (hspan : spanInRanges io (BitVec.ofNat 64 1024) ranges) (x : BitVec 64) :
    True ∧ inAnyRangeSpanB ((io + 512#64) + (x &&& 511#64)) 1 ranges = true :=
  ⟨trivial, spanInRanges_ptrPlus_sub_offset hspan (by decide) (by decide) 512 _ 1 (by decide)
    (by have := bv64_and_mask_toNat_le x 511 (by decide); omega)⟩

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
    SECTION 4: Loop-Invariant Safety Proof (`SWProgSafe mlkem1024PolyProg []`)
               & Flagship 4,644-Byte Hardware Refinement (`mlkem1024Poly_sw_pcc_sound`)
    ============================================================================ -/

private def PolySafetyInv (io : BitVec 64) (e : SlotEnv) : Prop :=
  e 1 = io ∧ e 14 = 128#64 ∧ e 15 = 256#64 ∧ e 20 = 511#64 ∧ e 23 = io + 512#64

private theorem polySafetyInv_preserved (io : BitVec 64) (stmt : StoreWorldStmt)
    (h1 : swSlotNotWritten 1 stmt = true)
    (h14 : swSlotNotWritten 14 stmt = true)
    (h15 : swSlotNotWritten 15 stmt = true)
    (h20 : swSlotNotWritten 20 stmt = true)
    (h23 : swSlotNotWritten 23 stmt = true)
    (e : SlotEnv) (w : World) (hinv : PolySafetyInv io e) :
    PolySafetyInv io (evalStoreWorldStmt [] stmt e w).1 :=
  ⟨by rw [evalSW_preserves_unwritten [] 1 stmt h1]; exact hinv.1,
   by rw [evalSW_preserves_unwritten [] 14 stmt h14]; exact hinv.2.1,
   by rw [evalSW_preserves_unwritten [] 15 stmt h15]; exact hinv.2.2.1,
   by rw [evalSW_preserves_unwritten [] 20 stmt h20]; exact hinv.2.2.2.1,
   by rw [evalSW_preserves_unwritten [] 23 stmt h23]; exact hinv.2.2.2.2⟩

private theorem polySafetyInv_updateSlot (io : BitVec 64) (s : Nat) (v : BitVec 64)
    (h1 : s ≠ 1) (h14 : s ≠ 14) (h15 : s ≠ 15) (h20 : s ≠ 20) (h23 : s ≠ 23)
    (e : SlotEnv) (hinv : PolySafetyInv io e) :
    PolySafetyInv io (updateSlot e s v) := by
  rcases hinv with ⟨e1, e14, e15, e20, e23⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [updateSlot, beq_iff_eq, h1.symm, h14.symm, h15.symm, h20.symm, h23.symm, ↓reduceIte] <;>
    assumption

private theorem polyOp1LoopBody_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyOp1LoopBody e st := by
  rcases hinv with ⟨he1, _, _, he20, _⟩
  unfold polyOp1LoopBody
  simp only [SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, LoadWidth.byteWidth, StoreWidth.byteWidth,
             he1, he20]
  refine ⟨⟨⟨trivial, trivial⟩,
           ⟨spanInRanges_io_u16 hioR _, trivial⟩⟩,
          ⟨⟨trivial, trivial⟩,
           ⟨trivial, ⟨trivial, spanInRanges_io_u16 hioW _⟩⟩⟩⟩

private theorem polyOp2LoopBody_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyOp2LoopBody e st := by
  rcases hinv with ⟨he1, _, _, he20, _⟩
  unfold polyOp2LoopBody
  simp only [SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, LoadWidth.byteWidth, StoreWidth.byteWidth,
             he1, he20]
  refine ⟨⟨trivial, ⟨trivial, spanInRanges_io_u16 hioR _⟩⟩,
          ⟨⟨trivial, trivial⟩, ⟨trivial, spanInRanges_io_u16 hioW _⟩⟩⟩

private theorem spanInRanges_io_u16_le {io : BitVec 64} {ranges : List MemRange}
    (hspan : spanInRanges io (BitVec.ofNat 64 1024) ranges) (off : BitVec 64) (hoff : off.toNat ≤ 511) :
    True ∧ inAnyRangeSpanB (io + off) 2 ranges = true :=
  ⟨trivial, spanInRanges_sub_offset hspan (by decide) (by decide) off 2 (by decide) (by omega)⟩

private theorem spanInRanges_pbytes_u8_le {io : BitVec 64} {ranges : List MemRange}
    (hspan : spanInRanges io (BitVec.ofNat 64 1024) ranges) (off : BitVec 64) (hoff : off.toNat ≤ 511) :
    True ∧ inAnyRangeSpanB ((io + 512#64) + off) 1 ranges = true :=
  ⟨trivial, spanInRanges_ptrPlus_sub_offset hspan (by decide) (by decide) 512 off 1 (by decide) (by omega)⟩

private theorem polyOp3LoopBody_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyOp3LoopBody e st := by
  unfold polyOp3LoopBody
  let sA : StoreWorldStmt :=
    .pair (.pair (.binOp .shl 62 61 6) (.binOp .band 63 62 20))
          (.pair (.binOp .add 64 62 6) (.pair (.binOp .band 65 64 20) (.load .ram .u16 66 1 63)))
  let sB : StoreWorldStmt :=
    .pair (.pair (.load .ram .u16 67 1 65) (.pair (.binOp .band 68 66 19) (.binOp .shr 69 66 10)))
          (.pair (.binOp .band 70 69 18) (.pair (.binOp .band 71 67 18) (.binOp .shl 72 71 8)))
  let sC : StoreWorldStmt :=
    .pair (.pair (.binOp .bor 73 70 72) (.pair (.binOp .shr 74 67 8) (.binOp .band 75 74 19)))
          (.pair (.binOp .mul 76 61 7) (.pair (.binOp .band 77 76 20) (.binOp .add 78 76 5)))
  let sD : StoreWorldStmt :=
    .pair (.pair (.binOp .band 79 78 20) (.pair (.binOp .add 80 76 6) (.binOp .band 81 80 20)))
          (.pair (.store .ram .u8 23 77 68) (.pair (.store .ram .u8 23 79 73) (.store .ram .u8 23 81 75)))
  change SWStmtSafe [] r w (.pair (.pair sA sB) (.pair sC sD)) e st
  apply swStmtSafe_pair
  · apply swStmtSafe_pair
    · rcases hinv with ⟨he1, _, _, he20, _⟩
      simp only [sA, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, LoadWidth.byteWidth, he1, he20]
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, spanInRanges_io_u16 hioR _⟩⟩⟩
    · have h65 : (evalStoreWorldStmt [] sA e st).1 65 = (((e 61 <<< ((e 6).toNat % 64)) + e 6) &&& 511#64) := by
        rcases hinv with ⟨_, _, _, he20, _⟩
        simp only [sA, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                   Nat.reduceEqDiff, ↓reduceIte, he20]
      have h1 : (evalStoreWorldStmt [] sA e st).1 1 = io := by
        rw [evalSW_preserves_unwritten [] 1 sA (by decide)]; exact hinv.1
      generalize hrA : evalStoreWorldStmt [] sA e st = rA at h65 h1
      rcases rA with ⟨eA, stA⟩; dsimp only at h65 h1
      apply swStmtSafe_pair
      · apply swStmtSafe_pair
        · simp only [SWStmtSafe, LoadWidth.byteWidth, h1, h65]
          exact spanInRanges_io_u16 hioR _
        · exact swStmtSafe_of_pureArith r w _ (by decide) _ _
      · exact swStmtSafe_of_pureArith r w _ (by decide) _ _
  · have hinvAB := polySafetyInv_preserved io (.pair sA sB)
      (by decide) (by decide) (by decide) (by decide) (by decide) e st hinv
    generalize hrAB : evalStoreWorldStmt [] (.pair sA sB) e st = rAB at hinvAB
    rcases rAB with ⟨eAB, stAB⟩; dsimp only at hinvAB
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w sC (by decide) eAB stAB)
    have h77 : (evalStoreWorldStmt [] sC eAB stAB).1 77 = ((eAB 61 * eAB 7) &&& 511#64) := by
      rcases hinvAB with ⟨_, _, _, he20, _⟩
      simp only [sC, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, he20]
    have hinvC := polySafetyInv_preserved io sC
      (by decide) (by decide) (by decide) (by decide) (by decide) eAB stAB hinvAB
    generalize hrC : evalStoreWorldStmt [] sC eAB stAB = rC at h77 hinvC
    rcases rC with ⟨eC, stC⟩; dsimp only at h77 hinvC
    rcases hinvC with ⟨_, _, _, he20, he23⟩
    simp only [sD, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte, StoreWidth.byteWidth, he20, he23, h77]
    exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
           ⟨spanInRanges_pbytes_u8 hioW _,
            ⟨spanInRanges_pbytes_u8 hioW _, spanInRanges_pbytes_u8 hioW _⟩⟩⟩

private theorem polyOp4LoopBody_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyOp4LoopBody e st := by
  unfold polyOp4LoopBody
  let sA : StoreWorldStmt :=
    .pair (.pair (.binOp .mul 84 83 7) (.pair (.binOp .band 85 84 20) (.binOp .add 86 84 5)))
          (.pair (.binOp .band 87 86 20) (.pair (.binOp .add 88 84 6) (.binOp .band 89 88 20)))
  let sB : StoreWorldStmt :=
    .pair (.pair (.load .ram .u8 90 23 85) (.pair (.load .ram .u8 91 23 87) (.load .ram .u8 92 23 89)))
          (.pair (.binOp .band 93 91 18) (.pair (.binOp .shl 94 93 10) (.binOp .bor 95 90 94)))
  let sC : StoreWorldStmt :=
    .pair (.pair (.binOp .shr 96 91 8) (.pair (.binOp .shl 97 92 8) (.binOp .bor 98 96 97)))
          (.pair (.binOp .shl 99 83 6) (.pair (.binOp .band 100 99 20) (.binOp .add 101 99 6)))
  let sD : StoreWorldStmt :=
    .pair (.pair (.binOp .band 102 101 20) (.pair (.store .ram .u16 1 100 95) (.store .ram .u16 1 102 98)))
          (.pair (.pair (.binOp .ule 103 21 95) (.binOp .ule 104 21 98))
                 (.pair (.binOp .bor 105 103 104) (.binOp .bor 82 82 105)))
  change SWStmtSafe [] r w (.pair (.pair sA sB) (.pair sC sD)) e st
  apply swStmtSafe_pair
  · apply swStmtSafe_pair (swStmtSafe_of_pureArith r w sA (by decide) e st)
    have h85 : ((evalStoreWorldStmt [] sA e st).1 85).toNat ≤ 511 := by
      rcases hinv with ⟨_, _, _, he20, _⟩
      simp only [sA, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, he20]
      exact bv64_and_mask_toNat_le _ 511 (by decide)
    have h87 : ((evalStoreWorldStmt [] sA e st).1 87).toNat ≤ 511 := by
      rcases hinv with ⟨_, _, _, he20, _⟩
      simp only [sA, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, he20]
      exact bv64_and_mask_toNat_le _ 511 (by decide)
    have h89 : ((evalStoreWorldStmt [] sA e st).1 89).toNat ≤ 511 := by
      rcases hinv with ⟨_, _, _, he20, _⟩
      simp only [sA, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, he20]
      exact bv64_and_mask_toNat_le _ 511 (by decide)
    have h23 : (evalStoreWorldStmt [] sA e st).1 23 = io + 512#64 := by
      rw [evalSW_preserves_unwritten [] 23 sA (by decide)]; exact hinv.2.2.2.2
    generalize hrA : evalStoreWorldStmt [] sA e st = rA at h85 h87 h89 h23
    rcases rA with ⟨eA, stA⟩; dsimp only at h85 h87 h89 h23
    apply swStmtSafe_pair
    · simp only [SWStmtSafe, evalStoreWorldStmt, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, LoadWidth.byteWidth, h23]
      exact ⟨spanInRanges_pbytes_u8_le hioR _ h85,
             ⟨spanInRanges_pbytes_u8_le hioR _ h87, spanInRanges_pbytes_u8_le hioR _ h89⟩⟩
    · exact swStmtSafe_of_pureArith r w _ (by decide) _ _
  · have hinvAB := polySafetyInv_preserved io (.pair sA sB)
      (by decide) (by decide) (by decide) (by decide) (by decide) e st hinv
    generalize hrAB : evalStoreWorldStmt [] (.pair sA sB) e st = rAB at hinvAB
    rcases rAB with ⟨eAB, stAB⟩; dsimp only at hinvAB
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w sC (by decide) eAB stAB)
    have h100 : ((evalStoreWorldStmt [] sC eAB stAB).1 100).toNat ≤ 511 := by
      rcases hinvAB with ⟨_, _, _, he20, _⟩
      simp only [sC, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, he20]
      exact bv64_and_mask_toNat_le _ 511 (by decide)
    have hinvC := polySafetyInv_preserved io sC
      (by decide) (by decide) (by decide) (by decide) (by decide) eAB stAB hinvAB
    generalize hrC : evalStoreWorldStmt [] sC eAB stAB = rC at h100 hinvC
    rcases rC with ⟨eC, stC⟩; dsimp only at h100 hinvC
    rcases hinvC with ⟨he1, _, _, he20, _⟩
    apply swStmtSafe_pair
    · simp only [SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                 Nat.reduceEqDiff, ↓reduceIte, StoreWidth.byteWidth, he1, he20]
      exact ⟨trivial, ⟨spanInRanges_io_u16_le hioW _ h100, spanInRanges_io_u16 hioW _⟩⟩
    · exact swStmtSafe_of_pureArith r w _ (by decide) _ _

private theorem polyOp4ScrubLoopBody_safe {io : BitVec 64} {r w : List MemRange}
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyOp4ScrubLoopBody e st := by
  rcases hinv with ⟨he1, _, _, he20, _⟩
  unfold polyOp4ScrubLoopBody
  simp only [SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, StoreWidth.byteWidth, he1, he20]
  exact ⟨trivial, ⟨trivial, spanInRanges_io_u16 hioW _⟩⟩

private theorem polyOp5LoopBody_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyOp5LoopBody e st := by
  unfold polyOp5LoopBody
  apply swStmtSafe_pair
  · unfold polyOp5LowNibble
    apply swStmtSafe_pair
    · apply swStmtSafe_pair
      · apply swStmtSafe_pair
        · rcases hinv with ⟨_, _, _, he20, he23⟩
          simp only [SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
                     Nat.reduceEqDiff, ↓reduceIte, LoadWidth.byteWidth, he20, he23]
          exact ⟨trivial, spanInRanges_pbytes_u8 hioR _⟩
        · exact swStmtSafe_of_pureArith r w _ (by decide) _ _
      · exact swStmtSafe_of_pureArith r w _ (by decide) _ _
    · exact swStmtSafe_of_pureArith r w _ (by decide) _ _
  · have hinvL := polySafetyInv_preserved io polyOp5LowNibble
      (by decide) (by decide) (by decide) (by decide) (by decide) e st hinv
    generalize hrL : evalStoreWorldStmt [] polyOp5LowNibble e st = rL at hinvL
    rcases rL with ⟨eL, stL⟩; dsimp only at hinvL
    let sH1 : StoreWorldStmt :=
      .pair
        (.pair
          (.pair (.binOp .band 129 128 5) (.binOp .add 130 127 129))
          (.pair (.setConst 131 (0x0000000000000006#64)) (.pair (.setConst 132 (0x0000000000000007#64)) (.binOp .shr 133 111 131))))
        (.pair
          (.pair (.binOp .band 134 133 5) (.binOp .shr 135 111 132))
          (.pair (.binOp .band 136 135 5) (.pair (.binOp .add 137 134 136) (.binOp .add 138 130 21))))
    let sH2 : StoreWorldStmt :=
      .pair
        (.pair (.binOp .sub 139 138 137) (.binOp .ule 140 21 139))
        (.pair (.binOp .mul 141 140 21) (.pair (.binOp .sub 142 139 141) (.binOp .shl 143 109 6)))
    let sH3 : StoreWorldStmt :=
      .pair
        (.pair (.binOp .band 144 143 20) (.binOp .add 145 143 6))
        (.pair (.binOp .band 146 145 20) (.pair (.store .ram .u16 1 144 125) (.store .ram .u16 1 146 142)))
    change SWStmtSafe [] r w (.pair sH1 (.pair sH2 sH3)) eL stL
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w sH1 (by decide) eL stL)
    have hinvH1 := polySafetyInv_preserved io sH1
      (by decide) (by decide) (by decide) (by decide) (by decide) eL stL hinvL
    generalize hrH1 : evalStoreWorldStmt [] sH1 eL stL = rH1 at hinvH1
    rcases rH1 with ⟨eH1, stH1⟩; dsimp only at hinvH1
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w sH2 (by decide) eH1 stH1)
    have hinvH2 := polySafetyInv_preserved io sH2
      (by decide) (by decide) (by decide) (by decide) (by decide) eH1 stH1 hinvH1
    generalize hrH2 : evalStoreWorldStmt [] sH2 eH1 stH1 = rH2 at hinvH2
    rcases rH2 with ⟨eH2, stH2⟩; dsimp only at hinvH2
    rcases hinvH2 with ⟨he1, _, _, he20, _⟩
    simp only [sH3, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte, StoreWidth.byteWidth, he1, he20]
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨spanInRanges_io_u16 hioW _, spanInRanges_io_u16 hioW _⟩⟩⟩

private theorem polyIfOp1_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyIfOp1 e st := by
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp1Check (by decide) e st)
  have hinv1 := polySafetyInv_preserved io polyOp1Check
    (by decide) (by decide) (by decide) (by decide) (by decide) e st hinv
  generalize hr1 : evalStoreWorldStmt [] polyOp1Check e st = r1 at hinv1
  rcases r1 with ⟨e1, st1⟩
  dsimp only at hinv1
  change (if _ then SWStmtSafe [] r w polyOp1ValidBody e1 st1 else True)
  split
  · let s1 : StoreWorldStmt := .pair (.binOp .add 35 3 5) (.binOp .shl 36 5 3)
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w s1 (by decide) e1 st1)
    have hinv2 := polySafetyInv_preserved io s1
      (by decide) (by decide) (by decide) (by decide) (by decide) e1 st1 hinv1
    generalize hr2 : evalStoreWorldStmt [] s1 e1 st1 = r2 at hinv2
    rcases r2 with ⟨e2, st2⟩
    dsimp only at hinv2
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w (.binOp .sub 37 36 5) (by decide) e2 st2)
    have hinv3 := polySafetyInv_preserved io (.binOp .sub 37 36 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) e2 st2 hinv2
    generalize hr3 : evalStoreWorldStmt [] (.binOp .sub 37 36 5) e2 st2 = r3 at hinv3
    rcases r3 with ⟨e3, st3⟩
    dsimp only at hinv3
    apply swStmtSafe_pair
    · apply swStmtSafe_forLoop_of_inv (PolySafetyInv io) 15 38 polyOp1LoopBody r w e3 st3
        (by rw [hinv3.2.2.1]; decide) hinv3
        (fun v e0 h0 => polySafetyInv_updateSlot io 38 v (by decide) (by decide) (by decide) (by decide) (by decide) e0 h0)
        (fun e0 w0 h0 => ⟨polyOp1LoopBody_safe hioR hioW e0 w0 h0,
          polySafetyInv_preserved io polyOp1LoopBody
            (by decide) (by decide) (by decide) (by decide) (by decide) e0 w0 h0⟩)
    · trivial
  · trivial

private theorem polyIfOp2_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyIfOp2 e st := by
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w polyOp2Check (by decide) e st)
  have hinv1 := polySafetyInv_preserved io polyOp2Check
    (by decide) (by decide) (by decide) (by decide) (by decide) e st hinv
  generalize hr1 : evalStoreWorldStmt [] polyOp2Check e st = r1 at hinv1
  rcases r1 with ⟨e1, st1⟩
  dsimp only at hinv1
  change (if _ then SWStmtSafe [] r w polyOp2ValidBody e1 st1 else True)
  split
  · let s1 : StoreWorldStmt := .pair (.binOp .sub 52 3 5) (.binOp .shl 53 5 52)
    apply swStmtSafe_pair (swStmtSafe_of_pureArith r w s1 (by decide) e1 st1)
    have hinv2 := polySafetyInv_preserved io s1
      (by decide) (by decide) (by decide) (by decide) (by decide) e1 st1 hinv1
    generalize hr2 : evalStoreWorldStmt [] s1 e1 st1 = r2 at hinv2
    rcases r2 with ⟨e2, st2⟩
    dsimp only at hinv2
    apply swStmtSafe_pair
    · apply swStmtSafe_forLoop_of_inv (PolySafetyInv io) 15 54 polyOp2LoopBody r w e2 st2
        (by rw [hinv2.2.2.1]; decide) hinv2
        (fun v e0 h0 => polySafetyInv_updateSlot io 54 v (by decide) (by decide) (by decide) (by decide) (by decide) e0 h0)
        (fun e0 w0 h0 => ⟨polyOp2LoopBody_safe hioR hioW e0 w0 h0,
          polySafetyInv_preserved io polyOp2LoopBody
            (by decide) (by decide) (by decide) (by decide) (by decide) e0 w0 h0⟩)
    · trivial
  · trivial

private theorem polyIfOp3_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyIfOp3 e st := by
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair
  · apply swStmtSafe_forLoop_of_inv (PolySafetyInv io) 14 61 polyOp3LoopBody r w e st
      (by rw [hinv.2.1]; decide) hinv
      (fun v e0 h0 => polySafetyInv_updateSlot io 61 v (by decide) (by decide) (by decide) (by decide) (by decide) e0 h0)
      (fun e0 w0 h0 => ⟨polyOp3LoopBody_safe hioR hioW e0 w0 h0,
        polySafetyInv_preserved io polyOp3LoopBody
          (by decide) (by decide) (by decide) (by decide) (by decide) e0 w0 h0⟩)
  · trivial

private theorem polyIfOp4_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyIfOp4 e st := by
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair (swStmtSafe_of_pureArith r w (.setConst 82 0#64) (by decide) e st)
  have hinv1 := polySafetyInv_preserved io (.setConst 82 0#64)
    (by decide) (by decide) (by decide) (by decide) (by decide) e st hinv
  generalize hr1 : evalStoreWorldStmt [] (.setConst 82 0#64) e st = r1 at hinv1
  rcases r1 with ⟨e1, st1⟩
  dsimp only at hinv1
  apply swStmtSafe_pair
  · apply swStmtSafe_forLoop_of_inv (PolySafetyInv io) 14 83 polyOp4LoopBody r w e1 st1
      (by rw [hinv1.2.1]; decide) hinv1
      (fun v e0 h0 => polySafetyInv_updateSlot io 83 v (by decide) (by decide) (by decide) (by decide) (by decide) e0 h0)
      (fun e0 w0 h0 => ⟨polyOp4LoopBody_safe hioR hioW e0 w0 h0,
        polySafetyInv_preserved io polyOp4LoopBody
          (by decide) (by decide) (by decide) (by decide) (by decide) e0 w0 h0⟩)
  · have hinv2 := polySafetyInv_preserved io (.forLoop 14 83 polyOp4LoopBody)
      (by decide) (by decide) (by decide) (by decide) (by decide) e1 st1 hinv1
    generalize hr2 : evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 st1 = r2 at hinv2
    rcases r2 with ⟨e2, st2⟩
    dsimp only at hinv2
    change (if _ then SWStmtSafe [] r w polyOp4ScrubBranch e2 st2 else True)
    split
    · apply swStmtSafe_pair
      · apply swStmtSafe_forLoop_of_inv (PolySafetyInv io) 15 106 polyOp4ScrubLoopBody r w e2 st2
          (by rw [hinv2.2.2.1]; decide) hinv2
          (fun v e0 h0 => polySafetyInv_updateSlot io 106 v (by decide) (by decide) (by decide) (by decide) (by decide) e0 h0)
          (fun e0 w0 h0 => ⟨polyOp4ScrubLoopBody_safe hioW e0 w0 h0,
            polySafetyInv_preserved io polyOp4ScrubLoopBody
              (by decide) (by decide) (by decide) (by decide) (by decide) e0 w0 h0⟩)
      · trivial
    · trivial

private theorem polyIfOp5_safe {io : BitVec 64} {r w : List MemRange}
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : PolySafetyInv io e) :
    SWStmtSafe [] r w polyIfOp5 e st := by
  apply swStmtSafe_ifNz_nop
  apply swStmtSafe_pair
  · apply swStmtSafe_forLoop_of_inv (PolySafetyInv io) 14 109 polyOp5LoopBody r w e st
      (by rw [hinv.2.1]; decide) hinv
      (fun v e0 h0 => polySafetyInv_updateSlot io 109 v (by decide) (by decide) (by decide) (by decide) (by decide) e0 h0)
      (fun e0 w0 h0 => ⟨polyOp5LoopBody_safe hioR hioW e0 w0 h0,
        polySafetyInv_preserved io polyOp5LoopBody
          (by decide) (by decide) (by decide) (by decide) (by decide) e0 w0 h0⟩)
  · trivial

private theorem polyPrefix_safetyInv (ctx io op arg : BitVec 64) (mem : Mem) :
    PolySafetyInv io (evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io op arg) { mem := mem }).1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem (`mlkem1024Poly_prog_safe`)**:
Complete pure-Lean 4.35 safety proof (`SWProgSafe mlkem1024PolyProg []`) for all 6 loops of
`kernels/crypto/mlkem1024_poly.nssa` under `SWEntryPreSat mlkem1024PolyEntryPre`. -/
theorem mlkem1024Poly_prog_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    SWProgSafe mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  refine ⟨mlkem1024Poly_def_init, ?_⟩
  rcases hpre with ⟨_, hw, _, _, _⟩
  have hioPair := hw (1, 1024) (by simp [mlkem1024PolyEntryPre])
  simp only [argAt4] at hioPair
  have hioR : spanInRanges init.rsi (BitVec.ofNat 64 1024) init.readable := hioPair.2.1
  have hioW : spanInRanges init.rsi (BitVec.ofNat 64 1024) writable := hioPair.2.2
  change SWStmtSafe [] init.readable writable (.pair polyPrefix polyMainOps)
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  apply swStmtSafe_pair (swStmtSafe_of_pureArith init.readable writable polyPrefix (by decide) _ _)
  have hinv := polyPrefix_safetyInv init.rdi init.rsi init.rdx init.rcx init.mem0
  generalize hr0 : evalStoreWorldStmt [] polyPrefix (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } = r0 at hinv
  rcases r0 with ⟨e0, st0⟩
  dsimp only at hinv
  unfold polyMainOps
  apply swStmtSafe_pair
  · apply swStmtSafe_pair (polyIfOp1_safe hioR hioW e0 st0 hinv)
    have hinv1 := polySafetyInv_preserved init.rsi polyIfOp1
      (by decide) (by decide) (by decide) (by decide) (by decide) e0 st0 hinv
    generalize hr1 : evalStoreWorldStmt [] polyIfOp1 e0 st0 = r1 at hinv1
    rcases r1 with ⟨e1, st1⟩
    dsimp only at hinv1
    apply swStmtSafe_pair (polyIfOp2_safe hioR hioW e1 st1 hinv1)
    have hinv2 := polySafetyInv_preserved init.rsi polyIfOp2
      (by decide) (by decide) (by decide) (by decide) (by decide) e1 st1 hinv1
    exact polyIfOp3_safe hioR hioW _ _ hinv2
  · have hinv123 := polySafetyInv_preserved init.rsi (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3))
      (by decide) (by decide) (by decide) (by decide) (by decide) e0 st0 hinv
    generalize hr123 : evalStoreWorldStmt [] (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3)) e0 st0 = r123 at hinv123
    rcases r123 with ⟨e123, st123⟩
    dsimp only at hinv123
    apply swStmtSafe_pair (polyIfOp4_safe hioR hioW e123 st123 hinv123)
    have hinv4 := polySafetyInv_preserved init.rsi polyIfOp4
      (by decide) (by decide) (by decide) (by decide) (by decide) e123 st123 hinv123
    exact polyIfOp5_safe hioR hioW _ _ hinv4

/-- **Flagship Hardware Theorem (`mlkem1024Poly_sw_pcc_sound`)**:
ZERO-GAP End-to-End Hardware Machine-Code Certification for CNSA 2.0 NIST FIPS 203
ML-KEM-1024 Polynomial Codec & Sampling (`kernels/crypto/mlkem1024_poly.nssa`, exact 4,644-byte
`noble-lower compile-store-world` x86-64 binary, 1,192 B static stack, 0 callees) under
arbitrary `stackMem0` and universal `havoc`. -/
theorem mlkem1024Poly_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    let spec := evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1192 := by
  have hstack' : swStaticStackBound mlkem1024PolyProg [] ≤ stackLimit := by
    rw [mlkem1024Poly_static_stack_bound]; exact hstack
  have hsafe := mlkem1024Poly_prog_safe init writable hpre
  have hres := validateStoreWorldLinked_sound mlkem1024PolyProg []
    mlkem1024PolyChunks mlkem1024PolyChunks
    mlkem1024Poly_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [mlkem1024Poly_static_stack_bound] at hres
  exact hres

/-! ============================================================================
    SECTION 5: Pure FIPS 203 Algebraic Specifications & BitVec / Memory Lemmas
    ============================================================================ -/

/-- Exact division-free reciprocal quotient equivalence for FIPS 203 `Compress_d`:
`((x * 2^(d+1) + 3329) * 10321340) / 2^36 = (x * 2^(d+1) + 3329) / 6658`
for ALL `0 ≤ x < 3329` and `d ∈ {1, 5, 11}`. -/
theorem compress_reciprocal_quot_eq (d x : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (hx : x < q) :
    ((x * 2 ^ (d + 1) + 3329) * 10321340) / 2 ^ 36 = (x * 2 ^ (d + 1) + 3329) / 6658 := by
  unfold q at hx
  rcases hd with rfl | rfl | rfl <;> omega

/-- Exact FIPS 203 message bit recovery: `Compress_1(Decompress_1(b)) = b` for all `b ∈ {0, 1}`. -/
theorem compress1_decompress1_eq (b : Nat) (hb : b < 2) :
    compressExact 1 (decompress 1 b) = b := by
  match b with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

/-- FIPS 203 Algorithm 8 `SamplePolyCBD_2` (`η = 2`) single-nibble coefficient in `Z_3329`. -/
def cbd2Coeff (nibble : Nat) : Nat :=
  let x := (nibble % 2) + ((nibble / 2) % 2)
  let y := ((nibble / 4) % 2) + ((nibble / 8) % 2)
  let s := x + q - y
  if s ≥ q then s - q else s

/-- Every `SamplePolyCBD_2` coefficient lies strictly in `{0, 1, 2, 3327, 3328} ⊂ [0, 3329)`. -/
theorem cbd2Coeff_mem_support (nibble : Nat) :
    cbd2Coeff nibble ∈ ([0, 1, 2, 3327, 3328] : List Nat) := by
  unfold cbd2Coeff q
  dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split <;> omega

theorem cbd2Coeff_lt_q (nibble : Nat) : cbd2Coeff nibble < q := by
  unfold cbd2Coeff q
  dsimp only
  split <;> omega

private theorem bv64_add_ofNat_ne (base : BitVec 64) {i j : Nat}
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hnat
  omega

private theorem bv64_add_ofNat_assoc (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem testBit_two_pow_sub_one (k i : Nat) :
    Nat.testBit (2 ^ k - 1) i = decide (i < k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, decide_true]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]; omega
      simp [hodd]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        rw [Nat.pow_succ]; omega
      rw [hdiv, ih i]
      simp

private theorem bv64_and_pow2_sub_one (a : BitVec 64) (k : Nat) (_hk : k < 64) :
    a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a.toNat % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
             Nat.testBit_mod_two_pow, testBit_two_pow_sub_one]
  rw [Bool.and_comm]
  rfl

private theorem bv64_and_511_of_lt (n : Nat) (hn : n < 512) :
    BitVec.ofNat 64 n &&& (0x00000000000001ff#64) = BitVec.ofNat 64 n := by
  have h := bv64_and_pow2_sub_one (BitVec.ofNat 64 n) 9 (by decide)
  change BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ 9 - 1) = BitVec.ofNat 64 n
  rw [h]
  have hn' : (BitVec.ofNat 64 n).toNat = n := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hn', Nat.mod_eq_of_lt hn]

private theorem bv64_shl_ofNat (n k : Nat) (hfit : n * 2 ^ k < 2 ^ 64) (_hk : k < 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n hpos) hfit)
  rw [hn, Nat.mod_eq_of_lt hfit]

private theorem bv64_shr_ofNat (n k : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n (2 ^ k)) hn)).symm

private theorem bv64_or_shl_eq_add (a b k : Nat)
    (ha : a < 2 ^ k) (_hb : b * 2 ^ k < 2 ^ 64) (_hk : k < 64) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
             hi, decide_true, Bool.true_and]
  by_cases hik : i < k
  · simp only [hik, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    have hmod2 : Nat.testBit (a + b * 2 ^ k) i = Nat.testBit ((a + b * 2 ^ k) % 2 ^ k) i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
    rw [hmod2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · have hge : k ≤ i := by omega
    have ha0 : Nat.testBit a i = false := by
      have hdiv0 : a / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
    have hsh : Nat.testBit (a + b * 2 ^ k) i = Nat.testBit ((a + b * 2 ^ k) / 2 ^ k) (i - k) := by
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, hpow]
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hlt64 : i - k < 64 := by omega
    rw [ha0, hsh, hdiv]
    simp [hik, hlt64]

private theorem bv64_add_ofNat_lt {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private theorem bv64_mul_ofNat_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a * b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

private theorem bv64_sub_ofNat_lt {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem bv64_extract16_ofNat (n : Nat) :
    BitVec.extractLsb' 0 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.extractLsb'
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 16 ∣ 2 ^ 64)

private theorem bv64_extract8_ofNat (n : Nat) :
    BitVec.extractLsb' 0 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.extractLsb'
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 8 ∣ 2 ^ 64)

private theorem bv64_idx_shl1_and511 (i : Nat) (hi : i < 256) :
    (BitVec.ofNat 64 i <<< ((1#64 : BitVec 64).toNat % 64)) &&& 511#64 =
      BitVec.ofNat 64 (2 * i) := by
  have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
  rw [h1, bv64_shl_ofNat i 1 (by omega) (by decide)]
  rw [show i * 2 ^ 1 = 2 * i by omega, bv64_and_511_of_lt (2 * i) (by omega)]

private theorem bv64_idx_shl2_and511 (p : Nat) (hp : p < 128) :
    (BitVec.ofNat 64 p <<< ((2#64 : BitVec 64).toNat % 64)) &&& 511#64 =
      BitVec.ofNat 64 (4 * p) := by
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  rw [h2, bv64_shl_ofNat p 2 (by omega) (by decide)]
  rw [show p * 2 ^ 2 = 4 * p by omega, bv64_and_511_of_lt (4 * p) (by omega)]

private theorem bv64_idx_shl2_add2_and511 (p : Nat) (hp : p < 128) :
    ((BitVec.ofNat 64 p <<< ((2#64 : BitVec 64).toNat % 64)) + 2#64) &&& 511#64 =
      BitVec.ofNat 64 (4 * p + 2) := by
  have h2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
  rw [h2, bv64_shl_ofNat p 2 (by omega) (by decide),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      bv64_add_ofNat_lt (by omega),
      show p * 2 ^ 2 + 2 = 4 * p + 2 by omega,
      bv64_and_511_of_lt (4 * p + 2) (by omega)]

private theorem bv64_idx_mul3_and511 (p : Nat) (hp : p < 128) :
    (BitVec.ofNat 64 p * 3#64) &&& 511#64 = BitVec.ofNat 64 (3 * p) := by
  rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
      bv64_mul_ofNat_lt (by omega) (by decide) (by omega),
      show p * 3 = 3 * p by omega,
      bv64_and_511_of_lt (3 * p) (by omega)]

private theorem bv64_idx_mul3_add1_and511 (p : Nat) (hp : p < 128) :
    ((BitVec.ofNat 64 p * 3#64) + 1#64) &&& 511#64 = BitVec.ofNat 64 (3 * p + 1) := by
  rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
      bv64_mul_ofNat_lt (by omega) (by decide) (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      bv64_add_ofNat_lt (by omega),
      show p * 3 + 1 = 3 * p + 1 by omega,
      bv64_and_511_of_lt (3 * p + 1) (by omega)]

private theorem bv64_idx_mul3_add2_and511 (p : Nat) (hp : p < 128) :
    ((BitVec.ofNat 64 p * 3#64) + 2#64) &&& 511#64 = BitVec.ofNat 64 (3 * p + 2) := by
  rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
      bv64_mul_ofNat_lt (by omega) (by decide) (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      bv64_add_ofNat_lt (by omega),
      show p * 3 + 2 = 3 * p + 2 by omega,
      bv64_and_511_of_lt (3 * p + 2) (by omega)]

private theorem zeroExtend64_bv16 (v : BitVec 16) :
    BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 16 := v.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]

private theorem zeroExtend64_bv8 (v : BitVec 8) :
    BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 8 := v.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]

private theorem writeU8Bv_eq (m : Mem) (addr : BitVec 64) (v : BitVec 8) :
    writeU8Bv m addr v addr = UInt8.ofBitVec v := by
  simp [writeU8Bv, writeU8]

private theorem writeU8Bv_ne (m : Mem) (addr a : BitVec 64) (v : BitVec 8) (hne : a ≠ addr) :
    writeU8Bv m addr v a = m a := by
  simp [writeU8Bv, writeU8, beq_false_of_ne hne]

private theorem writeU16_at0 (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    writeU16 m addr v addr = UInt8.ofBitVec (BitVec.extractLsb' 0 8 v) := by
  have hne : addr ≠ addr + 1#64 := by
    intro h; have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  simp [writeU16, writeU8Bv, writeU8, beq_false_of_ne hne]

private theorem writeU16_at1 (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    writeU16 m addr v (addr + 1#64) = UInt8.ofBitVec (BitVec.extractLsb' 8 8 v) := by
  simp [writeU16, writeU8Bv, writeU8]

private theorem writeU16_ne (m : Mem) (addr a : BitVec 64) (v : BitVec 16)
    (h0 : a ≠ addr) (h1 : a ≠ addr + 1#64) :
    writeU16 m addr v a = m a := by
  simp [writeU16, writeU8Bv, writeU8, beq_false_of_ne h0, beq_false_of_ne h1]

private theorem readU16_writeU16_eq (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    readU16 (writeU16 m addr v) addr = v := by
  unfold readU16
  rw [writeU16_at0, writeU16_at1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · simp [hi, h8]
  · have hsub : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hi, h8, hsub, hadd]

private theorem readU16_writeU16_ne (m : Mem) (addr a : BitVec 64) (v : BitVec 16)
    (h00 : a ≠ addr) (h01 : a ≠ addr + 1#64)
    (h10 : a + 1#64 ≠ addr) (h11 : a + 1#64 ≠ addr + 1#64) :
    readU16 (writeU16 m addr v) a = readU16 m a := by
  unfold readU16
  rw [writeU16_ne m addr a v h00 h01, writeU16_ne m addr (a + 1#64) v h10 h11]

private theorem readU16_congr {m1 m2 : Mem} {addr : BitVec 64}
    (h0 : m1 addr = m2 addr) (h1 : m1 (addr + 1#64) = m2 (addr + 1#64)) :
    readU16 m1 addr = readU16 m2 addr := by
  unfold readU16; rw [h0, h1]

private theorem readU16_writeU16_pair_at_same (m : Mem) (io : BitVec 64) (p : Nat) (hp : p < 128)
    (v0 v1 : BitVec 16) :
    let m' := writeU16 (writeU16 m (io + BitVec.ofNat 64 (4 * p)) v0) (io + BitVec.ofNat 64 (4 * p + 2)) v1
    readU16 m' (io + BitVec.ofNat 64 (4 * p)) = v0 ∧
    readU16 m' (io + BitVec.ofNat 64 (4 * p + 2)) = v1 := by
  dsimp only
  refine ⟨?_, readU16_writeU16_eq _ _ _⟩
  rw [readU16_writeU16_ne _ (io + BitVec.ofNat 64 (4 * p + 2)) (io + BitVec.ofNat 64 (4 * p)) v1
        (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
        (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
        (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
        (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
      readU16_writeU16_eq]

private theorem readU16_writeU16_pair_at_other (m : Mem) (io : BitVec 64) (p b : Nat)
    (hp : p < 128) (hb : b < 128) (hne : p ≠ b) (v0 v1 : BitVec 16) :
    let m' := writeU16 (writeU16 m (io + BitVec.ofNat 64 (4 * b)) v0) (io + BitVec.ofNat 64 (4 * b + 2)) v1
    readU16 m' (io + BitVec.ofNat 64 (4 * p)) = readU16 m (io + BitVec.ofNat 64 (4 * p)) ∧
    readU16 m' (io + BitVec.ofNat 64 (4 * p + 2)) = readU16 m (io + BitVec.ofNat 64 (4 * p + 2)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [readU16_writeU16_ne _ (io + BitVec.ofNat 64 (4 * b + 2)) (io + BitVec.ofNat 64 (4 * p)) v1
          (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
        readU16_writeU16_ne _ (io + BitVec.ofNat 64 (4 * b)) (io + BitVec.ofNat 64 (4 * p)) v0
          (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
  · rw [readU16_writeU16_ne _ (io + BitVec.ofNat 64 (4 * b + 2)) (io + BitVec.ofNat 64 (4 * p + 2)) v1
          (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
        readU16_writeU16_ne _ (io + BitVec.ofNat 64 (4 * b)) (io + BitVec.ofNat 64 (4 * p + 2)) v0
          (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
          (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]

private theorem bv64_or_flag_01 (x : BitVec 64) (b : Bool) (hx : x = 0#64 ∨ x = 1#64) :
    (x ||| (if b then 1#64 else 0#64)) = 0#64 ∨ (x ||| (if b then 1#64 else 0#64)) = 1#64 := by
  rcases hx with rfl | rfl <;> cases b <;> decide

private theorem bv64_or_flag_eq_zero (x : BitVec 64) (b : Bool) (hx : x = 0#64 ∨ x = 1#64) :
    (x ||| (if b then 1#64 else 0#64)) = 0#64 ↔ x = 0#64 ∧ b = false := by
  rcases hx with rfl | rfl <;> cases b <;> decide

private theorem evalSW_pair (lt : List LinkEntry) (s1 s2 : StoreWorldStmt) (env : SlotEnv) (w : World)
    {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem polyPrefix_mem_unchanged (ctx io op arg : BitVec 64) (mem : Mem) :
    (evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io op arg) { mem := mem }).2 = { mem := mem } := by
  unfold polyPrefix polyPrefix1 polyPrefix2 polyPrefix3
  simp [evalStoreWorldStmt]

private structure PolyPrefixEnv (io op arg : BitVec 64) (e : SlotEnv) : Prop where
  s1  : e 1 = io
  s2  : e 2 = op
  s3  : e 3 = arg
  s4  : e 4 = 0#64
  s5  : e 5 = 1#64
  s6  : e 6 = 2#64
  s7  : e 7 = 3#64
  s8  : e 8 = 4#64
  s9  : e 9 = 5#64
  s10 : e 10 = 8#64
  s11 : e 11 = 11#64
  s12 : e 12 = 12#64
  s13 : e 13 = 36#64
  s14 : e 14 = 128#64
  s15 : e 15 = 256#64
  s16 : e 16 = 384#64
  s17 : e 17 = 512#64
  s18 : e 18 = 15#64
  s19 : e 19 = 255#64
  s20 : e 20 = 511#64
  s21 : e 21 = 3329#64
  s22 : e 22 = 10321340#64
  s23 : e 23 = io + 512#64
  s25 : e 25 = (if op == 1#64 then 1#64 else 0#64)
  s26 : e 26 = (if op == 2#64 then 1#64 else 0#64)
  s27 : e 27 = (if op == 3#64 then 1#64 else 0#64)
  s28 : e 28 = (if op == 4#64 then 1#64 else 0#64)
  s29 : e 29 = (if op == 5#64 then 1#64 else 0#64)

private theorem polyPrefix_env_sat (ctx io op arg : BitVec 64) (mem : Mem) :
    let r := evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io op arg) { mem := mem }
    PolyPrefixEnv io op arg r.1 ∧ r.1 24 = 0xffffffffffffffd4#64 ∧ r.2 = { mem := mem } :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem polyPrefixEnv_preserved (io op arg : BitVec 64) (stmt : StoreWorldStmt)
    (h1 : swSlotNotWritten 1 stmt = true) (h2 : swSlotNotWritten 2 stmt = true)
    (h3 : swSlotNotWritten 3 stmt = true) (h4 : swSlotNotWritten 4 stmt = true)
    (h5 : swSlotNotWritten 5 stmt = true) (h6 : swSlotNotWritten 6 stmt = true)
    (h7 : swSlotNotWritten 7 stmt = true) (h8 : swSlotNotWritten 8 stmt = true)
    (h9 : swSlotNotWritten 9 stmt = true) (h10 : swSlotNotWritten 10 stmt = true)
    (h11 : swSlotNotWritten 11 stmt = true) (h12 : swSlotNotWritten 12 stmt = true)
    (h13 : swSlotNotWritten 13 stmt = true) (h14 : swSlotNotWritten 14 stmt = true)
    (h15 : swSlotNotWritten 15 stmt = true) (h16 : swSlotNotWritten 16 stmt = true)
    (h17 : swSlotNotWritten 17 stmt = true) (h18 : swSlotNotWritten 18 stmt = true)
    (h19 : swSlotNotWritten 19 stmt = true) (h20 : swSlotNotWritten 20 stmt = true)
    (h21 : swSlotNotWritten 21 stmt = true) (h22 : swSlotNotWritten 22 stmt = true)
    (h23 : swSlotNotWritten 23 stmt = true) (h25 : swSlotNotWritten 25 stmt = true)
    (h26 : swSlotNotWritten 26 stmt = true) (h27 : swSlotNotWritten 27 stmt = true)
    (h28 : swSlotNotWritten 28 stmt = true) (h29 : swSlotNotWritten 29 stmt = true)
    (e : SlotEnv) (w : World) (hinv : PolyPrefixEnv io op arg e) :
    PolyPrefixEnv io op arg (evalStoreWorldStmt [] stmt e w).1 :=
  ⟨by rw [evalSW_preserves_unwritten [] 1 stmt h1]; exact hinv.s1,
   by rw [evalSW_preserves_unwritten [] 2 stmt h2]; exact hinv.s2,
   by rw [evalSW_preserves_unwritten [] 3 stmt h3]; exact hinv.s3,
   by rw [evalSW_preserves_unwritten [] 4 stmt h4]; exact hinv.s4,
   by rw [evalSW_preserves_unwritten [] 5 stmt h5]; exact hinv.s5,
   by rw [evalSW_preserves_unwritten [] 6 stmt h6]; exact hinv.s6,
   by rw [evalSW_preserves_unwritten [] 7 stmt h7]; exact hinv.s7,
   by rw [evalSW_preserves_unwritten [] 8 stmt h8]; exact hinv.s8,
   by rw [evalSW_preserves_unwritten [] 9 stmt h9]; exact hinv.s9,
   by rw [evalSW_preserves_unwritten [] 10 stmt h10]; exact hinv.s10,
   by rw [evalSW_preserves_unwritten [] 11 stmt h11]; exact hinv.s11,
   by rw [evalSW_preserves_unwritten [] 12 stmt h12]; exact hinv.s12,
   by rw [evalSW_preserves_unwritten [] 13 stmt h13]; exact hinv.s13,
   by rw [evalSW_preserves_unwritten [] 14 stmt h14]; exact hinv.s14,
   by rw [evalSW_preserves_unwritten [] 15 stmt h15]; exact hinv.s15,
   by rw [evalSW_preserves_unwritten [] 16 stmt h16]; exact hinv.s16,
   by rw [evalSW_preserves_unwritten [] 17 stmt h17]; exact hinv.s17,
   by rw [evalSW_preserves_unwritten [] 18 stmt h18]; exact hinv.s18,
   by rw [evalSW_preserves_unwritten [] 19 stmt h19]; exact hinv.s19,
   by rw [evalSW_preserves_unwritten [] 20 stmt h20]; exact hinv.s20,
   by rw [evalSW_preserves_unwritten [] 21 stmt h21]; exact hinv.s21,
   by rw [evalSW_preserves_unwritten [] 22 stmt h22]; exact hinv.s22,
   by rw [evalSW_preserves_unwritten [] 23 stmt h23]; exact hinv.s23,
   by rw [evalSW_preserves_unwritten [] 25 stmt h25]; exact hinv.s25,
   by rw [evalSW_preserves_unwritten [] 26 stmt h26]; exact hinv.s26,
   by rw [evalSW_preserves_unwritten [] 27 stmt h27]; exact hinv.s27,
   by rw [evalSW_preserves_unwritten [] 28 stmt h28]; exact hinv.s28,
   by rw [evalSW_preserves_unwritten [] 29 stmt h29]; exact hinv.s29⟩

private theorem eval_ifNz_false (cond : Nat) (t : StoreWorldStmt) (e : SlotEnv) (w : World)
    (h0 : e cond = 0#64) :
    evalStoreWorldStmt [] (.ifNz cond t .nop) e w = (e, w) := by
  simp [evalStoreWorldStmt, h0]

private theorem eval_ifNz_true (cond : Nat) (t : StoreWorldStmt) (e : SlotEnv) (w : World)
    (h1 : e cond = 1#64) :
    evalStoreWorldStmt [] (.ifNz cond t .nop) e w = evalStoreWorldStmt [] t e w := by
  simp [evalStoreWorldStmt, h1]

/-! ============================================================================
    SECTION 6: Universal Unknown Op Fail-Closed (`op ∉ {1..5}` → `-44`, Zero Mutation)
    ============================================================================ -/

private theorem mlkem1024Poly_eval_unknown_op
    (ctx io op arg : BitVec 64) (mem : Mem)
    (h1 : op ≠ 1#64) (h2 : op ≠ 2#64) (h3 : op ≠ 3#64) (h4 : op ≠ 4#64) (h5 : op ≠ 5#64) :
    evalStoreWorldProg mlkem1024PolyProg [] ctx io op arg mem = (0xffffffffffffffd4#64, mem) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io op arg mem
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io op arg) { mem := mem } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, hrc, hw0⟩
  dsimp only at hinv hrc hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; simp [beq_false_of_ne h1]
  have he26 : e0 26 = 0#64 := by rw [hinv.s26]; simp [beq_false_of_ne h2]
  have he27 : e0 27 = 0#64 := by rw [hinv.s27]; simp [beq_false_of_ne h3]
  have he28 : e0 28 = 0#64 := by rw [hinv.s28]; simp [beq_false_of_ne h4]
  have he29 : e0 29 = 0#64 := by rw [hinv.s29]; simp [beq_false_of_ne h5]
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem } = (e0, { mem := mem }) := by
    unfold polyMainOps polyIfOp1 polyIfOp2 polyIfOp3 polyIfOp4 polyIfOp5
    simp [evalStoreWorldStmt, he25, he26, he27, he28, he29]
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io op arg) { mem := mem } hr hmain
  rw [hfull]
  simp [hrc]

/-- **Theorem (`mlkem1024Poly_x86_bytes_unknown_op_fail_closed`)**:
Directly on the verbatim 4,644-byte x86-64 binary, ANY unknown `op ∉ {1, 2, 3, 4, 5}`
deterministically returns `-44#64` (`0xffffffffffffffd4#64`) with ZERO memory mutation! -/
theorem mlkem1024Poly_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (h1 : init.rdx ≠ 1#64) (h2 : init.rdx ≠ 2#64) (h3 : init.rdx ≠ 3#64)
    (h4 : init.rdx ≠ 4#64) (h5 : init.rdx ≠ 5#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffd4#64 ∧
        post.mem = init.mem0 ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hev := mlkem1024Poly_eval_unknown_op init.rdi init.rsi init.rdx init.rcx init.mem0 h1 h2 h3 h4 h5
  rw [hev] at hrax hmem
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, funext hmem, hstk⟩

/-! ============================================================================
    SECTION 7: Op 1 — FIPS 203 `Compress_d` (`d ∈ {1, 5, 11}`) + Invalid `d` → `-1`
    ============================================================================ -/

private theorem polyOp1_step_eq (io : BitVec 64) (d : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (i : Nat) (hi : i < 256) (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he5 : e 5 = 1#64) (he13 : e 13 = 36#64)
    (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64) (he22 : e 22 = 10321340#64)
    (he35 : e 35 = BitVec.ofNat 64 (d + 1))
    (he37 : e 37 = BitVec.ofNat 64 (2 ^ d - 1))
    (he38 : e 38 = BitVec.ofNat 64 i)
    (hx : (readU16 m (io + BitVec.ofNat 64 (2 * i))).toNat < q) :
    (evalStoreWorldStmt [] polyOp1LoopBody e { mem := m }).2.mem =
      writeU16 m (io + BitVec.ofNat 64 (2 * i))
        (BitVec.ofNat 16 (compressExact d (readU16 m (io + BitVec.ofNat 64 (2 * i))).toNat)) := by
  unfold polyOp1LoopBody
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte,
             readLoadWidth, writeStoreWidth, he1, he5, he13, he20, he21, he22, he35, he37, he38]
  have hbo : (BitVec.ofNat 64 i <<< ((1#64 : BitVec 64).toNat % 64)) &&& 511#64 =
      BitVec.ofNat 64 (2 * i) := by
    have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
    rw [h1, bv64_shl_ofNat i 1 (by omega) (by decide)]
    have h2 : i * 2 ^ 1 = 2 * i := by omega
    rw [h2, bv64_and_511_of_lt (2 * i) (by omega)]
  rw [hbo]
  let x16 := readU16 m (io + BitVec.ofNat 64 (2 * i))
  rw [zeroExtend64_bv16 x16]
  have hd_lt : d + 1 < 64 := by rcases hd with rfl | rfl | rfl <;> decide
  have hsh_mod : (BitVec.ofNat 64 (d + 1)).toNat % 64 = d + 1 := by
    rcases hd with rfl | rfl | rfl <;> decide
  have hxs_fit : x16.toNat * 2 ^ (d + 1) < 2 ^ 64 := by
    unfold q at hx; rcases hd with rfl | rfl | rfl <;> omega
  rw [hsh_mod, bv64_shl_ofNat x16.toNat (d + 1) hxs_fit hd_lt]
  have hadd_lt : x16.toNat * 2 ^ (d + 1) + 3329 < 2 ^ 64 := by
    unfold q at hx; rcases hd with rfl | rfl | rfl <;> omega
  have hprod_lt : (x16.toNat * 2 ^ (d + 1) + 3329) * 10321340 < 2 ^ 64 := by
    unfold q at hx; rcases hd with rfl | rfl | rfl <;> omega
  rw [show (3329#64 : BitVec 64) = BitVec.ofNat 64 3329 from rfl,
      bv64_add_ofNat_lt hadd_lt,
      show (10321340#64 : BitVec 64) = BitVec.ofNat 64 10321340 from rfl,
      bv64_mul_ofNat_lt hadd_lt (by decide) hprod_lt]
  have h36 : (36#64 : BitVec 64).toNat % 64 = 36 := rfl
  rw [h36, bv64_shr_ofNat _ 36 hprod_lt]
  have hd_lt64 : d < 64 := by rcases hd with rfl | rfl | rfl <;> decide
  rw [bv64_and_pow2_sub_one _ d hd_lt64]
  have hquot_lt : ((x16.toNat * 2 ^ (d + 1) + 3329) * 10321340) / 2 ^ 36 < 2 ^ 64 := by
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hprod_lt
  have htoNat : (BitVec.ofNat 64 (((x16.toNat * 2 ^ (d + 1) + 3329) * 10321340) / 2 ^ 36)).toNat =
      ((x16.toNat * 2 ^ (d + 1) + 3329) * 10321340) / 2 ^ 36 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hquot_lt
  rw [htoNat, bv64_extract16_ofNat]
  have hfast : (((x16.toNat * 2 ^ (d + 1) + 3329) * 10321340) / 2 ^ 36) % 2 ^ d =
      compressExact d x16.toNat := by
    change compressFast d x16.toNat = compressExact d x16.toNat
    exact compress_fast_eq_exact d x16.toNat hd hx
  rw [hfast]

private theorem polyOp1_loop_inv (io : BitVec 64) (d : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (mem0 : Mem) (hcan : ∀ j < 256, (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat < q) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      base + k = 256 →
      e 1 = io → e 5 = 1#64 → e 13 = 36#64 → e 20 = 511#64 →
      e 21 = 3329#64 → e 22 = 10321340#64 →
      e 35 = BitVec.ofNat 64 (d + 1) → e 37 = BitVec.ofNat 64 (2 ^ d - 1) →
      e 38 = BitVec.ofNat 64 base →
      (∀ j < base, readU16 m (io + BitVec.ofNat 64 (2 * j)) =
        BitVec.ofNat 16 (compressExact d (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat)) →
      (∀ addr, (∀ off < 2 * base, addr ≠ io + BitVec.ofNat 64 off) → m addr = mem0 addr) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp1LoopBody e0 w0
        (updateSlot e1 38 (i + 1#64), w1)) base k e { mem := m }
      (∀ j < 256, readU16 res.2.mem (io + BitVec.ofNat 64 (2 * j)) =
        BitVec.ofNat 16 (compressExact d (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat)) ∧
      (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2.mem addr = mem0 addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e m hbk _ _ _ _ _ _ _ _ _ hdone hout
    have hb : base = 256 := by omega
    subst hb
    exact ⟨hdone, hout⟩
  | succ k ih =>
    intro e m hbk he1 he5 he13 he20 he21 he22 he35 he37 he38 hdone hout
    simp only [evalSWForIter]
    have hm_at : readU16 m (io + BitVec.ofNat 64 (2 * base)) =
        readU16 mem0 (io + BitVec.ofNat 64 (2 * base)) := by
      apply readU16_congr
      · exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
      · rw [bv64_add_ofNat_assoc]
        exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
    have hstep := polyOp1_step_eq io d hd base (by omega) e m
      he1 he5 he13 he20 he21 he22 he35 he37 he38 (by rw [hm_at]; exact hcan base (by omega))
    rw [hm_at] at hstep
    have hpres_all : ∀ s, swSlotNotWritten s polyOp1LoopBody = true → (evalStoreWorldStmt [] polyOp1LoopBody e { mem := m }).1 s = e s :=
      fun s hs => evalSW_preserves_unwritten [] s polyOp1LoopBody hs e { mem := m }
    generalize hrbody : evalStoreWorldStmt [] polyOp1LoopBody e { mem := m } = rbody at hstep hpres_all ⊢
    rcases rbody with ⟨ebody, ⟨m1⟩⟩
    dsimp only at hstep hpres_all ⊢
    let e1 := updateSlot ebody 38 (BitVec.ofNat 64 base + 1#64)
    have he1_1 : e1 1 = io := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 1 (by decide)]; exact he1
    have he1_5 : e1 5 = 1#64 := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 5 (by decide)]; exact he5
    have he1_13 : e1 13 = 36#64 := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 13 (by decide)]; exact he13
    have he1_20 : e1 20 = 511#64 := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 20 (by decide)]; exact he20
    have he1_21 : e1 21 = 3329#64 := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 21 (by decide)]; exact he21
    have he1_22 : e1 22 = 10321340#64 := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 22 (by decide)]; exact he22
    have he1_35 : e1 35 = BitVec.ofNat 64 (d + 1) := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 35 (by decide)]; exact he35
    have he1_37 : e1 37 = BitVec.ofNat 64 (2 ^ d - 1) := by
      simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpres_all 37 (by decide)]; exact he37
    have he1_38 : e1 38 = BitVec.ofNat 64 (base + 1) := by
      simp only [e1, updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hdone1 : ∀ j < base + 1, readU16 m1 (io + BitVec.ofNat 64 (2 * j)) =
        BitVec.ofNat 16 (compressExact d (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat) := by
      intro j hj
      rw [hstep]
      by_cases hjb : j = base
      · subst hjb; exact readU16_writeU16_eq m _ _
      · rw [readU16_writeU16_ne m (io + BitVec.ofNat 64 (2 * base)) (io + BitVec.ofNat 64 (2 * j)) _
              (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
              (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
              (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
              (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
        exact hdone j (by omega)
    have hout1 : ∀ addr, (∀ off < 2 * (base + 1), addr ≠ io + BitVec.ofNat 64 off) → m1 addr = mem0 addr := by
      intro addr haddr
      rw [hstep, writeU16_ne m _ addr _
            (haddr (2 * base) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (2 * base + 1) (by omega))]
      exact hout addr (fun off hoff => haddr off (by omega))
    exact ih (base + 1) e1 m1 (by omega) he1_1 he1_5 he1_13 he1_20 he1_21 he1_22 he1_35 he1_37 he1_38 hdone1 hout1

private theorem mlkem1024Poly_eval_op1_valid
    (ctx io : BitVec 64) (d : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (mem0 : Mem)
    (hcan : ∀ i < 256, (readU16 mem0 (io + BitVec.ofNat 64 (2 * i))).toNat < q) :
    let res := evalStoreWorldProg mlkem1024PolyProg [] ctx io 1#64 (BitVec.ofNat 64 d) mem0
    res.1 = 0#64 ∧
    (∀ i < 256, readU16 res.2 (io + BitVec.ofNat 64 (2 * i)) =
      BitVec.ofNat 16 (compressExact d (readU16 mem0 (io + BitVec.ofNat 64 (2 * i))).toNat)) ∧
    (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2 addr = mem0 addr) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 1#64 (BitVec.ofNat 64 d) mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 1#64 (BitVec.ofNat 64 d)) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 1#64 := by rw [hinv.s25]; rfl
  have hchk_m : (evalStoreWorldStmt [] polyOp1Check e0 { mem := mem0 }).2 = { mem := mem0 } := by
    unfold polyOp1Check; simp [evalStoreWorldStmt]
  have hchk_34 : (evalStoreWorldStmt [] polyOp1Check e0 { mem := mem0 }).1 34 = 1#64 := by
    unfold polyOp1Check
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte,
               hinv.s3, hinv.s5, hinv.s9, hinv.s11]
    rcases hd with rfl | rfl | rfl <;> decide
  have hchk_inv := polyPrefixEnv_preserved io 1#64 (BitVec.ofNat 64 d) polyOp1Check
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hrc : evalStoreWorldStmt [] polyOp1Check e0 { mem := mem0 } = rchk at hchk_m hchk_34 hchk_inv
  rcases rchk with ⟨e1, w1⟩
  dsimp only at hchk_m hchk_34 hchk_inv
  subst hchk_m
  let sSetup : StoreWorldStmt :=
    .pair (.pair (.binOp .add 35 3 5) (.binOp .shl 36 5 3)) (.binOp .sub 37 36 5)
  have hsetup_m : (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).2 = { mem := mem0 } := by
    simp [sSetup, evalStoreWorldStmt]
  have hsetup_35 : (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).1 35 = BitVec.ofNat 64 (d + 1) := by
    simp only [sSetup, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte, hchk_inv.s3, hchk_inv.s5]
    rcases hd with rfl | rfl | rfl <;> decide
  have hsetup_37 : (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).1 37 = BitVec.ofNat 64 (2 ^ d - 1) := by
    simp only [sSetup, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte, hchk_inv.s3, hchk_inv.s5]
    rcases hd with rfl | rfl | rfl <;> decide
  have hsetup_inv := polyPrefixEnv_preserved io 1#64 (BitVec.ofNat 64 d) sSetup
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e1 { mem := mem0 } hchk_inv
  have hval : evalStoreWorldStmt [] polyOp1ValidBody e1 { mem := mem0 } =
      evalStoreWorldStmt [] (.pair (.forLoop 15 38 polyOp1LoopBody) (.copy 24 4))
        (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).1 { mem := mem0 } := by
    unfold polyOp1ValidBody
    simp only [sSetup, evalStoreWorldStmt]
  generalize hrs : evalStoreWorldStmt [] sSetup e1 { mem := mem0 } = rset at hsetup_m hsetup_35 hsetup_37 hsetup_inv hval
  rcases rset with ⟨e2, w2⟩
  dsimp only at hsetup_m hsetup_35 hsetup_37 hsetup_inv hval
  subst hsetup_m
  have hloop := polyOp1_loop_inv io d hd mem0 hcan 0 256 (updateSlot e2 38 0#64) mem0 rfl
    (by simp [updateSlot, hsetup_inv.s1])
    (by simp [updateSlot, hsetup_inv.s5])
    (by simp [updateSlot, hsetup_inv.s13])
    (by simp [updateSlot, hsetup_inv.s20])
    (by simp [updateSlot, hsetup_inv.s21])
    (by simp [updateSlot, hsetup_inv.s22])
    (by simp [updateSlot, hsetup_35])
    (by simp [updateSlot, hsetup_37])
    (by simp [updateSlot])
    (fun _ hj => by omega) (fun _ _ => rfl)
  have h15 : (e2 15).toNat = 256 := by rw [hsetup_inv.s15]; rfl
  have hop1_eval : evalStoreWorldStmt [] polyIfOp1 e0 { mem := mem0 } =
      evalStoreWorldStmt [] (.pair (.forLoop 15 38 polyOp1LoopBody) (.copy 24 4)) e2 { mem := mem0 } := by
    rw [polyIfOp1, eval_ifNz_true 25 polyOp1Body e0 { mem := mem0 } he25]
    rw [polyOp1Body, evalSW_pair [] polyOp1Check _ e0 { mem := mem0 } hrc]
    simp only [evalStoreWorldStmt, hchk_34]
    exact hval
  have hpost_inv := polyPrefixEnv_preserved io 1#64 (BitVec.ofNat 64 d) polyIfOp1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hro1 : evalStoreWorldStmt [] polyIfOp1 e0 { mem := mem0 } = ro1 at hop1_eval hpost_inv
  rcases ro1 with ⟨e3, w3⟩
  dsimp only at hpost_inv
  have he3_26 : e3 26 = 0#64 := by rw [hpost_inv.s26]; rfl
  have he3_27 : e3 27 = 0#64 := by rw [hpost_inv.s27]; rfl
  have he3_28 : e3 28 = 0#64 := by rw [hpost_inv.s28]; rfl
  have he3_29 : e3 29 = 0#64 := by rw [hpost_inv.s29]; rfl
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } = (e3, w3) := by
    have h23 := evalSW_pair [] polyIfOp2 polyIfOp3 e3 w3
      (eval_ifNz_false 26 polyOp2Body e3 w3 he3_26) (eval_ifNz_false 27 polyOp3Body e3 w3 he3_27)
    have h123 := evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 } hro1 h23
    have h45 := evalSW_pair [] polyIfOp4 polyIfOp5 e3 w3
      (eval_ifNz_false 28 polyOp4Body e3 w3 he3_28) (eval_ifNz_false 29 polyOp5Body e3 w3 he3_29)
    exact evalSW_pair [] _ _ e0 { mem := mem0 } h123 h45
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 1#64 (BitVec.ofNat 64 d)) { mem := mem0 } hr hmain
  rw [hfull]
  dsimp only
  have hrc_val : e3 24 = 0#64 := by
    have hEq := congrArg (fun p => p.1 24) hop1_eval
    dsimp only at hEq
    rw [hEq]
    change (evalStoreWorldStmt [] (.forLoop 15 38 polyOp1LoopBody) e2 { mem := mem0 }).1 4 = 0#64
    rw [evalSW_preserves_unwritten [] 4 (.forLoop 15 38 polyOp1LoopBody) (by decide)]
    exact hsetup_inv.s4
  have hw3_eq : w3.mem =
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp1LoopBody e0 w0
        (updateSlot e1 38 (i + 1#64), w1)) 0 256 (updateSlot e2 38 0#64) { mem := mem0 }).2.mem := by
    have hEq := congrArg (fun p => p.2.mem) hop1_eval
    dsimp only at hEq
    rw [hEq]
    simp only [evalStoreWorldStmt, h15]
  rw [hw3_eq]
  exact ⟨hrc_val, hloop.1, hloop.2⟩

/-- **Theorem (`mlkem1024Poly_x86_bytes_compress_eq`)**:
UNIVERSAL FIPS 203 `Compress_d` (`d ∈ {1, 5, 11}`) machine-byte equivalence proved directly
on the verbatim 4,644-byte x86-64 binary (`ExecStoreWorldLinked mlkem1024PolyChunks.flatten`),
including exact division-free reciprocal equivalence, range `< 2^d`, return value `0`, and
preservation of all memory outside `io[0..512)`. -/
theorem mlkem1024Poly_x86_bytes_compress_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (d : Nat)
    (hop : init.rdx = 1#64) (harg : init.rcx = BitVec.ofNat 64 d)
    (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (hcan : ∀ i < 256, (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i < 256, readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i)) =
          BitVec.ofNat 16 (compressExact d (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat)) ∧
        (∀ i < 256, (readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ d) ∧
        (∀ addr, (∀ off < 512, addr ≠ init.rsi + BitVec.ofNat 64 off) → post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem = (evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmem
  rw [hop, harg] at hrax hmemEq
  rcases mlkem1024Poly_eval_op1_valid init.rdi init.rsi d hd init.mem0 hcan with ⟨hrc, hcoeffs, hout⟩
  rw [hrc] at hrax
  rw [← hmemEq] at hcoeffs hout
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, hcoeffs, ?_, hout, hstk⟩
  intro i hi
  rw [hcoeffs i hi]
  have hlt := compress_lt_two_pow d (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat
  have h16 : compressExact d (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ 16 := by
    rcases hd with rfl | rfl | rfl <;> omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  exact hlt

private theorem mlkem1024Poly_eval_op1_invalid_d
    (ctx io arg : BitVec 64) (mem0 : Mem)
    (h1 : arg ≠ 1#64) (h5 : arg ≠ 5#64) (h11 : arg ≠ 11#64) :
    evalStoreWorldProg mlkem1024PolyProg [] ctx io 1#64 arg mem0 = (0xffffffffffffffff#64, mem0) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 1#64 arg mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 1#64 arg) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 1#64 := by rw [hinv.s25]; rfl
  have hchk_m : (evalStoreWorldStmt [] polyOp1Check e0 { mem := mem0 }).2 = { mem := mem0 } := by
    unfold polyOp1Check; simp [evalStoreWorldStmt]
  have hchk_34 : (evalStoreWorldStmt [] polyOp1Check e0 { mem := mem0 }).1 34 = 0#64 := by
    unfold polyOp1Check
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte,
               hinv.s3, hinv.s5, hinv.s9, hinv.s11,
               beq_false_of_ne h1, beq_false_of_ne h5, beq_false_of_ne h11]
    decide
  have hchk_inv := polyPrefixEnv_preserved io 1#64 arg polyOp1Check
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hrc : evalStoreWorldStmt [] polyOp1Check e0 { mem := mem0 } = rchk at hchk_m hchk_34 hchk_inv
  rcases rchk with ⟨e1, w1⟩
  dsimp only at hchk_m hchk_34 hchk_inv
  subst hchk_m
  have hop1 : evalStoreWorldStmt [] polyIfOp1 e0 { mem := mem0 } =
      (updateSlot e1 24 0xffffffffffffffff#64, { mem := mem0 }) := by
    rw [polyIfOp1, eval_ifNz_true 25 polyOp1Body e0 { mem := mem0 } he25]
    rw [polyOp1Body, evalSW_pair [] polyOp1Check _ e0 { mem := mem0 } hrc]
    simp [evalStoreWorldStmt, hchk_34]
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } =
      (updateSlot e1 24 0xffffffffffffffff#64, { mem := mem0 }) := by
    let e3 := updateSlot e1 24 0xffffffffffffffff#64
    have he3_26 : e3 26 = 0#64 := by simp [e3, updateSlot, hchk_inv.s26]
    have he3_27 : e3 27 = 0#64 := by simp [e3, updateSlot, hchk_inv.s27]
    have he3_28 : e3 28 = 0#64 := by simp [e3, updateSlot, hchk_inv.s28]
    have he3_29 : e3 29 = 0#64 := by simp [e3, updateSlot, hchk_inv.s29]
    have h23 := evalSW_pair [] polyIfOp2 polyIfOp3 e3 { mem := mem0 }
      (eval_ifNz_false 26 polyOp2Body e3 { mem := mem0 } he3_26)
      (eval_ifNz_false 27 polyOp3Body e3 { mem := mem0 } he3_27)
    have h123 := evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 } hop1 h23
    have h45 := evalSW_pair [] polyIfOp4 polyIfOp5 e3 { mem := mem0 }
      (eval_ifNz_false 28 polyOp4Body e3 { mem := mem0 } he3_28)
      (eval_ifNz_false 29 polyOp5Body e3 { mem := mem0 } he3_29)
    exact evalSW_pair [] _ _ e0 { mem := mem0 } h123 h45
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 1#64 arg) { mem := mem0 } hr hmain
  rw [hfull]
  simp [updateSlot]

/-- **Theorem (`mlkem1024Poly_x86_bytes_compress_invalid_d`)**:
Directly on the verbatim 4,644-byte binary, `op = 1` with ANY invalid `d ∉ {1, 5, 11}`
fails closed returning `-1#64` (`0xffffffffffffffff#64`) with ZERO memory mutation! -/
theorem mlkem1024Poly_x86_bytes_compress_invalid_d
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (h1 : init.rcx ≠ 1#64) (h5 : init.rcx ≠ 5#64) (h11 : init.rcx ≠ 11#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffff#64 ∧
        post.mem = init.mem0 ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  rw [hop] at hrax hmem
  have hev := mlkem1024Poly_eval_op1_invalid_d init.rdi init.rsi init.rcx init.mem0 h1 h5 h11
  rw [hev] at hrax hmem
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, funext hmem, hstk⟩

/-! ============================================================================
    SECTION 8: Op 2 — FIPS 203 `Decompress_d` (`d ∈ {1, 5, 11}`) + Invalid `d` → `-1`
    ============================================================================ -/

private theorem polyOp2_step_eq (io : BitVec 64) (d : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (i : Nat) (hi : i < 256) (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he3 : e 3 = BitVec.ofNat 64 d) (he5 : e 5 = 1#64)
    (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64)
    (he53 : e 53 = BitVec.ofNat 64 (2 ^ (d - 1)))
    (he54 : e 54 = BitVec.ofNat 64 i)
    (hy : (readU16 m (io + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ d) :
    (evalStoreWorldStmt [] polyOp2LoopBody e { mem := m }).2.mem =
      writeU16 m (io + BitVec.ofNat 64 (2 * i))
        (BitVec.ofNat 16 (decompress d (readU16 m (io + BitVec.ofNat 64 (2 * i))).toNat)) := by
  unfold polyOp2LoopBody
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte,
             readLoadWidth, writeStoreWidth, he1, he3, he5, he20, he21, he53, he54]
  have hbo : (BitVec.ofNat 64 i <<< ((1#64 : BitVec 64).toNat % 64)) &&& 511#64 =
      BitVec.ofNat 64 (2 * i) := by
    have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
    rw [h1, bv64_shl_ofNat i 1 (by omega) (by decide)]
    have h2 : i * 2 ^ 1 = 2 * i := by omega
    rw [h2, bv64_and_511_of_lt (2 * i) (by omega)]
  rw [hbo]
  let y16 := readU16 m (io + BitVec.ofNat 64 (2 * i))
  rw [zeroExtend64_bv16 y16]
  have hmul_lt : y16.toNat * 3329 < 2 ^ 64 := by
    rcases hd with rfl | rfl | rfl <;> omega
  have hnum_lt : y16.toNat * 3329 + 2 ^ (d - 1) < 2 ^ 64 := by
    rcases hd with rfl | rfl | rfl <;> omega
  rw [show (3329#64 : BitVec 64) = BitVec.ofNat 64 3329 from rfl,
      bv64_mul_ofNat_lt (by rcases hd with rfl | rfl | rfl <;> omega) (by decide) hmul_lt,
      bv64_add_ofNat_lt hnum_lt]
  have hd_mod : (BitVec.ofNat 64 d).toNat % 64 = d := by
    rcases hd with rfl | rfl | rfl <;> decide
  rw [hd_mod, bv64_shr_ofNat _ d hnum_lt, bv64_extract16_ofNat]
  rfl

private theorem polyOp2_loop_inv (io : BitVec 64) (d : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (mem0 : Mem) (hy0 : ∀ j < 256, (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat < 2 ^ d) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      base + k = 256 →
      e 1 = io → e 3 = BitVec.ofNat 64 d → e 5 = 1#64 → e 20 = 511#64 → e 21 = 3329#64 →
      e 53 = BitVec.ofNat 64 (2 ^ (d - 1)) → e 54 = BitVec.ofNat 64 base →
      (∀ j < base, readU16 m (io + BitVec.ofNat 64 (2 * j)) =
        BitVec.ofNat 16 (decompress d (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat)) →
      (∀ addr, (∀ off < 2 * base, addr ≠ io + BitVec.ofNat 64 off) → m addr = mem0 addr) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp2LoopBody e0 w0
        (updateSlot e1 54 (i + 1#64), w1)) base k e { mem := m }
      (∀ j < 256, readU16 res.2.mem (io + BitVec.ofNat 64 (2 * j)) =
        BitVec.ofNat 16 (decompress d (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat)) ∧
      (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2.mem addr = mem0 addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e m hbk _ _ _ _ _ _ _ hdone hout
    have hb : base = 256 := by omega
    subst hb; exact ⟨hdone, hout⟩
  | succ k ih =>
    intro e m hbk he1 he3 he5 he20 he21 he53 he54 hdone hout
    simp only [evalSWForIter]
    have hm_at : readU16 m (io + BitVec.ofNat 64 (2 * base)) =
        readU16 mem0 (io + BitVec.ofNat 64 (2 * base)) := by
      apply readU16_congr
      · exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
      · rw [bv64_add_ofNat_assoc]
        exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
    have hstep := polyOp2_step_eq io d hd base (by omega) e m
      he1 he3 he5 he20 he21 he53 he54 (by rw [hm_at]; exact hy0 base (by omega))
    rw [hm_at] at hstep
    have hpres_all : ∀ s, swSlotNotWritten s polyOp2LoopBody = true → (evalStoreWorldStmt [] polyOp2LoopBody e { mem := m }).1 s = e s :=
      fun s hs => evalSW_preserves_unwritten [] s polyOp2LoopBody hs e { mem := m }
    generalize hrbody : evalStoreWorldStmt [] polyOp2LoopBody e { mem := m } = rbody at hstep hpres_all ⊢
    rcases rbody with ⟨ebody, ⟨m1⟩⟩
    dsimp only at hstep hpres_all ⊢
    let e1 := updateSlot ebody 54 (BitVec.ofNat 64 base + 1#64)
    have hdone1 : ∀ j < base + 1, readU16 m1 (io + BitVec.ofNat 64 (2 * j)) =
        BitVec.ofNat 16 (decompress d (readU16 mem0 (io + BitVec.ofNat 64 (2 * j))).toNat) := by
      intro j hj
      rw [hstep]
      by_cases hjb : j = base
      · subst hjb; exact readU16_writeU16_eq m _ _
      · rw [readU16_writeU16_ne m (io + BitVec.ofNat 64 (2 * base)) (io + BitVec.ofNat 64 (2 * j)) _
              (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
              (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
              (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
              (by rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
        exact hdone j (by omega)
    have hout1 : ∀ addr, (∀ off < 2 * (base + 1), addr ≠ io + BitVec.ofNat 64 off) → m1 addr = mem0 addr := by
      intro addr haddr
      rw [hstep, writeU16_ne m _ addr _
            (haddr (2 * base) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (2 * base + 1) (by omega))]
      exact hout addr (fun off hoff => haddr off (by omega))
    exact ih (base + 1) e1 m1 (by omega)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 1 (by decide)]; exact he1)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 3 (by decide)]; exact he3)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 5 (by decide)]; exact he5)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 20 (by decide)]; exact he20)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 21 (by decide)]; exact he21)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 53 (by decide)]; exact he53)
      (by simp only [e1, updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
      hdone1 hout1

private theorem mlkem1024Poly_eval_op2_valid
    (ctx io : BitVec 64) (d : Nat) (hd : d = 1 ∨ d = 5 ∨ d = 11) (mem0 : Mem)
    (hy0 : ∀ i < 256, (readU16 mem0 (io + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ d) :
    let res := evalStoreWorldProg mlkem1024PolyProg [] ctx io 2#64 (BitVec.ofNat 64 d) mem0
    res.1 = 0#64 ∧
    (∀ i < 256, readU16 res.2 (io + BitVec.ofNat 64 (2 * i)) =
      BitVec.ofNat 16 (decompress d (readU16 mem0 (io + BitVec.ofNat 64 (2 * i))).toNat)) ∧
    (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2 addr = mem0 addr) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 2#64 (BitVec.ofNat 64 d) mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 2#64 (BitVec.ofNat 64 d)) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; rfl
  have he26 : e0 26 = 1#64 := by rw [hinv.s26]; rfl
  have hchk_m : (evalStoreWorldStmt [] polyOp2Check e0 { mem := mem0 }).2 = { mem := mem0 } := by
    unfold polyOp2Check; simp [evalStoreWorldStmt]
  have hchk_51 : (evalStoreWorldStmt [] polyOp2Check e0 { mem := mem0 }).1 51 = 1#64 := by
    unfold polyOp2Check
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte,
               hinv.s3, hinv.s5, hinv.s9, hinv.s11]
    rcases hd with rfl | rfl | rfl <;> decide
  have hchk_inv := polyPrefixEnv_preserved io 2#64 (BitVec.ofNat 64 d) polyOp2Check
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hrc : evalStoreWorldStmt [] polyOp2Check e0 { mem := mem0 } = rchk at hchk_m hchk_51 hchk_inv
  rcases rchk with ⟨e1, w1⟩
  dsimp only at hchk_m hchk_51 hchk_inv
  subst hchk_m
  let sSetup : StoreWorldStmt := .pair (.binOp .sub 52 3 5) (.binOp .shl 53 5 52)
  have hsetup_m : (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).2 = { mem := mem0 } := by
    simp [sSetup, evalStoreWorldStmt]
  have hsetup_53 : (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).1 53 = BitVec.ofNat 64 (2 ^ (d - 1)) := by
    simp only [sSetup, evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte, hchk_inv.s3, hchk_inv.s5]
    rcases hd with rfl | rfl | rfl <;> decide
  have hsetup_inv := polyPrefixEnv_preserved io 2#64 (BitVec.ofNat 64 d) sSetup
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e1 { mem := mem0 } hchk_inv
  have hval : evalStoreWorldStmt [] polyOp2ValidBody e1 { mem := mem0 } =
      evalStoreWorldStmt [] (.pair (.forLoop 15 54 polyOp2LoopBody) (.copy 24 4))
        (evalStoreWorldStmt [] sSetup e1 { mem := mem0 }).1 { mem := mem0 } := by
    unfold polyOp2ValidBody; simp only [sSetup, evalStoreWorldStmt]
  generalize hrs : evalStoreWorldStmt [] sSetup e1 { mem := mem0 } = rset at hsetup_m hsetup_53 hsetup_inv hval
  rcases rset with ⟨e2, w2⟩
  dsimp only at hsetup_m hsetup_53 hsetup_inv hval
  subst hsetup_m
  have hloop := polyOp2_loop_inv io d hd mem0 hy0 0 256 (updateSlot e2 54 0#64) mem0 rfl
    (by simp [updateSlot, hsetup_inv.s1])
    (by simp [updateSlot, hsetup_inv.s3])
    (by simp [updateSlot, hsetup_inv.s5])
    (by simp [updateSlot, hsetup_inv.s20])
    (by simp [updateSlot, hsetup_inv.s21])
    (by simp [updateSlot, hsetup_53])
    (by simp [updateSlot])
    (fun _ hj => by omega) (fun _ _ => rfl)
  have h15 : (e2 15).toNat = 256 := by rw [hsetup_inv.s15]; rfl
  have hop2_eval : evalStoreWorldStmt [] polyIfOp2 e0 { mem := mem0 } =
      evalStoreWorldStmt [] (.pair (.forLoop 15 54 polyOp2LoopBody) (.copy 24 4)) e2 { mem := mem0 } := by
    rw [polyIfOp2, eval_ifNz_true 26 polyOp2Body e0 { mem := mem0 } he26]
    rw [polyOp2Body, evalSW_pair [] polyOp2Check _ e0 { mem := mem0 } hrc]
    simp only [evalStoreWorldStmt, hchk_51]
    exact hval
  have hpost_inv := polyPrefixEnv_preserved io 2#64 (BitVec.ofNat 64 d) polyIfOp2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hro2 : evalStoreWorldStmt [] polyIfOp2 e0 { mem := mem0 } = ro2 at hop2_eval hpost_inv
  rcases ro2 with ⟨e3, w3⟩
  dsimp only at hpost_inv
  have he3_27 : e3 27 = 0#64 := by rw [hpost_inv.s27]; rfl
  have he3_28 : e3 28 = 0#64 := by rw [hpost_inv.s28]; rfl
  have he3_29 : e3 29 = 0#64 := by rw [hpost_inv.s29]; rfl
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } = (e3, w3) := by
    unfold polyMainOps
    apply evalSW_pair [] (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3)) (.pair polyIfOp4 polyIfOp5) e0 { mem := mem0 }
    · apply evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 }
        (eval_ifNz_false 25 polyOp1Body e0 { mem := mem0 } he25)
      apply evalSW_pair [] polyIfOp2 polyIfOp3 e0 { mem := mem0 } hro2
      exact eval_ifNz_false 27 polyOp3Body e3 w3 he3_27
    · unfold polyIfOp4 polyIfOp5; simp [evalStoreWorldStmt, he3_28, he3_29]
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 2#64 (BitVec.ofNat 64 d)) { mem := mem0 } hr hmain
  rw [hfull]
  dsimp only
  have hrc_val : e3 24 = 0#64 := by
    have hEq := congrArg (fun p => p.1 24) hop2_eval
    dsimp only at hEq; rw [hEq]
    change (evalStoreWorldStmt [] (.forLoop 15 54 polyOp2LoopBody) e2 { mem := mem0 }).1 4 = 0#64
    rw [evalSW_preserves_unwritten [] 4 (.forLoop 15 54 polyOp2LoopBody) (by decide)]
    exact hsetup_inv.s4
  have hw3_eq : w3.mem =
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp2LoopBody e0 w0
        (updateSlot e1 54 (i + 1#64), w1)) 0 256 (updateSlot e2 54 0#64) { mem := mem0 }).2.mem := by
    have hEq := congrArg (fun p => p.2.mem) hop2_eval
    dsimp only at hEq; rw [hEq]; simp only [evalStoreWorldStmt, h15]
  rw [hw3_eq]
  exact ⟨hrc_val, hloop.1, hloop.2⟩

/-- **Theorem (`mlkem1024Poly_x86_bytes_decompress_eq`)**:
UNIVERSAL FIPS 203 `Decompress_d` (`d ∈ {1, 5, 11}`) machine-byte equivalence proved directly
on the verbatim 4,644-byte x86-64 binary, proving exact `decompress d y < 3329`, return value
`0`, and preservation of all memory outside `io[0..512)`. -/
theorem mlkem1024Poly_x86_bytes_decompress_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (d : Nat)
    (hop : init.rdx = 2#64) (harg : init.rcx = BitVec.ofNat 64 d)
    (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (hy0 : ∀ i < 256, (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ d)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ i < 256, readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i)) =
          BitVec.ofNat 16 (decompress d (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat)) ∧
        (∀ i < 256, (readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < q) ∧
        (∀ addr, (∀ off < 512, addr ≠ init.rsi + BitVec.ofNat 64 off) → post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem = (evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmem
  rw [hop, harg] at hrax hmemEq
  rcases mlkem1024Poly_eval_op2_valid init.rdi init.rsi d hd init.mem0 hy0 with ⟨hrc, hcoeffs, hout⟩
  rw [hrc] at hrax
  rw [← hmemEq] at hcoeffs hout
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, hcoeffs, ?_, hout, hstk⟩
  intro i hi
  rw [hcoeffs i hi]
  have hlt := decompress_lt_q d _ hd (hy0 i hi)
  have h16 : decompress d (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ 16 := by
    unfold q at hlt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  exact hlt

private theorem mlkem1024Poly_eval_op2_invalid_d
    (ctx io arg : BitVec 64) (mem0 : Mem)
    (h1 : arg ≠ 1#64) (h5 : arg ≠ 5#64) (h11 : arg ≠ 11#64) :
    evalStoreWorldProg mlkem1024PolyProg [] ctx io 2#64 arg mem0 = (0xffffffffffffffff#64, mem0) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 2#64 arg mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 2#64 arg) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; rfl
  have he26 : e0 26 = 1#64 := by rw [hinv.s26]; rfl
  have hchk_m : (evalStoreWorldStmt [] polyOp2Check e0 { mem := mem0 }).2 = { mem := mem0 } := by
    unfold polyOp2Check; simp [evalStoreWorldStmt]
  have hchk_51 : (evalStoreWorldStmt [] polyOp2Check e0 { mem := mem0 }).1 51 = 0#64 := by
    unfold polyOp2Check
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
               Nat.reduceEqDiff, ↓reduceIte,
               hinv.s3, hinv.s5, hinv.s9, hinv.s11,
               beq_false_of_ne h1, beq_false_of_ne h5, beq_false_of_ne h11]
    decide
  have hchk_inv := polyPrefixEnv_preserved io 2#64 arg polyOp2Check
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hrc : evalStoreWorldStmt [] polyOp2Check e0 { mem := mem0 } = rchk at hchk_m hchk_51 hchk_inv
  rcases rchk with ⟨e1, w1⟩
  dsimp only at hchk_m hchk_51 hchk_inv
  subst hchk_m
  have hop2 : evalStoreWorldStmt [] polyIfOp2 e0 { mem := mem0 } =
      (updateSlot e1 24 0xffffffffffffffff#64, { mem := mem0 }) := by
    rw [polyIfOp2, eval_ifNz_true 26 polyOp2Body e0 { mem := mem0 } he26]
    rw [polyOp2Body, evalSW_pair [] polyOp2Check _ e0 { mem := mem0 } hrc]
    simp [evalStoreWorldStmt, hchk_51]
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } =
      (updateSlot e1 24 0xffffffffffffffff#64, { mem := mem0 }) := by
    let e3 := updateSlot e1 24 0xffffffffffffffff#64
    have he3_27 : e3 27 = 0#64 := by simp [e3, updateSlot, hchk_inv.s27]
    have he3_28 : e3 28 = 0#64 := by simp [e3, updateSlot, hchk_inv.s28]
    have he3_29 : e3 29 = 0#64 := by simp [e3, updateSlot, hchk_inv.s29]
    have h23 := evalSW_pair [] polyIfOp2 polyIfOp3 e0 { mem := mem0 } hop2
      (eval_ifNz_false 27 polyOp3Body e3 { mem := mem0 } he3_27)
    have h123 := evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 }
      (eval_ifNz_false 25 polyOp1Body e0 { mem := mem0 } he25) h23
    have h45 := evalSW_pair [] polyIfOp4 polyIfOp5 e3 { mem := mem0 }
      (eval_ifNz_false 28 polyOp4Body e3 { mem := mem0 } he3_28)
      (eval_ifNz_false 29 polyOp5Body e3 { mem := mem0 } he3_29)
    exact evalSW_pair [] _ _ e0 { mem := mem0 } h123 h45
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 2#64 arg) { mem := mem0 } hr hmain
  rw [hfull]
  simp [updateSlot]

/-- **Theorem (`mlkem1024Poly_x86_bytes_decompress_invalid_d`)**:
Directly on the verbatim 4,644-byte binary, `op = 2` with ANY invalid `d ∉ {1, 5, 11}`
fails closed returning `-1#64` (`0xffffffffffffffff#64`) with ZERO memory mutation! -/
theorem mlkem1024Poly_x86_bytes_decompress_invalid_d
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (h1 : init.rcx ≠ 1#64) (h5 : init.rcx ≠ 5#64) (h11 : init.rcx ≠ 11#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffff#64 ∧
        post.mem = init.mem0 ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  rw [hop] at hrax hmem
  have hev := mlkem1024Poly_eval_op2_invalid_d init.rdi init.rsi init.rcx init.mem0 h1 h5 h11
  rw [hev] at hrax hmem
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, funext hmem, hstk⟩

/-! ============================================================================
    SECTION 9: Op 3 — FIPS 203 `ByteEncode_12` (`io[0..512) → io[512..896)`, rc = 384)
    ============================================================================ -/

private def polyOp3Left : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .shl 62 61 6) (.binOp .band 63 62 20))
      (.pair (.binOp .add 64 62 6) (.pair (.binOp .band 65 64 20) (.load .ram .u16 66 1 63))))
    (.pair
      (.pair (.load .ram .u16 67 1 65) (.pair (.binOp .band 68 66 19) (.binOp .shr 69 66 10)))
      (.pair (.binOp .band 70 69 18) (.pair (.binOp .band 71 67 18) (.binOp .shl 72 71 8))))

private def polyOp3Right : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .bor 73 70 72) (.pair (.binOp .shr 74 67 8) (.binOp .band 75 74 19)))
      (.pair (.binOp .mul 76 61 7) (.pair (.binOp .band 77 76 20) (.binOp .add 78 76 5))))
    (.pair
      (.pair (.binOp .band 79 78 20) (.pair (.binOp .add 80 76 6) (.binOp .band 81 80 20)))
      (.pair (.store .ram .u8 23 77 68) (.pair (.store .ram .u8 23 79 73) (.store .ram .u8 23 81 75))))

private theorem polyOp3_step_left (io : BitVec 64) (p : Nat) (hp : p < 128)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he6 : e 6 = 2#64) (he8 : e 8 = 4#64) (he10 : e 10 = 8#64)
    (he18 : e 18 = 15#64) (he19 : e 19 = 255#64) (he20 : e 20 = 511#64)
    (he61 : e 61 = BitVec.ofNat 64 p) :
    let a := (readU16 m (io + BitVec.ofNat 64 (4 * p))).toNat
    let b := (readU16 m (io + BitVec.ofNat 64 (4 * p + 2))).toNat
    let r := evalStoreWorldStmt [] polyOp3Left e { mem := m }
    r.1 67 = BitVec.ofNat 64 b ∧
    r.1 68 = BitVec.ofNat 64 (a % 256) ∧
    r.1 70 = BitVec.ofNat 64 (a / 256 % 16) ∧
    r.1 72 = BitVec.ofNat 64 (b % 16 * 16) ∧
    r.2 = { mem := m } := by
  dsimp only
  unfold polyOp3Left
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, readLoadWidth,
             he1, he6, he8, he10, he18, he19, he20, he61]
  have hf0 := bv64_idx_shl2_and511 p (by omega)
  have hf1 := bv64_idx_shl2_add2_and511 p (by omega)
  rw [hf0, hf1]
  let a16 := readU16 m (io + BitVec.ofNat 64 (4 * p))
  let b16 := readU16 m (io + BitVec.ofNat 64 (4 * p + 2))
  have ha_lt : a16.toNat < 2 ^ 16 := a16.isLt
  have hb_lt : b16.toNat < 2 ^ 16 := b16.isLt
  rw [zeroExtend64_bv16 a16, zeroExtend64_bv16 b16]
  refine ⟨rfl, ?_, ?_, ?_, trivial⟩
  · change BitVec.ofNat 64 a16.toNat &&& BitVec.ofNat 64 (2 ^ 8 - 1) = _
    rw [bv64_and_pow2_sub_one _ 8 (by decide)]
    have haN : (BitVec.ofNat 64 a16.toNat).toNat = a16.toNat := by
      simp [Nat.mod_eq_of_lt (by omega : a16.toNat < 2 ^ 64)]
    rw [haN]
  · have h8 : (8#64 : BitVec 64).toNat % 64 = 8 := rfl
    rw [h8, bv64_shr_ofNat a16.toNat 8 (by omega)]
    change BitVec.ofNat 64 (a16.toNat / 2 ^ 8) &&& BitVec.ofNat 64 (2 ^ 4 - 1) = _
    rw [bv64_and_pow2_sub_one _ 4 (by decide)]
    have haN : (BitVec.ofNat 64 (a16.toNat / 2 ^ 8)).toNat = a16.toNat / 256 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a16.toNat / 256 < 2 ^ 64)]
    rw [haN]
  · have h4 : (4#64 : BitVec 64).toNat % 64 = 4 := rfl
    rw [h4]
    change (BitVec.ofNat 64 b16.toNat &&& BitVec.ofNat 64 (2 ^ 4 - 1)) <<< 4 = _
    rw [bv64_and_pow2_sub_one _ 4 (by decide)]
    have hbN : (BitVec.ofNat 64 b16.toNat).toNat = b16.toNat := by
      simp [Nat.mod_eq_of_lt (by omega : b16.toNat < 2 ^ 64)]
    rw [hbN, bv64_shl_ofNat (b16.toNat % 16) 4 (by omega) (by decide)]

private theorem polyOp3_step_right (io : BitVec 64) (p a b : Nat) (hp : p < 128)
    (_ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64) (he8 : e 8 = 4#64)
    (he19 : e 19 = 255#64) (he20 : e 20 = 511#64) (he23 : e 23 = io + 512#64)
    (he61 : e 61 = BitVec.ofNat 64 p)
    (he67 : e 67 = BitVec.ofNat 64 b)
    (he68 : e 68 = BitVec.ofNat 64 (a % 256))
    (he70 : e 70 = BitVec.ofNat 64 (a / 256 % 16))
    (he72 : e 72 = BitVec.ofNat 64 (b % 16 * 16)) :
    let enc := byteEncode12Pair a b
    (evalStoreWorldStmt [] polyOp3Right e { mem := m }).2.mem =
      writeU8Bv
        (writeU8Bv
          (writeU8Bv m (io + BitVec.ofNat 64 (512 + 3 * p)) (BitVec.ofNat 8 enc.1))
          (io + BitVec.ofNat 64 (512 + 3 * p + 1)) (BitVec.ofNat 8 enc.2.1))
        (io + BitVec.ofNat 64 (512 + 3 * p + 2)) (BitVec.ofNat 8 enc.2.2) := by
  dsimp only
  unfold polyOp3Right
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, writeStoreWidth,
             he5, he6, he7, he8, he19, he20, he23, he61, he67, he68, he70, he72]
  have ho0 := bv64_idx_mul3_and511 p (by omega)
  have ho1 := bv64_idx_mul3_add1_and511 p (by omega)
  have ho2 := bv64_idx_mul3_add2_and511 p (by omega)
  rw [ho0, ho1, ho2]
  rw [bv64_add_ofNat_assoc io 512 (3 * p),
      bv64_add_ofNat_assoc io 512 (3 * p + 1),
      bv64_add_ofNat_assoc io 512 (3 * p + 2)]
  have h512_1 : 512 + (3 * p + 1) = 512 + 3 * p + 1 := by omega
  have h512_2 : 512 + (3 * p + 2) = 512 + 3 * p + 2 := by omega
  rw [h512_1, h512_2]
  unfold byteEncode12Pair
  dsimp only
  have hb0 : BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (a % 256)) = BitVec.ofNat 8 (a % 256) :=
    bv64_extract8_ofNat _
  have hb1 : BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (a / 256 % 16) ||| BitVec.ofNat 64 (b % 16 * 16)) =
      BitVec.ofNat 8 (a / 256 % 16 + b % 16 * 16) := by
    have hshl : BitVec.ofNat 64 (b % 16 * 16) = BitVec.ofNat 64 (b % 16) <<< 4 :=
      (bv64_shl_ofNat (b % 16) 4 (by omega) (by decide)).symm
    rw [hshl, bv64_or_shl_eq_add (a / 256 % 16) (b % 16) 4 (by omega) (by omega) (by decide),
        bv64_extract8_ofNat]
  have hb2 : BitVec.extractLsb' 0 8
      ((BitVec.ofNat 64 b >>> ((4#64 : BitVec 64).toNat % 64)) &&& 255#64) =
      BitVec.ofNat 8 (b / 16 % 256) := by
    have h4 : (4#64 : BitVec 64).toNat % 64 = 4 := rfl
    rw [h4, bv64_shr_ofNat b 4 (by omega)]
    change BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (b / 2 ^ 4) &&& BitVec.ofNat 64 (2 ^ 8 - 1)) = _
    rw [bv64_and_pow2_sub_one _ 8 (by decide)]
    have hbN : (BitVec.ofNat 64 (b / 2 ^ 4)).toNat = b / 16 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b / 16 < 2 ^ 64)]
    rw [hbN, bv64_extract8_ofNat]
  rw [hb0, hb1, hb2]

private theorem polyOp3_step_eq (io : BitVec 64) (p : Nat) (hp : p < 128)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64)
    (he8 : e 8 = 4#64) (he10 : e 10 = 8#64) (he18 : e 18 = 15#64)
    (he19 : e 19 = 255#64) (he20 : e 20 = 511#64) (he23 : e 23 = io + 512#64)
    (he61 : e 61 = BitVec.ofNat 64 p) :
    let a := (readU16 m (io + BitVec.ofNat 64 (4 * p))).toNat
    let b := (readU16 m (io + BitVec.ofNat 64 (4 * p + 2))).toNat
    let enc := byteEncode12Pair a b
    (evalStoreWorldStmt [] polyOp3LoopBody e { mem := m }).2.mem =
      writeU8Bv
        (writeU8Bv
          (writeU8Bv m (io + BitVec.ofNat 64 (512 + 3 * p)) (BitVec.ofNat 8 enc.1))
          (io + BitVec.ofNat 64 (512 + 3 * p + 1)) (BitVec.ofNat 8 enc.2.1))
        (io + BitVec.ofNat 64 (512 + 3 * p + 2)) (BitVec.ofNat 8 enc.2.2) := by
  dsimp only
  have hL := polyOp3_step_left io p hp e m he1 he6 he8 he10 he18 he19 he20 he61
  dsimp only at hL
  have hpres : ∀ s, swSlotNotWritten s polyOp3Left = true → (evalStoreWorldStmt [] polyOp3Left e { mem := m }).1 s = e s :=
    fun s hs => evalSW_preserves_unwritten [] s polyOp3Left hs e { mem := m }
  have hbody : evalStoreWorldStmt [] polyOp3LoopBody e { mem := m } =
      evalStoreWorldStmt [] polyOp3Right (evalStoreWorldStmt [] polyOp3Left e { mem := m }).1
        (evalStoreWorldStmt [] polyOp3Left e { mem := m }).2 := rfl
  rw [hbody]
  generalize hrL : evalStoreWorldStmt [] polyOp3Left e { mem := m } = rL at hL hpres
  rcases rL with ⟨eL, wL⟩
  dsimp only at hL hpres
  rcases hL with ⟨h67, h68, h70, h72, hwL⟩
  subst hwL
  exact polyOp3_step_right io p
    (readU16 m (io + BitVec.ofNat 64 (4 * p))).toNat
    (readU16 m (io + BitVec.ofNat 64 (4 * p + 2))).toNat
    hp (readU16 m (io + BitVec.ofNat 64 (4 * p))).isLt
    (readU16 m (io + BitVec.ofNat 64 (4 * p + 2))).isLt eL m
    (by rw [hpres 5 (by decide)]; exact he5)
    (by rw [hpres 6 (by decide)]; exact he6)
    (by rw [hpres 7 (by decide)]; exact he7)
    (by rw [hpres 8 (by decide)]; exact he8)
    (by rw [hpres 19 (by decide)]; exact he19)
    (by rw [hpres 20 (by decide)]; exact he20)
    (by rw [hpres 23 (by decide)]; exact he23)
    (by rw [hpres 61 (by decide)]; exact he61)
    h67 h68 h70 h72

private theorem polyOp3_loop_inv (io : BitVec 64) (mem0 : Mem) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      base + k = 128 →
      e 1 = io → e 5 = 1#64 → e 6 = 2#64 → e 7 = 3#64 →
      e 8 = 4#64 → e 10 = 8#64 → e 18 = 15#64 →
      e 19 = 255#64 → e 20 = 511#64 → e 23 = io + 512#64 →
      e 61 = BitVec.ofNat 64 base →
      (∀ p < base,
        let a := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p))).toNat
        let b := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p + 2))).toNat
        let enc := byteEncode12Pair a b
        (m (io + BitVec.ofNat 64 (512 + 3 * p))).toNat = enc.1 ∧
        (m (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat = enc.2.1 ∧
        (m (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat = enc.2.2) →
      (∀ addr, (∀ off < 3 * base, addr ≠ io + BitVec.ofNat 64 (512 + off)) → m addr = mem0 addr) →
      let res := evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp3LoopBody e0 w0
        (updateSlot e1 61 (i + 1#64), w1)) base k e { mem := m }
      (∀ p < 128,
        let a := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p))).toNat
        let b := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p + 2))).toNat
        let enc := byteEncode12Pair a b
        (res.2.mem (io + BitVec.ofNat 64 (512 + 3 * p))).toNat = enc.1 ∧
        (res.2.mem (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat = enc.2.1 ∧
        (res.2.mem (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat = enc.2.2) ∧
      (∀ addr, (∀ off < 384, addr ≠ io + BitVec.ofNat 64 (512 + off)) → res.2.mem addr = mem0 addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e m hbk _ _ _ _ _ _ _ _ _ _ _ hdone hout
    have hb : base = 128 := by omega
    subst hb; exact ⟨hdone, hout⟩
  | succ k ih =>
    intro e m hbk he1 he5 he6 he7 he8 he10 he18 he19 he20 he23 he61 hdone hout
    simp only [evalSWForIter]
    have ha_eq : readU16 m (io + BitVec.ofNat 64 (4 * base)) =
        readU16 mem0 (io + BitVec.ofNat 64 (4 * base)) := by
      apply readU16_congr
      · exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
      · rw [bv64_add_ofNat_assoc]
        exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
    have hb_eq : readU16 m (io + BitVec.ofNat 64 (4 * base + 2)) =
        readU16 mem0 (io + BitVec.ofNat 64 (4 * base + 2)) := by
      apply readU16_congr
      · exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
      · rw [bv64_add_ofNat_assoc]
        exact hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
    have hstep := polyOp3_step_eq io base (by omega) e m
      he1 he5 he6 he7 he8 he10 he18 he19 he20 he23 he61
    dsimp only at hstep
    rw [ha_eq, hb_eq] at hstep
    have hpres_all : ∀ s, swSlotNotWritten s polyOp3LoopBody = true → (evalStoreWorldStmt [] polyOp3LoopBody e { mem := m }).1 s = e s :=
      fun s hs => evalSW_preserves_unwritten [] s polyOp3LoopBody hs e { mem := m }
    generalize hrbody : evalStoreWorldStmt [] polyOp3LoopBody e { mem := m } = rbody at hstep hpres_all ⊢
    rcases rbody with ⟨ebody, ⟨m1⟩⟩
    dsimp only at hstep hpres_all ⊢
    let e1 := updateSlot ebody 61 (BitVec.ofNat 64 base + 1#64)
    have hdone1 : ∀ p < base + 1,
        let a := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p))).toNat
        let b := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p + 2))).toNat
        let enc := byteEncode12Pair a b
        (m1 (io + BitVec.ofNat 64 (512 + 3 * p))).toNat = enc.1 ∧
        (m1 (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat = enc.2.1 ∧
        (m1 (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat = enc.2.2 := by
      intro p hp
      dsimp only
      rw [hstep]
      by_cases hpb : p = base
      · subst hpb
        let enc := byteEncode12Pair (readU16 mem0 (io + BitVec.ofNat 64 (4 * p))).toNat
                     (readU16 mem0 (io + BitVec.ofNat 64 (4 * p + 2))).toNat
        have henc1 : enc.1 < 256 := by unfold enc byteEncode12Pair; dsimp only; omega
        have henc2 : enc.2.1 < 256 := by unfold enc byteEncode12Pair; dsimp only; omega
        have henc3 : enc.2.2 < 256 := by unfold enc byteEncode12Pair; dsimp only; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_eq]
          simp only [UInt8.toNat_ofBitVec, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt henc1
        · rw [writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_eq]
          simp only [UInt8.toNat_ofBitVec, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt henc2
        · rw [writeU8Bv_eq]
          simp only [UInt8.toNat_ofBitVec, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt henc3
      · have hd_p := hdone p (by omega)
        dsimp only at hd_p
        refine ⟨?_, ?_, ?_⟩
        · rw [writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
          exact hd_p.1
        · rw [writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
          exact hd_p.2.1
        · rw [writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
              writeU8Bv_ne _ _ _ _ (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
          exact hd_p.2.2
    have hout1 : ∀ addr, (∀ off < 3 * (base + 1), addr ≠ io + BitVec.ofNat 64 (512 + off)) → m1 addr = mem0 addr := by
      intro addr haddr
      rw [hstep,
          writeU8Bv_ne _ _ _ _ (by have := haddr (3 * base + 2) (by omega); rw [show 512 + (3 * base + 2) = 512 + 3 * base + 2 by omega] at this; exact this),
          writeU8Bv_ne _ _ _ _ (by have := haddr (3 * base + 1) (by omega); rw [show 512 + (3 * base + 1) = 512 + 3 * base + 1 by omega] at this; exact this),
          writeU8Bv_ne _ _ _ _ (haddr (3 * base) (by omega))]
      exact hout addr (fun off hoff => haddr off (by omega))
    exact ih (base + 1) e1 m1 (by omega)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 1 (by decide)]; exact he1)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 5 (by decide)]; exact he5)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 6 (by decide)]; exact he6)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 7 (by decide)]; exact he7)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 8 (by decide)]; exact he8)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 10 (by decide)]; exact he10)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 18 (by decide)]; exact he18)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 19 (by decide)]; exact he19)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 20 (by decide)]; exact he20)
      (by simp only [e1, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]; rw [hpres_all 23 (by decide)]; exact he23)
      (by simp only [e1, updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
      hdone1 hout1

private theorem mlkem1024Poly_eval_op3 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let res := evalStoreWorldProg mlkem1024PolyProg [] ctx io 3#64 arg mem0
    res.1 = 384#64 ∧
    (∀ p < 128,
      let a := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p))).toNat
      let b := (readU16 mem0 (io + BitVec.ofNat 64 (4 * p + 2))).toNat
      let enc := byteEncode12Pair a b
      (res.2 (io + BitVec.ofNat 64 (512 + 3 * p))).toNat = enc.1 ∧
      (res.2 (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat = enc.2.1 ∧
      (res.2 (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat = enc.2.2) ∧
    (∀ addr, (∀ off < 384, addr ≠ io + BitVec.ofNat 64 (512 + off)) → res.2 addr = mem0 addr) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 3#64 arg mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 3#64 arg) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; rfl
  have he26 : e0 26 = 0#64 := by rw [hinv.s26]; rfl
  have he27 : e0 27 = 1#64 := by rw [hinv.s27]; rfl
  have h14 : (e0 14).toNat = 128 := by rw [hinv.s14]; rfl
  have hloop := polyOp3_loop_inv io mem0 0 128 (updateSlot e0 61 0#64) mem0 rfl
    (by simp [updateSlot, hinv.s1])
    (by simp [updateSlot, hinv.s5])
    (by simp [updateSlot, hinv.s6])
    (by simp [updateSlot, hinv.s7])
    (by simp [updateSlot, hinv.s8])
    (by simp [updateSlot, hinv.s10])
    (by simp [updateSlot, hinv.s18])
    (by simp [updateSlot, hinv.s19])
    (by simp [updateSlot, hinv.s20])
    (by simp [updateSlot, hinv.s23])
    (by simp [updateSlot])
    (fun _ hp => by omega) (fun _ _ => rfl)
  have hop3_eval : evalStoreWorldStmt [] polyIfOp3 e0 { mem := mem0 } =
      evalStoreWorldStmt [] polyOp3Body e0 { mem := mem0 } :=
    eval_ifNz_true 27 polyOp3Body e0 { mem := mem0 } he27
  have hpost_inv := polyPrefixEnv_preserved io 3#64 arg polyIfOp3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    e0 { mem := mem0 } hinv
  generalize hro3 : evalStoreWorldStmt [] polyIfOp3 e0 { mem := mem0 } = ro3 at hop3_eval hpost_inv
  rcases ro3 with ⟨e3, w3⟩
  dsimp only at hpost_inv
  have he3_28 : e3 28 = 0#64 := by rw [hpost_inv.s28]; rfl
  have he3_29 : e3 29 = 0#64 := by rw [hpost_inv.s29]; rfl
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } = (e3, w3) := by
    unfold polyMainOps
    apply evalSW_pair [] (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3)) (.pair polyIfOp4 polyIfOp5) e0 { mem := mem0 }
    · apply evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 }
        (eval_ifNz_false 25 polyOp1Body e0 { mem := mem0 } he25)
      apply evalSW_pair [] polyIfOp2 polyIfOp3 e0 { mem := mem0 }
        (eval_ifNz_false 26 polyOp2Body e0 { mem := mem0 } he26)
      exact hro3
    · unfold polyIfOp4 polyIfOp5; simp [evalStoreWorldStmt, he3_28, he3_29]
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 3#64 arg) { mem := mem0 } hr hmain
  rw [hfull]
  dsimp only
  have hrc_val : e3 24 = 384#64 := by
    have hEq := congrArg (fun p => p.1 24) hop3_eval
    dsimp only at hEq; rw [hEq]
    change (evalStoreWorldStmt [] (.forLoop 14 61 polyOp3LoopBody) e0 { mem := mem0 }).1 16 = 384#64
    rw [evalSW_preserves_unwritten [] 16 (.forLoop 14 61 polyOp3LoopBody) (by decide)]
    exact hinv.s16
  have hw3_eq : w3.mem =
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] polyOp3LoopBody e0 w0
        (updateSlot e1 61 (i + 1#64), w1)) 0 128 (updateSlot e0 61 0#64) { mem := mem0 }).2.mem := by
    have hEq := congrArg (fun p => p.2.mem) hop3_eval
    dsimp only at hEq; rw [hEq]; unfold polyOp3Body; simp only [evalStoreWorldStmt, h14]
  rw [hw3_eq]
  exact ⟨hrc_val, hloop.1, hloop.2⟩

/-- **Theorem (`mlkem1024Poly_x86_bytes_encode12_eq`)**:
UNIVERSAL FIPS 203 `ByteEncode_12` machine-byte equivalence proved directly on the verbatim
4,644-byte x86-64 binary: returns `384#64`, writes exact 384 encoded bytes into `io[512..896)`,
and preserves `io[0..512)` and all outside memory. -/
theorem mlkem1024Poly_x86_bytes_encode12_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 384#64 ∧
        (∀ p < 128,
          let a := (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p))).toNat
          let b := (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p + 2))).toNat
          let enc := byteEncode12Pair a b
          (post.mem (init.rsi + BitVec.ofNat 64 (512 + 3 * p))).toNat = enc.1 ∧
          (post.mem (init.rsi + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat = enc.2.1 ∧
          (post.mem (init.rsi + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat = enc.2.2) ∧
        (∀ addr, (∀ off < 384, addr ≠ init.rsi + BitVec.ofNat 64 (512 + off)) → post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem = (evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmem
  rw [hop] at hrax hmemEq
  rcases mlkem1024Poly_eval_op3 init.rdi init.rsi init.rcx init.mem0 with ⟨hrc, hbytes, hout⟩
  rw [hrc] at hrax
  rw [← hmemEq] at hbytes hout
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hbytes, hout, hstk⟩

/-! ============================================================================
    SECTION 10: Op 4 — FIPS 203 `ByteDecode_12` + §7.2 Modulus Check + Zero-Scrub
    ============================================================================ -/

private def decodedPairAt (mem : Mem) (io : BitVec 64) (p : Nat) : Nat × Nat :=
  byteDecode12Pair
    (mem (io + BitVec.ofNat 64 (512 + 3 * p))).toNat
    (mem (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat
    (mem (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat

private def polyOp4Left : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .mul 84 83 7) (.pair (.binOp .band 85 84 20) (.binOp .add 86 84 5)))
      (.pair (.binOp .band 87 86 20) (.pair (.binOp .add 88 84 6) (.binOp .band 89 88 20))))
    (.pair
      (.pair (.load .ram .u8 90 23 85) (.pair (.load .ram .u8 91 23 87) (.load .ram .u8 92 23 89)))
      (.pair (.binOp .band 93 91 18) (.pair (.binOp .shl 94 93 10) (.binOp .bor 95 90 94))))

private def polyOp4Right : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .shr 96 91 8) (.pair (.binOp .shl 97 92 8) (.binOp .bor 98 96 97)))
      (.pair (.binOp .shl 99 83 6) (.pair (.binOp .band 100 99 20) (.binOp .add 101 99 6))))
    (.pair
      (.pair (.binOp .band 102 101 20) (.pair (.store .ram .u16 1 100 95) (.store .ram .u16 1 102 98)))
      (.pair
        (.pair (.binOp .ule 103 21 95) (.binOp .ule 104 21 98))
        (.pair (.binOp .bor 105 103 104) (.binOp .bor 82 82 105))))

private theorem polyOp4_step_left (io : BitVec 64) (p : Nat) (hp : p < 128)
    (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64)
    (he10 : e 10 = 8#64) (he18 : e 18 = 15#64) (he20 : e 20 = 511#64)
    (he23 : e 23 = io + 512#64) (he83 : e 83 = BitVec.ofNat 64 p) :
    let r := evalStoreWorldStmt [] polyOp4Left e { mem := m }
    r.1 91 = BitVec.ofNat 64 (m (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat ∧
    r.1 92 = BitVec.ofNat 64 (m (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat ∧
    r.1 95 = BitVec.ofNat 64 (decodedPairAt m io p).1 ∧
    r.2 = { mem := m } := by
  dsimp only
  unfold polyOp4Left
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, readLoadWidth,
             he5, he6, he7, he10, he18, he20, he23, he83]
  have hi0 := bv64_idx_mul3_and511 p (by omega)
  have hi1 := bv64_idx_mul3_add1_and511 p (by omega)
  have hi2 := bv64_idx_mul3_add2_and511 p (by omega)
  rw [hi0, hi1, hi2]
  rw [bv64_add_ofNat_assoc io 512 (3 * p),
      bv64_add_ofNat_assoc io 512 (3 * p + 1),
      bv64_add_ofNat_assoc io 512 (3 * p + 2)]
  have h512_1 : 512 + (3 * p + 1) = 512 + 3 * p + 1 := by omega
  have h512_2 : 512 + (3 * p + 2) = 512 + 3 * p + 2 := by omega
  rw [h512_1, h512_2]
  let u0 := m (io + BitVec.ofNat 64 (512 + 3 * p))
  let u1 := m (io + BitVec.ofNat 64 (512 + 3 * p + 1))
  let u2 := m (io + BitVec.ofNat 64 (512 + 3 * p + 2))
  have hu0 : u0.toNat < 256 := u0.toBitVec.isLt
  have hu1 : u1.toNat < 256 := u1.toBitVec.isLt
  simp only [readU8Bv, zeroExtend64_bv8, UInt8.toNat_toBitVec]
  refine ⟨trivial, trivial, ?_, trivial⟩
  have h8 : (8#64 : BitVec 64).toNat % 64 = 8 := rfl
  rw [h8]
  change BitVec.ofNat 64 u0.toNat |||
    ((BitVec.ofNat 64 u1.toNat &&& BitVec.ofNat 64 (2 ^ 4 - 1)) <<< 8) = _
  rw [bv64_and_pow2_sub_one _ 4 (by decide)]
  have hu1N : (BitVec.ofNat 64 u1.toNat).toNat = u1.toNat := by
    simp [Nat.mod_eq_of_lt (by omega : u1.toNat < 2 ^ 64)]
  rw [hu1N, bv64_or_shl_eq_add u0.toNat (u1.toNat % 16) 8 hu0 (by omega) (by decide)]
  unfold decodedPairAt byteDecode12Pair
  dsimp only
  rw [Nat.mod_eq_of_lt hu0]

private theorem polyOp4_step_right (io : BitVec 64) (p : Nat) (hp : p < 128)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he6 : e 6 = 2#64) (he8 : e 8 = 4#64)
    (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64) (he83 : e 83 = BitVec.ofNat 64 p)
    (he91 : e 91 = BitVec.ofNat 64 (m (io + BitVec.ofNat 64 (512 + 3 * p + 1))).toNat)
    (he92 : e 92 = BitVec.ofNat 64 (m (io + BitVec.ofNat 64 (512 + 3 * p + 2))).toNat)
    (he95 : e 95 = BitVec.ofNat 64 (decodedPairAt m io p).1) :
    let dec := decodedPairAt m io p
    let badPair : BitVec 64 := if decide (q ≤ dec.1) || decide (q ≤ dec.2) then 1#64 else 0#64
    let r := evalStoreWorldStmt [] polyOp4Right e { mem := m }
    r.1 82 = (e 82 ||| badPair) ∧
    r.2.mem =
      writeU16
        (writeU16 m (io + BitVec.ofNat 64 (4 * p)) (BitVec.ofNat 16 dec.1))
        (io + BitVec.ofNat 64 (4 * p + 2)) (BitVec.ofNat 16 dec.2) := by
  dsimp only
  unfold polyOp4Right
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_iff_eq,
             Nat.reduceEqDiff, ↓reduceIte, writeStoreWidth,
             he1, he6, he8, he20, he21, he83, he91, he92, he95]
  have hf0 := bv64_idx_shl2_and511 p (by omega)
  have hf1 := bv64_idx_shl2_add2_and511 p (by omega)
  rw [hf0, hf1]
  let u1 := m (io + BitVec.ofNat 64 (512 + 3 * p + 1))
  let u2 := m (io + BitVec.ofNat 64 (512 + 3 * p + 2))
  have hu1 : u1.toNat < 256 := u1.toBitVec.isLt
  have hu2 : u2.toNat < 256 := u2.toBitVec.isLt
  have hcb : (BitVec.ofNat 64 u1.toNat >>> ((4#64 : BitVec 64).toNat % 64)) |||
      (BitVec.ofNat 64 u2.toNat <<< ((4#64 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 (decodedPairAt m io p).2 := by
    have h4 : (4#64 : BitVec 64).toNat % 64 = 4 := rfl
    rw [h4, bv64_shr_ofNat u1.toNat 4 (by omega)]
    rw [bv64_or_shl_eq_add (u1.toNat / 16) u2.toNat 4 (by omega) (by omega) (by decide)]
    unfold decodedPairAt byteDecode12Pair
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega : u1.toNat / 16 < 16), Nat.mod_eq_of_lt hu2]
  rw [hcb]
  refine ⟨?_, ?_⟩
  · have hlt1 : (decodedPairAt m io p).1 < 4096 := by
      unfold decodedPairAt byteDecode12Pair; dsimp only; omega
    have hlt2 : (decodedPairAt m io p).2 < 4096 := by
      unfold decodedPairAt byteDecode12Pair; dsimp only; omega
    have hule1 : BitVec.ule 3329#64 (BitVec.ofNat 64 (decodedPairAt m io p).1) =
        decide (q ≤ (decodedPairAt m io p).1) := by
      unfold BitVec.ule q
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3329 < 2 ^ 64),
                 Nat.mod_eq_of_lt (by omega : (decodedPairAt m io p).1 < 2 ^ 64)]
    have hule2 : BitVec.ule 3329#64 (BitVec.ofNat 64 (decodedPairAt m io p).2) =
        decide (q ≤ (decodedPairAt m io p).2) := by
      unfold BitVec.ule q
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3329 < 2 ^ 64),
                 Nat.mod_eq_of_lt (by omega : (decodedPairAt m io p).2 < 2 ^ 64)]
    rw [hule1, hule2]
    cases decide (q ≤ (decodedPairAt m io p).1) <;> cases decide (q ≤ (decodedPairAt m io p).2) <;> rfl
  · rw [bv64_extract16_ofNat, bv64_extract16_ofNat]

private theorem polyOp4_step_eq (io : BitVec 64) (p : Nat) (hp : p < 128)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64)
    (he8 : e 8 = 4#64) (he10 : e 10 = 8#64) (he18 : e 18 = 15#64)
    (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64) (he23 : e 23 = io + 512#64)
    (he83 : e 83 = BitVec.ofNat 64 p) :
    let dec := decodedPairAt m io p
    let badPair : BitVec 64 := if decide (q ≤ dec.1) || decide (q ≤ dec.2) then 1#64 else 0#64
    let r := evalStoreWorldStmt [] polyOp4LoopBody e { mem := m }
    r.1 82 = (e 82 ||| badPair) ∧
    r.2.mem =
      writeU16
        (writeU16 m (io + BitVec.ofNat 64 (4 * p)) (BitVec.ofNat 16 dec.1))
        (io + BitVec.ofNat 64 (4 * p + 2)) (BitVec.ofNat 16 dec.2) := by
  dsimp only
  have hL := polyOp4_step_left io p hp e m he5 he6 he7 he10 he18 he20 he23 he83
  dsimp only at hL
  have hpres : ∀ s, swSlotNotWritten s polyOp4Left = true → (evalStoreWorldStmt [] polyOp4Left e { mem := m }).1 s = e s :=
    fun s hs => evalSW_preserves_unwritten [] s polyOp4Left hs e { mem := m }
  have hbody : evalStoreWorldStmt [] polyOp4LoopBody e { mem := m } =
      evalStoreWorldStmt [] polyOp4Right (evalStoreWorldStmt [] polyOp4Left e { mem := m }).1
        (evalStoreWorldStmt [] polyOp4Left e { mem := m }).2 := rfl
  rw [hbody]
  generalize hrL : evalStoreWorldStmt [] polyOp4Left e { mem := m } = rL at hL hpres
  rcases rL with ⟨eL, wL⟩
  dsimp only at hL hpres
  rcases hL with ⟨h91, h92, h95, hwL⟩
  subst hwL
  have h82L : eL 82 = e 82 := hpres 82 (by decide)
  have hR := polyOp4_step_right io p hp eL m
    (by rw [hpres 1 (by decide)]; exact he1)
    (by rw [hpres 6 (by decide)]; exact he6)
    (by rw [hpres 8 (by decide)]; exact he8)
    (by rw [hpres 20 (by decide)]; exact he20)
    (by rw [hpres 21 (by decide)]; exact he21)
    (by rw [hpres 83 (by decide)]; exact he83)
    h91 h92 h95
  dsimp only at hR
  rw [h82L] at hR
  exact hR

private def swForStep (it : Nat) (body : StoreWorldStmt) (i : BitVec 64) (e : SlotEnv) (w : World) :
    SlotEnv × World :=
  match evalStoreWorldStmt [] body e w with
  | (e1, w1) => (updateSlot e1 it (i + 1#64), w1)

private theorem evalSWForIter_swForStep_succ (it : Nat) (body : StoreWorldStmt)
    (base k : Nat) (e : SlotEnv) (w : World) :
    evalSWForIter (swForStep it body) base (k + 1) e w =
      let r := evalStoreWorldStmt [] body e w
      evalSWForIter (swForStep it body) (base + 1) k (updateSlot r.1 it (BitVec.ofNat 64 base + 1#64)) r.2 := rfl

private theorem evalSW_forLoop_eq (cnt it : Nat) (body : StoreWorldStmt) (n : Nat)
    (e : SlotEnv) (w : World) (hn : (e cnt).toNat = n) :
    evalStoreWorldStmt [] (.forLoop cnt it body) e w =
      evalSWForIter (swForStep it body) 0 n (updateSlot e it 0#64) w := by
  subst hn; rfl

private theorem polyOp4_loop_inv (io : BitVec 64) (mem0 : Mem) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      base + k = 128 →
      e 1 = io → e 5 = 1#64 → e 6 = 2#64 → e 7 = 3#64 →
      e 8 = 4#64 → e 10 = 8#64 → e 18 = 15#64 →
      e 20 = 511#64 → e 21 = 3329#64 → e 23 = io + 512#64 →
      e 83 = BitVec.ofNat 64 base →
      (e 82 = 0#64 ∨ e 82 = 1#64) →
      (e 82 = 0#64 ↔ ∀ p < base, (decodedPairAt mem0 io p).1 < q ∧ (decodedPairAt mem0 io p).2 < q) →
      (∀ p < base,
        readU16 m (io + BitVec.ofNat 64 (4 * p)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).1 ∧
        readU16 m (io + BitVec.ofNat 64 (4 * p + 2)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).2) →
      (∀ addr, (∀ off < 4 * base, addr ≠ io + BitVec.ofNat 64 off) → m addr = mem0 addr) →
      let res := evalSWForIter (swForStep 83 polyOp4LoopBody) base k e { mem := m }
      (res.1 82 = 0#64 ∨ res.1 82 = 1#64) ∧
      (res.1 82 = 0#64 ↔ ∀ p < 128, (decodedPairAt mem0 io p).1 < q ∧ (decodedPairAt mem0 io p).2 < q) ∧
      (∀ p < 128,
        readU16 res.2.mem (io + BitVec.ofNat 64 (4 * p)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).1 ∧
        readU16 res.2.mem (io + BitVec.ofNat 64 (4 * p + 2)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).2) ∧
      (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2.mem addr = mem0 addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e m hbk _ _ _ _ _ _ _ _ _ _ _ h01 hbad hdone hout
    have hb : base = 128 := by omega
    subst hb; exact ⟨h01, hbad, hdone, hout⟩
  | succ k ih =>
    intro e m hbk he1 he5 he6 he7 he8 he10 he18 he20 he21 he23 he83 h01 hbad hdone hout
    dsimp only
    rw [evalSWForIter_swForStep_succ]
    have hdec_eq : decodedPairAt m io base = decodedPairAt mem0 io base := by
      unfold decodedPairAt
      rw [hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
          hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega)),
          hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
    have hstep := polyOp4_step_eq io base (by omega) e m
      he1 he5 he6 he7 he8 he10 he18 he20 he21 he23 he83
    dsimp only at hstep
    rw [hdec_eq] at hstep
    rcases hstep with ⟨h82_eq, hm1_eq⟩
    have hpres_all : ∀ s, swSlotNotWritten s polyOp4LoopBody = true → (evalStoreWorldStmt [] polyOp4LoopBody e { mem := m }).1 s = e s :=
      fun s hs => evalSW_preserves_unwritten [] s polyOp4LoopBody hs e { mem := m }
    generalize hrbody : evalStoreWorldStmt [] polyOp4LoopBody e { mem := m } = rbody at h82_eq hm1_eq hpres_all ⊢
    rcases rbody with ⟨ebody, ⟨m1⟩⟩
    dsimp only at h82_eq hm1_eq hpres_all ⊢
    have he1_82 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 82 = (e 82 ||| (if decide (q ≤ (decodedPairAt mem0 io base).1) || decide (q ≤ (decodedPairAt mem0 io base).2) then 1#64 else 0#64)) := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h82_eq
    have h01_1 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 82 = 0#64 ∨ updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 82 = 1#64 := by
      rw [he1_82]
      exact bv64_or_flag_01 (e 82) _ h01
    have hbad_1 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 82 = 0#64 ↔ ∀ p < base + 1, (decodedPairAt mem0 io p).1 < q ∧ (decodedPairAt mem0 io p).2 < q := by
      rw [he1_82, bv64_or_flag_eq_zero (e 82) _ h01, hbad]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hprev, h1, h2⟩ p hp
        by_cases hpb : p = base
        · subst hpb; exact ⟨Nat.lt_of_not_le h1, Nat.lt_of_not_le h2⟩
        · exact hprev p (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) hpb)
      · intro hall
        have hb := hall base (Nat.lt_succ_self base)
        exact ⟨fun p hp => hall p (Nat.lt_succ_of_lt hp), Nat.not_le.mpr hb.1, Nat.not_le.mpr hb.2⟩
    have hdone1 : ∀ p < base + 1,
        readU16 m1 (io + BitVec.ofNat 64 (4 * p)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).1 ∧
        readU16 m1 (io + BitVec.ofNat 64 (4 * p + 2)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).2 := by
      intro p hp
      rw [hm1_eq]
      by_cases hpb : p = base
      · subst hpb
        exact readU16_writeU16_pair_at_same m io p (by omega) _ _
      · have hother := readU16_writeU16_pair_at_other m io p base (by omega) (by omega) hpb
          (BitVec.ofNat 16 (decodedPairAt mem0 io base).1)
          (BitVec.ofNat 16 (decodedPairAt mem0 io base).2)
        rw [hother.1, hother.2]
        exact hdone p (by omega)
    have hout1 : ∀ addr, (∀ off < 4 * (base + 1), addr ≠ io + BitVec.ofNat 64 off) → m1 addr = mem0 addr := by
      intro addr haddr
      rw [hm1_eq,
          writeU16_ne _ _ addr _
            (haddr (4 * base + 2) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (4 * base + 3) (by omega)),
          writeU16_ne _ _ addr _
            (haddr (4 * base) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (4 * base + 1) (by omega))]
      exact hout addr (fun off hoff => haddr off (by omega))
    have he1_1 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 1 = io := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 1 (by decide)]; exact he1
    have he1_5 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 5 = 1#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 5 (by decide)]; exact he5
    have he1_6 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 6 = 2#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 6 (by decide)]; exact he6
    have he1_7 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 7 = 3#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 7 (by decide)]; exact he7
    have he1_8 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 8 = 4#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 8 (by decide)]; exact he8
    have he1_10 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 10 = 8#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 10 (by decide)]; exact he10
    have he1_18 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 18 = 15#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 18 (by decide)]; exact he18
    have he1_20 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 20 = 511#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 20 (by decide)]; exact he20
    have he1_21 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 21 = 3329#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 21 (by decide)]; exact he21
    have he1_23 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 23 = io + 512#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 23 (by decide)]; exact he23
    have he1_83 : updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64) 83 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, Nat.reduceBEq, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact ih (base + 1) (updateSlot ebody 83 (BitVec.ofNat 64 base + 1#64)) m1 (by omega)
      he1_1 he1_5 he1_6 he1_7 he1_8 he1_10 he1_18 he1_20 he1_21 he1_23 he1_83 h01_1 hbad_1 hdone1 hout1

private theorem polyOp4_scrub_loop_inv (io : BitVec 64) (memBase : Mem) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      base + k = 256 →
      e 1 = io → e 4 = 0#64 → e 5 = 1#64 → e 20 = 511#64 → e 106 = BitVec.ofNat 64 base →
      (∀ off < 2 * base, m (io + BitVec.ofNat 64 off) = (0 : UInt8)) →
      (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → m addr = memBase addr) →
      let res := evalSWForIter (swForStep 106 polyOp4ScrubLoopBody) base k e { mem := m }
      (∀ off < 512, res.2.mem (io + BitVec.ofNat 64 off) = (0 : UInt8)) ∧
      (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2.mem addr = memBase addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e m hbk _ _ _ _ _ hscr hout
    have hb : base = 256 := by omega
    subst hb; exact ⟨hscr, hout⟩
  | succ k ih =>
    intro e m hbk he1 he4 he5 he20 he106 hscr hout
    dsimp only
    rw [evalSWForIter_swForStep_succ]
    have hm1_eq : (evalStoreWorldStmt [] polyOp4ScrubLoopBody e { mem := m }).2.mem =
        writeU16 m (io + BitVec.ofNat 64 (2 * base)) 0#16 := by
      unfold polyOp4ScrubLoopBody
      simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
                 writeStoreWidth, he1, he4, he5, he20, he106]
      have hbo : (BitVec.ofNat 64 base <<< ((1#64 : BitVec 64).toNat % 64)) &&& 511#64 =
          BitVec.ofNat 64 (2 * base) := by
        have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
        rw [h1, bv64_shl_ofNat base 1 (by omega) (by decide)]
        have h2 : base * 2 ^ 1 = 2 * base := by omega
        rw [h2, bv64_and_511_of_lt (2 * base) (by omega)]
      rw [hbo]
      rfl
    have hpres_all : ∀ s, swSlotNotWritten s polyOp4ScrubLoopBody = true → (evalStoreWorldStmt [] polyOp4ScrubLoopBody e { mem := m }).1 s = e s :=
      fun s hs => evalSW_preserves_unwritten [] s polyOp4ScrubLoopBody hs e { mem := m }
    generalize hrbody : evalStoreWorldStmt [] polyOp4ScrubLoopBody e { mem := m } = rbody at hm1_eq hpres_all ⊢
    rcases rbody with ⟨ebody, ⟨m1⟩⟩
    dsimp only at hm1_eq hpres_all ⊢
    let e1 := updateSlot ebody 106 (BitVec.ofNat 64 base + 1#64)
    have hscr1 : ∀ off < 2 * (base + 1), m1 (io + BitVec.ofNat 64 off) = (0 : UInt8) := by
      intro off hoff
      rw [hm1_eq]
      by_cases h0 : off = 2 * base
      · subst h0; rw [writeU16_at0]; rfl
      · by_cases h1 : off = 2 * base + 1
        · subst h1; rw [← bv64_add_ofNat_assoc io (2 * base) 1, writeU16_at1]; rfl
        · rw [writeU16_ne m _ _ _
                (bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
                (by rw [bv64_add_ofNat_assoc]; exact bv64_add_ofNat_ne io (by omega) (by omega) (by omega))]
          exact hscr off (by omega)
    have hout1 : ∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → m1 addr = memBase addr := by
      intro addr haddr
      rw [hm1_eq, writeU16_ne m _ addr _
            (haddr (2 * base) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (2 * base + 1) (by omega))]
      exact hout addr haddr
    exact ih (base + 1) e1 m1 (by omega)
      (by simp only [e1, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 1 (by decide)]; exact he1)
      (by simp only [e1, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 4 (by decide)]; exact he4)
      (by simp only [e1, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 5 (by decide)]; exact he5)
      (by simp only [e1, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 20 (by decide)]; exact he20)
      (by simp only [e1, updateSlot, Nat.reduceBEq, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
      hscr1 hout1

private theorem evalSW_setConst_pair (dst : Nat) (imm : BitVec 64) (s : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair (.setConst dst imm) s) e w =
      evalStoreWorldStmt [] s (updateSlot e dst imm) w := rfl

private theorem evalSW_pair_setConst (s : StoreWorldStmt) (dst : Nat) (imm : BitVec 64) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair s (.setConst dst imm)) e w =
      let r := evalStoreWorldStmt [] s e w
      (updateSlot r.1 dst imm, r.2) := rfl

private theorem evalSW_pair_copy (s : StoreWorldStmt) (dst src : Nat) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair s (.copy dst src)) e w =
      let r := evalStoreWorldStmt [] s e w
      (updateSlot r.1 dst (r.1 src), r.2) := rfl

private theorem mlkem1024Poly_eval_op4_valid (ctx io arg : BitVec 64) (mem0 : Mem)
    (hvalid : ∀ p < 128, (decodedPairAt mem0 io p).1 < q ∧ (decodedPairAt mem0 io p).2 < q) :
    let res := evalStoreWorldProg mlkem1024PolyProg [] ctx io 4#64 arg mem0
    res.1 = 0#64 ∧
    (∀ p < 128,
      readU16 res.2 (io + BitVec.ofNat 64 (4 * p)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).1 ∧
      readU16 res.2 (io + BitVec.ofNat 64 (4 * p + 2)) = BitVec.ofNat 16 (decodedPairAt mem0 io p).2) ∧
    (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2 addr = mem0 addr) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 4#64 arg mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 4#64 arg) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; rfl
  have he26 : e0 26 = 0#64 := by rw [hinv.s26]; rfl
  have he27 : e0 27 = 0#64 := by rw [hinv.s27]; rfl
  have he28 : e0 28 = 1#64 := by rw [hinv.s28]; rfl
  let e1 := updateSlot e0 82 0#64
  have h14 : (e1 14).toNat = 128 := by simp [e1, updateSlot, hinv.s14]
  have hloop := polyOp4_loop_inv io mem0 0 128 (updateSlot e1 83 0#64) mem0 rfl
    (by simp [e1, updateSlot, hinv.s1])
    (by simp [e1, updateSlot, hinv.s5])
    (by simp [e1, updateSlot, hinv.s6])
    (by simp [e1, updateSlot, hinv.s7])
    (by simp [e1, updateSlot, hinv.s8])
    (by simp [e1, updateSlot, hinv.s10])
    (by simp [e1, updateSlot, hinv.s18])
    (by simp [e1, updateSlot, hinv.s20])
    (by simp [e1, updateSlot, hinv.s21])
    (by simp [e1, updateSlot, hinv.s23])
    (by simp [updateSlot])
    (Or.inl (by simp [e1, updateSlot]))
    (by simp [e1, updateSlot])
    (fun _ hp => by omega) (fun _ _ => rfl)
  dsimp only at hloop
  rw [← evalSW_forLoop_eq 14 83 polyOp4LoopBody 128 e1 { mem := mem0 } h14] at hloop
  have hpres4 : (evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 }).1 4 = e1 4 :=
    evalSW_preserves_unwritten [] 4 (.forLoop 14 83 polyOp4LoopBody) (by decide) e1 { mem := mem0 }
  generalize hrl4 : evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 } = rl4 at hloop hpres4
  rcases rl4 with ⟨e2, w2⟩
  dsimp only at hloop hpres4
  rcases hloop with ⟨_, hbad_iff, hdone, hout⟩
  have h82_zero : e2 82 = 0#64 := hbad_iff.mpr hvalid
  have hop4_eval : evalStoreWorldStmt [] polyIfOp4 e0 { mem := mem0 } = (updateSlot e2 24 (e2 4), w2) := by
    rw [polyIfOp4, eval_ifNz_true 28 polyOp4Body e0 { mem := mem0 } he28, polyOp4Body,
        evalSW_setConst_pair]
    rw [evalSW_pair [] (.forLoop 14 83 polyOp4LoopBody) _ e1 { mem := mem0 } hrl4]
    simp only [evalStoreWorldStmt, h82_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have he3_29 : (updateSlot e2 24 (e2 4)) 29 = 0#64 := by
    have h29 : (evalStoreWorldStmt [] polyIfOp4 e0 { mem := mem0 }).1 29 = e0 29 :=
      evalSW_preserves_unwritten [] 29 polyIfOp4 (by decide) e0 { mem := mem0 }
    rw [hop4_eval] at h29
    dsimp only at h29
    rw [h29, hinv.s29]; rfl
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } = (updateSlot e2 24 (e2 4), w2) := by
    unfold polyMainOps
    apply evalSW_pair [] (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3)) (.pair polyIfOp4 polyIfOp5) e0 { mem := mem0 }
    · apply evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 }
        (eval_ifNz_false 25 polyOp1Body e0 { mem := mem0 } he25)
      apply evalSW_pair [] polyIfOp2 polyIfOp3 e0 { mem := mem0 }
        (eval_ifNz_false 26 polyOp2Body e0 { mem := mem0 } he26)
      exact eval_ifNz_false 27 polyOp3Body e0 { mem := mem0 } he27
    · apply evalSW_pair [] polyIfOp4 polyIfOp5 e0 { mem := mem0 } hop4_eval
      exact eval_ifNz_false 29 polyOp5Body (updateSlot e2 24 (e2 4)) w2 he3_29
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 4#64 arg) { mem := mem0 } hr hmain
  rw [hfull]
  dsimp only
  have hrc_val : updateSlot e2 24 (e2 4) 24 = 0#64 := by
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte, hpres4]
    simp [e1, updateSlot, hinv.s4]
  exact ⟨hrc_val, hdone, hout⟩

private theorem mlkem1024Poly_eval_op4_reject (ctx io arg : BitVec 64) (mem0 : Mem)
    (hbad : ∃ p < 128, q ≤ (decodedPairAt mem0 io p).1 ∨ q ≤ (decodedPairAt mem0 io p).2) :
    let res := evalStoreWorldProg mlkem1024PolyProg [] ctx io 4#64 arg mem0
    res.1 = 0xffffffffffffffea#64 ∧
    (∀ off < 512, res.2 (io + BitVec.ofNat 64 off) = (0 : UInt8)) ∧
    (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2 addr = mem0 addr) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 4#64 arg mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 4#64 arg) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; rfl
  have he26 : e0 26 = 0#64 := by rw [hinv.s26]; rfl
  have he27 : e0 27 = 0#64 := by rw [hinv.s27]; rfl
  have he28 : e0 28 = 1#64 := by rw [hinv.s28]; rfl
  let e1 := updateSlot e0 82 0#64
  have h14 : (e1 14).toNat = 128 := by simp [e1, updateSlot, hinv.s14]
  have hloop := polyOp4_loop_inv io mem0 0 128 (updateSlot e1 83 0#64) mem0 rfl
    (by simp [e1, updateSlot, hinv.s1])
    (by simp [e1, updateSlot, hinv.s5])
    (by simp [e1, updateSlot, hinv.s6])
    (by simp [e1, updateSlot, hinv.s7])
    (by simp [e1, updateSlot, hinv.s8])
    (by simp [e1, updateSlot, hinv.s10])
    (by simp [e1, updateSlot, hinv.s18])
    (by simp [e1, updateSlot, hinv.s20])
    (by simp [e1, updateSlot, hinv.s21])
    (by simp [e1, updateSlot, hinv.s23])
    (by simp [updateSlot])
    (Or.inl (by simp [e1, updateSlot]))
    (by simp [e1, updateSlot])
    (fun _ hp => by omega) (fun _ _ => rfl)
  dsimp only at hloop
  rw [← evalSW_forLoop_eq 14 83 polyOp4LoopBody 128 e1 { mem := mem0 } h14] at hloop
  have hp1 : (evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 }).1 1 = e1 1 :=
    evalSW_preserves_unwritten [] 1 (.forLoop 14 83 polyOp4LoopBody) (by decide) e1 { mem := mem0 }
  have hp4 : (evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 }).1 4 = e1 4 :=
    evalSW_preserves_unwritten [] 4 (.forLoop 14 83 polyOp4LoopBody) (by decide) e1 { mem := mem0 }
  have hp5 : (evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 }).1 5 = e1 5 :=
    evalSW_preserves_unwritten [] 5 (.forLoop 14 83 polyOp4LoopBody) (by decide) e1 { mem := mem0 }
  have hp15 : (evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 }).1 15 = e1 15 :=
    evalSW_preserves_unwritten [] 15 (.forLoop 14 83 polyOp4LoopBody) (by decide) e1 { mem := mem0 }
  have hp20 : (evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 }).1 20 = e1 20 :=
    evalSW_preserves_unwritten [] 20 (.forLoop 14 83 polyOp4LoopBody) (by decide) e1 { mem := mem0 }
  generalize hrl4 : evalStoreWorldStmt [] (.forLoop 14 83 polyOp4LoopBody) e1 { mem := mem0 } = rl4 at hloop hp1 hp4 hp5 hp15 hp20
  rcases rl4 with ⟨e2, w2⟩
  dsimp only at hloop hp1 hp4 hp5 hp15 hp20
  rcases hloop with ⟨h01, hbad_iff, _, hw2_out⟩
  have h82_one : e2 82 = 1#64 := by
    rcases h01 with hz | ho
    · exfalso
      rcases hbad with ⟨p, hp, hge⟩
      have hall := hbad_iff.mp hz p hp
      omega
    · exact ho
  have h15 : (e2 15).toNat = 256 := by rw [hp15]; simp [e1, updateSlot, hinv.s15]
  have hscrub := polyOp4_scrub_loop_inv io mem0 0 256 (updateSlot e2 106 0#64) w2.mem rfl
    (by simp [updateSlot, hp1, e1, hinv.s1])
    (by simp [updateSlot, hp4, e1, hinv.s4])
    (by simp [updateSlot, hp5, e1, hinv.s5])
    (by simp [updateSlot, hp20, e1, hinv.s20])
    (by simp [updateSlot])
    (fun _ hoff => by omega) hw2_out
  dsimp only at hscrub
  rw [← evalSW_forLoop_eq 15 106 polyOp4ScrubLoopBody 256 e2 w2 h15] at hscrub
  generalize hrscr : evalStoreWorldStmt [] (.forLoop 15 106 polyOp4ScrubLoopBody) e2 w2 = rscr at hscrub
  rcases rscr with ⟨e2s, w3⟩
  dsimp only at hscrub
  have hop4_eval : evalStoreWorldStmt [] polyIfOp4 e0 { mem := mem0 } =
      (updateSlot e2s 24 0xffffffffffffffea#64, w3) := by
    rw [polyIfOp4, eval_ifNz_true 28 polyOp4Body e0 { mem := mem0 } he28, polyOp4Body,
        evalSW_setConst_pair]
    rw [evalSW_pair [] (.forLoop 14 83 polyOp4LoopBody) _ e1 { mem := mem0 } hrl4]
    simp only [evalStoreWorldStmt, h82_one]
    rw [polyOp4ScrubBranch, evalSW_pair_setConst, hrscr]
    rfl
  have he3_29 : (updateSlot e2s 24 0xffffffffffffffea#64) 29 = 0#64 := by
    have h29 : (evalStoreWorldStmt [] polyIfOp4 e0 { mem := mem0 }).1 29 = e0 29 :=
      evalSW_preserves_unwritten [] 29 polyIfOp4 (by decide) e0 { mem := mem0 }
    rw [hop4_eval] at h29
    dsimp only at h29
    rw [h29, hinv.s29]; rfl
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } =
      (updateSlot e2s 24 0xffffffffffffffea#64, w3) := by
    unfold polyMainOps
    apply evalSW_pair [] (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3)) (.pair polyIfOp4 polyIfOp5) e0 { mem := mem0 }
    · apply evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 }
        (eval_ifNz_false 25 polyOp1Body e0 { mem := mem0 } he25)
      apply evalSW_pair [] polyIfOp2 polyIfOp3 e0 { mem := mem0 }
        (eval_ifNz_false 26 polyOp2Body e0 { mem := mem0 } he26)
      exact eval_ifNz_false 27 polyOp3Body e0 { mem := mem0 } he27
    · apply evalSW_pair [] polyIfOp4 polyIfOp5 e0 { mem := mem0 } hop4_eval
      exact eval_ifNz_false 29 polyOp5Body (updateSlot e2s 24 0xffffffffffffffea#64) w3 he3_29
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 4#64 arg) { mem := mem0 } hr hmain
  rw [hfull]
  dsimp only
  have hrc_val : updateSlot e2s 24 0xffffffffffffffea#64 24 = 0xffffffffffffffea#64 := rfl
  exact ⟨hrc_val, hscrub.1, hscrub.2⟩

/-- **Theorem (`mlkem1024Poly_x86_bytes_decode12_valid_eq`)**:
UNIVERSAL FIPS 203 `ByteDecode_12` + §7.2 encapsulation-key modulus check (`< 3329`) on the
verbatim 4,644-byte binary: when ALL 256 decoded 12-bit coefficients are `< 3329`, returns
`0#64` and writes the exact 256 canonical coefficients into `io[0..512)`, preserving all
memory outside `io[0..512)`. -/
theorem mlkem1024Poly_x86_bytes_decode12_valid_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (hvalid : ∀ p < 128, (decodedPairAt init.mem0 init.rsi p).1 < q ∧ (decodedPairAt init.mem0 init.rsi p).2 < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ p < 128,
          readU16 post.mem (init.rsi + BitVec.ofNat 64 (4 * p)) = BitVec.ofNat 16 (decodedPairAt init.mem0 init.rsi p).1 ∧
          readU16 post.mem (init.rsi + BitVec.ofNat 64 (4 * p + 2)) = BitVec.ofNat 16 (decodedPairAt init.mem0 init.rsi p).2) ∧
        (∀ i < 256, (readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < q) ∧
        (∀ addr, (∀ off < 512, addr ≠ init.rsi + BitVec.ofNat 64 off) → post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem = (evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmem
  rw [hop] at hrax hmemEq
  rcases mlkem1024Poly_eval_op4_valid init.rdi init.rsi init.rcx init.mem0 hvalid with ⟨hrc, hpairs, hout⟩
  rw [hrc] at hrax
  rw [← hmemEq] at hpairs hout
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, hpairs, ?_, hout, hstk⟩
  intro i hi
  have hp := hpairs (i / 2) (by omega)
  have hvp := hvalid (i / 2) (by omega)
  by_cases hev : i % 2 = 0
  · rw [show 2 * i = 4 * (i / 2) by omega, hp.1]
    have h16 : (decodedPairAt init.mem0 init.rsi (i / 2)).1 < 2 ^ 16 := by unfold q at hvp; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]; exact hvp.1
  · rw [show 2 * i = 4 * (i / 2) + 2 by omega, hp.2]
    have h16 : (decodedPairAt init.mem0 init.rsi (i / 2)).2 < 2 ^ 16 := by unfold q at hvp; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]; exact hvp.2

/-- **Theorem (`mlkem1024Poly_x86_bytes_decode12_reject_scrub`)**:
UNIVERSAL FIPS 203 §7.2 encapsulation-key modulus rejection & zero-scrubbing theorem proved
directly on the verbatim 4,644-byte binary: if ANY of the 256 decoded 12-bit coefficients is
`≥ 3329`, the binary deterministically returns `-22#64` (`0xffffffffffffffea#64`) AND scrubs
ALL 512 bytes of `io[0..512)` to `0#8` while preserving all memory outside `io[0..512)`! -/
theorem mlkem1024Poly_x86_bytes_decode12_reject_scrub
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (hbad : ∃ p < 128, q ≤ (decodedPairAt init.mem0 init.rsi p).1 ∨ q ≤ (decodedPairAt init.mem0 init.rsi p).2)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffea#64 ∧
        (∀ off < 512, post.mem (init.rsi + BitVec.ofNat 64 off) = (0 : UInt8)) ∧
        (∀ addr, (∀ off < 512, addr ≠ init.rsi + BitVec.ofNat 64 off) → post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem = (evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmem
  rw [hop] at hrax hmemEq
  rcases mlkem1024Poly_eval_op4_reject init.rdi init.rsi init.rcx init.mem0 hbad with ⟨hrc, hscr, hout⟩
  rw [hrc] at hrax
  rw [← hmemEq] at hscr hout
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hscr, hout, hstk⟩

/-! ============================================================================
    SECTION 11: Op 5 — FIPS 203 `SamplePolyCBD_2` (Algorithm 8, `η = 2`)
    ============================================================================ -/

private theorem bv64_cbd2_nibble_eq (sb shift : Nat) (hsb : sb < 256)
    (hsh : shift = 0 ∨ shift = 4) :
    let v := BitVec.ofNat 64 sb
    let b0 := (v >>> shift) &&& 1#64
    let b1 := (v >>> (shift + 1)) &&& 1#64
    let b2 := (v >>> (shift + 2)) &&& 1#64
    let b3 := (v >>> (shift + 3)) &&& 1#64
    let x := b0 + b1
    let y := b2 + b3
    let dsub := (x + 3329#64) - y
    let dge : BitVec 64 := if BitVec.ule 3329#64 dsub then 1#64 else 0#64
    dsub - dge * 3329#64 = BitVec.ofNat 64 (cbd2Coeff ((sb / 2 ^ shift) % 16)) := by
  dsimp only
  have hbit : ∀ k, k < 8 → ((BitVec.ofNat 64 sb >>> k) &&& 1#64) = BitVec.ofNat 64 ((sb / 2 ^ k) % 2) := by
    intro k hk
    rw [bv64_shr_ofNat sb k (by omega)]
    change BitVec.ofNat 64 (sb / 2 ^ k) &&& BitVec.ofNat 64 (2 ^ 1 - 1) = _
    rw [bv64_and_pow2_sub_one _ 1 (by decide)]
    have hlt : sb / 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hb0 := hbit shift (by rcases hsh with rfl | rfl <;> omega)
  have hb1 := hbit (shift + 1) (by rcases hsh with rfl | rfl <;> omega)
  have hb2 := hbit (shift + 2) (by rcases hsh with rfl | rfl <;> omega)
  have hb3 := hbit (shift + 3) (by rcases hsh with rfl | rfl <;> omega)
  rw [hb0, hb1, hb2, hb3]
  let n0 := (sb / 2 ^ shift) % 2
  let n1 := (sb / 2 ^ (shift + 1)) % 2
  let n2 := (sb / 2 ^ (shift + 2)) % 2
  let n3 := (sb / 2 ^ (shift + 3)) % 2
  have hn0 : n0 = ((sb / 2 ^ shift) % 16) % 2 := by
    rcases hsh with rfl | rfl <;> omega
  have hn1 : n1 = (((sb / 2 ^ shift) % 16) / 2) % 2 := by
    rcases hsh with rfl | rfl <;> omega
  have hn2 : n2 = (((sb / 2 ^ shift) % 16) / 4) % 2 := by
    rcases hsh with rfl | rfl <;> omega
  have hn3 : n3 = (((sb / 2 ^ shift) % 16) / 8) % 2 := by
    rcases hsh with rfl | rfl <;> omega
  have hx_eq : BitVec.ofNat 64 n0 + BitVec.ofNat 64 n1 = BitVec.ofNat 64 (n0 + n1) :=
    bv64_add_ofNat_lt (by omega)
  have hy_eq : BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3 = BitVec.ofNat 64 (n2 + n3) :=
    bv64_add_ofNat_lt (by omega)
  rw [hx_eq, hy_eq]
  have hdsub : (BitVec.ofNat 64 (n0 + n1) + 3329#64) - BitVec.ofNat 64 (n2 + n3) =
      BitVec.ofNat 64 (n0 + n1 + 3329 - (n2 + n3)) := by
    rw [show (3329#64 : BitVec 64) = BitVec.ofNat 64 3329 from rfl,
        bv64_add_ofNat_lt (by omega),
        bv64_sub_ofNat_lt (by omega) (by omega)]
  rw [hdsub]
  have hule : BitVec.ule 3329#64 (BitVec.ofNat 64 (n0 + n1 + 3329 - (n2 + n3))) =
      decide (3329 ≤ n0 + n1 + 3329 - (n2 + n3)) := by
    unfold BitVec.ule
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3329 < 2 ^ 64),
               Nat.mod_eq_of_lt (by omega : n0 + n1 + 3329 - (n2 + n3) < 2 ^ 64)]
  rw [hule]
  unfold cbd2Coeff q
  dsimp only
  rw [← hn0, ← hn1, ← hn2, ← hn3]
  by_cases hge : 3329 ≤ n0 + n1 + 3329 - (n2 + n3)
  · simp only [decide_eq_true hge, ↓reduceIte]
    have hmul1 : (1#64 : BitVec 64) * 3329#64 = BitVec.ofNat 64 3329 := rfl
    rw [hmul1, bv64_sub_ofNat_lt hge (by omega)]
    simp only [hge, ↓reduceIte]
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
    have hmul0 : (0#64 : BitVec 64) * 3329#64 = BitVec.ofNat 64 0 := rfl
    rw [hmul0, bv64_sub_ofNat_lt (Nat.zero_le _) (by omega), Nat.sub_zero]
    simp only [hge, ↓reduceIte]

private def polyOp5Q1 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.binOp .band 110 109 20) (.load .ram .u8 111 23 110))
           (.pair (.binOp .band 112 111 5) (.binOp .shr 113 111 5)))
    (.pair (.pair (.binOp .band 114 113 5) (.binOp .add 115 112 114))
           (.pair (.binOp .shr 116 111 6) (.pair (.binOp .band 117 116 5) (.binOp .shr 118 111 7))))

private def polyOp5Q2 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.binOp .band 119 118 5) (.binOp .add 120 117 119))
           (.pair (.binOp .add 121 115 21) (.pair (.binOp .sub 122 121 120) (.binOp .ule 123 21 122))))
    (.pair (.pair (.binOp .mul 124 123 21) (.binOp .sub 125 122 124))
           (.pair (.binOp .shr 126 111 8) (.pair (.binOp .band 127 126 5) (.binOp .shr 128 111 9))))

private def polyOp5Q3 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.binOp .band 129 128 5) (.binOp .add 130 127 129))
           (.pair (.setConst 131 (0x0000000000000006#64)) (.pair (.setConst 132 (0x0000000000000007#64)) (.binOp .shr 133 111 131))))
    (.pair (.pair (.binOp .band 134 133 5) (.binOp .shr 135 111 132))
           (.pair (.binOp .band 136 135 5) (.pair (.binOp .add 137 134 136) (.binOp .add 138 130 21))))

private def polyOp5Q4 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.binOp .sub 139 138 137) (.binOp .ule 140 21 139))
           (.pair (.binOp .mul 141 140 21) (.pair (.binOp .sub 142 139 141) (.binOp .shl 143 109 6))))
    (.pair (.pair (.binOp .band 144 143 20) (.binOp .add 145 143 6))
           (.pair (.binOp .band 146 145 20) (.pair (.store .ram .u16 1 144 125) (.store .ram .u16 1 146 142))))

private theorem polyOp5_step_q1_raw (io : BitVec 64) (k : Nat)
    (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64)
    (he20 : e 20 = 511#64) (he23 : e 23 = io + 512#64) (he109 : e 109 = BitVec.ofNat 64 k) :
    let v := BitVec.zeroExtend 64 (readU8Bv m (io + 512#64 + (BitVec.ofNat 64 k &&& 511#64)))
    let r := evalStoreWorldStmt [] polyOp5Q1 e { mem := m }
    r.1 111 = v ∧
    r.1 115 = (v &&& 1#64) + ((v >>> 1) &&& 1#64) ∧
    r.1 117 = ((v >>> 2) &&& 1#64) ∧
    r.1 118 = (v >>> 3) ∧
    r.2 = { mem := m } := by
  dsimp only [polyOp5Q1, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth]
  rw [he5, he6, he7, he20, he23, he109]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem polyOp5_step_q1 (io : BitVec 64) (k : Nat) (hk : k < 128)
    (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64)
    (he20 : e 20 = 511#64) (he23 : e 23 = io + 512#64) (he109 : e 109 = BitVec.ofNat 64 k) :
    let v := BitVec.ofNat 64 (m (io + BitVec.ofNat 64 (512 + k))).toNat
    let r := evalStoreWorldStmt [] polyOp5Q1 e { mem := m }
    r.1 111 = v ∧
    r.1 115 = ((v >>> 0) &&& 1#64) + ((v >>> 1) &&& 1#64) ∧
    r.1 117 = ((v >>> 2) &&& 1#64) ∧
    r.1 118 = (v >>> 3) ∧
    r.2 = { mem := m } := by
  have hraw := polyOp5_step_q1_raw io k e m he5 he6 he7 he20 he23 he109
  dsimp only at hraw ⊢
  have hv : BitVec.zeroExtend 64 (readU8Bv m (io + 512#64 + (BitVec.ofNat 64 k &&& 511#64))) =
      BitVec.ofNat 64 (m (io + BitVec.ofNat 64 (512 + k))).toNat := by
    rw [bv64_and_511_of_lt k (by omega), bv64_add_ofNat_assoc io 512 k]
    simp only [readU8Bv, zeroExtend64_bv8, UInt8.toNat_toBitVec]
  rw [hv] at hraw
  rw [BitVec.ushiftRight_zero]
  exact hraw

private theorem polyOp5_step_q2_raw (sb : Nat)
    (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he8 : e 8 = 4#64) (he9 : e 9 = 5#64) (he21 : e 21 = 3329#64)
    (he111 : e 111 = BitVec.ofNat 64 sb)
    (he115 : e 115 = ((BitVec.ofNat 64 sb >>> 0) &&& 1#64) + ((BitVec.ofNat 64 sb >>> 1) &&& 1#64))
    (he117 : e 117 = ((BitVec.ofNat 64 sb >>> 2) &&& 1#64))
    (he118 : e 118 = (BitVec.ofNat 64 sb >>> 3)) :
    let v := BitVec.ofNat 64 sb
    let x := ((v >>> 0) &&& 1#64) + ((v >>> 1) &&& 1#64)
    let y := ((v >>> 2) &&& 1#64) + ((v >>> 3) &&& 1#64)
    let dsub := (x + 3329#64) - y
    let dge : BitVec 64 := if BitVec.ule 3329#64 dsub then 1#64 else 0#64
    let r := evalStoreWorldStmt [] polyOp5Q2 e { mem := m }
    r.1 125 = dsub - dge * 3329#64 ∧
    r.1 127 = ((v >>> 4) &&& 1#64) ∧
    r.1 128 = (v >>> 5) ∧
    r.2 = { mem := m } := by
  dsimp only [polyOp5Q2, evalStoreWorldStmt, evalScalarBinOp, updateSlot]
  rw [he5, he8, he9, he21, he111, he115, he117, he118]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem polyOp5_step_q2 (sb : Nat) (hsb : sb < 256)
    (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he8 : e 8 = 4#64) (he9 : e 9 = 5#64) (he21 : e 21 = 3329#64)
    (he111 : e 111 = BitVec.ofNat 64 sb)
    (he115 : e 115 = ((BitVec.ofNat 64 sb >>> 0) &&& 1#64) + ((BitVec.ofNat 64 sb >>> 1) &&& 1#64))
    (he117 : e 117 = ((BitVec.ofNat 64 sb >>> 2) &&& 1#64))
    (he118 : e 118 = (BitVec.ofNat 64 sb >>> 3)) :
    let v := BitVec.ofNat 64 sb
    let r := evalStoreWorldStmt [] polyOp5Q2 e { mem := m }
    r.1 125 = BitVec.ofNat 64 (cbd2Coeff (sb % 16)) ∧
    r.1 127 = ((v >>> 4) &&& 1#64) ∧
    r.1 128 = (v >>> 5) ∧
    r.2 = { mem := m } := by
  have hraw := polyOp5_step_q2_raw sb e m he5 he8 he9 he21 he111 he115 he117 he118
  dsimp only at hraw ⊢
  rcases hraw with ⟨h125, h127, h128, hw⟩
  refine ⟨?_, h127, h128, hw⟩
  rw [h125]
  have hlo := bv64_cbd2_nibble_eq sb 0 hsb (Or.inl rfl)
  dsimp only at hlo
  have hdiv1 : sb / 2 ^ 0 = sb := by simp
  rw [hdiv1] at hlo
  exact hlo

private theorem polyOp5_step_q3 (sb : Nat)
    (e : SlotEnv) (m : Mem)
    (he5 : e 5 = 1#64) (he21 : e 21 = 3329#64)
    (he111 : e 111 = BitVec.ofNat 64 sb)
    (he127 : e 127 = ((BitVec.ofNat 64 sb >>> 4) &&& 1#64))
    (he128 : e 128 = (BitVec.ofNat 64 sb >>> 5)) :
    let v := BitVec.ofNat 64 sb
    let r := evalStoreWorldStmt [] polyOp5Q3 e { mem := m }
    r.1 137 = ((v >>> 6) &&& 1#64) + ((v >>> 7) &&& 1#64) ∧
    r.1 138 = (((v >>> 4) &&& 1#64) + ((v >>> 5) &&& 1#64)) + 3329#64 ∧
    r.2 = { mem := m } := by
  dsimp only [polyOp5Q3, evalStoreWorldStmt, evalScalarBinOp, updateSlot]
  rw [he5, he21, he111, he127, he128]
  exact ⟨rfl, rfl, rfl⟩

private theorem polyOp5_step_q4_raw (io : BitVec 64) (k sb : Nat)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he6 : e 6 = 2#64) (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64)
    (he109 : e 109 = BitVec.ofNat 64 k)
    (he125 : e 125 = BitVec.ofNat 64 (cbd2Coeff (sb % 16)))
    (he137 : e 137 = ((BitVec.ofNat 64 sb >>> 6) &&& 1#64) + ((BitVec.ofNat 64 sb >>> 7) &&& 1#64))
    (he138 : e 138 = (((BitVec.ofNat 64 sb >>> 4) &&& 1#64) + ((BitVec.ofNat 64 sb >>> 5) &&& 1#64)) + 3329#64) :
    let v := BitVec.ofNat 64 sb
    let x := ((v >>> 4) &&& 1#64) + ((v >>> 5) &&& 1#64)
    let y := ((v >>> 6) &&& 1#64) + ((v >>> 7) &&& 1#64)
    let dsub := (x + 3329#64) - y
    let dge : BitVec 64 := if BitVec.ule 3329#64 dsub then 1#64 else 0#64
    let o0 := (BitVec.ofNat 64 k <<< ((2#64 : BitVec 64).toNat % 64)) &&& 511#64
    let o1 := ((BitVec.ofNat 64 k <<< ((2#64 : BitVec 64).toNat % 64)) + 2#64) &&& 511#64
    (evalStoreWorldStmt [] polyOp5Q4 e { mem := m }).2.mem =
      writeU16
        (writeU16 m (io + o0) (BitVec.extractLsb' 0 16 (BitVec.ofNat 64 (cbd2Coeff (sb % 16)))))
        (io + o1) (BitVec.extractLsb' 0 16 (dsub - dge * 3329#64)) := by
  dsimp only [polyOp5Q4, evalStoreWorldStmt, evalScalarBinOp, updateSlot, writeStoreWidth]
  rw [he1, he6, he20, he21, he109, he125, he137, he138]
  rfl

private theorem polyOp5_step_q4 (io : BitVec 64) (k sb : Nat) (hk : k < 128) (hsb : sb < 256)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he6 : e 6 = 2#64) (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64)
    (he109 : e 109 = BitVec.ofNat 64 k)
    (he125 : e 125 = BitVec.ofNat 64 (cbd2Coeff (sb % 16)))
    (he137 : e 137 = ((BitVec.ofNat 64 sb >>> 6) &&& 1#64) + ((BitVec.ofNat 64 sb >>> 7) &&& 1#64))
    (he138 : e 138 = (((BitVec.ofNat 64 sb >>> 4) &&& 1#64) + ((BitVec.ofNat 64 sb >>> 5) &&& 1#64)) + 3329#64) :
    (evalStoreWorldStmt [] polyOp5Q4 e { mem := m }).2.mem =
      writeU16
        (writeU16 m (io + BitVec.ofNat 64 (4 * k)) (BitVec.ofNat 16 (cbd2Coeff (sb % 16))))
        (io + BitVec.ofNat 64 (4 * k + 2)) (BitVec.ofNat 16 (cbd2Coeff (sb / 16))) := by
  have hraw := polyOp5_step_q4_raw io k sb e m he1 he6 he20 he21 he109 he125 he137 he138
  dsimp only at hraw
  rw [hraw]
  have hf0 := bv64_idx_shl2_and511 k (by omega)
  have hf1 := bv64_idx_shl2_add2_and511 k (by omega)
  rw [hf0, hf1]
  have hhi := bv64_cbd2_nibble_eq sb 4 hsb (Or.inr rfl)
  dsimp only at hhi
  have hdiv16 : (sb / 2 ^ 4) % 16 = sb / 16 := by omega
  rw [hdiv16] at hhi
  rw [hhi, bv64_extract16_ofNat, bv64_extract16_ofNat]

private theorem polyOp5LoopBody_eq :
    polyOp5LoopBody = .pair (.pair polyOp5Q1 polyOp5Q2) (.pair polyOp5Q3 polyOp5Q4) := rfl

private theorem evalSW_pair_unfold (s1 s2 : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair s1 s2) e w =
      evalStoreWorldStmt [] s2 (evalStoreWorldStmt [] s1 e w).1 (evalStoreWorldStmt [] s1 e w).2 := rfl

private theorem polyOp5_step_eq (io : BitVec 64) (k : Nat) (hk : k < 128)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = io) (he5 : e 5 = 1#64) (he6 : e 6 = 2#64) (he7 : e 7 = 3#64)
    (he8 : e 8 = 4#64) (he9 : e 9 = 5#64) (he20 : e 20 = 511#64) (he21 : e 21 = 3329#64)
    (he23 : e 23 = io + 512#64) (he109 : e 109 = BitVec.ofNat 64 k) :
    let sb := (m (io + BitVec.ofNat 64 (512 + k))).toNat
    (evalStoreWorldStmt [] polyOp5LoopBody e { mem := m }).2.mem =
      writeU16
        (writeU16 m (io + BitVec.ofNat 64 (4 * k)) (BitVec.ofNat 16 (cbd2Coeff (sb % 16))))
        (io + BitVec.ofNat 64 (4 * k + 2)) (BitVec.ofNat 16 (cbd2Coeff (sb / 16))) := by
  dsimp only
  let sb := (m (io + BitVec.ofNat 64 (512 + k))).toNat
  have hsbLt : sb < 256 := (m (io + BitVec.ofNat 64 (512 + k))).toBitVec.isLt
  rw [polyOp5LoopBody_eq, evalSW_pair_unfold, evalSW_pair_unfold polyOp5Q1 polyOp5Q2]
  have hQ1 := polyOp5_step_q1 io k hk e m he5 he6 he7 he20 he23 he109
  dsimp only at hQ1
  have hp1 : ∀ s, swSlotNotWritten s polyOp5Q1 = true → (evalStoreWorldStmt [] polyOp5Q1 e { mem := m }).1 s = e s :=
    fun s hs => evalSW_preserves_unwritten [] s polyOp5Q1 hs e { mem := m }
  generalize hr1 : evalStoreWorldStmt [] polyOp5Q1 e { mem := m } = r1 at hQ1 hp1
  rcases r1 with ⟨e1, w1⟩; dsimp only at hQ1 hp1
  rcases hQ1 with ⟨h111, h115, h117, h118, hw1⟩; subst hw1
  have hQ2 := polyOp5_step_q2 sb hsbLt e1 m
    (by rw [hp1 5 (by decide)]; exact he5)
    (by rw [hp1 8 (by decide)]; exact he8)
    (by rw [hp1 9 (by decide)]; exact he9)
    (by rw [hp1 21 (by decide)]; exact he21)
    h111 h115 h117 h118
  dsimp only at hQ2
  have hp2 : ∀ s, swSlotNotWritten s polyOp5Q2 = true → (evalStoreWorldStmt [] polyOp5Q2 e1 { mem := m }).1 s = e1 s :=
    fun s hs => evalSW_preserves_unwritten [] s polyOp5Q2 hs e1 { mem := m }
  generalize hr2 : evalStoreWorldStmt [] polyOp5Q2 e1 { mem := m } = r2 at hQ2 hp2
  rcases r2 with ⟨e2, w2⟩; dsimp only at hQ2 hp2
  rcases hQ2 with ⟨h125, h127, h128, hw2⟩; subst hw2
  rw [evalSW_pair_unfold polyOp5Q3 polyOp5Q4]
  have hQ3 := polyOp5_step_q3 sb e2 m
    (by rw [hp2 5 (by decide), hp1 5 (by decide)]; exact he5)
    (by rw [hp2 21 (by decide), hp1 21 (by decide)]; exact he21)
    (by rw [hp2 111 (by decide)]; exact h111)
    h127 h128
  dsimp only at hQ3
  have hp3 : ∀ s, swSlotNotWritten s polyOp5Q3 = true → (evalStoreWorldStmt [] polyOp5Q3 e2 { mem := m }).1 s = e2 s :=
    fun s hs => evalSW_preserves_unwritten [] s polyOp5Q3 hs e2 { mem := m }
  generalize hr3 : evalStoreWorldStmt [] polyOp5Q3 e2 { mem := m } = r3 at hQ3 hp3
  rcases r3 with ⟨e3, w3⟩; dsimp only at hQ3 hp3
  rcases hQ3 with ⟨h137, h138, hw3⟩; subst hw3
  exact polyOp5_step_q4 io k sb hk hsbLt e3 m
    (by rw [hp3 1 (by decide), hp2 1 (by decide), hp1 1 (by decide)]; exact he1)
    (by rw [hp3 6 (by decide), hp2 6 (by decide), hp1 6 (by decide)]; exact he6)
    (by rw [hp3 20 (by decide), hp2 20 (by decide), hp1 20 (by decide)]; exact he20)
    (by rw [hp3 21 (by decide), hp2 21 (by decide), hp1 21 (by decide)]; exact he21)
    (by rw [hp3 109 (by decide), hp2 109 (by decide), hp1 109 (by decide)]; exact he109)
    (by rw [hp3 125 (by decide)]; exact h125)
    h137 h138

private theorem polyOp5_loop_inv (io : BitVec 64) (mem0 : Mem) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      base + k = 128 →
      e 1 = io → e 5 = 1#64 → e 6 = 2#64 → e 7 = 3#64 →
      e 8 = 4#64 → e 9 = 5#64 → e 20 = 511#64 → e 21 = 3329#64 →
      e 23 = io + 512#64 → e 109 = BitVec.ofNat 64 base →
      (∀ idx < base,
        let sb := (mem0 (io + BitVec.ofNat 64 (512 + idx))).toNat
        readU16 m (io + BitVec.ofNat 64 (4 * idx)) = BitVec.ofNat 16 (cbd2Coeff (sb % 16)) ∧
        readU16 m (io + BitVec.ofNat 64 (4 * idx + 2)) = BitVec.ofNat 16 (cbd2Coeff (sb / 16))) →
      (∀ addr, (∀ off < 4 * base, addr ≠ io + BitVec.ofNat 64 off) → m addr = mem0 addr) →
      let res := evalSWForIter (swForStep 109 polyOp5LoopBody) base k e { mem := m }
      (∀ idx < 128,
        let sb := (mem0 (io + BitVec.ofNat 64 (512 + idx))).toNat
        readU16 res.2.mem (io + BitVec.ofNat 64 (4 * idx)) = BitVec.ofNat 16 (cbd2Coeff (sb % 16)) ∧
        readU16 res.2.mem (io + BitVec.ofNat 64 (4 * idx + 2)) = BitVec.ofNat 16 (cbd2Coeff (sb / 16))) ∧
      (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2.mem addr = mem0 addr) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e m hbk _ _ _ _ _ _ _ _ _ _ hdone hout
    have hb : base = 128 := by omega
    subst hb; exact ⟨hdone, hout⟩
  | succ k ih =>
    intro e m hbk he1 he5 he6 he7 he8 he9 he20 he21 he23 he109 hdone hout
    dsimp only
    rw [evalSWForIter_swForStep_succ]
    have hsb_eq : m (io + BitVec.ofNat 64 (512 + base)) = mem0 (io + BitVec.ofNat 64 (512 + base)) :=
      hout _ (fun off hoff => bv64_add_ofNat_ne io (by omega) (by omega) (by omega))
    have hstep := polyOp5_step_eq io base (by omega) e m
      he1 he5 he6 he7 he8 he9 he20 he21 he23 he109
    dsimp only at hstep
    rw [hsb_eq] at hstep
    have hpres_all : ∀ s, swSlotNotWritten s polyOp5LoopBody = true → (evalStoreWorldStmt [] polyOp5LoopBody e { mem := m }).1 s = e s :=
      fun s hs => evalSW_preserves_unwritten [] s polyOp5LoopBody hs e { mem := m }
    generalize hrbody : evalStoreWorldStmt [] polyOp5LoopBody e { mem := m } = rbody at hstep hpres_all ⊢
    rcases rbody with ⟨ebody, ⟨m1⟩⟩
    dsimp only at hstep hpres_all ⊢
    let e1 := updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64)
    have hdone1 : ∀ idx < base + 1,
        let sb := (mem0 (io + BitVec.ofNat 64 (512 + idx))).toNat
        readU16 m1 (io + BitVec.ofNat 64 (4 * idx)) = BitVec.ofNat 16 (cbd2Coeff (sb % 16)) ∧
        readU16 m1 (io + BitVec.ofNat 64 (4 * idx + 2)) = BitVec.ofNat 16 (cbd2Coeff (sb / 16)) := by
      intro idx hidx
      dsimp only
      rw [hstep]
      by_cases hjb : idx = base
      · subst hjb
        exact readU16_writeU16_pair_at_same m io idx (by omega) _ _
      · have hother := readU16_writeU16_pair_at_other m io idx base (by omega) (by omega) hjb
          (BitVec.ofNat 16 (cbd2Coeff ((mem0 (io + BitVec.ofNat 64 (512 + base))).toNat % 16)))
          (BitVec.ofNat 16 (cbd2Coeff ((mem0 (io + BitVec.ofNat 64 (512 + base))).toNat / 16)))
        rw [hother.1, hother.2]
        exact hdone idx (by omega)
    have hout1 : ∀ addr, (∀ off < 4 * (base + 1), addr ≠ io + BitVec.ofNat 64 off) → m1 addr = mem0 addr := by
      intro addr haddr
      rw [hstep,
          writeU16_ne _ _ addr _
            (haddr (4 * base + 2) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (4 * base + 3) (by omega)),
          writeU16_ne _ _ addr _
            (haddr (4 * base) (by omega))
            (by rw [bv64_add_ofNat_assoc]; exact haddr (4 * base + 1) (by omega))]
      exact hout addr (fun off hoff => haddr off (by omega))
    have he1_1 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 1 = io := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 1 (by decide)]; exact he1
    have he1_5 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 5 = 1#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 5 (by decide)]; exact he5
    have he1_6 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 6 = 2#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 6 (by decide)]; exact he6
    have he1_7 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 7 = 3#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 7 (by decide)]; exact he7
    have he1_8 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 8 = 4#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 8 (by decide)]; exact he8
    have he1_9 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 9 = 5#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 9 (by decide)]; exact he9
    have he1_20 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 20 = 511#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 20 (by decide)]; exact he20
    have he1_21 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 21 = 3329#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 21 (by decide)]; exact he21
    have he1_23 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 23 = io + 512#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hpres_all 23 (by decide)]; exact he23
    have he1_109 : updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64) 109 = BitVec.ofNat 64 (base + 1) := by
      simp only [updateSlot, Nat.reduceBEq, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hih := ih (base + 1) (updateSlot ebody 109 (BitVec.ofNat 64 base + 1#64)) m1 (by omega)
      he1_1 he1_5 he1_6 he1_7 he1_8 he1_9 he1_20 he1_21 he1_23 he1_109 hdone1 hout1
    exact hih

private theorem mlkem1024Poly_eval_op5 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let res := evalStoreWorldProg mlkem1024PolyProg [] ctx io 5#64 arg mem0
    res.1 = 0#64 ∧
    (∀ k < 128,
      let sb := (mem0 (io + BitVec.ofNat 64 (512 + k))).toNat
      readU16 res.2 (io + BitVec.ofNat 64 (4 * k)) = BitVec.ofNat 16 (cbd2Coeff (sb % 16)) ∧
      readU16 res.2 (io + BitVec.ofNat 64 (4 * k + 2)) = BitVec.ofNat 16 (cbd2Coeff (sb / 16))) ∧
    (∀ addr, (∀ off < 512, addr ≠ io + BitVec.ofNat 64 off) → res.2 addr = mem0 addr) := by
  unfold evalStoreWorldProg mlkem1024PolyProg
  dsimp only
  have hpre := polyPrefix_env_sat ctx io 5#64 arg mem0
  dsimp only at hpre
  generalize hr : evalStoreWorldStmt [] polyPrefix (initSlotEnv ctx io 5#64 arg) { mem := mem0 } = r at hpre
  rcases r with ⟨e0, w0⟩
  rcases hpre with ⟨hinv, _, hw0⟩
  dsimp only at hinv hw0
  subst hw0
  have he25 : e0 25 = 0#64 := by rw [hinv.s25]; rfl
  have he26 : e0 26 = 0#64 := by rw [hinv.s26]; rfl
  have he27 : e0 27 = 0#64 := by rw [hinv.s27]; rfl
  have he28 : e0 28 = 0#64 := by rw [hinv.s28]; rfl
  have he29 : e0 29 = 1#64 := by rw [hinv.s29]; rfl
  have h14 : (e0 14).toNat = 128 := by rw [hinv.s14]; rfl
  have hloop := polyOp5_loop_inv io mem0 0 128 (updateSlot e0 109 0#64) mem0 rfl
    (by simp [updateSlot, hinv.s1])
    (by simp [updateSlot, hinv.s5])
    (by simp [updateSlot, hinv.s6])
    (by simp [updateSlot, hinv.s7])
    (by simp [updateSlot, hinv.s8])
    (by simp [updateSlot, hinv.s9])
    (by simp [updateSlot, hinv.s20])
    (by simp [updateSlot, hinv.s21])
    (by simp [updateSlot, hinv.s23])
    (by simp [updateSlot])
    (fun _ hidx => by omega) (fun _ _ => rfl)
  dsimp only at hloop
  rw [← evalSW_forLoop_eq 14 109 polyOp5LoopBody 128 e0 { mem := mem0 } h14] at hloop
  have hpres4 : (evalStoreWorldStmt [] (.forLoop 14 109 polyOp5LoopBody) e0 { mem := mem0 }).1 4 = e0 4 :=
    evalSW_preserves_unwritten [] 4 (.forLoop 14 109 polyOp5LoopBody) (by decide) e0 { mem := mem0 }
  generalize hrl5 : evalStoreWorldStmt [] (.forLoop 14 109 polyOp5LoopBody) e0 { mem := mem0 } = rl5 at hloop hpres4
  rcases rl5 with ⟨e2, w2⟩
  dsimp only at hloop hpres4
  have hop5_eval : evalStoreWorldStmt [] polyIfOp5 e0 { mem := mem0 } = (updateSlot e2 24 (e2 4), w2) := by
    rw [polyIfOp5, eval_ifNz_true 29 polyOp5Body e0 { mem := mem0 } he29, polyOp5Body,
        evalSW_pair_copy, hrl5]
  have hmain : evalStoreWorldStmt [] polyMainOps e0 { mem := mem0 } = (updateSlot e2 24 (e2 4), w2) := by
    unfold polyMainOps
    apply evalSW_pair [] (.pair polyIfOp1 (.pair polyIfOp2 polyIfOp3)) (.pair polyIfOp4 polyIfOp5) e0 { mem := mem0 }
    · apply evalSW_pair [] polyIfOp1 (.pair polyIfOp2 polyIfOp3) e0 { mem := mem0 }
        (eval_ifNz_false 25 polyOp1Body e0 { mem := mem0 } he25)
      apply evalSW_pair [] polyIfOp2 polyIfOp3 e0 { mem := mem0 }
        (eval_ifNz_false 26 polyOp2Body e0 { mem := mem0 } he26)
      exact eval_ifNz_false 27 polyOp3Body e0 { mem := mem0 } he27
    · apply evalSW_pair [] polyIfOp4 polyIfOp5 e0 { mem := mem0 }
        (eval_ifNz_false 28 polyOp4Body e0 { mem := mem0 } he28)
      exact hop5_eval
  have hfull := evalSW_pair [] polyPrefix polyMainOps (initSlotEnv ctx io 5#64 arg) { mem := mem0 } hr hmain
  rw [hfull]
  dsimp only
  have hrc_val : updateSlot e2 24 (e2 4) 24 = 0#64 := by
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte, hpres4, hinv.s4]
  exact ⟨hrc_val, hloop.1, hloop.2⟩

/-- **Theorem (`mlkem1024Poly_x86_bytes_cbd2_eq`)**:
UNIVERSAL FIPS 203 Algorithm 8 `SamplePolyCBD_2` (`η = 2`) machine-byte equivalence proved
directly on the verbatim 4,644-byte binary: returns `0#64`, writes exact 256 CBD_2
coefficients into `io[0..512)` ALL strictly in `{0, 1, 2, 3327, 3328} ⊂ [0, 3329)`, and
preserves all memory outside `io[0..512)`. -/
theorem mlkem1024Poly_x86_bytes_cbd2_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 5#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024PolyProg [] init ∧
        post.halted = true ∧
        post.rax = 0#64 ∧
        (∀ k < 128,
          let sb := (init.mem0 (init.rsi + BitVec.ofNat 64 (512 + k))).toNat
          readU16 post.mem (init.rsi + BitVec.ofNat 64 (4 * k)) = BitVec.ofNat 16 (cbd2Coeff (sb % 16)) ∧
          readU16 post.mem (init.rsi + BitVec.ofNat 64 (4 * k + 2)) = BitVec.ofNat 16 (cbd2Coeff (sb / 16))) ∧
        (∀ i < 256,
          (readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i))).toNat ∈ ([0, 1, 2, 3327, 3328] : List Nat) ∧
          (readU16 post.mem (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < q) ∧
        (∀ addr, (∀ off < 512, addr ≠ init.rsi + BitVec.ofNat 64 off) → post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 1192 := by
  intro havoc
  rcases mlkem1024Poly_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
    with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem = (evalStoreWorldProg mlkem1024PolyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmem
  rw [hop] at hrax hmemEq
  rcases mlkem1024Poly_eval_op5 init.rdi init.rsi init.rcx init.mem0 with ⟨hrc, hcoeffs, hout⟩
  rw [hrc] at hrax
  rw [← hmemEq] at hcoeffs hout
  refine ⟨steps, post, hexec, hsteps, hhalt, hrax, hcoeffs, ?_, hout, hstk⟩
  intro i hi
  have hk := hcoeffs (i / 2) (by omega)
  dsimp only at hk
  by_cases hev : i % 2 = 0
  · rw [show 2 * i = 4 * (i / 2) by omega, hk.1]
    have hlt := cbd2Coeff_lt_q ((init.mem0 (init.rsi + BitVec.ofNat 64 (512 + i / 2))).toNat % 16)
    have h16 : cbd2Coeff ((init.mem0 (init.rsi + BitVec.ofNat 64 (512 + i / 2))).toNat % 16) < 2 ^ 16 := by
      unfold q at hlt; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
    exact ⟨cbd2Coeff_mem_support _, hlt⟩
  · rw [show 2 * i = 4 * (i / 2) + 2 by omega, hk.2]
    have hlt := cbd2Coeff_lt_q ((init.mem0 (init.rsi + BitVec.ofNat 64 (512 + i / 2))).toNat / 16)
    have h16 : cbd2Coeff ((init.mem0 (init.rsi + BitVec.ofNat 64 (512 + i / 2))).toNat / 16) < 2 ^ 16 := by
      unfold q at hlt; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
    exact ⟨cbd2Coeff_mem_support _, hlt⟩

/-! ============================================================================
    SECTION 12: Universal Multi-Call Roundtrip Theorems Directly on 4,644 B Binary
    ============================================================================ -/

private theorem swEntryPreSat_withOpArgMem (init : MemAbiInitState) (writable : List MemRange)
    (op arg : BitVec 64) (mem' : Mem)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable) :
    SWEntryPreSat mlkem1024PolyEntryPre { init with rdx := op, rcx := arg, mem0 := mem' } writable := by
  rcases hpre with ⟨hr, hw, hrs, hwt, hab⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp
  · intro p hp
    have h := hw p hp
    simp only [mlkem1024PolyEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact h
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp

/-- **Theorem (`mlkem1024Poly_x86_bytes_encode_decode_roundtrip_universal`)**:
**UNIVERSAL** 2-call FIPS 203 `ByteDecode_12(ByteEncode_12(f)) = f` round-trip proved
**directly on the verbatim 4,644-byte x86-64 binary** across ALL `3329^256` canonical
ML-KEM-1024 polynomials (`∀ i < 256, f[i] < 3329`), under arbitrary `init.mem0`, arbitrary
`stackMem0`, and universal `havoc1`/`havoc2`! -/
theorem mlkem1024Poly_x86_bytes_encode_decode_roundtrip_universal
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hcan : ∀ i < 256, (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < q)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable)
    (havoc1 havoc2 : Nat → CallerSavedHavoc) :
    let init1 : MemAbiInitState := { init with rdx := 3#64, rcx := 0#64 }
    ∃ (steps1 : Nat) (post1 : CallLinkState) (steps2 : Nat) (post2 : CallLinkState),
      ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc1 steps1
        (initCallLinkState init1 writable stackLimit stackMem0) post1 ∧
      post1.halted = true ∧ post1.rax = 384#64 ∧ post1.maxStackUsed ≤ 1192 ∧
      ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc2 steps2
        (initCallLinkState { init with rdx := 4#64, rcx := 0#64, mem0 := post1.mem } writable stackLimit stackMem0) post2 ∧
      post2.halted = true ∧ post2.rax = 0#64 ∧ post2.maxStackUsed ≤ 1192 ∧
      (∀ i < 256, readU16 post2.mem (init.rsi + BitVec.ofNat 64 (2 * i)) =
        readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))) := by
  dsimp only
  let init1 : MemAbiInitState := { init with rdx := 3#64, rcx := 0#64 }
  have hpre1 : SWEntryPreSat mlkem1024PolyEntryPre init1 writable :=
    swEntryPreSat_withOpArgMem init writable 3#64 0#64 init.mem0 hpre
  rcases mlkem1024Poly_x86_bytes_encode12_eq init1 writable stackLimit stackMem0
    rfl halign hstack hdisj hpre1 havoc1
    with ⟨steps1, post1, hexec1, _, hhalt1, hrax1, henc1, _, hstk1⟩
  have hdecPair : ∀ p < 128,
      decodedPairAt post1.mem init.rsi p =
        ((readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p))).toNat,
         (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p + 2))).toNat) := by
    intro p hp
    have hb := henc1 p hp
    dsimp only [init1] at hb
    unfold decodedPairAt
    rw [hb.1, hb.2.1, hb.2.2]
    have ha : (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p))).toNat < q := by
      have h := hcan (2 * p) (by omega)
      rwa [show 2 * (2 * p) = 4 * p by omega] at h
    have hbLt : (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p + 2))).toNat < q := by
      have h := hcan (2 * p + 1) (by omega)
      rwa [show 2 * (2 * p + 1) = 4 * p + 2 by omega] at h
    have hrt := byteEncodeDecode12Pair_roundtrip
      (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p))).toNat
      (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (4 * p + 2))).toNat ha hbLt
    unfold byteDecode12PairChecked at hrt
    dsimp only at hrt
    split at hrt
    · have hpair := Option.some.inj hrt
      exact Prod.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
    · exact absurd hrt (by simp)
  have hvalid2 : ∀ p < 128, (decodedPairAt post1.mem init.rsi p).1 < q ∧ (decodedPairAt post1.mem init.rsi p).2 < q := by
    intro p hp
    rw [hdecPair p hp]
    refine ⟨?_, ?_⟩
    · have h := hcan (2 * p) (by omega); rwa [show 2 * (2 * p) = 4 * p by omega] at h
    · have h := hcan (2 * p + 1) (by omega); rwa [show 2 * (2 * p + 1) = 4 * p + 2 by omega] at h
  let init2 : MemAbiInitState := { init with rdx := 4#64, rcx := 0#64, mem0 := post1.mem }
  have hpre2 : SWEntryPreSat mlkem1024PolyEntryPre init2 writable :=
    swEntryPreSat_withOpArgMem init writable 4#64 0#64 post1.mem hpre
  rcases mlkem1024Poly_x86_bytes_decode12_valid_eq init2 writable stackLimit stackMem0
    rfl hvalid2 halign hstack hdisj hpre2 havoc2
    with ⟨steps2, post2, hexec2, _, hhalt2, hrax2, hdec2, _, _, hstk2⟩
  refine ⟨steps1, post1, steps2, post2, hexec1, hhalt1, hrax1, hstk1,
          hexec2, hhalt2, hrax2, hstk2, ?_⟩
  intro i hi
  have hp := hdec2 (i / 2) (by omega)
  dsimp only [init2] at hp
  rw [hdecPair (i / 2) (by omega)] at hp
  by_cases hev : i % 2 = 0
  · rw [show 2 * i = 4 * (i / 2) by omega, hp.1]; exact BitVec.eq_of_toNat_eq (by simp)
  · rw [show 2 * i = 4 * (i / 2) + 2 by omega, hp.2]; exact BitVec.eq_of_toNat_eq (by simp)

/-- **Theorem (`mlkem1024Poly_x86_bytes_decompress_compress_d1_roundtrip_universal`)**:
**UNIVERSAL** 2-call FIPS 203 `Compress_1(Decompress_1(b)) = b` message bit recovery proved
**directly on the verbatim 4,644-byte x86-64 binary** across ALL `2^256` message bit-vectors
(`∀ i < 256, b[i] ∈ {0, 1}`), under arbitrary `init.mem0`, arbitrary `stackMem0`, and universal
`havoc1`/`havoc2`! -/
theorem mlkem1024Poly_x86_bytes_decompress_compress_d1_roundtrip_universal
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hbits : ∀ i < 256, (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024PolyEntryPre init writable)
    (havoc1 havoc2 : Nat → CallerSavedHavoc) :
    let init1 : MemAbiInitState := { init with rdx := 2#64, rcx := 1#64 }
    ∃ (steps1 : Nat) (post1 : CallLinkState) (steps2 : Nat) (post2 : CallLinkState),
      ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc1 steps1
        (initCallLinkState init1 writable stackLimit stackMem0) post1 ∧
      post1.halted = true ∧ post1.rax = 0#64 ∧ post1.maxStackUsed ≤ 1192 ∧
      ExecStoreWorldLinked mlkem1024PolyChunks.flatten [] havoc2 steps2
        (initCallLinkState { init with rdx := 1#64, rcx := 1#64, mem0 := post1.mem } writable stackLimit stackMem0) post2 ∧
      post2.halted = true ∧ post2.rax = 0#64 ∧ post2.maxStackUsed ≤ 1192 ∧
      (∀ i < 256, readU16 post2.mem (init.rsi + BitVec.ofNat 64 (2 * i)) =
        readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))) := by
  dsimp only
  let init1 : MemAbiInitState := { init with rdx := 2#64, rcx := 1#64 }
  have hpre1 : SWEntryPreSat mlkem1024PolyEntryPre init1 writable :=
    swEntryPreSat_withOpArgMem init writable 2#64 1#64 init.mem0 hpre
  rcases mlkem1024Poly_x86_bytes_decompress_eq init1 writable stackLimit stackMem0 1
    rfl rfl (Or.inl rfl) hbits halign hstack hdisj hpre1 havoc1
    with ⟨steps1, post1, hexec1, _, hhalt1, hrax1, hdecomp1, hcan1, _, hstk1⟩
  let init2 : MemAbiInitState := { init with rdx := 1#64, rcx := 1#64, mem0 := post1.mem }
  have hpre2 : SWEntryPreSat mlkem1024PolyEntryPre init2 writable :=
    swEntryPreSat_withOpArgMem init writable 1#64 1#64 post1.mem hpre
  rcases mlkem1024Poly_x86_bytes_compress_eq init2 writable stackLimit stackMem0 1
    rfl rfl (Or.inl rfl) hcan1 halign hstack hdisj hpre2 havoc2
    with ⟨steps2, post2, hexec2, _, hhalt2, hrax2, hcomp2, _, _, hstk2⟩
  refine ⟨steps1, post1, steps2, post2, hexec1, hhalt1, hrax1, hstk1,
          hexec2, hhalt2, hrax2, hstk2, ?_⟩
  intro i hi
  have hc := hcomp2 i hi
  have hd := hdecomp1 i hi
  dsimp only [init1, init2] at hc hd
  rw [hc, hd]
  have hlt := decompress_lt_q 1 (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat
    (Or.inl rfl) (hbits i hi)
  have h16 : decompress 1 (readU16 init.mem0 (init.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2 ^ 16 := by
    unfold q at hlt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  rw [compress1_decompress1_eq _ (hbits i hi)]
  exact BitVec.eq_of_toNat_eq (by simp)

/-! ============================================================================
    SECTION 13: Constructive Non-Vacuity Witnesses & `#noble_nonvacuous_check`
    ============================================================================ -/

private def polyVecCtxAddr : BitVec 64 := 0x10000#64
private def polyVecIoAddr : BitVec 64 := 0x20000#64
private def polyVecReadable : List MemRange := [⟨polyVecCtxAddr, 64⟩, ⟨polyVecIoAddr, 1024⟩]
private def emptyMem : Mem := fun _ => (0 : UInt8)

private def mkPolyVecInit (op arg : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := polyVecCtxAddr
  rsi := polyVecIoAddr
  rdx := op
  rcx := arg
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
  mem0 := mem
  readable := polyVecReadable

private theorem polyVec_stackDisjoint (op arg : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkPolyVecInit op arg mem).rsp0 4096 (mkPolyVecInit op arg mem).readable polyVecReadable := by
  dsimp only [mkPolyVecInit]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [polyVecReadable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [polyVecReadable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem polyVec_entryPreSat (op arg : BitVec 64) (mem : Mem) :
    SWEntryPreSat mlkem1024PolyEntryPre (mkPolyVecInit op arg mem) polyVecReadable := by
  dsimp only [mkPolyVecInit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp
  · intro p hp
    simp only [mlkem1024PolyEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp
  · intro p hp; simp [mlkem1024PolyEntryPre] at hp

/-- **Theorem (`mlkem1024Poly_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the flagship Option B
hardware theorem `mlkem1024Poly_sw_pcc_sound` are jointly satisfiable. -/
theorem mlkem1024Poly_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      1192 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlkem1024PolyEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkPolyVecInit 1#64 1#64 emptyMem, polyVecReadable, 4096)
    ⟨by dsimp only [mkPolyVecInit]; decide, by decide,
     polyVec_stackDisjoint 1#64 1#64 emptyMem, polyVec_entryPreSat 1#64 1#64 emptyMem⟩

/-- **Theorem (`mlkem1024Poly_x86_bytes_ops_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the universal algebraic
Compress/Decompress/Encode12/Decode12/CBD2/Roundtrip machine-byte theorems are jointly satisfiable. -/
theorem mlkem1024Poly_x86_bytes_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      (∀ i < 256, (readU16 p.1.mem0 (p.1.rsi + BitVec.ofNat 64 (2 * i))).toNat < 2) ∧
      (∀ i < 256, (readU16 p.1.mem0 (p.1.rsi + BitVec.ofNat 64 (2 * i))).toNat < q) ∧
      (∀ pair < 128, (decodedPairAt p.1.mem0 p.1.rsi pair).1 < q ∧ (decodedPairAt p.1.mem0 p.1.rsi pair).2 < q) ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      1192 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlkem1024PolyEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkPolyVecInit 1#64 1#64 emptyMem, polyVecReadable, 4096)
    ⟨fun _ _ => by dsimp only [mkPolyVecInit, emptyMem, readU16]; decide,
     fun _ _ => by dsimp only [mkPolyVecInit, emptyMem, readU16, q]; decide,
     fun _ _ => by dsimp only [mkPolyVecInit, emptyMem, decodedPairAt, byteDecode12Pair, q]; decide,
     by dsimp only [mkPolyVecInit]; decide, by decide,
     polyVec_stackDisjoint 1#64 1#64 emptyMem, polyVec_entryPreSat 1#64 1#64 emptyMem⟩

#noble_nonvacuous_check mlkem1024Poly_sw_pcc_sound
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_compress_eq
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_compress_invalid_d
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_decompress_eq
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_decompress_invalid_d
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_encode12_eq
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_decode12_valid_eq
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_decode12_reject_scrub
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_cbd2_eq
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_encode_decode_roundtrip_universal
#noble_nonvacuous_check mlkem1024Poly_x86_bytes_decompress_compress_d1_roundtrip_universal

end NobleMlKem1024PolyFullByteProof
