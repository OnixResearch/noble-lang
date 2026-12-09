/-
  NoblePoly1305FullByteProof.lean — Full RFC 8439 §2.5 Poly1305 130-Bit MAC
  Algebraic + Verbatim Machine-Byte Proof (Pure Lean 4.35, 0 sorry, 0 bv_decide)

  Compiled artifact: kernels/crypto/poly1305_mac.nssa (fn `rfc8439_poly1305_exec`)
    raw_ssa_blake3   = 467b0cf30edd93b389d10c34ddd9a7dd22ddf932b3649b7d55e550536c93fb06
    alpha_ssa_blake3 = 72a0710d0d85e0b3f594b4a6b335406c85aa2066a9b0d7b4c4ec09212e502a27
    artifact_blake3  = 04beaba637d1c477aa66965ee159e7e54f6a722144ff6ba6127b8801518fc5ea
    linked_text_len  = 6,257 bytes (98 chunks), 201 slots, 1,616 B frame, 1,624 B static stack

  Option B Isolation Guarantee:
    Sections 1–2 (`poly1305Prog`, `poly1305EntryPre`, `poly1305Chunks`, `poly1305_sw_pcc_sound`,
    `poly1305_sw_pcc_sound_nonvacuous`) have ZERO references to `NobleRfc8439Sem`, so Option B
    root-closure export pulls strictly pinned base declarations while full-module triple-kernel
    verification certifies all algebraic, universal machine-byte, and RFC 8439 §2.5.2 KAT proofs.
-/
import NobleMemSem
import X86_64MemSem
import X86_64CallLinkSem
import X86_64StoreWorldSem
import NobleOptionBTactics
import NobleRfc8439Sem

namespace NoblePoly1305FullByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics
open NobleRfc8439Sem

private def pPrefix1 : StoreWorldStmt :=
  (.pair (.pair (.pair (.setConst 4 (0x0000000000000000#64)) (.pair (.setConst 5 (0x0000000000000001#64)) (.setConst 6 (0x0000000000000002#64)))) (.pair (.pair (.setConst 7 (0x0000000000000004#64)) (.setConst 8 (0x0000000000000005#64))) (.pair (.setConst 9 (0x0000000000000008#64)) (.setConst 10 (0x000000000000000c#64))))) (.pair (.pair (.pair (.setConst 11 (0x000000000000000e#64)) (.setConst 12 (0x000000000000000f#64))) (.pair (.setConst 13 (0x0000000000000010#64)) (.setConst 14 (0x0000000000000018#64)))) (.pair (.pair (.setConst 15 (0x000000000000001a#64)) (.setConst 16 (0x000000000000001f#64))) (.pair (.setConst 17 (0x0000000000000020#64)) (.setConst 18 (0x0000000000000028#64))))))

private def pPrefix2 : StoreWorldStmt :=
  (.pair (.pair (.pair (.setConst 19 (0x0000000000000030#64)) (.pair (.setConst 20 (0x0000000000000034#64)) (.setConst 21 (0x0000000000000400#64)))) (.pair (.pair (.setConst 22 (0x00000000000003ff#64)) (.setConst 23 (0x0000000003ffffff#64))) (.pair (.setConst 24 (0xffffffffffffffff#64)) (.setConst 25 (0x0ffffffc0fffffff#64))))) (.pair (.pair (.pair (.setConst 26 (0x0ffffffc0ffffffc#64)) (.binOp .add 27 0 17)) (.pair (.binOp .add 28 0 19) (.setConst 29 (0xffffffffffffffd4#64)))) (.pair (.pair (.setConst 30 (0x0000000000000000#64)) (.binOp .eq 31 2 5)) (.pair (.binOp .eq 32 2 6) (.binOp .bor 33 31 32)))))

private def pDispatch : StoreWorldStmt :=
  (.ifNz 33 (.pair (.binOp .ule 34 3 21) (.ifNz 34 (.copy 30 5) (.setConst 29 (0xffffffffffffffff#64)))) .nop)

private def pInitRLoad : StoreWorldStmt :=
  (.pair (.load .ram .u64 35 0 4) (.load .ram .u64 36 0 9))

private def pInitRClampArith : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .band 37 35 25) (.pair (.binOp .band 38 36 26) (.binOp .band 39 37 23))) (.pair (.binOp .shr 40 37 15) (.pair (.binOp .band 41 40 23) (.binOp .shr 42 37 20)))) (.pair (.pair (.binOp .shl 43 38 10) (.pair (.binOp .bor 44 42 43) (.binOp .band 45 44 23))) (.pair (.binOp .shr 46 38 11) (.pair (.binOp .band 47 46 23) (.binOp .shr 48 38 18)))))

private def pInitRScaleZero : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .mul 49 41 8) (.binOp .mul 50 45 8)) (.pair (.binOp .mul 51 47 8) (.pair (.binOp .mul 52 48 8) (.setConst 53 (0x0000000000000000#64))))) (.pair (.pair (.setConst 54 (0x0000000000000000#64)) (.pair (.setConst 55 (0x0000000000000000#64)) (.setConst 56 (0x0000000000000000#64)))) (.pair (.setConst 57 (0x0000000000000000#64)) (.pair (.binOp .add 58 3 12) (.binOp .shr 59 58 7)))))

private def pInitR : StoreWorldStmt :=
  .pair pInitRLoad (.pair pInitRClampArith pInitRScaleZero)

private def pBlkZero : StoreWorldStmt :=
  (.pair (.store .ram .u64 28 4 4) (.pair (.store .ram .u64 28 9 4) (.store .ram .u64 28 13 4)))

private def pBlkLen : StoreWorldStmt :=
  (.pair (.pair (.binOp .shl 61 60 7) (.binOp .sub 62 3 61)) (.pair (.copy 63 13) (.pair (.binOp .ult 64 62 13) (.ifNz 64 (.copy 63 62) .nop))))

private def pBlkCopyBody : StoreWorldStmt :=
  (.pair (.pair (.binOp .band 66 65 12) (.binOp .add 67 61 66)) (.pair (.binOp .band 68 67 22) (.pair (.load .ram .u8 69 1 68) (.store .ram .u8 28 66 69))))

private def pBlkCopyLoop : StoreWorldStmt :=
  .forLoop 63 65 pBlkCopyBody

private def pBlkHiBit : StoreWorldStmt :=
  (.pair (.binOp .band 70 63 16) (.store .ram .u8 28 70 5))

private def pBlkLoad : StoreWorldStmt :=
  (.pair (.load .ram .u64 71 28 4) (.pair (.load .ram .u64 72 28 9) (.load .ram .u8 73 28 13)))

private def pBlkUnpackArith : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .band 74 71 23) (.pair (.binOp .shr 75 71 15) (.binOp .band 76 75 23))) (.pair (.binOp .shr 77 71 20) (.pair (.binOp .shl 78 72 10) (.binOp .bor 79 77 78)))) (.pair (.pair (.binOp .band 80 79 23) (.pair (.binOp .shr 81 72 11) (.binOp .band 82 81 23))) (.pair (.binOp .shr 83 72 18) (.pair (.binOp .shl 84 73 14) (.binOp .bor 85 83 84)))))

private def pBlkAddH : StoreWorldStmt :=
  (.pair (.pair (.binOp .add 53 53 74) (.binOp .add 54 54 76)) (.pair (.binOp .add 55 55 80) (.pair (.binOp .add 56 56 82) (.binOp .add 57 57 85))))

private def pBlkMul0 : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .mul 86 53 39) (.binOp .mul 87 54 52)) (.pair (.binOp .mul 88 55 51) (.binOp .mul 89 56 50))) (.pair (.pair (.binOp .mul 90 57 49) (.binOp .add 91 86 87)) (.pair (.binOp .add 92 88 89) (.pair (.binOp .add 93 91 92) (.binOp .add 94 93 90)))))

private def pBlkMul1 : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .mul 95 53 41) (.binOp .mul 96 54 39)) (.pair (.binOp .mul 97 55 52) (.binOp .mul 98 56 51))) (.pair (.pair (.binOp .mul 99 57 50) (.binOp .add 100 95 96)) (.pair (.binOp .add 101 97 98) (.pair (.binOp .add 102 100 101) (.binOp .add 103 102 99)))))

private def pBlkMul2 : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .mul 104 53 45) (.binOp .mul 105 54 41)) (.pair (.binOp .mul 106 55 39) (.binOp .mul 107 56 52))) (.pair (.pair (.binOp .mul 108 57 51) (.binOp .add 109 104 105)) (.pair (.binOp .add 110 106 107) (.pair (.binOp .add 111 109 110) (.binOp .add 112 111 108)))))

private def pBlkMul3 : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .mul 113 53 47) (.binOp .mul 114 54 45)) (.pair (.binOp .mul 115 55 41) (.binOp .mul 116 56 39))) (.pair (.pair (.binOp .mul 117 57 52) (.binOp .add 118 113 114)) (.pair (.binOp .add 119 115 116) (.pair (.binOp .add 120 118 119) (.binOp .add 121 120 117)))))

private def pBlkMul4 : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .mul 122 53 48) (.binOp .mul 123 54 47)) (.pair (.binOp .mul 124 55 45) (.binOp .mul 125 56 41))) (.pair (.pair (.binOp .mul 126 57 39) (.binOp .add 127 122 123)) (.pair (.binOp .add 128 124 125) (.pair (.binOp .add 129 127 128) (.binOp .add 130 129 126)))))

private def pBlkMul : StoreWorldStmt :=
  .pair (.pair pBlkMul0 pBlkMul1) (.pair pBlkMul2 (.pair pBlkMul3 pBlkMul4))

private def pBlkCarry : StoreWorldStmt :=
  (.pair (.pair (.pair (.pair (.binOp .shr 131 94 15) (.binOp .band 53 94 23)) (.pair (.binOp .add 132 103 131) (.binOp .shr 133 132 15))) (.pair (.pair (.binOp .band 54 132 23) (.binOp .add 134 112 133)) (.pair (.binOp .shr 135 134 15) (.pair (.binOp .band 55 134 23) (.binOp .add 136 121 135))))) (.pair (.pair (.pair (.binOp .shr 137 136 15) (.binOp .band 56 136 23)) (.pair (.binOp .add 138 130 137) (.pair (.binOp .shr 139 138 15) (.binOp .band 57 138 23)))) (.pair (.pair (.binOp .mul 140 139 8) (.binOp .add 141 53 140)) (.pair (.binOp .shr 142 141 15) (.pair (.binOp .band 53 141 23) (.binOp .add 54 54 142))))))

private def pBlockBody : StoreWorldStmt :=
  .pair (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit))
        (.pair (.pair (.pair pBlkLoad pBlkUnpackArith) pBlkAddH) (.pair pBlkMul pBlkCarry))

private def pBlockLoop : StoreWorldStmt :=
  .forLoop 59 60 pBlockBody

private def pFinalCarry : StoreWorldStmt :=
  (.pair (.pair (.pair (.pair (.binOp .shr 143 54 15) (.binOp .band 54 54 23)) (.pair (.binOp .add 55 55 143) (.binOp .shr 144 55 15))) (.pair (.pair (.binOp .band 55 55 23) (.binOp .add 56 56 144)) (.pair (.binOp .shr 145 56 15) (.binOp .band 56 56 23)))) (.pair (.pair (.pair (.binOp .add 57 57 145) (.binOp .shr 146 57 15)) (.pair (.binOp .band 57 57 23) (.binOp .mul 147 146 8))) (.pair (.pair (.binOp .add 53 53 147) (.binOp .shr 148 53 15)) (.pair (.binOp .band 53 53 23) (.binOp .add 54 54 148)))))

private def pFinalG : StoreWorldStmt :=
  (.pair (.pair (.pair (.pair (.binOp .add 149 53 8) (.binOp .shr 150 149 15)) (.pair (.binOp .band 151 149 23) (.binOp .add 152 54 150))) (.pair (.pair (.binOp .shr 153 152 15) (.binOp .band 154 152 23)) (.pair (.binOp .add 155 55 153) (.binOp .shr 156 155 15)))) (.pair (.pair (.pair (.binOp .band 157 155 23) (.binOp .add 158 56 156)) (.pair (.binOp .shr 159 158 15) (.binOp .band 160 158 23))) (.pair (.pair (.binOp .add 161 57 159) (.binOp .shr 162 161 15)) (.pair (.binOp .band 163 161 23) (.pair (.binOp .sub 164 4 162) (.binOp .bxor 165 164 24))))))

private def pFinalSelect : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .band 166 53 165) (.pair (.binOp .band 167 151 164) (.binOp .bor 168 166 167))) (.pair (.pair (.binOp .band 169 54 165) (.binOp .band 170 154 164)) (.pair (.binOp .bor 171 169 170) (.binOp .band 172 55 165)))) (.pair (.pair (.pair (.binOp .band 173 157 164) (.binOp .bor 174 172 173)) (.pair (.binOp .band 175 56 165) (.binOp .band 176 160 164))) (.pair (.pair (.binOp .bor 177 175 176) (.binOp .band 178 57 165)) (.pair (.binOp .band 179 163 164) (.binOp .bor 180 178 179)))))

private def pFinalPack : StoreWorldStmt :=
  (.pair (.pair (.pair (.binOp .shl 181 171 15) (.binOp .shl 182 174 20)) (.pair (.binOp .bor 183 168 181) (.binOp .bor 184 183 182))) (.pair (.pair (.binOp .shr 185 174 10) (.binOp .shl 186 177 11)) (.pair (.binOp .shl 187 180 18) (.pair (.binOp .bor 188 185 186) (.binOp .bor 189 188 187)))))

private def pFinalLoadS : StoreWorldStmt :=
  (.pair (.load .ram .u64 190 0 13) (.load .ram .u64 191 0 14))

private def pFinalAddS : StoreWorldStmt :=
  (.pair (.pair (.binOp .add 192 184 190) (.binOp .ult 193 192 184)) (.pair (.binOp .add 194 189 191) (.binOp .add 195 194 193)))

private def pFinalPackAddS : StoreWorldStmt :=
  .pair pFinalPack (.pair pFinalLoadS pFinalAddS)

private def pTagOutMac : StoreWorldStmt :=
  (.pair (.store .ram .u64 27 4 192) (.pair (.store .ram .u64 27 9 195) (.copy 29 13)))

private def pTagOutVerifyLoad : StoreWorldStmt :=
  (.pair (.load .ram .u64 196 27 4) (.load .ram .u64 197 27 9))

private def pTagOutVerifyCmp : StoreWorldStmt :=
  (.pair (.binOp .bxor 198 192 196) (.pair (.binOp .bxor 199 195 197) (.binOp .bor 200 198 199)))

private def pTagOutVerifyBranch : StoreWorldStmt :=
  (.ifNz 200 (.setConst 29 (0xffffffffffffffdf#64)) (.copy 29 4))

private def pTagOutVerify : StoreWorldStmt :=
  .pair pTagOutVerifyLoad (.pair pTagOutVerifyCmp pTagOutVerifyBranch)

private def pTagOut : StoreWorldStmt :=
  .ifNz 31 pTagOutMac pTagOutVerify

private def pValidBody : StoreWorldStmt :=
  .pair (.pair pInitR pBlockLoop)
        (.pair (.pair pFinalCarry pFinalG) (.pair (.pair pFinalSelect pFinalPackAddS) pTagOut))

def poly1305Prog : StoreWorldProg where
  numSlots := 201
  frameBytes := 1616
  retSlot := 29
  body := .pair (.pair pPrefix1 pPrefix2) (.pair pDispatch (.ifNz 30 pValidBody .nop))

def poly1305EntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 128), (1, 1024)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def poly1305Chunks : List (List UInt8) :=
([
  [0x53, 0x48, 0x81, 0xec, 0x50, 0x06, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x1a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0x0f, 0xfc, 0xff, 0xff, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xfc, 0xff, 0xff, 0x0f, 0xfc, 0xff, 0xff, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xd4, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x5f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x60, 0x15, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89],
  [0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0xb8],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xee, 0x0a, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00],
  [0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xa1, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00],
  [0xe9, 0x46, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68],
  [0x00, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89],
  [0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48],
  [0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48],
  [0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x10],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x03, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x48],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x03],
  [0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68],
  [0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48],
  [0x89, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x20, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x04, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x48, 0x89, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0xe9, 0xf9, 0xf4, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8],
  [0x48, 0x89, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84],
  [0x24, 0xc8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8],
  [0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x04, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x05],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x31],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x05],
  [0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x05, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48],
  [0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x05, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4d, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x06, 0x00],
  [0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0xe9, 0xc1, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x17, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xdf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89],
  [0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x50, 0x06, 0x00, 0x00, 0x5b, 0xc3]
])

/-! ============================================================================
    SECTION 2: Exact Reflective Byte Validation, Stack Bound, DefInit,
               Safety (`poly1305_prog_safe`), Flagship Hardware Theorem
               (`poly1305_sw_pcc_sound`), and Constructive Non-Vacuity
    ============================================================================ -/

theorem poly1305_validate_linked :
    validateStoreWorldLinked poly1305Prog [] poly1305Chunks poly1305Chunks = true := rfl

theorem poly1305_static_stack_bound :
    swStaticStackBound poly1305Prog [] = 1624 := rfl

theorem poly1305_entry_pre_sat :
    checkSWEntryPreSat poly1305EntryPre = true := rfl

theorem poly1305_def_init :
    checkSWProgDefInit poly1305Prog = true := rfl

theorem poly1305_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 1624 init.readable writable ∧
      SWEntryPreSat poly1305EntryPre init writable :=
  checkSWEntryPreSat_sound_full poly1305EntryPre 1624 (by decide) rfl

/-! ### Reusable Loop-Invariant, Range-Safety & Preservation Helpers -/

private def swWritesAllGt (bound : Nat) : StoreWorldStmt → Bool
  | .nop => true
  | .setConst dst _ => bound < dst
  | .copy dst _ => bound < dst
  | .binOp _ dst _ _ => bound < dst
  | .load _ _ dst _ _ => bound < dst
  | .loadBE _ _ dst _ _ => bound < dst
  | .store _ _ _ _ _ => true
  | .storeBE _ _ _ _ _ => true
  | .call dst _ _ _ => bound < dst
  | .callSW dst _ _ _ => bound < dst
  | .ifNz _ t e => swWritesAllGt bound t && swWritesAllGt bound e
  | .forLoop _ it b => bound < it && swWritesAllGt bound b
  | .pair s1 s2 => swWritesAllGt bound s1 && swWritesAllGt bound s2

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
  | .ifNz _ _ _ => false
  | .forLoop _ _ _ => false
  | .pair s1 s2 => swIsPureArith s1 && swIsPureArith s2

private def swHasNoStore : StoreWorldStmt → Bool
  | .nop => true
  | .setConst _ _ => true
  | .copy _ _ => true
  | .binOp _ _ _ _ => true
  | .load _ _ _ _ _ => true
  | .loadBE _ _ _ _ _ => true
  | .store _ _ _ _ _ => false
  | .storeBE _ _ _ _ _ => false
  | .call _ _ _ _ => false
  | .callSW _ _ _ _ => false
  | .ifNz _ t e => swHasNoStore t && swHasNoStore e
  | .forLoop _ _ b => swHasNoStore b
  | .pair s1 s2 => swHasNoStore s1 && swHasNoStore s2

private theorem evalSW_pair_eq (a b : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a b) e w =
      evalStoreWorldStmt [] b (evalStoreWorldStmt [] a e w).1 (evalStoreWorldStmt [] a e w).2 := rfl

private theorem updateSlot_ne {e : SlotEnv} {k s : Nat} {v : BitVec 64} (hne : k ≠ s) :
    updateSlot e s v k = e k := by
  simp only [updateSlot, beq_iff_eq, hne, ↓reduceIte]

private theorem updateSlot_eq {e : SlotEnv} {s : Nat} {v : BitVec 64} :
    updateSlot e s v s = v := by
  simp only [updateSlot, beq_self_eq_true, ↓reduceIte]

private theorem evalSW_forIter_preserves_slot (iterSlot s : Nat) (body : StoreWorldStmt)
    (hne : s ≠ iterSlot)
    (hstep : ∀ e w, (evalStoreWorldStmt [] body e w).1 s = e s) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] body e0 w0
        (updateSlot e1 iterSlot (i + 1#64), w1)) base k e w).1 s = e s := by
  intro base k
  induction k generalizing base with
  | zero => intro e w; rfl
  | succ k ih =>
    intro e w
    simp only [evalSWForIter]
    rw [ih (base + 1), updateSlot_ne hne, hstep e w]

private theorem evalSW_preserves_le (bound : Nat) (stmt : StoreWorldStmt)
    (h : swWritesAllGt bound stmt = true) :
    ∀ (s : Nat), s ≤ bound → ∀ (e : SlotEnv) (w : World),
      (evalStoreWorldStmt [] stmt e w).1 s = e s := by
  induction stmt with
  | nop => intro _ _ _ _; rfl
  | setConst dst _ =>
    intro s hs e w; simp only [swWritesAllGt, decide_eq_true_eq] at h; exact updateSlot_ne (by omega)
  | copy dst _ =>
    intro s hs e w; simp only [swWritesAllGt, decide_eq_true_eq] at h; exact updateSlot_ne (by omega)
  | binOp _ dst _ _ =>
    intro s hs e w; simp only [swWritesAllGt, decide_eq_true_eq] at h; exact updateSlot_ne (by omega)
  | load _ _ dst _ _ =>
    intro s hs e w; simp only [swWritesAllGt, decide_eq_true_eq] at h; exact updateSlot_ne (by omega)
  | loadBE _ _ dst _ _ =>
    intro s hs e w; simp only [swWritesAllGt, decide_eq_true_eq] at h; exact updateSlot_ne (by omega)
  | store _ _ _ _ _ => intro _ _ _ _; rfl
  | storeBE _ _ _ _ _ => intro _ _ _ _; rfl
  | call _ _ _ _ => intro _ _ _ _; rfl
  | callSW _ _ _ _ => intro _ _ _ _; rfl
  | ifNz _ t eBody ihT ihE =>
    intro s hs e w
    simp only [swWritesAllGt, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    split
    · exact ihT h.1 s hs e w
    · exact ihE h.2 s hs e w
  | forLoop _ iterSlot body ihB =>
    intro s hs e w
    simp only [swWritesAllGt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalStoreWorldStmt]
    rw [evalSW_forIter_preserves_slot iterSlot s body (by omega) (ihB h.2 s hs)]
    exact updateSlot_ne (by omega)
  | pair s1 s2 ih1 ih2 =>
    intro s hs e w
    simp only [swWritesAllGt, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    rw [ih2 h.2 s hs, ih1 h.1 s hs]

private theorem evalSW_forIter_preserves_mem (iterSlot : Nat) (body : StoreWorldStmt)
    (hstep : ∀ e w, (evalStoreWorldStmt [] body e w).2 = w) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      (evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] body e0 w0
        (updateSlot e1 iterSlot (i + 1#64), w1)) base k e w).2 = w := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro e w
    simp only [evalSWForIter]
    rw [ih (base + 1), hstep e w]

private theorem evalSW_preserves_mem (stmt : StoreWorldStmt)
    (h : swHasNoStore stmt = true) :
    ∀ (e : SlotEnv) (w : World), (evalStoreWorldStmt [] stmt e w).2 = w := by
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _ =>
    intro _ _; rfl
  | store _ _ _ _ _ | storeBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _ => cases h
  | ifNz _ t eBody ihT ihE =>
    intro e w
    simp only [swHasNoStore, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    split
    · exact ihT h.1 e w
    · exact ihE h.2 e w
  | forLoop _ it b ihB =>
    intro e w
    simp only [swHasNoStore] at h
    simp only [evalStoreWorldStmt]
    exact evalSW_forIter_preserves_mem it b (ihB h) _ _ _ _
  | pair s1 s2 ih1 ih2 =>
    intro e w
    simp only [swHasNoStore, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    rw [ih2 h.2, ih1 h.1]

private theorem swStmtSafe_of_pureArith (r w : List MemRange) (stmt : StoreWorldStmt)
    (hp : swIsPureArith stmt = true) :
    ∀ (e : SlotEnv) (st : World), SWStmtSafe [] r w stmt e st := by
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ => intro _ _; trivial
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ | callSW _ _ _ _ | ifNz _ _ _ | forLoop _ _ _ => cases hp
  | pair s1 s2 ih1 ih2 =>
    intro e st
    simp only [swIsPureArith, Bool.and_eq_true] at hp
    exact ⟨ih1 hp.1 e st, ih2 hp.2 _ _⟩

private theorem swStmtSafe_pair {r w : List MemRange} {s1 s2 : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (h1 : SWStmtSafe [] r w s1 e st)
    (h2 : SWStmtSafe [] r w s2 (evalStoreWorldStmt [] s1 e st).1 (evalStoreWorldStmt [] s1 e st).2) :
    SWStmtSafe [] r w (.pair s1 s2) e st :=
  ⟨h1, h2⟩

private theorem swStmtSafe_pair_with {r w : List MemRange} {s1 s2 : StoreWorldStmt}
    {e : SlotEnv} {st : World} {P : SlotEnv → Prop}
    (h1 : SWStmtSafe [] r w s1 e st)
    (hP : P (evalStoreWorldStmt [] s1 e st).1)
    (h2 : ∀ e' w', P e' → SWStmtSafe [] r w s2 e' w') :
    SWStmtSafe [] r w (.pair s1 s2) e st :=
  ⟨h1, h2 _ _ hP⟩

private theorem swStmtSafe_ifNz_nop {r w : List MemRange} {cond : Nat} {t : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (ht : (e cond != 0#64) = true → SWStmtSafe [] r w t e st) :
    SWStmtSafe [] r w (.ifNz cond t .nop) e st := by
  change (if e cond != 0#64 then SWStmtSafe [] r w t e st else True)
  split
  · next hc => exact ht hc
  · trivial

private theorem swForIterSafe_of_inv (r w : List MemRange) (it : Nat) (body : StoreWorldStmt)
    (P : SlotEnv → Prop)
    (hsafe : ∀ e st, P e → SWStmtSafe [] r w body e st)
    (hpres : ∀ i e st, P e → P (updateSlot (evalStoreWorldStmt [] body e st).1 it (i + 1#64))) :
    ∀ (base k : Nat) (e : SlotEnv) (st : World), P e →
      SWForIterSafe
        (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 it (i + 1#64), w1))
        (fun _ e0 w0 => SWStmtSafe [] r w body e0 w0)
        base k e st := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro e st hP
    exact ⟨hsafe e st hP, ih (base + 1) _ _ (hpres (BitVec.ofNat 64 base) e st hP)⟩

private theorem swStmtSafe_forLoop_inv (r w : List MemRange) (countSlot iterSlot : Nat)
    (body : StoreWorldStmt) (P : SlotEnv → Prop)
    (e : SlotEnv) (st : World)
    (hcnt : (e countSlot).toNat < 2 ^ 62)
    (hP0 : P (updateSlot e iterSlot 0#64))
    (hsafe : ∀ ex wx, P ex → SWStmtSafe [] r w body ex wx)
    (hpres : ∀ i ex wx, P ex → P (updateSlot (evalStoreWorldStmt [] body ex wx).1 iterSlot (i + 1#64))) :
    SWStmtSafe [] r w (.forLoop countSlot iterSlot body) e st :=
  ⟨hcnt, swForIterSafe_of_inv r w iterSlot body P hsafe hpres 0 (e countSlot).toNat (updateSlot e iterSlot 0#64) st hP0⟩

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

private theorem bv64_and_15_le (x : BitVec 64) : (x &&& 15#64).toNat ≤ 15 := by
  rw [BitVec.toNat_and]
  have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem bv64_and_31_le (x : BitVec 64) : (x &&& 31#64).toNat ≤ 31 := by
  rw [BitVec.toNat_and]
  have h31 : (31#64 : BitVec 64).toNat = 2 ^ 5 - 1 := rfl
  rw [h31, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem bv64_and_1023_le (x : BitVec 64) : (x &&& 1023#64).toNat ≤ 1023 := by
  rw [BitVec.toNat_and]
  have h1023 : (1023#64 : BitVec 64).toNat = 2 ^ 10 - 1 := rfl
  rw [h1023, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ### Base Environment Invariant for `poly1305Prog` -/

private structure PBaseInv (ctx io op len : BitVec 64) (e : SlotEnv) : Prop where
  s0  : e 0  = ctx
  s1  : e 1  = io
  s2  : e 2  = op
  s3  : e 3  = len
  s4  : e 4  = 0#64
  s5  : e 5  = 1#64
  s6  : e 6  = 2#64
  s7  : e 7  = 4#64
  s8  : e 8  = 5#64
  s9  : e 9  = 8#64
  s10 : e 10 = 12#64
  s11 : e 11 = 14#64
  s12 : e 12 = 15#64
  s13 : e 13 = 16#64
  s14 : e 14 = 24#64
  s15 : e 15 = 26#64
  s16 : e 16 = 31#64
  s17 : e 17 = 32#64
  s18 : e 18 = 40#64
  s19 : e 19 = 48#64
  s20 : e 20 = 52#64
  s21 : e 21 = 1024#64
  s22 : e 22 = 1023#64
  s23 : e 23 = 0x3ffffff#64
  s24 : e 24 = 0xffffffffffffffff#64
  s25 : e 25 = 0x0ffffffc0fffffff#64
  s26 : e 26 = 0x0ffffffc0ffffffc#64
  s27 : e 27 = ctx + 32#64
  s28 : e 28 = ctx + 48#64
  s31 : e 31 = (if op == 1#64 then 1#64 else 0#64)

private theorem pBaseInv_preserved {ctx io op len : BitVec 64} {e : SlotEnv} {w : World}
    (stmt : StoreWorldStmt) (hgt : swWritesAllGt 31 stmt = true)
    (hinv : PBaseInv ctx io op len e) :
    PBaseInv ctx io op len (evalStoreWorldStmt [] stmt e w).1 :=
  { s0  := (evalSW_preserves_le 31 stmt hgt 0  (by decide) e w).trans hinv.s0
    s1  := (evalSW_preserves_le 31 stmt hgt 1  (by decide) e w).trans hinv.s1
    s2  := (evalSW_preserves_le 31 stmt hgt 2  (by decide) e w).trans hinv.s2
    s3  := (evalSW_preserves_le 31 stmt hgt 3  (by decide) e w).trans hinv.s3
    s4  := (evalSW_preserves_le 31 stmt hgt 4  (by decide) e w).trans hinv.s4
    s5  := (evalSW_preserves_le 31 stmt hgt 5  (by decide) e w).trans hinv.s5
    s6  := (evalSW_preserves_le 31 stmt hgt 6  (by decide) e w).trans hinv.s6
    s7  := (evalSW_preserves_le 31 stmt hgt 7  (by decide) e w).trans hinv.s7
    s8  := (evalSW_preserves_le 31 stmt hgt 8  (by decide) e w).trans hinv.s8
    s9  := (evalSW_preserves_le 31 stmt hgt 9  (by decide) e w).trans hinv.s9
    s10 := (evalSW_preserves_le 31 stmt hgt 10 (by decide) e w).trans hinv.s10
    s11 := (evalSW_preserves_le 31 stmt hgt 11 (by decide) e w).trans hinv.s11
    s12 := (evalSW_preserves_le 31 stmt hgt 12 (by decide) e w).trans hinv.s12
    s13 := (evalSW_preserves_le 31 stmt hgt 13 (by decide) e w).trans hinv.s13
    s14 := (evalSW_preserves_le 31 stmt hgt 14 (by decide) e w).trans hinv.s14
    s15 := (evalSW_preserves_le 31 stmt hgt 15 (by decide) e w).trans hinv.s15
    s16 := (evalSW_preserves_le 31 stmt hgt 16 (by decide) e w).trans hinv.s16
    s17 := (evalSW_preserves_le 31 stmt hgt 17 (by decide) e w).trans hinv.s17
    s18 := (evalSW_preserves_le 31 stmt hgt 18 (by decide) e w).trans hinv.s18
    s19 := (evalSW_preserves_le 31 stmt hgt 19 (by decide) e w).trans hinv.s19
    s20 := (evalSW_preserves_le 31 stmt hgt 20 (by decide) e w).trans hinv.s20
    s21 := (evalSW_preserves_le 31 stmt hgt 21 (by decide) e w).trans hinv.s21
    s22 := (evalSW_preserves_le 31 stmt hgt 22 (by decide) e w).trans hinv.s22
    s23 := (evalSW_preserves_le 31 stmt hgt 23 (by decide) e w).trans hinv.s23
    s24 := (evalSW_preserves_le 31 stmt hgt 24 (by decide) e w).trans hinv.s24
    s25 := (evalSW_preserves_le 31 stmt hgt 25 (by decide) e w).trans hinv.s25
    s26 := (evalSW_preserves_le 31 stmt hgt 26 (by decide) e w).trans hinv.s26
    s27 := (evalSW_preserves_le 31 stmt hgt 27 (by decide) e w).trans hinv.s27
    s28 := (evalSW_preserves_le 31 stmt hgt 28 (by decide) e w).trans hinv.s28
    s31 := (evalSW_preserves_le 31 stmt hgt 31 (by decide) e w).trans hinv.s31 }

private theorem pBaseInv_update_gt {ctx io op len : BitVec 64} {e : SlotEnv}
    {s : Nat} (hs : 31 < s) {v : BitVec 64} (hinv : PBaseInv ctx io op len e) :
    PBaseInv ctx io op len (updateSlot e s v) :=
  { s0  := (updateSlot_ne (by omega)).trans hinv.s0
    s1  := (updateSlot_ne (by omega)).trans hinv.s1
    s2  := (updateSlot_ne (by omega)).trans hinv.s2
    s3  := (updateSlot_ne (by omega)).trans hinv.s3
    s4  := (updateSlot_ne (by omega)).trans hinv.s4
    s5  := (updateSlot_ne (by omega)).trans hinv.s5
    s6  := (updateSlot_ne (by omega)).trans hinv.s6
    s7  := (updateSlot_ne (by omega)).trans hinv.s7
    s8  := (updateSlot_ne (by omega)).trans hinv.s8
    s9  := (updateSlot_ne (by omega)).trans hinv.s9
    s10 := (updateSlot_ne (by omega)).trans hinv.s10
    s11 := (updateSlot_ne (by omega)).trans hinv.s11
    s12 := (updateSlot_ne (by omega)).trans hinv.s12
    s13 := (updateSlot_ne (by omega)).trans hinv.s13
    s14 := (updateSlot_ne (by omega)).trans hinv.s14
    s15 := (updateSlot_ne (by omega)).trans hinv.s15
    s16 := (updateSlot_ne (by omega)).trans hinv.s16
    s17 := (updateSlot_ne (by omega)).trans hinv.s17
    s18 := (updateSlot_ne (by omega)).trans hinv.s18
    s19 := (updateSlot_ne (by omega)).trans hinv.s19
    s20 := (updateSlot_ne (by omega)).trans hinv.s20
    s21 := (updateSlot_ne (by omega)).trans hinv.s21
    s22 := (updateSlot_ne (by omega)).trans hinv.s22
    s23 := (updateSlot_ne (by omega)).trans hinv.s23
    s24 := (updateSlot_ne (by omega)).trans hinv.s24
    s25 := (updateSlot_ne (by omega)).trans hinv.s25
    s26 := (updateSlot_ne (by omega)).trans hinv.s26
    s27 := (updateSlot_ne (by omega)).trans hinv.s27
    s28 := (updateSlot_ne (by omega)).trans hinv.s28
    s31 := (updateSlot_ne (by omega)).trans hinv.s31 }

private theorem pPrefix_baseInv (ctx io op len : BitVec 64) (mem : Mem) :
    let r := evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem }
    PBaseInv ctx io op len r.1 ∧
    r.1 29 = 0xffffffffffffffd4#64 ∧
    r.1 30 = 0#64 ∧
    r.1 32 = (if op == 2#64 then 1#64 else 0#64) ∧
    r.1 33 = ((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64)) ∧
    r.2 = { mem := mem } := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, rfl, rfl, rfl, rfl⟩

private theorem pDispatch_safe (r w : List MemRange) (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w pDispatch e st := by
  unfold pDispatch
  apply swStmtSafe_ifNz_nop
  intro _
  apply swStmtSafe_pair (by trivial)
  change (if _ != 0#64 then True else True)
  split <;> trivial

private theorem pBaseInv_update_disp {ctx io op len : BitVec 64} {e : SlotEnv}
    {s : Nat} (hs : s = 29 ∨ s = 30) {v : BitVec 64} (hinv : PBaseInv ctx io op len e) :
    PBaseInv ctx io op len (updateSlot e s v) :=
  { s0  := (updateSlot_ne (by omega)).trans hinv.s0
    s1  := (updateSlot_ne (by omega)).trans hinv.s1
    s2  := (updateSlot_ne (by omega)).trans hinv.s2
    s3  := (updateSlot_ne (by omega)).trans hinv.s3
    s4  := (updateSlot_ne (by omega)).trans hinv.s4
    s5  := (updateSlot_ne (by omega)).trans hinv.s5
    s6  := (updateSlot_ne (by omega)).trans hinv.s6
    s7  := (updateSlot_ne (by omega)).trans hinv.s7
    s8  := (updateSlot_ne (by omega)).trans hinv.s8
    s9  := (updateSlot_ne (by omega)).trans hinv.s9
    s10 := (updateSlot_ne (by omega)).trans hinv.s10
    s11 := (updateSlot_ne (by omega)).trans hinv.s11
    s12 := (updateSlot_ne (by omega)).trans hinv.s12
    s13 := (updateSlot_ne (by omega)).trans hinv.s13
    s14 := (updateSlot_ne (by omega)).trans hinv.s14
    s15 := (updateSlot_ne (by omega)).trans hinv.s15
    s16 := (updateSlot_ne (by omega)).trans hinv.s16
    s17 := (updateSlot_ne (by omega)).trans hinv.s17
    s18 := (updateSlot_ne (by omega)).trans hinv.s18
    s19 := (updateSlot_ne (by omega)).trans hinv.s19
    s20 := (updateSlot_ne (by omega)).trans hinv.s20
    s21 := (updateSlot_ne (by omega)).trans hinv.s21
    s22 := (updateSlot_ne (by omega)).trans hinv.s22
    s23 := (updateSlot_ne (by omega)).trans hinv.s23
    s24 := (updateSlot_ne (by omega)).trans hinv.s24
    s25 := (updateSlot_ne (by omega)).trans hinv.s25
    s26 := (updateSlot_ne (by omega)).trans hinv.s26
    s27 := (updateSlot_ne (by omega)).trans hinv.s27
    s28 := (updateSlot_ne (by omega)).trans hinv.s28
    s31 := (updateSlot_ne (by omega)).trans hinv.s31 }

private theorem pDispatch_preserves_baseInv {ctx io op len : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : PBaseInv ctx io op len e) :
    PBaseInv ctx io op len (evalStoreWorldStmt [] pDispatch e st).1 ∧
    (evalStoreWorldStmt [] pDispatch e st).2 = st := by
  have hmem : (evalStoreWorldStmt [] pDispatch e st).2 = st :=
    evalSW_preserves_mem pDispatch (by decide) e st
  refine ⟨?_, hmem⟩
  unfold pDispatch
  simp only [evalStoreWorldStmt]
  split
  · by_cases h34 : ((updateSlot e 34 (evalScalarBinOp ScalarBinOp.ule (e 3) (e 21)) 34) != 0#64) = true
    · simp only [h34, ↓reduceIte]
      exact pBaseInv_update_disp (Or.inr rfl) (pBaseInv_update_gt (by decide) hinv)
    · simp only [h34]
      exact pBaseInv_update_disp (Or.inl rfl) (pBaseInv_update_gt (by decide) hinv)
  · exact hinv

private theorem pDispatch_run_implies_len_le {ctx io op len : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : PBaseInv ctx io op len e) (h30 : e 30 = 0#64)
    (hrun : ((evalStoreWorldStmt [] pDispatch e st).1 30 != 0#64) = true) :
    len.toNat ≤ 1024 := by
  unfold pDispatch at hrun
  simp only [evalStoreWorldStmt] at hrun
  split at hrun
  · simp only [evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hinv.s3, hinv.s21] at hrun
    by_cases hle : BitVec.ule len 1024#64
    · simp only [BitVec.ule, decide_eq_true_eq] at hle
      exact hle
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at hrun
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h30,
        bne_self_eq_false] at hrun
  · simp only [h30, bne_self_eq_false] at hrun
    cases hrun

private theorem pInitR_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 128) r)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pInitR e st := by
  unfold pInitR
  apply swStmtSafe_pair
  · unfold pInitRLoad
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · rw [hinv.s0, hinv.s4]
      exact spanInRanges_sub_offset hctxR (by decide) (by decide) 0#64 8 (by decide) (by decide)
    · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s0, hinv.s9]
      exact spanInRanges_sub_offset hctxR (by decide) (by decide) 8#64 8 (by decide) (by decide)
  · exact swStmtSafe_of_pureArith r w (.pair pInitRClampArith pInitRScaleZero) (by decide) _ _

private theorem pInitR_nblocks_lt {ctx io op len : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : PBaseInv ctx io op len e) (hlen : len.toNat ≤ 1024) :
    ((evalStoreWorldStmt [] pInitR e st).1 59).toNat < 2 ^ 62 := by
  have hinv1 := pBaseInv_preserved (.pair pInitRLoad pInitRClampArith) (by decide) (w := st) hinv
  have hsplit : evalStoreWorldStmt [] pInitR e st =
      evalStoreWorldStmt [] pInitRScaleZero
        (evalStoreWorldStmt [] (.pair pInitRLoad pInitRClampArith) e st).1
        (evalStoreWorldStmt [] (.pair pInitRLoad pInitRClampArith) e st).2 := rfl
  rw [hsplit]
  generalize hp : evalStoreWorldStmt [] (.pair pInitRLoad pInitRClampArith) e st = p at hinv1
  rcases p with ⟨e1, w1⟩
  dsimp only at hinv1 ⊢
  simp only [pInitRScaleZero, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s3, hinv1.s12, hinv1.s7]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : len.toNat + 15 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have h4 : 4 % 2 ^ 64 % 64 = 4 := by decide
  rw [h4, Nat.shiftRight_eq_div_pow]
  omega

private theorem pBlkZero_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 128) w)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pBlkZero e st := by
  unfold pBlkZero
  refine ⟨⟨rfl, ?_⟩, ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩⟩
  · rw [hinv.s28, hinv.s4]
    exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 48 0#64 8 (by decide) (by decide)
  · rw [hinv.s28, hinv.s9]
    exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 48 8#64 8 (by decide) (by decide)
  · rw [hinv.s28, hinv.s13]
    exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 48 16#64 8 (by decide) (by decide)

private theorem pBlkLen_safe_and_bound {ctx io op len : BitVec 64} {r w : List MemRange}
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pBlkLen e st ∧
    ((evalStoreWorldStmt [] pBlkLen e st).1 63).toNat ≤ 16 := by
  constructor
  · unfold pBlkLen
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ?_⟩⟩⟩
    change (if _ != 0#64 then True else True)
    split <;> trivial
  · unfold pBlkLen
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s13]
    by_cases hlt : BitVec.ult (e 3 - (e 60 <<< ((e 7).toNat % 64))) 16#64
    · simp only [hlt, ↓reduceIte, bne_iff_ne, ne_eq]
      have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [h10, not_false_eq_true, ↓reduceIte, updateSlot, beq_self_eq_true]
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      omega
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, updateSlot,
        Nat.reduceBEq, beq_self_eq_true]
      decide

private theorem pBlkCopyBody_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 128) w)
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pBlkCopyBody e st := by
  unfold pBlkCopyBody
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩⟩⟩
  · simp only [evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s1, hinv.s22]
    exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 1 (by decide)
      (by have := bv64_and_1023_le (e 61 + (e 65 &&& e 12)); omega)
  · simp only [evalScalarBinOp, updateSlot, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, hinv.s28, hinv.s12]
    exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 48 (e 65 &&& 15#64) 1 (by decide)
      (by have := bv64_and_15_le (e 65); omega)

private theorem pBlkCopyLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 128) w)
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e)
    (h63 : (e 63).toNat ≤ 16) :
    SWStmtSafe [] r w pBlkCopyLoop e st := by
  unfold pBlkCopyLoop
  exact swStmtSafe_forLoop_inv r w 63 65 pBlkCopyBody (PBaseInv ctx io op len) e st
    (by omega) (pBaseInv_update_gt (by decide) hinv)
    (fun ex wx hx => pBlkCopyBody_safe hctxW hioR ex wx hx)
    (fun _ ex wx hx => pBaseInv_update_gt (by decide) (pBaseInv_preserved pBlkCopyBody (by decide) hx))

private theorem pBlkHiBit_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 128) w)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pBlkHiBit e st := by
  unfold pBlkHiBit
  refine ⟨trivial, ⟨rfl, ?_⟩⟩
  simp only [evalScalarBinOp, updateSlot, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, hinv.s28, hinv.s16]
  exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 48 (e 63 &&& 31#64) 1 (by decide)
    (by have := bv64_and_31_le (e 63); omega)

private theorem pBlkLoad_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 128) r)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pBlkLoad e st := by
  unfold pBlkLoad
  refine ⟨⟨rfl, ?_⟩, ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩⟩
  · rw [hinv.s28, hinv.s4]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 48 0#64 8 (by decide) (by decide)
  · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s28, hinv.s9]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 48 8#64 8 (by decide) (by decide)
  · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s28, hinv.s13]
    exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 48 16#64 1 (by decide) (by decide)

private theorem pBlockBody_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 128) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 128) w)
    (hioR : spanInRanges io (BitVec.ofNat 64 1024) r)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pBlockBody e st := by
  unfold pBlockBody
  apply swStmtSafe_pair_with (P := PBaseInv ctx io op len)
  · apply swStmtSafe_pair_with (P := fun ex => PBaseInv ctx io op len ex ∧ (ex 63).toNat ≤ 16)
    · apply swStmtSafe_pair_with (P := PBaseInv ctx io op len)
        (pBlkZero_safe hctxW e st hinv) (pBaseInv_preserved pBlkZero (by decide) hinv)
      intro e1 w1 hi1
      exact (pBlkLen_safe_and_bound (r := r) (w := w) e1 w1 hi1).1
    · rw [evalSW_pair_eq]
      have hi1 := pBaseInv_preserved pBlkZero (by decide) (w := st) hinv
      exact ⟨pBaseInv_preserved pBlkLen (by decide) hi1,
             (pBlkLen_safe_and_bound (r := r) (w := w) _ _ hi1).2⟩
    · intro e2 w2 ⟨hi2, h63⟩
      apply swStmtSafe_pair_with (P := PBaseInv ctx io op len)
        (pBlkCopyLoop_safe hctxW hioR e2 w2 hi2 h63)
        (pBaseInv_preserved pBlkCopyLoop (by decide) hi2)
      intro e3 w3 hi3
      exact pBlkHiBit_safe hctxW e3 w3 hi3
  · exact pBaseInv_preserved (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) (by decide) hinv
  · intro e4 w4 hi4
    apply swStmtSafe_pair_with (P := PBaseInv ctx io op len)
    · apply swStmtSafe_pair_with (P := PBaseInv ctx io op len)
      · apply swStmtSafe_pair (pBlkLoad_safe hctxR e4 w4 hi4)
        exact swStmtSafe_of_pureArith r w pBlkUnpackArith (by decide) _ _
      · exact pBaseInv_preserved (.pair pBlkLoad pBlkUnpackArith) (by decide) hi4
      · intro e5 w5 _
        exact swStmtSafe_of_pureArith r w pBlkAddH (by decide) e5 w5
    · exact pBaseInv_preserved (.pair (.pair pBlkLoad pBlkUnpackArith) pBlkAddH) (by decide) hi4
    · intro e6 w6 _
      exact swStmtSafe_of_pureArith r w (.pair pBlkMul pBlkCarry) (by decide) e6 w6

private theorem pFinalPackAddS_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 128) r)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pFinalPackAddS e st := by
  unfold pFinalPackAddS
  apply swStmtSafe_pair_with (P := PBaseInv ctx io op len)
    (swStmtSafe_of_pureArith r w pFinalPack (by decide) e st)
    (pBaseInv_preserved pFinalPack (by decide) hinv)
  intro e1 w1 hinv1
  apply swStmtSafe_pair
  · unfold pFinalLoadS
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · rw [hinv1.s0, hinv1.s13]
      exact spanInRanges_sub_offset hctxR (by decide) (by decide) 16#64 8 (by decide) (by decide)
    · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv1.s0, hinv1.s14]
      exact spanInRanges_sub_offset hctxR (by decide) (by decide) 24#64 8 (by decide) (by decide)
  · exact swStmtSafe_of_pureArith r w pFinalAddS (by decide) _ _

private theorem pTagOut_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 128) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 128) w)
    (e : SlotEnv) (st : World) (hinv : PBaseInv ctx io op len e) :
    SWStmtSafe [] r w pTagOut e st := by
  unfold pTagOut
  change (if e 31 != 0#64 then SWStmtSafe [] r w pTagOutMac e st else SWStmtSafe [] r w pTagOutVerify e st)
  split
  · unfold pTagOutMac
    refine ⟨⟨rfl, ?_⟩, ⟨⟨rfl, ?_⟩, trivial⟩⟩
    · rw [hinv.s27, hinv.s4]
      exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 32 0#64 8 (by decide) (by decide)
    · rw [hinv.s27, hinv.s9]
      exact spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 32 8#64 8 (by decide) (by decide)
  · unfold pTagOutVerify
    apply swStmtSafe_pair
    · unfold pTagOutVerifyLoad
      refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
      · rw [hinv.s27, hinv.s4]
        exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 32 0#64 8 (by decide) (by decide)
      · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s27, hinv.s9]
        exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 32 8#64 8 (by decide) (by decide)
    · apply swStmtSafe_pair (swStmtSafe_of_pureArith r w pTagOutVerifyCmp (by decide) _ _)
      unfold pTagOutVerifyBranch
      change (if _ != 0#64 then True else True)
      split <;> trivial

/-- **Theorem (`poly1305_prog_safe`)**:
Complete pure-Lean 4.35 safety proof (`SWProgSafe poly1305Prog []`) for the IETF RFC 8439 §2.5
Poly1305 130-bit MAC kernel `kernels/crypto/poly1305_mac.nssa` under `SWEntryPreSat poly1305EntryPre`. -/
theorem poly1305_prog_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    SWProgSafe poly1305Prog [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  refine ⟨poly1305_def_init, ?_⟩
  rcases hpre with ⟨_, hw, _, _, _⟩
  have hctxPair := hw (0, 128) (by simp [poly1305EntryPre])
  have hioPair := hw (1, 1024) (by simp [poly1305EntryPre])
  simp only [argAt4] at hctxPair hioPair
  have hctxR : spanInRanges init.rdi (BitVec.ofNat 64 128) init.readable := hctxPair.2.1
  have hctxW : spanInRanges init.rdi (BitVec.ofNat 64 128) writable := hctxPair.2.2
  have hioR : spanInRanges init.rsi (BitVec.ofNat 64 1024) init.readable := hioPair.2.1
  change SWStmtSafe [] init.readable writable
    (.pair (.pair pPrefix1 pPrefix2) (.pair pDispatch (.ifNz 30 pValidBody .nop)))
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  apply swStmtSafe_pair (swStmtSafe_of_pureArith init.readable writable (.pair pPrefix1 pPrefix2) (by decide) _ _)
  have hpre0 := pPrefix_baseInv init.rdi init.rsi init.rdx init.rcx init.mem0
  rcases hpre0 with ⟨hb0, _, h30_0, _, _, _⟩
  apply swStmtSafe_pair (pDispatch_safe init.readable writable _ _)
  apply swStmtSafe_ifNz_nop
  intro hrun
  have hlen := pDispatch_run_implies_len_le hb0 h30_0 hrun
  have hb1 := (pDispatch_preserves_baseInv (st := (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2)
        (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2) hb0).1
  generalize hp1 : evalStoreWorldStmt [] pDispatch
      (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2)
        (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
      (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2)
        (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2 = p1 at hb1
  rcases p1 with ⟨e1, w1⟩
  dsimp only at hb1 ⊢
  unfold pValidBody
  apply swStmtSafe_pair_with (P := PBaseInv init.rdi init.rsi init.rdx init.rcx)
  · apply swStmtSafe_pair_with (P := fun ex => PBaseInv init.rdi init.rsi init.rdx init.rcx ex ∧ (ex 59).toNat < 2 ^ 62)
      (pInitR_safe hctxR e1 w1 hb1)
      ⟨pBaseInv_preserved pInitR (by decide) hb1, pInitR_nblocks_lt hb1 hlen⟩
    intro e2 w2 ⟨hb2, hnb⟩
    unfold pBlockLoop
    exact swStmtSafe_forLoop_inv init.readable writable 59 60 pBlockBody
      (PBaseInv init.rdi init.rsi init.rdx init.rcx) e2 w2
      hnb (pBaseInv_update_gt (by decide) hb2)
      (fun ex wx hx => pBlockBody_safe hctxR hctxW hioR ex wx hx)
      (fun _ ex wx hx => pBaseInv_update_gt (by decide) (pBaseInv_preserved pBlockBody (by decide) hx))
  · exact pBaseInv_preserved (.pair pInitR pBlockLoop) (by decide) hb1
  · intro e3 w3 hb3
    apply swStmtSafe_pair_with (P := PBaseInv init.rdi init.rsi init.rdx init.rcx)
      (swStmtSafe_of_pureArith init.readable writable (.pair pFinalCarry pFinalG) (by decide) e3 w3)
      (pBaseInv_preserved (.pair pFinalCarry pFinalG) (by decide) hb3)
    intro e4 w4 hb4
    apply swStmtSafe_pair_with (P := PBaseInv init.rdi init.rsi init.rdx init.rcx)
    · apply swStmtSafe_pair_with (P := PBaseInv init.rdi init.rsi init.rdx init.rcx)
        (swStmtSafe_of_pureArith init.readable writable pFinalSelect (by decide) e4 w4)
        (pBaseInv_preserved pFinalSelect (by decide) hb4)
      intro e5 w5 hb5
      exact pFinalPackAddS_safe hctxR e5 w5 hb5
    · exact pBaseInv_preserved (.pair pFinalSelect pFinalPackAddS) (by decide) hb4
    · intro e6 w6 hb6
      exact pTagOut_safe hctxR hctxW e6 w6 hb6

/-- **Flagship Hardware Theorem (`poly1305_sw_pcc_sound`)**:
ZERO-GAP End-to-End Hardware Machine-Code Certification for the IETF RFC 8439 §2.5 Poly1305
130-bit MAC kernel `kernels/crypto/poly1305_mac.nssa` (exact 6,257-byte `noble-lower
compile-store-world` x86-64 binary, 201 slots, 1,616 B frame, 1,624 B static stack, 0 callees)
under arbitrary `stackMem0` and universal `havoc`. -/
theorem poly1305_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1624 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    let spec := evalStoreWorldProg poly1305Prog [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound poly1305Prog [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1624 := by
  have hstack' : swStaticStackBound poly1305Prog [] ≤ stackLimit := by
    rw [poly1305_static_stack_bound]; exact hstack
  have hsafe := poly1305_prog_safe init writable hpre
  have hres := validateStoreWorldLinked_sound poly1305Prog []
    poly1305Chunks poly1305Chunks
    poly1305_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [poly1305_static_stack_bound] at hres
  exact hres

/-! ### Constructive Non-Vacuity Witness for `poly1305_sw_pcc_sound` (Zero `NobleRfc8439Sem` Deps) -/

private def pVecCtxAddr : BitVec 64 := 0x0000000000010000#64
private def pVecIoAddr  : BitVec 64 := 0x0000000000020000#64
private def pVecRsp0    : BitVec 64 := 0x0000000000040008#64
private def pVecRetAddr : BitVec 64 := 0x0000000000080000#64
private def pVecRanges  : List MemRange := [(pVecCtxAddr, 128#64), (pVecIoAddr, 1024#64)]
private def pZeroMem    : Mem := fun _ => 0

private def mkPVecInit (op len : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := pVecCtxAddr
  rsi := pVecIoAddr
  rdx := op
  rcx := len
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
  rsp0 := pVecRsp0
  retAddr := pVecRetAddr
  mem0 := mem
  readable := pVecRanges

private theorem pVec_stackDisjoint (op len : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkPVecInit op len mem).rsp0 4096 (mkPVecInit op len mem).readable pVecRanges := by
  dsimp only [StackMemDisjoint, mkPVecInit, pVecRanges, pVecRsp0, pVecCtxAddr, pVecIoAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem pVec_entryPreSat (op len : BitVec 64) (mem : Mem) :
    SWEntryPreSat poly1305EntryPre (mkPVecInit op len mem) pVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkPVecInit, pVecRanges, pVecCtxAddr, pVecIoAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [poly1305EntryPre] at hp
  · intro p hp; simp only [poly1305EntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      refine ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      refine ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [poly1305EntryPre] at hp
  · intro p hp; simp [poly1305EntryPre] at hp
  · intro p hp; simp [poly1305EntryPre] at hp

/-- **Theorem (`poly1305_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the flagship Option B
hardware theorem `poly1305_sw_pcc_sound` are jointly satisfiable. -/
theorem poly1305_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      1624 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat poly1305EntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkPVecInit 1#64 0#64 pZeroMem, pVecRanges, 4096)
    ⟨by decide, by decide,
     pVec_stackDisjoint 1#64 0#64 pZeroMem, pVec_entryPreSat 1#64 0#64 pZeroMem⟩

/-! ============================================================================
    SECTION 3: Pure Lean 4.35 Mathematical Equivalence of 5×26-Bit Limb Arithmetic
               and Exact RFC 8439 §2.5 Arithmetic Modulo (2^130 - 5)
    ============================================================================ -/

/-- Interpret five 26-bit radix limbs `(a0, a1, a2, a3, a4)` as a natural number. -/
def evalLimbs (a0 a1 a2 a3 a4 : Nat) : Nat :=
  a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52 + a3 * 2 ^ 78 + a4 * 2 ^ 104

/-- Inductive loop bound on the 5×26-bit accumulator limbs after each partial-carry step. -/
def limbsBounded (h0 h1 h2 h3 h4 : Nat) : Prop :=
  h0 < 2 ^ 26 ∧ h1 < 2 ^ 26 + 64 ∧ h2 < 2 ^ 26 ∧ h3 < 2 ^ 26 ∧ h4 < 2 ^ 26

/-- Tight canonical limb bound (`< 2^26` on all 5 limbs) after final carry propagation. -/
def limbsCanon (h0 h1 h2 h3 h4 : Nat) : Prop :=
  h0 < 2 ^ 26 ∧ h1 < 2 ^ 26 ∧ h2 < 2 ^ 26 ∧ h3 < 2 ^ 26 ∧ h4 < 2 ^ 26

private theorem poly1305Prime_eq :
    poly1305Prime = 1361129467683753853853498429727072845819 := rfl

private theorem divMod26 (x : Nat) :
    x = x % 2 ^ 26 + (x / 2 ^ 26) * 2 ^ 26 ∧ x % 2 ^ 26 < 2 ^ 26 :=
  ⟨by rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod x (2 ^ 26)).symm,
   Nat.mod_lt x (by decide)⟩

/-! ### Bitwise / Arithmetic Bridges (Zero `bv_decide`, Pure Lean 4.35) -/

private theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_mul_toNat_of_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem bv64_and_m26_toNat (x : BitVec 64) :
    (x &&& 0x3ffffff#64).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and]
  have hm : (0x3ffffff#64 : BitVec 64).toNat = 2 ^ 26 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr_toNat (x : BitVec 64) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shl_toNat (x : BitVec 64) (n : Nat) :
    (x <<< n).toNat = (x.toNat * 2 ^ n) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem nat_testBit_two_pow_mul_add (k a b i : Nat) (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left a _ hpos]
    have hmod : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
      have hk1 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) :=
        (congrArg (2 ^ ·) (by omega : k - i = (k - i - 1) + 1)).trans Nat.pow_succ'
      rw [hk1, ← Nat.mul_assoc, Nat.mul_right_comm b 2 _, Nat.mul_comm _ 2, Nat.add_mul_mod_self_left]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_one_is_mod, hmod]
  · simp only [hi, ↓reduceIte]
    have hge : k ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right a b (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem nat_or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, nat_testBit_two_pow_mul_add k a b i ha]
  by_cases hi : i < k
  · have hge : ¬(k ≤ i) := by omega
    simp [hi, hge]
  · have hge : k ≤ i := by omega
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, ha0]

private theorem nat_and_two_pow_add (a1 a2 m1 m2 k : Nat)
    (ha1 : a1 < 2 ^ k) (hm1 : m1 < 2 ^ k) :
    ((a1 + a2 * 2 ^ k) &&& (m1 + m2 * 2 ^ k)) = (a1 &&& m1) + (a2 &&& m2) * 2 ^ k := by
  have hand1 : (a1 &&& m1) < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left ha1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,
      nat_testBit_two_pow_mul_add k a1 a2 i ha1,
      nat_testBit_two_pow_mul_add k m1 m2 i hm1,
      nat_testBit_two_pow_mul_add k (a1 &&& m1) (a2 &&& m2) i hand1]
  by_cases hi : i < k <;> simp [hi, Nat.testBit_and]

private theorem bv64_or_shl_toNat {a b : BitVec 64} {k : Nat}
    (ha : a.toNat < 2 ^ k) (hk : k ≤ 64) :
    (a ||| (b <<< k)).toNat = a.toNat + (b.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.toNat_or, bv64_shl_toNat]
  have hmod : (b.toNat * 2 ^ k) % 2 ^ 64 = (b.toNat % 2 ^ (64 - k)) * 2 ^ k := by
    have hpow : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_mod_mul_right]
  rw [hmod]
  have hsh : (b.toNat % 2 ^ (64 - k)) * 2 ^ k = (b.toNat % 2 ^ (64 - k)) <<< k := (Nat.shiftLeft_eq _ _).symm
  rw [hsh]
  exact (nat_or_shiftLeft_eq_add a.toNat (b.toNat % 2 ^ (64 - k)) k ha).trans (by rw [← hsh])

/-! ### Universal 130-Bit Limb Unpacking (Shared by Clamped `r` and Message Blocks) -/

private theorem unpack130_limbs_exact (lo hi top : BitVec 64) (htop : top.toNat < 2) :
    let l0 := lo &&& 0x3ffffff#64
    let l1 := (lo >>> 26) &&& 0x3ffffff#64
    let l2 := ((lo >>> 52) ||| (hi <<< 12)) &&& 0x3ffffff#64
    let l3 := (hi >>> 14) &&& 0x3ffffff#64
    let l4 := (hi >>> 40) ||| (top <<< 24)
    l0.toNat < 2 ^ 26 ∧ l1.toNat < 2 ^ 26 ∧ l2.toNat < 2 ^ 26 ∧
    l3.toNat < 2 ^ 26 ∧ l4.toNat < 2 ^ 25 ∧
    evalLimbs l0.toNat l1.toNat l2.toNat l3.toNat l4.toNat =
      lo.toNat + hi.toNat * 2 ^ 64 + top.toNat * 2 ^ 128 := by
  dsimp only
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.isLt
  have hl0 : (lo &&& 0x3ffffff#64).toNat = lo.toNat % 2 ^ 26 := bv64_and_m26_toNat lo
  have hl1 : ((lo >>> 26) &&& 0x3ffffff#64).toNat = (lo.toNat / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, bv64_shr_toNat]
  have h52lt : (lo >>> 52).toNat < 2 ^ 12 := by rw [bv64_shr_toNat]; omega
  have hl2 : (((lo >>> 52) ||| (hi <<< 12)) &&& 0x3ffffff#64).toNat =
      lo.toNat / 2 ^ 52 + (hi.toNat % 2 ^ 14) * 2 ^ 12 := by
    rw [bv64_and_m26_toNat, bv64_or_shl_toNat h52lt (by decide), bv64_shr_toNat]
    omega
  have hl3 : ((hi >>> 14) &&& 0x3ffffff#64).toNat = (hi.toNat / 2 ^ 14) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, bv64_shr_toNat]
  have h40lt : (hi >>> 40).toNat < 2 ^ 24 := by rw [bv64_shr_toNat]; omega
  have hl4 : ((hi >>> 40) ||| (top <<< 24)).toNat = hi.toNat / 2 ^ 40 + top.toNat * 2 ^ 24 := by
    rw [bv64_or_shl_toNat h40lt (by decide), bv64_shr_toNat]
    have htmod : top.toNat % 2 ^ (64 - 24) = top.toNat := Nat.mod_eq_of_lt (by omega)
    rw [htmod]
  rw [hl0, hl1, hl2, hl3, hl4]
  unfold evalLimbs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem clampR_split_mask (x : Nat) :
    x &&& (0x0ffffffc0fffffff + 0x0ffffffc0ffffffc * 2 ^ 64) = clampR x := by
  have hm : (0x0ffffffc0fffffff + 0x0ffffffc0ffffffc * 2 ^ 64 : Nat) = poly1305ClampMask := by
    unfold poly1305ClampMask; omega
  exact Eq.trans (congrArg (Nat.land x) hm) rfl

/-- **Theorem (`poly1305_r_clamp_limbs_exact`)**:
Exact mathematical equivalence between the 64-bit `r`-clamping & 5×26-bit limb decomposition
in `poly1305_mac.nssa` and RFC 8439 §2.5 `NobleRfc8439Sem.clampR`. -/
theorem poly1305_r_clamp_limbs_exact (rRawLo rRawHi : BitVec 64) :
    let rLo := rRawLo &&& 0x0ffffffc0fffffff#64
    let rHi := rRawHi &&& 0x0ffffffc0ffffffc#64
    let r0  := rLo &&& 0x3ffffff#64
    let r1  := (rLo >>> 26) &&& 0x3ffffff#64
    let r2  := ((rLo >>> 52) ||| (rHi <<< 12)) &&& 0x3ffffff#64
    let r3  := (rHi >>> 14) &&& 0x3ffffff#64
    let r4  := rHi >>> 40
    r0.toNat < 2 ^ 26 ∧ r1.toNat < 2 ^ 26 ∧ r2.toNat < 2 ^ 26 ∧
    r3.toNat < 2 ^ 26 ∧ r4.toNat < 2 ^ 20 ∧
    evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat =
      clampR (rRawLo.toNat + rRawHi.toNat * 2 ^ 64) := by
  dsimp only
  let rLo := rRawLo &&& 0x0ffffffc0fffffff#64
  let rHi := rRawHi &&& 0x0ffffffc0ffffffc#64
  have hm1 : (0x0ffffffc0fffffff#64 : BitVec 64).toNat = 0x0ffffffc0fffffff := rfl
  have hm2 : (0x0ffffffc0ffffffc#64 : BitVec 64).toNat = 0x0ffffffc0ffffffc := rfl
  have hrHi_le : rHi.toNat ≤ 0x0ffffffc0ffffffc := by
    dsimp only [rHi]
    rw [BitVec.toNat_and, hm2]
    exact Nat.and_le_right
  have hr4_lt : (rHi >>> 40).toNat < 2 ^ 20 := by
    rw [bv64_shr_toNat]
    omega
  have hunp := unpack130_limbs_exact rLo rHi 0#64 (by decide)
  dsimp only at hunp
  have hor0 : (rHi >>> 40) ||| (0#64 <<< 24) = rHi >>> 40 := by
    rw [show ((0#64 : BitVec 64) <<< 24) = 0#64 from rfl, BitVec.or_zero]
  rw [hor0] at hunp
  have hclamp : rLo.toNat + rHi.toNat * 2 ^ 64 =
      clampR (rRawLo.toNat + rRawHi.toNat * 2 ^ 64) := by
    have hloAnd : rLo.toNat = rRawLo.toNat &&& 0x0ffffffc0fffffff := by
      dsimp only [rLo]; rw [BitVec.toNat_and, hm1]
    have hhiAnd : rHi.toNat = rRawHi.toNat &&& 0x0ffffffc0ffffffc := by
      dsimp only [rHi]; rw [BitVec.toNat_and, hm2]
    have hsplit := nat_and_two_pow_add rRawLo.toNat rRawHi.toNat
      0x0ffffffc0fffffff 0x0ffffffc0ffffffc 64 rRawLo.isLt (by omega)
    rw [hloAnd, hhiAnd, ← hsplit]
    exact clampR_split_mask (rRawLo.toNat + rRawHi.toNat * 2 ^ 64)
  refine ⟨hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hr4_lt, ?_⟩
  rw [hunp.2.2.2.2.2]
  rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  exact hclamp

/-! ### Exact Schoolbook Multiply + Partial Carry mod (2^130 - 5) -/

private theorem poly1305Prime_add5 : poly1305Prime + 5 = 2 ^ 130 := rfl

private theorem p_wrap_0 (x : Nat) : x * 2 ^ 130 = x * 5 + poly1305Prime * x := by
  rw [← poly1305Prime_add5, Nat.mul_add, Nat.mul_comm x poly1305Prime, Nat.add_comm]

private theorem p_wrap_1 (x : Nat) : x * 2 ^ 156 = x * 5 * 2 ^ 26 + poly1305Prime * (x * 2 ^ 26) := by
  have h : 2 ^ 156 = 2 ^ 130 * 2 ^ 26 := rfl
  rw [h, ← Nat.mul_assoc, p_wrap_0, Nat.add_mul, Nat.mul_assoc poly1305Prime]

private theorem p_wrap_2 (x : Nat) : x * 2 ^ 182 = x * 5 * 2 ^ 52 + poly1305Prime * (x * 2 ^ 52) := by
  have h : 2 ^ 182 = 2 ^ 130 * 2 ^ 52 := rfl
  rw [h, ← Nat.mul_assoc, p_wrap_0, Nat.add_mul, Nat.mul_assoc poly1305Prime]

private theorem p_wrap_3 (x : Nat) : x * 2 ^ 208 = x * 5 * 2 ^ 78 + poly1305Prime * (x * 2 ^ 78) := by
  have h : 2 ^ 208 = 2 ^ 130 * 2 ^ 78 := rfl
  rw [h, ← Nat.mul_assoc, p_wrap_0, Nat.add_mul, Nat.mul_assoc poly1305Prime]

private theorem schoolbook_mul_nat_eq (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    let s1 := r1 * 5; let s2 := r2 * 5; let s3 := r3 * 5; let s4 := r4 * 5
    let d0 := a0 * r0 + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1
    let d1 := a0 * r1 + a1 * r0 + a2 * s4 + a3 * s3 + a4 * s2
    let d2 := a0 * r2 + a1 * r1 + a2 * r0 + a3 * s4 + a4 * s3
    let d3 := a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * s4
    let d4 := a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0
    let q := (a1 * r4 + a2 * r3 + a3 * r2 + a4 * r1)
      + (a2 * r4 + a3 * r3 + a4 * r2) * 2 ^ 26
      + (a3 * r4 + a4 * r3) * 2 ^ 52
      + (a4 * r4) * 2 ^ 78
    evalLimbs a0 a1 a2 a3 a4 * evalLimbs r0 r1 r2 r3 r4 =
      evalLimbs d0 d1 d2 d3 d4 + poly1305Prime * q := by
  dsimp only [evalLimbs]
  have hm : ∀ x y c : Nat, x * (y * c) = (x * y) * c := fun x y c => (Nat.mul_assoc x y c).symm
  have hml : ∀ x y c : Nat, (x * c) * y = (x * y) * c := fun x y c => Nat.mul_right_comm x c y
  have hmp : ∀ x i j : Nat, (x * 2 ^ i) * 2 ^ j = x * 2 ^ (i + j) := fun x i j => by
    rw [Nat.mul_assoc, ← Nat.pow_add]
  simp only [Nat.add_mul, Nat.mul_add, hm, hml, hmp, Nat.reduceAdd]
  simp only [p_wrap_0, p_wrap_1, p_wrap_2, p_wrap_3, hm]
  ac_rfl

private theorem partial_carry_nat_exact (d0 d1_0 d2_0 d3_0 d4_0 : Nat)
    (hd0 : d0 < 2 ^ 58) (hd1 : d1_0 < 2 ^ 58) (hd2 : d2_0 < 2 ^ 58)
    (hd3 : d3_0 < 2 ^ 58) (hd4 : d4_0 < 5 * 2 ^ 53) :
    let c0   := d0 / 2 ^ 26
    let h0_0 := d0 % 2 ^ 26
    let d1   := d1_0 + c0
    let c1   := d1 / 2 ^ 26
    let h1_0 := d1 % 2 ^ 26
    let d2   := d2_0 + c1
    let c2   := d2 / 2 ^ 26
    let h2   := d2 % 2 ^ 26
    let d3   := d3_0 + c2
    let c3   := d3 / 2 ^ 26
    let h3   := d3 % 2 ^ 26
    let d4   := d4_0 + c3
    let c4   := d4 / 2 ^ 26
    let h4   := d4 % 2 ^ 26
    let c4_5 := c4 * 5
    let h0_2 := h0_0 + c4_5
    let c0b  := h0_2 / 2 ^ 26
    let h0   := h0_2 % 2 ^ 26
    let h1   := h1_0 + c0b
    d1 < 2 ^ 64 ∧ d2 < 2 ^ 64 ∧ d3 < 2 ^ 64 ∧ d4 < 2 ^ 64 ∧
    c4_5 < 2 ^ 64 ∧ h0_2 < 2 ^ 64 ∧ h1 < 2 ^ 64 ∧
    limbsBounded h0 h1 h2 h3 h4 ∧
    evalLimbs d0 d1_0 d2_0 d3_0 d4_0 = evalLimbs h0 h1 h2 h3 h4 + poly1305Prime * c4 := by
  dsimp only
  have ⟨e0, m0⟩ := divMod26 d0
  let c0 := d0 / 2 ^ 26; let h0_0 := d0 % 2 ^ 26
  have hc0 : c0 < 2 ^ 32 := by dsimp only [c0]; omega
  let d1 := d1_0 + c0
  have hd1b : d1 < 2 ^ 58 + 2 ^ 32 := by dsimp only [d1]; omega
  have ⟨e1, m1⟩ := divMod26 d1
  let c1 := d1 / 2 ^ 26; let h1_0 := d1 % 2 ^ 26
  have hc1 : c1 < 2 ^ 32 + 2 ^ 6 := by dsimp only [c1]; omega
  let d2 := d2_0 + c1
  have hd2b : d2 < 2 ^ 58 + 2 ^ 32 + 2 ^ 6 := by dsimp only [d2]; omega
  have ⟨e2, m2⟩ := divMod26 d2
  let c2 := d2 / 2 ^ 26; let h2 := d2 % 2 ^ 26
  have hc2 : c2 < 2 ^ 32 + 2 ^ 6 + 1 := by dsimp only [c2]; omega
  let d3 := d3_0 + c2
  have hd3b : d3 < 2 ^ 58 + 2 ^ 32 + 2 ^ 6 + 1 := by dsimp only [d3]; omega
  have ⟨e3, m3⟩ := divMod26 d3
  let c3 := d3 / 2 ^ 26; let h3 := d3 % 2 ^ 26
  have hc3 : c3 < 2 ^ 32 + 2 ^ 6 + 1 := by dsimp only [c3]; omega
  let d4 := d4_0 + c3
  have hd4b : d4 < 5 * 2 ^ 53 + 2 ^ 32 + 2 ^ 6 + 1 := by dsimp only [d4]; omega
  have ⟨e4, m4⟩ := divMod26 d4
  let c4 := d4 / 2 ^ 26; let h4 := d4 % 2 ^ 26
  have hc4 : c4 < 5 * 2 ^ 27 + 2 ^ 6 + 1 := by dsimp only [c4]; omega
  let c4_5 := c4 * 5
  let h0_2 := h0_0 + c4_5
  have ⟨e5, m5⟩ := divMod26 h0_2
  let c0b := h0_2 / 2 ^ 26; let h0 := h0_2 % 2 ^ 26
  have hc0b : c0b < 64 := by dsimp only [c0b, h0_2, c4_5, h0_0]; omega
  let h1 := h1_0 + c0b
  change d1 < 2 ^ 64 ∧ d2 < 2 ^ 64 ∧ d3 < 2 ^ 64 ∧ d4 < 2 ^ 64 ∧
    c4_5 < 2 ^ 64 ∧ h0_2 < 2 ^ 64 ∧ h1 < 2 ^ 64 ∧
    limbsBounded h0 h1 h2 h3 h4 ∧
    evalLimbs d0 d1_0 d2_0 d3_0 d4_0 = evalLimbs h0 h1 h2 h3 h4 + poly1305Prime * c4
  unfold limbsBounded evalLimbs
  rw [poly1305Prime_eq]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have heq : d0 + d1_0 * 2 ^ 26 + d2_0 * 2 ^ 52 + d3_0 * 2 ^ 78 + d4_0 * 2 ^ 104 =
      h0 + h1 * 2 ^ 26 + h2 * 2 ^ 52 + h3 * 2 ^ 78 + h4 * 2 ^ 104 +
      1361129467683753853853498429727072845819 * c4 := by
    have ed1 : d1 = d1_0 + c0 := rfl
    have ed2 : d2 = d2_0 + c1 := rfl
    have ed3 : d3 = d3_0 + c2 := rfl
    have ed4 : d4 = d4_0 + c3 := rfl
    have ec45 : c4_5 = c4 * 5 := rfl
    have eh02 : h0_2 = h0_0 + c4_5 := rfl
    have eh1 : h1 = h1_0 + c0b := rfl
    have e0' : d0 = h0_0 + c0 * 2 ^ 26 := e0
    have e1' : d1 = h1_0 + c1 * 2 ^ 26 := e1
    have e2' : d2 = h2 + c2 * 2 ^ 26 := e2
    have e3' : d3 = h3 + c3 * 2 ^ 26 := e3
    have e4' : d4 = h4 + c4 * 2 ^ 26 := e4
    have e5' : h0_2 = h0 + c0b * 2 ^ 26 := e5
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          ⟨m5, by omega, m2, m3, m4⟩, heq⟩

/-- **Theorem (`poly1305_limb_step_exact`)**:
Complete pure-Lean 4.35 algebraic soundness of one Poly1305 block accumulation step in 64-bit
unsigned 5×26-bit limb arithmetic. -/
theorem poly1305_limb_step_exact
    (h0 h1 h2 h3 h4 b0 b1 b2 b3 b4 r0 r1 r2 r3 r4 : BitVec 64)
    (hh : limbsBounded h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat)
    (hb0 : b0.toNat < 2 ^ 26) (hb1 : b1.toNat < 2 ^ 26) (hb2 : b2.toNat < 2 ^ 26)
    (hb3 : b3.toNat < 2 ^ 26) (hb4 : b4.toNat < 2 ^ 25)
    (hr0 : r0.toNat < 2 ^ 26) (hr1 : r1.toNat < 2 ^ 26) (hr2 : r2.toNat < 2 ^ 26)
    (hr3 : r3.toNat < 2 ^ 26) (hr4 : r4.toNat < 2 ^ 20) :
    let s1 := r1 * 5#64; let s2 := r2 * 5#64; let s3 := r3 * 5#64; let s4 := r4 * 5#64
    let a0 := h0 + b0; let a1 := h1 + b1; let a2 := h2 + b2; let a3 := h3 + b3; let a4 := h4 + b4
    let d0   := ((a0 * r0 + a1 * s4) + (a2 * s3 + a3 * s2)) + a4 * s1
    let d1_0 := ((a0 * r1 + a1 * r0) + (a2 * s4 + a3 * s3)) + a4 * s2
    let d2_0 := ((a0 * r2 + a1 * r1) + (a2 * r0 + a3 * s4)) + a4 * s3
    let d3_0 := ((a0 * r3 + a1 * r2) + (a2 * r1 + a3 * r0)) + a4 * s4
    let d4_0 := ((a0 * r4 + a1 * r3) + (a2 * r2 + a3 * r1)) + a4 * r0
    let c0   := d0 >>> 26; let h0_0 := d0 &&& 0x3ffffff#64
    let d1   := d1_0 + c0; let c1 := d1 >>> 26; let h1_0 := d1 &&& 0x3ffffff#64
    let d2   := d2_0 + c1; let c2 := d2 >>> 26; let h2'  := d2 &&& 0x3ffffff#64
    let d3   := d3_0 + c2; let c3 := d3 >>> 26; let h3'  := d3 &&& 0x3ffffff#64
    let d4   := d4_0 + c3; let c4 := d4 >>> 26; let h4'  := d4 &&& 0x3ffffff#64
    let h0_2 := h0_0 + c4 * 5#64
    let c0b  := h0_2 >>> 26
    let h0'  := h0_2 &&& 0x3ffffff#64
    let h1'  := h1_0 + c0b
    limbsBounded h0'.toNat h1'.toNat h2'.toNat h3'.toNat h4'.toNat ∧
    evalLimbs h0'.toNat h1'.toNat h2'.toNat h3'.toNat h4'.toNat % poly1305Prime =
      ((evalLimbs h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat +
        evalLimbs b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat) *
       evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat) % poly1305Prime := by
  dsimp only
  rcases hh with ⟨hh0, hh1, hh2, hh3, hh4⟩
  have h5 : (5#64 : BitVec 64).toNat = 5 := rfl
  have hs1 : (r1 * 5#64).toNat = r1.toNat * 5 := bv64_mul_toNat_of_lt (by rw [h5]; omega)
  have hs2 : (r2 * 5#64).toNat = r2.toNat * 5 := bv64_mul_toNat_of_lt (by rw [h5]; omega)
  have hs3 : (r3 * 5#64).toNat = r3.toNat * 5 := bv64_mul_toNat_of_lt (by rw [h5]; omega)
  have hs4 : (r4 * 5#64).toNat = r4.toNat * 5 := bv64_mul_toNat_of_lt (by rw [h5]; omega)
  have ha0 : (h0 + b0).toNat = h0.toNat + b0.toNat := bv64_add_toNat_of_lt (by omega)
  have ha1 : (h1 + b1).toNat = h1.toNat + b1.toNat := bv64_add_toNat_of_lt (by omega)
  have ha2 : (h2 + b2).toNat = h2.toNat + b2.toNat := bv64_add_toNat_of_lt (by omega)
  have ha3 : (h3 + b3).toNat = h3.toNat + b3.toNat := bv64_add_toNat_of_lt (by omega)
  have ha4 : (h4 + b4).toNat = h4.toNat + b4.toNat := bv64_add_toNat_of_lt (by omega)
  have hmulLt : ∀ x y : Nat, x < 2 ^ 27 + 64 → y < 5 * 2 ^ 26 → x * y < 5 * 2 ^ 53 + 320 * 2 ^ 26 := by
    intro x y hx hy
    have h1 : x * y ≤ (2 ^ 27 + 63) * (5 * 2 ^ 26 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmulSmall : ∀ x y : Nat, x < 2 ^ 27 + 64 → y < 2 ^ 26 → x * y < 2 ^ 53 + 64 * 2 ^ 26 := by
    intro x y hx hy
    have h1 : x * y ≤ (2 ^ 27 + 63) * (2 ^ 26 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  let A0 := h0.toNat + b0.toNat
  let A1 := h1.toNat + b1.toNat
  let A2 := h2.toNat + b2.toNat
  let A3 := h3.toNat + b3.toNat
  let A4 := h4.toNat + b4.toNat
  have hA0 : A0 < 2 ^ 27 + 64 := by omega
  have hA1 : A1 < 2 ^ 27 + 64 := by omega
  have hA2 : A2 < 2 ^ 27 + 64 := by omega
  have hA3 : A3 < 2 ^ 27 + 64 := by omega
  have hA4 : A4 < 2 ^ 27 + 64 := by omega
  have hR4 : r4.toNat < 2 ^ 26 := by omega
  have hd_dot : ∀ (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : BitVec 64),
      x0.toNat < 2 ^ 27 + 64 → x1.toNat < 2 ^ 27 + 64 → x2.toNat < 2 ^ 27 + 64 →
      x3.toNat < 2 ^ 27 + 64 → x4.toNat < 2 ^ 27 + 64 →
      y0.toNat < 5 * 2 ^ 26 → y1.toNat < 5 * 2 ^ 26 → y2.toNat < 5 * 2 ^ 26 →
      y3.toNat < 5 * 2 ^ 26 → y4.toNat < 5 * 2 ^ 26 →
      (((x0 * y0 + x1 * y1) + (x2 * y2 + x3 * y3)) + x4 * y4).toNat =
        x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
        x3.toNat * y3.toNat + x4.toNat * y4.toNat ∧
      x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
        x3.toNat * y3.toNat + x4.toNat * y4.toNat < 2 ^ 58 := by
    intro x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4
    have m0 := hmulLt x0.toNat y0.toNat hx0 hy0
    have m1 := hmulLt x1.toNat y1.toNat hx1 hy1
    have m2 := hmulLt x2.toNat y2.toNat hx2 hy2
    have m3 := hmulLt x3.toNat y3.toNat hx3 hy3
    have m4 := hmulLt x4.toNat y4.toNat hx4 hy4
    have bm0 := bv64_mul_toNat_of_lt (a := x0) (b := y0) (by omega)
    have bm1 := bv64_mul_toNat_of_lt (a := x1) (b := y1) (by omega)
    have bm2 := bv64_mul_toNat_of_lt (a := x2) (b := y2) (by omega)
    have bm3 := bv64_mul_toNat_of_lt (a := x3) (b := y3) (by omega)
    have bm4 := bv64_mul_toNat_of_lt (a := x4) (b := y4) (by omega)
    have ba01 := bv64_add_toNat_of_lt (a := x0 * y0) (b := x1 * y1) (by omega)
    have ba23 := bv64_add_toNat_of_lt (a := x2 * y2) (b := x3 * y3) (by omega)
    have ba03 := bv64_add_toNat_of_lt (a := x0 * y0 + x1 * y1) (b := x2 * y2 + x3 * y3) (by omega)
    have ba04 := bv64_add_toNat_of_lt (a := (x0 * y0 + x1 * y1) + (x2 * y2 + x3 * y3)) (b := x4 * y4) (by omega)
    exact ⟨by omega, by omega⟩
  have hd0 := hd_dot (h0 + b0) (h1 + b1) (h2 + b2) (h3 + b3) (h4 + b4)
    r0 (r4 * 5#64) (r3 * 5#64) (r2 * 5#64) (r1 * 5#64)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd1 := hd_dot (h0 + b0) (h1 + b1) (h2 + b2) (h3 + b3) (h4 + b4)
    r1 r0 (r4 * 5#64) (r3 * 5#64) (r2 * 5#64)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd2 := hd_dot (h0 + b0) (h1 + b1) (h2 + b2) (h3 + b3) (h4 + b4)
    r2 r1 r0 (r4 * 5#64) (r3 * 5#64)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd3 := hd_dot (h0 + b0) (h1 + b1) (h2 + b2) (h3 + b3) (h4 + b4)
    r3 r2 r1 r0 (r4 * 5#64)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd4 := hd_dot (h0 + b0) (h1 + b1) (h2 + b2) (h3 + b3) (h4 + b4)
    r4 r3 r2 r1 r0
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd4_tight : A0 * r4.toNat + A1 * r3.toNat + A2 * r2.toNat + A3 * r1.toNat + A4 * r0.toNat < 5 * 2 ^ 53 := by
    have m0 : A0 * r4.toNat ≤ (2 ^ 27 - 1) * (2 ^ 20 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have m1 := hmulSmall A1 r3.toNat hA1 hr3
    have m2 := hmulSmall A2 r2.toNat hA2 hr2
    have m3 := hmulSmall A3 r1.toNat hA3 hr1
    have m4 := hmulSmall A4 r0.toNat hA4 hr0
    omega
  simp only [ha0, ha1, ha2, ha3, ha4, hs1, hs2, hs3, hs4] at hd0 hd1 hd2 hd3 hd4
  let D0 := A0 * r0.toNat + A1 * (r4.toNat * 5) + A2 * (r3.toNat * 5) + A3 * (r2.toNat * 5) + A4 * (r1.toNat * 5)
  let D1 := A0 * r1.toNat + A1 * r0.toNat + A2 * (r4.toNat * 5) + A3 * (r3.toNat * 5) + A4 * (r2.toNat * 5)
  let D2 := A0 * r2.toNat + A1 * r1.toNat + A2 * r0.toNat + A3 * (r4.toNat * 5) + A4 * (r3.toNat * 5)
  let D3 := A0 * r3.toNat + A1 * r2.toNat + A2 * r1.toNat + A3 * r0.toNat + A4 * (r4.toNat * 5)
  let D4 := A0 * r4.toNat + A1 * r3.toNat + A2 * r2.toNat + A3 * r1.toNat + A4 * r0.toNat
  have hpc := partial_carry_nat_exact D0 D1 D2 D3 D4 hd0.2 hd1.2 hd2.2 hd3.2 hd4_tight
  dsimp only at hpc
  rcases hpc with ⟨hpc1, hpc2, hpc3, hpc4, hpc45, hpch02, hpch1, hpcBnd, hpcEq⟩
  generalize gd0 : (((h0 + b0) * r0 + (h1 + b1) * (r4 * 5#64)) + ((h2 + b2) * (r3 * 5#64) + (h3 + b3) * (r2 * 5#64))) + (h4 + b4) * (r1 * 5#64) = bvD0 at hd0
  generalize gd1 : (((h0 + b0) * r1 + (h1 + b1) * r0) + ((h2 + b2) * (r4 * 5#64) + (h3 + b3) * (r3 * 5#64))) + (h4 + b4) * (r2 * 5#64) = bvD1 at hd1
  generalize gd2 : (((h0 + b0) * r2 + (h1 + b1) * r1) + ((h2 + b2) * r0 + (h3 + b3) * (r4 * 5#64))) + (h4 + b4) * (r3 * 5#64) = bvD2 at hd2
  generalize gd3 : (((h0 + b0) * r3 + (h1 + b1) * r2) + ((h2 + b2) * r1 + (h3 + b3) * r0)) + (h4 + b4) * (r4 * 5#64) = bvD3 at hd3
  generalize gd4 : (((h0 + b0) * r4 + (h1 + b1) * r3) + ((h2 + b2) * r2 + (h3 + b3) * r1)) + (h4 + b4) * r0 = bvD4 at hd4
  have hbv_h0_0 : (bvD0 &&& 0x3ffffff#64).toNat = D0 % 2 ^ 26 := by rw [bv64_and_m26_toNat, hd0.1]
  have hbv_d1 : (bvD1 + (bvD0 >>> 26)).toNat = D1 + D0 / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [hd1.1, bv64_shr_toNat, hd0.1]; exact hpc1), hd1.1, bv64_shr_toNat, hd0.1]
  have hbv_d2 : (bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)).toNat = D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [hd2.1, bv64_shr_toNat, hbv_d1]; exact hpc2), hd2.1, bv64_shr_toNat, hbv_d1]
  have hbv_d3 : (bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)).toNat =
      D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [hd3.1, bv64_shr_toNat, hbv_d2]; exact hpc3), hd3.1, bv64_shr_toNat, hbv_d2]
  have hbv_d4 : (bvD4 + ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) >>> 26)).toNat =
      D4 + (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [hd4.1, bv64_shr_toNat, hbv_d3]; exact hpc4), hd4.1, bv64_shr_toNat, hbv_d3]
  have hbv_h2' : ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by rw [bv64_and_m26_toNat, hbv_d2]
  have hbv_h3' : ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by rw [bv64_and_m26_toNat, hbv_d3]
  have hbv_h4' : ((bvD4 + ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (D4 + (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by rw [bv64_and_m26_toNat, hbv_d4]
  have hm5 : (((bvD4 + ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64).toNat =
      (D4 + (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5 := by
    rw [bv64_mul_toNat_of_lt (by rw [bv64_shr_toNat, hbv_d4, h5]; exact hpc45), bv64_shr_toNat, hbv_d4, h5]
  have hbv_h0_2 : ((bvD0 &&& 0x3ffffff#64) +
      (((bvD4 + ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)).toNat =
      D0 % 2 ^ 26 + (D4 + (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5 := by
    rw [bv64_add_toNat_of_lt (by rw [hbv_h0_0, hm5]; exact hpch02), hbv_h0_0, hm5]
  have hbv_h0' : (((bvD0 &&& 0x3ffffff#64) +
      (((bvD4 + ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)) &&& 0x3ffffff#64).toNat =
      (D0 % 2 ^ 26 + (D4 + (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hbv_h0_2]
  have hbv_h1' : (((bvD1 + (bvD0 >>> 26)) &&& 0x3ffffff#64) +
      (((bvD0 &&& 0x3ffffff#64) +
        (((bvD4 + ((bvD3 + ((bvD2 + ((bvD1 + (bvD0 >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)) >>> 26)).toNat =
      (D1 + D0 / 2 ^ 26) % 2 ^ 26 +
        (D0 % 2 ^ 26 + (D4 + (D3 + (D2 + (D1 + D0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_and_m26_toNat, hbv_d1, bv64_shr_toNat, hbv_h0_2]; exact hpch1),
        bv64_and_m26_toNat, hbv_d1, bv64_shr_toNat, hbv_h0_2]
  rw [hbv_h0', hbv_h1', hbv_h2', hbv_h3', hbv_h4']
  refine ⟨hpcBnd, ?_⟩
  have hsumAdd : evalLimbs h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat +
      evalLimbs b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat =
      evalLimbs A0 A1 A2 A3 A4 := by
    unfold evalLimbs; omega
  rw [hsumAdd, schoolbook_mul_nat_eq A0 A1 A2 A3 A4 r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat]
  rw [Nat.add_mul_mod_self_left, hpcEq, Nat.add_mul_mod_self_left]

/-! ### Final Carry Propagation + Constant-Time Reduction mod (2^130 - 5) -/

private theorem final_carry_nat_exact (h0 h1 h2 h3 h4 : Nat)
    (hh : limbsBounded h0 h1 h2 h3 h4) :
    let fc1 := h1 / 2 ^ 26; let h1a := h1 % 2 ^ 26
    let h2a := h2 + fc1; let fc2 := h2a / 2 ^ 26; let h2b := h2a % 2 ^ 26
    let h3a := h3 + fc2; let fc3 := h3a / 2 ^ 26; let h3b := h3a % 2 ^ 26
    let h4a := h4 + fc3; let fc4 := h4a / 2 ^ 26; let h4b := h4a % 2 ^ 26
    let h0a := h0 + fc4 * 5; let fc0 := h0a / 2 ^ 26; let h0b := h0a % 2 ^ 26
    let h1b := h1a + fc0
    limbsCanon h0b h1b h2b h3b h4b ∧
    evalLimbs h0 h1 h2 h3 h4 = evalLimbs h0b h1b h2b h3b h4b + poly1305Prime * fc4 := by
  rcases hh with ⟨hh0, hh1, hh2, hh3, hh4⟩
  dsimp only
  have ⟨e1, m1⟩ := divMod26 h1
  let fc1 := h1 / 2 ^ 26; let h1a := h1 % 2 ^ 26
  have hfc1 : fc1 ≤ 1 := by dsimp only [fc1]; omega
  let h2a := h2 + fc1
  have ⟨e2, m2⟩ := divMod26 h2a
  let fc2 := h2a / 2 ^ 26; let h2b := h2a % 2 ^ 26
  have hfc2 : fc2 ≤ fc1 := by dsimp only [fc2, h2a]; omega
  let h3a := h3 + fc2
  have ⟨e3, m3⟩ := divMod26 h3a
  let fc3 := h3a / 2 ^ 26; let h3b := h3a % 2 ^ 26
  have hfc3 : fc3 ≤ fc2 := by dsimp only [fc3, h3a]; omega
  let h4a := h4 + fc3
  have ⟨e4, m4⟩ := divMod26 h4a
  let fc4 := h4a / 2 ^ 26; let h4b := h4a % 2 ^ 26
  have hfc4 : fc4 ≤ fc3 := by dsimp only [fc4, h4a]; omega
  let h0a := h0 + fc4 * 5
  have ⟨e0, m0⟩ := divMod26 h0a
  let fc0 := h0a / 2 ^ 26; let h0b := h0a % 2 ^ 26
  have hfc0 : fc0 ≤ fc4 := by dsimp only [fc0, h0a]; omega
  let h1b := h1a + fc0
  have hh1b : h1b < 2 ^ 26 := by dsimp only [h1b, h1a, fc1] at *; omega
  change limbsCanon h0b h1b h2b h3b h4b ∧
    evalLimbs h0 h1 h2 h3 h4 = evalLimbs h0b h1b h2b h3b h4b + poly1305Prime * fc4
  unfold limbsCanon evalLimbs
  rw [poly1305Prime_eq]
  have heq : h0 + h1 * 2 ^ 26 + h2 * 2 ^ 52 + h3 * 2 ^ 78 + h4 * 2 ^ 104 =
      h0b + h1b * 2 ^ 26 + h2b * 2 ^ 52 + h3b * 2 ^ 78 + h4b * 2 ^ 104 +
      1361129467683753853853498429727072845819 * fc4 := by
    have eh2a : h2a = h2 + fc1 := rfl
    have eh3a : h3a = h3 + fc2 := rfl
    have eh4a : h4a = h4 + fc3 := rfl
    have eh0a : h0a = h0 + fc4 * 5 := rfl
    have eh1b : h1b = h1a + fc0 := rfl
    have e1' : h1 = h1a + fc1 * 2 ^ 26 := e1
    have e2' : h2a = h2b + fc2 * 2 ^ 26 := e2
    have e3' : h3a = h3b + fc3 * 2 ^ 26 := e3
    have e4' : h4a = h4b + fc4 * 2 ^ 26 := e4
    have e0' : h0a = h0b + fc0 * 2 ^ 26 := e0
    omega
  exact ⟨⟨m0, hh1b, m2, m3, m4⟩, heq⟩

private theorem final_g_nat_exact (b0 b1 b2 b3 b4 : Nat)
    (hb : limbsCanon b0 b1 b2 b3 b4) :
    let g0r := b0 + 5; let gc0 := g0r / 2 ^ 26; let g0 := g0r % 2 ^ 26
    let g1r := b1 + gc0; let gc1 := g1r / 2 ^ 26; let g1 := g1r % 2 ^ 26
    let g2r := b2 + gc1; let gc2 := g2r / 2 ^ 26; let g2 := g2r % 2 ^ 26
    let g3r := b3 + gc2; let gc3 := g3r / 2 ^ 26; let g3 := g3r % 2 ^ 26
    let g4r := b4 + gc3; let useG := g4r / 2 ^ 26; let g4 := g4r % 2 ^ 26
    useG ≤ 1 ∧
    limbsCanon g0 g1 g2 g3 g4 ∧
    (useG = 0 → evalLimbs b0 b1 b2 b3 b4 < poly1305Prime) ∧
    (useG = 1 → evalLimbs g0 g1 g2 g3 g4 = evalLimbs b0 b1 b2 b3 b4 % poly1305Prime) := by
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  dsimp only
  let g0r := b0 + 5
  have ⟨e0, m0⟩ := divMod26 g0r
  let gc0 := g0r / 2 ^ 26; let g0 := g0r % 2 ^ 26
  let g1r := b1 + gc0
  have ⟨e1, m1⟩ := divMod26 g1r
  let gc1 := g1r / 2 ^ 26; let g1 := g1r % 2 ^ 26
  let g2r := b2 + gc1
  have ⟨e2, m2⟩ := divMod26 g2r
  let gc2 := g2r / 2 ^ 26; let g2 := g2r % 2 ^ 26
  let g3r := b3 + gc2
  have ⟨e3, m3⟩ := divMod26 g3r
  let gc3 := g3r / 2 ^ 26; let g3 := g3r % 2 ^ 26
  let g4r := b4 + gc3
  have ⟨e4, m4⟩ := divMod26 g4r
  let useG := g4r / 2 ^ 26; let g4 := g4r % 2 ^ 26
  change useG ≤ 1 ∧ limbsCanon g0 g1 g2 g3 g4 ∧
    (useG = 0 → evalLimbs b0 b1 b2 b3 b4 < poly1305Prime) ∧
    (useG = 1 → evalLimbs g0 g1 g2 g3 g4 = evalLimbs b0 b1 b2 b3 b4 % poly1305Prime)
  have hsum : evalLimbs g0 g1 g2 g3 g4 + useG * 2 ^ 130 = evalLimbs b0 b1 b2 b3 b4 + 5 := by
    unfold evalLimbs
    have eg0r : g0r = b0 + 5 := rfl
    have eg1r : g1r = b1 + gc0 := rfl
    have eg2r : g2r = b2 + gc1 := rfl
    have eg3r : g3r = b3 + gc2 := rfl
    have eg4r : g4r = b4 + gc3 := rfl
    have e0' : g0r = g0 + gc0 * 2 ^ 26 := e0
    have e1' : g1r = g1 + gc1 * 2 ^ 26 := e1
    have e2' : g2r = g2 + gc2 * 2 ^ 26 := e2
    have e3' : g3r = g3 + gc3 * 2 ^ 26 := e3
    have e4' : g4r = g4 + useG * 2 ^ 26 := e4
    omega
  have hlt130 : evalLimbs b0 b1 b2 b3 b4 < 2 ^ 130 := by
    unfold evalLimbs; omega
  have hglt130 : evalLimbs g0 g1 g2 g3 g4 < 2 ^ 130 := by
    unfold evalLimbs; omega
  have huse : useG ≤ 1 := by omega
  refine ⟨huse, ⟨m0, m1, m2, m3, m4⟩, ?_, ?_⟩
  · intro hu0
    rw [hu0, Nat.zero_mul, Nat.add_zero] at hsum
    rw [poly1305Prime_eq]; omega
  · intro hu1
    rw [hu1, Nat.one_mul] at hsum
    have hge : poly1305Prime ≤ evalLimbs b0 b1 b2 b3 b4 := by rw [poly1305Prime_eq]; omega
    have hlt2 : evalLimbs b0 b1 b2 b3 b4 < poly1305Prime + poly1305Prime := by rw [poly1305Prime_eq]; omega
    have hdiff : evalLimbs g0 g1 g2 g3 g4 = evalLimbs b0 b1 b2 b3 b4 - poly1305Prime := by
      rw [poly1305Prime_eq]; omega
    rw [hdiff, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ct_select_zero (h g : BitVec 64) :
    ((h &&& ((0#64 - 0#64) ^^^ 0xffffffffffffffff#64)) ||| (g &&& (0#64 - 0#64))) = h := by
  have hm : (0#64 - 0#64 : BitVec 64) = 0#64 := rfl
  have hnm : ((0#64 : BitVec 64) ^^^ 0xffffffffffffffff#64) = BitVec.allOnes 64 := rfl
  rw [hm, hnm, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

private theorem bv64_ct_select_one (h g : BitVec 64) :
    ((h &&& ((0#64 - 1#64) ^^^ 0xffffffffffffffff#64)) ||| (g &&& (0#64 - 1#64))) = g := by
  have hm : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  have hnm : (BitVec.allOnes 64 ^^^ (0xffffffffffffffff#64 : BitVec 64)) = 0#64 := rfl
  rw [hm, hnm, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

/-- **Theorem (`poly1305_final_reduce_exact`)**:
Exact equivalence of final carry propagation + constant-time `g = h + 5 - 2^130` mask select
in `poly1305_mac.nssa` with exact integer reduction `mod (2^130 - 5)`. -/
theorem poly1305_final_reduce_exact (h0 h1 h2 h3 h4 : BitVec 64)
    (hh : limbsBounded h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat) :
    let fc1 := h1 >>> 26; let h1a := h1 &&& 0x3ffffff#64
    let h2a := h2 + fc1; let fc2 := h2a >>> 26; let h2b := h2a &&& 0x3ffffff#64
    let h3a := h3 + fc2; let fc3 := h3a >>> 26; let h3b := h3a &&& 0x3ffffff#64
    let h4a := h4 + fc3; let fc4 := h4a >>> 26; let h4b := h4a &&& 0x3ffffff#64
    let h0a := h0 + fc4 * 5#64; let fc0 := h0a >>> 26; let h0b := h0a &&& 0x3ffffff#64
    let h1b := h1a + fc0
    let g0r := h0b + 5#64; let gc0 := g0r >>> 26; let g0 := g0r &&& 0x3ffffff#64
    let g1r := h1b + gc0;  let gc1 := g1r >>> 26; let g1 := g1r &&& 0x3ffffff#64
    let g2r := h2b + gc1;  let gc2 := g2r >>> 26; let g2 := g2r &&& 0x3ffffff#64
    let g3r := h3b + gc2;  let gc3 := g3r >>> 26; let g3 := g3r &&& 0x3ffffff#64
    let g4r := h4b + gc3;  let useG := g4r >>> 26; let g4 := g4r &&& 0x3ffffff#64
    let mask := 0#64 - useG
    let nmask := mask ^^^ 0xffffffffffffffff#64
    let fh0 := (h0b &&& nmask) ||| (g0 &&& mask)
    let fh1 := (h1b &&& nmask) ||| (g1 &&& mask)
    let fh2 := (h2b &&& nmask) ||| (g2 &&& mask)
    let fh3 := (h3b &&& nmask) ||| (g3 &&& mask)
    let fh4 := (h4b &&& nmask) ||| (g4 &&& mask)
    limbsCanon fh0.toNat fh1.toNat fh2.toNat fh3.toNat fh4.toNat ∧
    evalLimbs fh0.toNat fh1.toNat fh2.toNat fh3.toNat fh4.toNat =
      evalLimbs h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat % poly1305Prime := by
  dsimp only
  have hfc := final_carry_nat_exact h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat hh
  dsimp only at hfc
  rcases hh with ⟨hh0, hh1, hh2, hh3, hh4⟩
  rcases hfc with ⟨⟨hc0, hc1, hc2, hc3, hc4⟩, hfcEq⟩
  have h5 : (5#64 : BitVec 64).toNat = 5 := rfl
  have hh1a : (h1 &&& 0x3ffffff#64).toNat = h1.toNat % 2 ^ 26 := bv64_and_m26_toNat h1
  have hh2a : (h2 + (h1 >>> 26)).toNat = h2.toNat + h1.toNat / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat]; omega), bv64_shr_toNat]
  have hh2b : ((h2 + (h1 >>> 26)) &&& 0x3ffffff#64).toNat = (h2.toNat + h1.toNat / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hh2a]
  have hh3a : (h3 + ((h2 + (h1 >>> 26)) >>> 26)).toNat = h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat, hh2a]; omega), bv64_shr_toNat, hh2a]
  have hh3b : ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hh3a]
  have hh4a : (h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)).toNat =
      h4.toNat + (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat, hh3a]; omega), bv64_shr_toNat, hh3a]
  have hh4b : ((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (h4.toNat + (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hh4a]
  have hfc4_5 : (((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64).toNat =
      (h4.toNat + (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5 := by
    rw [bv64_mul_toNat_of_lt (by rw [bv64_shr_toNat, hh4a, h5]; omega), bv64_shr_toNat, hh4a, h5]
  have hh0a : (h0 + (((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)).toNat =
      h0.toNat + (h4.toNat + (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5 := by
    rw [bv64_add_toNat_of_lt (by rw [hfc4_5]; omega), hfc4_5]
  have hh0b : ((h0 + (((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)) &&& 0x3ffffff#64).toNat =
      (h0.toNat + (h4.toNat + (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hh0a]
  have hh1b : ((h1 &&& 0x3ffffff#64) + ((h0 + (((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)) >>> 26)).toNat =
      h1.toNat % 2 ^ 26 +
      (h0.toNat + (h4.toNat + (h3.toNat + (h2.toNat + h1.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 * 5) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [hh1a, bv64_shr_toNat, hh0a]; omega), hh1a, bv64_shr_toNat, hh0a]
  generalize H0 : (h0 + (((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)) &&& 0x3ffffff#64 = b0 at hh0b
  generalize H1 : (h1 &&& 0x3ffffff#64) + ((h0 + (((h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64)) >>> 26) = b1 at hh1b
  generalize H2 : (h2 + (h1 >>> 26)) &&& 0x3ffffff#64 = b2 at hh2b
  generalize H3 : (h3 + ((h2 + (h1 >>> 26)) >>> 26)) &&& 0x3ffffff#64 = b3 at hh3b
  generalize H4 : (h4 + ((h3 + ((h2 + (h1 >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64 = b4 at hh4b
  have hbc : limbsCanon b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat :=
    ⟨by rw [hh0b]; exact hc0, by rw [hh1b]; exact hc1, by rw [hh2b]; exact hc2,
     by rw [hh3b]; exact hc3, by rw [hh4b]; exact hc4⟩
  have hmodEq : evalLimbs h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat % poly1305Prime =
      evalLimbs b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat % poly1305Prime := by
    rw [hfcEq, Nat.add_mul_mod_self_left, ← hh0b, ← hh1b, ← hh2b, ← hh3b, ← hh4b]
  have hfg := final_g_nat_exact b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat hbc
  dsimp only at hfg
  rcases hfg with ⟨huseLe, hfgCanon, hfg0, hfg1⟩
  rcases hbc with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hg0r : (b0 + 5#64).toNat = b0.toNat + 5 := bv64_add_toNat_of_lt (by rw [h5]; omega)
  have hg0  : ((b0 + 5#64) &&& 0x3ffffff#64).toNat = (b0.toNat + 5) % 2 ^ 26 := by rw [bv64_and_m26_toNat, hg0r]
  have hg1r : (b1 + ((b0 + 5#64) >>> 26)).toNat = b1.toNat + (b0.toNat + 5) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat, hg0r]; omega), bv64_shr_toNat, hg0r]
  have hg1  : ((b1 + ((b0 + 5#64) >>> 26)) &&& 0x3ffffff#64).toNat = (b1.toNat + (b0.toNat + 5) / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hg1r]
  have hg2r : (b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)).toNat =
      b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat, hg1r]; omega), bv64_shr_toNat, hg1r]
  have hg2  : ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hg2r]
  have hg3r : (b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)).toNat =
      b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat, hg2r]; omega), bv64_shr_toNat, hg2r]
  have hg3  : ((b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hg3r]
  have hg4r : (b4 + ((b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)) >>> 26)).toNat =
      b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_add_toNat_of_lt (by rw [bv64_shr_toNat, hg3r]; omega), bv64_shr_toNat, hg3r]
  have hg4  : ((b4 + ((b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64).toNat =
      (b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [bv64_and_m26_toNat, hg4r]
  have huseG : ((b4 + ((b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26).toNat =
      (b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [bv64_shr_toNat, hg4r]
  rcases (by omega :
      (b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 = 0 ∨
      (b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 = 1) with hu0n | hu1n
  · have hu0 : ((b4 + ((b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [huseG]; exact hu0n)
    rw [hu0, bv64_ct_select_zero, bv64_ct_select_zero, bv64_ct_select_zero, bv64_ct_select_zero, bv64_ct_select_zero, hmodEq]
    exact ⟨⟨hb0, hb1, hb2, hb3, hb4⟩, (Nat.mod_eq_of_lt (hfg0 hu0n)).symm⟩
  · have hu1 : ((b4 + ((b3 + ((b2 + ((b1 + ((b0 + 5#64) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) = 1#64 :=
      BitVec.eq_of_toNat_eq (by rw [huseG]; exact hu1n)
    rw [hu1, bv64_ct_select_one, bv64_ct_select_one, bv64_ct_select_one, bv64_ct_select_one, bv64_ct_select_one, hmodEq,
        hg0, hg1, hg2, hg3, hg4]
    exact ⟨hfgCanon, hfg1 hu1n⟩

/-! ### Pack Canonical Limbs into 128-Bit Tag & Add `s` mod `2^128` -/

/-- **Theorem (`poly1305_pack_add_s_exact`)**:
Packing canonical 5×26-bit limbs `(fh0..fh4)` into `(tLo, tHi)` and adding `(sLo, sHi)` with
carry bit `carryLo = (outLo <u tLo)` computes `(evalLimbs fh0..fh4 + s) mod 2^128` identically! -/
theorem poly1305_pack_add_s_exact (fh0 fh1 fh2 fh3 fh4 sLo sHi : BitVec 64)
    (hfh : limbsCanon fh0.toNat fh1.toNat fh2.toNat fh3.toNat fh4.toNat) :
    let tLo     := (fh0 ||| (fh1 <<< 26)) ||| (fh2 <<< 52)
    let tHi     := ((fh2 >>> 12) ||| (fh3 <<< 14)) ||| (fh4 <<< 40)
    let outLo   := tLo + sLo
    let carryLo := if BitVec.ult outLo tLo then 1#64 else 0#64
    let outHi   := (tHi + sHi) + carryLo
    outLo.toNat + outHi.toNat * 2 ^ 64 =
      (evalLimbs fh0.toNat fh1.toNat fh2.toNat fh3.toNat fh4.toNat +
        (sLo.toNat + sHi.toNat * 2 ^ 64)) % 2 ^ 128 := by
  dsimp only
  rcases hfh with ⟨h0, h1, h2, h3, h4⟩
  have htLo1 : (fh0 ||| (fh1 <<< 26)).toNat = fh0.toNat + fh1.toNat * 2 ^ 26 := by
    rw [bv64_or_shl_toNat h0 (by decide), Nat.mod_eq_of_lt (by omega : fh1.toNat < 2 ^ (64 - 26))]
  have htLo : ((fh0 ||| (fh1 <<< 26)) ||| (fh2 <<< 52)).toNat =
      fh0.toNat + fh1.toNat * 2 ^ 26 + (fh2.toNat % 2 ^ 12) * 2 ^ 52 := by
    rw [bv64_or_shl_toNat (by rw [htLo1]; omega : (fh0 ||| (fh1 <<< 26)).toNat < 2 ^ 52) (by decide), htLo1]
  have htHi0 : (fh2 >>> 12).toNat < 2 ^ 14 := by rw [bv64_shr_toNat]; omega
  have htHi1 : ((fh2 >>> 12) ||| (fh3 <<< 14)).toNat = fh2.toNat / 2 ^ 12 + fh3.toNat * 2 ^ 14 := by
    rw [bv64_or_shl_toNat htHi0 (by decide), bv64_shr_toNat,
        Nat.mod_eq_of_lt (by omega : fh3.toNat < 2 ^ (64 - 14))]
  have htHi : (((fh2 >>> 12) ||| (fh3 <<< 14)) ||| (fh4 <<< 40)).toNat =
      fh2.toNat / 2 ^ 12 + fh3.toNat * 2 ^ 14 + (fh4.toNat % 2 ^ 24) * 2 ^ 40 := by
    rw [bv64_or_shl_toNat (by rw [htHi1]; omega : ((fh2 >>> 12) ||| (fh3 <<< 14)).toNat < 2 ^ 40) (by decide), htHi1]
  have hpack : ((fh0 ||| (fh1 <<< 26)) ||| (fh2 <<< 52)).toNat +
      (((fh2 >>> 12) ||| (fh3 <<< 14)) ||| (fh4 <<< 40)).toNat * 2 ^ 64 =
      evalLimbs fh0.toNat fh1.toNat fh2.toNat fh3.toNat fh4.toNat % 2 ^ 128 := by
    rw [htLo, htHi]; unfold evalLimbs; omega
  generalize htL : (fh0 ||| (fh1 <<< 26)) ||| (fh2 <<< 52) = tLo at hpack
  generalize htH : ((fh2 >>> 12) ||| (fh3 <<< 14)) ||| (fh4 <<< 40) = tHi at hpack
  have htLoLt := tLo.isLt
  have htHiLt := tHi.isLt
  have hsLoLt := sLo.isLt
  have hsHiLt := sHi.isLt
  by_cases hcarry : BitVec.ult (tLo + sLo) tLo
  · simp only [hcarry, ↓reduceIte]
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add] at hcarry
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [hcarry, Bool.false_eq_true, ↓reduceIte]
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add] at hcarry
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-! ============================================================================
    SECTION 4: Memory Bridges, Scratch Block Construction, Outer Loop Induction
               & Full `evalStoreWorldProg` Specification
    ============================================================================ -/

/-- Pairwise address disjointness between two contiguous byte spans `[b1..b1+n1)` and `[b2..b2+n2)`. -/
def DisjointSpan (base1 : BitVec 64) (len1 : Nat) (base2 : BitVec 64) (len2 : Nat) : Prop :=
  ∀ i j : Nat, i < len1 → j < len2 → base1 + BitVec.ofNat 64 i ≠ base2 + BitVec.ofNat 64 j

/-- Read `n` consecutive bytes starting at `base + off` as a `List Nat` (each element `< 256`). -/
def readBytesMem (mem : Mem) (base : BitVec 64) (off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (mem (base + BitVec.ofNat 64 off)).toNat :: readBytesMem mem base (off + 1) k

private theorem readBytesMem_length (mem : Mem) (base : BitVec 64) (off n : Nat) :
    (readBytesMem mem base off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp [readBytesMem, ih]

private theorem readBytesMem_of_mem_eq {m1 m2 : Mem} (h : ∀ a, m1 a = m2 a)
    (base : BitVec 64) (off n : Nat) :
    readBytesMem m1 base off n = readBytesMem m2 base off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp [readBytesMem, h, ih]

private theorem readBytesMem_congr {m1 m2 : Mem} {base : BitVec 64} {off n : Nat}
    (h : ∀ j, j < n → m1 (base + BitVec.ofNat 64 (off + j)) = m2 (base + BitVec.ofNat 64 (off + j))) :
    readBytesMem m1 base off n = readBytesMem m2 base off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [readBytesMem]
    have h0 : m1 (base + BitVec.ofNat 64 off) = m2 (base + BitVec.ofNat 64 off) := by
      simpa using h 0 (by omega)
    rw [h0]
    congr 1
    apply ih
    intro j hj
    have h' := h (j + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'

private theorem readBytesMem_append (m : Mem) (base : BitVec 64) (off a b : Nat) :
    readBytesMem m base off (a + b) = readBytesMem m base off a ++ readBytesMem m base (off + a) b := by
  induction a generalizing off with
  | zero => simp [readBytesMem]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]
    simp only [readBytesMem, List.cons_append]
    congr 1
    rw [ih (off + 1), show off + 1 + k = off + (k + 1) by omega]

private theorem readBytesMem_take (m : Mem) (base : BitVec 64) (off a n : Nat) (hle : a ≤ n) :
    (readBytesMem m base off n).take a = readBytesMem m base off a := by
  have hn : n = a + (n - a) := by omega
  rw [hn, readBytesMem_append, List.take_left' (readBytesMem_length m base off a)]

private theorem readBytesMem_drop (m : Mem) (base : BitVec 64) (off a n : Nat) (hle : a ≤ n) :
    (readBytesMem m base off n).drop a = readBytesMem m base (off + a) (n - a) := by
  have hn : n = a + (n - a) := by omega
  have h1 : (readBytesMem m base off n).drop a = (readBytesMem m base off (a + (n - a))).drop a :=
    congrArg (fun k => (readBytesMem m base off k).drop a) hn
  rw [h1, readBytesMem_append, List.drop_left' (readBytesMem_length m base off a)]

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

private theorem writeU64_outside (m : Mem) (a1 a2 : BitVec 64) (v : BitVec 64)
    (h : ∀ j : Nat, j < 8 → a1 ≠ a2 + BitVec.ofNat 64 j) :
    writeU64 m a2 v a1 = m a1 := by
  have h0 : a1 ≠ a2 := by simpa [BitVec.add_zero] using h 0 (by decide)
  have h1 : a1 ≠ a2 + 1#64 := h 1 (by decide)
  have h2 : a1 ≠ a2 + 2#64 := h 2 (by decide)
  have h3 : a1 ≠ a2 + 3#64 := h 3 (by decide)
  have h4 : a1 ≠ a2 + 4#64 := h 4 (by decide)
  have h5 : a1 ≠ a2 + 5#64 := h 5 (by decide)
  have h6 : a1 ≠ a2 + 6#64 := h 6 (by decide)
  have h7 : a1 ≠ a2 + 7#64 := h 7 (by decide)
  unfold writeU64
  rw [writeU8Bv_ne _ _ h7, writeU8Bv_ne _ _ h6, writeU8Bv_ne _ _ h5, writeU8Bv_ne _ _ h4,
      writeU8Bv_ne _ _ h3, writeU8Bv_ne _ _ h2, writeU8Bv_ne _ _ h1, writeU8Bv_ne _ _ h0]

private theorem writeU64_byte_at (m : Mem) (base : BitVec 64) (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (writeU64 m base v (base + BitVec.ofNat 64 j)).toNat = (v.toNat / 2 ^ (8 * j)) % 256 := by
  have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b →
      base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := fun a b ha hb h =>
    bv64_add_ne_of_lt (by omega) (by omega) h
  have hne0 : ∀ b : Nat, 0 < b → b < 8 → base ≠ base + BitVec.ofNat 64 b := fun b h1 h2 => by
    have := hne 0 b (by decide) h2 (by omega); simpa [BitVec.add_zero] using this
  have hex : ∀ s : Nat, (UInt8.ofBitVec (BitVec.extractLsb' s 8 v)).toNat = (v.toNat / 2 ^ s) % 256 := by
    intro s
    have h1 : (UInt8.ofBitVec (BitVec.extractLsb' s 8 v)).toNat = (BitVec.extractLsb' s 8 v).toNat := rfl
    rw [h1]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold writeU64
    simp only [BitVec.add_zero]
    rw [writeU8Bv_ne _ _ (hne0 7 (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne0 6 (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne0 5 (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne0 4 (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne0 3 (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne0 2 (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne0 1 (by decide) (by decide)),
        writeU8Bv_eq, hex 0]
  · unfold writeU64
    rw [writeU8Bv_ne _ _ (hne 1 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 1 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 1 5 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 1 4 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 1 3 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 1 2 (by decide) (by decide) (by decide)),
        writeU8Bv_eq, hex 8]
  · unfold writeU64
    rw [writeU8Bv_ne _ _ (hne 2 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 2 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 2 5 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 2 4 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 2 3 (by decide) (by decide) (by decide)),
        writeU8Bv_eq, hex 16]
  · unfold writeU64
    rw [writeU8Bv_ne _ _ (hne 3 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 3 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 3 5 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 3 4 (by decide) (by decide) (by decide)),
        writeU8Bv_eq, hex 24]
  · unfold writeU64
    rw [writeU8Bv_ne _ _ (hne 4 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 4 6 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 4 5 (by decide) (by decide) (by decide)),
        writeU8Bv_eq, hex 32]
  · unfold writeU64
    rw [writeU8Bv_ne _ _ (hne 5 7 (by decide) (by decide) (by decide)),
        writeU8Bv_ne _ _ (hne 5 6 (by decide) (by decide) (by decide)),
        writeU8Bv_eq, hex 40]
  · unfold writeU64
    rw [writeU8Bv_ne _ _ (hne 6 7 (by decide) (by decide) (by decide)),
        writeU8Bv_eq, hex 48]
  · unfold writeU64
    rw [writeU8Bv_eq, hex 56]

/-! ### Little-Endian Byte-List ↔ `readU64` / `writeU64` / `natToLeBytes` Bridges -/

private theorem leBytesToNat_append (xs ys : List Nat) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 2 ^ (8 * xs.length) := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, Nat.shiftLeft_eq]
    rw [ih]
    have hpow : 2 ^ (8 * (xs.length + 1)) = 2 ^ (8 * xs.length) * 2 ^ 8 := by
      rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
    rw [hpow, Nat.add_mul, Nat.mul_assoc]
    omega

private theorem leBytesToNat_replicate_zero (n : Nat) :
    leBytesToNat (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, leBytesToNat, ih]

private theorem leBytesToNat_append_zeros (xs : List Nat) (n : Nat) :
    leBytesToNat (xs ++ List.replicate n 0) = leBytesToNat xs := by
  rw [leBytesToNat_append, leBytesToNat_replicate_zero, Nat.zero_mul, Nat.add_zero]

private theorem bv64_u8_toNat (u : UInt8) :
    (BitVec.zeroExtend 64 u.toBitVec).toNat = u.toNat := by
  rw [BitVec.toNat_setWidth]
  have hlt : u.toBitVec.toNat < 256 := u.toBitVec.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toBitVec.toNat < 2 ^ 64)]
  rfl

private theorem readU64_toNat_eq_leBytesToNat (m : Mem) (base : BitVec 64) :
    (readU64 m base).toNat = leBytesToNat (readBytesMem m base 0 8) := by
  unfold readU64
  have hu : ∀ (u : UInt8), u.toNat < 256 := fun u => u.toBitVec.isLt
  have hbv : ∀ (u : UInt8), (BitVec.zeroExtend 64 u.toBitVec).toNat < 256 := by
    intro u; rw [bv64_u8_toNat]; exact hu u
  have h01 : (BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 := by
    change (BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< 8)).toNat = _
    rw [bv64_or_shl_toNat (hbv _) (by decide), bv64_u8_toNat, bv64_u8_toNat,
        Nat.mod_eq_of_lt (by have := hu (m (base + 1#64)); omega)]
  have h02 : ((BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< (16#64 : BitVec 64))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 + (m (base + 2#64)).toNat * 2 ^ 16 := by
    change (_ ||| (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< 16)).toNat = _
    rw [bv64_or_shl_toNat (by rw [h01]; have := hu (m base); have := hu (m (base + 1#64)); omega) (by decide),
        h01, bv64_u8_toNat, Nat.mod_eq_of_lt (by have := hu (m (base + 2#64)); omega)]
  have h03 : (((BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< (16#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 3#64)).toBitVec <<< (24#64 : BitVec 64))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 + (m (base + 2#64)).toNat * 2 ^ 16 +
      (m (base + 3#64)).toNat * 2 ^ 24 := by
    change (_ ||| (BitVec.zeroExtend 64 (m (base + 3#64)).toBitVec <<< 24)).toNat = _
    rw [bv64_or_shl_toNat (by rw [h02]; have := hu (m base); have := hu (m (base + 1#64)); have := hu (m (base + 2#64)); omega) (by decide),
        h02, bv64_u8_toNat, Nat.mod_eq_of_lt (by have := hu (m (base + 3#64)); omega)]
  have h04 : (((((BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< (16#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 3#64)).toBitVec <<< (24#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 4#64)).toBitVec <<< (32#64 : BitVec 64)))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 + (m (base + 2#64)).toNat * 2 ^ 16 +
      (m (base + 3#64)).toNat * 2 ^ 24 + (m (base + 4#64)).toNat * 2 ^ 32 := by
    change (_ ||| (BitVec.zeroExtend 64 (m (base + 4#64)).toBitVec <<< 32)).toNat = _
    rw [bv64_or_shl_toNat (by rw [h03]; have := hu (m base); have := hu (m (base + 1#64)); have := hu (m (base + 2#64)); have := hu (m (base + 3#64)); omega) (by decide),
        h03, bv64_u8_toNat, Nat.mod_eq_of_lt (by have := hu (m (base + 4#64)); omega)]
  have h05 : ((((((BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< (16#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 3#64)).toBitVec <<< (24#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 4#64)).toBitVec <<< (32#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 5#64)).toBitVec <<< (40#64 : BitVec 64)))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 + (m (base + 2#64)).toNat * 2 ^ 16 +
      (m (base + 3#64)).toNat * 2 ^ 24 + (m (base + 4#64)).toNat * 2 ^ 32 + (m (base + 5#64)).toNat * 2 ^ 40 := by
    change (_ ||| (BitVec.zeroExtend 64 (m (base + 5#64)).toBitVec <<< 40)).toNat = _
    rw [bv64_or_shl_toNat (by rw [h04]; have := hu (m base); have := hu (m (base + 1#64)); have := hu (m (base + 2#64)); have := hu (m (base + 3#64)); have := hu (m (base + 4#64)); omega) (by decide),
        h04, bv64_u8_toNat, Nat.mod_eq_of_lt (by have := hu (m (base + 5#64)); omega)]
  have h06 : (((((((BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< (16#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 3#64)).toBitVec <<< (24#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 4#64)).toBitVec <<< (32#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 5#64)).toBitVec <<< (40#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 6#64)).toBitVec <<< (48#64 : BitVec 64)))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 + (m (base + 2#64)).toNat * 2 ^ 16 +
      (m (base + 3#64)).toNat * 2 ^ 24 + (m (base + 4#64)).toNat * 2 ^ 32 + (m (base + 5#64)).toNat * 2 ^ 40 +
      (m (base + 6#64)).toNat * 2 ^ 48 := by
    change (_ ||| (BitVec.zeroExtend 64 (m (base + 6#64)).toBitVec <<< 48)).toNat = _
    rw [bv64_or_shl_toNat (by rw [h05]; have := hu (m base); have := hu (m (base + 1#64)); have := hu (m (base + 2#64)); have := hu (m (base + 3#64)); have := hu (m (base + 4#64)); have := hu (m (base + 5#64)); omega) (by decide),
        h05, bv64_u8_toNat, Nat.mod_eq_of_lt (by have := hu (m (base + 6#64)); omega)]
  have h07 : ((((((((BitVec.zeroExtend 64 (m base).toBitVec |||
      (BitVec.zeroExtend 64 (m (base + 1#64)).toBitVec <<< (8#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 2#64)).toBitVec <<< (16#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 3#64)).toBitVec <<< (24#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 4#64)).toBitVec <<< (32#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 5#64)).toBitVec <<< (40#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 6#64)).toBitVec <<< (48#64 : BitVec 64))) |||
      (BitVec.zeroExtend 64 (m (base + 7#64)).toBitVec <<< (56#64 : BitVec 64)))).toNat =
      (m base).toNat + (m (base + 1#64)).toNat * 2 ^ 8 + (m (base + 2#64)).toNat * 2 ^ 16 +
      (m (base + 3#64)).toNat * 2 ^ 24 + (m (base + 4#64)).toNat * 2 ^ 32 + (m (base + 5#64)).toNat * 2 ^ 40 +
      (m (base + 6#64)).toNat * 2 ^ 48 + (m (base + 7#64)).toNat * 2 ^ 56 := by
    change (_ ||| (BitVec.zeroExtend 64 (m (base + 7#64)).toBitVec <<< 56)).toNat = _
    rw [bv64_or_shl_toNat (by rw [h06]; have := hu (m base); have := hu (m (base + 1#64)); have := hu (m (base + 2#64)); have := hu (m (base + 3#64)); have := hu (m (base + 4#64)); have := hu (m (base + 5#64)); have := hu (m (base + 6#64)); omega) (by decide),
        h06, bv64_u8_toNat, Nat.mod_eq_of_lt (by have := hu (m (base + 7#64)); omega)]
  rw [h07]
  simp only [readBytesMem, leBytesToNat, BitVec.add_zero, Nat.shiftLeft_eq, Nat.zero_add, Nat.reduceAdd]
  have hm : ∀ u : UInt8, u.toNat % 256 = u.toNat := fun u => Nat.mod_eq_of_lt u.toBitVec.isLt
  simp only [hm]
  have h1 : BitVec.ofNat 64 1 = 1#64 := rfl
  have h2 : BitVec.ofNat 64 2 = 2#64 := rfl
  have h3 : BitVec.ofNat 64 3 = 3#64 := rfl
  have h4 : BitVec.ofNat 64 4 = 4#64 := rfl
  have h5 : BitVec.ofNat 64 5 = 5#64 := rfl
  have h6 : BitVec.ofNat 64 6 = 6#64 := rfl
  have h7 : BitVec.ofNat 64 7 = 7#64 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem readU64_pair_toNat_eq_leBytesToNat (m : Mem) (base : BitVec 64) :
    (readU64 m base).toNat + (readU64 m (base + 8#64)).toNat * 2 ^ 64 =
      leBytesToNat (readBytesMem m base 0 16) := by
  have hshift : readBytesMem m (base + 8#64) 0 8 = readBytesMem m base 8 8 := by
    have hgen : ∀ k off, readBytesMem m (base + 8#64) off k = readBytesMem m base (8 + off) k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro off
        simp only [readBytesMem]
        rw [show base + 8#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (8 + off) from
              bv64_add_ofNat_assoc base 8 off]
        rw [ih (off + 1), show 8 + (off + 1) = 8 + off + 1 by omega]
    exact hgen 8 0
  rw [show (16 : Nat) = 8 + 8 from rfl, readBytesMem_append, leBytesToNat_append,
      readBytesMem_length, readU64_toNat_eq_leBytesToNat m base,
      readU64_toNat_eq_leBytesToNat m (base + 8#64), hshift]

private theorem natToLeBytes_mod_two_pow (n v : Nat) :
    natToLeBytes n (v % 2 ^ (8 * n)) = natToLeBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [natToLeBytes, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
    have hmod : (v % 2 ^ (8 * (k + 1))) % 256 = v % 256 := by
      rw [hpow, Nat.mul_comm 256, Nat.mod_mul_left_mod]
    have hdiv : (v % 2 ^ (8 * (k + 1))) / 256 = (v / 256) % 2 ^ (8 * k) := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [hmod, hdiv, ih]

private theorem natToLeBytes_add_mul (lo hi : BitVec 64) :
    natToLeBytes 16 (lo.toNat + hi.toNat * 2 ^ 64) =
      natToLeBytes 8 lo.toNat ++ natToLeBytes 8 hi.toNat := by
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hstep : ∀ k (x y : Nat), x < 2 ^ (8 * k) →
      natToLeBytes (k + 8) (x + y * 2 ^ (8 * k)) = natToLeBytes k x ++ natToLeBytes 8 y := by
    intro k
    induction k with
    | zero =>
      intro x y hx
      have hx0 : x = 0 := by omega
      subst hx0
      simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, natToLeBytes, List.nil_append]
    | succ k ih =>
      intro x y hx
      have hsucc : k + 1 + 8 = (k + 8) + 1 := by omega
      rw [hsucc]
      change (x + y * 2 ^ (8 * (k + 1))) % 256 ::
          natToLeBytes (k + 8) ((x + y * 2 ^ (8 * (k + 1))) >>> 8) =
        x % 256 :: (natToLeBytes k (x >>> 8) ++ natToLeBytes 8 y)
      simp only [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
        rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.mul_add, Nat.mul_one]
      have hmod : (x + y * 2 ^ (8 * (k + 1))) % 256 = x % 256 := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      have hdiv : (x + y * 2 ^ (8 * (k + 1))) / 256 = x / 256 + y * 2 ^ (8 * k) := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide)]
      rw [hmod, show (2 ^ 8 : Nat) = 256 from rfl, hdiv, ih (x / 256) y (by rw [hpow] at hx; omega)]
  exact hstep 8 lo.toNat hi.toNat hlo

private theorem readBytesMem_writeU64_eq_natToLeBytes8 (m : Mem) (base lo : BitVec 64) :
    readBytesMem (writeU64 m base lo) base 0 8 = natToLeBytes 8 lo.toNat := by
  simp only [readBytesMem, natToLeBytes, Nat.shiftRight_eq_div_pow, Nat.zero_add, Nat.reduceAdd]
  have h0 := writeU64_byte_at m base lo 0 (by decide)
  have h1 := writeU64_byte_at m base lo 1 (by decide)
  have h2 := writeU64_byte_at m base lo 2 (by decide)
  have h3 := writeU64_byte_at m base lo 3 (by decide)
  have h4 := writeU64_byte_at m base lo 4 (by decide)
  have h5 := writeU64_byte_at m base lo 5 (by decide)
  have h6 := writeU64_byte_at m base lo 6 (by decide)
  have h7 := writeU64_byte_at m base lo 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.div_div_eq_div_mul, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

private theorem readBytesMem_writeU64_pair (m : Mem) (base lo hi : BitVec 64) :
    readBytesMem (writeU64 (writeU64 m base lo) (base + 8#64) hi) base 0 16 =
      natToLeBytes 16 (lo.toNat + hi.toNat * 2 ^ 64) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, readBytesMem_append, natToLeBytes_add_mul]
  congr 1
  · have hpres : readBytesMem (writeU64 (writeU64 m base lo) (base + 8#64) hi) base 0 8 =
        readBytesMem (writeU64 m base lo) base 0 8 := by
      apply readBytesMem_congr
      intro j hj
      apply writeU64_outside
      intro k hk
      rw [bv64_add_ofNat_assoc]
      exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    rw [hpres, readBytesMem_writeU64_eq_natToLeBytes8]
  · have hshift : readBytesMem (writeU64 (writeU64 m base lo) (base + 8#64) hi) base 8 8 =
        readBytesMem (writeU64 (writeU64 m base lo) (base + 8#64) hi) (base + 8#64) 0 8 := by
      have hgen : ∀ k off,
          readBytesMem (writeU64 (writeU64 m base lo) (base + 8#64) hi) base (8 + off) k =
          readBytesMem (writeU64 (writeU64 m base lo) (base + 8#64) hi) (base + 8#64) off k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro off
          simp only [readBytesMem]
          rw [show base + 8#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (8 + off) from
                bv64_add_ofNat_assoc base 8 off]
          rw [← ih (off + 1), show 8 + (off + 1) = 8 + off + 1 by omega]
      exact hgen 8 0
    rw [hshift, readBytesMem_writeU64_eq_natToLeBytes8]

private theorem leBytesToNat_natToLeBytes (n v : Nat) :
    leBytesToNat (natToLeBytes n v) = v % 2 ^ (8 * n) := by
  induction n generalizing v with
  | zero => simp [natToLeBytes, leBytesToNat, Nat.mod_one]
  | succ k ih =>
    simp only [natToLeBytes, leBytesToNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [Nat.mod_mod, ih]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have hdm := Nat.div_add_mod v 256
    have hdm2 := Nat.div_add_mod (v / 256) (2 ^ (8 * k))
    have hlt1 : v % 256 < 256 := Nat.mod_lt v (by decide)
    have hlt2 : (v / 256) % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hlt3 : v % 256 + ((v / 256) % 2 ^ (8 * k)) * 256 < 256 * 2 ^ (8 * k) := by
      have hle : (v / 256) % 2 ^ (8 * k) + 1 ≤ 2 ^ (8 * k) := hlt2
      have := Nat.mul_le_mul_left 256 hle
      omega
    have heq : v = (v % 256 + ((v / 256) % 2 ^ (8 * k)) * 256) +
        (256 * 2 ^ (8 * k)) * ((v / 256) / 2 ^ (8 * k)) := by
      have h1 : 256 * (v / 256) = 256 * ((v / 256) % 2 ^ (8 * k)) +
          256 * (2 ^ (8 * k) * ((v / 256) / 2 ^ (8 * k))) := by
        rw [← Nat.mul_add, Nat.add_comm, hdm2]
      rw [← Nat.mul_assoc] at h1
      omega
    have hrhs : v % (256 * 2 ^ (8 * k)) = v % 256 + ((v / 256) % 2 ^ (8 * k)) * 256 := by
      calc v % (256 * 2 ^ (8 * k))
          = ((v % 256 + ((v / 256) % 2 ^ (8 * k)) * 256) +
              (256 * 2 ^ (8 * k)) * ((v / 256) / 2 ^ (8 * k))) % (256 * 2 ^ (8 * k)) :=
            congrArg (· % (256 * 2 ^ (8 * k))) heq
        _ = (v % 256 + ((v / 256) % 2 ^ (8 * k)) * 256) % (256 * 2 ^ (8 * k)) :=
            Nat.add_mul_mod_self_left _ _ _
        _ = v % 256 + ((v / 256) % 2 ^ (8 * k)) * 256 := Nat.mod_eq_of_lt hlt3
    rw [hrhs]

private theorem readBytesMem_eq_natToLeBytes16_iff (m : Mem) (base lo hi : BitVec 64) :
    readBytesMem m base 0 16 = natToLeBytes 16 (lo.toNat + hi.toNat * 2 ^ 64) ↔
      readU64 m base = lo ∧ readU64 m (base + 8#64) = hi := by
  constructor
  · intro heq
    have hle := congrArg leBytesToNat heq
    rw [← readU64_pair_toNat_eq_leBytesToNat, leBytesToNat_natToLeBytes] at hle
    have hlt : lo.toNat + hi.toNat * 2 ^ 64 < 2 ^ (8 * 16) := by
      have := lo.isLt; have := hi.isLt; omega
    rw [Nat.mod_eq_of_lt hlt] at hle
    have hl := (readU64 m base).isLt
    have hh := (readU64 m (base + 8#64)).isLt
    have hloLt := lo.isLt; have hhiLt := hi.isLt
    exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
  · rintro ⟨h1, h2⟩
    have hle : leBytesToNat (readBytesMem m base 0 16) = lo.toNat + hi.toNat * 2 ^ 64 := by
      rw [← readU64_pair_toNat_eq_leBytesToNat, h1, h2]
    have hnat : ∀ n (xs : List Nat), xs.length = n → (∀ b ∈ xs, b < 256) →
        natToLeBytes n (leBytesToNat xs) = xs := by
      intro n
      induction n with
      | zero => intro xs hlen _; cases xs <;> simp_all [natToLeBytes]
      | succ k ih =>
        intro xs hlen hlt
        cases xs with
        | nil => simp at hlen
        | cons x xs =>
          have hx : x < 256 := hlt x (by simp)
          have hxs : ∀ b ∈ xs, b < 256 := fun b hb => hlt b (by simp [hb])
          simp only [leBytesToNat, natToLeBytes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt hx]
          have hm : (x + leBytesToNat xs * 256) % 256 = x := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
          have hd : (x + leBytesToNat xs * 256) / 256 = leBytesToNat xs := by
            rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]
          rw [hm, hd, ih xs (by simpa using hlen) hxs]
    have hbytes : ∀ n off, ∀ b ∈ readBytesMem m base off n, b < 256 := by
      intro n
      induction n with
      | zero => intro _ _ hb; cases hb
      | succ k ih =>
        intro off b hb
        simp only [readBytesMem, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact (m _).toBitVec.isLt
        · exact ih (off + 1) b hb'
    rw [← hle, hnat 16 (readBytesMem m base 0 16) (readBytesMem_length m base 0 16) (hbytes 16 0)]

private theorem bv64_or_xor_eq_zero_iff (a b c d : BitVec 64) :
    ((a ^^^ b) ||| (c ^^^ d)) = 0#64 ↔ a = b ∧ c = d := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at h' ⊢
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
      cases hc : c.getLsbD i <;> cases hd : d.getLsbD i <;> simp [hc, hd] at h' ⊢
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp

/-! ### Clamped Key Limb Invariant & `pInitR` Spec -/

private structure PRInv (r0 r1 r2 r3 r4 : BitVec 64) (e : SlotEnv) : Prop where
  s39 : e 39 = r0
  s41 : e 41 = r1
  s45 : e 45 = r2
  s47 : e 47 = r3
  s48 : e 48 = r4
  s49 : e 49 = r1 * 5#64
  s50 : e 50 = r2 * 5#64
  s51 : e 51 = r3 * 5#64
  s52 : e 52 = r4 * 5#64

private theorem pRInv_preserved {r0 r1 r2 r3 r4 : BitVec 64} {e : SlotEnv} {w : World}
    (stmt : StoreWorldStmt) (hgt : swWritesAllGt 52 stmt = true)
    (hinv : PRInv r0 r1 r2 r3 r4 e) :
    PRInv r0 r1 r2 r3 r4 (evalStoreWorldStmt [] stmt e w).1 :=
  { s39 := (evalSW_preserves_le 52 stmt hgt 39 (by decide) e w).trans hinv.s39
    s41 := (evalSW_preserves_le 52 stmt hgt 41 (by decide) e w).trans hinv.s41
    s45 := (evalSW_preserves_le 52 stmt hgt 45 (by decide) e w).trans hinv.s45
    s47 := (evalSW_preserves_le 52 stmt hgt 47 (by decide) e w).trans hinv.s47
    s48 := (evalSW_preserves_le 52 stmt hgt 48 (by decide) e w).trans hinv.s48
    s49 := (evalSW_preserves_le 52 stmt hgt 49 (by decide) e w).trans hinv.s49
    s50 := (evalSW_preserves_le 52 stmt hgt 50 (by decide) e w).trans hinv.s50
    s51 := (evalSW_preserves_le 52 stmt hgt 51 (by decide) e w).trans hinv.s51
    s52 := (evalSW_preserves_le 52 stmt hgt 52 (by decide) e w).trans hinv.s52 }

private theorem pRInv_update_gt {r0 r1 r2 r3 r4 : BitVec 64} {e : SlotEnv}
    {s : Nat} (hs : 52 < s) {v : BitVec 64} (hinv : PRInv r0 r1 r2 r3 r4 e) :
    PRInv r0 r1 r2 r3 r4 (updateSlot e s v) :=
  { s39 := (updateSlot_ne (by omega)).trans hinv.s39
    s41 := (updateSlot_ne (by omega)).trans hinv.s41
    s45 := (updateSlot_ne (by omega)).trans hinv.s45
    s47 := (updateSlot_ne (by omega)).trans hinv.s47
    s48 := (updateSlot_ne (by omega)).trans hinv.s48
    s49 := (updateSlot_ne (by omega)).trans hinv.s49
    s50 := (updateSlot_ne (by omega)).trans hinv.s50
    s51 := (updateSlot_ne (by omega)).trans hinv.s51
    s52 := (updateSlot_ne (by omega)).trans hinv.s52 }

private theorem evalSW_preserves_h_le {e : SlotEnv} {w : World}
    (stmt : StoreWorldStmt) (hgt : swWritesAllGt 57 stmt = true) :
    (evalStoreWorldStmt [] stmt e w).1 53 = e 53 ∧
    (evalStoreWorldStmt [] stmt e w).1 54 = e 54 ∧
    (evalStoreWorldStmt [] stmt e w).1 55 = e 55 ∧
    (evalStoreWorldStmt [] stmt e w).1 56 = e 56 ∧
    (evalStoreWorldStmt [] stmt e w).1 57 = e 57 :=
  ⟨evalSW_preserves_le 57 stmt hgt 53 (by decide) e w,
   evalSW_preserves_le 57 stmt hgt 54 (by decide) e w,
   evalSW_preserves_le 57 stmt hgt 55 (by decide) e w,
   evalSW_preserves_le 57 stmt hgt 56 (by decide) e w,
   evalSW_preserves_le 57 stmt hgt 57 (by decide) e w⟩

private theorem pInitRClampArith_eval (e : SlotEnv) (w : World)
    (h10 : e 10 = 12#64) (h11 : e 11 = 14#64) (h15 : e 15 = 26#64)
    (h18 : e 18 = 40#64) (h20 : e 20 = 52#64) (h23 : e 23 = 0x3ffffff#64)
    (h25 : e 25 = 0x0ffffffc0fffffff#64) (h26 : e 26 = 0x0ffffffc0ffffffc#64) :
    let rLo := e 35 &&& 0x0ffffffc0fffffff#64
    let rHi := e 36 &&& 0x0ffffffc0ffffffc#64
    let res := (evalStoreWorldStmt [] pInitRClampArith e w).1
    res 39 = (rLo &&& 0x3ffffff#64) ∧
    res 41 = ((rLo >>> 26) &&& 0x3ffffff#64) ∧
    res 45 = (((rLo >>> 52) ||| (rHi <<< 12)) &&& 0x3ffffff#64) ∧
    res 47 = ((rHi >>> 14) &&& 0x3ffffff#64) ∧
    res 48 = (rHi >>> 40) := by
  dsimp only
  unfold pInitRClampArith
  rw [evalSW_pair_eq]
  have hp1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 37 35 25) (.pair (.binOp .band 38 36 26) (.binOp .band 39 37 23)))
               (.pair (.binOp .shr 40 37 15) (.pair (.binOp .band 41 40 23) (.binOp .shr 42 37 20)))) e w).1
      e1 38 = (e 36 &&& 0x0ffffffc0ffffffc#64) ∧
      e1 39 = ((e 35 &&& 0x0ffffffc0fffffff#64) &&& 0x3ffffff#64) ∧
      e1 41 = (((e 35 &&& 0x0ffffffc0fffffff#64) >>> 26) &&& 0x3ffffff#64) ∧
      e1 42 = ((e 35 &&& 0x0ffffffc0fffffff#64) >>> 52) ∧
      e1 10 = 12#64 ∧ e1 11 = 14#64 ∧ e1 18 = 40#64 ∧ e1 23 = 0x3ffffff#64 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h10, h11, h15, h18, h20, h23, h25, h26]
    exact ⟨trivial, trivial, rfl, rfl, trivial, trivial, trivial, trivial⟩
  generalize g1 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 37 35 25) (.pair (.binOp .band 38 36 26) (.binOp .band 39 37 23)))
           (.pair (.binOp .shr 40 37 15) (.pair (.binOp .band 41 40 23) (.binOp .shr 42 37 20)))) e w = p1 at hp1
  rcases p1 with ⟨e1, w1⟩; dsimp only at hp1 ⊢
  rcases hp1 with ⟨h38, h39, h41, h42, h10', h11', h18', h23'⟩
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    h38, h39, h41, h42, h10', h11', h18', h23']
  exact ⟨trivial, trivial, rfl, rfl, rfl⟩

private theorem pInitRScaleZero_eval (e : SlotEnv) (w : World)
    (h3 : e 3 = len) (h7 : e 7 = 4#64) (h8 : e 8 = 5#64) (h12 : e 12 = 15#64) :
    let res := (evalStoreWorldStmt [] pInitRScaleZero e w).1
    PRInv (e 39) (e 41) (e 45) (e 47) (e 48) res ∧
    res 53 = 0#64 ∧ res 54 = 0#64 ∧ res 55 = 0#64 ∧
    res 56 = 0#64 ∧ res 57 = 0#64 ∧
    res 59 = ((len + 15#64) >>> 4) := by
  dsimp only
  unfold pInitRScaleZero
  rw [evalSW_pair_eq]
  have hp1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .mul 49 41 8) (.binOp .mul 50 45 8))
               (.pair (.binOp .mul 51 47 8) (.pair (.binOp .mul 52 48 8) (.setConst 53 0#64)))) e w).1
      e1 39 = e 39 ∧ e1 41 = e 41 ∧ e1 45 = e 45 ∧ e1 47 = e 47 ∧ e1 48 = e 48 ∧
      e1 49 = e 41 * 5#64 ∧ e1 50 = e 45 * 5#64 ∧ e1 51 = e 47 * 5#64 ∧ e1 52 = e 48 * 5#64 ∧
      e1 53 = 0#64 ∧ e1 3 = len ∧ e1 7 = 4#64 ∧ e1 12 = 15#64 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h3, h7, h8, h12, and_self]
  generalize g1 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .mul 49 41 8) (.binOp .mul 50 45 8))
           (.pair (.binOp .mul 51 47 8) (.pair (.binOp .mul 52 48 8) (.setConst 53 0#64)))) e w = p1 at hp1
  rcases p1 with ⟨e1, w1⟩; dsimp only at hp1 ⊢
  rcases hp1 with ⟨h39, h41, h45, h47, h48, h49, h50, h51, h52, h53, h3', h7', h12'⟩
  have hp2 :
      let e2 := (evalStoreWorldStmt []
        (.pair (.pair (.setConst 54 0#64) (.pair (.setConst 55 0#64) (.setConst 56 0#64)))
               (.pair (.setConst 57 0#64) (.pair (.binOp .add 58 3 12) (.binOp .shr 59 58 7)))) e1 w1).1
      e2 39 = e 39 ∧ e2 41 = e 41 ∧ e2 45 = e 45 ∧ e2 47 = e 47 ∧ e2 48 = e 48 ∧
      e2 49 = e 41 * 5#64 ∧ e2 50 = e 45 * 5#64 ∧ e2 51 = e 47 * 5#64 ∧ e2 52 = e 48 * 5#64 ∧
      e2 53 = 0#64 ∧ e2 54 = 0#64 ∧ e2 55 = 0#64 ∧ e2 56 = 0#64 ∧ e2 57 = 0#64 ∧
      e2 59 = ((len + 15#64) >>> 4) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h39, h41, h45, h47, h48, h49, h50, h51, h52, h53, h3', h7', h12']
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
           trivial, trivial, trivial, trivial, trivial, rfl⟩
  rcases hp2 with ⟨q39, q41, q45, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q59⟩
  exact ⟨⟨q39, q41, q45, q47, q48, q49, q50, q51, q52⟩, q53, q54, q55, q56, q57, q59⟩

private theorem pInitR_spec {ctx io op len : BitVec 64} {e : SlotEnv} {m : Mem}
    (hinv : PBaseInv ctx io op len e) (hlen : len.toNat ≤ 1024) :
    let res := evalStoreWorldStmt [] pInitR e { mem := m }
    let rRawLo := readU64 m ctx
    let rRawHi := readU64 m (ctx + 8#64)
    let rLo := rRawLo &&& 0x0ffffffc0fffffff#64
    let rHi := rRawHi &&& 0x0ffffffc0ffffffc#64
    let r0  := rLo &&& 0x3ffffff#64
    let r1  := (rLo >>> 26) &&& 0x3ffffff#64
    let r2  := ((rLo >>> 52) ||| (rHi <<< 12)) &&& 0x3ffffff#64
    let r3  := (rHi >>> 14) &&& 0x3ffffff#64
    let r4  := rHi >>> 40
    PBaseInv ctx io op len res.1 ∧
    PRInv r0 r1 r2 r3 r4 res.1 ∧
    res.1 53 = 0#64 ∧ res.1 54 = 0#64 ∧ res.1 55 = 0#64 ∧
    res.1 56 = 0#64 ∧ res.1 57 = 0#64 ∧
    (res.1 59).toNat = (len.toNat + 15) / 16 ∧
    res.2 = { mem := m } := by
  have hb := pBaseInv_preserved pInitR (by decide) (w := { mem := m }) hinv
  have hp1 : evalStoreWorldStmt [] pInitRLoad e { mem := m } =
      (updateSlot (updateSlot e 35 (readU64 m ctx)) 36 (readU64 m (ctx + 8#64)), { mem := m }) := by
    simp only [pInitRLoad, evalStoreWorldStmt, readLoadWidth, hinv.s0, hinv.s4, hinv.s9,
      BitVec.add_zero, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  have hinv1 : PBaseInv ctx io op len (evalStoreWorldStmt [] pInitRLoad e { mem := m }).1 :=
    pBaseInv_preserved pInitRLoad (by decide) hinv
  have h35 : (evalStoreWorldStmt [] pInitRLoad e { mem := m }).1 35 = readU64 m ctx := by rw [hp1]; rfl
  have h36 : (evalStoreWorldStmt [] pInitRLoad e { mem := m }).1 36 = readU64 m (ctx + 8#64) := by rw [hp1]; rfl
  have hsplit : evalStoreWorldStmt [] pInitR e { mem := m } =
      let p1 := evalStoreWorldStmt [] pInitRLoad e { mem := m }
      let p2 := evalStoreWorldStmt [] pInitRClampArith p1.1 p1.2
      evalStoreWorldStmt [] pInitRScaleZero p2.1 p2.2 := rfl
  dsimp only
  refine ⟨hb, ?_⟩
  rw [hsplit]; dsimp only
  generalize g1 : evalStoreWorldStmt [] pInitRLoad e { mem := m } = p1 at hinv1 h35 h36
  rcases p1 with ⟨e1, w1⟩; dsimp only at hinv1 h35 h36 ⊢
  have hc := pInitRClampArith_eval e1 w1 hinv1.s10 hinv1.s11 hinv1.s15 hinv1.s18 hinv1.s20 hinv1.s23 hinv1.s25 hinv1.s26
  dsimp only at hc; rw [h35, h36] at hc
  have hinv2 := pBaseInv_preserved pInitRClampArith (by decide) (w := w1) hinv1
  generalize g2 : evalStoreWorldStmt [] pInitRClampArith e1 w1 = p2 at hc hinv2
  rcases p2 with ⟨e2, w2⟩; dsimp only at hc hinv2 ⊢
  rcases hc with ⟨hr0, hr1, hr2, hr3, hr4⟩
  have hs := pInitRScaleZero_eval e2 w2 hinv2.s3 hinv2.s7 hinv2.s8 hinv2.s12
  dsimp only at hs
  rw [hr0, hr1, hr2, hr3, hr4] at hs
  rcases hs with ⟨hR, h53, h54, h55, h56, h57, h59⟩
  have h59Nat : ((evalStoreWorldStmt [] pInitRScaleZero e2 w2).1 59).toNat = (len.toNat + 15) / 16 := by
    rw [h59]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : len.toNat + 15 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  have hmem1 : w1 = { mem := m } :=
    (congrArg Prod.snd g1).symm.trans (evalSW_preserves_mem pInitRLoad (by decide) e { mem := m })
  have hmem2 : w2 = { mem := m } :=
    ((congrArg Prod.snd g2).symm.trans (evalSW_preserves_mem pInitRClampArith (by decide) e1 w1)).trans hmem1
  have hmem' : (evalStoreWorldStmt [] pInitRScaleZero e2 w2).2 = { mem := m } :=
    (evalSW_preserves_mem pInitRScaleZero (by decide) e2 w2).trans hmem2
  exact ⟨hR, h53, h54, h55, h56, h57, h59Nat, hmem'⟩

/-! ### Scratch Block Preparation (`pBlkZero`, `pBlkLen`, `pBlkCopyLoop`, `pBlkHiBit`) -/

/-- Memory predicate: `m1` and `m2` agree everywhere outside `ctx[48..72)`. -/
private def MemEqOutsideScratch (ctx : BitVec 64) (m1 m2 : Mem) : Prop :=
  ∀ a : BitVec 64, (∀ j : Nat, j < 24 → a ≠ ctx + BitVec.ofNat 64 (48 + j)) → m1 a = m2 a

private theorem memEqOutsideScratch_refl (ctx : BitVec 64) (m : Mem) :
    MemEqOutsideScratch ctx m m := fun _ _ => rfl

private theorem memEqOutsideScratch_trans {ctx : BitVec 64} {m1 m2 m3 : Mem}
    (h12 : MemEqOutsideScratch ctx m1 m2) (h23 : MemEqOutsideScratch ctx m2 m3) :
    MemEqOutsideScratch ctx m1 m3 := fun a ha => (h12 a ha).trans (h23 a ha)

private theorem memEqOutsideScratch_preserves_ctx48 {ctx : BitVec 64} {m1 m2 : Mem}
    (h : MemEqOutsideScratch ctx m1 m2) (j : Nat) (hj : j < 48) :
    m1 (ctx + BitVec.ofNat 64 j) = m2 (ctx + BitVec.ofNat 64 j) :=
  h _ (fun k hk => bv64_add_ne_of_lt (by omega) (by omega) (by omega))

private theorem memEqOutsideScratch_preserves_io {ctx io : BitVec 64} {m1 m2 : Mem}
    (hdisj : DisjointSpan ctx 128 io 1024)
    (h : MemEqOutsideScratch ctx m1 m2) (j : Nat) (hj : j < 1024) :
    m1 (io + BitVec.ofNat 64 j) = m2 (io + BitVec.ofNat 64 j) :=
  h _ (fun k hk => (hdisj (48 + k) j (by omega) hj).symm)

private theorem pBlkZero_spec {ctx io op len : BitVec 64} {e : SlotEnv} {m : Mem}
    (hinv : PBaseInv ctx io op len e) :
    let res := evalStoreWorldStmt [] pBlkZero e { mem := m }
    res.1 = e ∧
    MemEqOutsideScratch ctx res.2.mem m ∧
    (∀ j : Nat, j < 24 → res.2.mem (ctx + BitVec.ofNat 64 (48 + j)) = 0) := by
  dsimp only
  have hmemDef : (evalStoreWorldStmt [] pBlkZero e { mem := m }).2.mem =
      writeU64 (writeU64 (writeU64 m (ctx + 48#64) 0#64) ((ctx + 48#64) + 8#64) 0#64)
        ((ctx + 48#64) + 16#64) 0#64 := by
    simp only [pBlkZero, evalStoreWorldStmt, writeStoreWidth, hinv.s28, hinv.s4, hinv.s9, hinv.s13, BitVec.add_zero]
  have heDef : (evalStoreWorldStmt [] pBlkZero e { mem := m }).1 = e := by
    simp only [pBlkZero, evalStoreWorldStmt]
  refine ⟨heDef, ?_, ?_⟩
  · intro a ha
    rw [hmemDef]
    rw [writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact ha (16 + k) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact ha (8 + k) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc]; exact ha k (by omega))]
  · intro j hj
    rw [hmemDef]
    have h0b : ∀ (m' : Mem) (base : BitVec 64) (k : Nat), k < 8 →
        writeU64 m' base 0#64 (base + BitVec.ofNat 64 k) = 0 := by
      intro m' base k hk
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      have hb := writeU64_byte_at m' base 0#64 k hk
      change (writeU64 m' base 0#64 (base + BitVec.ofNat 64 k)).toNat = 0
      rw [hb]; simp
    by_cases h1 : j < 8
    · rw [writeU64_outside _ _ _ _ (fun k hk => by
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
          writeU64_outside _ _ _ _ (fun k hk => by
            rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
      rw [← bv64_add_ofNat_assoc ctx 48 j]
      exact h0b m (ctx + 48#64) j h1
    · by_cases h2 : j < 16
      · rw [writeU64_outside _ _ _ _ (fun k hk => by
              rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
        have haddr : ctx + BitVec.ofNat 64 (48 + j) = (ctx + 48#64 + 8#64) + BitVec.ofNat 64 (j - 8) := by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; congr 2; omega
        rw [haddr]
        exact h0b _ (ctx + 48#64 + 8#64) (j - 8) (by omega)
      · have haddr : ctx + BitVec.ofNat 64 (48 + j) = (ctx + 48#64 + 16#64) + BitVec.ofNat 64 (j - 16) := by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; congr 2; omega
        rw [haddr]
        exact h0b _ (ctx + 48#64 + 16#64) (j - 16) (by omega)

private theorem pBlkLen_spec {ctx io op len : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : PBaseInv ctx io op len e)
    (hlen : len.toNat ≤ 1024) (bi : Nat) (hbi : e 60 = BitVec.ofNat 64 bi)
    (hbiLt : 16 * bi < len.toNat) :
    let res := evalStoreWorldStmt [] pBlkLen e w
    let blen := min 16 (len.toNat - 16 * bi)
    PBaseInv ctx io op len res.1 ∧
    res.1 61 = BitVec.ofNat 64 (16 * bi) ∧
    res.1 63 = BitVec.ofNat 64 blen ∧
    res.2 = w := by
  have hb := pBaseInv_preserved pBlkLen (by decide) (w := w) hinv
  have hmem := evalSW_preserves_mem pBlkLen (by decide) e w
  dsimp only
  have hshl : (BitVec.ofNat 64 bi <<< ((4#64 : BitVec 64).toNat % 64)) = BitVec.ofNat 64 (16 * bi) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h4 : 4 % 2 ^ 64 % 64 = 4 := by decide
    rw [h4, Nat.mod_eq_of_lt (by omega : bi < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * bi < 2 ^ 64)]
    have hmul : bi * 2 ^ 4 = 16 * bi := by omega
    rw [hmul, Nat.mod_eq_of_lt (by omega : 16 * bi < 2 ^ 64)]
  have hsub : len - BitVec.ofNat 64 (16 * bi) = BitVec.ofNat 64 (len.toNat - 16 * bi) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * bi < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : len.toNat - 16 * bi < 2 ^ 64)]
    omega
  refine ⟨hb, ?_, ?_, hmem⟩
  · simp only [pBlkLen, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s7, hbi]
    by_cases hc : (if BitVec.ult (e 3 - (BitVec.ofNat 64 bi <<< ((4#64 : BitVec 64).toNat % 64))) (e 13) then 1#64 else 0#64) != 0#64
    · simp only [hc, ↓reduceIte, updateSlot, Nat.reduceBEq, Bool.false_eq_true]
      exact hshl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hshl
  · simp only [pBlkLen, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s3, hinv.s7, hinv.s13, hbi, hshl, hsub]
    by_cases hlt : len.toNat - 16 * bi < 16
    · have hult : BitVec.ult (BitVec.ofNat 64 (len.toNat - 16 * bi)) 16#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
          Nat.mod_eq_of_lt (by omega : len.toNat - 16 * bi < 2 ^ 64)]
        exact hlt
      simp only [hult, ↓reduceIte, show (1#64 != 0#64) = true from rfl, updateSlot, beq_self_eq_true]
      congr 1; omega
    · have hult : BitVec.ult (BitVec.ofNat 64 (len.toNat - 16 * bi)) 16#64 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not,
          Nat.mod_eq_of_lt (by omega : len.toNat - 16 * bi < 2 ^ 64)]
        omega
      simp only [hult, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      have hmin : min 16 (len.toNat - 16 * bi) = 16 := by omega
      rw [hmin]; rfl

private theorem pBlkCopyLoop_spec {ctx io op len : BitVec 64} {e : SlotEnv} {m0 m : Mem}
    (hinv : PBaseInv ctx io op len e)
    (hdisj : DisjointSpan ctx 128 io 1024)
    (hlen : len.toNat ≤ 1024)
    (bi blen : Nat) (h61 : e 61 = BitVec.ofNat 64 (16 * bi))
    (h63 : e 63 = BitVec.ofNat 64 blen)
    (hblen : blen ≤ 16) (hfit : 16 * bi + blen ≤ len.toNat)
    (hzero : ∀ j : Nat, j < 24 → m (ctx + BitVec.ofNat 64 (48 + j)) = 0)
    (hout : MemEqOutsideScratch ctx m m0) :
    let res := evalStoreWorldStmt [] pBlkCopyLoop e { mem := m }
    PBaseInv ctx io op len res.1 ∧
    res.1 63 = BitVec.ofNat 64 blen ∧
    MemEqOutsideScratch ctx res.2.mem m0 ∧
    (∀ j : Nat, j < blen → res.2.mem (ctx + BitVec.ofNat 64 (48 + j)) = m0 (io + BitVec.ofNat 64 (16 * bi + j))) ∧
    (∀ j : Nat, blen ≤ j → j < 24 → res.2.mem (ctx + BitVec.ofNat 64 (48 + j)) = 0) := by
  have hb := pBaseInv_preserved pBlkCopyLoop (by decide) (w := { mem := m }) hinv
  have h63p : (evalStoreWorldStmt [] pBlkCopyLoop e { mem := m }).1 63 = BitVec.ofNat 64 blen :=
    (evalSW_preserves_le 63 pBlkCopyLoop (by decide) 63 (by decide) e { mem := m }).trans h63
  -- Prove invariant over `evalSWForIter` for `k` iterations starting from `base` with `base + k = blen`
  have hloop : ∀ (k base : Nat) (ex : SlotEnv) (mx : Mem),
      base + k = blen →
      PBaseInv ctx io op len ex →
      ex 61 = BitVec.ofNat 64 (16 * bi) →
      ex 65 = BitVec.ofNat 64 base →
      MemEqOutsideScratch ctx mx m0 →
      (∀ j : Nat, j < base → mx (ctx + BitVec.ofNat 64 (48 + j)) = m0 (io + BitVec.ofNat 64 (16 * bi + j))) →
      (∀ j : Nat, base ≤ j → j < 24 → mx (ctx + BitVec.ofNat 64 (48 + j)) = 0) →
      let r := evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] pBlkCopyBody e0 w0
          (updateSlot e1 65 (i + 1#64), w1)) base k ex { mem := mx }
      MemEqOutsideScratch ctx r.2.mem m0 ∧
      (∀ j : Nat, j < blen → r.2.mem (ctx + BitVec.ofNat 64 (48 + j)) = m0 (io + BitVec.ofNat 64 (16 * bi + j))) ∧
      (∀ j : Nat, blen ≤ j → j < 24 → r.2.mem (ctx + BitVec.ofNat 64 (48 + j)) = 0) := by
    intro k
    induction k with
    | zero =>
      intro base ex mx hsum _ _ _ houtx hpref hsuf
      have hbb : base = blen := by omega
      subst hbb
      exact ⟨houtx, hpref, hsuf⟩
    | succ k ih =>
      intro base ex mx hsum hinvx h61x h65x houtx hpref hsuf
      dsimp only [evalSWForIter]
      have hmask15 : (BitVec.ofNat 64 base &&& 15#64) = BitVec.ofNat 64 base := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 4)]
      have hsum1023 : ((BitVec.ofNat 64 (16 * bi) + BitVec.ofNat 64 base) &&& 1023#64) =
          BitVec.ofNat 64 (16 * bi + base) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (1023#64 : BitVec 64).toNat = 2 ^ 10 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * bi < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 16 * bi + base < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 16 * bi + base < 2 ^ 10)]
      have hstepMem : (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).2.mem =
          writeU8Bv mx (ctx + BitVec.ofNat 64 (48 + base))
            (mx (io + BitVec.ofNat 64 (16 * bi + base))).toBitVec := by
        simp only [pBlkCopyBody, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, readU8Bv, writeStoreWidth, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          hinvx.s1, hinvx.s12, hinvx.s22, hinvx.s28, h61x, h65x, hmask15, hsum1023]
        rw [bv64_add_ofNat_assoc]
        have htrunc : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (mx (io + BitVec.ofNat 64 (16 * bi + base))).toBitVec) =
            (mx (io + BitVec.ofNat 64 (16 * bi + base))).toBitVec := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, bv64_u8_toNat]
          exact Nat.mod_eq_of_lt (mx _).toBitVec.isLt
        rw [htrunc]
      have hstepRead : mx (io + BitVec.ofNat 64 (16 * bi + base)) = m0 (io + BitVec.ofNat 64 (16 * bi + base)) :=
        memEqOutsideScratch_preserves_io hdisj houtx (16 * bi + base) (by omega)
      have hstepOut : MemEqOutsideScratch ctx (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).2.mem m0 := by
        intro a ha
        rw [hstepMem, writeU8Bv_ne _ _ (ha base (by omega))]
        exact houtx a ha
      have hstepPref : ∀ j : Nat, j < base + 1 →
          (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).2.mem (ctx + BitVec.ofNat 64 (48 + j)) =
            m0 (io + BitVec.ofNat 64 (16 * bi + j)) := by
        intro j hj
        rw [hstepMem]
        by_cases hjb : j = base
        · subst hjb
          rw [writeU8Bv_eq, hstepRead]
        · rw [writeU8Bv_ne _ _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
          exact hpref j (by omega)
      have hstepSuf : ∀ j : Nat, base + 1 ≤ j → j < 24 →
          (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).2.mem (ctx + BitVec.ofNat 64 (48 + j)) = 0 := by
        intro j hj1 hj2
        rw [hstepMem, writeU8Bv_ne _ _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
        exact hsuf j (by omega) hj2
      have hinv' : PBaseInv ctx io op len (updateSlot (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).1 65 (BitVec.ofNat 64 base + 1#64)) :=
        pBaseInv_update_gt (by decide) (pBaseInv_preserved pBlkCopyBody (by decide) hinvx)
      have h61' : updateSlot (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).1 65 (BitVec.ofNat 64 base + 1#64) 61 =
          BitVec.ofNat 64 (16 * bi) :=
        (updateSlot_ne (by decide)).trans ((evalSW_preserves_le 65 pBlkCopyBody (by decide) 61 (by decide) ex { mem := mx }).trans h61x)
      have h65' : updateSlot (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).1 65 (BitVec.ofNat 64 base + 1#64) 65 =
          BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base + 1 < 2 ^ 64)]
      have hwEq : (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).2 =
          { mem := (evalStoreWorldStmt [] pBlkCopyBody ex { mem := mx }).2.mem } := rfl
      rw [hwEq]
      exact ih (base + 1) _ _ (by omega) hinv' h61' h65' hstepOut hstepPref hstepSuf
  have hrun := hloop blen 0 (updateSlot e 65 0#64) m (by omega)
    (pBaseInv_update_gt (by decide) hinv)
    ((updateSlot_ne (by decide)).trans h61)
    updateSlot_eq
    hout (fun j hj => by omega) (fun j _ hj => hzero j hj)
  have hcnt : (e 63).toNat = blen := by
    rw [h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  refine ⟨hb, h63p, ?_, ?_, ?_⟩
  · simpa only [pBlkCopyLoop, evalStoreWorldStmt, hcnt] using hrun.1
  · simpa only [pBlkCopyLoop, evalStoreWorldStmt, hcnt] using hrun.2.1
  · simpa only [pBlkCopyLoop, evalStoreWorldStmt, hcnt] using hrun.2.2

private theorem pBlkHiBit_spec {ctx io op len : BitVec 64} {e : SlotEnv} {m0 m : Mem}
    (hinv : PBaseInv ctx io op len e)
    (bi blen : Nat) (h63 : e 63 = BitVec.ofNat 64 blen) (hblen : blen ≤ 16)
    (hout : MemEqOutsideScratch ctx m m0)
    (hpref : ∀ j : Nat, j < blen → m (ctx + BitVec.ofNat 64 (48 + j)) = m0 (io + BitVec.ofNat 64 (16 * bi + j)))
    (hsuf : ∀ j : Nat, blen ≤ j → j < 24 → m (ctx + BitVec.ofNat 64 (48 + j)) = 0) :
    let res := evalStoreWorldStmt [] pBlkHiBit e { mem := m }
    PBaseInv ctx io op len res.1 ∧
    MemEqOutsideScratch ctx res.2.mem m0 ∧
    (readU64 res.2.mem (ctx + 48#64)).toNat +
      (readU64 res.2.mem (ctx + 48#64 + 8#64)).toNat * 2 ^ 64 +
      (res.2.mem (ctx + 48#64 + 16#64)).toNat * 2 ^ 128 =
        leBytesToNat (readBytesMem m0 io (16 * bi) blen ++ [1]) ∧
    (res.2.mem (ctx + 48#64 + 16#64)).toNat < 2 := by
  have hb := pBaseInv_preserved pBlkHiBit (by decide) (w := { mem := m }) hinv
  have hmask31 : (BitVec.ofNat 64 blen &&& 31#64) = BitVec.ofNat 64 blen := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (31#64 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : blen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : blen < 2 ^ 5)]
  have hmemDef : (evalStoreWorldStmt [] pBlkHiBit e { mem := m }).2.mem =
      writeU8Bv m (ctx + BitVec.ofNat 64 (48 + blen)) 1#8 := by
    simp only [pBlkHiBit, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv.s16, hinv.s28, hinv.s5, h63, hmask31]
    rw [bv64_add_ofNat_assoc]
    rfl
  dsimp only
  generalize hm' : (evalStoreWorldStmt [] pBlkHiBit e { mem := m }).2.mem = m' at hmemDef
  have hout' : MemEqOutsideScratch ctx m' m0 := by
    intro a ha
    rw [hmemDef, writeU8Bv_ne _ _ (ha blen (by omega))]
    exact hout a ha
  have htopLt : (m' (ctx + 48#64 + 16#64)).toNat < 2 := by
    rw [hmemDef, bv64_add_ofNat_assoc]
    by_cases h16 : blen = 16
    · subst h16; rw [writeU8Bv_eq]; decide
    · rw [writeU8Bv_ne _ _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
          hsuf 16 (by omega) (by decide)]
      decide
  have hbytes17 : readBytesMem m' (ctx + 48#64) 0 17 =
      readBytesMem m0 io (16 * bi) blen ++ [1] ++ List.replicate (16 - blen) 0 := by
    have h17 : (17 : Nat) = blen + (1 + (16 - blen)) := by omega
    rw [h17, readBytesMem_append, readBytesMem_append, ← List.append_assoc]
    congr 1
    · congr 1
      · -- first `blen` bytes
        have hgen : ∀ k off, off + k ≤ blen →
            readBytesMem m' (ctx + 48#64) off k = readBytesMem m0 io (16 * bi + off) k := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ih =>
            intro off hok
            simp only [readBytesMem]
            have hcell : m' (ctx + 48#64 + BitVec.ofNat 64 off) = m0 (io + BitVec.ofNat 64 (16 * bi + off)) := by
              rw [hmemDef, bv64_add_ofNat_assoc,
                  writeU8Bv_ne _ _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
              exact hpref off (by omega)
            rw [hcell, ih (off + 1) (by omega), show 16 * bi + (off + 1) = 16 * bi + off + 1 by omega]
        simpa using hgen blen 0 (by omega)
      · -- single `1` byte at `blen`
        simp only [readBytesMem, Nat.zero_add]
        have h1cell : (m' (ctx + 48#64 + BitVec.ofNat 64 blen)).toNat = 1 := by
          rw [hmemDef, bv64_add_ofNat_assoc, writeU8Bv_eq]; rfl
        rw [h1cell]
    · -- trailing `16 - blen` zeros
      have hgen0 : ∀ k off, blen + 1 ≤ off → off + k ≤ 17 →
          readBytesMem m' (ctx + 48#64) off k = List.replicate k 0 := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ k ih =>
          intro off h1 h2
          simp only [readBytesMem, List.replicate_succ]
          have h0cell : (m' (ctx + 48#64 + BitVec.ofNat 64 off)).toNat = 0 := by
            rw [hmemDef, bv64_add_ofNat_assoc,
                writeU8Bv_ne _ _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
                hsuf off (by omega) (by omega)]
            rfl
          rw [h0cell, ih (off + 1) (by omega) (by omega)]
      simpa [Nat.zero_add] using hgen0 (16 - blen) (blen + 1) (by omega) (by omega)
  have hval : (readU64 m' (ctx + 48#64)).toNat +
      (readU64 m' (ctx + 48#64 + 8#64)).toNat * 2 ^ 64 +
      (m' (ctx + 48#64 + 16#64)).toNat * 2 ^ 128 =
      leBytesToNat (readBytesMem m0 io (16 * bi) blen ++ [1]) := by
    have h17split : readBytesMem m' (ctx + 48#64) 0 17 =
        readBytesMem m' (ctx + 48#64) 0 16 ++ [(m' (ctx + 48#64 + 16#64)).toNat] := by
      rw [show (17 : Nat) = 16 + 1 from rfl, readBytesMem_append]
      rfl
    have h1b : leBytesToNat [(m' (ctx + 48#64 + 16#64)).toNat] = (m' (ctx + 48#64 + 16#64)).toNat := by
      unfold leBytesToNat leBytesToNat
      rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero]
      exact Nat.mod_eq_of_lt (m' (ctx + 48#64 + 16#64)).toBitVec.isLt
    have hle17 : leBytesToNat (readBytesMem m' (ctx + 48#64) 0 17) =
        (readU64 m' (ctx + 48#64)).toNat +
        (readU64 m' (ctx + 48#64 + 8#64)).toNat * 2 ^ 64 +
        (m' (ctx + 48#64 + 16#64)).toNat * 2 ^ 128 := by
      rw [h17split, leBytesToNat_append, readBytesMem_length, ← readU64_pair_toNat_eq_leBytesToNat, h1b]
    rw [← hle17, hbytes17, leBytesToNat_append_zeros]
  exact ⟨hb, hout', hval, htopLt⟩

/-! ### Complete Block Body & Outer Block Loop Induction -/

private theorem pBlkCarry_eval (e : SlotEnv) (w : World)
    (hs8 : e 8 = 5#64) (hs15 : e 15 = 26#64) (hs23 : e 23 = 0x3ffffff#64) :
    let d0 := e 94; let d1_0 := e 103; let d2_0 := e 112; let d3_0 := e 121; let d4_0 := e 130
    let c0   := d0 >>> 26; let h0_0 := d0 &&& 0x3ffffff#64
    let d1   := d1_0 + c0; let c1 := d1 >>> 26; let h1_0 := d1 &&& 0x3ffffff#64
    let d2   := d2_0 + c1; let c2 := d2 >>> 26; let h2'  := d2 &&& 0x3ffffff#64
    let d3   := d3_0 + c2; let c3 := d3 >>> 26; let h3'  := d3 &&& 0x3ffffff#64
    let d4   := d4_0 + c3; let c4 := d4 >>> 26; let h4'  := d4 &&& 0x3ffffff#64
    let h0_2 := h0_0 + c4 * 5#64
    let c0b  := h0_2 >>> 26
    let h0'  := h0_2 &&& 0x3ffffff#64
    let h1'  := h1_0 + c0b
    let res := (evalStoreWorldStmt [] pBlkCarry e w).1
    res 53 = h0' ∧ res 54 = h1' ∧ res 55 = h2' ∧ res 56 = h3' ∧ res 57 = h4' := by
  dsimp only
  unfold pBlkCarry
  rw [evalSW_pair_eq,
      evalSW_pair_eq (a := .pair (.pair (.binOp .shr 131 94 15) (.binOp .band 53 94 23))
                                 (.pair (.binOp .add 132 103 131) (.binOp .shr 133 132 15)))]
  -- Quarter 1 (4 stmts)
  have hq1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .shr 131 94 15) (.binOp .band 53 94 23))
               (.pair (.binOp .add 132 103 131) (.binOp .shr 133 132 15))) e w).1
      e1 8 = 5#64 ∧ e1 15 = 26#64 ∧ e1 23 = 0x3ffffff#64 ∧
      e1 53 = (e 94 &&& 0x3ffffff#64) ∧
      e1 112 = e 112 ∧ e1 121 = e 121 ∧ e1 130 = e 130 ∧
      e1 132 = (e 103 + (e 94 >>> 26)) ∧
      e1 133 = ((e 103 + (e 94 >>> 26)) >>> 26) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs8, hs15, hs23]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, rfl⟩
  generalize gq1 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .shr 131 94 15) (.binOp .band 53 94 23))
           (.pair (.binOp .add 132 103 131) (.binOp .shr 133 132 15))) e w = q1 at hq1
  rcases q1 with ⟨e1, w1⟩; dsimp only at hq1 ⊢
  rcases hq1 with ⟨q1_8, q1_15, q1_23, q1_53, q1_112, q1_121, q1_130, q1_132, q1_133⟩
  -- Quarter 2 (5 stmts)
  have hq2 :
      let e2 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 54 132 23) (.binOp .add 134 112 133))
               (.pair (.binOp .shr 135 134 15) (.pair (.binOp .band 55 134 23) (.binOp .add 136 121 135)))) e1 w1).1
      e2 8 = 5#64 ∧ e2 15 = 26#64 ∧ e2 23 = 0x3ffffff#64 ∧
      e2 53 = (e 94 &&& 0x3ffffff#64) ∧
      e2 54 = ((e 103 + (e 94 >>> 26)) &&& 0x3ffffff#64) ∧
      e2 55 = ((e 112 + ((e 103 + (e 94 >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e2 130 = e 130 ∧
      e2 136 = (e 121 + ((e 112 + ((e 103 + (e 94 >>> 26)) >>> 26)) >>> 26)) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q1_8, q1_15, q1_23, q1_53, q1_112, q1_121, q1_130, q1_132, q1_133]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
  generalize gq2 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 54 132 23) (.binOp .add 134 112 133))
           (.pair (.binOp .shr 135 134 15) (.pair (.binOp .band 55 134 23) (.binOp .add 136 121 135)))) e1 w1 = q2 at hq2
  rcases q2 with ⟨e2, w2⟩; dsimp only at hq2 ⊢
  rcases hq2 with ⟨q2_8, q2_15, q2_23, q2_53, q2_54, q2_55, q2_130, q2_136⟩
  rw [evalSW_pair_eq]
  -- Quarter 3 (5 stmts)
  have hq3 :
      let e3 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .shr 137 136 15) (.binOp .band 56 136 23))
               (.pair (.binOp .add 138 130 137) (.pair (.binOp .shr 139 138 15) (.binOp .band 57 138 23)))) e2 w2).1
      e3 8 = 5#64 ∧ e3 15 = 26#64 ∧ e3 23 = 0x3ffffff#64 ∧
      e3 53 = (e 94 &&& 0x3ffffff#64) ∧
      e3 54 = ((e 103 + (e 94 >>> 26)) &&& 0x3ffffff#64) ∧
      e3 55 = ((e 112 + ((e 103 + (e 94 >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 56 = ((e 121 + ((e 112 + ((e 103 + (e 94 >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 57 = ((e 130 + ((e 121 + ((e 112 + ((e 103 + (e 94 >>> 26)) >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 139 = ((e 130 + ((e 121 + ((e 112 + ((e 103 + (e 94 >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q2_8, q2_15, q2_23, q2_53, q2_54, q2_55, q2_130, q2_136]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, rfl⟩
  generalize gq3 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .shr 137 136 15) (.binOp .band 56 136 23))
           (.pair (.binOp .add 138 130 137) (.pair (.binOp .shr 139 138 15) (.binOp .band 57 138 23)))) e2 w2 = q3 at hq3
  rcases q3 with ⟨e3, w3⟩; dsimp only at hq3 ⊢
  rcases hq3 with ⟨q3_8, q3_15, q3_23, q3_53, q3_54, q3_55, q3_56, q3_57, q3_139⟩
  -- Quarter 4 (5 stmts)
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    q3_8, q3_15, q3_23, q3_53, q3_54, q3_55, q3_56, q3_57, q3_139]
  exact ⟨trivial, rfl, trivial, trivial, trivial⟩

private theorem pBlkMul_eval {r0 r1 r2 r3 r4 : BitVec 64} (e : SlotEnv) (w : World)
    (hrx : PRInv r0 r1 r2 r3 r4 e) :
    let a0 := e 53; let a1 := e 54; let a2 := e 55; let a3 := e 56; let a4 := e 57
    let s1 := r1 * 5#64; let s2 := r2 * 5#64; let s3 := r3 * 5#64; let s4 := r4 * 5#64
    let d0   := ((a0 * r0 + a1 * s4) + (a2 * s3 + a3 * s2)) + a4 * s1
    let d1_0 := ((a0 * r1 + a1 * r0) + (a2 * s4 + a3 * s3)) + a4 * s2
    let d2_0 := ((a0 * r2 + a1 * r1) + (a2 * r0 + a3 * s4)) + a4 * s3
    let d3_0 := ((a0 * r3 + a1 * r2) + (a2 * r1 + a3 * r0)) + a4 * s4
    let d4_0 := ((a0 * r4 + a1 * r3) + (a2 * r2 + a3 * r1)) + a4 * r0
    let res := (evalStoreWorldStmt [] pBlkMul e w).1
    res 94 = d0 ∧ res 103 = d1_0 ∧ res 112 = d2_0 ∧ res 121 = d3_0 ∧ res 130 = d4_0 := by
  dsimp only
  let a0 := e 53; let a1 := e 54; let a2 := e 55; let a3 := e 56; let a4 := e 57
  have hMul0 : ∀ ex wx, PRInv r0 r1 r2 r3 r4 ex →
      ex 53 = a0 → ex 54 = a1 → ex 55 = a2 → ex 56 = a3 → ex 57 = a4 →
      (evalStoreWorldStmt [] pBlkMul0 ex wx).1 94 =
        ((a0 * r0 + a1 * (r4 * 5#64)) + (a2 * (r3 * 5#64) + a3 * (r2 * 5#64))) + a4 * (r1 * 5#64) := by
    intro ex wx hrx' x0 x1 x2 x3 x4
    simp only [pBlkMul0, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      x0, x1, x2, x3, x4, hrx'.s39, hrx'.s49, hrx'.s50, hrx'.s51, hrx'.s52]
  have hMul1 : ∀ ex wx, PRInv r0 r1 r2 r3 r4 ex →
      ex 53 = a0 → ex 54 = a1 → ex 55 = a2 → ex 56 = a3 → ex 57 = a4 →
      (evalStoreWorldStmt [] pBlkMul1 ex wx).1 103 =
        ((a0 * r1 + a1 * r0) + (a2 * (r4 * 5#64) + a3 * (r3 * 5#64))) + a4 * (r2 * 5#64) := by
    intro ex wx hrx' x0 x1 x2 x3 x4
    simp only [pBlkMul1, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      x0, x1, x2, x3, x4, hrx'.s39, hrx'.s41, hrx'.s50, hrx'.s51, hrx'.s52]
  have hMul2 : ∀ ex wx, PRInv r0 r1 r2 r3 r4 ex →
      ex 53 = a0 → ex 54 = a1 → ex 55 = a2 → ex 56 = a3 → ex 57 = a4 →
      (evalStoreWorldStmt [] pBlkMul2 ex wx).1 112 =
        ((a0 * r2 + a1 * r1) + (a2 * r0 + a3 * (r4 * 5#64))) + a4 * (r3 * 5#64) := by
    intro ex wx hrx' x0 x1 x2 x3 x4
    simp only [pBlkMul2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      x0, x1, x2, x3, x4, hrx'.s39, hrx'.s41, hrx'.s45, hrx'.s51, hrx'.s52]
  have hMul3 : ∀ ex wx, PRInv r0 r1 r2 r3 r4 ex →
      ex 53 = a0 → ex 54 = a1 → ex 55 = a2 → ex 56 = a3 → ex 57 = a4 →
      (evalStoreWorldStmt [] pBlkMul3 ex wx).1 121 =
        ((a0 * r3 + a1 * r2) + (a2 * r1 + a3 * r0)) + a4 * (r4 * 5#64) := by
    intro ex wx hrx' x0 x1 x2 x3 x4
    simp only [pBlkMul3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      x0, x1, x2, x3, x4, hrx'.s39, hrx'.s41, hrx'.s45, hrx'.s47, hrx'.s52]
  have hMul4 : ∀ ex wx, PRInv r0 r1 r2 r3 r4 ex →
      ex 53 = a0 → ex 54 = a1 → ex 55 = a2 → ex 56 = a3 → ex 57 = a4 →
      (evalStoreWorldStmt [] pBlkMul4 ex wx).1 130 =
        ((a0 * r4 + a1 * r3) + (a2 * r2 + a3 * r1)) + a4 * r0 := by
    intro ex wx hrx' x0 x1 x2 x3 x4
    simp only [pBlkMul4, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      x0, x1, x2, x3, x4, hrx'.s39, hrx'.s41, hrx'.s45, hrx'.s47, hrx'.s48]
  unfold pBlkMul
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  generalize g0 : evalStoreWorldStmt [] pBlkMul0 e w = p0
  have h0_94 : p0.1 94 = ((a0 * r0 + a1 * (r4 * 5#64)) + (a2 * (r3 * 5#64) + a3 * (r2 * 5#64))) + a4 * (r1 * 5#64) := by
    rw [← g0]; exact hMul0 e w hrx rfl rfl rfl rfl rfl
  have h0R : PRInv r0 r1 r2 r3 r4 p0.1 := by rw [← g0]; exact pRInv_preserved pBlkMul0 (by decide) hrx
  have h0H : p0.1 53 = a0 ∧ p0.1 54 = a1 ∧ p0.1 55 = a2 ∧ p0.1 56 = a3 ∧ p0.1 57 = a4 := by
    rw [← g0]; exact evalSW_preserves_h_le pBlkMul0 (by decide)
  generalize g1 : evalStoreWorldStmt [] pBlkMul1 p0.1 p0.2 = p1
  have h1_94 : p1.1 94 = p0.1 94 := by rw [← g1]; exact evalSW_preserves_le 94 pBlkMul1 (by decide) 94 (by decide) _ _
  have h1_103 : p1.1 103 = ((a0 * r1 + a1 * r0) + (a2 * (r4 * 5#64) + a3 * (r3 * 5#64))) + a4 * (r2 * 5#64) := by
    rw [← g1]; exact hMul1 p0.1 p0.2 h0R h0H.1 h0H.2.1 h0H.2.2.1 h0H.2.2.2.1 h0H.2.2.2.2
  have h1R : PRInv r0 r1 r2 r3 r4 p1.1 := by rw [← g1]; exact pRInv_preserved pBlkMul1 (by decide) h0R
  have h1H : p1.1 53 = a0 ∧ p1.1 54 = a1 ∧ p1.1 55 = a2 ∧ p1.1 56 = a3 ∧ p1.1 57 = a4 := by
    rw [← g1]; have h := evalSW_preserves_h_le pBlkMul1 (by decide) (e := p0.1) (w := p0.2)
    exact ⟨h.1.trans h0H.1, h.2.1.trans h0H.2.1, h.2.2.1.trans h0H.2.2.1, h.2.2.2.1.trans h0H.2.2.2.1, h.2.2.2.2.trans h0H.2.2.2.2⟩
  generalize g2 : evalStoreWorldStmt [] pBlkMul2 p1.1 p1.2 = p2
  have h2_94  : p2.1 94  = p1.1 94  := by rw [← g2]; exact evalSW_preserves_le 103 pBlkMul2 (by decide) 94 (by decide) _ _
  have h2_103 : p2.1 103 = p1.1 103 := by rw [← g2]; exact evalSW_preserves_le 103 pBlkMul2 (by decide) 103 (by decide) _ _
  have h2_112 : p2.1 112 = ((a0 * r2 + a1 * r1) + (a2 * r0 + a3 * (r4 * 5#64))) + a4 * (r3 * 5#64) := by
    rw [← g2]; exact hMul2 p1.1 p1.2 h1R h1H.1 h1H.2.1 h1H.2.2.1 h1H.2.2.2.1 h1H.2.2.2.2
  have h2R : PRInv r0 r1 r2 r3 r4 p2.1 := by rw [← g2]; exact pRInv_preserved pBlkMul2 (by decide) h1R
  have h2H : p2.1 53 = a0 ∧ p2.1 54 = a1 ∧ p2.1 55 = a2 ∧ p2.1 56 = a3 ∧ p2.1 57 = a4 := by
    rw [← g2]; have h := evalSW_preserves_h_le pBlkMul2 (by decide) (e := p1.1) (w := p1.2)
    exact ⟨h.1.trans h1H.1, h.2.1.trans h1H.2.1, h.2.2.1.trans h1H.2.2.1, h.2.2.2.1.trans h1H.2.2.2.1, h.2.2.2.2.trans h1H.2.2.2.2⟩
  generalize g3 : evalStoreWorldStmt [] pBlkMul3 p2.1 p2.2 = p3
  have h3_94  : p3.1 94  = p2.1 94  := by rw [← g3]; exact evalSW_preserves_le 112 pBlkMul3 (by decide) 94 (by decide) _ _
  have h3_103 : p3.1 103 = p2.1 103 := by rw [← g3]; exact evalSW_preserves_le 112 pBlkMul3 (by decide) 103 (by decide) _ _
  have h3_112 : p3.1 112 = p2.1 112 := by rw [← g3]; exact evalSW_preserves_le 112 pBlkMul3 (by decide) 112 (by decide) _ _
  have h3_121 : p3.1 121 = ((a0 * r3 + a1 * r2) + (a2 * r1 + a3 * r0)) + a4 * (r4 * 5#64) := by
    rw [← g3]; exact hMul3 p2.1 p2.2 h2R h2H.1 h2H.2.1 h2H.2.2.1 h2H.2.2.2.1 h2H.2.2.2.2
  have h3R : PRInv r0 r1 r2 r3 r4 p3.1 := by rw [← g3]; exact pRInv_preserved pBlkMul3 (by decide) h2R
  have h3H : p3.1 53 = a0 ∧ p3.1 54 = a1 ∧ p3.1 55 = a2 ∧ p3.1 56 = a3 ∧ p3.1 57 = a4 := by
    rw [← g3]; have h := evalSW_preserves_h_le pBlkMul3 (by decide) (e := p2.1) (w := p2.2)
    exact ⟨h.1.trans h2H.1, h.2.1.trans h2H.2.1, h.2.2.1.trans h2H.2.2.1, h.2.2.2.1.trans h2H.2.2.2.1, h.2.2.2.2.trans h2H.2.2.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (evalSW_preserves_le 121 pBlkMul4 (by decide) 94 (by decide) _ _).trans (h3_94.trans (h2_94.trans (h1_94.trans h0_94)))
  · exact (evalSW_preserves_le 121 pBlkMul4 (by decide) 103 (by decide) _ _).trans (h3_103.trans (h2_103.trans h1_103))
  · exact (evalSW_preserves_le 121 pBlkMul4 (by decide) 112 (by decide) _ _).trans (h3_112.trans h2_112)
  · exact (evalSW_preserves_le 121 pBlkMul4 (by decide) 121 (by decide) _ _).trans h3_121
  · exact hMul4 p3.1 p3.2 h3R h3H.1 h3H.2.1 h3H.2.2.1 h3H.2.2.2.1 h3H.2.2.2.2

private theorem pBlockBody_partA_spec {ctx io op len r0 r1 r2 r3 r4 : BitVec 64}
    {e : SlotEnv} {m0 m : Mem}
    (hinv : PBaseInv ctx io op len e)
    (hrInv : PRInv r0 r1 r2 r3 r4 e)
    (hdisj : DisjointSpan ctx 128 io 1024)
    (hlen : len.toNat ≤ 1024)
    (bi : Nat) (hbi : e 60 = BitVec.ofNat 64 bi) (hbiLt : 16 * bi < len.toNat)
    (hout : MemEqOutsideScratch ctx m m0) :
    let pA := evalStoreWorldStmt [] (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) e { mem := m }
    let blen := min 16 (len.toNat - 16 * bi)
    let blk := readBytesMem m0 io (16 * bi) blen
    PBaseInv ctx io op len pA.1 ∧
    PRInv r0 r1 r2 r3 r4 pA.1 ∧
    (pA.1 53 = e 53 ∧ pA.1 54 = e 54 ∧ pA.1 55 = e 55 ∧ pA.1 56 = e 56 ∧ pA.1 57 = e 57) ∧
    MemEqOutsideScratch ctx pA.2.mem m0 ∧
    (readU64 pA.2.mem (ctx + 48#64)).toNat +
      (readU64 pA.2.mem (ctx + 48#64 + 8#64)).toNat * 2 ^ 64 +
      (pA.2.mem (ctx + 48#64 + 16#64)).toNat * 2 ^ 128 = leBytesToNat (blk ++ [1]) ∧
    (pA.2.mem (ctx + 48#64 + 16#64)).toNat < 2 := by
  dsimp only
  have hz := pBlkZero_spec hinv (m := m)
  dsimp only at hz
  rcases hz with ⟨hzE, hzOut, hzZero⟩
  have hzOut0 := memEqOutsideScratch_trans hzOut hout
  have hl := pBlkLen_spec (e := (evalStoreWorldStmt [] pBlkZero e { mem := m }).1)
    (w := (evalStoreWorldStmt [] pBlkZero e { mem := m }).2)
    (by rw [hzE]; exact hinv) hlen bi (by rw [hzE]; exact hbi) hbiLt
  dsimp only at hl
  rcases hl with ⟨hlInv, hl61, hl63, hlMem⟩
  have hc := pBlkCopyLoop_spec (m0 := m0) (m := (evalStoreWorldStmt [] pBlkZero e { mem := m }).2.mem)
    hlInv hdisj hlen bi (min 16 (len.toNat - 16 * bi)) hl61 hl63 (by omega) (by omega) hzZero hzOut0
  dsimp only at hc
  rcases hc with ⟨hcInv, hc63, hcOut, hcPref, hcSuf⟩
  have hhb := pBlkHiBit_spec (m0 := m0) hcInv bi (min 16 (len.toNat - 16 * bi)) hc63 (by omega) hcOut hcPref hcSuf
  dsimp only at hhb
  rcases hhb with ⟨hAInv, hAOut, hAVal, hATopLt⟩
  have hpartA_eq : evalStoreWorldStmt [] (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) e { mem := m } =
      evalStoreWorldStmt [] pBlkHiBit
        (evalStoreWorldStmt [] pBlkCopyLoop
          (evalStoreWorldStmt [] pBlkLen
            (evalStoreWorldStmt [] pBlkZero e { mem := m }).1
            (evalStoreWorldStmt [] pBlkZero e { mem := m }).2).1
          { mem := (evalStoreWorldStmt [] pBlkZero e { mem := m }).2.mem }).1
        { mem := (evalStoreWorldStmt [] pBlkCopyLoop
            (evalStoreWorldStmt [] pBlkLen
              (evalStoreWorldStmt [] pBlkZero e { mem := m }).1
              (evalStoreWorldStmt [] pBlkZero e { mem := m }).2).1
            { mem := (evalStoreWorldStmt [] pBlkZero e { mem := m }).2.mem }).2.mem } := by
    simp only [evalSW_pair_eq, hlMem]
  have hAR : PRInv r0 r1 r2 r3 r4
      (evalStoreWorldStmt [] (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) e { mem := m }).1 :=
    pRInv_preserved _ (by decide) hrInv
  have hAH := evalSW_preserves_h_le (e := e) (w := { mem := m })
    (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) (by decide)
  rw [← hpartA_eq] at hAInv hAOut hAVal hATopLt
  exact ⟨hAInv, hAR, hAH, hAOut, hAVal, hATopLt⟩

private theorem pBlkUnpackArith_eval (e : SlotEnv) (w : World)
    (h10 : e 10 = 12#64) (h11 : e 11 = 14#64) (h14 : e 14 = 24#64) (h15 : e 15 = 26#64)
    (h18 : e 18 = 40#64) (h20 : e 20 = 52#64) (h23 : e 23 = 0x3ffffff#64) :
    let lo := e 71; let hi := e 72; let top := e 73
    let e2 := (evalStoreWorldStmt [] pBlkUnpackArith e w).1
    e2 74 = (lo &&& 0x3ffffff#64) ∧
    e2 76 = ((lo >>> 26) &&& 0x3ffffff#64) ∧
    e2 80 = (((lo >>> 52) ||| (hi <<< 12)) &&& 0x3ffffff#64) ∧
    e2 82 = ((hi >>> 14) &&& 0x3ffffff#64) ∧
    e2 85 = ((hi >>> 40) ||| (top <<< 24)) := by
  dsimp only
  unfold pBlkUnpackArith
  rw [evalSW_pair_eq]
  have hp1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 74 71 23) (.pair (.binOp .shr 75 71 15) (.binOp .band 76 75 23)))
               (.pair (.binOp .shr 77 71 20) (.pair (.binOp .shl 78 72 10) (.binOp .bor 79 77 78)))) e w).1
      e1 72 = e 72 ∧ e1 73 = e 73 ∧
      e1 74 = (e 71 &&& 0x3ffffff#64) ∧
      e1 76 = ((e 71 >>> 26) &&& 0x3ffffff#64) ∧
      e1 79 = ((e 71 >>> 52) ||| (e 72 <<< 12)) ∧
      e1 11 = 14#64 ∧ e1 14 = 24#64 ∧ e1 18 = 40#64 ∧ e1 23 = 0x3ffffff#64 := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h10, h11, h14, h15, h18, h20, h23]
    exact ⟨trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial, trivial⟩
  generalize g1 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 74 71 23) (.pair (.binOp .shr 75 71 15) (.binOp .band 76 75 23)))
           (.pair (.binOp .shr 77 71 20) (.pair (.binOp .shl 78 72 10) (.binOp .bor 79 77 78)))) e w = p1 at hp1
  rcases p1 with ⟨e1, w1⟩; dsimp only at hp1 ⊢
  rcases hp1 with ⟨h72, h73, h74, h76, h79, h11', h14', h18', h23'⟩
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    h72, h73, h74, h76, h79, h11', h14', h18', h23']
  exact ⟨trivial, trivial, trivial, rfl, rfl⟩

private theorem pBlockBody_partB_spec {ctx io op len r0 r1 r2 r3 r4 : BitVec 64}
    {eA : SlotEnv} {mA : Mem} {blkVal : Nat}
    (hAInv : PBaseInv ctx io op len eA)
    (hAR : PRInv r0 r1 r2 r3 r4 eA)
    (hr0 : r0.toNat < 2 ^ 26) (hr1 : r1.toNat < 2 ^ 26) (hr2 : r2.toNat < 2 ^ 26)
    (hr3 : r3.toNat < 2 ^ 26) (hr4 : r4.toNat < 2 ^ 20)
    (hh : limbsBounded (eA 53).toNat (eA 54).toNat (eA 55).toNat (eA 56).toNat (eA 57).toNat)
    (hAVal : (readU64 mA (ctx + 48#64)).toNat +
      (readU64 mA (ctx + 48#64 + 8#64)).toNat * 2 ^ 64 +
      (mA (ctx + 48#64 + 16#64)).toNat * 2 ^ 128 = blkVal)
    (hATopLt : (mA (ctx + 48#64 + 16#64)).toNat < 2) :
    let res := evalStoreWorldStmt []
      (.pair (.pair (.pair pBlkLoad pBlkUnpackArith) pBlkAddH) (.pair pBlkMul pBlkCarry)) eA { mem := mA }
    let rVal := evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat
    let acc0 := evalLimbs (eA 53).toNat (eA 54).toNat (eA 55).toNat (eA 56).toNat (eA 57).toNat
    limbsBounded (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat ∧
    evalLimbs (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat % poly1305Prime =
      ((acc0 + blkVal) * rVal) % poly1305Prime := by
  dsimp only
  have hsplit : evalStoreWorldStmt []
      (.pair (.pair (.pair pBlkLoad pBlkUnpackArith) pBlkAddH) (.pair pBlkMul pBlkCarry)) eA { mem := mA } =
      let pB1 := evalStoreWorldStmt [] pBlkLoad eA { mem := mA }
      let pB2 := evalStoreWorldStmt [] pBlkUnpackArith pB1.1 pB1.2
      let pB3 := evalStoreWorldStmt [] pBlkAddH pB2.1 pB2.2
      let pB4 := evalStoreWorldStmt [] pBlkMul pB3.1 pB3.2
      evalStoreWorldStmt [] pBlkCarry pB4.1 pB4.2 := by
    simp only [evalSW_pair_eq]
  rw [hsplit]; dsimp only
  let lo := readU64 mA (ctx + 48#64)
  let hi := readU64 mA (ctx + 48#64 + 8#64)
  let top : BitVec 64 := BitVec.zeroExtend 64 (mA (ctx + 48#64 + 16#64)).toBitVec
  have htopEq : top.toNat = (mA (ctx + 48#64 + 16#64)).toNat := bv64_u8_toNat _
  have hunp := unpack130_limbs_exact lo hi top (by rw [htopEq]; exact hATopLt)
  dsimp only at hunp
  rcases hunp with ⟨hb0, hb1, hb2, hb3, hb4, hbEval⟩
  have hB1 : evalStoreWorldStmt [] pBlkLoad eA { mem := mA } =
      (updateSlot (updateSlot (updateSlot eA 71 lo) 72 hi) 73 top, { mem := mA }) := by
    simp only [pBlkLoad, evalStoreWorldStmt, readLoadWidth, readU8Bv, hAInv.s28, hAInv.s4, hAInv.s9, hAInv.s13,
      BitVec.add_zero, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hB1Inv : PBaseInv ctx io op len (evalStoreWorldStmt [] pBlkLoad eA { mem := mA }).1 :=
    pBaseInv_preserved pBlkLoad (by decide) hAInv
  have hB1R : PRInv r0 r1 r2 r3 r4 (evalStoreWorldStmt [] pBlkLoad eA { mem := mA }).1 :=
    pRInv_preserved pBlkLoad (by decide) hAR
  have hB1H := evalSW_preserves_h_le (e := eA) (w := { mem := mA }) pBlkLoad (by decide)
  have h71 : (evalStoreWorldStmt [] pBlkLoad eA { mem := mA }).1 71 = lo := by rw [hB1]; rfl
  have h72 : (evalStoreWorldStmt [] pBlkLoad eA { mem := mA }).1 72 = hi := by rw [hB1]; rfl
  have h73 : (evalStoreWorldStmt [] pBlkLoad eA { mem := mA }).1 73 = top := by rw [hB1]; rfl
  generalize gpB1 : evalStoreWorldStmt [] pBlkLoad eA { mem := mA } = pB1 at hB1Inv hB1R hB1H h71 h72 h73
  rcases pB1 with ⟨eB1, wB1⟩; dsimp only at hB1Inv hB1R hB1H h71 h72 h73 ⊢
  have hB2Slots := pBlkUnpackArith_eval eB1 wB1 hB1Inv.s10 hB1Inv.s11 hB1Inv.s14 hB1Inv.s15 hB1Inv.s18 hB1Inv.s20 hB1Inv.s23
  dsimp only at hB2Slots
  rw [h71, h72, h73] at hB2Slots
  have hB2Inv : PBaseInv ctx io op len (evalStoreWorldStmt [] pBlkUnpackArith eB1 wB1).1 :=
    pBaseInv_preserved pBlkUnpackArith (by decide) hB1Inv
  have hB2R : PRInv r0 r1 r2 r3 r4 (evalStoreWorldStmt [] pBlkUnpackArith eB1 wB1).1 :=
    pRInv_preserved pBlkUnpackArith (by decide) hB1R
  have hB2H := evalSW_preserves_h_le (e := eB1) (w := wB1) pBlkUnpackArith (by decide)
  generalize gpB2 : evalStoreWorldStmt [] pBlkUnpackArith eB1 wB1 = pB2 at hB2Slots hB2Inv hB2R hB2H
  rcases pB2 with ⟨eB2, wB2⟩; dsimp only at hB2Slots hB2Inv hB2R hB2H ⊢
  rcases hB2Slots with ⟨h74, h76, h80, h82, h85⟩
  generalize gb0 : (lo &&& 0x3ffffff#64) = b0 at hb0 hbEval h74
  generalize gb1 : ((lo >>> 26) &&& 0x3ffffff#64) = b1 at hb1 hbEval h76
  generalize gb2 : (((lo >>> 52) ||| (hi <<< 12)) &&& 0x3ffffff#64) = b2 at hb2 hbEval h80
  generalize gb3 : ((hi >>> 14) &&& 0x3ffffff#64) = b3 at hb3 hbEval h82
  generalize gb4 : ((hi >>> 40) ||| (top <<< 24)) = b4 at hb4 hbEval h85
  have heB2H : eB2 53 = eA 53 ∧ eB2 54 = eA 54 ∧ eB2 55 = eA 55 ∧ eB2 56 = eA 56 ∧ eB2 57 = eA 57 :=
    ⟨hB2H.1.trans hB1H.1, hB2H.2.1.trans hB1H.2.1,
     hB2H.2.2.1.trans hB1H.2.2.1, hB2H.2.2.2.1.trans hB1H.2.2.2.1,
     hB2H.2.2.2.2.trans hB1H.2.2.2.2⟩
  generalize gh0 : eA 53 = h0 at hh heB2H ⊢
  generalize gh1 : eA 54 = h1 at hh heB2H ⊢
  generalize gh2 : eA 55 = h2 at hh heB2H ⊢
  generalize gh3 : eA 56 = h3 at hh heB2H ⊢
  generalize gh4 : eA 57 = h4 at hh heB2H ⊢
  have hB3Slots : let e3 := (evalStoreWorldStmt [] pBlkAddH eB2 wB2).1
      e3 53 = h0 + b0 ∧ e3 54 = h1 + b1 ∧ e3 55 = h2 + b2 ∧ e3 56 = h3 + b3 ∧ e3 57 = h4 + b4 := by
    simp only [pBlkAddH, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      heB2H.1, heB2H.2.1, heB2H.2.2.1, heB2H.2.2.2.1, heB2H.2.2.2.2, h74, h76, h80, h82, h85, and_self]
  have hB3Inv : PBaseInv ctx io op len (evalStoreWorldStmt [] pBlkAddH eB2 wB2).1 :=
    pBaseInv_preserved pBlkAddH (by decide) hB2Inv
  have hB3R : PRInv r0 r1 r2 r3 r4 (evalStoreWorldStmt [] pBlkAddH eB2 wB2).1 :=
    pRInv_preserved pBlkAddH (by decide) hB2R
  generalize gpB3 : evalStoreWorldStmt [] pBlkAddH eB2 wB2 = pB3 at hB3Slots hB3Inv hB3R
  rcases pB3 with ⟨eB3, wB3⟩; dsimp only at hB3Slots hB3Inv hB3R ⊢
  rcases hB3Slots with ⟨ha0, ha1, ha2, ha3, ha4⟩
  have hB4Slots := pBlkMul_eval eB3 wB3 hB3R
  dsimp only at hB4Slots; rw [ha0, ha1, ha2, ha3, ha4] at hB4Slots
  have hB4Inv : PBaseInv ctx io op len (evalStoreWorldStmt [] pBlkMul eB3 wB3).1 :=
    pBaseInv_preserved pBlkMul (by decide) hB3Inv
  generalize gpB4 : evalStoreWorldStmt [] pBlkMul eB3 wB3 = pB4 at hB4Slots hB4Inv
  rcases pB4 with ⟨eB4, wB4⟩; dsimp only at hB4Slots hB4Inv ⊢
  rcases hB4Slots with ⟨hd0, hd1, hd2, hd3, hd4⟩
  have hCarry := pBlkCarry_eval eB4 wB4 hB4Inv.s8 hB4Inv.s15 hB4Inv.s23
  dsimp only at hCarry; rw [hd0, hd1, hd2, hd3, hd4] at hCarry
  rcases hCarry with ⟨he53, he54, he55, he56, he57⟩
  have hstep := poly1305_limb_step_exact h0 h1 h2 h3 h4 b0 b1 b2 b3 b4 r0 r1 r2 r3 r4
    hh hb0 hb1 hb2 hb3 hb4 hr0 hr1 hr2 hr3 hr4
  dsimp only at hstep
  have hbMatch : evalLimbs b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat = blkVal := by
    rw [hbEval, htopEq, hAVal]
  rw [hbMatch] at hstep
  rw [he53, he54, he55, he56, he57]
  exact hstep

private theorem pBlockBody_spec {ctx io op len r0 r1 r2 r3 r4 : BitVec 64}
    {e : SlotEnv} {m0 m : Mem}
    (hinv : PBaseInv ctx io op len e)
    (hrInv : PRInv r0 r1 r2 r3 r4 e)
    (hr0 : r0.toNat < 2 ^ 26) (hr1 : r1.toNat < 2 ^ 26) (hr2 : r2.toNat < 2 ^ 26)
    (hr3 : r3.toNat < 2 ^ 26) (hr4 : r4.toNat < 2 ^ 20)
    (hdisj : DisjointSpan ctx 128 io 1024)
    (hlen : len.toNat ≤ 1024)
    (bi : Nat) (hbi : e 60 = BitVec.ofNat 64 bi) (hbiLt : 16 * bi < len.toNat)
    (hout : MemEqOutsideScratch ctx m m0)
    (hh : limbsBounded (e 53).toNat (e 54).toNat (e 55).toNat (e 56).toNat (e 57).toNat) :
    let res := evalStoreWorldStmt [] pBlockBody e { mem := m }
    let blen := min 16 (len.toNat - 16 * bi)
    let blk := readBytesMem m0 io (16 * bi) blen
    let rVal := evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat
    let acc0 := evalLimbs (e 53).toNat (e 54).toNat (e 55).toNat (e 56).toNat (e 57).toNat
    PBaseInv ctx io op len res.1 ∧
    PRInv r0 r1 r2 r3 r4 res.1 ∧
    MemEqOutsideScratch ctx res.2.mem m0 ∧
    limbsBounded (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat ∧
    evalLimbs (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat % poly1305Prime =
      ((acc0 + leBytesToNat (blk ++ [1])) * rVal) % poly1305Prime := by
  dsimp only
  have hBInv : PBaseInv ctx io op len (evalStoreWorldStmt [] pBlockBody e { mem := m }).1 :=
    pBaseInv_preserved pBlockBody (by decide) hinv
  have hBR : PRInv r0 r1 r2 r3 r4 (evalStoreWorldStmt [] pBlockBody e { mem := m }).1 :=
    pRInv_preserved pBlockBody (by decide) hrInv
  have hA := pBlockBody_partA_spec hinv hrInv hdisj hlen bi hbi hbiLt hout
  dsimp only at hA
  rcases hA with ⟨hAInv, hAR, hAH, hAOut, hAVal, hATopLt⟩
  have hBMem : (evalStoreWorldStmt [] pBlockBody e { mem := m }).2 =
      (evalStoreWorldStmt [] (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) e { mem := m }).2 := by
    unfold pBlockBody
    rw [evalSW_pair_eq]
    exact evalSW_preserves_mem (.pair (.pair (.pair pBlkLoad pBlkUnpackArith) pBlkAddH) (.pair pBlkMul pBlkCarry)) (by decide) _ _
  refine ⟨hBInv, hBR, by rw [hBMem]; exact hAOut, ?_⟩
  unfold pBlockBody
  rw [evalSW_pair_eq]
  generalize gpA : evalStoreWorldStmt [] (.pair (.pair pBlkZero pBlkLen) (.pair pBlkCopyLoop pBlkHiBit)) e { mem := m } = pA
    at hAInv hAR hAH hAVal hATopLt
  rcases pA with ⟨eA, ⟨mA⟩⟩; dsimp only at hAInv hAR hAH hAVal hATopLt ⊢
  have hhA : limbsBounded (eA 53).toNat (eA 54).toNat (eA 55).toNat (eA 56).toNat (eA 57).toNat := by
    rw [hAH.1, hAH.2.1, hAH.2.2.1, hAH.2.2.2.1, hAH.2.2.2.2]; exact hh
  have hB := pBlockBody_partB_spec hAInv hAR hr0 hr1 hr2 hr3 hr4 hhA hAVal hATopLt
  dsimp only at hB
  rw [hAH.1, hAH.2.1, hAH.2.2.1, hAH.2.2.2.1, hAH.2.2.2.2] at hB
  exact hB

private theorem poly1305Blocks_fuel_eq (xs : List Nat) (f1 f2 : Nat)
    (hf1 : (xs.length + 15) / 16 ≤ f1) (hf2 : (xs.length + 15) / 16 ≤ f2) :
    poly1305Blocks f1 xs = poly1305Blocks f2 xs := by
  induction f1 generalizing xs f2 with
  | zero =>
    cases xs with
    | nil => cases f2 <;> rfl
    | cons _ _ => simp at hf1; omega
  | succ k1 ih =>
    cases f2 with
    | zero =>
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hf2; omega
    | succ k2 =>
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [poly1305Blocks]
        congr 1
        apply ih
        · rw [List.length_drop]; simp at hf1 ⊢; omega
        · rw [List.length_drop]; simp at hf2 ⊢; omega

private theorem poly1305Loop_mod_congr (r a1 a2 : Nat) (blks : List (List Nat))
    (h : a1 % poly1305Prime = a2 % poly1305Prime) :
    poly1305Loop r a1 blks % poly1305Prime = poly1305Loop r a2 blks % poly1305Prime := by
  induction blks generalizing a1 a2 with
  | nil => exact h
  | cons blk rest ih =>
    simp only [poly1305Loop]
    apply ih
    have hadd : (a1 + leBytesToNat (blk ++ [1])) % poly1305Prime =
        (a2 + leBytesToNat (blk ++ [1])) % poly1305Prime := by
      rw [Nat.add_mod a1, Nat.add_mod a2, h]
    have hmul : ((a1 + leBytesToNat (blk ++ [1])) * r) % poly1305Prime =
        ((a2 + leBytesToNat (blk ++ [1])) * r) % poly1305Prime := by
      rw [Nat.mul_mod _ r, Nat.mul_mod _ r, hadd]
    rw [hmul]

private theorem poly1305Loop_lt_prime (r a : Nat) (blks : List (List Nat))
    (ha : a < poly1305Prime) :
    poly1305Loop r a blks < poly1305Prime := by
  induction blks generalizing a with
  | nil => exact ha
  | cons blk rest ih =>
    simp only [poly1305Loop]
    exact ih _ (Nat.mod_lt _ (by rw [poly1305Prime_eq]; omega))

private theorem evalSW_forLoop_eq (cntSlot itSlot : Nat) (body : StoreWorldStmt)
    (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.forLoop cntSlot itSlot body) e w =
      evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 itSlot (i + 1#64), w1))
        0 (e cntSlot).toNat (updateSlot e itSlot 0#64) w := rfl

private theorem evalSWForIter_body_succ (s : StoreWorldStmt) (it base k : Nat)
    (e : SlotEnv) (w : World) :
    evalSWForIter (fun i e0 w0 =>
        let (e1, w1) := evalStoreWorldStmt [] s e0 w0
        (updateSlot e1 it (i + 1#64), w1)) base (k + 1) e w =
      let p := evalStoreWorldStmt [] s e w
      evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] s e0 w0
          (updateSlot e1 it (i + 1#64), w1)) (base + 1) k
        (updateSlot p.1 it (BitVec.ofNat 64 base + 1#64)) p.2 := rfl

private theorem zero_lt_poly1305Prime : 0 < poly1305Prime := by
  rw [poly1305Prime_eq]; decide

private theorem pBlockLoop_blocks_cons (m0 : Mem) (io : BitVec 64) (len bi k : Nat)
    (hbiLt : 16 * bi < len) :
    poly1305Blocks (k + 1) (readBytesMem m0 io (16 * bi) (len - 16 * bi)) =
      readBytesMem m0 io (16 * bi) (min 16 (len - 16 * bi)) ::
        poly1305Blocks k (readBytesMem m0 io (16 * (bi + 1)) (len - 16 * (bi + 1))) := by
  have hremPos : len - 16 * bi = (len - 16 * bi - 1) + 1 := by omega
  have hne : readBytesMem m0 io (16 * bi) (len - 16 * bi) ≠ [] := by
    rw [hremPos]; simp [readBytesMem]
  cases hxs : readBytesMem m0 io (16 * bi) (len - 16 * bi) with
  | nil => exact absurd hxs hne
  | cons b bs =>
    have hstepB : poly1305Blocks (k + 1) (b :: bs) = (b :: bs).take 16 :: poly1305Blocks k ((b :: bs).drop 16) := rfl
    rw [hstepB, ← hxs]
    have hhd : (readBytesMem m0 io (16 * bi) (len - 16 * bi)).take 16 =
        readBytesMem m0 io (16 * bi) (min 16 (len - 16 * bi)) := by
      by_cases h16 : 16 ≤ len - 16 * bi
      · rw [readBytesMem_take m0 io (16 * bi) 16 (len - 16 * bi) h16]
        congr 1; omega
      · rw [List.take_of_length_le (by rw [readBytesMem_length]; omega)]
        congr 1; omega
    have htl : (readBytesMem m0 io (16 * bi) (len - 16 * bi)).drop 16 =
        readBytesMem m0 io (16 * (bi + 1)) (len - 16 * (bi + 1)) := by
      by_cases h16 : 16 ≤ len - 16 * bi
      · rw [readBytesMem_drop m0 io (16 * bi) 16 (len - 16 * bi) h16]
        have ha1 : 16 * bi + 16 = 16 * (bi + 1) := by omega
        have ha2 : len - 16 * bi - 16 = len - 16 * (bi + 1) := by omega
        rw [ha1, ha2]
      · rw [List.drop_of_length_le (by rw [readBytesMem_length]; omega)]
        have hz : len - 16 * (bi + 1) = 0 := by omega
        rw [hz]; rfl
    rw [hhd, htl]

private theorem pBlockLoop_step_arith (len bi k : Nat)
    (hlen : len ≤ 1024)
    (hk : k + 1 = (len - 16 * bi + 15) / 16)
    (hbiLt : 16 * bi < len) :
    k = (len - 16 * (bi + 1) + 15) / 16 ∧
    (k > 0 → 16 * (bi + 1) < len) ∧
    bi < 2 ^ 64 ∧ bi + 1 < 2 ^ 64 := by
  refine ⟨by omega, fun _ => by omega, by omega, by omega⟩

private theorem pBlockLoop_init_arith (len : Nat) :
    (len + 15) / 16 = (len - 16 * 0 + 15) / 16 ∧
    ((len + 15) / 16 > 0 → 16 * 0 < len) ∧
    (len + 15) / 16 ≤ len + 1 := by
  refine ⟨by omega, fun _ => by omega, by omega⟩

private theorem poly1305Loop_cons (r a : Nat) (blk : List Nat) (rest : List (List Nat)) :
    poly1305Loop r a (blk :: rest) =
      poly1305Loop r (((a + leBytesToNat (blk ++ [1])) * r) % poly1305Prime) rest := rfl

private theorem bv64_ofNat_add_one (bi : Nat) :
    BitVec.ofNat 64 bi + 1#64 = BitVec.ofNat 64 (bi + 1) :=
  (BitVec.ofNat_add bi 1).symm

private theorem pBlockLoop_iter_spec {ctx io op len r0 r1 r2 r3 r4 : BitVec 64}
    {m0 : Mem} (body : StoreWorldStmt)
    (hlen : len.toNat ≤ 1024)
    (hbodySpec : ∀ (bi : Nat) (ex : SlotEnv) (mx : Mem),
      PBaseInv ctx io op len ex →
      PRInv r0 r1 r2 r3 r4 ex →
      ex 60 = BitVec.ofNat 64 bi →
      16 * bi < len.toNat →
      MemEqOutsideScratch ctx mx m0 →
      limbsBounded (ex 53).toNat (ex 54).toNat (ex 55).toNat (ex 56).toNat (ex 57).toNat →
      let res := evalStoreWorldStmt [] body ex { mem := mx }
      let blen := min 16 (len.toNat - 16 * bi)
      let blk := readBytesMem m0 io (16 * bi) blen
      let rVal := evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat
      let acc0 := evalLimbs (ex 53).toNat (ex 54).toNat (ex 55).toNat (ex 56).toNat (ex 57).toNat
      PBaseInv ctx io op len res.1 ∧
      PRInv r0 r1 r2 r3 r4 res.1 ∧
      MemEqOutsideScratch ctx res.2.mem m0 ∧
      limbsBounded (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat ∧
      evalLimbs (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat % poly1305Prime =
        ((acc0 + leBytesToNat (blk ++ [1])) * rVal) % poly1305Prime) :
    ∀ (k bi : Nat) (ex : SlotEnv) (mx : Mem) (acc : Nat),
      k = (len.toNat - 16 * bi + 15) / 16 →
      (k > 0 → 16 * bi < len.toNat) →
      PBaseInv ctx io op len ex →
      PRInv r0 r1 r2 r3 r4 ex →
      ex 60 = BitVec.ofNat 64 bi →
      MemEqOutsideScratch ctx mx m0 →
      limbsBounded (ex 53).toNat (ex 54).toNat (ex 55).toNat (ex 56).toNat (ex 57).toNat →
      evalLimbs (ex 53).toNat (ex 54).toNat (ex 55).toNat (ex 56).toNat (ex 57).toNat % poly1305Prime = acc % poly1305Prime →
      let r := evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 60 (i + 1#64), w1)) bi k ex { mem := mx }
      PBaseInv ctx io op len r.1 ∧
      MemEqOutsideScratch ctx r.2.mem m0 ∧
      limbsBounded (r.1 53).toNat (r.1 54).toNat (r.1 55).toNat (r.1 56).toNat (r.1 57).toNat ∧
      evalLimbs (r.1 53).toNat (r.1 54).toNat (r.1 55).toNat (r.1 56).toNat (r.1 57).toNat % poly1305Prime =
        poly1305Loop (evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat) acc
          (poly1305Blocks k (readBytesMem m0 io (16 * bi) (len.toNat - 16 * bi))) % poly1305Prime := by
  let rVal := evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat
  intro k
  induction k with
  | zero =>
    intro bi ex mx acc _ _ hinvx _ _ houtx hhx hacc
    exact ⟨hinvx, houtx, hhx, hacc⟩
  | succ k ih =>
    intro bi ex mx acc hk hlt hinvx hrInvx h60x houtx hhx hacc
    dsimp only
    rw [evalSWForIter_body_succ]
    have hbiLt : 16 * bi < len.toNat := hlt (Nat.succ_pos k)
    have hstepA := pBlockLoop_step_arith len.toNat bi k hlen hk hbiLt
    have hbody := hbodySpec bi ex mx hinvx hrInvx h60x hbiLt houtx hhx
    dsimp only at hbody
    rcases hbody with ⟨hbInv, hbR, hbOut, hbLimbs, hbEq⟩
    generalize gpB : evalStoreWorldStmt [] body ex { mem := mx } = pB at hbInv hbR hbOut hbLimbs hbEq ⊢
    rcases pB with ⟨e1, ⟨m1⟩⟩
    dsimp only at hbInv hbR hbOut hbLimbs hbEq ⊢
    let e1' := updateSlot e1 60 (BitVec.ofNat 64 bi + 1#64)
    have hinv' : PBaseInv ctx io op len e1' := pBaseInv_update_gt (by decide) hbInv
    have hr' : PRInv r0 r1 r2 r3 r4 e1' := pRInv_update_gt (by decide) hbR
    have h60' : e1' 60 = BitVec.ofNat 64 (bi + 1) := by
      dsimp only [e1']; rw [updateSlot_eq, bv64_ofNat_add_one]
    have he1H : e1' 53 = e1 53 ∧ e1' 54 = e1 54 ∧ e1' 55 = e1 55 ∧ e1' 56 = e1 56 ∧ e1' 57 = e1 57 :=
      ⟨updateSlot_ne (by decide), updateSlot_ne (by decide), updateSlot_ne (by decide),
       updateSlot_ne (by decide), updateSlot_ne (by decide)⟩
    let blen := min 16 (len.toNat - 16 * bi)
    let blk := readBytesMem m0 io (16 * bi) blen
    let acc' := ((acc + leBytesToNat (blk ++ [1])) * rVal) % poly1305Prime
    have hacc' : evalLimbs (e1' 53).toNat (e1' 54).toNat (e1' 55).toNat (e1' 56).toNat (e1' 57).toNat % poly1305Prime =
        acc' % poly1305Prime := by
      rw [he1H.1, he1H.2.1, he1H.2.2.1, he1H.2.2.2.1, he1H.2.2.2.2, hbEq]
      dsimp only [acc']
      rw [Nat.mod_mod, Nat.mul_mod _ rVal, Nat.mul_mod (acc + _) rVal,
          Nat.add_mod _ (leBytesToNat _), Nat.add_mod acc (leBytesToNat _), hacc]
    have hstep := ih (bi + 1) e1' m1 acc' hstepA.1 hstepA.2.1 hinv' hr' h60' hbOut
      (by rw [he1H.1, he1H.2.1, he1H.2.2.1, he1H.2.2.2.1, he1H.2.2.2.2]; exact hbLimbs) hacc'
    dsimp only at hstep
    rcases hstep with ⟨hs1, hs2, hs3, hs4⟩
    have hblkCons := pBlockLoop_blocks_cons m0 io len.toNat bi k hbiLt
    have hloopUnfold : poly1305Loop rVal acc (poly1305Blocks (k + 1) (readBytesMem m0 io (16 * bi) (len.toNat - 16 * bi))) =
        poly1305Loop rVal acc' (poly1305Blocks k (readBytesMem m0 io (16 * (bi + 1)) (len.toNat - 16 * (bi + 1)))) := by
      rw [hblkCons, poly1305Loop_cons]
    exact ⟨hs1, hs2, hs3,
      hs4.trans (congrArg (· % poly1305Prime) hloopUnfold.symm)⟩

private theorem pBlockLoop_def : pBlockLoop = .forLoop 59 60 pBlockBody := rfl

private theorem pBlockLoop_spec {ctx io op len r0 r1 r2 r3 r4 : BitVec 64}
    {e : SlotEnv} (m0 : Mem)
    (hinv : PBaseInv ctx io op len e)
    (hrInv : PRInv r0 r1 r2 r3 r4 e)
    (hr0 : r0.toNat < 2 ^ 26) (hr1 : r1.toNat < 2 ^ 26) (hr2 : r2.toNat < 2 ^ 26)
    (hr3 : r3.toNat < 2 ^ 26) (hr4 : r4.toNat < 2 ^ 20)
    (hdisj : DisjointSpan ctx 128 io 1024)
    (hlen : len.toNat ≤ 1024)
    (h59 : (e 59).toNat = (len.toNat + 15) / 16)
    (h53 : e 53 = 0#64) (h54 : e 54 = 0#64) (h55 : e 55 = 0#64) (h56 : e 56 = 0#64) (h57 : e 57 = 0#64) :
    let res := evalStoreWorldStmt [] pBlockLoop e { mem := m0 }
    let msg := readBytesMem m0 io 0 len.toNat
    let rVal := evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat
    PBaseInv ctx io op len res.1 ∧
    MemEqOutsideScratch ctx res.2.mem m0 ∧
    limbsBounded (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat ∧
    evalLimbs (res.1 53).toNat (res.1 54).toNat (res.1 55).toNat (res.1 56).toNat (res.1 57).toNat % poly1305Prime =
      poly1305Loop rVal 0 (poly1305Blocks (msg.length + 1) msg) := by
  let rVal := evalLimbs r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat
  have hinitA := pBlockLoop_init_arith len.toNat
  rw [show evalStoreWorldStmt [] pBlockLoop e { mem := m0 } =
      evalSWForIter (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] pBlockBody e0 w0
          (updateSlot e1 60 (i + 1#64), w1)) 0 ((len.toNat + 15) / 16) (updateSlot e 60 0#64) { mem := m0 } by
    rw [pBlockLoop_def, evalSW_forLoop_eq, h59]]
  have hrun := pBlockLoop_iter_spec (m0 := m0) pBlockBody hlen
    (fun bi ex mx hinvx hrInvx h60x hbiLt houtx hhx =>
      pBlockBody_spec hinvx hrInvx hr0 hr1 hr2 hr3 hr4 hdisj hlen bi h60x hbiLt houtx hhx)
    ((len.toNat + 15) / 16) 0 (updateSlot e 60 0#64) m0 0 hinitA.1 hinitA.2.1
    (pBaseInv_update_gt (by decide) hinv)
    (pRInv_update_gt (by decide) hrInv)
    updateSlot_eq
    (memEqOutsideScratch_refl ctx m0)
    (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h53, h54, h55, h56, h57]
        unfold limbsBounded; decide)
    (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h53, h54, h55, h56, h57]
        unfold evalLimbs; rfl)
  dsimp only
  have hfuel : poly1305Blocks ((len.toNat + 15) / 16) (readBytesMem m0 io 0 len.toNat) =
      poly1305Blocks ((readBytesMem m0 io 0 len.toNat).length + 1) (readBytesMem m0 io 0 len.toNat) :=
    poly1305Blocks_fuel_eq _ _ _ (by rw [readBytesMem_length]; exact Nat.le_refl _)
      (by rw [readBytesMem_length]; exact hinitA.2.2)
  have hltP : poly1305Loop rVal 0 (poly1305Blocks ((readBytesMem m0 io 0 len.toNat).length + 1) (readBytesMem m0 io 0 len.toNat)) <
      poly1305Prime :=
    poly1305Loop_lt_prime _ 0 _ zero_lt_poly1305Prime
  have hfinalRhs :
      poly1305Loop rVal 0 (poly1305Blocks ((len.toNat + 15) / 16) (readBytesMem m0 io (16 * 0) (len.toNat - 16 * 0))) % poly1305Prime =
      poly1305Loop rVal 0 (poly1305Blocks ((readBytesMem m0 io 0 len.toNat).length + 1) (readBytesMem m0 io 0 len.toNat)) := by
    simp only [Nat.mul_zero, Nat.sub_zero]
    rw [hfuel, Nat.mod_eq_of_lt hltP]
  dsimp only at hrun
  rcases hrun with ⟨hrun1, hrun2, hrun3, hfinal⟩
  exact ⟨hrun1, hrun2, hrun3, hfinal.trans hfinalRhs⟩

/-! ### Finalization (`pFinalCarry`, `pFinalG`, `pFinalSelect`, `pFinalPackAddS`, `pTagOut`) & Full `evalStoreWorldProg` Specs -/

private theorem pFinalCarry_eval (e : SlotEnv) (w : World)
    (hs8 : e 8 = 5#64) (hs15 : e 15 = 26#64) (hs23 : e 23 = 0x3ffffff#64) :
    let h0 := e 53; let h1 := e 54; let h2 := e 55; let h3 := e 56; let h4 := e 57
    let fc1 := h1 >>> 26; let h1a := h1 &&& 0x3ffffff#64
    let h2a := h2 + fc1; let fc2 := h2a >>> 26; let h2b := h2a &&& 0x3ffffff#64
    let h3a := h3 + fc2; let fc3 := h3a >>> 26; let h3b := h3a &&& 0x3ffffff#64
    let h4a := h4 + fc3; let fc4 := h4a >>> 26; let h4b := h4a &&& 0x3ffffff#64
    let h0a := h0 + fc4 * 5#64; let fc0 := h0a >>> 26; let h0b := h0a &&& 0x3ffffff#64
    let h1b := h1a + fc0
    let res := (evalStoreWorldStmt [] pFinalCarry e w).1
    res 53 = h0b ∧ res 54 = h1b ∧ res 55 = h2b ∧ res 56 = h3b ∧ res 57 = h4b := by
  dsimp only
  unfold pFinalCarry
  rw [evalSW_pair_eq,
      evalSW_pair_eq (a := .pair (.pair (.binOp .shr 143 54 15) (.binOp .band 54 54 23))
                                 (.pair (.binOp .add 55 55 143) (.binOp .shr 144 55 15)))]
  have hq1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .shr 143 54 15) (.binOp .band 54 54 23))
               (.pair (.binOp .add 55 55 143) (.binOp .shr 144 55 15))) e w).1
      e1 8 = 5#64 ∧ e1 15 = 26#64 ∧ e1 23 = 0x3ffffff#64 ∧
      e1 53 = e 53 ∧ e1 54 = (e 54 &&& 0x3ffffff#64) ∧
      e1 55 = (e 55 + (e 54 >>> 26)) ∧ e1 56 = e 56 ∧ e1 57 = e 57 ∧
      e1 144 = ((e 55 + (e 54 >>> 26)) >>> 26) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs8, hs15, hs23]
    exact ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial, trivial, rfl⟩
  generalize gq1 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .shr 143 54 15) (.binOp .band 54 54 23))
           (.pair (.binOp .add 55 55 143) (.binOp .shr 144 55 15))) e w = q1 at hq1
  rcases q1 with ⟨e1, w1⟩; dsimp only at hq1 ⊢
  rcases hq1 with ⟨q1_8, q1_15, q1_23, q1_53, q1_54, q1_55, q1_56, q1_57, q1_144⟩
  have hq2 :
      let e2 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 55 55 23) (.binOp .add 56 56 144))
               (.pair (.binOp .shr 145 56 15) (.binOp .band 56 56 23))) e1 w1).1
      e2 8 = 5#64 ∧ e2 15 = 26#64 ∧ e2 23 = 0x3ffffff#64 ∧
      e2 53 = e 53 ∧ e2 54 = (e 54 &&& 0x3ffffff#64) ∧
      e2 55 = ((e 55 + (e 54 >>> 26)) &&& 0x3ffffff#64) ∧
      e2 56 = ((e 56 + ((e 55 + (e 54 >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e2 57 = e 57 ∧
      e2 145 = ((e 56 + ((e 55 + (e 54 >>> 26)) >>> 26)) >>> 26) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q1_8, q1_15, q1_23, q1_53, q1_54, q1_55, q1_56, q1_57, q1_144]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
  generalize gq2 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 55 55 23) (.binOp .add 56 56 144))
           (.pair (.binOp .shr 145 56 15) (.binOp .band 56 56 23))) e1 w1 = q2 at hq2
  rcases q2 with ⟨e2, w2⟩; dsimp only at hq2 ⊢
  rcases hq2 with ⟨q2_8, q2_15, q2_23, q2_53, q2_54, q2_55, q2_56, q2_57, q2_145⟩
  rw [evalSW_pair_eq]
  have hq3 :
      let e3 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .add 57 57 145) (.binOp .shr 146 57 15))
               (.pair (.binOp .band 57 57 23) (.binOp .mul 147 146 8))) e2 w2).1
      e3 15 = 26#64 ∧ e3 23 = 0x3ffffff#64 ∧
      e3 53 = e 53 ∧ e3 54 = (e 54 &&& 0x3ffffff#64) ∧
      e3 55 = ((e 55 + (e 54 >>> 26)) &&& 0x3ffffff#64) ∧
      e3 56 = ((e 56 + ((e 55 + (e 54 >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 57 = ((e 57 + ((e 56 + ((e 55 + (e 54 >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 147 = (((e 57 + ((e 56 + ((e 55 + (e 54 >>> 26)) >>> 26)) >>> 26)) >>> 26) * 5#64) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q2_8, q2_15, q2_23, q2_53, q2_54, q2_55, q2_56, q2_57, q2_145]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
  generalize gq3 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .add 57 57 145) (.binOp .shr 146 57 15))
           (.pair (.binOp .band 57 57 23) (.binOp .mul 147 146 8))) e2 w2 = q3 at hq3
  rcases q3 with ⟨e3, w3⟩; dsimp only at hq3 ⊢
  rcases hq3 with ⟨q3_15, q3_23, q3_53, q3_54, q3_55, q3_56, q3_57, q3_147⟩
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    q3_15, q3_23, q3_53, q3_54, q3_55, q3_56, q3_57, q3_147]
  exact ⟨trivial, rfl, trivial, trivial, trivial⟩

private theorem pFinalG_eval (e : SlotEnv) (w : World)
    (hs4 : e 4 = 0#64) (hs8 : e 8 = 5#64) (hs15 : e 15 = 26#64)
    (hs23 : e 23 = 0x3ffffff#64) (hs24 : e 24 = 0xffffffffffffffff#64) :
    let h0b := e 53; let h1b := e 54; let h2b := e 55; let h3b := e 56; let h4b := e 57
    let g0r := h0b + 5#64; let gc0 := g0r >>> 26; let g0 := g0r &&& 0x3ffffff#64
    let g1r := h1b + gc0;  let gc1 := g1r >>> 26; let g1 := g1r &&& 0x3ffffff#64
    let g2r := h2b + gc1;  let gc2 := g2r >>> 26; let g2 := g2r &&& 0x3ffffff#64
    let g3r := h3b + gc2;  let gc3 := g3r >>> 26; let g3 := g3r &&& 0x3ffffff#64
    let g4r := h4b + gc3;  let useG := g4r >>> 26; let g4 := g4r &&& 0x3ffffff#64
    let mask := 0#64 - useG
    let nmask := mask ^^^ 0xffffffffffffffff#64
    let res := (evalStoreWorldStmt [] pFinalG e w).1
    res 151 = g0 ∧ res 154 = g1 ∧ res 157 = g2 ∧ res 160 = g3 ∧ res 163 = g4 ∧
    res 164 = mask ∧ res 165 = nmask := by
  dsimp only
  unfold pFinalG
  rw [evalSW_pair_eq,
      evalSW_pair_eq (a := .pair (.pair (.binOp .add 149 53 8) (.binOp .shr 150 149 15))
                                 (.pair (.binOp .band 151 149 23) (.binOp .add 152 54 150)))]
  have hq1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .add 149 53 8) (.binOp .shr 150 149 15))
               (.pair (.binOp .band 151 149 23) (.binOp .add 152 54 150))) e w).1
      e1 4 = 0#64 ∧ e1 15 = 26#64 ∧ e1 23 = 0x3ffffff#64 ∧ e1 24 = 0xffffffffffffffff#64 ∧
      e1 55 = e 55 ∧ e1 56 = e 56 ∧ e1 57 = e 57 ∧
      e1 151 = ((e 53 + 5#64) &&& 0x3ffffff#64) ∧
      e1 152 = (e 54 + ((e 53 + 5#64) >>> 26)) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs4, hs8, hs15, hs23, hs24]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
  generalize gq1 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .add 149 53 8) (.binOp .shr 150 149 15))
           (.pair (.binOp .band 151 149 23) (.binOp .add 152 54 150))) e w = q1 at hq1
  rcases q1 with ⟨e1, w1⟩; dsimp only at hq1 ⊢
  rcases hq1 with ⟨q1_4, q1_15, q1_23, q1_24, q1_55, q1_56, q1_57, q1_151, q1_152⟩
  have hq2 :
      let e2 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .shr 153 152 15) (.binOp .band 154 152 23))
               (.pair (.binOp .add 155 55 153) (.binOp .shr 156 155 15))) e1 w1).1
      e2 4 = 0#64 ∧ e2 15 = 26#64 ∧ e2 23 = 0x3ffffff#64 ∧ e2 24 = 0xffffffffffffffff#64 ∧
      e2 56 = e 56 ∧ e2 57 = e 57 ∧
      e2 151 = ((e 53 + 5#64) &&& 0x3ffffff#64) ∧
      e2 154 = ((e 54 + ((e 53 + 5#64) >>> 26)) &&& 0x3ffffff#64) ∧
      e2 155 = (e 55 + ((e 54 + ((e 53 + 5#64) >>> 26)) >>> 26)) ∧
      e2 156 = ((e 55 + ((e 54 + ((e 53 + 5#64) >>> 26)) >>> 26)) >>> 26) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q1_4, q1_15, q1_23, q1_24, q1_55, q1_56, q1_57, q1_151, q1_152]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, rfl⟩
  generalize gq2 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .shr 153 152 15) (.binOp .band 154 152 23))
           (.pair (.binOp .add 155 55 153) (.binOp .shr 156 155 15))) e1 w1 = q2 at hq2
  rcases q2 with ⟨e2, w2⟩; dsimp only at hq2 ⊢
  rcases hq2 with ⟨q2_4, q2_15, q2_23, q2_24, q2_56, q2_57, q2_151, q2_154, q2_155, q2_156⟩
  rw [evalSW_pair_eq]
  have hq3 :
      let e3 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 157 155 23) (.binOp .add 158 56 156))
               (.pair (.binOp .shr 159 158 15) (.binOp .band 160 158 23))) e2 w2).1
      e3 4 = 0#64 ∧ e3 15 = 26#64 ∧ e3 23 = 0x3ffffff#64 ∧ e3 24 = 0xffffffffffffffff#64 ∧
      e3 57 = e 57 ∧
      e3 151 = ((e 53 + 5#64) &&& 0x3ffffff#64) ∧
      e3 154 = ((e 54 + ((e 53 + 5#64) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 157 = ((e 55 + ((e 54 + ((e 53 + 5#64) >>> 26)) >>> 26)) &&& 0x3ffffff#64) ∧
      e3 159 = ((e 56 + ((e 55 + ((e 54 + ((e 53 + 5#64) >>> 26)) >>> 26)) >>> 26)) >>> 26) ∧
      e3 160 = ((e 56 + ((e 55 + ((e 54 + ((e 53 + 5#64) >>> 26)) >>> 26)) >>> 26)) &&& 0x3ffffff#64) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q2_4, q2_15, q2_23, q2_24, q2_56, q2_57, q2_151, q2_154, q2_155, q2_156]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
  generalize gq3 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 157 155 23) (.binOp .add 158 56 156))
           (.pair (.binOp .shr 159 158 15) (.binOp .band 160 158 23))) e2 w2 = q3 at hq3
  rcases q3 with ⟨e3, w3⟩; dsimp only at hq3 ⊢
  rcases hq3 with ⟨q3_4, q3_15, q3_23, q3_24, q3_57, q3_151, q3_154, q3_157, q3_159, q3_160⟩
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    q3_4, q3_15, q3_23, q3_24, q3_57, q3_151, q3_154, q3_157, q3_159, q3_160]
  exact ⟨trivial, trivial, trivial, trivial, trivial, rfl, rfl⟩

private theorem pFinalSelect_eval (e : SlotEnv) (w : World) :
    let res := (evalStoreWorldStmt [] pFinalSelect e w).1
    res 168 = ((e 53 &&& e 165) ||| (e 151 &&& e 164)) ∧
    res 171 = ((e 54 &&& e 165) ||| (e 154 &&& e 164)) ∧
    res 174 = ((e 55 &&& e 165) ||| (e 157 &&& e 164)) ∧
    res 177 = ((e 56 &&& e 165) ||| (e 160 &&& e 164)) ∧
    res 180 = ((e 57 &&& e 165) ||| (e 163 &&& e 164)) := by
  dsimp only
  unfold pFinalSelect
  rw [evalSW_pair_eq,
      evalSW_pair_eq (a := .pair (.binOp .band 166 53 165) (.pair (.binOp .band 167 151 164) (.binOp .bor 168 166 167)))]
  have hq1 :
      let e1 := (evalStoreWorldStmt []
        (.pair (.binOp .band 166 53 165) (.pair (.binOp .band 167 151 164) (.binOp .bor 168 166 167))) e w).1
      e1 54 = e 54 ∧ e1 55 = e 55 ∧ e1 56 = e 56 ∧ e1 57 = e 57 ∧
      e1 154 = e 154 ∧ e1 157 = e 157 ∧ e1 160 = e 160 ∧ e1 163 = e 163 ∧
      e1 164 = e 164 ∧ e1 165 = e 165 ∧
      e1 168 = ((e 53 &&& e 165) ||| (e 151 &&& e 164)) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, and_self]
  generalize gq1 : evalStoreWorldStmt []
    (.pair (.binOp .band 166 53 165) (.pair (.binOp .band 167 151 164) (.binOp .bor 168 166 167))) e w = q1 at hq1
  rcases q1 with ⟨e1, w1⟩; dsimp only at hq1 ⊢
  rcases hq1 with ⟨q1_54, q1_55, q1_56, q1_57, q1_154, q1_157, q1_160, q1_163, q1_164, q1_165, q1_168⟩
  have hq2 :
      let e2 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 169 54 165) (.binOp .band 170 154 164))
               (.pair (.binOp .bor 171 169 170) (.binOp .band 172 55 165))) e1 w1).1
      e2 56 = e 56 ∧ e2 57 = e 57 ∧
      e2 157 = e 157 ∧ e2 160 = e 160 ∧ e2 163 = e 163 ∧
      e2 164 = e 164 ∧ e2 165 = e 165 ∧
      e2 168 = ((e 53 &&& e 165) ||| (e 151 &&& e 164)) ∧
      e2 171 = ((e 54 &&& e 165) ||| (e 154 &&& e 164)) ∧
      e2 172 = (e 55 &&& e 165) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q1_54, q1_55, q1_56, q1_57, q1_154, q1_157, q1_160, q1_163, q1_164, q1_165, q1_168, and_self]
  generalize gq2 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 169 54 165) (.binOp .band 170 154 164))
           (.pair (.binOp .bor 171 169 170) (.binOp .band 172 55 165))) e1 w1 = q2 at hq2
  rcases q2 with ⟨e2, w2⟩; dsimp only at hq2 ⊢
  rcases hq2 with ⟨q2_56, q2_57, q2_157, q2_160, q2_163, q2_164, q2_165, q2_168, q2_171, q2_172⟩
  rw [evalSW_pair_eq]
  have hq3 :
      let e3 := (evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 173 157 164) (.binOp .bor 174 172 173))
               (.pair (.binOp .band 175 56 165) (.binOp .band 176 160 164))) e2 w2).1
      e3 57 = e 57 ∧ e3 163 = e 163 ∧ e3 164 = e 164 ∧ e3 165 = e 165 ∧
      e3 168 = ((e 53 &&& e 165) ||| (e 151 &&& e 164)) ∧
      e3 171 = ((e 54 &&& e 165) ||| (e 154 &&& e 164)) ∧
      e3 174 = ((e 55 &&& e 165) ||| (e 157 &&& e 164)) ∧
      e3 175 = (e 56 &&& e 165) ∧ e3 176 = (e 160 &&& e 164) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      q2_56, q2_57, q2_157, q2_160, q2_163, q2_164, q2_165, q2_168, q2_171, q2_172, and_self]
  generalize gq3 : evalStoreWorldStmt []
    (.pair (.pair (.binOp .band 173 157 164) (.binOp .bor 174 172 173))
           (.pair (.binOp .band 175 56 165) (.binOp .band 176 160 164))) e2 w2 = q3 at hq3
  rcases q3 with ⟨e3, w3⟩; dsimp only at hq3 ⊢
  rcases hq3 with ⟨q3_57, q3_163, q3_164, q3_165, q3_168, q3_171, q3_174, q3_175, q3_176⟩
  simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    q3_57, q3_163, q3_164, q3_165, q3_168, q3_171, q3_174, q3_175, q3_176, and_self]

private theorem pFinalPackAddS_eval {ctx io op len : BitVec 64} (e : SlotEnv) (m : Mem)
    (hinv : PBaseInv ctx io op len e)
    (fh0 fh1 fh2 fh3 fh4 : BitVec 64)
    (h168 : e 168 = fh0) (h171 : e 171 = fh1) (h174 : e 174 = fh2)
    (h177 : e 177 = fh3) (h180 : e 180 = fh4) :
    let tLo := fh0 ||| (fh1 <<< 26) ||| (fh2 <<< 52)
    let tHi := (fh2 >>> 12) ||| (fh3 <<< 14) ||| (fh4 <<< 40)
    let sLo := readU64 m (ctx + 16#64)
    let sHi := readU64 m (ctx + 24#64)
    let res := (evalStoreWorldStmt [] pFinalPackAddS e { mem := m }).1
    res 192 = tLo + sLo ∧
    res 195 = (tHi + sHi) + (if BitVec.ult (tLo + sLo) tLo then 1#64 else 0#64) := by
  dsimp only
  unfold pFinalPackAddS
  rw [evalSW_pair_eq, evalSW_pair_eq]
  have hp4 : let e4 := (evalStoreWorldStmt [] pFinalPack e { mem := m }).1
      e4 184 = (fh0 ||| (fh1 <<< 26) ||| (fh2 <<< 52)) ∧
      e4 189 = ((fh2 >>> 12) ||| (fh3 <<< 14) ||| (fh4 <<< 40)) := by
    dsimp only; unfold pFinalPack; rw [evalSW_pair_eq]
    have h4a :
        let e4a := (evalStoreWorldStmt []
          (.pair (.pair (.binOp .shl 181 171 15) (.binOp .shl 182 174 20))
                 (.pair (.binOp .bor 183 168 181) (.binOp .bor 184 183 182))) e { mem := m }).1
        e4a 10 = 12#64 ∧ e4a 11 = 14#64 ∧ e4a 18 = 40#64 ∧
        e4a 174 = fh2 ∧ e4a 177 = fh3 ∧ e4a 180 = fh4 ∧
        e4a 184 = (fh0 ||| (fh1 <<< 26) ||| (fh2 <<< 52)) := by
      simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        h168, h171, h174, h177, h180, hinv.s15, hinv.s20, hinv.s10, hinv.s11, hinv.s18]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩
    generalize g4a : evalStoreWorldStmt []
      (.pair (.pair (.binOp .shl 181 171 15) (.binOp .shl 182 174 20))
             (.pair (.binOp .bor 183 168 181) (.binOp .bor 184 183 182))) e { mem := m } = p4a at h4a
    rcases p4a with ⟨e4a, w4a⟩; dsimp only at h4a ⊢
    rcases h4a with ⟨a10, a11, a18, a174, a177, a180, a184⟩
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      a10, a11, a18, a174, a177, a180, a184]
    exact ⟨trivial, rfl⟩
  have hinv4 := pBaseInv_preserved pFinalPack (by decide) (w := { mem := m }) hinv
  have hmem4 := evalSW_preserves_mem pFinalPack (by decide) e { mem := m }
  generalize gp4 : evalStoreWorldStmt [] pFinalPack e { mem := m } = p4 at hp4 hinv4 hmem4
  rcases p4 with ⟨e4, w4⟩; dsimp only at hp4 hinv4 hmem4 ⊢
  rcases hp4 with ⟨h4_184, h4_189⟩
  have hp5 : let e5 := (evalStoreWorldStmt [] pFinalLoadS e4 w4).1
      e5 184 = (fh0 ||| (fh1 <<< 26) ||| (fh2 <<< 52)) ∧
      e5 189 = ((fh2 >>> 12) ||| (fh3 <<< 14) ||| (fh4 <<< 40)) ∧
      e5 190 = readU64 m (ctx + 16#64) ∧
      e5 191 = readU64 m (ctx + 24#64) := by
    rw [hmem4]
    simp only [pFinalLoadS, evalStoreWorldStmt, readLoadWidth, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hinv4.s0, hinv4.s13, hinv4.s14, h4_184, h4_189,
      and_self]
  generalize gp5 : evalStoreWorldStmt [] pFinalLoadS e4 w4 = p5 at hp5
  rcases p5 with ⟨e5, w5⟩; dsimp only at hp5 ⊢
  rcases hp5 with ⟨h5_184, h5_189, h5_190, h5_191⟩
  simp only [pFinalAddS, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h5_184, h5_189, h5_190, h5_191, and_self]

private theorem readS_eq_leBytesToNat (ctx : BitVec 64) (m m0 : Mem)
    (hout : MemEqOutsideScratch ctx m m0) :
    (readU64 m (ctx + 16#64)).toNat + (readU64 m (ctx + 24#64)).toNat * 2 ^ 64 =
      leBytesToNat (readBytesMem m0 ctx 16 16) := by
  have hs1 : readU64 m (ctx + 16#64) = readU64 m0 (ctx + 16#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [readU64_toNat_eq_leBytesToNat, readU64_toNat_eq_leBytesToNat]
    congr 1; apply readBytesMem_congr; intro j hj
    rw [bv64_add_ofNat_assoc]; simp only [Nat.zero_add]
    exact memEqOutsideScratch_preserves_ctx48 hout (16 + j) (by omega)
  have hs2 : readU64 m (ctx + 24#64) = readU64 m0 (ctx + 16#64 + 8#64) := by
    have h24 : ctx + 24#64 = ctx + 16#64 + 8#64 := (bv64_add_ofNat_assoc ctx 16 8).symm
    rw [h24]
    apply BitVec.eq_of_toNat_eq
    rw [readU64_toNat_eq_leBytesToNat, readU64_toNat_eq_leBytesToNat]
    congr 1; apply readBytesMem_congr; intro j hj
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; simp only [Nat.zero_add]
    rw [show 16 + (8 + j) = 24 + j by omega]
    exact memEqOutsideScratch_preserves_ctx48 hout (24 + j) (by omega)
  rw [hs1, hs2, readU64_pair_toNat_eq_leBytesToNat]
  congr 1
  have hgen : ∀ k off, readBytesMem m0 (ctx + 16#64) off k = readBytesMem m0 ctx (16 + off) k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro off; simp only [readBytesMem]
      rw [show ctx + 16#64 + BitVec.ofNat 64 off = ctx + BitVec.ofNat 64 (16 + off) from
            bv64_add_ofNat_assoc ctx 16 off, ih (off + 1), show 16 + (off + 1) = 16 + off + 1 by omega]
  exact hgen 16 0

private theorem pFinalLeft_spec {ctx io op len : BitVec 64} {e : SlotEnv} {w : World}
    (hinv : PBaseInv ctx io op len e) :
    let h0 := e 53; let h1 := e 54; let h2 := e 55; let h3 := e 56; let h4 := e 57
    let fc1 := h1 >>> 26; let h1a := h1 &&& 0x3ffffff#64
    let h2a := h2 + fc1; let fc2 := h2a >>> 26; let h2b := h2a &&& 0x3ffffff#64
    let h3a := h3 + fc2; let fc3 := h3a >>> 26; let h3b := h3a &&& 0x3ffffff#64
    let h4a := h4 + fc3; let fc4 := h4a >>> 26; let h4b := h4a &&& 0x3ffffff#64
    let h0a := h0 + fc4 * 5#64; let fc0 := h0a >>> 26; let h0b := h0a &&& 0x3ffffff#64
    let h1b := h1a + fc0
    let g0r := h0b + 5#64; let gc0 := g0r >>> 26; let g0 := g0r &&& 0x3ffffff#64
    let g1r := h1b + gc0;  let gc1 := g1r >>> 26; let g1 := g1r &&& 0x3ffffff#64
    let g2r := h2b + gc1;  let gc2 := g2r >>> 26; let g2 := g2r &&& 0x3ffffff#64
    let g3r := h3b + gc2;  let gc3 := g3r >>> 26; let g3 := g3r &&& 0x3ffffff#64
    let g4r := h4b + gc3;  let useG := g4r >>> 26; let g4 := g4r &&& 0x3ffffff#64
    let mask := 0#64 - useG
    let nmask := mask ^^^ 0xffffffffffffffff#64
    let p2 := evalStoreWorldStmt [] (.pair pFinalCarry pFinalG) e w
    PBaseInv ctx io op len p2.1 ∧
    p2.2 = w ∧
    p2.1 53 = h0b ∧ p2.1 54 = h1b ∧ p2.1 55 = h2b ∧ p2.1 56 = h3b ∧ p2.1 57 = h4b ∧
    p2.1 151 = g0 ∧ p2.1 154 = g1 ∧ p2.1 157 = g2 ∧ p2.1 160 = g3 ∧ p2.1 163 = g4 ∧
    p2.1 164 = mask ∧ p2.1 165 = nmask := by
  dsimp only
  rw [evalSW_pair_eq]
  have hp1 := pFinalCarry_eval e w hinv.s8 hinv.s15 hinv.s23
  dsimp only at hp1
  have hinv1 := pBaseInv_preserved pFinalCarry (by decide) (w := w) hinv
  have hmem1 := evalSW_preserves_mem pFinalCarry (by decide) e w
  generalize gp1 : evalStoreWorldStmt [] pFinalCarry e w = p1 at hp1 hinv1 hmem1
  rcases p1 with ⟨e1, w1⟩; dsimp only at hp1 hinv1 hmem1 ⊢
  rcases hp1 with ⟨h1_53, h1_54, h1_55, h1_56, h1_57⟩
  have hp2G := pFinalG_eval e1 w1 hinv1.s4 hinv1.s8 hinv1.s15 hinv1.s23 hinv1.s24
  dsimp only at hp2G
  rw [h1_53, h1_54, h1_55, h1_56, h1_57] at hp2G
  have hp2H := evalSW_preserves_h_le pFinalG (by decide) (e := e1) (w := w1)
  have hinv2 := pBaseInv_preserved pFinalG (by decide) (w := w1) hinv1
  have hmem2 := (evalSW_preserves_mem pFinalG (by decide) e1 w1).trans hmem1
  rcases hp2G with ⟨g0, g1, g2, g3, g4, mk, nmk⟩
  exact ⟨hinv2, hmem2,
    hp2H.1.trans h1_53, hp2H.2.1.trans h1_54, hp2H.2.2.1.trans h1_55,
    hp2H.2.2.2.1.trans h1_56, hp2H.2.2.2.2.trans h1_57,
    g0, g1, g2, g3, g4, mk, nmk⟩

private theorem pFinalStages_spec {ctx io op len : BitVec 64} {e : SlotEnv} {m0 m : Mem}
    (hinv : PBaseInv ctx io op len e)
    (hout : MemEqOutsideScratch ctx m m0)
    (hh : limbsBounded (e 53).toNat (e 54).toNat (e 55).toNat (e 56).toNat (e 57).toNat) :
    let res := evalStoreWorldStmt [] (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS)) e { mem := m }
    let aVal := evalLimbs (e 53).toNat (e 54).toNat (e 55).toNat (e 56).toNat (e 57).toNat % poly1305Prime
    let sVal := leBytesToNat (readBytesMem m0 ctx 16 16)
    PBaseInv ctx io op len res.1 ∧
    res.2 = { mem := m } ∧
    (res.1 192).toNat + (res.1 195).toNat * 2 ^ 64 = (aVal + sVal) % 2 ^ 128 := by
  have hmem := evalSW_preserves_mem (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS))
    (by decide) e { mem := m }
  have hb := pBaseInv_preserved (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS))
    (by decide) (w := { mem := m }) hinv
  have hred := poly1305_final_reduce_exact (e 53) (e 54) (e 55) (e 56) (e 57) hh
  dsimp only at hred
  rcases hred with ⟨hfhCanon, hfhEq⟩
  dsimp only
  refine ⟨hb, hmem, ?_⟩
  rw [evalSW_pair_eq (a := .pair pFinalCarry pFinalG), evalSW_pair_eq (a := pFinalSelect)]
  have hL := pFinalLeft_spec (w := { mem := m }) hinv
  dsimp only at hL
  generalize gp2 : evalStoreWorldStmt [] (.pair pFinalCarry pFinalG) e { mem := m } = p2 at hL
  rcases p2 with ⟨e2, w2⟩; dsimp only at hL ⊢
  rcases hL with ⟨hinv2, hmem2, h2_53, h2_54, h2_55, h2_56, h2_57, h2_151, h2_154, h2_157, h2_160, h2_163, h2_164, h2_165⟩
  have hp3 := pFinalSelect_eval e2 w2
  dsimp only at hp3
  rw [h2_53, h2_54, h2_55, h2_56, h2_57, h2_151, h2_154, h2_157, h2_160, h2_163, h2_164, h2_165] at hp3
  have hinv3 := pBaseInv_preserved pFinalSelect (by decide) (w := w2) hinv2
  have hmem3 := (evalSW_preserves_mem pFinalSelect (by decide) e2 w2).trans hmem2
  generalize gp3 : evalStoreWorldStmt [] pFinalSelect e2 w2 = p3 at hp3 hinv3 hmem3
  rcases p3 with ⟨e3, w3⟩; dsimp only at hp3 hinv3 hmem3 ⊢
  rcases hp3 with ⟨h3_168, h3_171, h3_174, h3_177, h3_180⟩
  rw [hmem3]
  have hcanon3 : limbsCanon (e3 168).toNat (e3 171).toNat (e3 174).toNat (e3 177).toNat (e3 180).toNat := by
    rw [h3_168, h3_171, h3_174, h3_177, h3_180]; exact hfhCanon
  have heval3 : evalLimbs (e3 168).toNat (e3 171).toNat (e3 174).toNat (e3 177).toNat (e3 180).toNat =
      evalLimbs (e 53).toNat (e 54).toNat (e 55).toNat (e 56).toNat (e 57).toNat % poly1305Prime := by
    rw [h3_168, h3_171, h3_174, h3_177, h3_180]; exact hfhEq
  have hp46 := pFinalPackAddS_eval e3 m hinv3 (e3 168) (e3 171) (e3 174) (e3 177) (e3 180) rfl rfl rfl rfl rfl
  dsimp only at hp46
  rw [hp46.1, hp46.2]
  have hpack := poly1305_pack_add_s_exact (e3 168) (e3 171) (e3 174) (e3 177) (e3 180)
    (readU64 m (ctx + 16#64)) (readU64 m (ctx + 24#64)) hcanon3
  dsimp only at hpack
  rw [hpack, heval3, readS_eq_leBytesToNat ctx m m0 hout]

private theorem poly1305_eval_valid_common (ctx io op len : BitVec 64) (mem0 : Mem)
    (hop : op = 1#64 ∨ op = 2#64) (hlen : len.toNat ≤ 1024)
    (hdisj : DisjointSpan ctx 128 io 1024) :
    let key := readBytesMem mem0 ctx 0 32
    let msg := readBytesMem mem0 io 0 len.toNat
    let tag := poly1305Mac key msg
    let pPre := evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
      (initSlotEnv ctx io op len) { mem := mem0 }
    let pMid := evalStoreWorldStmt []
      (.pair (.pair pInitR pBlockLoop) (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS)))
      pPre.1 pPre.2
    pPre.1 30 = 1#64 ∧
    PBaseInv ctx io op len pMid.1 ∧
    MemEqOutsideScratch ctx pMid.2.mem mem0 ∧
    natToLeBytes 16 ((pMid.1 192).toNat + (pMid.1 195).toNat * 2 ^ 64) = tag := by
  have hpre0 := pPrefix_baseInv ctx io op len mem0
  dsimp only at hpre0
  rcases hpre0 with ⟨hb0, _, h30_0, _, h33_0, hmem0⟩
  have h33_1 : (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1 33 = 1#64 := by
    rw [h33_0]
    rcases hop with rfl | rfl <;> decide
  have hule : BitVec.ule len 1024#64 = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    have h1024 : (1024#64 : BitVec 64).toNat = 1024 := rfl
    omega
  have hdisp : evalStoreWorldStmt [] pDispatch
      (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1
      (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).2 =
      (updateSlot (updateSlot (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1
        34 1#64) 30 1#64, { mem := mem0 }) := by
    rw [hmem0]
    generalize ge0 : (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1 = e0
      at hb0 h33_1
    unfold pDispatch
    simp only [evalStoreWorldStmt, h33_1, show (1#64 != 0#64) = true from rfl, ↓reduceIte,
      evalScalarBinOp, hb0.s3, hb0.s21, hule, updateSlot, Nat.reduceBEq, beq_self_eq_true,
      Bool.false_eq_true, hb0.s5]
  have hPre30 : (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
      (initSlotEnv ctx io op len) { mem := mem0 }).1 30 = 1#64 := by
    rw [evalSW_pair_eq, hdisp]; rfl
  have hPreMem : (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
      (initSlotEnv ctx io op len) { mem := mem0 }).2 = { mem := mem0 } := by
    rw [evalSW_pair_eq, hdisp]
  have hPreInv : PBaseInv ctx io op len (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
      (initSlotEnv ctx io op len) { mem := mem0 }).1 :=
    (pDispatch_preserves_baseInv hb0).1
  dsimp only
  generalize gpPre : evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
    (initSlotEnv ctx io op len) { mem := mem0 } = pPre at hPre30 hPreMem hPreInv
  rcases pPre with ⟨ePre, wPre⟩; dsimp only at hPre30 hPreMem hPreInv ⊢
  rw [hPreMem]
  have hinit := pInitR_spec hPreInv hlen (m := mem0)
  dsimp only at hinit
  rcases hinit with ⟨hiInv, hiR, hi53, hi54, hi55, hi56, hi57, hi59, hiMem⟩
  generalize gpInit : evalStoreWorldStmt [] pInitR ePre { mem := mem0 } = pInit
    at hiInv hiR hi53 hi54 hi55 hi56 hi57 hi59 hiMem
  have hrClamp := poly1305_r_clamp_limbs_exact (readU64 mem0 ctx) (readU64 mem0 (ctx + 8#64))
  dsimp only at hrClamp
  rcases hrClamp with ⟨hr0, hr1, hr2, hr3, hr4, hrValEq⟩
  have hloop := pBlockLoop_spec mem0 hiInv hiR hr0 hr1 hr2 hr3 hr4 hdisj hlen hi59 hi53 hi54 hi55 hi56 hi57
  dsimp only at hloop
  rcases hloop with ⟨hlInv, hlOut, hlLimbs, hlMod⟩
  generalize gpLoop : evalStoreWorldStmt [] pBlockLoop pInit.1 { mem := mem0 } = pLoop
    at hlInv hlOut hlLimbs hlMod
  rcases pLoop with ⟨eLoop, ⟨mLoop⟩⟩; dsimp only at hlInv hlOut hlLimbs hlMod ⊢
  have hfin := pFinalStages_spec (m0 := mem0) hlInv hlOut hlLimbs
  dsimp only at hfin
  have hstepEq : evalStoreWorldStmt []
      (.pair (.pair pInitR pBlockLoop) (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS)))
      ePre { mem := mem0 } =
      evalStoreWorldStmt [] (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS))
        eLoop { mem := mLoop } := by
    rw [evalSW_pair_eq (a := .pair pInitR pBlockLoop), evalSW_pair_eq (a := pInitR), gpInit, hiMem, gpLoop]
  rw [hstepEq]
  refine ⟨hPre30, hfin.1, ?_, ?_⟩
  · rw [hfin.2.1]; exact hlOut
  · rw [hfin.2.2, hlMod, hrValEq, readU64_pair_toNat_eq_leBytesToNat]
    rw [show (128 : Nat) = 8 * 16 from rfl, natToLeBytes_mod_two_pow]
    unfold poly1305Mac
    have hkTake : (readBytesMem mem0 ctx 0 32).take 16 = readBytesMem mem0 ctx 0 16 :=
      readBytesMem_take mem0 ctx 0 16 32 (by decide)
    have hkDrop : ((readBytesMem mem0 ctx 0 32).drop 16).take 16 = readBytesMem mem0 ctx 16 16 := by
      rw [readBytesMem_drop mem0 ctx 0 16 32 (by decide),
          readBytesMem_take mem0 ctx 16 16 16 (by decide)]
    rw [hkTake, hkDrop]

private theorem poly1305_eval_prog_unfold (ctx io op len : BitVec 64) (mem0 : Mem) :
    evalStoreWorldProg poly1305Prog [] ctx io op len mem0 =
      let r := evalStoreWorldStmt []
        (.pair (.pair pPrefix1 pPrefix2) (.pair pDispatch (.ifNz 30 pValidBody .nop)))
        (initSlotEnv ctx io op len) { mem := mem0 }
      (r.1 29, r.2.mem) := rfl

private theorem evalSW_ifNz_eq (cSlot : Nat) (sT sF : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.ifNz cSlot sT sF) e w =
      if (e cSlot != 0#64) then evalStoreWorldStmt [] sT e w else evalStoreWorldStmt [] sF e w := rfl

private theorem evalSW_pair_assoc (a b c : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair a (.pair b c)) e w =
      evalStoreWorldStmt [] (.pair (.pair a b) c) e w := rfl

private theorem pValidBody_eval_split (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] pValidBody e w =
      let pMid := evalStoreWorldStmt []
        (.pair (.pair pInitR pBlockLoop) (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS))) e w
      evalStoreWorldStmt [] pTagOut pMid.1 pMid.2 := by
  have hdef : pValidBody =
      .pair (.pair pInitR pBlockLoop)
        (.pair (.pair pFinalCarry pFinalG) (.pair (.pair pFinalSelect pFinalPackAddS) pTagOut)) := rfl
  rw [hdef, evalSW_pair_eq (a := .pair pInitR pBlockLoop),
      evalSW_pair_eq (a := .pair pFinalCarry pFinalG),
      evalSW_pair_eq (a := .pair pFinalSelect pFinalPackAddS)]
  rw [evalSW_pair_eq (a := .pair pInitR pBlockLoop),
      evalSW_pair_eq (a := .pair pFinalCarry pFinalG)]

private theorem poly1305_eval_valid_prog_split (ctx io op len : BitVec 64) (mem0 : Mem)
    (h30 : (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
      (initSlotEnv ctx io op len) { mem := mem0 }).1 30 = 1#64) :
    evalStoreWorldProg poly1305Prog [] ctx io op len mem0 =
      let pPre := evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch)
        (initSlotEnv ctx io op len) { mem := mem0 }
      let pMid := evalStoreWorldStmt []
        (.pair (.pair pInitR pBlockLoop) (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS)))
        pPre.1 pPre.2
      let pEnd := evalStoreWorldStmt [] pTagOut pMid.1 pMid.2
      (pEnd.1 29, pEnd.2.mem) := by
  rw [poly1305_eval_prog_unfold]
  dsimp only
  rw [evalSW_pair_assoc (.pair pPrefix1 pPrefix2) pDispatch (.ifNz 30 pValidBody .nop),
      evalSW_pair_eq (a := .pair (.pair pPrefix1 pPrefix2) pDispatch),
      evalSW_ifNz_eq, h30]
  simp only [show (1#64 != 0#64) = true from rfl, ↓reduceIte]
  rw [pValidBody_eval_split]

private theorem poly1305_eval_mac_spec (ctx io len : BitVec 64) (mem0 : Mem)
    (hlen : len.toNat ≤ 1024) (hdisj : DisjointSpan ctx 128 io 1024) :
    let spec := evalStoreWorldProg poly1305Prog [] ctx io 1#64 len mem0
    spec.1 = 16#64 ∧
    readBytesMem spec.2 ctx 32 16 =
      poly1305Mac (readBytesMem mem0 ctx 0 32) (readBytesMem mem0 io 0 len.toNat) ∧
    (∀ j : Nat, j < 32 → spec.2 (ctx + BitVec.ofNat 64 j) = mem0 (ctx + BitVec.ofNat 64 j)) ∧
    (∀ j : Nat, j < 1024 → spec.2 (io + BitVec.ofNat 64 j) = mem0 (io + BitVec.ofNat 64 j)) := by
  have hcom := poly1305_eval_valid_common ctx io 1#64 len mem0 (Or.inl rfl) hlen hdisj
  dsimp only at hcom
  rcases hcom with ⟨h30, hMidInv, hMidOut, hTagEq⟩
  dsimp only
  rw [poly1305_eval_valid_prog_split ctx io 1#64 len mem0 h30]
  dsimp only
  generalize gpMid : evalStoreWorldStmt []
      (.pair (.pair pInitR pBlockLoop) (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS)))
      (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch) (initSlotEnv ctx io 1#64 len) { mem := mem0 }).1
      (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch) (initSlotEnv ctx io 1#64 len) { mem := mem0 }).2 = pMid
    at hMidInv hMidOut hTagEq
  rcases pMid with ⟨eM, ⟨mM⟩⟩
  dsimp only at hMidInv hMidOut hTagEq ⊢
  have h31 : eM 31 = 1#64 := by rw [hMidInv.s31]; rfl
  have hEnd : evalStoreWorldStmt [] pTagOut eM { mem := mM } =
      (updateSlot eM 29 16#64,
       { mem := writeU64 (writeU64 mM (ctx + 32#64) (eM 192)) (ctx + 32#64 + 8#64) (eM 195) }) := by
    simp only [pTagOut, pTagOutMac, evalStoreWorldStmt, writeStoreWidth, h31, show (1#64 != 0#64) = true from rfl,
      ↓reduceIte, hMidInv.s27, hMidInv.s4, hMidInv.s9, hMidInv.s13, BitVec.add_zero]
  rw [hEnd]
  dsimp only
  refine ⟨updateSlot_eq, ?_, ?_, ?_⟩
  · have hshift : readBytesMem (writeU64 (writeU64 mM (ctx + 32#64) (eM 192)) (ctx + 32#64 + 8#64) (eM 195)) ctx 32 16 =
        readBytesMem (writeU64 (writeU64 mM (ctx + 32#64) (eM 192)) (ctx + 32#64 + 8#64) (eM 195)) (ctx + 32#64) 0 16 := by
      have hgen : ∀ k off,
          readBytesMem (writeU64 (writeU64 mM (ctx + 32#64) (eM 192)) (ctx + 32#64 + 8#64) (eM 195)) ctx (32 + off) k =
          readBytesMem (writeU64 (writeU64 mM (ctx + 32#64) (eM 192)) (ctx + 32#64 + 8#64) (eM 195)) (ctx + 32#64) off k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro off; simp only [readBytesMem]
          rw [show ctx + 32#64 + BitVec.ofNat 64 off = ctx + BitVec.ofNat 64 (32 + off) from
                bv64_add_ofNat_assoc ctx 32 off, ← ih (off + 1), show 32 + (off + 1) = 32 + off + 1 by omega]
      exact hgen 16 0
    rw [hshift, readBytesMem_writeU64_pair, hTagEq]
  · intro j hj
    rw [writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
        writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc]
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
    exact memEqOutsideScratch_preserves_ctx48 hMidOut j (by omega)
  · intro j hj
    rw [writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
          rw [show 32 + (8 + k) = 40 + k by omega]
          exact (hdisj (40 + k) j (by omega) hj).symm),
        writeU64_outside _ _ _ _ (fun k hk => by
          rw [bv64_add_ofNat_assoc]
          exact (hdisj (32 + k) j (by omega) hj).symm)]
    exact memEqOutsideScratch_preserves_io hdisj hMidOut j hj

private theorem poly1305_eval_verify_spec (ctx io len : BitVec 64) (mem0 : Mem)
    (hlen : len.toNat ≤ 1024) (hdisj : DisjointSpan ctx 128 io 1024) :
    let spec := evalStoreWorldProg poly1305Prog [] ctx io 2#64 len mem0
    let expected := poly1305Mac (readBytesMem mem0 ctx 0 32) (readBytesMem mem0 io 0 len.toNat)
    let provided := readBytesMem mem0 ctx 32 16
    spec.1 = (if provided = expected then 0#64 else 0xffffffffffffffdf#64) ∧
    (∀ j : Nat, j < 48 → spec.2 (ctx + BitVec.ofNat 64 j) = mem0 (ctx + BitVec.ofNat 64 j)) ∧
    (∀ j : Nat, j < 1024 → spec.2 (io + BitVec.ofNat 64 j) = mem0 (io + BitVec.ofNat 64 j)) := by
  have hcom := poly1305_eval_valid_common ctx io 2#64 len mem0 (Or.inr rfl) hlen hdisj
  dsimp only at hcom
  rcases hcom with ⟨h30, hMidInv, hMidOut, hTagEq⟩
  dsimp only
  rw [poly1305_eval_valid_prog_split ctx io 2#64 len mem0 h30]
  dsimp only
  generalize gpMid : evalStoreWorldStmt []
      (.pair (.pair pInitR pBlockLoop) (.pair (.pair pFinalCarry pFinalG) (.pair pFinalSelect pFinalPackAddS)))
      (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch) (initSlotEnv ctx io 2#64 len) { mem := mem0 }).1
      (evalStoreWorldStmt [] (.pair (.pair pPrefix1 pPrefix2) pDispatch) (initSlotEnv ctx io 2#64 len) { mem := mem0 }).2 = pMid
    at hMidInv hMidOut hTagEq
  rcases pMid with ⟨eM, ⟨mM⟩⟩
  dsimp only at hMidInv hMidOut hTagEq ⊢
  have h31 : eM 31 = 0#64 := by rw [hMidInv.s31]; rfl
  have hEndMem : (evalStoreWorldStmt [] pTagOut eM { mem := mM }).2 = { mem := mM } := by
    simp only [pTagOut, evalStoreWorldStmt, h31, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact evalSW_preserves_mem pTagOutVerify (by decide) eM { mem := mM }
  have hEndRet : (evalStoreWorldStmt [] pTagOut eM { mem := mM }).1 29 =
      if (((eM 192 ^^^ readU64 mM (ctx + 32#64)) |||
           (eM 195 ^^^ readU64 mM (ctx + 32#64 + 8#64))) != 0#64)
      then 0xffffffffffffffdf#64 else 0#64 := by
    simp only [pTagOut, pTagOutVerify, pTagOutVerifyLoad, pTagOutVerifyCmp, pTagOutVerifyBranch,
      evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot,
      h31, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq,
      hMidInv.s27, hMidInv.s4, hMidInv.s9, BitVec.add_zero]
    split <;> simp [updateSlot]
  have hExpLo : readU64 mM (ctx + 32#64) = readU64 mem0 (ctx + 32#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [readU64_toNat_eq_leBytesToNat, readU64_toNat_eq_leBytesToNat]
    congr 1; apply readBytesMem_congr; intro j hj
    rw [bv64_add_ofNat_assoc]; simp only [Nat.zero_add]
    exact memEqOutsideScratch_preserves_ctx48 hMidOut (32 + j) (by omega)
  have hExpHi : readU64 mM (ctx + 32#64 + 8#64) = readU64 mem0 (ctx + 32#64 + 8#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [readU64_toNat_eq_leBytesToNat, readU64_toNat_eq_leBytesToNat]
    congr 1; apply readBytesMem_congr; intro j hj
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; simp only [Nat.zero_add]
    rw [show 32 + (8 + j) = 40 + j by omega]
    exact memEqOutsideScratch_preserves_ctx48 hMidOut (40 + j) (by omega)
  have hshift32 : readBytesMem mem0 ctx 32 16 = readBytesMem mem0 (ctx + 32#64) 0 16 := by
    have hgen : ∀ k off, readBytesMem mem0 ctx (32 + off) k = readBytesMem mem0 (ctx + 32#64) off k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro off; simp only [readBytesMem]
        rw [show ctx + 32#64 + BitVec.ofNat 64 off = ctx + BitVec.ofNat 64 (32 + off) from
              bv64_add_ofNat_assoc ctx 32 off, ← ih (off + 1), show 32 + (off + 1) = 32 + off + 1 by omega]
    exact hgen 16 0
  have hiff : readBytesMem mem0 ctx 32 16 = poly1305Mac (readBytesMem mem0 ctx 0 32) (readBytesMem mem0 io 0 len.toNat) ↔
      ((eM 192 ^^^ readU64 mM (ctx + 32#64)) ||| (eM 195 ^^^ readU64 mM (ctx + 32#64 + 8#64))) = 0#64 := by
    rw [hshift32, ← hTagEq, readBytesMem_eq_natToLeBytes16_iff, hExpLo, hExpHi,
        bv64_or_xor_eq_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  refine ⟨?_, fun j hj => by rw [hEndMem]; exact memEqOutsideScratch_preserves_ctx48 hMidOut j hj,
              fun j hj => by rw [hEndMem]; exact memEqOutsideScratch_preserves_io hdisj hMidOut j hj⟩
  rw [hEndRet]
  by_cases hmatch : readBytesMem mem0 ctx 32 16 = poly1305Mac (readBytesMem mem0 ctx 0 32) (readBytesMem mem0 io 0 len.toNat)
  · have hzero := hiff.mp hmatch
    simp only [hmatch, ↓reduceIte, hzero, bne_self_eq_false, Bool.false_eq_true]
  · have hnz : ((eM 192 ^^^ readU64 mM (ctx + 32#64)) ||| (eM 195 ^^^ readU64 mM (ctx + 32#64 + 8#64))) ≠ 0#64 :=
      fun h => hmatch (hiff.mpr h)
    have hbnz : (((eM 192 ^^^ readU64 mM (ctx + 32#64)) ||| (eM 195 ^^^ readU64 mM (ctx + 32#64 + 8#64))) != 0#64) = true :=
      bne_iff_ne.mpr hnz
    simp only [hmatch, ↓reduceIte, hbnz]

private theorem poly1305_eval_invalid_len_spec (ctx io op len : BitVec 64) (mem0 : Mem)
    (hop : op = 1#64 ∨ op = 2#64) (hlen : 1024 < len.toNat) :
    evalStoreWorldProg poly1305Prog [] ctx io op len mem0 = (0xffffffffffffffff#64, mem0) := by
  have hpre0 := pPrefix_baseInv ctx io op len mem0
  dsimp only at hpre0
  rcases hpre0 with ⟨hb0, _, h30_0, _, h33_0, hmem0⟩
  have h33_1 : (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1 33 = 1#64 := by
    rw [h33_0]; rcases hop with rfl | rfl <;> decide
  have hule : BitVec.ule len 1024#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not]
    have h1024 : (1024#64 : BitVec 64).toNat = 1024 := rfl
    omega
  rw [poly1305_eval_prog_unfold]
  dsimp only
  rw [evalSW_pair_eq, evalSW_pair_eq, hmem0]
  generalize ge0 : (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1 = e0
    at hb0 h30_0 h33_1
  have hdisp : evalStoreWorldStmt [] pDispatch e0 { mem := mem0 } =
      (updateSlot (updateSlot e0 34 0#64) 29 0xffffffffffffffff#64, { mem := mem0 }) := by
    unfold pDispatch
    simp only [evalStoreWorldStmt, h33_1, show (1#64 != 0#64) = true from rfl, ↓reduceIte,
      evalScalarBinOp, hb0.s3, hb0.s21, hule, Bool.false_eq_true, updateSlot,
      beq_self_eq_true, bne_self_eq_false]
  rw [hdisp]
  simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    h30_0, bne_self_eq_false, beq_self_eq_true]

private theorem poly1305_eval_unknown_op_spec (ctx io op len : BitVec 64) (mem0 : Mem)
    (h1 : op ≠ 1#64) (h2 : op ≠ 2#64) :
    evalStoreWorldProg poly1305Prog [] ctx io op len mem0 = (0xffffffffffffffd4#64, mem0) := by
  have hpre0 := pPrefix_baseInv ctx io op len mem0
  dsimp only at hpre0
  rcases hpre0 with ⟨_, h29_0, h30_0, _, h33_0, hmem0⟩
  have hb1 : (op == 1#64) = false := beq_false_of_ne h1
  have hb2 : (op == 2#64) = false := beq_false_of_ne h2
  have h33_z : (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1 33 = 0#64 := by
    rw [h33_0, hb1, hb2]; rfl
  rw [poly1305_eval_prog_unfold]
  dsimp only
  rw [evalSW_pair_eq, evalSW_pair_eq, hmem0]
  generalize ge0 : (evalStoreWorldStmt [] (.pair pPrefix1 pPrefix2) (initSlotEnv ctx io op len) { mem := mem0 }).1 = e0
    at h29_0 h30_0 h33_z
  have hdisp : evalStoreWorldStmt [] pDispatch e0 { mem := mem0 } = (e0, { mem := mem0 }) := by
    unfold pDispatch
    simp only [evalStoreWorldStmt, h33_z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hdisp]
  simp only [evalStoreWorldStmt, h30_0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h29_0]

/-! ============================================================================
    SECTION 5: Universal Verbatim x86-64 Machine-Byte Theorems,
               Exact RFC 8439 §2.5.2 KAT Proofs & Non-Vacuity Audits
    ============================================================================ -/

/-- **Universal Machine-Byte Theorem 1 (`poly1305_x86_bytes_mac_eq`)**:
For ANY disjoint `ctx[0..128)` / `io[0..1024)` buffers, ANY 32-byte Poly1305 one-time key
`ctx[0..32)`, ANY message length `0 ≤ len ≤ 1024`, arbitrary `stackMem0`, and universal
`havoc`, executing the verbatim 6,257-byte x86-64 binary (`op = 1`) computes the exact
RFC 8439 §2.5 16-byte MAC `NobleRfc8439Sem.poly1305Mac`, writes it to `ctx[32..48)`,
preserves key and message memory, and returns `16`. -/
theorem poly1305_x86_bytes_mac_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (hlen : init.rcx.toNat ≤ 1024)
    (hdisj : DisjointSpan init.rdi 128 init.rsi 1024)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1624 ≤ stackLimit)
    (hstackDisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound poly1305Prog [] init ∧
        post.halted = true ∧
        post.rax = 16#64 ∧
        readBytesMem post.mem init.rdi 32 16 =
          poly1305Mac (readBytesMem init.mem0 init.rdi 0 32)
                      (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
        (∀ j : Nat, j < 32 → post.mem (init.rdi + BitVec.ofNat 64 j) = init.mem0 (init.rdi + BitVec.ofNat 64 j)) ∧
        (∀ j : Nat, j < 1024 → post.mem (init.rsi + BitVec.ofNat 64 j) = init.mem0 (init.rsi + BitVec.ofNat 64 j)) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1624 := by
  intro havoc
  rcases poly1305_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hstackDisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := poly1305_eval_mac_spec init.rdi init.rsi init.rcx init.mem0 hlen hdisj
  dsimp only at hspec
  rw [hop] at hrax hmem
  refine ⟨steps, post, hex, hsteps, hhalt, hrax.trans hspec.1, ?_, ?_, ?_,
          hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  · rw [readBytesMem_of_mem_eq hmem]; exact hspec.2.1
  · intro j hj; rw [hmem]; exact hspec.2.2.1 j hj
  · intro j hj; rw [hmem]; exact hspec.2.2.2 j hj

/-- **Universal Machine-Byte Theorem 2 (`poly1305_x86_bytes_verify_eq`)**:
For ANY disjoint `ctx[0..128)` / `io[0..1024)` buffers, ANY 32-byte key `ctx[0..32)`, ANY
16-byte candidate tag `ctx[32..48)`, ANY message length `0 ≤ len ≤ 1024`, arbitrary
`stackMem0`, and universal `havoc`, executing the verbatim 6,257-byte x86-64 binary (`op = 2`)
performs constant-time verification against `NobleRfc8439Sem.poly1305Mac`: returning `0` iff
the 16-byte tag matches identically and `-33` (`0xffffffffffffffdf`) on ANY bit mismatch,
while preserving `ctx[0..48)` and `io[0..1024)`. -/
theorem poly1305_x86_bytes_verify_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (hlen : init.rcx.toNat ≤ 1024)
    (hdisj : DisjointSpan init.rdi 128 init.rsi 1024)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1624 ≤ stackLimit)
    (hstackDisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound poly1305Prog [] init ∧
        post.halted = true ∧
        post.rax = (if readBytesMem init.mem0 init.rdi 32 16 =
                        poly1305Mac (readBytesMem init.mem0 init.rdi 0 32)
                                    (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat)
                    then 0#64 else 0xffffffffffffffdf#64) ∧
        (∀ j : Nat, j < 48 → post.mem (init.rdi + BitVec.ofNat 64 j) = init.mem0 (init.rdi + BitVec.ofNat 64 j)) ∧
        (∀ j : Nat, j < 1024 → post.mem (init.rsi + BitVec.ofNat 64 j) = init.mem0 (init.rsi + BitVec.ofNat 64 j)) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1624 := by
  intro havoc
  rcases poly1305_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hstackDisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := poly1305_eval_verify_spec init.rdi init.rsi init.rcx init.mem0 hlen hdisj
  dsimp only at hspec
  rw [hop] at hrax hmem
  refine ⟨steps, post, hex, hsteps, hhalt, hrax.trans hspec.1, ?_, ?_,
          hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  · intro j hj; rw [hmem]; exact hspec.2.1 j hj
  · intro j hj; rw [hmem]; exact hspec.2.2 j hj

/-- **Universal Machine-Byte Theorem 3 (`poly1305_x86_bytes_invalid_len`)**:
For ANY valid op (`op ∈ {1, 2}`) and ANY out-of-range length `1024 < len.toNat` (covering
both `len > 1024` and signed-negative `len < 0` whose unsigned value is `≥ 2^63 > 1024`),
the verbatim 6,257-byte x86-64 binary fails closed: returning `-1` (`0xffffffffffffffff`)
with ZERO memory mutation. -/
theorem poly1305_x86_bytes_invalid_len
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hop : init.rdx = 1#64 ∨ init.rdx = 2#64)
    (hlen : 1024 < init.rcx.toNat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1624 ≤ stackLimit)
    (hstackDisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound poly1305Prog [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffff#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1624 := by
  intro havoc
  rcases poly1305_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hstackDisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := poly1305_eval_invalid_len_spec init.rdi init.rsi init.rdx init.rcx init.mem0 hop hlen
  rw [hspec] at hrax hmem
  exact ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-- **Universal Machine-Byte Theorem 4 (`poly1305_x86_bytes_unknown_op_fail_closed`)**:
For ANY unknown opcode `op ∉ {1, 2}`, the verbatim 6,257-byte x86-64 binary fails closed:
returning `-44` (`0xffffffffffffffd4`) with ZERO memory mutation. -/
theorem poly1305_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (h1 : init.rdx ≠ 1#64) (h2 : init.rdx ≠ 2#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1624 ≤ stackLimit)
    (hstackDisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound poly1305Prog [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffd4#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1624 := by
  intro havoc
  rcases poly1305_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hstackDisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := poly1305_eval_unknown_op_spec init.rdi init.rsi init.rdx init.rcx init.mem0 h1 h2
  rw [hspec] at hrax hmem
  exact ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-! ### Exact IETF RFC 8439 §2.5.2 KAT Vector Directly on Verbatim x86-64 Binary -/

private theorem pVec_disjoint : DisjointSpan pVecCtxAddr 128 pVecIoAddr 1024 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  dsimp only [pVecCtxAddr, pVecIoAddr] at hnat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have hi' : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hj' : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  rw [hi', hj'] at hnat
  omega

/-- Concrete memory image loading a 32-byte key at `ctx[0..32)`, an optional 16-byte tag at
`ctx[32..48)`, and a message at `io[0..msg.length)`. -/
private def mkPoly1305KatMem (key tag msg : List Nat) : Mem := fun addr =>
  let a := addr.toNat
  if 0x10000 ≤ a ∧ a < 0x10020 then
    UInt8.ofNat (key.getD (a - 0x10000) 0)
  else if 0x10020 ≤ a ∧ a < 0x10030 then
    UInt8.ofNat (tag.getD (a - 0x10020) 0)
  else if 0x20000 ≤ a ∧ a < 0x20000 + msg.length then
    UInt8.ofNat (msg.getD (a - 0x20000) 0)
  else 0

private def pRfc252MacMem : Mem := mkPoly1305KatMem rfc252Key [] rfc252Msg
private def pRfc252VerifyOkMem : Mem := mkPoly1305KatMem rfc252Key rfc252ExpectedTag rfc252Msg

/-- Exact RFC 8439 §2.5.2 tag with bit 0 of byte 0 flipped (`0xa8 → 0xa9`). -/
def rfc252FlippedTag : List Nat :=
  [0xa9, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
   0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9]

private def pRfc252VerifyBadMem : Mem := mkPoly1305KatMem rfc252Key rfc252FlippedTag rfc252Msg

private theorem pRfc252MacMem_key : readBytesMem pRfc252MacMem pVecCtxAddr 0 32 = rfc252Key := by
  decide
private theorem pRfc252MacMem_msg : readBytesMem pRfc252MacMem pVecIoAddr 0 34 = rfc252Msg := by
  decide
private theorem pRfc252VerifyOkMem_key : readBytesMem pRfc252VerifyOkMem pVecCtxAddr 0 32 = rfc252Key := by
  decide
private theorem pRfc252VerifyOkMem_msg : readBytesMem pRfc252VerifyOkMem pVecIoAddr 0 34 = rfc252Msg := by
  decide
private theorem pRfc252VerifyOkMem_tag : readBytesMem pRfc252VerifyOkMem pVecCtxAddr 32 16 = rfc252ExpectedTag := by
  decide
private theorem pRfc252VerifyBadMem_key : readBytesMem pRfc252VerifyBadMem pVecCtxAddr 0 32 = rfc252Key := by
  decide
private theorem pRfc252VerifyBadMem_msg : readBytesMem pRfc252VerifyBadMem pVecIoAddr 0 34 = rfc252Msg := by
  decide
private theorem pRfc252VerifyBadMem_tag : readBytesMem pRfc252VerifyBadMem pVecCtxAddr 32 16 = rfc252FlippedTag := by
  decide

/-- **KAT 1 (`poly1305_x86_bytes_rfc8439_2_5_2_mac`)**:
Official IETF RFC 8439 §2.5.2 Poly1305 Known-Answer Test vector (`op = 1`, `len = 34`,
`"Cryptographic Forum Research Group"`) proved DIRECTLY on the verbatim 6,257-byte x86-64
binary, producing the exact 16-byte tag `a8061dc1305136c6c22b8baf0c0127a9` at `ctx[32..48)`
and returning `16`. -/
theorem poly1305_x86_bytes_rfc8439_2_5_2_mac (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState (mkPVecInit 1#64 34#64 pRfc252MacMem) pVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 16#64 ∧
        readBytesMem post.mem pVecCtxAddr 32 16 = rfc252ExpectedTag := by
  intro havoc
  rcases poly1305_x86_bytes_mac_eq (mkPVecInit 1#64 34#64 pRfc252MacMem) pVecRanges 4096 stackMem0
      rfl (by decide) pVec_disjoint (by decide) (by decide)
      (pVec_stackDisjoint 1#64 34#64 pRfc252MacMem) (pVec_entryPreSat 1#64 34#64 pRfc252MacMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, htag, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [mkPVecInit] at htag
  rw [show (34#64 : BitVec 64).toNat = 34 from rfl, pRfc252MacMem_key, pRfc252MacMem_msg,
      rfc8439_2_5_2_poly1305_mac_vector] at htag
  exact ⟨steps, post, hex, hhalt, hrax, htag⟩

/-- **KAT 2 (`poly1305_x86_bytes_rfc8439_2_5_2_verify_accept`)**:
Official IETF RFC 8439 §2.5.2 Poly1305 verification (`op = 2`) with the exact 16-byte tag
`a8061dc1305136c6c22b8baf0c0127a9` at `ctx[32..48)` proved DIRECTLY on the verbatim
6,257-byte x86-64 binary, returning `0` (accept). -/
theorem poly1305_x86_bytes_rfc8439_2_5_2_verify_accept (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem) pVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 0#64 := by
  intro havoc
  rcases poly1305_x86_bytes_verify_eq (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem) pVecRanges 4096 stackMem0
      rfl (by decide) pVec_disjoint (by decide) (by decide)
      (pVec_stackDisjoint 2#64 34#64 pRfc252VerifyOkMem) (pVec_entryPreSat 2#64 34#64 pRfc252VerifyOkMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hcond : readBytesMem (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).mem0
        (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).rdi 32 16 =
      poly1305Mac
        (readBytesMem (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).mem0
          (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).rdi 0 32)
        (readBytesMem (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).mem0
          (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).rsi 0
          (mkPVecInit 2#64 34#64 pRfc252VerifyOkMem).rcx.toNat) := by
    dsimp only [mkPVecInit]
    rw [show (34#64 : BitVec 64).toNat = 34 from rfl, pRfc252VerifyOkMem_key, pRfc252VerifyOkMem_msg,
        pRfc252VerifyOkMem_tag, rfc8439_2_5_2_poly1305_mac_vector]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hrax
  exact ⟨steps, post, hex, hhalt, hrax⟩

/-- **KAT 3 (`poly1305_x86_bytes_rfc8439_2_5_2_verify_reject_1bit`)**:
Official IETF RFC 8439 §2.5.2 Poly1305 verification (`op = 2`) with a single-bit flip in
byte 0 of the tag (`0xa8 → 0xa9`) proved DIRECTLY on the verbatim 6,257-byte x86-64 binary,
returning `-33` (`0xffffffffffffffdf`, reject). -/
theorem poly1305_x86_bytes_rfc8439_2_5_2_verify_reject_1bit (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked poly1305Chunks.flatten [] havoc steps
          (initCallLinkState (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem) pVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffdf#64 := by
  intro havoc
  rcases poly1305_x86_bytes_verify_eq (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem) pVecRanges 4096 stackMem0
      rfl (by decide) pVec_disjoint (by decide) (by decide)
      (pVec_stackDisjoint 2#64 34#64 pRfc252VerifyBadMem) (pVec_entryPreSat 2#64 34#64 pRfc252VerifyBadMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hcond : readBytesMem (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).mem0
        (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).rdi 32 16 ≠
      poly1305Mac
        (readBytesMem (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).mem0
          (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).rdi 0 32)
        (readBytesMem (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).mem0
          (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).rsi 0
          (mkPVecInit 2#64 34#64 pRfc252VerifyBadMem).rcx.toNat) := by
    dsimp only [mkPVecInit]
    rw [show (34#64 : BitVec 64).toNat = 34 from rfl, pRfc252VerifyBadMem_key, pRfc252VerifyBadMem_msg,
        pRfc252VerifyBadMem_tag, rfc8439_2_5_2_poly1305_mac_vector]
    decide
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hrax
  exact ⟨steps, post, hex, hhalt, hrax⟩

/-- **Theorem (`poly1305_x86_bytes_ops_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the universal Poly1305
MAC / VERIFY machine-byte theorems are jointly satisfiable. -/
theorem poly1305_x86_bytes_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 128 p.1.rsi 1024 ∧
      p.1.rcx.toNat ≤ 1024 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      1624 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat poly1305EntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkPVecInit 1#64 34#64 pRfc252MacMem, pVecRanges, 4096)
    ⟨pVec_disjoint, by decide, by decide, by decide,
     pVec_stackDisjoint 1#64 34#64 pRfc252MacMem, pVec_entryPreSat 1#64 34#64 pRfc252MacMem⟩

#noble_nonvacuous_check poly1305_sw_pcc_sound
#noble_nonvacuous_check poly1305_x86_bytes_mac_eq
#noble_nonvacuous_check poly1305_x86_bytes_verify_eq
#noble_nonvacuous_check poly1305_x86_bytes_invalid_len
#noble_nonvacuous_check poly1305_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check poly1305_x86_bytes_rfc8439_2_5_2_mac
#noble_nonvacuous_check poly1305_x86_bytes_rfc8439_2_5_2_verify_accept
#noble_nonvacuous_check poly1305_x86_bytes_rfc8439_2_5_2_verify_reject_1bit

end NoblePoly1305FullByteProof

