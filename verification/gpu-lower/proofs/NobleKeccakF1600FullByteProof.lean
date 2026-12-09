/-
  NobleKeccakF1600FullByteProof.lean
  ==================================
  CNSA 2.0 Cryptographic Foundation — NIST FIPS 202 Keccak-f[1600] + SHA3-384 + SHA3-512 +
  SHAKE256 Full Algebraic + Machine-Byte Loop Certification
  (`kernels/crypto/keccak_f1600.nssa`, 14,509 B x86-64, 305 slots, 2,448 B frame,
  2,456 B static stack).
-/

import X86_64StoreWorldSem
import NoblePqcLmsSem
import NobleOptionBTactics

namespace NobleKeccakF1600FullByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NoblePqcLmsSem
open NobleOptionBTactics

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def kPrefix1 : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.setConst 4 (0x0000000000000000#64)) (.setConst 5 (0x0000000000000001#64)))
      (.pair (.setConst 6 (0x0000000000000002#64)) (.pair (.setConst 7 (0x0000000000000003#64)) (.setConst 8 (0x0000000000000004#64)))))
    (.pair
      (.pair (.setConst 9 (0x0000000000000005#64)) (.setConst 10 (0x0000000000000006#64)))
      (.pair (.setConst 11 (0x0000000000000008#64)) (.pair (.setConst 12 (0x0000000000000010#64)) (.setConst 13 (0x0000000000000018#64))))))
  (.pair
    (.pair
      (.pair (.setConst 14 (0x0000000000000019#64)) (.setConst 15 (0x0000000000000020#64)))
      (.pair (.setConst 16 (0x0000000000000028#64)) (.pair (.setConst 17 (0x0000000000000030#64)) (.setConst 18 (0x000000000000003f#64)))))
    (.pair
      (.pair (.setConst 19 (0x0000000000000040#64)) (.setConst 20 (0x0000000000000048#64)))
      (.pair (.setConst 21 (0x0000000000000050#64)) (.pair (.setConst 22 (0x0000000000000068#64)) (.setConst 23 (0x0000000000000078#64))))))

private def kPrefix2 : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.setConst 24 (0x0000000000000080#64)) (.setConst 25 (0x0000000000000088#64)))
      (.pair (.setConst 26 (0x00000000000000a0#64)) (.setConst 27 (0x00000000000000c8#64))))
    (.pair
      (.pair (.setConst 28 (0x00000000000000f0#64)) (.setConst 29 (0x00000000000000ff#64)))
      (.pair (.setConst 30 (0x0000000000000120#64)) (.pair (.setConst 31 (0x00000000000001e0#64)) (.setConst 32 (0x00000000000001ff#64))))))
  (.pair
    (.pair
      (.pair (.setConst 33 (0x0000000000000200#64)) (.setConst 34 (0x00000000000002a0#64)))
      (.pair (.setConst 35 (0x0000000000000360#64)) (.setConst 36 (0x00000000000003ff#64))))
    (.pair
      (.pair (.setConst 37 (0x0000000000000400#64)) (.setConst 38 (0xffffffffffffffff#64)))
      (.pair (.setConst 39 (0x0000000000000006#64)) (.pair (.setConst 40 (0x000000000000001f#64)) (.setConst 41 (0x0000000000000080#64))))))

private def kPrefix3 : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.binOp .add 42 0 27) (.binOp .add 43 0 28))
      (.pair (.binOp .add 44 0 30) (.binOp .add 45 0 31)))
    (.pair
      (.pair (.binOp .add 46 0 34) (.binOp .add 47 1 37))
      (.pair (.setConst 48 (0xffffffffffffffd4#64)) (.setConst 49 (0x0000000000000000#64)))))
  (.pair
    (.pair
      (.pair (.setConst 50 (0x0000000000000088#64)) (.setConst 51 (0x0000000000000006#64)))
      (.pair (.setConst 52 (0x0000000000000000#64)) (.setConst 53 (0x0000000000000000#64))))
    (.pair
      (.pair (.binOp .eq 54 2 5) (.binOp .eq 55 2 6))
      (.pair (.binOp .eq 56 2 7) (.binOp .eq 57 2 8))))

private def kDispOp1Then : StoreWorldStmt :=
  .pair (.copy 49 5) (.pair (.copy 53 5) (.copy 48 27))

private def kDispOp2Ok : StoreWorldStmt :=
  .pair
  (.pair (.copy 49 5) (.copy 50 22))
  (.pair (.copy 51 39) (.pair (.copy 52 17) (.copy 48 17)))

private def kDispOp3Ok : StoreWorldStmt :=
  .pair
  (.pair (.copy 49 5) (.copy 50 20))
  (.pair (.copy 51 39) (.pair (.copy 52 19) (.copy 48 19)))

private def kDispOp4Pre : StoreWorldStmt :=
  .pair
  (.pair (.binOp .ule 60 3 37) (.load .ram .u64 61 0 35))
  (.pair (.setConst 62 (0x0000000000000020#64)) (.binOp .ne 63 61 4))

private def kDispOp4Check : StoreWorldStmt :=
  .pair (.binOp .ule 64 62 33) (.binOp .band 65 60 64)

private def kDispOp4Ok : StoreWorldStmt :=
  .pair
  (.pair (.copy 49 5) (.copy 50 25))
  (.pair (.copy 51 40) (.pair (.copy 52 62) (.copy 48 62)))

private def kDispOp4 : StoreWorldStmt :=
  .ifNz 57
    (.pair kDispOp4Pre
      (.pair (.ifNz 63 (.copy 62 61) .nop)
        (.pair kDispOp4Check
          (.ifNz 65 kDispOp4Ok (.setConst 48 (0xffffffffffffffff#64))))))
    .nop

private def kDispOp3 : StoreWorldStmt :=
  .ifNz 56
    (.pair (.binOp .ule 59 3 37)
      (.ifNz 59 kDispOp3Ok (.setConst 48 (0xffffffffffffffff#64))))
    kDispOp4

private def kDispOp2 : StoreWorldStmt :=
  .ifNz 55
    (.pair (.binOp .ule 58 3 37)
      (.ifNz 58 kDispOp2Ok (.setConst 48 (0xffffffffffffffff#64))))
    kDispOp3

private def kDispatchOp : StoreWorldStmt :=
  .ifNz 54 kDispOp1Then kDispOp2

private def kInitRcConsts : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.setConst 66 (0x0000000000000001#64)) (.pair (.setConst 67 (0x0000000000008082#64)) (.setConst 68 (0x800000000000808a#64))))
      (.pair (.setConst 69 (0x8000000080008000#64)) (.pair (.setConst 70 (0x000000000000808b#64)) (.setConst 71 (0x0000000080000001#64)))))
    (.pair
      (.pair (.setConst 72 (0x8000000080008081#64)) (.pair (.setConst 73 (0x8000000000008009#64)) (.setConst 74 (0x000000000000008a#64))))
      (.pair (.setConst 75 (0x0000000000000088#64)) (.pair (.setConst 76 (0x0000000080008009#64)) (.setConst 77 (0x000000008000000a#64))))))
  (.pair
    (.pair
      (.pair (.setConst 78 (0x000000008000808b#64)) (.pair (.setConst 79 (0x800000000000008b#64)) (.setConst 80 (0x8000000000008089#64))))
      (.pair (.setConst 81 (0x8000000000008003#64)) (.pair (.setConst 82 (0x8000000000008002#64)) (.setConst 83 (0x8000000000000080#64)))))
    (.pair
      (.pair (.setConst 84 (0x000000000000800a#64)) (.pair (.setConst 85 (0x800000008000000a#64)) (.setConst 86 (0x8000000080008081#64))))
      (.pair (.setConst 87 (0x8000000000008080#64)) (.pair (.setConst 88 (0x0000000080000001#64)) (.setConst 89 (0x8000000080008008#64))))))

private def kInitOffConsts : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.setConst 90 (0x0000000000000000#64)) (.pair (.setConst 91 (0x0000000000000008#64)) (.setConst 92 (0x0000000000000010#64))))
      (.pair (.setConst 93 (0x0000000000000018#64)) (.pair (.setConst 94 (0x0000000000000020#64)) (.setConst 95 (0x0000000000000028#64)))))
    (.pair
      (.pair (.setConst 96 (0x0000000000000030#64)) (.pair (.setConst 97 (0x0000000000000038#64)) (.setConst 98 (0x0000000000000040#64))))
      (.pair (.setConst 99 (0x0000000000000048#64)) (.pair (.setConst 100 (0x0000000000000050#64)) (.setConst 101 (0x0000000000000058#64))))))
  (.pair
    (.pair
      (.pair (.setConst 102 (0x0000000000000060#64)) (.pair (.setConst 103 (0x0000000000000068#64)) (.setConst 104 (0x0000000000000070#64))))
      (.pair (.setConst 105 (0x0000000000000078#64)) (.pair (.setConst 106 (0x0000000000000080#64)) (.setConst 107 (0x0000000000000088#64)))))
    (.pair
      (.pair (.setConst 108 (0x0000000000000090#64)) (.pair (.setConst 109 (0x0000000000000098#64)) (.setConst 110 (0x00000000000000a0#64))))
      (.pair (.setConst 111 (0x00000000000000a8#64)) (.pair (.setConst 112 (0x00000000000000b0#64)) (.setConst 113 (0x00000000000000b8#64))))))

private def kInitRcStores : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.store .ram .u64 44 90 66) (.pair (.store .ram .u64 44 91 67) (.store .ram .u64 44 92 68)))
      (.pair (.store .ram .u64 44 93 69) (.pair (.store .ram .u64 44 94 70) (.store .ram .u64 44 95 71))))
    (.pair
      (.pair (.store .ram .u64 44 96 72) (.pair (.store .ram .u64 44 97 73) (.store .ram .u64 44 98 74)))
      (.pair (.store .ram .u64 44 99 75) (.pair (.store .ram .u64 44 100 76) (.store .ram .u64 44 101 77)))))
  (.pair
    (.pair
      (.pair (.store .ram .u64 44 102 78) (.pair (.store .ram .u64 44 103 79) (.store .ram .u64 44 104 80)))
      (.pair (.store .ram .u64 44 105 81) (.pair (.store .ram .u64 44 106 82) (.store .ram .u64 44 107 83))))
    (.pair
      (.pair (.store .ram .u64 44 108 84) (.pair (.store .ram .u64 44 109 85) (.store .ram .u64 44 110 86)))
      (.pair (.store .ram .u64 44 111 87) (.pair (.store .ram .u64 44 112 88) (.store .ram .u64 44 113 89)))))

private def kInitPiConsts : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.setConst 114 (0x0000000000000050#64)) (.pair (.setConst 115 (0x0000000000000038#64)) (.setConst 116 (0x0000000000000058#64))))
      (.pair (.setConst 117 (0x0000000000000088#64)) (.pair (.setConst 118 (0x0000000000000090#64)) (.setConst 119 (0x0000000000000018#64)))))
    (.pair
      (.pair (.setConst 120 (0x0000000000000028#64)) (.pair (.setConst 121 (0x0000000000000080#64)) (.setConst 122 (0x0000000000000040#64))))
      (.pair (.setConst 123 (0x00000000000000a8#64)) (.pair (.setConst 124 (0x00000000000000c0#64)) (.setConst 125 (0x0000000000000020#64))))))
  (.pair
    (.pair
      (.pair (.setConst 126 (0x0000000000000078#64)) (.pair (.setConst 127 (0x00000000000000b8#64)) (.setConst 128 (0x0000000000000098#64))))
      (.pair (.setConst 129 (0x0000000000000068#64)) (.pair (.setConst 130 (0x0000000000000060#64)) (.setConst 131 (0x0000000000000010#64)))))
    (.pair
      (.pair (.setConst 132 (0x00000000000000a0#64)) (.pair (.setConst 133 (0x0000000000000070#64)) (.setConst 134 (0x00000000000000b0#64))))
      (.pair (.setConst 135 (0x0000000000000048#64)) (.pair (.setConst 136 (0x0000000000000030#64)) (.setConst 137 (0x0000000000000008#64))))))

private def kInitPiStores : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.store .ram .u64 45 90 114) (.pair (.store .ram .u64 45 91 115) (.store .ram .u64 45 92 116)))
      (.pair (.store .ram .u64 45 93 117) (.pair (.store .ram .u64 45 94 118) (.store .ram .u64 45 95 119))))
    (.pair
      (.pair (.store .ram .u64 45 96 120) (.pair (.store .ram .u64 45 97 121) (.store .ram .u64 45 98 122)))
      (.pair (.store .ram .u64 45 99 123) (.pair (.store .ram .u64 45 100 124) (.store .ram .u64 45 101 125)))))
  (.pair
    (.pair
      (.pair (.store .ram .u64 45 102 126) (.pair (.store .ram .u64 45 103 127) (.store .ram .u64 45 104 128)))
      (.pair (.store .ram .u64 45 105 129) (.pair (.store .ram .u64 45 106 130) (.store .ram .u64 45 107 131))))
    (.pair
      (.pair (.store .ram .u64 45 108 132) (.pair (.store .ram .u64 45 109 133) (.store .ram .u64 45 110 134)))
      (.pair (.store .ram .u64 45 111 135) (.pair (.store .ram .u64 45 112 136) (.store .ram .u64 45 113 137)))))

private def kInitRotConsts : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.setConst 138 (0x0000000000000001#64)) (.pair (.setConst 139 (0x0000000000000003#64)) (.setConst 140 (0x0000000000000006#64))))
      (.pair (.setConst 141 (0x000000000000000a#64)) (.pair (.setConst 142 (0x000000000000000f#64)) (.setConst 143 (0x0000000000000015#64)))))
    (.pair
      (.pair (.setConst 144 (0x000000000000001c#64)) (.pair (.setConst 145 (0x0000000000000024#64)) (.setConst 146 (0x000000000000002d#64))))
      (.pair (.setConst 147 (0x0000000000000037#64)) (.pair (.setConst 148 (0x0000000000000002#64)) (.setConst 149 (0x000000000000000e#64))))))
  (.pair
    (.pair
      (.pair (.setConst 150 (0x000000000000001b#64)) (.pair (.setConst 151 (0x0000000000000029#64)) (.setConst 152 (0x0000000000000038#64))))
      (.pair (.setConst 153 (0x0000000000000008#64)) (.pair (.setConst 154 (0x0000000000000019#64)) (.setConst 155 (0x000000000000002b#64)))))
    (.pair
      (.pair (.setConst 156 (0x000000000000003e#64)) (.pair (.setConst 157 (0x0000000000000012#64)) (.setConst 158 (0x0000000000000027#64))))
      (.pair (.setConst 159 (0x000000000000003d#64)) (.pair (.setConst 160 (0x0000000000000014#64)) (.setConst 161 (0x000000000000002c#64))))))

private def kInitRotStores : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.store .ram .u64 46 90 138) (.pair (.store .ram .u64 46 91 139) (.store .ram .u64 46 92 140)))
      (.pair (.store .ram .u64 46 93 141) (.pair (.store .ram .u64 46 94 142) (.store .ram .u64 46 95 143))))
    (.pair
      (.pair (.store .ram .u64 46 96 144) (.pair (.store .ram .u64 46 97 145) (.store .ram .u64 46 98 146)))
      (.pair (.store .ram .u64 46 99 147) (.pair (.store .ram .u64 46 100 148) (.store .ram .u64 46 101 149)))))
  (.pair
    (.pair
      (.pair (.store .ram .u64 46 102 150) (.pair (.store .ram .u64 46 103 151) (.store .ram .u64 46 104 152)))
      (.pair (.store .ram .u64 46 105 153) (.pair (.store .ram .u64 46 106 154) (.store .ram .u64 46 107 155))))
    (.pair
      (.pair (.store .ram .u64 46 108 156) (.pair (.store .ram .u64 46 109 157) (.store .ram .u64 46 110 158)))
      (.pair (.store .ram .u64 46 111 159) (.pair (.store .ram .u64 46 112 160) (.store .ram .u64 46 113 161)))))

private def kInitTables : StoreWorldStmt :=
  .pair (.pair kInitRcConsts (.pair kInitOffConsts kInitRcStores))
        (.pair (.pair kInitPiConsts kInitPiStores) (.pair kInitRotConsts kInitRotStores))

private def kStateInitBody : StoreWorldStmt :=
  .pair (.pair (.binOp .shl 163 162 7) (.binOp .band 164 163 29))
    (.ifNz 53
      (.pair (.load .ram .u64 165 1 164) (.store .ram .u64 0 164 165))
      (.store .ram .u64 0 164 4))

private def kStateInitLoop : StoreWorldStmt :=
  .forLoop 14 162 kStateInitBody

private def kAbsPre : StoreWorldStmt :=
  .pair (.setConst 166 (0x0000000000000000#64)) (.pair (.setConst 167 (0x0000000000000000#64)) (.setConst 168 (0x0000000000000010#64)))

private def kAbsXorByteBody : StoreWorldStmt :=
  .pair
  (.pair (.binOp .band 174 173 29) (.pair (.binOp .add 175 166 173) (.binOp .band 176 175 36)))
  (.pair
    (.pair (.load .ram .u8 177 0 174) (.load .ram .u8 178 1 176))
    (.pair (.binOp .bxor 179 177 178) (.store .ram .u8 0 174 179)))

private def kAbsPartPad : StoreWorldStmt :=
  .pair
  (.pair
    (.pair (.binOp .band 180 171 29) (.load .ram .u8 181 0 180))
    (.pair (.binOp .bxor 182 181 51) (.pair (.store .ram .u8 0 180 182) (.binOp .sub 183 50 5))))
  (.pair
    (.pair (.binOp .band 184 183 29) (.load .ram .u8 185 0 184))
    (.pair (.binOp .bxor 186 185 41) (.pair (.store .ram .u8 0 184 186) (.copy 167 5))))

private def kThetaCBody : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.binOp .shl 189 188 7) (.binOp .band 190 189 29))
      (.pair (.binOp .add 191 190 16) (.pair (.binOp .band 192 191 29) (.binOp .add 193 190 21))))
    (.pair
      (.pair (.binOp .band 194 193 29) (.binOp .add 195 190 23))
      (.pair (.binOp .band 196 195 29) (.pair (.binOp .add 197 190 26) (.binOp .band 198 197 29)))))
  (.pair
    (.pair
      (.pair (.load .ram .u64 199 0 190) (.load .ram .u64 200 0 192))
      (.pair (.load .ram .u64 201 0 194) (.pair (.load .ram .u64 202 0 196) (.load .ram .u64 203 0 198))))
    (.pair
      (.pair (.binOp .bxor 204 199 200) (.binOp .bxor 205 201 202))
      (.pair (.binOp .bxor 206 204 205) (.pair (.binOp .bxor 207 206 203) (.store .ram .u64 42 190 207)))))

private def kThetaCLoop : StoreWorldStmt :=
  .forLoop 9 188 kThetaCBody

private def kThetaDLoads : StoreWorldStmt :=
  .pair
  (.pair (.load .ram .u64 208 42 90) (.load .ram .u64 209 42 91))
  (.pair (.load .ram .u64 210 42 92) (.pair (.load .ram .u64 211 42 93) (.load .ram .u64 212 42 94)))

private def kThetaDCalc : StoreWorldStmt :=
  .pair
  (.pair
    (.pair
      (.pair (.binOp .shl 213 209 5) (.binOp .shr 214 209 18))
      (.pair (.binOp .bor 215 213 214) (.pair (.binOp .bxor 216 212 215) (.binOp .shl 217 210 5))))
    (.pair
      (.pair (.binOp .shr 218 210 18) (.binOp .bor 219 217 218))
      (.pair (.binOp .bxor 220 208 219) (.pair (.binOp .shl 221 211 5) (.binOp .shr 222 211 18)))))
  (.pair
    (.pair
      (.pair (.binOp .bor 223 221 222) (.binOp .bxor 224 209 223))
      (.pair (.binOp .shl 225 212 5) (.pair (.binOp .shr 226 212 18) (.binOp .bor 227 225 226))))
    (.pair
      (.pair (.binOp .bxor 228 210 227) (.binOp .shl 229 208 5))
      (.pair (.binOp .shr 230 208 18) (.pair (.binOp .bor 231 229 230) (.binOp .bxor 232 211 231)))))

private def kThetaDStores : StoreWorldStmt :=
  .pair
  (.pair (.store .ram .u64 43 90 216) (.store .ram .u64 43 91 220))
  (.pair (.store .ram .u64 43 92 224) (.pair (.store .ram .u64 43 93 228) (.store .ram .u64 43 94 232)))

private def kThetaD : StoreWorldStmt :=
  .pair kThetaDLoads (.pair kThetaDCalc kThetaDStores)

private def kThetaXorInnerBody : StoreWorldStmt :=
  .pair
  (.pair
    (.pair (.binOp .shl 189 188 7) (.binOp .band 235 189 18))
    (.pair (.load .ram .u64 236 43 235) (.binOp .add 237 234 189)))
  (.pair
    (.pair (.binOp .band 238 237 29) (.load .ram .u64 239 0 238))
    (.pair (.binOp .bxor 240 239 236) (.store .ram .u64 0 238 240)))

private def kThetaXorLoop : StoreWorldStmt :=
  .forLoop 9 233 (.pair (.binOp .mul 234 233 16) (.forLoop 9 188 kThetaXorInnerBody))

private def kRhoPiStepBody (curSlot stepSlot : Nat) : StoreWorldStmt :=
  .pair
  (.pair
    (.pair (.binOp .shl 243 stepSlot 7) (.pair (.binOp .band 244 243 29) (.load .ram .u64 245 45 244)))
    (.pair (.binOp .band 246 245 29) (.pair (.load .ram .u64 247 46 244) (.binOp .sub 248 19 247))))
  (.pair
    (.pair (.load .ram .u64 249 0 246) (.pair (.binOp .shl 250 curSlot 247) (.binOp .shr 251 curSlot 248)))
    (.pair (.binOp .bor 252 250 251) (.pair (.store .ram .u64 0 246 252) (.copy curSlot 249))))

private def kRhoPiBlock (curSlot stepSlot : Nat) : StoreWorldStmt :=
  .pair (.load .ram .u64 curSlot 0 91) (.forLoop 13 stepSlot (kRhoPiStepBody curSlot stepSlot))

private def kChiIdx : StoreWorldStmt :=
  .pair
  (.pair
    (.pair (.binOp .mul 253 233 16) (.binOp .band 254 253 29))
    (.pair (.binOp .add 255 253 91) (.pair (.binOp .band 256 255 29) (.binOp .add 257 253 92))))
  (.pair
    (.pair (.binOp .band 258 257 29) (.binOp .add 259 253 93))
    (.pair (.binOp .band 260 259 29) (.pair (.binOp .add 261 253 94) (.binOp .band 262 261 29))))

private def kChiLoads : StoreWorldStmt :=
  .pair
  (.pair (.load .ram .u64 263 0 254) (.load .ram .u64 264 0 256))
  (.pair (.load .ram .u64 265 0 258) (.pair (.load .ram .u64 266 0 260) (.load .ram .u64 267 0 262)))

private def kChiCalc : StoreWorldStmt :=
  .pair
  (.pair
    (.pair (.binOp .bxor 268 263 38) (.pair (.binOp .bxor 269 264 38) (.binOp .bxor 270 265 38)))
    (.pair
      (.pair (.binOp .bxor 271 266 38) (.binOp .bxor 272 267 38))
      (.pair (.binOp .band 273 269 265) (.binOp .bxor 274 263 273))))
  (.pair
    (.pair
      (.pair (.binOp .band 275 270 266) (.binOp .bxor 276 264 275))
      (.pair (.binOp .band 277 271 267) (.binOp .bxor 278 265 277)))
    (.pair
      (.pair (.binOp .band 279 272 263) (.binOp .bxor 280 266 279))
      (.pair (.binOp .band 281 268 264) (.binOp .bxor 282 267 281))))

private def kChiStores : StoreWorldStmt :=
  .pair
  (.pair (.store .ram .u64 0 254 274) (.store .ram .u64 0 256 276))
  (.pair (.store .ram .u64 0 258 278) (.pair (.store .ram .u64 0 260 280) (.store .ram .u64 0 262 282)))

private def kChiLoop : StoreWorldStmt :=
  .forLoop 9 233 (.pair (.pair kChiIdx kChiLoads) (.pair kChiCalc kChiStores))

private def kIota (rndSlot : Nat) : StoreWorldStmt :=
  .pair
  (.pair (.binOp .shl 283 rndSlot 7) (.pair (.binOp .band 284 283 29) (.load .ram .u64 285 44 284)))
  (.pair (.load .ram .u64 286 0 90) (.pair (.binOp .bxor 287 286 285) (.store .ram .u64 0 90 287)))

private def kPermRound (rndSlot curSlot stepSlot : Nat) : StoreWorldStmt :=
  .pair (.pair kThetaCLoop (.pair kThetaD kThetaXorLoop))
        (.pair (kRhoPiBlock curSlot stepSlot) (.pair kChiLoop (kIota rndSlot)))

private def kPermLoop (rndSlot curSlot stepSlot : Nat) : StoreWorldStmt :=
  .forLoop 13 rndSlot (kPermRound rndSlot curSlot stepSlot)

private def kAbsSpongeStep : StoreWorldStmt :=
  .pair (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171))
    (.ifNz 172
      (.pair (.forLoop 50 173 kAbsXorByteBody) (.binOp .add 166 166 50))
      (.pair (.forLoop 171 173 kAbsXorByteBody) kAbsPartPad))

private def kAbsorbLoop : StoreWorldStmt :=
  .forLoop 168 169
    (.pair (.binOp .eq 170 167 4)
      (.ifNz 170
        (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep)
               (kPermLoop 187 241 242))
        .nop))

private def kRawOutBody : StoreWorldStmt :=
  .pair
  (.pair (.binOp .shl 289 288 7) (.binOp .band 290 289 29))
  (.pair (.load .ram .u64 291 0 290) (.store .ram .u64 47 290 291))

private def kSqueezeCopyInner : StoreWorldStmt :=
  .pair
  (.pair (.binOp .band 298 296 29) (.binOp .band 299 292 32))
  (.pair (.load .ram .u8 300 0 298) (.pair (.store .ram .u8 47 299 300) (.binOp .add 292 292 5)))

private def kSqueezeLoop : StoreWorldStmt :=
  .forLoop 293 294
    (.pair (.binOp .ult 295 292 52)
      (.ifNz 295
        (.pair
          (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
          (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop)))
        .nop))

private def kOutputPhase : StoreWorldStmt :=
  .ifNz 53
    (.forLoop 14 288 kRawOutBody)
    (.pair (.pair (.setConst 292 (0x0000000000000000#64)) (.setConst 293 (0x0000000000000008#64))) kSqueezeLoop)

private def kValidBody : StoreWorldStmt :=
  .pair (.pair kInitTables kStateInitLoop)
        (.pair (.pair kAbsPre kAbsorbLoop) kOutputPhase)

def keccakF1600Prog : StoreWorldProg where
  numSlots := 305
  frameBytes := 2448
  retSlot := 48
  body := .pair (.pair kPrefix1 (.pair kPrefix2 kPrefix3))
                (.pair kDispatchOp (.ifNz 49 kValidBody .nop))

def keccakF1600EntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 1024), (1, 2048)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def keccakF1600Chunks : List (List UInt8) :=
([
  [0x53, 0x48, 0x81, 0xec, 0x90, 0x09, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x19, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x3f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x01],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x08, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x04, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01],
  [0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0xb8],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x35, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0xc3, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9f, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x55, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x80, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0x13, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x55, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0x63, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x52, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x85],
  [0xc0, 0x0f, 0x84, 0x55, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x18, 0x31, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x82, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x80, 0x00, 0x80],
  [0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x8b, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02],
  [0x00, 0x00, 0x48, 0xb8, 0x09, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x8a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x09, 0x80, 0x00, 0x80, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x0a, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x8b, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x8b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00],
  [0x48, 0xb8, 0x89, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x0a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x0a, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0xb8],
  [0x80, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x08, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x58, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03],
  [0x00, 0x00, 0x48, 0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x90, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x98, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xa8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00],
  [0x48, 0xb8, 0xb0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x80, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x88, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x90, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x03],
  [0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xa8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00, 0x48, 0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00],
  [0x48, 0xb8, 0x98, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0xb8, 0xb0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0xb8],
  [0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xa0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xd8, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x03, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x20, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x15, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00],
  [0x48, 0xb8, 0x1c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x24, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x2d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x37, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x0e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x1b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0xb8],
  [0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x19, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x2b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x3e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x27, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x3d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x05, 0x00, 0x00, 0x48, 0xb8, 0x2c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x08, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x80, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb8, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x04, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x04, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x00, 0x05, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x3d, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x05],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0xe9, 0x1c, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00, 0xe9, 0x2f, 0xff, 0xff, 0xff, 0x48],
  [0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x05, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x4c, 0x11, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x05],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x01, 0x11, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0xe9, 0x6d, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x05, 0x00],
  [0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x05, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x1c, 0x01, 0x00, 0x00, 0x31],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd9, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70],
  [0x05, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x31, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0xe9, 0x0e, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x30],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0xe9, 0x03, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd9, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x20, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x05, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x05, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x05, 0x00, 0x00, 0xe9, 0x0e, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x05],
  [0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x05],
  [0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x05, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0],
  [0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x05, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x05, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x46, 0x0d, 0x00],
  [0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x3a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x05],
  [0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x68, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x06],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0xe9, 0xad, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84],
  [0x24, 0xa8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0],
  [0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00],
  [0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x06],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x06, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x07, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x07, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x07, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x07, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x07, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x40, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x06, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x06, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x4a, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x50, 0x07, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xf3, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x60, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x07, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70],
  [0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0xe9, 0xf4, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0xe9, 0x9d, 0xfe, 0xff, 0xff, 0x48],
  [0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x07, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x55, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x90, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xa0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48],
  [0x89, 0x84, 0x24, 0xb8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x07, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x07, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x88, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x07, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x07, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xd8, 0x07, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x07, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90],
  [0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x07, 0x00, 0x00, 0xe9, 0x92, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd4, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xf8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x08, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x08, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x30, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x30, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x68, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x58, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88],
  [0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xa0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x08],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x08, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x08, 0x00, 0x00, 0x48, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x48, 0x07, 0x00, 0x00, 0xe9, 0x13, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x08, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x08, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x05],
  [0x00, 0x00, 0xe9, 0xa1, 0xf2, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x05, 0x00, 0x00, 0xe9, 0x9b, 0xee, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xae, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x09, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x00, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x86, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x09, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x09, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x09],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x09, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x09, 0x00, 0x00, 0xe9, 0x61, 0xff, 0xff, 0xff, 0xe9, 0x34, 0x0f, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0x28, 0x09, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x09, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xed, 0x0e, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x09, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xa2, 0x0e, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd9, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x09, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x8e, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x09, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x09, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x60, 0x09, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x09, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x09, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x09, 0x00, 0x00, 0xe9, 0x0e, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68],
  [0x09, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x6e, 0x0d, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x46, 0x0d, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x3a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xb8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x20, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x70, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x06, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0xe9, 0xad, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xc0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x06],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x06, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x06, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x06, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x06, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x07, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x07, 0x00, 0x00, 0x48, 0x31, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x20, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x07, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x28, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x07, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x06, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x07, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x06, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x06, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x00, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x4a, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x50, 0x07, 0x00, 0x00, 0x31],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xf3, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xe8, 0x05, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x60, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xe8, 0x05, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x78, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x07, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84],
  [0x24, 0xe0, 0x05, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x05, 0x00, 0x00, 0xe9, 0xf4, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0xe9, 0x9d, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x09, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x55, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48],
  [0x89, 0x84, 0x24, 0x98, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x07, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xa8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xb8, 0x07, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x07, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48],
  [0x89, 0x84, 0x24, 0xd0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x07, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x07, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x07, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x07, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x09, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x09, 0x00, 0x00, 0xe9, 0x92, 0xfe, 0xff],
  [0xff, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd4, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x07, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x10, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xe8, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0],
  [0x07, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48],
  [0x89, 0x84, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x08, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x80, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x70, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x08],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8],
  [0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x08, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x08, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x08, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x08, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x07, 0x00, 0x00, 0xe9, 0x13, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x09, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x08, 0x00, 0x00, 0x48, 0x8b],
  [0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x08, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x08, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x08, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x08, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x09, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x09, 0x00, 0x00, 0xe9, 0xa1, 0xf2, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x30, 0x09, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x09, 0x00, 0x00, 0xe9, 0xfa, 0xf0, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x90, 0x09, 0x00, 0x00, 0x5b, 0xc3]
])
/-! ============================================================================
    SECTION 2: Exact Reflective Byte Validation, Stack Bound, DefInit & Non-Vacuity
    ============================================================================ -/

theorem keccakF1600_validate_linked :
    validateStoreWorldLinked keccakF1600Prog [] keccakF1600Chunks keccakF1600Chunks = true := rfl

theorem keccakF1600_static_stack_bound :
    swStaticStackBound keccakF1600Prog [] = 2456 := rfl

theorem keccakF1600_entry_pre_sat :
    checkSWEntryPreSat keccakF1600EntryPre = true := rfl

theorem keccakF1600_def_init :
    checkSWProgDefInit keccakF1600Prog = true := rfl

theorem keccakF1600_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 2456 init.readable writable ∧
      SWEntryPreSat keccakF1600EntryPre init writable :=
  checkSWEntryPreSat_sound_full keccakF1600EntryPre 2456 (by decide) rfl

/-! ============================================================================
    SECTION 3: Reusable Loop-Invariant, Range-Safety & BitVec Arithmetic Machinery
    ============================================================================ -/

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
  | setConst dst imm =>
    intro s hs e w
    simp only [swWritesAllGt, decide_eq_true_eq] at h
    exact updateSlot_ne (by omega)
  | copy dst src =>
    intro s hs e w
    simp only [swWritesAllGt, decide_eq_true_eq] at h
    exact updateSlot_ne (by omega)
  | binOp op dst lhs rhs =>
    intro s hs e w
    simp only [swWritesAllGt, decide_eq_true_eq] at h
    exact updateSlot_ne (by omega)
  | load rc lw dst base idx =>
    intro s hs e w
    simp only [swWritesAllGt, decide_eq_true_eq] at h
    exact updateSlot_ne (by omega)
  | loadBE rc lw dst base idx =>
    intro s hs e w
    simp only [swWritesAllGt, decide_eq_true_eq] at h
    exact updateSlot_ne (by omega)
  | store _ _ _ _ _ => intro _ _ _ _; rfl
  | storeBE _ _ _ _ _ => intro _ _ _ _; rfl
  | call _ _ _ _ => intro _ _ _ _; rfl
  | callSW _ _ _ _ => intro _ _ _ _; rfl
  | ifNz cond t eBody ihT ihE =>
    intro s hs e w
    simp only [swWritesAllGt, Bool.and_eq_true] at h
    simp only [evalStoreWorldStmt]
    split
    · exact ihT h.1 s hs e w
    · exact ihE h.2 s hs e w
  | forLoop countSlot iterSlot body ihB =>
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

private theorem bv64_and_255_le (x : BitVec 64) : (x &&& 255#64).toNat ≤ 255 := by
  rw [BitVec.toNat_and]
  have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem bv64_and_63_le (x : BitVec 64) : (x &&& 63#64).toNat ≤ 63 := by
  rw [BitVec.toNat_and]
  have h63 : (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem bv64_and_511_le (x : BitVec 64) : (x &&& 511#64).toNat ≤ 511 := by
  rw [BitVec.toNat_and]
  have h511 : (511#64 : BitVec 64).toNat = 2 ^ 9 - 1 := rfl
  rw [h511, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem bv64_and_1023_le (x : BitVec 64) : (x &&& 1023#64).toNat ≤ 1023 := by
  rw [BitVec.toNat_and]
  have h1023 : (1023#64 : BitVec 64).toNat = 2 ^ 10 - 1 := rfl
  rw [h1023, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem spanInRanges_and255_u64 {base : BitVec 64} {cap : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 263 ≤ cap) (hcapLt : cap < 2 ^ 62) (x : BitVec 64) :
    inAnyRangeSpanB (base + (x &&& 255#64)) 8 ranges = true :=
  spanInRanges_sub_offset hspan (by omega) hcapLt (x &&& 255#64) 8 (by decide)
    (by have := bv64_and_255_le x; omega)

private theorem spanInRanges_and255_u8 {base : BitVec 64} {cap : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 256 ≤ cap) (hcapLt : cap < 2 ^ 62) (x : BitVec 64) :
    inAnyRangeSpanB (base + (x &&& 255#64)) 1 ranges = true :=
  spanInRanges_sub_offset hspan (by omega) hcapLt (x &&& 255#64) 1 (by decide)
    (by have := bv64_and_255_le x; omega)

private theorem spanInRanges_and1023_u8 {base : BitVec 64} {cap : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 1024 ≤ cap) (hcapLt : cap < 2 ^ 62) (x : BitVec 64) :
    inAnyRangeSpanB (base + (x &&& 1023#64)) 1 ranges = true :=
  spanInRanges_sub_offset hspan (by omega) hcapLt (x &&& 1023#64) 1 (by decide)
    (by have := bv64_and_1023_le x; omega)

private theorem spanInRanges_ptrPlus_and255_u64 {base : BitVec 64} {cap pOff : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hfit : pOff + 263 ≤ cap) (hcapLt : cap < 2 ^ 62) (x : BitVec 64) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + (x &&& 255#64)) 8 ranges = true :=
  spanInRanges_ptrPlus_sub_offset hspan (by omega) hcapLt pOff (x &&& 255#64) 8 (by decide)
    (by have := bv64_and_255_le x; omega)

private theorem spanInRanges_ptrPlus_and63_u64 {base : BitVec 64} {cap pOff : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hfit : pOff + 71 ≤ cap) (hcapLt : cap < 2 ^ 62) (x : BitVec 64) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + (x &&& 63#64)) 8 ranges = true :=
  spanInRanges_ptrPlus_sub_offset hspan (by omega) hcapLt pOff (x &&& 63#64) 8 (by decide)
    (by have := bv64_and_63_le x; omega)

private theorem spanInRanges_ptrPlus_and511_u8 {base : BitVec 64} {cap pOff : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hfit : pOff + 512 ≤ cap) (hcapLt : cap < 2 ^ 62) (x : BitVec 64) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + (x &&& 511#64)) 1 ranges = true :=
  spanInRanges_ptrPlus_sub_offset hspan (by omega) hcapLt pOff (x &&& 511#64) 1 (by decide)
    (by have := bv64_and_511_le x; omega)

private theorem spanInRanges_ptrPlus_const_u64 {base off : BitVec 64} {cap pOff : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62) (hfit : pOff + off.toNat + 8 ≤ cap) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + off) 8 ranges = true :=
  spanInRanges_ptrPlus_sub_offset hspan hcap hcapLt pOff off 8 (by decide) hfit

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
    exact ⟨hsafe, ih (base + 1) _ _ (hiter _ _ hinv1)⟩

private theorem swStmtSafe_pair {r w : List MemRange} {s1 s2 : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (h1 : SWStmtSafe [] r w s1 e st)
    (h2 : SWStmtSafe [] r w s2 (evalStoreWorldStmt [] s1 e st).1 (evalStoreWorldStmt [] s1 e st).2) :
    SWStmtSafe [] r w (.pair s1 s2) e st := ⟨h1, h2⟩

private theorem swStmtSafe_ifNz_nop {r w : List MemRange} {cond : Nat} {t : StoreWorldStmt}
    {e : SlotEnv} {st : World}
    (ht : (e cond != 0#64) = true → SWStmtSafe [] r w t e st) :
    SWStmtSafe [] r w (.ifNz cond t .nop) e st := by
  change (if (e cond != 0#64) = true then SWStmtSafe [] r w t e st else True)
  split
  · exact ht ‹_›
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
    SECTION 4: Loop-Invariant Safety Proof (`SWProgSafe keccakF1600Prog []`)
               & Full 14,509-Byte Hardware Refinement (`keccakF1600_sw_pcc_sound`)
    ============================================================================ -/

private def kPrefixAll : StoreWorldStmt :=
  .pair kPrefix1 (.pair kPrefix2 kPrefix3)

private def kBaseEnv (ctx io op len : BitVec 64) : SlotEnv :=
  (evalStoreWorldStmt [] kPrefixAll (initSlotEnv ctx io op len) { mem := fun _ => 0 }).1

private def KBaseEq (ctx io op len : BitVec 64) (e : SlotEnv) : Prop :=
  ∀ s ≤ 47, e s = kBaseEnv ctx io op len s

private def KOffEq (e : SlotEnv) : Prop :=
  e 90 = 0#64 ∧ e 91 = 8#64 ∧ e 92 = 16#64 ∧ e 93 = 24#64 ∧ e 94 = 32#64

private def KRunInv (ctx io op len : BitVec 64) (e : SlotEnv) : Prop :=
  KBaseEq ctx io op len e ∧ KOffEq e

private theorem kBaseEnv_eq_prefix (ctx io op len : BitVec 64) (mem : Mem) :
    ∀ s ≤ 47, (evalStoreWorldStmt [] kPrefixAll (initSlotEnv ctx io op len) { mem := mem }).1 s =
      kBaseEnv ctx io op len s := by
  intro s _
  rfl

private theorem kBaseEq_preserved {ctx io op len : BitVec 64} (stmt : StoreWorldStmt)
    (hgt : swWritesAllGt 47 stmt = true) {e : SlotEnv} {w : World}
    (hb : KBaseEq ctx io op len e) :
    KBaseEq ctx io op len (evalStoreWorldStmt [] stmt e w).1 :=
  fun s hs => (evalSW_preserves_le 47 stmt hgt s hs e w).trans (hb s hs)

private theorem kRunInv_preserved {ctx io op len : BitVec 64} (stmt : StoreWorldStmt)
    (hgt : swWritesAllGt 113 stmt = true) {e : SlotEnv} {w : World}
    (hi : KRunInv ctx io op len e) :
    KRunInv ctx io op len (evalStoreWorldStmt [] stmt e w).1 := by
  have h113 := evalSW_preserves_le 113 stmt hgt
  refine ⟨fun s hs => (h113 s (by omega) e w).trans (hi.1 s hs),
          (h113 90 (by omega) e w).trans hi.2.1,
          (h113 91 (by omega) e w).trans hi.2.2.1,
          (h113 92 (by omega) e w).trans hi.2.2.2.1,
          (h113 93 (by omega) e w).trans hi.2.2.2.2.1,
          (h113 94 (by omega) e w).trans hi.2.2.2.2.2⟩

private theorem kRunInv_update_gt {ctx io op len : BitVec 64} {e : SlotEnv} {s : Nat}
    {v : BitVec 64} (hgt : 113 < s) (hi : KRunInv ctx io op len e) :
    KRunInv ctx io op len (updateSlot e s v) :=
  ⟨fun k hk => (updateSlot_ne (by omega)).trans (hi.1 k hk),
   (updateSlot_ne (by omega)).trans hi.2.1,
   (updateSlot_ne (by omega)).trans hi.2.2.1,
   (updateSlot_ne (by omega)).trans hi.2.2.2.1,
   (updateSlot_ne (by omega)).trans hi.2.2.2.2.1,
   (updateSlot_ne (by omega)).trans hi.2.2.2.2.2⟩

private theorem kBaseEnv_s0  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 0  = ctx := rfl
private theorem kBaseEnv_s1  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 1  = io := rfl
private theorem kBaseEnv_s3  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 3  = len := rfl
private theorem kBaseEnv_s4  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 4  = 0#64 := rfl
private theorem kBaseEnv_s5  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 5  = 1#64 := rfl
private theorem kBaseEnv_s7  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 7  = 3#64 := rfl
private theorem kBaseEnv_s9  (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 9  = 5#64 := rfl
private theorem kBaseEnv_s13 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 13 = 24#64 := rfl
private theorem kBaseEnv_s14 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 14 = 25#64 := rfl
private theorem kBaseEnv_s18 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 18 = 63#64 := rfl
private theorem kBaseEnv_s19 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 19 = 64#64 := rfl
private theorem kBaseEnv_s20 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 20 = 72#64 := rfl
private theorem kBaseEnv_s22 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 22 = 104#64 := rfl
private theorem kBaseEnv_s25 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 25 = 136#64 := rfl
private theorem kBaseEnv_s29 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 29 = 255#64 := rfl
private theorem kBaseEnv_s32 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 32 = 511#64 := rfl
private theorem kBaseEnv_s33 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 33 = 512#64 := rfl
private theorem kBaseEnv_s35 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 35 = 864#64 := rfl
private theorem kBaseEnv_s36 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 36 = 1023#64 := rfl
private theorem kBaseEnv_s37 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 37 = 1024#64 := rfl
private theorem kBaseEnv_s42 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 42 = ctx + 200#64 := rfl
private theorem kBaseEnv_s43 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 43 = ctx + 240#64 := rfl
private theorem kBaseEnv_s44 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 44 = ctx + 288#64 := rfl
private theorem kBaseEnv_s45 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 45 = ctx + 480#64 := rfl
private theorem kBaseEnv_s46 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 46 = ctx + 672#64 := rfl
private theorem kBaseEnv_s47 (ctx io op len : BitVec 64) : kBaseEnv ctx io op len 47 = io + 1024#64 := rfl

private theorem kDispatchOp_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (e : SlotEnv) (st : World) (hb : KBaseEq ctx io op len e) :
    SWStmtSafe [] r w kDispatchOp e st := by
  unfold kDispatchOp kDispOp2 kDispOp3 kDispOp4
  simp only [SWStmtSafe]
  split
  · exact swStmtSafe_of_pureArith r w kDispOp1Then (by decide) e st
  · split
    · refine ⟨trivial, ?_⟩
      split
      · exact swStmtSafe_of_pureArith r w kDispOp2Ok (by decide) _ _
      · trivial
    · split
      · refine ⟨trivial, ?_⟩
        split
        · exact swStmtSafe_of_pureArith r w kDispOp3Ok (by decide) _ _
        · trivial
      · split
        · refine ⟨?_, ?_⟩
          · simp only [kDispOp4Pre, SWStmtSafe, evalStoreWorldStmt, updateSlot,
              LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨trivial, trivial, ?_⟩, trivial, trivial⟩
            rw [hb 0 (by decide), hb 35 (by decide), kBaseEnv_s0, kBaseEnv_s35]
            exact spanInRanges_sub_offset hctxR (by decide) (by decide) 864#64 8 (by decide) (by decide)
          · refine ⟨?_, swStmtSafe_of_pureArith r w kDispOp4Check (by decide) _ _, ?_⟩
            · split <;> trivial
            · split
              · exact swStmtSafe_of_pureArith r w kDispOp4Ok (by decide) _ _
              · trivial
        · trivial

private theorem kDispatchOp_valid_bounds (ctx io op len : BitVec 64) (mem : Mem) :
    let p0 := evalStoreWorldStmt [] kPrefixAll (initSlotEnv ctx io op len) { mem := mem }
    let p1 := evalStoreWorldStmt [] kDispatchOp p0.1 p0.2
    (p1.1 49 != 0#64) = true →
      (p1.1 50).toNat ≤ 136 ∧ ((p1.1 53 != 0#64) = true ∨ len.toNat ≤ 1024) := by
  intro p0 p1 hv
  have h50_0 : p0.1 50 = 136#64 := rfl
  have h49_0 : p0.1 49 = 0#64 := rfl
  have h3_0 : p0.1 3 = len := rfl
  have h37_0 : p0.1 37 = 1024#64 := rfl
  have h22_0 : p0.1 22 = 104#64 := rfl
  have h20_0 : p0.1 20 = 72#64 := rfl
  have h25_0 : p0.1 25 = 136#64 := rfl
  have h5_0 : p0.1 5 = 1#64 := rfl
  have h1024_le : BitVec.ule len 1024#64 = true → len.toNat ≤ 1024 := by
    intro hle; simp only [BitVec.ule, decide_eq_true_eq] at hle
    have h1024 : (1024#64 : BitVec 64).toNat = 1024 := rfl; omega
  change ((evalStoreWorldStmt [] kDispatchOp p0.1 p0.2).1 49 != 0#64) = true at hv
  change ((evalStoreWorldStmt [] kDispatchOp p0.1 p0.2).1 50).toNat ≤ 136 ∧
    (((evalStoreWorldStmt [] kDispatchOp p0.1 p0.2).1 53 != 0#64) = true ∨ len.toNat ≤ 1024)
  unfold kDispatchOp at hv ⊢
  rw [show evalStoreWorldStmt [] (.ifNz 54 kDispOp1Then kDispOp2) p0.1 p0.2 =
      if (p0.1 54 != 0#64) = true then evalStoreWorldStmt [] kDispOp1Then p0.1 p0.2
      else evalStoreWorldStmt [] kDispOp2 p0.1 p0.2 from rfl] at hv ⊢
  by_cases hc54 : (p0.1 54 != 0#64) = true
  · simp only [hc54, ↓reduceIte, kDispOp1Then, evalStoreWorldStmt, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, h50_0, h5_0] at hv ⊢
    exact ⟨by decide, Or.inl (by decide)⟩
  · simp only [hc54] at hv ⊢
    unfold kDispOp2 at hv ⊢
    rw [show evalStoreWorldStmt [] (.ifNz 55 _ kDispOp3) p0.1 p0.2 =
        if (p0.1 55 != 0#64) = true then
          evalStoreWorldStmt [] (.pair (.binOp .ule 58 3 37) (.ifNz 58 kDispOp2Ok (.setConst 48 0xffffffffffffffff#64))) p0.1 p0.2
        else evalStoreWorldStmt [] kDispOp3 p0.1 p0.2 from rfl] at hv ⊢
    by_cases hc55 : (p0.1 55 != 0#64) = true
    · simp only [hc55, ↓reduceIte] at hv ⊢
      by_cases hule : BitVec.ule len 1024#64 = true
      · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, h3_0, h37_0, hule, kDispOp2Ok, h22_0,
          show ((1#64 : BitVec 64) != 0#64) = true from rfl]
        exact ⟨by decide, Or.inr (h1024_le hule)⟩
      · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, h3_0, h37_0, hule, bne_self_eq_false, h49_0] at hv
    · simp only [hc55] at hv ⊢
      unfold kDispOp3 at hv ⊢
      rw [show evalStoreWorldStmt [] (.ifNz 56 _ kDispOp4) p0.1 p0.2 =
          if (p0.1 56 != 0#64) = true then
            evalStoreWorldStmt [] (.pair (.binOp .ule 59 3 37) (.ifNz 59 kDispOp3Ok (.setConst 48 0xffffffffffffffff#64))) p0.1 p0.2
          else evalStoreWorldStmt [] kDispOp4 p0.1 p0.2 from rfl] at hv ⊢
      by_cases hc56 : (p0.1 56 != 0#64) = true
      · simp only [hc56, ↓reduceIte] at hv ⊢
        by_cases hule : BitVec.ule len 1024#64 = true
        · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
            Bool.false_eq_true, ↓reduceIte, h3_0, h37_0, hule, kDispOp3Ok, h20_0,
            show ((1#64 : BitVec 64) != 0#64) = true from rfl]
          exact ⟨by decide, Or.inr (h1024_le hule)⟩
        · simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq,
            Bool.false_eq_true, ↓reduceIte, h3_0, h37_0, hule, bne_self_eq_false, h49_0] at hv
      · simp only [hc56] at hv ⊢
        unfold kDispOp4 at hv ⊢
        rw [show evalStoreWorldStmt [] (.ifNz 57 _ .nop) p0.1 p0.2 =
            if (p0.1 57 != 0#64) = true then
              evalStoreWorldStmt [] (.pair kDispOp4Pre (.pair (.ifNz 63 (.copy 62 61) .nop) (.pair kDispOp4Check (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64))))) p0.1 p0.2
            else (p0.1, p0.2) from rfl] at hv ⊢
        by_cases hc57 : (p0.1 57 != 0#64) = true
        · simp only [hc57, ↓reduceIte] at hv ⊢
          rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq] at hv ⊢
          let q1 := evalStoreWorldStmt [] kDispOp4Pre p0.1 p0.2
          let q2 := evalStoreWorldStmt [] (.ifNz 63 (.copy 62 61) .nop) q1.1 q1.2
          let q3 := evalStoreWorldStmt [] kDispOp4Check q2.1 q2.2
          have hq1_60 : q1.1 60 = if BitVec.ule len 1024#64 then 1#64 else 0#64 := by
            simp only [q1, kDispOp4Pre, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
              Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h3_0, h37_0]
          have hq1_49 : q1.1 49 = 0#64 := by
            simp only [q1, kDispOp4Pre, evalStoreWorldStmt, updateSlot,
              Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h49_0]
          have hq1_25 : q1.1 25 = 136#64 := by
            simp only [q1, kDispOp4Pre, evalStoreWorldStmt, updateSlot,
              Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h25_0]
          have hq2_60 : q2.1 60 = if BitVec.ule len 1024#64 then 1#64 else 0#64 := by
            dsimp only [q2, evalStoreWorldStmt]; split
            · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq1_60]
            · exact hq1_60
          have hq2_49 : q2.1 49 = 0#64 := by
            dsimp only [q2, evalStoreWorldStmt]; split
            · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq1_49]
            · exact hq1_49
          have hq2_25 : q2.1 25 = 136#64 := by
            dsimp only [q2, evalStoreWorldStmt]; split
            · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq1_25]
            · exact hq1_25
          have hq3_65 : q3.1 65 = (if BitVec.ule len 1024#64 then 1#64 else 0#64) &&& q3.1 64 := by
            simp only [q3, kDispOp4Check, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
              Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq2_60]
          have hq3_49 : q3.1 49 = 0#64 := by
            simp only [q3, kDispOp4Check, evalStoreWorldStmt, updateSlot,
              Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq2_49]
          have hq3_25 : q3.1 25 = 136#64 := by
            simp only [q3, kDispOp4Check, evalStoreWorldStmt, updateSlot,
              Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq2_25]
          change ((evalStoreWorldStmt [] (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64)) q3.1 q3.2).1 49 != 0#64) = true at hv
          change ((evalStoreWorldStmt [] (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64)) q3.1 q3.2).1 50).toNat ≤ 136 ∧
            (((evalStoreWorldStmt [] (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64)) q3.1 q3.2).1 53 != 0#64) = true ∨ len.toNat ≤ 1024)
          rw [show evalStoreWorldStmt [] (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64)) q3.1 q3.2 =
              if (q3.1 65 != 0#64) = true then evalStoreWorldStmt [] kDispOp4Ok q3.1 q3.2
              else (updateSlot q3.1 48 0xffffffffffffffff#64, q3.2) from rfl] at hv ⊢
          by_cases hboth : (q3.1 65 != 0#64) = true
          · simp only [hboth, ↓reduceIte, kDispOp4Ok, evalStoreWorldStmt, updateSlot, Nat.reduceBEq,
              Bool.false_eq_true, hq3_25]
            refine ⟨by decide, Or.inr ?_⟩
            rw [hq3_65] at hboth
            by_cases hle : BitVec.ule len 1024#64 = true
            · exact h1024_le hle
            · simp [hle] at hboth
          · simp only [hboth, ↓reduceIte, updateSlot, Nat.reduceBEq, Bool.false_eq_true, hq3_49] at hv
            cases hv
        · simp only [hc57] at hv
          cases hv

private theorem swStmtSafe_pair_with {r w : List MemRange} {s1 s2 : StoreWorldStmt}
    {e : SlotEnv} {st : World} {P : SlotEnv → Prop}
    (h1 : SWStmtSafe [] r w s1 e st)
    (hp : P (evalStoreWorldStmt [] s1 e st).1)
    (h2 : ∀ e1 w1, P e1 → SWStmtSafe [] r w s2 e1 w1) :
    SWStmtSafe [] r w (.pair s1 s2) e st :=
  ⟨h1, h2 _ _ hp⟩

private def kInitOffRangeOk (e : SlotEnv) : Prop :=
  ∀ i < 24, e (90 + i) = BitVec.ofNat 64 (8 * i)

private theorem kInitOffConsts_rangeOk (e : SlotEnv) (st : World) :
    kInitOffRangeOk (evalStoreWorldStmt [] kInitOffConsts e st).1 := by
  intro i hi
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl
  | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | _ + 24 => omega

private theorem kInitOffRangeOk_preserved (stmt : StoreWorldStmt) (hgt : swWritesAllGt 113 stmt = true)
    {e : SlotEnv} {w : World} (h : kInitOffRangeOk e) :
    kInitOffRangeOk (evalStoreWorldStmt [] stmt e w).1 :=
  fun i hi => (evalSW_preserves_le 113 stmt hgt (90 + i) (by omega) e w).trans (h i hi)

private inductive KConstTableStores (baseSlot : Nat) : StoreWorldStmt → Prop where
  | store {idx val : Nat} (hlo : 90 ≤ idx) (hhi : idx < 114) :
      KConstTableStores baseSlot (.store .ram .u64 baseSlot idx val)
  | pair {s1 s2 : StoreWorldStmt} :
      KConstTableStores baseSlot s1 → KConstTableStores baseSlot s2 →
      KConstTableStores baseSlot (.pair s1 s2)

private theorem evalSW_constTableStores_env {baseSlot : Nat} {stmt : StoreWorldStmt}
    (h : KConstTableStores baseSlot stmt) :
    ∀ e w, (evalStoreWorldStmt [] stmt e w).1 = e := by
  induction h with
  | store _ _ => intro e w; rfl
  | pair _ _ ih1 ih2 =>
    intro e w
    simp only [evalStoreWorldStmt, ih2, ih1]

private theorem swStmtSafe_of_constTableStores {ctx : BitVec 64} {pOff baseSlot : Nat}
    {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w) (hpOff : pOff + 192 ≤ 1024)
    {stmt : StoreWorldStmt} (h : KConstTableStores baseSlot stmt)
    (e : SlotEnv) (st : World)
    (hbase : e baseSlot = ctx + BitVec.ofNat 64 pOff) (ho : kInitOffRangeOk e) :
    SWStmtSafe [] r w stmt e st := by
  induction h generalizing st with
  | @store idx val hlo hhi =>
    refine ⟨rfl, ?_⟩
    simp only [StoreWidth.byteWidth, hbase]
    have hidx : e idx = BitVec.ofNat 64 (8 * (idx - 90)) := by
      have := ho (idx - 90) (by omega)
      rwa [show 90 + (idx - 90) = idx by omega] at this
    rw [hidx]
    apply spanInRanges_ptrPlus_const_u64 hctxW (by decide) (by decide)
    have hmod : (BitVec.ofNat 64 (8 * (idx - 90))).toNat = 8 * (idx - 90) := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  | pair h1 _ ih1 ih2 =>
    apply swStmtSafe_pair (ih1 st)
    rw [evalSW_constTableStores_env h1]
    exact ih2 _

private theorem kInitRcStores_constTable : KConstTableStores 44 kInitRcStores := by
  unfold kInitRcStores
  repeat (first | apply KConstTableStores.pair | exact KConstTableStores.store (by decide) (by decide))

private theorem kInitPiStores_constTable : KConstTableStores 45 kInitPiStores := by
  unfold kInitPiStores
  repeat (first | apply KConstTableStores.pair | exact KConstTableStores.store (by decide) (by decide))

private theorem kInitRotStores_constTable : KConstTableStores 46 kInitRotStores := by
  unfold kInitRotStores
  repeat (first | apply KConstTableStores.pair | exact KConstTableStores.store (by decide) (by decide))

private theorem kInitTables_safe_and_inv {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hb : KBaseEq ctx io op len e) :
    SWStmtSafe [] r w kInitTables e st ∧
    KRunInv ctx io op len (evalStoreWorldStmt [] kInitTables e st).1 := by
  have hgtAll : swWritesAllGt 47 kInitTables = true := by decide
  have hInv : KRunInv ctx io op len (evalStoreWorldStmt [] kInitTables e st).1 := by
    refine ⟨kBaseEq_preserved kInitTables hgtAll hb, ?_⟩
    have ho : kInitOffRangeOk (evalStoreWorldStmt [] kInitTables e st).1 := by
      unfold kInitTables
      rw [evalSW_pair_eq]
      apply kInitOffRangeOk_preserved (.pair (.pair kInitPiConsts kInitPiStores) (.pair kInitRotConsts kInitRotStores)) (by decide)
      rw [evalSW_pair_eq, evalSW_pair_eq]
      exact kInitOffRangeOk_preserved kInitRcStores (by decide) (kInitOffConsts_rangeOk _ _)
    exact ⟨ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide), ho 4 (by decide)⟩
  refine ⟨?_, hInv⟩
  unfold kInitTables
  apply swStmtSafe_pair_with (P := fun e3 => KBaseEq ctx io op len e3 ∧ kInitOffRangeOk e3)
  · apply swStmtSafe_pair_with (P := KBaseEq ctx io op len)
      (swStmtSafe_of_pureArith r w kInitRcConsts (by decide) e st)
      (kBaseEq_preserved kInitRcConsts (by decide) hb)
    intro e1 w1 hb1
    apply swStmtSafe_pair_with (P := fun e2 => KBaseEq ctx io op len e2 ∧ kInitOffRangeOk e2)
      (swStmtSafe_of_pureArith r w kInitOffConsts (by decide) e1 w1)
      ⟨kBaseEq_preserved kInitOffConsts (by decide) hb1, kInitOffConsts_rangeOk e1 w1⟩
    intro e2 w2 ⟨hb2, ho2⟩
    exact swStmtSafe_of_constTableStores hctxW (pOff := 288) (baseSlot := 44) (by decide)
      kInitRcStores_constTable e2 w2 ((hb2 44 (by decide)).trans (kBaseEnv_s44 _ _ _ _)) ho2
  · refine ⟨kBaseEq_preserved _ (by decide) hb, ?_⟩
    rw [evalSW_pair_eq, evalSW_pair_eq]
    exact kInitOffRangeOk_preserved kInitRcStores (by decide) (kInitOffConsts_rangeOk _ _)
  · intro e3 w3 ⟨hb3, ho3⟩
    apply swStmtSafe_pair_with (P := fun e5 => KBaseEq ctx io op len e5 ∧ kInitOffRangeOk e5)
    · apply swStmtSafe_pair_with (P := fun e4 => KBaseEq ctx io op len e4 ∧ kInitOffRangeOk e4)
        (swStmtSafe_of_pureArith r w kInitPiConsts (by decide) e3 w3)
        ⟨kBaseEq_preserved kInitPiConsts (by decide) hb3, kInitOffRangeOk_preserved kInitPiConsts (by decide) ho3⟩
      intro e4 w4 ⟨hb4, ho4⟩
      exact swStmtSafe_of_constTableStores hctxW (pOff := 480) (baseSlot := 45) (by decide)
        kInitPiStores_constTable e4 w4 ((hb4 45 (by decide)).trans (kBaseEnv_s45 _ _ _ _)) ho4
    · exact ⟨kBaseEq_preserved _ (by decide) hb3, kInitOffRangeOk_preserved _ (by decide) ho3⟩
    · intro e5 w5 ⟨hb5, ho5⟩
      apply swStmtSafe_pair_with (P := fun e6 => KBaseEq ctx io op len e6 ∧ kInitOffRangeOk e6)
        (swStmtSafe_of_pureArith r w kInitRotConsts (by decide) e5 w5)
        ⟨kBaseEq_preserved kInitRotConsts (by decide) hb5, kInitOffRangeOk_preserved kInitRotConsts (by decide) ho5⟩
      intro e6 w6 ⟨hb6, ho6⟩
      exact swStmtSafe_of_constTableStores hctxW (pOff := 672) (baseSlot := 46) (by decide)
        kInitRotStores_constTable e6 w6 ((hb6 46 (by decide)).trans (kBaseEnv_s46 _ _ _ _)) ho6

private theorem kStateInitLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kStateInitLoop e st := by
  unfold kStateInitLoop
  apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 14 162 kStateInitBody r w
  · rw [hi.1 14 (by decide), kBaseEnv_s14]; decide
  · exact hi
  · intro v e0 hi0; exact kRunInv_update_gt (by decide) hi0
  · intro e0 w0 hi0
    refine ⟨?_, kRunInv_preserved kStateInitBody (by decide) hi0⟩
    unfold kStateInitBody
    simp only [SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    rw [hi0.1 0 (by decide), hi0.1 1 (by decide), hi0.1 29 (by decide),
        kBaseEnv_s0, kBaseEnv_s1, kBaseEnv_s29]
    split
    · exact ⟨⟨trivial, spanInRanges_and255_u64 hioR (by decide) (by decide) _⟩,
             trivial, spanInRanges_and255_u64 hctxW (by decide) (by decide) _⟩
    · exact ⟨trivial, spanInRanges_and255_u64 hctxW (by decide) (by decide) _⟩

private theorem kThetaCLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kThetaCLoop e st := by
  unfold kThetaCLoop
  apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 9 188 kThetaCBody r w
  · rw [hi.1 9 (by decide), kBaseEnv_s9]; decide
  · exact hi
  · intro v e0 hi0; exact kRunInv_update_gt (by decide) hi0
  · intro e0 w0 hi0
    refine ⟨?_, kRunInv_preserved kThetaCBody (by decide) hi0⟩
    have h0 : e0 0 = ctx := (hi0.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
    have h29 : e0 29 = 255#64 := (hi0.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
    have h42 : e0 42 = ctx + 200#64 := (hi0.1 42 (by decide)).trans (kBaseEnv_s42 ctx io op len)
    simp only [kThetaCBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      h0, h29, h42]
    exact ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
            ⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
           ⟨⟨⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩,
             ⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩⟩,
            ⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩,
            ⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩,
            ⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩⟩,
           ⟨trivial, trivial⟩, trivial, trivial,
           trivial, spanInRanges_ptrPlus_and255_u64 hctxW (pOff := 200) (by decide) (by decide) _⟩

private theorem kThetaD_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kThetaD e st := by
  unfold kThetaD
  apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
  · have h42 : e 42 = ctx + 200#64 := (hi.1 42 (by decide)).trans (kBaseEnv_s42 ctx io op len)
    rcases hi.2 with ⟨h90, h91, h92, h93, h94⟩
    simp only [kThetaDLoads, SWStmtSafe, evalStoreWorldStmt, updateSlot, LoadWidth.byteWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h42, h90, h91, h92, h93, h94]
    exact ⟨⟨⟨trivial, spanInRanges_ptrPlus_const_u64 hctxR (pOff := 200) (by decide) (by decide) (by decide)⟩,
            ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxR (pOff := 200) (by decide) (by decide) (by decide)⟩⟩,
           ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxR (pOff := 200) (by decide) (by decide) (by decide)⟩,
           ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxR (pOff := 200) (by decide) (by decide) (by decide)⟩,
           ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxR (pOff := 200) (by decide) (by decide) (by decide)⟩⟩
  · exact kRunInv_preserved kThetaDLoads (by decide) hi
  · intro e1 w1 hi1
    apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
      (swStmtSafe_of_pureArith r w kThetaDCalc (by decide) e1 w1)
      (kRunInv_preserved kThetaDCalc (by decide) hi1)
    intro e2 w2 hi2
    have h43 : e2 43 = ctx + 240#64 := (hi2.1 43 (by decide)).trans (kBaseEnv_s43 ctx io op len)
    rcases hi2.2 with ⟨h90, h91, h92, h93, h94⟩
    simp only [kThetaDStores, SWStmtSafe, evalStoreWorldStmt, StoreWidth.byteWidth,
      h43, h90, h91, h92, h93, h94]
    exact ⟨⟨⟨trivial, spanInRanges_ptrPlus_const_u64 hctxW (pOff := 240) (by decide) (by decide) (by decide)⟩,
            ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxW (pOff := 240) (by decide) (by decide) (by decide)⟩⟩,
           ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxW (pOff := 240) (by decide) (by decide) (by decide)⟩,
           ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxW (pOff := 240) (by decide) (by decide) (by decide)⟩,
           ⟨trivial, spanInRanges_ptrPlus_const_u64 hctxW (pOff := 240) (by decide) (by decide) (by decide)⟩⟩

private theorem kThetaXorLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kThetaXorLoop e st := by
  unfold kThetaXorLoop
  apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 9 233 _ r w
  · rw [hi.1 9 (by decide), kBaseEnv_s9]; decide
  · exact hi
  · intro v e0 hi0; exact kRunInv_update_gt (by decide) hi0
  · intro e0 w0 hi0
    refine ⟨?_, kRunInv_preserved _ (by decide) hi0⟩
    apply swStmtSafe_pair (by trivial)
    apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 9 188 kThetaXorInnerBody r w
    · simp only [evalStoreWorldStmt]; rw [updateSlot_ne (by decide), hi0.1 9 (by decide), kBaseEnv_s9]; decide
    · exact kRunInv_update_gt (by decide) hi0
    · intro v e1 hi1; exact kRunInv_update_gt (by decide) hi1
    · intro e1 w1 hi1
      refine ⟨?_, kRunInv_preserved kThetaXorInnerBody (by decide) hi1⟩
      have h0 : e1 0 = ctx := (hi1.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
      have h18 : e1 18 = 63#64 := (hi1.1 18 (by decide)).trans (kBaseEnv_s18 ctx io op len)
      have h29 : e1 29 = 255#64 := (hi1.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
      have h43 : e1 43 = ctx + 240#64 := (hi1.1 43 (by decide)).trans (kBaseEnv_s43 ctx io op len)
      simp only [kThetaXorInnerBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        h0, h18, h29, h43]
      exact ⟨⟨⟨trivial, trivial⟩,
              ⟨trivial, spanInRanges_ptrPlus_and63_u64 hctxR (pOff := 240) (by decide) (by decide) _⟩,
              trivial⟩,
             ⟨trivial, trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩,
             trivial, trivial, spanInRanges_and255_u64 hctxW (by decide) (by decide) _⟩

private theorem kRhoPiBlock_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (curSlot stepSlot : Nat) (hcur : 113 < curSlot) (hstep : 113 < stepSlot)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w (kRhoPiBlock curSlot stepSlot) e st := by
  unfold kRhoPiBlock
  apply swStmtSafe_pair
  · refine ⟨rfl, ?_⟩
    simp only [LoadWidth.byteWidth]
    rw [hi.1 0 (by decide), kBaseEnv_s0, hi.2.2.1]
    exact spanInRanges_sub_offset hctxR (by decide) (by decide) 8#64 8 (by decide) (by decide)
  · apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 13 stepSlot (kRhoPiStepBody curSlot stepSlot) r w
    · simp only [evalStoreWorldStmt]; rw [updateSlot_ne (by omega), hi.1 13 (by decide), kBaseEnv_s13]; decide
    · exact kRunInv_update_gt hcur hi
    · intro v e0 hi0; exact kRunInv_update_gt hstep hi0
    · intro e0 w0 hi0
      have hgtStep : swWritesAllGt 113 (kRhoPiStepBody curSlot stepSlot) = true := by
        simp [kRhoPiStepBody, swWritesAllGt, hcur]
      refine ⟨?_, kRunInv_preserved _ hgtStep hi0⟩
      have h0 : e0 0 = ctx := (hi0.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
      have h29 : e0 29 = 255#64 := (hi0.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
      have h45 : e0 45 = ctx + 480#64 := (hi0.1 45 (by decide)).trans (kBaseEnv_s45 ctx io op len)
      have h46 : e0 46 = ctx + 672#64 := (hi0.1 46 (by decide)).trans (kBaseEnv_s46 ctx io op len)
      simp only [kRhoPiStepBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        h0, h29, h45, h46]
      exact ⟨⟨⟨trivial, trivial, trivial,
               spanInRanges_ptrPlus_and255_u64 hctxR (pOff := 480) (by decide) (by decide) _⟩,
              trivial,
              ⟨trivial, spanInRanges_ptrPlus_and255_u64 hctxR (pOff := 672) (by decide) (by decide) _⟩,
              trivial⟩,
             ⟨⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩,
              trivial, trivial⟩,
             trivial,
             ⟨trivial, spanInRanges_and255_u64 hctxW (by decide) (by decide) _⟩,
             trivial⟩

private theorem kChiLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kChiLoop e st := by
  unfold kChiLoop
  apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 9 233 _ r w
  · rw [hi.1 9 (by decide), kBaseEnv_s9]; decide
  · exact hi
  · intro v e0 hi0; exact kRunInv_update_gt (by decide) hi0
  · intro e0 w0 hi0
    refine ⟨?_, kRunInv_preserved _ (by decide) hi0⟩
    let PIdx : SlotEnv → Prop := fun ex =>
      KRunInv ctx io op len ex ∧
      (ex 254).toNat ≤ 255 ∧ (ex 256).toNat ≤ 255 ∧ (ex 258).toNat ≤ 255 ∧
      (ex 260).toNat ≤ 255 ∧ (ex 262).toNat ≤ 255
    have hPIdx_pres : ∀ (s : StoreWorldStmt), swWritesAllGt 262 s = true →
        ∀ ex wx, PIdx ex → PIdx (evalStoreWorldStmt [] s ex wx).1 := by
      intro s hs ex wx ⟨hix, m0, m1, m2, m3, m4⟩
      have hp := evalSW_preserves_le 262 s hs
      have hgt113 : swWritesAllGt 113 s = true := by
        have hle : ∀ st, swWritesAllGt 262 st = true → swWritesAllGt 113 st = true := by
          intro st; induction st with
          | nop | store _ _ _ _ _ | storeBE _ _ _ _ _ => intro _; rfl
          | setConst d _ | copy d _ | binOp _ d _ _ | load _ _ d _ _ | loadBE _ _ d _ _
          | call d _ _ _ | callSW d _ _ _ =>
            simp only [swWritesAllGt, decide_eq_true_eq]; omega
          | ifNz _ t el iht ihe =>
            simp only [swWritesAllGt, Bool.and_eq_true]; intro h; exact ⟨iht h.1, ihe h.2⟩
          | forLoop _ it b ihb =>
            simp only [swWritesAllGt, Bool.and_eq_true, decide_eq_true_eq]; intro h; exact ⟨by omega, ihb h.2⟩
          | pair a b iha ihb =>
            simp only [swWritesAllGt, Bool.and_eq_true]; intro h; exact ⟨iha h.1, ihb h.2⟩
        exact hle s hs
      refine ⟨kRunInv_preserved s hgt113 hix, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hp 254 (by decide)]; exact m0
      · rw [hp 256 (by decide)]; exact m1
      · rw [hp 258 (by decide)]; exact m2
      · rw [hp 260 (by decide)]; exact m3
      · rw [hp 262 (by decide)]; exact m4
    have hP1 : PIdx (evalStoreWorldStmt [] kChiIdx e0 w0).1 := by
      refine ⟨kRunInv_preserved kChiIdx (by decide) hi0, ?_⟩
      have h29 : e0 29 = 255#64 := (hi0.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
      simp only [kChiIdx, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h29]
      exact ⟨bv64_and_255_le _, bv64_and_255_le _, bv64_and_255_le _,
             bv64_and_255_le _, bv64_and_255_le _⟩
    apply swStmtSafe_pair_with (P := PIdx)
    · apply swStmtSafe_pair_with (P := PIdx) (swStmtSafe_of_pureArith r w kChiIdx (by decide) e0 w0) hP1
      intro e1 w1 ⟨hi1, m0, m1, m2, m3, m4⟩
      have h0 : e1 0 = ctx := (hi1.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
      simp only [kChiLoads, SWStmtSafe, evalStoreWorldStmt, updateSlot, LoadWidth.byteWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0]
      exact ⟨⟨⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) _ 8 (by decide) (by omega)⟩,
              ⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) _ 8 (by decide) (by omega)⟩⟩,
             ⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) _ 8 (by decide) (by omega)⟩,
             ⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) _ 8 (by decide) (by omega)⟩,
             ⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) _ 8 (by decide) (by omega)⟩⟩
    · rw [evalSW_pair_eq]
      exact hPIdx_pres kChiLoads (by decide) _ _ hP1
    · intro e2 w2 hP2
      apply swStmtSafe_pair_with (P := PIdx)
        (swStmtSafe_of_pureArith r w kChiCalc (by decide) e2 w2)
        (hPIdx_pres kChiCalc (by decide) e2 w2 hP2)
      intro e3 w3 ⟨hi3, m0, m1, m2, m3, m4⟩
      have h0 : e3 0 = ctx := (hi3.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
      simp only [kChiStores, SWStmtSafe, evalStoreWorldStmt, StoreWidth.byteWidth, h0]
      exact ⟨⟨⟨trivial, spanInRanges_sub_offset hctxW (by decide) (by decide) _ 8 (by decide) (by omega)⟩,
              ⟨trivial, spanInRanges_sub_offset hctxW (by decide) (by decide) _ 8 (by decide) (by omega)⟩⟩,
             ⟨trivial, spanInRanges_sub_offset hctxW (by decide) (by decide) _ 8 (by decide) (by omega)⟩,
             ⟨trivial, spanInRanges_sub_offset hctxW (by decide) (by decide) _ 8 (by decide) (by omega)⟩,
             ⟨trivial, spanInRanges_sub_offset hctxW (by decide) (by decide) _ 8 (by decide) (by omega)⟩⟩

private theorem kIota_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (rndSlot : Nat) (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w (kIota rndSlot) e st := by
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
  have h44 : e 44 = ctx + 288#64 := (hi.1 44 (by decide)).trans (kBaseEnv_s44 ctx io op len)
  have h90 : e 90 = 0#64 := hi.2.1
  simp only [kIota, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    h0, h29, h44, h90]
  exact ⟨⟨trivial, trivial, trivial,
          spanInRanges_ptrPlus_and255_u64 hctxR (pOff := 288) (by decide) (by decide) _⟩,
         ⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) 0#64 8 (by decide) (by decide)⟩,
         trivial, trivial,
         spanInRanges_sub_offset hctxW (by decide) (by decide) 0#64 8 (by decide) (by decide)⟩

private theorem kPermLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (rndSlot curSlot stepSlot : Nat)
    (hrnd : 113 < rndSlot) (hcur : 113 < curSlot) (hstep : 113 < stepSlot)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w (kPermLoop rndSlot curSlot stepSlot) e st := by
  unfold kPermLoop
  apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 13 rndSlot (kPermRound rndSlot curSlot stepSlot) r w
  · rw [hi.1 13 (by decide), kBaseEnv_s13]; decide
  · exact hi
  · intro v e0 hi0; exact kRunInv_update_gt hrnd hi0
  · intro e0 w0 hi0
    have hgtRnd : swWritesAllGt 113 (kPermRound rndSlot curSlot stepSlot) = true := by
      simp [kPermRound, kThetaCLoop, kThetaCBody, kThetaD, kThetaDLoads, kThetaDCalc, kThetaDStores,
            kThetaXorLoop, kThetaXorInnerBody, kRhoPiBlock, kRhoPiStepBody,
            kChiLoop, kChiIdx, kChiLoads, kChiCalc, kChiStores, kIota,
            swWritesAllGt, hcur, hstep]
    refine ⟨?_, kRunInv_preserved _ hgtRnd hi0⟩
    unfold kPermRound
    have hgt1 : swWritesAllGt 113 (.pair kThetaCLoop (.pair kThetaD kThetaXorLoop)) = true := by decide
    have hgt2 : swWritesAllGt 113 (kRhoPiBlock curSlot stepSlot) = true := by
      simp [kRhoPiBlock, kRhoPiStepBody, swWritesAllGt, hcur, hstep]
    apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
    · apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
        (kThetaCLoop_safe hctxR hctxW e0 w0 hi0)
        (kRunInv_preserved kThetaCLoop (by decide) hi0)
      intro e1 w1 hi1
      apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
        (kThetaD_safe hctxR hctxW e1 w1 hi1)
        (kRunInv_preserved kThetaD (by decide) hi1)
      intro e2 w2 hi2
      exact kThetaXorLoop_safe hctxR hctxW e2 w2 hi2
    · exact kRunInv_preserved _ hgt1 hi0
    · intro e3 w3 hi3
      apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
        (kRhoPiBlock_safe hctxR hctxW curSlot stepSlot hcur hstep e3 w3 hi3)
        (kRunInv_preserved _ hgt2 hi3)
      intro e4 w4 hi4
      apply swStmtSafe_pair_with (P := KRunInv ctx io op len)
        (kChiLoop_safe hctxR hctxW e4 w4 hi4)
        (kRunInv_preserved kChiLoop (by decide) hi4)
      intro e5 w5 hi5
      exact kIota_safe hctxR hctxW rndSlot e5 w5 hi5

private theorem kAbsXorByteBody_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kAbsXorByteBody e st := by
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
  have h1 : e 1 = io := (hi.1 1 (by decide)).trans (kBaseEnv_s1 ctx io op len)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
  have h36 : e 36 = 1023#64 := (hi.1 36 (by decide)).trans (kBaseEnv_s36 ctx io op len)
  simp only [kAbsXorByteBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    h0, h1, h29, h36]
  exact ⟨⟨trivial, trivial, trivial⟩,
         ⟨⟨trivial, spanInRanges_and255_u8 hctxR (by decide) (by decide) _⟩,
          ⟨trivial, spanInRanges_and1023_u8 hioR (by decide) (by decide) _⟩⟩,
         trivial, trivial, spanInRanges_and255_u8 hctxW (by decide) (by decide) _⟩

private theorem kAbsPartPad_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e) :
    SWStmtSafe [] r w kAbsPartPad e st := by
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
  simp only [kAbsPartPad, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    h0, h29]
  exact ⟨⟨⟨trivial, trivial, spanInRanges_and255_u8 hctxR (by decide) (by decide) _⟩,
          trivial,
          ⟨trivial, spanInRanges_and255_u8 hctxW (by decide) (by decide) _⟩,
          trivial⟩,
         ⟨trivial, trivial, spanInRanges_and255_u8 hctxR (by decide) (by decide) _⟩,
         trivial,
         ⟨trivial, spanInRanges_and255_u8 hctxW (by decide) (by decide) _⟩,
         trivial⟩

private theorem kAbsorbLoop_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e)
    (hrate : (e 50).toNat ≤ 136)
    (hlen : (e 53 != 0#64) = true ∨ len.toNat ≤ 1024)
    (hpos0 : e 166 = 0#64)
    (hc16 : e 168 = 16#64) :
    SWStmtSafe [] r w kAbsorbLoop e st := by
  let InvAbs : SlotEnv → Prop := fun ea =>
    KRunInv ctx io op len ea ∧
    (ea 50).toNat ≤ 136 ∧
    ((ea 53 != 0#64) = true ∨ (len.toNat ≤ 1024 ∧ (ea 166).toNat ≤ len.toNat))
  unfold kAbsorbLoop
  apply swStmtSafe_forLoop_of_inv InvAbs 168 169 _ r w
  · rw [hc16]; decide
  · refine ⟨hi, hrate, ?_⟩
    rcases hlen with hraw | hle
    · exact Or.inl hraw
    · exact Or.inr ⟨hle, by rw [hpos0]; exact Nat.zero_le _⟩
  · intro v ea ⟨hia, hra, hla⟩
    refine ⟨kRunInv_update_gt (by decide) hia, ?_, ?_⟩
    · rw [updateSlot_ne (by decide)]; exact hra
    · rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact hla
  · intro ea wa ⟨hia, hra, hla⟩
    have hgt113 : swWritesAllGt 113 (.pair (.binOp .eq 170 167 4) (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop)) = true := by decide
    have hi_post := kRunInv_preserved _ hgt113 (w := wa) hia
    have h50_post : (evalStoreWorldStmt [] _ ea wa).1 50 = ea 50 :=
      evalSW_preserves_le 113 _ hgt113 50 (by decide) ea wa
    have h53_post : (evalStoreWorldStmt [] _ ea wa).1 53 = ea 53 :=
      evalSW_preserves_le 113 _ hgt113 53 (by decide) ea wa
    have hStepSafe : SWStmtSafe [] r w (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (updateSlot ea 170 (evalScalarBinOp .eq (ea 167) (ea 4))) wa := by
      simp only [SWStmtSafe]
      split
      · trivial
      · rename_i hnotraw
        rw [updateSlot_ne (by decide)] at hnotraw
        have hle_pos : len.toNat ≤ 1024 ∧ (ea 166).toNat ≤ len.toNat := by
          rcases hla with hraw | hok
          · exact absurd hraw hnotraw
          · exact hok
        unfold kAbsSpongeStep
        apply swStmtSafe_pair (by trivial)
        let e170 := updateSlot ea 170 (evalScalarBinOp .eq (ea 167) (ea 4))
        have he171 : (evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).1 171 =
            len - ea 166 := by
          simp only [e170, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            hia.1 3 (by decide), kBaseEnv_s3]
        have hremLt : (len - ea 166).toNat ≤ 1024 := by
          rw [BitVec.toNat_sub]; omega
        have hi_sp : KRunInv ctx io op len (evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).1 :=
          kRunInv_preserved _ (by decide) (kRunInv_update_gt (by decide) hia)
        have h50_sp : ((evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).1 50).toNat ≤ 136 := by
          rw [evalSW_preserves_le 113 _ (by decide) 50 (by decide)]; dsimp only [e170]; rw [updateSlot_ne (by decide)]; exact hra
        change (if ((evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).1 172 != 0#64) = true then
          SWStmtSafe [] r w (.pair (.forLoop 50 173 kAbsXorByteBody) (.binOp .add 166 166 50))
            (evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).1
            (evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).2
        else
          SWStmtSafe [] r w (.pair (.forLoop 171 173 kAbsXorByteBody) kAbsPartPad)
            (evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).1
            (evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) e170 wa).2)
        split
        · apply swStmtSafe_pair _ (by trivial)
          apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 50 173 kAbsXorByteBody r w
          · omega
          · exact hi_sp
          · intro v eb hib; exact kRunInv_update_gt (by decide) hib
          · intro eb wb hib
            exact ⟨kAbsXorByteBody_safe hctxR hctxW hioR eb wb hib,
                   kRunInv_preserved kAbsXorByteBody (by decide) hib⟩
        · apply swStmtSafe_pair
          · apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 171 173 kAbsXorByteBody r w
            · rw [he171]; omega
            · exact hi_sp
            · intro v eb hib; exact kRunInv_update_gt (by decide) hib
            · intro eb wb hib
              exact ⟨kAbsXorByteBody_safe hctxR hctxW hioR eb wb hib,
                     kRunInv_preserved kAbsXorByteBody (by decide) hib⟩
          · exact kAbsPartPad_safe hctxR hctxW _ _ (kRunInv_preserved _ (by decide) hi_sp)
    have hSafe : SWStmtSafe [] r w (.pair (.binOp .eq 170 167 4) (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop)) ea wa := by
      apply swStmtSafe_pair (by trivial)
      apply swStmtSafe_ifNz_nop
      intro _
      apply swStmtSafe_pair hStepSafe
      exact kPermLoop_safe hctxR hctxW 187 241 242 (by decide) (by decide) (by decide) _ _
        (kRunInv_preserved _ (by decide) (kRunInv_update_gt (by decide) hia))
    refine ⟨hSafe, hi_post, by rw [h50_post]; exact hra, ?_⟩
    rw [h53_post]
    rcases hla with hraw | ⟨hlenLe, hposLe⟩
    · exact Or.inl hraw
    · right
      refine ⟨hlenLe, ?_⟩
      rw [evalSW_pair_eq]
      let ea1 := updateSlot ea 170 (evalScalarBinOp .eq (ea 167) (ea 4))
      have hea1_166 : ea1 166 = ea 166 := updateSlot_ne (by decide)
      have hea1_50 : ea1 50 = ea 50 := updateSlot_ne (by decide)
      have hea1_3 : ea1 3 = len := (updateSlot_ne (by decide)).trans ((hia.1 3 (by decide)).trans (kBaseEnv_s3 _ _ _ _))
      change ((evalStoreWorldStmt [] (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop) ea1 wa).1 166).toNat ≤ len.toNat
      dsimp only [evalStoreWorldStmt]
      split
      · rw [evalSW_preserves_le 166 (kPermLoop 187 241 242) (by decide) 166 (by decide)]
        split
        · dsimp only; rw [updateSlot_ne (by decide), hea1_166]; exact hposLe
        · unfold kAbsSpongeStep
          rw [evalSW_pair_eq]
          let es1 := evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) ea1 wa
          have hes1_166 : es1.1 166 = ea 166 := by
            simp only [es1, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hea1_166]
          have hes1_50 : es1.1 50 = ea 50 := by
            simp only [es1, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hea1_50]
          have hes1_172 : es1.1 172 = if BitVec.ule (ea 50) (len - ea 166) then 1#64 else 0#64 := by
            simp only [es1, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
              hea1_3, hea1_166, hea1_50]
          change ((evalStoreWorldStmt [] (.ifNz 172 (.pair (.forLoop 50 173 kAbsXorByteBody) (.binOp .add 166 166 50)) (.pair (.forLoop 171 173 kAbsXorByteBody) kAbsPartPad)) es1.1 es1.2).1 166).toNat ≤ len.toNat
          rw [show evalStoreWorldStmt [] (.ifNz 172 (.pair (.forLoop 50 173 kAbsXorByteBody) (.binOp .add 166 166 50)) (.pair (.forLoop 171 173 kAbsXorByteBody) kAbsPartPad)) es1.1 es1.2 =
              if (es1.1 172 != 0#64) = true then
                evalStoreWorldStmt [] (.pair (.forLoop 50 173 kAbsXorByteBody) (.binOp .add 166 166 50)) es1.1 es1.2
              else
                evalStoreWorldStmt [] (.pair (.forLoop 171 173 kAbsXorByteBody) kAbsPartPad) es1.1 es1.2 from rfl]
          split
          · rename_i hule
            rw [hes1_172] at hule
            have hrateLe : (ea 50).toNat ≤ (len - ea 166).toNat := by
              by_cases hc : BitVec.ule (ea 50) (len - ea 166)
              · simp only [BitVec.ule, decide_eq_true_eq] at hc; exact hc
              · simp [hc] at hule
            rw [evalSW_pair_eq]
            have hpres166 : (evalStoreWorldStmt [] (.forLoop 50 173 kAbsXorByteBody) es1.1 es1.2).1 166 = ea 166 :=
              (evalSW_preserves_le 166 (.forLoop 50 173 kAbsXorByteBody) (by decide) 166 (by decide) es1.1 es1.2).trans hes1_166
            have hpres50 : (evalStoreWorldStmt [] (.forLoop 50 173 kAbsXorByteBody) es1.1 es1.2).1 50 = ea 50 :=
              (evalSW_preserves_le 166 (.forLoop 50 173 kAbsXorByteBody) (by decide) 50 (by decide) es1.1 es1.2).trans hes1_50
            let ex := evalStoreWorldStmt [] (.forLoop 50 173 kAbsXorByteBody) es1.1 es1.2
            change ((evalStoreWorldStmt [] (.binOp .add 166 166 50) ex.1 ex.2).1 166).toNat ≤ len.toNat
            rw [show (evalStoreWorldStmt [] (.binOp .add 166 166 50) ex.1 ex.2).1 166 = ex.1 166 + ex.1 50 from rfl,
                hpres166, hpres50, BitVec.toNat_add]
            rw [BitVec.toNat_sub] at hrateLe
            omega
          · rw [evalSW_pair_eq, evalSW_preserves_le 166 kAbsPartPad (by decide) 166 (by decide),
                evalSW_preserves_le 166 (.forLoop 171 173 kAbsXorByteBody) (by decide) 166 (by decide), hes1_166]
            exact hposLe
      · dsimp only; rw [hea1_166]; exact hposLe

private theorem kOutputPhase_safe {ctx io op len : BitVec 64} {r w : List MemRange}
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hi : KRunInv ctx io op len e)
    (hrate : (e 50).toNat ≤ 136) :
    SWStmtSafe [] r w kOutputPhase e st := by
  unfold kOutputPhase
  simp only [SWStmtSafe]
  split
  · apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 14 288 kRawOutBody r w
    · rw [hi.1 14 (by decide), kBaseEnv_s14]; decide
    · exact hi
    · intro v e0 hi0; exact kRunInv_update_gt (by decide) hi0
    · intro e0 w0 hi0
      refine ⟨?_, kRunInv_preserved kRawOutBody (by decide) hi0⟩
      have h0 : e0 0 = ctx := (hi0.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
      have h29 : e0 29 = 255#64 := (hi0.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
      have h47 : e0 47 = io + 1024#64 := (hi0.1 47 (by decide)).trans (kBaseEnv_s47 ctx io op len)
      simp only [kRawOutBody, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        h0, h29, h47]
      exact ⟨⟨trivial, trivial⟩,
             ⟨trivial, spanInRanges_and255_u64 hctxR (by decide) (by decide) _⟩,
             trivial, spanInRanges_ptrPlus_and255_u64 hioW (pOff := 1024) (by decide) (by decide) _⟩
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    unfold kSqueezeLoop
    let InvSq : SlotEnv → Prop := fun es => KRunInv ctx io op len es ∧ (es 50).toNat ≤ 136
    apply swStmtSafe_forLoop_of_inv InvSq 293 294 _ r w
    · simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]; decide
    · exact ⟨kRunInv_preserved _ (by decide) hi,
             by rw [evalSW_preserves_le 113 _ (by decide) 50 (by decide)]; exact hrate⟩
    · intro v es ⟨his, hrs⟩
      exact ⟨kRunInv_update_gt (by decide) his, by rw [updateSlot_ne (by decide)]; exact hrs⟩
    · intro es ws ⟨his, hrs⟩
      let sqBody : StoreWorldStmt :=
        .pair (.binOp .ult 295 292 52)
          (.ifNz 295
            (.pair
              (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
              (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop)))
            .nop)
      have hgt113 : swWritesAllGt 113 sqBody = true := by decide
      refine ⟨?_, kRunInv_preserved sqBody hgt113 his,
              by rw [evalSW_preserves_le 113 sqBody hgt113 50 (by decide)]; exact hrs⟩
      apply swStmtSafe_pair (by trivial)
      apply swStmtSafe_ifNz_nop
      intro _
      have hi1 := kRunInv_update_gt (s := 295) (v := evalScalarBinOp .ult (es 292) (es 52)) (by decide) his
      apply swStmtSafe_pair
      · apply swStmtSafe_forLoop_of_inv (KRunInv ctx io op len) 50 296 _ r w
        · simp only [evalStoreWorldStmt]; rw [updateSlot_ne (by decide)]; omega
        · exact hi1
        · intro v ec hic; exact kRunInv_update_gt (by decide) hic
        · intro ec wc hic
          refine ⟨?_, kRunInv_preserved _ (by decide) hic⟩
          apply swStmtSafe_pair (by trivial)
          apply swStmtSafe_ifNz_nop
          intro _
          have h0 : ec 0 = ctx := (hic.1 0 (by decide)).trans (kBaseEnv_s0 ctx io op len)
          have h29 : ec 29 = 255#64 := (hic.1 29 (by decide)).trans (kBaseEnv_s29 ctx io op len)
          have h32 : ec 32 = 511#64 := (hic.1 32 (by decide)).trans (kBaseEnv_s32 ctx io op len)
          have h47 : ec 47 = io + 1024#64 := (hic.1 47 (by decide)).trans (kBaseEnv_s47 ctx io op len)
          simp only [kSqueezeCopyInner, SWStmtSafe, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
            LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            h0, h29, h32, h47]
          exact ⟨⟨trivial, trivial⟩,
                 ⟨trivial, spanInRanges_and255_u8 hctxR (by decide) (by decide) _⟩,
                 ⟨trivial, spanInRanges_ptrPlus_and511_u8 hioW (pOff := 1024) (by decide) (by decide) _⟩,
                 trivial⟩
      · apply swStmtSafe_pair (by trivial)
        apply swStmtSafe_ifNz_nop
        intro _
        exact kPermLoop_safe hctxR hctxW 302 303 304 (by decide) (by decide) (by decide) _ _
          (kRunInv_update_gt (by decide) (kRunInv_preserved _ (by decide) hi1))

/-- **Theorem (`keccakF1600_prog_safe`)**:
Complete pure-Lean 4.35 safety proof (`SWProgSafe keccakF1600Prog []`) for the NIST FIPS 202
Keccak-f[1600] + SHA3-384 + SHA3-512 + SHAKE256 kernel `kernels/crypto/keccak_f1600.nssa` under
`SWEntryPreSat keccakF1600EntryPre`. -/
theorem keccakF1600_prog_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    SWProgSafe keccakF1600Prog [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  refine ⟨keccakF1600_def_init, ?_⟩
  rcases hpre with ⟨_, hw, _, _, _⟩
  have hctxPair := hw (0, 1024) (by simp [keccakF1600EntryPre])
  have hioPair := hw (1, 2048) (by simp [keccakF1600EntryPre])
  simp only [argAt4] at hctxPair hioPair
  have hctxR : spanInRanges init.rdi (BitVec.ofNat 64 1024) init.readable := hctxPair.2.1
  have hctxW : spanInRanges init.rdi (BitVec.ofNat 64 1024) writable := hctxPair.2.2
  have hioR : spanInRanges init.rsi (BitVec.ofNat 64 2048) init.readable := hioPair.2.1
  have hioW : spanInRanges init.rsi (BitVec.ofNat 64 2048) writable := hioPair.2.2
  change SWStmtSafe [] init.readable writable
    (.pair kPrefixAll (.pair kDispatchOp (.ifNz 49 kValidBody .nop)))
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
  apply swStmtSafe_pair (swStmtSafe_of_pureArith init.readable writable kPrefixAll (by decide) _ _)
  have hb0 : KBaseEq init.rdi init.rsi init.rdx init.rcx
      (evalStoreWorldStmt [] kPrefixAll (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1 :=
    kBaseEnv_eq_prefix init.rdi init.rsi init.rdx init.rcx init.mem0
  apply swStmtSafe_pair (kDispatchOp_safe hctxR _ _ hb0)
  apply swStmtSafe_ifNz_nop
  intro hvalid
  have hbounds := kDispatchOp_valid_bounds init.rdi init.rsi init.rdx init.rcx init.mem0 hvalid
  have hb1 := kBaseEq_preserved kDispatchOp (by decide)
    (w := (evalStoreWorldStmt [] kPrefixAll (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2) hb0
  generalize hp1 : evalStoreWorldStmt [] kDispatchOp
      (evalStoreWorldStmt [] kPrefixAll (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
      (evalStoreWorldStmt [] kPrefixAll (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2 = p1
  rcases p1 with ⟨e1, w1⟩
  rw [hp1] at hb1 hbounds
  dsimp only at hb1 hbounds
  rcases hbounds with ⟨hrate1, hlen1⟩
  unfold kValidBody
  let PValid : SlotEnv → Prop := fun ex =>
    KRunInv init.rdi init.rsi init.rdx init.rcx ex ∧
    (ex 50).toNat ≤ 136 ∧ ((ex 53 != 0#64) = true ∨ init.rcx.toNat ≤ 1024)
  have hPValid_pres : ∀ (s : StoreWorldStmt), swWritesAllGt 113 s = true →
      ∀ ex wx, PValid ex → PValid (evalStoreWorldStmt [] s ex wx).1 := by
    intro s hs ex wx ⟨hix, hr, hl⟩
    refine ⟨kRunInv_preserved s hs hix, ?_, ?_⟩
    · rw [evalSW_preserves_le 113 s hs 50 (by decide)]; exact hr
    · rw [evalSW_preserves_le 113 s hs 53 (by decide)]; exact hl
  apply swStmtSafe_pair_with (P := PValid)
  · apply swStmtSafe_pair_with (P := PValid)
      (kInitTables_safe_and_inv (r := init.readable) hctxW e1 w1 hb1).1
      ⟨(kInitTables_safe_and_inv (r := init.readable) hctxW e1 w1 hb1).2,
       by rw [evalSW_preserves_le 53 kInitTables (by decide) 50 (by decide)]; exact hrate1,
       by rw [evalSW_preserves_le 53 kInitTables (by decide) 53 (by decide)]; exact hlen1⟩
    intro e2 w2 ⟨hi2, _, _⟩
    exact kStateInitLoop_safe hctxW hioR e2 w2 hi2
  · rw [evalSW_pair_eq]
    exact hPValid_pres kStateInitLoop (by decide) _ _
      ⟨(kInitTables_safe_and_inv (r := init.readable) hctxW e1 w1 hb1).2,
       by rw [evalSW_preserves_le 53 kInitTables (by decide) 50 (by decide)]; exact hrate1,
       by rw [evalSW_preserves_le 53 kInitTables (by decide) 53 (by decide)]; exact hlen1⟩
  · intro e3 w3 hP3
    apply swStmtSafe_pair_with (P := PValid)
    · apply swStmtSafe_pair_with (P := fun e4 => PValid e4 ∧ e4 166 = 0#64 ∧ e4 168 = 16#64)
        (swStmtSafe_of_pureArith init.readable writable kAbsPre (by decide) e3 w3)
        ⟨hPValid_pres kAbsPre (by decide) e3 w3 hP3, rfl, rfl⟩
      intro e4 w4 ⟨⟨hi4, hr4, hl4⟩, hpos4, hc16_4⟩
      exact kAbsorbLoop_safe hctxR hctxW hioR e4 w4 hi4 hr4 hl4 hpos4 hc16_4
    · exact hPValid_pres (.pair kAbsPre kAbsorbLoop) (by decide) e3 w3 hP3
    · intro e5 w5 ⟨hi5, hr5, _⟩
      exact kOutputPhase_safe hctxR hctxW hioW e5 w5 hi5 hr5

/-- **Flagship Hardware Theorem (`keccakF1600_sw_pcc_sound`)**:
ZERO-GAP End-to-End Hardware Machine-Code Certification for the CNSA 2.0 NIST FIPS 202
Keccak-f[1600] + SHA3-384 + SHA3-512 + SHAKE256 kernel `kernels/crypto/keccak_f1600.nssa`
(exact 14,509-byte `noble-lower compile-store-world` x86-64 binary, 2,456 B static stack, 0 callees)
under arbitrary `stackMem0` and universal `havoc`. -/
theorem keccakF1600_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    let spec := evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456 := by
  have hstack' : swStaticStackBound keccakF1600Prog [] ≤ stackLimit := by
    rw [keccakF1600_static_stack_bound]; exact hstack
  have hsafe := keccakF1600_prog_safe init writable hpre
  have hres := validateStoreWorldLinked_sound keccakF1600Prog []
    keccakF1600Chunks keccakF1600Chunks
    keccakF1600_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [keccakF1600_static_stack_bound] at hres
  exact hres

/-! ============================================================================
    SECTION 5: Memory Abstraction, Byte↔Lane Bridges & Constant Table Semantics
    ============================================================================ -/

def DisjointSpan (base1 : BitVec 64) (len1 : Nat) (base2 : BitVec 64) (len2 : Nat) : Prop :=
  ∀ i j : Nat, i < len1 → j < len2 → base1 + BitVec.ofNat 64 i ≠ base2 + BitVec.ofNat 64 j

def MemAgreesOutside (m1 m2 : Mem) (base : BitVec 64) (lo hi : Nat) : Prop :=
  ∀ addr : BitVec 64, (∀ off : Nat, lo ≤ off → off < hi → addr ≠ base + BitVec.ofNat 64 off) →
    m1 addr = m2 addr

/-- Little-endian 25-lane `KeccakState` read from `base[0..200)` in memory `mem`. -/
def keccakStateOfMem (mem : Mem) (base : BitVec 64) : KeccakState :=
  ⟨(readU64 mem (base + 0#64)).toNat,   (readU64 mem (base + 8#64)).toNat,
   (readU64 mem (base + 16#64)).toNat,  (readU64 mem (base + 24#64)).toNat,
   (readU64 mem (base + 32#64)).toNat,  (readU64 mem (base + 40#64)).toNat,
   (readU64 mem (base + 48#64)).toNat,  (readU64 mem (base + 56#64)).toNat,
   (readU64 mem (base + 64#64)).toNat,  (readU64 mem (base + 72#64)).toNat,
   (readU64 mem (base + 80#64)).toNat,  (readU64 mem (base + 88#64)).toNat,
   (readU64 mem (base + 96#64)).toNat,  (readU64 mem (base + 104#64)).toNat,
   (readU64 mem (base + 112#64)).toNat, (readU64 mem (base + 120#64)).toNat,
   (readU64 mem (base + 128#64)).toNat, (readU64 mem (base + 136#64)).toNat,
   (readU64 mem (base + 144#64)).toNat, (readU64 mem (base + 152#64)).toNat,
   (readU64 mem (base + 160#64)).toNat, (readU64 mem (base + 168#64)).toNat,
   (readU64 mem (base + 176#64)).toNat, (readU64 mem (base + 184#64)).toNat,
   (readU64 mem (base + 192#64)).toNat⟩

/-- Read `cnt` bytes starting at `base + off` from memory `mem` as `List Nat` (in `0..255`). -/
def readBytesMem (mem : Mem) (base : BitVec 64) (off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (readU8Bv mem (base + BitVec.ofNat 64 off)).toNat :: readBytesMem mem base (off + 1) k

/-- FIPS 202 rho+pi destination byte offsets (`lane_idx * 8`) for `step ∈ 0..23`. -/
def kPiOff : Nat → Nat
  | 0  => 80  | 1  => 56  | 2  => 88  | 3  => 136 | 4  => 144 | 5  => 24
  | 6  => 40  | 7  => 128 | 8  => 64  | 9  => 168 | 10 => 192 | 11 => 32
  | 12 => 120 | 13 => 184 | 14 => 152 | 15 => 104 | 16 => 96  | 17 => 16
  | 18 => 160 | 19 => 112 | 20 => 176 | 21 => 72  | 22 => 48  | 23 => 8
  | _  => 0

/-- FIPS 202 rho rotation counts (strictly in `1..62`) for `step ∈ 0..23`. -/
def kRhoRot : Nat → Nat
  | 0  => 1  | 1  => 3  | 2  => 6  | 3  => 10 | 4  => 15 | 5  => 21
  | 6  => 28 | 7  => 36 | 8  => 45 | 9  => 55 | 10 => 2  | 11 => 14
  | 12 => 27 | 13 => 41 | 14 => 56 | 15 => 8  | 16 => 25 | 17 => 43
  | 18 => 62 | 19 => 18 | 20 => 39 | 21 => 61 | 22 => 20 | 23 => 44
  | _  => 0

private def KTablesPopulated (mem : Mem) (ctx : BitVec 64) : Prop :=
  (∀ r < 24, readU64 mem (ctx + BitVec.ofNat 64 (288 + 8 * r)) = BitVec.ofNat 64 (keccakRC r)) ∧
  (∀ s < 24, readU64 mem (ctx + BitVec.ofNat 64 (480 + 8 * s)) = BitVec.ofNat 64 (kPiOff s)) ∧
  (∀ s < 24, readU64 mem (ctx + BitVec.ofNat 64 (672 + 8 * s)) = BitVec.ofNat 64 (kRhoRot s))

private theorem bv64_add_ofNat_assoc (b : BitVec 64) (x y : Nat) :
    (b + BitVec.ofNat 64 x) + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem bv64_add_ofNat_ne {b : BitVec 64} {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hne : x ≠ y) :
    b + BitVec.ofNat 64 x ≠ b + BitVec.ofNat 64 y := by
  intro h
  have h1 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by
    have := congrArg (fun z => z - b) h
    simpa [BitVec.add_comm] using this
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2
  exact hne h2

private theorem memAgreesOutside_refl (m : Mem) (base : BitVec 64) (lo hi : Nat) :
    MemAgreesOutside m m base lo hi := fun _ _ => rfl

private theorem memAgreesOutside_trans {m1 m2 m3 : Mem} {base : BitVec 64} {lo hi : Nat}
    (h12 : MemAgreesOutside m1 m2 base lo hi) (h23 : MemAgreesOutside m2 m3 base lo hi) :
    MemAgreesOutside m1 m3 base lo hi :=
  fun a ha => (h12 a ha).trans (h23 a ha)

private theorem memAgreesOutside_mono {m1 m2 : Mem} {base : BitVec 64} {lo1 hi1 lo2 hi2 : Nat}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (h : MemAgreesOutside m1 m2 base lo1 hi1) :
    MemAgreesOutside m1 m2 base lo2 hi2 :=
  fun a ha => h a (fun off h1 h2 => ha off (by omega) (by omega))

private theorem writeU8Bv_apply_ne (m : Mem) (p a : BitVec 64) (v : BitVec 8) (hne : a ≠ p) :
    writeU8Bv m p v a = m a := by
  simp [writeU8Bv, writeU8, hne]

private theorem writeU8Bv_agreesOutside (m : Mem) (base : BitVec 64) (off lo hi : Nat) (v : BitVec 8)
    (hlo : lo ≤ off) (hhi : off < hi) :
    MemAgreesOutside (writeU8Bv m (base + BitVec.ofNat 64 off) v) m base lo hi := by
  intro a ha
  exact writeU8Bv_apply_ne m _ a v (ha off hlo hhi)

private theorem writeU64_apply_ne (m : Mem) (p a : BitVec 64) (v : BitVec 64)
    (h : ∀ k < 8, a ≠ p + BitVec.ofNat 64 k) :
    writeU64 m p v a = m a := by
  have h0 : a ≠ p := by
    have := h 0 (by decide); simpa using this
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp [writeU64, writeU8Bv, writeU8, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem writeU64_agreesOutside (m : Mem) (base : BitVec 64) (off lo hi : Nat) (v : BitVec 64)
    (hlo : lo ≤ off) (hhi : off + 8 ≤ hi) :
    MemAgreesOutside (writeU64 m (base + BitVec.ofNat 64 off) v) m base lo hi := by
  intro a ha
  apply writeU64_apply_ne
  intro k hk
  rw [bv64_add_ofNat_assoc]
  exact ha (off + k) (by omega) (by omega)

private theorem readU64_congr_bytes {m1 m2 : Mem} {p : BitVec 64}
    (h : ∀ k < 8, m1 (p + BitVec.ofNat 64 k) = m2 (p + BitVec.ofNat 64 k)) :
    readU64 m1 p = readU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa using h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [readU64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readU64_eq_of_agreesOutside {m1 m2 : Mem} {base : BitVec 64} {lo hi off : Nat}
    (hag : MemAgreesOutside m1 m2 base lo hi)
    (hhi : hi < 2 ^ 64) (hoff : off + 8 ≤ 2 ^ 64)
    (hdisj : off + 8 ≤ lo ∨ hi ≤ off) :
    readU64 m1 (base + BitVec.ofNat 64 off) = readU64 m2 (base + BitVec.ofNat 64 off) := by
  apply readU64_congr_bytes
  intro k hk
  rw [bv64_add_ofNat_assoc]
  apply hag
  intro j hj1 hj2
  exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)

private theorem readU64_writeU64_off_same (m : Mem) (base : BitVec 64) (off : Nat) (v : BitVec 64) :
    readU64 (writeU64 m (base + BitVec.ofNat 64 off) v) (base + BitVec.ofNat 64 off) = v :=
  NobleMemSem.readU64_writeU64_same m (base + BitVec.ofNat 64 off) v

private theorem readU64_writeU64_off_ne (m : Mem) (base : BitVec 64) (off1 off2 : Nat) (v : BitVec 64)
    (h1 : off1 + 8 < 2 ^ 64) (h2 : off2 + 8 < 2 ^ 64) (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64 (writeU64 m (base + BitVec.ofNat 64 off1) v) (base + BitVec.ofNat 64 off2) =
      readU64 m (base + BitVec.ofNat 64 off2) :=
  readU64_eq_of_agreesOutside
    (writeU64_agreesOutside m base off1 off1 (off1 + 8) v (Nat.le_refl _) (Nat.le_refl _))
    h1 (by omega) (by omega)

private theorem readU64_eq_of_disjoint {m1 m2 : Mem} {base1 base2 : BitVec 64} {len1 len2 off : Nat}
    (hdisj : DisjointSpan base1 len1 base2 len2)
    (hag : MemAgreesOutside m1 m2 base1 0 len1)
    (hoff : off + 8 ≤ len2) :
    readU64 m1 (base2 + BitVec.ofNat 64 off) = readU64 m2 (base2 + BitVec.ofNat 64 off) := by
  apply readU64_congr_bytes
  intro k hk
  rw [bv64_add_ofNat_assoc]
  apply hag
  intro j _ hj
  exact (hdisj j (off + k) hj (by omega)).symm

private theorem readBytesMem_congr {m1 m2 : Mem} {base : BitVec 64} {off cnt : Nat}
    (h : ∀ i < cnt, m1 (base + BitVec.ofNat 64 (off + i)) = m2 (base + BitVec.ofNat 64 (off + i))) :
    readBytesMem m1 base off cnt = readBytesMem m2 base off cnt := by
  induction cnt generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [readBytesMem, readU8Bv]
    congr 1
    · have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0]
    · apply ih; intro i hi
      have := h (i + 1) (by omega)
      rwa [show off + (i + 1) = off + 1 + i by omega] at this

private theorem readBytesMem_agreesOutside_disjoint {m1 m2 : Mem} {ctx io : BitVec 64} {off cnt : Nat}
    (hdisj : DisjointSpan ctx 1024 io 2048)
    (hag : MemAgreesOutside m1 m2 ctx 0 1024)
    (hfit : off + cnt ≤ 2048) :
    readBytesMem m1 io off cnt = readBytesMem m2 io off cnt := by
  apply readBytesMem_congr
  intro i hi
  apply hag
  intro j _ hj
  exact (hdisj j (off + i) hj (by omega)).symm

private theorem kTablesPopulated_of_agreesOutside {m1 m2 : Mem} {ctx : BitVec 64}
    (hag : MemAgreesOutside m1 m2 ctx 0 280) (ht : KTablesPopulated m2 ctx) :
    KTablesPopulated m1 ctx := by
  rcases ht with ⟨hrc, hpi, hrot⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [readU64_eq_of_agreesOutside hag (by decide) (by omega) (Or.inr (by omega))]
    exact hrc r hr
  · intro s hs
    rw [readU64_eq_of_agreesOutside hag (by decide) (by omega) (Or.inr (by omega))]
    exact hpi s hs
  · intro s hs
    rw [readU64_eq_of_agreesOutside hag (by decide) (by omega) (Or.inr (by omega))]
    exact hrot s hs

private theorem kTablesPopulated_of_io_write {m1 m2 : Mem} {ctx io : BitVec 64}
    (hdisj : DisjointSpan ctx 1024 io 2048)
    (hag : MemAgreesOutside m1 m2 io 0 2048) (ht : KTablesPopulated m2 ctx) :
    KTablesPopulated m1 ctx := by
  have hdisjSym : DisjointSpan io 2048 ctx 1024 := fun i j hi hj h => hdisj j i hj hi h.symm
  rcases ht with ⟨hrc, hpi, hrot⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [readU64_eq_of_disjoint hdisjSym hag (by omega)]; exact hrc r hr
  · intro s hs
    rw [readU64_eq_of_disjoint hdisjSym hag (by omega)]; exact hpi s hs
  · intro s hs
    rw [readU64_eq_of_disjoint hdisjSym hag (by omega)]; exact hrot s hs

private theorem keccakStateOfMem_of_agreesOutside {m1 m2 : Mem} {ctx : BitVec 64} {lo hi : Nat}
    (hlo : 200 ≤ lo) (hhi : hi < 2 ^ 64)
    (hag : MemAgreesOutside m1 m2 ctx lo hi) :
    keccakStateOfMem m1 ctx = keccakStateOfMem m2 ctx := by
  have hlane : ∀ i < 25, readU64 m1 (ctx + BitVec.ofNat 64 (8 * i)) = readU64 m2 (ctx + BitVec.ofNat 64 (8 * i)) := by
    intro i hi25
    exact readU64_eq_of_agreesOutside hag hhi (by omega) (Or.inl (by omega))
  unfold keccakStateOfMem
  simp only [
    show (0#64 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl,
    show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl,
    show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl,
    show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl,
    show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
    show (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) from rfl,
    show (72#64 : BitVec 64) = BitVec.ofNat 64 (8 * 9) from rfl,
    show (80#64 : BitVec 64) = BitVec.ofNat 64 (8 * 10) from rfl,
    show (88#64 : BitVec 64) = BitVec.ofNat 64 (8 * 11) from rfl,
    show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl,
    show (104#64 : BitVec 64) = BitVec.ofNat 64 (8 * 13) from rfl,
    show (112#64 : BitVec 64) = BitVec.ofNat 64 (8 * 14) from rfl,
    show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl,
    show (128#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
    show (136#64 : BitVec 64) = BitVec.ofNat 64 (8 * 17) from rfl,
    show (144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 18) from rfl,
    show (152#64 : BitVec 64) = BitVec.ofNat 64 (8 * 19) from rfl,
    show (160#64 : BitVec 64) = BitVec.ofNat 64 (8 * 20) from rfl,
    show (168#64 : BitVec 64) = BitVec.ofNat 64 (8 * 21) from rfl,
    show (176#64 : BitVec 64) = BitVec.ofNat 64 (8 * 22) from rfl,
    show (184#64 : BitVec 64) = BitVec.ofNat 64 (8 * 23) from rfl,
    show (192#64 : BitVec 64) = BitVec.ofNat 64 (8 * 24) from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), hlane 4 (by decide),
    hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide), hlane 8 (by decide), hlane 9 (by decide),
    hlane 10 (by decide), hlane 11 (by decide), hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide),
    hlane 15 (by decide), hlane 16 (by decide), hlane 17 (by decide), hlane 18 (by decide), hlane 19 (by decide),
    hlane 20 (by decide), hlane 21 (by decide), hlane 22 (by decide), hlane 23 (by decide), hlane 24 (by decide)]

private theorem keccakStateOfMem_of_disjoint {m1 m2 : Mem} {base1 base2 : BitVec 64} {len1 len2 : Nat}
    (hdisj : DisjointSpan base1 len1 base2 len2)
    (hag : MemAgreesOutside m1 m2 base1 0 len1) (h200 : 200 ≤ len2) :
    keccakStateOfMem m1 base2 = keccakStateOfMem m2 base2 := by
  have hlane : ∀ i < 25, readU64 m1 (base2 + BitVec.ofNat 64 (8 * i)) = readU64 m2 (base2 + BitVec.ofNat 64 (8 * i)) := by
    intro i hi25; exact readU64_eq_of_disjoint hdisj hag (by omega)
  unfold keccakStateOfMem
  simp only [
    show (0#64 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl,
    show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl,
    show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl,
    show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl,
    show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
    show (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) from rfl,
    show (72#64 : BitVec 64) = BitVec.ofNat 64 (8 * 9) from rfl,
    show (80#64 : BitVec 64) = BitVec.ofNat 64 (8 * 10) from rfl,
    show (88#64 : BitVec 64) = BitVec.ofNat 64 (8 * 11) from rfl,
    show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl,
    show (104#64 : BitVec 64) = BitVec.ofNat 64 (8 * 13) from rfl,
    show (112#64 : BitVec 64) = BitVec.ofNat 64 (8 * 14) from rfl,
    show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl,
    show (128#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
    show (136#64 : BitVec 64) = BitVec.ofNat 64 (8 * 17) from rfl,
    show (144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 18) from rfl,
    show (152#64 : BitVec 64) = BitVec.ofNat 64 (8 * 19) from rfl,
    show (160#64 : BitVec 64) = BitVec.ofNat 64 (8 * 20) from rfl,
    show (168#64 : BitVec 64) = BitVec.ofNat 64 (8 * 21) from rfl,
    show (176#64 : BitVec 64) = BitVec.ofNat 64 (8 * 22) from rfl,
    show (184#64 : BitVec 64) = BitVec.ofNat 64 (8 * 23) from rfl,
    show (192#64 : BitVec 64) = BitVec.ofNat 64 (8 * 24) from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), hlane 4 (by decide),
    hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide), hlane 8 (by decide), hlane 9 (by decide),
    hlane 10 (by decide), hlane 11 (by decide), hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide),
    hlane 15 (by decide), hlane 16 (by decide), hlane 17 (by decide), hlane 18 (by decide), hlane 19 (by decide),
    hlane 20 (by decide), hlane 21 (by decide), hlane 22 (by decide), hlane 23 (by decide), hlane 24 (by decide)]

private theorem bv64_not_toNat (x : BitVec 64) :
    (x ^^^ 0xffffffffffffffff#64).toNat = not64 x.toNat := by
  simp only [not64, mask64, allOnes64, BitVec.toNat_xor]
  rw [Nat.mod_eq_of_lt x.isLt]; rfl

private theorem bv64_rotl_toNat_direct (x : BitVec 64) (r : Nat) (_hr1 : 1 ≤ r) (_hr2 : r ≤ 63) :
    ((x <<< r) ||| (x >>> (64 - r))).toNat = rotl64 x.toNat r := by
  simp only [rotl64, mask64, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  rw [Nat.mod_eq_of_lt x.isLt]

private theorem readU64_getLsbD_byte (mem : Mem) (p : BitVec 64) (k : Nat) (hk : k < 64) :
    (readU64 mem p).getLsbD k = (mem (p + BitVec.ofNat 64 (k / 8))).toBitVec.getLsbD (k % 8) := by
  by_cases c0 : k < 8
  · have hdiv : k / 8 = 0 := by omega
    have hmod : k % 8 = k := by omega
    rw [hdiv, hmod]
    simp [readU64, hk, show k < 16 by omega, show k < 24 by omega,
          show k < 32 by omega, show k < 40 by omega, show k < 48 by omega, show k < 56 by omega, c0]
  · by_cases c1 : k < 16
    · have hdiv : k / 8 = 1 := by omega
      have hmod : k % 8 = k - 8 := by omega
      rw [hdiv, hmod]
      have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [readU64, hb0, hk, show k < 24 by omega, show k < 32 by omega,
            show k < 40 by omega, show k < 48 by omega, show k < 56 by omega, c0, c1]
    · by_cases c2 : k < 24
      · have hdiv : k / 8 = 2 := by omega
        have hmod : k % 8 = k - 16 := by omega
        rw [hdiv, hmod]
        have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [readU64, hb0, hb1, hk, show k < 32 by omega,
              show k < 40 by omega, show k < 48 by omega, show k < 56 by omega, c0, c1, c2]
      · by_cases c3 : k < 32
        · have hdiv : k / 8 = 3 := by omega
          have hmod : k % 8 = k - 24 := by omega
          rw [hdiv, hmod]
          have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
          have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (k - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          simp [readU64, hb0, hb1, hb2, hk,
                show k < 40 by omega, show k < 48 by omega, show k < 56 by omega, c0, c1, c2, c3]
        · by_cases c4 : k < 40
          · have hdiv : k / 8 = 4 := by omega
            have hmod : k % 8 = k - 32 := by omega
            rw [hdiv, hmod]
            have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
            have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
            have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (k - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
            have hb3 : (mem (p + 3#64)).toBitVec.getLsbD (k - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
            simp [readU64, hb0, hb1, hb2, hb3, hk,
                  show k < 48 by omega, show k < 56 by omega, c0, c1, c2, c3, c4]
          · by_cases c5 : k < 48
            · have hdiv : k / 8 = 5 := by omega
              have hmod : k % 8 = k - 40 := by omega
              rw [hdiv, hmod]
              have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
              have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
              have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (k - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
              have hb3 : (mem (p + 3#64)).toBitVec.getLsbD (k - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
              have hb4 : (mem (p + 4#64)).toBitVec.getLsbD (k - 32) = false := BitVec.getLsbD_of_ge _ _ (by omega)
              simp [readU64, hb0, hb1, hb2, hb3, hb4, hk,
                    show k < 56 by omega, c0, c1, c2, c3, c4, c5]
            · by_cases c6 : k < 56
              · have hdiv : k / 8 = 6 := by omega
                have hmod : k % 8 = k - 48 := by omega
                rw [hdiv, hmod]
                have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (k - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb3 : (mem (p + 3#64)).toBitVec.getLsbD (k - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb4 : (mem (p + 4#64)).toBitVec.getLsbD (k - 32) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb5 : (mem (p + 5#64)).toBitVec.getLsbD (k - 40) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                simp [readU64, hb0, hb1, hb2, hb3, hb4, hb5, hk, c0, c1, c2, c3, c4, c5, c6]
              · have hdiv : k / 8 = 7 := by omega
                have hmod : k % 8 = k - 56 := by omega
                rw [hdiv, hmod]
                have hb0 : (mem p).toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (k - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb3 : (mem (p + 3#64)).toBitVec.getLsbD (k - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb4 : (mem (p + 4#64)).toBitVec.getLsbD (k - 32) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb5 : (mem (p + 5#64)).toBitVec.getLsbD (k - 40) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                have hb6 : (mem (p + 6#64)).toBitVec.getLsbD (k - 48) = false := BitVec.getLsbD_of_ge _ _ (by omega)
                simp [readU64, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hk, c0, c1, c2, c3, c4, c5, c6]

private theorem readU64_byte_extract (mem : Mem) (p : BitVec 64) (j : Nat) (hj : j < 8) :
    ((readU64 mem p).toNat >>> (j * 8)) % 256 = (readU8Bv mem (p + BitVec.ofNat 64 j)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  change (decide (k < 8) && (readU64 mem p).getLsbD (j * 8 + k)) = (readU8Bv mem (p + BitVec.ofNat 64 j)).getLsbD k
  by_cases hk : k < 8
  · simp only [hk, decide_true, Bool.true_and]
    rw [readU64_getLsbD_byte mem p (j * 8 + k) (by omega)]
    have hdiv : (j * 8 + k) / 8 = j := by omega
    have hmod : (j * 8 + k) % 8 = k := by omega
    rw [hdiv, hmod]; rfl
  · simp only [hk, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

private theorem readU8_eq_keccakReadByte (mem : Mem) (ctx : BitVec 64) (pos : Nat) (hpos : pos < 200) :
    (readU8Bv mem (ctx + BitVec.ofNat 64 pos)).toNat =
      keccakReadByte (keccakStateOfMem mem ctx) pos := by
  have hdiv : pos / 8 < 25 := by omega
  have hmod : pos % 8 < 8 := by omega
  have hposEq : ctx + BitVec.ofNat 64 pos = (ctx + BitVec.ofNat 64 (8 * (pos / 8))) + BitVec.ofNat 64 (pos % 8) := by
    rw [bv64_add_ofNat_assoc]; congr 2; omega
  rw [hposEq, ← readU64_byte_extract mem (ctx + BitVec.ofNat 64 (8 * (pos / 8))) (pos % 8) hmod]
  unfold keccakReadByte keccakGetLane keccakStateOfMem
  match hq : pos / 8 with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl
  | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
  | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl
  | _ + 25 => omega

private theorem readU64_writeU8Bv_xor (mem : Mem) (p : BitVec 64) (j : Nat) (hj : j < 8) (b : BitVec 8) :
    readU64 (writeU8Bv mem (p + BitVec.ofNat 64 j) (readU8Bv mem (p + BitVec.ofNat 64 j) ^^^ b)) p =
      readU64 mem p ^^^ (BitVec.setWidth 64 b <<< (j * 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [readU64_getLsbD_byte _ p k hk, BitVec.getLsbD_xor, readU64_getLsbD_byte mem p k hk,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hdiv : k / 8 = j
  · rw [hdiv]
    have hge : ¬ k < j * 8 := by omega
    have hsub : k - j * 8 = k % 8 := by omega
    have hmod64 : k % 8 < 64 := by omega
    simp [writeU8Bv, writeU8, readU8Bv, hge, hsub, hmod64, hk]
  · have hne : p + BitVec.ofNat 64 (k / 8) ≠ p + BitVec.ofNat 64 j :=
      bv64_add_ofNat_ne (by omega) (by omega) hdiv
    rw [writeU8Bv_apply_ne _ _ _ _ hne]
    by_cases hlt : k < j * 8
    · simp [hlt, hk]
    · have hge8 : 8 ≤ k - j * 8 := by omega
      have hb0 : b.getLsbD (k - j * 8) = false := BitVec.getLsbD_of_ge _ _ hge8
      simp [hlt, hb0, hk]

private theorem keccakStateOfMem_xorByte (mem : Mem) (ctx : BitVec 64) (pos : Nat) (hpos : pos < 200) (b : BitVec 8) :
    keccakStateOfMem
      (writeU8Bv mem (ctx + BitVec.ofNat 64 pos) (readU8Bv mem (ctx + BitVec.ofNat 64 pos) ^^^ b)) ctx =
    keccakXorByte (keccakStateOfMem mem ctx) pos b.toNat := by
  let mem' := writeU8Bv mem (ctx + BitVec.ofNat 64 pos) (readU8Bv mem (ctx + BitVec.ofNat 64 pos) ^^^ b)
  have hother : ∀ lane < 25, lane ≠ pos / 8 →
      readU64 mem' (ctx + BitVec.ofNat 64 (8 * lane)) = readU64 mem (ctx + BitVec.ofNat 64 (8 * lane)) := by
    intro lane hl hne
    apply readU64_eq_of_agreesOutside (writeU8Bv_agreesOutside mem ctx pos pos (pos + 1) _ (Nat.le_refl _) (by omega))
      (by omega) (by omega)
    omega
  have hsame : (readU64 mem' (ctx + BitVec.ofNat 64 (8 * (pos / 8)))).toNat =
      (readU64 mem (ctx + BitVec.ofNat 64 (8 * (pos / 8)))).toNat ^^^ ((b.toNat % 256) <<< ((pos % 8) * 8)) := by
    have hposEq : ctx + BitVec.ofNat 64 pos = (ctx + BitVec.ofNat 64 (8 * (pos / 8))) + BitVec.ofNat 64 (pos % 8) := by
      rw [bv64_add_ofNat_assoc]; congr 2; omega
    have hxor := readU64_writeU8Bv_xor mem (ctx + BitVec.ofNat 64 (8 * (pos / 8))) (pos % 8) (by omega) b
    rw [← hposEq] at hxor
    change (readU64 mem' (ctx + BitVec.ofNat 64 (8 * (pos / 8)))).toNat = _
    rw [hxor, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have hb : b.toNat % 256 = b.toNat := Nat.mod_eq_of_lt b.isLt
    have hb64 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by have := b.isLt; omega)
    rw [hb, hb64, Nat.mod_eq_of_lt]
    have hlt : b.toNat < 256 := b.isLt
    have hsh : (pos % 8) * 8 ≤ 56 := by omega
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ ((pos % 8) * 8) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide : 0 < 2) hsh
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))) (by omega)
  have hlane : ∀ i < 25,
      (readU64 mem' (ctx + BitVec.ofNat 64 (8 * i))).toNat =
        if i = pos / 8 then
          (readU64 mem (ctx + BitVec.ofNat 64 (8 * i))).toNat ^^^ ((b.toNat % 256) <<< ((pos % 8) * 8))
        else
          (readU64 mem (ctx + BitVec.ofNat 64 (8 * i))).toNat := by
    intro i hi
    split
    · rename_i heq; subst heq; exact hsame
    · rename_i hne; rw [hother i hi hne]
  change keccakStateOfMem mem' ctx = keccakXorByte (keccakStateOfMem mem ctx) pos b.toNat
  unfold keccakXorByte keccakXorLane keccakStateOfMem
  simp only [
    show (0#64 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl,
    show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl,
    show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl,
    show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl,
    show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
    show (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) from rfl,
    show (72#64 : BitVec 64) = BitVec.ofNat 64 (8 * 9) from rfl,
    show (80#64 : BitVec 64) = BitVec.ofNat 64 (8 * 10) from rfl,
    show (88#64 : BitVec 64) = BitVec.ofNat 64 (8 * 11) from rfl,
    show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl,
    show (104#64 : BitVec 64) = BitVec.ofNat 64 (8 * 13) from rfl,
    show (112#64 : BitVec 64) = BitVec.ofNat 64 (8 * 14) from rfl,
    show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl,
    show (128#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
    show (136#64 : BitVec 64) = BitVec.ofNat 64 (8 * 17) from rfl,
    show (144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 18) from rfl,
    show (152#64 : BitVec 64) = BitVec.ofNat 64 (8 * 19) from rfl,
    show (160#64 : BitVec 64) = BitVec.ofNat 64 (8 * 20) from rfl,
    show (168#64 : BitVec 64) = BitVec.ofNat 64 (8 * 21) from rfl,
    show (176#64 : BitVec 64) = BitVec.ofNat 64 (8 * 22) from rfl,
    show (184#64 : BitVec 64) = BitVec.ofNat 64 (8 * 23) from rfl,
    show (192#64 : BitVec 64) = BitVec.ofNat 64 (8 * 24) from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), hlane 4 (by decide),
    hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide), hlane 8 (by decide), hlane 9 (by decide),
    hlane 10 (by decide), hlane 11 (by decide), hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide),
    hlane 15 (by decide), hlane 16 (by decide), hlane 17 (by decide), hlane 18 (by decide), hlane 19 (by decide),
    hlane 20 (by decide), hlane 21 (by decide), hlane 22 (by decide), hlane 23 (by decide), hlane 24 (by decide)]
  match hq : pos / 8 with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => simp only [Nat.reduceEqDiff, ↓reduceIte]
  | _ + 25 => omega

/-! ### Constant Table Initialization Semantics (`kInitTables_spec`) -/

private def isTableStoreSpan (baseSlot valBase : Nat) (lo hi : Nat) : StoreWorldStmt → Bool
  | .store .ram .u64 b idx val =>
    b == baseSlot && decide (hi = lo + 1 ∧ idx = 90 + lo ∧ val = valBase + lo)
  | .pair s1 s2 =>
    let mid := (lo + hi) / 2
    isTableStoreSpan baseSlot valBase lo mid s1 && isTableStoreSpan baseSlot valBase mid hi s2
  | _ => false

private theorem isTableStoreSpan_lt (baseSlot valBase : Nat) :
    ∀ (stmt : StoreWorldStmt) (lo hi : Nat), isTableStoreSpan baseSlot valBase lo hi stmt = true → lo < hi := by
  intro stmt
  induction stmt with
  | store rc sw b idx val =>
    intro lo hi h
    cases rc <;> cases sw <;> simp [isTableStoreSpan] at h
    omega
  | pair s1 s2 ih1 ih2 =>
    intro lo hi h
    simp only [isTableStoreSpan, Bool.and_eq_true] at h
    have h1 := ih1 lo ((lo + hi) / 2) h.1
    have h2 := ih2 ((lo + hi) / 2) hi h.2
    omega
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _
  | storeBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _ | ifNz _ _ _ | forLoop _ _ _ =>
    intro _ _ h; cases h

private theorem evalSW_tableStoreSpan_spec
    (ctx : BitVec 64) (pOff baseSlot valBase : Nat) (hpOff : pOff + 192 < 2 ^ 64) (fn : Nat → Nat)
    (e : SlotEnv) (hbase : e baseSlot = ctx + BitVec.ofNat 64 pOff)
    (ho : kInitOffRangeOk e)
    (hval : ∀ i < 24, e (valBase + i) = BitVec.ofNat 64 (fn i)) :
    ∀ (lo hi : Nat) (stmt : StoreWorldStmt) (w : World),
      hi ≤ 24 → lo < hi →
      isTableStoreSpan baseSlot valBase lo hi stmt = true →
      let p := evalStoreWorldStmt [] stmt e w
      p.1 = e ∧
      (∀ i, lo ≤ i → i < hi → readU64 p.2.mem (ctx + BitVec.ofNat 64 (pOff + 8 * i)) = BitVec.ofNat 64 (fn i)) ∧
      MemAgreesOutside p.2.mem w.mem ctx (pOff + 8 * lo) (pOff + 8 * hi) := by
  intro lo hi stmt
  induction stmt generalizing lo hi with
  | store rc sw b idx val =>
    intro w hhi hlt hsp
    cases rc <;> cases sw <;> simp [isTableStoreSpan] at hsp
    rcases hsp with ⟨rfl, rfl, rfl, rfl⟩
    simp only [evalStoreWorldStmt, writeStoreWidth, hbase, ho lo (by omega), hval lo (by omega),
      bv64_add_ofNat_assoc]
    refine ⟨trivial, ?_, ?_⟩
    · intro i hi1 hi2
      have : i = lo := by omega
      subst this
      exact readU64_writeU64_off_same w.mem ctx (pOff + 8 * i) _
    · exact writeU64_agreesOutside w.mem ctx (pOff + 8 * lo) (pOff + 8 * lo) (pOff + 8 * (lo + 1)) _
        (Nat.le_refl _) (by omega)
  | pair s1 s2 ih1 ih2 =>
    intro w hhi hlt hsp
    simp only [isTableStoreSpan, Bool.and_eq_true] at hsp
    have hmid1 : lo < (lo + hi) / 2 := isTableStoreSpan_lt baseSlot valBase s1 lo ((lo + hi) / 2) hsp.1
    have hmid2 : (lo + hi) / 2 < hi := isTableStoreSpan_lt baseSlot valBase s2 ((lo + hi) / 2) hi hsp.2
    have r1 := ih1 lo ((lo + hi) / 2) w (by omega) hmid1 hsp.1
    rcases r1 with ⟨he1, ht1, hag1⟩
    have r2 := ih2 ((lo + hi) / 2) hi (evalStoreWorldStmt [] s1 e w).2 hhi hmid2 hsp.2
    rw [evalSW_pair_eq, he1]
    rcases r2 with ⟨he2, ht2, hag2⟩
    refine ⟨he2, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases hm : i < (lo + hi) / 2
      · rw [readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))]
        exact ht1 i hi1 hm
      · exact ht2 i (by omega) hi2
    · exact memAgreesOutside_trans
        (memAgreesOutside_mono (by omega) (Nat.le_refl _) hag2)
        (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1)
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _
  | storeBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _ | ifNz _ _ _ | forLoop _ _ _ =>
    intro _ _ _ hsp; cases hsp

private theorem kInitRcConsts_vals (e : SlotEnv) (w : World) :
    ∀ i < 24, (evalStoreWorldStmt [] kInitRcConsts e w).1 (66 + i) = BitVec.ofNat 64 (keccakRC i) := by
  intro i hi
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl
  | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | _ + 24 => omega

private theorem kInitPiConsts_vals (e : SlotEnv) (w : World) :
    ∀ i < 24, (evalStoreWorldStmt [] kInitPiConsts e w).1 (114 + i) = BitVec.ofNat 64 (kPiOff i) := by
  intro i hi
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl
  | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | _ + 24 => omega

private theorem kInitRotConsts_vals (e : SlotEnv) (w : World) :
    ∀ i < 24, (evalStoreWorldStmt [] kInitRotConsts e w).1 (138 + i) = BitVec.ofNat 64 (kRhoRot i) := by
  intro i hi
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl
  | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | _ + 24 => omega

private theorem kInitTables_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hb : KBaseEq ctx io op len e) :
    let p := evalStoreWorldStmt [] kInitTables e w
    KRunInv ctx io op len p.1 ∧
    KTablesPopulated p.2.mem ctx ∧
    MemAgreesOutside p.2.mem w.mem ctx 288 864 := by
  unfold kInitTables
  let p1 := evalStoreWorldStmt [] kInitRcConsts e w
  have hw1 : p1.2 = w := evalSW_preserves_mem kInitRcConsts (by decide) e w
  have hb1 : KBaseEq ctx io op len p1.1 := kBaseEq_preserved kInitRcConsts (by decide) hb
  have hrcV1 : ∀ i < 24, p1.1 (66 + i) = BitVec.ofNat 64 (keccakRC i) := kInitRcConsts_vals e w
  let p2 := evalStoreWorldStmt [] kInitOffConsts p1.1 p1.2
  have hw2 : p2.2 = w := (evalSW_preserves_mem kInitOffConsts (by decide) p1.1 p1.2).trans hw1
  have hb2 : KBaseEq ctx io op len p2.1 := kBaseEq_preserved kInitOffConsts (by decide) hb1
  have ho2 : kInitOffRangeOk p2.1 := kInitOffConsts_rangeOk p1.1 p1.2
  have hrcV2 : ∀ i < 24, p2.1 (66 + i) = BitVec.ofNat 64 (keccakRC i) := fun i hi =>
    (evalSW_preserves_le 89 kInitOffConsts (by decide) (66 + i) (by omega) p1.1 p1.2).trans (hrcV1 i hi)
  let p3 := evalStoreWorldStmt [] kInitRcStores p2.1 p2.2
  have hrcSpec := evalSW_tableStoreSpan_spec ctx 288 44 66 (by decide) keccakRC p2.1
    ((hb2 44 (by decide)).trans (kBaseEnv_s44 _ _ _ _)) ho2 hrcV2 0 24 kInitRcStores p2.2
    (by decide) (by decide) (by decide)
  rcases hrcSpec with ⟨he3, hrcMem3, hag3⟩
  have hag3' : MemAgreesOutside p3.2.mem w.mem ctx 288 480 := by
    change MemAgreesOutside (evalStoreWorldStmt [] kInitRcStores p2.1 p2.2).2.mem w.mem ctx 288 480
    rw [← hw2]; exact hag3
  let p4 := evalStoreWorldStmt [] kInitPiConsts p3.1 p3.2
  have hw4 : p4.2 = p3.2 := evalSW_preserves_mem kInitPiConsts (by decide) p3.1 p3.2
  have hb4 : KBaseEq ctx io op len p4.1 := kBaseEq_preserved kInitPiConsts (by decide) (by rw [he3]; exact hb2)
  have ho4 : kInitOffRangeOk p4.1 := kInitOffRangeOk_preserved kInitPiConsts (by decide) (by rw [he3]; exact ho2)
  have hpiV4 : ∀ i < 24, p4.1 (114 + i) = BitVec.ofNat 64 (kPiOff i) := kInitPiConsts_vals p3.1 p3.2
  let p5 := evalStoreWorldStmt [] kInitPiStores p4.1 p4.2
  have hpiSpec := evalSW_tableStoreSpan_spec ctx 480 45 114 (by decide) kPiOff p4.1
    ((hb4 45 (by decide)).trans (kBaseEnv_s45 _ _ _ _)) ho4 hpiV4 0 24 kInitPiStores p4.2
    (by decide) (by decide) (by decide)
  rcases hpiSpec with ⟨he5, hpiMem5, hag5⟩
  have hag5' : MemAgreesOutside p5.2.mem p3.2.mem ctx 480 672 := by
    change MemAgreesOutside (evalStoreWorldStmt [] kInitPiStores p4.1 p4.2).2.mem p3.2.mem ctx 480 672
    rw [← hw4]; exact hag5
  let p6 := evalStoreWorldStmt [] kInitRotConsts p5.1 p5.2
  have hw6 : p6.2 = p5.2 := evalSW_preserves_mem kInitRotConsts (by decide) p5.1 p5.2
  have hb6 : KBaseEq ctx io op len p6.1 := kBaseEq_preserved kInitRotConsts (by decide) (by rw [he5]; exact hb4)
  have ho6 : kInitOffRangeOk p6.1 := kInitOffRangeOk_preserved kInitRotConsts (by decide) (by rw [he5]; exact ho4)
  have hrotV6 : ∀ i < 24, p6.1 (138 + i) = BitVec.ofNat 64 (kRhoRot i) := kInitRotConsts_vals p5.1 p5.2
  let p7 := evalStoreWorldStmt [] kInitRotStores p6.1 p6.2
  have hrotSpec := evalSW_tableStoreSpan_spec ctx 672 46 138 (by decide) kRhoRot p6.1
    ((hb6 46 (by decide)).trans (kBaseEnv_s46 _ _ _ _)) ho6 hrotV6 0 24 kInitRotStores p6.2
    (by decide) (by decide) (by decide)
  rcases hrotSpec with ⟨he7, hrotMem7, hag7⟩
  have hag7' : MemAgreesOutside p7.2.mem p5.2.mem ctx 672 864 := by
    change MemAgreesOutside (evalStoreWorldStmt [] kInitRotStores p6.1 p6.2).2.mem p5.2.mem ctx 672 864
    rw [← hw6]; exact hag7
  have hFinal : evalStoreWorldStmt [] (.pair (.pair kInitRcConsts (.pair kInitOffConsts kInitRcStores))
      (.pair (.pair kInitPiConsts kInitPiStores) (.pair kInitRotConsts kInitRotStores))) e w = p7 := by
    simp only [evalStoreWorldStmt, p7, p6, p5, p4, p3, p2, p1]
  rw [hFinal]
  have hag57 : MemAgreesOutside p7.2.mem p3.2.mem ctx 480 864 :=
    memAgreesOutside_trans (memAgreesOutside_mono (by decide) (by decide) hag7')
      (memAgreesOutside_mono (by decide) (by decide) hag5')
  refine ⟨⟨by rw [he7]; exact hb6,
           by rw [he7]; exact ho6 0 (by decide),
           by rw [he7]; exact ho6 1 (by decide),
           by rw [he7]; exact ho6 2 (by decide),
           by rw [he7]; exact ho6 3 (by decide),
           by rw [he7]; exact ho6 4 (by decide)⟩,
          ⟨?_, ?_, ?_⟩,
          memAgreesOutside_trans (memAgreesOutside_mono (by decide) (by decide) hag57)
            (memAgreesOutside_mono (by decide) (by decide) hag3')⟩
  · intro r hr
    rw [readU64_eq_of_agreesOutside hag57 (by decide) (by omega) (Or.inl (by omega))]
    exact hrcMem3 r (Nat.zero_le _) hr
  · intro s hs
    rw [readU64_eq_of_agreesOutside hag7' (by decide) (by omega) (Or.inl (by omega))]
    exact hpiMem5 s (Nat.zero_le _) hs
  · intro s hs
    exact hrotMem7 s (Nat.zero_le _) hs

/-! ============================================================================
    SECTION 6: Exact 24-Round Keccak-f[1600] Permutation Equivalence (`kPermLoop_spec`)
    ============================================================================ -/

private theorem kThetaCBody_step {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (x : Nat) (hx : x < 5) (hxSlot : e 188 = BitVec.ofNat 64 x) :
    let p := evalStoreWorldStmt [] kThetaCBody e w
    KRunInv ctx io op len p.1 ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (200 + 8 * x)) =
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 40)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 80)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 120)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 160)) ∧
    MemAgreesOutside p.2.mem w.mem ctx (200 + 8 * x) (200 + 8 * x + 8) := by
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h7 : e 7 = 3#64 := (hi.1 7 (by decide)).trans (kBaseEnv_s7 _ _ _ _)
  have h16 : e 16 = 40#64 := (hi.1 16 (by decide)).trans rfl
  have h21 : e 21 = 80#64 := (hi.1 21 (by decide)).trans rfl
  have h23 : e 23 = 120#64 := (hi.1 23 (by decide)).trans rfl
  have h26 : e 26 = 160#64 := (hi.1 26 (by decide)).trans rfl
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
  have h42 : e 42 = ctx + 200#64 := (hi.1 42 (by decide)).trans (kBaseEnv_s42 _ _ _ _)
  have hxo0 : (BitVec.ofNat 64 x <<< ((3#64 : BitVec 64).toNat % 64)) &&& 255#64 = BitVec.ofNat 64 (8 * x) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hxo1 : (BitVec.ofNat 64 (8 * x) + 40#64) &&& 255#64 = BitVec.ofNat 64 (8 * x + 40) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hxo2 : (BitVec.ofNat 64 (8 * x) + 80#64) &&& 255#64 = BitVec.ofNat 64 (8 * x + 80) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hxo3 : (BitVec.ofNat 64 (8 * x) + 120#64) &&& 255#64 = BitVec.ofNat 64 (8 * x + 120) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hxo4 : (BitVec.ofNat 64 (8 * x) + 160#64) &&& 255#64 = BitVec.ofNat 64 (8 * x + 160) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  refine ⟨kRunInv_preserved kThetaCBody (by decide) hi, ?_, ?_⟩
  · simp only [kThetaCBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h16, h21, h23, h26, h29, h42, hxSlot,
      hxo0, hxo1, hxo2, hxo3, hxo4, bv64_add_ofNat_assoc]
    rw [readU64_writeU64_off_same]
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp
  · simp only [kThetaCBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h16, h21, h23, h26, h29, h42, hxSlot,
      hxo0, hxo1, hxo2, hxo3, hxo4, bv64_add_ofNat_assoc]
    exact writeU64_agreesOutside w.mem ctx (200 + 8 * x) (200 + 8 * x) (200 + 8 * x + 8) _ (Nat.le_refl _) (Nat.le_refl _)

private def swForStep (iterSlot : Nat) (body : StoreWorldStmt)
    (i : BitVec 64) (ea : SlotEnv) (wa : World) : SlotEnv × World :=
  let r := evalStoreWorldStmt [] body ea wa
  (updateSlot r.1 iterSlot (i + 1#64), r.2)

private theorem evalSW_forLoop_eq (cntSlot iterSlot : Nat) (body : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.forLoop cntSlot iterSlot body) e w =
      evalSWForIter (swForStep iterSlot body) 0 (e cntSlot).toNat (updateSlot e iterSlot 0#64) w := by
  simp only [evalStoreWorldStmt]
  congr 1

private theorem evalSW_ifNz_true (cond : Nat) (t el : StoreWorldStmt) (e : SlotEnv) (w : World)
    (hc : e cond ≠ 0#64) :
    evalStoreWorldStmt [] (.ifNz cond t el) e w = evalStoreWorldStmt [] t e w := by
  simp only [evalStoreWorldStmt, bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte]

private theorem evalSW_ifNz_false (cond : Nat) (t el : StoreWorldStmt) (e : SlotEnv) (w : World)
    (hc : e cond = 0#64) :
    evalStoreWorldStmt [] (.ifNz cond t el) e w = evalStoreWorldStmt [] el e w := by
  simp only [evalStoreWorldStmt, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalSW_pair4_eq (s1 s2 s3 s4 : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair (.pair s1 s2) (.pair s3 s4)) e w =
      let p1 := evalStoreWorldStmt [] s1 e w
      let p2 := evalStoreWorldStmt [] s2 p1.1 p1.2
      let p3 := evalStoreWorldStmt [] s3 p2.1 p2.2
      evalStoreWorldStmt [] s4 p3.1 p3.2 := by
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]

private theorem evalSWForIter_step (iterSlot : Nat) (body : StoreWorldStmt) (base k : Nat) (e0 : SlotEnv) (w0 : World) :
    evalSWForIter (swForStep iterSlot body) base (k + 1) e0 w0 =
    evalSWForIter (swForStep iterSlot body) (base + 1) k
      (updateSlot (evalStoreWorldStmt [] body e0 w0).1 iterSlot (BitVec.ofNat 64 base + 1#64))
      (evalStoreWorldStmt [] body e0 w0).2 := rfl

private theorem kThetaCLoop_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) :
    let p := evalStoreWorldStmt [] kThetaCLoop e w
    KRunInv ctx io op len p.1 ∧
    (∀ x < 5, readU64 p.2.mem (ctx + BitVec.ofNat 64 (200 + 8 * x)) =
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 40)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 80)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 120)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * x + 160))) ∧
    MemAgreesOutside p.2.mem w.mem ctx 200 240 := by
  have hcnt : (e 9).toNat = 5 := by rw [hi.1 9 (by decide), kBaseEnv_s9]; rfl
  dsimp only [kThetaCLoop]
  rw [evalSW_forLoop_eq, hcnt]
  have hloop : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
      base + k ≤ 5 → KRunInv ctx io op len e0 → e0 188 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 188 kThetaCBody) base k e0 w0
      KRunInv ctx io op len p.1 ∧
      (∀ x, base ≤ x → x < base + k →
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (200 + 8 * x)) =
          readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * x)) ^^^
          readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * x + 40)) ^^^
          readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * x + 80)) ^^^
          readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * x + 120)) ^^^
          readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * x + 160))) ∧
      MemAgreesOutside p.2.mem w0.mem ctx (200 + 8 * base) (200 + 8 * (base + k)) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro e0 w0 _ hi0 _
      exact ⟨hi0, fun x hx1 hx2 => by omega, memAgreesOutside_refl _ _ _ _⟩
    | succ k ih =>
      intro e0 w0 hlim hi0 hslot
      dsimp only
      rw [evalSWForIter_step]
      have hstep := kThetaCBody_step e0 w0 hi0 base (by omega) hslot
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] kThetaCBody e0 w0 = p1 at hstep ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hi1, hc1, hag1⟩
      have hi1' : KRunInv ctx io op len (updateSlot e1 188 (BitVec.ofNat 64 base + 1#64)) :=
        kRunInv_update_gt (by decide) hi1
      have hslot' : updateSlot e1 188 (BitVec.ofNat 64 base + 1#64) 188 =
          BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 188 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' hslot' with ⟨hi2, hc2, hag2⟩
      refine ⟨hi2, ?_, ?_⟩
      · intro x hx1 hx2
        by_cases hxb : x = base
        · subst hxb
          rw [readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))]
          exact hc1
        · rw [hc2 x (by omega) (by omega)]
          have hlaneEq : ∀ off ≤ 192,
              readU64 w1.mem (ctx + BitVec.ofNat 64 off) =
              readU64 w0.mem (ctx + BitVec.ofNat 64 off) := fun off hoff =>
            readU64_eq_of_agreesOutside hag1 (by omega) (by omega) (Or.inl (by omega))
          rw [hlaneEq (8 * x) (by omega), hlaneEq (8 * x + 40) (by omega),
              hlaneEq (8 * x + 80) (by omega), hlaneEq (8 * x + 120) (by omega),
              hlaneEq (8 * x + 160) (by omega)]
      · exact memAgreesOutside_trans
          (memAgreesOutside_mono (by omega) (by omega) hag2)
          (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1)
  rcases hloop 0 5 (updateSlot e 188 0#64) w (by decide) (kRunInv_update_gt (by decide) hi) updateSlot_eq with ⟨hi', hc', hag'⟩
  exact ⟨hi', fun x hx => hc' x (Nat.zero_le _) hx, hag'⟩

private theorem kThetaDCalc_spec (p1 : SlotEnv × World)
    (hp1_5 : p1.1 5 = 1#64) (hp1_18 : p1.1 18 = 63#64)
    (c0 c1 c2 c3 c4 : BitVec 64)
    (hc0 : p1.1 208 = c0) (hc1 : p1.1 209 = c1) (hc2 : p1.1 210 = c2) (hc3 : p1.1 211 = c3) (hc4 : p1.1 212 = c4) :
    (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).1 216 = c4 ^^^ ((c1 <<< 1) ||| (c1 >>> 63)) ∧
    (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).1 220 = c0 ^^^ ((c2 <<< 1) ||| (c2 >>> 63)) ∧
    (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).1 224 = c1 ^^^ ((c3 <<< 1) ||| (c3 >>> 63)) ∧
    (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).1 228 = c2 ^^^ ((c4 <<< 1) ||| (c4 >>> 63)) ∧
    (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).1 232 = c3 ^^^ ((c0 <<< 1) ||| (c0 >>> 63)) := by
  have hsh1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
  have hsh63 : (63#64 : BitVec 64).toNat % 64 = 63 := rfl
  let sa : StoreWorldStmt :=
    .pair (.pair (.binOp .shl 213 209 5) (.binOp .shr 214 209 18))
          (.pair (.binOp .bor 215 213 214) (.pair (.binOp .bxor 216 212 215) (.binOp .shl 217 210 5)))
  let sb : StoreWorldStmt :=
    .pair (.pair (.binOp .shr 218 210 18) (.binOp .bor 219 217 218))
          (.pair (.binOp .bxor 220 208 219) (.pair (.binOp .shl 221 211 5) (.binOp .shr 222 211 18)))
  let sc : StoreWorldStmt :=
    .pair (.pair (.binOp .bor 223 221 222) (.binOp .bxor 224 209 223))
          (.pair (.binOp .shl 225 212 5) (.pair (.binOp .shr 226 212 18) (.binOp .bor 227 225 226)))
  let sd : StoreWorldStmt :=
    .pair (.pair (.binOp .bxor 228 210 227) (.binOp .shl 229 208 5))
          (.pair (.binOp .shr 230 208 18) (.pair (.binOp .bor 231 229 230) (.binOp .bxor 232 211 231)))
  have hsplit : kThetaDCalc = .pair (.pair sa sb) (.pair sc sd) := rfl
  rw [hsplit]
  have hstep1 : evalStoreWorldStmt [] (.pair (.pair sa sb) (.pair sc sd)) p1.1 p1.2 =
      let qa := evalStoreWorldStmt [] sa p1.1 p1.2
      let qb := evalStoreWorldStmt [] sb qa.1 qa.2
      let qc := evalStoreWorldStmt [] sc qb.1 qb.2
      evalStoreWorldStmt [] sd qc.1 qc.2 := by
    simp only [evalSW_pair_eq]
  rw [hstep1]; dsimp only
  generalize ha : evalStoreWorldStmt [] sa p1.1 p1.2 = qa
  have hqa : qa.1 5 = 1#64 ∧ qa.1 18 = 63#64 ∧
      qa.1 208 = c0 ∧ qa.1 209 = c1 ∧ qa.1 210 = c2 ∧ qa.1 211 = c3 ∧ qa.1 212 = c4 ∧
      qa.1 216 = c4 ^^^ ((c1 <<< 1) ||| (c1 >>> 63)) ∧ qa.1 217 = c2 <<< 1 := by
    rw [← ha]; simp only [sa, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hp1_5, hp1_18, hc0, hc1, hc2, hc3, hc4, hsh1, hsh63, and_self]
  generalize hb : evalStoreWorldStmt [] sb qa.1 qa.2 = qb
  have hqb : qb.1 5 = 1#64 ∧ qb.1 18 = 63#64 ∧
      qb.1 208 = c0 ∧ qb.1 209 = c1 ∧ qb.1 210 = c2 ∧ qb.1 211 = c3 ∧ qb.1 212 = c4 ∧
      qb.1 216 = c4 ^^^ ((c1 <<< 1) ||| (c1 >>> 63)) ∧
      qb.1 220 = c0 ^^^ ((c2 <<< 1) ||| (c2 >>> 63)) ∧
      qb.1 221 = c3 <<< 1 ∧ qb.1 222 = c3 >>> 63 := by
    rw [← hb]; simp only [sb, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hqa.1, hqa.2.1, hqa.2.2.1, hqa.2.2.2.1, hqa.2.2.2.2.1, hqa.2.2.2.2.2.1, hqa.2.2.2.2.2.2.1,
      hqa.2.2.2.2.2.2.2.1, hqa.2.2.2.2.2.2.2.2, hsh1, hsh63, and_self]
  generalize hc : evalStoreWorldStmt [] sc qb.1 qb.2 = qc
  have hqc : qc.1 5 = 1#64 ∧ qc.1 18 = 63#64 ∧
      qc.1 208 = c0 ∧ qc.1 210 = c2 ∧ qc.1 211 = c3 ∧
      qc.1 216 = c4 ^^^ ((c1 <<< 1) ||| (c1 >>> 63)) ∧
      qc.1 220 = c0 ^^^ ((c2 <<< 1) ||| (c2 >>> 63)) ∧
      qc.1 224 = c1 ^^^ ((c3 <<< 1) ||| (c3 >>> 63)) ∧
      qc.1 227 = (c4 <<< 1) ||| (c4 >>> 63) := by
    rw [← hc]; simp only [sc, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hqb.1, hqb.2.1, hqb.2.2.1, hqb.2.2.2.1, hqb.2.2.2.2.1, hqb.2.2.2.2.2.1, hqb.2.2.2.2.2.2.1,
      hqb.2.2.2.2.2.2.2.1, hqb.2.2.2.2.2.2.2.2.1, hqb.2.2.2.2.2.2.2.2.2.1, hqb.2.2.2.2.2.2.2.2.2.2, hsh1, hsh63, and_self]
  simp only [sd, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hqc.1, hqc.2.1, hqc.2.2.1, hqc.2.2.2.1, hqc.2.2.2.2.1, hqc.2.2.2.2.2.1, hqc.2.2.2.2.2.2.1,
    hqc.2.2.2.2.2.2.2.1, hqc.2.2.2.2.2.2.2.2, hsh1, hsh63, and_self]

private theorem kThetaD_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) :
    let p := evalStoreWorldStmt [] kThetaD e w
    let c := fun x => readU64 w.mem (ctx + BitVec.ofNat 64 (200 + 8 * x))
    let rot1 := fun v : BitVec 64 => (v <<< 1) ||| (v >>> 63)
    KRunInv ctx io op len p.1 ∧
    readU64 p.2.mem (ctx + 240#64) = c 4 ^^^ rot1 (c 1) ∧
    readU64 p.2.mem (ctx + 248#64) = c 0 ^^^ rot1 (c 2) ∧
    readU64 p.2.mem (ctx + 256#64) = c 1 ^^^ rot1 (c 3) ∧
    readU64 p.2.mem (ctx + 264#64) = c 2 ^^^ rot1 (c 4) ∧
    readU64 p.2.mem (ctx + 272#64) = c 3 ^^^ rot1 (c 0) ∧
    MemAgreesOutside p.2.mem w.mem ctx 240 280 := by
  have h5 : e 5 = 1#64 := (hi.1 5 (by decide)).trans (kBaseEnv_s5 _ _ _ _)
  have h18 : e 18 = 63#64 := (hi.1 18 (by decide)).trans (kBaseEnv_s18 _ _ _ _)
  have h42 : e 42 = ctx + 200#64 := (hi.1 42 (by decide)).trans (kBaseEnv_s42 _ _ _ _)
  have h43 : e 43 = ctx + 240#64 := (hi.1 43 (by decide)).trans (kBaseEnv_s43 _ _ _ _)
  rcases hi.2 with ⟨h90, h91, h92, h93, h94⟩
  dsimp only [kThetaD]
  rw [evalSW_pair_eq, evalSW_pair_eq]
  have hw1 : (evalStoreWorldStmt [] kThetaDLoads e w).2 = w := evalSW_preserves_mem kThetaDLoads (by decide) e w
  have hp1_c : (evalStoreWorldStmt [] kThetaDLoads e w).1 208 = readU64 w.mem (ctx + 200#64) ∧
               (evalStoreWorldStmt [] kThetaDLoads e w).1 209 = readU64 w.mem (ctx + 208#64) ∧
               (evalStoreWorldStmt [] kThetaDLoads e w).1 210 = readU64 w.mem (ctx + 216#64) ∧
               (evalStoreWorldStmt [] kThetaDLoads e w).1 211 = readU64 w.mem (ctx + 224#64) ∧
               (evalStoreWorldStmt [] kThetaDLoads e w).1 212 = readU64 w.mem (ctx + 232#64) := by
    simp only [kThetaDLoads, evalStoreWorldStmt, updateSlot, readLoadWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h42, h90, h91, h92, h93, h94,
      bv64_add_ofNat_assoc, and_self]
  have hp1_pres : ∀ s ≤ 113, (evalStoreWorldStmt [] kThetaDLoads e w).1 s = e s :=
    fun s hs => evalSW_preserves_le 113 kThetaDLoads (by decide) s hs e w
  generalize hp1 : evalStoreWorldStmt [] kThetaDLoads e w = p1 at hw1 hp1_c hp1_pres ⊢
  have hp1_5 : p1.1 5 = 1#64 := (hp1_pres 5 (by decide)).trans h5
  have hp1_18 : p1.1 18 = 63#64 := (hp1_pres 18 (by decide)).trans h18
  have hw2 : (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).2 = w :=
    (evalSW_preserves_mem kThetaDCalc (by decide) p1.1 p1.2).trans hw1
  have hp2_pres : ∀ s ≤ 113, (evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2).1 s = e s :=
    fun s hs => (evalSW_preserves_le 113 kThetaDCalc (by decide) s hs p1.1 p1.2).trans (hp1_pres s hs)
  have hp2_d := kThetaDCalc_spec p1 hp1_5 hp1_18 _ _ _ _ _ hp1_c.1 hp1_c.2.1 hp1_c.2.2.1 hp1_c.2.2.2.1 hp1_c.2.2.2.2
  generalize hp2 : evalStoreWorldStmt [] kThetaDCalc p1.1 p1.2 = p2 at hw2 hp2_pres hp2_d ⊢
  have hp2_43 : p2.1 43 = ctx + 240#64 := (hp2_pres 43 (by decide)).trans h43
  have hp2_90 : p2.1 90 = 0#64 := (hp2_pres 90 (by decide)).trans h90
  have hp2_91 : p2.1 91 = 8#64 := (hp2_pres 91 (by decide)).trans h91
  have hp2_92 : p2.1 92 = 16#64 := (hp2_pres 92 (by decide)).trans h92
  have hp2_93 : p2.1 93 = 24#64 := (hp2_pres 93 (by decide)).trans h93
  have hp2_94 : p2.1 94 = 32#64 := (hp2_pres 94 (by decide)).trans h94
  have hi_post' : KRunInv ctx io op len (evalStoreWorldStmt [] kThetaDStores p2.1 p2.2).1 := by
    have h1 : KRunInv ctx io op len p1.1 := by rw [← hp1]; exact kRunInv_preserved kThetaDLoads (by decide) hi
    have h2 : KRunInv ctx io op len p2.1 := by rw [← hp2]; exact kRunInv_preserved kThetaDCalc (by decide) h1
    exact kRunInv_preserved kThetaDStores (by decide) h2
  have hmemEq : (evalStoreWorldStmt [] kThetaDStores p2.1 p2.2).2.mem =
      writeU64 (writeU64 (writeU64 (writeU64 (writeU64 w.mem (ctx + 240#64) (p2.1 216))
        (ctx + 248#64) (p2.1 220)) (ctx + 256#64) (p2.1 224)) (ctx + 264#64) (p2.1 228))
        (ctx + 272#64) (p2.1 232) := by
    simp only [kThetaDStores, evalStoreWorldStmt, writeStoreWidth, hw2, hp2_43,
      hp2_90, hp2_91, hp2_92, hp2_93, hp2_94, bv64_add_ofNat_assoc]
  refine ⟨hi_post', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx 272 240 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_ne _ ctx 264 240 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_ne _ ctx 256 240 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_ne _ ctx 248 240 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_same]; exact hp2_d.1
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx 272 248 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_ne _ ctx 264 248 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_ne _ ctx 256 248 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_same]; exact hp2_d.2.1
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx 272 256 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_ne _ ctx 264 256 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_same]; exact hp2_d.2.2.1
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx 272 264 _ (by decide) (by decide) (Or.inr (by decide)),
      readU64_writeU64_off_same]; exact hp2_d.2.2.2.1
  · rw [hmemEq, readU64_writeU64_off_same]; exact hp2_d.2.2.2.2
  · rw [hmemEq]
    exact memAgreesOutside_trans (writeU64_agreesOutside _ ctx 272 240 280 _ (by decide) (by decide))
      (memAgreesOutside_trans (writeU64_agreesOutside _ ctx 264 240 280 _ (by decide) (by decide))
        (memAgreesOutside_trans (writeU64_agreesOutside _ ctx 256 240 280 _ (by decide) (by decide))
          (memAgreesOutside_trans (writeU64_agreesOutside _ ctx 248 240 280 _ (by decide) (by decide))
            (writeU64_agreesOutside _ ctx 240 240 280 _ (by decide) (by decide)))))

private theorem kThetaXorInner_step {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (y x : Nat) (hy : y < 5) (hx : x < 5)
    (hy5 : e 234 = BitVec.ofNat 64 (40 * y)) (hxSlot : e 188 = BitVec.ofNat 64 x) :
    let p := evalStoreWorldStmt [] kThetaXorInnerBody e w
    KRunInv ctx io op len p.1 ∧
    p.1 234 = BitVec.ofNat 64 (40 * y) ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) =
      readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (240 + 8 * x)) ∧
    MemAgreesOutside p.2.mem w.mem ctx (40 * y + 8 * x) (40 * y + 8 * x + 8) := by
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h7 : e 7 = 3#64 := (hi.1 7 (by decide)).trans (kBaseEnv_s7 _ _ _ _)
  have h18 : e 18 = 63#64 := (hi.1 18 (by decide)).trans (kBaseEnv_s18 _ _ _ _)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
  have h43 : e 43 = ctx + 240#64 := (hi.1 43 (by decide)).trans (kBaseEnv_s43 _ _ _ _)
  have hshl : BitVec.ofNat 64 x <<< ((3#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * x) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have h63 : BitVec.ofNat 64 (8 * x) &&& 63#64 = BitVec.ofNat 64 (8 * x) := by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have h255 : (BitVec.ofNat 64 (40 * y) + BitVec.ofNat 64 (8 * x)) &&& 255#64 =
      BitVec.ofNat 64 (40 * y + 8 * x) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h255v : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
    rw [h255v, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (by omega : 40 * y < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * x < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 40 * y + 8 * x < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 40 * y + 8 * x < 2 ^ 8)]
  refine ⟨kRunInv_preserved kThetaXorInnerBody (by decide) hi,
          by simp only [kThetaXorInnerBody, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hy5],
          ?_, ?_⟩
  · simp only [kThetaXorInnerBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h18, h29, h43, hy5, hxSlot, hshl, h63, h255,
      bv64_add_ofNat_assoc]
    exact readU64_writeU64_off_same w.mem ctx (40 * y + 8 * x) _
  · simp only [kThetaXorInnerBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h18, h29, h43, hy5, hxSlot, hshl, h63, h255]
    exact writeU64_agreesOutside w.mem ctx (40 * y + 8 * x) (40 * y + 8 * x) (40 * y + 8 * x + 8) _
      (Nat.le_refl _) (Nat.le_refl _)

private theorem kThetaXorLoop_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) :
    let p := evalStoreWorldStmt [] kThetaXorLoop e w
    KRunInv ctx io op len p.1 ∧
    (∀ y < 5, ∀ x < 5, readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) =
      readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) ^^^
      readU64 w.mem (ctx + BitVec.ofNat 64 (240 + 8 * x))) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 200 := by
  have hinner : ∀ (y : Nat) (hy : y < 5) (base k : Nat) (e0 : SlotEnv) (w0 : World),
      base + k ≤ 5 → KRunInv ctx io op len e0 →
      e0 234 = BitVec.ofNat 64 (40 * y) → e0 188 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 188 kThetaXorInnerBody) base k e0 w0
      KRunInv ctx io op len p.1 ∧
      (∀ x, base ≤ x → x < base + k →
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) =
          readU64 w0.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) ^^^
          readU64 w0.mem (ctx + BitVec.ofNat 64 (240 + 8 * x))) ∧
      MemAgreesOutside p.2.mem w0.mem ctx (40 * y + 8 * base) (40 * y + 8 * (base + k)) := by
    intro y hy base k
    induction k generalizing base with
    | zero =>
      intro e0 w0 _ hi0 _ _
      exact ⟨hi0, fun _ h1 h2 => by omega, memAgreesOutside_refl _ _ _ _⟩
    | succ k ih =>
      intro e0 w0 hlim hi0 hy5 hxSlot
      dsimp only
      rw [evalSWForIter_step]
      have hstep := kThetaXorInner_step e0 w0 hi0 y base hy (by omega) hy5 hxSlot
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] kThetaXorInnerBody e0 w0 = p1 at hstep ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hi1, hy5_1, hr1, hag1⟩
      have hi1' := kRunInv_update_gt (s := 188) (v := BitVec.ofNat 64 base + 1#64) (by decide) hi1
      have hy5_1' : updateSlot e1 188 (BitVec.ofNat 64 base + 1#64) 234 = BitVec.ofNat 64 (40 * y) := by
        rw [updateSlot_ne (by decide)]; exact hy5_1
      have hx' : updateSlot e1 188 (BitVec.ofNat 64 base + 1#64) 188 = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 188 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' hy5_1' hx' with ⟨hi2, hr2, hag2⟩
      refine ⟨hi2, ?_, ?_⟩
      · intro x hx1 hx2
        by_cases hxb : x = base
        · subst hxb
          rw [readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))]
          exact hr1
        · rw [hr2 x (by omega) (by omega),
              readU64_eq_of_agreesOutside hag1 (by omega) (by omega) (Or.inr (by omega)),
              readU64_eq_of_agreesOutside hag1 (by omega) (by omega) (Or.inr (by omega))]
      · exact memAgreesOutside_trans
          (memAgreesOutside_mono (by omega) (by omega) hag2)
          (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1)
  have hrow : ∀ (y : Nat) (hy : y < 5) (e0 : SlotEnv) (w0 : World),
      KRunInv ctx io op len e0 → e0 233 = BitVec.ofNat 64 y →
      let p := evalStoreWorldStmt [] (.pair (.binOp .mul 234 233 16) (.forLoop 9 188 kThetaXorInnerBody)) e0 w0
      KRunInv ctx io op len p.1 ∧
      (∀ x < 5, readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) =
        readU64 w0.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) ^^^
        readU64 w0.mem (ctx + BitVec.ofNat 64 (240 + 8 * x))) ∧
      MemAgreesOutside p.2.mem w0.mem ctx (40 * y) (40 * (y + 1)) := by
    intro y hy e0 w0 hi0 hySlot
    rw [evalSW_pair_eq]
    let e1 := updateSlot e0 234 (e0 233 * e0 16)
    have h16 : e0 16 = 40#64 := (hi0.1 16 (by decide)).trans rfl
    have he1_234 : e1 234 = BitVec.ofNat 64 (40 * y) := by
      simp only [e1, updateSlot_eq, hySlot, h16]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hcnt : (e1 9).toNat = 5 := by
      rw [show e1 9 = e0 9 from updateSlot_ne (by decide), hi0.1 9 (by decide), kBaseEnv_s9]; rfl
    have hi1 : KRunInv ctx io op len e1 := kRunInv_update_gt (by decide) hi0
    have hmulStep : evalStoreWorldStmt [] (.binOp .mul 234 233 16) e0 w0 = (e1, w0) := rfl
    rw [hmulStep]
    dsimp only
    rw [evalSW_forLoop_eq, hcnt]
    have r := hinner y hy 0 5 (updateSlot e1 188 0#64) w0 (by decide)
      (kRunInv_update_gt (by decide) hi1) (by rw [updateSlot_ne (by decide)]; exact he1_234) updateSlot_eq
    simpa [Nat.mul_add, Nat.add_zero] using r
  have hcnt : (e 9).toNat = 5 := by rw [hi.1 9 (by decide), kBaseEnv_s9]; rfl
  dsimp only [kThetaXorLoop]
  rw [evalSW_forLoop_eq, hcnt]
  have houter : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
      base + k ≤ 5 → KRunInv ctx io op len e0 → e0 233 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 233 (.pair (.binOp .mul 234 233 16) (.forLoop 9 188 kThetaXorInnerBody))) base k e0 w0
      KRunInv ctx io op len p.1 ∧
      (∀ y, base ≤ y → y < base + k → ∀ x < 5,
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) =
          readU64 w0.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) ^^^
          readU64 w0.mem (ctx + BitVec.ofNat 64 (240 + 8 * x))) ∧
      MemAgreesOutside p.2.mem w0.mem ctx (40 * base) (40 * (base + k)) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro e0 w0 _ hi0 _
      exact ⟨hi0, fun _ h1 h2 => by omega, memAgreesOutside_refl _ _ _ _⟩
    | succ k ih =>
      intro e0 w0 hlim hi0 hySlot
      dsimp only
      rw [evalSWForIter_step]
      have hstep := hrow base (by omega) e0 w0 hi0 hySlot
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] (.pair (.binOp .mul 234 233 16) (.forLoop 9 188 kThetaXorInnerBody)) e0 w0 = p1 at hstep ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hi1, hr1, hag1⟩
      have hi1' := kRunInv_update_gt (s := 233) (v := BitVec.ofNat 64 base + 1#64) (by decide) hi1
      have hy' : updateSlot e1 233 (BitVec.ofNat 64 base + 1#64) 233 = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 233 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' hy' with ⟨hi2, hr2, hag2⟩
      refine ⟨hi2, ?_, ?_⟩
      · intro y hy1 hy2 x hx
        by_cases hyb : y = base
        · subst hyb
          rw [readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))]
          exact hr1 x hx
        · rw [hr2 y (by omega) (by omega) x hx,
              readU64_eq_of_agreesOutside hag1 (by omega) (by omega) (Or.inr (by omega)),
              readU64_eq_of_agreesOutside hag1 (by omega) (by omega) (Or.inr (by omega))]
      · exact memAgreesOutside_trans
          (memAgreesOutside_mono (by omega) (by omega) hag2)
          (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1)
  rcases houter 0 5 (updateSlot e 233 0#64) w (by decide) (kRunInv_update_gt (by decide) hi) updateSlot_eq with ⟨hi', hr', hag'⟩
  exact ⟨hi', fun y hy x hx => hr' y (Nat.zero_le _) hy x hx, hag'⟩

private theorem kRhoPiStep_spec {ctx io op len : BitVec 64}
    (curSlot stepSlot : Nat)
    (hcurGt : 113 < curSlot) (hstepGt : 113 < stepSlot)
    (hcurNe : curSlot ≠ 243 ∧ curSlot ≠ 244 ∧ curSlot ≠ 245 ∧ curSlot ≠ 246 ∧ curSlot ≠ 247 ∧
              curSlot ≠ 248 ∧ curSlot ≠ 249 ∧ curSlot ≠ 250 ∧ curSlot ≠ 251 ∧ curSlot ≠ 252)
    (hstepNe : stepSlot ≠ curSlot ∧ stepSlot ≠ 243 ∧ stepSlot ≠ 244 ∧ stepSlot ≠ 245 ∧ stepSlot ≠ 246 ∧
               stepSlot ≠ 247 ∧ stepSlot ≠ 248 ∧ stepSlot ≠ 249 ∧ stepSlot ≠ 250 ∧ stepSlot ≠ 251 ∧ stepSlot ≠ 252)
    (e : SlotEnv) (w : World) (hi : KRunInv ctx io op len e)
    (htab : KTablesPopulated w.mem ctx)
    (step : Nat) (hstep : step < 24) (hstepEq : e stepSlot = BitVec.ofNat 64 step) :
    let p := evalStoreWorldStmt [] (kRhoPiStepBody curSlot stepSlot) e w
    let dst := kPiOff step
    let rot := kRhoRot step
    let cur := e curSlot
    KRunInv ctx io op len p.1 ∧
    p.1 curSlot = readU64 w.mem (ctx + BitVec.ofNat 64 dst) ∧
    p.2.mem = writeU64 w.mem (ctx + BitVec.ofNat 64 dst) ((cur <<< rot) ||| (cur >>> (64 - rot))) := by
  have hgtStep : swWritesAllGt 113 (kRhoPiStepBody curSlot stepSlot) = true := by
    simp [kRhoPiStepBody, swWritesAllGt, hcurGt]
  have hi_post := kRunInv_preserved (kRhoPiStepBody curSlot stepSlot) hgtStep (w := w) hi
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h7 : e 7 = 3#64 := (hi.1 7 (by decide)).trans (kBaseEnv_s7 _ _ _ _)
  have h19 : e 19 = 64#64 := (hi.1 19 (by decide)).trans (kBaseEnv_s19 _ _ _ _)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
  have h45 : e 45 = ctx + 480#64 := (hi.1 45 (by decide)).trans (kBaseEnv_s45 _ _ _ _)
  have h46 : e 46 = ctx + 672#64 := (hi.1 46 (by decide)).trans (kBaseEnv_s46 _ _ _ _)
  have hso : (BitVec.ofNat 64 step <<< ((3#64 : BitVec 64).toNat % 64)) &&& 255#64 = BitVec.ofNat 64 (8 * step) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have h255v : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
    have h3v : 3 % 2 ^ 64 % 64 = 3 := rfl
    rw [h255v, h3v, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hpi : readU64 w.mem ((ctx + 480#64) + BitVec.ofNat 64 (8 * step)) = BitVec.ofNat 64 (kPiOff step) := by
    rw [bv64_add_ofNat_assoc]; exact htab.2.1 step hstep
  have hrot : readU64 w.mem ((ctx + 672#64) + BitVec.ofNat 64 (8 * step)) = BitVec.ofNat 64 (kRhoRot step) := by
    rw [bv64_add_ofNat_assoc]; exact htab.2.2 step hstep
  have hdstLt : kPiOff step ≤ 192 := by
    match step with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
    | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
    | _ + 24 => omega
  have hrotBnd : 1 ≤ kRhoRot step ∧ kRhoRot step ≤ 62 := by
    match step with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
    | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
    | _ + 24 => omega
  have hdstMask : BitVec.ofNat 64 (kPiOff step) &&& 255#64 = BitVec.ofNat 64 (kPiOff step) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h255v : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
    rw [h255v, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrsub : 64#64 - BitVec.ofNat 64 (kRhoRot step) = BitVec.ofNat 64 (64 - kRhoRot step) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kRhoRot step < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 64 - kRhoRot step < 2 ^ 64)]
    omega
  have hrotMod : (BitVec.ofNat 64 (kRhoRot step)).toNat % 64 = kRhoRot step := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kRhoRot step < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hrsubMod : (BitVec.ofNat 64 (64 - kRhoRot step)).toNat % 64 = 64 - kRhoRot step := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - kRhoRot step < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hc0 : curSlot ≠ 0 := by omega
  have hc7 : curSlot ≠ 7 := by omega
  have hc19 : curSlot ≠ 19 := by omega
  have hc29 : curSlot ≠ 29 := by omega
  have hc45 : curSlot ≠ 45 := by omega
  have hc46 : curSlot ≠ 46 := by omega
  rcases hcurNe with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  refine ⟨hi_post, ?_, ?_⟩
  · simp only [kRhoPiStepBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      beq_iff_eq, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hc0, hc7, hc19, hc29, hc45, hc46,
      h0, h7, h19, h29, h45, h46, hstepEq, hso, hpi, hdstMask]
  · simp only [kRhoPiStepBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      beq_iff_eq, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hc0, hc7, hc19, hc29, hc45, hc46,
      h0, h7, h19, h29, h45, h46, hstepEq, hso, hpi, hrot, hdstMask, hrsub, hrotMod, hrsubMod]

private def applyWrites (m : Mem) (ctx : BitVec 64) : List (Nat × BitVec 64) → Mem
  | [] => m
  | (off, v) :: rest => applyWrites (writeU64 m (ctx + BitVec.ofNat 64 off) v) ctx rest

private theorem applyWrites_append (m : Mem) (ctx : BitVec 64) (l1 l2 : List (Nat × BitVec 64)) :
    applyWrites m ctx (l1 ++ l2) = applyWrites (applyWrites m ctx l1) ctx l2 := by
  induction l1 generalizing m with
  | nil => rfl
  | cons hd tl ih => exact ih _

private theorem applyWrites_agreesOutside (m : Mem) (ctx : BitVec 64) (ws : List (Nat × BitVec 64))
    (hws : ws.all (fun p => decide (p.1 ≤ 192)) = true) :
    MemAgreesOutside (applyWrites m ctx ws) m ctx 0 200 := by
  induction ws generalizing m with
  | nil => exact memAgreesOutside_refl _ _ _ _
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hws
    exact memAgreesOutside_trans (ih _ hws.2)
      (writeU64_agreesOutside m ctx hd.1 0 200 hd.2 (Nat.zero_le _) (by omega))

private theorem readU64_applyWrites_none (m : Mem) (ctx : BitVec 64) (ws : List (Nat × BitVec 64)) (off : Nat)
    (hoff : off ≤ 192 ∧ off % 8 = 0)
    (hws : ws.all (fun p => decide (p.1 ≤ 192 ∧ p.1 % 8 = 0 ∧ p.1 ≠ off)) = true) :
    readU64 (applyWrites m ctx ws) (ctx + BitVec.ofNat 64 off) = readU64 m (ctx + BitVec.ofNat 64 off) := by
  induction ws generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hws
    dsimp only [applyWrites]
    rw [ih _ hws.2]
    exact readU64_writeU64_off_ne m ctx hd.1 off hd.2 (by omega) (by omega) (by omega)

private theorem readU64_applyWrites_last (m : Mem) (ctx : BitVec 64) (off : Nat) (v : BitVec 64)
    (ws : List (Nat × BitVec 64)) (hoff : off ≤ 192 ∧ off % 8 = 0)
    (hws : ws.all (fun p => decide (p.1 ≤ 192 ∧ p.1 % 8 = 0 ∧ p.1 ≠ off)) = true) :
    readU64 (applyWrites (writeU64 m (ctx + BitVec.ofNat 64 off) v) ctx ws) (ctx + BitVec.ofNat 64 off) = v := by
  rw [readU64_applyWrites_none _ ctx ws off hoff hws, readU64_writeU64_off_same]

private def kRhoPiSrcLane : Nat → Nat
  | 0 => 1
  | s + 1 => kPiOff s / 8

private def kRhoPiWriteEntry (t : Nat → BitVec 64) (s : Nat) : Nat × BitVec 64 :=
  let v := t (kRhoPiSrcLane s)
  let r := kRhoRot s
  (kPiOff s, (v <<< r) ||| (v >>> (64 - r)))

private def kRhoPiPrefix (t : Nat → BitVec 64) : Nat → List (Nat × BitVec 64)
  | 0 => []
  | n + 1 => kRhoPiPrefix t n ++ [kRhoPiWriteEntry t n]

private def kPiOffPrefix (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | k + 1 => kPiOffPrefix k ++ [kPiOff k]

private theorem kRhoPiPrefix_map_fst (t : Nat → BitVec 64) (n : Nat) :
    (kRhoPiPrefix t n).map Prod.fst = kPiOffPrefix n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [kRhoPiPrefix, kPiOffPrefix, kRhoPiWriteEntry, ih]

private theorem list_all_fst_iff {α : Type} (p : Nat → Bool) (ws : List (Nat × α)) :
    ws.all (fun x => p x.1) = (ws.map Prod.fst).all p := by
  induction ws with
  | nil => rfl
  | cons hd tl ih => simp [ih]

private theorem kPiOffPrefix_le192 :
    ∀ n ≤ 24, (kPiOffPrefix n).all (fun o => decide (o ≤ 192)) = true := by
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => decide
  | _ + 25 => omega

private theorem kPiOff_fresh_in_prefix :
    ∀ s < 24, kPiOff s ≤ 192 ∧ kPiOff s % 8 = 0 ∧
      (kPiOffPrefix s).all (fun o => decide (o ≤ 192 ∧ o % 8 = 0 ∧ o ≠ kPiOff s)) = true := by
  intro s hs
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | _ + 24 => omega

private theorem readU64_applyWrites_kRhoPi_eq (m0 : Mem) (ctx : BitVec 64) (t : Nat → BitVec 64)
    (idx : Nat) (hidx : idx < 24) :
    let ws := kRhoPiPrefix t 24
    let off := kPiOff idx
    let v := (kRhoPiWriteEntry t idx).2
    (∀ j, idx < j → j < 24 → kPiOff j ≠ off) →
    readU64 (applyWrites m0 ctx ws) (ctx + BitVec.ofNat 64 off) = v := by
  dsimp only
  intro hfresh
  have hsplit : kRhoPiPrefix t 24 =
      kRhoPiPrefix t idx ++ [kRhoPiWriteEntry t idx] ++
      (List.range (23 - idx)).map (fun d => kRhoPiWriteEntry t (idx + 1 + d)) := by
    have haux : ∀ k, idx + 1 + k ≤ 24 →
        kRhoPiPrefix t (idx + 1 + k) =
          kRhoPiPrefix t idx ++ [kRhoPiWriteEntry t idx] ++
          (List.range k).map (fun d => kRhoPiWriteEntry t (idx + 1 + d)) := by
      intro k hk
      induction k with
      | zero => simp [kRhoPiPrefix]
      | succ k ih =>
        rw [show idx + 1 + (k + 1) = (idx + 1 + k) + 1 by omega]
        simp only [kRhoPiPrefix, ih (by omega), List.range_succ, List.map_append, List.map_singleton,
          List.append_assoc]
    have := haux (23 - idx) (by omega)
    rwa [show idx + 1 + (23 - idx) = 24 by omega] at this
  rw [hsplit, applyWrites_append, applyWrites_append]
  simp only [applyWrites, kRhoPiWriteEntry]
  have hoff : kPiOff idx ≤ 192 ∧ kPiOff idx % 8 = 0 :=
    ⟨(kPiOff_fresh_in_prefix idx hidx).1, (kPiOff_fresh_in_prefix idx hidx).2.1⟩
  apply readU64_applyWrites_last _ ctx (kPiOff idx) _ _ hoff
  rw [List.all_eq_true]
  intro p hp
  rw [List.mem_map] at hp
  rcases hp with ⟨d, hd, rfl⟩
  rw [List.mem_range] at hd
  have hlt : idx + 1 + d < 24 := by omega
  have hinfo := kPiOff_fresh_in_prefix (idx + 1 + d) hlt
  simp only [kRhoPiWriteEntry, decide_eq_true_eq]
  exact ⟨hinfo.1, hinfo.2.1, hfresh (idx + 1 + d) (by omega) hlt⟩

private theorem kPiOff_distinct_all :
    ∀ idx < 24, ∀ j, idx < j → j < 24 → kPiOff j ≠ kPiOff idx := by
  intro idx hidx j hlt hj
  have : ∀ a < 24, ∀ b < 24, a < b → kPiOff b ≠ kPiOff a := by decide
  exact this idx hidx j hj hlt

private theorem kRhoPiBlock_spec {ctx io op len : BitVec 64}
    (curSlot stepSlot : Nat)
    (hcurGt : 113 < curSlot) (hstepGt : 113 < stepSlot)
    (hcurNe : curSlot ≠ 243 ∧ curSlot ≠ 244 ∧ curSlot ≠ 245 ∧ curSlot ≠ 246 ∧ curSlot ≠ 247 ∧
              curSlot ≠ 248 ∧ curSlot ≠ 249 ∧ curSlot ≠ 250 ∧ curSlot ≠ 251 ∧ curSlot ≠ 252)
    (hstepNe : stepSlot ≠ curSlot ∧ stepSlot ≠ 243 ∧ stepSlot ≠ 244 ∧ stepSlot ≠ 245 ∧ stepSlot ≠ 246 ∧
               stepSlot ≠ 247 ∧ stepSlot ≠ 248 ∧ stepSlot ≠ 249 ∧ stepSlot ≠ 250 ∧ stepSlot ≠ 251 ∧ stepSlot ≠ 252)
    (e : SlotEnv) (w : World) (hi : KRunInv ctx io op len e)
    (htab : KTablesPopulated w.mem ctx) :
    let p := evalStoreWorldStmt [] (kRhoPiBlock curSlot stepSlot) e w
    let t := fun i => readU64 w.mem (ctx + BitVec.ofNat 64 (8 * i))
    let rot := fun (v : BitVec 64) (r : Nat) => (v <<< r) ||| (v >>> (64 - r))
    KRunInv ctx io op len p.1 ∧
    readU64 p.2.mem (ctx + 0#64)   = t 0 ∧
    readU64 p.2.mem (ctx + 8#64)   = rot (t 6)  44 ∧
    readU64 p.2.mem (ctx + 16#64)  = rot (t 12) 43 ∧
    readU64 p.2.mem (ctx + 24#64)  = rot (t 18) 21 ∧
    readU64 p.2.mem (ctx + 32#64)  = rot (t 24) 14 ∧
    readU64 p.2.mem (ctx + 40#64)  = rot (t 3)  28 ∧
    readU64 p.2.mem (ctx + 48#64)  = rot (t 9)  20 ∧
    readU64 p.2.mem (ctx + 56#64)  = rot (t 10) 3  ∧
    readU64 p.2.mem (ctx + 64#64)  = rot (t 16) 45 ∧
    readU64 p.2.mem (ctx + 72#64)  = rot (t 22) 61 ∧
    readU64 p.2.mem (ctx + 80#64)  = rot (t 1)  1  ∧
    readU64 p.2.mem (ctx + 88#64)  = rot (t 7)  6  ∧
    readU64 p.2.mem (ctx + 96#64)  = rot (t 13) 25 ∧
    readU64 p.2.mem (ctx + 104#64) = rot (t 19) 8  ∧
    readU64 p.2.mem (ctx + 112#64) = rot (t 20) 18 ∧
    readU64 p.2.mem (ctx + 120#64) = rot (t 4)  27 ∧
    readU64 p.2.mem (ctx + 128#64) = rot (t 5)  36 ∧
    readU64 p.2.mem (ctx + 136#64) = rot (t 11) 10 ∧
    readU64 p.2.mem (ctx + 144#64) = rot (t 17) 15 ∧
    readU64 p.2.mem (ctx + 152#64) = rot (t 23) 56 ∧
    readU64 p.2.mem (ctx + 160#64) = rot (t 2)  62 ∧
    readU64 p.2.mem (ctx + 168#64) = rot (t 8)  55 ∧
    readU64 p.2.mem (ctx + 176#64) = rot (t 14) 39 ∧
    readU64 p.2.mem (ctx + 184#64) = rot (t 15) 41 ∧
    readU64 p.2.mem (ctx + 192#64) = rot (t 21) 2  ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 200 := by
  let t := fun i => readU64 w.mem (ctx + BitVec.ofNat 64 (8 * i))
  have hloop : ∀ (base k : Nat) (ea : SlotEnv) (wa : World),
      base + k = 24 →
      KRunInv ctx io op len ea →
      wa.mem = applyWrites w.mem ctx (kRhoPiPrefix t base) →
      ea stepSlot = BitVec.ofNat 64 base →
      ea curSlot = t (kRhoPiSrcLane base) →
      let res := evalSWForIter (swForStep stepSlot (kRhoPiStepBody curSlot stepSlot)) base k ea wa
      KRunInv ctx io op len res.1 ∧
      res.2.mem = applyWrites w.mem ctx (kRhoPiPrefix t 24) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro ea wa hsum hia hma _ _
      have hb24 : base = 24 := by omega
      subst hb24
      exact ⟨hia, hma⟩
    | succ k ih =>
      intro ea wa hsum hia hma hse hce
      dsimp only
      rw [evalSWForIter_step]
      have hbaseLt : base < 24 := by omega
      have hagPref : MemAgreesOutside wa.mem w.mem ctx 0 200 := by
        rw [hma]
        apply applyWrites_agreesOutside
        rw [list_all_fst_iff (fun o => decide (o ≤ 192)), kRhoPiPrefix_map_fst]
        exact kPiOffPrefix_le192 base (by omega)
      have htabA : KTablesPopulated wa.mem ctx :=
        kTablesPopulated_of_agreesOutside (memAgreesOutside_mono (Nat.le_refl _) (by decide) hagPref) htab
      have hstep := kRhoPiStep_spec curSlot stepSlot hcurGt hstepGt hcurNe hstepNe ea wa hia htabA base hbaseLt hse
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] (kRhoPiStepBody curSlot stepSlot) ea wa = p1 at hstep ⊢
      rcases p1 with ⟨eb, wb⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hib, hcb, hmb⟩
      have hia' := kRunInv_update_gt (s := stepSlot) (v := BitVec.ofNat 64 base + 1#64) hstepGt hib
      have hse' : updateSlot eb stepSlot
          (BitVec.ofNat 64 base + 1#64) stepSlot = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hfresh := kPiOff_fresh_in_prefix base hbaseLt
      have hce' : updateSlot eb stepSlot
          (BitVec.ofNat 64 base + 1#64) curSlot = t (kRhoPiSrcLane (base + 1)) := by
        rw [updateSlot_ne (Ne.symm hstepNe.1), hcb, hma]
        rw [readU64_applyWrites_none w.mem ctx (kRhoPiPrefix t base) (kPiOff base) ⟨hfresh.1, hfresh.2.1⟩
          (by rw [list_all_fst_iff (fun o => decide (o ≤ 192 ∧ o % 8 = 0 ∧ o ≠ kPiOff base)), kRhoPiPrefix_map_fst]; exact hfresh.2.2)]
        have hdiv8 : 8 * (kPiOff base / 8) = kPiOff base := by omega
        simp only [t, kRhoPiSrcLane, hdiv8]
      have hma' : wb.mem =
          applyWrites w.mem ctx (kRhoPiPrefix t (base + 1)) := by
        rw [hmb, hma, hce]
        simp only [kRhoPiPrefix, applyWrites_append, applyWrites, kRhoPiWriteEntry]
      exact ih (base + 1) (updateSlot eb stepSlot (BitVec.ofNat 64 base + 1#64)) wb (by omega) hia' hma' hse' hce'
  unfold kRhoPiBlock
  rw [evalSW_pair_eq]
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h91 : e 91 = 8#64 := hi.2.2.1
  let e_init := updateSlot e curSlot (t 1)
  have he_init : evalStoreWorldStmt [] (.load .ram .u64 curSlot 0 91) e w = (e_init, w) := by
    simp only [evalStoreWorldStmt, readLoadWidth, h0, h91, e_init, t]
  rw [he_init]
  dsimp only
  have hcnt : (e_init 13).toNat = 24 := by
    rw [show e_init 13 = e 13 from updateSlot_ne (by omega), hi.1 13 (by decide), kBaseEnv_s13]; rfl
  rw [evalSW_forLoop_eq, hcnt]
  rcases hloop 0 24 (updateSlot e_init stepSlot 0#64) w rfl
    (kRunInv_update_gt hstepGt (kRunInv_update_gt hcurGt hi)) rfl updateSlot_eq
    (by rw [updateSlot_ne (Ne.symm hstepNe.1)]; exact updateSlot_eq) with ⟨hiFin, hmemFin⟩
  rw [hmemFin]
  have hlane : ∀ idx < 24,
      readU64 (applyWrites w.mem ctx (kRhoPiPrefix t 24)) (ctx + BitVec.ofNat 64 (kPiOff idx)) =
        (kRhoPiWriteEntry t idx).2 := fun idx hidx =>
    readU64_applyWrites_kRhoPi_eq w.mem ctx t idx hidx (kPiOff_distinct_all idx hidx)
  have h0eq : readU64 (applyWrites w.mem ctx (kRhoPiPrefix t 24)) (ctx + 0#64) = t 0 := by
    exact readU64_applyWrites_none w.mem ctx (kRhoPiPrefix t 24) 0 (by decide)
      (by rw [list_all_fst_iff (fun o => decide (o ≤ 192 ∧ o % 8 = 0 ∧ o ≠ 0)), kRhoPiPrefix_map_fst]; decide)
  have hagFin : MemAgreesOutside (applyWrites w.mem ctx (kRhoPiPrefix t 24)) w.mem ctx 0 200 := by
    apply applyWrites_agreesOutside
    rw [list_all_fst_iff (fun o => decide (o ≤ 192)), kRhoPiPrefix_map_fst]
    exact kPiOffPrefix_le192 24 (Nat.le_refl _)
  exact ⟨hiFin, h0eq,
    hlane 23 (by decide), hlane 17 (by decide), hlane 5  (by decide), hlane 11 (by decide),
    hlane 6  (by decide), hlane 22 (by decide), hlane 1  (by decide), hlane 8  (by decide),
    hlane 21 (by decide), hlane 0  (by decide), hlane 2  (by decide), hlane 16 (by decide),
    hlane 15 (by decide), hlane 19 (by decide), hlane 12 (by decide), hlane 7  (by decide),
    hlane 3  (by decide), hlane 4  (by decide), hlane 14 (by decide), hlane 18 (by decide),
    hlane 9  (by decide), hlane 20 (by decide), hlane 13 (by decide), hlane 10 (by decide),
    hagFin⟩

private theorem kChiCalc_spec (p2 : SlotEnv × World) (hp2_38 : p2.1 38 = 0xffffffffffffffff#64) :
    (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 274 = p2.1 263 ^^^ ((p2.1 264 ^^^ 0xffffffffffffffff#64) &&& p2.1 265) ∧
    (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 276 = p2.1 264 ^^^ ((p2.1 265 ^^^ 0xffffffffffffffff#64) &&& p2.1 266) ∧
    (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 278 = p2.1 265 ^^^ ((p2.1 266 ^^^ 0xffffffffffffffff#64) &&& p2.1 267) ∧
    (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 280 = p2.1 266 ^^^ ((p2.1 267 ^^^ 0xffffffffffffffff#64) &&& p2.1 263) ∧
    (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 282 = p2.1 267 ^^^ ((p2.1 263 ^^^ 0xffffffffffffffff#64) &&& p2.1 264) := by
  let sa : StoreWorldStmt :=
    .pair (.binOp .bxor 268 263 38) (.pair (.binOp .bxor 269 264 38) (.binOp .bxor 270 265 38))
  let sb : StoreWorldStmt :=
    .pair (.pair (.binOp .bxor 271 266 38) (.binOp .bxor 272 267 38))
          (.pair (.binOp .band 273 269 265) (.binOp .bxor 274 263 273))
  let sc : StoreWorldStmt :=
    .pair (.pair (.binOp .band 275 270 266) (.binOp .bxor 276 264 275))
          (.pair (.binOp .band 277 271 267) (.binOp .bxor 278 265 277))
  let sd : StoreWorldStmt :=
    .pair (.pair (.binOp .band 279 272 263) (.binOp .bxor 280 266 279))
          (.pair (.binOp .band 281 268 264) (.binOp .bxor 282 267 281))
  have hsp : evalStoreWorldStmt [] kChiCalc p2.1 p2.2 =
      let qa := evalStoreWorldStmt [] sa p2.1 p2.2
      let qb := evalStoreWorldStmt [] sb qa.1 qa.2
      let qc := evalStoreWorldStmt [] sc qb.1 qb.2
      evalStoreWorldStmt [] sd qc.1 qc.2 := by
    have h1 : kChiCalc = .pair (.pair sa sb) (.pair sc sd) := rfl
    rw [h1]; simp only [evalSW_pair_eq]
  rw [hsp]; dsimp only
  generalize ha : evalStoreWorldStmt [] sa p2.1 p2.2 = qa
  have hqa : qa.1 38 = 0xffffffffffffffff#64 ∧
      qa.1 263 = p2.1 263 ∧ qa.1 264 = p2.1 264 ∧ qa.1 265 = p2.1 265 ∧ qa.1 266 = p2.1 266 ∧ qa.1 267 = p2.1 267 ∧
      qa.1 268 = p2.1 263 ^^^ 0xffffffffffffffff#64 ∧ qa.1 269 = p2.1 264 ^^^ 0xffffffffffffffff#64 ∧
      qa.1 270 = p2.1 265 ^^^ 0xffffffffffffffff#64 := by
    rw [← ha]; simp only [sa, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hp2_38, and_self]
  generalize hb : evalStoreWorldStmt [] sb qa.1 qa.2 = qb
  have hqb : qb.1 263 = p2.1 263 ∧ qb.1 264 = p2.1 264 ∧ qb.1 265 = p2.1 265 ∧ qb.1 266 = p2.1 266 ∧ qb.1 267 = p2.1 267 ∧
      qb.1 268 = p2.1 263 ^^^ 0xffffffffffffffff#64 ∧ qb.1 270 = p2.1 265 ^^^ 0xffffffffffffffff#64 ∧
      qb.1 271 = p2.1 266 ^^^ 0xffffffffffffffff#64 ∧ qb.1 272 = p2.1 267 ^^^ 0xffffffffffffffff#64 ∧
      qb.1 274 = p2.1 263 ^^^ ((p2.1 264 ^^^ 0xffffffffffffffff#64) &&& p2.1 265) := by
    rw [← hb]; simp only [sb, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hqa.1, hqa.2.1, hqa.2.2.1, hqa.2.2.2.1, hqa.2.2.2.2.1, hqa.2.2.2.2.2.1, hqa.2.2.2.2.2.2.1,
      hqa.2.2.2.2.2.2.2.1, hqa.2.2.2.2.2.2.2.2, and_self]
  generalize hc : evalStoreWorldStmt [] sc qb.1 qb.2 = qc
  have hqc : qc.1 263 = p2.1 263 ∧ qc.1 264 = p2.1 264 ∧ qc.1 266 = p2.1 266 ∧ qc.1 267 = p2.1 267 ∧
      qc.1 268 = p2.1 263 ^^^ 0xffffffffffffffff#64 ∧ qc.1 272 = p2.1 267 ^^^ 0xffffffffffffffff#64 ∧
      qc.1 274 = p2.1 263 ^^^ ((p2.1 264 ^^^ 0xffffffffffffffff#64) &&& p2.1 265) ∧
      qc.1 276 = p2.1 264 ^^^ ((p2.1 265 ^^^ 0xffffffffffffffff#64) &&& p2.1 266) ∧
      qc.1 278 = p2.1 265 ^^^ ((p2.1 266 ^^^ 0xffffffffffffffff#64) &&& p2.1 267) := by
    rw [← hc]; simp only [sc, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hqb.1, hqb.2.1, hqb.2.2.1, hqb.2.2.2.1, hqb.2.2.2.2.1, hqb.2.2.2.2.2.1, hqb.2.2.2.2.2.2.1,
      hqb.2.2.2.2.2.2.2.1, hqb.2.2.2.2.2.2.2.2.1, hqb.2.2.2.2.2.2.2.2.2, and_self]
  simp only [sd, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    hqc.1, hqc.2.1, hqc.2.2.1, hqc.2.2.2.1, hqc.2.2.2.2.1, hqc.2.2.2.2.2.1, hqc.2.2.2.2.2.2.1,
    hqc.2.2.2.2.2.2.2.1, hqc.2.2.2.2.2.2.2.2, and_self]

private theorem kChiRow_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (y : Nat) (hy : y < 5) (hySlot : e 233 = BitVec.ofNat 64 y) :
    let p := evalStoreWorldStmt [] (.pair (.pair kChiIdx kChiLoads) (.pair kChiCalc kChiStores)) e w
    let b := fun x => readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x))
    let chi := fun v0 v1 v2 : BitVec 64 => v0 ^^^ ((v1 ^^^ 0xffffffffffffffff#64) &&& v2)
    KRunInv ctx io op len p.1 ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y))      = chi (b 0) (b 1) (b 2) ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8))  = chi (b 1) (b 2) (b 3) ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 16)) = chi (b 2) (b 3) (b 4) ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 24)) = chi (b 3) (b 4) (b 0) ∧
    readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 32)) = chi (b 4) (b 0) (b 1) ∧
    MemAgreesOutside p.2.mem w.mem ctx (40 * y) (40 * (y + 1)) := by
  have hi_post := kRunInv_preserved (.pair (.pair kChiIdx kChiLoads) (.pair kChiCalc kChiStores)) (by decide) (w := w) hi
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h16 : e 16 = 40#64 := (hi.1 16 (by decide)).trans rfl
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
  have h38 : e 38 = 0xffffffffffffffff#64 := (hi.1 38 (by decide)).trans rfl
  rcases hi.2 with ⟨_, h91, h92, h93, h94⟩
  have hmul : BitVec.ofNat 64 y * 40#64 = BitVec.ofNat 64 (40 * y) := by
    match y with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hm0 : BitVec.ofNat 64 (40 * y) &&& 255#64 = BitVec.ofNat 64 (40 * y) := by
    match y with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hm1 : (BitVec.ofNat 64 (40 * y) + 8#64) &&& 255#64 = BitVec.ofNat 64 (40 * y + 8) := by
    match y with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hm2 : (BitVec.ofNat 64 (40 * y) + 16#64) &&& 255#64 = BitVec.ofNat 64 (40 * y + 16) := by
    match y with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hm3 : (BitVec.ofNat 64 (40 * y) + 24#64) &&& 255#64 = BitVec.ofNat 64 (40 * y + 24) := by
    match y with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hm4 : (BitVec.ofNat 64 (40 * y) + 32#64) &&& 255#64 = BitVec.ofNat 64 (40 * y + 32) := by
    match y with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  dsimp only
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  have hw1 : (evalStoreWorldStmt [] kChiIdx e w).2 = w := evalSW_preserves_mem kChiIdx (by decide) e w
  have hp1_idx : (evalStoreWorldStmt [] kChiIdx e w).1 254 = BitVec.ofNat 64 (40 * y) ∧
                 (evalStoreWorldStmt [] kChiIdx e w).1 256 = BitVec.ofNat 64 (40 * y + 8) ∧
                 (evalStoreWorldStmt [] kChiIdx e w).1 258 = BitVec.ofNat 64 (40 * y + 16) ∧
                 (evalStoreWorldStmt [] kChiIdx e w).1 260 = BitVec.ofNat 64 (40 * y + 24) ∧
                 (evalStoreWorldStmt [] kChiIdx e w).1 262 = BitVec.ofNat 64 (40 * y + 32) := by
    let sa : StoreWorldStmt :=
      .pair (.pair (.binOp .mul 253 233 16) (.binOp .band 254 253 29))
            (.pair (.binOp .add 255 253 91) (.pair (.binOp .band 256 255 29) (.binOp .add 257 253 92)))
    let sb : StoreWorldStmt :=
      .pair (.pair (.binOp .band 258 257 29) (.binOp .add 259 253 93))
            (.pair (.binOp .band 260 259 29) (.pair (.binOp .add 261 253 94) (.binOp .band 262 261 29)))
    have hsp : evalStoreWorldStmt [] kChiIdx e w =
        let qa := evalStoreWorldStmt [] sa e w
        evalStoreWorldStmt [] sb qa.1 qa.2 := by
      have h1 : kChiIdx = .pair sa sb := rfl
      rw [h1, evalSW_pair_eq]
    rw [hsp]; dsimp only
    generalize ha : evalStoreWorldStmt [] sa e w = qa
    have hqa : qa.1 29 = 255#64 ∧ qa.1 93 = 24#64 ∧ qa.1 94 = 32#64 ∧
        qa.1 253 = BitVec.ofNat 64 (40 * y) ∧ qa.1 254 = BitVec.ofNat 64 (40 * y) ∧
        qa.1 256 = BitVec.ofNat 64 (40 * y + 8) ∧ qa.1 257 = BitVec.ofNat 64 (40 * y) + 16#64 := by
      rw [← ha]; simp only [sa, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        hySlot, h16, h29, h91, h92, h93, h94, hmul, hm0, hm1, eq_self_iff_true, and_self]
    simp only [sb, evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      hqa.1, hqa.2.1, hqa.2.2.1, hqa.2.2.2.1, hqa.2.2.2.2.1, hqa.2.2.2.2.2.1, hqa.2.2.2.2.2.2, hm2, hm3, hm4,
      eq_self_iff_true, and_self]
  have hp1_0 : (evalStoreWorldStmt [] kChiIdx e w).1 0 = ctx :=
    (evalSW_preserves_le 113 kChiIdx (by decide) 0 (by decide) e w).trans h0
  have hp1_38 : (evalStoreWorldStmt [] kChiIdx e w).1 38 = 0xffffffffffffffff#64 :=
    (evalSW_preserves_le 113 kChiIdx (by decide) 38 (by decide) e w).trans h38
  have hi1 : KRunInv ctx io op len (evalStoreWorldStmt [] kChiIdx e w).1 :=
    kRunInv_preserved kChiIdx (by decide) hi
  generalize hp1 : evalStoreWorldStmt [] kChiIdx e w = p1 at hw1 hp1_idx hp1_0 hp1_38 hi1 ⊢
  have hw2 : (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).2 = w :=
    (evalSW_preserves_mem kChiLoads (by decide) p1.1 p1.2).trans hw1
  have hp2_v : (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 263 = readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y)) ∧
               (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 264 = readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 8)) ∧
               (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 265 = readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 16)) ∧
               (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 266 = readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 24)) ∧
               (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 267 = readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 32)) := by
    simp only [kChiLoads, evalStoreWorldStmt, updateSlot, readLoadWidth, hw1,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp1_0,
      hp1_idx.1, hp1_idx.2.1, hp1_idx.2.2.1, hp1_idx.2.2.2.1, hp1_idx.2.2.2.2, eq_self_iff_true, and_self]
  have hp2_pres : ∀ s ≤ 262, (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 s = p1.1 s :=
    fun s hs => evalSW_preserves_le 262 kChiLoads (by decide) s hs p1.1 p1.2
  have hi2 : KRunInv ctx io op len (evalStoreWorldStmt [] kChiLoads p1.1 p1.2).1 :=
    kRunInv_preserved kChiLoads (by decide) hi1
  generalize hp2 : evalStoreWorldStmt [] kChiLoads p1.1 p1.2 = p2 at hw2 hp2_v hp2_pres hi2 ⊢
  have hp2_38 : p2.1 38 = 0xffffffffffffffff#64 := (hp2_pres 38 (by decide)).trans hp1_38
  have hw3 : (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).2 = w :=
    (evalSW_preserves_mem kChiCalc (by decide) p2.1 p2.2).trans hw2
  have hp3_pres : ∀ s ≤ 262, (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 s = p1.1 s :=
    fun s hs => (evalSW_preserves_le 262 kChiCalc (by decide) s hs p2.1 p2.2).trans (hp2_pres s hs)
  have hi3 : KRunInv ctx io op len (evalStoreWorldStmt [] kChiCalc p2.1 p2.2).1 :=
    kRunInv_preserved kChiCalc (by decide) hi2
  have hp3_w := kChiCalc_spec p2 hp2_38
  generalize hp3 : evalStoreWorldStmt [] kChiCalc p2.1 p2.2 = p3 at hw3 hp3_pres hi3 hp3_w ⊢
  have hi_post' : KRunInv ctx io op len (evalStoreWorldStmt [] kChiStores p3.1 p3.2).1 :=
    kRunInv_preserved kChiStores (by decide) hi3
  have hmemEq : (evalStoreWorldStmt [] kChiStores p3.1 p3.2).2.mem =
      writeU64 (writeU64 (writeU64 (writeU64 (writeU64 w.mem (ctx + BitVec.ofNat 64 (40 * y)) (p3.1 274))
        (ctx + BitVec.ofNat 64 (40 * y + 8)) (p3.1 276))
        (ctx + BitVec.ofNat 64 (40 * y + 16)) (p3.1 278))
        (ctx + BitVec.ofNat 64 (40 * y + 24)) (p3.1 280))
        (ctx + BitVec.ofNat 64 (40 * y + 32)) (p3.1 282) := by
    simp only [kChiStores, evalStoreWorldStmt, writeStoreWidth, hw3,
      hp3_pres 0 (by decide), hp1_0,
      hp3_pres 254 (by decide), hp3_pres 256 (by decide), hp3_pres 258 (by decide),
      hp3_pres 260 (by decide), hp3_pres 262 (by decide),
      hp1_idx.1, hp1_idx.2.1, hp1_idx.2.2.1, hp1_idx.2.2.2.1, hp1_idx.2.2.2.2]
  refine ⟨hi_post', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx (40 * y + 32) (40 * y) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_ne _ ctx (40 * y + 24) (40 * y) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_ne _ ctx (40 * y + 16) (40 * y) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_ne _ ctx (40 * y + 8) (40 * y) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_same, hp3_w.1, hp2_v.1, hp2_v.2.1, hp2_v.2.2.1]; rfl
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx (40 * y + 32) (40 * y + 8) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_ne _ ctx (40 * y + 24) (40 * y + 8) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_ne _ ctx (40 * y + 16) (40 * y + 8) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_same, hp3_w.2.1, hp2_v.2.1, hp2_v.2.2.1, hp2_v.2.2.2.1]
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx (40 * y + 32) (40 * y + 16) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_ne _ ctx (40 * y + 24) (40 * y + 16) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_same, hp3_w.2.2.1, hp2_v.2.2.1, hp2_v.2.2.2.1, hp2_v.2.2.2.2]
  · rw [hmemEq,
      readU64_writeU64_off_ne _ ctx (40 * y + 32) (40 * y + 24) _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_off_same, hp3_w.2.2.2.1, hp2_v.2.2.2.1, hp2_v.2.2.2.2, hp2_v.1]; rfl
  · rw [hmemEq, readU64_writeU64_off_same, hp3_w.2.2.2.2, hp2_v.2.2.2.2, hp2_v.1, hp2_v.2.1]; rfl
  · rw [hmemEq]
    exact memAgreesOutside_trans (writeU64_agreesOutside _ ctx (40 * y + 32) (40 * y) (40 * (y + 1)) _ (by omega) (by omega))
      (memAgreesOutside_trans (writeU64_agreesOutside _ ctx (40 * y + 24) (40 * y) (40 * (y + 1)) _ (by omega) (by omega))
        (memAgreesOutside_trans (writeU64_agreesOutside _ ctx (40 * y + 16) (40 * y) (40 * (y + 1)) _ (by omega) (by omega))
          (memAgreesOutside_trans (writeU64_agreesOutside _ ctx (40 * y + 8) (40 * y) (40 * (y + 1)) _ (by omega) (by omega))
            (writeU64_agreesOutside _ ctx (40 * y) (40 * y) (40 * (y + 1)) _ (by omega) (by omega)))))

private theorem kChiLoop_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) :
    let p := evalStoreWorldStmt [] kChiLoop e w
    let b := fun i => readU64 w.mem (ctx + BitVec.ofNat 64 (8 * i))
    let chi := fun v0 v1 v2 : BitVec 64 => v0 ^^^ ((v1 ^^^ 0xffffffffffffffff#64) &&& v2)
    KRunInv ctx io op len p.1 ∧
    (∀ y < 5,
      readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y))      = chi (b (5 * y))     (b (5 * y + 1)) (b (5 * y + 2)) ∧
      readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8))  = chi (b (5 * y + 1)) (b (5 * y + 2)) (b (5 * y + 3)) ∧
      readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 16)) = chi (b (5 * y + 2)) (b (5 * y + 3)) (b (5 * y + 4)) ∧
      readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 24)) = chi (b (5 * y + 3)) (b (5 * y + 4)) (b (5 * y)) ∧
      readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 32)) = chi (b (5 * y + 4)) (b (5 * y))     (b (5 * y + 1))) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 200 := by
  have hcnt : (e 9).toNat = 5 := by rw [hi.1 9 (by decide), kBaseEnv_s9]; rfl
  dsimp only [kChiLoop]
  rw [evalSW_forLoop_eq, hcnt]
  have hloop : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
      base + k ≤ 5 → KRunInv ctx io op len e0 → e0 233 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 233 (.pair (.pair kChiIdx kChiLoads) (.pair kChiCalc kChiStores))) base k e0 w0
      let b := fun i => readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * i))
      let chi := fun v0 v1 v2 : BitVec 64 => v0 ^^^ ((v1 ^^^ 0xffffffffffffffff#64) &&& v2)
      KRunInv ctx io op len p.1 ∧
      (∀ y, base ≤ y → y < base + k →
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y))      = chi (b (5 * y))     (b (5 * y + 1)) (b (5 * y + 2)) ∧
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8))  = chi (b (5 * y + 1)) (b (5 * y + 2)) (b (5 * y + 3)) ∧
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 16)) = chi (b (5 * y + 2)) (b (5 * y + 3)) (b (5 * y + 4)) ∧
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 24)) = chi (b (5 * y + 3)) (b (5 * y + 4)) (b (5 * y)) ∧
        readU64 p.2.mem (ctx + BitVec.ofNat 64 (40 * y + 32)) = chi (b (5 * y + 4)) (b (5 * y))     (b (5 * y + 1))) ∧
      MemAgreesOutside p.2.mem w0.mem ctx (40 * base) (40 * (base + k)) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro e0 w0 _ hi0 _
      exact ⟨hi0, fun _ h1 h2 => by omega, memAgreesOutside_refl _ _ _ _⟩
    | succ k ih =>
      intro e0 w0 hlim hi0 hySlot
      dsimp only
      rw [evalSWForIter_step]
      have hstep := kChiRow_spec e0 w0 hi0 base (by omega) hySlot
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] (.pair (.pair kChiIdx kChiLoads) (.pair kChiCalc kChiStores)) e0 w0 = p1 at hstep ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hi1, hr0, hr1, hr2, hr3, hr4, hag1⟩
      have hi1' := kRunInv_update_gt (s := 233) (v := BitVec.ofNat 64 base + 1#64) (by decide) hi1
      have hy' : updateSlot e1 233 (BitVec.ofNat 64 base + 1#64) 233 = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 233 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' hy' with ⟨hi2, hrest, hag2⟩
      refine ⟨hi2, ?_, ?_⟩
      · intro y hy1 hy2
        by_cases hyb : y = base
        · subst hyb
          have hpres : ∀ d, d ≤ 32 →
              readU64 _ (ctx + BitVec.ofNat 64 (40 * y + d)) =
              readU64 w1.mem
                (ctx + BitVec.ofNat 64 (40 * y + d)) := fun d hd =>
            readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))
          have h0' : 8 * (5 * y) = 40 * y := by omega
          have h1' : 8 * (5 * y + 1) = 40 * y + 8 := by omega
          have h2' : 8 * (5 * y + 2) = 40 * y + 16 := by omega
          have h3' : 8 * (5 * y + 3) = 40 * y + 24 := by omega
          have h4' : 8 * (5 * y + 4) = 40 * y + 32 := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [show 40 * y = 40 * y + 0 by omega, hpres 0 (by decide)]
            simp only [Nat.add_zero, h0', h1', h2']
            exact hr0
          · rw [hpres 8 (by decide)]
            simp only [h1', h2', h3']
            exact hr1
          · rw [hpres 16 (by decide)]
            simp only [h2', h3', h4']
            exact hr2
          · rw [hpres 24 (by decide)]
            simp only [h0', h3', h4']
            exact hr3
          · rw [hpres 32 (by decide)]
            simp only [h0', h1', h4']
            exact hr4
        · have hrow := hrest y (by omega) (by omega)
          have hpres : ∀ i, 5 * (base + 1) ≤ i → i < 25 →
              readU64 w1.mem
                (ctx + BitVec.ofNat 64 (8 * i)) = readU64 w0.mem (ctx + BitVec.ofNat 64 (8 * i)) := fun i hi1 hi2 =>
            readU64_eq_of_agreesOutside hag1 (by omega) (by omega) (Or.inr (by omega))
          simp only [hpres (5 * y) (by omega) (by omega), hpres (5 * y + 1) (by omega) (by omega),
                     hpres (5 * y + 2) (by omega) (by omega), hpres (5 * y + 3) (by omega) (by omega),
                     hpres (5 * y + 4) (by omega) (by omega)] at hrow
          exact hrow
      · exact memAgreesOutside_trans
          (memAgreesOutside_mono (by omega) (by omega) hag2)
          (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1)
  rcases hloop 0 5 (updateSlot e 233 0#64) w (by decide) (kRunInv_update_gt (by decide) hi) updateSlot_eq with ⟨hi', hr', hag'⟩
  exact ⟨hi', fun y hy => hr' y (Nat.zero_le _) hy, hag'⟩

private theorem kIota_spec {ctx io op len : BitVec 64} (rndSlot : Nat)
    (e : SlotEnv) (w : World) (hi : KRunInv ctx io op len e) (htab : KTablesPopulated w.mem ctx)
    (rnd : Nat) (hrnd : rnd < 24) (hrndSlot : e rndSlot = BitVec.ofNat 64 rnd) :
    let p := evalStoreWorldStmt [] (kIota rndSlot) e w
    KRunInv ctx io op len p.1 ∧
    readU64 p.2.mem (ctx + 0#64) = readU64 w.mem (ctx + 0#64) ^^^ BitVec.ofNat 64 (keccakRC rnd) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 8 := by
  have hi_post := kRunInv_preserved (kIota rndSlot) (by simp [kIota, swWritesAllGt]) (w := w) hi
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h7 : e 7 = 3#64 := (hi.1 7 (by decide)).trans (kBaseEnv_s7 _ _ _ _)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
  have h44 : e 44 = ctx + 288#64 := (hi.1 44 (by decide)).trans (kBaseEnv_s44 _ _ _ _)
  have h90 : e 90 = 0#64 := hi.2.1
  have hro : (BitVec.ofNat 64 rnd <<< ((3#64 : BitVec 64).toNat % 64)) &&& 255#64 = BitVec.ofNat 64 (8 * rnd) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have h255v : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
    have h3v : 3 % 2 ^ 64 % 64 = 3 := rfl
    rw [h255v, h3v, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hrc : readU64 w.mem ((ctx + 288#64) + BitVec.ofNat 64 (8 * rnd)) = BitVec.ofNat 64 (keccakRC rnd) := by
    rw [bv64_add_ofNat_assoc]; exact htab.1 rnd hrnd
  refine ⟨hi_post, ?_, ?_⟩
  · simp only [kIota, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h29, h44, h90, hrndSlot, hro, hrc]
    exact readU64_writeU64_off_same w.mem ctx 0 _
  · simp only [kIota, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h29, h44, h90, hrndSlot, hro, hrc]
    exact writeU64_agreesOutside w.mem ctx 0 0 8 _ (Nat.le_refl _) (Nat.le_refl _)

private def keccakTheta (st : KeccakState) : KeccakState :=
  let c0 := st.a0 ^^^ st.a5 ^^^ st.a10 ^^^ st.a15 ^^^ st.a20
  let c1 := st.a1 ^^^ st.a6 ^^^ st.a11 ^^^ st.a16 ^^^ st.a21
  let c2 := st.a2 ^^^ st.a7 ^^^ st.a12 ^^^ st.a17 ^^^ st.a22
  let c3 := st.a3 ^^^ st.a8 ^^^ st.a13 ^^^ st.a18 ^^^ st.a23
  let c4 := st.a4 ^^^ st.a9 ^^^ st.a14 ^^^ st.a19 ^^^ st.a24
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  ⟨st.a0  ^^^ d0, st.a1  ^^^ d1, st.a2  ^^^ d2, st.a3  ^^^ d3, st.a4  ^^^ d4,
   st.a5  ^^^ d0, st.a6  ^^^ d1, st.a7  ^^^ d2, st.a8  ^^^ d3, st.a9  ^^^ d4,
   st.a10 ^^^ d0, st.a11 ^^^ d1, st.a12 ^^^ d2, st.a13 ^^^ d3, st.a14 ^^^ d4,
   st.a15 ^^^ d0, st.a16 ^^^ d1, st.a17 ^^^ d2, st.a18 ^^^ d3, st.a19 ^^^ d4,
   st.a20 ^^^ d0, st.a21 ^^^ d1, st.a22 ^^^ d2, st.a23 ^^^ d3, st.a24 ^^^ d4⟩

private def keccakRhoPi (st : KeccakState) : KeccakState :=
  ⟨st.a0,            rotl64 st.a6  44, rotl64 st.a12 43, rotl64 st.a18 21, rotl64 st.a24 14,
   rotl64 st.a3  28, rotl64 st.a9  20, rotl64 st.a10 3,  rotl64 st.a16 45, rotl64 st.a22 61,
   rotl64 st.a1  1,  rotl64 st.a7  6,  rotl64 st.a13 25, rotl64 st.a19 8,  rotl64 st.a20 18,
   rotl64 st.a4  27, rotl64 st.a5  36, rotl64 st.a11 10, rotl64 st.a17 15, rotl64 st.a23 56,
   rotl64 st.a2  62, rotl64 st.a8  55, rotl64 st.a14 39, rotl64 st.a15 41, rotl64 st.a21 2⟩

private def keccakChiIota (st : KeccakState) (rnd : Nat) : KeccakState :=
  ⟨(st.a0  ^^^ (not64 st.a1  &&& st.a2))  ^^^ keccakRC rnd,
   st.a1  ^^^ (not64 st.a2  &&& st.a3),
   st.a2  ^^^ (not64 st.a3  &&& st.a4),
   st.a3  ^^^ (not64 st.a4  &&& st.a0),
   st.a4  ^^^ (not64 st.a0  &&& st.a1),
   st.a5  ^^^ (not64 st.a6  &&& st.a7),
   st.a6  ^^^ (not64 st.a7  &&& st.a8),
   st.a7  ^^^ (not64 st.a8  &&& st.a9),
   st.a8  ^^^ (not64 st.a9  &&& st.a5),
   st.a9  ^^^ (not64 st.a5  &&& st.a6),
   st.a10 ^^^ (not64 st.a11 &&& st.a12),
   st.a11 ^^^ (not64 st.a12 &&& st.a13),
   st.a12 ^^^ (not64 st.a13 &&& st.a14),
   st.a13 ^^^ (not64 st.a14 &&& st.a10),
   st.a14 ^^^ (not64 st.a10 &&& st.a11),
   st.a15 ^^^ (not64 st.a16 &&& st.a17),
   st.a16 ^^^ (not64 st.a17 &&& st.a18),
   st.a17 ^^^ (not64 st.a18 &&& st.a19),
   st.a18 ^^^ (not64 st.a19 &&& st.a15),
   st.a19 ^^^ (not64 st.a15 &&& st.a16),
   st.a20 ^^^ (not64 st.a21 &&& st.a22),
   st.a21 ^^^ (not64 st.a22 &&& st.a23),
   st.a22 ^^^ (not64 st.a23 &&& st.a24),
   st.a23 ^^^ (not64 st.a24 &&& st.a20),
   st.a24 ^^^ (not64 st.a20 &&& st.a21)⟩

private theorem keccakState_ext {s1 s2 : KeccakState}
    (h0 : s1.a0 = s2.a0) (h1 : s1.a1 = s2.a1) (h2 : s1.a2 = s2.a2) (h3 : s1.a3 = s2.a3) (h4 : s1.a4 = s2.a4)
    (h5 : s1.a5 = s2.a5) (h6 : s1.a6 = s2.a6) (h7 : s1.a7 = s2.a7) (h8 : s1.a8 = s2.a8) (h9 : s1.a9 = s2.a9)
    (h10 : s1.a10 = s2.a10) (h11 : s1.a11 = s2.a11) (h12 : s1.a12 = s2.a12) (h13 : s1.a13 = s2.a13) (h14 : s1.a14 = s2.a14)
    (h15 : s1.a15 = s2.a15) (h16 : s1.a16 = s2.a16) (h17 : s1.a17 = s2.a17) (h18 : s1.a18 = s2.a18) (h19 : s1.a19 = s2.a19)
    (h20 : s1.a20 = s2.a20) (h21 : s1.a21 = s2.a21) (h22 : s1.a22 = s2.a22) (h23 : s1.a23 = s2.a23) (h24 : s1.a24 = s2.a24) :
    s1 = s2 := by
  cases s1; cases s2; simp only at *; subst_vars; rfl

private theorem keccakRound_eq_composed (st : KeccakState) (rnd : Nat) :
    keccakRound st rnd = keccakChiIota (keccakRhoPi (keccakTheta st)) rnd := rfl

private theorem kPermRound_spec {ctx io op len : BitVec 64}
    (rndSlot curSlot stepSlot : Nat)
    (hrndGt : 113 < rndSlot) (hcurGt : 113 < curSlot) (hstepGt : 113 < stepSlot)
    (hrndNoWr : swSlotNotWritten rndSlot (kPermRound rndSlot curSlot stepSlot) = true)
    (hcurNe : curSlot ≠ 243 ∧ curSlot ≠ 244 ∧ curSlot ≠ 245 ∧ curSlot ≠ 246 ∧ curSlot ≠ 247 ∧
              curSlot ≠ 248 ∧ curSlot ≠ 249 ∧ curSlot ≠ 250 ∧ curSlot ≠ 251 ∧ curSlot ≠ 252)
    (hstepNe : stepSlot ≠ curSlot ∧ stepSlot ≠ 243 ∧ stepSlot ≠ 244 ∧ stepSlot ≠ 245 ∧ stepSlot ≠ 246 ∧
               stepSlot ≠ 247 ∧ stepSlot ≠ 248 ∧ stepSlot ≠ 249 ∧ stepSlot ≠ 250 ∧ stepSlot ≠ 251 ∧ stepSlot ≠ 252)
    (e : SlotEnv) (w : World) (hi : KRunInv ctx io op len e) (htab : KTablesPopulated w.mem ctx)
    (rnd : Nat) (hrnd : rnd < 24) (hrndSlot : e rndSlot = BitVec.ofNat 64 rnd) :
    let p := evalStoreWorldStmt [] (kPermRound rndSlot curSlot stepSlot) e w
    KRunInv ctx io op len p.1 ∧
    keccakStateOfMem p.2.mem ctx = keccakRound (keccakStateOfMem w.mem ctx) rnd ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 280 := by
  unfold kPermRound
  rw [evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  -- 1. Theta C
  have hs1 := kThetaCLoop_spec e w hi
  have hrndNotWr1 : swSlotNotWritten rndSlot kThetaCLoop = true := by
    simp only [kPermRound, swSlotNotWritten, Bool.and_eq_true] at hrndNoWr; exact hrndNoWr.1.1
  have hrndNotWr2 : swSlotNotWritten rndSlot kThetaD = true := by
    simp only [kPermRound, swSlotNotWritten, Bool.and_eq_true] at hrndNoWr; exact hrndNoWr.1.2.1
  have hrndNotWr3 : swSlotNotWritten rndSlot kThetaXorLoop = true := by
    simp only [kPermRound, swSlotNotWritten, Bool.and_eq_true] at hrndNoWr; exact hrndNoWr.1.2.2
  have hrndNotWr4 : swSlotNotWritten rndSlot (kRhoPiBlock curSlot stepSlot) = true := by
    simp only [kPermRound, swSlotNotWritten, Bool.and_eq_true] at hrndNoWr; exact hrndNoWr.2.1
  have hrndNotWr5 : swSlotNotWritten rndSlot kChiLoop = true := by
    simp only [kPermRound, swSlotNotWritten, Bool.and_eq_true] at hrndNoWr; exact hrndNoWr.2.2.1
  have hpresSlot : ∀ (s : StoreWorldStmt), swSlotNotWritten rndSlot s = true →
      ∀ ea wa, (evalStoreWorldStmt [] s ea wa).1 rndSlot = ea rndSlot := by
    intro s hs; induction s with
    | nop | store _ _ _ _ _ | storeBE _ _ _ _ _ => intro _ _; rfl
    | setConst d _ | copy d _ | binOp _ d _ _ | load _ _ d _ _ | loadBE _ _ d _ _ =>
      intro ea wa; simp only [swSlotNotWritten, bne_iff_ne] at hs; exact updateSlot_ne (Ne.symm hs)
    | call _ _ _ _ | callSW _ _ _ _ => intro _ _; rfl
    | ifNz _ t el iht ihe =>
      intro ea wa; simp only [swSlotNotWritten, Bool.and_eq_true] at hs
      simp only [evalStoreWorldStmt]; split
      · exact iht hs.1 ea wa
      · exact ihe hs.2 ea wa
    | forLoop _ it b ihb =>
      intro ea wa; simp only [swSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at hs
      simp only [evalStoreWorldStmt]
      rw [evalSW_forIter_preserves_slot it rndSlot b (Ne.symm hs.1) (ihb hs.2)]
      exact updateSlot_ne (Ne.symm hs.1)
    | pair a b iha ihb =>
      intro ea wa; simp only [swSlotNotWritten, Bool.and_eq_true] at hs
      simp only [evalStoreWorldStmt]; rw [ihb hs.2, iha hs.1]
  have hr1 := (hpresSlot kThetaCLoop hrndNotWr1 e w).trans hrndSlot
  generalize hp1 : evalStoreWorldStmt [] kThetaCLoop e w = p1 at hs1 hr1 ⊢
  rcases hs1 with ⟨hi1, hc1, hag1⟩
  -- 2. Theta D
  have hs2 := kThetaD_spec p1.1 p1.2 hi1
  have hr2 := (hpresSlot kThetaD hrndNotWr2 p1.1 p1.2).trans hr1
  generalize hp2 : evalStoreWorldStmt [] kThetaD p1.1 p1.2 = p2 at hs2 hr2 ⊢
  rcases hs2 with ⟨hi2, hd0, hd1, hd2, hd3, hd4, hag2⟩
  -- 3. Theta XOR
  have hs3 := kThetaXorLoop_spec p2.1 p2.2 hi2
  have hr3 := (hpresSlot kThetaXorLoop hrndNotWr3 p2.1 p2.2).trans hr2
  generalize hp3 : evalStoreWorldStmt [] kThetaXorLoop p2.1 p2.2 = p3 at hs3 hr3 ⊢
  rcases hs3 with ⟨hi3, htx, hag3⟩
  have hag13 : MemAgreesOutside p3.2.mem w.mem ctx 0 280 :=
    memAgreesOutside_trans (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag3)
      (memAgreesOutside_trans (memAgreesOutside_mono (by decide) (Nat.le_refl _) hag2)
        (memAgreesOutside_mono (by decide) (by decide) hag1))
  have htab3 : KTablesPopulated p3.2.mem ctx := kTablesPopulated_of_agreesOutside hag13 htab
  -- 4. Rho + Pi
  have hs4 := kRhoPiBlock_spec curSlot stepSlot hcurGt hstepGt hcurNe hstepNe p3.1 p3.2 hi3 htab3
  have hr4 := (hpresSlot (kRhoPiBlock curSlot stepSlot) hrndNotWr4 p3.1 p3.2).trans hr3
  generalize hp4 : evalStoreWorldStmt [] (kRhoPiBlock curSlot stepSlot) p3.1 p3.2 = p4 at hs4 hr4 ⊢
  rcases hs4 with
    ⟨hi4, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14,
     hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hag4⟩
  -- 5. Chi
  have hs5 := kChiLoop_spec p4.1 p4.2 hi4
  have hr5 := (hpresSlot kChiLoop hrndNotWr5 p4.1 p4.2).trans hr4
  generalize hp5 : evalStoreWorldStmt [] kChiLoop p4.1 p4.2 = p5 at hs5 hr5 ⊢
  rcases hs5 with ⟨hi5, hchi, hag5⟩
  have hag15 : MemAgreesOutside p5.2.mem w.mem ctx 0 280 :=
    memAgreesOutside_trans (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag5)
      (memAgreesOutside_trans (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag4) hag13)
  have htab5 : KTablesPopulated p5.2.mem ctx := kTablesPopulated_of_agreesOutside hag15 htab
  -- 6. Iota
  have hs6 := kIota_spec rndSlot p5.1 p5.2 hi5 htab5 rnd hrnd hr5
  generalize hp6 : evalStoreWorldStmt [] (kIota rndSlot) p5.1 p5.2 = p6 at hs6 ⊢
  rcases hs6 with ⟨hi6, hiota0, hag6⟩
  have hagAll : MemAgreesOutside p6.2.mem w.mem ctx 0 280 :=
    memAgreesOutside_trans (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag6) hag15
  refine ⟨hi6, ?_, hagAll⟩
  -- Tie p3 -> keccakTheta, p4 -> keccakRhoPi, p6 -> keccakChiIota in 3 shallow O(1) stages!
  have hw2_eq : ∀ off ≤ 192, readU64 p2.2.mem (ctx + BitVec.ofNat 64 off) = readU64 w.mem (ctx + BitVec.ofNat 64 off) := fun off hoff =>
    readU64_eq_of_agreesOutside
      (memAgreesOutside_trans (memAgreesOutside_mono (by decide) (Nat.le_refl _) hag2)
        (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag1))
      (by decide) (by omega) (Or.inl (by omega))
  have htx_lane : ∀ y < 5, ∀ x < 5,
      readU64 p3.2.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) =
        readU64 w.mem (ctx + BitVec.ofNat 64 (40 * y + 8 * x)) ^^^
        readU64 p2.2.mem (ctx + BitVec.ofNat 64 (240 + 8 * x)) := fun y hy x hx => by
    rw [htx y hy x hx, hw2_eq (40 * y + 8 * x) (by omega)]
  have hrcLt : keccakRC rnd < 2 ^ 64 := by
    match rnd with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
    | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
    | _ + 24 => omega
  have hrcToNat : (BitVec.ofNat 64 (keccakRC rnd)).toNat = keccakRC rnd := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrcLt
  have hp6_gt0 : ∀ i, 1 ≤ i → i < 25 →
      readU64 p6.2.mem (ctx + BitVec.ofNat 64 (8 * i)) = readU64 p5.2.mem (ctx + BitVec.ofNat 64 (8 * i)) := fun i hi1 hi2 =>
    readU64_eq_of_agreesOutside hag6 (by decide) (by omega) (Or.inr (by omega))
  rcases hchi 0 (by decide) with ⟨o0, o1, o2, o3, o4⟩
  rcases hchi 1 (by decide) with ⟨o5, o6, o7, o8, o9⟩
  rcases hchi 2 (by decide) with ⟨o10, o11, o12, o13, o14⟩
  rcases hchi 3 (by decide) with ⟨o15, o16, o17, o18, o19⟩
  rcases hchi 4 (by decide) with ⟨o20, o21, o22, o23, o24⟩
  have htheta : keccakStateOfMem p3.2.mem ctx = keccakTheta (keccakStateOfMem w.mem ctx) := by
    let c0 := (readU64 w.mem (ctx + 0#64)).toNat ^^^ (readU64 w.mem (ctx + 40#64)).toNat ^^^
              (readU64 w.mem (ctx + 80#64)).toNat ^^^ (readU64 w.mem (ctx + 120#64)).toNat ^^^ (readU64 w.mem (ctx + 160#64)).toNat
    let c1 := (readU64 w.mem (ctx + 8#64)).toNat ^^^ (readU64 w.mem (ctx + 48#64)).toNat ^^^
              (readU64 w.mem (ctx + 88#64)).toNat ^^^ (readU64 w.mem (ctx + 128#64)).toNat ^^^ (readU64 w.mem (ctx + 168#64)).toNat
    let c2 := (readU64 w.mem (ctx + 16#64)).toNat ^^^ (readU64 w.mem (ctx + 56#64)).toNat ^^^
              (readU64 w.mem (ctx + 96#64)).toNat ^^^ (readU64 w.mem (ctx + 136#64)).toNat ^^^ (readU64 w.mem (ctx + 176#64)).toNat
    let c3 := (readU64 w.mem (ctx + 24#64)).toNat ^^^ (readU64 w.mem (ctx + 64#64)).toNat ^^^
              (readU64 w.mem (ctx + 104#64)).toNat ^^^ (readU64 w.mem (ctx + 144#64)).toNat ^^^ (readU64 w.mem (ctx + 184#64)).toNat
    let c4 := (readU64 w.mem (ctx + 32#64)).toNat ^^^ (readU64 w.mem (ctx + 72#64)).toNat ^^^
              (readU64 w.mem (ctx + 112#64)).toNat ^^^ (readU64 w.mem (ctx + 152#64)).toNat ^^^ (readU64 w.mem (ctx + 192#64)).toNat
    have ec0 : (readU64 p1.2.mem (ctx + 200#64)).toNat = c0 := by rw [hc1 0 (by decide)]; simp only [BitVec.toNat_xor, c0]
    have ec1 : (readU64 p1.2.mem (ctx + 208#64)).toNat = c1 := by rw [hc1 1 (by decide)]; simp only [BitVec.toNat_xor, c1]
    have ec2 : (readU64 p1.2.mem (ctx + 216#64)).toNat = c2 := by rw [hc1 2 (by decide)]; simp only [BitVec.toNat_xor, c2]
    have ec3 : (readU64 p1.2.mem (ctx + 224#64)).toNat = c3 := by rw [hc1 3 (by decide)]; simp only [BitVec.toNat_xor, c3]
    have ec4 : (readU64 p1.2.mem (ctx + 232#64)).toNat = c4 := by rw [hc1 4 (by decide)]; simp only [BitVec.toNat_xor, c4]
    have ed0 : (readU64 p2.2.mem (ctx + 240#64)).toNat = c4 ^^^ rotl64 c1 1 := by
      rw [hd0, BitVec.toNat_xor, bv64_rotl_toNat_direct _ 1 (by decide) (by decide), ec4, ec1]
    have ed1 : (readU64 p2.2.mem (ctx + 248#64)).toNat = c0 ^^^ rotl64 c2 1 := by
      rw [hd1, BitVec.toNat_xor, bv64_rotl_toNat_direct _ 1 (by decide) (by decide), ec0, ec2]
    have ed2 : (readU64 p2.2.mem (ctx + 256#64)).toNat = c1 ^^^ rotl64 c3 1 := by
      rw [hd2, BitVec.toNat_xor, bv64_rotl_toNat_direct _ 1 (by decide) (by decide), ec1, ec3]
    have ed3 : (readU64 p2.2.mem (ctx + 264#64)).toNat = c2 ^^^ rotl64 c4 1 := by
      rw [hd3, BitVec.toNat_xor, bv64_rotl_toNat_direct _ 1 (by decide) (by decide), ec2, ec4]
    have ed4 : (readU64 p2.2.mem (ctx + 272#64)).toNat = c3 ^^^ rotl64 c0 1 := by
      rw [hd4, BitVec.toNat_xor, bv64_rotl_toNat_direct _ 1 (by decide) (by decide), ec3, ec0]
    apply keccakState_ext
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 0 (by decide) 0 (by decide), BitVec.toNat_xor, ed0]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 0 (by decide) 1 (by decide), BitVec.toNat_xor, ed1]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 0 (by decide) 2 (by decide), BitVec.toNat_xor, ed2]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 0 (by decide) 3 (by decide), BitVec.toNat_xor, ed3]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 0 (by decide) 4 (by decide), BitVec.toNat_xor, ed4]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 1 (by decide) 0 (by decide), BitVec.toNat_xor, ed0]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 1 (by decide) 1 (by decide), BitVec.toNat_xor, ed1]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 1 (by decide) 2 (by decide), BitVec.toNat_xor, ed2]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 1 (by decide) 3 (by decide), BitVec.toNat_xor, ed3]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 1 (by decide) 4 (by decide), BitVec.toNat_xor, ed4]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 2 (by decide) 0 (by decide), BitVec.toNat_xor, ed0]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 2 (by decide) 1 (by decide), BitVec.toNat_xor, ed1]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 2 (by decide) 2 (by decide), BitVec.toNat_xor, ed2]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 2 (by decide) 3 (by decide), BitVec.toNat_xor, ed3]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 2 (by decide) 4 (by decide), BitVec.toNat_xor, ed4]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 3 (by decide) 0 (by decide), BitVec.toNat_xor, ed0]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 3 (by decide) 1 (by decide), BitVec.toNat_xor, ed1]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 3 (by decide) 2 (by decide), BitVec.toNat_xor, ed2]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 3 (by decide) 3 (by decide), BitVec.toNat_xor, ed3]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 3 (by decide) 4 (by decide), BitVec.toNat_xor, ed4]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 4 (by decide) 0 (by decide), BitVec.toNat_xor, ed0]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 4 (by decide) 1 (by decide), BitVec.toNat_xor, ed1]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 4 (by decide) 2 (by decide), BitVec.toNat_xor, ed2]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 4 (by decide) 3 (by decide), BitVec.toNat_xor, ed3]
    · dsimp only [keccakStateOfMem, keccakTheta]; rw [htx_lane 4 (by decide) 4 (by decide), BitVec.toNat_xor, ed4]
  have hrho_pi : keccakStateOfMem p4.2.mem ctx = keccakRhoPi (keccakStateOfMem p3.2.mem ctx) := by
    apply keccakState_ext
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb0]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb1, bv64_rotl_toNat_direct _ 44 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb2, bv64_rotl_toNat_direct _ 43 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb3, bv64_rotl_toNat_direct _ 21 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb4, bv64_rotl_toNat_direct _ 14 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb5, bv64_rotl_toNat_direct _ 28 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb6, bv64_rotl_toNat_direct _ 20 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb7, bv64_rotl_toNat_direct _ 3  (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb8, bv64_rotl_toNat_direct _ 45 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb9, bv64_rotl_toNat_direct _ 61 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb10, bv64_rotl_toNat_direct _ 1  (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb11, bv64_rotl_toNat_direct _ 6  (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb12, bv64_rotl_toNat_direct _ 25 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb13, bv64_rotl_toNat_direct _ 8  (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb14, bv64_rotl_toNat_direct _ 18 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb15, bv64_rotl_toNat_direct _ 27 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb16, bv64_rotl_toNat_direct _ 36 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb17, bv64_rotl_toNat_direct _ 10 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb18, bv64_rotl_toNat_direct _ 15 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb19, bv64_rotl_toNat_direct _ 56 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb20, bv64_rotl_toNat_direct _ 62 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb21, bv64_rotl_toNat_direct _ 55 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb22, bv64_rotl_toNat_direct _ 39 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb23, bv64_rotl_toNat_direct _ 41 (by decide) (by decide)]
    · dsimp only [keccakStateOfMem, keccakRhoPi]; rw [hb24, bv64_rotl_toNat_direct _ 2  (by decide) (by decide)]
  have hchi_iota : keccakStateOfMem p6.2.mem ctx = keccakChiIota (keccakStateOfMem p4.2.mem ctx) rnd := by
    apply keccakState_ext
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hiota0, o0, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat, hrcToNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 1 (by decide) (by decide), o1, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 2 (by decide) (by decide), o2, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 3 (by decide) (by decide), o3, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 4 (by decide) (by decide), o4, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 5 (by decide) (by decide), o5, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 6 (by decide) (by decide), o6, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 7 (by decide) (by decide), o7, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 8 (by decide) (by decide), o8, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 9 (by decide) (by decide), o9, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 10 (by decide) (by decide), o10, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 11 (by decide) (by decide), o11, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 12 (by decide) (by decide), o12, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 13 (by decide) (by decide), o13, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 14 (by decide) (by decide), o14, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 15 (by decide) (by decide), o15, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 16 (by decide) (by decide), o16, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 17 (by decide) (by decide), o17, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 18 (by decide) (by decide), o18, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 19 (by decide) (by decide), o19, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 20 (by decide) (by decide), o20, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 21 (by decide) (by decide), o21, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 22 (by decide) (by decide), o22, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 23 (by decide) (by decide), o23, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
    · dsimp only [keccakStateOfMem, keccakChiIota]; rw [hp6_gt0 24 (by decide) (by decide), o24, BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]
  rw [hchi_iota, hrho_pi, htheta, ← keccakRound_eq_composed]

private theorem kPermLoop_spec {ctx io op len : BitVec 64}
    (rndSlot curSlot stepSlot : Nat)
    (hrndGt : 113 < rndSlot) (hcurGt : 113 < curSlot) (hstepGt : 113 < stepSlot)
    (hrndNoWr : swSlotNotWritten rndSlot (kPermRound rndSlot curSlot stepSlot) = true)
    (hcurNe : curSlot ≠ 243 ∧ curSlot ≠ 244 ∧ curSlot ≠ 245 ∧ curSlot ≠ 246 ∧ curSlot ≠ 247 ∧
              curSlot ≠ 248 ∧ curSlot ≠ 249 ∧ curSlot ≠ 250 ∧ curSlot ≠ 251 ∧ curSlot ≠ 252)
    (hstepNe : stepSlot ≠ curSlot ∧ stepSlot ≠ 243 ∧ stepSlot ≠ 244 ∧ stepSlot ≠ 245 ∧ stepSlot ≠ 246 ∧
               stepSlot ≠ 247 ∧ stepSlot ≠ 248 ∧ stepSlot ≠ 249 ∧ stepSlot ≠ 250 ∧ stepSlot ≠ 251 ∧ stepSlot ≠ 252)
    (e : SlotEnv) (w : World) (hi : KRunInv ctx io op len e) (htab : KTablesPopulated w.mem ctx) :
    let p := evalStoreWorldStmt [] (kPermLoop rndSlot curSlot stepSlot) e w
    KRunInv ctx io op len p.1 ∧
    keccakStateOfMem p.2.mem ctx = keccakF1600 (keccakStateOfMem w.mem ctx) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 280 := by
  have hcnt : (e 13).toNat = 24 := by rw [hi.1 13 (by decide), kBaseEnv_s13]; rfl
  dsimp only [kPermLoop, keccakF1600]
  rw [evalSW_forLoop_eq, hcnt]
  have hiter : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
      base + k ≤ 24 → KRunInv ctx io op len e0 → KTablesPopulated w0.mem ctx →
      e0 rndSlot = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep rndSlot (kPermRound rndSlot curSlot stepSlot)) base k e0 w0
      KRunInv ctx io op len p.1 ∧
      keccakStateOfMem p.2.mem ctx = keccakRoundsAux base k (keccakStateOfMem w0.mem ctx) ∧
      MemAgreesOutside p.2.mem w0.mem ctx 0 280 := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro e0 w0 _ hi0 _ _
      exact ⟨hi0, rfl, memAgreesOutside_refl _ _ _ _⟩
    | succ k ih =>
      intro e0 w0 hlim hi0 htab0 hrSlot
      dsimp only
      rw [evalSWForIter_step]
      simp only [keccakRoundsAux]
      have hstep := kPermRound_spec rndSlot curSlot stepSlot hrndGt hcurGt hstepGt hrndNoWr hcurNe hstepNe
          e0 w0 hi0 htab0 base (by omega) hrSlot
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] (kPermRound rndSlot curSlot stepSlot) e0 w0 = p1 at hstep ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hi1, hst1, hag1⟩
      have hi1' := kRunInv_update_gt (s := rndSlot) (v := BitVec.ofNat 64 base + 1#64) hrndGt hi1
      have htab1 := kTablesPopulated_of_agreesOutside hag1 htab0
      have hr' : updateSlot e1 rndSlot (BitVec.ofNat 64 base + 1#64) rndSlot = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 rndSlot (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' htab1 hr' with ⟨hi2, hst2, hag2⟩
      exact ⟨hi2, by rw [hst2, hst1], memAgreesOutside_trans hag2 hag1⟩
  exact hiter 0 24 (updateSlot e rndSlot 0#64) w (by decide) (kRunInv_update_gt hrndGt hi) htab updateSlot_eq
/-! ============================================================================
    SECTION 7: Complete Sponge (Absorb/Squeeze), Operation Dispatch & Universal
               Machine-Byte Equivalences (`op=1..4` + Fail-Closed Error Paths)
    ============================================================================ -/

/-- Pure NIST FIPS 202 24-round Keccak-f[1600] permutation (`θ, ρ, π, χ, ι`). -/
def keccakF1600Perm (st : KeccakState) : KeccakState :=
  keccakF1600 st

/-- Effective SHAKE256 output byte length read from `ctx + 864` (default `32` if `0`). -/
def shake256EffOut (mem : Mem) (ctx : BitVec 64) : BitVec 64 :=
  let req := readU64 mem (ctx + 864#64)
  if req == 0#64 then 32#64 else req

private theorem evalSW_preserves_slot (s : Nat) (stmt : StoreWorldStmt)
    (hs : swSlotNotWritten s stmt = true) (e : SlotEnv) (w : World) :
    (evalStoreWorldStmt [] stmt e w).1 s = e s := by
  induction stmt generalizing e w with
  | nop | store _ _ _ _ _ | storeBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _ => rfl
  | setConst d _ | copy d _ | binOp _ d _ _ | load _ _ d _ _ | loadBE _ _ d _ _ =>
    simp only [swSlotNotWritten, bne_iff_ne] at hs
    exact updateSlot_ne (Ne.symm hs)
  | ifNz _ t el iht ihe =>
    simp only [swSlotNotWritten, Bool.and_eq_true] at hs
    simp only [evalStoreWorldStmt]; split
    · exact iht hs.1 e w
    · exact ihe hs.2 e w
  | forLoop _ it b ihb =>
    simp only [swSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at hs
    simp only [evalStoreWorldStmt]
    rw [evalSW_forIter_preserves_slot it s b (Ne.symm hs.1) (fun ea wa => ihb hs.2 ea wa)]
    exact updateSlot_ne (Ne.symm hs.1)
  | pair a b iha ihb =>
    simp only [swSlotNotWritten, Bool.and_eq_true] at hs
    rw [evalSW_pair_eq, ihb hs.2, iha hs.1]

private theorem extractLsb8_zeroExtend (b : BitVec 8) :
    BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, show k < 64 by omega]

private theorem extractLsb8_xor_zeroExtend (a b : BitVec 8) :
    BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, show k < 64 by omega]

private theorem extractLsb8_xor_ofNat (a : BitVec 8) (n : Nat) :
    BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 a ^^^ BitVec.ofNat 64 n) = a ^^^ BitVec.ofNat 8 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, hk, show k < 64 by omega, decide_true, Bool.true_and, Nat.zero_add]

private theorem bv64_and_255_of_lt (n : Nat) (hn : n < 256) :
    BitVec.ofNat 64 n &&& 255#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h255 : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_511_of_lt (n : Nat) (hn : n < 512) :
    BitVec.ofNat 64 n &&& 511#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h511 : 511 % 2 ^ 64 = 2 ^ 9 - 1 := rfl
  rw [h511, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_1023_of_lt (n : Nat) (hn : n < 1024) :
    BitVec.ofNat 64 n &&& 1023#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1023 : 1023 % 2 ^ 64 = 2 ^ 10 - 1 := rfl
  rw [h1023, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_shl3_and_255_of_lt25 (i : Nat) (hi : i < 25) :
    (BitVec.ofNat 64 i <<< ((3#64 : BitVec 64).toNat % 64)) &&& 255#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h255 : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
  have h3 : 3 % 2 ^ 64 % 64 = 3 := rfl
  rw [h255, h3, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readBytesMem_length (m : Mem) (base : BitVec 64) (off cnt : Nat) :
    (readBytesMem m base off cnt).length = cnt := by
  induction cnt generalizing off with
  | zero => rfl
  | succ k ih => simp only [readBytesMem, List.length_cons, ih]

private theorem readBytesMem_append (m : Mem) (base : BitVec 64) (off n1 n2 : Nat) :
    readBytesMem m base off (n1 + n2) = readBytesMem m base off n1 ++ readBytesMem m base (off + n1) n2 := by
  induction n1 generalizing off with
  | zero => simp [readBytesMem]
  | succ k ih =>
    rw [show (k + 1) + n2 = (k + n2) + 1 by omega]
    simp only [readBytesMem, List.cons_append]
    congr 1
    rw [ih (off + 1), show off + 1 + k = off + (k + 1) by omega]

private theorem readBytesMem_take (m : Mem) (base : BitVec 64) (off cnt k : Nat) (hk : k ≤ cnt) :
    (readBytesMem m base off cnt).take k = readBytesMem m base off k := by
  have h1 := readBytesMem_append m base off k (cnt - k)
  rw [show k + (cnt - k) = cnt by omega] at h1
  rw [h1, List.take_left' (readBytesMem_length m base off k)]

private theorem readBytesMem_drop (m : Mem) (base : BitVec 64) (off cnt k : Nat) (hk : k ≤ cnt) :
    (readBytesMem m base off cnt).drop k = readBytesMem m base (off + k) (cnt - k) := by
  have h1 := readBytesMem_append m base off k (cnt - k)
  rw [show k + (cnt - k) = cnt by omega] at h1
  rw [h1, List.drop_left' (readBytesMem_length m base off k)]

private theorem keccakAbsorb_fuel_indep (rate padByte : Nat) (hr : 0 < rate) :
    ∀ (f1 f2 : Nat) (st : KeccakState) (msg : List Nat),
      msg.length < f1 * rate → msg.length < f2 * rate →
      keccakAbsorb rate padByte f1 st msg = keccakAbsorb rate padByte f2 st msg := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; omega
  | succ f1 ih =>
    intro f2 st msg h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [keccakAbsorb]
      split
      · rfl
      · rename_i hge
        rw [Nat.succ_mul] at h1 h2
        apply ih f2 _ (msg.drop rate)
        · simp only [List.length_drop]; omega
        · simp only [List.length_drop]; omega

private theorem keccakSqueeze_fuel_indep (rate : Nat) (hr : 0 < rate) :
    ∀ (f1 f2 : Nat) (st : KeccakState) (rem : Nat),
      rem ≤ f1 * rate → rem ≤ f2 * rate →
      keccakSqueeze rate f1 st rem = keccakSqueeze rate f2 st rem := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 st rem h1 h2
    have hrem : rem = 0 := by omega
    subst hrem
    cases f2 with
    | zero => rfl
    | succ f2 => simp [keccakSqueeze]
  | succ f1 ih =>
    intro f2 st rem h1 h2
    cases f2 with
    | zero =>
      have hrem : rem = 0 := by omega
      subst hrem; simp [keccakSqueeze]
    | succ f2 =>
      simp only [keccakSqueeze]
      split
      · rfl
      · split
        · rfl
        · congr 1
          rw [Nat.succ_mul] at h1 h2
          apply ih f2 _ (rem - rate) <;> omega

private theorem readBytesMem_of_mem_eq {m1 m2 : Mem} (heq : ∀ a, m1 a = m2 a)
    (base : BitVec 64) (off cnt : Nat) :
    readBytesMem m1 base off cnt = readBytesMem m2 base off cnt :=
  readBytesMem_congr (fun i _ => heq _)

private theorem keccakStateOfMem_of_mem_eq {m1 m2 : Mem} (heq : ∀ a, m1 a = m2 a) (base : BitVec 64) :
    keccakStateOfMem m1 base = keccakStateOfMem m2 base := by
  have hr : ∀ p, readU64 m1 p = readU64 m2 p := fun p => readU64_congr_bytes (fun k _ => heq _)
  unfold keccakStateOfMem; simp only [hr]

/-! ### State Initialization (`kStateInitLoop_spec`) -/

private theorem kStateInitLoop_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (hdisj : DisjointSpan ctx 1024 io 2048) :
    let p := evalStoreWorldStmt [] kStateInitLoop e w
    KRunInv ctx io op len p.1 ∧
    (∀ s ≤ 113, p.1 s = e s) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 200 ∧
    (e 53 = 1#64 → keccakStateOfMem p.2.mem ctx = keccakStateOfMem w.mem io) ∧
    (e 53 = 0#64 → keccakStateOfMem p.2.mem ctx = keccakZero) := by
  have hpres : ∀ s ≤ 113, (evalStoreWorldStmt [] kStateInitLoop e w).1 s = e s :=
    fun s hs => evalSW_preserves_le 113 kStateInitLoop (by decide) s hs e w
  have hi_post := kRunInv_preserved kStateInitLoop (by decide) (w := w) hi
  have hbody : ∀ (i : Nat) (hi25 : i < 25) (ea : SlotEnv) (wa : World),
      KRunInv ctx io op len ea → ea 162 = BitVec.ofNat 64 i →
      let p := evalStoreWorldStmt [] kStateInitBody ea wa
      KRunInv ctx io op len p.1 ∧
      p.1 53 = ea 53 ∧
      MemAgreesOutside p.2.mem wa.mem ctx (8 * i) (8 * i + 8) ∧
      (ea 53 = 1#64 → readU64 p.2.mem (ctx + BitVec.ofNat 64 (8 * i)) = readU64 wa.mem (io + BitVec.ofNat 64 (8 * i))) ∧
      (ea 53 = 0#64 → readU64 p.2.mem (ctx + BitVec.ofNat 64 (8 * i)) = 0#64) := by
    intro i hi25 ea wa hia hiSlot
    have h0 : ea 0 = ctx := (hia.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
    have h1 : ea 1 = io := (hia.1 1 (by decide)).trans (kBaseEnv_s1 _ _ _ _)
    have h4 : ea 4 = 0#64 := (hia.1 4 (by decide)).trans (kBaseEnv_s4 _ _ _ _)
    have h7 : ea 7 = 3#64 := (hia.1 7 (by decide)).trans (kBaseEnv_s7 _ _ _ _)
    have h29 : ea 29 = 255#64 := (hia.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
    have hsh := bv64_shl3_and_255_of_lt25 i hi25
    refine ⟨kRunInv_preserved kStateInitBody (by decide) hia,
            evalSW_preserves_le 113 kStateInitBody (by decide) 53 (by decide) ea wa, ?_, ?_, ?_⟩
    · simp only [kStateInitBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h1, h4, h7, h29, hiSlot, hsh]
      split
      · exact writeU64_agreesOutside wa.mem ctx (8 * i) (8 * i) (8 * i + 8) _ (Nat.le_refl _) (Nat.le_refl _)
      · exact writeU64_agreesOutside wa.mem ctx (8 * i) (8 * i) (8 * i + 8) _ (Nat.le_refl _) (Nat.le_refl _)
    · intro h53
      simp only [kStateInitBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h1, h4, h7, h29, hiSlot, hsh, h53,
        show ((1#64 : BitVec 64) != 0#64) = true from rfl]
      exact readU64_writeU64_off_same wa.mem ctx (8 * i) _
    · intro h53
      simp only [kStateInitBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h4, h7, h29, hiSlot, hsh, h53,
        bne_self_eq_false]
      exact readU64_writeU64_off_same wa.mem ctx (8 * i) _
  have hloop : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
      base + k ≤ 25 → KRunInv ctx io op len e0 → e0 162 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 162 kStateInitBody) base k e0 w0
      MemAgreesOutside p.2.mem w0.mem ctx (8 * base) (8 * (base + k)) ∧
      (∀ i, base ≤ i → i < base + k →
        (e0 53 = 1#64 → readU64 p.2.mem (ctx + BitVec.ofNat 64 (8 * i)) = readU64 w0.mem (io + BitVec.ofNat 64 (8 * i))) ∧
        (e0 53 = 0#64 → readU64 p.2.mem (ctx + BitVec.ofNat 64 (8 * i)) = 0#64)) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro e0 w0 _ _ _
      exact ⟨memAgreesOutside_refl _ _ _ _, fun _ h1 h2 => by omega⟩
    | succ k ih =>
      intro e0 w0 hlim hi0 hiSlot
      dsimp only
      rw [evalSWForIter_step]
      have hstep := hbody base (by omega) e0 w0 hi0 hiSlot
      dsimp only at hstep
      generalize hp1 : evalStoreWorldStmt [] kStateInitBody e0 w0 = p1 at hstep ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hstep ⊢
      rcases hstep with ⟨hi1, h53_1, hag1, hraw1, hzero1⟩
      have hi1' := kRunInv_update_gt (s := 162) (v := BitVec.ofNat 64 base + 1#64) (by decide) hi1
      have hiSlot' : updateSlot e1 162 (BitVec.ofNat 64 base + 1#64) 162 = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h53_1' : updateSlot e1 162 (BitVec.ofNat 64 base + 1#64) 53 = e0 53 := by
        rw [updateSlot_ne (by decide)]; exact h53_1
      rcases ih (base + 1) (updateSlot e1 162 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' hiSlot' with ⟨hag2, hrest⟩
      refine ⟨memAgreesOutside_trans (memAgreesOutside_mono (by omega) (by omega) hag2)
                (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1), ?_⟩
      intro i hi1b hi2b
      by_cases hib : i = base
      · subst hib
        rw [readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))]
        exact ⟨hraw1, hzero1⟩
      · have hr := hrest i (by omega) (by omega)
        rw [h53_1'] at hr
        have hioEq : readU64 w1.mem (io + BitVec.ofNat 64 (8 * i)) = readU64 w0.mem (io + BitVec.ofNat 64 (8 * i)) :=
          readU64_eq_of_disjoint hdisj (memAgreesOutside_mono (Nat.zero_le _) (by omega) hag1) (by omega)
        exact ⟨fun h => (hr.1 h).trans hioEq, hr.2⟩
  refine ⟨hi_post, hpres, ?_⟩
  have hcnt : (e 14).toNat = 25 := by rw [hi.1 14 (by decide), kBaseEnv_s14]; rfl
  dsimp only [kStateInitLoop]
  rw [evalSW_forLoop_eq, hcnt]
  have hr := hloop 0 25 (updateSlot e 162 0#64) w (by decide) (kRunInv_update_gt (by decide) hi) updateSlot_eq
  have h53u : updateSlot e 162 0#64 53 = e 53 := updateSlot_ne (by decide)
  refine ⟨hr.1, ?_, ?_⟩
  · intro h53
    have hlane : ∀ i < 25,
        readU64 (evalSWForIter (swForStep 162 kStateInitBody) 0 25 (updateSlot e 162 0#64) w).2.mem (ctx + BitVec.ofNat 64 (8 * i)) =
        readU64 w.mem (io + BitVec.ofNat 64 (8 * i)) := fun i hi25 =>
      (hr.2 i (Nat.zero_le _) hi25).1 (h53u.trans h53)
    unfold keccakStateOfMem
    simp only [
      show (0#64 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl,
      show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl,
      show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl,
      show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl,
      show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) from rfl,
      show (72#64 : BitVec 64) = BitVec.ofNat 64 (8 * 9) from rfl,
      show (80#64 : BitVec 64) = BitVec.ofNat 64 (8 * 10) from rfl,
      show (88#64 : BitVec 64) = BitVec.ofNat 64 (8 * 11) from rfl,
      show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl,
      show (104#64 : BitVec 64) = BitVec.ofNat 64 (8 * 13) from rfl,
      show (112#64 : BitVec 64) = BitVec.ofNat 64 (8 * 14) from rfl,
      show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl,
      show (128#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
      show (136#64 : BitVec 64) = BitVec.ofNat 64 (8 * 17) from rfl,
      show (144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 18) from rfl,
      show (152#64 : BitVec 64) = BitVec.ofNat 64 (8 * 19) from rfl,
      show (160#64 : BitVec 64) = BitVec.ofNat 64 (8 * 20) from rfl,
      show (168#64 : BitVec 64) = BitVec.ofNat 64 (8 * 21) from rfl,
      show (176#64 : BitVec 64) = BitVec.ofNat 64 (8 * 22) from rfl,
      show (184#64 : BitVec 64) = BitVec.ofNat 64 (8 * 23) from rfl,
      show (192#64 : BitVec 64) = BitVec.ofNat 64 (8 * 24) from rfl,
      hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), hlane 4 (by decide),
      hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide), hlane 8 (by decide), hlane 9 (by decide),
      hlane 10 (by decide), hlane 11 (by decide), hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide),
      hlane 15 (by decide), hlane 16 (by decide), hlane 17 (by decide), hlane 18 (by decide), hlane 19 (by decide),
      hlane 20 (by decide), hlane 21 (by decide), hlane 22 (by decide), hlane 23 (by decide), hlane 24 (by decide)]
  · intro h53
    have hlane : ∀ i < 25,
        readU64 (evalSWForIter (swForStep 162 kStateInitBody) 0 25 (updateSlot e 162 0#64) w).2.mem (ctx + BitVec.ofNat 64 (8 * i)) = 0#64 :=
      fun i hi25 => (hr.2 i (Nat.zero_le _) hi25).2 (h53u.trans h53)
    unfold keccakStateOfMem keccakZero
    simp only [
      show (0#64 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl,
      show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl,
      show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl,
      show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl,
      show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) from rfl,
      show (72#64 : BitVec 64) = BitVec.ofNat 64 (8 * 9) from rfl,
      show (80#64 : BitVec 64) = BitVec.ofNat 64 (8 * 10) from rfl,
      show (88#64 : BitVec 64) = BitVec.ofNat 64 (8 * 11) from rfl,
      show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl,
      show (104#64 : BitVec 64) = BitVec.ofNat 64 (8 * 13) from rfl,
      show (112#64 : BitVec 64) = BitVec.ofNat 64 (8 * 14) from rfl,
      show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl,
      show (128#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
      show (136#64 : BitVec 64) = BitVec.ofNat 64 (8 * 17) from rfl,
      show (144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 18) from rfl,
      show (152#64 : BitVec 64) = BitVec.ofNat 64 (8 * 19) from rfl,
      show (160#64 : BitVec 64) = BitVec.ofNat 64 (8 * 20) from rfl,
      show (168#64 : BitVec 64) = BitVec.ofNat 64 (8 * 21) from rfl,
      show (176#64 : BitVec 64) = BitVec.ofNat 64 (8 * 22) from rfl,
      show (184#64 : BitVec 64) = BitVec.ofNat 64 (8 * 23) from rfl,
      show (192#64 : BitVec 64) = BitVec.ofNat 64 (8 * 24) from rfl,
      hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), hlane 4 (by decide),
      hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide), hlane 8 (by decide), hlane 9 (by decide),
      hlane 10 (by decide), hlane 11 (by decide), hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide),
      hlane 15 (by decide), hlane 16 (by decide), hlane 17 (by decide), hlane 18 (by decide), hlane 19 (by decide),
      hlane 20 (by decide), hlane 21 (by decide), hlane 22 (by decide), hlane 23 (by decide), hlane 24 (by decide)]
    rfl

/-! ### Sponge Absorb Phase (`kAbsXorBytes_spec`, `kAbsPartPad_spec`, `kAbsorbLoop_spec`) -/

private theorem kAbsXorBytes_spec {ctx io op len : BitVec 64} (cntSlot : Nat)
    (e : SlotEnv) (w : World) (hi : KRunInv ctx io op len e)
    (hdisj : DisjointSpan ctx 1024 io 2048)
    (off cnt : Nat) (he166 : e 166 = BitVec.ofNat 64 off)
    (hcnt : e cntSlot = BitVec.ofNat 64 cnt) (hcntLe : cnt ≤ 136) (hfit : off + cnt ≤ 1024) :
    let p := evalStoreWorldStmt [] (.forLoop cntSlot 173 kAbsXorByteBody) e w
    KRunInv ctx io op len p.1 ∧
    (∀ s ≤ 172, p.1 s = e s) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 200 ∧
    keccakStateOfMem p.2.mem ctx = keccakXorBytes (keccakStateOfMem w.mem ctx) 0 (readBytesMem w.mem io off cnt) := by
  have hpres : ∀ s ≤ 172, (evalStoreWorldStmt [] (.forLoop cntSlot 173 kAbsXorByteBody) e w).1 s = e s :=
    fun s hs => evalSW_preserves_le 172 (.forLoop cntSlot 173 kAbsXorByteBody) (by simp [kAbsXorByteBody, swWritesAllGt]) s hs e w
  have hi_post := kRunInv_preserved (.forLoop cntSlot 173 kAbsXorByteBody) (by simp [kAbsXorByteBody, swWritesAllGt]) (w := w) hi
  have hstep : ∀ (j : Nat) (hj : j < 136) (hjFit : off + j < 1024) (ea : SlotEnv) (wa : World),
      KRunInv ctx io op len ea → ea 166 = BitVec.ofNat 64 off → ea 173 = BitVec.ofNat 64 j →
      let p := evalStoreWorldStmt [] kAbsXorByteBody ea wa
      KRunInv ctx io op len p.1 ∧
      p.1 166 = BitVec.ofNat 64 off ∧
      MemAgreesOutside p.2.mem wa.mem ctx 0 200 ∧
      keccakStateOfMem p.2.mem ctx =
        keccakXorByte (keccakStateOfMem wa.mem ctx) j (readU8Bv wa.mem (io + BitVec.ofNat 64 (off + j))).toNat := by
    intro j hj hjFit ea wa hia he166a hjSlot
    have h0 : ea 0 = ctx := (hia.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
    have h1 : ea 1 = io := (hia.1 1 (by decide)).trans (kBaseEnv_s1 _ _ _ _)
    have h29 : ea 29 = 255#64 := (hia.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
    have h36 : ea 36 = 1023#64 := (hia.1 36 (by decide)).trans rfl
    have hj255 := bv64_and_255_of_lt j (by omega)
    have hadd : BitVec.ofNat 64 off + BitVec.ofNat 64 j = BitVec.ofNat 64 (off + j) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1023 := bv64_and_1023_of_lt (off + j) hjFit
    refine ⟨kRunInv_preserved kAbsXorByteBody (by decide) hia,
            (evalSW_preserves_le 172 kAbsXorByteBody (by decide) 166 (by decide) ea wa).trans he166a, ?_, ?_⟩
    · simp only [kAbsXorByteBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h1, h29, h36, he166a, hjSlot, hj255, hadd, h1023,
        extractLsb8_xor_zeroExtend]
      exact writeU8Bv_agreesOutside wa.mem ctx j 0 200 _ (Nat.zero_le _) (by omega)
    · simp only [kAbsXorByteBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h1, h29, h36, he166a, hjSlot, hj255, hadd, h1023,
        extractLsb8_xor_zeroExtend]
      exact keccakStateOfMem_xorByte wa.mem ctx j (by omega) (readU8Bv wa.mem (io + BitVec.ofNat 64 (off + j)))
  have hloop : ∀ (base k : Nat) (ea : SlotEnv) (wa : World),
      base + k ≤ 136 → off + base + k ≤ 1024 →
      KRunInv ctx io op len ea → ea 166 = BitVec.ofNat 64 off → ea 173 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 173 kAbsXorByteBody) base k ea wa
      MemAgreesOutside p.2.mem wa.mem ctx 0 200 ∧
      keccakStateOfMem p.2.mem ctx =
        keccakXorBytes (keccakStateOfMem wa.mem ctx) base (readBytesMem wa.mem io (off + base) k) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro ea wa _ _ _ _ _
      exact ⟨memAgreesOutside_refl _ _ _ _, rfl⟩
    | succ k ih =>
      intro ea wa hlim hfit2 hia he166a hjSlot
      dsimp only
      rw [evalSWForIter_step]
      simp only [readBytesMem, keccakXorBytes]
      have hs := hstep base (by omega) (by omega) ea wa hia he166a hjSlot
      dsimp only at hs
      generalize hp1 : evalStoreWorldStmt [] kAbsXorByteBody ea wa = p1 at hs ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hs ⊢
      rcases hs with ⟨hi1, he166_1, hag1, hst1⟩
      have hi1' := kRunInv_update_gt (s := 173) (v := BitVec.ofNat 64 base + 1#64) (by decide) hi1
      have he166_1' : updateSlot e1 173 (BitVec.ofNat 64 base + 1#64) 166 = BitVec.ofNat 64 off := by
        rw [updateSlot_ne (by decide)]; exact he166_1
      have hj' : updateSlot e1 173 (BitVec.ofNat 64 base + 1#64) 173 = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 173 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) (by omega) hi1' he166_1' hj' with
        ⟨hag2, hst2⟩
      have hioEq : readBytesMem w1.mem io (off + (base + 1)) k = readBytesMem wa.mem io (off + base + 1) k := by
        rw [show off + (base + 1) = off + base + 1 by omega]
        exact readBytesMem_agreesOutside_disjoint hdisj (memAgreesOutside_mono (Nat.zero_le _) (by decide) hag1) (by omega)
      refine ⟨memAgreesOutside_trans hag2 hag1, ?_⟩
      rw [hst2, hst1, hioEq]
  refine ⟨hi_post, hpres, ?_⟩
  have hcntToNat : (e cntSlot).toNat = cnt := by
    rw [hcnt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [evalSW_forLoop_eq, hcntToNat]
  have r := hloop 0 cnt (updateSlot e 173 0#64) w (by omega) (by omega)
    (kRunInv_update_gt (by decide) hi) (by rw [updateSlot_ne (by decide)]; exact he166) updateSlot_eq
  simpa [Nat.add_zero] using r

private theorem kAbsPartPad_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e)
    (rate padByte rem : Nat) (hrate1 : 1 ≤ rate) (hrate2 : rate ≤ 136) (hrem : rem < rate) (hpad : padByte < 256)
    (h50 : e 50 = BitVec.ofNat 64 rate) (h51 : e 51 = BitVec.ofNat 64 padByte)
    (h171 : e 171 = BitVec.ofNat 64 rem) :
    let p := evalStoreWorldStmt [] kAbsPartPad e w
    KRunInv ctx io op len p.1 ∧
    (∀ s ≤ 113, p.1 s = e s) ∧
    p.1 167 = 1#64 ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 200 ∧
    keccakStateOfMem p.2.mem ctx =
      keccakXorByte (keccakXorByte (keccakStateOfMem w.mem ctx) rem padByte) (rate - 1) 0x80 := by
  have hi_post := kRunInv_preserved kAbsPartPad (by decide) (w := w) hi
  have hpres := fun s hs => evalSW_preserves_le 113 kAbsPartPad (by decide) s hs e w
  have h0 : e 0 = ctx := (hi.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
  have h5 : e 5 = 1#64 := (hi.1 5 (by decide)).trans (kBaseEnv_s5 _ _ _ _)
  have h29 : e 29 = 255#64 := (hi.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
  have h41 : e 41 = 128#64 := (hi.1 41 (by decide)).trans rfl
  have hrem255 := bv64_and_255_of_lt rem (by omega)
  have hrsub : BitVec.ofNat 64 rate - 1#64 = BitVec.ofNat 64 (rate - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrsub255 := bv64_and_255_of_lt (rate - 1) (by omega)
  have hpadToNat : (BitVec.ofNat 8 padByte).toNat = padByte := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpad]
  have h80ToNat : (BitVec.ofNat 8 128).toNat = 0x80 := rfl
  refine ⟨hi_post, hpres, ?_, ?_, ?_⟩
  · simp only [kAbsPartPad, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h5]
  · simp only [kAbsPartPad, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h5, h29, h41, h50, h51, h171, hrem255, hrsub, hrsub255]
    exact memAgreesOutside_trans
      (writeU8Bv_agreesOutside _ ctx (rate - 1) 0 200 _ (Nat.zero_le _) (by omega))
      (writeU8Bv_agreesOutside w.mem ctx rem 0 200 _ (Nat.zero_le _) (by omega))
  · simp only [kAbsPartPad, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h5, h29, h41, h50, h51, h171, hrem255, hrsub, hrsub255,
      extractLsb8_xor_ofNat]
    rw [keccakStateOfMem_xorByte _ ctx (rate - 1) (by omega),
        keccakStateOfMem_xorByte w.mem ctx rem (by omega), hpadToNat, h80ToNat]

private theorem kAbsorbLoop_raw_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (htab : KTablesPopulated w.mem ctx)
    (h53 : e 53 = 1#64) :
    let p := evalStoreWorldStmt [] (.pair kAbsPre kAbsorbLoop) e w
    KRunInv ctx io op len p.1 ∧
    (∀ s ≤ 113, p.1 s = e s) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 280 ∧
    keccakStateOfMem p.2.mem ctx = keccakF1600 (keccakStateOfMem w.mem ctx) := by
  have hi_post := kRunInv_preserved (.pair kAbsPre kAbsorbLoop) (by decide) (w := w) hi
  have hpres := fun s hs => evalSW_preserves_le 113 (.pair kAbsPre kAbsorbLoop) (by decide) s hs e w
  refine ⟨hi_post, hpres, ?_⟩
  rw [evalSW_pair_eq]
  have hpreEq : evalStoreWorldStmt [] kAbsPre e w =
      (updateSlot (updateSlot (updateSlot e 166 0#64) 167 0#64) 168 16#64, w) := rfl
  rw [hpreEq]
  dsimp only
  generalize he0Def : updateSlot (updateSlot (updateSlot e 166 0#64) 167 0#64) 168 16#64 = e0
  have hi0 : KRunInv ctx io op len e0 := by
    rw [← he0Def]; exact kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hi))
  have he0_53 : e0 53 = 1#64 := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h53
  have he0_167 : e0 167 = 0#64 := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_eq]
  have he0_168 : (e0 168).toNat = 16 := by
    rw [← he0Def, updateSlot_eq]; rfl
  dsimp only [kAbsorbLoop]
  rw [evalSW_forLoop_eq, he0_168]
  -- Helper: once slot 167 = 1#64, all remaining iterations are pure no-ops on memory!
  have hdone : ∀ (base k : Nat) (ea : SlotEnv) (wa : World),
      KRunInv ctx io op len ea → ea 167 = 1#64 →
      (evalSWForIter (swForStep 169 (.pair (.binOp .eq 170 167 4)
          (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop))) base k ea wa).2.mem = wa.mem := by
    intro base k
    induction k generalizing base with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro ea wa hia h167
      rw [evalSWForIter_step]
      have h4 : ea 4 = 0#64 := (hia.1 4 (by decide)).trans (kBaseEnv_s4 _ _ _ _)
      have hnoop : evalStoreWorldStmt [] (.pair (.binOp .eq 170 167 4)
          (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop)) ea wa =
          (updateSlot ea 170 0#64, wa) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h167, h4,
          show ((1#64 : BitVec 64) == 0#64) = false from rfl, bne_self_eq_false]
      rw [hnoop]; dsimp only
      exact ih (base + 1) _ wa (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia))
        (by rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h167)
  -- Step 0 executes `kPermLoop 187 241 242` once and sets slot 167 := 1#64
  rw [evalSWForIter_step]
  let ea0 := updateSlot e0 169 0#64
  have hia0 : KRunInv ctx io op len ea0 := kRunInv_update_gt (by decide) hi0
  have h4_0 : ea0 4 = 0#64 := (hia0.1 4 (by decide)).trans (kBaseEnv_s4 _ _ _ _)
  have h5_0 : ea0 5 = 1#64 := (hia0.1 5 (by decide)).trans (kBaseEnv_s5 _ _ _ _)
  have h53_0 : ea0 53 = 1#64 := (updateSlot_ne (by decide)).trans he0_53
  have h167_0 : ea0 167 = 0#64 := (updateSlot_ne (by decide)).trans he0_167
  have hiter0_eq :
      evalStoreWorldStmt [] (.pair (.binOp .eq 170 167 4)
        (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop)) ea0 w =
      evalStoreWorldStmt [] (kPermLoop 187 241 242) (updateSlot (updateSlot ea0 170 1#64) 167 1#64) w := by
    rw [evalSW_pair_eq]
    have hc : evalStoreWorldStmt [] (.binOp .eq 170 167 4) ea0 w = (updateSlot ea0 170 1#64, w) := by
      simp only [evalStoreWorldStmt, evalScalarBinOp, h167_0, h4_0, beq_self_eq_true, ↓reduceIte]
    rw [hc]
    simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      show ((1#64 : BitVec 64) != 0#64) = true from rfl, h53_0, h5_0]
  rw [hiter0_eq]
  let eb0 := updateSlot (updateSlot ea0 170 1#64) 167 1#64
  have hib0 : KRunInv ctx io op len eb0 := kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia0)
  have hperm := kPermLoop_spec 187 241 242 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    eb0 w hib0 htab
  have h167_perm : (evalStoreWorldStmt [] (kPermLoop 187 241 242) eb0 w).1 167 = 1#64 :=
    (evalSW_preserves_slot 167 (kPermLoop 187 241 242) (by decide) eb0 w).trans updateSlot_eq
  generalize hp1 : evalStoreWorldStmt [] (kPermLoop 187 241 242) eb0 w = p1 at hperm h167_perm ⊢
  rcases p1 with ⟨e1, w1⟩
  rcases hperm with ⟨hi1, hst1, hag1⟩
  dsimp only at hi1 hst1 hag1 h167_perm
  have hrestMem := hdone 1 15 (updateSlot e1 169 (0#64 + 1#64)) w1
    (kRunInv_update_gt (by decide) hi1) (by rw [updateSlot_ne (by decide)]; exact h167_perm)
  rw [hrestMem]
  exact ⟨hag1, hst1⟩

private theorem kAbsorbLoop_sponge_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (htab : KTablesPopulated w.mem ctx)
    (hdisj : DisjointSpan ctx 1024 io 2048)
    (rate padByte : Nat) (hrate1 : 72 ≤ rate) (hrate2 : rate ≤ 136) (hpad : padByte < 256)
    (hlen : len.toNat ≤ 1024)
    (h50 : e 50 = BitVec.ofNat 64 rate) (h51 : e 51 = BitVec.ofNat 64 padByte) (h53 : e 53 = 0#64) :
    let p := evalStoreWorldStmt [] (.pair kAbsPre kAbsorbLoop) e w
    KRunInv ctx io op len p.1 ∧
    (∀ s ≤ 113, p.1 s = e s) ∧
    MemAgreesOutside p.2.mem w.mem ctx 0 280 ∧
    keccakStateOfMem p.2.mem ctx =
      keccakAbsorb rate padByte (len.toNat + 1) (keccakStateOfMem w.mem ctx) (readBytesMem w.mem io 0 len.toNat) := by
  have hi_post := kRunInv_preserved (.pair kAbsPre kAbsorbLoop) (by decide) (w := w) hi
  have hpres := fun s hs => evalSW_preserves_le 113 (.pair kAbsPre kAbsorbLoop) (by decide) s hs e w
  refine ⟨hi_post, hpres, ?_⟩
  rw [evalSW_pair_eq]
  have hpreEq : evalStoreWorldStmt [] kAbsPre e w =
      (updateSlot (updateSlot (updateSlot e 166 0#64) 167 0#64) 168 16#64, w) := rfl
  rw [hpreEq]
  dsimp only
  generalize he0Def : updateSlot (updateSlot (updateSlot e 166 0#64) 167 0#64) 168 16#64 = e0
  have hi0 : KRunInv ctx io op len e0 := by
    rw [← he0Def]; exact kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hi))
  have he0_50 : e0 50 = BitVec.ofNat 64 rate := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h50
  have he0_51 : e0 51 = BitVec.ofNat 64 padByte := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h51
  have he0_53 : e0 53 = 0#64 := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h53
  have he0_166 : e0 166 = BitVec.ofNat 64 0 := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide), updateSlot_eq]
  have he0_167 : e0 167 = 0#64 := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_eq]
  have he0_168 : (e0 168).toNat = 16 := by
    rw [← he0Def, updateSlot_eq]; rfl
  dsimp only [kAbsorbLoop]
  rw [evalSW_forLoop_eq, he0_168]
  have hdone : ∀ (base k : Nat) (ea : SlotEnv) (wa : World),
      KRunInv ctx io op len ea → ea 167 = 1#64 →
      (evalSWForIter (swForStep 169 (.pair (.binOp .eq 170 167 4)
          (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop))) base k ea wa).2.mem = wa.mem := by
    intro base k
    induction k generalizing base with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro ea wa hia h167
      rw [evalSWForIter_step]
      have h4 : ea 4 = 0#64 := (hia.1 4 (by decide)).trans (kBaseEnv_s4 _ _ _ _)
      have hnoop : evalStoreWorldStmt [] (.pair (.binOp .eq 170 167 4)
          (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop)) ea wa =
          (updateSlot ea 170 0#64, wa) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h167, h4,
          show ((1#64 : BitVec 64) == 0#64) = false from rfl, bne_self_eq_false]
      rw [hnoop]; dsimp only
      exact ih (base + 1) _ wa (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia))
        (by rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h167)
  have hloop : ∀ (base k off : Nat) (ea : SlotEnv) (wa : World),
      off ≤ len.toNat → len.toNat - off < k * rate →
      KRunInv ctx io op len ea → KTablesPopulated wa.mem ctx →
      ea 50 = BitVec.ofNat 64 rate → ea 51 = BitVec.ofNat 64 padByte → ea 53 = 0#64 →
      ea 166 = BitVec.ofNat 64 off → ea 167 = 0#64 →
      let p := evalSWForIter (swForStep 169 (.pair (.binOp .eq 170 167 4)
          (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop))) base k ea wa
      MemAgreesOutside p.2.mem wa.mem ctx 0 280 ∧
      keccakStateOfMem p.2.mem ctx =
        keccakAbsorb rate padByte k (keccakStateOfMem wa.mem ctx) (readBytesMem wa.mem io off (len.toNat - off)) := by
    intro base k
    induction k generalizing base with
    | zero => intro _ _ _ _ hlt; omega
    | succ k ih =>
      intro off ea wa hoff hfuel hia htaba ha50 ha51 ha53 ha166 ha167
      dsimp only
      rw [evalSWForIter_step]
      have h3 : ea 3 = len := (hia.1 3 (by decide)).trans (kBaseEnv_s3 _ _ _ _)
      have h4 : ea 4 = 0#64 := (hia.1 4 (by decide)).trans (kBaseEnv_s4 _ _ _ _)
      have hremBv : len - BitVec.ofNat 64 off = BitVec.ofNat 64 (len.toNat - off) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len.toNat - off < 2 ^ 64)]
        omega
      -- Evaluate `170 := (167 == 0)` and enter `ifNz 170` and `ifNz 53` (else -> `kAbsSpongeStep`)
      have hstepHead :
          evalStoreWorldStmt [] (.pair (.binOp .eq 170 167 4)
            (.ifNz 170 (.pair (.ifNz 53 (.copy 167 5) kAbsSpongeStep) (kPermLoop 187 241 242)) .nop)) ea wa =
          evalStoreWorldStmt [] (.pair kAbsSpongeStep (kPermLoop 187 241 242)) (updateSlot ea 170 1#64) wa := by
        rw [evalSW_pair_eq]
        have hc : evalStoreWorldStmt [] (.binOp .eq 170 167 4) ea wa = (updateSlot ea 170 1#64, wa) := by
          simp only [evalStoreWorldStmt, evalScalarBinOp, ha167, h4, beq_self_eq_true, ↓reduceIte]
        rw [hc]
        simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          show ((1#64 : BitVec 64) != 0#64) = true from rfl, ha53, bne_self_eq_false]
      rw [hstepHead, evalSW_pair_eq]
      let ea1 := updateSlot ea 170 1#64
      have hia1 : KRunInv ctx io op len ea1 := kRunInv_update_gt (by decide) hia
      have ha1_3 : ea1 3 = len := (updateSlot_ne (by decide)).trans h3
      have ha1_50 : ea1 50 = BitVec.ofNat 64 rate := (updateSlot_ne (by decide)).trans ha50
      have ha1_51 : ea1 51 = BitVec.ofNat 64 padByte := (updateSlot_ne (by decide)).trans ha51
      have ha1_53 : ea1 53 = 0#64 := (updateSlot_ne (by decide)).trans ha53
      have ha1_166 : ea1 166 = BitVec.ofNat 64 off := (updateSlot_ne (by decide)).trans ha166
      have ha1_167 : ea1 167 = 0#64 := (updateSlot_ne (by decide)).trans ha167
      -- Split on whether `len.toNat - off < rate` (final padded block) or `rate ≤ len.toNat - off` (full block)
      by_cases hlast : len.toNat - off < rate
      · -- Final padded block!
        have huleF : BitVec.ule (BitVec.ofNat 64 rate) (BitVec.ofNat 64 (len.toNat - off)) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len.toNat - off < 2 ^ 64), decide_eq_false_iff_not]; omega
        have hspEq : evalStoreWorldStmt [] kAbsSpongeStep ea1 wa =
            evalStoreWorldStmt [] (.pair (.forLoop 171 173 kAbsXorByteBody) kAbsPartPad)
              (updateSlot (updateSlot ea1 171 (BitVec.ofNat 64 (len.toNat - off))) 172 0#64) wa := by
          unfold kAbsSpongeStep
          rw [evalSW_pair_eq]
          have hpre2 : evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) ea1 wa =
              (updateSlot (updateSlot ea1 171 (BitVec.ofNat 64 (len.toNat - off))) 172 0#64, wa) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
              ha1_3, ha1_166, ha1_50, hremBv, huleF]
          rw [hpre2]; dsimp only
          exact evalSW_ifNz_false _ _ _ _ _ updateSlot_eq
        rw [hspEq, evalSW_pair_eq]
        let ea2 := updateSlot (updateSlot ea1 171 (BitVec.ofNat 64 (len.toNat - off))) 172 0#64
        have hia2 : KRunInv ctx io op len ea2 := kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia1)
        have hxSpec := kAbsXorBytes_spec 171 ea2 wa hia2 hdisj off (len.toNat - off)
          (by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_166)
          (by dsimp only [ea2]; rw [updateSlot_ne (by decide)]; exact updateSlot_eq) (by omega) (by omega)
        generalize hpx : evalStoreWorldStmt [] (.forLoop 171 173 kAbsXorByteBody) ea2 wa = px at hxSpec ⊢
        rcases px with ⟨ex, wx⟩
        rcases hxSpec with ⟨hix, hpresx, hagx, hstx⟩
        dsimp only at hix hpresx hagx hstx
        have hpadSpec := kAbsPartPad_spec ex wx hix rate padByte (len.toNat - off) (by omega) hrate2 hlast hpad
          ((hpresx 50 (by decide)).trans (by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_50))
          ((hpresx 51 (by decide)).trans (by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_51))
          ((hpresx 171 (by decide)).trans (by dsimp only [ea2]; rw [updateSlot_ne (by decide)]; exact updateSlot_eq))
        generalize hpp : evalStoreWorldStmt [] kAbsPartPad ex wx = pp at hpadSpec ⊢
        rcases pp with ⟨ep, wp⟩
        rcases hpadSpec with ⟨hip, _, h167p, hagp, hstp⟩
        dsimp only at hip h167p hagp hstp
        have hagxp : MemAgreesOutside wp.mem wa.mem ctx 0 280 :=
          memAgreesOutside_mono (Nat.le_refl _) (by decide) (memAgreesOutside_trans hagp hagx)
        have htabp : KTablesPopulated wp.mem ctx := kTablesPopulated_of_agreesOutside hagxp htaba
        have hperm := kPermLoop_spec 187 241 242 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ep wp hip htabp
        have h167_perm : (evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wp).1 167 = 1#64 :=
          (evalSW_preserves_slot 167 (kPermLoop 187 241 242) (by decide) ep wp).trans h167p
        generalize hp1 : evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wp = p1 at hperm h167_perm ⊢
        rcases p1 with ⟨e1, w1⟩
        rcases hperm with ⟨hi1, hst1, hag1⟩
        dsimp only at hi1 hst1 hag1 h167_perm
        have hrestMem := hdone (base + 1) k (updateSlot e1 169 (BitVec.ofNat 64 base + 1#64)) w1
          (kRunInv_update_gt (by decide) hi1) (by rw [updateSlot_ne (by decide)]; exact h167_perm)
        rw [hrestMem]
        refine ⟨memAgreesOutside_trans hag1 hagxp, ?_⟩
        rw [hst1, hstp, hstx]
        simp only [keccakAbsorb, readBytesMem_length, hlast, ↓reduceIte]
      · -- Full block (`rate ≤ len.toNat - off`)!
        have huleT : BitVec.ule (BitVec.ofNat 64 rate) (BitVec.ofNat 64 (len.toNat - off)) = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len.toNat - off < 2 ^ 64), decide_eq_true_eq]; omega
        have hspEq : evalStoreWorldStmt [] kAbsSpongeStep ea1 wa =
            evalStoreWorldStmt [] (.pair (.forLoop 50 173 kAbsXorByteBody) (.binOp .add 166 166 50))
              (updateSlot (updateSlot ea1 171 (BitVec.ofNat 64 (len.toNat - off))) 172 1#64) wa := by
          unfold kAbsSpongeStep
          rw [evalSW_pair_eq]
          have hpre2 : evalStoreWorldStmt [] (.pair (.binOp .sub 171 3 166) (.binOp .ule 172 50 171)) ea1 wa =
              (updateSlot (updateSlot ea1 171 (BitVec.ofNat 64 (len.toNat - off))) 172 1#64, wa) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
              ha1_3, ha1_166, ha1_50, hremBv, huleT]
          rw [hpre2]; dsimp only
          exact evalSW_ifNz_true _ _ _ _ _ (by rw [updateSlot_eq]; decide)
        rw [hspEq, evalSW_pair_eq]
        let ea2 := updateSlot (updateSlot ea1 171 (BitVec.ofNat 64 (len.toNat - off))) 172 1#64
        have hia2 : KRunInv ctx io op len ea2 := kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia1)
        have ha2_50 : ea2 50 = BitVec.ofNat 64 rate := by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_50
        have ha2_51 : ea2 51 = BitVec.ofNat 64 padByte := by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_51
        have ha2_53 : ea2 53 = 0#64 := by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_53
        have ha2_166 : ea2 166 = BitVec.ofNat 64 off := by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_166
        have ha2_167 : ea2 167 = 0#64 := by dsimp only [ea2]; rw [updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact ha1_167
        have hxSpec := kAbsXorBytes_spec 50 ea2 wa hia2 hdisj off rate ha2_166 ha2_50 hrate2 (by omega)
        generalize hpx : evalStoreWorldStmt [] (.forLoop 50 173 kAbsXorByteBody) ea2 wa = px at hxSpec ⊢
        rcases px with ⟨ex, wx⟩
        rcases hxSpec with ⟨hix, hpresx, hagx, hstx⟩
        dsimp only at hix hpresx hagx hstx
        have haddEq : evalStoreWorldStmt [] (.binOp .add 166 166 50) ex wx =
            (updateSlot ex 166 (BitVec.ofNat 64 (off + rate)), wx) := by
          simp only [evalStoreWorldStmt, evalScalarBinOp, (hpresx 166 (by decide)).trans ha2_166,
            (hpresx 50 (by decide)).trans ha2_50]
          congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [haddEq]
        let ep := updateSlot ex 166 (BitVec.ofNat 64 (off + rate))
        have hip : KRunInv ctx io op len ep := kRunInv_update_gt (by decide) hix
        have htabx : KTablesPopulated wx.mem ctx :=
          kTablesPopulated_of_agreesOutside (memAgreesOutside_mono (Nat.le_refl _) (by decide) hagx) htaba
        have hperm := kPermLoop_spec 187 241 242 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ep wx hip htabx
        have hp_50 : (evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wx).1 50 = BitVec.ofNat 64 rate :=
          (evalSW_preserves_le 113 (kPermLoop 187 241 242) (by decide) 50 (by decide) ep wx).trans
            ((updateSlot_ne (by decide)).trans ((hpresx 50 (by decide)).trans ha2_50))
        have hp_51 : (evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wx).1 51 = BitVec.ofNat 64 padByte :=
          (evalSW_preserves_le 113 (kPermLoop 187 241 242) (by decide) 51 (by decide) ep wx).trans
            ((updateSlot_ne (by decide)).trans ((hpresx 51 (by decide)).trans ha2_51))
        have hp_53 : (evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wx).1 53 = 0#64 :=
          (evalSW_preserves_le 113 (kPermLoop 187 241 242) (by decide) 53 (by decide) ep wx).trans
            ((updateSlot_ne (by decide)).trans ((hpresx 53 (by decide)).trans ha2_53))
        have hp_166 : (evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wx).1 166 = BitVec.ofNat 64 (off + rate) :=
          (evalSW_preserves_slot 166 (kPermLoop 187 241 242) (by decide) ep wx).trans updateSlot_eq
        have hp_167 : (evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wx).1 167 = 0#64 :=
          (evalSW_preserves_slot 167 (kPermLoop 187 241 242) (by decide) ep wx).trans
            ((updateSlot_ne (by decide)).trans ((hpresx 167 (by decide)).trans ha2_167))
        generalize hp1 : evalStoreWorldStmt [] (kPermLoop 187 241 242) ep wx = p1 at hperm hp_50 hp_51 hp_53 hp_166 hp_167 ⊢
        rcases p1 with ⟨e1, w1⟩
        rcases hperm with ⟨hi1, hst1, hag1⟩
        dsimp only at hi1 hst1 hag1 hp_50 hp_51 hp_53 hp_166 hp_167
        have hag1x : MemAgreesOutside w1.mem wa.mem ctx 0 280 :=
          memAgreesOutside_trans hag1 (memAgreesOutside_mono (Nat.le_refl _) (by decide) hagx)
        have htab1 : KTablesPopulated w1.mem ctx := kTablesPopulated_of_agreesOutside hag1x htaba
        rw [Nat.succ_mul] at hfuel
        rcases ih (base + 1) (off + rate) (updateSlot e1 169 (BitVec.ofNat 64 base + 1#64)) w1
            (by omega) (by omega)
            (kRunInv_update_gt (by decide) hi1) htab1
            ((updateSlot_ne (by decide)).trans hp_50)
            ((updateSlot_ne (by decide)).trans hp_51)
            ((updateSlot_ne (by decide)).trans hp_53)
            ((updateSlot_ne (by decide)).trans hp_166)
            ((updateSlot_ne (by decide)).trans hp_167) with ⟨hag2, hst2⟩
        refine ⟨memAgreesOutside_trans hag2 hag1x, ?_⟩
        rw [hst2, hst1, hstx]
        have hioEq : readBytesMem w1.mem io (off + rate) (len.toNat - (off + rate)) =
            readBytesMem wa.mem io (off + rate) (len.toNat - (off + rate)) :=
          readBytesMem_agreesOutside_disjoint hdisj (memAgreesOutside_mono (Nat.zero_le _) (by decide) hag1x) (by omega)
        rw [hioEq]
        simp only [keccakAbsorb, readBytesMem_length, hlast, ↓reduceIte]
        rw [readBytesMem_take wa.mem io off (len.toNat - off) rate (by omega),
            readBytesMem_drop wa.mem io off (len.toNat - off) rate (by omega),
            show len.toNat - off - rate = len.toNat - (off + rate) by omega]
  have r := hloop 0 16 0 (updateSlot e0 169 0#64) w (Nat.zero_le _) (by omega)
    (kRunInv_update_gt (by decide) hi0) htab
    ((updateSlot_ne (by decide)).trans he0_50)
    ((updateSlot_ne (by decide)).trans he0_51)
    ((updateSlot_ne (by decide)).trans he0_53)
    ((updateSlot_ne (by decide)).trans he0_166)
    ((updateSlot_ne (by decide)).trans he0_167)
  refine ⟨r.1, ?_⟩
  rw [r.2, Nat.sub_zero]
  exact keccakAbsorb_fuel_indep rate padByte (by omega) 16 (len.toNat + 1) _ _
    (by rw [readBytesMem_length]; omega)
    (by rw [readBytesMem_length]; have hmul : len.toNat + 1 ≤ (len.toNat + 1) * rate := Nat.le_mul_of_pos_right _ (by omega); omega)

/-! ### Output / Squeeze Phase (`kOutputPhase_raw_spec`, `kOutputPhase_squeeze_spec`) -/

private theorem kOutputPhase_raw_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (hdisj : DisjointSpan ctx 1024 io 2048) (h53 : e 53 = 1#64) :
    let p := evalStoreWorldStmt [] kOutputPhase e w
    keccakStateOfMem p.2.mem (io + 1024#64) = keccakStateOfMem w.mem ctx := by
  have hdisjSym : DisjointSpan io 2048 ctx 1024 := fun i j hi hj h => hdisj j i hj hi h.symm
  have hbody : ∀ (i : Nat) (hi25 : i < 25) (ea : SlotEnv) (wa : World),
      KRunInv ctx io op len ea → ea 288 = BitVec.ofNat 64 i →
      let p := evalStoreWorldStmt [] kRawOutBody ea wa
      KRunInv ctx io op len p.1 ∧
      readU64 p.2.mem (io + BitVec.ofNat 64 (1024 + 8 * i)) = readU64 wa.mem (ctx + BitVec.ofNat 64 (8 * i)) ∧
      MemAgreesOutside p.2.mem wa.mem io (1024 + 8 * i) (1024 + 8 * i + 8) := by
    intro i hi25 ea wa hia hiSlot
    have h0 : ea 0 = ctx := (hia.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
    have h7 : ea 7 = 3#64 := (hia.1 7 (by decide)).trans (kBaseEnv_s7 _ _ _ _)
    have h29 : ea 29 = 255#64 := (hia.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
    have h47 : ea 47 = io + 1024#64 := (hia.1 47 (by decide)).trans (kBaseEnv_s47 _ _ _ _)
    have hsh := bv64_shl3_and_255_of_lt25 i hi25
    refine ⟨kRunInv_preserved kRawOutBody (by decide) hia, ?_, ?_⟩
    · simp only [kRawOutBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h29, h47, hiSlot, hsh, bv64_add_ofNat_assoc]
      exact readU64_writeU64_off_same wa.mem io (1024 + 8 * i) _
    · simp only [kRawOutBody, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h7, h29, h47, hiSlot, hsh, bv64_add_ofNat_assoc]
      exact writeU64_agreesOutside wa.mem io (1024 + 8 * i) (1024 + 8 * i) (1024 + 8 * i + 8) _
        (Nat.le_refl _) (Nat.le_refl _)
  have hloop : ∀ (base k : Nat) (ea : SlotEnv) (wa : World),
      base + k ≤ 25 → KRunInv ctx io op len ea → ea 288 = BitVec.ofNat 64 base →
      let p := evalSWForIter (swForStep 288 kRawOutBody) base k ea wa
      MemAgreesOutside p.2.mem wa.mem io (1024 + 8 * base) (1024 + 8 * (base + k)) ∧
      (∀ i, base ≤ i → i < base + k →
        readU64 p.2.mem (io + BitVec.ofNat 64 (1024 + 8 * i)) = readU64 wa.mem (ctx + BitVec.ofNat 64 (8 * i))) := by
    intro base k
    induction k generalizing base with
    | zero => intro _ _ _ _ _; exact ⟨memAgreesOutside_refl _ _ _ _, fun _ h1 h2 => by omega⟩
    | succ k ih =>
      intro ea wa hlim hia hiSlot
      dsimp only
      rw [evalSWForIter_step]
      have hs := hbody base (by omega) ea wa hia hiSlot
      dsimp only at hs
      generalize hp1 : evalStoreWorldStmt [] kRawOutBody ea wa = p1 at hs ⊢
      rcases p1 with ⟨e1, w1⟩
      dsimp only at hs ⊢
      rcases hs with ⟨hi1, hr1, hag1⟩
      have hi1' := kRunInv_update_gt (s := 288) (v := BitVec.ofNat 64 base + 1#64) (by decide) hi1
      have hiSlot' : updateSlot e1 288 (BitVec.ofNat 64 base + 1#64) 288 = BitVec.ofNat 64 (base + 1) := by
        rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases ih (base + 1) (updateSlot e1 288 (BitVec.ofNat 64 base + 1#64)) w1 (by omega) hi1' hiSlot' with ⟨hag2, hrest⟩
      refine ⟨memAgreesOutside_trans (memAgreesOutside_mono (by omega) (by omega) hag2)
                (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1), ?_⟩
      intro i hi1b hi2b
      by_cases hib : i = base
      · subst hib
        rw [readU64_eq_of_agreesOutside hag2 (by omega) (by omega) (Or.inl (by omega))]
        exact hr1
      · rw [hrest i (by omega) (by omega)]
        exact readU64_eq_of_disjoint hdisjSym (memAgreesOutside_mono (Nat.zero_le _) (by omega) hag1) (by omega)
  unfold kOutputPhase
  have hcnt : (e 14).toNat = 25 := by rw [hi.1 14 (by decide), kBaseEnv_s14]; rfl
  dsimp only
  rw [show evalStoreWorldStmt [] (.ifNz 53 (.forLoop 14 288 kRawOutBody) _) e w =
      evalStoreWorldStmt [] (.forLoop 14 288 kRawOutBody) e w by
    simp only [evalStoreWorldStmt, h53, show ((1#64 : BitVec 64) != 0#64) = true from rfl, ↓reduceIte]]
  rw [evalSW_forLoop_eq, hcnt]
  have hr := hloop 0 25 (updateSlot e 288 0#64) w (by decide) (kRunInv_update_gt (by decide) hi) updateSlot_eq
  have hlane : ∀ i < 25,
      readU64 (evalSWForIter (swForStep 288 kRawOutBody) 0 25 (updateSlot e 288 0#64) w).2.mem ((io + 1024#64) + BitVec.ofNat 64 (8 * i)) =
      readU64 w.mem (ctx + BitVec.ofNat 64 (8 * i)) := fun i hi25 => by
    rw [bv64_add_ofNat_assoc]; exact hr.2 i (Nat.zero_le _) hi25
  unfold keccakStateOfMem
  simp only [
    show (0#64 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl,
    show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl,
    show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl,
    show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl,
    show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
    show (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) from rfl,
    show (72#64 : BitVec 64) = BitVec.ofNat 64 (8 * 9) from rfl,
    show (80#64 : BitVec 64) = BitVec.ofNat 64 (8 * 10) from rfl,
    show (88#64 : BitVec 64) = BitVec.ofNat 64 (8 * 11) from rfl,
    show (96#64 : BitVec 64) = BitVec.ofNat 64 (8 * 12) from rfl,
    show (104#64 : BitVec 64) = BitVec.ofNat 64 (8 * 13) from rfl,
    show (112#64 : BitVec 64) = BitVec.ofNat 64 (8 * 14) from rfl,
    show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl,
    show (128#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
    show (136#64 : BitVec 64) = BitVec.ofNat 64 (8 * 17) from rfl,
    show (144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 18) from rfl,
    show (152#64 : BitVec 64) = BitVec.ofNat 64 (8 * 19) from rfl,
    show (160#64 : BitVec 64) = BitVec.ofNat 64 (8 * 20) from rfl,
    show (168#64 : BitVec 64) = BitVec.ofNat 64 (8 * 21) from rfl,
    show (176#64 : BitVec 64) = BitVec.ofNat 64 (8 * 22) from rfl,
    show (184#64 : BitVec 64) = BitVec.ofNat 64 (8 * 23) from rfl,
    show (192#64 : BitVec 64) = BitVec.ofNat 64 (8 * 24) from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), hlane 4 (by decide),
    hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide), hlane 8 (by decide), hlane 9 (by decide),
    hlane 10 (by decide), hlane 11 (by decide), hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide),
    hlane 15 (by decide), hlane 16 (by decide), hlane 17 (by decide), hlane 18 (by decide), hlane 19 (by decide),
    hlane 20 (by decide), hlane 21 (by decide), hlane 22 (by decide), hlane 23 (by decide), hlane 24 (by decide)]

private theorem kSqueezeCopyBlock_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (hdisj : DisjointSpan ctx 1024 io 2048)
    (rate outLen written : Nat) (hrate2 : rate ≤ 136) (hout : outLen ≤ 512) (hwr : written ≤ outLen)
    (h50 : e 50 = BitVec.ofNat 64 rate) (h52 : e 52 = BitVec.ofNat 64 outLen)
    (h292 : e 292 = BitVec.ofNat 64 written) :
    let p := evalStoreWorldStmt []
      (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop))) e w
    let n := min rate (outLen - written)
    KRunInv ctx io op len p.1 ∧
    (∀ s ≤ 113, p.1 s = e s) ∧
    p.1 292 = BitVec.ofNat 64 (written + n) ∧
    MemAgreesOutside p.2.mem w.mem io (1024 + written) (1024 + written + n) ∧
    readBytesMem p.2.mem io (1024 + written) n = keccakReadBlockAux (keccakStateOfMem w.mem ctx) 0 n := by
  have hdisjSym : DisjointSpan io 2048 ctx 1024 := fun i j hi hj h => hdisj j i hj hi h.symm
  have hpres := fun s hs => evalSW_preserves_le 113
    (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop))) (by decide) s hs e w
  have hi_post := kRunInv_preserved
    (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop))) (by decide) (w := w) hi
  refine ⟨hi_post, hpres, ?_⟩
  have hstep : ∀ (j wr : Nat) (hj : j < 136) (hwrLt : wr < outLen) (ea : SlotEnv) (wa : World),
      KRunInv ctx io op len ea → ea 296 = BitVec.ofNat 64 j → ea 292 = BitVec.ofNat 64 wr →
      let p := evalStoreWorldStmt [] kSqueezeCopyInner ea wa
      KRunInv ctx io op len p.1 ∧
      p.1 292 = BitVec.ofNat 64 (wr + 1) ∧
      p.2.mem = writeU8Bv wa.mem (io + BitVec.ofNat 64 (1024 + wr)) (readU8Bv wa.mem (ctx + BitVec.ofNat 64 j)) := by
    intro j wr hj hwrLt ea wa hia hjSlot hwrSlot
    have h0 : ea 0 = ctx := (hia.1 0 (by decide)).trans (kBaseEnv_s0 _ _ _ _)
    have h5 : ea 5 = 1#64 := (hia.1 5 (by decide)).trans (kBaseEnv_s5 _ _ _ _)
    have h29 : ea 29 = 255#64 := (hia.1 29 (by decide)).trans (kBaseEnv_s29 _ _ _ _)
    have h32 : ea 32 = 511#64 := (hia.1 32 (by decide)).trans rfl
    have h47 : ea 47 = io + 1024#64 := (hia.1 47 (by decide)).trans (kBaseEnv_s47 _ _ _ _)
    have hj255 := bv64_and_255_of_lt j (by omega)
    have hwr511 := bv64_and_511_of_lt wr (by omega)
    refine ⟨kRunInv_preserved kSqueezeCopyInner (by decide) hia, ?_, ?_⟩
    · simp only [kSqueezeCopyInner, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hwrSlot, h5]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    · simp only [kSqueezeCopyInner, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h29, h32, h47, hjSlot, hwrSlot, hj255, hwr511,
        extractLsb8_zeroExtend, bv64_add_ofNat_assoc]
  have hloop : ∀ (base k wr : Nat) (ea : SlotEnv) (wa : World),
      base + k ≤ 136 → wr ≤ outLen →
      KRunInv ctx io op len ea → ea 52 = BitVec.ofNat 64 outLen →
      ea 296 = BitVec.ofNat 64 base → ea 292 = BitVec.ofNat 64 wr →
      let p := evalSWForIter (swForStep 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop))) base k ea wa
      let n := min k (outLen - wr)
      p.1 292 = BitVec.ofNat 64 (wr + n) ∧
      MemAgreesOutside p.2.mem wa.mem io (1024 + wr) (1024 + wr + n) ∧
      readBytesMem p.2.mem io (1024 + wr) n = keccakReadBlockAux (keccakStateOfMem wa.mem ctx) base n := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro wr ea wa _ _ _ _ _ hwrSlot
      dsimp only
      rw [Nat.zero_min, Nat.add_zero]
      exact ⟨hwrSlot, memAgreesOutside_refl _ _ _ _, rfl⟩
    | succ k ih =>
      intro wr ea wa hlim hwrLe hia ha52 hjSlot hwrSlot
      dsimp only
      rw [evalSWForIter_step]
      by_cases hlt : wr < outLen
      · have hultT : BitVec.ult (BitVec.ofNat 64 wr) (BitVec.ofNat 64 outLen) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wr < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : outLen < 2 ^ 64), decide_eq_true_eq]; omega
        have hbEq : evalStoreWorldStmt [] (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)) ea wa =
            evalStoreWorldStmt [] kSqueezeCopyInner (updateSlot ea 297 1#64) wa := by
          rw [evalSW_pair_eq]
          have hc : evalStoreWorldStmt [] (.binOp .ult 297 292 52) ea wa = (updateSlot ea 297 1#64, wa) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, hwrSlot, ha52, hultT, ↓reduceIte]
          rw [hc]; simp only [evalStoreWorldStmt, updateSlot_eq, show ((1#64 : BitVec 64) != 0#64) = true from rfl, ↓reduceIte]
        rw [hbEq]
        let ea1 := updateSlot ea 297 1#64
        have hs := hstep base wr (by omega) hlt ea1 wa (kRunInv_update_gt (by decide) hia)
          ((updateSlot_ne (by decide)).trans hjSlot) ((updateSlot_ne (by decide)).trans hwrSlot)
        have h52_1 : (evalStoreWorldStmt [] kSqueezeCopyInner ea1 wa).1 52 = BitVec.ofNat 64 outLen :=
          (evalSW_preserves_le 113 kSqueezeCopyInner (by decide) 52 (by decide) ea1 wa).trans
            ((updateSlot_ne (by decide)).trans ha52)
        generalize hp1 : evalStoreWorldStmt [] kSqueezeCopyInner ea1 wa = p1 at hs h52_1 ⊢
        rcases p1 with ⟨e1, w1⟩
        rcases hs with ⟨hi1, h292_1, hm1⟩
        dsimp only at hi1 h292_1 hm1 h52_1
        have hag1 : MemAgreesOutside w1.mem wa.mem io (1024 + wr) (1024 + wr + 1) := by
          rw [hm1]; exact writeU8Bv_agreesOutside wa.mem io (1024 + wr) (1024 + wr) (1024 + wr + 1) _ (Nat.le_refl _) (by omega)
        have hj' : updateSlot e1 296 (BitVec.ofNat 64 base + 1#64) 296 = BitVec.ofNat 64 (base + 1) := by
          rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rcases ih (base + 1) (wr + 1) (updateSlot e1 296 (BitVec.ofNat 64 base + 1#64)) w1
            (by omega) (by omega)
            (kRunInv_update_gt (by decide) hi1) ((updateSlot_ne (by decide)).trans h52_1)
            hj' ((updateSlot_ne (by decide)).trans h292_1) with ⟨h292_2, hag2, hrb2⟩
        have hminEq : min (k + 1) (outLen - wr) = min k (outLen - (wr + 1)) + 1 := by omega
        rw [hminEq]
        refine ⟨?_, ?_, ?_⟩
        · rw [h292_2]; congr 1; omega
        · exact memAgreesOutside_trans
            (memAgreesOutside_mono (by omega) (by omega) hag2)
            (memAgreesOutside_mono (Nat.le_refl _) (by omega) hag1)
        · simp only [readBytesMem, keccakReadBlockAux]
          congr 1
          · have hbyteEq : (evalSWForIter (swForStep 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop))) (base + 1) k
                (updateSlot e1 296 (BitVec.ofNat 64 base + 1#64)) w1).2.mem (io + BitVec.ofNat 64 (1024 + wr)) =
                w1.mem (io + BitVec.ofNat 64 (1024 + wr)) := by
              apply hag2
              intro off hoff1 hoff2
              exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)
            simp only [readU8Bv, hbyteEq, hm1, writeU8Bv, writeU8, beq_self_eq_true, Bool.cond_true]
            exact readU8_eq_keccakReadByte wa.mem ctx base (by omega)
          · have hstEq : keccakStateOfMem w1.mem ctx = keccakStateOfMem wa.mem ctx :=
              keccakStateOfMem_of_disjoint hdisjSym (memAgreesOutside_mono (Nat.zero_le _) (by omega) hag1) (by decide)
            rw [show 1024 + wr + 1 = 1024 + (wr + 1) by omega, hrb2, hstEq]
      · have hwrEq : wr = outLen := by omega
        subst hwrEq
        have hultF : BitVec.ult (BitVec.ofNat 64 wr) (BitVec.ofNat 64 wr) = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not]; omega
        have hbEq : evalStoreWorldStmt [] (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)) ea wa =
            (updateSlot ea 297 0#64, wa) := by
          rw [evalSW_pair_eq]
          have hc : evalStoreWorldStmt [] (.binOp .ult 297 292 52) ea wa = (updateSlot ea 297 0#64, wa) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, hwrSlot, ha52, hultF]; rfl
          rw [hc]; dsimp only
          exact evalSW_ifNz_false _ _ _ _ _ updateSlot_eq
        rw [hbEq]; dsimp only
        have hj' : updateSlot (updateSlot ea 297 0#64) 296 (BitVec.ofNat 64 base + 1#64) 296 = BitVec.ofNat 64 (base + 1) := by
          rw [updateSlot_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        have r := ih (base + 1) wr (updateSlot (updateSlot ea 297 0#64) 296 (BitVec.ofNat 64 base + 1#64)) wa
          (by omega) (Nat.le_refl _) (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans ha52))
          hj' ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans hwrSlot))
        simpa [Nat.sub_self, Nat.min_zero, Nat.add_zero, readBytesMem, keccakReadBlockAux] using r
  have hcnt : (e 50).toNat = rate := by rw [h50, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [evalSW_forLoop_eq, hcnt]
  exact hloop 0 rate written (updateSlot e 296 0#64) w (by omega) hwr
    (kRunInv_update_gt (by decide) hi) ((updateSlot_ne (by decide)).trans h52) updateSlot_eq
    ((updateSlot_ne (by decide)).trans h292)

private theorem kOutputPhase_squeeze_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hi : KRunInv ctx io op len e) (htab : KTablesPopulated w.mem ctx)
    (hdisj : DisjointSpan ctx 1024 io 2048)
    (rate outLen : Nat) (hrate1 : 72 ≤ rate) (hrate2 : rate ≤ 136) (hout : outLen ≤ 512)
    (h50 : e 50 = BitVec.ofNat 64 rate) (h52 : e 52 = BitVec.ofNat 64 outLen) (h53 : e 53 = 0#64) :
    let p := evalStoreWorldStmt [] kOutputPhase e w
    readBytesMem p.2.mem io 1024 outLen =
      keccakSqueeze rate (outLen + 1) (keccakStateOfMem w.mem ctx) outLen := by
  have hdisjSym : DisjointSpan io 2048 ctx 1024 := fun i j hi hj h => hdisj j i hj hi h.symm
  unfold kOutputPhase
  dsimp only
  rw [evalSW_ifNz_false _ _ _ _ _ h53, evalSW_pair_eq]
  have hpreEq : evalStoreWorldStmt [] (.pair (.setConst 292 0#64) (.setConst 293 8#64)) e w =
      (updateSlot (updateSlot e 292 0#64) 293 8#64, w) := rfl
  rw [hpreEq]
  dsimp only
  generalize he0Def : updateSlot (updateSlot e 292 0#64) 293 8#64 = e0
  have hi0 : KRunInv ctx io op len e0 := by
    rw [← he0Def]; exact kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hi)
  have h50_0 : e0 50 = BitVec.ofNat 64 rate := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h50
  have h52_0 : e0 52 = BitVec.ofNat 64 outLen := by
    rw [← he0Def, updateSlot_ne (by decide), updateSlot_ne (by decide)]; exact h52
  have h292_0 : e0 292 = BitVec.ofNat 64 0 := by
    rw [← he0Def, updateSlot_ne (by decide)]; exact updateSlot_eq
  have h293_0 : (e0 293).toNat = 8 := by
    rw [← he0Def, updateSlot_eq]; rfl
  dsimp only [kSqueezeLoop]
  rw [evalSW_forLoop_eq, h293_0]
  have hloop : ∀ (base k wr : Nat) (ea : SlotEnv) (wa : World),
      wr ≤ outLen → outLen - wr ≤ k * rate →
      KRunInv ctx io op len ea → KTablesPopulated wa.mem ctx →
      ea 50 = BitVec.ofNat 64 rate → ea 52 = BitVec.ofNat 64 outLen → ea 292 = BitVec.ofNat 64 wr →
      let p := evalSWForIter (swForStep 294 (.pair (.binOp .ult 295 292 52)
          (.ifNz 295 (.pair (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
                            (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop))) .nop))) base k ea wa
      (∀ off < 1024 + wr, p.2.mem (io + BitVec.ofNat 64 off) = wa.mem (io + BitVec.ofNat 64 off)) ∧
      readBytesMem p.2.mem io (1024 + wr) (outLen - wr) =
        keccakSqueeze rate k (keccakStateOfMem wa.mem ctx) (outLen - wr) := by
    intro base k
    induction k generalizing base with
    | zero =>
      intro wr ea wa hwrLe hfuel _ _ _ _ _
      have hwrEq : wr = outLen := by omega
      subst hwrEq
      dsimp only
      simp only [evalSWForIter, Nat.sub_self, readBytesMem, keccakSqueeze, implies_true, and_self]
    | succ k ih =>
      intro wr ea wa hwrLe hfuel hia htaba ha50 ha52 ha292
      dsimp only
      rw [evalSWForIter_step]
      by_cases hlt : wr < outLen
      · have hultT : BitVec.ult (BitVec.ofNat 64 wr) (BitVec.ofNat 64 outLen) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wr < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : outLen < 2 ^ 64), decide_eq_true_eq]; omega
        have hbEq : evalStoreWorldStmt [] (.pair (.binOp .ult 295 292 52)
            (.ifNz 295 (.pair (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
                              (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop))) .nop)) ea wa =
            evalStoreWorldStmt [] (.pair (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
                                         (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop)))
              (updateSlot ea 295 1#64) wa := by
          rw [evalSW_pair_eq]
          have hc : evalStoreWorldStmt [] (.binOp .ult 295 292 52) ea wa = (updateSlot ea 295 1#64, wa) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, ha292, ha52, hultT, ↓reduceIte]
          rw [hc]; simp only [evalStoreWorldStmt, updateSlot_eq, show ((1#64 : BitVec 64) != 0#64) = true from rfl, ↓reduceIte]
        rw [hbEq, evalSW_pair_eq]
        let ea1 := updateSlot ea 295 1#64
        have hcp := kSqueezeCopyBlock_spec ea1 wa (kRunInv_update_gt (by decide) hia) hdisj rate outLen wr
          hrate2 hout hwrLe ((updateSlot_ne (by decide)).trans ha50) ((updateSlot_ne (by decide)).trans ha52)
          ((updateSlot_ne (by decide)).trans ha292)
        generalize hpc : evalStoreWorldStmt []
          (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop))) ea1 wa = pc at hcp ⊢
        rcases pc with ⟨ec, wc⟩
        rcases hcp with ⟨hic, hpresc, h292c, hagc, hrbc⟩
        dsimp only at hic hpresc h292c hagc hrbc
        have hc50 : ec 50 = BitVec.ofNat 64 rate := (hpresc 50 (by decide)).trans ((updateSlot_ne (by decide)).trans ha50)
        have hc52 : ec 52 = BitVec.ofNat 64 outLen := (hpresc 52 (by decide)).trans ((updateSlot_ne (by decide)).trans ha52)
        have htabc : KTablesPopulated wc.mem ctx :=
          kTablesPopulated_of_io_write hdisj (memAgreesOutside_mono (Nat.zero_le _) (by omega) hagc) htaba
        have hstc : keccakStateOfMem wc.mem ctx = keccakStateOfMem wa.mem ctx :=
          keccakStateOfMem_of_disjoint hdisjSym (memAgreesOutside_mono (Nat.zero_le _) (by omega) hagc) (by decide)
        by_cases hremLe : outLen - wr ≤ rate
        · -- Final squeeze block: `wr + min rate (outLen - wr) = outLen`!
          have hminEq : min rate (outLen - wr) = outLen - wr := Nat.min_eq_right hremLe
          have hwrFin : wr + min rate (outLen - wr) = outLen := by omega
          rw [hwrFin] at h292c
          rw [hminEq] at hagc hrbc
          have hultF : BitVec.ult (BitVec.ofNat 64 outLen) (BitVec.ofNat 64 outLen) = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not]; omega
          have hnoPerm : evalStoreWorldStmt [] (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop)) ec wc =
              (updateSlot ec 301 0#64, wc) := by
            rw [evalSW_pair_eq]
            have hc : evalStoreWorldStmt [] (.binOp .ult 301 292 52) ec wc = (updateSlot ec 301 0#64, wc) := by
              simp only [evalStoreWorldStmt, evalScalarBinOp, h292c, hc52, hultF, Bool.false_eq_true, ↓reduceIte]
            rw [hc]; dsimp only
            exact evalSW_ifNz_false _ _ _ _ _ updateSlot_eq
          rw [hnoPerm]
          rcases ih (base + 1) outLen (updateSlot (updateSlot ec 301 0#64) 294 (BitVec.ofNat 64 base + 1#64)) wc
              (Nat.le_refl _) (by omega)
              (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hic)) htabc
              ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans hc50))
              ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans hc52))
              ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans h292c)) with ⟨hpref2, _⟩
          refine ⟨?_, ?_⟩
          · intro off hoff
            rw [hpref2 off (by omega)]
            exact hagc _ (fun j hj1 hj2 => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
          · have hrbEq : readBytesMem
                (evalSWForIter (swForStep 294 (.pair (.binOp .ult 295 292 52)
                    (.ifNz 295 (.pair (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
                                      (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop))) .nop))) (base + 1) k
                  (updateSlot (updateSlot ec 301 0#64) 294 (BitVec.ofNat 64 base + 1#64)) wc).2.mem
                io (1024 + wr) (outLen - wr) = readBytesMem wc.mem io (1024 + wr) (outLen - wr) :=
              readBytesMem_congr (fun i hi => hpref2 (1024 + wr + i) (by omega))
            rw [hrbEq, hrbc]
            simp only [keccakSqueeze, show (outLen - wr == 0) = false from beq_false_of_ne (by omega),
              Bool.false_eq_true, ↓reduceIte, hremLe]
        · -- More squeeze blocks remain: `outLen - wr > rate`, so run `kPermLoop 302 303 304`!
          have hminEq : min rate (outLen - wr) = rate := Nat.min_eq_left (by omega)
          rw [hminEq] at h292c hagc hrbc
          have hult2T : BitVec.ult (BitVec.ofNat 64 (wr + rate)) (BitVec.ofNat 64 outLen) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wr + rate < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : outLen < 2 ^ 64), decide_eq_true_eq]; omega
          have hdoPerm : evalStoreWorldStmt [] (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop)) ec wc =
              evalStoreWorldStmt [] (kPermLoop 302 303 304) (updateSlot ec 301 1#64) wc := by
            rw [evalSW_pair_eq]
            have hc : evalStoreWorldStmt [] (.binOp .ult 301 292 52) ec wc = (updateSlot ec 301 1#64, wc) := by
              simp only [evalStoreWorldStmt, evalScalarBinOp, h292c, hc52, hult2T, ↓reduceIte]
            rw [hc]; simp only [evalStoreWorldStmt, updateSlot_eq, show ((1#64 : BitVec 64) != 0#64) = true from rfl, ↓reduceIte]
          rw [hdoPerm]
          let ec1 := updateSlot ec 301 1#64
          have hperm := kPermLoop_spec 302 303 304 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ec1 wc (kRunInv_update_gt (by decide) hic) htabc
          have hp50 : (evalStoreWorldStmt [] (kPermLoop 302 303 304) ec1 wc).1 50 = BitVec.ofNat 64 rate :=
            (evalSW_preserves_le 113 (kPermLoop 302 303 304) (by decide) 50 (by decide) ec1 wc).trans
              ((updateSlot_ne (by decide)).trans hc50)
          have hp52 : (evalStoreWorldStmt [] (kPermLoop 302 303 304) ec1 wc).1 52 = BitVec.ofNat 64 outLen :=
            (evalSW_preserves_le 113 (kPermLoop 302 303 304) (by decide) 52 (by decide) ec1 wc).trans
              ((updateSlot_ne (by decide)).trans hc52)
          have hp292 : (evalStoreWorldStmt [] (kPermLoop 302 303 304) ec1 wc).1 292 = BitVec.ofNat 64 (wr + rate) :=
            (evalSW_preserves_slot 292 (kPermLoop 302 303 304) (by decide) ec1 wc).trans
              ((updateSlot_ne (by decide)).trans h292c)
          generalize hp1 : evalStoreWorldStmt [] (kPermLoop 302 303 304) ec1 wc = p1 at hperm hp50 hp52 hp292 ⊢
          rcases p1 with ⟨e1, w1⟩
          rcases hperm with ⟨hi1, hst1, hag1⟩
          dsimp only at hi1 hst1 hag1 hp50 hp52 hp292
          have htab1 : KTablesPopulated w1.mem ctx := kTablesPopulated_of_agreesOutside hag1 htabc
          rw [Nat.succ_mul] at hfuel
          rcases ih (base + 1) (wr + rate) (updateSlot e1 294 (BitVec.ofNat 64 base + 1#64)) w1
              (by omega) (by omega) (kRunInv_update_gt (by decide) hi1) htab1
              ((updateSlot_ne (by decide)).trans hp50)
              ((updateSlot_ne (by decide)).trans hp52)
              ((updateSlot_ne (by decide)).trans hp292) with ⟨hpref2, hrb2⟩
          have hblockEq : readBytesMem
              (evalSWForIter (swForStep 294 (.pair (.binOp .ult 295 292 52)
                  (.ifNz 295 (.pair (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
                                    (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop))) .nop))) (base + 1) k
                (updateSlot e1 294 (BitVec.ofNat 64 base + 1#64)) w1).2.mem io (1024 + wr) rate =
              readBytesMem wc.mem io (1024 + wr) rate := by
            apply readBytesMem_congr
            intro i hiR
            have h2a := hpref2 (1024 + wr + i) (by omega)
            have h1a := hag1 (io + BitVec.ofNat 64 (1024 + wr + i)) (fun off h1 h2 =>
              (hdisj off (1024 + wr + i) (by omega) (by omega)).symm)
            exact h2a.trans h1a
          refine ⟨?_, ?_⟩
          · intro off hoff
            rw [hpref2 off (by omega)]
            have h1a := hag1 (io + BitVec.ofNat 64 off) (fun j hj1 hj2 =>
              (hdisj j off (by omega) (by omega)).symm)
            rw [h1a]
            exact hagc _ (fun j hj1 hj2 => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
          · have hsplit : outLen - wr = rate + (outLen - (wr + rate)) := by omega
            rw [hsplit, readBytesMem_append, hblockEq, hrbc,
                show 1024 + wr + rate = 1024 + (wr + rate) by omega, hrb2, hst1, hstc]
            simp only [keccakSqueeze, show (rate + (outLen - (wr + rate)) == 0) = false from beq_false_of_ne (by omega),
              Bool.false_eq_true, ↓reduceIte, show ¬ (rate + (outLen - (wr + rate)) ≤ rate) by omega,
              show rate + (outLen - (wr + rate)) - rate = outLen - (wr + rate) by omega]
      · have hwrEq : wr = outLen := by omega
        subst hwrEq
        have hultF : BitVec.ult (BitVec.ofNat 64 wr) (BitVec.ofNat 64 wr) = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not]; omega
        have hbEq : evalStoreWorldStmt [] (.pair (.binOp .ult 295 292 52)
            (.ifNz 295 (.pair (.forLoop 50 296 (.pair (.binOp .ult 297 292 52) (.ifNz 297 kSqueezeCopyInner .nop)))
                              (.pair (.binOp .ult 301 292 52) (.ifNz 301 (kPermLoop 302 303 304) .nop))) .nop)) ea wa =
            (updateSlot ea 295 0#64, wa) := by
          rw [evalSW_pair_eq]
          have hc : evalStoreWorldStmt [] (.binOp .ult 295 292 52) ea wa = (updateSlot ea 295 0#64, wa) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, ha292, ha52, hultF]; rfl
          rw [hc]; dsimp only
          exact evalSW_ifNz_false _ _ _ _ _ updateSlot_eq
        rw [hbEq]; dsimp only
        have r := ih (base + 1) wr (updateSlot (updateSlot ea 295 0#64) 294 (BitVec.ofNat 64 base + 1#64)) wa
          (Nat.le_refl _) (by omega)
          (kRunInv_update_gt (by decide) (kRunInv_update_gt (by decide) hia)) htaba
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans ha50))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans ha52))
          ((updateSlot_ne (by decide)).trans ((updateSlot_ne (by decide)).trans ha292))
        refine ⟨r.1, ?_⟩
        simp only [Nat.sub_self, readBytesMem, keccakSqueeze, beq_self_eq_true, ↓reduceIte]
  have r := hloop 0 8 0 (updateSlot e0 294 0#64) w (Nat.zero_le _) (by omega)
    (kRunInv_update_gt (by decide) hi0) htab
    ((updateSlot_ne (by decide)).trans h50_0)
    ((updateSlot_ne (by decide)).trans h52_0)
    ((updateSlot_ne (by decide)).trans h292_0)
  rw [Nat.add_zero, Nat.sub_zero] at r
  rw [r.2]
  exact keccakSqueeze_fuel_indep rate (by omega) 8 (outLen + 1) _ outLen (by omega)
    (by have hmul : outLen + 1 ≤ (outLen + 1) * rate := Nat.le_mul_of_pos_right _ (by omega); omega)

/-! ### Combined `kValidBody`, `kDispatchOp` & Full `evalStoreWorldProg` Equivalences -/

private theorem kValidBody_writesAllGt53 : swWritesAllGt 53 kValidBody = true := by
  have h1 : swWritesAllGt 53 kInitTables = true := by decide
  have h2 : swWritesAllGt 53 kStateInitLoop = true := by decide
  have h3a : swWritesAllGt 53 kAbsPre = true := by decide
  have h3b : swWritesAllGt 53 kAbsorbLoop = true := by decide
  have h4 : swWritesAllGt 53 kOutputPhase = true := by decide
  simp only [kValidBody, swWritesAllGt, h1, h2, h3a, h3b, h4, Bool.and_self]

private theorem kValidBody_perm_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hb : KBaseEq ctx io op len e) (hdisj : DisjointSpan ctx 1024 io 2048)
    (h48 : e 48 = 200#64) (h53 : e 53 = 1#64) :
    let p := evalStoreWorldStmt [] kValidBody e w
    p.1 48 = 200#64 ∧
    keccakStateOfMem p.2.mem (io + 1024#64) = keccakF1600Perm (keccakStateOfMem w.mem io) := by
  have h48_post : (evalStoreWorldStmt [] kValidBody e w).1 48 = 200#64 :=
    (evalSW_preserves_le 53 kValidBody kValidBody_writesAllGt53 48 (by decide) e w).trans h48
  refine ⟨h48_post, ?_⟩
  unfold keccakF1600Perm
  have hsplit : evalStoreWorldStmt [] kValidBody e w =
      let p1 := evalStoreWorldStmt [] kInitTables e w
      let p2 := evalStoreWorldStmt [] kStateInitLoop p1.1 p1.2
      let p3 := evalStoreWorldStmt [] (.pair kAbsPre kAbsorbLoop) p2.1 p2.2
      evalStoreWorldStmt [] kOutputPhase p3.1 p3.2 :=
    evalSW_pair4_eq kInitTables kStateInitLoop (.pair kAbsPre kAbsorbLoop) kOutputPhase e w
  rw [hsplit]; dsimp only
  have hs1 := kInitTables_spec e w hb
  have h53_1 : (evalStoreWorldStmt [] kInitTables e w).1 53 = 1#64 :=
    (evalSW_preserves_le 53 kInitTables (by decide) 53 (by decide) e w).trans h53
  generalize hp1 : evalStoreWorldStmt [] kInitTables e w = p1 at hs1 h53_1 ⊢
  rcases hs1 with ⟨hi1, htab1, hag1⟩
  have hio1 : keccakStateOfMem p1.2.mem io = keccakStateOfMem w.mem io :=
    keccakStateOfMem_of_disjoint hdisj (memAgreesOutside_mono (by decide) (by decide) hag1) (by decide)
  have hs2 := kStateInitLoop_spec p1.1 p1.2 hi1 hdisj
  generalize hp2 : evalStoreWorldStmt [] kStateInitLoop p1.1 p1.2 = p2 at hs2 ⊢
  rcases hs2 with ⟨hi2, hpres2, hag2, hraw2, _⟩
  have htab2 : KTablesPopulated p2.2.mem ctx :=
    kTablesPopulated_of_agreesOutside (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag2) htab1
  have h53_2 : p2.1 53 = 1#64 := (hpres2 53 (by decide)).trans h53_1
  have hst2 : keccakStateOfMem p2.2.mem ctx = keccakStateOfMem w.mem io := (hraw2 h53_1).trans hio1
  have hs3 := kAbsorbLoop_raw_spec p2.1 p2.2 hi2 htab2 h53_2
  generalize hp3 : evalStoreWorldStmt [] (.pair kAbsPre kAbsorbLoop) p2.1 p2.2 = p3 at hs3 ⊢
  rcases hs3 with ⟨hi3, hpres3, _, hst3⟩
  have h53_3 : p3.1 53 = 1#64 := (hpres3 53 (by decide)).trans h53_2
  exact (kOutputPhase_raw_spec p3.1 p3.2 hi3 hdisj h53_3).trans (by rw [hst3, hst2])

private theorem kValidBody_sponge_spec {ctx io op len : BitVec 64} (e : SlotEnv) (w : World)
    (hb : KBaseEq ctx io op len e) (hdisj : DisjointSpan ctx 1024 io 2048)
    (rate padByte outLen : Nat) (hrate1 : 72 ≤ rate) (hrate2 : rate ≤ 136) (hpad : padByte < 256)
    (hout : outLen ≤ 512) (hlen : len.toNat ≤ 1024)
    (h48 : e 48 = BitVec.ofNat 64 outLen)
    (h50 : e 50 = BitVec.ofNat 64 rate) (h51 : e 51 = BitVec.ofNat 64 padByte)
    (h52 : e 52 = BitVec.ofNat 64 outLen) (h53 : e 53 = 0#64) :
    let p := evalStoreWorldStmt [] kValidBody e w
    p.1 48 = BitVec.ofNat 64 outLen ∧
    readBytesMem p.2.mem io 1024 outLen = keccakSponge rate padByte outLen (readBytesMem w.mem io 0 len.toNat) := by
  have h48_post : (evalStoreWorldStmt [] kValidBody e w).1 48 = BitVec.ofNat 64 outLen :=
    (evalSW_preserves_le 53 kValidBody kValidBody_writesAllGt53 48 (by decide) e w).trans h48
  refine ⟨h48_post, ?_⟩
  unfold keccakSponge
  have hsplit : evalStoreWorldStmt [] kValidBody e w =
      let p1 := evalStoreWorldStmt [] kInitTables e w
      let p2 := evalStoreWorldStmt [] kStateInitLoop p1.1 p1.2
      let p3 := evalStoreWorldStmt [] (.pair kAbsPre kAbsorbLoop) p2.1 p2.2
      evalStoreWorldStmt [] kOutputPhase p3.1 p3.2 :=
    evalSW_pair4_eq kInitTables kStateInitLoop (.pair kAbsPre kAbsorbLoop) kOutputPhase e w
  rw [hsplit]; dsimp only
  have hs1 := kInitTables_spec e w hb
  have hpres1 : ∀ s ≤ 53, (evalStoreWorldStmt [] kInitTables e w).1 s = e s :=
    fun s hs => evalSW_preserves_le 53 kInitTables (by decide) s hs e w
  generalize hp1 : evalStoreWorldStmt [] kInitTables e w = p1 at hs1 hpres1 ⊢
  rcases hs1 with ⟨hi1, htab1, hag1⟩
  have hmsg1 : readBytesMem p1.2.mem io 0 len.toNat = readBytesMem w.mem io 0 len.toNat :=
    readBytesMem_agreesOutside_disjoint hdisj (memAgreesOutside_mono (by decide) (by decide) hag1) (by omega)
  have hs2 := kStateInitLoop_spec p1.1 p1.2 hi1 hdisj
  generalize hp2 : evalStoreWorldStmt [] kStateInitLoop p1.1 p1.2 = p2 at hs2 ⊢
  rcases hs2 with ⟨hi2, hpres2, hag2, _, hzero2⟩
  have htab2 : KTablesPopulated p2.2.mem ctx :=
    kTablesPopulated_of_agreesOutside (memAgreesOutside_mono (Nat.le_refl _) (by decide) hag2) htab1
  have hmsg2 : readBytesMem p2.2.mem io 0 len.toNat = readBytesMem w.mem io 0 len.toNat :=
    (readBytesMem_agreesOutside_disjoint hdisj (memAgreesOutside_mono (Nat.zero_le _) (by decide) hag2) (by omega)).trans hmsg1
  have hst2 : keccakStateOfMem p2.2.mem ctx = keccakZero := hzero2 ((hpres1 53 (by decide)).trans h53)
  have hs3 := kAbsorbLoop_sponge_spec p2.1 p2.2 hi2 htab2 hdisj rate padByte hrate1 hrate2 hpad hlen
    ((hpres2 50 (by decide)).trans ((hpres1 50 (by decide)).trans h50))
    ((hpres2 51 (by decide)).trans ((hpres1 51 (by decide)).trans h51))
    ((hpres2 53 (by decide)).trans ((hpres1 53 (by decide)).trans h53))
  generalize hp3 : evalStoreWorldStmt [] (.pair kAbsPre kAbsorbLoop) p2.1 p2.2 = p3 at hs3 ⊢
  rcases hs3 with ⟨hi3, hpres3, hag3, hst3⟩
  have htab3 : KTablesPopulated p3.2.mem ctx := kTablesPopulated_of_agreesOutside hag3 htab2
  have houtEq := kOutputPhase_squeeze_spec p3.1 p3.2 hi3 htab3 hdisj rate outLen hrate1 hrate2 hout
        ((hpres3 50 (by decide)).trans ((hpres2 50 (by decide)).trans ((hpres1 50 (by decide)).trans h50)))
        ((hpres3 52 (by decide)).trans ((hpres2 52 (by decide)).trans ((hpres1 52 (by decide)).trans h52)))
        ((hpres3 53 (by decide)).trans ((hpres2 53 (by decide)).trans ((hpres1 53 (by decide)).trans h53)))
  exact houtEq.trans (by rw [hst3, hst2, hmsg2, readBytesMem_length])

private theorem evalKeccakProg_split (ctx io op len : BitVec 64) (mem0 : Mem) :
    let e0 := kBaseEnv ctx io op len
    let d := evalStoreWorldStmt [] kDispatchOp e0 { mem := mem0 }
    evalStoreWorldProg keccakF1600Prog [] ctx io op len mem0 =
      let p := evalStoreWorldStmt [] (.ifNz 49 kValidBody .nop) d.1 d.2
      (p.1 48, p.2.mem) := by
  unfold evalStoreWorldProg keccakF1600Prog
  dsimp only
  rw [evalSW_pair_eq, evalSW_pair_eq]
  have hp : evalStoreWorldStmt [] (.pair kPrefix1 (.pair kPrefix2 kPrefix3)) (initSlotEnv ctx io op len) { mem := mem0 } =
      (kBaseEnv ctx io op len, { mem := mem0 }) := by
    have hmem : (evalStoreWorldStmt [] (.pair kPrefix1 (.pair kPrefix2 kPrefix3)) (initSlotEnv ctx io op len) { mem := mem0 }).2 =
        { mem := mem0 } := evalSW_preserves_mem (.pair kPrefix1 (.pair kPrefix2 kPrefix3)) (by decide) _ _
    exact Prod.ext rfl hmem
  rw [hp]

private theorem kDispatchOp_preserves_base_and_mem (ctx io op len : BitVec 64) (mem0 : Mem) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io op len) { mem := mem0 }
    KBaseEq ctx io op len d.1 ∧ d.2 = { mem := mem0 } :=
  ⟨kBaseEq_preserved kDispatchOp (by decide) (fun _ _ => rfl),
   evalSW_preserves_mem kDispatchOp (by decide) _ _⟩

private theorem kDispatchOp_op1 (ctx io len : BitVec 64) (mem0 : Mem) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 1#64 len) { mem := mem0 }
    d.1 48 = 200#64 ∧ d.1 49 = 1#64 ∧ d.1 53 = 1#64 := by
  have h54 : kBaseEnv ctx io 1#64 len 54 = 1#64 := rfl
  have h5 : kBaseEnv ctx io 1#64 len 5 = 1#64 := rfl
  have h27 : kBaseEnv ctx io 1#64 len 27 = 200#64 := rfl
  simp only [kDispatchOp, evalStoreWorldStmt, h54, show ((1#64 : BitVec 64) != 0#64) = true from rfl, ↓reduceIte,
    kDispOp1Then, updateSlot, Nat.reduceBEq, Bool.false_eq_true, h5, h27, and_self]

private theorem kDispatchOp_op2_ok (ctx io len : BitVec 64) (mem0 : Mem) (hlen : len.toNat ≤ 1024) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 2#64 len) { mem := mem0 }
    d.1 48 = 48#64 ∧ d.1 49 = 1#64 ∧ d.1 50 = 104#64 ∧ d.1 51 = 6#64 ∧ d.1 52 = 48#64 ∧ d.1 53 = 0#64 := by
  have h54 : kBaseEnv ctx io 2#64 len 54 = 0#64 := rfl
  have h55 : kBaseEnv ctx io 2#64 len 55 = 1#64 := rfl
  have h3 : kBaseEnv ctx io 2#64 len 3 = len := rfl
  have h37 : kBaseEnv ctx io 2#64 len 37 = 1024#64 := rfl
  have h5 : kBaseEnv ctx io 2#64 len 5 = 1#64 := rfl
  have h17 : kBaseEnv ctx io 2#64 len 17 = 48#64 := rfl
  have h22 : kBaseEnv ctx io 2#64 len 22 = 104#64 := rfl
  have h39 : kBaseEnv ctx io 2#64 len 39 = 6#64 := rfl
  have h53 : kBaseEnv ctx io 2#64 len 53 = 0#64 := rfl
  have hule : BitVec.ule len 1024#64 = true := by
    simp only [BitVec.ule, show (1024#64 : BitVec 64).toNat = 1024 from rfl, decide_eq_true_eq]; exact hlen
  simp only [kDispatchOp, kDispOp2, kDispOp2Ok, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h54, h55, h3, h37, h5, h17, h22, h39, h53, hule,
    bne_self_eq_false, show ((1#64 : BitVec 64) != 0#64) = true from rfl, and_self]

private theorem kDispatchOp_op2_err (ctx io len : BitVec 64) (mem0 : Mem) (hlen : 1024 < len.toNat) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 2#64 len) { mem := mem0 }
    d.1 48 = 0xffffffffffffffff#64 ∧ d.1 49 = 0#64 := by
  have h54 : kBaseEnv ctx io 2#64 len 54 = 0#64 := rfl
  have h55 : kBaseEnv ctx io 2#64 len 55 = 1#64 := rfl
  have h3 : kBaseEnv ctx io 2#64 len 3 = len := rfl
  have h37 : kBaseEnv ctx io 2#64 len 37 = 1024#64 := rfl
  have h49 : kBaseEnv ctx io 2#64 len 49 = 0#64 := rfl
  have hule : BitVec.ule len 1024#64 = false := by
    simp only [BitVec.ule, show (1024#64 : BitVec 64).toNat = 1024 from rfl, decide_eq_false_iff_not]; omega
  simp only [kDispatchOp, kDispOp2, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h54, h55, h3, h37, h49, hule,
    bne_self_eq_false, show ((1#64 : BitVec 64) != 0#64) = true from rfl, and_self]

private theorem kDispatchOp_op3_ok (ctx io len : BitVec 64) (mem0 : Mem) (hlen : len.toNat ≤ 1024) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 3#64 len) { mem := mem0 }
    d.1 48 = 64#64 ∧ d.1 49 = 1#64 ∧ d.1 50 = 72#64 ∧ d.1 51 = 6#64 ∧ d.1 52 = 64#64 ∧ d.1 53 = 0#64 := by
  have h54 : kBaseEnv ctx io 3#64 len 54 = 0#64 := rfl
  have h55 : kBaseEnv ctx io 3#64 len 55 = 0#64 := rfl
  have h56 : kBaseEnv ctx io 3#64 len 56 = 1#64 := rfl
  have h3 : kBaseEnv ctx io 3#64 len 3 = len := rfl
  have h37 : kBaseEnv ctx io 3#64 len 37 = 1024#64 := rfl
  have h5 : kBaseEnv ctx io 3#64 len 5 = 1#64 := rfl
  have h19 : kBaseEnv ctx io 3#64 len 19 = 64#64 := rfl
  have h20 : kBaseEnv ctx io 3#64 len 20 = 72#64 := rfl
  have h39 : kBaseEnv ctx io 3#64 len 39 = 6#64 := rfl
  have h53 : kBaseEnv ctx io 3#64 len 53 = 0#64 := rfl
  have hule : BitVec.ule len 1024#64 = true := by
    simp only [BitVec.ule, show (1024#64 : BitVec 64).toNat = 1024 from rfl, decide_eq_true_eq]; exact hlen
  simp only [kDispatchOp, kDispOp2, kDispOp3, kDispOp3Ok, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h54, h55, h56, h3, h37, h5, h19, h20, h39, h53, hule,
    bne_self_eq_false, show ((1#64 : BitVec 64) != 0#64) = true from rfl, and_self]

private theorem kDispatchOp_op3_err (ctx io len : BitVec 64) (mem0 : Mem) (hlen : 1024 < len.toNat) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 3#64 len) { mem := mem0 }
    d.1 48 = 0xffffffffffffffff#64 ∧ d.1 49 = 0#64 := by
  have h54 : kBaseEnv ctx io 3#64 len 54 = 0#64 := rfl
  have h55 : kBaseEnv ctx io 3#64 len 55 = 0#64 := rfl
  have h56 : kBaseEnv ctx io 3#64 len 56 = 1#64 := rfl
  have h3 : kBaseEnv ctx io 3#64 len 3 = len := rfl
  have h37 : kBaseEnv ctx io 3#64 len 37 = 1024#64 := rfl
  have h49 : kBaseEnv ctx io 3#64 len 49 = 0#64 := rfl
  have hule : BitVec.ule len 1024#64 = false := by
    simp only [BitVec.ule, show (1024#64 : BitVec 64).toNat = 1024 from rfl, decide_eq_false_iff_not]; omega
  simp only [kDispatchOp, kDispOp2, kDispOp3, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h54, h55, h56, h3, h37, h49, hule,
    bne_self_eq_false, show ((1#64 : BitVec 64) != 0#64) = true from rfl, and_self]

private theorem kDispatchOp_op4_eval (ctx io len : BitVec 64) (mem0 : Mem) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 4#64 len) { mem := mem0 }
    let eff := shake256EffOut mem0 ctx
    (len.toNat ≤ 1024 ∧ eff.toNat ≤ 512 →
      d.1 48 = eff ∧ d.1 49 = 1#64 ∧ d.1 50 = 136#64 ∧ d.1 51 = 31#64 ∧ d.1 52 = eff ∧ d.1 53 = 0#64) ∧
    (1024 < len.toNat ∨ 512 < eff.toNat →
      d.1 48 = 0xffffffffffffffff#64 ∧ d.1 49 = 0#64) := by
  have h54 : kBaseEnv ctx io 4#64 len 54 = 0#64 := rfl
  have h55 : kBaseEnv ctx io 4#64 len 55 = 0#64 := rfl
  have h56 : kBaseEnv ctx io 4#64 len 56 = 0#64 := rfl
  have h57 : kBaseEnv ctx io 4#64 len 57 = 1#64 := rfl
  have h0 : kBaseEnv ctx io 4#64 len 0 = ctx := rfl
  have h3 : kBaseEnv ctx io 4#64 len 3 = len := rfl
  have h4 : kBaseEnv ctx io 4#64 len 4 = 0#64 := rfl
  have h5 : kBaseEnv ctx io 4#64 len 5 = 1#64 := rfl
  have h25 : kBaseEnv ctx io 4#64 len 25 = 136#64 := rfl
  have h33 : kBaseEnv ctx io 4#64 len 33 = 512#64 := rfl
  have h35 : kBaseEnv ctx io 4#64 len 35 = 864#64 := rfl
  have h37 : kBaseEnv ctx io 4#64 len 37 = 1024#64 := rfl
  have h40 : kBaseEnv ctx io 4#64 len 40 = 31#64 := rfl
  have h49 : kBaseEnv ctx io 4#64 len 49 = 0#64 := rfl
  have h53 : kBaseEnv ctx io 4#64 len 53 = 0#64 := rfl
  -- Step through kDispOp4Pre, ifNz 63, kDispOp4Check cleanly without unfolding bodies!
  have hd_eq : evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 4#64 len) { mem := mem0 } =
      evalStoreWorldStmt []
        (.pair kDispOp4Pre (.pair (.ifNz 63 (.copy 62 61) .nop) (.pair kDispOp4Check (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64)))))
        (kBaseEnv ctx io 4#64 len) { mem := mem0 } := by
    unfold kDispatchOp kDispOp2 kDispOp3 kDispOp4
    rw [evalSW_ifNz_false _ _ _ _ _ h54, evalSW_ifNz_false _ _ _ _ _ h55,
        evalSW_ifNz_false _ _ _ _ _ h56, evalSW_ifNz_true _ _ _ _ _ (by rw [h57]; decide)]
  let q1 := evalStoreWorldStmt [] kDispOp4Pre (kBaseEnv ctx io 4#64 len) { mem := mem0 }
  let q2 := evalStoreWorldStmt [] (.ifNz 63 (.copy 62 61) .nop) q1.1 q1.2
  let q3 := evalStoreWorldStmt [] kDispOp4Check q2.1 q2.2
  have hq2_62 : q2.1 62 = shake256EffOut mem0 ctx := by
    have hq1_61 : q1.1 61 = readU64 mem0 (ctx + 864#64) := by
      simp only [q1, kDispOp4Pre, evalStoreWorldStmt, updateSlot, readLoadWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h35]
    have hq1_62 : q1.1 62 = 32#64 := by
      simp only [q1, kDispOp4Pre, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hq1_63 : q1.1 63 = if (readU64 mem0 (ctx + 864#64) != 0#64) then 1#64 else 0#64 := by
      simp only [q1, kDispOp4Pre, evalStoreWorldStmt, evalScalarBinOp, updateSlot, readLoadWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h0, h4, h35]
    unfold shake256EffOut
    by_cases hreq : readU64 mem0 (ctx + 864#64) = 0#64
    · have h63z : q1.1 63 = 0#64 := by rw [hq1_63, hreq]; rfl
      have hq2eq : q2 = (q1.1, q1.2) := evalSW_ifNz_false 63 (.copy 62 61) .nop q1.1 q1.2 h63z
      rw [hq2eq, hreq]; exact hq1_62
    · have hneT : (readU64 mem0 (ctx + 864#64) != 0#64) = true := bne_iff_ne.mpr hreq
      have h63o : q1.1 63 ≠ 0#64 := by rw [hq1_63, hneT]; decide
      have hq2eq : q2 = evalStoreWorldStmt [] (.copy 62 61) q1.1 q1.2 :=
        evalSW_ifNz_true 63 (.copy 62 61) .nop q1.1 q1.2 h63o
      have hreqF : (readU64 mem0 (ctx + 864#64) == 0#64) = false := beq_false_of_ne hreq
      rw [hq2eq]; dsimp only
      rw [hreqF]
      simp only [evalStoreWorldStmt, updateSlot_eq, hq1_61, Bool.false_eq_true, ↓reduceIte]
  have hq3_pres : ∀ s, (s = 5 ∨ s = 25 ∨ s = 40 ∨ s = 49 ∨ s = 53) → q3.1 s = kBaseEnv ctx io 4#64 len s := by
    intro s hs
    have hgt : swWritesAllGt 53 (.pair kDispOp4Pre (.pair (.ifNz 63 (.copy 62 61) .nop) kDispOp4Check)) = true := by decide
    have hle : s ≤ 53 := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
    have hp := evalSW_preserves_le 53 (.pair kDispOp4Pre (.pair (.ifNz 63 (.copy 62 61) .nop) kDispOp4Check)) hgt s hle
      (kBaseEnv ctx io 4#64 len) { mem := mem0 }
    simpa [q3, q2, q1, evalStoreWorldStmt] using hp
  have hq3_62 : q3.1 62 = shake256EffOut mem0 ctx := by
    simp only [q3, kDispOp4Check, evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq2_62]
  have hq2_60 : q2.1 60 = if BitVec.ule len 1024#64 then 1#64 else 0#64 := by
    have h1 : q1.1 60 = if BitVec.ule len 1024#64 then 1#64 else 0#64 := by
      simp only [q1, kDispOp4Pre, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h3, h37]
    dsimp only [q2, evalStoreWorldStmt]; split
    · simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h1]
    · exact h1
  have hq2_33 : q2.1 33 = 512#64 := by
    have hp := evalSW_preserves_le 53 (.pair kDispOp4Pre (.ifNz 63 (.copy 62 61) .nop)) (by decide) 33 (by decide)
      (kBaseEnv ctx io 4#64 len) { mem := mem0 }
    exact (by simpa [q2, q1, evalStoreWorldStmt] using hp : q2.1 33 = kBaseEnv ctx io 4#64 len 33).trans h33
  have hq3_65 : q3.1 65 =
      (if BitVec.ule len 1024#64 then 1#64 else 0#64) &&&
      (if BitVec.ule (shake256EffOut mem0 ctx) 512#64 then 1#64 else 0#64) := by
    simp only [q3, kDispOp4Check, evalStoreWorldStmt, evalScalarBinOp, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hq2_60, hq2_62, hq2_33]
  have hd_q3 : evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io 4#64 len) { mem := mem0 } =
      evalStoreWorldStmt [] (.ifNz 65 kDispOp4Ok (.setConst 48 0xffffffffffffffff#64)) q3.1 q3.2 := by
    rw [hd_eq, evalSW_pair_eq, evalSW_pair_eq, evalSW_pair_eq]
  refine ⟨?_, ?_⟩
  · intro ⟨hlen, heff⟩
    have hu1 : BitVec.ule len 1024#64 = true := by
      simp only [BitVec.ule, show (1024#64 : BitVec 64).toNat = 1024 from rfl, decide_eq_true_eq]; exact hlen
    have hu2 : BitVec.ule (shake256EffOut mem0 ctx) 512#64 = true := by
      simp only [BitVec.ule, show (512#64 : BitVec 64).toNat = 512 from rfl, decide_eq_true_eq]; exact heff
    have h65 : q3.1 65 = 1#64 := by rw [hq3_65, hu1, hu2]; rfl
    rw [hd_q3]
    simp only [evalStoreWorldStmt, h65, show ((1#64 : BitVec 64) != 0#64) = true from rfl, ↓reduceIte,
      kDispOp4Ok, updateSlot, Nat.reduceBEq, Bool.false_eq_true,
      hq3_pres 5 (Or.inl rfl), hq3_pres 25 (Or.inr (Or.inl rfl)), hq3_pres 40 (Or.inr (Or.inr (Or.inl rfl))),
      hq3_pres 53 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h5, h25, h40, h53, hq3_62, and_self]
  · intro herr
    have h65 : q3.1 65 = 0#64 := by
      rw [hq3_65]
      rcases herr with hlen | heff
      · have hu1 : BitVec.ule len 1024#64 = false := by
          simp only [BitVec.ule, show (1024#64 : BitVec 64).toNat = 1024 from rfl, decide_eq_false_iff_not]; omega
        rw [hu1]; simp
      · have hu2 : BitVec.ule (shake256EffOut mem0 ctx) 512#64 = false := by
          simp only [BitVec.ule, show (512#64 : BitVec 64).toNat = 512 from rfl, decide_eq_false_iff_not]; omega
        rw [hu2]; simp
    rw [hd_q3]
    simp only [evalStoreWorldStmt, h65, bne_self_eq_false, ↓reduceIte, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, hq3_pres 49 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h49, and_self]

private theorem kDispatchOp_unknown (ctx io op len : BitVec 64) (mem0 : Mem)
    (h1 : op ≠ 1#64) (h2 : op ≠ 2#64) (h3 : op ≠ 3#64) (h4 : op ≠ 4#64) :
    let d := evalStoreWorldStmt [] kDispatchOp (kBaseEnv ctx io op len) { mem := mem0 }
    d.1 48 = 0xffffffffffffffd4#64 ∧ d.1 49 = 0#64 := by
  have hb1 : (op == 1#64) = false := beq_false_of_ne h1
  have hb2 : (op == 2#64) = false := beq_false_of_ne h2
  have hb3 : (op == 3#64) = false := beq_false_of_ne h3
  have hb4 : (op == 4#64) = false := beq_false_of_ne h4
  have h54 : kBaseEnv ctx io op len 54 = 0#64 := by
    change (if (op == 1#64) = true then 1#64 else 0#64) = 0#64; simp [hb1]
  have h55 : kBaseEnv ctx io op len 55 = 0#64 := by
    change (if (op == 2#64) = true then 1#64 else 0#64) = 0#64; simp [hb2]
  have h56 : kBaseEnv ctx io op len 56 = 0#64 := by
    change (if (op == 3#64) = true then 1#64 else 0#64) = 0#64; simp [hb3]
  have h57 : kBaseEnv ctx io op len 57 = 0#64 := by
    change (if (op == 4#64) = true then 1#64 else 0#64) = 0#64; simp [hb4]
  have h48 : kBaseEnv ctx io op len 48 = 0xffffffffffffffd4#64 := rfl
  have h49 : kBaseEnv ctx io op len 49 = 0#64 := rfl
  simp only [kDispatchOp, kDispOp2, kDispOp3, kDispOp4, evalStoreWorldStmt,
    h54, h55, h56, h57, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h48, h49, and_self]

/-! ### Exported Universal Machine-Byte Theorems (Directly on Verbatim 14,509-Byte x86-64 Binary) -/

/-- **Theorem (`keccakF1600_x86_bytes_perm_eq`)**:
Universal equivalence between the verbatim 14,509-byte x86-64 binary (`op = 1`) and the pure
NIST FIPS 202 24-round `keccakF1600Perm` permutation over 25 × 64-bit lanes (`θ, ρ, π, χ, ι`),
returning `200#64` under arbitrary `stackMem0` and universal `havoc`. -/
theorem keccakF1600_x86_bytes_perm_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 1#64)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 200#64 ∧
        keccakStateOfMem post.mem (init.rsi + 1024#64) =
          keccakF1600Perm (keccakStateOfMem init.mem0 init.rsi) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  rcases kDispatchOp_preserves_base_and_mem init.rdi init.rsi 1#64 init.rcx init.mem0 with ⟨hdb, hdm⟩
  rcases kDispatchOp_op1 init.rdi init.rsi init.rcx init.mem0 with ⟨hd48, hd49, hd53⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 1#64 init.rcx) { mem := init.mem0 } = d at hspec hdb hdm hd48 hd49 hd53
  have hvb := kValidBody_perm_spec d.1 { mem := init.mem0 } hdb hdisjBuf hd48 hd53
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 1#64 init.rcx init.mem0 =
      ((evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).1 48,
       (evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).2.mem) := by
    rw [hspec, hdm, evalSW_ifNz_true _ _ _ _ _ (by rw [hd49]; decide)]
  generalize hvbP : evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 } = vb at hvb hspecEq
  rw [hspecEq] at hrax hmem
  dsimp only at hrax hmem hvb
  refine ⟨steps, post, hex, hsteps, hhalt, hrax.trans hvb.1, ?_, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rw [keccakStateOfMem_of_mem_eq hmem]
  exact hvb.2

/-- **Theorem (`keccakF1600_x86_bytes_sha3_384_eq`)**:
Universal equivalence between the verbatim 14,509-byte x86-64 binary (`op = 2`, `len ≤ 1024`)
and NIST FIPS 202 `sha3_384` (rate 104, domain pad `0x06`, 48-byte digest), returning `48#64`. -/
theorem keccakF1600_x86_bytes_sha3_384_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (hlen : init.rcx.toNat ≤ 1024)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 48#64 ∧
        readBytesMem post.mem init.rsi 1024 48 =
          sha3_384 (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  rcases kDispatchOp_preserves_base_and_mem init.rdi init.rsi 2#64 init.rcx init.mem0 with ⟨hdb, hdm⟩
  rcases kDispatchOp_op2_ok init.rdi init.rsi init.rcx init.mem0 hlen with ⟨hd48, hd49, hd50, hd51, hd52, hd53⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 2#64 init.rcx) { mem := init.mem0 } = d at hspec hdb hdm hd48 hd49 hd50 hd51 hd52 hd53
  have hvb := kValidBody_sponge_spec d.1 { mem := init.mem0 } hdb hdisjBuf 104 6 48 (by decide) (by decide) (by decide)
    (by decide) hlen hd48 hd50 hd51 hd52 hd53
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 2#64 init.rcx init.mem0 =
      ((evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).1 48,
       (evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).2.mem) := by
    rw [hspec, hdm, evalSW_ifNz_true _ _ _ _ _ (by rw [hd49]; decide)]
  generalize hvbP : evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 } = vb at hvb hspecEq
  rw [hspecEq] at hrax hmem
  dsimp only at hrax hmem hvb
  refine ⟨steps, post, hex, hsteps, hhalt, hrax.trans hvb.1, ?_, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rw [readBytesMem_of_mem_eq hmem]
  exact hvb.2

/-- **Theorem (`keccakF1600_x86_bytes_sha3_384_invalid_len`)**:
Fail-closed error path on `op = 2` when `1024 < len.toNat`: returns `-1` (`0xffffffffffffffff#64`)
with ZERO memory mutation (`∀ a, post.mem a = init.mem0 a`). -/
theorem keccakF1600_x86_bytes_sha3_384_invalid_len
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 2#64)
    (hlen : 1024 < init.rcx.toNat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffff#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  have hdm := (kDispatchOp_preserves_base_and_mem init.rdi init.rsi 2#64 init.rcx init.mem0).2
  rcases kDispatchOp_op2_err init.rdi init.rsi init.rcx init.mem0 hlen with ⟨hd48, hd49⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 2#64 init.rcx) { mem := init.mem0 } = d at hspec hdm hd48 hd49
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 2#64 init.rcx init.mem0 =
      (0xffffffffffffffff#64, init.mem0) := by
    rw [hspec, hdm, evalSW_ifNz_false _ _ _ _ _ hd49]; simp only [evalStoreWorldStmt, hd48]
  rw [hspecEq] at hrax hmem
  exact ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hmax⟩

/-- **Theorem (`keccakF1600_x86_bytes_sha3_512_eq`)**:
Universal equivalence between the verbatim 14,509-byte x86-64 binary (`op = 3`, `len ≤ 1024`)
and NIST FIPS 202 `sha3_512` (rate 72, domain pad `0x06`, 64-byte digest), returning `64#64`. -/
theorem keccakF1600_x86_bytes_sha3_512_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 3#64)
    (hlen : init.rcx.toNat ≤ 1024)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 64#64 ∧
        readBytesMem post.mem init.rsi 1024 64 =
          sha3_512 (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  rcases kDispatchOp_preserves_base_and_mem init.rdi init.rsi 3#64 init.rcx init.mem0 with ⟨hdb, hdm⟩
  rcases kDispatchOp_op3_ok init.rdi init.rsi init.rcx init.mem0 hlen with ⟨hd48, hd49, hd50, hd51, hd52, hd53⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 3#64 init.rcx) { mem := init.mem0 } = d at hspec hdb hdm hd48 hd49 hd50 hd51 hd52 hd53
  have hvb := kValidBody_sponge_spec d.1 { mem := init.mem0 } hdb hdisjBuf 72 6 64 (by decide) (by decide) (by decide)
    (by decide) hlen hd48 hd50 hd51 hd52 hd53
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 3#64 init.rcx init.mem0 =
      ((evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).1 48,
       (evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).2.mem) := by
    rw [hspec, hdm, evalSW_ifNz_true _ _ _ _ _ (by rw [hd49]; decide)]
  generalize hvbP : evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 } = vb at hvb hspecEq
  rw [hspecEq] at hrax hmem
  dsimp only at hrax hmem hvb
  refine ⟨steps, post, hex, hsteps, hhalt, hrax.trans hvb.1, ?_, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rw [readBytesMem_of_mem_eq hmem]
  exact hvb.2

/-- **Theorem (`keccakF1600_x86_bytes_sha3_512_invalid_len`)**:
Fail-closed error path on `op = 3` when `1024 < len.toNat`: returns `-1` (`0xffffffffffffffff#64`)
with ZERO memory mutation. -/
theorem keccakF1600_x86_bytes_sha3_512_invalid_len
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 3#64)
    (hlen : 1024 < init.rcx.toNat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffff#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  have hdm := (kDispatchOp_preserves_base_and_mem init.rdi init.rsi 3#64 init.rcx init.mem0).2
  rcases kDispatchOp_op3_err init.rdi init.rsi init.rcx init.mem0 hlen with ⟨hd48, hd49⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 3#64 init.rcx) { mem := init.mem0 } = d at hspec hdm hd48 hd49
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 3#64 init.rcx init.mem0 =
      (0xffffffffffffffff#64, init.mem0) := by
    rw [hspec, hdm, evalSW_ifNz_false _ _ _ _ _ hd49]; simp only [evalStoreWorldStmt, hd48]
  rw [hspecEq] at hrax hmem
  exact ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hmax⟩

/-- **Theorem (`keccakF1600_x86_bytes_shake256_eq`)**:
Universal equivalence between the verbatim 14,509-byte x86-64 binary (`op = 4`, `len ≤ 1024`,
`effOut ≤ 512`) and NIST FIPS 202 `shake256` XOF (rate 136, domain pad `0x1f`, default 32 B /
max 512 B), returning `effOut`. -/
theorem keccakF1600_x86_bytes_shake256_eq
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (hlen : init.rcx.toNat ≤ 1024)
    (hout : (shake256EffOut init.mem0 init.rdi).toNat ≤ 512)
    (hdisjBuf : DisjointSpan init.rdi 1024 init.rsi 2048)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = shake256EffOut init.mem0 init.rdi ∧
        readBytesMem post.mem init.rsi 1024 (shake256EffOut init.mem0 init.rdi).toNat =
          shake256 (shake256EffOut init.mem0 init.rdi).toNat
            (readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  rcases kDispatchOp_preserves_base_and_mem init.rdi init.rsi 4#64 init.rcx init.mem0 with ⟨hdb, hdm⟩
  rcases (kDispatchOp_op4_eval init.rdi init.rsi init.rcx init.mem0).1 ⟨hlen, hout⟩ with
    ⟨hd48, hd49, hd50, hd51, hd52, hd53⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 4#64 init.rcx) { mem := init.mem0 } = d at hspec hdb hdm hd48 hd49 hd50 hd51 hd52 hd53
  have heffOfNat : shake256EffOut init.mem0 init.rdi = BitVec.ofNat 64 (shake256EffOut init.mem0 init.rdi).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [heffOfNat] at hd48 hd52
  have hvb := kValidBody_sponge_spec d.1 { mem := init.mem0 } hdb hdisjBuf 136 31
    (shake256EffOut init.mem0 init.rdi).toNat (by decide) (by decide) (by decide) hout hlen
    hd48 hd50 hd51 hd52 hd53
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 4#64 init.rcx init.mem0 =
      ((evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).1 48,
       (evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 }).2.mem) := by
    rw [hspec, hdm, evalSW_ifNz_true _ _ _ _ _ (by rw [hd49]; decide)]
  generalize hvbP : evalStoreWorldStmt [] kValidBody d.1 { mem := init.mem0 } = vb at hvb hspecEq
  rw [hspecEq] at hrax hmem
  dsimp only at hrax hmem hvb
  refine ⟨steps, post, hex, hsteps, hhalt, ?_, ?_, hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  · rw [hrax, hvb.1, ← heffOfNat]
  · rw [readBytesMem_of_mem_eq hmem]; exact hvb.2

/-- **Theorem (`keccakF1600_x86_bytes_shake256_invalid_len`)**:
Fail-closed error path on `op = 4` when `1024 < len.toNat ∨ 512 < effOut.toNat`: returns `-1`
(`0xffffffffffffffff#64`) with ZERO memory mutation. -/
theorem keccakF1600_x86_bytes_shake256_invalid_len
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hop : init.rdx = 4#64)
    (herr : 1024 < init.rcx.toNat ∨ 512 < (shake256EffOut init.mem0 init.rdi).toNat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffff#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr) ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, _, _, _, _, _, _, _, _, _, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  rw [hop] at hspec hrax hmem
  have hdm := (kDispatchOp_preserves_base_and_mem init.rdi init.rsi 4#64 init.rcx init.mem0).2
  rcases (kDispatchOp_op4_eval init.rdi init.rsi init.rcx init.mem0).2 herr with ⟨hd48, hd49⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi 4#64 init.rcx) { mem := init.mem0 } = d at hspec hdm hd48 hd49
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi 4#64 init.rcx init.mem0 =
      (0xffffffffffffffff#64, init.mem0) := by
    rw [hspec, hdm, evalSW_ifNz_false _ _ _ _ _ hd49]; simp only [evalStoreWorldStmt, hd48]
  rw [hspecEq] at hrax hmem
  exact ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hmax⟩

/-- **Theorem (`keccakF1600_x86_bytes_unknown_op_fail_closed`)**:
Fail-closed unknown-operation theorem directly on the verbatim 14,509-byte x86-64 binary:
for EVERY `op ∉ {1, 2, 3, 4}`, returns `-44` (`0xffffffffffffffd4#64`) with ZERO memory mutation! -/
theorem keccakF1600_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (h1 : init.rdx ≠ 1#64) (h2 : init.rdx ≠ 2#64) (h3 : init.rdx ≠ 3#64) (h4 : init.rdx ≠ 4#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 2456 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound keccakF1600Prog [] init ∧
        post.halted = true ∧
        post.rax = 0xffffffffffffffd4#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456 := by
  intro havoc
  rcases keccakF1600_sw_pcc_sound init writable stackLimit stackMem0 halign hstack hdisj hpre havoc with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hspec := evalKeccakProg_split init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hspec
  have hdm := (kDispatchOp_preserves_base_and_mem init.rdi init.rsi init.rdx init.rcx init.mem0).2
  rcases kDispatchOp_unknown init.rdi init.rsi init.rdx init.rcx init.mem0 h1 h2 h3 h4 with ⟨hd48, hd49⟩
  generalize hd : evalStoreWorldStmt [] kDispatchOp (kBaseEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } = d at hspec hdm hd48 hd49
  have hspecEq : evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi init.rdx init.rcx init.mem0 =
      (0xffffffffffffffd4#64, init.mem0) := by
    rw [hspec, hdm, evalSW_ifNz_false _ _ _ _ _ hd49]; simp only [evalStoreWorldStmt, hd48]
  rw [hspecEq] at hrax hmem
  exact ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-! ============================================================================
    SECTION 8: Concrete NIST FIPS 202 KAT Vectors on the Verbatim 14,509-Byte Binary
               + Constructive `NobleNonVacuous` Witnesses
    ============================================================================ -/

/-- Exact NIST FIPS 202 Keccak-f[1600](0^200) 25-lane output state (`a0 = 0xf1258f7940e1dde7`,
    ..., `a24 = 0xeaf1ff7b5ceca249`). -/
def expectedKeccakZeroPerm : KeccakState :=
  ⟨0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d, 0x8b284e056253d057,
   0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76, 0xad30a6f71b19059c, 0x30935ab7d08ffc64,
   0xeb5aa93f2317d635, 0xa9a6e6260d712103, 0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f,
   0x05e5635a21d9ae61, 0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
   0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b, 0xeaf1ff7b5ceca249⟩

/-- Kernel-verified by `rfl` (zero `native_decide`): `keccakF1600Perm keccakZero = expectedKeccakZeroPerm`. -/
theorem keccakF1600_zero_perm_kat : keccakF1600Perm keccakZero = expectedKeccakZeroPerm := rfl

private def kVecCtxAddr : BitVec 64 := 0x0000000000010000#64
private def kVecIoAddr  : BitVec 64 := 0x0000000000020000#64
private def kVecRsp0    : BitVec 64 := 0x0000000000040008#64
private def kVecRetAddr : BitVec 64 := 0x0000000000080000#64
private def kVecRanges  : List MemRange := [(kVecCtxAddr, 1024#64), (kVecIoAddr, 2048#64)]
private def kZeroMem    : Mem := fun _ => 0

private def mkKVecInit (op len : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := kVecCtxAddr
  rsi := kVecIoAddr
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
  rsp0 := kVecRsp0
  retAddr := kVecRetAddr
  mem0 := mem
  readable := kVecRanges

private theorem kVec_disjoint : DisjointSpan kVecCtxAddr 1024 kVecIoAddr 2048 := by
  intro i j hi hj h
  have h1 := congrArg BitVec.toNat h
  simp only [kVecCtxAddr, kVecIoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

private theorem kVec_stackDisjoint (op len : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkKVecInit op len mem).rsp0 4096 (mkKVecInit op len mem).readable kVecRanges := by
  dsimp only [StackMemDisjoint, mkKVecInit, kVecRanges, kVecRsp0, kVecCtxAddr, kVecIoAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem kVec_entryPreSat (op len : BitVec 64) (mem : Mem) :
    SWEntryPreSat keccakF1600EntryPre (mkKVecInit op len mem) kVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkKVecInit, kVecRanges, kVecCtxAddr, kVecIoAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [keccakF1600EntryPre] at hp
  · intro p hp; simp only [keccakF1600EntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      refine ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      refine ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [keccakF1600EntryPre] at hp
  · intro p hp; simp [keccakF1600EntryPre] at hp
  · intro p hp; simp [keccakF1600EntryPre] at hp

private def kAbcMem : Mem :=
  writeU8Bv (writeU8Bv (writeU8Bv kZeroMem (kVecIoAddr + 0#64) 0x61#8) (kVecIoAddr + 1#64) 0x62#8) (kVecIoAddr + 2#64) 0x63#8

/-- **KAT 1 (`keccakF1600_x86_bytes_nist_empty_sha3_384`)**:
Official NIST FIPS 202 `SHA3-384("")` exact 48-byte digest (`0c63a75b...58d5f004`) proved
directly on the verbatim 14,509-byte x86-64 binary (`op = 2`, `len = 0`). -/
theorem keccakF1600_x86_bytes_nist_empty_sha3_384 (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState (mkKVecInit 2#64 0#64 kZeroMem) kVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 48#64 ∧
        readBytesMem post.mem kVecIoAddr 1024 48 = expectedSha3_384Empty := by
  intro havoc
  rcases keccakF1600_x86_bytes_sha3_384_eq (mkKVecInit 2#64 0#64 kZeroMem) kVecRanges 4096 stackMem0
      rfl (by decide) kVec_disjoint (by decide) (by decide)
      (kVec_stackDisjoint 2#64 0#64 kZeroMem) (kVec_entryPreSat 2#64 0#64 kZeroMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, hdig, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨steps, post, hex, hhalt, hrax, hdig.trans sha3_384_empty_kat⟩

/-- **KAT 2 (`keccakF1600_x86_bytes_nist_empty_sha3_512`)**:
Official NIST FIPS 202 `SHA3-512("")` exact 64-byte digest (`a69f73cc...281dcd26`) proved
directly on the verbatim 14,509-byte x86-64 binary (`op = 3`, `len = 0`). -/
theorem keccakF1600_x86_bytes_nist_empty_sha3_512 (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState (mkKVecInit 3#64 0#64 kZeroMem) kVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 64#64 ∧
        readBytesMem post.mem kVecIoAddr 1024 64 = expectedSha3_512Empty := by
  intro havoc
  rcases keccakF1600_x86_bytes_sha3_512_eq (mkKVecInit 3#64 0#64 kZeroMem) kVecRanges 4096 stackMem0
      rfl (by decide) kVec_disjoint (by decide) (by decide)
      (kVec_stackDisjoint 3#64 0#64 kZeroMem) (kVec_entryPreSat 3#64 0#64 kZeroMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, hdig, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨steps, post, hex, hhalt, hrax, hdig.trans sha3_512_empty_kat⟩

/-- **KAT 3 (`keccakF1600_x86_bytes_nist_empty_shake256_32`)**:
Official NIST FIPS 202 `SHAKE256("", 32)` exact 32-byte digest (`46b9dd2b...6ed5762f`) proved
directly on the verbatim 14,509-byte x86-64 binary (`op = 4`, `len = 0`, `ctx[864] = 0` → default 32 B). -/
theorem keccakF1600_x86_bytes_nist_empty_shake256_32 (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState (mkKVecInit 4#64 0#64 kZeroMem) kVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 32#64 ∧
        readBytesMem post.mem kVecIoAddr 1024 32 = expectedShake256Empty32 := by
  intro havoc
  have heff : shake256EffOut kZeroMem kVecCtxAddr = 32#64 := rfl
  rcases keccakF1600_x86_bytes_shake256_eq (mkKVecInit 4#64 0#64 kZeroMem) kVecRanges 4096 stackMem0
      rfl (by decide) (by dsimp [mkKVecInit]; rw [heff]; decide) kVec_disjoint
      (by decide) (by decide)
      (kVec_stackDisjoint 4#64 0#64 kZeroMem) (kVec_entryPreSat 4#64 0#64 kZeroMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, hdig, _, _, _, _, _, _, _, _, _, _⟩
  dsimp [mkKVecInit] at hrax hdig
  rw [heff] at hrax hdig
  exact ⟨steps, post, hex, hhalt, hrax, hdig.trans shake256_empty_kat⟩

/-- **KAT 4 (`keccakF1600_x86_bytes_nist_abc_sha3_512`)**:
Official NIST FIPS 202 `SHA3-512("abc")` exact 64-byte digest (`b751850b...4eec53f0`) proved
directly on the verbatim 14,509-byte x86-64 binary (`op = 3`, `len = 3`, `io[0..3) = "abc"`). -/
theorem keccakF1600_x86_bytes_nist_abc_sha3_512 (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState (mkKVecInit 3#64 3#64 kAbcMem) kVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 64#64 ∧
        readBytesMem post.mem kVecIoAddr 1024 64 = expectedSha3_512Abc := by
  intro havoc
  have habc : readBytesMem kAbcMem kVecIoAddr 0 3 = [0x61, 0x62, 0x63] := rfl
  rcases keccakF1600_x86_bytes_sha3_512_eq (mkKVecInit 3#64 3#64 kAbcMem) kVecRanges 4096 stackMem0
      rfl (by decide) kVec_disjoint (by decide) (by decide)
      (kVec_stackDisjoint 3#64 3#64 kAbcMem) (kVec_entryPreSat 3#64 3#64 kAbcMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, hdig, _, _, _, _, _, _, _, _, _, _⟩
  dsimp [mkKVecInit] at hdig
  rw [habc] at hdig
  exact ⟨steps, post, hex, hhalt, hrax, hdig.trans sha3_512_abc_kat⟩

/-- **KAT 5 (`keccakF1600_x86_bytes_nist_zero_perm`)**:
Official NIST FIPS 202 `Keccak-f[1600](0^200)` exact 25-lane output state (`a0 = 0xf1258f7940e1dde7`,
..., `a24 = 0xeaf228c88c4b0ae9`) proved directly on the verbatim 14,509-byte x86-64 binary (`op = 1`). -/
theorem keccakF1600_x86_bytes_nist_zero_perm (stackMem0 : Mem) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps
          (initCallLinkState (mkKVecInit 1#64 0#64 kZeroMem) kVecRanges 4096 stackMem0) post ∧
        post.halted = true ∧
        post.rax = 200#64 ∧
        keccakStateOfMem post.mem (kVecIoAddr + 1024#64) = expectedKeccakZeroPerm := by
  intro havoc
  have hz : keccakStateOfMem kZeroMem kVecIoAddr = keccakZero := rfl
  rcases keccakF1600_x86_bytes_perm_eq (mkKVecInit 1#64 0#64 kZeroMem) kVecRanges 4096 stackMem0
      rfl kVec_disjoint (by decide) (by decide)
      (kVec_stackDisjoint 1#64 0#64 kZeroMem) (kVec_entryPreSat 1#64 0#64 kZeroMem) havoc with
    ⟨steps, post, hex, _, hhalt, hrax, hst, _, _, _, _, _, _, _, _, _, _⟩
  dsimp [mkKVecInit] at hst
  rw [hz] at hst
  exact ⟨steps, post, hex, hhalt, hrax, hst.trans keccakF1600_zero_perm_kat⟩

/-- **Theorem (`keccakF1600_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the flagship Option B
hardware theorem `keccakF1600_sw_pcc_sound` are jointly satisfiable. -/
theorem keccakF1600_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      2456 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat keccakF1600EntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkKVecInit 1#64 0#64 kZeroMem, kVecRanges, 4096)
    ⟨by decide, by decide,
     kVec_stackDisjoint 1#64 0#64 kZeroMem, kVec_entryPreSat 1#64 0#64 kZeroMem⟩

/-- **Theorem (`keccakF1600_x86_bytes_ops_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the universal Keccak-f[1600] /
SHA3-384 / SHA3-512 / SHAKE256 machine-byte theorems are jointly satisfiable. -/
theorem keccakF1600_x86_bytes_ops_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 1024 p.1.rsi 2048 ∧
      p.1.rcx.toNat ≤ 1024 ∧
      (shake256EffOut p.1.mem0 p.1.rdi).toNat ≤ 512 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      2456 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat keccakF1600EntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkKVecInit 4#64 0#64 kZeroMem, kVecRanges, 4096)
    ⟨kVec_disjoint, by decide, by dsimp [mkKVecInit]; rw [show shake256EffOut kZeroMem kVecCtxAddr = 32#64 from rfl]; decide,
     by decide, by decide,
     kVec_stackDisjoint 4#64 0#64 kZeroMem, kVec_entryPreSat 4#64 0#64 kZeroMem⟩

#noble_nonvacuous_check keccakF1600_sw_pcc_sound
#noble_nonvacuous_check keccakF1600_x86_bytes_perm_eq
#noble_nonvacuous_check keccakF1600_x86_bytes_sha3_384_eq
#noble_nonvacuous_check keccakF1600_x86_bytes_sha3_384_invalid_len
#noble_nonvacuous_check keccakF1600_x86_bytes_sha3_512_eq
#noble_nonvacuous_check keccakF1600_x86_bytes_sha3_512_invalid_len
#noble_nonvacuous_check keccakF1600_x86_bytes_shake256_eq
#noble_nonvacuous_check keccakF1600_x86_bytes_shake256_invalid_len
#noble_nonvacuous_check keccakF1600_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check keccakF1600_x86_bytes_nist_empty_sha3_384
#noble_nonvacuous_check keccakF1600_x86_bytes_nist_empty_sha3_512
#noble_nonvacuous_check keccakF1600_x86_bytes_nist_empty_shake256_32
#noble_nonvacuous_check keccakF1600_x86_bytes_nist_abc_sha3_512
#noble_nonvacuous_check keccakF1600_x86_bytes_nist_zero_perm

end NobleKeccakF1600FullByteProof
