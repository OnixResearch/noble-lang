/-
  NobleCryptoRegAllocByteProof.lean
  =================================
  Wave 15 Benchmark Finding #4 — Pure Lean 4.35 Triple-Kernel Register-Allocated
  Verbatim x86-64 Machine-Byte Proof for 4 Flagship Cryptographic Kernels
  (ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`).

  Compiled via `noble-lower compile-store-world-regalloc --canonical-linked-pcc`:
    1. `kernels/crypto/poly1305_mac.nssa` (`rfc8439_poly1305_exec`)
       - alpha_ssa_blake3 = 72a0710d0d85e0b3f594b4a6b335406c85aa2066a9b0d7b4c4ec09212e502a27
       - raw_text_blake3  = f7d637e7688214731a4f2d931cfbdbe3828b5db290abf29140e023460a1f8971
       - code: 3,198 B (vs 6,257 B baseline, -48.9%)
       - stack: 256 B (frame 208 B + 5 callee-saved + rbp, vs 1,624 B baseline, -84.2%)
       - regalloc: 119 regs allocated, 59 spilled slots (26 spill frame slots), 23 const-folded
    2. `kernels/crypto/rfc8439_ct_verify.nssa` (`rfc8439_ct_verify_exec`)
       - alpha_ssa_blake3 = 9d146e19f9f7855c56e6cff52c548c3f31cc6181abd42fd683378e56d4845a37
       - raw_text_blake3  = 34b9fec2536b7f4d53d5eb1c261acc7c128e7d485ac45eda314f34124ef3a423
       - code: 167 B (vs 436 B baseline, -61.7%)
       - stack: 16 B (frame 0 B + 2 callee-saved, vs 136 B baseline, -88.2%)
       - regalloc: 12 regs allocated, 0 spilled slots, 4 const-folded
    3. `kernels/crypto/mlkem1024_ct_select.nssa` (`mlkem1024_ct_select_exec`)
       - alpha_ssa_blake3 = cfd0d8c39eafb97b3a013ea7b4c37bbc98da0a8002cf9bb128cb38983dfbf262
       - raw_text_blake3  = d74a24766ec1e25a736198516f3892180c4687458e5831c1f0d489dc955c9183
       - code: 399 B (vs 922 B baseline, -56.7%)
       - stack: 80 B (frame 32 B + 5 callee-saved + rbp, vs 280 B baseline, -71.4%)
       - regalloc: 23 regs allocated, 3 spilled slots, 8 const-folded
    4. `kernels/crypto/ml_dsa87_verify_gate.nssa` (`ml_dsa87_verify_gate_exec`)
       - alpha_ssa_blake3 = 2da0694e96e6ef6ec25715bc4c52134d3040a44b9aa20ab3ac15a2a9c221ac02
       - raw_text_blake3  = 0b8dc8c2f5e595bc109c33db784631df8a9d0f872e272045c5faa1f3a9a36fdd
       - code: 603 B (vs 1,536 B baseline, -60.7%)
       - stack: 80 B (frame 32 B + 5 callee-saved + rbp, vs 520 B baseline, -84.6%)
       - regalloc: 40 regs allocated, 3 spilled slots, 20 const-folded

  Imports strictly read-only `X86_64StoreWorldSem` and `X86_64RegAllocLinkedSem`.
  Every theorem holds over arbitrary `(stackMem0 : Mem)` and universal `(havoc : RAHavoc)`,
  preserves ALL 6 System V AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`) + `rsp`,
  and carries constructive non-vacuity + fail-closed 1-bit tamper negative controls.
-/

import X86_64StoreWorldSem
import X86_64RegAllocLinkedSem

namespace NobleCryptoRegAllocByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem
open X86_64RegAllocSem (Gpr)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ### Helper: Deterministic 1-Bit Tamper on Chunked Machine Bytes -/

private def flipFirstChunkByte (chunks : List (List UInt8)) (idx : Nat) : List (List UInt8) :=
  match chunks with
  | [] => []
  | c :: cs => (c.set idx (c.getD idx 0 ^^^ 1)) :: cs

private def flipLastChunkByte (chunks : List (List UInt8)) : List (List UInt8) :=
  match chunks.reverse with
  | [] => []
  | c :: cs =>
    let lastIdx := c.length - 1
    ((c.set lastIdx (c.getD lastIdx 0 ^^^ 1)) :: cs).reverse

private def flipChunkByteAt (chunks : List (List UInt8)) (chunkIdx byteIdx : Nat) : List (List UInt8) :=
  match chunks[chunkIdx]? with
  | none => chunks
  | some c => chunks.set chunkIdx (c.set byteIdx (c.getD byteIdx 0 ^^^ 1))

/-! ============================================================================
    SECTION 1: Kernel 1 — `poly1305_mac.nssa` (`rfc8439_poly1305_exec`)
               3,198 B regalloc (-48.9%), 256 B stack (-84.2%), 119 regs
    ============================================================================ -/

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


def poly1305RegAllocPlan : RALinkedPlan where
  numSlots := 201
  argCount := 4
  slotLocs := [
    .spill 176, .spill 32, .spill 56, .spill 144,
    .const (0x0000000000000000#64), .const (0x0000000000000001#64), .const (0x0000000000000002#64), .const (0x0000000000000004#64),
    .const (0x0000000000000005#64), .const (0x0000000000000008#64), .const (0x000000000000000c#64), .const (0x000000000000000e#64),
    .const (0x000000000000000f#64), .const (0x0000000000000010#64), .const (0x0000000000000018#64), .const (0x000000000000001a#64),
    .const (0x000000000000001f#64), .const (0x0000000000000020#64), .const (0x0000000000000028#64), .const (0x0000000000000030#64),
    .const (0x0000000000000034#64), .const (0x0000000000000400#64), .const (0x00000000000003ff#64), .const (0x0000000003ffffff#64),
    .const (0xffffffffffffffff#64), .const (0x0ffffffc0fffffff#64), .const (0x0ffffffc0ffffffc#64), .spill 192,
    .reg .rbx, .spill 184, .spill 40, .spill 200,
    .spill 64, .spill 56, .spill 56, .spill 40,
    .spill 56, .spill 64, .spill 80, .spill 40,
    .spill 72, .spill 56, .spill 72, .spill 64,
    .spill 96, .spill 72, .spill 64, .spill 96,
    .spill 152, .spill 160, .spill 104, .spill 80,
    .spill 64, .reg .r12, .reg .r13, .spill 8,
    .spill 16, .spill 24, .spill 208, .spill 168,
    .spill 48, .reg .r15, .spill 88, .reg .r14,
    .spill 112, .reg .r8, .reg .r9, .reg .r10,
    .reg .r11, .reg .r10, .reg .r8, .reg .r8,
    .reg .r9, .reg .r10, .reg .r11, .reg .r15,
    .spill 88, .reg .r15, .reg .r8, .spill 112,
    .reg .r8, .reg .r15, .spill 112, .reg .r15,
    .reg .r9, .reg .r10, .reg .r8, .reg .r9,
    .reg .r10, .reg .r11, .reg .r15, .spill 88,
    .reg .r8, .reg .r9, .reg .r8, .reg .r9,
    .reg .r10, .reg .r11, .reg .r15, .spill 88,
    .spill 112, .reg .r9, .reg .r10, .reg .r9,
    .reg .r10, .reg .r11, .reg .r15, .spill 88,
    .spill 112, .spill 120, .reg .r10, .reg .r11,
    .reg .r10, .reg .r11, .reg .r15, .spill 88,
    .spill 112, .spill 120, .spill 128, .reg .r11,
    .reg .r15, .reg .r11, .reg .r15, .spill 88,
    .spill 112, .spill 120, .spill 128, .spill 136,
    .reg .r15, .spill 88, .reg .r15, .spill 88,
    .reg .r8, .reg .r9, .reg .r8, .reg .r9,
    .reg .r8, .reg .r9, .reg .r8, .reg .r9,
    .reg .r10, .reg .r8, .reg .r9, .reg .r8,
    .reg .r8, .reg .r8, .reg .r8, .reg .r9,
    .reg .r8, .reg .r8, .reg .r9, .reg .r10,
    .reg .r8, .reg .r9, .reg .r11, .reg .r8,
    .reg .r9, .reg .rbx, .reg .r8, .reg .r9,
    .reg .r14, .reg .r8, .reg .r9, .reg .r15,
    .reg .r8, .reg .r9, .spill 32, .reg .r12,
    .spill 40, .reg .r10, .reg .r12, .reg .r11,
    .reg .r12, .reg .r13, .reg .r10, .reg .rbx,
    .reg .r12, .reg .r13, .reg .rbx, .reg .r9,
    .reg .r8, .reg .r9, .reg .r11, .reg .rbx,
    .reg .r9, .reg .r11, .reg .r10, .reg .rbx,
    .reg .r8, .reg .r10, .reg .r11, .reg .rbx,
    .reg .r8, .reg .r11, .reg .r12, .reg .r9,
    .reg .r10, .reg .r11, .reg .rbx, .reg .r8,
    .reg .r9
  ]
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 208

def poly1305RegAllocChunks : List (List UInt8) :=
[
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbd, 0x50, 0xff, 0xff, 0xff, 0x48, 0x89, 0x75, 0xe0, 0x48],
  [0x89, 0x55, 0xc8, 0x48, 0x89, 0x8d, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x40, 0xff, 0xff, 0xff],
  [0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0xb9, 0x30, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0xc3, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x48],
  [0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xc8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x38, 0xff],
  [0xff, 0xff, 0x48, 0x8b, 0x45, 0xc8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48],
  [0x8b, 0x4d, 0xc0, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4a, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0xb9, 0x00],
  [0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0e, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x45, 0xd8, 0xe9, 0x11, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x57, 0x0b, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x48],
  [0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0xb9, 0xff, 0xff, 0xff, 0x0f, 0xfc, 0xff, 0xff],
  [0x0f, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0xb9, 0xfc, 0xff, 0xff, 0x0f, 0xfc, 0xff, 0xff, 0x0f, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45],
  [0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45],
  [0xb8, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x34, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45],
  [0xb0, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xa0],
  [0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x0e, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0],
  [0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48],
  [0x8b, 0x45, 0xc8, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xb8, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1],
  [0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0xa0, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x85, 0x68, 0xff, 0xff, 0xff, 0xb9, 0x05, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xc0, 0x45, 0x31, 0xe4, 0x45, 0x31, 0xed, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x31, 0xc0, 0x48, 0x89, 0x45],
  [0xe8, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0xb9, 0x0f, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x30, 0xff, 0xff, 0xff, 0xb9, 0x04],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x8d, 0x58, 0xff, 0xff, 0xff, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0xa8, 0x05, 0x00, 0x00, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0x31, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x48, 0x89, 0x14, 0x08],
  [0x48, 0x89, 0xd8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xd0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x85],
  [0x70, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xf9, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0xa8, 0x41, 0xbe, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x90, 0x48, 0x8b, 0x45, 0x90, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x09, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x75, 0xa8, 0xe9, 0x00, 0x00, 0x00, 0x00],
  [0x45, 0x31, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xf1, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x4c, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x0f, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc1],
  [0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0xb9, 0xff, 0x03, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xe0, 0x4c, 0x89],
  [0xd9, 0x40, 0x0f, 0xb6, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xc9, 0x4c, 0x89, 0xd2, 0x40, 0x88, 0x14, 0x08, 0x49, 0xff, 0xc0, 0xe9, 0xa5, 0xff, 0xff, 0xff, 0x4c, 0x89],
  [0xf0, 0xb9, 0x1f, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xc1, 0xba, 0x01, 0x00, 0x00, 0x00, 0x40, 0x88, 0x14, 0x08, 0x48, 0x89, 0xd8, 0x31, 0xc9],
  [0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x40, 0x0f],
  [0xb6, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49],
  [0x89, 0xc7, 0x4c, 0x89, 0xf8, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x89, 0xc0, 0xb9, 0x34, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc7, 0x4c],
  [0x89, 0xc8, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0x90, 0x48, 0x8b, 0x45, 0x90, 0xb9, 0xff],
  [0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0xb9, 0x0e, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xf8, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x45, 0x90, 0x4c, 0x89, 0xc8, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xd0, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49],
  [0x89, 0xc1, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x4d],
  [0xa8, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc5, 0x48, 0x8b, 0x45, 0xf8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0x90, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xd1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xe0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0],
  [0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x45],
  [0xf0, 0x48, 0x8b, 0x4d, 0x98, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x8d, 0x60, 0xff, 0xff, 0xff, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc7, 0x4c, 0x89],
  [0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xa8, 0x4c, 0x89, 0xc1, 0x48, 0x01],
  [0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe0, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89],
  [0xe8, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf0, 0x48],
  [0x8b, 0x4d, 0xb0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x4d, 0x98, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x90, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xf9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x8b, 0x45, 0x90, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2],
  [0x4c, 0x89, 0xd0, 0x48, 0x8b, 0x4d, 0xa8, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xe0, 0x48, 0x8b, 0x4d, 0xb8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x48, 0x8b],
  [0x4d, 0xc8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xc0],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x90, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xd9, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x45, 0x88, 0x4c, 0x89, 0xf8, 0x48, 0x8b, 0x4d, 0xa8, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x45, 0x88, 0x4c, 0x89, 0xd1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c],
  [0x89, 0xd8, 0x48, 0x8b, 0x4d, 0x90, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe0, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x4d],
  [0xb8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd8],
  [0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x90, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x88, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xf9, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x45, 0x80, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0x8b, 0x4d, 0x90, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0x80, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc7],
  [0x4c, 0x89, 0xf8, 0x48, 0x8b, 0x4d, 0x88, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0x48, 0x8b, 0x8d, 0x68, 0xff, 0xff, 0xff, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc7, 0x4c, 0x89],
  [0xe8, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xb8, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x90, 0x48, 0x8b, 0x45],
  [0xf0, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x80, 0x4c, 0x89, 0xf8],
  [0x48, 0x8b, 0x4d, 0xa8, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0x90, 0x48, 0x8b, 0x4d, 0x88, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x85, 0x78],
  [0xff, 0xff, 0xff, 0x4c, 0x89, 0xf9, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0x8b, 0x4d, 0x80, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xc0, 0xb9, 0x1a],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x4d, 0xa8, 0x48],
  [0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89],
  [0xc5, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff],
  [0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c],
  [0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xc8, 0xb9],
  [0x05, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xd1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc5, 0x48],
  [0x8b, 0x45, 0xd0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0xe9, 0x44, 0xfa, 0xff, 0xff, 0x4c, 0x89, 0xe8, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8],
  [0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc5, 0x48, 0x8b, 0x45, 0xf8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x1a, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xc1, 0x48],
  [0x01, 0xc8, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49],
  [0x89, 0xc0, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xc0, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89],
  [0xc1, 0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xe0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe0, 0xb9, 0xff],
  [0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xe0, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8],
  [0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc2, 0x4c],
  [0x89, 0xe8, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff],
  [0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49],
  [0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x48, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0],
  [0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc6, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xc9],
  [0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x1a, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0xff, 0x03, 0x48, 0x21, 0xc8, 0x49],
  [0x89, 0xc7, 0x31, 0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc1],
  [0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xe0, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc1, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0x8b, 0x45, 0xe0, 0x4c, 0x89, 0xe1],
  [0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xd8, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xc1, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x4c],
  [0x89, 0xd0, 0x4c, 0x89, 0xe1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xc1, 0x48, 0x21],
  [0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xe9, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xf0],
  [0x4c, 0x89, 0xc1, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xe1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc5, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0xc3, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xc9, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd8, 0xb9, 0x1a, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0xb9, 0x34, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xd8, 0x4c, 0x89, 0xc9, 0x48, 0x09, 0xc8],
  [0x48, 0x89, 0xc3, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xd9, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe8],
  [0xb9, 0x0e, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xd1, 0x48],
  [0x09, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0x89, 0xd9, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x08, 0x49, 0x89, 0xc3, 0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8],
  [0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd0, 0x48, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89],
  [0xc4, 0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x8b, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x34, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85],
  [0x40, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x4c, 0x89, 0xc2, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xca, 0x48, 0x89, 0x14, 0x08],
  [0xb8, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0xe9, 0x6f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89],
  [0xc2, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x48, 0x89, 0xc3],
  [0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd9, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x16, 0x00, 0x00],
  [0x00, 0x48, 0xb8, 0xdf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0xe9, 0x09, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff],
  [0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x48, 0xff, 0xff, 0xff, 0x48, 0x81, 0xc4, 0xd0, 0x00, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]

theorem poly1305_ra_validate :
    validateRALinked poly1305Prog poly1305RegAllocPlan [] poly1305RegAllocChunks = true := rfl

theorem poly1305_ra_static_stack_bound :
    raStaticStackBound poly1305RegAllocPlan poly1305Prog [] = 256 := rfl

theorem poly1305_sw_baseline_stack_bound :
    swStaticStackBound poly1305Prog [] = 1624 := rfl

theorem poly1305_ra_bytes_len :
    poly1305RegAllocChunks.flatten.length = 3198 := rfl

theorem poly1305_entry_pre_sat :
    checkSWEntryPreSat poly1305EntryPre = true := rfl

theorem poly1305_def_init :
    checkSWProgDefInit poly1305Prog = true := rfl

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

/-- **Flagship Theorem (`poly1305_ra_pcc_sound`)**:
End-to-end pure-Lean 4.35 hardware certification for the register-allocated 3,198-byte
x86-64 binary of `kernels/crypto/poly1305_mac.nssa` (256 B static stack, 119 register-allocated
slots, 23 const-folded slots, wide spills) over arbitrary `(stackMem0 : Mem)` and universal
`(havoc : RAHavoc)`, proving exact `evalStoreWorldProg poly1305Prog []` equivalence,
frame preservation, all 6 System V callee-saved GPRs (`rbx, rbp, r12..r15`) + `rsp`
preservation, and `post.peakStack ≤ 256`. -/
theorem poly1305_ra_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 256 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat poly1305EntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked poly1305RegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound poly1305Prog poly1305RegAllocPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost poly1305Prog poly1305RegAllocPlan [] init writable stackLimit post := by
  have hsafe := poly1305_prog_safe init writable hpre
  exact validateRALinked_sound
    poly1305Prog poly1305RegAllocPlan [] poly1305RegAllocChunks
    poly1305_ra_validate
    init writable stackLimit stackMem0 havoc
    ⟨halign, hstack, hdisj, hsafe.2,
     fun _ hmem => by cases hmem⟩

/-- Constructive non-vacuity witness for `poly1305_ra_pcc_sound`. -/
theorem poly1305_ra_pcc_sound_nonvacuous (stackMem0 : Mem) (havoc : RAHavoc) :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (steps : Nat) (post : RALinkedState),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 256 init.readable writable ∧
      SWEntryPreSat poly1305EntryPre init writable ∧
      ExecRALinked poly1305RegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init 256 stackMem0) post ∧
      LinkedPost poly1305Prog poly1305RegAllocPlan [] init writable 256 post := by
  obtain ⟨init, writable, halign, hdisj, hpre⟩ :=
    checkSWEntryPreSat_sound_full poly1305EntryPre 256 (by decide) poly1305_entry_pre_sat
  obtain ⟨steps, post, hexec, _, hpost⟩ :=
    poly1305_ra_pcc_sound init writable 256 stackMem0 havoc halign (Nat.le_refl 256) hdisj hpre
  exact ⟨init, writable, steps, post, halign, hdisj, hpre, hexec, hpost⟩

/-- Negative control: 1-bit tamper in prologue byte 0 of `poly1305RegAllocChunks` is rejected fail-closed. -/
theorem poly1305_ra_neg_tamper_prologue :
    validateRALinked poly1305Prog poly1305RegAllocPlan []
      (flipFirstChunkByte poly1305RegAllocChunks 0) = false := rfl

/-- Negative control: 1-bit tamper in mid-body chunk 50 of `poly1305RegAllocChunks` is rejected fail-closed. -/
theorem poly1305_ra_neg_tamper_body :
    validateRALinked poly1305Prog poly1305RegAllocPlan []
      (flipChunkByteAt poly1305RegAllocChunks 50 7) = false := rfl

/-- Negative control: 1-bit tamper in final `ret` byte of `poly1305RegAllocChunks` is rejected fail-closed. -/
theorem poly1305_ra_neg_tamper_ret :
    validateRALinked poly1305Prog poly1305RegAllocPlan []
      (flipLastChunkByte poly1305RegAllocChunks) = false := rfl

/-- Negative control: shrinking `frameBytes` below spill footprint is rejected fail-closed. -/
theorem poly1305_ra_neg_tamper_plan_frame :
    validateRALinked poly1305Prog { poly1305RegAllocPlan with frameBytes := 192 } []
      poly1305RegAllocChunks = false := rfl

/-! ============================================================================
    SECTION 2: Kernel 2 — `rfc8439_ct_verify.nssa` (`rfc8439_ct_verify_exec`)
               167 B regalloc (-61.7%), 16 B stack (-88.2%), frame=0 B, 12 regs
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST of `kernels/crypto/rfc8439_ct_verify.nssa`
(16 slots, 128 B frame, 136 B static stack, 0 callees). -/
def aeadCtVerifyProg : StoreWorldProg where
  numSlots := 16
  frameBytes := 128
  retSlot := 15
  body :=
    .pair
      (.pair
        (.pair
          (.pair (.setConst 4 0#64) (.setConst 5 8#64))
          (.pair (.setConst 6 16#64) (.setConst 7 24#64)))
        (.pair
          (.pair (.load .ram .u64 8 0 4) (.load .ram .u64 9 0 5))
          (.pair (.load .ram .u64 10 0 6) (.load .ram .u64 11 0 7))))
      (.pair
        (.pair
          (.pair (.binOp .bxor 12 8 10) (.binOp .bxor 13 9 11))
          (.pair (.binOp .bor 14 12 13) (.setConst 15 0#64)))
        (.ifNz 14
          (.pair
            (.store .ram .u64 1 4 4)
            (.pair
              (.store .ram .u64 1 5 4)
              (.setConst 15 (0xffffffffffffffdf#64))))
          .nop))

/-- Exact `StoreWorldEntryPre` for `rfc8439_ct_verify_exec`:
`%tags` (arg 0) writable 64 B, `%out` (arg 1) writable 64 B, linear `World` token. -/
def aeadCtVerifyEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 64), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true


def aeadCtVerifyRegAllocPlan : RALinkedPlan where
  numSlots := 16
  argCount := 4
  slotLocs := [
    .reg .r8, .reg .r9, .reg .r10, .reg .r11,
    .const (0x0000000000000000#64), .const (0x0000000000000008#64), .const (0x0000000000000010#64), .const (0x0000000000000018#64),
    .reg .r10, .reg .r11, .reg .rbx, .reg .r12,
    .reg .r8, .reg .r10, .reg .r11, .reg .r8
  ]
  savedRegs := [.rbx, .r12]
  frameBytes := 0

def aeadCtVerifyRegAllocChunks : List (List UInt8) :=
[
  [0x53, 0x41, 0x54, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2, 0x49, 0x89, 0xcb, 0x4c, 0x89, 0xc0, 0x31, 0xc9, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc0, 0xb9, 0x08],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x18, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xd0, 0x48, 0x89, 0xd9, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xe1, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc2],
  [0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc3, 0x45, 0x31, 0xc0, 0x4d, 0x85, 0xdb, 0x0f, 0x84, 0x28, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0x31, 0xc9, 0x31, 0xd2, 0x48],
  [0x89, 0x14, 0x08, 0x4c, 0x89, 0xc8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x49, 0xb8, 0xdf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00],
  [0x4c, 0x89, 0xc0, 0x41, 0x5c, 0x5b, 0xc3]
]

theorem aeadCtVerify_ra_validate :
    validateRALinked aeadCtVerifyProg aeadCtVerifyRegAllocPlan [] aeadCtVerifyRegAllocChunks = true := rfl

theorem aeadCtVerify_ra_static_stack_bound :
    raStaticStackBound aeadCtVerifyRegAllocPlan aeadCtVerifyProg [] = 16 := rfl

theorem aeadCtVerify_sw_baseline_stack_bound :
    swStaticStackBound aeadCtVerifyProg [] = 136 := rfl

theorem aeadCtVerify_ra_bytes_len :
    aeadCtVerifyRegAllocChunks.flatten.length = 167 := rfl

theorem aeadCtVerify_safe :
    checkStoreWorldSafe aeadCtVerifyProg [] aeadCtVerifyEntryPre = true := rfl

theorem aeadCtVerify_entry_pre_sat :
    checkSWEntryPreSat aeadCtVerifyEntryPre = true := rfl

/-- **Flagship Theorem (`aeadCtVerify_ra_pcc_sound`)**:
End-to-end pure-Lean 4.35 hardware certification for the register-allocated 167-byte
x86-64 binary of `kernels/crypto/rfc8439_ct_verify.nssa` (16 B static stack, 0 B spill frame,
12 register-allocated slots, 0 spills) over arbitrary `(stackMem0 : Mem)` and universal
`(havoc : RAHavoc)`. -/
theorem aeadCtVerify_ra_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 16 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat aeadCtVerifyEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked aeadCtVerifyRegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound aeadCtVerifyProg aeadCtVerifyRegAllocPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost aeadCtVerifyProg aeadCtVerifyRegAllocPlan [] init writable stackLimit post := by
  have hsafe := checkStoreWorldSafe_sound aeadCtVerifyProg [] aeadCtVerifyEntryPre
    aeadCtVerify_safe init writable hpre
  exact validateRALinked_sound
    aeadCtVerifyProg aeadCtVerifyRegAllocPlan [] aeadCtVerifyRegAllocChunks
    aeadCtVerify_ra_validate
    init writable stackLimit stackMem0 havoc
    ⟨halign, hstack, hdisj, hsafe.2,
     fun _ hmem => by cases hmem⟩

/-- Constructive non-vacuity witness for `aeadCtVerify_ra_pcc_sound`. -/
theorem aeadCtVerify_ra_pcc_sound_nonvacuous (stackMem0 : Mem) (havoc : RAHavoc) :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (steps : Nat) (post : RALinkedState),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 16 init.readable writable ∧
      SWEntryPreSat aeadCtVerifyEntryPre init writable ∧
      ExecRALinked aeadCtVerifyRegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init 16 stackMem0) post ∧
      LinkedPost aeadCtVerifyProg aeadCtVerifyRegAllocPlan [] init writable 16 post := by
  obtain ⟨init, writable, halign, hdisj, hpre⟩ :=
    checkSWEntryPreSat_sound_full aeadCtVerifyEntryPre 16 (by decide) aeadCtVerify_entry_pre_sat
  obtain ⟨steps, post, hexec, _, hpost⟩ :=
    aeadCtVerify_ra_pcc_sound init writable 16 stackMem0 havoc halign (Nat.le_refl 16) hdisj hpre
  exact ⟨init, writable, steps, post, halign, hdisj, hpre, hexec, hpost⟩

/-- Negative control: 1-bit tamper in prologue byte 0 of `aeadCtVerifyRegAllocChunks` is rejected fail-closed. -/
theorem aeadCtVerify_ra_neg_tamper_prologue :
    validateRALinked aeadCtVerifyProg aeadCtVerifyRegAllocPlan []
      (flipFirstChunkByte aeadCtVerifyRegAllocChunks 0) = false := rfl

/-- Negative control: 1-bit tamper in mid-body chunk 2 of `aeadCtVerifyRegAllocChunks` is rejected fail-closed. -/
theorem aeadCtVerify_ra_neg_tamper_body :
    validateRALinked aeadCtVerifyProg aeadCtVerifyRegAllocPlan []
      (flipChunkByteAt aeadCtVerifyRegAllocChunks 2 5) = false := rfl

/-- Negative control: 1-bit tamper in final `ret` byte of `aeadCtVerifyRegAllocChunks` is rejected fail-closed. -/
theorem aeadCtVerify_ra_neg_tamper_ret :
    validateRALinked aeadCtVerifyProg aeadCtVerifyRegAllocPlan []
      (flipLastChunkByte aeadCtVerifyRegAllocChunks) = false := rfl

/-- Negative control: omitting callee-saved `r12` from `savedRegs` is rejected fail-closed. -/
theorem aeadCtVerify_ra_neg_tamper_plan_saved :
    validateRALinked aeadCtVerifyProg { aeadCtVerifyRegAllocPlan with savedRegs := [.rbx] } []
      aeadCtVerifyRegAllocChunks = false := rfl

/-! ============================================================================
    SECTION 3: Kernel 3 — `mlkem1024_ct_select.nssa` (`mlkem1024_ct_select_exec`)
               399 B regalloc (-56.7%), 80 B stack (-71.4%), 23 regs
    ============================================================================ -/

private def mlkemCtSelectConsts : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 8#64))
      (.pair (.setConst 6 16#64) (.setConst 7 24#64)))
    (.pair
      (.pair (.setConst 8 32#64) (.setConst 9 40#64))
      (.pair (.setConst 10 48#64) (.setConst 11 56#64)))

private def mlkemCtSelectMask : StoreWorldStmt :=
  .pair (.binOp .eq 12 2 4) (.binOp .sub 13 4 12)

private def mlkemCtSelectLoads : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.load .ram .u64 14 0 4) (.load .ram .u64 15 0 5))
      (.pair (.load .ram .u64 16 0 6) (.load .ram .u64 17 0 7)))
    (.pair
      (.pair (.load .ram .u64 18 0 8) (.load .ram .u64 19 0 9))
      (.pair (.load .ram .u64 20 0 10) (.load .ram .u64 21 0 11)))

private def mlkemCtSelectWord0 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 22 14 18) (.binOp .band 23 22 13))
    (.pair (.binOp .bxor 24 18 23) (.store .ram .u64 1 4 24))

private def mlkemCtSelectWord1 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 25 15 19) (.binOp .band 26 25 13))
    (.pair (.binOp .bxor 27 19 26) (.store .ram .u64 1 5 27))

private def mlkemCtSelectWord2 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 28 16 20) (.binOp .band 29 28 13))
    (.pair (.binOp .bxor 30 20 29) (.store .ram .u64 1 6 30))

private def mlkemCtSelectWord3 : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bxor 31 17 21) (.binOp .band 32 31 13))
    (.pair (.binOp .bxor 33 21 32) (.store .ram .u64 1 7 33))

/-- Exact `StoreWorldProg` AST of `kernels/crypto/mlkem1024_ct_select.nssa`
(34 slots, 272 B frame, 280 B static stack, 0 callees). -/
def mlkemCtSelectProg : StoreWorldProg where
  numSlots := 34
  frameBytes := 272
  retSlot := 12
  body :=
    .pair
      (.pair (.pair mlkemCtSelectConsts mlkemCtSelectMask) mlkemCtSelectLoads)
      (.pair
        (.pair mlkemCtSelectWord0 mlkemCtSelectWord1)
        (.pair mlkemCtSelectWord2 mlkemCtSelectWord3))

/-- Exact `StoreWorldEntryPre` for `mlkem1024_ct_select_exec`:
`%keys` (arg 0) writable 128 B, `%out` (arg 1) writable 64 B, linear `World` token. -/
def mlkemCtSelectEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 128), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true


def mlkemCtSelectRegAllocPlan : RALinkedPlan where
  numSlots := 34
  argCount := 4
  slotLocs := [
    .reg .r8, .reg .r10, .reg .r9, .reg .r11,
    .const (0x0000000000000000#64), .const (0x0000000000000008#64), .const (0x0000000000000010#64), .const (0x0000000000000018#64),
    .const (0x0000000000000020#64), .const (0x0000000000000028#64), .const (0x0000000000000030#64), .const (0x0000000000000038#64),
    .reg .r11, .reg .r9, .reg .r15, .spill 8,
    .spill 16, .spill 24, .reg .rbx, .reg .r12,
    .reg .r13, .reg .r14, .reg .r8, .reg .r15,
    .reg .r8, .reg .r8, .reg .rbx, .reg .r8,
    .reg .r8, .reg .rbx, .reg .r8, .reg .r8,
    .reg .rbx, .reg .r8
  ]
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 32

def mlkemCtSelectRegAllocChunks : List (List UInt8) :=
[
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x20, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf2, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xcb, 0x4c, 0x89, 0xc8],
  [0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc3, 0x31, 0xc0, 0x4c, 0x89, 0xd9, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0x31, 0xc9, 0x48, 0x8b],
  [0x04, 0x08, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xc0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf8, 0x4c, 0x89, 0xc0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x08, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xc0, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xc0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x08, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xc0, 0xb9, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49],
  [0x89, 0xc5, 0x4c, 0x89, 0xc0, 0xb9, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xf8, 0x48, 0x89, 0xd9, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0],
  [0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc7, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xf9, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x4c, 0x89, 0xc2, 0x48, 0x89, 0x14],
  [0x08, 0x48, 0x8b, 0x45, 0xf8, 0x4c, 0x89, 0xe1, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0x48, 0x89, 0xd9],
  [0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc2, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xe9, 0x48, 0x31, 0xc8, 0x49],
  [0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xe8, 0x48, 0x89, 0xd9, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd0, 0xb9, 0x10, 0x00],
  [0x00, 0x00, 0x4c, 0x89, 0xc2, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xf1, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0xc3, 0x4c, 0x89, 0xf0, 0x48, 0x89, 0xd9, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd0, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8],
  [0x48, 0x83, 0xc4, 0x20, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]

theorem mlkemCtSelect_ra_validate :
    validateRALinked mlkemCtSelectProg mlkemCtSelectRegAllocPlan [] mlkemCtSelectRegAllocChunks = true := rfl

theorem mlkemCtSelect_ra_static_stack_bound :
    raStaticStackBound mlkemCtSelectRegAllocPlan mlkemCtSelectProg [] = 80 := rfl

theorem mlkemCtSelect_sw_baseline_stack_bound :
    swStaticStackBound mlkemCtSelectProg [] = 280 := rfl

theorem mlkemCtSelect_ra_bytes_len :
    mlkemCtSelectRegAllocChunks.flatten.length = 399 := rfl

theorem mlkemCtSelect_safe :
    checkStoreWorldSafe mlkemCtSelectProg [] mlkemCtSelectEntryPre = true := rfl

theorem mlkemCtSelect_entry_pre_sat :
    checkSWEntryPreSat mlkemCtSelectEntryPre = true := rfl

/-- **Flagship Theorem (`mlkemCtSelect_ra_pcc_sound`)**:
End-to-end pure-Lean 4.35 hardware certification for the register-allocated 399-byte
x86-64 binary of `kernels/crypto/mlkem1024_ct_select.nssa` (80 B static stack, 32 B spill frame,
23 register-allocated slots) over arbitrary `(stackMem0 : Mem)` and universal `(havoc : RAHavoc)`. -/
theorem mlkemCtSelect_ra_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 80 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkemCtSelectEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlkemCtSelectRegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound mlkemCtSelectProg mlkemCtSelectRegAllocPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost mlkemCtSelectProg mlkemCtSelectRegAllocPlan [] init writable stackLimit post := by
  have hsafe := checkStoreWorldSafe_sound mlkemCtSelectProg [] mlkemCtSelectEntryPre
    mlkemCtSelect_safe init writable hpre
  exact validateRALinked_sound
    mlkemCtSelectProg mlkemCtSelectRegAllocPlan [] mlkemCtSelectRegAllocChunks
    mlkemCtSelect_ra_validate
    init writable stackLimit stackMem0 havoc
    ⟨halign, hstack, hdisj, hsafe.2,
     fun _ hmem => by cases hmem⟩

/-- Constructive non-vacuity witness for `mlkemCtSelect_ra_pcc_sound`. -/
theorem mlkemCtSelect_ra_pcc_sound_nonvacuous (stackMem0 : Mem) (havoc : RAHavoc) :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (steps : Nat) (post : RALinkedState),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 80 init.readable writable ∧
      SWEntryPreSat mlkemCtSelectEntryPre init writable ∧
      ExecRALinked mlkemCtSelectRegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init 80 stackMem0) post ∧
      LinkedPost mlkemCtSelectProg mlkemCtSelectRegAllocPlan [] init writable 80 post := by
  obtain ⟨init, writable, halign, hdisj, hpre⟩ :=
    checkSWEntryPreSat_sound_full mlkemCtSelectEntryPre 80 (by decide) mlkemCtSelect_entry_pre_sat
  obtain ⟨steps, post, hexec, _, hpost⟩ :=
    mlkemCtSelect_ra_pcc_sound init writable 80 stackMem0 havoc halign (Nat.le_refl 80) hdisj hpre
  exact ⟨init, writable, steps, post, halign, hdisj, hpre, hexec, hpost⟩

/-- Negative control: 1-bit tamper in prologue byte 0 of `mlkemCtSelectRegAllocChunks` is rejected fail-closed. -/
theorem mlkemCtSelect_ra_neg_tamper_prologue :
    validateRALinked mlkemCtSelectProg mlkemCtSelectRegAllocPlan []
      (flipFirstChunkByte mlkemCtSelectRegAllocChunks 0) = false := rfl

/-- Negative control: 1-bit tamper in mid-body chunk 6 of `mlkemCtSelectRegAllocChunks` is rejected fail-closed. -/
theorem mlkemCtSelect_ra_neg_tamper_body :
    validateRALinked mlkemCtSelectProg mlkemCtSelectRegAllocPlan []
      (flipChunkByteAt mlkemCtSelectRegAllocChunks 6 3) = false := rfl

/-- Negative control: 1-bit tamper in final `ret` byte of `mlkemCtSelectRegAllocChunks` is rejected fail-closed. -/
theorem mlkemCtSelect_ra_neg_tamper_ret :
    validateRALinked mlkemCtSelectProg mlkemCtSelectRegAllocPlan []
      (flipLastChunkByte mlkemCtSelectRegAllocChunks) = false := rfl

/-! ============================================================================
    SECTION 4: Kernel 4 — `ml_dsa87_verify_gate.nssa` (`ml_dsa87_verify_gate_exec`)
               603 B regalloc (-60.7%), 80 B stack (-84.6%), 40 regs
    ============================================================================ -/

private def gateConsts0 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 1#64))
      (.pair (.setConst 6 8#64) (.setConst 7 16#64)))
    (.pair
      (.pair (.setConst 8 24#64) (.setConst 9 32#64))
      (.pair (.setConst 10 40#64) (.setConst 11 48#64)))

private def gateConsts1 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 12 56#64) (.setConst 13 64#64))
      (.pair (.setConst 14 72#64) (.setConst 15 80#64)))
    (.pair
      (.pair (.setConst 16 88#64) (.setConst 17 96#64))
      (.pair (.setConst 18 104#64) (.setConst 19 112#64)))

private def gateConsts2 : StoreWorldStmt :=
  .pair
    (.pair (.setConst 20 120#64) (.setConst 21 524168#64))
    (.pair (.setConst 22 75#64) (.setConst 23 55#64))

private def gateNormHint : StoreWorldStmt :=
  .pair
    (.pair (.binOp .ult 24 2 21) (.binOp .ule 25 3 22))
    (.binOp .band 26 24 25)

private def gateWord01 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 27 0 4) (.load .ram .u64 28 0 13)) (.binOp .bxor 29 27 28))
    (.pair (.pair (.load .ram .u64 30 0 6) (.load .ram .u64 31 0 14)) (.binOp .bxor 32 30 31))

private def gateWord23 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 33 0 7) (.load .ram .u64 34 0 15)) (.binOp .bxor 35 33 34))
    (.pair (.pair (.load .ram .u64 36 0 8) (.load .ram .u64 37 0 16)) (.binOp .bxor 38 36 37))

private def gateWord45 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 39 0 9) (.load .ram .u64 40 0 17)) (.binOp .bxor 41 39 40))
    (.pair (.pair (.load .ram .u64 42 0 10) (.load .ram .u64 43 0 18)) (.binOp .bxor 44 42 43))

private def gateWord67 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 45 0 11) (.load .ram .u64 46 0 19)) (.binOp .bxor 47 45 46))
    (.pair (.pair (.load .ram .u64 48 0 12) (.load .ram .u64 49 0 20)) (.binOp .bxor 50 48 49))

private def gateReduce : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .bor 51 29 32) (.binOp .bor 52 35 38))
      (.pair (.binOp .bor 53 41 44) (.binOp .bor 54 47 50)))
    (.pair
      (.pair (.binOp .bor 55 51 52) (.binOp .bor 56 53 54))
      (.binOp .bor 57 55 56))

private def gateFinalize : StoreWorldStmt :=
  .pair
    (.pair (.binOp .eq 58 57 4) (.binOp .band 59 26 58))
    (.pair
      (.pair (.store .ram .u64 1 4 59) (.binOp .sub 60 5 59))
      (.pair (.binOp .mul 61 60 23) (.binOp .sub 62 4 61)))

/-- Exact `StoreWorldProg` AST of `kernels/crypto/ml_dsa87_verify_gate.nssa`
(63 slots, 512 B frame, 520 B static stack, 0 callees). -/
def mlDsa87VerifyGateProg : StoreWorldProg where
  numSlots := 63
  frameBytes := 512
  retSlot := 62
  body :=
    .pair
      (.pair (.pair gateConsts0 gateConsts1) (.pair gateConsts2 gateNormHint))
      (.pair
        (.pair (.pair gateWord01 gateWord23) (.pair gateWord45 gateWord67))
        (.pair gateReduce gateFinalize))

/-- Exact `StoreWorldEntryPre` for `ml_dsa87_verify_gate_exec`:
`%ctilde` (arg 0) writable 128 B, `%out` (arg 1) writable 64 B, linear `World` token. -/
def mlDsa87VerifyGateEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 128), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true


def mlDsa87VerifyGateRegAllocPlan : RALinkedPlan where
  numSlots := 63
  argCount := 4
  slotLocs := [
    .reg .r8, .spill 24, .reg .r10, .reg .r11,
    .const (0x0000000000000000#64), .const (0x0000000000000001#64), .const (0x0000000000000008#64), .const (0x0000000000000010#64),
    .const (0x0000000000000018#64), .const (0x0000000000000020#64), .const (0x0000000000000028#64), .const (0x0000000000000030#64),
    .const (0x0000000000000038#64), .const (0x0000000000000040#64), .const (0x0000000000000048#64), .const (0x0000000000000050#64),
    .const (0x0000000000000058#64), .const (0x0000000000000060#64), .const (0x0000000000000068#64), .const (0x0000000000000070#64),
    .const (0x0000000000000078#64), .const (0x000000000007ff88#64), .const (0x000000000000004b#64), .const (0x0000000000000037#64),
    .reg .r9, .reg .r10, .reg .r11, .reg .r9,
    .reg .r10, .reg .rbx, .reg .r9, .reg .r10,
    .reg .r12, .reg .r9, .reg .r10, .reg .r13,
    .reg .r9, .reg .r10, .reg .r14, .reg .r9,
    .reg .r10, .reg .r15, .reg .r9, .reg .r10,
    .spill 8, .reg .r9, .reg .r10, .spill 16,
    .reg .r9, .reg .r10, .reg .r8, .reg .r9,
    .reg .r10, .reg .rbx, .reg .r12, .reg .r8,
    .reg .r9, .reg .r10, .reg .r9, .reg .r8,
    .reg .r9, .reg .r8, .reg .r9
  ]
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 32

def mlDsa87VerifyGateRegAllocChunks : List (List UInt8) :=
[
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x20, 0x49, 0x89, 0xf8, 0x48, 0x89, 0x75, 0xe8, 0x49, 0x89, 0xd2, 0x49, 0x89, 0xcb, 0x4c, 0x89],
  [0xd0, 0xb9, 0x88, 0xff, 0x07, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd8, 0xb9, 0x4b, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0x31, 0xc9, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89],
  [0xc0, 0xb9, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x08, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8],
  [0x49, 0x89, 0xc4, 0x4c, 0x89, 0xc0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89],
  [0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xc0, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9],
  [0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x49, 0x89],
  [0xc7, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c],
  [0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x4c, 0x89, 0xc0, 0xb9, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0x70],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xc0, 0xb9, 0x38, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0xb9, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x31, 0xc8, 0x49, 0x89],
  [0xc0, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xe1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xf1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xf8, 0x48, 0x8b, 0x4d, 0xf8],
  [0x48, 0x09, 0xc8, 0x48, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc0, 0x48],
  [0x89, 0xd8, 0x4c, 0x89, 0xe1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xc9, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f],
  [0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd8, 0x4c, 0x89, 0xc9, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xe8, 0x31, 0xc9, 0x4c, 0x89, 0xc2, 0x48, 0x89, 0x14],
  [0x08, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x37, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x31, 0xc0],
  [0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0x83, 0xc4, 0x20, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]

theorem mlDsa87VerifyGate_ra_validate :
    validateRALinked mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan [] mlDsa87VerifyGateRegAllocChunks = true := rfl

theorem mlDsa87VerifyGate_ra_static_stack_bound :
    raStaticStackBound mlDsa87VerifyGateRegAllocPlan mlDsa87VerifyGateProg [] = 80 := rfl

theorem mlDsa87VerifyGate_sw_baseline_stack_bound :
    swStaticStackBound mlDsa87VerifyGateProg [] = 520 := rfl

theorem mlDsa87VerifyGate_ra_bytes_len :
    mlDsa87VerifyGateRegAllocChunks.flatten.length = 603 := rfl

theorem mlDsa87VerifyGate_safe :
    checkStoreWorldSafe mlDsa87VerifyGateProg [] mlDsa87VerifyGateEntryPre = true := rfl

theorem mlDsa87VerifyGate_entry_pre_sat :
    checkSWEntryPreSat mlDsa87VerifyGateEntryPre = true := rfl

/-- **Flagship Theorem (`mlDsa87VerifyGate_ra_pcc_sound`)**:
End-to-end pure-Lean 4.35 hardware certification for the register-allocated 603-byte
x86-64 binary of `kernels/crypto/ml_dsa87_verify_gate.nssa` (80 B static stack, 32 B spill frame,
40 register-allocated slots) over arbitrary `(stackMem0 : Mem)` and universal `(havoc : RAHavoc)`. -/
theorem mlDsa87VerifyGate_ra_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 80 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87VerifyGateEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlDsa87VerifyGateRegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan [] init writable stackLimit post := by
  have hsafe := checkStoreWorldSafe_sound mlDsa87VerifyGateProg [] mlDsa87VerifyGateEntryPre
    mlDsa87VerifyGate_safe init writable hpre
  exact validateRALinked_sound
    mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan [] mlDsa87VerifyGateRegAllocChunks
    mlDsa87VerifyGate_ra_validate
    init writable stackLimit stackMem0 havoc
    ⟨halign, hstack, hdisj, hsafe.2,
     fun _ hmem => by cases hmem⟩

/-- Constructive non-vacuity witness for `mlDsa87VerifyGate_ra_pcc_sound`. -/
theorem mlDsa87VerifyGate_ra_pcc_sound_nonvacuous (stackMem0 : Mem) (havoc : RAHavoc) :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (steps : Nat) (post : RALinkedState),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 80 init.readable writable ∧
      SWEntryPreSat mlDsa87VerifyGateEntryPre init writable ∧
      ExecRALinked mlDsa87VerifyGateRegAllocChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init 80 stackMem0) post ∧
      LinkedPost mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan [] init writable 80 post := by
  obtain ⟨init, writable, halign, hdisj, hpre⟩ :=
    checkSWEntryPreSat_sound_full mlDsa87VerifyGateEntryPre 80 (by decide) mlDsa87VerifyGate_entry_pre_sat
  obtain ⟨steps, post, hexec, _, hpost⟩ :=
    mlDsa87VerifyGate_ra_pcc_sound init writable 80 stackMem0 havoc halign (Nat.le_refl 80) hdisj hpre
  exact ⟨init, writable, steps, post, halign, hdisj, hpre, hexec, hpost⟩

/-- Negative control: 1-bit tamper in prologue byte 0 of `mlDsa87VerifyGateRegAllocChunks` is rejected fail-closed. -/
theorem mlDsa87VerifyGate_ra_neg_tamper_prologue :
    validateRALinked mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan []
      (flipFirstChunkByte mlDsa87VerifyGateRegAllocChunks 0) = false := rfl

/-- Negative control: 1-bit tamper in mid-body chunk 9 of `mlDsa87VerifyGateRegAllocChunks` is rejected fail-closed. -/
theorem mlDsa87VerifyGate_ra_neg_tamper_body :
    validateRALinked mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan []
      (flipChunkByteAt mlDsa87VerifyGateRegAllocChunks 9 4) = false := rfl

/-- Negative control: 1-bit tamper in final `ret` byte of `mlDsa87VerifyGateRegAllocChunks` is rejected fail-closed. -/
theorem mlDsa87VerifyGate_ra_neg_tamper_ret :
    validateRALinked mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan []
      (flipLastChunkByte mlDsa87VerifyGateRegAllocChunks) = false := rfl

/-! ============================================================================
    SECTION 5: Combined 4-Kernel Validation & Code/Stack Reduction Summary
    ============================================================================ -/

/-- All 4 cryptographic regalloc binaries validate reflectively under `validateRALinked`
and strictly reduce both static stack bounds and machine code bytes vs stack-slot baselines. -/
theorem all_four_crypto_regalloc_validated_and_shrunk :
    validateRALinked poly1305Prog poly1305RegAllocPlan [] poly1305RegAllocChunks = true ∧
    validateRALinked aeadCtVerifyProg aeadCtVerifyRegAllocPlan [] aeadCtVerifyRegAllocChunks = true ∧
    validateRALinked mlkemCtSelectProg mlkemCtSelectRegAllocPlan [] mlkemCtSelectRegAllocChunks = true ∧
    validateRALinked mlDsa87VerifyGateProg mlDsa87VerifyGateRegAllocPlan [] mlDsa87VerifyGateRegAllocChunks = true ∧
    raStaticStackBound poly1305RegAllocPlan poly1305Prog [] < swStaticStackBound poly1305Prog [] ∧
    raStaticStackBound aeadCtVerifyRegAllocPlan aeadCtVerifyProg [] < swStaticStackBound aeadCtVerifyProg [] ∧
    raStaticStackBound mlkemCtSelectRegAllocPlan mlkemCtSelectProg [] < swStaticStackBound mlkemCtSelectProg [] ∧
    raStaticStackBound mlDsa87VerifyGateRegAllocPlan mlDsa87VerifyGateProg [] < swStaticStackBound mlDsa87VerifyGateProg [] ∧
    poly1305RegAllocChunks.flatten.length < 6257 ∧
    aeadCtVerifyRegAllocChunks.flatten.length < 436 ∧
    mlkemCtSelectRegAllocChunks.flatten.length < 922 ∧
    mlDsa87VerifyGateRegAllocChunks.flatten.length < 1536 := by
  refine ⟨poly1305_ra_validate, aeadCtVerify_ra_validate, mlkemCtSelect_ra_validate,
          mlDsa87VerifyGate_ra_validate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end NobleCryptoRegAllocByteProof

#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_validate
#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_pcc_sound
#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_pcc_sound_nonvacuous
#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_neg_tamper_prologue
#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_neg_tamper_body
#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_neg_tamper_ret
#print axioms NobleCryptoRegAllocByteProof.poly1305_ra_neg_tamper_plan_frame
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_validate
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_pcc_sound
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_pcc_sound_nonvacuous
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_neg_tamper_prologue
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_neg_tamper_body
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_neg_tamper_ret
#print axioms NobleCryptoRegAllocByteProof.aeadCtVerify_ra_neg_tamper_plan_saved
#print axioms NobleCryptoRegAllocByteProof.mlkemCtSelect_ra_validate
#print axioms NobleCryptoRegAllocByteProof.mlkemCtSelect_ra_pcc_sound
#print axioms NobleCryptoRegAllocByteProof.mlkemCtSelect_ra_pcc_sound_nonvacuous
#print axioms NobleCryptoRegAllocByteProof.mlkemCtSelect_ra_neg_tamper_prologue
#print axioms NobleCryptoRegAllocByteProof.mlkemCtSelect_ra_neg_tamper_body
#print axioms NobleCryptoRegAllocByteProof.mlkemCtSelect_ra_neg_tamper_ret
#print axioms NobleCryptoRegAllocByteProof.mlDsa87VerifyGate_ra_validate
#print axioms NobleCryptoRegAllocByteProof.mlDsa87VerifyGate_ra_pcc_sound
#print axioms NobleCryptoRegAllocByteProof.mlDsa87VerifyGate_ra_pcc_sound_nonvacuous
#print axioms NobleCryptoRegAllocByteProof.mlDsa87VerifyGate_ra_neg_tamper_prologue
#print axioms NobleCryptoRegAllocByteProof.mlDsa87VerifyGate_ra_neg_tamper_body
#print axioms NobleCryptoRegAllocByteProof.mlDsa87VerifyGate_ra_neg_tamper_ret
#print axioms NobleCryptoRegAllocByteProof.all_four_crypto_regalloc_validated_and_shrunk
