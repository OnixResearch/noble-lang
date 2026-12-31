import X86_64MemSem
import NobleAdler32SwarProof

/-!
# NobleAdler32ScalarSwarByteProof — End-to-End x86-64 Machine-Byte Refinement for Scalar SWAR Adler-32

Discharges the open boundary in `docs/SCOPE_CARD.md §4.9` for `kernels/crypto/adler32_swar.nssa`
compiled by `noble-lower compile-store-world-superopt` into the verbatim `1,183 B` (`308`-instruction)
pure-scalar x86-64 machine-code image (`BLAKE3 = 13919a941592ee17f19ca7c5d0ab617f2103072d3cb1ac3a394da89156ab9faf`):

1. **Zero Custom Decoder TCB:** All `1,183` machine bytes decode cleanly into `308` instructions via
   the trusted `X86_64MemSem.decodeProgram` (`adler32ScalarSwar_decode_and_hygiene_verified`), with
   zero SIMD, zero `div`, zero caller-heap writes, and balanced `96 B` SysV stack frame
   (`6 push` + `sub rsp, 0x30` + `add rsp, 0x30` + `6 pop` + `ret`).
2. **Unified-Stack Execution Over Trusted `X86_64MemSem.execMemInstr`:** Every non-`push`/`pop`
   instruction executes `X86_64MemSem.execMemInstr` directly; `push`/`pop` share the contiguous
   `[rsp0 - stackAlloc, rsp0)` local stack frame so `push`..`sub rsp, 48`..`[rbp - d]`..`add rsp, 48`..`pop`
   all operate on one unified stack disjoint from caller memory (`execUnifiedMemAbi_frame_preserved`).
3. **Universal End-to-End x86-64 Machine-Byte Refinement (`adler32ScalarSwar_universal_machine_byte_refinement`):**
   - For **ALL** `io, init, len : BitVec 64`, **ALL** caller memory `mem0 : Mem`, **ALL** 6 callee-saved
     initial GPRs (`rbx0, rbp0, r12_0, r13_0, r14_0, r15_0`), **ALL** `rsp0` (`96 ≤ rsp0.toNat`),
     **ALL** `retAddr`, and **ALL** `readable` frames covering `(io, len)` disjoint from the 96-byte
     stack frame:
     executing the verbatim `1,183 B` x86-64 binary halts cleanly with:
     - `post.rax = NobleAdler32SwarProof.adler32SwarAbi init bs`
       (`= NobleAdler32Avx512ByteProof.adler32AbiSpec mem0 io init len` — full RFC 1950 equivalence
       including fail-closed `len > 2^30 → -1` refusal!),
     - ALL 6 System V callee-saved GPRs preserved identically,
     - balanced `post.rsp = rsp0 + 8#64` and `post.retPc = retAddr`,
     - `memFramePreserved mem0 post.mem []` (read-only caller memory!).
4. **Constructive RFC 1950 KATs & Fail-Closed 1-Byte Tamper Negative Controls:**
   - Kernel-checked end-to-end machine execution on `""`, `"Wikipedia"`, streaming `"Wiki"+"pedia"`,
     64-byte SWAR ramp, 99-byte SWAR+scalar-tail+non-canonical-init buffer, and oversized `2^30 + 1`.
   - 1-byte tamper of SWAR multiplier `0x0008000600040002`, 1-byte tamper of refusal constant `-1`,
     1-byte opcode tamper (`decodeProgram = none`), and 1-byte-short OOB read (`= none`).

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option autoImplicit false

namespace NobleAdler32ScalarSwarByteProof

open NobleBaseDefs (Mem memFramePreserved)
open NobleMemSem (writeU8 MemRange readU64 writeU64 inRangeSpanB inAnyRangeSpanB)
open X86_64MemSem (
  Reg Reg8 OpSize AluOp ShiftSize ShiftOp ShiftCount CondCode MemAddr
  X86MemInstr DecodedMemInstr Flags MemAbiInitState MemAbiPostState MemState
  getReg64 setReg64 setReg32 getReg32 getReg8 setReg8
  localStackRange canReadCaller
  readMem8Checked readMem64Checked writeMem64Checked
  evalCond evalMemAddr aluEval execShift64 execMemInstr
  decodeProgram findInstr initMemStateFromAbiWithStack
  execMemInstr_frame_preserved)
open NobleAdler32Avx512ByteProof (
  ADLER_MOD adler32Raw adler32Mod adler32Mod_eq_raw_mod adler32InitUnpack
  adler32Spec adler32AbiSpec adler32Raw_append mod65521Fold2 mod65521Fold2_eq_mod)
open NobleAdler32SwarProof (
  packLanes4 swarMOnes swarMEven swarMOdd byteAt swarEvenLane swarOddLane
  swarEvenTotWord swarOddTotWord swarEoWWord swarBlock32Step swarBlock32_refines_adler32Raw
  swar_chunk4096_no_u32_overflow swarRunBlocks32 swarRunBlocks32_eq_adler32Raw
  adler32SwarAlgo adler32SwarAlgo_eq_adler32Mod adler32SwarAbi adler32SwarAbi_eq_adler32AbiSpec)

/-! ============================================================================
    SECTION 1: Verbatim 1,183-Byte Scalar SWAR x86-64 Machine Image
    ============================================================================ -/

private def adler32ScalarSwarBytes_c0 : List UInt8 := [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x30, 0x48, 0x89, 0x4d, 0xe0, 0x48, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0xbb, 0xff, 0x00, 0xff, 0x00, 0xff, 0x00, 0xff, 0x00, 0x49, 0xbc, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x81, 0x7d, 0xe0, 0x00, 0x00]
private def adler32ScalarSwarBytes_c1 : List UInt8 := [0x00, 0x40, 0x0f, 0x87, 0x44, 0x04, 0x00, 0x00, 0x4d, 0x89, 0xc8, 0x49, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, 0x49, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x0f, 0x93, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x49, 0x69, 0xfa, 0xf1, 0xff, 0x00, 0x00, 0x4c, 0x89, 0xc6, 0x48, 0x29, 0xfe, 0x4d, 0x89, 0xca, 0x49, 0xc1, 0xea, 0x10, 0x4d, 0x89, 0xd0, 0x49, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, 0x49, 0x81]
private def adler32ScalarSwarBytes_c2 : List UInt8 := [0xf8, 0xf1, 0xff, 0x00, 0x00, 0x0f, 0x93, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x4d, 0x69, 0xd1, 0xf1, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xc6, 0x4d, 0x29, 0xd6, 0x49, 0x89, 0xda, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0xc1, 0xe8, 0x0c, 0x48, 0x89, 0x45, 0xd8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xc9, 0x01, 0x00, 0x00, 0x31]
private def adler32ScalarSwarBytes_c3 : List UInt8 := [0xc0, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x81, 0x7d, 0xf8, 0x80, 0x00, 0x00, 0x00, 0x0f, 0x83, 0x0b, 0x01, 0x00, 0x00, 0x4d, 0x8b, 0x02, 0x4c, 0x89, 0xc7, 0x4c, 0x21, 0xdf, 0x4d, 0x89, 0xc1, 0x49, 0x31, 0xf9, 0x4c, 0x89, 0xcb, 0x48, 0xc1, 0xeb, 0x08, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xd9, 0x4c, 0x8d, 0x2c, 0x1f, 0x49, 0x6b, 0xfd, 0x03, 0x4d, 0x8b, 0x6a, 0x08, 0x4c, 0x89, 0xeb, 0x4c, 0x21]
private def adler32ScalarSwarBytes_c4 : List UInt8 := [0xdb, 0x4d, 0x89, 0xef, 0x49, 0x31, 0xdf, 0x4d, 0x89, 0xfd, 0x49, 0xc1, 0xed, 0x08, 0x49, 0x01, 0xd8, 0x4d, 0x01, 0xe9, 0x4e, 0x8d, 0x3c, 0x2b, 0x4b, 0x8d, 0x1c, 0x3f, 0x48, 0x01, 0xdf, 0x4d, 0x8b, 0x6a, 0x10, 0x4c, 0x89, 0xeb, 0x4c, 0x21, 0xdb, 0x4d, 0x89, 0xef, 0x49, 0x31, 0xdf, 0x4d, 0x89, 0xfd, 0x49, 0xc1, 0xed, 0x08, 0x49, 0x01, 0xd8, 0x4d, 0x01, 0xe9, 0x4e, 0x8d, 0x3c, 0x2b]
private def adler32ScalarSwarBytes_c5 : List UInt8 := [0x4c, 0x01, 0xff, 0x49, 0x8b, 0x5a, 0x18, 0x49, 0x89, 0xdd, 0x4d, 0x21, 0xdd, 0x49, 0x89, 0xdf, 0x4d, 0x31, 0xef, 0x4c, 0x89, 0xfb, 0x48, 0xc1, 0xeb, 0x08, 0x4d, 0x01, 0xe8, 0x49, 0x01, 0xd9, 0x4b, 0x8d, 0x1c, 0x08, 0x49, 0x89, 0xdd, 0x4d, 0x0f, 0xaf, 0xec, 0x4d, 0x89, 0xef, 0x49, 0xc1, 0xef, 0x30, 0x48, 0x89, 0xfb, 0x49, 0x0f, 0xaf, 0xdc, 0x49, 0x89, 0xdd, 0x49, 0xc1, 0xed, 0x30]
private def adler32ScalarSwarBytes_c6 : List UInt8 := [0x4c, 0x89, 0xc7, 0x48, 0xb9, 0x02, 0x00, 0x04, 0x00, 0x06, 0x00, 0x08, 0x00, 0x48, 0x0f, 0xaf, 0xf9, 0x4d, 0x89, 0xc8, 0x48, 0xb9, 0x01, 0x00, 0x03, 0x00, 0x05, 0x00, 0x07, 0x00, 0x4c, 0x0f, 0xaf, 0xc1, 0x4e, 0x8d, 0x0c, 0x07, 0x4c, 0x89, 0xcb, 0x48, 0xc1, 0xeb, 0x30, 0x49, 0x89, 0xf1, 0x49, 0xc1, 0xe1, 0x05, 0x4c, 0x89, 0xef, 0x48, 0xc1, 0xe7, 0x03, 0x4f, 0x8d, 0x04, 0x0e, 0x4d]
private def adler32ScalarSwarBytes_c7 : List UInt8 := [0x8d, 0x0c, 0x38, 0x4d, 0x8d, 0x34, 0x19, 0x4c, 0x01, 0xfe, 0x49, 0x83, 0xc2, 0x20, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0xe9, 0xe7, 0xfe, 0xff, 0xff, 0x48, 0x89, 0xf7, 0x48, 0x81, 0xe7, 0xff, 0xff, 0x00, 0x00, 0x49, 0x89, 0xf0, 0x49, 0xc1, 0xe8, 0x10, 0x4d, 0x6b, 0xc8, 0x0f, 0x4e, 0x8d, 0x04, 0x0f, 0x4c, 0x89, 0xc3, 0x48, 0x81, 0xe3, 0xff, 0xff, 0x00]
private def adler32ScalarSwarBytes_c8 : List UInt8 := [0x00, 0x4d, 0x89, 0xc1, 0x49, 0xc1, 0xe9, 0x10, 0x49, 0x6b, 0xf9, 0x0f, 0x4c, 0x8d, 0x04, 0x3b, 0x49, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x0f, 0x93, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x49, 0x69, 0xf9, 0xf1, 0xff, 0x00, 0x00, 0x4c, 0x89, 0xc6, 0x48, 0x29, 0xfe, 0x4c, 0x89, 0xf7, 0x48, 0x81, 0xe7, 0xff, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xf0, 0x49, 0xc1, 0xe8, 0x10, 0x4d, 0x6b, 0xc8, 0x0f]
private def adler32ScalarSwarBytes_c9 : List UInt8 := [0x4e, 0x8d, 0x04, 0x0f, 0x4c, 0x89, 0xc3, 0x48, 0x81, 0xe3, 0xff, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xc1, 0x49, 0xc1, 0xe9, 0x10, 0x49, 0x6b, 0xf9, 0x0f, 0x4c, 0x8d, 0x04, 0x3b, 0x49, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x0f, 0x93, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x49, 0x69, 0xf9, 0xf1, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xc6, 0x49, 0x29, 0xfe, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0xff, 0xc0, 0x48]
private def adler32ScalarSwarBytes_c10 : List UInt8 := [0x89, 0x45, 0xe8, 0xe9, 0x26, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x81, 0xe0, 0xff, 0x0f, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe8, 0x48, 0xc1, 0xe8, 0x05, 0x48, 0x89, 0x45, 0xe0, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x0b, 0x01, 0x00, 0x00, 0x4d, 0x8b, 0x02, 0x4c, 0x89, 0xc7, 0x4c, 0x21, 0xdf, 0x4d]
private def adler32ScalarSwarBytes_c11 : List UInt8 := [0x89, 0xc1, 0x49, 0x31, 0xf9, 0x4c, 0x89, 0xcb, 0x48, 0xc1, 0xeb, 0x08, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xd9, 0x4c, 0x8d, 0x2c, 0x1f, 0x49, 0x6b, 0xfd, 0x03, 0x4d, 0x8b, 0x6a, 0x08, 0x4c, 0x89, 0xeb, 0x4c, 0x21, 0xdb, 0x4d, 0x89, 0xef, 0x49, 0x31, 0xdf, 0x4d, 0x89, 0xfd, 0x49, 0xc1, 0xed, 0x08, 0x49, 0x01, 0xd8, 0x4d, 0x01, 0xe9, 0x4e, 0x8d, 0x3c, 0x2b, 0x4b, 0x8d, 0x1c, 0x3f, 0x48]
private def adler32ScalarSwarBytes_c12 : List UInt8 := [0x01, 0xdf, 0x4d, 0x8b, 0x6a, 0x10, 0x4c, 0x89, 0xeb, 0x4c, 0x21, 0xdb, 0x4d, 0x89, 0xef, 0x49, 0x31, 0xdf, 0x4d, 0x89, 0xfd, 0x49, 0xc1, 0xed, 0x08, 0x49, 0x01, 0xd8, 0x4d, 0x01, 0xe9, 0x4e, 0x8d, 0x3c, 0x2b, 0x4c, 0x01, 0xff, 0x49, 0x8b, 0x5a, 0x18, 0x49, 0x89, 0xdd, 0x4d, 0x21, 0xdd, 0x49, 0x89, 0xdf, 0x4d, 0x31, 0xef, 0x4c, 0x89, 0xfb, 0x48, 0xc1, 0xeb, 0x08, 0x4d, 0x01, 0xe8]
private def adler32ScalarSwarBytes_c13 : List UInt8 := [0x49, 0x01, 0xd9, 0x4b, 0x8d, 0x1c, 0x08, 0x49, 0x89, 0xdd, 0x4d, 0x0f, 0xaf, 0xec, 0x4d, 0x89, 0xef, 0x49, 0xc1, 0xef, 0x30, 0x48, 0x89, 0xfb, 0x49, 0x0f, 0xaf, 0xdc, 0x49, 0x89, 0xdd, 0x49, 0xc1, 0xed, 0x30, 0x4c, 0x89, 0xc7, 0x48, 0xb9, 0x02, 0x00, 0x04, 0x00, 0x06, 0x00, 0x08, 0x00, 0x48, 0x0f, 0xaf, 0xf9, 0x4d, 0x89, 0xc8, 0x48, 0xb9, 0x01, 0x00, 0x03, 0x00, 0x05, 0x00, 0x07]
private def adler32ScalarSwarBytes_c14 : List UInt8 := [0x00, 0x4c, 0x0f, 0xaf, 0xc1, 0x4e, 0x8d, 0x0c, 0x07, 0x4c, 0x89, 0xcb, 0x48, 0xc1, 0xeb, 0x30, 0x49, 0x89, 0xf1, 0x49, 0xc1, 0xe1, 0x05, 0x4c, 0x89, 0xef, 0x48, 0xc1, 0xe7, 0x03, 0x4f, 0x8d, 0x04, 0x0e, 0x4d, 0x8d, 0x0c, 0x38, 0x4d, 0x8d, 0x34, 0x19, 0x4c, 0x01, 0xfe, 0x49, 0x83, 0xc2, 0x20, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0xe9, 0xe4, 0xfe, 0xff]
private def adler32ScalarSwarBytes_c15 : List UInt8 := [0xff, 0x4c, 0x8b, 0x5d, 0xe8, 0x49, 0x83, 0xe3, 0x1f, 0x45, 0x31, 0xc9, 0x4d, 0x39, 0xd9, 0x73, 0x10, 0x47, 0x0f, 0xb6, 0x04, 0x0a, 0x4c, 0x01, 0xc6, 0x49, 0x01, 0xf6, 0x49, 0xff, 0xc1, 0xeb, 0xeb, 0x49, 0x89, 0xf2, 0x49, 0x81, 0xe2, 0xff, 0xff, 0x00, 0x00, 0x49, 0x89, 0xf0, 0x49, 0xc1, 0xe8, 0x10, 0x4d, 0x6b, 0xc8, 0x0f, 0x4f, 0x8d, 0x04, 0x0a, 0x4d, 0x89, 0xc3, 0x49, 0x81, 0xe3]
private def adler32ScalarSwarBytes_c16 : List UInt8 := [0xff, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xc1, 0x49, 0xc1, 0xe9, 0x10, 0x4d, 0x6b, 0xd1, 0x0f, 0x4f, 0x8d, 0x04, 0x13, 0x49, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x0f, 0x93, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x4d, 0x69, 0xd1, 0xf1, 0xff, 0x00, 0x00, 0x4c, 0x89, 0xc6, 0x4c, 0x29, 0xd6, 0x4d, 0x89, 0xf2, 0x49, 0x81, 0xe2, 0xff, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xf0, 0x49, 0xc1, 0xe8, 0x10, 0x4d]
private def adler32ScalarSwarBytes_c17 : List UInt8 := [0x6b, 0xc8, 0x0f, 0x4f, 0x8d, 0x04, 0x0a, 0x4d, 0x89, 0xc3, 0x49, 0x81, 0xe3, 0xff, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xc1, 0x49, 0xc1, 0xe9, 0x10, 0x4d, 0x6b, 0xd1, 0x0f, 0x4f, 0x8d, 0x04, 0x13, 0x49, 0x81, 0xf8, 0xf1, 0xff, 0x00, 0x00, 0x0f, 0x93, 0xc0, 0x44, 0x0f, 0xb6, 0xc8, 0x4d, 0x69, 0xd1, 0xf1, 0xff, 0x00, 0x00, 0x4d, 0x89, 0xc6, 0x4d, 0x29, 0xd6, 0x4d, 0x89, 0xf0, 0x49, 0xc1]
private def adler32ScalarSwarBytes_c18 : List UInt8 := [0xe0, 0x10, 0x4c, 0x89, 0xc0, 0x48, 0x09, 0xf0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x83, 0xc4, 0x30, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]

/-- Verbatim `1,183 B` pure-scalar x86-64 machine code emitted by
    `noble-lower compile-store-world-superopt kernels/crypto/adler32_swar.nssa`. -/
def adler32ScalarSwarBytes : List UInt8 :=
  adler32ScalarSwarBytes_c0 ++ adler32ScalarSwarBytes_c1 ++ adler32ScalarSwarBytes_c2 ++
  adler32ScalarSwarBytes_c3 ++ adler32ScalarSwarBytes_c4 ++ adler32ScalarSwarBytes_c5 ++
  adler32ScalarSwarBytes_c6 ++ adler32ScalarSwarBytes_c7 ++ adler32ScalarSwarBytes_c8 ++
  adler32ScalarSwarBytes_c9 ++ adler32ScalarSwarBytes_c10 ++ adler32ScalarSwarBytes_c11 ++
  adler32ScalarSwarBytes_c12 ++ adler32ScalarSwarBytes_c13 ++ adler32ScalarSwarBytes_c14 ++
  adler32ScalarSwarBytes_c15 ++ adler32ScalarSwarBytes_c16 ++ adler32ScalarSwarBytes_c17 ++
  adler32ScalarSwarBytes_c18

/-! ============================================================================
    SECTION 2: Unified-Stack Execution Directly Over `X86_64MemSem.execMemInstr`
    ============================================================================ -/

/-- Execute one `X86_64MemSem.X86MemInstr` using a unified contiguous local stack frame
    `[rsp0 - stackAlloc, rsp0)` for both `push`/`pop` and `sub rsp`/`add rsp` spill slots.
    EVERY non-`push`/`pop` instruction delegates directly to `X86_64MemSem.execMemInstr`! -/
@[simp] def execUnifiedInstr (st : MemState) (ins : X86MemInstr) : Option MemState :=
  match ins with
  | .push src =>
      if !st.rspDirty && st.stack.isEmpty && Nat.ble (st.stackAlloc + 8) 4096 then
        let newRsp := st.rsp - 8#64
        some { st with
          rsp        := newRsp
          stackMem   := writeU64 st.stackMem newRsp (getReg64 st src)
          stackAlloc := st.stackAlloc + 8 }
      else none
  | .pop dst =>
      if !st.rspDirty && st.stack.isEmpty && Nat.ble 8 st.stackAlloc then
        let v := readU64 st.stackMem st.rsp
        let st1 := { st with rsp := st.rsp + 8#64, stackAlloc := st.stackAlloc - 8 }
        some (setReg64 st1 dst v)
      else none
  | other => execMemInstr st other

/-- Fuel-bounded execution loop over `X86_64MemSem.decodeProgram` output using `execUnifiedInstr`. -/
def execUnifiedLoop :
    Nat → List DecodedMemInstr → Nat → BitVec 64 → MemState → Option MemAbiPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
                some { rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                       r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                       rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem }
              else none
          | .jmp tgt =>
              execUnifiedLoop fuel prog tgt retAddr st
          | .jcc cc tgt =>
              match evalCond cc st.flags with
              | some true  => execUnifiedLoop fuel prog tgt retAddr st
              | some false => execUnifiedLoop fuel prog di.nextPc retAddr st
              | none       => none
          | ins =>
              match execUnifiedInstr st ins with
              | none     => none
              | some st' => execUnifiedLoop fuel prog di.nextPc retAddr st'

/-- Top-level System V AMD64 machine-byte entry point over `X86_64MemSem.decodeProgram`. -/
def execUnifiedMemAbi (bs : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) (stackMem0 : Mem) : Option MemAbiPostState :=
  match decodeProgram bs with
  | none      => none
  | some prog =>
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack writable stackMem0 init)

/-- Universal caller-memory frame preservation for `execUnifiedInstr`. -/
private theorem execUnifiedInstr_mem_frame (st st' : MemState) (ins : X86MemInstr)
    (h : execUnifiedInstr st ins = some st') :
    memFramePreserved st.mem st'.mem st.writable ∧ st'.writable = st.writable := by
  unfold execUnifiedInstr at h
  split at h
  · split at h
    · cases h; exact ⟨fun _ _ => rfl, rfl⟩
    · cases h
  · split at h
    · cases h
      rename_i dst _
      exact ⟨fun _ _ => by cases dst <;> rfl, by cases dst <;> rfl⟩
    · cases h
  · exact execMemInstr_frame_preserved st st' _ h

private theorem execUnifiedLoop_frame_aux (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (st : MemState) (post : MemAbiPostState),
      execUnifiedLoop fuel prog pc retAddr st = some post →
      memFramePreserved st.mem post.mem st.writable := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
      intro pc st post h
      unfold execUnifiedLoop at h
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some di =>
          rw [hfind] at h; dsimp only at h
          split at h
          · split at h
            · cases h; exact fun _ _ => rfl
            · cases h
          · exact ih _ st post h
          · split at h
            · exact ih _ st post h
            · exact ih _ st post h
            · cases h
          · cases hstep : execUnifiedInstr st _ with
            | none => rw [hstep] at h; cases h
            | some st' =>
                rw [hstep] at h
                have ⟨hfr1, hwr⟩ := execUnifiedInstr_mem_frame st st' _ hstep
                have hfr2 := ih di.nextPc st' post h
                rw [hwr] at hfr2
                exact fun addr hno => (hfr2 addr hno).trans (hfr1 addr hno)

/-- **Universal Caller-Memory Frame Preservation (`execUnifiedMemAbi_frame_preserved`)**:
    For ANY byte image `bs`, ANY `writable` list, ANY fuel, ANY `init`, and ANY `stackMem0`,
    every address outside `writable` is preserved identically! -/
theorem execUnifiedMemAbi_frame_preserved (bs : List UInt8) (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem) (post : MemAbiPostState)
    (h : execUnifiedMemAbi bs writable fuel init stackMem0 = some post) :
    memFramePreserved init.mem0 post.mem writable := by
  unfold execUnifiedMemAbi at h
  cases hdec : decodeProgram bs with
  | none => rw [hdec] at h; cases h
  | some prog =>
      rw [hdec] at h
      exact execUnifiedLoop_frame_aux prog init.retAddr fuel 0 _ post h

/-! ### Straight-Line Block Checking & Composition (Flat-Stack `nanoda_bin` Architecture) -/

private def isControlMemInstr : X86MemInstr → Bool
  | .ret     => true
  | .jmp _   => true
  | .jcc _ _ => true
  | _        => false

/-- Execute a straight-line list of non-control `X86MemInstr`s. -/
private def execStraight : List X86MemInstr → MemState → Option MemState
  | [], st => some st
  | ins :: rest, st =>
      match execUnifiedInstr st ins with
      | none     => none
      | some st' => execStraight rest st'

private theorem execStraight_cons (x : X86MemInstr) (xs : List X86MemInstr) (st : MemState) :
    execStraight (x :: xs) st =
      match execUnifiedInstr st x with
      | none     => none
      | some st1 => execStraight xs st1 := rfl

private theorem execStraight_append (xs ys : List X86MemInstr) (st : MemState) :
    execStraight (xs ++ ys) st =
      match execStraight xs st with
      | none     => none
      | some st1 => execStraight ys st1 := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execStraight]
      cases execUnifiedInstr st x with
      | none     => rfl
      | some st1 => exact ih st1

private theorem execUnifiedLoop_step_nonctrl (fuel : Nat) (prog : List DecodedMemInstr)
    (pc : Nat) (retAddr : BitVec 64) (st st1 : MemState) (di : DecodedMemInstr)
    (hfind : findInstr prog pc = some di)
    (hNotCtrl : isControlMemInstr di.instr = false)
    (hstep : execUnifiedInstr st di.instr = some st1) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      execUnifiedLoop fuel prog di.nextPc retAddr st1 := by
  cases di with
  | mk off next ins =>
      simp only at hNotCtrl hstep
      generalize hR : execUnifiedLoop fuel prog next retAddr st1 = rhs
      unfold execUnifiedLoop
      rw [hfind]
      dsimp only
      split
      · cases hNotCtrl
      · cases hNotCtrl
      · cases hNotCtrl
      · rw [hstep]; dsimp only; exact hR

/-- Verify that `prog` contains the exact non-control instruction sequence `instrs` chained
    contiguously from `pc` to `pcEnd`. -/
private def checkStraightBlock (prog : List DecodedMemInstr) :
    Nat → Nat → List X86MemInstr → Bool
  | pc, pcEnd, [] => pc == pcEnd
  | pc, pcEnd, ins :: rest =>
      match findInstr prog pc with
      | none => false
      | some di =>
          !isControlMemInstr di.instr &&
          di.instr == ins &&
          checkStraightBlock prog di.nextPc pcEnd rest

private theorem execUnifiedLoop_of_straight_block (prog : List DecodedMemInstr)
    (retAddr : BitVec 64) :
    ∀ (instrs : List X86MemInstr) (pc pcEnd fuel : Nat) (st st' : MemState),
      checkStraightBlock prog pc pcEnd instrs = true →
      execStraight instrs st = some st' →
      execUnifiedLoop (instrs.length + fuel) prog pc retAddr st =
        execUnifiedLoop fuel prog pcEnd retAddr st' := by
  intro instrs
  induction instrs with
  | nil =>
      intro pc pcEnd fuel st st' hchk hst
      simp only [checkStraightBlock, beq_iff_eq] at hchk
      simp only [execStraight, Option.some.injEq] at hst
      subst hchk hst
      simp
  | cons ins rest ih =>
      intro pc pcEnd fuel st st' hchk hst
      unfold checkStraightBlock at hchk
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at hchk; cases hchk
      | some di =>
          rw [hfind] at hchk
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨hNotCtrl, hInsEq⟩, hRestChk⟩
          unfold execStraight at hst
          cases hstep : execUnifiedInstr st ins with
          | none => rw [hstep] at hst; cases hst
          | some st1 =>
              rw [hstep] at hst
              have hlen : (ins :: rest).length + fuel = (rest.length + fuel) + 1 := by
                simp only [List.length_cons]; omega
              rw [hlen, execUnifiedLoop_step_nonctrl (rest.length + fuel) prog pc retAddr st st1 di
                    hfind hNotCtrl (hInsEq.symm ▸ hstep)]
              exact ih di.nextPc pcEnd fuel st1 st' hRestChk hst

private theorem execUnifiedLoop_fuel_mono (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (f1 f2 pc : Nat) (st : MemState) (post : MemAbiPostState),
      f1 ≤ f2 →
      execUnifiedLoop f1 prog pc retAddr st = some post →
      execUnifiedLoop f2 prog pc retAddr st = some post := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f1 ih =>
      intro f2 pc st post hle h
      cases f2 with
      | zero => omega
      | succ f2 =>
          unfold execUnifiedLoop at h ⊢
          cases hfind : findInstr prog pc with
          | none => rw [hfind] at h; cases h
          | some di =>
              rw [hfind] at h
              dsimp only at h ⊢
              revert h
              split
              · intro h; exact h
              · intro h; exact ih f2 _ st post (by omega) h
              · intro h
                cases hc : evalCond _ st.flags with
                | none => rw [hc] at h; cases h
                | some b =>
                    rw [hc] at h; cases b
                    · exact ih f2 di.nextPc st post (by omega) h
                    · exact ih f2 _ st post (by omega) h
              · intro h
                cases hs : execUnifiedInstr st _ with
                | none => rw [hs] at h; cases h
                | some st' => rw [hs] at h; exact ih f2 di.nextPc st' post (by omega) h

/-! ============================================================================
    SECTION 3: Exact Decoded Basic Blocks & Decode/Hygiene Verification
    ============================================================================ -/

private def blkPrologue : List X86MemInstr := [
  .push .rbx, .push .r12, .push .r13, .push .r14, .push .r15, .push .rbp,
  .movRR .w64 .rbp .rsp,
  .aluRI .w64 .sub .rsp 0x30#64,
  .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rcx,
  .movRR .w64 .rbx .rsi,
  .movRR .w64 .r9 .rdx,
  .movImm .w64 .r11 0x00ff00ff00ff00ff#64,
  .movImm .w64 .r12 0x0001000100010001#64,
  .movImm .w64 .rax 0xffffffffffffffff#64,
  .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax,
  .aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } 0x40000000#64
]

private def blkInitUnpackPure : List X86MemInstr := [
  .movRR .w64 .r8 .r9,
  .aluRI .w64 .and .r8 0xffff#64,
  .aluRI .w64 .cmp .r8 0xfff1#64,
  .setcc .ae (.lo .rax),
  .movzx8 .r10 (.lo .rax),
  .imul3 .w64 .rdi .r10 0xfff1#64,
  .movRR .w64 .rsi .r8,
  .aluRR .w64 .sub .rsi .rdi,
  .movRR .w64 .r10 .r9,
  .shift .w64 .shr .r10 (.imm 16),
  .movRR .w64 .r8 .r10,
  .aluRI .w64 .and .r8 0xffff#64,
  .aluRI .w64 .cmp .r8 0xfff1#64,
  .setcc .ae (.lo .rax),
  .movzx8 .r9 (.lo .rax),
  .imul3 .w64 .r10 .r9 0xfff1#64,
  .movRR .w64 .r14 .r8,
  .aluRR .w64 .sub .r14 .r10,
  .movRR .w64 .r10 .rbx
]

private def blkInitChunks : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 },
  .shift .w64 .shr .rax (.imm 12),
  .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffd8#64 } .rax,
  .aluRR .w32 .xor .rax .rax,
  .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe8#64 } .rax
]

private def blkOuterCmp : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffe8#64 },
  .load .w64 .rcx { base := some .rbp, index := none, disp := some 0xffffffffffffffd8#64 },
  .aluRR .w64 .cmp .rax .rcx
]

private def blkInnerInit : List X86MemInstr := [
  .aluRR .w32 .xor .rax .rax,
  .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rax
]

private def blkInnerCmp : List X86MemInstr := [
  .aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } 0x80#64
]

private def blkSwarW0Pure : List X86MemInstr := [
  .movRR .w64 .rdi .r8,
  .aluRR .w64 .and .rdi .r11,
  .movRR .w64 .r9 .r8,
  .aluRR .w64 .xor .r9 .rdi,
  .movRR .w64 .rbx .r9,
  .shift .w64 .shr .rbx (.imm 8),
  .movRR .w64 .r8 .rdi,
  .movRR .w64 .r9 .rbx,
  .lea .w64 .r13 { base := some .rdi, index := some (.rbx, 0), disp := none },
  .imul3 .w64 .rdi .r13 3#64
]

private def blkSwarW1Pure : List X86MemInstr := [
  .movRR .w64 .rbx .r13,
  .aluRR .w64 .and .rbx .r11,
  .movRR .w64 .r15 .r13,
  .aluRR .w64 .xor .r15 .rbx,
  .movRR .w64 .r13 .r15,
  .shift .w64 .shr .r13 (.imm 8),
  .aluRR .w64 .add .r8 .rbx,
  .aluRR .w64 .add .r9 .r13,
  .lea .w64 .r15 { base := some .rbx, index := some (.r13, 0), disp := none },
  .lea .w64 .rbx { base := some .r15, index := some (.r15, 0), disp := none },
  .aluRR .w64 .add .rdi .rbx
]

private def blkSwarW2Pure : List X86MemInstr := [
  .movRR .w64 .rbx .r13,
  .aluRR .w64 .and .rbx .r11,
  .movRR .w64 .r15 .r13,
  .aluRR .w64 .xor .r15 .rbx,
  .movRR .w64 .r13 .r15,
  .shift .w64 .shr .r13 (.imm 8),
  .aluRR .w64 .add .r8 .rbx,
  .aluRR .w64 .add .r9 .r13,
  .lea .w64 .r15 { base := some .rbx, index := some (.r13, 0), disp := none },
  .aluRR .w64 .add .rdi .r15
]

private def blkSwarW3Pure : List X86MemInstr := [
  .movRR .w64 .r13 .rbx,
  .aluRR .w64 .and .r13 .r11,
  .movRR .w64 .r15 .rbx,
  .aluRR .w64 .xor .r15 .r13,
  .movRR .w64 .rbx .r15,
  .shift .w64 .shr .rbx (.imm 8),
  .aluRR .w64 .add .r8 .r13,
  .aluRR .w64 .add .r9 .rbx
]

private def blkSwarCombPure : List X86MemInstr := [
  .lea .w64 .rbx { base := some .r8, index := some (.r9, 0), disp := none },
  .movRR .w64 .r13 .rbx,
  .imul2 .w64 .r13 .r12,
  .movRR .w64 .r15 .r13,
  .shift .w64 .shr .r15 (.imm 48),
  .movRR .w64 .rbx .rdi,
  .imul2 .w64 .rbx .r12,
  .movRR .w64 .r13 .rbx,
  .shift .w64 .shr .r13 (.imm 48),
  .movRR .w64 .rdi .r8,
  .movImm .w64 .rcx 0x0008000600040002#64,
  .imul2 .w64 .rdi .rcx,
  .movRR .w64 .r8 .r9,
  .movImm .w64 .rcx 0x0007000500030001#64,
  .imul2 .w64 .r8 .rcx,
  .lea .w64 .r9 { base := some .rdi, index := some (.r8, 0), disp := none },
  .movRR .w64 .rbx .r9,
  .shift .w64 .shr .rbx (.imm 48),
  .movRR .w64 .r9 .rsi,
  .shift .w64 .shl .r9 (.imm 5),
  .movRR .w64 .rdi .r13,
  .shift .w64 .shl .rdi (.imm 3),
  .lea .w64 .r8 { base := some .r14, index := some (.r9, 0), disp := none },
  .lea .w64 .r9 { base := some .r8, index := some (.rdi, 0), disp := none },
  .lea .w64 .r14 { base := some .r9, index := some (.rbx, 0), disp := none },
  .aluRR .w64 .add .rsi .r15,
  .aluRI .w64 .add .r10 0x20#64
]

private def blkSwarInc : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 },
  .inc .w64 .rax,
  .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rax
]

private def blkSwarBody32 : List X86MemInstr :=
  [.load .w64 .r8 { base := some .r10, index := none, disp := none }] ++ blkSwarW0Pure ++
  [.load .w64 .r13 { base := some .r10, index := none, disp := some 0x8#64 }] ++ blkSwarW1Pure ++
  [.load .w64 .r13 { base := some .r10, index := none, disp := some 0x10#64 }] ++ blkSwarW2Pure ++
  [.load .w64 .rbx { base := some .r10, index := none, disp := some 0x18#64 }] ++ blkSwarW3Pure ++
  blkSwarCombPure ++ blkSwarInc

private def blkChunkFoldS1 : List X86MemInstr := [
  .movRR .w64 .rdi .rsi,
  .aluRI .w64 .and .rdi 0xffff#64,
  .movRR .w64 .r8 .rsi,
  .shift .w64 .shr .r8 (.imm 16),
  .imul3 .w64 .r9 .r8 0xf#64,
  .lea .w64 .r8 { base := some .rdi, index := some (.r9, 0), disp := none },
  .movRR .w64 .rbx .r8,
  .aluRI .w64 .and .rbx 0xffff#64,
  .movRR .w64 .r9 .r8,
  .shift .w64 .shr .r9 (.imm 16),
  .imul3 .w64 .rdi .r9 0xf#64,
  .lea .w64 .r8 { base := some .rbx, index := some (.rdi, 0), disp := none },
  .aluRI .w64 .cmp .r8 0xfff1#64,
  .setcc .ae (.lo .rax),
  .movzx8 .r9 (.lo .rax),
  .imul3 .w64 .rdi .r9 0xfff1#64,
  .movRR .w64 .rsi .r8,
  .aluRR .w64 .sub .rsi .rdi
]

private def blkChunkFoldS2 : List X86MemInstr := [
  .movRR .w64 .rdi .r14,
  .aluRI .w64 .and .rdi 0xffff#64,
  .movRR .w64 .r8 .r14,
  .shift .w64 .shr .r8 (.imm 16),
  .imul3 .w64 .r9 .r8 0xf#64,
  .lea .w64 .r8 { base := some .rdi, index := some (.r9, 0), disp := none },
  .movRR .w64 .rbx .r8,
  .aluRI .w64 .and .rbx 0xffff#64,
  .movRR .w64 .r9 .r8,
  .shift .w64 .shr .r9 (.imm 16),
  .imul3 .w64 .rdi .r9 0xf#64,
  .lea .w64 .r8 { base := some .rbx, index := some (.rdi, 0), disp := none },
  .aluRI .w64 .cmp .r8 0xfff1#64,
  .setcc .ae (.lo .rax),
  .movzx8 .r9 (.lo .rax),
  .imul3 .w64 .rdi .r9 0xfff1#64,
  .movRR .w64 .r14 .r8,
  .aluRR .w64 .sub .r14 .rdi
]

private def blkChunkInc : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffe8#64 },
  .inc .w64 .rax,
  .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe8#64 } .rax
]

private def blkTailSetup : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 },
  .aluRI .w64 .and .rax 0xfff#64,
  .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe8#64 } .rax,
  .shift .w64 .shr .rax (.imm 5),
  .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rax,
  .aluRR .w32 .xor .rax .rax,
  .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } .rax
]

private def blkTailCmp : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 },
  .load .w64 .rcx { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 },
  .aluRR .w64 .cmp .rax .rcx
]

private def blkScalarSetup : List X86MemInstr := [
  .load .w64 .r11 { base := some .rbp, index := none, disp := some 0xffffffffffffffe8#64 },
  .aluRI .w64 .and .r11 0x1f#64,
  .aluRR .w32 .xor .r9 .r9
]

private def blkScalarCmp : List X86MemInstr := [
  .aluRR .w64 .cmp .r9 .r11
]

private def blkScalarBody : List X86MemInstr := [
  .loadZx8 .r8 { base := some .r10, index := some (.r9, 0), disp := none },
  .aluRR .w64 .add .rsi .r8,
  .aluRR .w64 .add .r14 .rsi,
  .inc .w64 .r9
]

private def blkFinalFoldS1 : List X86MemInstr := [
  .movRR .w64 .r10 .rsi,
  .aluRI .w64 .and .r10 0xffff#64,
  .movRR .w64 .r8 .rsi,
  .shift .w64 .shr .r8 (.imm 16),
  .imul3 .w64 .r9 .r8 0xf#64,
  .lea .w64 .r8 { base := some .r10, index := some (.r9, 0), disp := none },
  .movRR .w64 .r11 .r8,
  .aluRI .w64 .and .r11 0xffff#64,
  .movRR .w64 .r9 .r8,
  .shift .w64 .shr .r9 (.imm 16),
  .imul3 .w64 .r10 .r9 0xf#64,
  .lea .w64 .r8 { base := some .r11, index := some (.r10, 0), disp := none },
  .aluRI .w64 .cmp .r8 0xfff1#64,
  .setcc .ae (.lo .rax),
  .movzx8 .r9 (.lo .rax),
  .imul3 .w64 .r10 .r9 0xfff1#64,
  .movRR .w64 .rsi .r8,
  .aluRR .w64 .sub .rsi .r10
]

private def blkFinalFoldS2 : List X86MemInstr := [
  .movRR .w64 .r10 .r14,
  .aluRI .w64 .and .r10 0xffff#64,
  .movRR .w64 .r8 .r14,
  .shift .w64 .shr .r8 (.imm 16),
  .imul3 .w64 .r9 .r8 0xf#64,
  .lea .w64 .r8 { base := some .r10, index := some (.r9, 0), disp := none },
  .movRR .w64 .r11 .r8,
  .aluRI .w64 .and .r11 0xffff#64,
  .movRR .w64 .r9 .r8,
  .shift .w64 .shr .r9 (.imm 16),
  .imul3 .w64 .r10 .r9 0xf#64,
  .lea .w64 .r8 { base := some .r11, index := some (.r10, 0), disp := none },
  .aluRI .w64 .cmp .r8 0xfff1#64,
  .setcc .ae (.lo .rax),
  .movzx8 .r9 (.lo .rax),
  .imul3 .w64 .r10 .r9 0xfff1#64,
  .movRR .w64 .r14 .r8,
  .aluRR .w64 .sub .r14 .r10
]

private def blkFinalPack : List X86MemInstr := [
  .movRR .w64 .r8 .r14,
  .shift .w64 .shl .r8 (.imm 16),
  .movRR .w64 .rax .r8,
  .aluRR .w64 .or .rax .rsi,
  .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax
]

private def blkEpilogue : List X86MemInstr := [
  .load .w64 .rax { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 },
  .aluRI .w64 .add .rsp 0x30#64,
  .pop .rbp, .pop .r15, .pop .r14, .pop .r13, .pop .r12, .pop .rbx
]

/-- Complete CFG + basic-block verification predicate for `adler32ScalarSwarBytes`. -/
def verifyAdlerSwarCfg (bs : List UInt8) : Bool :=
  match decodeProgram bs with
  | none => false
  | some prog =>
      bs.length == 1183 &&
      prog.length == 308 &&
      checkStraightBlock prog 0 66 blkPrologue &&
      (findInstr prog 66 == some { offset := 66, nextPc := 72, instr := .jcc .a 1164 }) &&
      checkStraightBlock prog 72 174 (blkInitUnpackPure ++ blkInitChunks) &&
      checkStraightBlock prog 174 185 blkOuterCmp &&
      (findInstr prog 185 == some { offset := 185, nextPc := 191, instr := .jcc .ae 648 }) &&
      checkStraightBlock prog 191 197 blkInnerInit &&
      checkStraightBlock prog 197 205 blkInnerCmp &&
      (findInstr prog 205 == some { offset := 205, nextPc := 211, instr := .jcc .ae 478 }) &&
      checkStraightBlock prog 211 473 blkSwarBody32 &&
      (findInstr prog 473 == some { offset := 473, nextPc := 478, instr := .jmp 197 }) &&
      checkStraightBlock prog 478 643 (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc) &&
      (findInstr prog 643 == some { offset := 643, nextPc := 648, instr := .jmp 174 }) &&
      checkStraightBlock prog 648 677 blkTailSetup &&
      checkStraightBlock prog 677 688 blkTailCmp &&
      (findInstr prog 688 == some { offset := 688, nextPc := 694, instr := .jcc .ae 961 }) &&
      checkStraightBlock prog 694 956 blkSwarBody32 &&
      (findInstr prog 956 == some { offset := 956, nextPc := 961, instr := .jmp 677 }) &&
      checkStraightBlock prog 961 972 blkScalarSetup &&
      checkStraightBlock prog 972 975 blkScalarCmp &&
      (findInstr prog 975 == some { offset := 975, nextPc := 977, instr := .jcc .ae 993 }) &&
      checkStraightBlock prog 977 991 blkScalarBody &&
      (findInstr prog 991 == some { offset := 991, nextPc := 993, instr := .jmp 972 }) &&
      checkStraightBlock prog 993 1164 (blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack) &&
      checkStraightBlock prog 1164 1182 blkEpilogue &&
      (findInstr prog 1182 == some { offset := 1182, nextPc := 1183, instr := .ret })

/-- **Exact Machine-Byte Decode & CFG Verification (`adler32ScalarSwar_decode_and_cfg_verified`)**:
    `X86_64MemSem.decodeProgram adler32ScalarSwarBytes` succeeds with all `308` scalar x86-64
    instructions (`1,183 B`) matching every basic block and branch target identically! -/
theorem adler32ScalarSwar_decode_and_cfg_verified :
    verifyAdlerSwarCfg adler32ScalarSwarBytes = true := by
  decide +kernel

/-! ============================================================================
    SECTION 4: Stack-Slot Frame Algebra & BitVec Arithmetic Lemmas
    ============================================================================ -/

private theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hlt : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_sub]
  omega

private theorem bv64_add_small_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem extractLsb'_toNat_eq {w : Nat} (v : BitVec w) (s n : Nat) :
    (BitVec.extractLsb' s n v).toNat = (v.toNat / 2 ^ s) % 2 ^ n := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem readU64_writeU64_same (m : Mem) (a v : BitVec 64) (hnw : a.toNat + 8 ≤ 2 ^ 64) :
    readU64 (writeU64 m a v) a = v := by
  have hne : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have ht := congrArg BitVec.toNat heq
    rw [bv64_add_small_toNat (by omega), bv64_add_small_toNat (by omega)] at ht
    omega
  have hget : ∀ k : Nat, k < 8 →
      writeU64 m a v (a + BitVec.ofNat 64 k) = UInt8.ofBitVec (BitVec.extractLsb' (8 * k) 8 v) := by
    intro k hk
    unfold writeU64 NobleMemSem.writeU8Bv NobleMemSem.writeU8
    have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : a + 0#64 = a := BitVec.add_zero a
      rw [h0]
      simp [beq_false_of_ne (hne 0 7 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 6 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 5 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 4 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 3 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 2 (by decide) (by decide) (by decide)).symm,
            beq_false_of_ne (hne 0 1 (by decide) (by decide) (by decide)).symm]
    · simp [beq_false_of_ne (hne 1 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 4 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 3 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 1 2 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 2 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 4 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 2 3 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 3 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 5 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 3 4 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 4 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 4 6 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 4 5 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 5 7 (by decide) (by decide) (by decide)),
            beq_false_of_ne (hne 5 6 (by decide) (by decide) (by decide))]
    · simp [beq_false_of_ne (hne 6 7 (by decide) (by decide) (by decide))]
    · simp
  unfold readU64
  have h0 := hget 0 (by decide); rw [BitVec.add_zero] at h0
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hsh : ∀ (b : BitVec 8) (k : Nat), k < 64 →
      (BitVec.zeroExtend 64 b <<< BitVec.ofNat 64 k).getLsbD i =
        if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
    intro b k hk
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show (BitVec.zeroExtend 64 b <<< BitVec.ofNat 64 k).getLsbD i =
             (BitVec.zeroExtend 64 b <<< k).getLsbD i by simp [BitVec.getLsbD_shiftLeft, hkNat]]
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < k
    · simp [hi, hlt, show ¬(k ≤ i ∧ i < k + 8) by omega]
    · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
        BitVec.getLsbD_setWidth, show i - k < 64 by omega]
      by_cases h8 : i < k + 8
      · simp [show k ≤ i ∧ i < k + 8 by omega]
      · simp [show ¬(k ≤ i ∧ i < k + 8) by omega, BitVec.getLsbD_of_ge b (i - k) (by omega)]
  have hex : ∀ (k : Nat) (j : Nat), j < 8 →
      (BitVec.extractLsb' (8 * k) 8 v).getLsbD j = v.getLsbD (8 * k + j) := by
    intro k j hj; simp [BitVec.getLsbD_extractLsb', hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    UInt8.toBitVec_ofBitVec]
  rw [hsh _ 8 (by decide), hsh _ 16 (by decide), hsh _ 24 (by decide), hsh _ 32 (by decide),
      hsh _ 40 (by decide), hsh _ 48 (by decide), hsh _ 56 (by decide)]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
    (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · simp [hex 0 i hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 1 (i - 8) (by omega), show 8 + (i - 8) = i by omega,
      show 8 ≤ i ∧ i < 16 by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 2 (i - 16) (by omega), show 16 + (i - 16) = i by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show 16 ≤ i ∧ i < 24 by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 3 (i - 24) (by omega), show 24 + (i - 24) = i by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show 24 ≤ i ∧ i < 32 by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 4 (i - 32) (by omega), show 32 + (i - 32) = i by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show 32 ≤ i ∧ i < 40 by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 5 (i - 40) (by omega), show 40 + (i - 40) = i by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show 40 ≤ i ∧ i < 48 by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 6 (i - 48) (by omega), show 48 + (i - 48) = i by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega, show 48 ≤ i ∧ i < 56 by omega,
      show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [BitVec.getLsbD_of_ge _ i (by omega), hex 7 (i - 56) (by omega), show 56 + (i - 56) = i by omega,
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show 56 ≤ i ∧ i < 64 by omega]

private theorem readU64_writeU64_disj (m : Mem) (a b v : BitVec 64)
    (hdisj : ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    readU64 (writeU64 m b v) a = readU64 m a := by
  have hpt : ∀ i < 8, writeU64 m b v (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) := by
    intro i hi
    unfold writeU64 NobleMemSem.writeU8Bv NobleMemSem.writeU8
    have h0 := hdisj i hi 0 (by decide); rw [BitVec.add_zero] at h0
    simp [beq_false_of_ne h0,
          beq_false_of_ne (hdisj i hi 1 (by decide)),
          beq_false_of_ne (hdisj i hi 2 (by decide)),
          beq_false_of_ne (hdisj i hi 3 (by decide)),
          beq_false_of_ne (hdisj i hi 4 (by decide)),
          beq_false_of_ne (hdisj i hi 5 (by decide)),
          beq_false_of_ne (hdisj i hi 6 (by decide)),
          beq_false_of_ne (hdisj i hi 7 (by decide))]
  unfold readU64
  have h0 := hpt 0 (by decide); rw [BitVec.add_zero] at h0
  rw [h0, hpt 1 (by decide), hpt 2 (by decide), hpt 3 (by decide),
      hpt 4 (by decide), hpt 5 (by decide), hpt 6 (by decide), hpt 7 (by decide)]

private theorem stack_slot_disj {rsp0 : BitVec 64} (hRsp : 96 ≤ rsp0.toNat)
    {off1 off2 : Nat} (h1 : 8 ≤ off1 ∧ off1 ≤ 96) (h2 : 8 ≤ off2 ∧ off2 ≤ 96)
    (hsep : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    ∀ i < 8, ∀ j < 8,
      (rsp0 - BitVec.ofNat 64 off1) + BitVec.ofNat 64 i ≠
      (rsp0 - BitVec.ofNat 64 off2) + BitVec.ofNat 64 j := by
  intro i hi j hj heq
  have hlt : rsp0.toNat < 2 ^ 64 := rsp0.isLt
  have ht := congrArg BitVec.toNat heq
  have hs1 : (rsp0 - BitVec.ofNat 64 off1).toNat = rsp0.toNat - off1 := by
    rw [bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs2 : (rsp0 - BitVec.ofNat 64 off2).toNat = rsp0.toNat - off2 := by
    rw [bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_add_small_toNat (by omega), bv64_add_small_toNat (by omega), hs1, hs2] at ht
  omega

private theorem inRangeSpanB_stack96 {rsp0 : BitVec 64} (hRsp : 96 ≤ rsp0.toNat)
    {off : Nat} (hOff : 8 ≤ off ∧ off ≤ 96) :
    inRangeSpanB (rsp0 - BitVec.ofNat 64 off) 8 (rsp0 - 96#64, 96#64) = true := by
  have hlt : rsp0.toNat < 2 ^ 64 := rsp0.isLt
  have hs : (rsp0 - BitVec.ofNat 64 off).toNat = rsp0.toNat - off := by
    rw [bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : (rsp0 - 96#64).toNat = rsp0.toNat - 96 := by
    rw [bv64_sub_toNat (by change 96 ≤ rsp0.toNat; exact hRsp)]
    rfl
  have hdiff : ((rsp0 - BitVec.ofNat 64 off) - (rsp0 - 96#64)).toNat = 96 - off := by
    rw [bv64_sub_toNat (by omega), hs, hb]; omega
  unfold inRangeSpanB
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, hdiff]
  constructor
  · decide
  · change 96 - off ≤ 88; omega

/-- Exact contents of all 11 8-byte stack slots in the 96-byte `noble_adler32` frame
    (`[rsp0 - 8]` through `[rsp0 - 88]`). -/
structure AdlerStackSlots (rsp0 : BitVec 64) (sm : Mem)
    (rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 : BitVec 64) : Prop where
  rbx : readU64 sm (rsp0 - 8#64)  = rbx0
  r12 : readU64 sm (rsp0 - 16#64) = r12_0
  r13 : readU64 sm (rsp0 - 24#64) = r13_0
  r14 : readU64 sm (rsp0 - 32#64) = r14_0
  r15 : readU64 sm (rsp0 - 40#64) = r15_0
  rbp : readU64 sm (rsp0 - 48#64) = rbp0
  m08 : readU64 sm (rsp0 - 56#64) = s08
  m10 : readU64 sm (rsp0 - 64#64) = s10
  m18 : readU64 sm (rsp0 - 72#64) = s18
  m20 : readU64 sm (rsp0 - 80#64) = s20
  m28 : readU64 sm (rsp0 - 88#64) = s28

private theorem stack_slot_nw {rsp0 : BitVec 64} (hRsp : 96 ≤ rsp0.toNat)
    {off : Nat} (hOff : 8 ≤ off ∧ off ≤ 96) :
    (rsp0 - BitVec.ofNat 64 off).toNat + 8 ≤ 2 ^ 64 := by
  have hlt : rsp0.toNat < 2 ^ 64 := rsp0.isLt
  rw [bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readU64_writeU64_slot_disj {rsp0 : BitVec 64} (hRsp : 96 ≤ rsp0.toNat)
    (sm : Mem) (off1 off2 : Nat) (v : BitVec 64)
    (h1 : 8 ≤ off1 ∧ off1 ≤ 96) (h2 : 8 ≤ off2 ∧ off2 ≤ 96)
    (hne : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64 (writeU64 sm (rsp0 - BitVec.ofNat 64 off2) v) (rsp0 - BitVec.ofNat 64 off1) =
      readU64 sm (rsp0 - BitVec.ofNat 64 off1) :=
  readU64_writeU64_disj sm _ _ v (stack_slot_disj hRsp h1 h2 hne)

private theorem slots_init (rsp0 : BitVec 64) (sm : Mem) :
    AdlerStackSlots rsp0 sm
      (readU64 sm (rsp0 - 8#64)) (readU64 sm (rsp0 - 16#64)) (readU64 sm (rsp0 - 24#64))
      (readU64 sm (rsp0 - 32#64)) (readU64 sm (rsp0 - 40#64)) (readU64 sm (rsp0 - 48#64))
      (readU64 sm (rsp0 - 56#64)) (readU64 sm (rsp0 - 64#64)) (readU64 sm (rsp0 - 72#64))
      (readU64 sm (rsp0 - 80#64)) (readU64 sm (rsp0 - 88#64)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem slots_set_rbx {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 8#64) v) v r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 :=
  { rbx := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 8 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_r12 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 16#64) v) rbx0 v r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 16 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_r13 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 24#64) v) rbx0 r12_0 v r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 24 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_r14 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 32#64) v) rbx0 r12_0 r13_0 v r15_0 rbp0 s08 s10 s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 32 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_r15 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 40#64) v) rbx0 r12_0 r13_0 r14_0 v rbp0 s08 s10 s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 40 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_rbp {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 48#64) v) rbx0 r12_0 r13_0 r14_0 r15_0 v s08 s10 s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 48 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_m08 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 56#64) v) rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 v s10 s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 56 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_m10 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 64#64) v) rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 v s18 s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 64 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_m18 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 72#64) v) rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 v s20 s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 72 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_m20 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 80#64) v) rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 v s28 :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩)
    m28 := (readU64_writeU64_slot_disj hRsp sm 88 80 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m28 }

private theorem slots_set_m28 {rsp0 : BitVec 64} {sm : Mem} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28 v : BitVec 64}
    (hRsp : 96 ≤ rsp0.toNat) (hs : AdlerStackSlots rsp0 sm rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 s28) :
    AdlerStackSlots rsp0 (writeU64 sm (rsp0 - 88#64) v) rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s20 v :=
  { rbx := (readU64_writeU64_slot_disj hRsp sm 8 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbx
    r12 := (readU64_writeU64_slot_disj hRsp sm 16 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r12
    r13 := (readU64_writeU64_slot_disj hRsp sm 24 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r13
    r14 := (readU64_writeU64_slot_disj hRsp sm 32 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r14
    r15 := (readU64_writeU64_slot_disj hRsp sm 40 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.r15
    rbp := (readU64_writeU64_slot_disj hRsp sm 48 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.rbp
    m08 := (readU64_writeU64_slot_disj hRsp sm 56 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m08
    m10 := (readU64_writeU64_slot_disj hRsp sm 64 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m10
    m18 := (readU64_writeU64_slot_disj hRsp sm 72 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m18
    m20 := (readU64_writeU64_slot_disj hRsp sm 80 88 v ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)).trans hs.m20
    m28 := readU64_writeU64_same sm _ v (stack_slot_nw hRsp ⟨by decide, by decide⟩) }

/-- Stack-disjointness predicate: the 96-byte local stack frame `[rsp0 - 96, rsp0)` does not
    intersect `readable` (so stack loads `[rbp - d]` always read `stackMem`, never caller `mem`). -/
def StackDisjointFromReadable (rsp0 : BitVec 64) (readable : List MemRange) : Prop :=
  96 ≤ rsp0.toNat ∧
  ∀ a : BitVec 64, inRangeSpanB a 8 (rsp0 - 96#64, 96#64) = true → inAnyRangeSpanB a 8 readable = false

/-- Read-only caller-buffer precondition: `(io, len)` does not wrap `2^64` and is authorized in `readable`. -/
def InputBufferReadable (io len : BitVec 64) (readable : List MemRange) : Prop :=
  io.toNat + len.toNat ≤ 2 ^ 64 ∧
  ∀ off k : Nat, off + k ≤ len.toNat → (k = 1 ∨ k = 8) →
    inAnyRangeSpanB (io + BitVec.ofNat 64 off) k readable = true

private theorem readMem64Checked_stack96 {st : MemState} {off : Nat}
    (hRspEq : st.rsp = st.rsp0 - 96#64)
    (hAlloc : st.stackAlloc = 96) (hFault : st.fault = false) (hWr : st.writable = [])
    (hDisj : StackDisjointFromReadable st.rsp0 st.readable) (hOff : 8 ≤ off ∧ off ≤ 96) :
    readMem64Checked st (st.rsp0 - BitVec.ofNat 64 off) =
      (readU64 st.stackMem (st.rsp0 - BitVec.ofNat 64 off), st) := by
  have hin : inRangeSpanB (st.rsp0 - BitVec.ofNat 64 off) 8 (st.rsp0 - 96#64, 96#64) = true :=
    inRangeSpanB_stack96 hDisj.1 hOff
  have hnc : canReadCaller st (st.rsp0 - BitVec.ofNat 64 off) 8 = false := by
    unfold canReadCaller
    rw [hWr, hDisj.2 _ hin]; rfl
  cases st; dsimp only at *; subst hRspEq hAlloc hFault hWr
  unfold readMem64Checked localStackRange
  simp only [hnc, hin]
  rfl

private theorem writeMem64Checked_stack96 {st : MemState} {off : Nat} (v : BitVec 64)
    (hRspEq : st.rsp = st.rsp0 - 96#64)
    (hAlloc : st.stackAlloc = 96) (hFault : st.fault = false) (hWr : st.writable = [])
    (hRsp : 96 ≤ st.rsp0.toNat) (hOff : 8 ≤ off ∧ off ≤ 96) :
    writeMem64Checked st (st.rsp0 - BitVec.ofNat 64 off) v =
      { st with stackMem := writeU64 st.stackMem (st.rsp0 - BitVec.ofNat 64 off) v } := by
  have hin : inRangeSpanB (st.rsp0 - BitVec.ofNat 64 off) 8 (st.rsp0 - 96#64, 96#64) = true :=
    inRangeSpanB_stack96 hRsp hOff
  cases st; dsimp only at *; subst hRspEq hAlloc hFault hWr
  unfold writeMem64Checked localStackRange
  simp only [inAnyRangeSpanB, Bool.not_false, Bool.true_and, hin, Bool.false_or, Bool.not_true,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem readMem64Checked_caller {st : MemState} {addr : BitVec 64}
    (hAlloc : st.stackAlloc = 96) (hFault : st.fault = false)
    (hRd : inAnyRangeSpanB addr 8 st.readable = true) :
    readMem64Checked st addr = (readU64 st.mem addr, st) := by
  have hcan : canReadCaller st addr 8 = true := by unfold canReadCaller; simp [hRd]
  cases st; dsimp only at *; subst hAlloc hFault
  unfold readMem64Checked
  simp only [hcan]; rfl

private theorem readMem8Checked_caller {st : MemState} {addr : BitVec 64}
    (hAlloc : st.stackAlloc = 96) (hFault : st.fault = false)
    (hRd : inAnyRangeSpanB addr 1 st.readable = true) :
    readMem8Checked st addr = ((st.mem addr).toBitVec, st) := by
  have hcan : canReadCaller st addr 1 = true := by unfold canReadCaller; simp [hRd]
  cases st; dsimp only at *; subst hAlloc hFault
  unfold readMem8Checked
  simp only [hcan]; rfl

/-! ### Bit-Level SWAR Lane-Split, `mod65521Fold2`, and `adler32InitUnpack` Arithmetic Proofs -/

private theorem bv64_and_ffff (x : BitVec 64) :
    (x &&& 0xffff#64).toNat = x.toNat % 65536 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (x &&& 0xffff#64).getLsbD i = (x.toNat % 2 ^ 16).testBit i
  rw [BitVec.getLsbD_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 16
  · have hb : (0xffff#64 : BitVec 64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hi, hb]; rfl
  · have hb : (0xffff#64 : BitVec 64).getLsbD i = false := by
      by_cases h64 : i < 64
      · change ((65535 : Nat).testBit i) = false
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 65535 < 2 ^ i := by
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.div_eq_of_lt hpow]; decide
      · exact BitVec.getLsbD_of_ge _ i (by omega)
    simp [hi, hb]

private theorem bv64_and_fff (x : BitVec 64) :
    (x &&& 0xfff#64).toNat = x.toNat % 4096 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (x &&& 0xfff#64).getLsbD i = (x.toNat % 2 ^ 12).testBit i
  rw [BitVec.getLsbD_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 12
  · have hb : (0xfff#64 : BitVec 64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hi, hb]; rfl
  · have hb : (0xfff#64 : BitVec 64).getLsbD i = false := by
      change ((4095 : Nat).testBit i) = false
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 4095 < 2 ^ i := by
        have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.div_eq_of_lt hpow]; decide
    simp [hi, hb]

private theorem bv64_and_1f (x : BitVec 64) :
    (x &&& 0x1f#64).toNat = x.toNat % 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (x &&& 0x1f#64).getLsbD i = (x.toNat % 2 ^ 5).testBit i
  rw [BitVec.getLsbD_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 5
  · have hb : (0x1f#64 : BitVec 64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hi, hb]; rfl
  · have hb : (0x1f#64 : BitVec 64).getLsbD i = false := by
      change ((31 : Nat).testBit i) = false
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 31 < 2 ^ i := by
        have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.div_eq_of_lt hpow]; decide
    simp [hi, hb]

private theorem bv64_shr_const_toNat (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (x >>> BitVec.ofNat 64 k).toNat = x.toNat / 2 ^ k := by
  change (x >>> (BitVec.ofNat 64 k).toNat).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]

/-- Exact 8-byte word even/odd SWAR lane decomposition (`w & 0x00ff00ff00ff00ff` and
    `(w ^^^ (w & 0x00ff00ff00ff00ff)) >>> 8`) directly matching `NobleAdler32SwarProof.packLanes4`! -/
private theorem readU64_swar_even_odd_lanes (mem : Mem) (addr : BitVec 64) (hnw : addr.toNat + 8 ≤ 2 ^ 64) :
    let w := readU64 mem addr
    let e := w &&& 0x00ff00ff00ff00ff#64
    let o := (w ^^^ e) >>> 8#64
    let b := fun k : Nat => (mem (addr + BitVec.ofNat 64 k)).toNat
    e = BitVec.ofNat 64 (packLanes4 (b 0) (b 2) (b 4) (b 6)) ∧
    o = BitVec.ofNat 64 (packLanes4 (b 1) (b 3) (b 5) (b 7)) := by
  dsimp only
  have hbyte : ∀ k : Nat, (mem (addr + BitVec.ofNat 64 k)).toNat < 256 := fun k => (mem _).toNat_lt
  have htb : ∀ (u : UInt8) (k : Nat), u.toNat.testBit k = u.toBitVec.getLsbD k := fun _ _ => rfl
  have hge8 : ∀ (u : UInt8) (k : Nat), 8 ≤ k → u.toBitVec.getLsbD k = false :=
    fun u k hk => BitVec.getLsbD_of_ge u.toBitVec k hk
  have hsh : ∀ (u : UInt8) (k i : Nat), k < 64 → i < 64 →
      (BitVec.zeroExtend 64 u.toBitVec <<< BitVec.ofNat 64 k).getLsbD i =
        if k ≤ i ∧ i < k + 8 then u.toBitVec.getLsbD (i - k) else false := by
    intro u k i hk hi
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show (BitVec.zeroExtend 64 u.toBitVec <<< BitVec.ofNat 64 k).getLsbD i =
             (BitVec.zeroExtend 64 u.toBitVec <<< k).getLsbD i by simp [BitVec.getLsbD_shiftLeft, hkNat]]
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < k
    · simp [hi, hlt, show ¬(k ≤ i ∧ i < k + 8) by omega]
    · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
        BitVec.getLsbD_setWidth, show i - k < 64 by omega]
      by_cases h8 : i < k + 8
      · simp [show k ≤ i ∧ i < k + 8 by omega]
      · simp [show ¬(k ≤ i ∧ i < k + 8) by omega, BitVec.getLsbD_of_ge u.toBitVec (i - k) (by omega)]
  have hReadBit : ∀ i : Nat, i < 64 →
      (readU64 mem addr).getLsbD i =
        (mem (addr + BitVec.ofNat 64 (i / 8))).toBitVec.getLsbD (i % 8) := by
    intro i hi
    unfold readU64
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rw [hsh _ 8 i (by decide) hi, hsh _ 16 i (by decide) hi, hsh _ 24 i (by decide) hi,
        hsh _ 32 i (by decide) hi, hsh _ 40 i (by decide) hi, hsh _ 48 i (by decide) hi,
        hsh _ 56 i (by decide) hi]
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
      hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · have hd : i / 8 = 0 := by omega
      have hm : i % 8 = i := by omega
      rw [hd, hm, BitVec.add_zero]
      simp [show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 1 := by omega
      have hm : i % 8 = i - 8 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show 8 ≤ i ∧ i < 16 by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 2 := by omega
      have hm : i % 8 = i - 16 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show 16 ≤ i ∧ i < 24 by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 3 := by omega
      have hm : i % 8 = i - 24 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show 24 ≤ i ∧ i < 32 by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 4 := by omega
      have hm : i % 8 = i - 32 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show 32 ≤ i ∧ i < 40 by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 5 := by omega
      have hm : i % 8 = i - 40 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show 40 ≤ i ∧ i < 48 by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 6 := by omega
      have hm : i % 8 = i - 48 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show 48 ≤ i ∧ i < 56 by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · have hd : i / 8 = 7 := by omega
      have hm : i % 8 = i - 56 := by omega
      rw [hd, hm]
      simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show 56 ≤ i ∧ i < 64 by omega]
  have hMaskBit : ∀ i : Nat, i < 64 →
      (0x00ff00ff00ff00ff#64 : BitVec 64).getLsbD i = decide ((i / 8) % 2 = 0) := by
    intro i hi
    have : ∀ j : Fin 64, (0x00ff00ff00ff00ff#64 : BitVec 64).getLsbD j.val = decide ((j.val / 8) % 2 = 0) := by
      decide
    exact this ⟨i, hi⟩
  have hPackBit : ∀ (a0 a1 a2 a3 : UInt8) (i : Nat), i < 64 →
      (BitVec.ofNat 64 (packLanes4 a0.toNat a1.toNat a2.toNat a3.toNat)).getLsbD i =
        if (i / 8) % 2 = 0 then
          (match i / 16 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3).toBitVec.getLsbD (i % 8)
        else false := by
    intro a0 a1 a2 a3 i hi
    have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt; have ha3 := a3.toNat_lt
    unfold packLanes4
    have hlt64 : a0.toNat + 65536 * a1.toNat + 4294967296 * a2.toNat + 281474976710656 * a3.toNat < 2 ^ 64 := by omega
    change ((a0.toNat + 65536 * a1.toNat + 4294967296 * a2.toNat + 281474976710656 * a3.toNat) % 2 ^ 64).testBit i = _
    rw [Nat.mod_eq_of_lt hlt64, Nat.testBit_eq_decide_div_mod_eq]
    have hq : ∀ (x y z w : Nat) (k : Nat), x < 256 → y < 256 → z < 256 → w < 256 → k < 64 →
        ((x + 65536 * y + 4294967296 * z + 281474976710656 * w) / 2 ^ k) % 2 =
          if (k / 8) % 2 = 0 then
            ((match k / 16 with | 0 => x | 1 => y | 2 => z | _ => w) / 2 ^ (k % 8)) % 2
          else 0 := by
      intro x y z w k hx hy hz hw hk
      have hdiv2 : ∀ (p q m : Nat), p < 2 ^ m → ((p + 2 ^ m * q) / 2 ^ m) = q := by
        intro p q m hp
        rw [Nat.add_mul_div_left p q (Nat.two_pow_pos m), Nat.div_eq_of_lt hp, Nat.zero_add]
      have hmod2 : ∀ (p q s t : Nat), s < t → (((p + 2 ^ t * q) / 2 ^ s) % 2) = (p / 2 ^ s) % 2 := by
        intro p q s t hst
        have hdvd : 2 ^ (s + 1) ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨r, hr⟩
        have hr' : 2 ^ t = 2 ^ s * (2 * r) := by
          calc 2 ^ t = 2 ^ (s + 1) * r := hr
            _ = 2 ^ s * 2 * r := by rw [Nat.pow_succ]
            _ = 2 ^ s * (2 * r) := by rw [Nat.mul_assoc]
        have hd : (p + 2 ^ t * q) / 2 ^ s = p / 2 ^ s + 2 * (r * q) := by
          rw [hr', Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left p _ (Nat.two_pow_pos s)]
        rw [hd, Nat.add_mul_mod_self_left]
      rcases (by omega : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
        (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64)) with
        hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            x + 2 ^ 16 * (y + 65536 * z + 4294967296 * w) := by omega
        rw [hrew, hmod2 x _ k 16 (by omega)]
        simp [show k / 8 = 0 by omega, show k / 16 = 0 by omega, show k % 8 = k by omega]
      · have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            x + 2 ^ 16 * (y + 65536 * z + 4294967296 * w) := by omega
        rw [hrew, hmod2 x _ k 16 (by omega)]
        have hxlt : x < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k))
        rw [Nat.div_eq_of_lt hxlt]
        simp [show k / 8 = 1 by omega]
      · have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            (x + 65536 * y) + 2 ^ 32 * (z + 65536 * w) := by omega
        rw [hrew, hmod2 _ _ k 32 (by omega)]
        have hp : 2 ^ k = 2 ^ 16 * 2 ^ (k - 16) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hc1]
        rw [hp, ← Nat.div_div_eq_div_mul, hdiv2 x y 16 (by omega)]
        simp [show k / 8 = 2 by omega, show k / 16 = 1 by omega, show k % 8 = k - 16 by omega]
      · have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            (x + 65536 * y) + 2 ^ 32 * (z + 65536 * w) := by omega
        rw [hrew, hmod2 _ _ k 32 (by omega)]
        have hp : 2 ^ k = 2 ^ 16 * 2 ^ (k - 16) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hp, ← Nat.div_div_eq_div_mul, hdiv2 x y 16 (by omega)]
        have hylt : y < 2 ^ (k - 16) := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k - 16))
        rw [Nat.div_eq_of_lt hylt]
        simp [show k / 8 = 3 by omega]
      · have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            (x + 65536 * y + 4294967296 * z) + 2 ^ 48 * w := by omega
        rw [hrew, hmod2 _ _ k 48 (by omega)]
        have hp : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hc1]
        have hrew2 : x + 65536 * y + 4294967296 * z = (x + 65536 * y) + 2 ^ 32 * z := by omega
        rw [hp, ← Nat.div_div_eq_div_mul, hrew2, hdiv2 _ z 32 (by omega)]
        simp [show k / 8 = 4 by omega, show k / 16 = 2 by omega, show k % 8 = k - 32 by omega]
      · have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            (x + 65536 * y + 4294967296 * z) + 2 ^ 48 * w := by omega
        rw [hrew, hmod2 _ _ k 48 (by omega)]
        have hp : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hrew2 : x + 65536 * y + 4294967296 * z = (x + 65536 * y) + 2 ^ 32 * z := by omega
        rw [hp, ← Nat.div_div_eq_div_mul, hrew2, hdiv2 _ z 32 (by omega)]
        have hzlt : z < 2 ^ (k - 32) := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k - 32))
        rw [Nat.div_eq_of_lt hzlt]
        simp [show k / 8 = 5 by omega]
      · have hp : 2 ^ k = 2 ^ 48 * 2 ^ (k - 48) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hc1]
        have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            (x + 65536 * y + 4294967296 * z) + 2 ^ 48 * w := by omega
        rw [hp, ← Nat.div_div_eq_div_mul, hrew, hdiv2 _ w 48 (by omega)]
        simp [show k / 8 = 6 by omega, show k / 16 = 3 by omega, show k % 8 = k - 48 by omega]
      · have hp : 2 ^ k = 2 ^ 48 * 2 ^ (k - 48) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hrew : x + 65536 * y + 4294967296 * z + 281474976710656 * w =
            (x + 65536 * y + 4294967296 * z) + 2 ^ 48 * w := by omega
        rw [hp, ← Nat.div_div_eq_div_mul, hrew, hdiv2 _ w 48 (by omega)]
        have hwlt : w < 2 ^ (k - 48) := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k - 48))
        rw [Nat.div_eq_of_lt hwlt]
        simp [show k / 8 = 7 by omega]
    rw [hq _ _ _ _ i ha0 ha1 ha2 ha3 hi]
    split
    · rename_i hev
      have hsub : (match i / 16 with | 0 => a0.toNat | 1 => a1.toNat | 2 => a2.toNat | _ => a3.toNat) =
          (match i / 16 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3).toNat := by
        cases i / 16 with | zero => rfl | succ n => cases n with | zero => rfl | succ m => cases m <;> rfl
      rw [hsub, ← Nat.testBit_eq_decide_div_mod_eq, htb]
    · decide
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hReadBit i hi, hMaskBit i hi, hPackBit _ _ _ _ i hi]
    by_cases hev : (i / 8) % 2 = 0
    · simp only [hev, decide_true, Bool.and_true, ↓reduceIte]
      have hq : i / 8 = 0 ∨ i / 8 = 2 ∨ i / 8 = 4 ∨ i / 8 = 6 := by omega
      rcases hq with h | h | h | h <;> simp [h, show i / 16 = (i / 8) / 2 by omega]
    · simp [hev]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hshr : ((readU64 mem addr ^^^ (readU64 mem addr &&& 0x00ff00ff00ff00ff#64)) >>> 8#64).getLsbD i =
        if i + 8 < 64 then
          (readU64 mem addr ^^^ (readU64 mem addr &&& 0x00ff00ff00ff00ff#64)).getLsbD (i + 8)
        else false := by
      change ((readU64 mem addr ^^^ (readU64 mem addr &&& 0x00ff00ff00ff00ff#64)) >>> (8 : Nat)).getLsbD i = _
      rw [BitVec.getLsbD_ushiftRight]
      by_cases hlt : i + 8 < 64
      · simp [hlt, Nat.add_comm]
      · simp only [hlt, ↓reduceIte]
        exact BitVec.getLsbD_of_ge _ (8 + i) (by omega)
    rw [hshr, hPackBit _ _ _ _ i hi]
    by_cases hlt : i + 8 < 64
    · simp only [hlt, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        hReadBit (i + 8) hlt, hMaskBit (i + 8) hlt]
      by_cases hev : (i / 8) % 2 = 0
      · have hodd : ((i + 8) / 8) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte, hodd, decide_false, Bool.and_false, Bool.xor_false]
        have hq : i / 8 = 0 ∨ i / 8 = 2 ∨ i / 8 = 4 ∨ i / 8 = 6 := by omega
        rcases hq with h | h | h | h <;>
          simp [show (i + 8) / 8 = i / 8 + 1 by omega, h, show i / 16 = (i / 8) / 2 by omega,
                show (i + 8) % 8 = i % 8 by omega]
      · have hev8 : ((i + 8) / 8) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte, hev8, decide_true, Bool.and_true, Bool.xor_self]
    · have hodd : (i / 8) % 2 ≠ 0 := by omega
      simp [hlt, hodd]

private theorem bv64_fff1_toNat : (0xfff1#64 : BitVec 64).toNat = 65521 :=
  Eq.trans (BitVec.toNat_ofNat 65521 64)
    (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 65521 < 2 ^ 16)
      (Nat.pow_le_pow_right (by decide) (by decide))))

private theorem bv64_ult_fff1 (x : BitVec 64) :
    BitVec.ult x 0xfff1#64 = decide (x.toNat < 65521) := by
  unfold BitVec.ult; rw [bv64_fff1_toNat]

private theorem bv64_zext1_mul (x : BitVec 64) : BitVec.zeroExtend 64 1#8 * x = x := by
  have h1 : BitVec.zeroExtend 64 1#8 = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; rfl
  rw [h1, BitVec.one_mul]

private theorem bv64_zext0_mul (x : BitVec 64) : BitVec.zeroExtend 64 0#8 * x = 0#64 := by
  have h0 : BitVec.zeroExtend 64 0#8 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; rfl
  rw [h0, BitVec.zero_mul]

/-- Exact 64-bit BitVec verification of the 2-stage `mod65521Fold2` instruction sequence. -/
private theorem bv64_mod65521Fold2_exact (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    let lo1 := x &&& 0xffff#64
    let hi1 := x >>> 16#64
    let t1  := lo1 + hi1 * 15#64
    let lo2 := t1 &&& 0xffff#64
    let hi2 := t1 >>> 16#64
    let t2  := lo2 + hi2 * 15#64
    let sub := BitVec.zeroExtend 64 (cond (!BitVec.ult t2 0xfff1#64) 1#8 0#8) * 0xfff1#64
    t2 - sub = BitVec.ofNat 64 (mod65521Fold2 x.toNat) := by
  dsimp only [mod65521Fold2, ADLER_MOD]
  have hlo1 : (x &&& 0xffff#64).toNat = x.toNat % 65536 := bv64_and_ffff x
  have hhi1 : (x >>> 16#64).toNat = x.toNat / 65536 := bv64_shr_const_toNat x 16 (by decide)
  have ht1Nat : ((x &&& 0xffff#64) + (x >>> 16#64) * 15#64).toNat = x.toNat % 65536 + 15 * (x.toNat / 65536) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hlo1, hhi1]
    have hmul : (x.toNat / 65536) * 15 < 2 ^ 64 := by omega
    rw [show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.mod_eq_of_lt hmul]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  let t1Bv := (x &&& 0xffff#64) + (x >>> 16#64) * 15#64
  let t1N := x.toNat % 65536 + 15 * (x.toNat / 65536)
  have ht1Lt : t1N < 2 ^ 21 := by omega
  have hlo2 : (t1Bv &&& 0xffff#64).toNat = t1N % 65536 := by rw [bv64_and_ffff, ht1Nat]
  have hhi2 : (t1Bv >>> 16#64).toNat = t1N / 65536 := by rw [bv64_shr_const_toNat _ 16 (by decide), ht1Nat]
  let t2Bv := (t1Bv &&& 0xffff#64) + (t1Bv >>> 16#64) * 15#64
  let t2N := t1N % 65536 + 15 * (t1N / 65536)
  have ht2Nat : t2Bv.toNat = t2N := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hlo2, hhi2]
    have hmul : (t1N / 65536) * 15 < 2 ^ 64 := by omega
    rw [show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.mod_eq_of_lt hmul]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hult : BitVec.ult t2Bv 0xfff1#64 = decide (t2N < 65521) := by
    rw [bv64_ult_fff1, ht2Nat]
  apply BitVec.eq_of_toNat_eq
  change (t2Bv - BitVec.zeroExtend 64 (cond (!BitVec.ult t2Bv 0xfff1#64) 1#8 0#8) * 0xfff1#64).toNat =
    (BitVec.ofNat 64 (if t2N ≥ 65521 then t2N - 65521 else t2N)).toNat
  by_cases hge : 65521 ≤ t2N
  · have huf : BitVec.ult t2Bv 0xfff1#64 = false := by rw [hult]; exact decide_eq_false (by omega)
    rw [huf]
    simp only [Bool.not_false, Bool.cond_true, show t2N ≥ 65521 by omega, ↓reduceIte]
    have hsub1 : BitVec.zeroExtend 64 1#8 * 0xfff1#64 = 0xfff1#64 := bv64_zext1_mul 0xfff1#64
    rw [hsub1, bv64_sub_toNat (by rw [bv64_fff1_toNat, ht2Nat]; exact hge), bv64_fff1_toNat, ht2Nat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega : t2N - 65521 < 2 ^ 64)).symm
  · have hut : BitVec.ult t2Bv 0xfff1#64 = true := by rw [hult]; exact decide_eq_true (by omega)
    rw [hut]
    simp only [Bool.not_true, Bool.cond_false, show ¬(t2N ≥ 65521) by omega, ↓reduceIte]
    have hsub0 : BitVec.zeroExtend 64 0#8 * 0xfff1#64 = 0#64 := bv64_zext0_mul 0xfff1#64
    rw [hsub0, BitVec.sub_zero, ht2Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t2N < 2 ^ 64)]

/-- Exact 64-bit BitVec verification of initial `(s1, s2)` unpacking (`adler32InitUnpack`). -/
private theorem bv64_initUnpack_exact (init : BitVec 64) :
    let lo1 := init &&& 0xffff#64
    let s1  := lo1 - BitVec.zeroExtend 64 (cond (!BitVec.ult lo1 0xfff1#64) 1#8 0#8) * 0xfff1#64
    let lo2 := (init >>> 16#64) &&& 0xffff#64
    let s2  := lo2 - BitVec.zeroExtend 64 (cond (!BitVec.ult lo2 0xfff1#64) 1#8 0#8) * 0xfff1#64
    s1 = BitVec.ofNat 64 (adler32InitUnpack init).1 ∧
    s2 = BitVec.ofNat 64 (adler32InitUnpack init).2 := by
  have hone : ∀ (x : BitVec 64) (hx : x.toNat < 65536),
      x - BitVec.zeroExtend 64 (cond (!BitVec.ult x 0xfff1#64) 1#8 0#8) * 0xfff1#64 =
        BitVec.ofNat 64 (if x.toNat ≥ ADLER_MOD then x.toNat - ADLER_MOD else x.toNat) := by
    intro x hx
    have hult : BitVec.ult x 0xfff1#64 = decide (x.toNat < 65521) := bv64_ult_fff1 x
    apply BitVec.eq_of_toNat_eq
    unfold ADLER_MOD
    by_cases hge : 65521 ≤ x.toNat
    · have huf : BitVec.ult x 0xfff1#64 = false := by rw [hult]; exact decide_eq_false (by omega)
      rw [huf]
      simp only [Bool.not_false, Bool.cond_true, show x.toNat ≥ 65521 by omega, ↓reduceIte]
      have hs : BitVec.zeroExtend 64 1#8 * 0xfff1#64 = 0xfff1#64 := bv64_zext1_mul 0xfff1#64
      rw [hs, bv64_sub_toNat (by rw [bv64_fff1_toNat]; exact hge), bv64_fff1_toNat, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega : x.toNat - 65521 < 2 ^ 64)).symm
    · have hut : BitVec.ult x 0xfff1#64 = true := by rw [hult]; exact decide_eq_true (by omega)
      rw [hut]
      simp only [Bool.not_true, Bool.cond_false, show ¬(x.toNat ≥ 65521) by omega, ↓reduceIte]
      have hs : BitVec.zeroExtend 64 0#8 * 0xfff1#64 = 0#64 := bv64_zext0_mul 0xfff1#64
      rw [hs, BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  constructor
  · have h1 := hone (init &&& 0xffff#64) (by rw [bv64_and_ffff]; exact Nat.mod_lt _ (by decide))
    rw [bv64_and_ffff] at h1; exact h1
  · have h2 := hone ((init >>> 16#64) &&& 0xffff#64) (by rw [bv64_and_ffff]; exact Nat.mod_lt _ (by decide))
    rw [bv64_and_ffff, bv64_shr_const_toNat init 16 (by decide)] at h2; exact h2

private theorem execUnified_push (st : MemState) (r : Reg)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc + 8 ≤ 4096) :
    execUnifiedInstr st (.push r) =
      some { st with rsp := st.rsp - 8#64, stackAlloc := st.stackAlloc + 8,
                     stackMem := writeU64 st.stackMem (st.rsp - 8#64) (getReg64 st r) } := by
  simp [execUnifiedInstr, hd, hs, ha]

private theorem execUnified_pop (st : MemState) (r : Reg)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : 8 ≤ st.stackAlloc) :
    execUnifiedInstr st (.pop r) =
      some (setReg64 { st with rsp := st.rsp + 8#64, stackAlloc := st.stackAlloc - 8 }
                     r (readU64 st.stackMem st.rsp)) := by
  simp [execUnifiedInstr, hd, hs, ha]

private theorem execUnified_sub_rsp48 (st : MemState)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc = 48) :
    execUnifiedInstr st (.aluRI .w64 .sub .rsp 0x30#64) =
      some { st with rsp := st.rsp - 0x30#64, stackAlloc := 96,
                     flags := X86_64MemSem.subFlags st.rsp 0x30#64 } := by
  unfold execUnifiedInstr execMemInstr
  simp only [hd, hs, ha, Bool.not_false, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
    show (0x30#64 : BitVec 64).toNat = 48 from rfl,
    show (48 : Nat) + 48 ≤ 4096 by decide, decide_true]
  rfl

private theorem execUnified_add_rsp48 (st : MemState)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc = 96) :
    execUnifiedInstr st (.aluRI .w64 .add .rsp 0x30#64) =
      some { st with rsp := st.rsp + 0x30#64, stackAlloc := 48,
                     flags := X86_64MemSem.addFlags st.rsp 0x30#64 } := by
  unfold execUnifiedInstr execMemInstr
  simp only [hd, hs, ha, Bool.not_false, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
    show (0x30#64 : BitVec 64).toNat = 48 from rfl,
    show (48 : Nat) ≤ 96 by decide, decide_true]
  rfl

/-! ============================================================================
    SECTION 5: Modular Basic-Block Stepping Lemmas (Flat-Stack)
    ============================================================================ -/

private theorem bv64_sub_add_eq_sub (x a b c : BitVec 64) (h : b - a = 0#64 - c) :
    (x - a) + b = x - c := by
  have h1 : (x - a) + b = x + (b - a) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b, ← BitVec.sub_eq_add_neg]
  rw [h1, h, BitVec.zero_sub, BitVec.sub_eq_add_neg]

private theorem bv64_sub_add_self (x a : BitVec 64) : (x - a) + a = x := by
  rw [BitVec.sub_add_cancel]

private theorem bv64_sub_sub_eq_sub (x a b c : BitVec 64) (h : a + b = c) :
    (x - a) - b = x - c := by
  rw [BitVec.sub_sub, h]

private theorem step_prologue_push_one (st : MemState) (r : Reg) (off : Nat)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc + 8 ≤ 4096)
    (hAddr : st.rsp - 8#64 = st.rsp0 - BitVec.ofNat 64 off) :
    ∃ st' : MemState,
      execUnifiedInstr st (.push r) = some st' ∧
      st'.rsp = st.rsp0 - BitVec.ofNat 64 off ∧
      st'.rbp = st.rbp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = st.stackAlloc + 8 ∧ st'.stack = [] ∧
      st'.rspDirty = false ∧ st'.fault = st.fault ∧
      st'.mem = st.mem ∧ st'.readable = st.readable ∧ st'.writable = st.writable ∧
      st'.rsi = st.rsi ∧ st'.rdx = st.rdx ∧ st'.rcx = st.rcx ∧
      st'.rbx = st.rbx ∧ st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧
      st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
      st'.stackMem = writeU64 st.stackMem (st.rsp0 - BitVec.ofNat 64 off) (getReg64 st r) := by
  refine ⟨_, execUnified_push st r hd hs ha, hAddr, rfl, rfl, rfl, hs, hd, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hAddr]⟩

private theorem step_prologue_ok (init : MemAbiInitState) (stackMem0 : Mem)
    (hDisj : StackDisjointFromReadable init.rsp0 init.readable) :
    ∃ st1,
      execStraight blkPrologue (initMemStateFromAbiWithStack [] stackMem0 init) = some st1 ∧
      st1.rsp = init.rsp0 - 96#64 ∧
      st1.rbp = init.rsp0 - 48#64 ∧
      st1.rsp0 = init.rsp0 ∧
      st1.stackAlloc = 96 ∧
      st1.stack = [] ∧
      st1.rspDirty = false ∧
      st1.fault = false ∧
      st1.mem = init.mem0 ∧
      st1.readable = init.readable ∧
      st1.writable = [] ∧
      st1.rbx = init.rsi ∧
      st1.r9 = init.rdx ∧
      st1.r11 = 0x00ff00ff00ff00ff#64 ∧
      st1.r12 = 0x0001000100010001#64 ∧
      evalCond .a st1.flags = some (decide (1073741824 < init.rcx.toNat)) ∧
      ∃ s08 s18 s28,
        AdlerStackSlots init.rsp0 st1.stackMem
          init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
          s08 (BitVec.ofInt 64 (-1)) s18 init.rcx s28 := by
  have hRsp := hDisj.1
  have hlt := init.rsp0.isLt
  have hA20 : (init.rsp0 - 48#64) + 0xffffffffffffffe0#64 = init.rsp0 - 80#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hA10 : (init.rsp0 - 48#64) + 0xfffffffffffffff0#64 = init.rsp0 - 64#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hSubStep : ∀ a : Nat, a ≤ 40 → init.rsp0 - BitVec.ofNat 64 a - 8#64 = init.rsp0 - BitVec.ofNat 64 (a + 8) := by
    intro a ha
    apply bv64_sub_sub_eq_sub
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 a + BitVec.ofNat 64 8).toNat = (BitVec.ofNat 64 (a + 8)).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hR48 : init.rsp0 - 48#64 - 0x30#64 = init.rsp0 - 96#64 :=
    bv64_sub_sub_eq_sub _ _ _ _ (by decide)
  have hEvalA : evalCond .a (X86_64MemSem.subFlags init.rcx 0x40000000#64) =
      some (decide (1073741824 < init.rcx.toNat)) := by
    unfold evalCond X86_64MemSem.subFlags; dsimp only; congr 1
    have h1 : BitVec.ult init.rcx 0x40000000#64 = decide (init.rcx.toNat < 1073741824) := by
      simp [BitVec.ult]
    have h2 : (init.rcx - 0x40000000#64 == 0#64) = decide (init.rcx.toNat = 1073741824) := by
      by_cases he : init.rcx.toNat = 1073741824
      · have hEq : init.rcx = 0x40000000#64 := BitVec.eq_of_toNat_eq he
        rw [hEq]; decide
      · have hne : init.rcx - 0x40000000#64 ≠ 0#64 := by
          intro h0; apply he
          have hadd : init.rcx = 0x40000000#64 := by
            have := congrArg (· + 0x40000000#64) h0
            simpa [BitVec.sub_add_cancel] using this
          rw [hadd]; rfl
        rw [beq_false_of_ne hne, decide_eq_false he]
    rw [h1, h2]
    by_cases hgt : 1073741824 < init.rcx.toNat
    · simp [hgt, show ¬(init.rcx.toNat < 1073741824) by omega, show init.rcx.toNat ≠ 1073741824 by omega]
    · by_cases heq : init.rcx.toNat = 1073741824
      · simp [hgt, heq]
      · simp [hgt, show init.rcx.toNat < 1073741824 by omega]
  let s0 := initMemStateFromAbiWithStack [] stackMem0 init
  have hs0_rsp : s0.rsp = init.rsp0 := rfl
  have hs0_rsp0 : s0.rsp0 = init.rsp0 := rfl
  have hs0_alloc : s0.stackAlloc = 0 := rfl
  have hs0_stk : s0.stack = [] := rfl
  have hs0_dirty : s0.rspDirty = false := rfl
  have hs0_fault : s0.fault = false := rfl
  have hs0_mem : s0.mem = init.mem0 := rfl
  have hs0_rd : s0.readable = init.readable := rfl
  have hs0_wr : s0.writable = [] := rfl
  have hsl0 := slots_init init.rsp0 s0.stackMem
  -- 6 pushes, one opaque `MemState` at a time (zero nested `writeU64`!)
  obtain ⟨s1, hp1, h1rsp, h1rbp, h1r0, h1al, h1st, h1di, h1fa, h1me, h1rd, h1wr, h1si, h1dx, h1cx, _, h1r12, h1r13, h1r14, h1r15, h1sm⟩ :=
    step_prologue_push_one s0 .rbx 8 hs0_dirty hs0_stk (by rw [hs0_alloc]; decide) (by rw [hs0_rsp, hs0_rsp0])
  have hsl1 := slots_set_rbx hRsp hsl0 (v := init.rbx0)
  rw [show writeU64 s0.stackMem (init.rsp0 - 8#64) init.rbx0 = s1.stackMem from by rw [h1sm, hs0_rsp0]; rfl] at hsl1
  obtain ⟨s2, hp2, h2rsp, h2rbp, h2r0, h2al, h2st, h2di, h2fa, h2me, h2rd, h2wr, h2si, h2dx, h2cx, _, _, h2r13, h2r14, h2r15, h2sm⟩ :=
    step_prologue_push_one s1 .r12 16 h1di h1st (by rw [h1al, hs0_alloc]; decide) (by rw [h1rsp, h1r0, hs0_rsp0]; exact hSubStep 8 (by decide))
  have hsl2 := slots_set_r12 hRsp hsl1 (v := init.r12_0)
  rw [show writeU64 s1.stackMem (init.rsp0 - 16#64) init.r12_0 = s2.stackMem from by rw [h2sm, h1r0, hs0_rsp0]; change writeU64 _ _ init.r12_0 = writeU64 _ _ s1.r12; rw [h1r12]; rfl] at hsl2
  obtain ⟨s3, hp3, h3rsp, h3rbp, h3r0, h3al, h3st, h3di, h3fa, h3me, h3rd, h3wr, h3si, h3dx, h3cx, _, _, _, h3r14, h3r15, h3sm⟩ :=
    step_prologue_push_one s2 .r13 24 h2di h2st (by rw [h2al, h1al, hs0_alloc]; decide) (by rw [h2rsp, h2r0, h1r0, hs0_rsp0]; exact hSubStep 16 (by decide))
  have hsl3 := slots_set_r13 hRsp hsl2 (v := init.r13_0)
  rw [show writeU64 s2.stackMem (init.rsp0 - 24#64) init.r13_0 = s3.stackMem from by rw [h3sm, h2r0, h1r0, hs0_rsp0]; change writeU64 _ _ init.r13_0 = writeU64 _ _ s2.r13; rw [h2r13, h1r13]; rfl] at hsl3
  obtain ⟨s4, hp4, h4rsp, h4rbp, h4r0, h4al, h4st, h4di, h4fa, h4me, h4rd, h4wr, h4si, h4dx, h4cx, _, _, _, _, h4r15, h4sm⟩ :=
    step_prologue_push_one s3 .r14 32 h3di h3st (by rw [h3al, h2al, h1al, hs0_alloc]; decide) (by rw [h3rsp, h3r0, h2r0, h1r0, hs0_rsp0]; exact hSubStep 24 (by decide))
  have hsl4 := slots_set_r14 hRsp hsl3 (v := init.r14_0)
  rw [show writeU64 s3.stackMem (init.rsp0 - 32#64) init.r14_0 = s4.stackMem from by rw [h4sm, h3r0, h2r0, h1r0, hs0_rsp0]; change writeU64 _ _ init.r14_0 = writeU64 _ _ s3.r14; rw [h3r14, h2r14, h1r14]; rfl] at hsl4
  obtain ⟨s5, hp5, h5rsp, h5rbp, h5r0, h5al, h5st, h5di, h5fa, h5me, h5rd, h5wr, h5si, h5dx, h5cx, _, _, _, _, _, h5sm⟩ :=
    step_prologue_push_one s4 .r15 40 h4di h4st (by rw [h4al, h3al, h2al, h1al, hs0_alloc]; decide) (by rw [h4rsp, h4r0, h3r0, h2r0, h1r0, hs0_rsp0]; exact hSubStep 32 (by decide))
  have hsl5 := slots_set_r15 hRsp hsl4 (v := init.r15_0)
  rw [show writeU64 s4.stackMem (init.rsp0 - 40#64) init.r15_0 = s5.stackMem from by rw [h5sm, h4r0, h3r0, h2r0, h1r0, hs0_rsp0]; change writeU64 _ _ init.r15_0 = writeU64 _ _ s4.r15; rw [h4r15, h3r15, h2r15, h1r15]; rfl] at hsl5
  obtain ⟨s6, hp6, h6rsp, _, h6r0, h6al, h6st, h6di, h6fa, h6me, h6rd, h6wr, h6si, h6dx, h6cx, _, _, _, _, _, h6sm⟩ :=
    step_prologue_push_one s5 .rbp 48 h5di h5st (by rw [h5al, h4al, h3al, h2al, h1al, hs0_alloc]; decide) (by rw [h5rsp, h5r0, h4r0, h3r0, h2r0, h1r0, hs0_rsp0]; exact hSubStep 40 (by decide))
  have hsl6 := slots_set_rbp hRsp hsl5 (v := init.rbp0)
  rw [show writeU64 s5.stackMem (init.rsp0 - 48#64) init.rbp0 = s6.stackMem from by rw [h6sm, h5r0, h4r0, h3r0, h2r0, h1r0, hs0_rsp0]; change writeU64 _ _ init.rbp0 = writeU64 _ _ s5.rbp; rw [h5rbp, h4rbp, h3rbp, h2rbp, h1rbp]; rfl] at hsl6
  have h6r0' : s6.rsp0 = init.rsp0 := by rw [h6r0, h5r0, h4r0, h3r0, h2r0, h1r0, hs0_rsp0]
  have h6rsp' : s6.rsp = init.rsp0 - 48#64 := by rw [h6rsp, h5r0, h4r0, h3r0, h2r0, h1r0, hs0_rsp0]
  have h6al' : s6.stackAlloc = 48 := by rw [h6al, h5al, h4al, h3al, h2al, h1al, hs0_alloc]
  have h6fa' : s6.fault = false := by rw [h6fa, h5fa, h4fa, h3fa, h2fa, h1fa, hs0_fault]
  have h6me' : s6.mem = init.mem0 := by rw [h6me, h5me, h4me, h3me, h2me, h1me, hs0_mem]
  have h6rd' : s6.readable = init.readable := by rw [h6rd, h5rd, h4rd, h3rd, h2rd, h1rd, hs0_rd]
  have h6wr' : s6.writable = [] := by rw [h6wr, h5wr, h4wr, h3wr, h2wr, h1wr, hs0_wr]
  have h6si' : s6.rsi = init.rsi := by rw [h6si, h5si, h4si, h3si, h2si, h1si]; rfl
  have h6dx' : s6.rdx = init.rdx := by rw [h6dx, h5dx, h4dx, h3dx, h2dx, h1dx]; rfl
  have h6cx' : s6.rcx = init.rcx := by rw [h6cx, h5cx, h4cx, h3cx, h2cx, h1cx]; rfl
  -- Step `mov rbp, rsp; sub rsp, 0x30`
  let s7 : MemState := { s6 with rbp := init.rsp0 - 48#64, rsp := init.rsp0 - 96#64, stackAlloc := 96,
                                 flags := X86_64MemSem.subFlags (init.rsp0 - 48#64) 0x30#64 }
  have hStepFrame : execStraight [.movRR .w64 .rbp .rsp, .aluRI .w64 .sub .rsp 0x30#64] s6 = some s7 := by
    rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, getReg64, setReg64]
    rw [execStraight_cons, execUnified_sub_rsp48 { s6 with rbp := s6.rsp } h6di h6st h6al']; dsimp only; rw [h6rsp', hR48]; rfl
  -- Step store `rcx` to `[rbp-0x20]` -> `s8`
  let s8 : MemState := { s7 with stackMem := writeU64 s6.stackMem (init.rsp0 - 80#64) init.rcx }
  have hStep8 : execUnifiedInstr s7 (.store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rcx) = some s8 := by
    dsimp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64]
    change some (writeMem64Checked s7 ((init.rsp0 - 48#64) + 0xffffffffffffffe0#64) s6.rcx) = some s8
    rw [hA20, h6cx', show init.rsp0 - 80#64 = s7.rsp0 - 80#64 by dsimp only [s7]; rw [h6r0']]
    rw [writeMem64Checked_stack96 (st := s7) (off := 80) init.rcx (by dsimp only [s7]; rw [h6r0']) rfl h6fa' h6wr' (by dsimp only [s7]; rw [h6r0']; exact hRsp) ⟨by decide, by decide⟩]
    dsimp only [s8, s7]; rw [h6r0']
  have hsl8 := slots_set_m20 hRsp hsl6 (v := init.rcx)
  -- Step 5 pure register movs + store `-1` to `[rbp-0x10]` -> `s9`
  let s9a : MemState := { s8 with rax := 0xffffffffffffffff#64, rbx := init.rsi, r9 := init.rdx,
                                  r11 := 0x00ff00ff00ff00ff#64, r12 := 0x0001000100010001#64 }
  let s9 : MemState := { s9a with stackMem := writeU64 s8.stackMem (init.rsp0 - 64#64) 0xffffffffffffffff#64 }
  have hStep9 : execStraight
      [.movRR .w64 .rbx .rsi, .movRR .w64 .r9 .rdx,
       .movImm .w64 .r11 0x00ff00ff00ff00ff#64, .movImm .w64 .r12 0x0001000100010001#64,
       .movImm .w64 .rax 0xffffffffffffffff#64,
       .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax] s8 = some s9 := by
    have hPure : execStraight
        [.movRR .w64 .rbx .rsi, .movRR .w64 .r9 .rdx,
         .movImm .w64 .r11 0x00ff00ff00ff00ff#64, .movImm .w64 .r12 0x0001000100010001#64,
         .movImm .w64 .rax 0xffffffffffffffff#64] s8 = some s9a := by
      unfold execStraight; dsimp only [execUnifiedInstr, execMemInstr, getReg64, setReg64, s9a, s8, s7]
      rw [h6si', h6dx']; rfl
    have hSt : execUnifiedInstr s9a (.store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax) = some s9 := by
      dsimp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64]
      change some (writeMem64Checked s9a ((init.rsp0 - 48#64) + 0xfffffffffffffff0#64) 0xffffffffffffffff#64) = some s9
      rw [hA10, show init.rsp0 - 64#64 = s9a.rsp0 - 64#64 by dsimp only [s9a, s8, s7]; rw [h6r0']]
      rw [writeMem64Checked_stack96 (st := s9a) (off := 64) 0xffffffffffffffff#64 (by dsimp only [s9a, s8, s7]; rw [h6r0']) rfl h6fa' h6wr' (by dsimp only [s9a, s8, s7]; rw [h6r0']; exact hRsp) ⟨by decide, by decide⟩]
      dsimp only [s9, s9a, s8, s7]; rw [h6r0']
    have hSp : ([.movRR .w64 .rbx .rsi, .movRR .w64 .r9 .rdx,
        .movImm .w64 .r11 0x00ff00ff00ff00ff#64, .movImm .w64 .r12 0x0001000100010001#64,
        .movImm .w64 .rax 0xffffffffffffffff#64,
        .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax] : List X86MemInstr) =
        [.movRR .w64 .rbx .rsi, .movRR .w64 .r9 .rdx,
         .movImm .w64 .r11 0x00ff00ff00ff00ff#64, .movImm .w64 .r12 0x0001000100010001#64,
         .movImm .w64 .rax 0xffffffffffffffff#64] ++
        [.store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax] := rfl
    rw [hSp, execStraight_append, hPure]; dsimp only; rw [execStraight_cons, hSt]; rfl
  have hsl9 := slots_set_m10 hRsp hsl8 (v := BitVec.ofInt 64 (-1))
  -- Step `cmp [rbp-0x20], 0x40000000` -> `s10`
  let s10 : MemState := { s9 with flags := X86_64MemSem.subFlags init.rcx 0x40000000#64 }
  have hStep10 : execUnifiedInstr s9 (.aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } 0x40000000#64) = some s10 := by
    have hRd : readMem64Checked s9 ((init.rsp0 - 48#64) + 0xffffffffffffffe0#64) = (readU64 s9.stackMem (init.rsp0 - 80#64), s9) := by
      rw [hA20, show init.rsp0 - 80#64 = s9.rsp0 - 80#64 by dsimp only [s9, s9a, s8, s7]; rw [h6r0']]
      rw [readMem64Checked_stack96 (st := s9) (off := 80) (by dsimp only [s9, s9a, s8, s7]; rw [h6r0']) rfl h6fa' h6wr' (by dsimp only [s9, s9a, s8, s7]; rw [h6r0', h6rd']; exact hDisj) ⟨by decide, by decide⟩]
    dsimp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64]
    change some { (readMem64Checked s9 ((init.rsp0 - 48#64) + 0xffffffffffffffe0#64)).2 with
      flags := X86_64MemSem.subFlags (readMem64Checked s9 ((init.rsp0 - 48#64) + 0xffffffffffffffe0#64)).1 0x40000000#64 } = some s10
    rw [hRd]; dsimp only
    have hm20 : readU64 s9.stackMem (init.rsp0 - 80#64) = init.rcx := hsl9.m20
    rw [hm20]
  have hFull : execStraight blkPrologue s0 = some s10 := by
    unfold blkPrologue
    rw [execStraight_cons, hp1]; dsimp only
    rw [execStraight_cons, hp2]; dsimp only
    rw [execStraight_cons, hp3]; dsimp only
    rw [execStraight_cons, hp4]; dsimp only
    rw [execStraight_cons, hp5]; dsimp only
    rw [execStraight_cons, hp6]; dsimp only
    have hRest :
        ([.movRR .w64 .rbp .rsp, .aluRI .w64 .sub .rsp 0x30#64,
          .store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rcx,
          .movRR .w64 .rbx .rsi, .movRR .w64 .r9 .rdx,
          .movImm .w64 .r11 0x00ff00ff00ff00ff#64, .movImm .w64 .r12 0x0001000100010001#64,
          .movImm .w64 .rax 0xffffffffffffffff#64,
          .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax,
          .aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } 0x40000000#64] : List X86MemInstr) =
        [.movRR .w64 .rbp .rsp, .aluRI .w64 .sub .rsp 0x30#64] ++
        ([.store .w64 { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } .rcx] ++
         ([.movRR .w64 .rbx .rsi, .movRR .w64 .r9 .rdx,
           .movImm .w64 .r11 0x00ff00ff00ff00ff#64, .movImm .w64 .r12 0x0001000100010001#64,
           .movImm .w64 .rax 0xffffffffffffffff#64,
           .store .w64 { base := some .rbp, index := none, disp := some 0xfffffffffffffff0#64 } .rax] ++
          [.aluMI .w64 .cmp { base := some .rbp, index := none, disp := some 0xffffffffffffffe0#64 } 0x40000000#64])) := rfl
    rw [hRest, execStraight_append, hStepFrame]; dsimp only
    rw [execStraight_append, execStraight_cons, hStep8]; dsimp only [execStraight]
    rw [execStraight_append, hStep9]; dsimp only
    rw [execStraight_cons, hStep10]; rfl
  exact ⟨s10, hFull, rfl, rfl, h6r0', rfl, h6st, h6di, h6fa', h6me', h6rd', h6wr', rfl, rfl, rfl, rfl, hEvalA, _, _, _, hsl9⟩

private theorem step_epilogue_ok {st : MemState} {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 retVal s18 s20 s28 : BitVec 64}
    (hRsp : st.rsp = st.rsp0 - 96#64) (hRbp : st.rbp = st.rsp0 - 48#64)
    (hAlloc : st.stackAlloc = 96) (hStk : st.stack = []) (hDirty : st.rspDirty = false)
    (hFault : st.fault = false) (hWr : st.writable = [])
    (hDisj : StackDisjointFromReadable st.rsp0 st.readable)
    (hSlots : AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 retVal s18 s20 s28) :
    ∃ st', execStraight blkEpilogue st = some st' ∧
      st'.rax = retVal ∧ st'.rbx = rbx0 ∧ st'.rbp = rbp0 ∧
      st'.r12 = r12_0 ∧ st'.r13 = r13_0 ∧ st'.r14 = r14_0 ∧ st'.r15 = r15_0 ∧
      st'.rsp = st.rsp0 ∧ st'.stackAlloc = 0 ∧ st'.stack = [] ∧
      st'.rspDirty = false ∧ st'.fault = false ∧ st'.mem = st.mem := by
  have hlt := st.rsp0.isLt
  have hRspGe := hDisj.1
  have hA10 : (st.rsp0 - 48#64) + 0xfffffffffffffff0#64 = st.rsp0 - 64#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hAdd48 : (st.rsp0 - 96#64) + 0x30#64 = st.rsp0 - 48#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hP1 : (st.rsp0 - 48#64) + 8#64 = st.rsp0 - 40#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hP2 : (st.rsp0 - 40#64) + 8#64 = st.rsp0 - 32#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hP3 : (st.rsp0 - 32#64) + 8#64 = st.rsp0 - 24#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hP4 : (st.rsp0 - 24#64) + 8#64 = st.rsp0 - 16#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hP5 : (st.rsp0 - 16#64) + 8#64 = st.rsp0 - 8#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hP6 : (st.rsp0 - 8#64) + 8#64 = st.rsp0 :=
    bv64_sub_add_self _ _
  have hRunEpi : ∃ st', execStraight blkEpilogue st = some st' ∧
      st'.rax = retVal ∧ st'.rbx = rbx0 ∧ st'.rbp = rbp0 ∧
      st'.r12 = r12_0 ∧ st'.r13 = r13_0 ∧ st'.r14 = r14_0 ∧ st'.r15 = r15_0 ∧
      st'.rsp = st.rsp0 ∧ st'.stackAlloc = 0 ∧ st'.stack = [] ∧
      st'.rspDirty = false ∧ st'.fault = false ∧ st'.mem = st.mem := by
    let st1 : MemState := { st with rax := retVal }
    let st2 : MemState := { st1 with rsp := st.rsp0 - 48#64, stackAlloc := 48,
                                     flags := X86_64MemSem.addFlags (st.rsp0 - 96#64) 0x30#64 }
    let st3 : MemState := { st2 with rsp := st.rsp0 - 40#64, stackAlloc := 40, rbp := rbp0 }
    let st4 : MemState := { st3 with rsp := st.rsp0 - 32#64, stackAlloc := 32, r15 := r15_0 }
    let st5 : MemState := { st4 with rsp := st.rsp0 - 24#64, stackAlloc := 24, r14 := r14_0 }
    let st6 : MemState := { st5 with rsp := st.rsp0 - 16#64, stackAlloc := 16, r13 := r13_0 }
    let st7 : MemState := { st6 with rsp := st.rsp0 - 8#64, stackAlloc := 8, r12 := r12_0 }
    let st8 : MemState := { st7 with rsp := st.rsp0, stackAlloc := 0, rbx := rbx0 }
    have hE : execStraight blkEpilogue st = some st8 := by
      unfold blkEpilogue
      rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64]
      rw [hRbp, hA10, readMem64Checked_stack96 (off := 64) hRsp hAlloc hFault hWr hDisj ⟨by decide, by decide⟩, hSlots.m10]
      dsimp only [setReg64]
      rw [execStraight_cons, execUnified_add_rsp48 st1 hDirty hStk hAlloc]; dsimp only; rw [hRsp, hAdd48]
      rw [execStraight_cons, execUnified_pop st2 .rbp hDirty hStk (show 8 ≤ (48 : Nat) by decide)]; dsimp only [setReg64, st2, st1]; rw [hSlots.rbp, hP1]
      rw [execStraight_cons, execUnified_pop st3 .r15 hDirty hStk (show 8 ≤ (40 : Nat) by decide)]; dsimp only [setReg64, st3, st2, st1]; rw [hSlots.r15, hP2]
      rw [execStraight_cons, execUnified_pop st4 .r14 hDirty hStk (show 8 ≤ (32 : Nat) by decide)]; dsimp only [setReg64, st4, st3, st2, st1]; rw [hSlots.r14, hP3]
      rw [execStraight_cons, execUnified_pop st5 .r13 hDirty hStk (show 8 ≤ (24 : Nat) by decide)]; dsimp only [setReg64, st5, st4, st3, st2, st1]; rw [hSlots.r13, hP4]
      rw [execStraight_cons, execUnified_pop st6 .r12 hDirty hStk (show 8 ≤ (16 : Nat) by decide)]; dsimp only [setReg64, st6, st5, st4, st3, st2, st1]; rw [hSlots.r12, hP5]
      rw [execStraight_cons, execUnified_pop st7 .rbx hDirty hStk (show 8 ≤ (8 : Nat) by decide)]; dsimp only [setReg64, st7, st6, st5, st4, st3, st2, st1]; rw [hSlots.rbx, hP6]
      rfl
    exact ⟨st8, hE, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hStk, hDirty, hFault, rfl⟩
  exact hRunEpi

private theorem execStraight_imul2_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d * getReg64 s r) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.imul2 .w64 d r :: rest) s = some s' ∧ Q s' := h _

private theorem execStraight_imul3_64 {s : MemState} {d r : Reg} {imm : BitVec 64} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s r * imm) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.imul3 .w64 d r imm :: rest) s = some s' ∧ Q s' := h _

private theorem execStraight_shr_64 {s : MemState} {d : Reg} {k : Nat} {rest : List X86MemInstr} {Q : MemState → Prop}
    (hk : 0 < k) (hk64 : k < 64)
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d >>> BitVec.ofNat 64 k) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.shift .w64 .shr d (.imm k) :: rest) s = some s' ∧ Q s' := by
  have hm : k % 64 = k := Nat.mod_eq_of_lt hk64
  have hShift : (execShift64 .shr (getReg64 s d) (.imm k) s).1 = getReg64 s d >>> BitVec.ofNat 64 k := by
    unfold execShift64
    change (match k % 64 with
      | 0 => (getReg64 s d, s.flags)
      | 1 => (getReg64 s d >>> 1#64, _)
      | _ => (getReg64 s d >>> BitVec.ofNat 64 (k % 64), _)).1 = _
    rw [hm]
    cases k with
    | zero => omega
    | succ k' => cases k' <;> rfl
  have hEq : execStraight (.shift .w64 .shr d (.imm k) :: rest) s =
      execStraight rest { setReg64 s d (getReg64 s d >>> BitVec.ofNat 64 k) with
                          flags := (execShift64 .shr (getReg64 s d) (.imm k) s).2 } := by
    rw [execStraight_cons]; unfold execUnifiedInstr execMemInstr; dsimp only; rw [hShift]
  rw [hEq]; exact h _

private theorem execStraight_shl_64 {s : MemState} {d : Reg} {k : Nat} {rest : List X86MemInstr} {Q : MemState → Prop}
    (hk : 0 < k) (hk64 : k < 64)
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d <<< BitVec.ofNat 64 k) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.shift .w64 .shl d (.imm k) :: rest) s = some s' ∧ Q s' := by
  have hm : k % 64 = k := Nat.mod_eq_of_lt hk64
  have hShift : (execShift64 .shl (getReg64 s d) (.imm k) s).1 = getReg64 s d <<< BitVec.ofNat 64 k := by
    unfold execShift64
    change (match k % 64 with
      | 0 => (getReg64 s d, s.flags)
      | 1 => (getReg64 s d <<< 1#64, _)
      | _ => (getReg64 s d <<< BitVec.ofNat 64 (k % 64), _)).1 = _
    rw [hm]
    cases k with
    | zero => omega
    | succ k' => cases k' <;> rfl
  have hEq : execStraight (.shift .w64 .shl d (.imm k) :: rest) s =
      execStraight rest { setReg64 s d (getReg64 s d <<< BitVec.ofNat 64 k) with
                          flags := (execShift64 .shl (getReg64 s d) (.imm k) s).2 } := by
    rw [execStraight_cons]; unfold execUnifiedInstr execMemInstr; dsimp only; rw [hShift]
  rw [hEq]; exact h _

private theorem execStraight_movRR_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∃ s', execStraight rest (setReg64 s d (getReg64 s r)) = some s' ∧ Q s') :
    ∃ s', execStraight (.movRR .w64 d r :: rest) s = some s' ∧ Q s' := h

private theorem execStraight_movImm_64 {s : MemState} {d : Reg} {v : BitVec 64} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∃ s', execStraight rest (setReg64 s d v) = some s' ∧ Q s') :
    ∃ s', execStraight (.movImm .w64 d v :: rest) s = some s' ∧ Q s' := h

private theorem execStraight_lea_64 {s : MemState} {d : Reg} {a : MemAddr} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∃ s', execStraight rest (setReg64 s d (evalMemAddr s a)) = some s' ∧ Q s') :
    ∃ s', execStraight (.lea .w64 d a :: rest) s = some s' ∧ Q s' := h

private theorem execStraight_and_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d &&& getReg64 s r) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRR .w64 .and d r :: rest) s = some s' ∧ Q s' := h _

private theorem execStraight_andImm_64 {s : MemState} {d : Reg} {v : BitVec 64} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d &&& v) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRI .w64 .and d v :: rest) s = some s' ∧ Q s' := h _

private theorem execStraight_add_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d + getReg64 s r) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRR .w64 .add d r :: rest) s = some s' ∧ Q s' := h _

private theorem execStraight_sub_ne_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (hne : X86_64MemSem.regEqb d r = false)
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d - getReg64 s r) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRR .w64 .sub d r :: rest) s = some s' ∧ Q s' := by
  have hEq : execStraight (.aluRR .w64 .sub d r :: rest) s =
      execStraight rest { setReg64 s d (getReg64 s d - getReg64 s r) with
                          flags := (aluEval .sub (getReg64 s d) (getReg64 s r)).2 } := by
    rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr]; rw [hne]; rfl
  rw [hEq]; exact h _

private theorem execStraight_or_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d ||| getReg64 s r) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRR .w64 .or d r :: rest) s = some s' ∧ Q s' := h _

private theorem execStraight_inc_64 {s : MemState} {d : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (hd : d ≠ .rsp)
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d + 1#64) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.inc .w64 d :: rest) s = some s' ∧ Q s' := by
  cases d <;> first | exact absurd rfl hd | exact h _

private theorem execStraight_xorSelf_32 {s : MemState} {d : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d 0#64 with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRR .w32 .xor d d :: rest) s = some s' ∧ Q s' := by
  have hEq : X86_64MemSem.regEqb d d = true := by cases d <;> rfl
  have hStep : execStraight (.aluRR .w32 .xor d d :: rest) s =
      execStraight rest { setReg64 s d 0#64 with
                          flags := { zf := some true, sf := some false, of := some false, cf := some false } } := by
    rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr]; rw [hEq]
  rw [hStep]; exact h _

private theorem execStraight_load_stack96 {s : MemState} {d : Reg} {disp : BitVec 64} {off : Nat}
    {rest : List X86MemInstr} {Q : MemState → Prop}
    (hRbp : s.rbp = s.rsp0 - 48#64) (hRsp : s.rsp = s.rsp0 - 96#64)
    (hAlloc : s.stackAlloc = 96) (hFault : s.fault = false) (hWr : s.writable = [])
    (hDisj : StackDisjointFromReadable s.rsp0 s.readable)
    (hOff : 8 ≤ off ∧ off ≤ 96)
    (hDisp : (s.rsp0 - 48#64) + disp = s.rsp0 - BitVec.ofNat 64 off)
    (h : ∃ s', execStraight rest (setReg64 s d (readU64 s.stackMem (s.rsp0 - BitVec.ofNat 64 off))) = some s' ∧ Q s') :
    ∃ s', execStraight (.load .w64 d { base := some .rbp, index := none, disp := some disp } :: rest) s = some s' ∧ Q s' := by
  rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64]
  rw [hRbp, hDisp, readMem64Checked_stack96 (off := off) hRsp hAlloc hFault hWr hDisj hOff]
  exact h

private theorem execStraight_store_stack96 {s : MemState} {r : Reg} {disp : BitVec 64} {off : Nat}
    {rest : List X86MemInstr} {Q : MemState → Prop}
    (hRbp : s.rbp = s.rsp0 - 48#64) (hRsp : s.rsp = s.rsp0 - 96#64)
    (hAlloc : s.stackAlloc = 96) (hFault : s.fault = false) (hWr : s.writable = [])
    (hRspGe : 96 ≤ s.rsp0.toNat) (hOff : 8 ≤ off ∧ off ≤ 96)
    (hDisp : (s.rsp0 - 48#64) + disp = s.rsp0 - BitVec.ofNat 64 off)
    (h : ∃ s', execStraight rest { s with stackMem := writeU64 s.stackMem (s.rsp0 - BitVec.ofNat 64 off) (getReg64 s r) } = some s' ∧ Q s') :
    ∃ s', execStraight (.store .w64 { base := some .rbp, index := none, disp := some disp } r :: rest) s = some s' ∧ Q s' := by
  rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, evalMemAddr]
  rw [show getReg64 s .rbp = s.rbp from rfl, hRbp, hDisp,
      writeMem64Checked_stack96 (off := off) (getReg64 s r) hRsp hAlloc hFault hWr hRspGe hOff]
  exact h

private theorem execUnifiedLoop_jcc_true {fuel : Nat} {prog : List DecodedMemInstr}
    {pc nextPc tgt : Nat} {cc : CondCode} {retAddr : BitVec 64} {st : MemState}
    (hF : findInstr prog pc = some { offset := pc, nextPc := nextPc, instr := .jcc cc tgt })
    (hC : evalCond cc st.flags = some true) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st = execUnifiedLoop fuel prog tgt retAddr st := by
  rw [execUnifiedLoop.eq_2, hF]; dsimp only; rw [hC]

private theorem execUnifiedLoop_jcc_false {fuel : Nat} {prog : List DecodedMemInstr}
    {pc nextPc tgt : Nat} {cc : CondCode} {retAddr : BitVec 64} {st : MemState}
    (hF : findInstr prog pc = some { offset := pc, nextPc := nextPc, instr := .jcc cc tgt })
    (hC : evalCond cc st.flags = some false) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st = execUnifiedLoop fuel prog nextPc retAddr st := by
  rw [execUnifiedLoop.eq_2, hF]; dsimp only; rw [hC]

private theorem execUnifiedLoop_jmp {fuel : Nat} {prog : List DecodedMemInstr}
    {pc nextPc tgt : Nat} {retAddr : BitVec 64} {st : MemState}
    (hF : findInstr prog pc = some { offset := pc, nextPc := nextPc, instr := .jmp tgt }) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st = execUnifiedLoop fuel prog tgt retAddr st := by
  rw [execUnifiedLoop.eq_2, hF]

private theorem execUnifiedLoop_ret {fuel : Nat} {prog : List DecodedMemInstr}
    {pc nextPc : Nat} {retAddr : BitVec 64} {st : MemState}
    (hF : findInstr prog pc = some { offset := pc, nextPc := nextPc, instr := .ret })
    (hDirty : st.rspDirty = false) (hStk : st.stack = []) (hAlloc : st.stackAlloc = 0) (hFault : st.fault = false) :
    execUnifiedLoop (fuel + 1) prog pc retAddr st =
      some { rax := st.rax, rbx := st.rbx, rbp := st.rbp,
             r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
             rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem } := by
  unfold execUnifiedLoop; rw [hF]; simp [hDirty, hStk, hAlloc, hFault]

private theorem execStraight_addImm_64 {s : MemState} {d : Reg} {v : BitVec 64} {rest : List X86MemInstr} {Q : MemState → Prop}
    (hd : d ≠ .rsp)
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d + v) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRI .w64 .add d v :: rest) s = some s' ∧ Q s' := by
  cases d <;> first | exact absurd rfl hd | exact h _

private theorem execStraight_xor_ne_64 {s : MemState} {d r : Reg} {rest : List X86MemInstr} {Q : MemState → Prop}
    (hne : X86_64MemSem.regEqb d r = false)
    (h : ∀ fl, ∃ s', execStraight rest { setReg64 s d (getReg64 s d ^^^ getReg64 s r) with flags := fl } = some s' ∧ Q s') :
    ∃ s', execStraight (.aluRR .w64 .xor d r :: rest) s = some s' ∧ Q s' := by
  have hEq : execStraight (.aluRR .w64 .xor d r :: rest) s =
      execStraight rest { setReg64 s d (getReg64 s d ^^^ getReg64 s r) with
                          flags := (aluEval .xor (getReg64 s d) (getReg64 s r)).2 } := by
    rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr]; rw [hne]; rfl
  rw [hEq]; exact h _

private theorem execStraight_cmp_setae_movzx_64 {s : MemState} {src dst : Reg} {imm : BitVec 64}
    {rest : List X86MemInstr} {Q : MemState → Prop}
    (h : ∀ fl rax',
      ∃ s', execStraight rest
        (setReg64 { s with rax := rax', flags := fl } dst
            (BitVec.zeroExtend 64 (cond (!BitVec.ult (getReg64 s src) imm) 1#8 0#8))) = some s' ∧ Q s') :
    ∃ s', execStraight
      (.aluRI .w64 .cmp src imm :: .setcc .ae (.lo .rax) :: .movzx8 dst (.lo .rax) :: rest) s = some s' ∧ Q s' := by
  have hlo8 : ∀ (x : BitVec 64) (v : BitVec 8),
      BitVec.extractLsb' 0 8 ((x &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 v) = v := by
    intro x v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    have hm : (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [hm, Bool.and_false, Bool.false_or, hi, show i < 64 by omega, decide_true, Bool.true_and]
  rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, aluEval, X86_64MemSem.subFlags]
  rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, evalCond]
  rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, getReg8, setReg8]
  cases hu : BitVec.ult (getReg64 s src) imm
  · simp only [hu, Bool.not_false, ↓reduceIte, Bool.cond_true] at h ⊢
    have hR : ∀ fl, getReg64 (setReg64 { s with flags := fl } .rax
        ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 1#8)) .rax =
        (s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 1#8 := fun _ => rfl
    change ∃ s', execStraight rest
      (setReg64 (setReg64 { s with flags := _ } .rax ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 1#8))
        dst (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8
          (getReg64 (setReg64 { s with flags := _ } .rax ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 1#8)) .rax)))) = some s' ∧ Q s'
    rw [hR, hlo8]
    exact h _ ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 1#8)
  · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.cond_false] at h ⊢
    have hR : ∀ fl, getReg64 (setReg64 { s with flags := fl } .rax
        ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 0#8)) .rax =
        (s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 0#8 := fun _ => rfl
    change ∃ s', execStraight rest
      (setReg64 (setReg64 { s with flags := _ } .rax ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 0#8))
        dst (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8
          (getReg64 (setReg64 { s with flags := _ } .rax ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 0#8)) .rax)))) = some s' ∧ Q s'
    rw [hR, hlo8]
    exact h _ ((s.rax &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 0#8)

private theorem exec_blkSwarW0Pure (s : MemState) :
    ∃ s', execStraight blkSwarW0Pure s = some s' ∧
      s'.r8 = s.r8 &&& s.r11 ∧
      s'.r9 = (s.r8 ^^^ (s.r8 &&& s.r11)) >>> 8#64 ∧
      s'.rdi = ((s.r8 &&& s.r11) + ((s.r8 ^^^ (s.r8 &&& s.r11)) >>> 8#64)) * 3#64 ∧
      s'.r10 = s.r10 ∧ s'.r11 = s.r11 ∧ s'.r12 = s.r12 ∧ s'.rsi = s.rsi ∧ s'.r14 = s.r14 ∧
      s'.rbp = s.rbp ∧ s'.rsp = s.rsp ∧ s'.rsp0 = s.rsp0 ∧ s'.stackAlloc = s.stackAlloc ∧
      s'.stack = s.stack ∧ s'.rspDirty = s.rspDirty ∧ s'.fault = s.fault ∧ s'.mem = s.mem ∧
      s'.stackMem = s.stackMem ∧ s'.readable = s.readable ∧ s'.writable = s.writable := by
  unfold blkSwarW0Pure
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_and_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_xor_ne_64 rfl; intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_imul3_64; intro fl4; dsimp only [getReg64, setReg64, execStraight]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_blkSwarW1Pure (s : MemState) :
    ∃ s', execStraight blkSwarW1Pure s = some s' ∧
      s'.r8 = s.r8 + (s.r13 &&& s.r11) ∧
      s'.r9 = s.r9 + ((s.r13 ^^^ (s.r13 &&& s.r11)) >>> 8#64) ∧
      s'.rdi = s.rdi + (((s.r13 &&& s.r11) + ((s.r13 ^^^ (s.r13 &&& s.r11)) >>> 8#64)) +
                        ((s.r13 &&& s.r11) + ((s.r13 ^^^ (s.r13 &&& s.r11)) >>> 8#64))) ∧
      s'.r10 = s.r10 ∧ s'.r11 = s.r11 ∧ s'.r12 = s.r12 ∧ s'.rsi = s.rsi ∧ s'.r14 = s.r14 ∧
      s'.rbp = s.rbp ∧ s'.rsp = s.rsp ∧ s'.rsp0 = s.rsp0 ∧ s'.stackAlloc = s.stackAlloc ∧
      s'.stack = s.stack ∧ s'.rspDirty = s.rspDirty ∧ s'.fault = s.fault ∧ s'.mem = s.mem ∧
      s'.stackMem = s.stackMem ∧ s'.readable = s.readable ∧ s'.writable = s.writable := by
  unfold blkSwarW1Pure
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_and_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_xor_ne_64 rfl; intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_add_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_add_64; intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_add_64; intro fl6; dsimp only [getReg64, setReg64, execStraight]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_blkSwarW2Pure (s : MemState) :
    ∃ s', execStraight blkSwarW2Pure s = some s' ∧
      s'.r8 = s.r8 + (s.r13 &&& s.r11) ∧
      s'.r9 = s.r9 + ((s.r13 ^^^ (s.r13 &&& s.r11)) >>> 8#64) ∧
      s'.rdi = s.rdi + ((s.r13 &&& s.r11) + ((s.r13 ^^^ (s.r13 &&& s.r11)) >>> 8#64)) ∧
      s'.r10 = s.r10 ∧ s'.r11 = s.r11 ∧ s'.r12 = s.r12 ∧ s'.rsi = s.rsi ∧ s'.r14 = s.r14 ∧
      s'.rbp = s.rbp ∧ s'.rsp = s.rsp ∧ s'.rsp0 = s.rsp0 ∧ s'.stackAlloc = s.stackAlloc ∧
      s'.stack = s.stack ∧ s'.rspDirty = s.rspDirty ∧ s'.fault = s.fault ∧ s'.mem = s.mem ∧
      s'.stackMem = s.stackMem ∧ s'.readable = s.readable ∧ s'.writable = s.writable := by
  unfold blkSwarW2Pure
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_and_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_xor_ne_64 rfl; intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_add_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_add_64; intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_add_64; intro fl6; dsimp only [getReg64, setReg64, execStraight]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_blkSwarW3Pure (s : MemState) :
    ∃ s', execStraight blkSwarW3Pure s = some s' ∧
      s'.r8 = s.r8 + (s.rbx &&& s.r11) ∧
      s'.r9 = s.r9 + ((s.rbx ^^^ (s.rbx &&& s.r11)) >>> 8#64) ∧
      s'.rdi = s.rdi ∧
      s'.r10 = s.r10 ∧ s'.r11 = s.r11 ∧ s'.r12 = s.r12 ∧ s'.rsi = s.rsi ∧ s'.r14 = s.r14 ∧
      s'.rbp = s.rbp ∧ s'.rsp = s.rsp ∧ s'.rsp0 = s.rsp0 ∧ s'.stackAlloc = s.stackAlloc ∧
      s'.stack = s.stack ∧ s'.rspDirty = s.rspDirty ∧ s'.fault = s.fault ∧ s'.mem = s.mem ∧
      s'.stackMem = s.stackMem ∧ s'.readable = s.readable ∧ s'.writable = s.writable := by
  unfold blkSwarW3Pure
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_and_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_xor_ne_64 rfl; intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_add_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_add_64; intro fl5; dsimp only [getReg64, setReg64, execStraight]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_blkSwarCombA (s : MemState) :
    ∃ s', execStraight (blkSwarCombPure.take 15) s = some s' ∧
      s'.r15 = (((s.r8 + s.r9) * s.r12) >>> 48#64) ∧
      s'.r13 = ((s.rdi * s.r12) >>> 48#64) ∧
      s'.rdi = s.r8 * 0x0008000600040002#64 ∧
      s'.r8 = s.r9 * 0x0007000500030001#64 ∧
      s'.r10 = s.r10 ∧ s'.r11 = s.r11 ∧ s'.r12 = s.r12 ∧ s'.rsi = s.rsi ∧ s'.r14 = s.r14 ∧
      s'.rbp = s.rbp ∧ s'.rsp = s.rsp ∧ s'.rsp0 = s.rsp0 ∧ s'.stackAlloc = s.stackAlloc ∧
      s'.stack = s.stack ∧ s'.rspDirty = s.rspDirty ∧ s'.fault = s.fault ∧ s'.mem = s.mem ∧
      s'.stackMem = s.stackMem ∧ s'.readable = s.readable ∧ s'.writable = s.writable := by
  change ∃ s', execStraight
    [.lea .w64 .rbx { base := some .r8, index := some (.r9, 0), disp := none },
     .movRR .w64 .r13 .rbx, .imul2 .w64 .r13 .r12, .movRR .w64 .r15 .r13, .shift .w64 .shr .r15 (.imm 48),
     .movRR .w64 .rbx .rdi, .imul2 .w64 .rbx .r12, .movRR .w64 .r13 .rbx, .shift .w64 .shr .r13 (.imm 48),
     .movRR .w64 .rdi .r8, .movImm .w64 .rcx 0x0008000600040002#64, .imul2 .w64 .rdi .rcx,
     .movRR .w64 .r8 .r9, .movImm .w64 .rcx 0x0007000500030001#64, .imul2 .w64 .r8 .rcx] s = some s' ∧ _
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_imul2_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_imul2_64; intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_movImm_64; dsimp only [setReg64]
  apply execStraight_imul2_64; intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_movImm_64; dsimp only [setReg64]
  apply execStraight_imul2_64; intro fl6; dsimp only [getReg64, setReg64, execStraight]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_blkSwarCombB (s : MemState) :
    ∃ s', execStraight (blkSwarCombPure.drop 15) s = some s' ∧
      s'.rsi = s.rsi + s.r15 ∧
      s'.r14 = s.r14 + (s.rsi <<< 5#64) + (s.r13 <<< 3#64) + ((s.rdi + s.r8) >>> 48#64) ∧
      s'.r10 = s.r10 + 32#64 ∧ s'.r11 = s.r11 ∧ s'.r12 = s.r12 ∧
      s'.rbp = s.rbp ∧ s'.rsp = s.rsp ∧ s'.rsp0 = s.rsp0 ∧ s'.stackAlloc = s.stackAlloc ∧
      s'.stack = s.stack ∧ s'.rspDirty = s.rspDirty ∧ s'.fault = s.fault ∧ s'.mem = s.mem ∧
      s'.stackMem = s.stackMem ∧ s'.readable = s.readable ∧ s'.writable = s.writable := by
  change ∃ s', execStraight
    [.lea .w64 .r9 { base := some .rdi, index := some (.r8, 0), disp := none },
     .movRR .w64 .rbx .r9, .shift .w64 .shr .rbx (.imm 48),
     .movRR .w64 .r9 .rsi, .shift .w64 .shl .r9 (.imm 5),
     .movRR .w64 .rdi .r13, .shift .w64 .shl .rdi (.imm 3),
     .lea .w64 .r8 { base := some .r14, index := some (.r9, 0), disp := none },
     .lea .w64 .r9 { base := some .r8, index := some (.rdi, 0), disp := none },
     .lea .w64 .r14 { base := some .r9, index := some (.rbx, 0), disp := none },
     .aluRR .w64 .add .rsi .r15, .aluRI .w64 .add .r10 0x20#64] s = some s' ∧ _
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shl_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shl_64 (by decide) (by decide); intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_add_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_addImm_64 (by decide); intro fl5; dsimp only [getReg64, setReg64, execStraight]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact symbolic stepping of the 73-instruction 32-byte SWAR body (`blkSwarBody32`) directly
    refining `NobleAdler32SwarProof.swarBlock32Step` and `adler32Raw`! -/
private theorem step_swarBody32_ok {st : MemState} {s1 s2 : Nat}
    {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 idx s10 s18 s20 s28 : BitVec 64}
    (hRbp : st.rbp = st.rsp0 - 48#64) (hRsp : st.rsp = st.rsp0 - 96#64)
    (hAlloc : st.stackAlloc = 96) (hStk : st.stack = []) (hDirty : st.rspDirty = false)
    (hFault : st.fault = false) (hWr : st.writable = [])
    (hDisj : StackDisjointFromReadable st.rsp0 st.readable)
    (hR11 : st.r11 = 0x00ff00ff00ff00ff#64) (hR12 : st.r12 = 0x0001000100010001#64)
    (hS1 : st.rsi = BitVec.ofNat 64 s1) (hS2 : st.r14 = BitVec.ofNat 64 s2)
    (hSlots : AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 idx s10 s18 s20 s28)
    (hNw : st.r10.toNat + 32 ≤ 2 ^ 64)
    (hRd0 : inAnyRangeSpanB st.r10 8 st.readable = true)
    (hRd1 : inAnyRangeSpanB (st.r10 + 8#64) 8 st.readable = true)
    (hRd2 : inAnyRangeSpanB (st.r10 + 16#64) 8 st.readable = true)
    (hRd3 : inAnyRangeSpanB (st.r10 + 24#64) 8 st.readable = true) :
    let bs32 := (List.range 32).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)
    let res := adler32Raw s1 s2 bs32
    ∃ st', execStraight blkSwarBody32 st = some st' ∧
      st'.rsi = BitVec.ofNat 64 res.1 ∧
      st'.r14 = BitVec.ofNat 64 res.2 ∧
      st'.r10 = st.r10 + 32#64 ∧
      st'.r11 = 0x00ff00ff00ff00ff#64 ∧
      st'.r12 = 0x0001000100010001#64 ∧
      st'.rbp = st.rbp ∧ st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = 96 ∧ st'.stack = [] ∧ st'.rspDirty = false ∧
      st'.fault = false ∧ st'.mem = st.mem ∧ st'.readable = st.readable ∧ st'.writable = [] ∧
      AdlerStackSlots st.rsp0 st'.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (idx + 1#64) s10 s18 s20 s28 := by
  dsimp only
  let bs32 := (List.range 32).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)
  have hLen32 : bs32.length = 32 := by simp [bs32]
  have hSwarEq : swarBlock32Step s1 s2 bs32 = adler32Raw s1 s2 bs32 :=
    swarBlock32_refines_adler32Raw s1 s2 bs32 hLen32
  have hByteAt : ∀ k : Nat, k < 32 → byteAt bs32 k = (st.mem (st.r10 + BitVec.ofNat 64 k)).toNat := by
    intro k hk
    simp [byteAt, bs32, List.getD, hk]
  have hAddrAdd : ∀ (off k : Nat),
      (st.r10 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = st.r10 + BitVec.ofNat 64 (off + k) := by
    intro off k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hw0 := readU64_swar_even_odd_lanes st.mem st.r10 (by omega)
  have hw1 := readU64_swar_even_odd_lanes st.mem (st.r10 + 8#64) (by rw [bv64_add_small_toNat (by omega)]; omega)
  have hw2 := readU64_swar_even_odd_lanes st.mem (st.r10 + 16#64) (by rw [bv64_add_small_toNat (by omega)]; omega)
  have hw3 := readU64_swar_even_odd_lanes st.mem (st.r10 + 24#64) (by rw [bv64_add_small_toNat (by omega)]; omega)
  have hA08 : (st.rsp0 - 48#64) + 0xfffffffffffffff8#64 = st.rsp0 - 56#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  -- Evaluate the 73-instruction sequence via 5 clean straight-line segments (zero deep nesting)
  have hLoad0 : execUnifiedInstr st (.load .w64 .r8 { base := some .r10, index := none, disp := none }) =
      some (setReg64 st .r8 (readU64 st.mem st.r10)) := by
    simp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64,
      readMem64Checked_caller hAlloc hFault hRd0]
  let stA := setReg64 st .r8 (readU64 st.mem st.r10)
  let e0 := readU64 st.mem st.r10 &&& 0x00ff00ff00ff00ff#64
  let o0 := (readU64 st.mem st.r10 ^^^ e0) >>> 8#64
  let e1 := readU64 st.mem (st.r10 + 8#64) &&& 0x00ff00ff00ff00ff#64
  let o1 := (readU64 st.mem (st.r10 + 8#64) ^^^ e1) >>> 8#64
  let e2 := readU64 st.mem (st.r10 + 16#64) &&& 0x00ff00ff00ff00ff#64
  let o2 := (readU64 st.mem (st.r10 + 16#64) ^^^ e2) >>> 8#64
  let e3 := readU64 st.mem (st.r10 + 24#64) &&& 0x00ff00ff00ff00ff#64
  let o3 := (readU64 st.mem (st.r10 + 24#64) ^^^ e3) >>> 8#64
  have hByteLt255 : ∀ k, byteAt bs32 k ≤ 255 := fun k => by
    unfold byteAt; have hlt := (bs32.getD k 0).toNat_lt; omega
  have hPackAdd : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Nat,
      packLanes4 a0 a1 a2 a3 + packLanes4 b0 b1 b2 b3 = packLanes4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3; unfold packLanes4; simp only [Nat.mul_add]; omega
  have hPackMul : ∀ k a0 a1 a2 a3 : Nat,
      packLanes4 a0 a1 a2 a3 * k = packLanes4 (k * a0) (k * a1) (k * a2) (k * a3) := by
    intro k a0 a1 a2 a3; unfold packLanes4
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have h0 : a0 * k = k * a0 := Nat.mul_comm _ _
    have h1 : 65536 * a1 * k = 65536 * (k * a1) := by rw [Nat.mul_assoc, Nat.mul_comm a1 k]
    have h2 : 4294967296 * a2 * k = 4294967296 * (k * a2) := by rw [Nat.mul_assoc, Nat.mul_comm a2 k]
    have h3 : 281474976710656 * a3 * k = 281474976710656 * (k * a3) := by rw [Nat.mul_assoc, Nat.mul_comm a3 k]
    rw [h0, h1, h2, h3]
  have hPackLt : ∀ l0 l1 l2 l3 : Nat, l0 < 65536 → l1 < 65536 → l2 < 65536 → l3 < 65536 →
      packLanes4 l0 l1 l2 l3 < 2 ^ 64 := by
    intro l0 l1 l2 l3 h0 h1 h2 h3; unfold packLanes4; omega
  have hBvAdd : ∀ a b : Nat, BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := fun a b => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]
  have hBvMul : ∀ a b : Nat, BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := fun a b => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]
  have hP4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Nat,
      a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → packLanes4 a0 a1 a2 a3 = packLanes4 b0 b1 b2 b3 := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  have hEvenTot : e0 + e1 + e2 + e3 = BitVec.ofNat 64 (swarEvenTotWord bs32) := by
    dsimp only [e0, e1, e2, e3]
    rw [hw0.1, hw1.1, hw2.1, hw3.1]
    simp only [hAddrAdd, Nat.reduceAdd, hBvAdd, hPackAdd]
    unfold swarEvenTotWord swarEvenLane
    simp only [Nat.reduceAdd, Nat.reduceMul]
    rw [hByteAt 0 (by decide), hByteAt 2 (by decide), hByteAt 4 (by decide), hByteAt 6 (by decide),
        hByteAt 8 (by decide), hByteAt 10 (by decide), hByteAt 12 (by decide), hByteAt 14 (by decide),
        hByteAt 16 (by decide), hByteAt 18 (by decide), hByteAt 20 (by decide), hByteAt 22 (by decide),
        hByteAt 24 (by decide), hByteAt 26 (by decide), hByteAt 28 (by decide), hByteAt 30 (by decide)]
  have hOddTot : o0 + o1 + o2 + o3 = BitVec.ofNat 64 (swarOddTotWord bs32) := by
    dsimp only [o0, o1, o2, o3, e0, e1, e2, e3]
    rw [hw0.2, hw1.2, hw2.2, hw3.2]
    simp only [hAddrAdd, Nat.reduceAdd, hBvAdd, hPackAdd]
    unfold swarOddTotWord swarOddLane
    simp only [Nat.reduceAdd, Nat.reduceMul]
    rw [hByteAt 1 (by decide), hByteAt 3 (by decide), hByteAt 5 (by decide), hByteAt 7 (by decide),
        hByteAt 9 (by decide), hByteAt 11 (by decide), hByteAt 13 (by decide), hByteAt 15 (by decide),
        hByteAt 17 (by decide), hByteAt 19 (by decide), hByteAt 21 (by decide), hByteAt 23 (by decide),
        hByteAt 25 (by decide), hByteAt 27 (by decide), hByteAt 29 (by decide), hByteAt 31 (by decide)]
  have hEoW : (e0 + o0) * 3#64 + ((e1 + o1) + (e1 + o1)) + (e2 + o2) = BitVec.ofNat 64 (swarEoWWord bs32) := by
    dsimp only [o0, o1, o2, e0, e1, e2]
    rw [hw0.2, hw1.2, hw2.2, hw0.1, hw1.1, hw2.1, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl]
    simp only [hAddrAdd, Nat.reduceAdd, hBvAdd, hBvMul, hPackAdd, hPackMul]
    congr 1; unfold swarEoWWord swarEvenLane swarOddLane
    simp only [Nat.reduceAdd, Nat.reduceMul]
    rw [hByteAt 0 (by decide), hByteAt 1 (by decide), hByteAt 2 (by decide), hByteAt 3 (by decide),
        hByteAt 4 (by decide), hByteAt 5 (by decide), hByteAt 6 (by decide), hByteAt 7 (by decide),
        hByteAt 8 (by decide), hByteAt 9 (by decide), hByteAt 10 (by decide), hByteAt 11 (by decide),
        hByteAt 12 (by decide), hByteAt 13 (by decide), hByteAt 14 (by decide), hByteAt 15 (by decide),
        hByteAt 16 (by decide), hByteAt 17 (by decide), hByteAt 18 (by decide), hByteAt 19 (by decide),
        hByteAt 20 (by decide), hByteAt 21 (by decide), hByteAt 22 (by decide), hByteAt 23 (by decide)]
    apply hP4 <;> omega
  have hLaneEv : ∀ w l, swarEvenLane bs32 w l ≤ 255 := fun w l => hByteLt255 _
  have hLaneOd : ∀ w l, swarOddLane bs32 w l ≤ 255 := fun w l => hByteLt255 _
  have h1Lt : swarEvenTotWord bs32 < 2 ^ 64 := by
    unfold swarEvenTotWord
    exact hPackLt _ _ _ _
      (by have := hLaneEv 0 0; have := hLaneEv 1 0; have := hLaneEv 2 0; have := hLaneEv 3 0; omega)
      (by have := hLaneEv 0 1; have := hLaneEv 1 1; have := hLaneEv 2 1; have := hLaneEv 3 1; omega)
      (by have := hLaneEv 0 2; have := hLaneEv 1 2; have := hLaneEv 2 2; have := hLaneEv 3 2; omega)
      (by have := hLaneEv 0 3; have := hLaneEv 1 3; have := hLaneEv 2 3; have := hLaneEv 3 3; omega)
  have h2Lt : swarOddTotWord bs32 < 2 ^ 64 := by
    unfold swarOddTotWord
    exact hPackLt _ _ _ _
      (by have := hLaneOd 0 0; have := hLaneOd 1 0; have := hLaneOd 2 0; have := hLaneOd 3 0; omega)
      (by have := hLaneOd 0 1; have := hLaneOd 1 1; have := hLaneOd 2 1; have := hLaneOd 3 1; omega)
      (by have := hLaneOd 0 2; have := hLaneOd 1 2; have := hLaneOd 2 2; have := hLaneOd 3 2; omega)
      (by have := hLaneOd 0 3; have := hLaneOd 1 3; have := hLaneOd 2 3; have := hLaneOd 3 3; omega)
  have h12Lt : swarEvenTotWord bs32 + swarOddTotWord bs32 < 2 ^ 64 := by
    unfold swarEvenTotWord swarOddTotWord; rw [hPackAdd]
    exact hPackLt _ _ _ _
      (by have := hLaneEv 0 0; have := hLaneEv 1 0; have := hLaneEv 2 0; have := hLaneEv 3 0; have := hLaneOd 0 0; have := hLaneOd 1 0; have := hLaneOd 2 0; have := hLaneOd 3 0; omega)
      (by have := hLaneEv 0 1; have := hLaneEv 1 1; have := hLaneEv 2 1; have := hLaneEv 3 1; have := hLaneOd 0 1; have := hLaneOd 1 1; have := hLaneOd 2 1; have := hLaneOd 3 1; omega)
      (by have := hLaneEv 0 2; have := hLaneEv 1 2; have := hLaneEv 2 2; have := hLaneEv 3 2; have := hLaneOd 0 2; have := hLaneOd 1 2; have := hLaneOd 2 2; have := hLaneOd 3 2; omega)
      (by have := hLaneEv 0 3; have := hLaneEv 1 3; have := hLaneEv 2 3; have := hLaneEv 3 3; have := hLaneOd 0 3; have := hLaneOd 1 3; have := hLaneOd 2 3; have := hLaneOd 3 3; omega)
  have h3Lt : swarEoWWord bs32 < 2 ^ 64 := by
    unfold swarEoWWord; dsimp only
    exact hPackLt _ _ _ _
      (by have := hLaneEv 0 0; have := hLaneOd 0 0; have := hLaneEv 1 0; have := hLaneOd 1 0; have := hLaneEv 2 0; have := hLaneOd 2 0; omega)
      (by have := hLaneEv 0 1; have := hLaneOd 0 1; have := hLaneEv 1 1; have := hLaneOd 1 1; have := hLaneEv 2 1; have := hLaneOd 2 1; omega)
      (by have := hLaneEv 0 2; have := hLaneOd 0 2; have := hLaneEv 1 2; have := hLaneOd 1 2; have := hLaneEv 2 2; have := hLaneOd 2 2; omega)
      (by have := hLaneEv 0 3; have := hLaneOd 0 3; have := hLaneEv 1 3; have := hLaneOd 1 3; have := hLaneEv 2 3; have := hLaneOd 2 3; omega)
  have hShr48 : ∀ x : BitVec 64, (x >>> 48#64).toNat = x.toNat / 2 ^ 48 := fun x => bv64_shr_const_toNat x 48 (by decide)
  have hS1Out : BitVec.ofNat 64 s1 + (((e0 + e1 + e2 + e3 + (o0 + o1 + o2 + o3)) * 0x0001000100010001#64) >>> 48#64) =
      BitVec.ofNat 64 (swarBlock32Step s1 s2 bs32).1 := by
    rw [hEvenTot, hOddTot]
    apply BitVec.eq_of_toNat_eq
    unfold swarBlock32Step swarMOnes; dsimp only
    have hM1 : (0x0001000100010001#64 : BitVec 64).toNat = 281479271743489 := rfl
    have hP64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    have hP48 : (2 ^ 48 : Nat) = 281474976710656 := rfl
    rw [BitVec.toNat_add, hShr48, BitVec.toNat_mul, BitVec.toNat_add, hM1,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt h2Lt, Nat.mod_eq_of_lt h12Lt, hP64, hP48,
        Nat.mod_add_mod]
  have hS2Out :
      BitVec.ofNat 64 s2 + (BitVec.ofNat 64 s1 <<< 5#64) +
        (((((e0 + o0) * 3#64 + ((e1 + o1) + (e1 + o1)) + (e2 + o2)) * 0x0001000100010001#64) >>> 48#64) <<< 3#64) +
        (((e0 + e1 + e2 + e3) * 0x0008000600040002#64 + (o0 + o1 + o2 + o3) * 0x0007000500030001#64) >>> 48#64) =
      BitVec.ofNat 64 (swarBlock32Step s1 s2 bs32).2 := by
    rw [hEvenTot, hOddTot, hEoW]
    apply BitVec.eq_of_toNat_eq
    unfold swarBlock32Step swarMOnes swarMEven swarMOdd; dsimp only
    have hShl5 : (BitVec.ofNat 64 s1 <<< 5#64).toNat = (s1 % 2 ^ 64 * 32) % 2 ^ 64 := by
      change (BitVec.ofNat 64 s1 <<< (5#64 : BitVec 64).toNat).toNat = _
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; rfl
    have hShl3 : ∀ a : BitVec 64, (a <<< 3#64).toNat = (a.toNat * 8) % 2 ^ 64 := by
      intro a
      change (a <<< (3#64 : BitVec 64).toNat).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
    have hM1 : (0x0001000100010001#64 : BitVec 64).toNat = 281479271743489 := rfl
    have hME : (0x0008000600040002#64 : BitVec 64).toNat = 2251825583751170 := rfl
    have hMO : (0x0007000500030001#64 : BitVec 64).toNat = 1970346312007681 := rfl
    have hP64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    have hP48 : (2 ^ 48 : Nat) = 281474976710656 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hShl5, hShl3,
        hShr48, hShr48,
        BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
        hM1, hME, hMO,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt h2Lt, Nat.mod_eq_of_lt h3Lt, hP64, hP48]
    have hm1 : (swarEvenTotWord bs32 * 2251825583751170 % 18446744073709551616 +
                swarOddTotWord bs32 * 1970346312007681 % 18446744073709551616) % 18446744073709551616 =
        (swarEvenTotWord bs32 * 2251825583751170 + swarOddTotWord bs32 * 1970346312007681) % 18446744073709551616 :=
      (Nat.add_mod _ _ 18446744073709551616).symm
    rw [hm1]
    have hMod4 : ∀ (M a b c d : Nat),
        (((a % M + b % M * 32 % M) % M + c * 8 % M) % M + d) % M =
        (a + 32 * b + 8 * c + d) % M := fun M a b c d => by
      have h1 : (a % M + b % M * 32 % M) % M = (a + 32 * b) % M := by
        rw [Nat.add_mod (a % M), Nat.mod_mod, Nat.mod_mod, Nat.mul_mod (b % M), Nat.mod_mod,
            ← Nat.mul_mod, Nat.mul_comm b 32, ← Nat.add_mod]
      have h2 : ((a + 32 * b) % M + c * 8 % M) % M = (a + 32 * b + 8 * c) % M := by
        rw [Nat.add_mod ((a + 32 * b) % M), Nat.mod_mod, Nat.mod_mod, Nat.mul_comm c 8, ← Nat.add_mod]
      rw [h1, h2, Nat.mod_add_mod]
    exact hMod4 18446744073709551616 s2 s1 _ _
  -- Step through `blkSwarBody32` via top-level opaque-flags segment lemmas (0.2s, flat stack!)
  obtain ⟨s0, hExec0p, h0r8, h0r9, h0rdi, h0r10, h0r11, h0r12, h0rsi, h0r14,
    h0rbp, h0rsp, h0rsp0, h0alloc, h0stk, h0dirty, h0fault, h0mem, h0sm, h0rd, h0wr⟩ := exec_blkSwarW0Pure stA
  have hExec0 : execStraight ([.load .w64 .r8 { base := some .r10, index := none, disp := none }] ++ blkSwarW0Pure) st = some s0 := by
    rw [execStraight_append, execStraight_cons, hLoad0]; exact hExec0p
  have h0r8' : s0.r8 = e0 := by rw [h0r8]; dsimp only [stA, setReg64]; rw [hR11]
  have h0r9' : s0.r9 = o0 := by rw [h0r9]; dsimp only [stA, setReg64]; rw [hR11]
  have h0rdi' : s0.rdi = (e0 + o0) * 3#64 := by rw [h0rdi]; dsimp only [stA, setReg64]; rw [hR11]
  have h0r11' : s0.r11 = 0x00ff00ff00ff00ff#64 := h0r11.trans hR11
  have h0r12' : s0.r12 = 0x0001000100010001#64 := h0r12.trans hR12
  have h0rsi' : s0.rsi = BitVec.ofNat 64 s1 := h0rsi.trans hS1
  have h0r14' : s0.r14 = BitVec.ofNat 64 s2 := h0r14.trans hS2
  have h0alloc' : s0.stackAlloc = 96 := h0alloc.trans hAlloc
  have h0fault' : s0.fault = false := h0fault.trans hFault
  have hRd1_0 : inAnyRangeSpanB (s0.r10 + 8#64) 8 s0.readable = true := by rw [h0r10, h0rd]; exact hRd1
  have hLoad1 : execUnifiedInstr s0 (.load .w64 .r13 { base := some .r10, index := none, disp := some 0x8#64 }) =
      some (setReg64 s0 .r13 (readU64 s0.mem (s0.r10 + 8#64))) := by
    simp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, readMem64Checked_caller h0alloc' h0fault' hRd1_0]
  obtain ⟨s1', hExec1p, h1r8, h1r9, h1rdi, h1r10, h1r11, h1r12, h1rsi, h1r14,
    h1rbp, h1rsp, h1rsp0, h1alloc, h1stk, h1dirty, h1fault, h1mem, h1sm, h1rd, h1wr⟩ :=
    exec_blkSwarW1Pure (setReg64 s0 .r13 (readU64 s0.mem (s0.r10 + 8#64)))
  have hExec1 : execStraight ([.load .w64 .r13 { base := some .r10, index := none, disp := some 0x8#64 }] ++ blkSwarW1Pure) s0 = some s1' := by
    rw [execStraight_append, execStraight_cons, hLoad1]; exact hExec1p
  have h1r8' : s1'.r8 = e0 + e1 := by rw [h1r8]; dsimp only [setReg64]; rw [h0r8', h0mem, h0r10, h0r11']; rfl
  have h1r9' : s1'.r9 = o0 + o1 := by rw [h1r9]; dsimp only [setReg64]; rw [h0r9', h0mem, h0r10, h0r11']; rfl
  have h1rdi' : s1'.rdi = (e0 + o0) * 3#64 + ((e1 + o1) + (e1 + o1)) := by rw [h1rdi]; dsimp only [setReg64]; rw [h0rdi', h0mem, h0r10, h0r11']; rfl
  have h1r10' : s1'.r10 = st.r10 := h1r10.trans h0r10
  have h1r11' : s1'.r11 = 0x00ff00ff00ff00ff#64 := h1r11.trans h0r11'
  have h1mem' : s1'.mem = st.mem := h1mem.trans h0mem
  have h1alloc' : s1'.stackAlloc = 96 := h1alloc.trans h0alloc'
  have h1fault' : s1'.fault = false := h1fault.trans h0fault'
  have hRd2_1 : inAnyRangeSpanB (s1'.r10 + 16#64) 8 s1'.readable = true := by
    rw [h1r10', h1rd]; dsimp only [setReg64]; rw [h0rd]; exact hRd2
  have hLoad2 : execUnifiedInstr s1' (.load .w64 .r13 { base := some .r10, index := none, disp := some 0x10#64 }) =
      some (setReg64 s1' .r13 (readU64 s1'.mem (s1'.r10 + 16#64))) := by
    simp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, readMem64Checked_caller h1alloc' h1fault' hRd2_1]
  obtain ⟨s2', hExec2p, h2r8, h2r9, h2rdi, h2r10, h2r11, h2r12, h2rsi, h2r14,
    h2rbp, h2rsp, h2rsp0, h2alloc, h2stk, h2dirty, h2fault, h2mem, h2sm, h2rd, h2wr⟩ :=
    exec_blkSwarW2Pure (setReg64 s1' .r13 (readU64 s1'.mem (s1'.r10 + 16#64)))
  have hExec2 : execStraight ([.load .w64 .r13 { base := some .r10, index := none, disp := some 0x10#64 }] ++ blkSwarW2Pure) s1' = some s2' := by
    rw [execStraight_append, execStraight_cons, hLoad2]; exact hExec2p
  have h2r8' : s2'.r8 = e0 + e1 + e2 := by rw [h2r8]; dsimp only [setReg64]; rw [h1r8', h1mem', h1r10', h1r11']
  have h2r9' : s2'.r9 = o0 + o1 + o2 := by rw [h2r9]; dsimp only [setReg64]; rw [h1r9', h1mem', h1r10', h1r11']
  have h2rdi' : s2'.rdi = (e0 + o0) * 3#64 + ((e1 + o1) + (e1 + o1)) + (e2 + o2) := by rw [h2rdi]; dsimp only [setReg64]; rw [h1rdi', h1mem', h1r10', h1r11']
  have h2r10' : s2'.r10 = st.r10 := h2r10.trans h1r10'
  have h2r11' : s2'.r11 = 0x00ff00ff00ff00ff#64 := h2r11.trans h1r11'
  have h2mem' : s2'.mem = st.mem := h2mem.trans h1mem'
  have h2alloc' : s2'.stackAlloc = 96 := h2alloc.trans h1alloc'
  have h2fault' : s2'.fault = false := h2fault.trans h1fault'
  have hRd3_2 : inAnyRangeSpanB (s2'.r10 + 24#64) 8 s2'.readable = true := by
    rw [h2r10', h2rd]; dsimp only [setReg64]; rw [h1rd]; dsimp only [setReg64]; rw [h0rd]; exact hRd3
  have hLoad3 : execUnifiedInstr s2' (.load .w64 .rbx { base := some .r10, index := none, disp := some 0x18#64 }) =
      some (setReg64 s2' .rbx (readU64 s2'.mem (s2'.r10 + 24#64))) := by
    simp only [execUnifiedInstr, execMemInstr, evalMemAddr, getReg64, readMem64Checked_caller h2alloc' h2fault' hRd3_2]
  obtain ⟨s3', hExec3p, h3r8, h3r9, h3rdi, h3r10, h3r11, h3r12, h3rsi, h3r14,
    h3rbp, h3rsp, h3rsp0, h3alloc, h3stk, h3dirty, h3fault, h3mem, h3sm, h3rd, h3wr⟩ :=
    exec_blkSwarW3Pure (setReg64 s2' .rbx (readU64 s2'.mem (s2'.r10 + 24#64)))
  have hExec3 : execStraight ([.load .w64 .rbx { base := some .r10, index := none, disp := some 0x18#64 }] ++ blkSwarW3Pure) s2' = some s3' := by
    rw [execStraight_append, execStraight_cons, hLoad3]; exact hExec3p
  have h3r8' : s3'.r8 = e0 + e1 + e2 + e3 := by rw [h3r8]; dsimp only [setReg64]; rw [h2r8', h2mem', h2r10', h2r11']
  have h3r9' : s3'.r9 = o0 + o1 + o2 + o3 := by rw [h3r9]; dsimp only [setReg64]; rw [h2r9', h2mem', h2r10', h2r11']
  have h3rdi' : s3'.rdi = (e0 + o0) * 3#64 + ((e1 + o1) + (e1 + o1)) + (e2 + o2) := by rw [h3rdi]; exact h2rdi'
  have h3r10' : s3'.r10 = st.r10 := h3r10.trans h2r10'
  have h3r11' : s3'.r11 = 0x00ff00ff00ff00ff#64 := h3r11.trans h2r11'
  have h3r12' : s3'.r12 = 0x0001000100010001#64 := h3r12.trans (h2r12.trans (h1r12.trans h0r12'))
  have h3rsi' : s3'.rsi = BitVec.ofNat 64 s1 := h3rsi.trans (h2rsi.trans (h1rsi.trans h0rsi'))
  have h3r14' : s3'.r14 = BitVec.ofNat 64 s2 := h3r14.trans (h2r14.trans (h1r14.trans h0r14'))
  obtain ⟨s4a, hExec4a, h4ar15, h4ar13, h4ardi, h4ar8, h4ar10, h4ar11, h4ar12, h4arsi, h4ar14,
    h4arbp, h4arsp, h4arsp0, h4aalloc, h4astk, h4adirty, h4afault, h4amem, h4asm, h4ard, h4awr⟩ := exec_blkSwarCombA s3'
  obtain ⟨s4', hExec4b, h4rsi, h4r14, h4r10, h4r11, h4r12, h4rbp, h4rsp, h4rsp0,
    h4alloc, h4stk, h4dirty, h4fault, h4mem, h4sm, h4rd, h4wr⟩ := exec_blkSwarCombB s4a
  have h4rsi' : s4'.rsi = BitVec.ofNat 64 (swarBlock32Step s1 s2 bs32).1 := by
    rw [h4rsi, h4arsi, h4ar15, h3rsi', h3r8', h3r9', h3r12']; exact hS1Out
  have h4r14' : s4'.r14 = BitVec.ofNat 64 (swarBlock32Step s1 s2 bs32).2 := by
    rw [h4r14, h4ar14, h4arsi, h4ar13, h4ardi, h4ar8, h3r14', h3rsi', h3rdi', h3r8', h3r9', h3r12']; exact hS2Out
  have h4r10' : s4'.r10 = st.r10 + 32#64 := by rw [h4r10, h4ar10, h3r10']
  have h4r11' : s4'.r11 = 0x00ff00ff00ff00ff#64 := h4r11.trans (h4ar11.trans h3r11')
  have h4r12' : s4'.r12 = 0x0001000100010001#64 := h4r12.trans (h4ar12.trans h3r12')
  have h4rbp' : s4'.rbp = st.rbp := h4rbp.trans (h4arbp.trans (h3rbp.trans (h2rbp.trans (h1rbp.trans h0rbp))))
  have h4rsp' : s4'.rsp = st.rsp := h4rsp.trans (h4arsp.trans (h3rsp.trans (h2rsp.trans (h1rsp.trans h0rsp))))
  have h4rsp0' : s4'.rsp0 = st.rsp0 := h4rsp0.trans (h4arsp0.trans (h3rsp0.trans (h2rsp0.trans (h1rsp0.trans h0rsp0))))
  have h4alloc' : s4'.stackAlloc = 96 := h4alloc.trans (h4aalloc.trans (h3alloc.trans h2alloc'))
  have h4stk' : s4'.stack = [] := h4stk.trans (h4astk.trans (h3stk.trans (h2stk.trans (h1stk.trans (h0stk.trans hStk)))))
  have h4dirty' : s4'.rspDirty = false := h4dirty.trans (h4adirty.trans (h3dirty.trans (h2dirty.trans (h1dirty.trans (h0dirty.trans hDirty)))))
  have h4fault' : s4'.fault = false := h4fault.trans (h4afault.trans (h3fault.trans h2fault'))
  have h4mem' : s4'.mem = st.mem := h4mem.trans (h4amem.trans (h3mem.trans h2mem'))
  have h4sm' : s4'.stackMem = st.stackMem := h4sm.trans (h4asm.trans (h3sm.trans (h2sm.trans (h1sm.trans h0sm))))
  have h4rd' : s4'.readable = st.readable := h4rd.trans (h4ard.trans (h3rd.trans (h2rd.trans (h1rd.trans h0rd))))
  have h4wr' : s4'.writable = [] := h4wr.trans (h4awr.trans (h3wr.trans (h2wr.trans (h1wr.trans (h0wr.trans hWr)))))
  have hExec4 : execStraight blkSwarCombPure s3' = some s4' := by
    rw [← List.take_append_drop 15 blkSwarCombPure, execStraight_append, hExec4a]; exact hExec4b
  have hSeg5 : ∃ st', execStraight blkSwarInc s4' = some st' ∧
      st'.rsi = s4'.rsi ∧ st'.r14 = s4'.r14 ∧ st'.r10 = s4'.r10 ∧ st'.r11 = s4'.r11 ∧ st'.r12 = s4'.r12 ∧
      st'.rbp = s4'.rbp ∧ st'.rsp = s4'.rsp ∧ st'.rsp0 = s4'.rsp0 ∧
      st'.stackAlloc = 96 ∧ st'.stack = [] ∧ st'.rspDirty = false ∧
      st'.fault = false ∧ st'.mem = s4'.mem ∧ st'.readable = s4'.readable ∧ st'.writable = [] ∧
      AdlerStackSlots st.rsp0 st'.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (idx + 1#64) s10 s18 s20 s28 := by
    unfold blkSwarInc
    have hRbp4 : s4'.rbp = s4'.rsp0 - 48#64 := by rw [h4rbp', h4rsp0', hRbp]
    have hRsp4 : s4'.rsp = s4'.rsp0 - 96#64 := by rw [h4rsp', h4rsp0', hRsp]
    have hDisj4 : StackDisjointFromReadable s4'.rsp0 s4'.readable := by rw [h4rsp0', h4rd']; exact hDisj
    have hA08_4 : (s4'.rsp0 - 48#64) + 0xfffffffffffffff8#64 = s4'.rsp0 - 56#64 := by rw [h4rsp0']; exact hA08
    apply execStraight_load_stack96 (off := 56) hRbp4 hRsp4 h4alloc' h4fault' h4wr' hDisj4 ⟨by decide, by decide⟩ hA08_4
    rw [h4sm', h4rsp0', hSlots.m08]; dsimp only [setReg64]
    apply execStraight_inc_64 (by decide); intro flInc; dsimp only [getReg64, setReg64]
    apply execStraight_store_stack96 (off := 56) (by exact hRbp4) (by exact hRsp4) (by exact h4alloc') (by exact h4fault') (by exact h4wr') (by exact hDisj4.1) ⟨by decide, by decide⟩ (by exact hA08_4)
    dsimp only [getReg64, execStraight]
    rw [h4sm', h4rsp0']
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h4alloc', h4stk', h4dirty',
      h4fault', rfl, rfl, h4wr', slots_set_m08 hDisj.1 hSlots⟩
  rcases hSeg5 with ⟨st', hExec5, h5rsi, h5r14, h5r10, h5r11, h5r12, h5rbp, h5rsp, h5rsp0,
    h5alloc, h5stk, h5dirty, h5fault, h5mem, h5rd, h5wr, h5slots⟩
  have hAll : execStraight blkSwarBody32 st = some st' := by
    have hAssoc : blkSwarBody32 =
        ([.load .w64 .r8 { base := some .r10, index := none, disp := none }] ++ blkSwarW0Pure) ++
        (([.load .w64 .r13 { base := some .r10, index := none, disp := some 0x8#64 }] ++ blkSwarW1Pure) ++
        (([.load .w64 .r13 { base := some .r10, index := none, disp := some 0x10#64 }] ++ blkSwarW2Pure) ++
        (([.load .w64 .rbx { base := some .r10, index := none, disp := some 0x18#64 }] ++ blkSwarW3Pure) ++
        (blkSwarCombPure ++ blkSwarInc)))) := by
      unfold blkSwarBody32; simp only [List.append_assoc]
    rw [hAssoc, execStraight_append, hExec0]; dsimp only
    rw [execStraight_append, hExec1]; dsimp only
    rw [execStraight_append, hExec2]; dsimp only
    rw [execStraight_append, hExec3]; dsimp only
    rw [execStraight_append, hExec4]; dsimp only
    exact hExec5
  refine ⟨st', hAll, ?_, ?_, h5r10.trans h4r10', h5r11.trans h4r11', h5r12.trans h4r12',
    h5rbp.trans h4rbp', h5rsp.trans h4rsp', h5rsp0.trans h4rsp0', h5alloc, h5stk, h5dirty,
    h5fault, h5mem.trans h4mem', h5rd.trans h4rd', h5wr, h5slots⟩
  · rw [← hSwarEq]; exact h5rsi.trans h4rsi'
  · rw [← hSwarEq]; exact h5r14.trans h4r14'

/-- Exact symbolic stepping of the 18-instruction `mod65521Fold2` sequence on `rsi` (`blkChunkFoldS1`). -/
private theorem step_chunkFoldS1_ok {st : MemState} {s1 : Nat}
    (hs1 : st.rsi = BitVec.ofNat 64 s1) (hLt : s1 < 2 ^ 32) :
    ∃ st', execStraight blkChunkFoldS1 st = some st' ∧
      st'.rsi = BitVec.ofNat 64 (mod65521Fold2 s1) ∧
      st'.r14 = st.r14 ∧ st'.r10 = st.r10 ∧ st'.r11 = st.r11 ∧ st'.r12 = st.r12 ∧
      st'.rbp = st.rbp ∧ st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = st.stackAlloc ∧ st'.stack = st.stack ∧ st'.rspDirty = st.rspDirty ∧
      st'.fault = st.fault ∧ st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
      st'.readable = st.readable ∧ st'.writable = st.writable := by
  have hfold := bv64_mod65521Fold2_exact (BitVec.ofNat 64 s1)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 64)]; exact hLt)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 64)] at hfold
  unfold blkChunkFoldS1
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl6; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_cmp_setae_movzx_64; intro fl7 rax7; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl8; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_sub_ne_64 rfl; intro fl9; dsimp only [getReg64, setReg64, execStraight]
  rw [hs1]
  exact ⟨_, rfl, hfold, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_chunkFoldS2_ok {st : MemState} {s2 : Nat}
    (hs2 : st.r14 = BitVec.ofNat 64 s2) (hLt : s2 < 2 ^ 32) :
    ∃ st', execStraight blkChunkFoldS2 st = some st' ∧
      st'.r14 = BitVec.ofNat 64 (mod65521Fold2 s2) ∧
      st'.rsi = st.rsi ∧ st'.r10 = st.r10 ∧ st'.r11 = st.r11 ∧ st'.r12 = st.r12 ∧
      st'.rbp = st.rbp ∧ st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = st.stackAlloc ∧ st'.stack = st.stack ∧ st'.rspDirty = st.rspDirty ∧
      st'.fault = st.fault ∧ st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
      st'.readable = st.readable ∧ st'.writable = st.writable := by
  have hfold := bv64_mod65521Fold2_exact (BitVec.ofNat 64 s2)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 64)]; exact hLt)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 64)] at hfold
  unfold blkChunkFoldS2
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl6; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_cmp_setae_movzx_64; intro fl7 rax7; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl8; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_sub_ne_64 rfl; intro fl9; dsimp only [getReg64, setReg64, execStraight]
  rw [hs2]
  exact ⟨_, rfl, hfold, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_finalFoldS1_ok {st : MemState} {s1 : Nat}
    (hs1 : st.rsi = BitVec.ofNat 64 s1) (hLt : s1 < 2 ^ 32) :
    ∃ st', execStraight blkFinalFoldS1 st = some st' ∧
      st'.rsi = BitVec.ofNat 64 (mod65521Fold2 s1) ∧
      st'.r14 = st.r14 ∧ st'.rbp = st.rbp ∧ st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = st.stackAlloc ∧ st'.stack = st.stack ∧ st'.rspDirty = st.rspDirty ∧
      st'.fault = st.fault ∧ st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
      st'.readable = st.readable ∧ st'.writable = st.writable := by
  have hfold := bv64_mod65521Fold2_exact (BitVec.ofNat 64 s1)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 64)]; exact hLt)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 64)] at hfold
  unfold blkFinalFoldS1
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl6; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_cmp_setae_movzx_64; intro fl7 rax7; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl8; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_sub_ne_64 rfl; intro fl9; dsimp only [getReg64, setReg64, execStraight]
  rw [hs1]
  exact ⟨_, rfl, hfold, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_finalFoldS2_ok {st : MemState} {s2 : Nat}
    (hs2 : st.r14 = BitVec.ofNat 64 s2) (hLt : s2 < 2 ^ 32) :
    ∃ st', execStraight blkFinalFoldS2 st = some st' ∧
      st'.r14 = BitVec.ofNat 64 (mod65521Fold2 s2) ∧
      st'.rsi = st.rsi ∧ st'.rbp = st.rbp ∧ st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = st.stackAlloc ∧ st'.stack = st.stack ∧ st'.rspDirty = st.rspDirty ∧
      st'.fault = st.fault ∧ st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
      st'.readable = st.readable ∧ st'.writable = st.writable := by
  have hfold := bv64_mod65521Fold2_exact (BitVec.ofNat 64 s2)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 64)]; exact hLt)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 64)] at hfold
  unfold blkFinalFoldS2
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl3; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_andImm_64; intro fl4; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_shr_64 (by decide) (by decide); intro fl5; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl6; dsimp only [getReg64, setReg64]
  apply execStraight_lea_64; dsimp only [evalMemAddr, getReg64, setReg64]
  apply execStraight_cmp_setae_movzx_64; intro fl7 rax7; dsimp only [getReg64, setReg64]
  apply execStraight_imul3_64; intro fl8; dsimp only [getReg64, setReg64]
  apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
  apply execStraight_sub_ne_64 rfl; intro fl9; dsimp only [getReg64, setReg64, execStraight]
  rw [hs2]
  exact ⟨_, rfl, hfold, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv64_pack_s1_s2 (s1 s2 : Nat) (hs1 : s1 < 65536) (hs2 : s2 < 65536) :
    (BitVec.ofNat 64 s2 <<< 16#64) ||| BitVec.ofNat 64 s1 = BitVec.ofNat 64 (s2 * 65536 + s1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or]
  have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
  rw [show ((BitVec.ofNat 64 s2 <<< 16#64) : BitVec 64).getLsbD i =
           ((BitVec.ofNat 64 s2 <<< 16) : BitVec 64).getLsbD i by simp [BitVec.getLsbD_shiftLeft, h16]]
  rw [BitVec.getLsbD_shiftLeft]
  have hsum : s2 * 65536 + s1 < 2 ^ 64 := by omega
  change (decide (i < 64) && !decide (i < 16) && (BitVec.ofNat 64 s2).getLsbD (i - 16) ||
          (BitVec.ofNat 64 s1).getLsbD i) = ((s2 * 65536 + s1) % 2 ^ 64).testBit i
  rw [Nat.mod_eq_of_lt hsum]
  by_cases hlt : i < 16
  · simp only [hi, decide_true, hlt, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
    rw [show s2 * 65536 + s1 = s1 + 2 ^ 16 * s2 by omega]
    change (s1 % 2 ^ 64).testBit i = (s1 + 2 ^ 16 * s2).testBit i
    rw [Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 64), Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨m, hm⟩
    have hm' : 2 ^ 16 = 2 ^ i * (2 * m) := by
      calc 2 ^ 16 = 2 ^ (i + 1) * m := hm
        _ = 2 ^ i * 2 * m := by rw [Nat.pow_succ]
        _ = 2 ^ i * (2 * m) := by rw [Nat.mul_assoc]
    have hdiv : (s1 + 2 ^ 16 * s2) / 2 ^ i = s1 / 2 ^ i + 2 * (m * s2) := by
      rw [hm', Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left s1 _ (Nat.two_pow_pos i)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
    have hs1f : (BitVec.ofNat 64 s1).getLsbD i = false := by
      change (s1 % 2 ^ 64).testBit i = false
      rw [Nat.mod_eq_of_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
      have : s1 < 2 ^ i := Nat.lt_of_lt_of_le hs1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i))
      rw [Nat.div_eq_of_lt this]; decide
    rw [hs1f, Bool.or_false, show s2 * 65536 + s1 = s1 + 2 ^ 16 * s2 by omega]
    change (s2 % 2 ^ 64).testBit (i - 16) = (s1 + 2 ^ 16 * s2).testBit i
    rw [Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 64), Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left s1 s2 (by decide : 0 < 2 ^ 16),
        Nat.div_eq_of_lt hs1, Nat.zero_add]

/-! ============================================================================
    SECTION 6: Universal End-to-End Machine-Byte Refinement Theorem
    ============================================================================ -/

private theorem list_range_map_length (f : Nat → UInt8) (n : Nat) :
    ((List.range n).map f).length = n := by
  rw [List.length_map, List.length_range]

private theorem list_range_map_take (f : Nat → UInt8) (n m : Nat) (h : n ≤ m) :
    ((List.range m).map f).take n = (List.range n).map f := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_map, List.length_range, List.length_map, List.length_range]; omega
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]

private theorem adler32Mod_raw_mod_left (s1 s2 : Nat) (bs : List UInt8) :
    adler32Mod (s1 % ADLER_MOD) (s2 % ADLER_MOD) bs = adler32Mod s1 s2 bs := by
  rw [adler32Mod_eq_raw_mod, adler32Mod_eq_raw_mod,
      NobleAdler32Avx512ByteProof.adler32Raw_closed_form,
      NobleAdler32Avx512ByteProof.adler32Raw_closed_form]
  apply Prod.ext
  · dsimp only
    rw [Nat.add_mod (s1 % ADLER_MOD), Nat.mod_mod, ← Nat.add_mod]
  · dsimp only
    have hm : ∀ a b c d : Nat, ((a % ADLER_MOD + b * (c % ADLER_MOD)) + d) % ADLER_MOD =
        ((a + b * c) + d) % ADLER_MOD := fun a b c d => by
      rw [Nat.add_mod (a % ADLER_MOD + _) d, Nat.add_mod (a + _) d]
      congr 1; congr 1
      rw [Nat.add_mod (a % ADLER_MOD), Nat.mod_mod, Nat.mul_mod b (c % ADLER_MOD), Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
    exact hm _ _ _ _

private theorem list_range_slice_eq (mem : Mem) (io : BitVec 64) (off k : Nat) :
    ((List.range (off + k)).map fun i => mem (io + BitVec.ofNat 64 i)).drop off =
      (List.range k).map fun i => mem ((io + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_map, List.length_range, List.length_map, List.length_range]; omega
  · intro i h1 h2
    rw [List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
    congr 1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Universal End-to-End x86-64 Machine-Byte Refinement for Oversized Refusal (`len > 2^30 → -1`)**:
    For ALL `init` with `init.rcx.toNat > 1073741824` (even with `readable = []`!), the verbatim
    `1,183 B` binary returns `-1`, restores all 6 callee-saved GPRs, balances `rsp + 8`, and
    leaves caller memory completely untouched! -/
theorem adler32ScalarSwar_universal_oversized_refusal
    (init : MemAbiInitState) (stackMem0 : Mem)
    (hOver : 1073741824 < init.rcx.toNat)
    (hDisj : StackDisjointFromReadable init.rsp0 init.readable) :
    ∃ post,
      execUnifiedMemAbi adler32ScalarSwarBytes [] 64 init stackMem0 = some post ∧
      post.rax = BitVec.ofInt 64 (-1) ∧
      post.rax = adler32AbiSpec init.mem0 init.rsi init.rdx init.rcx ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      memFramePreserved init.mem0 post.mem [] := by
  have hCfg := adler32ScalarSwar_decode_and_cfg_verified
  unfold verifyAdlerSwarCfg at hCfg
  cases hDec : decodeProgram adler32ScalarSwarBytes with
  | none => rw [hDec] at hCfg; cases hCfg
  | some prog =>
      rw [hDec] at hCfg
      simp only [Bool.and_eq_true, beq_iff_eq] at hCfg
      rcases hCfg with ⟨hCfg, hRet⟩; rcases hCfg with ⟨hCfg, hBlkE⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩
      rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, _⟩; rcases hCfg with ⟨hCfg, hJa⟩
      rcases hCfg with ⟨_, hBlkP⟩
      obtain ⟨st1, hP, hRsp1, hRbp1, hRsp01, hAlloc1, hStk1, hDirty1, hFault1, hMem1, hRd1, hWr1,
              _, _, _, _, hCondA, s08, s18, s28, hSlots1⟩ := step_prologue_ok init stackMem0 hDisj
      have hDisj1 : StackDisjointFromReadable st1.rsp0 st1.readable := by rw [hRsp01, hRd1]; exact hDisj
      have hRsp1' : st1.rsp = st1.rsp0 - 96#64 := by rw [hRsp01]; exact hRsp1
      have hRbp1' : st1.rbp = st1.rsp0 - 48#64 := by rw [hRsp01]; exact hRbp1
      have hSlots1' : AdlerStackSlots st1.rsp0 st1.stackMem
          init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
          s08 (BitVec.ofInt 64 (-1)) s18 init.rcx s28 := by rw [hRsp01]; exact hSlots1
      obtain ⟨st2, hE, hRax2, hRbx2, hRbp2, hR12_2, hR13_2, hR14_2, hR15_2,
              hRsp2, hAlloc2, hStk2, hDirty2, hFault2, hMem2⟩ :=
        step_epilogue_ok hRsp1' hRbp1' hAlloc1 hStk1 hDirty1 hFault1 hWr1 hDisj1 hSlots1'
      have hLoop26 : execUnifiedLoop 26 prog 0 init.retAddr (initMemStateFromAbiWithStack [] stackMem0 init) =
          some { rax := st2.rax, rbx := st2.rbx, rbp := st2.rbp,
                 r12 := st2.r12, r13 := st2.r13, r14 := st2.r14, r15 := st2.r15,
                 rsp := st2.rsp + 8#64, retPc := init.retAddr, flags := st2.flags, mem := st2.mem } := by
        rw [show (26 : Nat) = blkPrologue.length + 10 from rfl,
            execUnifiedLoop_of_straight_block prog init.retAddr blkPrologue 0 66 10 _ st1 hBlkP hP]
        rw [show (10 : Nat) = 9 + 1 from rfl,
            execUnifiedLoop_jcc_true hJa (by rw [hCondA, decide_eq_true hOver])]
        rw [show (9 : Nat) = blkEpilogue.length + 1 from rfl,
            execUnifiedLoop_of_straight_block prog init.retAddr blkEpilogue 1164 1182 1 st1 st2 hBlkE hE]
        exact execUnifiedLoop_ret hRet hDirty2 hStk2 hAlloc2 hFault2
      have hLoop64 := execUnifiedLoop_fuel_mono prog init.retAddr 26 64 0 _ _ (by decide) hLoop26
      have hAbi : execUnifiedMemAbi adler32ScalarSwarBytes [] 64 init stackMem0 =
          some { rax := st2.rax, rbx := st2.rbx, rbp := st2.rbp,
                 r12 := st2.r12, r13 := st2.r13, r14 := st2.r14, r15 := st2.r15,
                 rsp := st2.rsp + 8#64, retPc := init.retAddr, flags := st2.flags, mem := st2.mem } := by
        unfold execUnifiedMemAbi; rw [hDec]; exact hLoop64
      refine ⟨_, hAbi, hRax2, ?_, hRbx2, hRbp2, hR12_2, hR13_2, hR14_2, hR15_2,
              by rw [hRsp2, hRsp01], rfl, execUnifiedMemAbi_frame_preserved _ _ _ _ _ _ hAbi⟩
      rw [hRax2]; unfold adler32AbiSpec; simp [hOver]

/-- Exact symbolic stepping of the 19-instruction `blkInitUnpackPure` + 5-instruction `blkInitChunks`
    sequence (`0x048..0x0ae`), matching `adler32InitUnpack` and setting `nChunks = len / 4096`. -/
private theorem step_initUnpack_ok {st : MemState} {io initVal len : BitVec 64}
    {rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 s28 : BitVec 64}
    (hRbp : st.rbp = st.rsp0 - 48#64) (hRsp : st.rsp = st.rsp0 - 96#64)
    (hAlloc : st.stackAlloc = 96) (hStk : st.stack = []) (hDirty : st.rspDirty = false)
    (hFault : st.fault = false) (hWr : st.writable = [])
    (hDisj : StackDisjointFromReadable st.rsp0 st.readable)
    (hRbx : st.rbx = io) (hR9 : st.r9 = initVal)
    (hR11 : st.r11 = 0x00ff00ff00ff00ff#64) (hR12 : st.r12 = 0x0001000100010001#64)
    (hSlots : AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 s18 len s28) :
    ∃ st', execStraight (blkInitUnpackPure ++ blkInitChunks) st = some st' ∧
      st'.rsi = BitVec.ofNat 64 (adler32InitUnpack initVal).1 ∧
      st'.r14 = BitVec.ofNat 64 (adler32InitUnpack initVal).2 ∧
      st'.r10 = io ∧
      st'.r11 = 0x00ff00ff00ff00ff#64 ∧ st'.r12 = 0x0001000100010001#64 ∧
      st'.rbp = st.rbp ∧ st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackAlloc = 96 ∧ st'.stack = [] ∧ st'.rspDirty = false ∧
      st'.fault = false ∧ st'.mem = st.mem ∧ st'.readable = st.readable ∧ st'.writable = [] ∧
      AdlerStackSlots st.rsp0 st'.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 0#64 len (BitVec.ofNat 64 (len.toNat / 4096)) := by
  have hlt := st.rsp0.isLt; have hRspGe := hDisj.1
  have hA20 : (st.rsp0 - 48#64) + 0xffffffffffffffe0#64 = st.rsp0 - 80#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hA28 : (st.rsp0 - 48#64) + 0xffffffffffffffd8#64 = st.rsp0 - 88#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hA18 : (st.rsp0 - 48#64) + 0xffffffffffffffe8#64 = st.rsp0 - 72#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hUnp := bv64_initUnpack_exact initVal
  have hShr12 : len >>> 12#64 = BitVec.ofNat 64 (len.toNat / 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shr_const_toNat len 12 (by decide), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) len.isLt)]
  have hPure : ∃ stP, execStraight blkInitUnpackPure st = some stP ∧
      stP.rsi = BitVec.ofNat 64 (adler32InitUnpack initVal).1 ∧
      stP.r14 = BitVec.ofNat 64 (adler32InitUnpack initVal).2 ∧
      stP.r10 = io ∧
      stP.r11 = 0x00ff00ff00ff00ff#64 ∧ stP.r12 = 0x0001000100010001#64 ∧
      stP.rbp = st.rbp ∧ stP.rsp = st.rsp ∧ stP.rsp0 = st.rsp0 ∧
      stP.stackAlloc = 96 ∧ stP.stack = [] ∧ stP.rspDirty = false ∧
      stP.fault = false ∧ stP.mem = st.mem ∧ stP.stackMem = st.stackMem ∧
      stP.readable = st.readable ∧ stP.writable = [] := by
    unfold blkInitUnpackPure
    apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
    apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]
    apply execStraight_cmp_setae_movzx_64; intro fl2 rax2; dsimp only [getReg64, setReg64]
    apply execStraight_imul3_64; intro fl3; dsimp only [getReg64, setReg64]
    apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
    apply execStraight_sub_ne_64 rfl; intro fl4; dsimp only [getReg64, setReg64]
    apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
    apply execStraight_shr_64 (by decide) (by decide); intro fl5; dsimp only [getReg64, setReg64]
    apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
    apply execStraight_andImm_64; intro fl6; dsimp only [getReg64, setReg64]
    apply execStraight_cmp_setae_movzx_64; intro fl7 rax7; dsimp only [getReg64, setReg64]
    apply execStraight_imul3_64; intro fl8; dsimp only [getReg64, setReg64]
    apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
    apply execStraight_sub_ne_64 rfl; intro fl9; dsimp only [getReg64, setReg64]
    apply execStraight_movRR_64; dsimp only [getReg64, setReg64, execStraight]
    rw [hRbx, hR9, hR11, hR12]
    exact ⟨_, rfl, hUnp.1, hUnp.2, rfl, rfl, rfl, rfl, rfl, rfl, hAlloc, hStk, hDirty, hFault, rfl, rfl, rfl, hWr⟩
  obtain ⟨stP, hExecP, hPrsi, hPr14, hPr10, hPr11, hPr12, hPrbp, hPrsp, hPrsp0,
          hPalloc, hPstk, hPdirty, hPfault, hPmem, hPsm, hPrd, hPwr⟩ := hPure
  have hChunks : ∃ st', execStraight blkInitChunks stP = some st' ∧
      st'.rsi = stP.rsi ∧ st'.r14 = stP.r14 ∧ st'.r10 = stP.r10 ∧
      st'.r11 = stP.r11 ∧ st'.r12 = stP.r12 ∧
      st'.rbp = stP.rbp ∧ st'.rsp = stP.rsp ∧ st'.rsp0 = stP.rsp0 ∧
      st'.stackAlloc = 96 ∧ st'.stack = [] ∧ st'.rspDirty = false ∧
      st'.fault = false ∧ st'.mem = stP.mem ∧ st'.readable = stP.readable ∧ st'.writable = [] ∧
      AdlerStackSlots st.rsp0 st'.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 0#64 len (BitVec.ofNat 64 (len.toNat / 4096)) := by
    have hRbpP : stP.rbp = stP.rsp0 - 48#64 := by rw [hPrbp, hPrsp0]; exact hRbp
    have hRspP : stP.rsp = stP.rsp0 - 96#64 := by rw [hPrsp, hPrsp0]; exact hRsp
    have hDisjP : StackDisjointFromReadable stP.rsp0 stP.readable := by rw [hPrsp0, hPrd]; exact hDisj
    have hA20P : (stP.rsp0 - 48#64) + 0xffffffffffffffe0#64 = stP.rsp0 - 80#64 := by rw [hPrsp0]; exact hA20
    have hA28P : (stP.rsp0 - 48#64) + 0xffffffffffffffd8#64 = stP.rsp0 - 88#64 := by rw [hPrsp0]; exact hA28
    have hA18P : (stP.rsp0 - 48#64) + 0xffffffffffffffe8#64 = stP.rsp0 - 72#64 := by rw [hPrsp0]; exact hA18
    unfold blkInitChunks
    apply execStraight_load_stack96 (off := 80) hRbpP hRspP hPalloc hPfault hPwr hDisjP ⟨by decide, by decide⟩ hA20P
    rw [hPsm, hPrsp0, hSlots.m20]; dsimp only [setReg64]
    apply execStraight_shr_64 (by decide) (by decide); intro flS; dsimp only [getReg64, setReg64]
    apply execStraight_store_stack96 (off := 88) (by exact hRbpP) (by exact hRspP) (by exact hPalloc) (by exact hPfault) (by exact hPwr) (by exact hDisjP.1) ⟨by decide, by decide⟩ (by exact hA28P)
    dsimp only [getReg64]; rw [hShr12]
    apply execStraight_xorSelf_32; intro flX; dsimp only [setReg64]
    apply execStraight_store_stack96 (off := 72) (by exact hRbpP) (by exact hRspP) (by exact hPalloc) (by exact hPfault) (by exact hPwr) (by exact hDisjP.1) ⟨by decide, by decide⟩ (by exact hA18P)
    dsimp only [getReg64, execStraight]
    rw [hPsm, hPrsp0]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hPalloc, hPstk, hPdirty, hPfault, rfl, rfl, hPwr,
      slots_set_m18 hRspGe (slots_set_m28 hRspGe hSlots)⟩
  obtain ⟨st', hExecC, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15, hC16⟩ := hChunks
  refine ⟨st', ?_, hC1.trans hPrsi, hC2.trans hPr14, hC3.trans hPr10, hC4.trans hPr11, hC5.trans hPr12,
    hC6.trans hPrbp, hC7.trans hPrsp, hC8.trans hPrsp0, hC9, hC10, hC11, hC12,
    hC13.trans hPmem, hC14.trans hPrd, hC15, hC16⟩
  rw [execStraight_append, hExecP]; exact hExecC

/-- Direct inner 32-byte SWAR loop induction (reusable for BOTH the 128-iteration 4096-byte
    chunk loop at `0x0c5` AND the tail `rem/32`-iteration loop at `0x2a5`!). -/
private theorem exec_swar32_loop_ind (prog : List DecodedMemInstr) (retAddr : BitVec 64)
    {pcHdr pcJcc pcBody pcJmp pcExit : Nat}
    {hdrBlk : List X86MemInstr}
    (hHdrBlk : checkStraightBlock prog pcHdr pcJcc hdrBlk = true)
    (hJcc : findInstr prog pcJcc = some { offset := pcJcc, nextPc := pcBody, instr := .jcc .ae pcExit })
    (hBodyBlk : checkStraightBlock prog pcBody pcJmp blkSwarBody32 = true)
    (hJmp : findInstr prog pcJmp = some { offset := pcJmp, nextPc := pcExit, instr := .jmp pcHdr })
    (limit : Nat) (hLimLt : limit < 2 ^ 63)
    (hHdrStep : ∀ (idx : Nat) (st : MemState)
        (rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 : BitVec 64),
        idx ≤ limit →
        st.rbp = st.rsp0 - 48#64 → st.rsp = st.rsp0 - 96#64 → st.stackAlloc = 96 → st.fault = false → st.writable = [] →
        StackDisjointFromReadable st.rsp0 st.readable →
        AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 idx) s10 s18 s20 s28 →
        (s20 = BitVec.ofNat 64 limit ∨ limit = 128) →
        ∃ stH, execStraight hdrBlk st = some stH ∧
          evalCond .ae stH.flags = some (decide (limit ≤ idx)) ∧
          stH.rsi = st.rsi ∧ stH.r14 = st.r14 ∧ stH.r10 = st.r10 ∧
          stH.r11 = st.r11 ∧ stH.r12 = st.r12 ∧ stH.rbp = st.rbp ∧ stH.rsp = st.rsp ∧
          stH.rsp0 = st.rsp0 ∧ stH.stackAlloc = 96 ∧ stH.stack = st.stack ∧
          stH.rspDirty = st.rspDirty ∧ stH.fault = false ∧ stH.mem = st.mem ∧
          stH.stackMem = st.stackMem ∧ stH.readable = st.readable ∧ stH.writable = []) :
    ∀ (rem idx s1 s2 fuel : Nat) (st : MemState)
      (rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 : BitVec 64),
      idx + rem = limit →
      st.rbp = st.rsp0 - 48#64 → st.rsp = st.rsp0 - 96#64 →
      st.stackAlloc = 96 → st.stack = [] → st.rspDirty = false →
      st.fault = false → st.writable = [] →
      StackDisjointFromReadable st.rsp0 st.readable →
      st.r11 = 0x00ff00ff00ff00ff#64 → st.r12 = 0x0001000100010001#64 →
      st.rsi = BitVec.ofNat 64 s1 → st.r14 = BitVec.ofNat 64 s2 →
      AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 idx) s10 s18 s20 s28 →
      (s20 = BitVec.ofNat 64 limit ∨ limit = 128) →
      st.r10.toNat + 32 * rem ≤ 2 ^ 64 →
      (∀ k < 32 * rem, k % 8 = 0 → inAnyRangeSpanB (st.r10 + BitVec.ofNat 64 k) 8 st.readable = true) →
      ∃ stEnd,
        let bsRem := (List.range (32 * rem)).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)
        let res := adler32Raw s1 s2 bsRem
        execUnifiedLoop (rem * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel) prog pcHdr retAddr st =
          execUnifiedLoop fuel prog pcExit retAddr stEnd ∧
        stEnd.rsi = BitVec.ofNat 64 res.1 ∧
        stEnd.r14 = BitVec.ofNat 64 res.2 ∧
        stEnd.r10 = st.r10 + BitVec.ofNat 64 (32 * rem) ∧
        stEnd.r11 = 0x00ff00ff00ff00ff#64 ∧ stEnd.r12 = 0x0001000100010001#64 ∧
        stEnd.rbp = st.rbp ∧ stEnd.rsp = st.rsp ∧ stEnd.rsp0 = st.rsp0 ∧
        stEnd.stackAlloc = 96 ∧ stEnd.stack = [] ∧ stEnd.rspDirty = false ∧
        stEnd.fault = false ∧ stEnd.mem = st.mem ∧ stEnd.readable = st.readable ∧ stEnd.writable = [] ∧
        AdlerStackSlots st.rsp0 stEnd.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 limit) s10 s18 s20 s28 := by
  intro rem
  induction rem with
  | zero =>
      intro idx s1 s2 fuel st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28
        hSum hRbp hRsp hAlloc hStk hDirty hFault hWr hDisj hR11 hR12 hS1 hS2 hSlots hLim _ _
      have hIdxEq : idx = limit := by omega
      subst idx
      obtain ⟨stH, hH, hAe, hRsiH, hR14H, hR10H, hR11H, hR12H, hRbpH, hRspH, hRsp0H,
              hAllocH, hStkH, hDirtyH, hFaultH, hMemH, hSmH, hRdH, hWrH⟩ :=
        hHdrStep limit st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 (Nat.le_refl _)
          hRbp hRsp hAlloc hFault hWr hDisj hSlots hLim
      have hExec : execUnifiedLoop (0 * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel) prog pcHdr retAddr st =
          execUnifiedLoop fuel prog pcExit retAddr stH := by
        rw [show 0 * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel = hdrBlk.length + (fuel + 1) by omega,
            execUnifiedLoop_of_straight_block prog retAddr hdrBlk pcHdr pcJcc (fuel + 1) st stH hHdrBlk hH]
        exact execUnifiedLoop_jcc_true hJcc (by rw [hAe, decide_eq_true (Nat.le_refl limit)])
      refine ⟨stH, hExec, ?_, ?_, ?_, hR11H.trans hR11, hR12H.trans hR12, hRbpH, hRspH, hRsp0H,
        hAllocH, hStkH.trans hStk, hDirtyH.trans hDirty, hFaultH, hMemH, hRdH, hWrH, ?_⟩
      · rw [hRsiH, hS1]; rfl
      · rw [hR14H, hS2]; rfl
      · rw [hR10H]; simp
      · rw [hSmH]; exact hSlots
  | succ rem ih =>
      intro idx s1 s2 fuel st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28
        hSum hRbp hRsp hAlloc hStk hDirty hFault hWr hDisj hR11 hR12 hS1 hS2 hSlots hLim hNw hRd
      obtain ⟨stH, hH, hAe, hRsiH, hR14H, hR10H, hR11H, hR12H, hRbpH, hRspH, hRsp0H,
              hAllocH, hStkH, hDirtyH, hFaultH, hMemH, hSmH, hRdH, hWrH⟩ :=
        hHdrStep idx st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 (by omega)
          hRbp hRsp hAlloc hFault hWr hDisj hSlots hLim
      have hRd0 : inAnyRangeSpanB stH.r10 8 stH.readable = true := by
        rw [hR10H, hRdH]; simpa using hRd 0 (by omega) (by decide)
      have hRd1 : inAnyRangeSpanB (stH.r10 + 8#64) 8 stH.readable = true := by
        rw [hR10H, hRdH]; exact hRd 8 (by omega) (by decide)
      have hRd2 : inAnyRangeSpanB (stH.r10 + 16#64) 8 stH.readable = true := by
        rw [hR10H, hRdH]; exact hRd 16 (by omega) (by decide)
      have hRd3 : inAnyRangeSpanB (stH.r10 + 24#64) 8 stH.readable = true := by
        rw [hR10H, hRdH]; exact hRd 24 (by omega) (by decide)
      have hDisjH : StackDisjointFromReadable stH.rsp0 stH.readable := by rw [hRsp0H, hRdH]; exact hDisj
      have hSlotsH : AdlerStackSlots stH.rsp0 stH.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 idx) s10 s18 s20 s28 := by
        rw [hRsp0H, hSmH]; exact hSlots
      obtain ⟨stB, hB, hRsiB, hR14B, hR10B, hR11B, hR12B, hRbpB, hRspB, hRsp0B,
              hAllocB, hStkB, hDirtyB, hFaultB, hMemB, hRdB, hWrB, hSlotsB⟩ :=
        step_swarBody32_ok (st := stH) (s1 := s1) (s2 := s2)
          (by rw [hRbpH, hRsp0H]; exact hRbp) (by rw [hRspH, hRsp0H]; exact hRsp)
          hAllocH (hStkH.trans hStk) (hDirtyH.trans hDirty) hFaultH hWrH hDisjH
          (hR11H.trans hR11) (hR12H.trans hR12) (hRsiH.trans hS1) (hR14H.trans hS2)
          hSlotsH (by rw [hR10H]; omega) hRd0 hRd1 hRd2 hRd3
      let bs32 := (List.range 32).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)
      let res1 := adler32Raw s1 s2 bs32
      have hBsEq : ((List.range 32).map fun i => stH.mem (stH.r10 + BitVec.ofNat 64 i)) = bs32 := by
        simp [bs32, hMemH, hR10H]
      rw [hBsEq] at hRsiB hR14B
      have hIdxInc : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hR10B' : stB.r10 = st.r10 + 32#64 := by rw [hR10B, hR10H]
      have hNwB : stB.r10.toNat + 32 * rem ≤ 2 ^ 64 := by
        cases rem with
        | zero => simp; exact Nat.le_of_lt stB.r10.isLt
        | succ rem' =>
            rw [hR10B', bv64_add_small_toNat (by omega)]
            omega
      have hRdNext : ∀ k < 32 * rem, k % 8 = 0 → inAnyRangeSpanB (stB.r10 + BitVec.ofNat 64 k) 8 stB.readable = true := by
        intro k hk hk8
        have hEqA : stB.r10 + BitVec.ofNat 64 k = st.r10 + BitVec.ofNat 64 (32 + k) := by
          apply BitVec.eq_of_toNat_eq
          rw [hR10B', bv64_add_small_toNat (by rw [bv64_add_small_toNat (by omega)]; omega),
              bv64_add_small_toNat (by omega), bv64_add_small_toNat (by omega)]
          omega
        rw [hEqA, hRdB, hRdH]
        exact hRd (32 + k) (by omega) (by omega)
      have hSlotsB' : AdlerStackSlots stB.rsp0 stB.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 (idx + 1)) s10 s18 s20 s28 := by
        rw [hRsp0B, ← hIdxInc]; exact hSlotsB
      obtain ⟨stEnd, hRec, hRsiE, hR14E, hR10E, hR11E, hR12E, hRbpE, hRspE, hRsp0E,
              hAllocE, hStkE, hDirtyE, hFaultE, hMemE, hRdE, hWrE, hSlotsE⟩ :=
        ih (idx + 1) res1.1 res1.2 fuel stB rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28
          (by omega) (by rw [hRbpB, hRbpH, hRsp0B, hRsp0H]; exact hRbp)
          (by rw [hRspB, hRspH, hRsp0B, hRsp0H]; exact hRsp)
          hAllocB hStkB hDirtyB hFaultB hWrB (by rw [hRsp0B, hRdB]; exact hDisjH)
          hR11B hR12B hRsiB hR14B hSlotsB' hLim hNwB hRdNext
      have hFuelSplit : (rem + 1) * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel =
          hdrBlk.length + (1 + (blkSwarBody32.length + (1 + (rem * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel)))) := by
        have hbl : blkSwarBody32.length = 73 := rfl
        rw [Nat.succ_mul]
        omega
      have hExec : execUnifiedLoop ((rem + 1) * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel) prog pcHdr retAddr st =
          execUnifiedLoop fuel prog pcExit retAddr stEnd := by
        rw [hFuelSplit,
            execUnifiedLoop_of_straight_block prog retAddr hdrBlk pcHdr pcJcc _ st stH hHdrBlk hH]
        rw [show 1 + (blkSwarBody32.length + (1 + (rem * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel))) =
                 (blkSwarBody32.length + (1 + (rem * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel))) + 1 by omega,
            execUnifiedLoop_jcc_false hJcc (by rw [hAe, decide_eq_false (by omega)])]
        rw [execUnifiedLoop_of_straight_block prog retAddr blkSwarBody32 pcBody pcJmp _ stH stB hBodyBlk hB]
        rw [show 1 + (rem * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel) =
                 (rem * (hdrBlk.length + 75) + (hdrBlk.length + 1) + fuel) + 1 by omega,
            execUnifiedLoop_jmp hJmp]
        exact hRec
      have hSliceAppend :
          ((List.range (32 * (rem + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)) =
          bs32 ++ ((List.range (32 * rem)).map fun i => stB.mem (stB.r10 + BitVec.ofNat 64 i)) := by
        have hTake : (((List.range (32 * (rem + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)).take 32) = bs32 := by
          apply List.ext_getElem
          · simp [bs32]; omega
          · intro i h1 h2; simp [bs32]
        have hDrop : (((List.range (32 * (rem + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)).drop 32) =
            ((List.range (32 * rem)).map fun i => stB.mem (stB.r10 + BitVec.ofNat 64 i)) := by
          rw [show 32 * (rem + 1) = 32 + 32 * rem by omega,
              list_range_slice_eq st.mem st.r10 32 (32 * rem), hMemB, hMemH, hR10B']
        rw [← hTake, ← hDrop, List.take_append_drop]
      refine ⟨stEnd, hExec, ?_, ?_, ?_, hR11E, hR12E,
        hRbpE.trans (hRbpB.trans hRbpH), hRspE.trans (hRspB.trans hRspH),
        hRsp0E.trans (hRsp0B.trans hRsp0H), hAllocE, hStkE, hDirtyE, hFaultE,
        hMemE.trans (hMemB.trans hMemH), hRdE.trans (hRdB.trans hRdH), hWrE, ?_⟩
      · rw [hSliceAppend, adler32Raw_append]; exact hRsiE
      · rw [hSliceAppend, adler32Raw_append]; exact hR14E
      · rw [hR10E, hR10B', BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [hRsp0B, hRsp0H] at hSlotsE; exact hSlotsE

private theorem step_innerCmp_ok (idx : Nat) (st : MemState)
    (rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 : BitVec 64)
    (hIdx : idx ≤ 128) (hRbp : st.rbp = st.rsp0 - 48#64) (hRsp : st.rsp = st.rsp0 - 96#64) (hAlloc : st.stackAlloc = 96)
    (hFault : st.fault = false) (hWr : st.writable = [])
    (hDisj : StackDisjointFromReadable st.rsp0 st.readable)
    (hSlots : AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 idx) s10 s18 s20 s28)
    (_ : s20 = BitVec.ofNat 64 128 ∨ 128 = 128) :
    ∃ stH, execStraight blkInnerCmp st = some stH ∧
      evalCond .ae stH.flags = some (decide (128 ≤ idx)) ∧
      stH.rsi = st.rsi ∧ stH.r14 = st.r14 ∧ stH.r10 = st.r10 ∧
      stH.r11 = st.r11 ∧ stH.r12 = st.r12 ∧ stH.rbp = st.rbp ∧ stH.rsp = st.rsp ∧
      stH.rsp0 = st.rsp0 ∧ stH.stackAlloc = 96 ∧ stH.stack = st.stack ∧
      stH.rspDirty = st.rspDirty ∧ stH.fault = false ∧ stH.mem = st.mem ∧
      stH.stackMem = st.stackMem ∧ stH.readable = st.readable ∧ stH.writable = [] := by
  have hA08 : (st.rsp0 - 48#64) + 0xfffffffffffffff8#64 = st.rsp0 - 56#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hEa : evalMemAddr st { base := some .rbp, index := none, disp := some 0xfffffffffffffff8#64 } = st.rsp0 - 56#64 := by
    unfold evalMemAddr; dsimp only [getReg64]; rw [hRbp, hA08]
  have hStep : execStraight blkInnerCmp st =
      some { st with flags := X86_64MemSem.subFlags (BitVec.ofNat 64 idx) 0x80#64 } := by
    unfold blkInnerCmp
    rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr]
    rw [hEa, readMem64Checked_stack96 (off := 56) hRsp hAlloc hFault hWr hDisj ⟨by decide, by decide⟩, hSlots.m08]
    dsimp only [execStraight]; rfl
  refine ⟨_, hStep, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAlloc, rfl, rfl, hFault, rfl, rfl, rfl, hWr⟩
  unfold evalCond X86_64MemSem.subFlags; dsimp only; congr 1
  rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  rw [show (0x80#64 : BitVec 64).toNat = 128 from rfl]
  by_cases h : 128 ≤ idx <;> simp [h, show (idx < 128) ↔ ¬(128 ≤ idx) by omega]

private theorem step_tailCmp_ok (limit : Nat) (hLim : limit < 2 ^ 63) (idx : Nat) (st : MemState)
    (rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 : BitVec 64)
    (hIdx : idx ≤ limit) (hRbp : st.rbp = st.rsp0 - 48#64) (hRsp : st.rsp = st.rsp0 - 96#64) (hAlloc : st.stackAlloc = 96)
    (hFault : st.fault = false) (hWr : st.writable = [])
    (hDisj : StackDisjointFromReadable st.rsp0 st.readable)
    (hSlots : AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 (BitVec.ofNat 64 idx) s10 s18 s20 s28)
    (hS20 : s20 = BitVec.ofNat 64 limit) :
    ∃ stH, execStraight blkTailCmp st = some stH ∧
      evalCond .ae stH.flags = some (decide (limit ≤ idx)) ∧
      stH.rsi = st.rsi ∧ stH.r14 = st.r14 ∧ stH.r10 = st.r10 ∧
      stH.r11 = st.r11 ∧ stH.r12 = st.r12 ∧ stH.rbp = st.rbp ∧ stH.rsp = st.rsp ∧
      stH.rsp0 = st.rsp0 ∧ stH.stackAlloc = 96 ∧ stH.stack = st.stack ∧
      stH.rspDirty = st.rspDirty ∧ stH.fault = false ∧ stH.mem = st.mem ∧
      stH.stackMem = st.stackMem ∧ stH.readable = st.readable ∧ stH.writable = [] := by
  have hA08 : (st.rsp0 - 48#64) + 0xfffffffffffffff8#64 = st.rsp0 - 56#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  have hA20 : (st.rsp0 - 48#64) + 0xffffffffffffffe0#64 = st.rsp0 - 80#64 :=
    bv64_sub_add_eq_sub _ _ _ _ (by decide)
  unfold blkTailCmp
  apply execStraight_load_stack96 (off := 56) hRbp hRsp hAlloc hFault hWr hDisj ⟨by decide, by decide⟩ hA08
  rw [hSlots.m08]; dsimp only [setReg64]
  apply execStraight_load_stack96 (off := 80) (by exact hRbp) (by exact hRsp) (by exact hAlloc) (by exact hFault) (by exact hWr) (by exact hDisj) ⟨by decide, by decide⟩ (by exact hA20)
  rw [hSlots.m20, hS20]; dsimp only [setReg64]
  rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, getReg64, aluEval, execStraight]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAlloc, rfl, rfl, hFault, rfl, rfl, rfl, hWr⟩
  unfold evalCond X86_64MemSem.subFlags; dsimp only; congr 1
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64)]
  by_cases h : limit ≤ idx <;> simp [h, show (idx < limit) ↔ ¬(limit ≤ idx) by omega]

/-- Scalar byte-tail loop induction (`0x3cc..0x3e1`) matching `adler32Raw` byte-for-byte! -/
private theorem exec_scalar_tail_loop_ind (prog : List DecodedMemInstr) (retAddr : BitVec 64)
    (hCmp : checkStraightBlock prog 972 975 blkScalarCmp = true)
    (hJcc : findInstr prog 975 = some { offset := 975, nextPc := 977, instr := .jcc .ae 993 })
    (hBody : checkStraightBlock prog 977 991 blkScalarBody = true)
    (hJmp : findInstr prog 991 = some { offset := 991, nextPc := 993, instr := .jmp 972 }) :
    ∀ (rem idx limit s1 s2 fuel : Nat) (st : MemState),
      idx + rem = limit → limit < 32 →
      st.r9 = BitVec.ofNat 64 idx → st.r11 = BitVec.ofNat 64 limit →
      st.rsi = BitVec.ofNat 64 s1 → st.r14 = BitVec.ofNat 64 s2 →
      st.stackAlloc = 96 → st.fault = false →
      st.r10.toNat + limit ≤ 2 ^ 64 →
      (∀ k < limit, inAnyRangeSpanB (st.r10 + BitVec.ofNat 64 k) 1 st.readable = true) →
      ∃ stEnd,
        let bsTail := (List.range rem).map fun i => st.mem (st.r10 + BitVec.ofNat 64 (idx + i))
        let res := adler32Raw s1 s2 bsTail
        execUnifiedLoop (rem * 7 + 2 + fuel) prog 972 retAddr st =
          execUnifiedLoop fuel prog 993 retAddr stEnd ∧
        stEnd.rsi = BitVec.ofNat 64 res.1 ∧
        stEnd.r14 = BitVec.ofNat 64 res.2 ∧
        stEnd.rbp = st.rbp ∧ stEnd.rsp = st.rsp ∧ stEnd.rsp0 = st.rsp0 ∧
        stEnd.stackAlloc = 96 ∧ stEnd.stack = st.stack ∧ stEnd.rspDirty = st.rspDirty ∧
        stEnd.fault = false ∧ stEnd.mem = st.mem ∧ stEnd.stackMem = st.stackMem ∧
        stEnd.readable = st.readable ∧ stEnd.writable = st.writable := by
  intro rem
  induction rem with
  | zero =>
      intro idx limit s1 s2 fuel st hSum hLim hR9 hR11 hS1 hS2 hAlloc hFault _ _
      have hEq : idx = limit := by omega
      subst idx
      have hStepCmp : execStraight blkScalarCmp st =
          some { st with flags := X86_64MemSem.subFlags (BitVec.ofNat 64 limit) (BitVec.ofNat 64 limit) } := by
        unfold blkScalarCmp; rw [execStraight_cons]
        dsimp only [execUnifiedInstr, execMemInstr, getReg64, aluEval, execStraight]
        rw [hR9, hR11]
      have hAe : evalCond .ae (X86_64MemSem.subFlags (BitVec.ofNat 64 limit) (BitVec.ofNat 64 limit)) = some true := by
        unfold evalCond X86_64MemSem.subFlags; dsimp only; simp [BitVec.ult]
      have hExec : execUnifiedLoop (0 * 7 + 2 + fuel) prog 972 retAddr st =
          execUnifiedLoop fuel prog 993 retAddr { st with flags := X86_64MemSem.subFlags (BitVec.ofNat 64 limit) (BitVec.ofNat 64 limit) } := by
        rw [show 0 * 7 + 2 + fuel = blkScalarCmp.length + (fuel + 1) by
              have : blkScalarCmp.length = 1 := rfl; omega,
            execUnifiedLoop_of_straight_block prog retAddr blkScalarCmp 972 975 (fuel + 1) st _ hCmp hStepCmp]
        exact execUnifiedLoop_jcc_true hJcc hAe
      exact ⟨_, hExec, hS1, hS2, rfl, rfl, rfl, hAlloc, rfl, rfl, hFault, rfl, rfl, rfl, rfl⟩
  | succ rem ih =>
      intro idx limit s1 s2 fuel st hSum hLim hR9 hR11 hS1 hS2 hAlloc hFault hNw hRd
      let flCmp := X86_64MemSem.subFlags (BitVec.ofNat 64 idx) (BitVec.ofNat 64 limit)
      have hStepCmp : execStraight blkScalarCmp st = some { st with flags := flCmp } := by
        unfold blkScalarCmp; rw [execStraight_cons]
        dsimp only [execUnifiedInstr, execMemInstr, getReg64, aluEval, execStraight]
        rw [hR9, hR11]
      have hAe : evalCond .ae flCmp = some false := by
        unfold flCmp evalCond X86_64MemSem.subFlags; dsimp only
        rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64)]
        simp [show idx < limit by omega]
      let b := st.mem (st.r10 + BitVec.ofNat 64 idx)
      have hRdIdx : inAnyRangeSpanB (st.r10 + BitVec.ofNat 64 idx) 1 st.readable = true := hRd idx (by omega)
      have hZext : BitVec.zeroExtend 64 b.toBitVec = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b.toNat_lt; omega : b.toNat < 2 ^ 64)]
      have hStepBody : ∃ st1, execStraight blkScalarBody { st with flags := flCmp } = some st1 ∧
          st1.rsi = BitVec.ofNat 64 (s1 + b.toNat) ∧
          st1.r14 = BitVec.ofNat 64 (s2 + (s1 + b.toNat)) ∧
          st1.r9 = BitVec.ofNat 64 (idx + 1) ∧
          st1.r10 = st.r10 ∧ st1.r11 = BitVec.ofNat 64 limit ∧
          st1.rbp = st.rbp ∧ st1.rsp = st.rsp ∧ st1.rsp0 = st.rsp0 ∧
          st1.stackAlloc = 96 ∧ st1.stack = st.stack ∧ st1.rspDirty = st.rspDirty ∧
          st1.fault = false ∧ st1.mem = st.mem ∧ st1.stackMem = st.stackMem ∧
          st1.readable = st.readable ∧ st1.writable = st.writable := by
        let stCmp : MemState := { st with flags := flCmp }
        have hRead8 : readMem8Checked stCmp (st.r10 + BitVec.ofNat 64 idx) = (b.toBitVec, stCmp) :=
          readMem8Checked_caller (st := stCmp) hAlloc hFault hRdIdx
        have hEa8 : evalMemAddr stCmp { base := some .r10, index := some (.r9, 0), disp := none } =
            st.r10 + BitVec.ofNat 64 idx := by
          unfold evalMemAddr; dsimp only [getReg64, stCmp]; rw [hR9]; rfl
        have hLoadB : execUnifiedInstr stCmp (.loadZx8 .r8 { base := some .r10, index := some (.r9, 0), disp := none }) =
            some (setReg64 stCmp .r8 (BitVec.ofNat 64 b.toNat)) := by
          unfold execUnifiedInstr execMemInstr; dsimp only
          rw [hEa8, hRead8, hZext]
        unfold blkScalarBody
        rw [execStraight_cons, hLoadB]; dsimp only [stCmp, setReg64]
        apply execStraight_add_64; intro fl1; dsimp only [getReg64, setReg64]
        apply execStraight_add_64; intro fl2; dsimp only [getReg64, setReg64]
        apply execStraight_inc_64 (by decide); intro fl3; dsimp only [getReg64, setReg64, execStraight]
        rw [hR9, hR11, hS1, hS2]
        refine ⟨_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, hAlloc, rfl, rfl, hFault, rfl, rfl, rfl, rfl⟩
        · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
        · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
        · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
      obtain ⟨st1, hB, hS1_1, hS2_1, hR9_1, hR10_1, hR11_1, hRbp1, hRsp1, hRsp01,
              hAlloc1, hStk1, hDirty1, hFault1, hMem1, hSm1, hRd1, hWr1⟩ := hStepBody
      obtain ⟨stEnd, hRec, hRsiE, hR14E, hRbpE, hRspE, hRsp0E, hAllocE, hStkE, hDirtyE,
              hFaultE, hMemE, hSmE, hRdE, hWrE⟩ :=
        ih (idx + 1) limit (s1 + b.toNat) (s2 + (s1 + b.toNat)) fuel st1
          (by omega) hLim hR9_1 hR11_1 hS1_1 hS2_1 hAlloc1 hFault1
          (by rw [hR10_1]; exact hNw) (by rw [hR10_1, hRd1]; exact hRd)
      have hExec : execUnifiedLoop ((rem + 1) * 7 + 2 + fuel) prog 972 retAddr st =
          execUnifiedLoop fuel prog 993 retAddr stEnd := by
        rw [show (rem + 1) * 7 + 2 + fuel = blkScalarCmp.length + (1 + (blkScalarBody.length + (1 + (rem * 7 + 2 + fuel)))) by
              have : blkScalarCmp.length = 1 := rfl
              have : blkScalarBody.length = 4 := rfl
              omega,
            execUnifiedLoop_of_straight_block prog retAddr blkScalarCmp 972 975 _ st _ hCmp hStepCmp]
        rw [show 1 + (blkScalarBody.length + (1 + (rem * 7 + 2 + fuel))) =
                 (blkScalarBody.length + (1 + (rem * 7 + 2 + fuel))) + 1 by omega,
            execUnifiedLoop_jcc_false hJcc hAe]
        rw [execUnifiedLoop_of_straight_block prog retAddr blkScalarBody 977 991 _ _ st1 hBody hB]
        rw [show 1 + (rem * 7 + 2 + fuel) = (rem * 7 + 2 + fuel) + 1 by omega,
            execUnifiedLoop_jmp hJmp]
        exact hRec
      have hListCons :
          ((List.range (rem + 1)).map fun i => st.mem (st.r10 + BitVec.ofNat 64 (idx + i))) =
          b :: ((List.range rem).map fun i => st1.mem (st1.r10 + BitVec.ofNat 64 (idx + 1 + i))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left; intro x _
        simp only [Function.comp, hMem1, hR10_1, show idx + (x + 1) = idx + 1 + x by omega]
      refine ⟨stEnd, hExec, ?_, ?_, hRbpE.trans hRbp1, hRspE.trans hRsp1, hRsp0E.trans hRsp01,
        hAllocE, hStkE.trans hStk1, hDirtyE.trans hDirty1, hFaultE,
        hMemE.trans hMem1, hSmE.trans hSm1, hRdE.trans hRd1, hWrE.trans hWr1⟩
      · rw [hListCons]; exact hRsiE
      · rw [hListCons]; exact hR14E

private theorem bv64_add_4096_le {a : BitVec 64} {rc : Nat}
    (h : a.toNat + 4096 * (rc + 1 + 1) ≤ 2 ^ 64) :
    (a + 4096#64).toNat + 4096 * (rc + 1) ≤ 2 ^ 64 := by
  have hLt : a.toNat + 4096 < 2 ^ 64 := by omega
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt hLt]
  omega

/-- Outer 4,096-byte chunk loop induction (`0x0ae..0x288`): runs `remChunks` chunks of `4,096 B`
    each (`128 × 32 B` SWAR + 2-stage `mod65521Fold2` on `s1` and `s2`), matching `adler32Mod`! -/
private theorem exec_outer_chunk_loop_ind (prog : List DecodedMemInstr) (retAddr : BitVec 64)
    (hOuterCmp : checkStraightBlock prog 174 185 blkOuterCmp = true)
    (hOuterJcc : findInstr prog 185 = some { offset := 185, nextPc := 648, instr := .jcc .ae 648 } ∨
                 findInstr prog 185 = some { offset := 185, nextPc := 191, instr := .jcc .ae 648 })
    (hInnerInit : checkStraightBlock prog 191 197 blkInnerInit = true)
    (hInnerCmp : checkStraightBlock prog 197 205 blkInnerCmp = true)
    (hInnerJcc : findInstr prog 205 = some { offset := 205, nextPc := 211, instr := .jcc .ae 478 })
    (hSwarBody : checkStraightBlock prog 211 473 blkSwarBody32 = true)
    (hInnerJmp : findInstr prog 473 = some { offset := 473, nextPc := 478, instr := .jmp 197 })
    (hChunkFold : checkStraightBlock prog 478 643 (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc) = true)
    (hOuterJmp : findInstr prog 643 = some { offset := 643, nextPc := 648, instr := .jmp 174 })
    (hOuterJccExact : findInstr prog 185 = some { offset := 185, nextPc := 191, instr := .jcc .ae 648 }) :
    ∀ (remChunks doneChunks nChunks s1 s2 fuel : Nat) (st : MemState)
      (rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 lenBv : BitVec 64),
      doneChunks + remChunks = nChunks → nChunks ≤ 262144 →
      s1 < ADLER_MOD → s2 < ADLER_MOD →
      st.rbp = st.rsp0 - 48#64 → st.rsp = st.rsp0 - 96#64 →
      st.stackAlloc = 96 → st.stack = [] → st.rspDirty = false →
      st.fault = false → st.writable = [] →
      StackDisjointFromReadable st.rsp0 st.readable →
      st.r11 = 0x00ff00ff00ff00ff#64 → st.r12 = 0x0001000100010001#64 →
      st.rsi = BitVec.ofNat 64 s1 → st.r14 = BitVec.ofNat 64 s2 →
      AdlerStackSlots st.rsp0 st.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0
        s08 s10 (BitVec.ofNat 64 doneChunks) lenBv (BitVec.ofNat 64 nChunks) →
      st.r10.toNat + 4096 * remChunks ≤ 2 ^ 64 →
      (∀ k < 4096 * remChunks, k % 8 = 0 → inAnyRangeSpanB (st.r10 + BitVec.ofNat 64 k) 8 st.readable = true) →
      ∃ stEnd s08',
        let bsChunks := (List.range (4096 * remChunks)).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)
        let res := adler32Mod s1 s2 bsChunks
        execUnifiedLoop (remChunks * 9776 + 4 + fuel) prog 174 retAddr st =
          execUnifiedLoop fuel prog 648 retAddr stEnd ∧
        stEnd.rsi = BitVec.ofNat 64 res.1 ∧
        stEnd.r14 = BitVec.ofNat 64 res.2 ∧
        res.1 < ADLER_MOD ∧ res.2 < ADLER_MOD ∧
        stEnd.r10 = st.r10 + BitVec.ofNat 64 (4096 * remChunks) ∧
        stEnd.r11 = 0x00ff00ff00ff00ff#64 ∧ stEnd.r12 = 0x0001000100010001#64 ∧
        stEnd.rbp = st.rbp ∧ stEnd.rsp = st.rsp ∧ stEnd.rsp0 = st.rsp0 ∧
        stEnd.stackAlloc = 96 ∧ stEnd.stack = [] ∧ stEnd.rspDirty = false ∧
        stEnd.fault = false ∧ stEnd.mem = st.mem ∧ stEnd.readable = st.readable ∧ stEnd.writable = [] ∧
        AdlerStackSlots st.rsp0 stEnd.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0
          s08' s10 (BitVec.ofNat 64 nChunks) lenBv (BitVec.ofNat 64 nChunks) := by
  intro remChunks
  induction remChunks with
  | zero =>
      intro doneChunks nChunks s1 s2 fuel st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 lenBv
        hSum hLim hs1 hs2 hRbp hRsp hAlloc hStk hDirty hFault hWr hDisj hR11 hR12 hS1 hS2 hSlots _ _
      have hEq : doneChunks = nChunks := by omega
      subst doneChunks
      have hA18 : (st.rsp0 - 48#64) + 0xffffffffffffffe8#64 = st.rsp0 - 72#64 :=
        bv64_sub_add_eq_sub _ _ _ _ (by decide)
      have hA28 : (st.rsp0 - 48#64) + 0xffffffffffffffd8#64 = st.rsp0 - 88#64 :=
        bv64_sub_add_eq_sub _ _ _ _ (by decide)
      have hCmpStep : ∃ stC, execStraight blkOuterCmp st = some stC ∧
          evalCond .ae stC.flags = some true ∧
          stC.rsi = st.rsi ∧ stC.r14 = st.r14 ∧ stC.r10 = st.r10 ∧
          stC.r11 = st.r11 ∧ stC.r12 = st.r12 ∧ stC.rbp = st.rbp ∧ stC.rsp = st.rsp ∧
          stC.rsp0 = st.rsp0 ∧ stC.stackAlloc = 96 ∧ stC.stack = [] ∧ stC.rspDirty = false ∧
          stC.fault = false ∧ stC.mem = st.mem ∧ stC.stackMem = st.stackMem ∧
          stC.readable = st.readable ∧ stC.writable = [] := by
        unfold blkOuterCmp
        apply execStraight_load_stack96 (off := 72) hRbp hRsp hAlloc hFault hWr hDisj ⟨by decide, by decide⟩ hA18
        rw [hSlots.m18]; dsimp only [setReg64]
        apply execStraight_load_stack96 (off := 88) (by exact hRbp) (by exact hRsp) (by exact hAlloc) (by exact hFault) (by exact hWr) (by exact hDisj) ⟨by decide, by decide⟩ (by exact hA28)
        rw [hSlots.m28]; dsimp only [setReg64]
        rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, getReg64, aluEval, execStraight]
        refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAlloc, hStk, hDirty, hFault, rfl, rfl, rfl, hWr⟩
        unfold evalCond X86_64MemSem.subFlags; dsimp only; simp [BitVec.ult]
      obtain ⟨stC, hC, hAe, hRsiC, hR14C, hR10C, hR11C, hR12C, hRbpC, hRspC, hRsp0C,
              hAllocC, hStkC, hDirtyC, hFaultC, hMemC, hSmC, hRdC, hWrC⟩ := hCmpStep
      have hExec : execUnifiedLoop (0 * 9776 + 4 + fuel) prog 174 retAddr st =
          execUnifiedLoop fuel prog 648 retAddr stC := by
        rw [show 0 * 9776 + 4 + fuel = blkOuterCmp.length + (fuel + 1) by
              have : blkOuterCmp.length = 3 := rfl; omega,
            execUnifiedLoop_of_straight_block prog retAddr blkOuterCmp 174 185 (fuel + 1) st stC hOuterCmp hC]
        exact execUnifiedLoop_jcc_true hOuterJccExact hAe
      refine ⟨stC, s08, hExec, ?_, ?_, ?_, ?_, ?_, hR11C.trans hR11, hR12C.trans hR12,
        hRbpC, hRspC, hRsp0C, hAllocC, hStkC, hDirtyC, hFaultC, hMemC, hRdC, hWrC, ?_⟩
      · rw [hRsiC, hS1]; simp [adler32Mod, Nat.mod_eq_of_lt hs1]
      · rw [hR14C, hS2]; simp [adler32Mod, Nat.mod_eq_of_lt hs2]
      · simp [adler32Mod, Nat.mod_eq_of_lt hs1]; exact hs1
      · simp [adler32Mod, Nat.mod_eq_of_lt hs2]; exact hs2
      · rw [hR10C]; simp
      · rw [hSmC]; exact hSlots
  | succ remChunks ih =>
      intro doneChunks nChunks s1 s2 fuel st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s08 s10 lenBv
        hSum hLim hs1 hs2 hRbp hRsp hAlloc hStk hDirty hFault hWr hDisj hR11 hR12 hS1 hS2 hSlots hNw hRd
      have hA18 : (st.rsp0 - 48#64) + 0xffffffffffffffe8#64 = st.rsp0 - 72#64 :=
        bv64_sub_add_eq_sub _ _ _ _ (by decide)
      have hA28 : (st.rsp0 - 48#64) + 0xffffffffffffffd8#64 = st.rsp0 - 88#64 :=
        bv64_sub_add_eq_sub _ _ _ _ (by decide)
      have hA08 : (st.rsp0 - 48#64) + 0xfffffffffffffff8#64 = st.rsp0 - 56#64 :=
        bv64_sub_add_eq_sub _ _ _ _ (by decide)
      -- Step 1: Outer header cmp (`doneChunks < nChunks`)
      have hCmpStep : ∃ stC, execStraight blkOuterCmp st = some stC ∧
          evalCond .ae stC.flags = some false ∧
          stC.rsi = st.rsi ∧ stC.r14 = st.r14 ∧ stC.r10 = st.r10 ∧
          stC.r11 = st.r11 ∧ stC.r12 = st.r12 ∧ stC.rbp = st.rbp ∧ stC.rsp = st.rsp ∧
          stC.rsp0 = st.rsp0 ∧ stC.stackAlloc = 96 ∧ stC.stack = [] ∧ stC.rspDirty = false ∧
          stC.fault = false ∧ stC.mem = st.mem ∧ stC.stackMem = st.stackMem ∧
          stC.readable = st.readable ∧ stC.writable = [] := by
        unfold blkOuterCmp
        apply execStraight_load_stack96 (off := 72) hRbp hRsp hAlloc hFault hWr hDisj ⟨by decide, by decide⟩ hA18
        rw [hSlots.m18]; dsimp only [setReg64]
        apply execStraight_load_stack96 (off := 88) (by exact hRbp) (by exact hRsp) (by exact hAlloc) (by exact hFault) (by exact hWr) (by exact hDisj) ⟨by decide, by decide⟩ (by exact hA28)
        rw [hSlots.m28]; dsimp only [setReg64]
        rw [execStraight_cons]; dsimp only [execUnifiedInstr, execMemInstr, getReg64, aluEval, execStraight]
        refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAlloc, hStk, hDirty, hFault, rfl, rfl, rfl, hWr⟩
        unfold evalCond X86_64MemSem.subFlags; dsimp only
        rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : doneChunks < 2 ^ 64), Nat.mod_eq_of_lt (by omega : nChunks < 2 ^ 64)]
        simp [show doneChunks < nChunks by omega]
      obtain ⟨stC, hC, hAeC, hRsiC, hR14C, hR10C, hR11C, hR12C, hRbpC, hRspC, hRsp0C,
              hAllocC, hStkC, hDirtyC, hFaultC, hMemC, hSmC, hRdC, hWrC⟩ := hCmpStep
      -- Step 2: Inner loop init (`[rbp - 8] := 0`)
      have hInitStep : ∃ stI, execStraight blkInnerInit stC = some stI ∧
          stI.rsi = BitVec.ofNat 64 s1 ∧ stI.r14 = BitVec.ofNat 64 s2 ∧ stI.r10 = st.r10 ∧
          stI.r11 = 0x00ff00ff00ff00ff#64 ∧ stI.r12 = 0x0001000100010001#64 ∧
          stI.rbp = st.rsp0 - 48#64 ∧ stI.rsp = st.rsp0 - 96#64 ∧ stI.rsp0 = st.rsp0 ∧
          stI.stackAlloc = 96 ∧ stI.stack = [] ∧ stI.rspDirty = false ∧
          stI.fault = false ∧ stI.mem = st.mem ∧ stI.readable = st.readable ∧ stI.writable = [] ∧
          AdlerStackSlots st.rsp0 stI.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0
            0#64 s10 (BitVec.ofNat 64 doneChunks) lenBv (BitVec.ofNat 64 nChunks) := by
        have hRbpC' : stC.rbp = stC.rsp0 - 48#64 := by rw [hRbpC, hRsp0C]; exact hRbp
        have hRspC' : stC.rsp = stC.rsp0 - 96#64 := by rw [hRspC, hRsp0C]; exact hRsp
        have hRspGeC : 96 ≤ stC.rsp0.toNat := by rw [hRsp0C]; exact hDisj.1
        have hA08C : (stC.rsp0 - 48#64) + 0xfffffffffffffff8#64 = stC.rsp0 - 56#64 := by rw [hRsp0C]; exact hA08
        unfold blkInnerInit
        apply execStraight_xorSelf_32; intro flX; dsimp only [setReg64]
        apply execStraight_store_stack96 (off := 56) (by exact hRbpC') (by exact hRspC') (by exact hAllocC) (by exact hFaultC) (by exact hWrC) (by exact hRspGeC) ⟨by decide, by decide⟩ (by exact hA08C)
        dsimp only [getReg64, execStraight]
        refine ⟨_, rfl, hRsiC.trans hS1, hR14C.trans hS2, hR10C, hR11C.trans hR11, hR12C.trans hR12,
          hRbpC.trans hRbp, hRspC.trans hRsp, hRsp0C, hAllocC, hStkC, hDirtyC, hFaultC, hMemC, hRdC, hWrC, ?_⟩
        rw [hRsp0C, hSmC]; exact slots_set_m08 hDisj.1 hSlots
      obtain ⟨stI, hI, hRsiI, hR14I, hR10I, hR11I, hR12I, hRbpI, hRspI, hRsp0I,
              hAllocI, hStkI, hDirtyI, hFaultI, hMemI, hRdI, hWrI, hSlotsI⟩ := hInitStep
      -- Step 3: Run 128 × 32 B = 4,096 B inner SWAR loop (`128 * 76 + 2 = 9730` steps)
      -- Keep `N128` opaque so Lean never unfolds `List.range 4096`!
      obtain ⟨N128, hN128⟩ : ∃ N : Nat, N = 128 := ⟨128, rfl⟩
      have hInnerLoop := exec_swar32_loop_ind prog retAddr hInnerCmp hInnerJcc hSwarBody hInnerJmp
        128 (by decide) step_innerCmp_ok N128 0 s1 s2 (blkChunkFoldS1.length + blkChunkFoldS2.length + blkChunkInc.length + 1 + (remChunks * 9776 + 4 + fuel))
        stI rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 (BitVec.ofNat 64 doneChunks) lenBv (BitVec.ofNat 64 nChunks)
        (by omega) (by rw [hRsp0I]; exact hRbpI) (by rw [hRsp0I]; exact hRspI)
        hAllocI hStkI hDirtyI hFaultI hWrI (by rw [hRsp0I, hRdI]; exact hDisj)
        hR11I hR12I hRsiI hR14I (by rw [hRsp0I]; exact hSlotsI) (Or.inr rfl)
        (by rw [hR10I]; omega) (by intro k hk hk8; rw [hR10I, hRdI]; exact hRd k (by omega) hk8)
      obtain ⟨stM, hLoopM, hRsiM, hR14M, hR10M, hR11M, hR12M, hRbpM, hRspM, hRsp0M,
              hAllocM, hStkM, hDirtyM, hFaultM, hMemM, hRdM, hWrM, hSlotsM⟩ := hInnerLoop
      obtain ⟨bs4096, hBs4096Def⟩ : ∃ bs : List UInt8, bs = (List.range (32 * N128)).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i) := ⟨_, rfl⟩
      have hBs4096Eq : ((List.range (32 * N128)).map fun i => stI.mem (stI.r10 + BitVec.ofNat 64 i)) = bs4096 := by
        rw [hBs4096Def, hMemI, hR10I]
      rw [hBs4096Eq] at hRsiM hR14M
      have hBs4096Len : bs4096.length = 4096 := by rw [hBs4096Def, list_range_map_length]; omega
      have hNoOv := swar_chunk4096_no_u32_overflow s1 s2 bs4096 hs1 hs2 (by omega)
      -- Step 4: Chunk `mod65521Fold2` on `s1`, `s2`, and increment `[rbp - 0x18]`
      obtain ⟨stF1, hF1, hRsiF1, hR14F1, hR10F1, hR11F1, hR12F1, hRbpF1, hRspF1, hRsp0F1,
              hAllocF1, hStkF1, hDirtyF1, hFaultF1, hMemF1, hSmF1, hRdF1, hWrF1⟩ :=
        step_chunkFoldS1_ok hRsiM (by omega)
      obtain ⟨stF2, hF2, hR14F2, hRsiF2, hR10F2, hR11F2, hR12F2, hRbpF2, hRspF2, hRsp0F2,
              hAllocF2, hStkF2, hDirtyF2, hFaultF2, hMemF2, hSmF2, hRdF2, hWrF2⟩ :=
        step_chunkFoldS2_ok (hR14F1.trans hR14M) hNoOv.2
      have hFoldS1Eq : mod65521Fold2 (adler32Raw s1 s2 bs4096).1 = (adler32Raw s1 s2 bs4096).1 % ADLER_MOD :=
        mod65521Fold2_eq_mod _ (by omega)
      have hFoldS2Eq : mod65521Fold2 (adler32Raw s1 s2 bs4096).2 = (adler32Raw s1 s2 bs4096).2 % ADLER_MOD :=
        mod65521Fold2_eq_mod _ hNoOv.2
      have hStepInc : ∃ stN, execStraight blkChunkInc stF2 = some stN ∧
          stN.rsi = BitVec.ofNat 64 ((adler32Raw s1 s2 bs4096).1 % ADLER_MOD) ∧
          stN.r14 = BitVec.ofNat 64 ((adler32Raw s1 s2 bs4096).2 % ADLER_MOD) ∧
          stN.r10 = st.r10 + 4096#64 ∧
          stN.r11 = 0x00ff00ff00ff00ff#64 ∧ stN.r12 = 0x0001000100010001#64 ∧
          stN.rbp = st.rsp0 - 48#64 ∧ stN.rsp = st.rsp0 - 96#64 ∧ stN.rsp0 = st.rsp0 ∧
          stN.stackAlloc = 96 ∧ stN.stack = [] ∧ stN.rspDirty = false ∧
          stN.fault = false ∧ stN.mem = st.mem ∧ stN.readable = st.readable ∧ stN.writable = [] ∧
          AdlerStackSlots st.rsp0 stN.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0
            128#64 s10 (BitVec.ofNat 64 (doneChunks + 1)) lenBv (BitVec.ofNat 64 nChunks) := by
        have hRsp0F2' : stF2.rsp0 = st.rsp0 := hRsp0F2.trans (hRsp0F1.trans (hRsp0M.trans hRsp0I))
        have hRbpF2' : stF2.rbp = stF2.rsp0 - 48#64 := by rw [hRbpF2, hRbpF1, hRbpM, hRsp0F2']; exact hRbpI
        have hRspF2' : stF2.rsp = stF2.rsp0 - 96#64 := by rw [hRspF2, hRspF1, hRspM, hRsp0F2']; exact hRspI
        have hDisjF2 : StackDisjointFromReadable stF2.rsp0 stF2.readable := by
          rw [hRsp0F2', hRdF2, hRdF1, hRdM, hRdI]; exact hDisj
        have hA18F2 : (stF2.rsp0 - 48#64) + 0xffffffffffffffe8#64 = stF2.rsp0 - 72#64 := by rw [hRsp0F2']; exact hA18
        have hSlotsF2 : AdlerStackSlots st.rsp0 stF2.stackMem rbx0 r12_0 r13_0 r14_0 r15_0 rbp0
            128#64 s10 (BitVec.ofNat 64 doneChunks) lenBv (BitVec.ofNat 64 nChunks) := by
          rw [hSmF2, hSmF1, ← hRsp0I]; exact hSlotsM
        have hIncBv : BitVec.ofNat 64 doneChunks + 1#64 = BitVec.ofNat 64 (doneChunks + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hAllocF2' : stF2.stackAlloc = 96 := hAllocF2.trans (hAllocF1.trans hAllocM)
        have hFaultF2' : stF2.fault = false := hFaultF2.trans (hFaultF1.trans hFaultM)
        have hWrF2' : stF2.writable = [] := hWrF2.trans (hWrF1.trans hWrM)
        unfold blkChunkInc
        apply execStraight_load_stack96 (off := 72) hRbpF2' hRspF2' hAllocF2' hFaultF2' hWrF2' hDisjF2 ⟨by decide, by decide⟩ hA18F2
        rw [hRsp0F2', hSlotsF2.m18]; dsimp only [setReg64]
        apply execStraight_inc_64 (by decide); intro flInc; dsimp only [getReg64, setReg64]
        apply execStraight_store_stack96 (off := 72) (by exact hRbpF2') (by exact hRspF2') (by exact hAllocF2') (by exact hFaultF2') (by exact hWrF2') (by exact hDisjF2.1) ⟨by decide, by decide⟩ (by exact hA18F2)
        dsimp only [getReg64, execStraight]; rw [hRsp0F2', hIncBv]
        refine ⟨_, rfl, ?_, ?_, ?_, hR11F2.trans (hR11F1.trans hR11M), hR12F2.trans (hR12F1.trans hR12M),
          hRbpF2.trans (hRbpF1.trans (hRbpM.trans hRbpI)), hRspF2.trans (hRspF1.trans (hRspM.trans hRspI)),
          rfl, hAllocF2', hStkF2.trans (hStkF1.trans hStkM),
          hDirtyF2.trans (hDirtyF1.trans hDirtyM), hFaultF2',
          hMemF2.trans (hMemF1.trans (hMemM.trans hMemI)), hRdF2.trans (hRdF1.trans (hRdM.trans hRdI)),
          hWrF2', slots_set_m18 hDisj.1 hSlotsF2⟩
        · rw [hRsiF2, hRsiF1, hFoldS1Eq]
        · rw [hR14F2, hFoldS2Eq]
        · rw [hR10F2, hR10F1, hR10M, hR10I, show 32 * N128 = 4096 by omega]
      obtain ⟨stN, hN, hRsiN, hR14N, hR10N, hR11N, hR12N, hRbpN, hRspN, hRsp0N,
              hAllocN, hStkN, hDirtyN, hFaultN, hMemN, hRdN, hWrN, hSlotsN⟩ := hStepInc
      have hFoldAll : execStraight (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc) stM = some stN := by
        rw [execStraight_append, execStraight_append, hF1]; dsimp only; rw [hF2]; exact hN
      have hModPos : 0 < ADLER_MOD := by decide
      have hNwN : stN.r10.toNat + 4096 * remChunks ≤ 2 ^ 64 := by
        cases hrc : remChunks with
        | zero => simp; exact Nat.le_of_lt stN.r10.isLt
        | succ rc =>
            have hNw' : st.r10.toNat + 4096 * (rc + 1 + 1) ≤ 2 ^ 64 := by rw [← hrc]; exact hNw
            rw [hR10N]
            exact bv64_add_4096_le hNw'
      have hRdNext : ∀ k < 4096 * remChunks, k % 8 = 0 → inAnyRangeSpanB (stN.r10 + BitVec.ofNat 64 k) 8 stN.readable = true := by
        intro k hk hk8
        have hEqA : stN.r10 + BitVec.ofNat 64 k = st.r10 + BitVec.ofNat 64 (4096 + k) := by
          rw [hR10N, BitVec.add_assoc, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl, ← BitVec.ofNat_add]
        rw [hEqA, hRdN]; exact hRd (4096 + k) (by omega) (by omega)
      obtain ⟨stEnd, s08', hRec, hRsiE, hR14E, hLt1E, hLt2E, hR10E, hR11E, hR12E, hRbpE, hRspE, hRsp0E,
              hAllocE, hStkE, hDirtyE, hFaultE, hMemE, hRdE, hWrE, hSlotsE⟩ :=
        ih (doneChunks + 1) nChunks ((adler32Raw s1 s2 bs4096).1 % ADLER_MOD) ((adler32Raw s1 s2 bs4096).2 % ADLER_MOD)
          fuel stN rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 128#64 s10 lenBv
          (by omega) hLim (Nat.mod_lt _ hModPos) (Nat.mod_lt _ hModPos)
          (by rw [hRsp0N]; exact hRbpN) (by rw [hRsp0N]; exact hRspN)
          hAllocN hStkN hDirtyN hFaultN hWrN (by rw [hRsp0N, hRdN]; exact hDisj)
          hR11N hR12N hRsiN hR14N (by rw [hRsp0N]; exact hSlotsN) hNwN hRdNext
      have hExec : execUnifiedLoop ((remChunks + 1) * 9776 + 4 + fuel) prog 174 retAddr st =
          execUnifiedLoop fuel prog 648 retAddr stEnd := by
        rw [show (remChunks + 1) * 9776 + 4 + fuel =
                 blkOuterCmp.length + (1 + (blkInnerInit.length +
                   (N128 * (blkInnerCmp.length + 75) + (blkInnerCmp.length + 1) +
                     ((blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc).length + (1 + (remChunks * 9776 + 4 + fuel)))))) by
              have h1 : blkOuterCmp.length = 3 := rfl
              have h2 : blkInnerInit.length = 2 := rfl
              have h3 : blkInnerCmp.length = 1 := rfl
              have h4 : (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc).length = 39 := rfl
              rw [h1, h2, h3, h4, hN128]; omega,
            execUnifiedLoop_of_straight_block prog retAddr blkOuterCmp 174 185 _ st stC hOuterCmp hC]
        rw [show 1 + (blkInnerInit.length + (N128 * (blkInnerCmp.length + 75) + (blkInnerCmp.length + 1) +
              ((blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc).length + (1 + (remChunks * 9776 + 4 + fuel))))) =
            (blkInnerInit.length + (N128 * (blkInnerCmp.length + 75) + (blkInnerCmp.length + 1) +
              ((blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc).length + (1 + (remChunks * 9776 + 4 + fuel))))) + 1 by omega]
        rw [execUnifiedLoop_jcc_false hOuterJccExact hAeC]
        rw [execUnifiedLoop_of_straight_block prog retAddr blkInnerInit 191 197 _ stC stI hInnerInit hI]
        have hLenEq : (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc).length =
            blkChunkFoldS1.length + blkChunkFoldS2.length + blkChunkInc.length := by rfl
        rw [hLenEq]
        rw [show blkChunkFoldS1.length + blkChunkFoldS2.length + blkChunkInc.length + (1 + (remChunks * 9776 + 4 + fuel)) =
                 blkChunkFoldS1.length + blkChunkFoldS2.length + blkChunkInc.length + 1 + (remChunks * 9776 + 4 + fuel) by omega,
            hLoopM]
        rw [show blkChunkFoldS1.length + blkChunkFoldS2.length + blkChunkInc.length + 1 + (remChunks * 9776 + 4 + fuel) =
                 (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc).length + (1 + (remChunks * 9776 + 4 + fuel)) by
              rw [hLenEq]; omega,
            execUnifiedLoop_of_straight_block prog retAddr (blkChunkFoldS1 ++ blkChunkFoldS2 ++ blkChunkInc) 478 643 _ stM stN hChunkFold hFoldAll]
        rw [show 1 + (remChunks * 9776 + 4 + fuel) = (remChunks * 9776 + 4 + fuel) + 1 by omega,
            execUnifiedLoop_jmp hOuterJmp]
        exact hRec
      have hSliceAppend :
          ((List.range (4096 * (remChunks + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)) =
          bs4096 ++ ((List.range (4096 * remChunks)).map fun i => stN.mem (stN.r10 + BitVec.ofNat 64 i)) := by
        have hTake : (((List.range (4096 * (remChunks + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)).take (32 * N128)) = bs4096 := by
          rw [hBs4096Def]; exact list_range_map_take _ (32 * N128) (4096 * (remChunks + 1)) (by omega)
        have hDrop : (((List.range (4096 * (remChunks + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)).drop (32 * N128)) =
            ((List.range (4096 * remChunks)).map fun i => stN.mem (stN.r10 + BitVec.ofNat 64 i)) := by
          rw [show 4096 * (remChunks + 1) = 32 * N128 + 4096 * remChunks by omega,
              list_range_slice_eq st.mem st.r10 (32 * N128) (4096 * remChunks), hMemN, hR10N,
              show 32 * N128 = 4096 by omega]
        rw [← hTake, ← hDrop, List.take_append_drop]
      have hModAppend :
          adler32Mod ((adler32Raw s1 s2 bs4096).1 % ADLER_MOD) ((adler32Raw s1 s2 bs4096).2 % ADLER_MOD)
            ((List.range (4096 * remChunks)).map fun i => stN.mem (stN.r10 + BitVec.ofNat 64 i)) =
          adler32Mod s1 s2 ((List.range (4096 * (remChunks + 1))).map fun i => st.mem (st.r10 + BitVec.ofNat 64 i)) := by
        rw [adler32Mod_raw_mod_left, hSliceAppend, adler32Mod_eq_raw_mod, adler32Mod_eq_raw_mod, adler32Raw_append]
      refine ⟨stEnd, s08', hExec, ?_, ?_, ?_, ?_, ?_, hR11E, hR12E,
        hRbpE.trans (hRbpN.trans hRbp.symm), hRspE.trans (hRspN.trans hRsp.symm), hRsp0E.trans hRsp0N,
        hAllocE, hStkE, hDirtyE, hFaultE, hMemE.trans hMemN, hRdE.trans hRdN, hWrE, ?_⟩
      · rw [← hModAppend]; exact hRsiE
      · rw [← hModAppend]; exact hR14E
      · rw [← hModAppend]; exact hLt1E
      · rw [← hModAppend]; exact hLt2E
      · rw [hR10E, hR10N, BitVec.add_assoc, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
            ← BitVec.ofNat_add, show 4096 + 4096 * remChunks = 4096 * (remChunks + 1) by omega]
      · rw [hRsp0N] at hSlotsE; exact hSlotsE

/-- Closed-form fuel bound for `adler32ScalarSwarBytes` as a function of byte length `len`. -/
def adlerSwarFuel (len : Nat) : Nat :=
  if 1073741824 < len then 64
  else
    let nChunks := len / 4096
    let rem := len % 4096
    let n32 := rem / 32
    let tailBytes := rem % 32
    blkPrologue.length + (1 + ((blkInitUnpackPure ++ blkInitChunks).length +
      (nChunks * 9776 + 4 +
        (blkTailSetup.length + (n32 * (blkTailCmp.length + 75) + (blkTailCmp.length + 1) +
          (blkScalarSetup.length + (tailBytes * 7 + 2 +
            ((blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack).length +
              (blkEpilogue.length + 1)))))))))

private theorem execUnifiedMemAbi_fuel_mono (code : List UInt8) (wr : List MemRange)
    (f1 f2 : Nat) (init : MemAbiInitState) (stackMem0 : Mem) (post : MemAbiPostState)
    (hle : f1 ≤ f2) (h : execUnifiedMemAbi code wr f1 init stackMem0 = some post) :
    execUnifiedMemAbi code wr f2 init stackMem0 = some post := by
  unfold execUnifiedMemAbi at h ⊢
  cases hDec : decodeProgram code with
  | none => simp only [hDec] at h; cases h
  | some prog =>
      simp only [hDec] at h ⊢
      exact execUnifiedLoop_fuel_mono prog init.retAddr f1 f2 0 _ post hle h

/-- **Universal End-to-End x86-64 Machine-Byte Refinement (`adler32ScalarSwar_universal_machine_byte_refinement`)**:
    For **EVERY** System V AMD64 initial state `init` (arbitrary caller memory `mem0`, arbitrary
    pointer `io = init.rsi`, arbitrary `init_adler = init.rdx`, arbitrary `len = init.rcx`,
    arbitrary 6 callee-saved GPRs, arbitrary stack `stackMem0` with `StackDisjointFromReadable`,
    and `InputBufferReadable` whenever `len ≤ 2^30`):
    executing the verbatim `1,183 B` (`308`-instruction) x86-64 machine-code image via
    `X86_64MemSem.decodeProgram` + `execUnifiedMemAbi` halts cleanly within `adlerSwarFuel init.rcx.toNat` steps with:
    1. `post.rax = NobleAdler32SwarProof.adler32SwarAbi init.rdx bs`
    2. `post.rax = NobleAdler32Avx512ByteProof.adler32AbiSpec init.mem0 init.rsi init.rdx init.rcx`
    3. ALL 6 System V callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) preserved identically
    4. Balanced stack pointer `post.rsp = init.rsp0 + 8#64` and `post.retPc = init.retAddr`
    5. `memFramePreserved init.mem0 post.mem []` (zero caller-heap mutations)! -/
theorem adler32ScalarSwar_universal_machine_byte_refinement
    (init : MemAbiInitState) (stackMem0 : Mem)
    (hDisj : StackDisjointFromReadable init.rsp0 init.readable)
    (hIn : init.rcx.toNat ≤ 1073741824 → InputBufferReadable init.rsi init.rcx init.readable) :
    let bs := (List.range init.rcx.toNat).map fun i => init.mem0 (init.rsi + BitVec.ofNat 64 i)
    ∃ post,
      execUnifiedMemAbi adler32ScalarSwarBytes [] (adlerSwarFuel init.rcx.toNat) init stackMem0 = some post ∧
      post.rax = adler32SwarAbi init.rdx bs ∧
      post.rax = adler32AbiSpec init.mem0 init.rsi init.rdx init.rcx ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      memFramePreserved init.mem0 post.mem [] := by
  dsimp only
  by_cases hOver : 1073741824 < init.rcx.toNat
  · obtain ⟨post, hAbi, hRaxM1, hRaxSpec, hRest⟩ :=
      adler32ScalarSwar_universal_oversized_refusal init stackMem0 hOver hDisj
    have hFuel : adlerSwarFuel init.rcx.toNat = 64 := by unfold adlerSwarFuel; simp [hOver]
    refine ⟨post, by rw [hFuel]; exact hAbi, ?_, hRaxSpec, hRest⟩
    rw [hRaxSpec, ← adler32SwarAbi_eq_adler32AbiSpec]
  · have hLe : init.rcx.toNat ≤ 1073741824 := Nat.le_of_not_lt hOver
    obtain ⟨hNwAll, hRdAll⟩ := hIn hLe
    have hCfg := adler32ScalarSwar_decode_and_cfg_verified
    unfold verifyAdlerSwarCfg at hCfg
    cases hDec : decodeProgram adler32ScalarSwarBytes with
    | none => rw [hDec] at hCfg; cases hCfg
    | some prog =>
        rw [hDec] at hCfg
        simp only [Bool.and_eq_true, beq_iff_eq] at hCfg
        rcases hCfg with ⟨hCfg, hRet⟩; rcases hCfg with ⟨hCfg, hBlkE⟩; rcases hCfg with ⟨hCfg, hBlkFinal⟩
        rcases hCfg with ⟨hCfg, hScalarJmp⟩; rcases hCfg with ⟨hCfg, hBlkSBody⟩; rcases hCfg with ⟨hCfg, hScalarJcc⟩
        rcases hCfg with ⟨hCfg, hBlkSCmp⟩; rcases hCfg with ⟨hCfg, hBlkSSetup⟩; rcases hCfg with ⟨hCfg, hTailJmp⟩
        rcases hCfg with ⟨hCfg, hBlkSwar2⟩; rcases hCfg with ⟨hCfg, hTailJcc⟩; rcases hCfg with ⟨hCfg, hBlkTCmp⟩
        rcases hCfg with ⟨hCfg, hBlkTSetup⟩; rcases hCfg with ⟨hCfg, hOuterJmp⟩; rcases hCfg with ⟨hCfg, hBlkCFold⟩
        rcases hCfg with ⟨hCfg, hInnerJmp⟩; rcases hCfg with ⟨hCfg, hBlkSwar1⟩; rcases hCfg with ⟨hCfg, hInnerJcc⟩
        rcases hCfg with ⟨hCfg, hBlkICmp⟩; rcases hCfg with ⟨hCfg, hBlkIInit⟩; rcases hCfg with ⟨hCfg, hOuterJcc⟩
        rcases hCfg with ⟨hCfg, hBlkOCmp⟩; rcases hCfg with ⟨hCfg, hBlkInit⟩; rcases hCfg with ⟨hCfg, hJa⟩
        rcases hCfg with ⟨_, hBlkP⟩
        -- 1. Prologue (`0..66`) + `ja` not taken (`len ≤ 2^30`)
        obtain ⟨st1, hP, hRsp1, hRbp1, hRsp01, hAlloc1, hStk1, hDirty1, hFault1, hMem1, hRd1, hWr1,
                hRbx1, hR9_1, hR11_1, hR12_1, hCondA, s08_1, s18_1, s28_1, hSlots1⟩ :=
          step_prologue_ok init stackMem0 hDisj
        have hDisj1 : StackDisjointFromReadable st1.rsp0 st1.readable := by rw [hRsp01, hRd1]; exact hDisj
        -- 2. `blkInitUnpackPure ++ blkInitChunks` (`72..174`)
        obtain ⟨st2, hInit2, hRsi2, hR14_2, hR10_2, hR11_2, hR12_2, hRbp2, hRsp2, hRsp02,
                hAlloc2, hStk2, hDirty2, hFault2, hMem2, hRd2, hWr2, hSlots2⟩ :=
          step_initUnpack_ok (st := st1) (io := init.rsi) (initVal := init.rdx) (len := init.rcx)
            (by rw [hRsp01]; exact hRbp1) (by rw [hRsp01]; exact hRsp1)
            hAlloc1 hStk1 hDirty1 hFault1 hWr1 hDisj1 hRbx1 hR9_1 hR11_1 hR12_1
            (by rw [hRsp01]; exact hSlots1)
        let s1_0 := (adler32InitUnpack init.rdx).1
        let s2_0 := (adler32InitUnpack init.rdx).2
        have hs1_0Lt : s1_0 < ADLER_MOD := by
          unfold s1_0 adler32InitUnpack ADLER_MOD; dsimp only
          have : init.rdx.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
          split <;> omega
        have hs2_0Lt : s2_0 < ADLER_MOD := by
          unfold s2_0 adler32InitUnpack ADLER_MOD; dsimp only
          have : (init.rdx.toNat / 65536) % 65536 < 65536 := Nat.mod_lt _ (by decide)
          split <;> omega
        let nChunks := init.rcx.toNat / 4096
        let rem := init.rcx.toNat % 4096
        let n32 := rem / 32
        let tailBytes := rem % 32
        have hLenSplit : 4096 * nChunks + 32 * n32 + tailBytes = init.rcx.toNat := by omega
        -- 3. Outer 4096-byte chunk loop (`174..648`)
        let fuelAfterOuter := blkTailSetup.length + (n32 * (blkTailCmp.length + 75) + (blkTailCmp.length + 1) +
          (blkScalarSetup.length + (tailBytes * 7 + 2 + ((blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack).length +
            (blkEpilogue.length + 1)))))
        have hOuter := exec_outer_chunk_loop_ind prog init.retAddr hBlkOCmp (Or.inr hOuterJcc)
          hBlkIInit hBlkICmp hInnerJcc hBlkSwar1 hInnerJmp hBlkCFold hOuterJmp hOuterJcc
          nChunks 0 nChunks s1_0 s2_0 fuelAfterOuter st2
          init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0 s08_1 (BitVec.ofInt 64 (-1)) init.rcx
          (by omega) (by omega) hs1_0Lt hs2_0Lt
          (by rw [hRbp2, hRsp02, hRsp01]; exact hRbp1) (by rw [hRsp2, hRsp02, hRsp01]; exact hRsp1)
          hAlloc2 hStk2 hDirty2 hFault2 hWr2 (by rw [hRsp02, hRd2]; exact hDisj1)
          hR11_2 hR12_2 hRsi2 hR14_2 (by rw [hRsp02]; exact hSlots2)
          (by rw [hR10_2]; omega)
          (by intro k hk _; rw [hR10_2, hRd2, hRd1]; exact hRdAll k 8 (by omega) (Or.inr rfl))
        obtain ⟨st3, s08_3, hLoop3, hRsi3, hR14_3, hLt1_3, hLt2_3, hR10_3, hR11_3, hR12_3,
                hRbp3, hRsp3, hRsp03, hAlloc3, hStk3, hDirty3, hFault3, hMem3, hRd3, hWr3, hSlots3⟩ := hOuter
        let bsChunks := (List.range (4096 * nChunks)).map fun i => init.mem0 (init.rsi + BitVec.ofNat 64 i)
        have hBsChunksEq : ((List.range (4096 * nChunks)).map fun i => st2.mem (st2.r10 + BitVec.ofNat 64 i)) = bsChunks := by
          simp [bsChunks, hMem2, hMem1, hR10_2]
        rw [hBsChunksEq] at hRsi3 hR14_3 hLt1_3 hLt2_3
        let s1_c := (adler32Mod s1_0 s2_0 bsChunks).1
        let s2_c := (adler32Mod s1_0 s2_0 bsChunks).2
        -- 4. `blkTailSetup` (`648..677`)
        have hRsp03' : st3.rsp0 = init.rsp0 := hRsp03.trans (hRsp02.trans hRsp01)
        have hRbp3' : st3.rbp = st3.rsp0 - 48#64 := by rw [hRbp3, hRbp2, hRsp03']; exact hRbp1
        have hRsp3' : st3.rsp = st3.rsp0 - 96#64 := by rw [hRsp3, hRsp2, hRsp03']; exact hRsp1
        have hDisj3 : StackDisjointFromReadable st3.rsp0 st3.readable := by rw [hRsp03', hRd3, hRd2, hRd1]; exact hDisj
        have hSlots3' : AdlerStackSlots st3.rsp0 st3.stackMem init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
            s08_3 (BitVec.ofInt 64 (-1)) (BitVec.ofNat 64 nChunks) init.rcx (BitVec.ofNat 64 nChunks) := by
          rw [hRsp03']; rw [hRsp02, hRsp01] at hSlots3; exact hSlots3
        have hA20 : (st3.rsp0 - 48#64) + 0xffffffffffffffe0#64 = st3.rsp0 - 80#64 :=
          bv64_sub_add_eq_sub _ _ _ _ (by decide)
        have hA18 : (st3.rsp0 - 48#64) + 0xffffffffffffffe8#64 = st3.rsp0 - 72#64 :=
          bv64_sub_add_eq_sub _ _ _ _ (by decide)
        have hA08 : (st3.rsp0 - 48#64) + 0xfffffffffffffff8#64 = st3.rsp0 - 56#64 :=
          bv64_sub_add_eq_sub _ _ _ _ (by decide)
        have hRemBv : init.rcx &&& 0xfff#64 = BitVec.ofNat 64 rem := by
          apply BitVec.eq_of_toNat_eq; rw [bv64_and_fff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        have hN32Bv : BitVec.ofNat 64 rem >>> 5#64 = BitVec.ofNat 64 n32 := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_shr_const_toNat _ 5 (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n32 < 2 ^ 64)]
        have hStepTSetup : ∃ st4, execStraight blkTailSetup st3 = some st4 ∧
            st4.rsi = BitVec.ofNat 64 s1_c ∧ st4.r14 = BitVec.ofNat 64 s2_c ∧
            st4.r10 = init.rsi + BitVec.ofNat 64 (4096 * nChunks) ∧
            st4.r11 = 0x00ff00ff00ff00ff#64 ∧ st4.r12 = 0x0001000100010001#64 ∧
            st4.rbp = st3.rsp0 - 48#64 ∧ st4.rsp = st3.rsp0 - 96#64 ∧ st4.rsp0 = init.rsp0 ∧
            st4.stackAlloc = 96 ∧ st4.stack = [] ∧ st4.rspDirty = false ∧
            st4.fault = false ∧ st4.mem = init.mem0 ∧ st4.readable = init.readable ∧ st4.writable = [] ∧
            AdlerStackSlots init.rsp0 st4.stackMem init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
              0#64 (BitVec.ofInt 64 (-1)) (BitVec.ofNat 64 rem) (BitVec.ofNat 64 n32) (BitVec.ofNat 64 nChunks) := by
          unfold blkTailSetup
          apply execStraight_load_stack96 (off := 80) hRbp3' hRsp3' hAlloc3 hFault3 hWr3 hDisj3 ⟨by decide, by decide⟩ hA20
          rw [hSlots3'.m20]; dsimp only [setReg64]
          apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]; rw [hRemBv]
          apply execStraight_store_stack96 (off := 72) (by exact hRbp3') (by exact hRsp3') (by exact hAlloc3) (by exact hFault3) (by exact hWr3) (by exact hDisj3.1) ⟨by decide, by decide⟩ (by exact hA18)
          dsimp only [getReg64]
          apply execStraight_shr_64 (by decide) (by decide); intro fl2; dsimp only [getReg64, setReg64]; rw [hN32Bv]
          apply execStraight_store_stack96 (off := 80) (by exact hRbp3') (by exact hRsp3') (by exact hAlloc3) (by exact hFault3) (by exact hWr3) (by exact hDisj3.1) ⟨by decide, by decide⟩ (by exact hA20)
          dsimp only [getReg64]
          apply execStraight_xorSelf_32; intro fl3; dsimp only [setReg64]
          apply execStraight_store_stack96 (off := 56) (by exact hRbp3') (by exact hRsp3') (by exact hAlloc3) (by exact hFault3) (by exact hWr3) (by exact hDisj3.1) ⟨by decide, by decide⟩ (by exact hA08)
          dsimp only [getReg64, execStraight]
          refine ⟨_, rfl, hRsi3, hR14_3, hR10_3.trans (by rw [hR10_2]), hR11_3, hR12_3,
            hRbp3', hRsp3', hRsp03', hAlloc3, hStk3, hDirty3, hFault3,
            hMem3.trans (hMem2.trans hMem1), hRd3.trans (hRd2.trans hRd1), hWr3, ?_⟩
          rw [hRsp03'] at hSlots3' ⊢
          exact slots_set_m08 hDisj.1 (slots_set_m20 hDisj.1 (slots_set_m18 hDisj.1 hSlots3'))
        obtain ⟨st4, hTSetup, hRsi4, hR14_4, hR10_4, hR11_4, hR12_4, hRbp4, hRsp4, hRsp04,
                hAlloc4, hStk4, hDirty4, hFault4, hMem4, hRd4, hWr4, hSlots4⟩ := hStepTSetup
        -- 5. Tail 32-byte SWAR loop (`677..961`, `n32` iterations)
        let fuelAfterTail32 := blkScalarSetup.length + (tailBytes * 7 + 2 +
          ((blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack).length + (blkEpilogue.length + 1)))
        have hTail32 := exec_swar32_loop_ind prog init.retAddr hBlkTCmp hTailJcc hBlkSwar2 hTailJmp
          n32 (by omega) (fun idx st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28 hi hr hrsp ha hf hw hd hs hlim =>
            step_tailCmp_ok n32 (by omega) idx st rbx0 r12_0 r13_0 r14_0 r15_0 rbp0 s10 s18 s20 s28
              hi hr hrsp ha hf hw hd hs (hlim.elim id (fun h => by omega)))
          n32 0 s1_c s2_c fuelAfterTail32 st4
          init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
          (BitVec.ofInt 64 (-1)) (BitVec.ofNat 64 rem) (BitVec.ofNat 64 n32) (BitVec.ofNat 64 nChunks)
          (by omega) (by rw [hRsp04, ← hRsp03']; exact hRbp4) (by rw [hRsp04, ← hRsp03']; exact hRsp4)
          hAlloc4 hStk4 hDirty4 hFault4 hWr4 (by rw [hRsp04, hRd4]; exact hDisj)
          hR11_4 hR12_4 hRsi4 hR14_4 (by rw [hRsp04]; exact hSlots4) (Or.inl rfl)
          (by cases hN32 : n32 with
              | zero => simp; exact Nat.le_of_lt st4.r10.isLt
              | succ n32' => rw [hR10_4, bv64_add_small_toNat (by omega)]; omega)
          (by
            intro k hk _
            rw [hR10_4, hRd4, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hRdAll (4096 * nChunks + k) 8 (by omega) (Or.inr rfl))
        obtain ⟨st5, hLoop5, hRsi5, hR14_5, hR10_5, _, _, hRbp5, hRsp5, hRsp05,
                hAlloc5, hStk5, hDirty5, hFault5, hMem5, hRd5, hWr5, hSlots5⟩ := hTail32
        let bsTail32 := (List.range (32 * n32)).map fun i => init.mem0 (init.rsi + BitVec.ofNat 64 (4096 * nChunks + i))
        have hBsTail32Eq : ((List.range (32 * n32)).map fun i => st4.mem (st4.r10 + BitVec.ofNat 64 i)) = bsTail32 := by
          apply List.map_congr_left; intro i _
          rw [hMem4, hR10_4, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hBsTail32Eq] at hRsi5 hR14_5
        let s1_t32 := (adler32Raw s1_c s2_c bsTail32).1
        let s2_t32 := (adler32Raw s1_c s2_c bsTail32).2
        -- 6. `blkScalarSetup` (`961..972`) + Scalar byte tail loop (`972..993`)
        have hRsp05' : st5.rsp0 = init.rsp0 := hRsp05.trans hRsp04
        have hRbp5' : st5.rbp = st5.rsp0 - 48#64 := by rw [hRbp5, hRsp05', ← hRsp03']; exact hRbp4
        have hDisj5 : StackDisjointFromReadable st5.rsp0 st5.readable := by rw [hRsp05', hRd5, hRd4]; exact hDisj
        have hSlots5' : AdlerStackSlots st5.rsp0 st5.stackMem init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
            (BitVec.ofNat 64 n32) (BitVec.ofInt 64 (-1)) (BitVec.ofNat 64 rem) (BitVec.ofNat 64 n32) (BitVec.ofNat 64 nChunks) := by
          rw [hRsp05']; rw [hRsp04] at hSlots5; exact hSlots5
        have hTailBv : BitVec.ofNat 64 rem &&& 0x1f#64 = BitVec.ofNat 64 tailBytes := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_and_1f, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : tailBytes < 2 ^ 64)]
        have hStepSSetup : ∃ st6, execStraight blkScalarSetup st5 = some st6 ∧
            st6.r9 = 0#64 ∧ st6.r11 = BitVec.ofNat 64 tailBytes ∧
            st6.rsi = BitVec.ofNat 64 s1_t32 ∧ st6.r14 = BitVec.ofNat 64 s2_t32 ∧
            st6.r10 = init.rsi + BitVec.ofNat 64 (4096 * nChunks + 32 * n32) ∧
            st6.rbp = st5.rsp0 - 48#64 ∧ st6.rsp = st5.rsp0 - 96#64 ∧ st6.rsp0 = init.rsp0 ∧
            st6.stackAlloc = 96 ∧ st6.stack = [] ∧ st6.rspDirty = false ∧
            st6.fault = false ∧ st6.mem = init.mem0 ∧ st6.stackMem = st5.stackMem ∧
            st6.readable = init.readable ∧ st6.writable = [] := by
          have hRsp5' : st5.rsp = st5.rsp0 - 96#64 := by rw [hRsp5, hRsp05', ← hRsp03']; exact hRsp4
          have hA18_5 : (st5.rsp0 - 48#64) + 0xffffffffffffffe8#64 = st5.rsp0 - 72#64 := by rw [hRsp05', ← hRsp03']; exact hA18
          unfold blkScalarSetup
          apply execStraight_load_stack96 (off := 72) hRbp5' hRsp5' hAlloc5 hFault5 hWr5 hDisj5 ⟨by decide, by decide⟩ hA18_5
          rw [hSlots5'.m18]; dsimp only [setReg64]
          apply execStraight_andImm_64; intro fl1; dsimp only [getReg64, setReg64]; rw [hTailBv]
          apply execStraight_xorSelf_32; intro fl2; dsimp only [setReg64, execStraight]
          refine ⟨_, rfl, rfl, rfl, hRsi5, hR14_5, ?_, hRbp5', by rw [hRsp5, hRsp05', ← hRsp03']; exact hRsp4,
            hRsp05', hAlloc5, hStk5, hDirty5, hFault5, hMem5.trans hMem4, rfl, hRd5.trans hRd4, hWr5⟩
          rw [hR10_5, hR10_4, BitVec.add_assoc, ← BitVec.ofNat_add]
        obtain ⟨st6, hSSetup, hR9_6, hR11_6, hRsi6, hR14_6, hR10_6, hRbp6, hRsp6, hRsp06,
                hAlloc6, hStk6, hDirty6, hFault6, hMem6, hSm6, hRd6, hWr6⟩ := hStepSSetup
        let fuelAfterScalar := (blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack).length + (blkEpilogue.length + 1)
        have hScalarLoop := exec_scalar_tail_loop_ind prog init.retAddr hBlkSCmp hScalarJcc hBlkSBody hScalarJmp
          tailBytes 0 tailBytes s1_t32 s2_t32 fuelAfterScalar st6
          (by omega) (by omega) hR9_6 hR11_6 hRsi6 hR14_6 hAlloc6 hFault6
          (by cases hTb : tailBytes with
              | zero => simp; exact Nat.le_of_lt st6.r10.isLt
              | succ tb' => rw [hR10_6, bv64_add_small_toNat (by omega)]; omega)
          (by
            intro k hk
            rw [hR10_6, hRd6, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hRdAll (4096 * nChunks + 32 * n32 + k) 1 (by omega) (Or.inl rfl))
        obtain ⟨st7, hLoop7, hRsi7, hR14_7, hRbp7, hRsp7, hRsp07, hAlloc7, hStk7, hDirty7,
                hFault7, hMem7, hSm7, hRd7, hWr7⟩ := hScalarLoop
        let bsTailBytes := (List.range tailBytes).map fun i => init.mem0 (init.rsi + BitVec.ofNat 64 (4096 * nChunks + 32 * n32 + i))
        have hBsTailBytesEq : ((List.range tailBytes).map fun i => st6.mem (st6.r10 + BitVec.ofNat 64 (0 + i))) = bsTailBytes := by
          apply List.map_congr_left; intro i _
          rw [hMem6, hR10_6, Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hBsTailBytesEq] at hRsi7 hR14_7
        let bsRem := (List.range rem).map fun i => init.mem0 (init.rsi + BitVec.ofNat 64 (4096 * nChunks + i))
        have hRemAppend : bsTail32 ++ bsTailBytes = bsRem := by
          apply List.ext_getElem
          · simp [bsTail32, bsTailBytes, bsRem]; omega
          · intro i h1 h2
            by_cases hi : i < 32 * n32
            · simp [List.getElem_append_left (by simp [bsTail32]; exact hi : i < bsTail32.length), bsTail32, bsRem]
            · rw [List.getElem_append_right (by simp [bsTail32]; omega)]
              simp [bsTail32, bsTailBytes, bsRem, show 4096 * nChunks + 32 * n32 + (i - 32 * n32) = 4096 * nChunks + i by omega]
        have hRawRem : adler32Raw s1_t32 s2_t32 bsTailBytes = adler32Raw s1_c s2_c bsRem := by
          rw [← hRemAppend, adler32Raw_append]
        rw [hRawRem] at hRsi7 hR14_7
        have hNoOvRem := swar_chunk4096_no_u32_overflow s1_c s2_c bsRem hLt1_3 hLt2_3 (by simp [bsRem]; omega)
        -- 7. Final fold (`blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack`, `993..1164`)
        obtain ⟨stF1, hF1, hRsiF1, hR14F1, hRbpF1, hRspF1, hRsp0F1, hAllocF1, hStkF1, hDirtyF1,
                hFaultF1, hMemF1, hSmF1, hRdF1, hWrF1⟩ :=
          step_finalFoldS1_ok hRsi7 (by omega)
        obtain ⟨stF2, hF2, hR14F2, hRsiF2, hRbpF2, hRspF2, hRsp0F2, hAllocF2, hStkF2, hDirtyF2,
                hFaultF2, hMemF2, hSmF2, hRdF2, hWrF2⟩ :=
          step_finalFoldS2_ok (hR14F1.trans hR14_7) hNoOvRem.2
        have hF1Mod : mod65521Fold2 (adler32Raw s1_c s2_c bsRem).1 = (adler32Raw s1_c s2_c bsRem).1 % ADLER_MOD :=
          mod65521Fold2_eq_mod _ (by omega)
        have hF2Mod : mod65521Fold2 (adler32Raw s1_c s2_c bsRem).2 = (adler32Raw s1_c s2_c bsRem).2 % ADLER_MOD :=
          mod65521Fold2_eq_mod _ hNoOvRem.2
        let r1 := (adler32Raw s1_c s2_c bsRem).1 % ADLER_MOD
        let r2 := (adler32Raw s1_c s2_c bsRem).2 % ADLER_MOD
        have hModPos : 0 < ADLER_MOD := by decide
        have hPackBv : (BitVec.ofNat 64 r2 <<< 16#64) ||| BitVec.ofNat 64 r1 = BitVec.ofNat 64 (r2 * 65536 + r1) :=
          bv64_pack_s1_s2 r1 r2 (Nat.lt_trans (Nat.mod_lt _ hModPos) (by decide))
                                (Nat.lt_trans (Nat.mod_lt _ hModPos) (by decide))
        have hRsp0F2' : stF2.rsp0 = init.rsp0 := hRsp0F2.trans (hRsp0F1.trans (hRsp07.trans hRsp06))
        have hRbpF2' : stF2.rbp = stF2.rsp0 - 48#64 := by rw [hRbpF2, hRbpF1, hRbp7, hRsp0F2', ← hRsp05']; exact hRbp6
        have hRspF2' : stF2.rsp = stF2.rsp0 - 96#64 := by rw [hRspF2, hRspF1, hRsp7, hRsp0F2', ← hRsp05']; exact hRsp6
        have hA10 : (stF2.rsp0 - 48#64) + 0xfffffffffffffff0#64 = stF2.rsp0 - 64#64 :=
          bv64_sub_add_eq_sub _ _ _ _ (by decide)
        have hSlotsF2 : AdlerStackSlots stF2.rsp0 stF2.stackMem init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
            (BitVec.ofNat 64 n32) (BitVec.ofInt 64 (-1)) (BitVec.ofNat 64 rem) (BitVec.ofNat 64 n32) (BitVec.ofNat 64 nChunks) := by
          rw [hRsp0F2', hSmF2, hSmF1, hSm7, hSm6, ← hRsp05']; exact hSlots5'
        have hStepPack : ∃ st8, execStraight blkFinalPack stF2 = some st8 ∧
            st8.rsp = init.rsp0 - 96#64 ∧ st8.rbp = init.rsp0 - 48#64 ∧ st8.rsp0 = init.rsp0 ∧
            st8.stackAlloc = 96 ∧ st8.stack = [] ∧ st8.rspDirty = false ∧
            st8.fault = false ∧ st8.mem = init.mem0 ∧ st8.readable = init.readable ∧ st8.writable = [] ∧
            AdlerStackSlots init.rsp0 st8.stackMem init.rbx0 init.r12_0 init.r13_0 init.r14_0 init.r15_0 init.rbp0
              (BitVec.ofNat 64 n32) (BitVec.ofNat 64 (r2 * 65536 + r1)) (BitVec.ofNat 64 rem) (BitVec.ofNat 64 n32) (BitVec.ofNat 64 nChunks) := by
          have hAllocF2' : stF2.stackAlloc = 96 := hAllocF2.trans (hAllocF1.trans hAlloc7)
          have hFaultF2' : stF2.fault = false := hFaultF2.trans (hFaultF1.trans hFault7)
          have hWrF2' : stF2.writable = [] := hWrF2.trans (hWrF1.trans (hWr7.trans hWr6))
          have hRspGeF2 : 96 ≤ stF2.rsp0.toNat := by rw [hRsp0F2']; exact hDisj.1
          unfold blkFinalPack
          apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
          apply execStraight_shl_64 (by decide) (by decide); intro fl1; dsimp only [getReg64, setReg64]
          apply execStraight_movRR_64; dsimp only [getReg64, setReg64]
          apply execStraight_or_64; intro fl2; dsimp only [getReg64, setReg64]
          rw [hR14F2, hRsiF2, hRsiF1, hF1Mod, hF2Mod, hPackBv]
          apply execStraight_store_stack96 (off := 64) (by exact hRbpF2') (by exact hRspF2') (by exact hAllocF2') (by exact hFaultF2') (by exact hWrF2') (by exact hRspGeF2) ⟨by decide, by decide⟩ (by exact hA10)
          dsimp only [getReg64, execStraight]
          refine ⟨_, rfl, by rw [← hRsp0F2']; exact hRspF2', by rw [← hRsp0F2']; exact hRbpF2', hRsp0F2',
            hAllocF2', hStkF2.trans (hStkF1.trans (hStk7.trans hStk6)),
            hDirtyF2.trans (hDirtyF1.trans (hDirty7.trans hDirty6)), hFaultF2',
            hMemF2.trans (hMemF1.trans (hMem7.trans hMem6)),
            hRdF2.trans (hRdF1.trans (hRd7.trans hRd6)), hWrF2', ?_⟩
          rw [hRsp0F2'] at hSlotsF2 ⊢
          exact slots_set_m10 hDisj.1 hSlotsF2
        obtain ⟨st8, hPack, hRsp8, hRbp8, hRsp08, hAlloc8, hStk8, hDirty8, hFault8, hMem8, hRd8, hWr8, hSlots8⟩ := hStepPack
        have hFinalAll : execStraight (blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack) st7 = some st8 := by
          rw [execStraight_append, execStraight_append, hF1]; dsimp only; rw [hF2]; exact hPack
        -- 8. Epilogue (`1164..1182`) + `ret` (`1182`)
        obtain ⟨st9, hEpi, hRax9, hRbx9, hRbp9, hR12_9, hR13_9, hR14_9, hR15_9,
                hRsp9, hAlloc9, hStk9, hDirty9, hFault9, hMem9⟩ :=
          step_epilogue_ok (by rw [hRsp08]; exact hRsp8) (by rw [hRsp08]; exact hRbp8)
            hAlloc8 hStk8 hDirty8 hFault8 hWr8 (by rw [hRsp08, hRd8]; exact hDisj) (by rw [hRsp08]; exact hSlots8)
        -- 9. Compose the entire execution trace from `pc = 0` to `ret`
        let totalFuel := blkPrologue.length + (1 + ((blkInitUnpackPure ++ blkInitChunks).length +
          (nChunks * 9776 + 4 + fuelAfterOuter)))
        have hFullLoop : execUnifiedLoop totalFuel prog 0 init.retAddr (initMemStateFromAbiWithStack [] stackMem0 init) =
            some { rax := st9.rax, rbx := st9.rbx, rbp := st9.rbp,
                   r12 := st9.r12, r13 := st9.r13, r14 := st9.r14, r15 := st9.r15,
                   rsp := st9.rsp + 8#64, retPc := init.retAddr, flags := st9.flags, mem := st9.mem } := by
          dsimp only [totalFuel]
          rw [execUnifiedLoop_of_straight_block prog init.retAddr blkPrologue 0 66 _ _ st1 hBlkP hP]
          rw [show 1 + ((blkInitUnpackPure ++ blkInitChunks).length + (nChunks * 9776 + 4 + fuelAfterOuter)) =
                   ((blkInitUnpackPure ++ blkInitChunks).length + (nChunks * 9776 + 4 + fuelAfterOuter)) + 1 by omega]
          rw [execUnifiedLoop_jcc_false hJa (by rw [hCondA, decide_eq_false hOver])]
          rw [execUnifiedLoop_of_straight_block prog init.retAddr (blkInitUnpackPure ++ blkInitChunks) 72 174 _ st1 st2 hBlkInit hInit2]
          rw [hLoop3]
          dsimp only [fuelAfterOuter]
          rw [execUnifiedLoop_of_straight_block prog init.retAddr blkTailSetup 648 677 _ st3 st4 hBlkTSetup hTSetup]
          rw [hLoop5]
          dsimp only [fuelAfterTail32]
          rw [execUnifiedLoop_of_straight_block prog init.retAddr blkScalarSetup 961 972 _ st5 st6 hBlkSSetup hSSetup]
          rw [hLoop7]
          dsimp only [fuelAfterScalar]
          rw [execUnifiedLoop_of_straight_block prog init.retAddr (blkFinalFoldS1 ++ blkFinalFoldS2 ++ blkFinalPack) 993 1164 _ st7 st8 hBlkFinal hFinalAll]
          rw [execUnifiedLoop_of_straight_block prog init.retAddr blkEpilogue 1164 1182 1 st8 st9 hBlkE hEpi]
          exact execUnifiedLoop_ret hRet hDirty9 hStk9 hAlloc9 hFault9
        have hAbi : execUnifiedMemAbi adler32ScalarSwarBytes [] totalFuel init stackMem0 =
            some { rax := st9.rax, rbx := st9.rbx, rbp := st9.rbp,
                   r12 := st9.r12, r13 := st9.r13, r14 := st9.r14, r15 := st9.r15,
                   rsp := st9.rsp + 8#64, retPc := init.retAddr, flags := st9.flags, mem := st9.mem } := by
          unfold execUnifiedMemAbi; rw [hDec]; exact hFullLoop
        -- 10. Connect `(r1, r2)` to `adler32Mod s1_0 s2_0 bs` and `adler32AbiSpec`!
        let bs := (List.range init.rcx.toNat).map fun i => init.mem0 (init.rsi + BitVec.ofNat 64 i)
        have hBsSplit : bsChunks ++ bsRem = bs := by
          apply List.ext_getElem
          · simp [bsChunks, bsRem, bs]; omega
          · intro i h1 h2
            by_cases hi : i < 4096 * nChunks
            · simp [List.getElem_append_left (by simp [bsChunks]; exact hi : i < bsChunks.length), bsChunks, bs]
            · rw [List.getElem_append_right (by simp [bsChunks]; omega)]
              simp [bsChunks, bsRem, bs, show 4096 * nChunks + (i - 4096 * nChunks) = i by omega]
        have hModFull : (r1, r2) = adler32Mod s1_0 s2_0 bs := by
          have h1 : (r1, r2) = adler32Mod s1_c s2_c bsRem := by
            unfold r1 r2; rw [adler32Mod_eq_raw_mod]
          rw [h1, ← hBsSplit]
          have hc1 : s1_c = (adler32Raw s1_0 s2_0 bsChunks).1 % ADLER_MOD := by
            unfold s1_c; rw [adler32Mod_eq_raw_mod]
          have hc2 : s2_c = (adler32Raw s1_0 s2_0 bsChunks).2 % ADLER_MOD := by
            unfold s2_c; rw [adler32Mod_eq_raw_mod]
          rw [hc1, hc2, adler32Mod_raw_mod_left, adler32Mod_eq_raw_mod, adler32Mod_eq_raw_mod, adler32Raw_append]
        have hRaxSpec : st9.rax = adler32AbiSpec init.mem0 init.rsi init.rdx init.rcx := by
          rw [hRax9]
          unfold adler32AbiSpec adler32Spec
          simp only [hOver, ↓reduceIte]
          change BitVec.ofNat 64 (r2 * 65536 + r1) =
            BitVec.ofNat 64 ((adler32Mod s1_0 s2_0 bs).2 * 65536 + (adler32Mod s1_0 s2_0 bs).1)
          rw [← hModFull]
        have hFuelEq : adlerSwarFuel init.rcx.toNat = totalFuel := by
          unfold adlerSwarFuel; simp only [hOver, ↓reduceIte]; rfl
        refine ⟨_, by rw [hFuelEq]; exact hAbi, ?_, hRaxSpec, hRbx9, hRbp9, hR12_9, hR13_9, hR14_9, hR15_9,
          by rw [hRsp9, hRsp08], rfl, execUnifiedMemAbi_frame_preserved _ _ _ _ _ _ hAbi⟩
        rw [hRaxSpec, ← adler32SwarAbi_eq_adler32AbiSpec]

/-! ============================================================================
    SECTION 7: Concrete RFC 1950 Machine-Byte KATs & Fail-Closed Negative Controls
    ============================================================================ -/

private def swarWitnessIo : BitVec 64 := 0x200000#64
private def swarWitnessRsp0 : BitVec 64 := 0x800000#64

private def mkSwarWitnessMem (data : List UInt8) : Mem := fun a =>
  let n := a.toNat
  if 0x200000 ≤ n ∧ n < 0x200000 + data.length then data.getD (n - 0x200000) 0 else 0

private def mkSwarInit (data : List UInt8) (initVal len readableLen : Nat) : MemAbiInitState where
  rdi      := 0xdead0000#64
  rsi      := swarWitnessIo
  rdx      := BitVec.ofNat 64 initVal
  rcx      := BitVec.ofNat 64 len
  rax0     := 0xa0#64
  r8_0     := 0xa8#64
  r9_0     := 0xa9#64
  r10_0    := 0xaa#64
  r11_0    := 0xab#64
  rbx0     := 0x1111222233334444#64
  rbp0     := 0x2222333344445555#64
  r12_0    := 0x3333444455556666#64
  r13_0    := 0x4444555566667777#64
  r14_0    := 0x5555666677778888#64
  r15_0    := 0x6666777788889999#64
  rsp0     := swarWitnessRsp0
  retAddr  := 0x900000#64
  zf0      := none
  sf0      := none
  of0      := none
  cf0      := none
  mem0     := mkSwarWitnessMem data
  readable := [(swarWitnessIo, BitVec.ofNat 64 readableLen)]

def runScalarSwarKernel (code : List UInt8) (data : List UInt8) (initVal len readableLen : Nat) :
    Option (BitVec 64) :=
  (execUnifiedMemAbi code [] 20000 (mkSwarInit data initVal len readableLen) (fun _ => 0)).map (·.rax)

private def swarWikiBytes : List UInt8 := [87, 105, 107, 105, 112, 101, 100, 105, 97]
private def swarRamp32 : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (i + 1)
private def swarRamp64 : List UInt8 := (List.range 64).map fun i => UInt8.ofNat (i + 1)
private def swarRamp99 : List UInt8 := (List.range 99).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)

private theorem runScalarSwarKernel_eq_spec_of_universal (data : List UInt8) (initVal : Nat)
    (hLen : data.length ≤ 1024) (hFuel : adlerSwarFuel data.length ≤ 20000) :
    runScalarSwarKernel adler32ScalarSwarBytes data initVal data.length data.length =
      some (adler32Spec (BitVec.ofNat 64 initVal) data) := by
  have hDisj : StackDisjointFromReadable (mkSwarInit data initVal data.length data.length).rsp0
      (mkSwarInit data initVal data.length data.length).readable := by
    refine ⟨by change 96 ≤ (0x800000#64 : BitVec 64).toNat; decide, fun off hoff => ?_⟩
    unfold mkSwarInit swarWitnessRsp0 inRangeSpanB BitVec.ule at hoff
    unfold mkSwarInit swarWitnessRsp0 swarWitnessIo inAnyRangeSpanB inRangeSpanB BitVec.ule
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hoff
    have hOffGe : 0x800000 - 96 ≤ off.toNat ∧ off.toNat ≤ 0x800000 - 8 := by
      have h1 := hoff.2
      rw [BitVec.toNat_sub] at h1
      change (2 ^ 64 - (0x800000 - 96) + off.toNat) % 2 ^ 64 ≤ 88 at h1
      have hlt := off.isLt
      by_cases hge : 0x800000 - 96 ≤ off.toNat
      · have hmod : (2 ^ 64 - (0x800000 - 96) + off.toNat) % 2 ^ 64 = off.toNat - (0x800000 - 96) := by
          have : 2 ^ 64 - (0x800000 - 96) + off.toNat = 2 ^ 64 + (off.toNat - (0x800000 - 96)) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1; omega
      · have hmod : (2 ^ 64 - (0x800000 - 96) + off.toNat) % 2 ^ 64 = 2 ^ 64 - (0x800000 - 96) + off.toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h1; omega
    have hSub2 : (off - 0x200000#64).toNat = off.toNat - 0x200000 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x200000 ≤ off.toNat; omega)]; rfl
    have hLenToNat : (BitVec.ofNat 64 data.length).toNat = data.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [List.any, Bool.or_false]
    rw [hLenToNat]
    by_cases h8 : 8 ≤ data.length
    · have hSubLen : (BitVec.ofNat 64 data.length - 8#64).toNat = data.length - 8 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hLenToNat]; exact h8), hLenToNat]; rfl
      rw [hSub2, hSubLen]
      simp [show ¬(off.toNat - 0x200000 ≤ data.length - 8) by omega]
    · simp [h8]
  have hIn : (mkSwarInit data initVal data.length data.length).rcx.toNat ≤ 1073741824 →
      InputBufferReadable (mkSwarInit data initVal data.length data.length).rsi
        (mkSwarInit data initVal data.length data.length).rcx
        (mkSwarInit data initVal data.length data.length).readable := by
    intro _
    have hLenToNat : (BitVec.ofNat 64 data.length).toNat = data.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by unfold mkSwarInit swarWitnessIo; rw [hLenToNat]; change 0x200000 + data.length ≤ 2 ^ 64; omega, ?_⟩
    intro k w hkw _
    unfold mkSwarInit swarWitnessIo at hkw ⊢
    rw [hLenToNat] at hkw
    unfold inAnyRangeSpanB inRangeSpanB BitVec.ule
    dsimp only [List.any, Bool.or_false]
    have hWToNat : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hAdd : (0x200000#64 + BitVec.ofNat 64 k - 0x200000#64).toNat = k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hSubLen : (BitVec.ofNat 64 data.length - BitVec.ofNat 64 w).toNat = data.length - w := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hLenToNat, hWToNat]; omega), hLenToNat, hWToNat]
    rw [hWToNat, hLenToNat, hAdd, hSubLen]
    simp [show w ≤ data.length by omega, show k ≤ data.length - w by omega]
  obtain ⟨post, hAbi, _, hRaxSpec, _⟩ :=
    adler32ScalarSwar_universal_machine_byte_refinement (mkSwarInit data initVal data.length data.length) (fun _ => 0) hDisj hIn
  have hLenToNat : (mkSwarInit data initVal data.length data.length).rcx.toNat = data.length := by
    unfold mkSwarInit; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAbi20k := execUnifiedMemAbi_fuel_mono adler32ScalarSwarBytes []
    (adlerSwarFuel (mkSwarInit data initVal data.length data.length).rcx.toNat) 20000
    (mkSwarInit data initVal data.length data.length) (fun _ => 0) post (by rw [hLenToNat]; exact hFuel) hAbi
  unfold runScalarSwarKernel
  rw [hAbi20k]; dsimp only [Option.map]; congr 1
  rw [hRaxSpec]
  unfold adler32AbiSpec mkSwarInit swarWitnessIo
  have hNotOver : ¬(1073741824 < (BitVec.ofNat 64 data.length).toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [hNotOver, ↓reduceIte]
  have hBs : ((List.range (BitVec.ofNat 64 data.length).toNat).map
      fun i => mkSwarWitnessMem data (0x200000#64 + BitVec.ofNat 64 i)) = data := by
    have hL : (BitVec.ofNat 64 data.length).toNat = data.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hL]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      unfold mkSwarWitnessMem
      have hAi : (0x200000#64 + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
        have hiBv : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
        have h2m : (0x200000#64 : BitVec 64).toNat = 0x200000 := rfl
        rw [BitVec.toNat_add, hiBv, h2m, Nat.mod_eq_of_lt (by omega)]
      rw [hAi]
      simp [show 0x200000 ≤ 0x200000 + i ∧ 0x200000 + i < 0x200000 + data.length by omega, List.getD, h2]
  rw [hBs]

/-- **Constructive End-to-End Machine-Byte RFC 1950 KAT Witnesses on `adler32ScalarSwarBytes` (`1,183 B`)**:
    - `""` → `0x00000001`
    - `"Wikipedia"` → `0x11e60398`
    - Streaming `"Wiki" ++ "pedia"` → `0x11e60398`
    - `64 B` SWAR loop ramp (`2 × 32 B`) → exact `adler32Spec`
    - `99 B` (`3 × 32 B + 3 B` scalar tail) with non-canonical `init = 0xFFFFFFFF` → exact `adler32Spec`
    - Oversized `len = 2^30 + 1` → `-1` with `0` readable bytes! -/
theorem adler32ScalarSwar_rfc1950_machine_kats :
    runScalarSwarKernel adler32ScalarSwarBytes [] 1 0 0 = some 0x00000001#64 ∧
    runScalarSwarKernel adler32ScalarSwarBytes swarWikiBytes 1 9 9 = some 0x11e60398#64 ∧
    runScalarSwarKernel adler32ScalarSwarBytes [87, 105, 107, 105] 1 4 4 = some 0x03da0195#64 ∧
    runScalarSwarKernel adler32ScalarSwarBytes [112, 101, 100, 105, 97] 0x03da0195 5 5 = some 0x11e60398#64 ∧
    runScalarSwarKernel adler32ScalarSwarBytes swarRamp64 1 64 64 = some (adler32Spec 1#64 swarRamp64) ∧
    runScalarSwarKernel adler32ScalarSwarBytes swarRamp99 0xFFFFFFFF 99 99 = some (adler32Spec 0xFFFFFFFF#64 swarRamp99) ∧
    runScalarSwarKernel adler32ScalarSwarBytes [] 1 1073741825 0 = some (BitVec.ofInt 64 (-1)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          runScalarSwarKernel_eq_spec_of_universal swarRamp64 1 (by decide) (by decide),
          runScalarSwarKernel_eq_spec_of_universal swarRamp99 0xFFFFFFFF (by decide) (by decide),
          by decide +kernel⟩

/-- **Negative Control 1 (`neg_tamper_swar_mult_breaks_refinement`)**:
    Flipping 1 byte (`0x02 → 0x03` at offset `0x368`) of the `0x0008000600040002` SWAR even-lane
    weight immediate in the tail 32-byte SWAR loop breaks RFC 1950 refinement on a 32-byte input! -/
def tamperedSwarMultBytes : List UInt8 := adler32ScalarSwarBytes.set 0x368 0x03

theorem neg_tamper_swar_mult_breaks_refinement :
    verifyAdlerSwarCfg tamperedSwarMultBytes = false ∧
    runScalarSwarKernel tamperedSwarMultBytes swarRamp32 1 32 32 ≠ some (adler32Spec 1#64 swarRamp32) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative Control 2 (`neg_tamper_refusal_imm_breaks_spec`)**:
    Flipping 1 byte (`0xFF → 0xFE` at offset `0x32`) of the `-1` refusal immediate breaks
    oversized-length refusal (`returns -2 ≠ -1`). -/
def tamperedSwarRefusalBytes : List UInt8 := adler32ScalarSwarBytes.set 0x32 0xFE

theorem neg_tamper_refusal_imm_breaks_spec :
    runScalarSwarKernel tamperedSwarRefusalBytes [] 1 1073741825 0 = some (BitVec.ofInt 64 (-2)) ∧
    BitVec.ofInt 64 (-2) ≠ BitVec.ofInt 64 (-1) := by
  refine ⟨by decide +kernel, by decide⟩

/-- **Negative Control 3 (`neg_tamper_opcode_fails_decode`)**:
    Flipping 1 byte at offset `0` (`0x53 → 0x06`, invalid x86-64 opcode) causes fail-closed
    rejection in `X86_64MemSem.decodeProgram` (`= none`). -/
theorem neg_tamper_opcode_fails_decode :
    decodeProgram (adler32ScalarSwarBytes.set 0 0x06) = none ∧
    verifyAdlerSwarCfg (adler32ScalarSwarBytes.set 0 0x06) = false := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative Control 4 (`neg_oob_read_refused`)**:
    Providing 1 byte less in `readable` causes strict fail-closed `none` on both the scalar tail
    (`"Wikipedia"`, `9 B` with `8 B` readable) and the 32-byte SWAR loop (`32 B` with `31 B` readable). -/
theorem neg_oob_read_refused :
    runScalarSwarKernel adler32ScalarSwarBytes swarWikiBytes 1 9 8 = none ∧
    runScalarSwarKernel adler32ScalarSwarBytes swarRamp32 1 32 31 = none := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end NobleAdler32ScalarSwarByteProof

#print axioms NobleAdler32ScalarSwarByteProof.execUnifiedMemAbi_frame_preserved
#print axioms NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_decode_and_cfg_verified
#print axioms NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_universal_oversized_refusal
#print axioms NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_universal_machine_byte_refinement
#print axioms NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_rfc1950_machine_kats
#print axioms NobleAdler32ScalarSwarByteProof.neg_tamper_swar_mult_breaks_refinement
#print axioms NobleAdler32ScalarSwarByteProof.neg_tamper_refusal_imm_breaks_spec
#print axioms NobleAdler32ScalarSwarByteProof.neg_tamper_opcode_fails_decode
#print axioms NobleAdler32ScalarSwarByteProof.neg_oob_read_refused
