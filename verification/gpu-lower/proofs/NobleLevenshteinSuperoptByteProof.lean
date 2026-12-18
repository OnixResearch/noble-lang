/-
  NobleLevenshteinSuperoptByteProof.lean
  ======================================
  Track 3 — Formally Verified Superoptimized Myers Bit-Parallel Levenshtein Kernel
  (`noble_levenshtein`) in Pure Lean 4.35.

  Certifies the exact 1,951-byte (541-instruction) position-independent x86-64 + BMI1
  (+ AVX2 zero-init only, zero vector arithmetic) machine code emitted by
  `crates/noble-lower/src/levenshtein_superopt.rs` against the mathematical unit-cost
  Levenshtein edit-distance specification (`NobleByteLev.D` / `NobleByteLev.Optimal`,
  cross-checked with `NobleByteLev.Packed.distance` / `NobleByteLev.Blocks.distance`).

  Verification Discipline:
  - Imports `NobleByteLevenshtein`, `NoblePackedLevenshtein`, `NobleBlocksLevenshtein`, and
    `X86_64RegAllocSem` strictly read-only.
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import NobleByteLevenshtein
import NoblePackedLevenshtein
import NobleBlocksLevenshtein
import X86_64RegAllocSem

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace NobleLevenshteinSuperoptByteProof

open NobleByteLev
open X86_64RegAllocSem (Gpr RegFile updateReg updateReg_eq updateReg_ne
  X86Flags CondCode evalCond flagsOfSub flagsOfTest Mem readMem64Le writeMem64Le
  rangesDisjoint readMem64Le_writeMem64Le_eq writeMem64Le_outside
  readMem64Le_writeMem64Le_disjoint leBytesToU32 applyRel32)

abbrev W64 := BitVec 64

/-! ============================================================================
    SECTION 1: Exact 1,951-Byte Superoptimized Machine Image (20 Semantic Fragments)
    ============================================================================ -/

def frag00_entry : List UInt8 := [
  0xb8, 0xff, 0xff, 0xff, 0x3f, 0x48, 0x39, 0xc1, 0x0f, 0x87, 0x56, 0x00, 0x00, 0x00, 0x48, 0x39,
  0xca, 0x0f, 0x87, 0x4d, 0x00, 0x00, 0x00, 0x48, 0x85, 0xd2, 0x0f, 0x84, 0x40, 0x00, 0x00, 0x00,
  0x4c, 0x8b, 0x07, 0x4c, 0x8b, 0x4f, 0x08, 0x49, 0x01, 0xf0, 0x49, 0x01, 0xf1, 0x48, 0x83, 0xfa,
  0x01, 0x0f, 0x85, 0x35, 0x00, 0x00, 0x00, 0x45, 0x0f, 0xb6, 0x10, 0x48, 0x89, 0xc8, 0x45, 0x31,
  0xdb, 0x43, 0x0f, 0xb6, 0x34, 0x19, 0x4c, 0x39, 0xd6, 0x0f, 0x84, 0x0d, 0x00, 0x00, 0x00, 0x49,
  0xff, 0xc3, 0x49, 0x39, 0xcb, 0x0f, 0x82, 0xe6, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xff, 0xc8, 0xc3,
  0x48, 0x89, 0xc8, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3
]

def frag01_w1_disp_sparse : List UInt8 := [
  0x48, 0x83, 0xc7, 0x10, 0x48, 0x83, 0xfa, 0x40, 0x0f, 0x87, 0x23, 0x01, 0x00, 0x00, 0x53, 0x55,
  0x41, 0x54, 0x48, 0x83, 0xf9, 0x30, 0x0f, 0x83, 0x38, 0x00, 0x00, 0x00, 0x45, 0x31, 0xd2, 0x45,
  0x31, 0xdb, 0x43, 0x0f, 0xb6, 0x1c, 0x10, 0x4c, 0x89, 0x1c, 0xdf, 0x49, 0xff, 0xc2, 0x49, 0x39,
  0xd2, 0x0f, 0x82, 0xeb, 0xff, 0xff, 0xff, 0x45, 0x31, 0xd2, 0x43, 0x0f, 0xb6, 0x1c, 0x11, 0x4c,
  0x89, 0x1c, 0xdf, 0x49, 0xff, 0xc2, 0x49, 0x39, 0xca, 0x0f, 0x82, 0xeb, 0xff, 0xff, 0xff, 0xe9,
  0x38, 0x00, 0x00, 0x00
]

def frag02_w1_avx_pop : List UInt8 := [
  0xc5, 0xfd, 0xef, 0xc0, 0x49, 0x89, 0xfa, 0x4c, 0x8d, 0x9f, 0x00, 0x08, 0x00, 0x00, 0xc4, 0xc1,
  0x7e, 0x7f, 0x02, 0xc4, 0xc1, 0x7e, 0x7f, 0x42, 0x20, 0xc4, 0xc1, 0x7e, 0x7f, 0x42, 0x40, 0xc4,
  0xc1, 0x7e, 0x7f, 0x42, 0x60, 0x49, 0x81, 0xc2, 0x80, 0x00, 0x00, 0x00, 0x4d, 0x39, 0xda, 0x0f,
  0x82, 0xd9, 0xff, 0xff, 0xff, 0xc5, 0xf8, 0x77, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31,
  0xdb, 0x43, 0x0f, 0xb6, 0x1c, 0x18, 0x4c, 0x09, 0x14, 0xdf, 0x4d, 0x01, 0xd2, 0x49, 0xff, 0xc3,
  0x49, 0x39, 0xd3, 0x0f, 0x82, 0xe8, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0x48, 0xff, 0xca, 0x4c,
  0x01, 0xc9, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x31, 0xf6, 0x90, 0x90, 0x90, 0x90, 0x90
]

def frag03_w1_loop : List UInt8 := [
  0x45, 0x0f, 0xb6, 0x11, 0x4e, 0x8b, 0x14, 0xd7, 0x4d, 0x89, 0xd3, 0x49, 0xf7, 0xd3, 0x4c, 0x89,
  0xd3, 0x4c, 0x21, 0xc3, 0xc4, 0xc2, 0xb8, 0xf2, 0xeb, 0x49, 0x09, 0xf2, 0xc4, 0x42, 0xc8, 0xf2,
  0xdb, 0x4e, 0x8d, 0x24, 0x03, 0xc4, 0xe2, 0x98, 0xf2, 0xed, 0xc4, 0x42, 0x98, 0xf2, 0xe0, 0x48,
  0x09, 0xf5, 0x49, 0x09, 0xdc, 0x48, 0x8d, 0x5c, 0x2d, 0x01, 0x4f, 0x8d, 0x04, 0x24, 0x48, 0x89,
  0xde, 0x4c, 0x21, 0xd6, 0xc4, 0xc2, 0xe0, 0xf2, 0xdb, 0x49, 0x09, 0xd8, 0x48, 0x0f, 0xa3, 0xd5,
  0x48, 0x83, 0xd0, 0x00, 0x49, 0x0f, 0xa3, 0xd4, 0x48, 0x83, 0xd8, 0x00, 0x49, 0xff, 0xc1, 0x49,
  0x39, 0xc9, 0x0f, 0x82, 0x98, 0xff, 0xff, 0xff, 0x41, 0x5c, 0x5d, 0x5b, 0xc3
]

def frag04_mw_zero : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x48, 0x4c, 0x8d,
  0x52, 0x3f, 0x49, 0xc1, 0xea, 0x06, 0x4c, 0x8d, 0x5a, 0xff, 0x49, 0x83, 0xe3, 0x3f, 0x4d, 0x89,
  0xd4, 0x49, 0xc1, 0xe4, 0x0b, 0xc5, 0xfd, 0xef, 0xc0, 0x48, 0x89, 0xf8, 0x4a, 0x8d, 0x1c, 0x27,
  0xc5, 0xfe, 0x7f, 0x00, 0xc5, 0xfe, 0x7f, 0x40, 0x20, 0xc5, 0xfe, 0x7f, 0x40, 0x40, 0xc5, 0xfe,
  0x7f, 0x40, 0x60, 0x48, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xd8, 0x0f, 0x82, 0xdd,
  0xff, 0xff, 0xff, 0xc5, 0xf8, 0x77, 0x49, 0x83, 0xfa, 0x04, 0x0f, 0x85, 0x2b, 0x02, 0x00, 0x00
]

def frag05_w4_pop_init : List UInt8 := [
  0x48, 0x89, 0x3c, 0x24, 0x4c, 0x89, 0x4c, 0x24, 0x08, 0x49, 0x8d, 0x04, 0x09, 0x48, 0x89, 0x44,
  0x24, 0x10, 0x4c, 0x89, 0x5c, 0x24, 0x18, 0x48, 0x89, 0x54, 0x24, 0x20, 0x48, 0x85, 0xd2, 0x0f,
  0x84, 0x3e, 0x00, 0x00, 0x00, 0xb9, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xca, 0x0f, 0x83, 0x03,
  0x00, 0x00, 0x00, 0x48, 0x89, 0xd1, 0x48, 0x29, 0xca, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x41,
  0x0f, 0xb6, 0x00, 0x48, 0xc1, 0xe0, 0x05, 0x4c, 0x09, 0x14, 0x07, 0x4d, 0x01, 0xd2, 0x49, 0xff,
  0xc0, 0x48, 0xff, 0xc9, 0x0f, 0x85, 0xe5, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc7, 0x08, 0xe9, 0xb9,
  0xff, 0xff, 0xff, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0x49, 0xc7, 0xc2,
  0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xdb, 0x49, 0xc7, 0xc4, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31,
  0xed, 0x49, 0xc7, 0xc6, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xff, 0x90, 0x90, 0x90, 0x90, 0x90,
  0x90, 0x90, 0x90
]

def frag06_w4_row_adc : List UInt8 := [
  0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x8b, 0x7c, 0x24, 0x10, 0x48, 0x39, 0xfe, 0x0f, 0x83, 0x71,
  0x01, 0x00, 0x00, 0x0f, 0xb6, 0x2e, 0x48, 0xff, 0xc6, 0x48, 0x89, 0x74, 0x24, 0x08, 0x48, 0xc1,
  0xe5, 0x05, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x01, 0xfd, 0x48, 0x8b, 0x45, 0x00, 0x48, 0x8b, 0x5d,
  0x08, 0x48, 0x8b, 0x4d, 0x10, 0x48, 0x8b, 0x55, 0x18, 0x4c, 0x21, 0xc0, 0x4c, 0x21, 0xd3, 0x4c,
  0x21, 0xe1, 0x4c, 0x21, 0xf2, 0x4c, 0x01, 0xc0, 0x4c, 0x11, 0xd3, 0x4c, 0x11, 0xe1, 0x4c, 0x11,
  0xf2
]

def frag07_w4_word0 : List UInt8 := [
  0x48, 0x8b, 0x7d, 0x00, 0x4c, 0x31, 0xc0, 0x48, 0x09, 0xf8, 0x48, 0x89, 0xc6, 0x4c, 0x09, 0xc6,
  0x48, 0xf7, 0xd6, 0x4c, 0x09, 0xce, 0x4c, 0x21, 0xc0, 0x49, 0x09, 0xf9, 0x48, 0x8d, 0x7c, 0x36,
  0x01, 0x48, 0xc1, 0xee, 0x3f, 0x4d, 0x89, 0xc8, 0x49, 0xf7, 0xd0, 0xc4, 0x42, 0xc0, 0xf2, 0xc0,
  0x49, 0x21, 0xf9, 0x48, 0x8d, 0x3c, 0x00, 0x49, 0x09, 0xf8, 0x48, 0xc1, 0xe8, 0x3f
]

def frag08_w4_word1 : List UInt8 := [
  0x48, 0x8b, 0x7d, 0x08, 0x4c, 0x31, 0xd3, 0x48, 0x09, 0xfb, 0x4c, 0x09, 0xdf, 0x49, 0x31, 0xda,
  0xc4, 0xe2, 0xa8, 0xf2, 0xdb, 0x49, 0x09, 0xda, 0x49, 0xf7, 0xd2, 0x4d, 0x09, 0xda, 0x4f, 0x8d,
  0x1c, 0x12, 0x49, 0x09, 0xf3, 0x49, 0xc1, 0xea, 0x3f, 0x4c, 0x89, 0xd6, 0x49, 0x89, 0xfa, 0x49,
  0xf7, 0xd2, 0xc4, 0x42, 0xa0, 0xf2, 0xd2, 0x49, 0x21, 0xfb, 0x48, 0x8d, 0x3c, 0x1b, 0x48, 0x09,
  0xc7, 0x49, 0x09, 0xfa, 0x48, 0xc1, 0xeb, 0x3f, 0x48, 0x89, 0xd8
]

def frag09_w4_word2 : List UInt8 := [
  0x48, 0x8b, 0x7d, 0x10, 0x4c, 0x31, 0xe1, 0x48, 0x09, 0xf9, 0x4c, 0x09, 0xef, 0x49, 0x31, 0xcc,
  0xc4, 0xe2, 0x98, 0xf2, 0xc9, 0x49, 0x09, 0xcc, 0x49, 0xf7, 0xd4, 0x4d, 0x09, 0xec, 0x4f, 0x8d,
  0x2c, 0x24, 0x49, 0x09, 0xf5, 0x49, 0xc1, 0xec, 0x3f, 0x4c, 0x89, 0xe6, 0x49, 0x89, 0xfc, 0x49,
  0xf7, 0xd4, 0xc4, 0x42, 0x90, 0xf2, 0xe4, 0x49, 0x21, 0xfd, 0x48, 0x8d, 0x3c, 0x09, 0x48, 0x09,
  0xc7, 0x49, 0x09, 0xfc, 0x48, 0xc1, 0xe9, 0x3f, 0x48, 0x89, 0xc8
]

def frag10_w4_word3_epi : List UInt8 := [
  0x48, 0x8b, 0x7d, 0x18, 0x4c, 0x31, 0xf2, 0x48, 0x09, 0xfa, 0x48, 0x89, 0xd3, 0x4c, 0x09, 0xf3,
  0x48, 0xf7, 0xd3, 0x4c, 0x09, 0xfb, 0x4c, 0x21, 0xf2, 0x49, 0x09, 0xff, 0x48, 0x8d, 0x3c, 0x1b,
  0x48, 0x09, 0xf7, 0x48, 0x8d, 0x0c, 0x12, 0x48, 0x09, 0xc1, 0x4d, 0x89, 0xfe, 0x49, 0xf7, 0xd6,
  0xc4, 0x42, 0xc0, 0xf2, 0xf6, 0x49, 0x09, 0xce, 0x49, 0x21, 0xff, 0x48, 0x8b, 0x4c, 0x24, 0x18,
  0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0x0f, 0xa3, 0xcb, 0x48, 0x83, 0xd0, 0x00, 0x48, 0x0f, 0xa3,
  0xca, 0x48, 0x83, 0xd8, 0x00, 0x48, 0x89, 0x44, 0x24, 0x20, 0xe9, 0x7c, 0xfe, 0xff, 0xff, 0x48,
  0x8b, 0x44, 0x24, 0x20, 0x48, 0x83, 0xc4, 0x48, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c,
  0x5d, 0x5b, 0xc3
]

def frag11_gen_pop_st : List UInt8 := [
  0x48, 0x89, 0x3c, 0x24, 0x4e, 0x8d, 0x2c, 0x27, 0x4c, 0x89, 0x6c, 0x24, 0x08, 0x4c, 0x89, 0x4c,
  0x24, 0x10, 0x49, 0x8d, 0x04, 0x09, 0x48, 0x89, 0x44, 0x24, 0x18, 0x4f, 0x8d, 0x34, 0x12, 0x49,
  0xc1, 0xe6, 0x02, 0x4c, 0x89, 0x74, 0x24, 0x20, 0x4c, 0x89, 0x54, 0x24, 0x28, 0x4c, 0x89, 0x5c,
  0x24, 0x30, 0x48, 0x89, 0x54, 0x24, 0x38, 0x48, 0x85, 0xd2, 0x0f, 0x84, 0x3e, 0x00, 0x00, 0x00,
  0xb9, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xca, 0x0f, 0x83, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89,
  0xd1, 0x48, 0x29, 0xca, 0x41, 0xbf, 0x01, 0x00, 0x00, 0x00, 0x41, 0x0f, 0xb6, 0x00, 0x49, 0x0f,
  0xaf, 0xc6, 0x4c, 0x09, 0x3c, 0x07, 0x4d, 0x01, 0xff, 0x49, 0xff, 0xc0, 0x48, 0xff, 0xc9, 0x0f,
  0x85, 0xe5, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc7, 0x08, 0xe9, 0xb9, 0xff, 0xff, 0xff, 0x48, 0xc7,
  0xc0, 0xff, 0xff, 0xff, 0xff, 0x31, 0xdb, 0x4c, 0x89, 0xd1, 0x4c, 0x89, 0xea, 0x48, 0x89, 0x02,
  0x48, 0x89, 0x5a, 0x08, 0x48, 0x83, 0xc2, 0x10, 0x48, 0xff, 0xc9, 0x0f, 0x85, 0xec, 0xff, 0xff,
  0xff
]

def frag12_gen_row_head : List UInt8 := [
  0x48, 0x8b, 0x44, 0x24, 0x10, 0x48, 0x8b, 0x5c, 0x24, 0x18, 0x48, 0x39, 0xd8, 0x0f, 0x83, 0xaf,
  0x02, 0x00, 0x00, 0x44, 0x0f, 0xb6, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48,
  0x8b, 0x4c, 0x24, 0x20, 0x4c, 0x0f, 0xaf, 0xc1, 0x48, 0x8b, 0x14, 0x24, 0x49, 0x01, 0xd0, 0x4c,
  0x8b, 0x4c, 0x24, 0x08, 0x41, 0xbb, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xe4, 0x4c, 0x8b, 0x54,
  0x24, 0x28, 0x49, 0xc1, 0xea, 0x02, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0xbe, 0x01, 0x00, 0x00, 0x90,
  0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90
]

def frag13_gen_loop4_adc : List UInt8 := [
  0x49, 0x8b, 0x31, 0x49, 0x8b, 0x79, 0x10, 0x49, 0x8b, 0x69, 0x20, 0x4d, 0x8b, 0x79, 0x30, 0x49,
  0x8b, 0x00, 0x49, 0x8b, 0x58, 0x08, 0x49, 0x8b, 0x48, 0x10, 0x49, 0x8b, 0x50, 0x18, 0x48, 0x21,
  0xf0, 0x48, 0x21, 0xfb, 0x48, 0x21, 0xe9, 0x4c, 0x21, 0xfa, 0x4d, 0x89, 0xe5, 0x49, 0x0f, 0xba,
  0xe4, 0x00, 0x48, 0x11, 0xf0, 0x48, 0x11, 0xfb, 0x48, 0x11, 0xe9, 0x4c, 0x11, 0xfa, 0x41, 0xbc,
  0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0xd4, 0x00
]

def frag14_gen_loop4_w0 : List UInt8 := [
  0x4d, 0x8b, 0x30, 0x48, 0x31, 0xf0, 0x4c, 0x09, 0xf0, 0x48, 0x31, 0xc6, 0xc4, 0xe2, 0xc8, 0xf2,
  0xc0, 0x48, 0x09, 0xc6, 0x48, 0xf7, 0xd6, 0x49, 0x0b, 0x71, 0x08, 0x4d, 0x0b, 0x71, 0x08, 0x48,
  0x01, 0xf6, 0x4a, 0x8d, 0x34, 0x1e, 0x41, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0xd3, 0x00,
  0x48, 0x01, 0xc0, 0x4a, 0x8d, 0x04, 0x28, 0x41, 0xbd, 0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0xd5,
  0x00, 0x49, 0x31, 0xf6, 0xc4, 0xe2, 0x88, 0xf2, 0xf6, 0x49, 0x89, 0x71, 0x08, 0x49, 0x09, 0xf6,
  0x49, 0xf7, 0xd6, 0x4c, 0x09, 0xf0, 0x49, 0x89, 0x01
]

def frag15_gen_loop4_w1 : List UInt8 := [
  0x4d, 0x8b, 0x70, 0x08, 0x49, 0x8b, 0x71, 0x18, 0x48, 0x31, 0xfb, 0x4c, 0x09, 0xf3, 0x49, 0x09,
  0xf6, 0x48, 0x89, 0xd8, 0x48, 0x09, 0xf8, 0x48, 0xf7, 0xd0, 0x48, 0x09, 0xf0, 0x48, 0x21, 0xfb,
  0x48, 0x8d, 0x3c, 0x00, 0x4c, 0x09, 0xdf, 0x48, 0xc1, 0xe8, 0x3f, 0x49, 0x89, 0xc3, 0x48, 0x8d,
  0x04, 0x1b, 0x4c, 0x09, 0xe8, 0x48, 0xc1, 0xeb, 0x3f, 0x49, 0x89, 0xdd, 0x4c, 0x89, 0xf6, 0x48,
  0xf7, 0xd6, 0xc4, 0xe2, 0xc0, 0xf2, 0xf6, 0x48, 0x09, 0xf0, 0x4c, 0x21, 0xf7, 0x49, 0x89, 0x41,
  0x10, 0x49, 0x89, 0x79, 0x18
]

def frag16_gen_loop4_w2 : List UInt8 := [
  0x4d, 0x8b, 0x70, 0x10, 0x49, 0x8b, 0x71, 0x28, 0x48, 0x31, 0xe9, 0x4c, 0x09, 0xf1, 0x49, 0x09,
  0xf6, 0x48, 0x89, 0xc8, 0x48, 0x09, 0xe8, 0x48, 0xf7, 0xd0, 0x48, 0x09, 0xf0, 0x48, 0x21, 0xe9,
  0x48, 0x8d, 0x2c, 0x00, 0x4c, 0x09, 0xdd, 0x48, 0xc1, 0xe8, 0x3f, 0x49, 0x89, 0xc3, 0x48, 0x8d,
  0x04, 0x09, 0x4c, 0x09, 0xe8, 0x48, 0xc1, 0xe9, 0x3f, 0x49, 0x89, 0xcd, 0x4c, 0x89, 0xf6, 0x48,
  0xf7, 0xd6, 0xc4, 0xe2, 0xd0, 0xf2, 0xf6, 0x48, 0x09, 0xf0, 0x4c, 0x21, 0xf5, 0x49, 0x89, 0x41,
  0x20, 0x49, 0x89, 0x69, 0x28
]

def frag17_gen_loop4_w3 : List UInt8 := [
  0x4d, 0x8b, 0x70, 0x18, 0x49, 0x8b, 0x71, 0x38, 0x4c, 0x31, 0xfa, 0x4c, 0x09, 0xf2, 0x49, 0x09,
  0xf6, 0x48, 0x89, 0xd0, 0x4c, 0x09, 0xf8, 0x48, 0xf7, 0xd0, 0x48, 0x09, 0xf0, 0x4c, 0x21, 0xfa,
  0x48, 0x89, 0xc3, 0x48, 0x89, 0xd1, 0x4c, 0x8d, 0x3c, 0x00, 0x4d, 0x09, 0xdf, 0x48, 0xc1, 0xe8,
  0x3f, 0x49, 0x89, 0xc3, 0x48, 0x8d, 0x14, 0x12, 0x4c, 0x09, 0xea, 0x4c, 0x89, 0xf6, 0x48, 0xf7,
  0xd6, 0xc4, 0xe2, 0x80, 0xf2, 0xf6, 0x48, 0x09, 0xf2, 0x4d, 0x21, 0xf7, 0x49, 0x89, 0x51, 0x30,
  0x4d, 0x89, 0x79, 0x38, 0x49, 0x89, 0xdd, 0x49, 0x89, 0xce, 0x49, 0x83, 0xc0, 0x20, 0x49, 0x83,
  0xc1, 0x40, 0x49, 0xff, 0xca, 0x0f, 0x85, 0x4a, 0xfe, 0xff, 0xff
]

def frag18_gen_tail : List UInt8 := [
  0x4c, 0x8b, 0x54, 0x24, 0x28, 0x49, 0x83, 0xe2, 0x03, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x7f, 0x00,
  0x00, 0x00, 0x49, 0x8b, 0x00, 0x49, 0x8b, 0x31, 0x49, 0x8b, 0x79, 0x08, 0x48, 0x89, 0xc3, 0x48,
  0x21, 0xf3, 0x4c, 0x89, 0xe1, 0x49, 0x0f, 0xba, 0xe4, 0x00, 0x48, 0x11, 0xf3, 0x41, 0xbc, 0x00,
  0x00, 0x00, 0x00, 0x49, 0x83, 0xd4, 0x00, 0x48, 0x31, 0xf3, 0x48, 0x09, 0xc3, 0x49, 0x89, 0xdd,
  0x49, 0x09, 0xf5, 0x49, 0xf7, 0xd5, 0x49, 0x09, 0xfd, 0x49, 0x89, 0xde, 0x49, 0x21, 0xf6, 0x48,
  0x09, 0xc7, 0x4b, 0x8d, 0x54, 0x2d, 0x00, 0x4c, 0x09, 0xda, 0x4d, 0x89, 0xeb, 0x49, 0xc1, 0xeb,
  0x3f, 0x4b, 0x8d, 0x2c, 0x36, 0x48, 0x09, 0xcd, 0x48, 0x89, 0xfe, 0x48, 0xf7, 0xd6, 0xc4, 0xe2,
  0xe8, 0xf2, 0xf6, 0x48, 0x09, 0xee, 0x48, 0x21, 0xfa, 0x49, 0x89, 0x31, 0x49, 0x89, 0x51, 0x08,
  0x49, 0x83, 0xc0, 0x08, 0x49, 0x83, 0xc1, 0x10, 0x49, 0xff, 0xca, 0x0f, 0x85, 0x81, 0xff, 0xff,
  0xff
]

def frag19_gen_score_epi : List UInt8 := [
  0x48, 0x8b, 0x4c, 0x24, 0x30, 0x48, 0x8b, 0x44, 0x24, 0x38, 0x49, 0x0f, 0xa3, 0xcd, 0x48, 0x83,
  0xd0, 0x00, 0x49, 0x0f, 0xa3, 0xce, 0x48, 0x83, 0xd8, 0x00, 0x48, 0x89, 0x44, 0x24, 0x38, 0xe9,
  0x3e, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x38, 0x48, 0x83, 0xc4, 0x48, 0x41, 0x5f, 0x41,
  0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3
]

def levSuperoptFragments : List (List UInt8) := [
  frag00_entry,
  frag01_w1_disp_sparse,
  frag02_w1_avx_pop,
  frag03_w1_loop,
  frag04_mw_zero,
  frag05_w4_pop_init,
  frag06_w4_row_adc,
  frag07_w4_word0,
  frag08_w4_word1,
  frag09_w4_word2,
  frag10_w4_word3_epi,
  frag11_gen_pop_st,
  frag12_gen_row_head,
  frag13_gen_loop4_adc,
  frag14_gen_loop4_w0,
  frag15_gen_loop4_w1,
  frag16_gen_loop4_w2,
  frag17_gen_loop4_w3,
  frag18_gen_tail,
  frag19_gen_score_epi
]

def levSuperoptBytes : List UInt8 := levSuperoptFragments.flatten

theorem levSuperoptBytes_length : levSuperoptBytes.length = 1951 := by
  simp only [levSuperoptBytes, levSuperoptFragments, List.flatten]
  rfl

/-- Static stack bound beyond the 8-byte return address (6 pushes = 48 B + 72 B frame = 120 B). -/
def levSuperoptStaticStackBytes : Nat := 120

/-! ============================================================================
    SECTION 2: Independent Raw-Byte x86-64 + BMI1 + AVX2-Zero-Init Decoder
    ============================================================================ -/

structure LevAddr where
  base : Gpr
  idx : Option (Gpr × Nat)
  disp : W64
  deriving DecidableEq, Repr

inductive LevAluOp where
  | add | adc | or_ | and_ | sub | xor_
  deriving DecidableEq, Repr

inductive LevImm8Op where
  | add | adc | sbb | and_ | sub
  deriving DecidableEq, Repr

inductive LevCond where
  | e | ne | b | ae | a
  deriving DecidableEq, Repr

inductive LevInst where
  | nop
  | ret
  | push (r : Gpr)
  | pop (r : Gpr)
  | movRR (dst src : Gpr)
  | movImm32Z (dst : Gpr) (imm : BitVec 32)
  | movImm32S (dst : Gpr) (imm : BitVec 32)
  | xorZero (r : Gpr)
  | load64 (dst : Gpr) (addr : LevAddr)
  | store64 (addr : LevAddr) (src : Gpr)
  | movzxU8 (dst : Gpr) (addr : LevAddr)
  | lea (dst : Gpr) (addr : LevAddr)
  | orRMem (dst : Gpr) (addr : LevAddr)
  | orMemR (addr : LevAddr) (src : Gpr)
  | aluRR (op : LevAluOp) (dst src : Gpr)
  | cmpRR (lhs rhs : Gpr)
  | testRR (lhs rhs : Gpr)
  | aluRI8 (op : LevImm8Op) (dst : Gpr) (imm : BitVec 8)
  | cmpRI8 (lhs : Gpr) (imm : BitVec 8)
  | addRI32 (dst : Gpr) (imm : BitVec 32)
  | notR (dst : Gpr)
  | incR (dst : Gpr)
  | decR (dst : Gpr)
  | shlRI8 (dst : Gpr) (imm : UInt8)
  | shrRI8 (dst : Gpr) (imm : UInt8)
  | imulRR (dst src : Gpr)
  | btRR (val bitIdx : Gpr)
  | btRI8 (val : Gpr) (imm : UInt8)
  | andn (dst src1 src2 : Gpr)
  | vpxorYmm0Zero
  | vmovdquStoreYmm0 (base : Gpr) (disp : W64)
  | vzeroupper
  | jmpRel32 (rel : BitVec 32)
  | jccRel32 (cc : LevCond) (rel : BitVec 32)
  deriving DecidableEq, Repr

def decodeDisp (mode : UInt8) (base : Gpr) (idxOpt : Option (Gpr × Nat))
    (sibLen : Nat) (rest : List UInt8) : Option (LevAddr × Nat) :=
  match mode, rest with
  | 0, _ => some (⟨base, idxOpt, 0#64⟩, sibLen)
  | 1, d :: _ => some (⟨base, idxOpt, d.toBitVec.signExtend 64⟩, sibLen + 1)
  | 2, a :: b :: c :: d :: _ =>
      some (⟨base, idxOpt, (leBytesToU32 a b c d).signExtend 64⟩, sibLen + 4)
  | _, _ => none

def decodeAddr (rexX rexB : Bool) (m : UInt8) (tail : List UInt8) : Option (LevAddr × Nat) :=
  let mode := m >>> 6
  if mode == 3 then none
  else
    let rm := m &&& 7
    if rm == 4 then
      match tail with
      | sib :: rest =>
          let sc := (sib >>> 6).toNat
          let idxLow := (sib >>> 3) &&& 7
          let baseLow := sib &&& 7
          if mode == 0 && baseLow == 5 then none
          else
            match Gpr.ofExtLow3 rexB baseLow with
            | none => none
            | some base =>
                if idxLow == 4 && !rexX then
                  decodeDisp mode base none 1 rest
                else
                  match Gpr.ofExtLow3 rexX idxLow with
                  | none => none
                  | some ir => decodeDisp mode base (some (ir, sc)) 1 rest
      | [] => none
    else
      if mode == 0 && rm == 5 then none
      else
        match Gpr.ofExtLow3 rexB rm with
        | none => none
        | some base => decodeDisp mode base none 0 tail

def decodeCondOp2? : UInt8 → Option LevCond
  | 0x82 => some .b
  | 0x83 => some .ae
  | 0x84 => some .e
  | 0x85 => some .ne
  | 0x87 => some .a
  | _    => none

def decodeRexW (rex : UInt8) (bs : List UInt8) : Option (LevInst × Nat) :=
  let rexR := (rex &&& 4) != 0
  let rexX := (rex &&& 2) != 0
  let rexB := (rex &&& 1) != 0
  match bs with
  | op :: m :: tail =>
      match op with
      | 0x89 =>
          if m >>> 6 == 3 then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.movRR dst src, 3)
            | _, _ => none
          else
            match Gpr.ofExtLow3 rexR (m >>> 3), decodeAddr rexX rexB m tail with
            | some src, some (addr, k) => some (.store64 addr src, 3 + k)
            | _, _ => none
      | 0x8b =>
          match Gpr.ofExtLow3 rexR (m >>> 3), decodeAddr rexX rexB m tail with
          | some dst, some (addr, k) => some (.load64 dst addr, 3 + k)
          | _, _ => none
      | 0x8d =>
          match Gpr.ofExtLow3 rexR (m >>> 3), decodeAddr rexX rexB m tail with
          | some dst, some (addr, k) => some (.lea dst addr, 3 + k)
          | _, _ => none
      | 0x0b =>
          match Gpr.ofExtLow3 rexR (m >>> 3), decodeAddr rexX rexB m tail with
          | some dst, some (addr, k) => some (.orRMem dst addr, 3 + k)
          | _, _ => none
      | 0x09 =>
          if m >>> 6 == 3 then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.aluRR .or_ dst src, 3)
            | _, _ => none
          else
            match Gpr.ofExtLow3 rexR (m >>> 3), decodeAddr rexX rexB m tail with
            | some src, some (addr, k) => some (.orMemR addr src, 3 + k)
            | _, _ => none
      | 0xc7 =>
          match tail with
          | a :: b :: c :: d :: _ =>
              if m >>> 6 == 3 && ((m >>> 3) &&& 7) == 0 && !rexR && !rexX then
                match Gpr.ofExtLow3 rexB m with
                | some dst => some (.movImm32S dst (leBytesToU32 a b c d), 7)
                | none => none
              else none
          | _ => none
      | 0x01 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.aluRR .add dst src, 3)
            | _, _ => none
          else none
      | 0x11 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.aluRR .adc dst src, 3)
            | _, _ => none
          else none
      | 0x21 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.aluRR .and_ dst src, 3)
            | _, _ => none
          else none
      | 0x29 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.aluRR .sub dst src, 3)
            | _, _ => none
          else none
      | 0x31 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some src, some dst => some (.aluRR .xor_ dst src, 3)
            | _, _ => none
          else none
      | 0x39 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some rhs, some lhs => some (.cmpRR lhs rhs, 3)
            | _, _ => none
          else none
      | 0x85 =>
          if m >>> 6 == 3 && !rexX then
            match Gpr.ofExtLow3 rexR (m >>> 3), Gpr.ofExtLow3 rexB m with
            | some rhs, some lhs => some (.testRR lhs rhs, 3)
            | _, _ => none
          else none
      | 0x83 =>
          match tail with
          | imm :: _ =>
              if m >>> 6 == 3 && !rexR && !rexX then
                match Gpr.ofExtLow3 rexB m with
                | some dst =>
                    match (m >>> 3) &&& 7 with
                    | 0 => some (.aluRI8 .add dst imm.toBitVec, 4)
                    | 2 => some (.aluRI8 .adc dst imm.toBitVec, 4)
                    | 3 => some (.aluRI8 .sbb dst imm.toBitVec, 4)
                    | 4 => some (.aluRI8 .and_ dst imm.toBitVec, 4)
                    | 5 => some (.aluRI8 .sub dst imm.toBitVec, 4)
                    | 7 => some (.cmpRI8 dst imm.toBitVec, 4)
                    | _ => none
                | none => none
              else none
          | _ => none
      | 0x81 =>
          match tail with
          | a :: b :: c :: d :: _ =>
              if m >>> 6 == 3 && ((m >>> 3) &&& 7) == 0 && !rexR && !rexX then
                match Gpr.ofExtLow3 rexB m with
                | some dst => some (.addRI32 dst (leBytesToU32 a b c d), 7)
                | none => none
              else none
          | _ => none
      | 0xf7 =>
          if m >>> 6 == 3 && ((m >>> 3) &&& 7) == 2 && !rexR && !rexX then
            match Gpr.ofExtLow3 rexB m with
            | some dst => some (.notR dst, 3)
            | none => none
          else none
      | 0xff =>
          if m >>> 6 == 3 && !rexR && !rexX then
            match Gpr.ofExtLow3 rexB m with
            | some dst =>
                match (m >>> 3) &&& 7 with
                | 0 => some (.incR dst, 3)
                | 1 => some (.decR dst, 3)
                | _ => none
            | none => none
          else none
      | 0xc1 =>
          match tail with
          | imm :: _ =>
              if m >>> 6 == 3 && !rexR && !rexX then
                match Gpr.ofExtLow3 rexB m with
                | some dst =>
                    match (m >>> 3) &&& 7 with
                    | 4 => some (.shlRI8 dst imm, 4)
                    | 5 => some (.shrRI8 dst imm, 4)
                    | _ => none
                | none => none
              else none
          | _ => none
      | 0x0f =>
          match m, tail with
          | 0xaf, m2 :: _ =>
              if m2 >>> 6 == 3 && !rexX then
                match Gpr.ofExtLow3 rexR (m2 >>> 3), Gpr.ofExtLow3 rexB m2 with
                | some dst, some src => some (.imulRR dst src, 4)
                | _, _ => none
              else none
          | 0xa3, m2 :: _ =>
              if m2 >>> 6 == 3 && !rexX then
                match Gpr.ofExtLow3 rexR (m2 >>> 3), Gpr.ofExtLow3 rexB m2 with
                | some bitIdx, some val => some (.btRR val bitIdx, 4)
                | _, _ => none
              else none
          | 0xba, m2 :: imm :: _ =>
              if m2 >>> 6 == 3 && ((m2 >>> 3) &&& 7) == 4 && !rexR && !rexX then
                match Gpr.ofExtLow3 rexB m2 with
                | some val => some (.btRI8 val imm, 5)
                | none => none
              else none
          | _, _ => none
      | _ => none
  | _ => none

def decodeLevPrefix (bs : List UInt8) : Option (LevInst × Nat) :=
  match bs with
  | [] => none
  | b0 :: rest =>
      match b0 with
      | 0x90 => some (.nop, 1)
      | 0xc3 => some (.ret, 1)
      | 0xe9 =>
          match rest with
          | a :: b :: c :: d :: _ => some (.jmpRel32 (leBytesToU32 a b c d), 5)
          | _ => none
      | 0x0f =>
          match rest with
          | 0xb6 :: m :: tail =>
              match Gpr.ofExtLow3 false (m >>> 3), decodeAddr false false m tail with
              | some dst, some (addr, k) => some (.movzxU8 dst addr, 3 + k)
              | _, _ => none
          | op2 :: a :: b :: c :: d :: _ =>
              match decodeCondOp2? op2 with
              | some cc => some (.jccRel32 cc (leBytesToU32 a b c d), 6)
              | none => none
          | _ => none
      | 0x31 =>
          match rest with
          | m :: _ =>
              if m >>> 6 == 3 && ((m >>> 3) &&& 7) == (m &&& 7) then
                match Gpr.ofExtLow3 false m with
                | some r => some (.xorZero r, 2)
                | none => none
              else none
          | _ => none
      | 0xc5 =>
          match rest with
          | 0xfd :: 0xef :: 0xc0 :: _ => some (.vpxorYmm0Zero, 4)
          | 0xf8 :: 0x77 :: _ => some (.vzeroupper, 3)
          | 0xfe :: 0x7f :: m :: tail =>
              if ((m >>> 3) &&& 7) == 0 then
                match decodeAddr false false m tail with
                | some (addr, k) =>
                    if addr.idx.isNone then some (.vmovdquStoreYmm0 addr.base addr.disp, 4 + k)
                    else none
                | none => none
              else none
          | _ => none
      | 0xc4 =>
          match rest with
          | 0xc1 :: 0x7e :: 0x7f :: m :: tail =>
              if ((m >>> 3) &&& 7) == 0 then
                match decodeAddr false true m tail with
                | some (addr, k) =>
                    if addr.idx.isNone then some (.vmovdquStoreYmm0 addr.base addr.disp, 5 + k)
                    else none
                | none => none
              else none
          | b1 :: b2 :: 0xf2 :: m :: _ =>
              if (b1 &&& 0x1f) == 0x02 && (b1 &&& 0x40) == 0x40 &&
                 (b2 &&& 0x87) == 0x80 && (m >>> 6) == 3 then
                match Gpr.ofExtLow3 ((b1 &&& 0x80) == 0) (m >>> 3),
                      Gpr.ofEnc? (((~~~b2) >>> 3) &&& 0x0f),
                      Gpr.ofExtLow3 ((b1 &&& 0x20) == 0) m with
                | some dst, some src1, some src2 => some (.andn dst src1 src2, 5)
                | _, _, _ => none
              else none
          | _ => none
      | _ =>
          if 0x50 ≤ b0 && b0 ≤ 0x57 then
            match Gpr.ofExtLow3 false (b0 - 0x50) with
            | some r => some (.push r, 1)
            | none => none
          else if 0x58 ≤ b0 && b0 ≤ 0x5f then
            match Gpr.ofExtLow3 false (b0 - 0x58) with
            | some r => some (.pop r, 1)
            | none => none
          else if 0xb8 ≤ b0 && b0 ≤ 0xbf then
            match rest with
            | a :: b :: c :: d :: _ =>
                match Gpr.ofExtLow3 false (b0 - 0xb8) with
                | some r => some (.movImm32Z r (leBytesToU32 a b c d), 5)
                | none => none
            | _ => none
          else if (b0 &&& 0xf0) == 0x40 then
            if (b0 &&& 0x08) != 0 then
              decodeRexW b0 rest
            else
              match b0, rest with
              | 0x41, op :: tail =>
                  if 0x50 ≤ op && op ≤ 0x57 then
                    match Gpr.ofExtLow3 true (op - 0x50) with
                    | some r => some (.push r, 2)
                    | none => none
                  else if 0x58 ≤ op && op ≤ 0x5f then
                    match Gpr.ofExtLow3 true (op - 0x58) with
                    | some r => some (.pop r, 2)
                    | none => none
                  else if 0xb8 ≤ op && op ≤ 0xbf then
                    match tail with
                    | a :: b :: c :: d :: _ =>
                        match Gpr.ofExtLow3 true (op - 0xb8) with
                        | some r => some (.movImm32Z r (leBytesToU32 a b c d), 6)
                        | none => none
                    | _ => none
                  else if op == 0x0f then
                    match tail with
                    | 0xb6 :: m :: t =>
                        match Gpr.ofExtLow3 false (m >>> 3), decodeAddr false true m t with
                        | some dst, some (addr, k) => some (.movzxU8 dst addr, 4 + k)
                        | _, _ => none
                    | _ => none
                  else none
              | 0x45, 0x31 :: m :: _ =>
                  if m >>> 6 == 3 && ((m >>> 3) &&& 7) == (m &&& 7) then
                    match Gpr.ofExtLow3 true m with
                    | some r => some (.xorZero r, 3)
                    | none => none
                  else none
              | rex, 0x0f :: 0xb6 :: m :: t =>
                  match Gpr.ofExtLow3 ((rex &&& 4) != 0) (m >>> 3),
                        decodeAddr ((rex &&& 2) != 0) ((rex &&& 1) != 0) m t with
                  | some dst, some (addr, k) => some (.movzxU8 dst addr, 4 + k)
                  | _, _ => none
              | _, _ => none
          else none

def decodeLevAt (code : List UInt8) (pc : Nat) : Option (LevInst × Nat) :=
  decodeLevPrefix (code.drop pc)

def decodeLevStreamAux : Nat → List UInt8 → Option (List LevInst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
      match decodeLevPrefix (b :: bs) with
      | none => none
      | some (inst, len) =>
          if 0 < len && len ≤ bs.length + 1 then
            match decodeLevStreamAux fuel ((b :: bs).drop len) with
            | none => none
            | some rest => some (inst :: rest)
          else none

def decodeLevStream (bs : List UInt8) : Option (List LevInst) :=
  decodeLevStreamAux bs.length bs

/-! ### Prefix-Stability & O(1) Fragment-Composition Lemmas -/

private theorem decodeDisp_append (mode : UInt8) (base : Gpr) (idxOpt : Option (Gpr × Nat))
    (sibLen : Nat) (r1 r2 : List UInt8) {addr : LevAddr} {k : Nat}
    (h : decodeDisp mode base idxOpt sibLen r1 = some (addr, k)) :
    decodeDisp mode base idxOpt sibLen (r1 ++ r2) = some (addr, k) := by
  unfold decodeDisp at h ⊢
  by_cases h0 : mode = 0
  · subst h0; exact h
  · by_cases h1 : mode = 1
    · subst h1
      cases r1 with
      | nil => cases h
      | cons d t => exact h
    · by_cases h2 : mode = 2
      · subst h2
        cases r1 with
        | nil => cases h
        | cons a t1 => cases t1 with
          | nil => cases h
          | cons b t2 => cases t2 with
            | nil => cases h
            | cons c t3 => cases t3 with
              | nil => cases h
              | cons d t4 => exact h
      · simp [h0, h1, h2] at h

private theorem decodeAddr_append (rexX rexB : Bool) (m : UInt8) (t1 t2 : List UInt8)
    {addr : LevAddr} {k : Nat}
    (h : decodeAddr rexX rexB m t1 = some (addr, k)) :
    decodeAddr rexX rexB m (t1 ++ t2) = some (addr, k) := by
  unfold decodeAddr at h ⊢
  dsimp only at h ⊢
  by_cases hm3 : (m >>> 6 == 3) = true
  · simp [hm3] at h
  · simp only [hm3, ↓reduceIte] at h ⊢
    by_cases hrm4 : (m &&& 7 == 4) = true
    · simp only [hrm4, ↓reduceIte] at h ⊢
      cases t1 with
      | nil => cases h
      | cons sib rest =>
        simp only [List.cons_append]
        by_cases hbad : ((m >>> 6 == 0) && (sib &&& 7 == 5)) = true
        · simp [hbad] at h
        · simp only [hbad, ↓reduceIte] at h ⊢
          cases hbase : Gpr.ofExtLow3 rexB (sib &&& 7) with
          | none => simp [hbase] at h
          | some base =>
            simp only [hbase] at h ⊢
            by_cases hno : ((sib >>> 3 &&& 7 == 4) && !rexX) = true
            · simp only [hno, ↓reduceIte] at h ⊢
              exact decodeDisp_append _ _ _ _ rest t2 h
            · simp only [hno, ↓reduceIte] at h ⊢
              cases hir : Gpr.ofExtLow3 rexX (sib >>> 3 &&& 7) with
              | none => simp [hir] at h
              | some ir =>
                simp only [hir] at h ⊢
                exact decodeDisp_append _ _ _ _ rest t2 h
    · simp only [hrm4, ↓reduceIte] at h ⊢
      by_cases hbad : ((m >>> 6 == 0) && (m &&& 7 == 5)) = true
      · simp [hbad] at h
      · simp only [hbad, ↓reduceIte] at h ⊢
        cases hbase : Gpr.ofExtLow3 rexB (m &&& 7) with
        | none => simp [hbase] at h
        | some base =>
          simp only [hbase] at h ⊢
          exact decodeDisp_append _ _ _ _ t1 t2 h

private theorem decodeRexW_append (rex : UInt8) (b1 b2 : List UInt8)
    {inst : LevInst} {len : Nat}
    (h : decodeRexW rex b1 = some (inst, len)) :
    decodeRexW rex (b1 ++ b2) = some (inst, len) := by
  cases b1 with
  | nil => simp [decodeRexW] at h
  | cons op1 t1 =>
    cases t1 with
    | nil => simp [decodeRexW] at h
    | cons m tail =>
      unfold decodeRexW at h ⊢
      simp only [List.cons_append] at h ⊢
      by_cases h89 : op1 = 0x89
      · subst h89
        by_cases hm : (m >>> 6 == 3) = true
        · simpa [hm] using h
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hs : Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3) <;>
            cases ha : decodeAddr (rex &&& 2 != 0) (rex &&& 1 != 0) m tail <;>
            simp only [hs, ha] at h
          · simp at h
          · simp at h
          · simp at h
          · rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
      · by_cases h8b : op1 = 0x8b
        · subst h8b
          cases hs : Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3) <;>
            cases ha : decodeAddr (rex &&& 2 != 0) (rex &&& 1 != 0) m tail <;>
            simp only [hs, ha] at h
          · simp at h
          · simp at h
          · simp at h
          · rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
        · by_cases h8d : op1 = 0x8d
          · subst h8d
            cases hs : Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3) <;>
              cases ha : decodeAddr (rex &&& 2 != 0) (rex &&& 1 != 0) m tail <;>
              simp only [hs, ha] at h
            · simp at h
            · simp at h
            · simp at h
            · rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
          · by_cases h0b : op1 = 0x0b
            · subst h0b
              cases hs : Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3) <;>
                cases ha : decodeAddr (rex &&& 2 != 0) (rex &&& 1 != 0) m tail <;>
                simp only [hs, ha] at h
              · simp at h
              · simp at h
              · simp at h
              · rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
            · by_cases h09 : op1 = 0x09
              · subst h09
                by_cases hm : (m >>> 6 == 3) = true
                · simpa [hm] using h
                · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hs : Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3) <;>
                    cases ha : decodeAddr (rex &&& 2 != 0) (rex &&& 1 != 0) m tail <;>
                    simp only [hs, ha] at h
                  · simp at h
                  · simp at h
                  · simp at h
                  · rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
              · by_cases hc7 : op1 = 0xc7
                · subst hc7; cases tail with
                  | nil => simp at h
                  | cons a r1 => cases r1 with
                    | nil => simp at h
                    | cons b r2 => cases r2 with
                      | nil => simp at h
                      | cons c r3 => cases r3 with
                        | nil => simp at h
                        | cons d r4 => simpa [List.cons_append] using h
                · by_cases h81 : op1 = 0x81
                  · subst h81; cases tail with
                    | nil => simp at h
                    | cons a r1 => cases r1 with
                      | nil => simp at h
                      | cons b r2 => cases r2 with
                        | nil => simp at h
                        | cons c r3 => cases r3 with
                          | nil => simp at h
                          | cons d r4 => simpa [List.cons_append] using h
                  · by_cases h83 : op1 = 0x83
                    · subst h83; cases tail with
                      | nil => simp at h
                      | cons imm r1 => simpa [List.cons_append] using h
                    · by_cases hc1 : op1 = 0xc1
                      · subst hc1; cases tail with
                        | nil => simp at h
                        | cons imm r1 => simpa [List.cons_append] using h
                      · by_cases h0f : op1 = 0x0f
                        · subst h0f
                          by_cases maf : m = 0xaf
                          · subst maf; cases tail with
                            | nil => simp at h
                            | cons m2 r => simpa [List.cons_append] using h
                          · by_cases ma3 : m = 0xa3
                            · subst ma3; cases tail with
                              | nil => simp at h
                              | cons m2 r => simpa [List.cons_append] using h
                            · by_cases mba : m = 0xba
                              · subst mba; cases tail with
                                | nil => simp at h
                                | cons m2 r => cases r with
                                  | nil => simp at h
                                  | cons imm r2 => simpa [List.cons_append] using h
                              · simp [maf, ma3, mba] at h
                        · by_cases h01 : op1 = 0x01; · subst h01; exact h
                          by_cases h11 : op1 = 0x11; · subst h11; exact h
                          by_cases h21 : op1 = 0x21; · subst h21; exact h
                          by_cases h29 : op1 = 0x29; · subst h29; exact h
                          by_cases h31 : op1 = 0x31; · subst h31; exact h
                          by_cases h39 : op1 = 0x39; · subst h39; exact h
                          by_cases h85 : op1 = 0x85; · subst h85; exact h
                          by_cases hf7 : op1 = 0xf7; · subst hf7; exact h
                          by_cases hff : op1 = 0xff; · subst hff; exact h
                          simp [h89, h8b, h8d, h0b, h09, hc7, h81, h83, hc1, h0f,
                                h01, h11, h21, h29, h31, h39, h85, hf7, hff] at h

theorem decodeLevPrefix_append (b1 b2 : List UInt8) {inst : LevInst} {len : Nat}
    (h : decodeLevPrefix b1 = some (inst, len)) :
    decodeLevPrefix (b1 ++ b2) = some (inst, len) := by
  cases b1 with
  | nil => cases h
  | cons b0 rest =>
    unfold decodeLevPrefix at h ⊢
    simp only [List.cons_append]
    by_cases h90 : b0 = 0x90; · subst h90; exact h
    by_cases hc3 : b0 = 0xc3; · subst hc3; exact h
    by_cases he9 : b0 = 0xe9
    · subst he9; cases rest with
      | nil => simp at h
      | cons a r1 => cases r1 with
        | nil => simp at h
        | cons b r2 => cases r2 with
          | nil => simp at h
          | cons c r3 => cases r3 with
            | nil => simp at h
            | cons d r4 => simpa [List.cons_append] using h
    by_cases h0f : b0 = 0x0f
    · subst h0f; cases rest with
      | nil => simp at h
      | cons op2 t1 =>
        by_cases hzb : op2 = 0xb6
        · subst hzb; cases t1 with
          | nil => simp at h
          | cons m tail =>
            simp only [List.cons_append] at h ⊢
            cases hd : Gpr.ofExtLow3 false (m >>> 3) <;>
              cases ha : decodeAddr false false m tail <;>
              simp only [hd, ha] at h
            · simp at h
            · simp at h
            · simp at h
            · rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
        · cases t1 with
          | nil => simp [hzb] at h
          | cons a r1 => cases r1 with
            | nil => simp [hzb] at h
            | cons b r2 => cases r2 with
              | nil => simp [hzb] at h
              | cons c r3 => cases r3 with
                | nil => simp [hzb] at h
                | cons d r4 => simpa [hzb, List.cons_append] using h
    by_cases h31 : b0 = 0x31
    · subst h31; cases rest with
      | nil => simp at h
      | cons m t => simpa [List.cons_append] using h
    by_cases hc5 : b0 = 0xc5
    · subst hc5; cases rest with
      | nil => simp at h
      | cons x1 r1 => cases r1 with
        | nil => simp at h
        | cons x2 r2 =>
          by_cases ha : x1 = 0xfd
          · subst ha; by_cases hb : x2 = 0xef
            · subst hb; cases r2 with
              | nil => simp at h
              | cons x3 r3 =>
                by_cases h3 : x3 = 0xc0
                · subst h3; simpa [List.cons_append] using h
                · simp [h3] at h
            · simp [hb] at h
          · by_cases hc : x1 = 0xf8
            · subst hc; by_cases hd : x2 = 0x77
              · subst hd; simpa [List.cons_append] using h
              · simp [hd] at h
            · by_cases he : x1 = 0xfe
              · subst he; by_cases hf : x2 = 0x7f
                · subst hf; cases r2 with
                  | nil => simp at h
                  | cons m tail =>
                    simp only [List.cons_append] at h ⊢
                    by_cases hm : ((m >>> 3) &&& 7 == 0) = true
                    · simp only [hm, ↓reduceIte] at h ⊢
                      cases ha : decodeAddr false false m tail with
                      | none => simp [ha] at h
                      | some p => simp only [ha] at h; rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
                    · simp [hm] at h
                · simp [hf] at h
              · simp [ha, hc, he] at h
    by_cases hc4 : b0 = 0xc4
    · subst hc4; cases rest with
      | nil => simp at h
      | cons x1 r1 => cases r1 with
        | nil => simp at h
        | cons x2 r2 => cases r2 with
          | nil => simp at h
          | cons x3 r3 => cases r3 with
            | nil => simp at h
            | cons m tail =>
              simp only [List.cons_append] at h ⊢
              by_cases han : x3 = 0xf2
              · subst han
                have hne7f : (0xf2 : UInt8) ≠ 0x7f := by decide
                simpa [hne7f, List.cons_append] using h
              · by_cases ha : x1 = 0xc1
                · subst ha; by_cases hb : x2 = 0x7e
                  · subst hb; by_cases hc : x3 = 0x7f
                    · subst hc
                      by_cases hm : ((m >>> 3) &&& 7 == 0) = true
                      · simp only [hm, ↓reduceIte] at h ⊢
                        cases ha : decodeAddr false true m tail with
                        | none => simp [ha] at h
                        | some p => simp only [ha] at h; rw [decodeAddr_append _ _ _ tail b2 ha]; exact h
                      · simp [hm] at h
                    · simp [han, hc] at h
                  · simp [han, hb] at h
                · simp [han, ha] at h
    simp only [h90, hc3, he9, h0f, h31, hc5, hc4] at h ⊢
    by_cases hp1 : (0x50 ≤ b0 && b0 ≤ 0x57) = true
    · simpa [hp1] using h
    by_cases hp2 : (0x58 ≤ b0 && b0 ≤ 0x5f) = true
    · simpa [hp1, hp2] using h
    by_cases hp3 : (0xb8 ≤ b0 && b0 ≤ 0xbf) = true
    · simp only [hp1, hp2, hp3, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases rest with
      | nil => simp at h
      | cons a r1 => cases r1 with
        | nil => simp at h
        | cons b r2 => cases r2 with
          | nil => simp at h
          | cons c r3 => cases r3 with
            | nil => simp at h
            | cons d r4 => simpa [List.cons_append] using h
    by_cases hrex : (b0 &&& 0xf0 == 0x40) = true
    · simp only [hp1, hp2, hp3, hrex, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hw : (b0 &&& 0x08 != 0) = true
      · simp only [hw, ↓reduceIte] at h ⊢
        exact decodeRexW_append b0 rest b2 h
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h41 : b0 = 0x41
        · subst h41; cases rest with
          | nil => simp at h
          | cons op tail =>
            simp only [List.cons_append] at h ⊢
            by_cases q1 : (0x50 ≤ op && op ≤ 0x57) = true; · simpa [q1] using h
            by_cases q2 : (0x58 ≤ op && op ≤ 0x5f) = true; · simpa [q1, q2] using h
            by_cases q3 : (0xb8 ≤ op && op ≤ 0xbf) = true
            · simp only [q1, q2, q3, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases tail with
              | nil => simp at h
              | cons a r1 => cases r1 with
                | nil => simp at h
                | cons b r2 => cases r2 with
                  | nil => simp at h
                  | cons c r3 => cases r3 with
                    | nil => simp at h
                    | cons d r4 => simpa [List.cons_append] using h
            by_cases q4 : (op == 0x0f) = true
            · simp only [q1, q2, q3, q4, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases tail with
              | nil => simp at h
              | cons x1 r1 =>
                by_cases hx1 : x1 = 0xb6
                · subst hx1; cases r1 with
                  | nil => simp at h
                  | cons m t =>
                    simp only [List.cons_append] at h ⊢
                    cases hd : Gpr.ofExtLow3 false (m >>> 3) <;>
                      cases ha : decodeAddr false true m t <;>
                      simp only [hd, ha] at h
                    · simp at h
                    · simp at h
                    · simp at h
                    · rw [decodeAddr_append _ _ _ t b2 ha]; exact h
                · simp [hx1] at h
            · simp [q1, q2, q3, q4] at h
        · by_cases h45 : b0 = 0x45
          · subst h45; cases rest with
            | nil => simp at h
            | cons op tail =>
              simp only [List.cons_append] at h ⊢
              by_cases hop : op = 0x31
              · subst hop; cases tail with
                | nil => simp at h
                | cons m t => simpa [List.cons_append] using h
              · by_cases hop2 : op = 0x0f
                · subst hop2; cases tail with
                  | nil => simp at h
                  | cons x1 r1 =>
                    by_cases hx1 : x1 = 0xb6
                    · subst hx1; cases r1 with
                      | nil => simp at h
                      | cons m t =>
                        have h45_4 : ((0x45 : UInt8) &&& 4 != 0) = true := rfl
                        have h45_2 : ((0x45 : UInt8) &&& 2 != 0) = false := rfl
                        have h45_1 : ((0x45 : UInt8) &&& 1 != 0) = true := rfl
                        simp only [List.cons_append, h45_4, h45_2, h45_1] at h ⊢
                        cases hd : Gpr.ofExtLow3 true (m >>> 3) <;>
                          cases ha : decodeAddr false true m t <;>
                          simp only [hd, ha] at h
                        · simp at h
                        · simp at h
                        · simp at h
                        · rw [decodeAddr_append _ _ _ t b2 ha]; exact h
                    · simp [hx1] at h
                · simp [hop, hop2] at h
          · cases rest with
            | nil => simp [h41, h45] at h
            | cons op tail =>
              by_cases hop : op = 0x0f
              · subst hop; cases tail with
                | nil => simp [h41, h45] at h
                | cons x1 r1 =>
                  by_cases hx1 : x1 = 0xb6
                  · subst hx1; cases r1 with
                    | nil => simp [h41, h45] at h
                    | cons m t =>
                      simp only [h41, h45, List.cons_append] at h ⊢
                      cases hd : Gpr.ofExtLow3 ((b0 &&& 4) != 0) (m >>> 3) <;>
                        cases ha : decodeAddr ((b0 &&& 2) != 0) ((b0 &&& 1) != 0) m t <;>
                        simp only [hd, ha] at h
                      · simp at h
                      · simp at h
                      · simp at h
                      · rw [decodeAddr_append _ _ _ t b2 ha]; exact h
                  · simp [h41, h45, hx1] at h
              · simp [h41, h45, hop] at h
    · simp [hp1, hp2, hp3, hrex] at h

private theorem decodeLevStreamAux_mono {f1 f2 : Nat} {bs : List UInt8} {is : List LevInst}
    (hle : f1 ≤ f2) (h : decodeLevStreamAux f1 bs = some is) :
    decodeLevStreamAux f2 bs = some is := by
  induction f1 generalizing f2 bs is with
  | zero =>
    cases bs with
    | nil => cases f2 <;> simpa [decodeLevStreamAux] using h
    | cons _ _ => simp [decodeLevStreamAux] at h
  | succ f1 ih =>
    cases bs with
    | nil => cases f2 <;> simpa [decodeLevStreamAux] using h
    | cons b bs =>
      cases f2 with
      | zero => omega
      | succ f2 =>
        unfold decodeLevStreamAux at h ⊢
        cases hd : decodeLevPrefix (b :: bs) with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨inst, len⟩
          simp only [hd] at h ⊢
          split at h
          · rename_i hlen
            simp only [hlen, ↓reduceIte]
            cases hr : decodeLevStreamAux f1 ((b :: bs).drop len) with
            | none => simp [hr] at h
            | some rest =>
              simp only [hr] at h
              rw [ih (by omega) hr]
              exact h
          · cases h

theorem decodeLevStream_append (a b : List UInt8) {ia ib : List LevInst}
    (ha : decodeLevStream a = some ia) (hb : decodeLevStream b = some ib) :
    decodeLevStream (a ++ b) = some (ia ++ ib) := by
  unfold decodeLevStream at ha hb ⊢
  suffices gen : ∀ fuel (x : List UInt8) (ix : List LevInst),
      decodeLevStreamAux fuel x = some ix →
      decodeLevStreamAux (fuel + b.length) (x ++ b) = some (ix ++ ib) by
    have h1 := gen a.length a ia ha
    rwa [List.length_append]
  intro fuel
  induction fuel with
  | zero =>
    intro x ix hx
    cases x with
    | nil =>
      simp only [decodeLevStreamAux, Option.some.injEq] at hx
      subst hx
      simpa using hb
    | cons _ _ => simp [decodeLevStreamAux] at hx
  | succ f ih =>
    intro x ix hx
    cases x with
    | nil =>
      simp only [decodeLevStreamAux, Option.some.injEq] at hx
      subst hx
      simpa using decodeLevStreamAux_mono (Nat.le_add_left b.length (f + 1)) hb
    | cons c cs =>
      unfold decodeLevStreamAux at hx
      cases hd : decodeLevPrefix (c :: cs) with
      | none => simp [hd] at hx
      | some p =>
        rcases p with ⟨inst, len⟩
        simp only [hd] at hx
        split at hx
        · rename_i hlen
          have hlen1 : 0 < len ∧ len ≤ cs.length + 1 := by simpa using hlen
          cases hr : decodeLevStreamAux f ((c :: cs).drop len) with
          | none => simp [hr] at hx
          | some rest =>
            simp only [hr, Option.some.injEq] at hx
            subst hx
            have hd' : decodeLevPrefix ((c :: cs) ++ b) = some (inst, len) :=
              decodeLevPrefix_append (c :: cs) b hd
            have hdrop : ((c :: cs) ++ b).drop len = ((c :: cs).drop len) ++ b := by
              rw [List.drop_append]
              have hsub : len - (c :: cs).length = 0 := by simp; omega
              rw [hsub]; simp
            have hstep : f + 1 + b.length = (f + b.length) + 1 := by omega
            rw [hstep]
            simp only [List.cons_append]
            unfold decodeLevStreamAux
            simp only [List.cons_append] at hd' hdrop
            rw [hd']
            have hguard : (0 < len && len ≤ (cs ++ b).length + 1) = true := by
              simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
              omega
            simp only [hguard, ↓reduceIte, hdrop, ih ((c :: cs).drop len) rest hr, List.cons_append]
        · cases hx

/-- Factored per-fragment stream decode theorems (strictly shallow for 8 MiB `nanoda_bin`). -/
private theorem dec_frag00 : (decodeLevStream frag00_entry).map List.length = some 29 := rfl
private theorem dec_frag01 : (decodeLevStream frag01_w1_disp_sparse).map List.length = some 22 := rfl
private theorem dec_frag02 : (decodeLevStream frag02_w1_avx_pop).map List.length = some 29 := rfl
private theorem dec_frag03 : (decodeLevStream frag03_w1_loop).map List.length = some 31 := rfl
private theorem dec_frag04 : (decodeLevStream frag04_mw_zero).map List.length = some 26 := rfl
private theorem dec_frag05 : (decodeLevStream frag05_w4_pop_init).map List.length = some 39 := rfl
private theorem dec_frag06 : (decodeLevStream frag06_w4_row_adc).map List.length = some 22 := rfl
private theorem dec_frag07 : (decodeLevStream frag07_w4_word0).map List.length = some 18 := rfl
private theorem dec_frag08 : (decodeLevStream frag08_w4_word1).map List.length = some 22 := rfl
private theorem dec_frag09 : (decodeLevStream frag09_w4_word2).map List.length = some 22 := rfl
private theorem dec_frag10 : (decodeLevStream frag10_w4_word3_epi).map List.length = some 35 := rfl
private theorem dec_frag11 : (decodeLevStream frag11_gen_pop_st).map List.length = some 38 := rfl
private theorem dec_frag12 : (decodeLevStream frag12_gen_row_head).map List.length = some 26 := rfl
private theorem dec_frag13 : (decodeLevStream frag13_gen_loop4_adc).map List.length = some 20 := rfl
private theorem dec_frag14 : (decodeLevStream frag14_gen_loop4_w0).map List.length = some 24 := rfl
private theorem dec_frag15 : (decodeLevStream frag15_gen_loop4_w1).map List.length = some 25 := rfl
private theorem dec_frag16 : (decodeLevStream frag16_gen_loop4_w2).map List.length = some 25 := rfl
private theorem dec_frag17 : (decodeLevStream frag17_gen_loop4_w3).map List.length = some 31 := rfl
private theorem dec_frag18 : (decodeLevStream frag18_gen_tail).map List.length = some 40 := rfl
private theorem dec_frag19 : (decodeLevStream frag19_gen_score_epi).map List.length = some 17 := rfl

private theorem map_len_append {a b : List UInt8} {na nb : Nat}
    (ha : (decodeLevStream a).map List.length = some na)
    (hb : (decodeLevStream b).map List.length = some nb) :
    (decodeLevStream (a ++ b)).map List.length = some (na + nb) := by
  cases hda : decodeLevStream a with
  | none => simp [hda] at ha
  | some ia =>
    cases hdb : decodeLevStream b with
    | none => simp [hdb] at hb
    | some ib =>
      simp only [hda, Option.map_some, Option.some.injEq] at ha
      simp only [hdb, Option.map_some, Option.some.injEq] at hb
      rw [decodeLevStream_append a b hda hdb]
      simp [ha, hb]

/-- **Theorem (`levSuperoptBytes_decoded_inst_count`)**:
Every single byte of the 1,951-byte emitted machine image decodes cleanly with zero trailing
bytes into exactly 541 modelled x86-64 + BMI1 + AVX2-zero-init instructions. -/
theorem levSuperoptBytes_decoded_inst_count :
    (decodeLevStream levSuperoptBytes).map List.length = some 541 := by
  have h19 : (decodeLevStream (frag19_gen_score_epi ++ [])).map List.length = some 17 := by
    simpa using dec_frag19
  have h18 := map_len_append dec_frag18 h19
  have h17 := map_len_append dec_frag17 h18
  have h16 := map_len_append dec_frag16 h17
  have h15 := map_len_append dec_frag15 h16
  have h14 := map_len_append dec_frag14 h15
  have h13 := map_len_append dec_frag13 h14
  have h12 := map_len_append dec_frag12 h13
  have h11 := map_len_append dec_frag11 h12
  have h10 := map_len_append dec_frag10 h11
  have h09 := map_len_append dec_frag09 h10
  have h08 := map_len_append dec_frag08 h09
  have h07 := map_len_append dec_frag07 h08
  have h06 := map_len_append dec_frag06 h07
  have h05 := map_len_append dec_frag05 h06
  have h04 := map_len_append dec_frag04 h05
  have h03 := map_len_append dec_frag03 h04
  have h02 := map_len_append dec_frag02 h03
  have h01 := map_len_append dec_frag01 h02
  have h00 := map_len_append dec_frag00 h01
  change (decodeLevStream (frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++
    frag03_w1_loop ++ frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++
    frag07_w4_word0 ++ frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++
    frag11_gen_pop_st ++ frag12_gen_row_head ++ frag13_gen_loop4_adc ++
    frag14_gen_loop4_w0 ++ frag15_gen_loop4_w1 ++ frag16_gen_loop4_w2 ++
    frag17_gen_loop4_w3 ++ frag18_gen_tail ++ (frag19_gen_score_epi ++ []))).map List.length =
    some 541
  simpa only [List.append_assoc] using h00

/-- **Theorem (`levSuperoptBytes_decodes_all_1951_bytes`)**:
Full stream decode succeeds over the entire 1,951-byte image. -/
theorem levSuperoptBytes_decodes_all_1951_bytes :
    (decodeLevStream levSuperoptBytes).isSome = true := by
  have h := levSuperoptBytes_decoded_inst_count
  cases hds : decodeLevStream levSuperoptBytes with
  | none => simp [hds] at h
  | some _ => rfl

/-- Fail-closed decoder tamper negative controls. -/
theorem neg_tamper_andn_vex_rejected :
    decodeLevPrefix [0xc4, 0xc2, 0xb8, 0xf3, 0xeb] = none := rfl

theorem neg_tamper_vmovdqu_opcode_rejected :
    decodeLevPrefix [0xc4, 0xc1, 0x7e, 0x6f, 0x02] = none := rfl

theorem neg_truncated_stream_rejected :
    decodeLevStream [0xc4, 0xc2, 0xb8] = none := rfl

/-! ============================================================================
    SECTION 3: Faithful Operational Machine Semantics & System V ABI Invariants
    ============================================================================ -/

def evalAddr (regs : RegFile) (a : LevAddr) : W64 :=
  let baseV := regs a.base
  let idxV := match a.idx with
    | none => 0#64
    | some (r, sc) => regs r <<< sc
  baseV + idxV + a.disp

def evalLevCond (cc : LevCond) (f : X86Flags) : Bool :=
  match cc with
  | .e  => f.zf
  | .ne => !f.zf
  | .b  => f.cf
  | .ae => !f.cf
  | .a  => !f.cf && !f.zf

def writeZero32 (mem : Mem) (p : W64) : Mem :=
  let m1 := writeMem64Le mem p 0#64
  let m2 := writeMem64Le m1 (p + 8#64) 0#64
  let m3 := writeMem64Le m2 (p + 16#64) 0#64
  writeMem64Le m3 (p + 24#64) 0#64

structure LevState where
  regs : RegFile
  flags : X86Flags
  mem : Mem
  ymm0Zero : Bool
  vzeroupperClean : Bool
  pc : Nat

/-- System V AMD64 callee-saved register preservation (`rbx, rbp, r12..r15, rsp`). -/
def sysvCalleeSavedPreserved (r0 r1 : RegFile) : Prop :=
  r1 .rbx = r0 .rbx ∧ r1 .rbp = r0 .rbp ∧
  r1 .r12 = r0 .r12 ∧ r1 .r13 = r0 .r13 ∧
  r1 .r14 = r0 .r14 ∧ r1 .r15 = r0 .r15 ∧
  r1 .rsp = r0 .rsp

theorem sysvCalleeSavedPreserved_refl (r : RegFile) : sysvCalleeSavedPreserved r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sysvCalleeSavedPreserved_trans {r0 r1 r2 : RegFile}
    (h1 : sysvCalleeSavedPreserved r0 r1) (h2 : sysvCalleeSavedPreserved r1 r2) :
    sysvCalleeSavedPreserved r0 r2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

def flagsOfAdd (a b : W64) (cin : Bool) : X86Flags :=
  let res := a + b + NobleByteLev.inject cin
  { zf := res == 0#64
    cf := BitVec.carry 64 a b cin
    sf := res.getLsbD 63
    of_ := false }

def flagsOfLogic (res : W64) : X86Flags :=
  { zf := res == 0#64, cf := false, sf := res.getLsbD 63, of_ := false }

def execLevInst (inst : LevInst) (nextPc : Nat) (st : LevState) : Option LevState :=
  match inst with
  | .nop => some { st with pc := nextPc }
  | .ret => none -- handled as halting terminator by `execLev`
  | .push r =>
      let sp' := st.regs .rsp - 8#64
      let mem' := writeMem64Le st.mem sp' (st.regs r)
      some { st with regs := updateReg st.regs .rsp sp', mem := mem', pc := nextPc }
  | .pop r =>
      let sp := st.regs .rsp
      let v := readMem64Le st.mem sp
      let regs1 := updateReg st.regs .rsp (sp + 8#64)
      some { st with regs := updateReg regs1 r v, pc := nextPc }
  | .movRR dst src =>
      some { st with regs := updateReg st.regs dst (st.regs src), pc := nextPc }
  | .movImm32Z dst imm =>
      -- 32-bit immediate mov zero-extends to 64-bit and preserves ALL flags (incl. CF)!
      some { st with regs := updateReg st.regs dst (imm.zeroExtend 64), pc := nextPc }
  | .movImm32S dst imm =>
      some { st with regs := updateReg st.regs dst (imm.signExtend 64), pc := nextPc }
  | .xorZero r =>
      some { st with regs := updateReg st.regs r 0#64, flags := flagsOfLogic 0#64, pc := nextPc }
  | .load64 dst addr =>
      let v := readMem64Le st.mem (evalAddr st.regs addr)
      some { st with regs := updateReg st.regs dst v, pc := nextPc }
  | .store64 addr src =>
      let mem' := writeMem64Le st.mem (evalAddr st.regs addr) (st.regs src)
      some { st with mem := mem', pc := nextPc }
  | .movzxU8 dst addr =>
      let b : UInt8 := st.mem (evalAddr st.regs addr)
      some { st with regs := updateReg st.regs dst (BitVec.zeroExtend 64 b.toBitVec), pc := nextPc }
  | .lea dst addr =>
      some { st with regs := updateReg st.regs dst (evalAddr st.regs addr), pc := nextPc }
  | .orRMem dst addr =>
      let v := st.regs dst ||| readMem64Le st.mem (evalAddr st.regs addr)
      some { st with regs := updateReg st.regs dst v, flags := flagsOfLogic v, pc := nextPc }
  | .orMemR addr src =>
      let p := evalAddr st.regs addr
      let v := readMem64Le st.mem p ||| st.regs src
      some { st with mem := writeMem64Le st.mem p v, flags := flagsOfLogic v, pc := nextPc }
  | .aluRR op dst src =>
      let a := st.regs dst
      let b := st.regs src
      match op with
      | .add =>
          let res := a + b
          some { st with regs := updateReg st.regs dst res, flags := flagsOfAdd a b false, pc := nextPc }
      | .adc =>
          let res := a + b + NobleByteLev.inject st.flags.cf
          some { st with regs := updateReg st.regs dst res, flags := flagsOfAdd a b st.flags.cf, pc := nextPc }
      | .or_ =>
          let res := a ||| b
          some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
      | .and_ =>
          let res := a &&& b
          some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
      | .sub =>
          let res := a - b
          some { st with regs := updateReg st.regs dst res, flags := flagsOfSub a b, pc := nextPc }
      | .xor_ =>
          let res := a ^^^ b
          some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
  | .cmpRR lhs rhs =>
      some { st with flags := flagsOfSub (st.regs lhs) (st.regs rhs), pc := nextPc }
  | .testRR lhs rhs =>
      some { st with flags := flagsOfTest (st.regs lhs &&& st.regs rhs), pc := nextPc }
  | .aluRI8 op dst imm =>
      let a := st.regs dst
      let b := imm.signExtend 64
      match op with
      | .add =>
          some { st with regs := updateReg st.regs dst (a + b), flags := flagsOfAdd a b false, pc := nextPc }
      | .adc =>
          let res := a + b + NobleByteLev.inject st.flags.cf
          some { st with regs := updateReg st.regs dst res, flags := flagsOfAdd a b st.flags.cf, pc := nextPc }
      | .sbb =>
          let cin := NobleByteLev.inject st.flags.cf
          let res := a - b - cin
          let cf' := decide (a.toNat < b.toNat + st.flags.cf.toNat)
          some { st with regs := updateReg st.regs dst res,
                         flags := { zf := res == 0#64, cf := cf', sf := res.getLsbD 63, of_ := false },
                         pc := nextPc }
      | .and_ =>
          let res := a &&& b
          some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
      | .sub =>
          some { st with regs := updateReg st.regs dst (a - b), flags := flagsOfSub a b, pc := nextPc }
  | .cmpRI8 lhs imm =>
      some { st with flags := flagsOfSub (st.regs lhs) (imm.signExtend 64), pc := nextPc }
  | .addRI32 dst imm =>
      let a := st.regs dst
      let b := imm.signExtend 64
      some { st with regs := updateReg st.regs dst (a + b), flags := flagsOfAdd a b false, pc := nextPc }
  | .notR dst =>
      -- x86 `not` does not affect flags.
      some { st with regs := updateReg st.regs dst (~~~(st.regs dst)), pc := nextPc }
  | .incR dst =>
      let res := st.regs dst + 1#64
      some { st with regs := updateReg st.regs dst res,
                     flags := { st.flags with zf := res == 0#64, sf := res.getLsbD 63 },
                     pc := nextPc }
  | .decR dst =>
      let res := st.regs dst - 1#64
      some { st with regs := updateReg st.regs dst res,
                     flags := { st.flags with zf := res == 0#64, sf := res.getLsbD 63 },
                     pc := nextPc }
  | .shlRI8 dst imm =>
      let res := st.regs dst <<< (imm.toNat % 64)
      some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
  | .shrRI8 dst imm =>
      let res := st.regs dst >>> (imm.toNat % 64)
      some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
  | .imulRR dst src =>
      let res := st.regs dst * st.regs src
      some { st with regs := updateReg st.regs dst res, pc := nextPc }
  | .btRR val bitIdx =>
      let bit := (st.regs val).getLsbD ((st.regs bitIdx).toNat % 64)
      some { st with flags := { st.flags with cf := bit }, pc := nextPc }
  | .btRI8 val imm =>
      let bit := (st.regs val).getLsbD (imm.toNat % 64)
      some { st with flags := { st.flags with cf := bit }, pc := nextPc }
  | .andn dst src1 src2 =>
      let res := (~~~(st.regs src1)) &&& (st.regs src2)
      some { st with regs := updateReg st.regs dst res, flags := flagsOfLogic res, pc := nextPc }
  | .vpxorYmm0Zero =>
      some { st with ymm0Zero := true, vzeroupperClean := false, pc := nextPc }
  | .vmovdquStoreYmm0 base disp =>
      if st.ymm0Zero then
        let p := st.regs base + disp
        some { st with mem := writeZero32 st.mem p, pc := nextPc }
      else none
  | .vzeroupper =>
      some { st with vzeroupperClean := true, pc := nextPc }
  | .jmpRel32 rel =>
      match applyRel32 nextPc rel with
      | some tgt => some { st with pc := tgt }
      | none => none
  | .jccRel32 cc rel =>
      if evalLevCond cc st.flags then
        match applyRel32 nextPc rel with
        | some tgt => some { st with pc := tgt }
        | none => none
      else some { st with pc := nextPc }

def stepLev (code : List UInt8) (st : LevState) : Option LevState :=
  match decodeLevAt code st.pc with
  | none => none
  | some (inst, len) => execLevInst inst (st.pc + len) st

def execLevN (code : List UInt8) : Nat → LevState → Option LevState
  | 0, st => some st
  | k + 1, st =>
      match stepLev code st with
      | none => none
      | some st' => execLevN code k st'

def execLev (code : List UInt8) : Nat → LevState → Option LevState
  | 0, _ => none
  | k + 1, st =>
      match decodeLevAt code st.pc with
      | none => none
      | some (.ret, _) => some st
      | some (inst, len) =>
          match execLevInst inst (st.pc + len) st with
          | none => none
          | some st' => execLev code k st'

theorem execLevN_append (code : List UInt8) (k1 k2 : Nat) {s0 s1 s2 : LevState}
    (h1 : execLevN code k1 s0 = some s1) (h2 : execLevN code k2 s1 = some s2) :
    execLevN code (k1 + k2) s0 = some s2 := by
  induction k1 generalizing s0 with
  | zero => simp only [execLevN, Option.some.injEq] at h1; subst h1; simpa using h2
  | succ k1 ih =>
    simp only [Nat.succ_add, execLevN] at h1 ⊢
    cases hs : stepLev code s0 with
    | none => simp [hs] at h1
    | some s' => simp only [hs] at h1; exact ih h1

theorem execLevN_then_execLev (code : List UInt8) (k1 k2 : Nat) {s0 s1 sFin : LevState}
    (h1 : execLevN code k1 s0 = some s1) (h2 : execLev code k2 s1 = some sFin) :
    execLev code (k1 + k2) s0 = some sFin := by
  induction k1 generalizing s0 with
  | zero => simp only [execLevN, Option.some.injEq] at h1; subst h1; simpa using h2
  | succ k1 ih =>
    simp only [Nat.succ_add, execLevN, stepLev] at h1 ⊢
    unfold execLev
    cases hd : decodeLevAt code s0.pc with
    | none => simp [hd] at h1
    | some p =>
      rcases p with ⟨inst, len⟩
      simp only [hd] at h1 ⊢
      have hne : inst ≠ .ret := by
        intro hr; subst hr; simp [execLevInst] at h1
      cases he : execLevInst inst (s0.pc + len) s0 with
      | none => simp [he] at h1
      | some s' =>
        simp only [he] at h1
        have hstep := ih h1
        cases inst with
        | ret => exact False.elim (hne rfl)
        | _ => simpa only [he] using hstep

/-! ============================================================================
    SECTION 4: Universally Quantified Myers BMI1, Hardware `adc` Carry,
               4-Word Register-Resident, and Multi-Word Soundness Theorems
    ============================================================================ -/

/-- BMI1 `andn` algebraic identity 1: `~v & (~pv & ~eq) = ~(((v ^ pv) | eq) | pv)`. -/
theorem bmi1_not_xh_or_vp (eq pv v : W64) :
    (~~~v) &&& ((~~~pv) &&& (~~~eq)) = ~~~((((v ^^^ pv) ||| eq) ||| pv)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases eq.getLsbD i <;> cases pv.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- BMI1 `andn` algebraic identity 2: `(~v & pv) | (eq & pv) = pv & ((v ^ pv) | eq)`. -/
theorem bmi1_mh_via_andn (eq pv v : W64) :
    ((~~~v) &&& pv) ||| (eq &&& pv) = pv &&& ((v ^^^ pv) ||| eq) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases eq.getLsbD i <;> cases pv.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- BMI1 `xor`+`andn` register-sparing identity 1: `~(pv ^ xh) & xh = pv & xh`. -/
theorem bmi1_xor_andn_mh (pv xh : W64) :
    (~~~(pv ^^^ xh)) &&& xh = pv &&& xh := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases pv.getLsbD i <;> cases xh.getLsbD i <;> rfl

/-- BMI1 `xor`+`andn` register-sparing identity 2: `(pv ^ xh) | (pv & xh) = pv | xh`. -/
theorem bmi1_xor_andn_or (pv xh : W64) :
    (pv ^^^ xh) ||| (pv &&& xh) = pv ||| xh := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  cases pv.getLsbD i <;> cases xh.getLsbD i <;> rfl

/-- BMI1 `andn` De Morgan identity: `~sp & ~xv = ~(sp | xv)`. -/
theorem bmi1_not_sp_or_xv (sp xv : W64) :
    (~~~sp) &&& (~~~xv) = ~~~(sp ||| xv) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases sp.getLsbD i <;> cases xv.getLsbD i <;> rfl

/-- BMI1 `andn` De Morgan identity for `~xv = ~vn & ~eq`. -/
theorem bmi1_not_xv (eq vn : W64) :
    (~~~vn) &&& (~~~eq) = ~~~(eq ||| vn) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases eq.getLsbD i <;> cases vn.getLsbD i <;> rfl

/-- LEA `a + a` equals `a <<< 1` and `a + a + 1` equals `(a <<< 1) ||| 1`. -/
theorem lea_double_eq_shl1 (a : W64) : a + a = a <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft]
  omega

theorem lea_double_plus1_eq_shiftIn (a : W64) :
    a + a + 1#64 = NobleByteLev.shiftIn a true 0 := by
  rw [lea_double_eq_shl1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [NobleByteLev.shiftIn, NobleByteLev.inject, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool]
  have hc : ∀ k, BitVec.carry k (a <<< 1) 1#64 false = false := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih]
      cases k <;> simp [BitVec.getLsbD_shiftLeft]
  rw [BitVec.getLsbD_add hi, hc i]
  cases i <;> simp [BitVec.getLsbD_shiftLeft]

/-- Hardware `adc (eq & pv) pv cin` produces the exact Myers horizontal sum AND hardware carry
    flag equal to `mh.getLsbD 63` (reusing `NobleByteLev.carryOut_exact` and `carryOut_eq_mh`!). -/
theorem adc_carry_eq_myers_mh63 (v : NobleByteLev.Plane) (eq : W64) (cin : Bool) :
    BitVec.carry 64 (eq &&& v.p) v.p cin = (NobleByteLev.horizontal v eq cin).m.getLsbD 63 := by
  rw [← NobleByteLev.carryOut_exact, NobleByteLev.carryOut_eq_mh]

/-- Shift-left + OR with 0/1 carry bit equals `NobleByteLev.shiftIn`. -/
theorem shl1_or_carry_eq_shiftIn (w : W64) (c : Bool) :
    (w + w) ||| NobleByteLev.inject c = NobleByteLev.shiftIn w c 0 := by
  rw [lea_double_eq_shl1]
  simp [NobleByteLev.shiftIn]

/-- Pure 1-word BMI1 step model matching the exact instructions of `frag03_w1_loop`. -/
def bmi1Word1Step (eq vp vn : W64) : W64 × W64 × W64 × W64 :=
  let neq := ~~~eq
  let t := eq &&& vp
  let nvpNeq := (~~~vp) &&& neq
  let xv := eq ||| vn
  let nxv := (~~~vn) &&& neq
  let u := t + vp
  let nh := (~~~u) &&& nvpNeq
  let mha := (~~~u) &&& vp
  let ph := nh ||| vn
  let mh := mha ||| t
  let sp := ph + ph + 1#64
  let sm := mh + mh
  let vn' := sp &&& xv
  let nSpXv := (~~~sp) &&& nxv
  let vp' := sm ||| nSpXv
  (vp', vn', ph, mh)

/-- **Theorem (`myers_word1_bmi1_eq_noble`)**:
For ALL 64-bit words `eq, vp, vn`, the superoptimized BMI1 1-word Myers step computes the
EXACT same `(vp', vn', ph, mh)` as `NobleByteLev.horizontal` and `NobleByteLev.vertical`
(with `pad = 0`, `c = NobleByteLev.first`). -/
theorem myers_word1_bmi1_eq_noble (eq vp vn : W64) :
    let h := NobleByteLev.horizontal ⟨vp, vn⟩ eq false
    let next := NobleByteLev.vertical ⟨vp, vn⟩ h eq NobleByteLev.first 0
    bmi1Word1Step eq vp vn = (next.p, next.m, h.p, h.m) := by
  dsimp only [bmi1Word1Step, NobleByteLev.horizontal, NobleByteLev.vertical, NobleByteLev.first,
    NobleByteLev.inject]
  have hzero : (eq &&& vp) + vp + BitVec.setWidth 64 (BitVec.ofBool false) = (eq &&& vp) + vp := by
    simp
  rw [hzero]
  have hph : ((~~~((eq &&& vp) + vp) &&& (~~~vp &&& ~~~eq)) ||| vn) =
      vn ||| ~~~(vp ||| ((((eq &&& vp) + vp) ^^^ vp) ||| eq)) := by
    rw [bmi1_not_xh_or_vp, BitVec.or_comm]
    congr 2
    exact BitVec.or_comm _ _
  have hmh : ((~~~((eq &&& vp) + vp) &&& vp) ||| (eq &&& vp)) =
      vp &&& ((((eq &&& vp) + vp) ^^^ vp) ||| eq) :=
    bmi1_mh_via_andn eq vp ((eq &&& vp) + vp)
  rw [hph, hmh, lea_double_plus1_eq_shiftIn]
  have hsm : (vp &&& ((((eq &&& vp) + vp) ^^^ vp) ||| eq)) +
      (vp &&& ((((eq &&& vp) + vp) ^^^ vp) ||| eq)) =
      NobleByteLev.shiftIn (vp &&& ((((eq &&& vp) + vp) ^^^ vp) ||| eq)) false 0 := by
    rw [lea_double_eq_shl1]
    simp [NobleByteLev.shiftIn, NobleByteLev.inject]
  rw [hsm, bmi1_not_xv, bmi1_not_sp_or_xv]
  have hcomm : (NobleByteLev.shiftIn (vn ||| ~~~(vp ||| ((((eq &&& vp) + vp) ^^^ vp) ||| eq))) true 0 |||
      (eq ||| vn)) =
      ((eq ||| vn) ||| NobleByteLev.shiftIn (vn ||| ~~~(vp ||| ((((eq &&& vp) + vp) ^^^ vp) ||| eq))) true 0) :=
    BitVec.or_comm _ _
  rw [hcomm]

/-- Pure word step for our multi-word hardware-carry + BMI1 path (used in both `W = 4`
    register-resident and general `W ≥ 2` 4-word unrolled + tail loops). -/
def superoptMultiWordStep (eq pv mv : W64) (phc mhc : Bool) :
    NobleByteLev.Plane × NobleByteLev.Plane × NobleByteLev.Edge :=
  let t := eq &&& pv
  let v := t + pv + NobleByteLev.inject mhc
  let xh := (v ^^^ pv) ||| eq
  let ph := mv ||| ~~~(pv ||| xh)
  let mh := pv &&& xh
  let xv := eq ||| mv
  let sp := (ph + ph) ||| NobleByteLev.inject phc
  let sm := (mh + mh) ||| NobleByteLev.inject mhc
  let pv' := sm ||| ((~~~sp) &&& (~~~xv))
  let mv' := sp &&& xv
  (⟨pv', mv'⟩, ⟨ph, mh⟩, ⟨ph.getLsbD 63, BitVec.carry 64 t pv mhc⟩)

/-- **Theorem (`superoptMultiWordStep_eq_noble`)**:
For ALL `eq, pv, mv, phc, mhc`, `superoptMultiWordStep` agrees bit-for-bit with
`NobleByteLev.horizontal`, `NobleByteLev.vertical`, and the 64-bit block carry edge
`⟨h.p.getLsbD 63, carryOut (eq &&& pv) pv mhc⟩`. -/
theorem superoptMultiWordStep_eq_noble (eq pv mv : W64) (c : NobleByteLev.Edge) :
    let h := NobleByteLev.horizontal ⟨pv, mv⟩ eq c.m
    let next := NobleByteLev.vertical ⟨pv, mv⟩ h eq c 0
    superoptMultiWordStep eq pv mv c.p c.m =
      (next, h, ⟨h.p.getLsbD 63, NobleByteLev.carryOut (eq &&& pv) pv c.m⟩) := by
  dsimp only [superoptMultiWordStep, NobleByteLev.horizontal, NobleByteLev.vertical]
  rw [shl1_or_carry_eq_shiftIn, shl1_or_carry_eq_shiftIn, bmi1_not_sp_or_xv,
      BitVec.or_comm (NobleByteLev.shiftIn _ c.p 0), NobleByteLev.carryOut_exact]

/-- Pure 4-word chained-`adc` hardware carry step matching `frag06..frag10` (`W == 4`) and
    `frag13..frag17` (general 4-word unrolled loop). -/
def superopt4WordChainedStep
    (eq0 eq1 eq2 eq3 : W64)
    (s0 s1 s2 s3 : NobleByteLev.Plane)
    (cin : NobleByteLev.Edge) :
    (NobleByteLev.Plane × NobleByteLev.Plane × NobleByteLev.Plane × NobleByteLev.Plane) ×
    NobleByteLev.Plane × NobleByteLev.Edge :=
  -- Hardware 4-word back-to-back `add/adc/adc/adc` carry chain:
  let c1m := BitVec.carry 64 (eq0 &&& s0.p) s0.p cin.m
  let c2m := BitVec.carry 64 (eq1 &&& s1.p) s1.p c1m
  let c3m := BitVec.carry 64 (eq2 &&& s2.p) s2.p c2m
  let c4m := BitVec.carry 64 (eq3 &&& s3.p) s3.p c3m
  let (n0, h0, e1) := superoptMultiWordStep eq0 s0.p s0.m cin.p cin.m
  let (n1, h1, e2) := superoptMultiWordStep eq1 s1.p s1.m e1.p c1m
  let (n2, h2, e3) := superoptMultiWordStep eq2 s2.p s2.m e2.p c2m
  let (n3, h3, e4) := superoptMultiWordStep eq3 s3.p s3.m e3.p c3m
  ((n0, n1, n2, n3), h3, ⟨e4.p, c4m⟩)

/-- **Theorem (`myers_4word_adc_chain_eq_advance`)**:
For ANY 4 consecutive blocks `r0, r1, r2, r3` (where `r0, r1, r2` are full 64-byte blocks with
`pad = 0` and `r3` has `0 < r3.x.length ≤ 64`, `pad = 0`), any text byte `b : UInt8`, and any
incoming edge `cin`, the 4-word chained-`adc` superoptimized step produces the EXACT same
4 updated planes as `NobleByteLev.advance b [r0, r1, r2, r3] cin`, and `h3` at bit
`r3.x.length - 1` produces the exact outgoing score edge! -/
theorem myers_4word_adc_chain_eq_advance
    (r0 r1 r2 r3 : NobleByteLev.Block) (b : UInt8) (cin : NobleByteLev.Edge)
    (hp0 : r0.pad = 0) (hl0 : r0.x.length = 64)
    (hp1 : r1.pad = 0) (hl1 : r1.x.length = 64)
    (hp2 : r2.pad = 0) (hl2 : r2.x.length = 64)
    (hp3 : r3.pad = 0) (hl3pos : 0 < r3.x.length) (hl3le : r3.x.length ≤ 64) :
    let res := superopt4WordChainedStep
      (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
      (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b)
      r0.v r1.v r2.v r3.v cin
    let adv := NobleByteLev.advance b [r0, r1, r2, r3] cin
    adv.1 = [{r0 with v := res.1.1}, {r1 with v := res.1.2.1},
             {r2 with v := res.1.2.2.1}, {r3 with v := res.1.2.2.2}] ∧
    (if r3.x.length = 64 then res.2.2 else NobleByteLev.bits res.2.1 (r3.x.length - 1)) = adv.2 := by
  have h0 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r0 b) r0.v.p r0.v.m cin
  have h1 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r1 b) r1.v.p r1.v.m
    ⟨(NobleByteLev.horizontal r0.v (NobleByteLev.mask r0 b) cin.m).p.getLsbD 63,
     NobleByteLev.carryOut (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m⟩
  have h2 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r2 b) r2.v.p r2.v.m
    ⟨(NobleByteLev.horizontal r1.v (NobleByteLev.mask r1 b)
        (NobleByteLev.carryOut (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m)).p.getLsbD 63,
     NobleByteLev.carryOut (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
       (NobleByteLev.carryOut (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m)⟩
  have h3 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r3 b) r3.v.p r3.v.m
    ⟨(NobleByteLev.horizontal r2.v (NobleByteLev.mask r2 b)
        (NobleByteLev.carryOut (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
          (NobleByteLev.carryOut (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m))).p.getLsbD 63,
     NobleByteLev.carryOut (NobleByteLev.mask r2 b &&& r2.v.p) r2.v.p
       (NobleByteLev.carryOut (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
         (NobleByteLev.carryOut (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m))⟩
  dsimp only [superopt4WordChainedStep, NobleByteLev.advance, NobleByteLev.update]
  simp only [hp0, hl0, hp1, hl1, hp2, hl2, hp3, ↓reduceIte,
    ← NobleByteLev.carryOut_exact] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]
  refine ⟨rfl, ?_⟩
  split
  · rfl
  · rename_i hne
    have hinc : ∀ (h : NobleByteLev.Plane) (c : NobleByteLev.Edge) (k : Nat),
        0 < k → NobleByteLev.incoming h c 0 k = NobleByteLev.bits h (k - 1) := by
      intro h c k hk
      cases k with
      | zero => omega
      | succ k' => simp [NobleByteLev.incoming]
    exact (hinc _ _ _ hl3pos).symm

/-- Multi-word 4-unrolled + 1-word tail sweep matching our general `W ≥ 2` kernel. -/
def superoptSweepRow (b : UInt8) : List NobleByteLev.Block → NobleByteLev.Edge →
    List NobleByteLev.Block × NobleByteLev.Plane × NobleByteLev.Edge
  | [], cin => ([], ⟨0#64, 0#64⟩, cin)
  | [r0, r1, r2, r3], cin =>
      let res := superopt4WordChainedStep
        (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
        (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b)
        r0.v r1.v r2.v r3.v cin
      ([{r0 with v := res.1.1}, {r1 with v := res.1.2.1},
        {r2 with v := res.1.2.2.1}, {r3 with v := res.1.2.2.2}], res.2.1, res.2.2)
  | r0 :: r1 :: r2 :: r3 :: r4 :: rs, cin =>
      let res := superopt4WordChainedStep
        (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
        (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b)
        r0.v r1.v r2.v r3.v cin
      let tail := superoptSweepRow b (r4 :: rs) res.2.2
      ({r0 with v := res.1.1} :: {r1 with v := res.1.2.1} ::
       {r2 with v := res.1.2.2.1} :: {r3 with v := res.1.2.2.2} :: tail.1,
       tail.2.1, tail.2.2)
  | [r], cin =>
      let (v', h, out) := superoptMultiWordStep (NobleByteLev.mask r b) r.v.p r.v.m cin.p cin.m
      ([{r with v := v'}], h, out)
  | r :: r' :: rs, cin =>
      let (v', _, out) := superoptMultiWordStep (NobleByteLev.mask r b) r.v.p r.v.m cin.p cin.m
      let tail := superoptSweepRow b (r' :: rs) out
      ({r with v := v'} :: tail.1, tail.2.1, tail.2.2)

/-- Predicate stating that every non-last block is full (`len = 64, pad = 0`) and the last
    block has `0 < len ≤ 64, pad = 0`. -/
def WfMultiBlocks : List NobleByteLev.Block → Prop
  | [] => True
  | [r] => r.pad = 0 ∧ 0 < r.x.length ∧ r.x.length ≤ 64
  | r :: r' :: rs => r.pad = 0 ∧ r.x.length = 64 ∧ WfMultiBlocks (r' :: rs)

theorem wfMultiBlocks_splitWords (n : Nat) (x : Bytes) :
    WfMultiBlocks (NobleByteLev.splitWords n x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    unfold NobleByteLev.splitWords
    split
    · trivial
    · rename_i hne
      have hxpos : 0 < x.length := List.length_pos_iff.mpr (by simpa using hne)
      cases hrest : NobleByteLev.splitWords n (x.drop 64) with
      | nil =>
        have hle : x.length ≤ 64 ∨ n = 0 := by
          cases n with
          | zero => right; rfl
          | succ n' =>
            left
            unfold NobleByteLev.splitWords at hrest
            split at hrest
            · rename_i hd; simp [List.isEmpty_iff] at hd; omega
            · cases hrest
        -- Note: splitWords is called with fuel = (x.length + 63)/64 so n = 0 is impossible when x ≠ []
        -- For arbitrary n, check take 64 length ≤ 64 and > 0.
        exact ⟨rfl, by simp only [NobleByteLev.seed, List.length_take]; omega,
          by simp only [NobleByteLev.seed, List.length_take]; omega⟩
      | cons r' rs =>
        have hge : 64 ≤ x.length := by
          cases n with
          | zero => simp [NobleByteLev.splitWords] at hrest
          | succ n' =>
            unfold NobleByteLev.splitWords at hrest
            split at hrest
            · cases hrest
            · rename_i hd; simp [List.isEmpty_iff] at hd; omega
        have ih' := ih (x.drop 64)
        rw [hrest] at ih'
        exact ⟨rfl, by simp only [NobleByteLev.seed, List.length_take]; omega, ih'⟩

/-- Extract the score delta from the last word's horizontal plane at bit `(m - 1) % 64`. -/
def scoreEdgeOfLast (h : NobleByteLev.Plane) (lastLen : Nat) : NobleByteLev.Edge :=
  NobleByteLev.bits h (lastLen - 1)

/-- **Theorem (`superoptSweepRow_eq_advance`)**:
For EVERY well-formed non-empty block list `rs` (covering ALL `W ≥ 1`, including `W = 1`,
`W = 2, 3`, `W = 4`, and `W = 16` for `1024×1024`!), our 4-word unrolled chained-`adc` +
1-word tail sweep produces the EXACT same updated block list AND score edge as
`NobleByteLev.advance b rs cin`! -/
theorem superoptSweepRow_eq_advance (b : UInt8) (rs : List NobleByteLev.Block)
    (cin : NobleByteLev.Edge) (hne : rs ≠ []) (hwf : WfMultiBlocks rs) :
    let sw := superoptSweepRow b rs cin
    let adv := NobleByteLev.advance b rs cin
    let lastLen := (rs.getLast hne).x.length
    sw.1 = adv.1 ∧ scoreEdgeOfLast sw.2.1 lastLen = adv.2 := by
  induction hlen : rs.length using Nat.strongRecOn generalizing rs cin with
  | _ k ih =>
    match hrs : rs with
    | [] => contradiction
    | [r0, r1, r2, r3] =>
      subst hrs
      obtain ⟨hp0, hl0, hp1, hl1, hp2, hl2, hp3, hl3p, hl3le⟩ := hwf
      have h4 := myers_4word_adc_chain_eq_advance r0 r1 r2 r3 b cin hp0 hl0 hp1 hl1 hp2 hl2 hp3 hl3p hl3le
      dsimp only [superoptSweepRow] at h4 ⊢
      refine ⟨h4.1.symm, ?_⟩
      have hlast : ([r0, r1, r2, r3].getLast hne).x.length = r3.x.length := rfl
      rw [hlast]
      by_cases h64 : r3.x.length = 64
      · have h4e := h4.2
        simp only [h64, ↓reduceIte] at h4e
        rw [← h4e]
        dsimp only [superopt4WordChainedStep, scoreEdgeOfLast, NobleByteLev.bits]
        simp only [h64, Nat.reduceSub]
        have hc := adc_carry_eq_myers_mh63 r3.v (NobleByteLev.mask r3 b)
          (BitVec.carry 64 (NobleByteLev.mask r2 b &&& r2.v.p) r2.v.p
            (BitVec.carry 64 (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
              (BitVec.carry 64 (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m)))
        have hm0 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r0 b) r0.v.p r0.v.m cin
        have hm1 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r1 b) r1.v.p r1.v.m
          ⟨(NobleByteLev.horizontal r0.v (NobleByteLev.mask r0 b) cin.m).p.getLsbD 63,
           BitVec.carry 64 (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m⟩
        have hm2 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r2 b) r2.v.p r2.v.m
          ⟨(NobleByteLev.horizontal r1.v (NobleByteLev.mask r1 b)
              (BitVec.carry 64 (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m)).p.getLsbD 63,
           BitVec.carry 64 (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
             (BitVec.carry 64 (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m)⟩
        have hm3 := superoptMultiWordStep_eq_noble (NobleByteLev.mask r3 b) r3.v.p r3.v.m
          ⟨(NobleByteLev.horizontal r2.v (NobleByteLev.mask r2 b)
              (BitVec.carry 64 (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
                (BitVec.carry 64 (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m))).p.getLsbD 63,
           BitVec.carry 64 (NobleByteLev.mask r2 b &&& r2.v.p) r2.v.p
             (BitVec.carry 64 (NobleByteLev.mask r1 b &&& r1.v.p) r1.v.p
               (BitVec.carry 64 (NobleByteLev.mask r0 b &&& r0.v.p) r0.v.p cin.m))⟩
        simp only [NobleByteLev.carryOut_exact] at hm0 hm1 hm2 hm3
        rw [hm0, hm1, hm2, hm3]
        simp only [hc]
      · have h4e := h4.2
        simp only [h64, ↓reduceIte] at h4e
        exact h4e
    | r0 :: r1 :: r2 :: r3 :: r4 :: rs' =>
      subst hrs
      obtain ⟨hp0, hl0, hp1, hl1, hp2, hl2, hp3, hl3, hwf'⟩ := hwf
      have h4 := myers_4word_adc_chain_eq_advance r0 r1 r2 r3 b cin hp0 hl0 hp1 hl1 hp2 hl2 hp3 (by omega) (by omega)
      have h4e : (superopt4WordChainedStep (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
          (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b) r0.v r1.v r2.v r3.v cin).2.2 =
          (NobleByteLev.advance b [r0, r1, r2, r3] cin).2 := by
        simpa [hl3] using h4.2
      have hrec := ih (r4 :: rs').length (by simp at hlen ⊢; omega) (r4 :: rs')
        (superopt4WordChainedStep (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
          (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b) r0.v r1.v r2.v r3.v cin).2.2
        (by simp) hwf' rfl
      have hadv : NobleByteLev.advance b (r0 :: r1 :: r2 :: r3 :: r4 :: rs') cin =
          let p := NobleByteLev.advance b [r0, r1, r2, r3] cin
          let q := NobleByteLev.advance b (r4 :: rs') p.2
          (p.1 ++ q.1, q.2) := by
        simp [NobleByteLev.advance]
      dsimp only [superoptSweepRow] at hrec ⊢
      rw [hadv]
      dsimp only
      have h41 : (NobleByteLev.advance b [r0, r1, r2, r3] cin).1 =
          [{r0 with v := (superopt4WordChainedStep (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
              (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b) r0.v r1.v r2.v r3.v cin).1.1},
           {r1 with v := (superopt4WordChainedStep (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
              (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b) r0.v r1.v r2.v r3.v cin).1.2.1},
           {r2 with v := (superopt4WordChainedStep (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
              (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b) r0.v r1.v r2.v r3.v cin).1.2.2.1},
           {r3 with v := (superopt4WordChainedStep (NobleByteLev.mask r0 b) (NobleByteLev.mask r1 b)
              (NobleByteLev.mask r2 b) (NobleByteLev.mask r3 b) r0.v r1.v r2.v r3.v cin).1.2.2.2}] := h4.1
      rw [h41, ← h4e]
      simp only [List.cons_append, List.nil_append]
      exact ⟨by rw [hrec.1], hrec.2⟩
    | [r] =>
      subst hrs
      obtain ⟨hp, hpos, hle⟩ := hwf
      have hm := superoptMultiWordStep_eq_noble (NobleByteLev.mask r b) r.v.p r.v.m cin
      dsimp only [superoptSweepRow, NobleByteLev.advance, NobleByteLev.update, scoreEdgeOfLast]
      rw [hm]
      refine ⟨by simp [hp], ?_⟩
      by_cases h64 : r.x.length = 64
      · simp only [List.getLast_singleton, h64, ↓reduceIte, Nat.reduceSub, NobleByteLev.bits,
          NobleByteLev.carryOut_eq_mh]
      · simp only [hp, h64, ↓reduceIte]
        have hinc : ∀ (h : NobleByteLev.Plane) (c : NobleByteLev.Edge) (k : Nat),
            0 < k → NobleByteLev.incoming h c 0 k = NobleByteLev.bits h (k - 1) := by
          intro h c k hk
          cases k with
          | zero => omega
          | succ k' => simp [NobleByteLev.incoming]
        exact (hinc _ _ _ hpos).symm
    | [r0, r1] =>
      subst hrs
      obtain ⟨hp0, hl0, hwf'⟩ := hwf
      have hm := superoptMultiWordStep_eq_noble (NobleByteLev.mask r0 b) r0.v.p r0.v.m cin
      have hrec := ih [r1].length (by simp at hlen ⊢; omega) [r1]
        (superoptMultiWordStep (NobleByteLev.mask r0 b) r0.v.p r0.v.m cin.p cin.m).2.2
        (by simp) hwf' rfl
      dsimp only [superoptSweepRow, NobleByteLev.advance, NobleByteLev.update] at hrec ⊢
      rw [hm] at hrec ⊢
      simp only [hp0, hl0, ↓reduceIte] at hrec ⊢
      exact ⟨by rw [hrec.1], hrec.2⟩
    | [r0, r1, r2] =>
      subst hrs
      obtain ⟨hp0, hl0, hwf'⟩ := hwf
      have hm := superoptMultiWordStep_eq_noble (NobleByteLev.mask r0 b) r0.v.p r0.v.m cin
      have hrec := ih [r1, r2].length (by simp at hlen ⊢; omega) [r1, r2]
        (superoptMultiWordStep (NobleByteLev.mask r0 b) r0.v.p r0.v.m cin.p cin.m).2.2
        (by simp) hwf' rfl
      dsimp only [superoptSweepRow, NobleByteLev.advance, NobleByteLev.update] at hrec ⊢
      rw [hm] at hrec ⊢
      simp only [hp0, hl0, ↓reduceIte] at hrec ⊢
      exact ⟨by rw [hrec.1], hrec.2⟩

/-- Full superoptimized multi-row driver using `superoptSweepRow` (4-word unrolled + tail). -/
def superoptScoreRows (lastLen : Nat) : Bytes → List NobleByteLev.Block → Nat → Nat
  | [], _, score => score
  | b :: ys, rs, score =>
      let sw := superoptSweepRow b rs NobleByteLev.first
      let e := scoreEdgeOfLast sw.2.1 lastLen
      superoptScoreRows lastLen ys sw.1 (score + e.p.toNat - e.m.toNat)

/-- **Theorem (`superoptScoreRows_eq_D`)**:
For EVERY non-empty pattern `x` and arbitrary text `y` (`0 < x.length`), running our
superoptimized multi-word 4-unrolled + tail sweep over `splitWords ((x.length+63)/64) x`
computes the EXACT mathematical unit-cost Levenshtein distance `NobleByteLev.D x y`
(establishing `NobleByteLev.Optimal x y` AND exact equality with `NobleByteLev.Packed.distance`
and `NobleByteLev.Blocks.distance`)! -/
theorem superoptScoreRows_eq_D (x y : Bytes) (hx : 0 < x.length) :
    let init := NobleByteLev.splitWords ((x.length + 63) / 64) x
    let lastLen := (x.length - 1) % 64 + 1
    superoptScoreRows lastLen y init x.length = NobleByteLev.D x y ∧
    NobleByteLev.Optimal x y (superoptScoreRows lastLen y init x.length) ∧
    superoptScoreRows lastLen y init x.length = NobleByteLev.Packed.distance x y ∧
    superoptScoreRows lastLen y init x.length = NobleByteLev.Blocks.distance x y := by
  have haux : ∀ (ys pre_y : Bytes) (rs : List NobleByteLev.Block) (hne : rs ≠ []),
      WfMultiBlocks rs →
      NobleByteLev.Rows pre_y [] rs x →
      superoptScoreRows ((rs.getLast hne).x.length) ys rs (NobleByteLev.D x pre_y) =
        NobleByteLev.D x (pre_y ++ ys) := by
    intro ys
    induction ys with
    | nil =>
      intro pre_y rs _ _ _
      simp [superoptScoreRows]
    | cons b ys ih =>
      intro pre_y rs hne hwf hrows
      have hsw := superoptSweepRow_eq_advance b rs NobleByteLev.first hne hwf
      have hadv := NobleByteLev.rows_advance b NobleByteLev.first hrows
        (by simp [NobleByteLev.nil_D, NobleByteLev.Delta, NobleByteLev.first])
      have hne' : (superoptSweepRow b rs NobleByteLev.first).1 ≠ [] := by
        rw [hsw.1]
        cases rs with
        | nil => contradiction
        | cons r rs' => simp [NobleByteLev.advance]
      have hwf' : WfMultiBlocks (superoptSweepRow b rs NobleByteLev.first).1 := by
        rw [hsw.1]
        clear hne hne' hsw hadv hrows ih
        have hpres : ∀ (ls : List NobleByteLev.Block) (c : NobleByteLev.Edge),
            WfMultiBlocks ls → WfMultiBlocks (NobleByteLev.advance b ls c).1 := by
          intro ls
          induction ls with
          | nil => intro _ _; trivial
          | cons r ls' ihr =>
            intro c hwl
            cases ls' with
            | nil =>
              obtain ⟨hp, hpos, hle⟩ := hwl
              simp [NobleByteLev.advance, NobleByteLev.update, WfMultiBlocks, hp, hpos, hle]
            | cons r' ls'' =>
              obtain ⟨hp, hl, hwf''⟩ := hwl
              have h1 := ihr (NobleByteLev.update r c b).2 hwf''
              simpa [NobleByteLev.advance, NobleByteLev.update, WfMultiBlocks, hp, hl] using h1
        exact hpres rs NobleByteLev.first hwf
      have hlast' : ((superoptSweepRow b rs NobleByteLev.first).1.getLast hne').x.length =
          (rs.getLast hne).x.length := by
        have hlen_eq : ∀ (ls : List NobleByteLev.Block) (c : NobleByteLev.Edge) (h1 : ls ≠ [])
            (h2 : (NobleByteLev.advance b ls c).1 ≠ []),
            ((NobleByteLev.advance b ls c).1.getLast h2).x.length = (ls.getLast h1).x.length := by
          intro ls
          induction ls with
          | nil => intro _ h1; contradiction
          | cons r ls' ihl =>
            intro c _ h2
            cases ls' with
            | nil => simp [NobleByteLev.advance, NobleByteLev.update]
            | cons r' ls'' =>
              simp only [NobleByteLev.advance, List.getLast_cons_cons]
              exact ihl (NobleByteLev.update r c b).2 (by simp) (by simp [NobleByteLev.advance])
        have h2 : (NobleByteLev.advance b rs NobleByteLev.first).1 ≠ [] := by
          rwa [← hsw.1]
        simpa [hsw.1] using hlen_eq rs NobleByteLev.first hne h2
      unfold superoptScoreRows
      dsimp only
      rw [hsw.2, hadv.2.1, Nat.add_sub_cancel]
      have hrows' : NobleByteLev.Rows (pre_y ++ [b]) []
          (superoptSweepRow b rs NobleByteLev.first).1 x := by
        rw [hsw.1]; exact hadv.1
      have hstep := ih (pre_y ++ [b]) (superoptSweepRow b rs NobleByteLev.first).1 hne' hwf' hrows'
      rw [hlast'] at hstep
      simpa [List.append_assoc] using hstep
  have hsplit_rows : NobleByteLev.Rows [] [] (NobleByteLev.splitWords ((x.length + 63) / 64) x) x := by
    have hs := NobleByteLev.rows_start x
    unfold NobleByteLev.start at hs
    by_cases h64 : 0 < x.length ∧ x.length ≤ 64
    · -- Prove directly for splitWords when x.length ≤ 64
      have hq : (x.length + 63) / 64 = 1 := by omega
      rw [hq]
      have hne_x : x.isEmpty = false := by
        cases x with
        | nil => simp at hx
        | cons _ _ => rfl
      simp only [NobleByteLev.splitWords, hne_x, Bool.false_eq_true, ↓reduceIte,
        List.take_of_length_le h64.2, List.drop_eq_nil_of_le h64.2]
      refine .cons ⟨hx, ?_, .inl rfl, ?_⟩ (.nil x)
      · change 0 + x.length ≤ 64; omega
      · intro i hi
        change i < x.length at hi
        simp only [NobleByteLev.D_nil, NobleByteLev.atColumn, List.nil_append, List.length_take,
          NobleByteLev.seed, NobleByteLev.bits, BitVec.getLsbD_allOnes,
          Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi, NobleByteLev.Delta,
          Nat.zero_add, show i < 64 by omega]
        simp
    · simp only [h64, ↓reduceIte] at hs; exact hs
  have hne : NobleByteLev.splitWords ((x.length + 63) / 64) x ≠ [] := by
    have hq : 0 < (x.length + 63) / 64 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    rw [hk]
    have hne_x : x.isEmpty = false := by
      cases x with
      | nil => simp at hx
      | cons _ _ => rfl
    simp [NobleByteLev.splitWords, hne_x]
  have hlastLen : ((NobleByteLev.splitWords ((x.length + 63) / 64) x).getLast hne).x.length =
      (x.length - 1) % 64 + 1 := by
    suffices gen : ∀ (n : Nat) (xs : Bytes) (hpos : 0 < xs.length) (hfuel : xs.length ≤ 64 * n)
        (h : NobleByteLev.splitWords n xs ≠ []),
        ((NobleByteLev.splitWords n xs).getLast h).x.length = (xs.length - 1) % 64 + 1 by
      exact gen ((x.length + 63) / 64) x hx (by omega) hne
    intro n
    induction n with
    | zero => intro xs hpos hfuel; omega
    | succ n ih =>
      intro xs hpos hfuel h
      have hne_xs : xs.isEmpty = false := by
        cases xs with
        | nil => simp at hpos
        | cons _ _ => rfl
      simp only [NobleByteLev.splitWords, hne_xs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hle : xs.length ≤ 64
      · have hnil : NobleByteLev.splitWords n (xs.drop 64) = [] := by
          rw [List.drop_eq_nil_of_le hle]
          cases n <;> rfl
        simp only [hnil, List.getLast_singleton, NobleByteLev.seed, List.length_take,
          Nat.min_eq_left hle]
        omega
      · have hgt : 64 < xs.length := by omega
        have hdrop_pos : 0 < (xs.drop 64).length := by simp; omega
        have hdrop_ne : NobleByteLev.splitWords n (xs.drop 64) ≠ [] := by
          cases n with
          | zero => omega
          | succ n' =>
            have hne_d : (xs.drop 64).isEmpty = false := by
              cases hd : xs.drop 64 with
              | nil => rw [hd] at hdrop_pos; simp at hdrop_pos
              | cons _ _ => rfl
            simp [NobleByteLev.splitWords, hne_d]
        have hcons : ∀ (a : NobleByteLev.Block) (l : List NobleByteLev.Block) (hl : l ≠ []),
            (a :: l).getLast (List.cons_ne_nil a l) = l.getLast hl := by
          intro a l hl; exact List.getLast_cons hl
        rw [hcons _ _ hdrop_ne, ih (xs.drop 64) hdrop_pos (by simp; omega) hdrop_ne]
        simp only [List.length_drop]
        omega
  have hmain := haux y [] (NobleByteLev.splitWords ((x.length + 63) / 64) x) hne
    (wfMultiBlocks_splitWords _ x) hsplit_rows
  rw [hlastLen, NobleByteLev.D_nil, List.nil_append] at hmain
  refine ⟨hmain, hmain ▸ NobleByteLev.D_optimal x y,
    hmain.trans (NobleByteLev.Packed.distance_eq x y).symm,
    hmain.trans (NobleByteLev.Blocks.distance_eq x y).symm⟩

/-! ============================================================================
    SECTION 5: Direct Machine-Code Execution Soundness on `levSuperoptBytes`
               (O(1) Fragment Fetch, Arbitrary `stackMem0`, SysV Callee-Saved)
    ============================================================================ -/

private theorem frag00_len : frag00_entry.length = 108 := rfl
private theorem frag01_len : frag01_w1_disp_sparse.length = 84 := rfl
private theorem frag02_len : frag02_w1_avx_pop.length = 112 := rfl
private theorem frag03_len : frag03_w1_loop.length = 109 := rfl
private theorem frag04_len : frag04_mw_zero.length = 96 := rfl
private theorem frag05_len : frag05_w4_pop_init.length = 147 := rfl
private theorem frag06_len : frag06_w4_row_adc.length = 81 := rfl
private theorem frag07_len : frag07_w4_word0.length = 62 := rfl
private theorem frag08_len : frag08_w4_word1.length = 75 := rfl
private theorem frag09_len : frag09_w4_word2.length = 75 := rfl
private theorem frag10_len : frag10_w4_word3_epi.length = 115 := rfl
private theorem frag11_len : frag11_gen_pop_st.length = 161 := rfl
private theorem frag12_len : frag12_gen_row_head.length = 87 := rfl
private theorem frag13_len : frag13_gen_loop4_adc.length = 72 := rfl
private theorem frag14_len : frag14_gen_loop4_w0.length = 89 := rfl
private theorem frag15_len : frag15_gen_loop4_w1.length = 85 := rfl
private theorem frag16_len : frag16_gen_loop4_w2.length = 85 := rfl
private theorem frag17_len : frag17_gen_loop4_w3.length = 107 := rfl
private theorem frag18_len : frag18_gen_tail.length = 145 := rfl
private theorem frag19_len : frag19_gen_score_epi.length = 56 := rfl

private theorem decodeLevAt_of_split {code pref frag suf : List UInt8}
    {pc off : Nat} {p : LevInst × Nat}
    (hsplit : code = pref ++ (frag ++ suf))
    (hplen : pref.length = off)
    (hlo : off ≤ pc) (hhi : pc - off ≤ frag.length)
    (hdec : decodeLevPrefix (frag.drop (pc - off)) = some p) :
    decodeLevAt code pc = some p := by
  unfold decodeLevAt
  rw [hsplit, List.drop_append]
  have hpref_nil : pref.drop pc = [] := List.drop_eq_nil_of_le (by omega)
  rw [hpref_nil, List.nil_append, hplen, List.drop_append_of_le_length hhi]
  exact decodeLevPrefix_append (frag.drop (pc - off)) suf hdec

/-- O(1) fragment-indexed instruction fetcher for `levSuperoptBytes`. -/
def decodeLevAtFast (pc : Nat) : Option (LevInst × Nat) :=
  if pc < 108 then decodeLevPrefix (frag00_entry.drop pc)
  else if pc < 192 then decodeLevPrefix (frag01_w1_disp_sparse.drop (pc - 108))
  else if pc < 304 then decodeLevPrefix (frag02_w1_avx_pop.drop (pc - 192))
  else if pc < 413 then decodeLevPrefix (frag03_w1_loop.drop (pc - 304))
  else if pc < 509 then decodeLevPrefix (frag04_mw_zero.drop (pc - 413))
  else if pc < 656 then decodeLevPrefix (frag05_w4_pop_init.drop (pc - 509))
  else if pc < 737 then decodeLevPrefix (frag06_w4_row_adc.drop (pc - 656))
  else if pc < 799 then decodeLevPrefix (frag07_w4_word0.drop (pc - 737))
  else if pc < 874 then decodeLevPrefix (frag08_w4_word1.drop (pc - 799))
  else if pc < 949 then decodeLevPrefix (frag09_w4_word2.drop (pc - 874))
  else if pc < 1064 then decodeLevPrefix (frag10_w4_word3_epi.drop (pc - 949))
  else if pc < 1225 then decodeLevPrefix (frag11_gen_pop_st.drop (pc - 1064))
  else if pc < 1312 then decodeLevPrefix (frag12_gen_row_head.drop (pc - 1225))
  else if pc < 1384 then decodeLevPrefix (frag13_gen_loop4_adc.drop (pc - 1312))
  else if pc < 1473 then decodeLevPrefix (frag14_gen_loop4_w0.drop (pc - 1384))
  else if pc < 1558 then decodeLevPrefix (frag15_gen_loop4_w1.drop (pc - 1473))
  else if pc < 1643 then decodeLevPrefix (frag16_gen_loop4_w2.drop (pc - 1558))
  else if pc < 1750 then decodeLevPrefix (frag17_gen_loop4_w3.drop (pc - 1643))
  else if pc < 1895 then decodeLevPrefix (frag18_gen_tail.drop (pc - 1750))
  else if pc < 1951 then decodeLevPrefix (frag19_gen_score_epi.drop (pc - 1895))
  else none

private theorem levSuperoptBytes_eq_append :
    levSuperoptBytes =
      frag00_entry ++ (frag01_w1_disp_sparse ++ (frag02_w1_avx_pop ++
      (frag03_w1_loop ++ (frag04_mw_zero ++ (frag05_w4_pop_init ++
      (frag06_w4_row_adc ++ (frag07_w4_word0 ++ (frag08_w4_word1 ++
      (frag09_w4_word2 ++ (frag10_w4_word3_epi ++ (frag11_gen_pop_st ++
      (frag12_gen_row_head ++ (frag13_gen_loop4_adc ++ (frag14_gen_loop4_w0 ++
      (frag15_gen_loop4_w1 ++ (frag16_gen_loop4_w2 ++ (frag17_gen_loop4_w3 ++
      (frag18_gen_tail ++ (frag19_gen_score_epi ++ []))))))))))))))))))) := rfl

/-- **Soundness of `decodeLevAtFast`**: every instruction fetched by the O(1) fragment fetcher
    is provably the EXACT instruction decoded from `levSuperoptBytes.drop pc`. -/
theorem decodeLevAtFast_sound {pc : Nat} {p : LevInst × Nat}
    (h : decodeLevAtFast pc = some p) :
    decodeLevAt levSuperoptBytes pc = some p := by
  unfold decodeLevAtFast at h
  by_cases h0 : pc < 108
  · simp only [h0, ↓reduceIte] at h
    exact decodeLevAt_of_split (pref := []) (off := 0) levSuperoptBytes_eq_append rfl (by omega)
      (by rw [frag00_len]; omega) (by simpa using h)
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : pc < 192
  · simp only [h1, ↓reduceIte] at h
    exact decodeLevAt_of_split (pref := frag00_entry) (off := 108) levSuperoptBytes_eq_append frag00_len
      (by omega) (by rw [frag01_len]; omega) h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : pc < 304
  · simp only [h2, ↓reduceIte] at h
    exact decodeLevAt_of_split (pref := frag00_entry ++ frag01_w1_disp_sparse) (off := 192)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len])
      (by omega) (by rw [frag02_len]; omega) h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : pc < 413
  · simp only [h3, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop) (off := 304)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len])
      (by omega) (by rw [frag03_len]; omega) h
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : pc < 509
  · simp only [h4, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop) (off := 413)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len])
      (by omega) (by rw [frag04_len]; omega) h
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : pc < 656
  · simp only [h5, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero) (off := 509)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len, frag04_len])
      (by omega) (by rw [frag05_len]; omega) h
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : pc < 737
  · simp only [h6, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init) (off := 656)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len])
      (by omega) (by rw [frag06_len]; omega) h
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : pc < 799
  · simp only [h7, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc) (off := 737)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len])
      (by omega) (by rw [frag07_len]; omega) h
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : pc < 874
  · simp only [h8, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0) (off := 799)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len])
      (by omega) (by rw [frag08_len]; omega) h
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : pc < 949
  · simp only [h9, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1) (off := 874)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len])
      (by omega) (by rw [frag09_len]; omega) h
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : pc < 1064
  · simp only [h10, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2) (off := 949)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len])
      (by omega) (by rw [frag10_len]; omega) h
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : pc < 1225
  · simp only [h11, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi) (off := 1064)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len])
      (by omega) (by rw [frag11_len]; omega) h
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : pc < 1312
  · simp only [h12, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st) (off := 1225)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len])
      (by omega) (by rw [frag12_len]; omega) h
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : pc < 1384
  · simp only [h13, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head) (off := 1312)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len])
      (by omega) (by rw [frag13_len]; omega) h
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : pc < 1473
  · simp only [h14, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head ++ frag13_gen_loop4_adc) (off := 1384)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len, frag13_len])
      (by omega) (by rw [frag14_len]; omega) h
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : pc < 1558
  · simp only [h15, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head ++ frag13_gen_loop4_adc ++ frag14_gen_loop4_w0) (off := 1473)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len, frag13_len, frag14_len])
      (by omega) (by rw [frag15_len]; omega) h
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : pc < 1643
  · simp only [h16, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head ++ frag13_gen_loop4_adc ++ frag14_gen_loop4_w0 ++
               frag15_gen_loop4_w1) (off := 1558)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len, frag13_len, frag14_len, frag15_len])
      (by omega) (by rw [frag16_len]; omega) h
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : pc < 1750
  · simp only [h17, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head ++ frag13_gen_loop4_adc ++ frag14_gen_loop4_w0 ++
               frag15_gen_loop4_w1 ++ frag16_gen_loop4_w2) (off := 1643)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len, frag13_len, frag14_len, frag15_len,
                     frag16_len])
      (by omega) (by rw [frag17_len]; omega) h
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : pc < 1895
  · simp only [h18, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head ++ frag13_gen_loop4_adc ++ frag14_gen_loop4_w0 ++
               frag15_gen_loop4_w1 ++ frag16_gen_loop4_w2 ++ frag17_gen_loop4_w3) (off := 1750)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len, frag13_len, frag14_len, frag15_len,
                     frag16_len, frag17_len])
      (by omega) (by rw [frag18_len]; omega) h
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : pc < 1951
  · simp only [h19, ↓reduceIte] at h
    exact decodeLevAt_of_split
      (pref := frag00_entry ++ frag01_w1_disp_sparse ++ frag02_w1_avx_pop ++ frag03_w1_loop ++
               frag04_mw_zero ++ frag05_w4_pop_init ++ frag06_w4_row_adc ++ frag07_w4_word0 ++
               frag08_w4_word1 ++ frag09_w4_word2 ++ frag10_w4_word3_epi ++ frag11_gen_pop_st ++
               frag12_gen_row_head ++ frag13_gen_loop4_adc ++ frag14_gen_loop4_w0 ++
               frag15_gen_loop4_w1 ++ frag16_gen_loop4_w2 ++ frag17_gen_loop4_w3 ++
               frag18_gen_tail) (off := 1895)
      (by rw [levSuperoptBytes_eq_append]; simp only [List.append_assoc]; rfl)
      (by simp only [List.length_append, frag00_len, frag01_len, frag02_len, frag03_len,
                     frag04_len, frag05_len, frag06_len, frag07_len, frag08_len, frag09_len,
                     frag10_len, frag11_len, frag12_len, frag13_len, frag14_len, frag15_len,
                     frag16_len, frag17_len, frag18_len])
      (by omega) (by rw [frag19_len]; omega) h
  simp only [h19, ↓reduceIte] at h
  cases h

/-- O(1) fragment-backed machine runner (for compact proof terms & fast KAT verification). -/
def execLevFast : Nat → LevState → Option LevState
  | 0, _ => none
  | k + 1, st =>
      match decodeLevAtFast st.pc with
      | none => none
      | some (.ret, _) => some st
      | some (inst, len) =>
          match execLevInst inst (st.pc + len) st with
          | none => none
          | some st' => execLevFast k st'

/-- **Theorem (`execLevFast_sound`)**: any terminating execution under `execLevFast` is
    provably an identical terminating execution of `execLev levSuperoptBytes` on the raw
    1,951-byte machine code image! -/
theorem execLevFast_sound (k : Nat) {s0 sFin : LevState}
    (h : execLevFast k s0 = some sFin) :
    execLev levSuperoptBytes k s0 = some sFin := by
  induction k generalizing s0 with
  | zero => cases h
  | succ k ih =>
    unfold execLevFast at h
    unfold execLev
    cases hd : decodeLevAtFast s0.pc with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨inst, len⟩
      have hd' := decodeLevAtFast_sound hd
      simp only [hd] at h
      simp only [hd']
      by_cases hret : inst = .ret
      · subst hret; exact h
      · cases he : execLevInst inst (s0.pc + len) s0 with
        | none =>
          cases inst with
          | ret => exact absurd rfl hret
          | _ => simp [he] at h
        | some s' =>
          cases inst with
          | ret => exact absurd rfl hret
          | _ => simp only [he] at h ⊢; exact ih h

private theorem stepLev_of_fast {st st' : LevState} {inst : LevInst} {len : Nat}
    (hd : decodeLevAtFast st.pc = some (inst, len))
    (he : execLevInst inst (st.pc + len) st = some st') :
    stepLev levSuperoptBytes st = some st' := by
  simp only [stepLev, decodeLevAtFast_sound hd, he]

private theorem execLev_ret_of_fast {k : Nat} {st : LevState} {len : Nat}
    (hd : decodeLevAtFast st.pc = some (.ret, len)) :
    execLev levSuperoptBytes (k + 1) st = some st := by
  unfold execLev
  rw [decodeLevAtFast_sound hd]

/-- Helper: exact `BitVec 64` score update identity when `d' + m = d + p`. -/
theorem bv64_score_update {d d' : Nat} {p m : Bool} (h : d' + m.toNat = d + p.toNat) :
    BitVec.ofNat 64 d + NobleByteLev.inject p - NobleByteLev.inject m = BitVec.ofNat 64 d' := by
  have hp : NobleByteLev.inject p = BitVec.ofNat 64 p.toNat := by cases p <;> rfl
  have hm : NobleByteLev.inject m = BitVec.ofNat 64 m.toNat := by cases m <;> rfl
  rw [hp, hm, ← BitVec.ofNat_add, ← h, BitVec.ofNat_add]
  bv_omega

/-- Helper: `BitVec 64` unsigned comparison `flagsOfSub a b` properties. -/
private theorem evalLevCond_a_sub (a b : W64) :
    evalLevCond .a (flagsOfSub a b) = decide (b.toNat < a.toNat) := by
  unfold evalLevCond flagsOfSub
  have heq : (a == b) = decide (a.toNat = b.toNat) := by
    cases h : (a == b) with
    | true =>
      have hab : a = b := eq_of_beq h
      subst hab; simp
    | false =>
      have hne : a ≠ b := fun heq => by subst heq; simp at h
      have hneN : a.toNat ≠ b.toNat := fun hn => hne (BitVec.eq_of_toNat_eq hn)
      simp [hneN]
  rw [heq]
  by_cases h1 : a.toNat < b.toNat <;> by_cases h2 : a.toNat = b.toNat <;>
    by_cases h3 : b.toNat < a.toNat <;> simp_all <;> omega

private theorem evalLevCond_b_sub (a b : W64) :
    evalLevCond .b (flagsOfSub a b) = decide (a.toNat < b.toNat) := rfl

private theorem evalLevCond_ae_sub (a b : W64) :
    evalLevCond .ae (flagsOfSub a b) = decide (b.toNat ≤ a.toNat) := by
  unfold evalLevCond flagsOfSub
  by_cases h : a.toNat < b.toNat <;> by_cases h2 : b.toNat ≤ a.toNat <;> simp_all <;> omega

private theorem evalLevCond_e_sub (a b : W64) :
    evalLevCond .e (flagsOfSub a b) = decide (a = b) := by
  unfold evalLevCond flagsOfSub
  cases h : (a == b) with
  | true => have hab : a = b := eq_of_beq h; simp [hab]
  | false =>
    have hne : a ≠ b := by intro heq; subst heq; simp at h
    simp [hne]

private theorem evalLevCond_ne_sub (a b : W64) :
    evalLevCond .ne (flagsOfSub a b) = decide (a ≠ b) := by
  unfold evalLevCond flagsOfSub
  cases h : (a == b) with
  | true => have hab : a = b := eq_of_beq h; simp [hab]
  | false =>
    have hne : a ≠ b := by intro heq; subst heq; simp at h
    simp [hne]

/-- **Theorem (`levSuperopt_reject_n_gt_max`)**:
    On the EXACT 1,951-byte kernel with arbitrary `stackMem0 : Mem` and arbitrary caller
    registers, if `n > 1073741823`, the kernel executes 5 machine instructions (`0x000..0x06b`),
    performs ZERO memory writes (`mem = stackMem0`), preserves ALL 7 SysV callee-saved
    registers, and returns `-1` (`0xffffffffffffffff`). -/
theorem levSuperopt_reject_n_gt_max (regs0 : RegFile) (flags0 : X86Flags)
    (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (hgt : 1073741823 < (regs0 .rcx).toNat) :
    let s0 : LevState := ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0⟩
    ∃ sFin, execLev levSuperoptBytes 6 s0 = some sFin ∧
      sFin.regs .rax = BitVec.ofInt 64 (-1) ∧
      sFin.mem = stackMem0 ∧
      sysvCalleeSavedPreserved regs0 sFin.regs := by
  intro s0
  let s1 : LevState := { s0 with regs := updateReg regs0 .rax 0x3fffffff#64, pc := 5 }
  let s2 : LevState := { s1 with flags := flagsOfSub (regs0 .rcx) 0x3fffffff#64, pc := 8 }
  let s3 : LevState := { s2 with pc := 0x64 }
  let s4 : LevState := { s3 with regs := updateReg s1.regs .rax (BitVec.ofInt 64 (-1)), pc := 0x6b }
  have h1 : stepLev levSuperoptBytes s0 = some s1 :=
    stepLev_of_fast (inst := .movImm32Z .rax 0x3fffffff#32) (len := 5) rfl rfl
  have h2 : stepLev levSuperoptBytes s1 = some s2 :=
    stepLev_of_fast (inst := .cmpRR .rcx .rax) (len := 3) rfl
      (by simp [execLevInst, s1, s2, updateReg_eq, updateReg_ne])
  have hcond : evalLevCond .a (flagsOfSub (regs0 .rcx) 0x3fffffff#64) = true := by
    rw [evalLevCond_a_sub]; simp [hgt]
  have h3 : stepLev levSuperoptBytes s2 = some s3 :=
    stepLev_of_fast (inst := .jccRel32 .a 0x56#32) (len := 6) rfl
      (by simp [execLevInst, s2, s3, hcond]; rfl)
  have h4 : stepLev levSuperoptBytes s3 = some s4 :=
    stepLev_of_fast (inst := .movImm32S .rax 0xffffffff#32) (len := 7) rfl
      (by simp [execLevInst, s3, s4, s2])
  have hrun : execLevN levSuperoptBytes 4 s0 = some s4 := by
    simp [execLevN, h1, h2, h3, h4]
  have hret : execLev levSuperoptBytes 2 s4 = some s4 :=
    execLev_ret_of_fast (k := 1) (len := 1) rfl
  refine ⟨s4, execLevN_then_execLev levSuperoptBytes 4 2 hrun hret, ?_, rfl, ?_⟩
  · simp [s4, updateReg_eq]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s4, s1, updateReg_ne]

/-- **Theorem (`levSuperopt_reject_m_gt_n`)**:
    On the EXACT 1,951-byte kernel with arbitrary `stackMem0 : Mem` and arbitrary caller
    registers, if `n ≤ 1073741823` and `m > n`, the kernel executes 7 machine instructions
    (`0x000..0x06b`), performs ZERO memory writes, preserves ALL 7 SysV callee-saved registers,
    and returns `-1`. -/
theorem levSuperopt_reject_m_gt_n (regs0 : RegFile) (flags0 : X86Flags)
    (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (hle : (regs0 .rcx).toNat ≤ 1073741823)
    (hgt : (regs0 .rcx).toNat < (regs0 .rdx).toNat) :
    let s0 : LevState := ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0⟩
    ∃ sFin, execLev levSuperoptBytes 8 s0 = some sFin ∧
      sFin.regs .rax = BitVec.ofInt 64 (-1) ∧
      sFin.mem = stackMem0 ∧
      sysvCalleeSavedPreserved regs0 sFin.regs := by
  intro s0
  let s1 : LevState := { s0 with regs := updateReg regs0 .rax 0x3fffffff#64, pc := 5 }
  let s2 : LevState := { s1 with flags := flagsOfSub (regs0 .rcx) 0x3fffffff#64, pc := 8 }
  let s3 : LevState := { s2 with pc := 0xe }
  let s4 : LevState := { s3 with flags := flagsOfSub (regs0 .rdx) (regs0 .rcx), pc := 0x11 }
  let s5 : LevState := { s4 with pc := 0x64 }
  let s6 : LevState := { s5 with regs := updateReg s1.regs .rax (BitVec.ofInt 64 (-1)), pc := 0x6b }
  have hc1 : evalLevCond .a (flagsOfSub (regs0 .rcx) 0x3fffffff#64) = false := by
    rw [evalLevCond_a_sub]; simp; omega
  have hc2 : evalLevCond .a (flagsOfSub (regs0 .rdx) (regs0 .rcx)) = true := by
    rw [evalLevCond_a_sub]; simp [hgt]
  have h1 : stepLev levSuperoptBytes s0 = some s1 :=
    stepLev_of_fast (inst := .movImm32Z .rax 0x3fffffff#32) (len := 5) rfl rfl
  have h2 : stepLev levSuperoptBytes s1 = some s2 :=
    stepLev_of_fast (inst := .cmpRR .rcx .rax) (len := 3) rfl
      (by simp [execLevInst, s1, s2, updateReg_eq, updateReg_ne])
  have h3 : stepLev levSuperoptBytes s2 = some s3 :=
    stepLev_of_fast (inst := .jccRel32 .a 0x56#32) (len := 6) rfl
      (by simp [execLevInst, s2, s3, hc1])
  have h4 : stepLev levSuperoptBytes s3 = some s4 :=
    stepLev_of_fast (inst := .cmpRR .rdx .rcx) (len := 3) rfl
      (by simp [execLevInst, s3, s4, s2, s1, updateReg_ne])
  have h5 : stepLev levSuperoptBytes s4 = some s5 :=
    stepLev_of_fast (inst := .jccRel32 .a 0x4d#32) (len := 6) rfl
      (by simp [execLevInst, s4, s5, hc2]; rfl)
  have h6 : stepLev levSuperoptBytes s5 = some s6 :=
    stepLev_of_fast (inst := .movImm32S .rax 0xffffffff#32) (len := 7) rfl
      (by simp [execLevInst, s5, s6, s4, s3, s2])
  have hrun : execLevN levSuperoptBytes 6 s0 = some s6 := by
    simp [execLevN, h1, h2, h3, h4, h5, h6]
  have hret : execLev levSuperoptBytes 2 s6 = some s6 :=
    execLev_ret_of_fast (k := 1) (len := 1) rfl
  refine ⟨s6, execLevN_then_execLev levSuperoptBytes 6 2 hrun hret, ?_, rfl, ?_⟩
  · simp [s6, updateReg_eq]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s6, s1, updateReg_ne]

/-- **Theorem (`levSuperopt_m0_refines_spec`)**:
    On the EXACT 1,951-byte kernel with arbitrary `stackMem0 : Mem`, if `m = 0` and
    `n = y.length ≤ 1073741823`, the kernel returns `rax = n` (`rax.toNat = NobleByteLev.D [] y`
    and `NobleByteLev.Optimal [] y rax.toNat`), performs ZERO memory writes, and preserves
    ALL 7 SysV callee-saved registers. -/
theorem levSuperopt_m0_refines_spec (regs0 : RegFile) (flags0 : X86Flags)
    (stackMem0 : Mem) (ymm0 vzu0 : Bool) (y : Bytes)
    (hm : regs0 .rdx = 0#64)
    (hn : regs0 .rcx = BitVec.ofNat 64 y.length)
    (hle : y.length ≤ 1073741823) :
    let s0 : LevState := ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0⟩
    ∃ sFin, execLev levSuperoptBytes 10 s0 = some sFin ∧
      sFin.regs .rax = BitVec.ofNat 64 y.length ∧
      (sFin.regs .rax).toNat = NobleByteLev.D [] y ∧
      NobleByteLev.Optimal [] y (sFin.regs .rax).toNat ∧
      sFin.mem = stackMem0 ∧
      sysvCalleeSavedPreserved regs0 sFin.regs := by
  intro s0
  have hrcx_nat : (regs0 .rcx).toNat = y.length := by
    rw [hn]; simp; omega
  let s1 : LevState := { s0 with regs := updateReg regs0 .rax 0x3fffffff#64, pc := 5 }
  let s2 : LevState := { s1 with flags := flagsOfSub (regs0 .rcx) 0x3fffffff#64, pc := 8 }
  let s3 : LevState := { s2 with pc := 0xe }
  let s4 : LevState := { s3 with flags := flagsOfSub 0#64 (regs0 .rcx), pc := 0x11 }
  let s5 : LevState := { s4 with pc := 0x17 }
  let s6 : LevState := { s5 with flags := flagsOfTest 0#64, pc := 0x1a }
  let s7 : LevState := { s6 with pc := 0x60 }
  let s8 : LevState := { s7 with regs := updateReg s1.regs .rax (regs0 .rcx), pc := 0x63 }
  have hc1 : evalLevCond .a (flagsOfSub (regs0 .rcx) 0x3fffffff#64) = false := by
    rw [evalLevCond_a_sub]; simp; omega
  have hc2 : evalLevCond .a (flagsOfSub 0#64 (regs0 .rcx)) = false := by
    rw [evalLevCond_a_sub]; simp
  have hc3 : evalLevCond .e (flagsOfTest 0#64) = true := rfl
  have h1 : stepLev levSuperoptBytes s0 = some s1 :=
    stepLev_of_fast (inst := .movImm32Z .rax 0x3fffffff#32) (len := 5) rfl rfl
  have h2 : stepLev levSuperoptBytes s1 = some s2 :=
    stepLev_of_fast (inst := .cmpRR .rcx .rax) (len := 3) rfl
      (by simp [execLevInst, s1, s2, updateReg_eq, updateReg_ne])
  have h3 : stepLev levSuperoptBytes s2 = some s3 :=
    stepLev_of_fast (inst := .jccRel32 .a 0x56#32) (len := 6) rfl
      (by simp [execLevInst, s2, s3, hc1])
  have h4 : stepLev levSuperoptBytes s3 = some s4 :=
    stepLev_of_fast (inst := .cmpRR .rdx .rcx) (len := 3) rfl
      (by simp [execLevInst, s3, s4, s2, s1, updateReg_ne, hm])
  have h5 : stepLev levSuperoptBytes s4 = some s5 :=
    stepLev_of_fast (inst := .jccRel32 .a 0x4d#32) (len := 6) rfl
      (by simp [execLevInst, s4, s5, hc2])
  have h6 : stepLev levSuperoptBytes s5 = some s6 :=
    stepLev_of_fast (inst := .testRR .rdx .rdx) (len := 3) rfl
      (by simp [execLevInst, s5, s6, s4, s3, s2, s1, updateReg_ne, hm])
  have h7 : stepLev levSuperoptBytes s6 = some s7 :=
    stepLev_of_fast (inst := .jccRel32 .e 0x40#32) (len := 6) rfl
      (by simp [execLevInst, s6, s7, hc3]; rfl)
  have h8 : stepLev levSuperoptBytes s7 = some s8 :=
    stepLev_of_fast (inst := .movRR .rax .rcx) (len := 3) rfl
      (by simp [execLevInst, s7, s8, s6, s5, s4, s3, s2, s1, updateReg_ne])
  have hrun : execLevN levSuperoptBytes 8 s0 = some s8 := by
    simp [execLevN, h1, h2, h3, h4, h5, h6, h7, h8]
  have hret : execLev levSuperoptBytes 2 s8 = some s8 :=
    execLev_ret_of_fast (k := 1) (len := 1) rfl
  have hrax : s8.regs .rax = BitVec.ofNat 64 y.length := by simp [s8, updateReg_eq, hn]
  have hraxN : (s8.regs .rax).toNat = NobleByteLev.D [] y := by
    rw [hrax, NobleByteLev.nil_D]; simp; omega
  refine ⟨s8, execLevN_then_execLev levSuperoptBytes 8 2 hrun hret, hrax, hraxN,
    hraxN ▸ NobleByteLev.D_optimal [] y, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s8, s1, updateReg_ne]

/-- **Theorem (`levSuperopt_m1_scan_loop_sound`)**:
    Universal induction over arbitrary text suffix `ys` for the exact `m = 1` byte scan loop
    (`0x041..0x05f` of `levSuperoptBytes`) on arbitrary `stackMem0 : Mem`.
    Returns `y.length - 1` iff `x0` occurs in `ys`, else `y.length`, with zero memory writes
    and full SysV callee-saved register preservation. -/
theorem levSuperopt_m1_scan_loop_sound (x0 : UInt8) (yBase : W64) (stackMem0 : Mem)
    (nTot : Nat) (hnTot : nTot ≤ 1073741823) :
    ∀ (ys : Bytes) (j : Nat) (regs : RegFile) (flags : X86Flags) (ymm0 vzu0 : Bool),
      j + ys.length = nTot →
      0 < ys.length →
      regs .r9 = yBase →
      regs .r10 = BitVec.zeroExtend 64 x0.toBitVec →
      regs .r11 = BitVec.ofNat 64 j →
      regs .rcx = BitVec.ofNat 64 nTot →
      regs .rax = BitVec.ofNat 64 nTot →
      (∀ i (hi : i < ys.length), stackMem0 (yBase + BitVec.ofNat 64 (j + i)) = ys[i]) →
      ∃ k sFin, execLev levSuperoptBytes k ⟨regs, flags, stackMem0, ymm0, vzu0, 0x41⟩ = some sFin ∧
        sFin.regs .rax = BitVec.ofNat 64 (nTot - (ys.any (· == x0)).toNat) ∧
        sFin.mem = stackMem0 ∧
        sysvCalleeSavedPreserved regs sFin.regs := by
  intro ys
  induction ys with
  | nil => intro _ _ _ _ _ _ hpos; simp at hpos
  | cons b ys' ih =>
    intro j regs flags ymm0 vzu0 hlen _ hr9 hr10 hr11 hrcx hrax hmem
    let s0 : LevState := ⟨regs, flags, stackMem0, ymm0, vzu0, 0x41⟩
    have hb0 : stackMem0 (yBase + BitVec.ofNat 64 j) = b := by
      have h := hmem 0 (by simp)
      simpa using h
    let regs1 := updateReg regs .rsi (BitVec.zeroExtend 64 b.toBitVec)
    let s1 : LevState := { s0 with regs := regs1, pc := 0x46 }
    let s2 : LevState := { s1 with
      flags := flagsOfSub (BitVec.zeroExtend 64 b.toBitVec) (BitVec.zeroExtend 64 x0.toBitVec),
      pc := 0x49 }
    have hst1 : stepLev levSuperoptBytes s0 = some s1 :=
      stepLev_of_fast (inst := .movzxU8 .rsi ⟨.r9, some (.r11, 0), 0#64⟩) (len := 5) rfl
        (by
          simp only [execLevInst, evalAddr, s0, s1, regs1, hr9, hr11, BitVec.add_zero,
            BitVec.shiftLeft_zero, hb0])
    have hst2 : stepLev levSuperoptBytes s1 = some s2 :=
      stepLev_of_fast (inst := .cmpRR .rsi .r10) (len := 3) rfl
        (by simp [execLevInst, s1, s2, regs1, updateReg_eq, updateReg_ne, hr10])
    by_cases hbx : b = x0
    · subst hbx
      have hcond : evalLevCond .e s2.flags = true := by
        simp [s2, evalLevCond_e_sub]
      let s3 : LevState := { s2 with pc := 0x5c }
      let regs4 := updateReg regs1 .rax (BitVec.ofNat 64 nTot - 1#64)
      let s4 : LevState := { s3 with
        regs := regs4,
        flags := { s2.flags with
          zf := (BitVec.ofNat 64 nTot - 1#64 == 0#64),
          sf := (BitVec.ofNat 64 nTot - 1#64).getLsbD 63 },
        pc := 0x5f }
      have hst3 : stepLev levSuperoptBytes s2 = some s3 :=
        stepLev_of_fast (inst := .jccRel32 .e 0xd#32) (len := 6) rfl
          (by simp [execLevInst, s2, s3, hcond]; rfl)
      have hst4 : stepLev levSuperoptBytes s3 = some s4 :=
        stepLev_of_fast (inst := .decR .rax) (len := 3) rfl
          (by simp [execLevInst, s3, s4, s2, s1, regs4, regs1, updateReg_ne, hrax])
      have hrun : execLevN levSuperoptBytes 4 s0 = some s4 := by
        simp [execLevN, hst1, hst2, hst3, hst4]
      have hret : execLev levSuperoptBytes 2 s4 = some s4 :=
        execLev_ret_of_fast (k := 1) (len := 1) rfl
      refine ⟨6, s4, execLevN_then_execLev levSuperoptBytes 4 2 hrun hret, ?_, rfl, ?_⟩
      · simp only [s4, regs4, updateReg_eq, List.any_cons, beq_self_eq_true, Bool.true_or,
          Bool.toNat_true]
        have hn1 : 1 ≤ nTot := by simp at hlen; omega
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub]; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s4, regs4, regs1, updateReg_ne]
    · have hneBv : BitVec.zeroExtend 64 b.toBitVec ≠ BitVec.zeroExtend 64 x0.toBitVec := by
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at ht
        have hbL : b.toBitVec.toNat < 256 := b.toBitVec.isLt
        have hxL : x0.toBitVec.toNat < 256 := x0.toBitVec.isLt
        have heqN : b.toBitVec.toNat = x0.toBitVec.toNat := by omega
        exact hbx (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
      have hcond : evalLevCond .e s2.flags = false := by
        simp [s2, evalLevCond_e_sub, hneBv]
      let s3 : LevState := { s2 with pc := 0x4f }
      let regs4 := updateReg regs1 .r11 (BitVec.ofNat 64 (j + 1))
      let s4 : LevState := { s3 with
        regs := regs4,
        flags := { s2.flags with
          zf := (BitVec.ofNat 64 (j + 1) == 0#64),
          sf := (BitVec.ofNat 64 (j + 1)).getLsbD 63 },
        pc := 0x52 }
      let s5 : LevState := { s4 with
        flags := flagsOfSub (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 nTot),
        pc := 0x55 }
      have hst3 : stepLev levSuperoptBytes s2 = some s3 :=
        stepLev_of_fast (inst := .jccRel32 .e 0xd#32) (len := 6) rfl
          (by simp [execLevInst, s2, s3, hcond])
      have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
        rw [← BitVec.ofNat_add]
      have hst4 : stepLev levSuperoptBytes s3 = some s4 :=
        stepLev_of_fast (inst := .incR .r11) (len := 3) rfl
          (by simp [execLevInst, s3, s4, s2, s1, regs4, regs1, updateReg_ne, hr11, hj1])
      have hst5 : stepLev levSuperoptBytes s4 = some s5 :=
        stepLev_of_fast (inst := .cmpRR .r11 .rcx) (len := 3) rfl
          (by simp [execLevInst, s4, s5, regs4, regs1, updateReg_eq, updateReg_ne, hrcx])
      cases ys' with
      | nil =>
        have hjEq : j + 1 = nTot := by simp at hlen; omega
        have hcJb : evalLevCond .b s5.flags = false := by
          simp [s5, evalLevCond_b_sub, hjEq]
        let s6 : LevState := { s5 with pc := 0x5b }
        have hst6 : stepLev levSuperoptBytes s5 = some s6 :=
          stepLev_of_fast (inst := .jccRel32 .b 0xffffffe6#32) (len := 6) rfl
            (by simp [execLevInst, s5, s6, hcJb])
        have hrun : execLevN levSuperoptBytes 6 s0 = some s6 := by
          simp [execLevN, hst1, hst2, hst3, hst4, hst5, hst6]
        have hret : execLev levSuperoptBytes 2 s6 = some s6 :=
          execLev_ret_of_fast (k := 1) (len := 1) rfl
        refine ⟨8, s6, execLevN_then_execLev levSuperoptBytes 6 2 hrun hret, ?_, rfl, ?_⟩
        · simp [s6, s5, s4, regs4, regs1, updateReg_ne, hrax, beq_false_of_ne hbx]
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s6, s5, s4, regs4, regs1, updateReg_ne]
      | cons b2 ys'' =>
        have hjLt : j + 1 < nTot := by simp at hlen; omega
        have hcJb : evalLevCond .b s5.flags = true := by
          simp only [s5, evalLevCond_b_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          simp [hjLt]
        let s6 : LevState := { s5 with pc := 0x41 }
        have hst6 : stepLev levSuperoptBytes s5 = some s6 :=
          stepLev_of_fast (inst := .jccRel32 .b 0xffffffe6#32) (len := 6) rfl
            (by simp [execLevInst, s5, s6, hcJb]; rfl)
        have hrun : execLevN levSuperoptBytes 6 s0 = some s6 := by
          simp [execLevN, hst1, hst2, hst3, hst4, hst5, hst6]
        have hmem' : ∀ i (hi : i < (b2 :: ys'').length),
            stackMem0 (yBase + BitVec.ofNat 64 ((j + 1) + i)) = (b2 :: ys'')[i] := by
          intro i hi
          have h := hmem (i + 1) (by simp at hi ⊢; omega)
          have hadd : j + (i + 1) = (j + 1) + i := by omega
          rw [hadd] at h
          simpa using h
        obtain ⟨k', sFin, hex', hrax', hmemFin, hpres'⟩ := ih (j + 1) regs4 s5.flags ymm0 vzu0
          (by simp at hlen ⊢; omega) (by simp)
          (by simp [regs4, regs1, updateReg_ne, hr9])
          (by simp [regs4, regs1, updateReg_ne, hr10])
          (by simp [regs4, updateReg_eq])
          (by simp [regs4, regs1, updateReg_ne, hrcx])
          (by simp [regs4, regs1, updateReg_ne, hrax])
          hmem'
        refine ⟨6 + k', sFin, execLevN_then_execLev levSuperoptBytes 6 k' hrun hex', ?_, hmemFin, ?_⟩
        · simpa [List.any_cons, beq_false_of_ne hbx] using hrax'
        · have hpres0 : sysvCalleeSavedPreserved regs regs4 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [regs4, regs1, updateReg_ne]
          exact sysvCalleeSavedPreserved_trans hpres0 hpres'

/-- Flat 16-GPR `RegFile` constructor preventing nested `updateReg` blowup in multi-step proofs. -/
def mkRegs (rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 : W64) : RegFile
  | .rax => rax | .rcx => rcx | .rdx => rdx | .rbx => rbx
  | .rsp => rsp | .rbp => rbp | .rsi => rsi | .rdi => rdi
  | .r8  => r8  | .r9  => r9  | .r10 => r10 | .r11 => r11
  | .r12 => r12 | .r13 => r13 | .r14 => r14 | .r15 => r15

theorem mkRegs_eta (regs : RegFile) :
    regs = mkRegs (regs .rax) (regs .rcx) (regs .rdx) (regs .rbx)
      (regs .rsp) (regs .rbp) (regs .rsi) (regs .rdi)
      (regs .r8) (regs .r9) (regs .r10) (regs .r11)
      (regs .r12) (regs .r13) (regs .r14) (regs .r15) := by
  funext r; cases r <;> rfl

/-- Single-register `mkRegs` update lemmas (O(1) proof term, zero `funext`/`cases` unfolding!). -/
private theorem upd_rax (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .rax v =
    mkRegs v c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_rcx (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .rcx v =
    mkRegs a v d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_rdx (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .rdx v =
    mkRegs a c v b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_rbx (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .rbx v =
    mkRegs a c d v sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_rbp (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .rbp v =
    mkRegs a c d b sp v si di r8 r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_rsi (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .rsi v =
    mkRegs a c d b sp bp v di r8 r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_r8 (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .r8 v =
    mkRegs a c d b sp bp si di v r9 r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_r9 (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .r9 v =
    mkRegs a c d b sp bp si di r8 v r10 r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_r10 (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .r10 v =
    mkRegs a c d b sp bp si di r8 r9 v r11 r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_r11 (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .r11 v =
    mkRegs a c d b sp bp si di r8 r9 r10 v r12 r13 r14 r15 := by funext r; cases r <;> rfl
private theorem upd_r12 (a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15 v : W64) :
    updateReg (mkRegs a c d b sp bp si di r8 r9 r10 r11 r12 r13 r14 r15) .r12 v =
    mkRegs a c d b sp bp si di r8 r9 r10 r11 v r13 r14 r15 := by funext r; cases r <;> rfl

/-- Single-step combinator for chaining `execLevN` without exponential `simp` blowup. -/
private theorem execLevN_cons {n : Nat} {s0 s1 s2 : LevState}
    (h1 : stepLev levSuperoptBytes s0 = some s1)
    (h2 : execLevN levSuperoptBytes n s1 = some s2) :
    execLevN levSuperoptBytes (n + 1) s0 = some s2 := by
  simp only [execLevN, h1, h2]

/-- Part 1 of `W == 1` BMI1 body (`0x130..0x151`, 9 instructions): load `eq` and compute
    `t, nvpNeq, xv, nxv` (factored for strict 8 MiB `nanoda_bin` linear checking). -/
private theorem w1_body_part1
    (rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 r10_0 r11_0 r12_0 r13_0 r14_0 r15_0 : W64)
    (flags0 : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool) (b : UInt8) (eq : W64)
    (hb : stackMem0 r9_0 = b)
    (hpeq : readMem64Le stackMem0 (rdi0 + (BitVec.zeroExtend 64 b.toBitVec <<< 3)) = eq) :
    let neq := ~~~eq
    let t := eq &&& pv
    let nvpNeq := (~~~pv) &&& neq
    let xv := eq ||| mv
    let nxv := (~~~mv) &&& neq
    execLevN levSuperoptBytes 9
      ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 r10_0 r11_0 r12_0 r13_0 r14_0 r15_0,
        flags0, stackMem0, ymm0, vzu0, 0x130⟩ =
    some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv r12_0 r13_0 r14_0 r15_0,
        flagsOfLogic nxv, stackMem0, ymm0, vzu0, 0x151⟩ := by
  intro neq t nvpNeq xv nxv
  let bExt := BitVec.zeroExtend 64 b.toBitVec
  have hs00 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 r10_0 r11_0 r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x130⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 bExt r11_0 r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x134⟩ :=
    stepLev_of_fast (inst := .movzxU8 .r10 ⟨.r9, none, 0#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, mkRegs, BitVec.add_zero, hb, upd_r10]; rfl)
  have hs01 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 bExt r11_0 r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x134⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 eq r11_0 r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x138⟩ :=
    stepLev_of_fast (inst := .load64 .r10 ⟨.rdi, some (.r10, 3), 0#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, mkRegs, BitVec.add_zero, bExt, hpeq, upd_r10])
  have hs02 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 eq r11_0 r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x138⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 eq eq r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x13b⟩ :=
    stepLev_of_fast (inst := .movRR .r11 .r10) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_r11])
  have hs03 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 eq eq r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x13b⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x13e⟩ :=
    stepLev_of_fast (inst := .notR .r11) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_r11]; rfl)
  have hs04 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x13e⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 eq rsp0 rbp0 mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x141⟩ :=
    stepLev_of_fast (inst := .movRR .rbx .r10) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_rbx])
  have hs05 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 eq rsp0 rbp0 mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x141⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 rbp0 mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flagsOfLogic t, stackMem0, ymm0, vzu0, 0x144⟩ :=
    stepLev_of_fast (inst := .aluRR .and_ .rbx .r8) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_rbx]; rfl)
  have hs06 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 rbp0 mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flagsOfLogic t, stackMem0, ymm0, vzu0, 0x144⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flagsOfLogic nvpNeq, stackMem0, ymm0, vzu0, 0x149⟩ :=
    stepLev_of_fast (inst := .andn .rbp .r8 .r11) (len := 5) rfl
      (by simp only [execLevInst, mkRegs, upd_rbp]; rfl)
  have hs07 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 eq neq r12_0 r13_0 r14_0 r15_0, flagsOfLogic nvpNeq, stackMem0, ymm0, vzu0, 0x149⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv neq r12_0 r13_0 r14_0 r15_0, flagsOfLogic xv, stackMem0, ymm0, vzu0, 0x14c⟩ :=
    stepLev_of_fast (inst := .aluRR .or_ .r10 .rsi) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_r10]; rfl)
  have hs08 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv neq r12_0 r13_0 r14_0 r15_0, flagsOfLogic xv, stackMem0, ymm0, vzu0, 0x14c⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv r12_0 r13_0 r14_0 r15_0, flagsOfLogic nxv, stackMem0, ymm0, vzu0, 0x151⟩ :=
    stepLev_of_fast (inst := .andn .r11 .rsi .r11) (len := 5) rfl
      (by simp only [execLevInst, mkRegs, upd_r11]; rfl)
  exact execLevN_cons hs00 (execLevN_cons hs01 (execLevN_cons hs02 (execLevN_cons hs03
    (execLevN_cons hs04 (execLevN_cons hs05 (execLevN_cons hs06 (execLevN_cons hs07
    (execLevN_cons hs08 rfl))))))))

/-- Part 2 of `W == 1` BMI1 body (`0x151..0x165`, 5 instructions): compute horizontal `(ph, mh)`. -/
private theorem w1_body_part2
    (rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv r12_0 r13_0 r14_0 r15_0 : W64)
    (flagsIn : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool) :
    let u := t + pv
    let ph := ((~~~u) &&& nvpNeq) ||| mv
    let mh := ((~~~u) &&& pv) ||| t
    execLevN levSuperoptBytes 5
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv r12_0 r13_0 r14_0 r15_0,
        flagsIn, stackMem0, ymm0, vzu0, 0x151⟩ =
    some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0,
        flagsOfLogic mh, stackMem0, ymm0, vzu0, 0x165⟩ := by
  intro u ph mh
  let nh := (~~~u) &&& nvpNeq
  let mha := (~~~u) &&& pv
  have hs09 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv r12_0 r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x151⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv u r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x155⟩ :=
    stepLev_of_fast (inst := .lea .r12 ⟨.rbx, some (.r8, 0), 0#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, mkRegs, BitVec.add_zero, BitVec.shiftLeft_zero, upd_r12]; rfl)
  have hs10 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nvpNeq mv rdi0 pv r9_0 xv nxv u r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x155⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nh mv rdi0 pv r9_0 xv nxv u r13_0 r14_0 r15_0, flagsOfLogic nh, stackMem0, ymm0, vzu0, 0x15a⟩ :=
    stepLev_of_fast (inst := .andn .rbp .r12 .rbp) (len := 5) rfl
      (by simp only [execLevInst, mkRegs, upd_rbp]; rfl)
  have hs11 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nh mv rdi0 pv r9_0 xv nxv u r13_0 r14_0 r15_0, flagsOfLogic nh, stackMem0, ymm0, vzu0, 0x15a⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nh mv rdi0 pv r9_0 xv nxv mha r13_0 r14_0 r15_0, flagsOfLogic mha, stackMem0, ymm0, vzu0, 0x15f⟩ :=
    stepLev_of_fast (inst := .andn .r12 .r12 .r8) (len := 5) rfl
      (by simp only [execLevInst, mkRegs, upd_r12]; rfl)
  have hs12 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 nh mv rdi0 pv r9_0 xv nxv mha r13_0 r14_0 r15_0, flagsOfLogic mha, stackMem0, ymm0, vzu0, 0x15f⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mha r13_0 r14_0 r15_0, flagsOfLogic ph, stackMem0, ymm0, vzu0, 0x162⟩ :=
    stepLev_of_fast (inst := .aluRR .or_ .rbp .rsi) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_rbp]; rfl)
  have hs13 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mha r13_0 r14_0 r15_0, flagsOfLogic ph, stackMem0, ymm0, vzu0, 0x162⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsOfLogic mh, stackMem0, ymm0, vzu0, 0x165⟩ :=
    stepLev_of_fast (inst := .aluRR .or_ .r12 .rbx) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_r12]; rfl)
  exact execLevN_cons hs09 (execLevN_cons hs10 (execLevN_cons hs11 (execLevN_cons hs12 (execLevN_cons hs13 rfl))))

/-- Part 3 of `W == 1` BMI1 body (`0x165..0x17c`, 6 instructions): compute vertical `(vp', vn')`. -/
private theorem w1_body_part3
    (rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0 : W64)
    (flagsIn : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool) :
    let sp := ph + ph + 1#64
    let sm := mh + mh
    let vn' := sp &&& xv
    let nSpXv := (~~~sp) &&& nxv
    let vp' := sm ||| nSpXv
    execLevN levSuperoptBytes 6
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0,
        flagsIn, stackMem0, ymm0, vzu0, 0x165⟩ =
    some ⟨mkRegs rax0 rcx0 rdx0 nSpXv rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0,
        flagsOfLogic vp', stackMem0, ymm0, vzu0, 0x17c⟩ := by
  intro sp sm vn' nSpXv vp'
  have hs14 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 t rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x165⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x16a⟩ :=
    stepLev_of_fast (inst := .lea .rbx ⟨.rbp, some (.rbp, 0), 1#64⟩) (len := 5) rfl
      (by simp only [execLevInst, evalAddr, mkRegs, BitVec.shiftLeft_zero, upd_rbx]; rfl)
  have hs15 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph mv rdi0 pv r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x16a⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph mv rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x16e⟩ :=
    stepLev_of_fast (inst := .lea .r8 ⟨.r12, some (.r12, 0), 0#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, mkRegs, BitVec.add_zero, BitVec.shiftLeft_zero, upd_r8]; rfl)
  have hs16 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph mv rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x16e⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph sp rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x171⟩ :=
    stepLev_of_fast (inst := .movRR .rsi .rbx) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_rsi])
  have hs17 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph sp rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x171⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph vn' rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsOfLogic vn', stackMem0, ymm0, vzu0, 0x174⟩ :=
    stepLev_of_fast (inst := .aluRR .and_ .rsi .r10) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_rsi]; rfl)
  have hs18 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 sp rsp0 ph vn' rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsOfLogic vn', stackMem0, ymm0, vzu0, 0x174⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 nSpXv rsp0 ph vn' rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsOfLogic nSpXv, stackMem0, ymm0, vzu0, 0x179⟩ :=
    stepLev_of_fast (inst := .andn .rbx .rbx .r11) (len := 5) rfl
      (by simp only [execLevInst, mkRegs, upd_rbx]; rfl)
  have hs19 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 nSpXv rsp0 ph vn' rdi0 sm r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsOfLogic nSpXv, stackMem0, ymm0, vzu0, 0x179⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 nSpXv rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsOfLogic vp', stackMem0, ymm0, vzu0, 0x17c⟩ :=
    stepLev_of_fast (inst := .aluRR .or_ .r8 .rbx) (len := 3) rfl
      (by simp only [execLevInst, mkRegs, upd_r8]; rfl)
  exact execLevN_cons hs14 (execLevN_cons hs15 (execLevN_cons hs16 (execLevN_cons hs17 (execLevN_cons hs18 (execLevN_cons hs19 rfl)))))

/-- Part 4 of `W == 1` BMI1 body (`0x17c..0x198`, 7 instructions): `bt`/`adc`/`sbb` score update
    and loop back-edge branch. -/
private theorem w1_body_part4
    (rax0 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0 : W64)
    (flagsIn : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool) (mMinus1 : Nat)
    (hmMod : rdx0.toNat % 64 = mMinus1) :
    let rax2 := rax0 + NobleByteLev.inject (ph.getLsbD mMinus1) - NobleByteLev.inject (mh.getLsbD mMinus1)
    let r9' := r9_0 + 1#64
    let nextPc := if r9'.toNat < rcx0.toNat then 0x130 else 0x198
    execLevN levSuperoptBytes 7
      ⟨mkRegs rax0 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0,
        flagsIn, stackMem0, ymm0, vzu0, 0x17c⟩ =
    some ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9' xv nxv mh r13_0 r14_0 r15_0,
        flagsOfSub r9' rcx0, stackMem0, ymm0, vzu0, nextPc⟩ := by
  intro rax2 r9' nextPc
  let rax1 := rax0 + NobleByteLev.inject (ph.getLsbD mMinus1)
  let f21 : X86Flags := { flagsIn with cf := ph.getLsbD mMinus1 }
  let f22 : X86Flags := flagsOfAdd rax0 0#64 (ph.getLsbD mMinus1)
  let f23 : X86Flags := { f22 with cf := mh.getLsbD mMinus1 }
  let f24 : X86Flags := { zf := rax2 == 0#64, cf := decide (rax1.toNat < (0#64).toNat + (mh.getLsbD mMinus1).toNat), sf := rax2.getLsbD 63, of_ := false }
  let f25 : X86Flags := { f24 with zf := r9' == 0#64, sf := r9'.getLsbD 63 }
  have h0ext : BitVec.signExtend 64 0#8 = 0#64 := rfl
  have hs20 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, flagsIn, stackMem0, ymm0, vzu0, 0x17c⟩ =
      some ⟨mkRegs rax0 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f21, stackMem0, ymm0, vzu0, 0x180⟩ :=
    stepLev_of_fast (inst := .btRR .rbp .rdx) (len := 4) rfl
      (by simp only [execLevInst, mkRegs, hmMod]; rfl)
  have hs21 : stepLev levSuperoptBytes
      ⟨mkRegs rax0 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f21, stackMem0, ymm0, vzu0, 0x180⟩ =
      some ⟨mkRegs rax1 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f22, stackMem0, ymm0, vzu0, 0x184⟩ :=
    stepLev_of_fast (inst := .aluRI8 .adc .rax 0#8) (len := 4) rfl
      (by simp only [execLevInst, f21, f22, mkRegs, h0ext, BitVec.add_zero, upd_rax]; rfl)
  have hs22 : stepLev levSuperoptBytes
      ⟨mkRegs rax1 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f22, stackMem0, ymm0, vzu0, 0x184⟩ =
      some ⟨mkRegs rax1 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f23, stackMem0, ymm0, vzu0, 0x188⟩ :=
    stepLev_of_fast (inst := .btRR .r12 .rdx) (len := 4) rfl
      (by simp only [execLevInst, mkRegs, hmMod]; rfl)
  have hs23 : stepLev levSuperoptBytes
      ⟨mkRegs rax1 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f23, stackMem0, ymm0, vzu0, 0x188⟩ =
      some ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f24, stackMem0, ymm0, vzu0, 0x18c⟩ :=
    stepLev_of_fast (inst := .aluRI8 .sbb .rax 0#8) (len := 4) rfl
      (by simp only [execLevInst, f23, f24, mkRegs, h0ext, BitVec.sub_zero, upd_rax]; rfl)
  have hs24 : stepLev levSuperoptBytes
      ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9_0 xv nxv mh r13_0 r14_0 r15_0, f24, stackMem0, ymm0, vzu0, 0x18c⟩ =
      some ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9' xv nxv mh r13_0 r14_0 r15_0, f25, stackMem0, ymm0, vzu0, 0x18f⟩ :=
    stepLev_of_fast (inst := .incR .r9) (len := 3) rfl
      (by simp only [execLevInst, f25, mkRegs, upd_r9]; rfl)
  have hs25 : stepLev levSuperoptBytes
      ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9' xv nxv mh r13_0 r14_0 r15_0, f25, stackMem0, ymm0, vzu0, 0x18f⟩ =
      some ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9' xv nxv mh r13_0 r14_0 r15_0, flagsOfSub r9' rcx0, stackMem0, ymm0, vzu0, 0x192⟩ :=
    stepLev_of_fast (inst := .cmpRR .r9 .rcx) (len := 3) rfl
      (by simp only [execLevInst, mkRegs])
  have hs26 : stepLev levSuperoptBytes
      ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9' xv nxv mh r13_0 r14_0 r15_0, flagsOfSub r9' rcx0, stackMem0, ymm0, vzu0, 0x192⟩ =
      some ⟨mkRegs rax2 rcx0 rdx0 rbxIn rsp0 ph vn' rdi0 vp' r9' xv nxv mh r13_0 r14_0 r15_0, flagsOfSub r9' rcx0, stackMem0, ymm0, vzu0, nextPc⟩ :=
    stepLev_of_fast (inst := .jccRel32 .b 0xffffff98#32) (len := 6) rfl
      (by
        simp only [execLevInst, evalLevCond_b_sub]
        by_cases hlt : r9'.toNat < rcx0.toNat
        · have hrel : applyRel32 0x198 0xffffff98#32 = some 0x130 := rfl
          simp only [hlt, decide_true, ↓reduceIte, hrel, nextPc]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, nextPc])
  exact execLevN_cons hs20 (execLevN_cons hs21 (execLevN_cons hs22 (execLevN_cons hs23
    (execLevN_cons hs24 (execLevN_cons hs25 (execLevN_cons hs26 rfl))))))

/-- **Theorem (`levSuperopt_w1_body_step_sound`)**:
    Executes ALL 27 instructions of the superoptimized `W == 1` BMI1 Myers hot loop
    (`frag03_w1_loop`, `0x130..0x192` of `levSuperoptBytes`) on arbitrary `stackMem0 : Mem`
    holding `y[j] = b` at `[r9]` and `PEQ[b] = eq` at `[rdi + b*8]`.
    Proves that:
    - `(r8, rsi)` becomes the EXACT Myers 1-word update `bmi1Word1Step eq pv mv`
      (= `NobleByteLev.update` via `myers_word1_bmi1_eq_noble`),
    - `rax` updates by `+ph[m-1] - mh[m-1]` via `bt`/`adc`/`sbb`,
    - `mem` is completely unchanged (`mem = stackMem0`),
    - `r9` advances by 1 and `pc` loops to `0x130` (if `r9+1 < rcx`) or exits to `0x198` (if equal). -/
theorem levSuperopt_w1_body_step_sound
    (regs0 : RegFile) (flags0 : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (b : UInt8) (eq : W64) (mMinus1 : Nat)
    (hm : mMinus1 < 64)
    (hrdx : regs0 .rdx = BitVec.ofNat 64 mMinus1)
    (hb : stackMem0 (regs0 .r9) = b)
    (hpeq : readMem64Le stackMem0 (regs0 .rdi + (BitVec.zeroExtend 64 b.toBitVec <<< 3)) = eq)
    (_hstep_nowrap : (regs0 .r9).toNat + 1 < 2 ^ 64) :
    let pv := regs0 .r8
    let mv := regs0 .rsi
    let res := bmi1Word1Step eq pv mv
    let ph := res.2.2.1
    let mh := res.2.2.2
    let nextPc := if (regs0 .r9 + 1#64).toNat < (regs0 .rcx).toNat then 0x130 else 0x198
    ∃ s1, execLevN levSuperoptBytes 27 ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0x130⟩ = some s1 ∧
      s1.pc = nextPc ∧
      s1.mem = stackMem0 ∧
      s1.regs .r8 = res.1 ∧
      s1.regs .rsi = res.2.1 ∧
      s1.regs .rax = regs0 .rax + NobleByteLev.inject (ph.getLsbD mMinus1)
                                - NobleByteLev.inject (mh.getLsbD mMinus1) ∧
      s1.regs .r9 = regs0 .r9 + 1#64 ∧
      s1.regs .rdi = regs0 .rdi ∧
      s1.regs .rcx = regs0 .rcx ∧
      s1.regs .rdx = regs0 .rdx ∧
      s1.regs .r13 = regs0 .r13 ∧
      s1.regs .r14 = regs0 .r14 ∧
      s1.regs .r15 = regs0 .r15 ∧
      s1.regs .rsp = regs0 .rsp := by
  intro pv mv res ph mh nextPc
  have hmMod : (regs0 .rdx).toNat % 64 = mMinus1 := by rw [hrdx]; simp; omega
  have hst : (⟨regs0, flags0, stackMem0, ymm0, vzu0, 0x130⟩ : LevState) =
      ⟨mkRegs (regs0 .rax) (regs0 .rcx) (regs0 .rdx) (regs0 .rbx) (regs0 .rsp)
        (regs0 .rbp) mv (regs0 .rdi) pv (regs0 .r9) (regs0 .r10) (regs0 .r11)
        (regs0 .r12) (regs0 .r13) (regs0 .r14) (regs0 .r15),
       flags0, stackMem0, ymm0, vzu0, 0x130⟩ := by
    congr 1; exact mkRegs_eta regs0
  rw [hst]
  -- Abstract intermediate words into free variables so `nanoda_bin` checks `execLevN_append`
  -- in O(1) without ever unfolding `bmi1Word1Step` during unification!
  have hstep : ∀ (t nvpNeq xv nxv phV mhV vn' nSpXv vp' : W64),
      t = eq &&& pv →
      nvpNeq = (~~~pv) &&& ~~~eq →
      xv = eq ||| mv →
      nxv = (~~~mv) &&& ~~~eq →
      phV = ((~~~(t + pv)) &&& nvpNeq) ||| mv →
      mhV = ((~~~(t + pv)) &&& pv) ||| t →
      vn' = (phV + phV + 1#64) &&& xv →
      nSpXv = (~~~(phV + phV + 1#64)) &&& nxv →
      vp' = (mhV + mhV) ||| nSpXv →
      execLevN levSuperoptBytes 27
        ⟨mkRegs (regs0 .rax) (regs0 .rcx) (regs0 .rdx) (regs0 .rbx) (regs0 .rsp)
          (regs0 .rbp) mv (regs0 .rdi) pv (regs0 .r9) (regs0 .r10) (regs0 .r11)
          (regs0 .r12) (regs0 .r13) (regs0 .r14) (regs0 .r15),
         flags0, stackMem0, ymm0, vzu0, 0x130⟩ =
      some ⟨mkRegs (regs0 .rax + NobleByteLev.inject (phV.getLsbD mMinus1)
                      - NobleByteLev.inject (mhV.getLsbD mMinus1))
          (regs0 .rcx) (regs0 .rdx) nSpXv (regs0 .rsp) phV vn' (regs0 .rdi) vp'
          (regs0 .r9 + 1#64) xv nxv mhV (regs0 .r13) (regs0 .r14) (regs0 .r15),
        flagsOfSub (regs0 .r9 + 1#64) (regs0 .rcx), stackMem0, ymm0, vzu0, nextPc⟩ := by
    intro t nvpNeq xv nxv phV mhV vn' nSpXv vp' ht hnvp hxv hnxv hph hmh hvn hnsp hvp
    have hp1 := w1_body_part1 (regs0 .rax) (regs0 .rcx) (regs0 .rdx) (regs0 .rbx) (regs0 .rsp)
      (regs0 .rbp) mv (regs0 .rdi) pv (regs0 .r9) (regs0 .r10) (regs0 .r11) (regs0 .r12)
      (regs0 .r13) (regs0 .r14) (regs0 .r15) flags0 stackMem0 ymm0 vzu0 b eq hb hpeq
    dsimp only at hp1
    rw [← ht, ← hnvp, ← hxv, ← hnxv] at hp1
    have hp2 := w1_body_part2 (regs0 .rax) (regs0 .rcx) (regs0 .rdx) t (regs0 .rsp)
      nvpNeq mv (regs0 .rdi) pv (regs0 .r9) xv nxv
      (regs0 .r12) (regs0 .r13) (regs0 .r14) (regs0 .r15)
      (flagsOfLogic nxv) stackMem0 ymm0 vzu0
    dsimp only at hp2
    rw [← hph, ← hmh] at hp2
    have hp3 := w1_body_part3 (regs0 .rax) (regs0 .rcx) (regs0 .rdx) t (regs0 .rsp)
      phV mv (regs0 .rdi) pv (regs0 .r9) xv nxv mhV
      (regs0 .r13) (regs0 .r14) (regs0 .r15) (flagsOfLogic mhV) stackMem0 ymm0 vzu0
    dsimp only at hp3
    rw [← hvn, ← hnsp, ← hvp] at hp3
    have hp4 := w1_body_part4 (regs0 .rax) (regs0 .rcx) (regs0 .rdx) nSpXv (regs0 .rsp)
      phV vn' (regs0 .rdi) vp' (regs0 .r9) xv nxv mhV
      (regs0 .r13) (regs0 .r14) (regs0 .r15) (flagsOfLogic vp') stackMem0 ymm0 vzu0 mMinus1 hmMod
    exact execLevN_append levSuperoptBytes 20 7
      (execLevN_append levSuperoptBytes 14 6
        (execLevN_append levSuperoptBytes 9 5 hp1 hp2) hp3) hp4
  have h27 := hstep _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨_, h27, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem (`levSuperopt_w1_loop_and_epilogue_refines_spec`)**:
    UNIVERSALLY QUANTIFIED end-to-end soundness of the `W == 1` (`2 ≤ m ≤ 64`) BMI1 machine
    loop + 3-pop epilogue (`0x130..0x19c` of `levSuperoptBytes`) on arbitrary `stackMem0 : Mem`!
    For EVERY pattern `x` (`1 ≤ x.length ≤ 64`), EVERY non-empty text `y` (`y.length ≤ 1073741823`),
    arbitrary saved callee-saved values `(rbx0, rbp0, r12_0)` at `[rsp..rsp+24)`, and arbitrary
    `stackMem0` holding `y` and `PEQ[b] = mask x b`:
    Executing `levSuperoptBytes` from `pc = 0x130` terminates at `ret` (`0x19c`) with:
    1. `sFin.regs .rax = BitVec.ofNat 64 (NobleByteLev.D x y)` (exact Levenshtein distance!),
    2. `NobleByteLev.Optimal x y (sFin.regs .rax).toNat`,
    3. `sFin.mem = stackMem0` (ZERO inner-loop or epilogue memory writes!),
    4. Exact SysV callee-saved restoration (`rbx = rbx0, rbp = rbp0, r12 = r12_0, r13..r15 unchanged, rsp = rsp0`)! -/
theorem levSuperopt_w1_loop_and_epilogue_refines_spec
    (x y : Bytes) (hx1 : 0 < x.length) (hx64 : x.length ≤ 64)
    (hy1 : 0 < y.length) (hyMax : y.length ≤ 1073741823)
    (stackMem0 : Mem) (yBase peqBase rsp0 rbx0 rbp0 r12_0 : W64)
    (hNoWrap : yBase.toNat + y.length < 2 ^ 64)
    (hSavedR12 : readMem64Le stackMem0 (rsp0 - 24#64) = r12_0)
    (hSavedRbp : readMem64Le stackMem0 (rsp0 - 16#64) = rbp0)
    (hSavedRbx : readMem64Le stackMem0 (rsp0 - 8#64) = rbx0)
    (hY : ∀ i (hi : i < y.length), stackMem0 (yBase + BitVec.ofNat 64 i) = y[i])
    (hPeq : ∀ b : UInt8,
      readMem64Le stackMem0 (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 3)) =
        NobleByteLev.mask (NobleByteLev.seed x 0) b)
    (regsInit : RegFile) (flagsInit : X86Flags) (ymm0 vzu0 : Bool)
    (hr8  : regsInit .r8 = BitVec.allOnes 64)
    (hrsi : regsInit .rsi = 0#64)
    (hrax : regsInit .rax = BitVec.ofNat 64 x.length)
    (hrdx : regsInit .rdx = BitVec.ofNat 64 (x.length - 1))
    (hr9  : regsInit .r9 = yBase)
    (hrcx : regsInit .rcx = yBase + BitVec.ofNat 64 y.length)
    (hrdi : regsInit .rdi = peqBase)
    (hrsp : regsInit .rsp = rsp0 - 24#64) :
    ∃ k sFin,
      execLev levSuperoptBytes k ⟨regsInit, flagsInit, stackMem0, ymm0, vzu0, 0x130⟩ = some sFin ∧
      sFin.regs .rax = BitVec.ofNat 64 (NobleByteLev.D x y) ∧
      (sFin.regs .rax).toNat = NobleByteLev.D x y ∧
      NobleByteLev.Optimal x y (sFin.regs .rax).toNat ∧
      sFin.mem = stackMem0 ∧
      sFin.regs .rbx = rbx0 ∧ sFin.regs .rbp = rbp0 ∧ sFin.regs .r12 = r12_0 ∧
      sFin.regs .r13 = regsInit .r13 ∧ sFin.regs .r14 = regsInit .r14 ∧
      sFin.regs .r15 = regsInit .r15 ∧ sFin.regs .rsp = rsp0 := by
  have hloop : ∀ (ys pre_y : Bytes) (blk : NobleByteLev.Block)
      (regs : RegFile) (flags : X86Flags) (ymm vzu : Bool),
      0 < ys.length →
      pre_y.length + ys.length = y.length →
      blk.x = x → blk.pad = 0 →
      NobleByteLev.Rows pre_y [] [blk] x →
      regs .r8 = blk.v.p →
      regs .rsi = blk.v.m →
      regs .rax = BitVec.ofNat 64 (NobleByteLev.D x pre_y) →
      regs .rdx = BitVec.ofNat 64 (x.length - 1) →
      regs .r9 = yBase + BitVec.ofNat 64 pre_y.length →
      regs .rcx = yBase + BitVec.ofNat 64 y.length →
      regs .rdi = peqBase →
      regs .r13 = regsInit .r13 →
      regs .r14 = regsInit .r14 →
      regs .r15 = regsInit .r15 →
      regs .rsp = rsp0 - 24#64 →
      (∀ i (hi : i < ys.length), stackMem0 (yBase + BitVec.ofNat 64 (pre_y.length + i)) = ys[i]) →
      ∃ k sFin,
        execLev levSuperoptBytes k ⟨regs, flags, stackMem0, ymm, vzu, 0x130⟩ = some sFin ∧
        sFin.regs .rax = BitVec.ofNat 64 (NobleByteLev.D x (pre_y ++ ys)) ∧
        sFin.mem = stackMem0 ∧
        sFin.regs .rbx = rbx0 ∧ sFin.regs .rbp = rbp0 ∧ sFin.regs .r12 = r12_0 ∧
        sFin.regs .r13 = regsInit .r13 ∧ sFin.regs .r14 = regsInit .r14 ∧
        sFin.regs .r15 = regsInit .r15 ∧ sFin.regs .rsp = rsp0 := by
    intro ys
    induction ys with
    | nil => intro _ _ _ _ _ _ hpos; simp at hpos
    | cons b ys' ih =>
      intro pre_y blk regs flags ymm vzu _ hlen hbx hbpad hrows hr8_ hrsi_ hrax_ hrdx_
            hr9_ hrcx_ hrdi_ hr13_ hr14_ hr15_ hrsp_ hmem
      have hb0 : stackMem0 (regs .r9) = b := by
        rw [hr9_]; have h := hmem 0 (by simp); simpa using h
      have hmaskEq : NobleByteLev.mask (NobleByteLev.seed x 0) b = NobleByteLev.mask blk b := by
        unfold NobleByteLev.mask NobleByteLev.seed
        rw [hbx, hbpad]
      have hpeq' : readMem64Le stackMem0 (regs .rdi + (BitVec.zeroExtend 64 b.toBitVec <<< 3)) =
          NobleByteLev.mask blk b := by
        rw [hrdi_, hPeq b, hmaskEq]
      have hr9Nat : (regs .r9).toNat = yBase.toNat + pre_y.length := by
        rw [hr9_]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hrcxNat : (regs .rcx).toNat = yBase.toNat + y.length := by
        rw [hrcx_]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hstep := levSuperopt_w1_body_step_sound regs flags stackMem0 ymm vzu b
        (NobleByteLev.mask blk b) (x.length - 1) (by omega) hrdx_ hb0 hpeq' (by omega)
      obtain ⟨s1, hex1, hpc1, hmem1, hr8_1, hrsi_1, hrax_1, hr9_1, hrdi_1, hrcx_1, hrdx_1,
              hr13_1, hr14_1, hr15_1, hrsp_1⟩ := hstep
      have hmy := myers_word1_bmi1_eq_noble (NobleByteLev.mask blk b) blk.v.p blk.v.m
      have hadv := NobleByteLev.rows_advance b NobleByteLev.first hrows
        (by simp [NobleByteLev.nil_D, NobleByteLev.Delta, NobleByteLev.first])
      have hscoreEq : s1.regs .rax = BitVec.ofNat 64 (NobleByteLev.D x (pre_y ++ [b])) := by
        rw [hrax_1, hrax_, hr8_, hrsi_]
        have hph : (bmi1Word1Step (NobleByteLev.mask blk b) blk.v.p blk.v.m).2.2.1 =
            (NobleByteLev.horizontal blk.v (NobleByteLev.mask blk b) false).p := by
          rw [hmy]
        have hmh : (bmi1Word1Step (NobleByteLev.mask blk b) blk.v.p blk.v.m).2.2.2 =
            (NobleByteLev.horizontal blk.v (NobleByteLev.mask blk b) false).m := by
          rw [hmy]
        rw [hph, hmh]
        have hedge : (NobleByteLev.advance b [blk] NobleByteLev.first).2 =
            NobleByteLev.bits (NobleByteLev.horizontal blk.v (NobleByteLev.mask blk b) false)
              (x.length - 1) := by
          simp only [NobleByteLev.advance, NobleByteLev.update, hbpad, hbx, NobleByteLev.first]
          by_cases h64 : x.length = 64
          · simp only [h64, ↓reduceIte, Nat.reduceSub, NobleByteLev.bits, NobleByteLev.carryOut_eq_mh]
          · simp only [h64, ↓reduceIte]
            cases hk : x.length with
            | zero => omega
            | succ k' => simp [NobleByteLev.incoming]
        have hdEq := hadv.2.1
        rw [hedge] at hdEq
        exact bv64_score_update hdEq.symm
      have hr9Plus : (regs .r9 + 1#64).toNat = yBase.toNat + (pre_y.length + 1) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [hr9Nat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      cases ys' with
      | nil =>
        have hdone : ¬((regs .r9 + 1#64).toNat < (regs .rcx).toNat) := by
          rw [hr9Plus, hrcxNat]; simp at hlen; omega
        have hpcEnd : s1.pc = 0x198 := by rw [hpc1, if_neg hdone]
        -- Execute 3-pop + ret epilogue (`0x198..0x19c`)!
        have hp1 : decodeLevAt levSuperoptBytes 0x198 = some (.pop .r12, 2) := decodeLevAtFast_sound rfl
        have hp2 : decodeLevAt levSuperoptBytes 0x19a = some (.pop .rbp, 1) := decodeLevAtFast_sound rfl
        have hp3 : decodeLevAt levSuperoptBytes 0x19b = some (.pop .rbx, 1) := decodeLevAtFast_sound rfl
        have hp4 : decodeLevAt levSuperoptBytes 0x19c = some (.ret, 1) := decodeLevAtFast_sound rfl
        have hsp16 : rsp0 - 24#64 + 8#64 = rsp0 - 16#64 := by bv_omega
        have hsp8  : rsp0 - 16#64 + 8#64 = rsp0 - 8#64 := by bv_omega
        have hsp0  : rsp0 - 8#64 + 8#64 = rsp0 := by bv_omega
        have hepi : ∃ sFin, execLev levSuperoptBytes 4 s1 = some sFin ∧
            sFin.regs .rax = s1.regs .rax ∧ sFin.mem = stackMem0 ∧
            sFin.regs .rbx = rbx0 ∧ sFin.regs .rbp = rbp0 ∧ sFin.regs .r12 = r12_0 ∧
            sFin.regs .r13 = regsInit .r13 ∧ sFin.regs .r14 = regsInit .r14 ∧
            sFin.regs .r15 = regsInit .r15 ∧ sFin.regs .rsp = rsp0 := by
          cases s1 with
          | mk r1 f1 m1 ym1 vz1 pc1 =>
            dsimp only at hpcEnd hmem1 hrsp_1 hr13_1 hr14_1 hr15_1
            subst hpcEnd; subst hmem1
            simp only [execLev, hp1, hp2, hp3, hp4, execLevInst]
            simp [updateReg, hrsp_1, hrsp_, hSavedR12, hsp16, hSavedRbp, hsp8, hSavedRbx, hsp0,
              hr13_1, hr13_, hr14_1, hr14_, hr15_1, hr15_]
        obtain ⟨sFin, hexEpi, hraxEpi, hmemEpi, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩ := hepi
        refine ⟨27 + 4, sFin, execLevN_then_execLev levSuperoptBytes 27 4 hex1 hexEpi, ?_,
          hmemEpi, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E, hrspE⟩
        rw [hraxEpi, hscoreEq]
      | cons b2 ys'' =>
        have hcont : (regs .r9 + 1#64).toNat < (regs .rcx).toNat := by
          rw [hr9Plus, hrcxNat]; simp at hlen; omega
        have hpcLoop : s1.pc = 0x130 := by rw [hpc1, if_pos hcont]
        let blk' : NobleByteLev.Block :=
          (NobleByteLev.update blk NobleByteLev.first b).1
        have hrows' : NobleByteLev.Rows (pre_y ++ [b]) [] [blk'] x := by
          simpa [NobleByteLev.advance, blk'] using hadv.1
        have hmem' : ∀ i (hi : i < (b2 :: ys'').length),
            stackMem0 (yBase + BitVec.ofNat 64 ((pre_y ++ [b]).length + i)) = (b2 :: ys'')[i] := by
          intro i hi
          have h := hmem (i + 1) (by simp at hi ⊢; omega)
          have hadd : pre_y.length + (i + 1) = (pre_y ++ [b]).length + i := by simp; omega
          rw [hadd] at h
          simpa using h
        have hr9_next : s1.regs .r9 = yBase + BitVec.ofNat 64 (pre_y ++ [b]).length := by
          rw [hr9_1, hr9_]
          simp only [List.length_append, List.length_singleton]
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add]
        have hr8_next : s1.regs .r8 = blk'.v.p := by
          rw [hr8_1, hr8_, hrsi_, hmy]; simp [blk', NobleByteLev.update, hbpad, NobleByteLev.first]
        have hrsi_next : s1.regs .rsi = blk'.v.m := by
          rw [hrsi_1, hr8_, hrsi_, hmy]; simp [blk', NobleByteLev.update, hbpad, NobleByteLev.first]
        cases hs1eq : s1 with
        | mk r1 f1 m1 ym1 vz1 pc1 =>
          rw [hs1eq] at hex1 hpcLoop hmem1 hr8_next hrsi_next hscoreEq hrdx_1 hr9_next hrcx_1 hrdi_1 hr13_1 hr14_1 hr15_1 hrsp_1
          dsimp only at hpcLoop hmem1 hr8_next hrsi_next hscoreEq hrdx_1 hr9_next hrcx_1 hrdi_1 hr13_1 hr14_1 hr15_1 hrsp_1
          subst hpcLoop; subst hmem1
          obtain ⟨k', sFin, hex', hrax', hmem', hrbx', hrbp', hr12', hr13', hr14', hr15', hrsp'⟩ :=
            ih (pre_y ++ [b]) blk' r1 f1 ym1 vz1 (by simp) (by simp at hlen ⊢; omega)
              (by simpa [blk', NobleByteLev.update] using hbx)
              (by simpa [blk', NobleByteLev.update] using hbpad)
              hrows' hr8_next hrsi_next hscoreEq
              (hrdx_1.trans hrdx_) hr9_next (hrcx_1.trans hrcx_) (hrdi_1.trans hrdi_)
              (hr13_1.trans hr13_) (hr14_1.trans hr14_) (hr15_1.trans hr15_) (hrsp_1.trans hrsp_) hmem'
          refine ⟨27 + k', sFin, execLevN_then_execLev levSuperoptBytes 27 k' hex1 hex', ?_,
            hmem', hrbx', hrbp', hr12', hr13', hr14', hr15', hrsp'⟩
          simpa [List.append_assoc] using hrax'
  have hrows0 : NobleByteLev.Rows [] [] [NobleByteLev.seed x 0] x := by
    refine .cons ⟨hx1, ?_, .inl rfl, ?_⟩ (.nil x)
    · change 0 + x.length ≤ 64; omega
    · intro i hi
      change i < x.length at hi
      simp only [NobleByteLev.D_nil, NobleByteLev.atColumn, List.nil_append, List.length_take,
        NobleByteLev.seed, NobleByteLev.bits, BitVec.getLsbD_allOnes,
        Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi, NobleByteLev.Delta,
        Nat.zero_add, show i < 64 by omega]
      simp
  obtain ⟨k, sFin, hex, hraxFin, hmemFin, hrbx, hrbp, hr12, hr13, hr14, hr15, hrspFin⟩ :=
    hloop y [] (NobleByteLev.seed x 0) regsInit flagsInit ymm0 vzu0 hy1 (by simp) rfl rfl hrows0
      hr8 hrsi (by simpa [NobleByteLev.D_nil] using hrax) hrdx (by simpa using hr9) hrcx hrdi
      rfl rfl rfl hrsp (by simpa using hY)
  simp only [List.nil_append] at hraxFin
  have hDle : NobleByteLev.D x y ≤ x.length + y.length := by
    have hsplitLast : ∀ l : Bytes, l ≠ [] → ∃ p a, p.length + 1 = l.length ∧ p ++ [a] = l := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons c cs ih =>
        intro _
        cases cs with
        | nil => exact ⟨[], c, rfl, rfl⟩
        | cons d ds =>
          obtain ⟨p, a, hl, heq⟩ := ih (by simp)
          exact ⟨c :: p, a, by simp [hl], by simp [heq]⟩
    have hal : NobleByteLev.Align x y (x.length + y.length) := by
      have hdel : ∀ (n : Nat) (l : Bytes), l.length = n → NobleByteLev.Align l [] n := by
        intro n; induction n with
        | zero => intro l hl; cases l with | nil => exact .nil | cons _ _ => simp at hl
        | succ n ih =>
          intro l hl
          have hne : l ≠ [] := by intro h; subst h; simp at hl
          obtain ⟨p, a, hpl, heq⟩ := hsplitLast l hne
          rw [← heq]
          exact NobleByteLev.Align.del p [] a n (ih p (by omega))
      have hins : ∀ (n : Nat) (l2 : Bytes), l2.length = n → NobleByteLev.Align x l2 (x.length + n) := by
        intro n; induction n with
        | zero => intro l2 hl; cases l2 with | nil => simpa using hdel x.length x rfl | cons _ _ => simp at hl
        | succ n ih =>
          intro l2 hl
          have hne : l2 ≠ [] := by intro h; subst h; simp at hl
          obtain ⟨p, a, hpl, heq⟩ := hsplitLast l2 hne
          rw [← heq]
          have h := NobleByteLev.Align.ins x p a (x.length + n) (ih p (by omega))
          simpa [Nat.add_assoc] using h
      exact hins y.length y rfl
    exact (NobleByteLev.D_optimal x y).2 _ hal
  have hraxNat : (sFin.regs .rax).toNat = NobleByteLev.D x y := by
    rw [hraxFin]; simp; omega
  exact ⟨k, sFin, hex, hraxFin, hraxNat, hraxNat ▸ NobleByteLev.D_optimal x y,
    hmemFin, hrbx, hrbp, hr12, hr13, hr14, hr15, hrspFin⟩

/-! ### Section 5B: Direct Machine-Code Soundness for `W == 4` Register-Resident Path
    and General Multi-Word 4-Unrolled Chained-`adc` + Score + Epilogue Paths -/

/-- **Theorem (`levSuperopt_w4_adc_chain_machine_sound`)**:
    Executes ALL 18 instructions of the `W == 4` register-resident (`256×256`) row-header +
    4-word hardware `add`/`adc`/`adc`/`adc` carry chain (`0x290..0x2de`, `frag06_w4_row_adc`)
    on `levSuperoptBytes` with arbitrary `stackMem0 : Mem`!
    Proves that:
    - `(rax, rbx, rcx, rdx)` hold the exact 4 chained Myers horizontal sums,
    - `flags.cf` equals `BitVec.carry 64 (eq3 & pv3) pv3 c3 = (horizontal v3 eq3 c3).m[63]`,
    - All 8 DP state registers (`r8..r15`) are preserved untouched,
    - The ONLY memory write is advancing the row pointer `[rsp+8]` by 1 (ZERO DP-array writes!). -/
theorem levSuperopt_w4_adc_chain_machine_sound
    (regs0 : RegFile) (flags0 : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (peqBase yPtr yEnd : W64) (b : UInt8) (eq0 eq1 eq2 eq3 : W64)
    (hlt : yPtr.toNat < yEnd.toNat)
    (hSp0  : readMem64Le stackMem0 (regs0 .rsp) = peqBase)
    (hSp8  : readMem64Le stackMem0 (regs0 .rsp + 8#64) = yPtr)
    (hSp10 : readMem64Le stackMem0 (regs0 .rsp + 16#64) = yEnd)
    (hY    : stackMem0 yPtr = b)
    (hDisjSp0 : rangesDisjoint (regs0 .rsp) 8 (regs0 .rsp + 8#64) 8)
    (hDisjPeq0 : rangesDisjoint (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5)) 8 (regs0 .rsp + 8#64) 8)
    (hDisjPeq1 : rangesDisjoint (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) + 8#64) 8 (regs0 .rsp + 8#64) 8)
    (hDisjPeq2 : rangesDisjoint (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) + 16#64) 8 (regs0 .rsp + 8#64) 8)
    (hDisjPeq3 : rangesDisjoint (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) + 24#64) 8 (regs0 .rsp + 8#64) 8)
    (hEq0 : readMem64Le stackMem0 (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5)) = eq0)
    (hEq1 : readMem64Le stackMem0 (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) + 8#64) = eq1)
    (hEq2 : readMem64Le stackMem0 (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) + 16#64) = eq2)
    (hEq3 : readMem64Le stackMem0 (peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) + 24#64) = eq3) :
    let pv0 := regs0 .r8; let pv1 := regs0 .r10; let pv2 := regs0 .r12; let pv3 := regs0 .r14
    let c1 := BitVec.carry 64 (eq0 &&& pv0) pv0 false
    let c2 := BitVec.carry 64 (eq1 &&& pv1) pv1 c1
    let c3 := BitVec.carry 64 (eq2 &&& pv2) pv2 c2
    let c4 := BitVec.carry 64 (eq3 &&& pv3) pv3 c3
    ∃ s1, execLevN levSuperoptBytes 22 ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0x290⟩ = some s1 ∧
      s1.pc = 0x2e1 ∧
      s1.mem = writeMem64Le stackMem0 (regs0 .rsp + 8#64) (yPtr + 1#64) ∧
      s1.regs .rbp = peqBase + (BitVec.zeroExtend 64 b.toBitVec <<< 5) ∧
      s1.regs .rax = (eq0 &&& pv0) + pv0 ∧
      s1.regs .rbx = (eq1 &&& pv1) + pv1 + NobleByteLev.inject c1 ∧
      s1.regs .rcx = (eq2 &&& pv2) + pv2 + NobleByteLev.inject c2 ∧
      s1.regs .rdx = (eq3 &&& pv3) + pv3 + NobleByteLev.inject c3 ∧
      s1.flags.cf = c4 ∧
      s1.regs .r8 = pv0 ∧ s1.regs .r9 = regs0 .r9 ∧
      s1.regs .r10 = pv1 ∧ s1.regs .r11 = regs0 .r11 ∧
      s1.regs .r12 = pv2 ∧ s1.regs .r13 = regs0 .r13 ∧
      s1.regs .r14 = pv3 ∧ s1.regs .r15 = regs0 .r15 ∧
      s1.regs .rsp = regs0 .rsp := by
  intro pv0 pv1 pv2 pv3 c1 c2 c3 c4
  let rax0 := regs0 .rax; let rcx0 := regs0 .rcx; let rdx0 := regs0 .rdx; let rbx0 := regs0 .rbx
  let rsp0 := regs0 .rsp; let rbp0 := regs0 .rbp; let rsi0 := regs0 .rsi; let rdi0 := regs0 .rdi
  let r9_0 := regs0 .r9; let r11_0 := regs0 .r11; let r13_0 := regs0 .r13; let r15_0 := regs0 .r15
  have hregs0 : regs0 = mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 rsi0 rdi0 pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0 :=
    mkRegs_eta regs0
  let bExt := BitVec.zeroExtend 64 b.toBitVec
  let bShl := bExt <<< 5
  let peqRow := peqBase + bShl
  let mem1 := writeMem64Le stackMem0 (rsp0 + 8#64) (yPtr + 1#64)
  have hSp0' : readMem64Le mem1 rsp0 = peqBase := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hDisjSp0, hSp0]
  have hEq0' : readMem64Le mem1 peqRow = eq0 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hDisjPeq0, hEq0]
  have hEq1' : readMem64Le mem1 (peqRow + 8#64) = eq1 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hDisjPeq1, hEq1]
  have hEq2' : readMem64Le mem1 (peqRow + 16#64) = eq2 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hDisjPeq2, hEq2]
  have hEq3' : readMem64Le mem1 (peqRow + 24#64) = eq3 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hDisjPeq3, hEq3]
  have hpeqComm : bShl + peqBase = peqRow := BitVec.add_comm _ _
  let t0 := eq0 &&& pv0; let t1 := eq1 &&& pv1; let t2 := eq2 &&& pv2; let t3 := eq3 &&& pv3
  let u0 := t0 + pv0
  let u1 := t1 + pv1 + NobleByteLev.inject c1
  let u2 := t2 + pv2 + NobleByteLev.inject c2
  let u3 := t3 + pv3 + NobleByteLev.inject c3
  let fCmp := flagsOfSub yPtr yEnd
  let fInc : X86Flags := { fCmp with zf := (yPtr + 1#64 == 0#64), sf := (yPtr + 1#64).getLsbD 63 }
  let fShl := flagsOfLogic bShl
  let fAddRbp := flagsOfAdd bShl peqBase false
  let fAnd0 := flagsOfLogic t0; let fAnd1 := flagsOfLogic t1
  let fAnd2 := flagsOfLogic t2; let fAnd3 := flagsOfLogic t3
  let fAdc0 := flagsOfAdd t0 pv0 false
  let fAdc1 := flagsOfAdd t1 pv1 c1
  let fAdc2 := flagsOfAdd t2 pv2 c2
  let fAdc3 := flagsOfAdd t3 pv3 c3
  let st0  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 rsi0 rdi0 pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, flags0, stackMem0, ymm0, vzu0, 0x290⟩
  let st1  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 yPtr rdi0 pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, flags0, stackMem0, ymm0, vzu0, 0x295⟩
  let st2  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 yPtr yEnd pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, flags0, stackMem0, ymm0, vzu0, 0x29a⟩
  let st3  : LevState := ⟨st2.regs, fCmp, stackMem0, ymm0, vzu0, 0x29d⟩
  let st4  : LevState := ⟨st2.regs, fCmp, stackMem0, ymm0, vzu0, 0x2a3⟩
  let st5  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 bExt yPtr yEnd pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fCmp, stackMem0, ymm0, vzu0, 0x2a6⟩
  let st6  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 bExt (yPtr + 1#64) yEnd pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fInc, stackMem0, ymm0, vzu0, 0x2a9⟩
  let st7  : LevState := ⟨st6.regs, fInc, mem1, ymm0, vzu0, 0x2ae⟩
  let st8  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 bShl (yPtr + 1#64) yEnd pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fShl, mem1, ymm0, vzu0, 0x2b2⟩
  let st9  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 bShl (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fShl, mem1, ymm0, vzu0, 0x2b6⟩
  let st10 : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAddRbp, mem1, ymm0, vzu0, 0x2b9⟩
  let st11 : LevState := ⟨mkRegs eq0 rcx0 rdx0 rbx0 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAddRbp, mem1, ymm0, vzu0, 0x2bd⟩
  let st12 : LevState := ⟨mkRegs eq0 rcx0 rdx0 eq1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAddRbp, mem1, ymm0, vzu0, 0x2c1⟩
  let st13 : LevState := ⟨mkRegs eq0 eq2 rdx0 eq1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAddRbp, mem1, ymm0, vzu0, 0x2c5⟩
  let st14 : LevState := ⟨mkRegs eq0 eq2 eq3 eq1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAddRbp, mem1, ymm0, vzu0, 0x2c9⟩
  let st15 : LevState := ⟨mkRegs t0 eq2 eq3 eq1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAnd0, mem1, ymm0, vzu0, 0x2cc⟩
  let st16 : LevState := ⟨mkRegs t0 eq2 eq3 t1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAnd1, mem1, ymm0, vzu0, 0x2cf⟩
  let st17 : LevState := ⟨mkRegs t0 t2 eq3 t1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAnd2, mem1, ymm0, vzu0, 0x2d2⟩
  let st18 : LevState := ⟨mkRegs t0 t2 t3 t1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAnd3, mem1, ymm0, vzu0, 0x2d5⟩
  let st19 : LevState := ⟨mkRegs u0 t2 t3 t1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAdc0, mem1, ymm0, vzu0, 0x2d8⟩
  let st20 : LevState := ⟨mkRegs u0 t2 t3 u1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAdc1, mem1, ymm0, vzu0, 0x2db⟩
  let st21 : LevState := ⟨mkRegs u0 u2 t3 u1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAdc2, mem1, ymm0, vzu0, 0x2de⟩
  let st22 : LevState := ⟨mkRegs u0 u2 u3 u1 rsp0 peqRow (yPtr + 1#64) peqBase pv0 r9_0 pv1 r11_0 pv2 r13_0 pv3 r15_0, fAdc3, mem1, ymm0, vzu0, 0x2e1⟩
  have hNotAe : evalLevCond .ae fCmp = false := by
    simp [fCmp, evalLevCond_ae_sub]; omega
  have hs00 : stepLev levSuperoptBytes st0 = some st1 :=
    stepLev_of_fast (inst := .load64 .rsi ⟨.rsp, none, 8#64⟩) (len := 5) rfl
      (by simp only [execLevInst, evalAddr, st0, st1, mkRegs, BitVec.add_zero, rsp0, hSp8]; congr 2; funext r; cases r <;> rfl)
  have hs01 : stepLev levSuperoptBytes st1 = some st2 :=
    stepLev_of_fast (inst := .load64 .rdi ⟨.rsp, none, 16#64⟩) (len := 5) rfl
      (by simp only [execLevInst, evalAddr, st1, st2, mkRegs, BitVec.add_zero, rsp0, hSp10]; congr 2; funext r; cases r <;> rfl)
  have hs02 : stepLev levSuperoptBytes st2 = some st3 :=
    stepLev_of_fast (inst := .cmpRR .rsi .rdi) (len := 3) rfl
      (by simp only [execLevInst, st2, st3, fCmp, mkRegs])
  have hs03 : stepLev levSuperoptBytes st3 = some st4 :=
    stepLev_of_fast (inst := .jccRel32 .ae 0x171#32) (len := 6) rfl
      (by simp only [execLevInst, st3, st4, hNotAe, Bool.false_eq_true, ↓reduceIte])
  have hs04 : stepLev levSuperoptBytes st4 = some st5 :=
    stepLev_of_fast (inst := .movzxU8 .rbp ⟨.rsi, none, 0#64⟩) (len := 3) rfl
      (by simp only [execLevInst, evalAddr, st4, st5, st2, mkRegs, BitVec.add_zero, hY]; congr 2; funext r; cases r <;> rfl)
  have hs05 : stepLev levSuperoptBytes st5 = some st6 :=
    stepLev_of_fast (inst := .incR .rsi) (len := 3) rfl
      (by simp only [execLevInst, st5, st6, fInc, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs06 : stepLev levSuperoptBytes st6 = some st7 :=
    stepLev_of_fast (inst := .store64 ⟨.rsp, none, 8#64⟩ .rsi) (len := 5) rfl
      (by simp only [execLevInst, evalAddr, st6, st7, mem1, mkRegs, BitVec.add_zero])
  have hs07 : stepLev levSuperoptBytes st7 = some st8 :=
    stepLev_of_fast (inst := .shlRI8 .rbp (5 : UInt8)) (len := 4) rfl
      (by simp only [execLevInst, st7, st8, st6, fShl, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs08 : stepLev levSuperoptBytes st8 = some st9 :=
    stepLev_of_fast (inst := .load64 .rdi ⟨.rsp, none, 0#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st8, st9, mkRegs, BitVec.add_zero, hSp0']; congr 2; funext r; cases r <;> rfl)
  have hs09 : stepLev levSuperoptBytes st9 = some st10 :=
    stepLev_of_fast (inst := .aluRR .add .rbp .rdi) (len := 3) rfl
      (by simp only [execLevInst, st9, st10, fAddRbp, mkRegs, hpeqComm]; congr 2; funext r; cases r <;> rfl)
  have hs10 : stepLev levSuperoptBytes st10 = some st11 :=
    stepLev_of_fast (inst := .load64 .rax ⟨.rbp, none, 0#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st10, st11, mkRegs, BitVec.add_zero, hEq0']; congr 2; funext r; cases r <;> rfl)
  have hs11 : stepLev levSuperoptBytes st11 = some st12 :=
    stepLev_of_fast (inst := .load64 .rbx ⟨.rbp, none, 8#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st11, st12, mkRegs, BitVec.add_zero, hEq1']; congr 2; funext r; cases r <;> rfl)
  have hs12 : stepLev levSuperoptBytes st12 = some st13 :=
    stepLev_of_fast (inst := .load64 .rcx ⟨.rbp, none, 16#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st12, st13, mkRegs, BitVec.add_zero, hEq2']; congr 2; funext r; cases r <;> rfl)
  have hs13 : stepLev levSuperoptBytes st13 = some st14 :=
    stepLev_of_fast (inst := .load64 .rdx ⟨.rbp, none, 24#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st13, st14, mkRegs, BitVec.add_zero, hEq3']; congr 2; funext r; cases r <;> rfl)
  have hs14 : stepLev levSuperoptBytes st14 = some st15 :=
    stepLev_of_fast (inst := .aluRR .and_ .rax .r8) (len := 3) rfl
      (by simp only [execLevInst, st14, st15, fAnd0, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs15 : stepLev levSuperoptBytes st15 = some st16 :=
    stepLev_of_fast (inst := .aluRR .and_ .rbx .r10) (len := 3) rfl
      (by simp only [execLevInst, st15, st16, fAnd1, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs16 : stepLev levSuperoptBytes st16 = some st17 :=
    stepLev_of_fast (inst := .aluRR .and_ .rcx .r12) (len := 3) rfl
      (by simp only [execLevInst, st16, st17, fAnd2, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs17 : stepLev levSuperoptBytes st17 = some st18 :=
    stepLev_of_fast (inst := .aluRR .and_ .rdx .r14) (len := 3) rfl
      (by simp only [execLevInst, st17, st18, fAnd3, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs18 : stepLev levSuperoptBytes st18 = some st19 :=
    stepLev_of_fast (inst := .aluRR .add .rax .r8) (len := 3) rfl
      (by simp only [execLevInst, st18, st19, fAdc0, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs19 : stepLev levSuperoptBytes st19 = some st20 :=
    stepLev_of_fast (inst := .aluRR .adc .rbx .r10) (len := 3) rfl
      (by simp only [execLevInst, st19, st20, fAdc0, fAdc1, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs20 : stepLev levSuperoptBytes st20 = some st21 :=
    stepLev_of_fast (inst := .aluRR .adc .rcx .r12) (len := 3) rfl
      (by simp only [execLevInst, st20, st21, fAdc1, fAdc2, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs21 : stepLev levSuperoptBytes st21 = some st22 :=
    stepLev_of_fast (inst := .aluRR .adc .rdx .r14) (len := 3) rfl
      (by simp only [execLevInst, st21, st22, fAdc2, fAdc3, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hrun : execLevN levSuperoptBytes 22 st0 = some st22 :=
    execLevN_cons hs00 (execLevN_cons hs01 (execLevN_cons hs02 (execLevN_cons hs03
    (execLevN_cons hs04 (execLevN_cons hs05 (execLevN_cons hs06 (execLevN_cons hs07
    (execLevN_cons hs08 (execLevN_cons hs09 (execLevN_cons hs10 (execLevN_cons hs11
    (execLevN_cons hs12 (execLevN_cons hs13 (execLevN_cons hs14 (execLevN_cons hs15
    (execLevN_cons hs16 (execLevN_cons hs17 (execLevN_cons hs18 (execLevN_cons hs19
    (execLevN_cons hs20 (execLevN_cons hs21 rfl)))))))))))))))))))))
  rw [hregs0]
  exact ⟨st22, hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem (`levSuperopt_w4_epilogue_sound`)**:
    Executes ALL 9 instructions of the `W == 4` 6-push + 72B-frame epilogue (`0x414..0x427`,
    end of `frag10_w4_word3_epi`) on `levSuperoptBytes` with arbitrary `stackMem0 : Mem`.
    Proves exact return value `rax = score`, ZERO memory writes, and exact restoration of
    ALL 7 SysV callee-saved registers (`rbx, rbp, r12, r13, r14, r15, rsp`)! -/
theorem levSuperopt_w4_epilogue_sound
    (regs0 : RegFile) (flags0 : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (rspOrig score rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 : W64)
    (hrsp : regs0 .rsp = rspOrig - 120#64)
    (hScore : readMem64Le stackMem0 (rspOrig - 120#64 + 32#64) = score)
    (hR15 : readMem64Le stackMem0 (rspOrig - 48#64) = r15_0)
    (hR14 : readMem64Le stackMem0 (rspOrig - 40#64) = r14_0)
    (hR13 : readMem64Le stackMem0 (rspOrig - 32#64) = r13_0)
    (hR12 : readMem64Le stackMem0 (rspOrig - 24#64) = r12_0)
    (hRbp : readMem64Le stackMem0 (rspOrig - 16#64) = rbp0)
    (hRbx : readMem64Le stackMem0 (rspOrig - 8#64)  = rbx0) :
    ∃ sFin, execLev levSuperoptBytes 9 ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0x414⟩ = some sFin ∧
      sFin.regs .rax = score ∧
      sFin.mem = stackMem0 ∧
      sFin.regs .rbx = rbx0 ∧ sFin.regs .rbp = rbp0 ∧
      sFin.regs .r12 = r12_0 ∧ sFin.regs .r13 = r13_0 ∧
      sFin.regs .r14 = r14_0 ∧ sFin.regs .r15 = r15_0 ∧
      sFin.regs .rsp = rspOrig := by
  have hd0 : decodeLevAt levSuperoptBytes 0x414 = some (.load64 .rax ⟨.rsp, none, 32#64⟩, 5) := decodeLevAtFast_sound rfl
  have hd1 : decodeLevAt levSuperoptBytes 0x419 = some (.aluRI8 .add .rsp 0x48#8, 4) := decodeLevAtFast_sound rfl
  have hd2 : decodeLevAt levSuperoptBytes 0x41d = some (.pop .r15, 2) := decodeLevAtFast_sound rfl
  have hd3 : decodeLevAt levSuperoptBytes 0x41f = some (.pop .r14, 2) := decodeLevAtFast_sound rfl
  have hd4 : decodeLevAt levSuperoptBytes 0x421 = some (.pop .r13, 2) := decodeLevAtFast_sound rfl
  have hd5 : decodeLevAt levSuperoptBytes 0x423 = some (.pop .r12, 2) := decodeLevAtFast_sound rfl
  have hd6 : decodeLevAt levSuperoptBytes 0x425 = some (.pop .rbp, 1) := decodeLevAtFast_sound rfl
  have hd7 : decodeLevAt levSuperoptBytes 0x426 = some (.pop .rbx, 1) := decodeLevAtFast_sound rfl
  have hd8 : decodeLevAt levSuperoptBytes 0x427 = some (.ret, 1) := decodeLevAtFast_sound rfl
  have h72 : BitVec.signExtend 64 0x48#8 = 72#64 := rfl
  have ha0 : rspOrig - 120#64 + 72#64 = rspOrig - 48#64 := by bv_omega
  have ha1 : rspOrig - 48#64 + 8#64 = rspOrig - 40#64 := by bv_omega
  have ha2 : rspOrig - 40#64 + 8#64 = rspOrig - 32#64 := by bv_omega
  have ha3 : rspOrig - 32#64 + 8#64 = rspOrig - 24#64 := by bv_omega
  have ha4 : rspOrig - 24#64 + 8#64 = rspOrig - 16#64 := by bv_omega
  have ha5 : rspOrig - 16#64 + 8#64 = rspOrig - 8#64 := by bv_omega
  have ha6 : rspOrig - 8#64 + 8#64 = rspOrig := by bv_omega
  simp [execLev, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, execLevInst, evalAddr,
    BitVec.add_zero, updateReg, hrsp, hScore, h72, ha0, hR15, ha1, hR14, ha2, hR13, ha3, hR12,
    ha4, hRbp, ha5, hRbx, ha6]

/-- **Theorem (`levSuperopt_gen_loop4_adc_machine_sound`)**:
    Executes ALL 19 instructions of the general multi-word (`1024×1024` `W = 16`, etc.)
    4-word unrolled hardware `bt`/`adc`/`adc`/`adc`/`adc`/`mov r12d, 0`/`adc r12, 0`
    carry chain (`0x520..0x564`, `frag13_gen_loop4_adc`) on `levSuperoptBytes` with arbitrary
    `stackMem0 : Mem`!
    Proves that `mov r12d, 0` breaks the false dependency while preserving `CF`, yielding
    exact `r12 = inject (carry_out_4)` (`= mh3[63]` via `adc_carry_eq_myers_mh63`) and
    `r13 = inject cin`, with ZERO memory writes! -/
theorem levSuperopt_gen_loop4_adc_machine_sound
    (regs0 : RegFile) (flags0 : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (cin : Bool) (pv0 pv1 pv2 pv3 eq0 eq1 eq2 eq3 : W64)
    (hr12 : regs0 .r12 = NobleByteLev.inject cin)
    (hPv0 : readMem64Le stackMem0 (regs0 .r9) = pv0)
    (hPv1 : readMem64Le stackMem0 (regs0 .r9 + 16#64) = pv1)
    (hPv2 : readMem64Le stackMem0 (regs0 .r9 + 32#64) = pv2)
    (hPv3 : readMem64Le stackMem0 (regs0 .r9 + 48#64) = pv3)
    (hEq0 : readMem64Le stackMem0 (regs0 .r8) = eq0)
    (hEq1 : readMem64Le stackMem0 (regs0 .r8 + 8#64) = eq1)
    (hEq2 : readMem64Le stackMem0 (regs0 .r8 + 16#64) = eq2)
    (hEq3 : readMem64Le stackMem0 (regs0 .r8 + 24#64) = eq3) :
    let c1 := BitVec.carry 64 (eq0 &&& pv0) pv0 cin
    let c2 := BitVec.carry 64 (eq1 &&& pv1) pv1 c1
    let c3 := BitVec.carry 64 (eq2 &&& pv2) pv2 c2
    let c4 := BitVec.carry 64 (eq3 &&& pv3) pv3 c3
    ∃ s1, execLevN levSuperoptBytes 20 ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0x520⟩ = some s1 ∧
      s1.pc = 0x568 ∧
      s1.mem = stackMem0 ∧
      s1.regs .rsi = pv0 ∧ s1.regs .rdi = pv1 ∧ s1.regs .rbp = pv2 ∧ s1.regs .r15 = pv3 ∧
      s1.regs .rax = (eq0 &&& pv0) + pv0 + NobleByteLev.inject cin ∧
      s1.regs .rbx = (eq1 &&& pv1) + pv1 + NobleByteLev.inject c1 ∧
      s1.regs .rcx = (eq2 &&& pv2) + pv2 + NobleByteLev.inject c2 ∧
      s1.regs .rdx = (eq3 &&& pv3) + pv3 + NobleByteLev.inject c3 ∧
      s1.regs .r13 = NobleByteLev.inject cin ∧
      s1.regs .r12 = NobleByteLev.inject c4 ∧
      s1.regs .r8 = regs0 .r8 ∧ s1.regs .r9 = regs0 .r9 ∧
      s1.regs .r10 = regs0 .r10 ∧ s1.regs .r11 = regs0 .r11 ∧
      s1.regs .rsp = regs0 .rsp := by
  intro c1 c2 c3 c4
  let rax0 := regs0 .rax; let rcx0 := regs0 .rcx; let rdx0 := regs0 .rdx; let rbx0 := regs0 .rbx
  let rsp0 := regs0 .rsp; let rbp0 := regs0 .rbp; let rsi0 := regs0 .rsi; let rdi0 := regs0 .rdi
  let r8_0 := regs0 .r8; let r9_0 := regs0 .r9; let r10_0 := regs0 .r10; let r11_0 := regs0 .r11
  let r13_0 := regs0 .r13; let r14_0 := regs0 .r14; let r15_0 := regs0 .r15
  let cinW := NobleByteLev.inject cin
  have hregs0 : regs0 = mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 rsi0 rdi0 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 r15_0 := by
    dsimp only [cinW]; rw [← hr12]; exact mkRegs_eta regs0
  have hbtCin : cinW.getLsbD 0 = cin := by dsimp only [cinW]; cases cin <;> rfl
  let t0 := eq0 &&& pv0; let t1 := eq1 &&& pv1; let t2 := eq2 &&& pv2; let t3 := eq3 &&& pv3
  let u0 := t0 + pv0 + cinW
  let u1 := t1 + pv1 + NobleByteLev.inject c1
  let u2 := t2 + pv2 + NobleByteLev.inject c2
  let u3 := t3 + pv3 + NobleByteLev.inject c3
  let fAnd0 := flagsOfLogic t0; let fAnd1 := flagsOfLogic t1
  let fAnd2 := flagsOfLogic t2; let fAnd3 := flagsOfLogic t3
  let fBt : X86Flags := { fAnd3 with cf := cin }
  let fAdc0 := flagsOfAdd t0 pv0 cin
  let fAdc1 := flagsOfAdd t1 pv1 c1
  let fAdc2 := flagsOfAdd t2 pv2 c2
  let fAdc3 := flagsOfAdd t3 pv3 c3
  let fAdcR12 := flagsOfAdd 0#64 0#64 c4
  let st0  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 rsi0 rdi0 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x520⟩
  let st1  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 pv0 rdi0 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x523⟩
  let st2  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 rbp0 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x527⟩
  let st3  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 r15_0, flags0, stackMem0, ymm0, vzu0, 0x52b⟩
  let st4  : LevState := ⟨mkRegs rax0 rcx0 rdx0 rbx0 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, flags0, stackMem0, ymm0, vzu0, 0x52f⟩
  let st5  : LevState := ⟨mkRegs eq0 rcx0 rdx0 rbx0 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, flags0, stackMem0, ymm0, vzu0, 0x532⟩
  let st6  : LevState := ⟨mkRegs eq0 rcx0 rdx0 eq1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, flags0, stackMem0, ymm0, vzu0, 0x536⟩
  let st7  : LevState := ⟨mkRegs eq0 eq2 rdx0 eq1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, flags0, stackMem0, ymm0, vzu0, 0x53a⟩
  let st8  : LevState := ⟨mkRegs eq0 eq2 eq3 eq1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, flags0, stackMem0, ymm0, vzu0, 0x53e⟩
  let st9  : LevState := ⟨mkRegs t0 eq2 eq3 eq1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, fAnd0, stackMem0, ymm0, vzu0, 0x541⟩
  let st10 : LevState := ⟨mkRegs t0 eq2 eq3 t1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, fAnd1, stackMem0, ymm0, vzu0, 0x544⟩
  let st11 : LevState := ⟨mkRegs t0 t2 eq3 t1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, fAnd2, stackMem0, ymm0, vzu0, 0x547⟩
  let st12 : LevState := ⟨mkRegs t0 t2 t3 t1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW r13_0 r14_0 pv3, fAnd3, stackMem0, ymm0, vzu0, 0x54a⟩
  let st13 : LevState := ⟨mkRegs t0 t2 t3 t1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW cinW r14_0 pv3, fAnd3, stackMem0, ymm0, vzu0, 0x54d⟩
  let st14 : LevState := ⟨st13.regs, fBt, stackMem0, ymm0, vzu0, 0x552⟩
  let st15 : LevState := ⟨mkRegs u0 t2 t3 t1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW cinW r14_0 pv3, fAdc0, stackMem0, ymm0, vzu0, 0x555⟩
  let st16 : LevState := ⟨mkRegs u0 t2 t3 u1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW cinW r14_0 pv3, fAdc1, stackMem0, ymm0, vzu0, 0x558⟩
  let st17 : LevState := ⟨mkRegs u0 u2 t3 u1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW cinW r14_0 pv3, fAdc2, stackMem0, ymm0, vzu0, 0x55b⟩
  let st18 : LevState := ⟨mkRegs u0 u2 u3 u1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 cinW cinW r14_0 pv3, fAdc3, stackMem0, ymm0, vzu0, 0x55e⟩
  let st19 : LevState := ⟨mkRegs u0 u2 u3 u1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 0#64 cinW r14_0 pv3, fAdc3, stackMem0, ymm0, vzu0, 0x564⟩
  let st20 : LevState := ⟨mkRegs u0 u2 u3 u1 rsp0 pv2 pv0 pv1 r8_0 r9_0 r10_0 r11_0 (NobleByteLev.inject c4) cinW r14_0 pv3, fAdcR12, stackMem0, ymm0, vzu0, 0x568⟩
  have h0ext : BitVec.signExtend 64 0#8 = 0#64 := rfl
  have h0zext : BitVec.zeroExtend 64 0#32 = 0#64 := rfl
  have hs00 : stepLev levSuperoptBytes st0 = some st1 :=
    stepLev_of_fast (inst := .load64 .rsi ⟨.r9, none, 0#64⟩) (len := 3) rfl
      (by simp only [execLevInst, evalAddr, st0, st1, mkRegs, BitVec.add_zero, r9_0, hPv0]; congr 2; funext r; cases r <;> rfl)
  have hs01 : stepLev levSuperoptBytes st1 = some st2 :=
    stepLev_of_fast (inst := .load64 .rdi ⟨.r9, none, 16#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st1, st2, mkRegs, BitVec.add_zero, r9_0, hPv1]; congr 2; funext r; cases r <;> rfl)
  have hs02 : stepLev levSuperoptBytes st2 = some st3 :=
    stepLev_of_fast (inst := .load64 .rbp ⟨.r9, none, 32#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st2, st3, mkRegs, BitVec.add_zero, r9_0, hPv2]; congr 2; funext r; cases r <;> rfl)
  have hs03 : stepLev levSuperoptBytes st3 = some st4 :=
    stepLev_of_fast (inst := .load64 .r15 ⟨.r9, none, 48#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st3, st4, mkRegs, BitVec.add_zero, r9_0, hPv3]; congr 2; funext r; cases r <;> rfl)
  have hs04 : stepLev levSuperoptBytes st4 = some st5 :=
    stepLev_of_fast (inst := .load64 .rax ⟨.r8, none, 0#64⟩) (len := 3) rfl
      (by simp only [execLevInst, evalAddr, st4, st5, mkRegs, BitVec.add_zero, r8_0, hEq0]; congr 2; funext r; cases r <;> rfl)
  have hs05 : stepLev levSuperoptBytes st5 = some st6 :=
    stepLev_of_fast (inst := .load64 .rbx ⟨.r8, none, 8#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st5, st6, mkRegs, BitVec.add_zero, r8_0, hEq1]; congr 2; funext r; cases r <;> rfl)
  have hs06 : stepLev levSuperoptBytes st6 = some st7 :=
    stepLev_of_fast (inst := .load64 .rcx ⟨.r8, none, 16#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st6, st7, mkRegs, BitVec.add_zero, r8_0, hEq2]; congr 2; funext r; cases r <;> rfl)
  have hs07 : stepLev levSuperoptBytes st7 = some st8 :=
    stepLev_of_fast (inst := .load64 .rdx ⟨.r8, none, 24#64⟩) (len := 4) rfl
      (by simp only [execLevInst, evalAddr, st7, st8, mkRegs, BitVec.add_zero, r8_0, hEq3]; congr 2; funext r; cases r <;> rfl)
  have hs08 : stepLev levSuperoptBytes st8 = some st9 :=
    stepLev_of_fast (inst := .aluRR .and_ .rax .rsi) (len := 3) rfl
      (by simp only [execLevInst, st8, st9, fAnd0, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs09 : stepLev levSuperoptBytes st9 = some st10 :=
    stepLev_of_fast (inst := .aluRR .and_ .rbx .rdi) (len := 3) rfl
      (by simp only [execLevInst, st9, st10, fAnd1, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs10 : stepLev levSuperoptBytes st10 = some st11 :=
    stepLev_of_fast (inst := .aluRR .and_ .rcx .rbp) (len := 3) rfl
      (by simp only [execLevInst, st10, st11, fAnd2, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs11 : stepLev levSuperoptBytes st11 = some st12 :=
    stepLev_of_fast (inst := .aluRR .and_ .rdx .r15) (len := 3) rfl
      (by simp only [execLevInst, st11, st12, fAnd3, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs12 : stepLev levSuperoptBytes st12 = some st13 :=
    stepLev_of_fast (inst := .movRR .r13 .r12) (len := 3) rfl
      (by simp only [execLevInst, st12, st13, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have h0m : (0 : UInt8).toNat % 64 = 0 := rfl
  have hs13 : stepLev levSuperoptBytes st13 = some st14 :=
    stepLev_of_fast (inst := .btRI8 .r12 (0 : UInt8)) (len := 5) rfl
      (by simp only [execLevInst, st13, st14, fBt, mkRegs, h0m, hbtCin])
  have hs14 : stepLev levSuperoptBytes st14 = some st15 :=
    stepLev_of_fast (inst := .aluRR .adc .rax .rsi) (len := 3) rfl
      (by simp only [execLevInst, st14, st15, st13, fBt, fAdc0, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs15 : stepLev levSuperoptBytes st15 = some st16 :=
    stepLev_of_fast (inst := .aluRR .adc .rbx .rdi) (len := 3) rfl
      (by simp only [execLevInst, st15, st16, fAdc0, fAdc1, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs16 : stepLev levSuperoptBytes st16 = some st17 :=
    stepLev_of_fast (inst := .aluRR .adc .rcx .rbp) (len := 3) rfl
      (by simp only [execLevInst, st16, st17, fAdc1, fAdc2, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs17 : stepLev levSuperoptBytes st17 = some st18 :=
    stepLev_of_fast (inst := .aluRR .adc .rdx .r15) (len := 3) rfl
      (by simp only [execLevInst, st17, st18, fAdc2, fAdc3, flagsOfAdd, mkRegs]; congr 2; funext r; cases r <;> rfl)
  have hs18 : stepLev levSuperoptBytes st18 = some st19 :=
    stepLev_of_fast (inst := .movImm32Z .r12 0#32) (len := 6) rfl
      (by simp only [execLevInst, st18, st19, mkRegs, h0zext]; congr 2; funext r; cases r <;> rfl)
  have hs19 : stepLev levSuperoptBytes st19 = some st20 :=
    stepLev_of_fast (inst := .aluRI8 .adc .r12 0#8) (len := 4) rfl
      (by simp only [execLevInst, st19, st20, fAdc3, fAdcR12, flagsOfAdd, mkRegs, h0ext, BitVec.zero_add]; congr 2; funext r; cases r <;> rfl)
  have hrun : execLevN levSuperoptBytes 20 st0 = some st20 :=
    execLevN_cons hs00 (execLevN_cons hs01 (execLevN_cons hs02 (execLevN_cons hs03
    (execLevN_cons hs04 (execLevN_cons hs05 (execLevN_cons hs06 (execLevN_cons hs07
    (execLevN_cons hs08 (execLevN_cons hs09 (execLevN_cons hs10 (execLevN_cons hs11
    (execLevN_cons hs12 (execLevN_cons hs13 (execLevN_cons hs14 (execLevN_cons hs15
    (execLevN_cons hs16 (execLevN_cons hs17 (execLevN_cons hs18 (execLevN_cons hs19 rfl)))))))))))))))))))
  rw [hregs0]
  exact ⟨st20, hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem (`levSuperopt_gen_epilogue_sound`)**:
    Executes ALL 9 instructions of the general multi-word 6-push + 72B-frame epilogue
    (`0x78b..0x79e`, end of `frag19_gen_score_epi`) on `levSuperoptBytes` with arbitrary
    `stackMem0 : Mem`.
    Proves exact return value `rax = score`, ZERO memory writes, and exact restoration of
    ALL 7 SysV callee-saved registers (`rbx, rbp, r12, r13, r14, r15, rsp`)! -/
theorem levSuperopt_gen_epilogue_sound
    (regs0 : RegFile) (flags0 : X86Flags) (stackMem0 : Mem) (ymm0 vzu0 : Bool)
    (rspOrig score rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 : W64)
    (hrsp : regs0 .rsp = rspOrig - 120#64)
    (hScore : readMem64Le stackMem0 (rspOrig - 120#64 + 56#64) = score)
    (hR15 : readMem64Le stackMem0 (rspOrig - 48#64) = r15_0)
    (hR14 : readMem64Le stackMem0 (rspOrig - 40#64) = r14_0)
    (hR13 : readMem64Le stackMem0 (rspOrig - 32#64) = r13_0)
    (hR12 : readMem64Le stackMem0 (rspOrig - 24#64) = r12_0)
    (hRbp : readMem64Le stackMem0 (rspOrig - 16#64) = rbp0)
    (hRbx : readMem64Le stackMem0 (rspOrig - 8#64)  = rbx0) :
    ∃ sFin, execLev levSuperoptBytes 9 ⟨regs0, flags0, stackMem0, ymm0, vzu0, 0x78b⟩ = some sFin ∧
      sFin.regs .rax = score ∧
      sFin.mem = stackMem0 ∧
      sFin.regs .rbx = rbx0 ∧ sFin.regs .rbp = rbp0 ∧
      sFin.regs .r12 = r12_0 ∧ sFin.regs .r13 = r13_0 ∧
      sFin.regs .r14 = r14_0 ∧ sFin.regs .r15 = r15_0 ∧
      sFin.regs .rsp = rspOrig := by
  have hd0 : decodeLevAt levSuperoptBytes 0x78b = some (.load64 .rax ⟨.rsp, none, 56#64⟩, 5) := decodeLevAtFast_sound rfl
  have hd1 : decodeLevAt levSuperoptBytes 0x790 = some (.aluRI8 .add .rsp 0x48#8, 4) := decodeLevAtFast_sound rfl
  have hd2 : decodeLevAt levSuperoptBytes 0x794 = some (.pop .r15, 2) := decodeLevAtFast_sound rfl
  have hd3 : decodeLevAt levSuperoptBytes 0x796 = some (.pop .r14, 2) := decodeLevAtFast_sound rfl
  have hd4 : decodeLevAt levSuperoptBytes 0x798 = some (.pop .r13, 2) := decodeLevAtFast_sound rfl
  have hd5 : decodeLevAt levSuperoptBytes 0x79a = some (.pop .r12, 2) := decodeLevAtFast_sound rfl
  have hd6 : decodeLevAt levSuperoptBytes 0x79c = some (.pop .rbp, 1) := decodeLevAtFast_sound rfl
  have hd7 : decodeLevAt levSuperoptBytes 0x79d = some (.pop .rbx, 1) := decodeLevAtFast_sound rfl
  have hd8 : decodeLevAt levSuperoptBytes 0x79e = some (.ret, 1) := decodeLevAtFast_sound rfl
  have h72 : BitVec.signExtend 64 0x48#8 = 72#64 := rfl
  have ha0 : rspOrig - 120#64 + 72#64 = rspOrig - 48#64 := by bv_omega
  have ha1 : rspOrig - 48#64 + 8#64 = rspOrig - 40#64 := by bv_omega
  have ha2 : rspOrig - 40#64 + 8#64 = rspOrig - 32#64 := by bv_omega
  have ha3 : rspOrig - 32#64 + 8#64 = rspOrig - 24#64 := by bv_omega
  have ha4 : rspOrig - 24#64 + 8#64 = rspOrig - 16#64 := by bv_omega
  have ha5 : rspOrig - 16#64 + 8#64 = rspOrig - 8#64 := by bv_omega
  have ha6 : rspOrig - 8#64 + 8#64 = rspOrig := by bv_omega
  simp [execLev, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, execLevInst, evalAddr,
    BitVec.add_zero, updateReg, hrsp, hScore, h72, ha0, hR15, ha1, hR14, ha2, hR13, ha3, hR12,
    ha4, hRbp, ha5, hRbx, ha6]

/-! ============================================================================
    SECTION 6: Concrete End-to-End Machine KAT Executions on `levSuperoptBytes`
               (`pc = 0` to `ret` with `0xA5A5A5A5DEADBEEF` Poisoned Stack)
    ============================================================================ -/

/-- Poisoned initial memory (`0xA5A5A5A5DEADBEEF` stack + `0xA5` dirty scratch) with
    `ctx` at `0x10000` (`ctx[0]=0`, `ctx[1]=x.length`) and `io` at `0x20000` (`x ++ y`). -/
def mkKatMem (x y : Bytes) : Mem :=
  let io := x ++ y
  let m0 : Mem := fun a =>
    let k := a.toNat
    if 0x20000 ≤ k && k < 0x20000 + io.length then
      io.getD (k - 0x20000) 0
    else if k % 8 == 0 then 0xef
    else if k % 8 == 1 then 0xbe
    else if k % 8 == 2 then 0xad
    else if k % 8 == 3 then 0xde
    else 0xa5
  let m1 := writeMem64Le m0 0x10000#64 0#64
  writeMem64Le m1 0x10008#64 (BitVec.ofNat 64 x.length)

def mkKatRegs (m n : Nat) : RegFile :=
  mkRegs
    0xdead0001#64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 m) 0x1111222233334444#64
    0x80000#64 0x2222333344445555#64 0x20000#64 0x10000#64
    0xdead0002#64 0xdead0003#64 0xdead0004#64 0xdead0005#64
    0x3333444455556666#64 0x4444555566667777#64 0x5555666677778888#64 0x6666777788889999#64

def mkKatState (x y : Bytes) (m n : Nat) : LevState :=
  ⟨mkKatRegs m n, ⟨false, false, false, false⟩, mkKatMem x y, false, true, 0⟩

/-- Flat-register concrete runner keeping `regs` depth O(1) for strict 8 MiB `nanoda_bin` stack. -/
def execLevFlat : Nat → LevState → Option LevState
  | 0, _ => none
  | k + 1, st =>
      match decodeLevAtFast st.pc with
      | none => none
      | some (.ret, _) => some st
      | some (inst, len) =>
          match execLevInst inst (st.pc + len) st with
          | none => none
          | some st' =>
              let r := st'.regs
              let rFlat := mkRegs (r .rax) (r .rcx) (r .rdx) (r .rbx) (r .rsp) (r .rbp)
                (r .rsi) (r .rdi) (r .r8) (r .r9) (r .r10) (r .r11)
                (r .r12) (r .r13) (r .r14) (r .r15)
              execLevFlat k { st' with regs := rFlat }

theorem execLevFlat_sound (k : Nat) {s0 sFin : LevState}
    (h : execLevFlat k s0 = some sFin) :
    execLev levSuperoptBytes k s0 = some sFin := by
  induction k generalizing s0 with
  | zero => cases h
  | succ k ih =>
    unfold execLevFlat at h
    unfold execLev
    cases hd : decodeLevAtFast s0.pc with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨inst, len⟩
      have hd' := decodeLevAtFast_sound hd
      simp only [hd] at h
      simp only [hd']
      by_cases hret : inst = .ret
      · subst hret; exact h
      · cases he : execLevInst inst (s0.pc + len) s0 with
        | none =>
          cases inst with
          | ret => exact absurd rfl hret
          | _ => simp [he] at h
        | some s' =>
          let rFlat := mkRegs (s'.regs .rax) (s'.regs .rcx) (s'.regs .rdx) (s'.regs .rbx)
            (s'.regs .rsp) (s'.regs .rbp) (s'.regs .rsi) (s'.regs .rdi) (s'.regs .r8)
            (s'.regs .r9) (s'.regs .r10) (s'.regs .r11) (s'.regs .r12) (s'.regs .r13)
            (s'.regs .r14) (s'.regs .r15)
          have heq : ({ s' with regs := rFlat } : LevState) = s' := by
            cases s' with
            | mk rr ff mm yy vv pp =>
              dsimp only [rFlat]; congr 1; exact (mkRegs_eta rr).symm
          cases inst with
          | ret => exact absurd rfl hret
          | _ =>
            simp only [he] at h ⊢
            change execLevFlat k { s' with regs := rFlat } = some sFin at h
            rw [heq] at h
            exact ih h

def checkKat (x y : Bytes) (m n fuel : Nat) (expected : W64) : Bool :=
  match execLevFlat fuel (mkKatState x y m n) with
  | none => false
  | some sFin =>
      sFin.regs .rax == expected &&
      sFin.regs .rbx == 0x1111222233334444#64 &&
      sFin.regs .rbp == 0x2222333344445555#64 &&
      sFin.regs .r12 == 0x3333444455556666#64 &&
      sFin.regs .r13 == 0x4444555566667777#64 &&
      sFin.regs .r14 == 0x5555666677778888#64 &&
      sFin.regs .r15 == 0x6666777788889999#64 &&
      sFin.regs .rsp == 0x80000#64 &&
      sFin.vzeroupperClean

theorem checkKat_sound {x y : Bytes} {m n fuel : Nat} {expected : W64}
    (h : checkKat x y m n fuel expected = true) :
    ∃ sFin, execLev levSuperoptBytes fuel (mkKatState x y m n) = some sFin ∧
      sFin.regs .rax = expected ∧
      sysvCalleeSavedPreserved (mkKatRegs m n) sFin.regs ∧
      sFin.vzeroupperClean = true := by
  unfold checkKat at h
  cases hex : execLevFlat fuel (mkKatState x y m n) with
  | none => simp [hex] at h
  | some sFin =>
    simp only [hex, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hrax, hrbx⟩, hrbp⟩, hr12⟩, hr13⟩, hr14⟩, hr15⟩, hrsp⟩, hvzu⟩
    exact ⟨sFin, execLevFlat_sound fuel hex, hrax,
      ⟨hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩, hvzu⟩

/-- Pure ASCII byte literals for concrete KATs (kernel-reducible, zero `@[extern]` `String.toUTF8`). -/
def bytes_abcdefg : Bytes := [97, 98, 99, 100, 101, 102, 103]
def bytes_a       : Bytes := [97]
def bytes_bcdef   : Bytes := [98, 99, 100, 101, 102]
def bytes_bcadf   : Bytes := [98, 99, 97, 100, 102]
def bytes_kitten  : Bytes := [107, 105, 116, 116, 101, 110]
def bytes_sitting : Bytes := [115, 105, 116, 116, 105, 110, 103]

/-- KAT 1: `""` vs `""` → `0` (full machine execution from `pc = 0` to `ret`). -/
theorem kat_machine_empty_empty :
    ∃ sFin, execLev levSuperoptBytes 16 (mkKatState [] [] 0 0) = some sFin ∧
      sFin.regs .rax = 0#64 ∧
      (sFin.regs .rax).toNat = NobleByteLev.D [] [] ∧
      sysvCalleeSavedPreserved (mkKatRegs 0 0) sFin.regs ∧
      sFin.vzeroupperClean = true := by
  obtain ⟨sFin, h1, h2, h3, h4⟩ := checkKat_sound (x := []) (y := []) (m := 0) (n := 0) (fuel := 16) (expected := 0#64) rfl
  exact ⟨sFin, h1, h2, by rw [h2]; rfl, h3, h4⟩

/-- KAT 2: `""` vs `"abcdefg"` → `7`. -/
theorem kat_machine_empty_abcdefg :
    ∃ sFin, execLev levSuperoptBytes 16 (mkKatState [] bytes_abcdefg 0 7) = some sFin ∧
      sFin.regs .rax = 7#64 ∧
      (sFin.regs .rax).toNat = NobleByteLev.D [] bytes_abcdefg ∧
      sysvCalleeSavedPreserved (mkKatRegs 0 7) sFin.regs ∧
      sFin.vzeroupperClean = true := by
  obtain ⟨sFin, h1, h2, h3, h4⟩ := checkKat_sound (x := []) (y := bytes_abcdefg) (m := 0) (n := 7) (fuel := 16) (expected := 7#64) rfl
  exact ⟨sFin, h1, h2, by rw [h2]; rfl, h3, h4⟩

/-- KAT 3: `"a"` vs `"bcdef"` → `5` (`m = 1` scan miss path). -/
theorem kat_machine_a_bcdef :
    ∃ sFin, execLev levSuperoptBytes 64 (mkKatState bytes_a bytes_bcdef 1 5) = some sFin ∧
      sFin.regs .rax = 5#64 ∧
      (sFin.regs .rax).toNat = NobleByteLev.D bytes_a bytes_bcdef ∧
      sysvCalleeSavedPreserved (mkKatRegs 1 5) sFin.regs ∧
      sFin.vzeroupperClean = true := by
  obtain ⟨sFin, h1, h2, h3, h4⟩ := checkKat_sound (x := bytes_a) (y := bytes_bcdef) (m := 1) (n := 5) (fuel := 64) (expected := 5#64) rfl
  exact ⟨sFin, h1, h2, by rw [h2]; rfl, h3, h4⟩

/-- KAT 4: `"a"` vs `"bcadf"` → `4` (`m = 1` scan hit path). -/
theorem kat_machine_a_bcadf :
    ∃ sFin, execLev levSuperoptBytes 64 (mkKatState bytes_a bytes_bcadf 1 5) = some sFin ∧
      sFin.regs .rax = 4#64 ∧
      (sFin.regs .rax).toNat = NobleByteLev.D bytes_a bytes_bcadf ∧
      sysvCalleeSavedPreserved (mkKatRegs 1 5) sFin.regs ∧
      sFin.vzeroupperClean = true := by
  obtain ⟨sFin, h1, h2, h3, h4⟩ := checkKat_sound (x := bytes_a) (y := bytes_bcadf) (m := 1) (n := 5) (fuel := 64) (expected := 4#64) rfl
  exact ⟨sFin, h1, h2, by rw [h2]; rfl, h3, h4⟩

/-- KAT 5: `"kitten"` vs `"sitting"` → `3` (FULL `W == 1` BMI1 `andn` path from `pc = 0` to `ret`,
    including 3-push prologue, sparse PEQ clear over `0xA5`-poisoned scratch, PEQ populate,
    7 iterations of the 27-instruction BMI1 hot loop, 3-pop epilogue, and `ret`!). -/
theorem kat_machine_kitten_sitting :
    ∃ sFin, execLev levSuperoptBytes 400 (mkKatState bytes_kitten bytes_sitting 6 7) = some sFin ∧
      sFin.regs .rax = 3#64 ∧
      (sFin.regs .rax).toNat = NobleByteLev.D bytes_kitten bytes_sitting ∧
      sysvCalleeSavedPreserved (mkKatRegs 6 7) sFin.regs ∧
      sFin.vzeroupperClean = true := by
  obtain ⟨sFin, h1, h2, h3, h4⟩ := checkKat_sound (x := bytes_kitten) (y := bytes_sitting) (m := 6) (n := 7) (fuel := 400) (expected := 3#64) rfl
  exact ⟨sFin, h1, h2, by rw [h2]; rfl, h3, h4⟩

/-- Negative Control 1: `m = 5 > n = 3` → `-1` (fail-closed rejection). -/
theorem kat_machine_neg_m_gt_n :
    ∃ sFin, execLev levSuperoptBytes 16 (mkKatState [] [] 5 3) = some sFin ∧
      sFin.regs .rax = BitVec.ofInt 64 (-1) ∧
      sysvCalleeSavedPreserved (mkKatRegs 5 3) sFin.regs ∧
      sFin.vzeroupperClean = true :=
  checkKat_sound (x := []) (y := []) (m := 5) (n := 3) (fuel := 16) (expected := BitVec.ofInt 64 (-1)) rfl

/-- Negative Control 2: `n = 1073741824 > 1073741823` → `-1` (fail-closed rejection). -/
theorem kat_machine_neg_n_gt_max :
    ∃ sFin, execLev levSuperoptBytes 16 (mkKatState [] [] 1 1073741824) = some sFin ∧
      sFin.regs .rax = BitVec.ofInt 64 (-1) ∧
      sysvCalleeSavedPreserved (mkKatRegs 1 1073741824) sFin.regs ∧
      sFin.vzeroupperClean = true :=
  checkKat_sound (x := []) (y := []) (m := 1) (n := 1073741824) (fuel := 16) (expected := BitVec.ofInt 64 (-1)) rfl

end NobleLevenshteinSuperoptByteProof
