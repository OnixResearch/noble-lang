/-
  NobleNttAvx2SimdByteProof.lean
  ==============================
  Wave 16 Finding #1 — Pure Lean 4.35 Triple-Kernel-Proved AVX2 Vectorized
  Post-Quantum Cryptography NTTs (`x86_64+avx2`, 100% PIC, 0 B stack frame, 8 B static stack):

  1. `noble_mlkem1024_ntt` (`mlkem1024NttAvx2Chunks`, 1,846 B PIC, 8 B static stack):
     - NIST FIPS 203 ML-KEM-1024 (`q = 3329`, `n = 256`, `ζ = 17`, `128^{-1} = 3303`).
     - 16×i16 AVX2 Seiler signed Montgomery butterflies (`vpmullw`/`vpmulhw`/`vpsubw`/`vpaddw`),
       outer stages (`len = 128, 64, 32, 16`) + fused 3-stage permute-butterfly network
       (`len = 8, 4, 2`, `vperm2i128`/`vpunpck*`/`vpshufd`/`vpermq`) + fused canonical `[0, 3329)`
       reduction (`barrett16` + branchless `vpsraw 15; vpand; vpaddw`) + `vzeroupper`.
     - Drop-in System V AMD64 4-arg ABI parity (`op = 1..5`, `op = 10..13`, unknown `op -> -44`).

  2. `noble_mldsa87_ntt` (`mlDsa87NttAvx2Chunks`, 2,021 B PIC, 8 B static stack):
     - NIST FIPS 204 ML-DSA-87 (`q = 8380417 = 2^23 - 2^13 + 1`, `n = 256`, `ζ = 1753`, `256^{-1} = 8347681`).
     - 8×i32 AVX2 signed Montgomery butterflies (`vpmuldq`/`vpmulld`/`vpsubq`/`vpsrlq`/`vpblendd`),
       outer stages (`len = 128, 64, 32, 16, 8`) + fused 3-stage permute-butterfly network
       (`len = 4, 2, 1`) + fused canonical `[0, 8380417)` reduction + `vzeroupper`,
       plus AVX2 8×i32 pointwise MultiplyNTT (`op = 3 / 13`).
     - Drop-in System V AMD64 4-arg ABI parity (`op = 1..5`, `op = 10..13`, unknown `op -> -44`).

  Verification Discipline:
  - Imports `X86_64RegAllocSuperoptSem`, `NobleMlKem1024Sem`, and `NobleMlDsa87Sem` strictly read-only.
  - Pure Lean 4.35: ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh --from-export`.
-/

import X86_64RegAllocSuperoptSem
import NobleMlKem1024Sem
import NobleMlDsa87Sem

namespace NobleNttAvx2SimdByteProof

open NobleMemSem
open X86_64RegAllocSem (Gpr RegFile updateReg updateReg_eq updateReg_ne
  X86Flags CondCode evalCond flagsOfSub)
open X86_64RegAllocSuperoptSem (Ymm YmmReg YmmFile updateYmm updateYmm_eq updateYmm_ne
  getByte getDword getQword ofBytes ofDwords readYmm256 writeYmm256
  writeYmm256_outside writeYmm256_readByte writeYmm256_preserves_frame
  vzeroupperFile vzeroupper_clears_upper128)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-! ============================================================================
    SECTION 1: Verbatim Machine-Code Exports & Static Stack Bounds
               (`build-so.mjs`-Compatible)
    ============================================================================ -/


def mlkem1024NttAvx2Chunks : List (List UInt8) := [
  -- chunk 0: offset 0x000..0x082 (130 B, 31 insns)
  [0x48, 0x83, 0xfa, 0x0b, 0x0f, 0x84, 0x7d, 0x01, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x0c, 0x0f, 0x84,
   0xad, 0x03, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x0d, 0x0f, 0x84, 0x38, 0x06, 0x00, 0x00, 0x48, 0x83,
   0xfa, 0x01, 0x74, 0x6c, 0x48, 0x83, 0xfa, 0x02, 0x74, 0x66, 0x48, 0x83, 0xfa, 0x03, 0x74, 0x60,
   0x48, 0x83, 0xfa, 0x0a, 0x74, 0x5a, 0x48, 0x83, 0xfa, 0x04, 0x74, 0x0e, 0x48, 0x83, 0xfa, 0x05,
   0x74, 0x35, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3, 0x48, 0x69, 0xc1, 0xff, 0x0c, 0x00,
   0x00, 0x48, 0x25, 0xff, 0xff, 0x00, 0x00, 0x48, 0x69, 0xc0, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x01,
   0xc8, 0x48, 0xc1, 0xe8, 0x10, 0x4c, 0x8d, 0x80, 0xff, 0xf2, 0xff, 0xff, 0x48, 0x3d, 0x01, 0x0d,
   0x00, 0x00, 0x49, 0x0f, 0x43, 0xc0, 0xc3, 0x48, 0x69, 0xc1, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0xc1,
   0xe8, 0x28],
  -- chunk 1: offset 0x082..0x102 (128 B, 33 insns)
  [0x48, 0x69, 0xc0, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x29, 0xc1, 0x48, 0x89, 0xc8, 0xc3, 0xb8, 0x01,
   0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x66, 0x42, 0x89, 0x04, 0x07, 0x48, 0x6b, 0xc0, 0x11, 0x4c,
   0x69, 0xc8, 0x69, 0xb7, 0xaf, 0x13, 0x49, 0xc1, 0xe9, 0x28, 0x4d, 0x69, 0xc9, 0x01, 0x0d, 0x00,
   0x00, 0x4c, 0x29, 0xc8, 0x49, 0x83, 0xc0, 0x02, 0x49, 0x81, 0xf8, 0x00, 0x01, 0x00, 0x00, 0x75,
   0xd5, 0x45, 0x31, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xe0, 0x55, 0x48, 0xd1, 0xe0, 0x4d, 0x89,
   0xc1, 0x49, 0xd1, 0xe9, 0x49, 0x83, 0xe1, 0x55, 0x49, 0x09, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0x83,
   0xe0, 0x33, 0x48, 0xc1, 0xe0, 0x02, 0x49, 0xc1, 0xe9, 0x02, 0x49, 0x83, 0xe1, 0x33, 0x49, 0x09,
   0xc1, 0x4c, 0x89, 0xc8, 0x48, 0x83, 0xe0, 0x0f, 0x48, 0xc1, 0xe0, 0x04, 0x49, 0xc1, 0xe9, 0x04],
  -- chunk 2: offset 0x102..0x184 (130 B, 24 insns)
  [0x49, 0x09, 0xc1, 0x49, 0xd1, 0xe9, 0x42, 0x0f, 0xb7, 0x04, 0x4f, 0x66, 0x42, 0x89, 0x84, 0x47,
   0x00, 0x01, 0x00, 0x00, 0x48, 0xc1, 0xe0, 0x10, 0x4c, 0x69, 0xd0, 0x69, 0xb7, 0xaf, 0x13, 0x49,
   0xc1, 0xea, 0x28, 0x4d, 0x69, 0xd2, 0x01, 0x0d, 0x00, 0x00, 0x4c, 0x29, 0xd0, 0x4c, 0x8d, 0x90,
   0xff, 0xf2, 0xff, 0xff, 0x48, 0x3d, 0x81, 0x06, 0x00, 0x00, 0x49, 0x0f, 0x43, 0xc2, 0x66, 0x42,
   0x89, 0x84, 0x47, 0x00, 0x02, 0x00, 0x00, 0x48, 0x69, 0xc0, 0x01, 0xf3, 0xff, 0xff, 0x66, 0x42,
   0x89, 0x84, 0x47, 0x00, 0x03, 0x00, 0x00, 0x49, 0x83, 0xc0, 0x01, 0x49, 0x81, 0xf8, 0x80, 0x00,
   0x00, 0x00, 0x0f, 0x85, 0x5c, 0xff, 0xff, 0xff, 0x48, 0x83, 0xfa, 0x01, 0x74, 0x17, 0x48, 0x83,
   0xfa, 0x02, 0x0f, 0x84, 0x47, 0x02, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x03, 0x0f, 0x84, 0xd2, 0x04,
   0x00, 0x00],
  -- chunk 3: offset 0x184..0x206 (130 B, 31 insns)
  [0x31, 0xc0, 0xc3, 0xb8, 0x01, 0x0d, 0x00, 0x00, 0xc5, 0x79, 0x6e, 0xf8, 0xc4, 0x42, 0x7d, 0x79,
   0xff, 0x41, 0xb8, 0x00, 0x01, 0x00, 0x00, 0x4c, 0x8d, 0x8f, 0x02, 0x02, 0x00, 0x00, 0x4c, 0x8d,
   0x9e, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0xf0, 0xc4, 0x42, 0x7d, 0x79, 0x21, 0xc4, 0x42, 0x7d,
   0x79, 0xa9, 0x00, 0x01, 0x00, 0x00, 0x49, 0x83, 0xc1, 0x02, 0x48, 0x89, 0xc1, 0x4a, 0x8d, 0x14,
   0x00, 0xc5, 0xfe, 0x6f, 0x01, 0xc4, 0xa1, 0x7e, 0x6f, 0x0c, 0x01, 0xc5, 0x95, 0xd5, 0xd1, 0xc5,
   0x9d, 0xe5, 0xd9, 0xc5, 0x85, 0xe5, 0xd2, 0xc5, 0xe5, 0xf9, 0xda, 0xc5, 0xfd, 0xf9, 0xcb, 0xc5,
   0xfd, 0xfd, 0xc3, 0xc5, 0xfe, 0x7f, 0x01, 0xc4, 0xa1, 0x7e, 0x7f, 0x0c, 0x01, 0x48, 0x83, 0xc1,
   0x20, 0x48, 0x39, 0xd1, 0x75, 0xcb, 0x4a, 0x8d, 0x04, 0x40, 0x4c, 0x39, 0xd8, 0x75, 0xa9, 0x49,
   0xd1, 0xe8],
  -- chunk 4: offset 0x206..0x287 (129 B, 26 insns)
  [0x49, 0x83, 0xf8, 0x10, 0x75, 0x9d, 0xb8, 0xbf, 0x4e, 0x00, 0x00, 0xc5, 0x79, 0x6e, 0xf0, 0xc4,
   0x42, 0x7d, 0x79, 0xf6, 0xb8, 0x00, 0x02, 0x00, 0x00, 0xc5, 0x79, 0x6e, 0xe8, 0xc4, 0x42, 0x7d,
   0x79, 0xed, 0x48, 0x89, 0xf0, 0x4c, 0x8d, 0x87, 0x20, 0x02, 0x00, 0x00, 0x4c, 0x8d, 0x8f, 0x40,
   0x02, 0x00, 0x00, 0x4c, 0x8d, 0x97, 0x80, 0x02, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x00, 0xc5, 0xfe,
   0x6f, 0x48, 0x20, 0xc4, 0xe3, 0x7d, 0x46, 0xd1, 0x20, 0xc4, 0xe3, 0x7d, 0x46, 0xd9, 0x31, 0xc4,
   0xc1, 0x79, 0x6e, 0x20, 0xc5, 0xd9, 0x61, 0xe4, 0xc5, 0xd9, 0x62, 0xe4, 0xc4, 0xe3, 0xfd, 0x00,
   0xe4, 0x50, 0xc4, 0xc1, 0x79, 0x6e, 0xa8, 0x00, 0x01, 0x00, 0x00, 0xc5, 0xd1, 0x61, 0xed, 0xc5,
   0xd1, 0x62, 0xed, 0xc4, 0xe3, 0xfd, 0x00, 0xed, 0x50, 0xc5, 0xe5, 0xd5, 0xf5, 0xc5, 0xe5, 0xe5,
   0xfc],
  -- chunk 5: offset 0x287..0x309 (130 B, 28 insns)
  [0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xfe, 0xc5, 0xed, 0xf9, 0xdf, 0xc5, 0xed, 0xfd, 0xd7,
   0xc5, 0xed, 0x6c, 0xc3, 0xc5, 0xed, 0x6d, 0xcb, 0xc4, 0xc1, 0x7a, 0x7e, 0x21, 0xc5, 0xd9, 0x61,
   0xe4, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x50, 0xc5, 0xfd, 0x70, 0xe4, 0x50, 0xc4, 0xc1, 0x7a, 0x7e,
   0xa9, 0x00, 0x01, 0x00, 0x00, 0xc5, 0xd1, 0x61, 0xed, 0xc4, 0xe3, 0xfd, 0x00, 0xed, 0x50, 0xc5,
   0xfd, 0x70, 0xed, 0x50, 0xc5, 0xf5, 0xd5, 0xf5, 0xc5, 0xf5, 0xe5, 0xfc, 0xc5, 0x85, 0xe5, 0xf6,
   0xc5, 0xc5, 0xf9, 0xfe, 0xc5, 0xfd, 0xf9, 0xcf, 0xc5, 0xfd, 0xfd, 0xc7, 0xc5, 0xfd, 0x70, 0xc0,
   0xd8, 0xc5, 0xfd, 0x70, 0xc9, 0xd8, 0xc5, 0xfd, 0x6c, 0xd1, 0xc5, 0xfd, 0x6d, 0xd9, 0xc4, 0xc1,
   0x7a, 0x6f, 0x22, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x50, 0xc5, 0xdd, 0x61, 0xe4, 0xc5, 0xfd, 0x70,
   0xe4, 0xd8],
  -- chunk 6: offset 0x309..0x388 (127 B, 28 insns)
  [0xc4, 0xc1, 0x7a, 0x6f, 0xaa, 0x00, 0x01, 0x00, 0x00, 0xc4, 0xe3, 0xfd, 0x00, 0xed, 0x50, 0xc5,
   0xd5, 0x61, 0xed, 0xc5, 0xfd, 0x70, 0xed, 0xd8, 0xc5, 0xe5, 0xd5, 0xf5, 0xc5, 0xe5, 0xe5, 0xfc,
   0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xfe, 0xc5, 0xed, 0xf9, 0xdf, 0xc5, 0xed, 0xfd, 0xd7,
   0xc5, 0xed, 0x62, 0xe3, 0xc5, 0xed, 0x6a, 0xeb, 0xc5, 0xdd, 0x6c, 0xd5, 0xc5, 0xdd, 0x6d, 0xdd,
   0xc4, 0xe3, 0x6d, 0x46, 0xc3, 0x20, 0xc4, 0xe3, 0x6d, 0x46, 0xcb, 0x31, 0xc5, 0x8d, 0xe5, 0xf0,
   0xc5, 0x95, 0xfd, 0xf6, 0xc5, 0xcd, 0x71, 0xe6, 0x0a, 0xc5, 0x85, 0xd5, 0xf6, 0xc5, 0xfd, 0xf9,
   0xc6, 0xc5, 0xcd, 0x71, 0xe0, 0x0f, 0xc5, 0x85, 0xdb, 0xf6, 0xc5, 0xfd, 0xfd, 0xc6, 0xc5, 0x8d,
   0xe5, 0xf9, 0xc5, 0x95, 0xfd, 0xff, 0xc5, 0xc5, 0x71, 0xe7, 0x0a, 0xc5, 0x85, 0xd5, 0xff],
  -- chunk 7: offset 0x388..0x40a (130 B, 29 insns)
  [0xc5, 0xf5, 0xf9, 0xcf, 0xc5, 0xc5, 0x71, 0xe1, 0x0f, 0xc5, 0x85, 0xdb, 0xff, 0xc5, 0xf5, 0xfd,
   0xcf, 0xc5, 0xfe, 0x7f, 0x00, 0xc5, 0xfe, 0x7f, 0x48, 0x20, 0x49, 0x83, 0xc0, 0x04, 0x49, 0x83,
   0xc1, 0x08, 0x49, 0x83, 0xc2, 0x10, 0x48, 0x83, 0xc0, 0x40, 0x4c, 0x39, 0xd8, 0x0f, 0x85, 0x85,
   0xfe, 0xff, 0xff, 0xc5, 0xf8, 0x77, 0x31, 0xc0, 0xc3, 0xb8, 0x01, 0x0d, 0x00, 0x00, 0xc5, 0x79,
   0x6e, 0xf8, 0xc4, 0x42, 0x7d, 0x79, 0xff, 0xb8, 0xbf, 0x4e, 0x00, 0x00, 0xc5, 0x79, 0x6e, 0xf0,
   0xc4, 0x42, 0x7d, 0x79, 0xf6, 0xb8, 0x00, 0x02, 0x00, 0x00, 0xc5, 0x79, 0x6e, 0xe8, 0xc4, 0x42,
   0x7d, 0x79, 0xed, 0x48, 0x89, 0xf0, 0x4c, 0x8d, 0x9e, 0x00, 0x02, 0x00, 0x00, 0x4c, 0x8d, 0x97,
   0xf0, 0x02, 0x00, 0x00, 0x4c, 0x8d, 0x8f, 0x78, 0x02, 0x00, 0x00, 0x4c, 0x8d, 0x87, 0x3c, 0x02,
   0x00, 0x00],
  -- chunk 8: offset 0x40a..0x48a (128 B, 27 insns)
  [0xc5, 0xfe, 0x6f, 0x00, 0xc5, 0xfe, 0x6f, 0x48, 0x20, 0xc4, 0xe3, 0x7d, 0x46, 0xd1, 0x20, 0xc4,
   0xe3, 0x7d, 0x46, 0xd9, 0x31, 0xc5, 0xed, 0x6c, 0xc3, 0xc5, 0xed, 0x6d, 0xcb, 0xc5, 0xfd, 0x70,
   0xc0, 0xd8, 0xc5, 0xfd, 0x70, 0xc9, 0xd8, 0xc5, 0xfd, 0x6c, 0xd1, 0xc5, 0xfd, 0x6d, 0xd9, 0xc4,
   0xc1, 0x7a, 0x6f, 0x22, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x05, 0xc5, 0xdd, 0x61, 0xe4, 0xc5, 0xfd,
   0x70, 0xe4, 0x27, 0xc4, 0xc1, 0x7a, 0x6f, 0xaa, 0x00, 0x01, 0x00, 0x00, 0xc4, 0xe3, 0xfd, 0x00,
   0xed, 0x05, 0xc5, 0xd5, 0x61, 0xed, 0xc5, 0xfd, 0x70, 0xed, 0x27, 0xc5, 0x65, 0xf9, 0xc2, 0xc5,
   0xed, 0xfd, 0xd3, 0xc5, 0x8d, 0xe5, 0xf2, 0xc5, 0x95, 0xfd, 0xf6, 0xc5, 0xcd, 0x71, 0xe6, 0x0a,
   0xc5, 0x85, 0xd5, 0xf6, 0xc5, 0xed, 0xf9, 0xd6, 0xc5, 0xbd, 0xd5, 0xf5, 0xc5, 0xbd, 0xe5, 0xfc],
  -- chunk 9: offset 0x48a..0x508 (126 B, 28 insns)
  [0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xde, 0xc5, 0xed, 0x62, 0xc3, 0xc5, 0xed, 0x6a, 0xcb,
   0xc4, 0xc1, 0x7a, 0x7e, 0x21, 0xc5, 0xd9, 0x61, 0xe4, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x05, 0xc5,
   0xfd, 0x70, 0xe4, 0x05, 0xc4, 0xc1, 0x7a, 0x7e, 0xa9, 0x00, 0x01, 0x00, 0x00, 0xc5, 0xd1, 0x61,
   0xed, 0xc4, 0xe3, 0xfd, 0x00, 0xed, 0x05, 0xc5, 0xfd, 0x70, 0xed, 0x05, 0xc5, 0x75, 0xf9, 0xc0,
   0xc5, 0xfd, 0xfd, 0xc1, 0xc5, 0x8d, 0xe5, 0xf0, 0xc5, 0x95, 0xfd, 0xf6, 0xc5, 0xcd, 0x71, 0xe6,
   0x0a, 0xc5, 0x85, 0xd5, 0xf6, 0xc5, 0xfd, 0xf9, 0xc6, 0xc5, 0xbd, 0xd5, 0xf5, 0xc5, 0xbd, 0xe5,
   0xfc, 0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xce, 0xc5, 0xfd, 0x6c, 0xd1, 0xc5, 0xfd, 0x6d,
   0xd9, 0xc4, 0xc1, 0x79, 0x6e, 0x20, 0xc5, 0xd9, 0x61, 0xe4, 0xc5, 0xd9, 0x62, 0xe4],
  -- chunk 10: offset 0x508..0x586 (126 B, 27 insns)
  [0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x05, 0xc4, 0xc1, 0x79, 0x6e, 0xa8, 0x00, 0x01, 0x00, 0x00, 0xc5,
   0xd1, 0x61, 0xed, 0xc5, 0xd1, 0x62, 0xed, 0xc4, 0xe3, 0xfd, 0x00, 0xed, 0x05, 0xc5, 0x65, 0xf9,
   0xc2, 0xc5, 0xed, 0xfd, 0xd3, 0xc5, 0x8d, 0xe5, 0xf2, 0xc5, 0x95, 0xfd, 0xf6, 0xc5, 0xcd, 0x71,
   0xe6, 0x0a, 0xc5, 0x85, 0xd5, 0xf6, 0xc5, 0xed, 0xf9, 0xd6, 0xc5, 0xbd, 0xd5, 0xf5, 0xc5, 0xbd,
   0xe5, 0xfc, 0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xde, 0xc4, 0xe3, 0x6d, 0x46, 0xc3, 0x20,
   0xc4, 0xe3, 0x6d, 0x46, 0xcb, 0x31, 0xc5, 0xfe, 0x7f, 0x00, 0xc5, 0xfe, 0x7f, 0x48, 0x20, 0x49,
   0x83, 0xea, 0x10, 0x49, 0x83, 0xe9, 0x08, 0x49, 0x83, 0xe8, 0x04, 0x48, 0x83, 0xc0, 0x40, 0x4c,
   0x39, 0xd8, 0x0f, 0x85, 0x8a, 0xfe, 0xff, 0xff, 0x41, 0xb8, 0x20, 0x00, 0x00, 0x00],
  -- chunk 11: offset 0x586..0x608 (130 B, 30 insns)
  [0x4c, 0x8d, 0x8f, 0x1e, 0x02, 0x00, 0x00, 0x48, 0x89, 0xf0, 0xc4, 0x42, 0x7d, 0x79, 0x19, 0xc4,
   0x42, 0x7d, 0x79, 0xa1, 0x00, 0x01, 0x00, 0x00, 0x49, 0x83, 0xe9, 0x02, 0x48, 0x89, 0xc1, 0x4a,
   0x8d, 0x14, 0x00, 0xc5, 0xfe, 0x6f, 0x01, 0xc4, 0xa1, 0x7e, 0x6f, 0x0c, 0x01, 0xc5, 0x75, 0xf9,
   0xc0, 0xc5, 0xfd, 0xfd, 0xc1, 0xc5, 0x8d, 0xe5, 0xf0, 0xc5, 0x95, 0xfd, 0xf6, 0xc5, 0xcd, 0x71,
   0xe6, 0x0a, 0xc5, 0x85, 0xd5, 0xf6, 0xc5, 0xfd, 0xf9, 0xc6, 0xc4, 0xc1, 0x3d, 0xd5, 0xf4, 0xc4,
   0xc1, 0x3d, 0xe5, 0xfb, 0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xce, 0xc5, 0xfe, 0x7f, 0x01,
   0xc4, 0xa1, 0x7e, 0x7f, 0x0c, 0x01, 0x48, 0x83, 0xc1, 0x20, 0x48, 0x39, 0xd1, 0x75, 0xb4, 0x4a,
   0x8d, 0x04, 0x40, 0x4c, 0x39, 0xd8, 0x75, 0x92, 0x49, 0xd1, 0xe0, 0x49, 0x81, 0xf8, 0x00, 0x02,
   0x00, 0x00],
  -- chunk 12: offset 0x608..0x68a (130 B, 32 insns)
  [0x75, 0x83, 0x48, 0x89, 0xf0, 0xc5, 0xfe, 0x6f, 0x00, 0xc5, 0x95, 0xd5, 0xf0, 0xc5, 0x95, 0xe5,
   0xf8, 0xc5, 0x85, 0xe5, 0xf6, 0xc5, 0xc5, 0xf9, 0xc6, 0xc5, 0x8d, 0xe5, 0xf0, 0xc5, 0x95, 0xfd,
   0xf6, 0xc5, 0xcd, 0x71, 0xe6, 0x0a, 0xc5, 0x85, 0xd5, 0xf6, 0xc5, 0xfd, 0xf9, 0xc6, 0xc5, 0xcd,
   0x71, 0xe0, 0x0f, 0xc5, 0x85, 0xdb, 0xf6, 0xc5, 0xfd, 0xfd, 0xc6, 0xc5, 0xfe, 0x7f, 0x00, 0x48,
   0x83, 0xc0, 0x20, 0x4c, 0x39, 0xd8, 0x75, 0xbd, 0xc5, 0xf8, 0x77, 0x31, 0xc0, 0xc3, 0x45, 0x31,
   0xc0, 0x42, 0x0f, 0xb7, 0x84, 0x47, 0x00, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc0, 0x4c, 0x69,
   0xc8, 0x69, 0xb7, 0xaf, 0x13, 0x49, 0xc1, 0xe9, 0x28, 0x4d, 0x69, 0xc9, 0x01, 0x0d, 0x00, 0x00,
   0x4c, 0x29, 0xc8, 0x48, 0x6b, 0xc0, 0x11, 0x4c, 0x69, 0xc8, 0x69, 0xb7, 0xaf, 0x13, 0x49, 0xc1,
   0xe9, 0x28],
  -- chunk 13: offset 0x68a..0x70b (129 B, 24 insns)
  [0x4d, 0x69, 0xc9, 0x01, 0x0d, 0x00, 0x00, 0x4c, 0x29, 0xc8, 0x46, 0x0f, 0xb7, 0x0c, 0x86, 0x46,
   0x0f, 0xb7, 0x54, 0x86, 0x02, 0x46, 0x0f, 0xb7, 0x9c, 0x86, 0x00, 0x02, 0x00, 0x00, 0x42, 0x0f,
   0xb7, 0x8c, 0x86, 0x02, 0x02, 0x00, 0x00, 0x4c, 0x0f, 0xaf, 0xd1, 0x42, 0x0f, 0xb7, 0x54, 0x86,
   0x02, 0x49, 0x0f, 0xaf, 0xd3, 0x49, 0x0f, 0xaf, 0xc9, 0x48, 0x01, 0xca, 0x48, 0x69, 0xca, 0x69,
   0xb7, 0xaf, 0x13, 0x48, 0xc1, 0xe9, 0x28, 0x48, 0x69, 0xc9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x29,
   0xca, 0x66, 0x42, 0x89, 0x94, 0x86, 0x02, 0x04, 0x00, 0x00, 0x49, 0x69, 0xca, 0x69, 0xb7, 0xaf,
   0x13, 0x48, 0xc1, 0xe9, 0x28, 0x48, 0x69, 0xc9, 0x01, 0x0d, 0x00, 0x00, 0x49, 0x29, 0xca, 0x4c,
   0x0f, 0xaf, 0xd0, 0x4d, 0x0f, 0xaf, 0xcb, 0x4d, 0x01, 0xd1, 0x49, 0x69, 0xc9, 0x69, 0xb7, 0xaf,
   0x13],
  -- chunk 14: offset 0x70b..0x736 (43 B, 9 insns)
  [0x48, 0xc1, 0xe9, 0x28, 0x48, 0x69, 0xc9, 0x01, 0x0d, 0x00, 0x00, 0x49, 0x29, 0xc9, 0x66, 0x46,
   0x89, 0x8c, 0x86, 0x00, 0x04, 0x00, 0x00, 0x49, 0x83, 0xc0, 0x01, 0x49, 0x81, 0xf8, 0x80, 0x00,
   0x00, 0x00, 0x0f, 0x85, 0x26, 0xff, 0xff, 0xff, 0x31, 0xc0, 0xc3]
]

def mlDsa87NttAvx2Chunks : List (List UInt8) := [
  -- chunk 0: offset 0x000..0x082 (130 B, 32 insns)
  [0x48, 0x83, 0xfa, 0x0b, 0x0f, 0x84, 0x58, 0x01, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x0c, 0x0f, 0x84,
   0xc4, 0x03, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x0d, 0x0f, 0x84, 0xca, 0x06, 0x00, 0x00, 0x48, 0x83,
   0xfa, 0x03, 0x0f, 0x84, 0xc0, 0x06, 0x00, 0x00, 0x48, 0x83, 0xfa, 0x01, 0x74, 0x77, 0x48, 0x83,
   0xfa, 0x02, 0x74, 0x71, 0x48, 0x83, 0xfa, 0x0a, 0x74, 0x6b, 0x48, 0x83, 0xfa, 0x04, 0x74, 0x0e,
   0x48, 0x83, 0xfa, 0x05, 0x74, 0x33, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3, 0xb8, 0xff,
   0xdf, 0x7f, 0xfc, 0x48, 0x0f, 0xaf, 0xc1, 0x89, 0xc0, 0x48, 0x69, 0xc0, 0x01, 0xe0, 0x7f, 0x00,
   0x48, 0x01, 0xc8, 0x48, 0xc1, 0xe8, 0x20, 0x4c, 0x8d, 0x80, 0xff, 0x1f, 0x80, 0xff, 0x48, 0x3d,
   0x01, 0xe0, 0x7f, 0x00, 0x49, 0x0f, 0x43, 0xc0, 0xc3, 0xb8, 0x01, 0x07, 0x20, 0x80, 0x48, 0x0f,
   0xaf, 0xc1],
  -- chunk 1: offset 0x082..0x104 (130 B, 30 insns)
  [0x48, 0xc1, 0xe8, 0x36, 0x48, 0x69, 0xc0, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x29, 0xc1, 0x48, 0x89,
   0xc8, 0x4c, 0x8d, 0x80, 0xff, 0x1f, 0x80, 0xff, 0x48, 0x3d, 0x01, 0xe0, 0x7f, 0x00, 0x49, 0x0f,
   0x43, 0xc0, 0xc3, 0xb8, 0x00, 0xfe, 0x3f, 0x00, 0x41, 0xba, 0xff, 0xdf, 0x7f, 0xfc, 0x45, 0x31,
   0xc0, 0x42, 0x89, 0x04, 0x07, 0x48, 0x69, 0xc0, 0x93, 0xea, 0x1f, 0x00, 0x49, 0x89, 0xc1, 0x4d,
   0x0f, 0xaf, 0xca, 0x45, 0x89, 0xc9, 0x4d, 0x69, 0xc9, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x01, 0xc8,
   0x48, 0xc1, 0xe8, 0x20, 0x4c, 0x8d, 0x88, 0xff, 0x1f, 0x80, 0xff, 0x48, 0x3d, 0x01, 0xe0, 0x7f,
   0x00, 0x49, 0x0f, 0x43, 0xc1, 0x49, 0x83, 0xc0, 0x04, 0x49, 0x81, 0xf8, 0x00, 0x04, 0x00, 0x00,
   0x75, 0xbf, 0x45, 0x31, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xe0, 0x55, 0x48, 0xd1, 0xe0, 0x4d,
   0x89, 0xc1],
  -- chunk 2: offset 0x104..0x184 (128 B, 32 insns)
  [0x49, 0xd1, 0xe9, 0x49, 0x83, 0xe1, 0x55, 0x49, 0x09, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0x83, 0xe0,
   0x33, 0x48, 0xc1, 0xe0, 0x02, 0x49, 0xc1, 0xe9, 0x02, 0x49, 0x83, 0xe1, 0x33, 0x49, 0x09, 0xc1,
   0x4c, 0x89, 0xc8, 0x48, 0x83, 0xe0, 0x0f, 0x48, 0xc1, 0xe0, 0x04, 0x49, 0xc1, 0xe9, 0x04, 0x49,
   0x09, 0xc1, 0x42, 0x8b, 0x04, 0x8f, 0x42, 0x89, 0x84, 0x87, 0x00, 0x04, 0x00, 0x00, 0x49, 0x83,
   0xc0, 0x01, 0x49, 0x81, 0xf8, 0x00, 0x01, 0x00, 0x00, 0x75, 0xa8, 0x48, 0x83, 0xfa, 0x01, 0x74,
   0x0d, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x84, 0x79, 0x02, 0x00, 0x00, 0x31, 0xc0, 0xc3, 0xb8, 0x01,
   0xe0, 0x7f, 0x00, 0xc5, 0x79, 0x6e, 0xf8, 0xc4, 0x42, 0x7d, 0x58, 0xff, 0xb8, 0x01, 0x20, 0x80,
   0x03, 0xc5, 0x79, 0x6e, 0xf0, 0xc4, 0x42, 0x7d, 0x58, 0xf6, 0x41, 0xb8, 0x00, 0x02, 0x00, 0x00],
  -- chunk 3: offset 0x184..0x204 (128 B, 28 insns)
  [0x4c, 0x8d, 0x8f, 0x04, 0x04, 0x00, 0x00, 0x4c, 0x8d, 0x9e, 0x00, 0x04, 0x00, 0x00, 0x48, 0x89,
   0xf0, 0xc4, 0x42, 0x7d, 0x58, 0x21, 0x49, 0x83, 0xc1, 0x04, 0x48, 0x89, 0xc1, 0x4a, 0x8d, 0x14,
   0x00, 0xc5, 0xfe, 0x6f, 0x01, 0xc4, 0xa1, 0x7e, 0x6f, 0x0c, 0x01, 0xc5, 0xed, 0x73, 0xd1, 0x20,
   0xc4, 0xc2, 0x75, 0x28, 0xdc, 0xc4, 0xc2, 0x6d, 0x28, 0xe4, 0xc4, 0xc2, 0x65, 0x40, 0xee, 0xc4,
   0xc2, 0x5d, 0x40, 0xf6, 0xc4, 0xc2, 0x55, 0x28, 0xef, 0xc4, 0xc2, 0x4d, 0x28, 0xf7, 0xc5, 0xe5,
   0xfb, 0xdd, 0xc5, 0xdd, 0xfb, 0xe6, 0xc5, 0xe5, 0x73, 0xd3, 0x20, 0xc4, 0xe3, 0x65, 0x02, 0xdc,
   0xaa, 0xc5, 0xfd, 0xfa, 0xcb, 0xc5, 0xfd, 0xfe, 0xc3, 0xc5, 0xfe, 0x7f, 0x01, 0xc4, 0xa1, 0x7e,
   0x7f, 0x0c, 0x01, 0x48, 0x83, 0xc1, 0x20, 0x48, 0x39, 0xd1, 0x75, 0xa5, 0x4a, 0x8d, 0x04, 0x40],
  -- chunk 4: offset 0x204..0x285 (129 B, 27 insns)
  [0x4c, 0x39, 0xd8, 0x75, 0x8c, 0x49, 0xd1, 0xe8, 0x49, 0x83, 0xf8, 0x10, 0x75, 0x80, 0xb8, 0x00,
   0x00, 0x40, 0x00, 0xc5, 0x79, 0x6e, 0xe8, 0xc4, 0x42, 0x7d, 0x58, 0xed, 0x48, 0x89, 0xf0, 0x4c,
   0x8d, 0x87, 0x80, 0x04, 0x00, 0x00, 0x4c, 0x8d, 0x8f, 0x00, 0x05, 0x00, 0x00, 0x4c, 0x8d, 0x97,
   0x00, 0x06, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x00, 0xc5, 0xfe, 0x6f, 0x48, 0x20, 0xc4, 0xe3, 0x7d,
   0x46, 0xd1, 0x20, 0xc4, 0xe3, 0x7d, 0x46, 0xd9, 0x31, 0xc4, 0xc1, 0x7a, 0x7e, 0x20, 0xc5, 0xf9,
   0x70, 0xe4, 0x50, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x50, 0xc5, 0xd5, 0x73, 0xd3, 0x20, 0xc4, 0xe2,
   0x65, 0x28, 0xf4, 0xc4, 0xe2, 0x55, 0x28, 0xfc, 0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45,
   0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb,
   0xf0],
  -- chunk 5: offset 0x285..0x307 (130 B, 27 insns)
  [0xc4, 0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xf7, 0xaa,
   0xc5, 0xed, 0xfa, 0xde, 0xc5, 0xed, 0xfe, 0xd6, 0xc5, 0xed, 0x6c, 0xc3, 0xc5, 0xed, 0x6d, 0xcb,
   0xc4, 0xc1, 0x7a, 0x6f, 0x21, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x50, 0xc5, 0xfd, 0x70, 0xe4, 0x50,
   0xc5, 0xd5, 0x73, 0xd1, 0x20, 0xc4, 0xe2, 0x75, 0x28, 0xf4, 0xc4, 0xe2, 0x55, 0x28, 0xfc, 0xc4,
   0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42,
   0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4, 0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73,
   0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xf7, 0xaa, 0xc5, 0xfd, 0xfa, 0xce, 0xc5, 0xfd, 0xfe, 0xc6,
   0xc5, 0xfd, 0x70, 0xc0, 0xd8, 0xc5, 0xfd, 0x70, 0xc9, 0xd8, 0xc5, 0xfd, 0x6c, 0xd1, 0xc5, 0xfd,
   0x6d, 0xd9],
  -- chunk 6: offset 0x307..0x389 (130 B, 27 insns)
  [0xc4, 0xc1, 0x7e, 0x6f, 0x22, 0xc5, 0xfd, 0x70, 0xe4, 0xd8, 0xc5, 0xad, 0x73, 0xd4, 0x20, 0xc5,
   0xd5, 0x73, 0xd3, 0x20, 0xc4, 0xe2, 0x65, 0x28, 0xf4, 0xc4, 0xc2, 0x55, 0x28, 0xfa, 0xc4, 0x42,
   0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42, 0x35,
   0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4, 0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73, 0xd6,
   0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xf7, 0xaa, 0xc5, 0xed, 0xfa, 0xde, 0xc5, 0xed, 0xfe, 0xd6, 0xc5,
   0xed, 0x62, 0xe3, 0xc5, 0xed, 0x6a, 0xeb, 0xc5, 0xdd, 0x6c, 0xd5, 0xc5, 0xdd, 0x6d, 0xdd, 0xc4,
   0xe3, 0x6d, 0x46, 0xc3, 0x20, 0xc4, 0xe3, 0x6d, 0x46, 0xcb, 0x31, 0xc5, 0x95, 0xfe, 0xf0, 0xc5,
   0xcd, 0x72, 0xe6, 0x17, 0xc4, 0xc2, 0x4d, 0x40, 0xf7, 0xc5, 0xfd, 0xfa, 0xc6, 0xc5, 0xcd, 0x72,
   0xe0, 0x1f],
  -- chunk 7: offset 0x389..0x405 (124 B, 30 insns)
  [0xc5, 0x85, 0xdb, 0xf6, 0xc5, 0xfd, 0xfe, 0xc6, 0xc5, 0x95, 0xfe, 0xf9, 0xc5, 0xc5, 0x72, 0xe7,
   0x17, 0xc4, 0xc2, 0x45, 0x40, 0xff, 0xc5, 0xf5, 0xfa, 0xcf, 0xc5, 0xc5, 0x72, 0xe1, 0x1f, 0xc5,
   0x85, 0xdb, 0xff, 0xc5, 0xf5, 0xfe, 0xcf, 0xc5, 0xfe, 0x7f, 0x00, 0xc5, 0xfe, 0x7f, 0x48, 0x20,
   0x49, 0x83, 0xc0, 0x08, 0x49, 0x83, 0xc1, 0x10, 0x49, 0x83, 0xc2, 0x20, 0x48, 0x83, 0xc0, 0x40,
   0x4c, 0x39, 0xd8, 0x0f, 0x85, 0x66, 0xfe, 0xff, 0xff, 0xc5, 0xf8, 0x77, 0x31, 0xc0, 0xc3, 0xb8,
   0x01, 0xe0, 0x7f, 0x00, 0xc5, 0x79, 0x6e, 0xf8, 0xc4, 0x42, 0x7d, 0x58, 0xff, 0xb8, 0x01, 0x20,
   0x80, 0x03, 0xc5, 0x79, 0x6e, 0xf0, 0xc4, 0x42, 0x7d, 0x58, 0xf6, 0xb8, 0x00, 0x00, 0x40, 0x00,
   0xc5, 0x79, 0x6e, 0xe8, 0xc4, 0x42, 0x7d, 0x58, 0xed, 0x48, 0x89, 0xf0],
  -- chunk 8: offset 0x405..0x485 (128 B, 25 insns)
  [0x4c, 0x8d, 0x9e, 0x00, 0x04, 0x00, 0x00, 0x4c, 0x8d, 0x97, 0xe0, 0x07, 0x00, 0x00, 0x4c, 0x8d,
   0x8f, 0xf0, 0x05, 0x00, 0x00, 0x4c, 0x8d, 0x87, 0xf8, 0x04, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x00,
   0xc5, 0xfe, 0x6f, 0x48, 0x20, 0xc4, 0xe3, 0x7d, 0x46, 0xd1, 0x20, 0xc4, 0xe3, 0x7d, 0x46, 0xd9,
   0x31, 0xc5, 0xed, 0x6c, 0xc3, 0xc5, 0xed, 0x6d, 0xcb, 0xc5, 0xfd, 0x70, 0xc0, 0xd8, 0xc5, 0xfd,
   0x70, 0xc9, 0xd8, 0xc5, 0xfd, 0x6c, 0xd1, 0xc5, 0xfd, 0x6d, 0xd9, 0xc4, 0xc1, 0x7e, 0x6f, 0x22,
   0xc4, 0xe3, 0x5d, 0x46, 0xe4, 0x01, 0xc5, 0xfd, 0x70, 0xe4, 0x27, 0xc5, 0xad, 0x73, 0xd4, 0x20,
   0xc5, 0x65, 0xfa, 0xda, 0xc5, 0xed, 0xfe, 0xd3, 0xc5, 0x95, 0xfe, 0xf2, 0xc5, 0xcd, 0x72, 0xe6,
   0x17, 0xc4, 0xc2, 0x4d, 0x40, 0xf7, 0xc5, 0xed, 0xfa, 0xd6, 0xc4, 0xc1, 0x55, 0x73, 0xd3, 0x20],
  -- chunk 9: offset 0x485..0x504 (127 B, 26 insns)
  [0xc4, 0xe2, 0x25, 0x28, 0xf4, 0xc4, 0xc2, 0x55, 0x28, 0xfa, 0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4,
   0x42, 0x45, 0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1,
   0x4d, 0xfb, 0xf0, 0xc4, 0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d,
   0x02, 0xdf, 0xaa, 0xc5, 0xed, 0x62, 0xc3, 0xc5, 0xed, 0x6a, 0xcb, 0xc4, 0xc1, 0x7a, 0x6f, 0x21,
   0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x05, 0xc5, 0xfd, 0x70, 0xe4, 0x05, 0xc5, 0x75, 0xfa, 0xd8, 0xc5,
   0xfd, 0xfe, 0xc1, 0xc5, 0x95, 0xfe, 0xf0, 0xc5, 0xcd, 0x72, 0xe6, 0x17, 0xc4, 0xc2, 0x4d, 0x40,
   0xf7, 0xc5, 0xfd, 0xfa, 0xc6, 0xc4, 0xc1, 0x55, 0x73, 0xd3, 0x20, 0xc4, 0xe2, 0x25, 0x28, 0xf4,
   0xc4, 0xe2, 0x55, 0x28, 0xfc, 0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce],
  -- chunk 10: offset 0x504..0x583 (127 B, 26 insns)
  [0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4,
   0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xcf, 0xaa, 0xc5,
   0xfd, 0x6c, 0xd1, 0xc5, 0xfd, 0x6d, 0xd9, 0xc4, 0xc1, 0x7a, 0x7e, 0x20, 0xc5, 0xf9, 0x70, 0xe4,
   0x05, 0xc4, 0xe3, 0xfd, 0x00, 0xe4, 0x50, 0xc5, 0x65, 0xfa, 0xda, 0xc5, 0xed, 0xfe, 0xd3, 0xc5,
   0x95, 0xfe, 0xf2, 0xc5, 0xcd, 0x72, 0xe6, 0x17, 0xc4, 0xc2, 0x4d, 0x40, 0xf7, 0xc5, 0xed, 0xfa,
   0xd6, 0xc4, 0xc1, 0x55, 0x73, 0xd3, 0x20, 0xc4, 0xe2, 0x25, 0x28, 0xf4, 0xc4, 0xe2, 0x55, 0x28,
   0xfc, 0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7,
   0xc4, 0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4, 0xc1, 0x45, 0xfb, 0xf9],
  -- chunk 11: offset 0x583..0x600 (125 B, 27 insns)
  [0xc5, 0xcd, 0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xdf, 0xaa, 0xc4, 0xe3, 0x6d, 0x46, 0xc3,
   0x20, 0xc4, 0xe3, 0x6d, 0x46, 0xcb, 0x31, 0xc5, 0xfe, 0x7f, 0x00, 0xc5, 0xfe, 0x7f, 0x48, 0x20,
   0x49, 0x83, 0xea, 0x20, 0x49, 0x83, 0xe9, 0x10, 0x49, 0x83, 0xe8, 0x08, 0x48, 0x83, 0xc0, 0x40,
   0x4c, 0x39, 0xd8, 0x0f, 0x85, 0x65, 0xfe, 0xff, 0xff, 0x41, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x4c,
   0x8d, 0x8f, 0x7c, 0x04, 0x00, 0x00, 0x48, 0x89, 0xf0, 0xc4, 0x42, 0x7d, 0x58, 0x21, 0x49, 0x83,
   0xe9, 0x04, 0x48, 0x89, 0xc1, 0x4a, 0x8d, 0x14, 0x00, 0xc5, 0xfe, 0x6f, 0x01, 0xc4, 0xa1, 0x7e,
   0x6f, 0x0c, 0x01, 0xc5, 0x75, 0xfa, 0xd8, 0xc5, 0xfd, 0xfe, 0xc1, 0xc5, 0x95, 0xfe, 0xf0, 0xc5,
   0xcd, 0x72, 0xe6, 0x17, 0xc4, 0xc2, 0x4d, 0x40, 0xf7, 0xc5, 0xfd, 0xfa, 0xc6],
  -- chunk 12: offset 0x600..0x67e (126 B, 27 insns)
  [0xc4, 0xc1, 0x55, 0x73, 0xd3, 0x20, 0xc4, 0xc2, 0x25, 0x28, 0xf4, 0xc4, 0xc2, 0x55, 0x28, 0xfc,
   0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4,
   0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4, 0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd,
   0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xcf, 0xaa, 0xc5, 0xfe, 0x7f, 0x01, 0xc4, 0xa1, 0x7e,
   0x7f, 0x0c, 0x01, 0x48, 0x83, 0xc1, 0x20, 0x48, 0x39, 0xd1, 0x75, 0x90, 0x4a, 0x8d, 0x04, 0x40,
   0x4c, 0x39, 0xd8, 0x0f, 0x85, 0x73, 0xff, 0xff, 0xff, 0x49, 0xd1, 0xe0, 0x49, 0x81, 0xf8, 0x00,
   0x04, 0x00, 0x00, 0x0f, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb8, 0xfe, 0x3f, 0x00, 0x00, 0xc5, 0x79,
   0x6e, 0xe0, 0xc4, 0x42, 0x7d, 0x58, 0xe4, 0x48, 0x89, 0xf0, 0xc5, 0xfe, 0x6f, 0x00],
  -- chunk 13: offset 0x67e..0x6ff (129 B, 30 insns)
  [0xc5, 0xd5, 0x73, 0xd0, 0x20, 0xc4, 0xc2, 0x7d, 0x28, 0xf4, 0xc4, 0xc2, 0x55, 0x28, 0xfc, 0xc4,
   0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce, 0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42,
   0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4, 0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73,
   0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xc7, 0xaa, 0xc5, 0x95, 0xfe, 0xf0, 0xc5, 0xcd, 0x72, 0xe6,
   0x17, 0xc4, 0xc2, 0x4d, 0x40, 0xf7, 0xc5, 0xfd, 0xfa, 0xc6, 0xc5, 0xcd, 0x72, 0xe0, 0x1f, 0xc5,
   0x85, 0xdb, 0xf6, 0xc5, 0xfd, 0xfe, 0xc6, 0xc5, 0xfe, 0x7f, 0x00, 0x48, 0x83, 0xc0, 0x20, 0x4c,
   0x39, 0xd8, 0x75, 0x98, 0xc5, 0xf8, 0x77, 0x31, 0xc0, 0xc3, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0xc5,
   0x79, 0x6e, 0xf8, 0xc4, 0x42, 0x7d, 0x58, 0xff, 0xb8, 0x01, 0x20, 0x80, 0x03, 0xc5, 0x79, 0x6e,
   0xf0],
  -- chunk 14: offset 0x6ff..0x77d (126 B, 25 insns)
  [0xc4, 0x42, 0x7d, 0x58, 0xf6, 0xb8, 0x00, 0x00, 0x40, 0x00, 0xc5, 0x79, 0x6e, 0xe8, 0xc4, 0x42,
   0x7d, 0x58, 0xed, 0xb8, 0xff, 0x19, 0x24, 0x00, 0xc5, 0x79, 0x6e, 0xe0, 0xc4, 0x42, 0x7d, 0x58,
   0xe4, 0x48, 0x89, 0xf0, 0x4c, 0x8d, 0x9e, 0x00, 0x04, 0x00, 0x00, 0xc5, 0xfe, 0x6f, 0x00, 0xc5,
   0xfe, 0x6f, 0x88, 0x00, 0x04, 0x00, 0x00, 0xc5, 0xd5, 0x73, 0xd0, 0x20, 0xc4, 0xc2, 0x7d, 0x28,
   0xf4, 0xc4, 0xc2, 0x55, 0x28, 0xfc, 0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce,
   0xc4, 0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4,
   0xc1, 0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xc7, 0xaa, 0xc5,
   0xd5, 0x73, 0xd0, 0x20, 0xc5, 0xad, 0x73, 0xd1, 0x20, 0xc4, 0xe2, 0x7d, 0x28, 0xf1],
  -- chunk 15: offset 0x77d..0x7e5 (104 B, 23 insns)
  [0xc4, 0xc2, 0x55, 0x28, 0xfa, 0xc4, 0x42, 0x4d, 0x40, 0xc6, 0xc4, 0x42, 0x45, 0x40, 0xce, 0xc4,
   0x42, 0x3d, 0x28, 0xc7, 0xc4, 0x42, 0x35, 0x28, 0xcf, 0xc4, 0xc1, 0x4d, 0xfb, 0xf0, 0xc4, 0xc1,
   0x45, 0xfb, 0xf9, 0xc5, 0xcd, 0x73, 0xd6, 0x20, 0xc4, 0xe3, 0x4d, 0x02, 0xc7, 0xaa, 0xc5, 0x95,
   0xfe, 0xf0, 0xc5, 0xcd, 0x72, 0xe6, 0x17, 0xc4, 0xc2, 0x4d, 0x40, 0xf7, 0xc5, 0xfd, 0xfa, 0xc6,
   0xc5, 0xcd, 0x72, 0xe0, 0x1f, 0xc5, 0x85, 0xdb, 0xf6, 0xc5, 0xfd, 0xfe, 0xc6, 0xc5, 0xfe, 0x7f,
   0x80, 0x00, 0x08, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x20, 0x4c, 0x39, 0xd8, 0x0f, 0x85, 0x4b, 0xff,
   0xff, 0xff, 0xc5, 0xf8, 0x77, 0x31, 0xc0, 0xc3]
]


/-- Flat 1,846-byte PIC x86-64+AVX2 machine-code image for `noble_mlkem1024_ntt`. -/
def mlkem1024NttAvx2Bytes : List UInt8 := mlkem1024NttAvx2Chunks.flatten

/-- Exact Lean-proved static stack bound for `mlkem1024NttAvx2Chunks`:
0 B local frame + 0 callee-saved pushes + 8 B caller return address = 8 B. -/
def mlkem1024NttAvx2StaticStackBound : Nat := 8

theorem mlkem1024NttAvx2Bytes_length : mlkem1024NttAvx2Bytes.length = 1846 := by
  have hlens : (mlkem1024NttAvx2Chunks.map List.length).sum = 1846 := rfl
  rw [← hlens]; unfold mlkem1024NttAvx2Bytes; exact List.length_flatten

/-- Flat 2,021-byte PIC x86-64+AVX2 machine-code image for `noble_mldsa87_ntt`. -/
def mlDsa87NttAvx2Bytes : List UInt8 := mlDsa87NttAvx2Chunks.flatten

/-- Exact Lean-proved static stack bound for `mlDsa87NttAvx2Chunks`:
0 B local frame + 0 callee-saved pushes + 8 B caller return address = 8 B. -/
def mlDsa87NttAvx2StaticStackBound : Nat := 8

theorem mlDsa87NttAvx2Bytes_length : mlDsa87NttAvx2Bytes.length = 2021 := by
  have hlens : (mlDsa87NttAvx2Chunks.map List.length).sum = 2021 := rfl
  rw [← hlens]; unfold mlDsa87NttAvx2Bytes; exact List.length_flatten


@[simp] def getWord (v : Ymm) (i : Nat) : BitVec 16 := BitVec.extractLsb' (16 * i) 16 v

def ofWordsAux (f : Nat → BitVec 16) : Nat → Ymm
  | 0 => 0#256
  | k + 1 => ofWordsAux f k ||| (BitVec.zeroExtend 256 (f k) <<< (16 * k))

def ofWords (f : Nat → BitVec 16) : Ymm := ofWordsAux f 16

def ofQwordsAux (f : Nat → BitVec 64) : Nat → Ymm
  | 0 => 0#256
  | k + 1 => ofQwordsAux f k ||| (BitVec.zeroExtend 256 (f k) <<< (64 * k))

def ofQwords (f : Nat → BitVec 64) : Ymm := ofQwordsAux f 4

private theorem getLsbD_ofWordsAux (f : Nat → BitVec 16) (n bit : Nat) (hn : n ≤ 16) (hbit : bit < 256) :
    (ofWordsAux f n).getLsbD bit =
      if bit < 16 * n then (f (bit / 16)).getLsbD (bit % 16) else false := by
  induction n with
  | zero => simp [ofWordsAux]
  | succ k ih =>
    unfold ofWordsAux
    rw [BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft]
    by_cases hlt : bit < 16 * k
    · simp [hlt, show bit < 16 * (k + 1) by omega]
    · by_cases hcur : bit < 16 * (k + 1)
      · have hdiv : bit / 16 = k := by omega
        have hmod : bit % 16 = bit - 16 * k := by omega
        simp [hlt, hcur, hbit, show bit - 16 * k < 256 by omega, hdiv, hmod]
      · have hzero : (f k).getLsbD (bit - 16 * k) = false :=
          BitVec.getLsbD_of_ge (f k) (bit - 16 * k) (by omega)
        simp [hlt, hcur, hbit, show bit - 16 * k < 256 by omega, hzero]

theorem getWord_ofWords (f : Nat → BitVec 16) (i : Nat) (hi : i < 16) :
    getWord (ofWords f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getWord, BitVec.getLsbD_extractLsb', ofWords]
  rw [getLsbD_ofWordsAux f 16 (16 * i + b) (by omega) (by omega)]
  simp [hb, show 16 * i + b < 16 * 16 by omega,
        show (16 * i + b) / 16 = i by omega, show (16 * i + b) % 16 = b by omega]

private theorem getLsbD_ofQwordsAux (f : Nat → BitVec 64) (n bit : Nat) (hn : n ≤ 4) (hbit : bit < 256) :
    (ofQwordsAux f n).getLsbD bit =
      if bit < 64 * n then (f (bit / 64)).getLsbD (bit % 64) else false := by
  induction n with
  | zero => simp [ofQwordsAux]
  | succ k ih =>
    unfold ofQwordsAux
    rw [BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft]
    by_cases hlt : bit < 64 * k
    · simp [hlt, show bit < 64 * (k + 1) by omega]
    · by_cases hcur : bit < 64 * (k + 1)
      · have hdiv : bit / 64 = k := by omega
        have hmod : bit % 64 = bit - 64 * k := by omega
        simp [hlt, hcur, hbit, show bit - 64 * k < 256 by omega, hdiv, hmod]
      · have hzero : (f k).getLsbD (bit - 64 * k) = false :=
          BitVec.getLsbD_of_ge (f k) (bit - 64 * k) (by omega)
        simp [hlt, hcur, hbit, show bit - 64 * k < 256 by omega, hzero]

theorem getQword_ofQwords (f : Nat → BitVec 64) (q : Nat) (hq : q < 4) :
    getQword (ofQwords f) q = f q := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getQword, BitVec.getLsbD_extractLsb', ofQwords]
  rw [getLsbD_ofQwordsAux f 4 (64 * q + b) (by omega) (by omega)]
  simp [hb, show 64 * q + b < 64 * 4 by omega,
        show (64 * q + b) / 64 = q by omega, show (64 * q + b) % 64 = b by omega]

theorem getWord_getDword (v : Ymm) (i : Nat) :
    getWord v i = BitVec.extractLsb' (16 * (i % 2)) 16 (getDword v (i / 2)) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getWord, getDword, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  have h1 : 16 * (i % 2) + b < 32 := by omega
  have h2 : 32 * (i / 2) + (16 * (i % 2) + b) = 16 * i + b := by omega
  simp [h1, h2]

theorem getDword_getQword (v : Ymm) (i : Nat) :
    getDword v i = BitVec.extractLsb' (32 * (i % 2)) 32 (getQword v (i / 2)) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getDword, getQword, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  have h1 : 32 * (i % 2) + b < 64 := by omega
  have h2 : 64 * (i / 2) + (32 * (i % 2) + b) = 32 * i + b := by omega
  simp [h1, h2]

def mulhw16 (a b : BitVec 16) : BitVec 16 :=
  BitVec.extractLsb' 16 16 (BitVec.signExtend 32 a * BitVec.signExtend 32 b)

def sraw16 (a : BitVec 16) (imm : UInt8) : BitVec 16 :=
  BitVec.sshiftRight a (min imm.toNat 15)

def srad32 (a : BitVec 32) (imm : UInt8) : BitVec 32 :=
  BitVec.sshiftRight a (min imm.toNat 31)

def srlq64 (a : BitVec 64) (imm : UInt8) : BitVec 64 :=
  if imm.toNat ≥ 64 then 0#64 else a >>> imm.toNat

def fqmul16 (a zm zq : BitVec 16) : BitVec 16 :=
  mulhw16 a zm - mulhw16 (a * zq) (BitVec.ofNat 16 3329)

def barrett16 (x : BitVec 16) : BitVec 16 :=
  let t := sraw16 (mulhw16 x (BitVec.ofNat 16 20159) + BitVec.ofNat 16 512) 10
  x - t * BitVec.ofNat 16 3329

def canon16 (x : BitVec 16) : BitVec 16 :=
  let r := barrett16 x
  r + (sraw16 r 15 &&& BitVec.ofNat 16 3329)

def montMul32 (a z : BitVec 32) : BitVec 32 :=
  let p : BitVec 64 := BitVec.signExtend 64 a * BitVec.signExtend 64 z
  let m : BitVec 32 := BitVec.extractLsb' 0 32 p * BitVec.ofNat 32 58728449
  let mq : BitVec 64 := BitVec.signExtend 64 m * BitVec.signExtend 64 (BitVec.ofNat 32 8380417)
  BitVec.extractLsb' 32 32 (p - mq)

def barrett32 (x : BitVec 32) : BitVec 32 :=
  let t := srad32 (x + BitVec.ofNat 32 4194304) 23
  x - t * BitVec.ofNat 32 8380417

def canon32 (x : BitVec 32) : BitVec 32 :=
  let r := barrett32 x
  r + (srad32 r 31 &&& BitVec.ofNat 32 8380417)

private theorem int_bmod16_eq {x : Int} (hlo : (-32768 : Int) ≤ x) (hhi : x < 32768) :
    x.bmod (2 ^ 16) = x :=
  Int.bmod_eq_of_le (Int.le_trans (by decide) hlo) (Int.lt_of_lt_of_le hhi (by decide))

private theorem int_bmod32_eq {x : Int} (hlo : (-2147483648 : Int) ≤ x) (hhi : x < 2147483648) :
    x.bmod (2 ^ 32) = x :=
  Int.bmod_eq_of_le (Int.le_trans (by decide) hlo) (Int.lt_of_lt_of_le hhi (by decide))

private theorem int_bmod64_eq {x : Int} (hlo : (-9223372036854775808 : Int) ≤ x) (hhi : x < 9223372036854775808) :
    x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le (Int.le_trans (by decide) hlo) (Int.lt_of_lt_of_le hhi (by decide))

private theorem int_mul_bound (x y : Int) (Bx By : Nat)
    (hx : -(Bx : Int) ≤ x ∧ x ≤ Bx) (hy : -(By : Int) ≤ y ∧ y ≤ By) :
    -((Bx * By : Nat) : Int) ≤ x * y ∧ x * y ≤ (Bx * By : Nat) := by
  have h1 : x.natAbs ≤ Bx := by omega
  have h2 : y.natAbs ≤ By := by omega
  have h3 : (x * y).natAbs ≤ Bx * By := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
  omega

private theorem int_bmod_sub_dvd (x : Int) (m : Nat) :
    (x.bmod m - x) % (m : Int) = 0 := by
  have h : x.bmod m % (m : Int) = x % (m : Int) := Int.bmod_emod
  rw [Int.sub_emod, h, Int.sub_self]; simp

private theorem int_mul_mod_zero_l {x y m : Int} (h : x % m = 0) : (x * y) % m = 0 := by
  rw [Int.mul_emod, h]; simp

private theorem int_mul_mod_zero_r {x y m : Int} (h : y % m = 0) : (x * y) % m = 0 := by
  rw [Int.mul_emod, h]; simp

private theorem int_mont_div_identity (p m q qinv R k : Int)
    (hm : (m - p * qinv) % R = 0) (hk : 1 - qinv * q = k * R) :
    (p - m * q) % R = 0 := by
  have h1 : p - m * q = p * (1 - qinv * q) - (m - p * qinv) * q := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_assoc]; omega
  rw [h1, hk, Int.sub_emod]
  have ha : (p * (k * R)) % R = 0 := by
    rw [← Int.mul_assoc, Int.mul_emod, Int.emod_self]; simp
  have hb : ((m - p * qinv) * q) % R = 0 := int_mul_mod_zero_l hm
  rw [ha, hb]; simp

private theorem extractHi16_toInt (p : BitVec 32) :
    (BitVec.extractLsb' 16 16 p).toInt = p.toInt / 65536 := by
  have htoNat : (BitVec.extractLsb' 16 16 p).toNat = (p.toNat >>> 16) % 65536 := by
    simp [BitVec.extractLsb'_toNat]
  have hshr : p.toNat >>> 16 = p.toNat / 65536 := by
    rw [Nat.shiftRight_eq_div_pow]
  have hp_lt : p.toNat < 2 ^ 32 := p.isLt
  have hdiv_lt : p.toNat / 65536 < 65536 := by omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, htoNat, hshr,
      Nat.mod_eq_of_lt hdiv_lt]
  by_cases hsign : 2 * p.toNat < 2 ^ 32
  · have hsign2 : 2 * (p.toNat / 65536) < 2 ^ 16 := by omega
    simp [hsign, hsign2]
  · have hsign2 : ¬(2 * (p.toNat / 65536) < 2 ^ 16) := by omega
    simp [hsign, hsign2]; omega

private theorem extractHi32_toInt (p : BitVec 64) :
    (BitVec.extractLsb' 32 32 p).toInt = p.toInt / 4294967296 := by
  have htoNat : (BitVec.extractLsb' 32 32 p).toNat = (p.toNat >>> 32) % 4294967296 := by
    simp [BitVec.extractLsb'_toNat]
  have hshr : p.toNat >>> 32 = p.toNat / 4294967296 := by
    rw [Nat.shiftRight_eq_div_pow]
  have hp_lt : p.toNat < 2 ^ 64 := p.isLt
  have hdiv_lt : p.toNat / 4294967296 < 4294967296 := by omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, htoNat, hshr,
      Nat.mod_eq_of_lt hdiv_lt]
  by_cases hsign : 2 * p.toNat < 2 ^ 64
  · have hsign2 : 2 * (p.toNat / 4294967296) < 2 ^ 32 := by omega
    simp [hsign, hsign2]
  · have hsign2 : ¬(2 * (p.toNat / 4294967296) < 2 ^ 32) := by omega
    simp [hsign, hsign2]; omega

private theorem extractLo32_toInt_mod (p : BitVec 64) :
    ((BitVec.extractLsb' 0 32 p).toInt - p.toInt) % 4294967296 = 0 := by
  have htoNat : (BitVec.extractLsb' 0 32 p).toNat = p.toNat % 4294967296 := by
    simp [BitVec.extractLsb'_toNat]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, htoNat]
  split <;> split <;> omega

private theorem mulhw16_toInt (a b : BitVec 16) :
    (mulhw16 a b).toInt = (a.toInt * b.toInt) / 65536 := by
  unfold mulhw16
  rw [extractHi16_toInt]
  have ha := a.toInt_lt; have ha0 := a.le_toInt
  have hb := b.toInt_lt; have hb0 := b.le_toInt
  have hse_a : (BitVec.signExtend 32 a).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hse_b : (BitVec.signExtend 32 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hprod := int_mul_bound a.toInt b.toInt 32768 32768 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hmul : (BitVec.signExtend 32 a * BitVec.signExtend 32 b).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, hse_a, hse_b]
    exact int_bmod32_eq (by omega) (by omega)
  rw [hmul]

private theorem int_div_bounds (a : Int) (d : Int) (hd : 0 < d) :
    d * (a / d) ≤ a ∧ a < d * (a / d + 1) := by
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.emod_nonneg a (by omega : d ≠ 0)
  have h3 := Int.emod_lt_of_pos a hd
  rw [Int.mul_add, Int.mul_one]
  omega

theorem fqmul16_mod_and_bound (a zm : BitVec 16)
    (hzm_lo : (-1664 : Int) ≤ zm.toInt) (hzm_hi : zm.toInt ≤ 1664) :
    let zq : BitVec 16 := zm * BitVec.ofNat 16 62209
    let r := fqmul16 a zm zq
    (r.toInt * 65536) % 3329 = (a.toInt * zm.toInt) % 3329 ∧
    (-2500 : Int) ≤ r.toInt ∧ r.toInt ≤ 2500 ∧
    (a.toInt.natAbs * 1664 / 65536 + 1665 ≥ r.toInt.natAbs) := by
  dsimp only [fqmul16]
  let m : BitVec 16 := a * (zm * BitVec.ofNat 16 62209)
  change ((mulhw16 a zm - mulhw16 m (BitVec.ofNat 16 3329)).toInt * 65536) % 3329 = _ ∧ _
  have hhi := mulhw16_toInt a zm
  have hthi := mulhw16_toInt m (BitVec.ofNat 16 3329)
  have hq3329 : (BitVec.ofNat 16 3329).toInt = 3329 := by decide
  have hqinv : (BitVec.ofNat 16 62209).toInt = -3327 := by decide
  rw [hq3329] at hthi
  have ha := a.toInt_lt; have ha0 := a.le_toInt
  have hm := m.toInt_lt; have hm0 := m.le_toInt
  have hprod := int_mul_bound a.toInt zm.toInt 32768 1664 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hmul_hi_b : (-832 : Int) ≤ (a.toInt * zm.toInt) / 65536 ∧ (a.toInt * zm.toInt) / 65536 ≤ 832 := by
    have h1 := int_div_bounds (a.toInt * zm.toInt) 65536 (by decide)
    generalize (a.toInt * zm.toInt) / 65536 = q1 at h1 ⊢
    clear hhi hthi ha ha0 hm hm0; omega
  have ht_b : (-1665 : Int) ≤ (m.toInt * 3329) / 65536 ∧ (m.toInt * 3329) / 65536 ≤ 1664 := by
    have h1 := int_div_bounds (m.toInt * 3329) 65536 (by decide)
    generalize (m.toInt * 3329) / 65536 = q2 at h1 ⊢
    clear hhi hthi hprod hmul_hi_b ha ha0; omega
  have hsub : (mulhw16 a zm - mulhw16 m (BitVec.ofNat 16 3329)).toInt =
      (a.toInt * zm.toInt) / 65536 - (m.toInt * 3329) / 65536 := by
    rw [BitVec.toInt_sub, hhi, hthi]
    exact int_bmod16_eq (Int.le_trans (by decide) (Int.sub_le_sub hmul_hi_b.1 ht_b.2))
                        (Int.lt_of_le_of_lt (Int.sub_le_sub hmul_hi_b.2 ht_b.1) (by decide))
  have hm_mod : (m.toInt - a.toInt * zm.toInt * (-3327)) % 65536 = 0 := by
    have h1 : m.toInt = (a.toInt * (zm.toInt * (-3327)).bmod 65536).bmod 65536 := by
      dsimp only [m]; rw [BitVec.toInt_mul, BitVec.toInt_mul, hqinv]
    rw [h1]
    have h2 : ((zm.toInt * (-3327)).bmod 65536 - zm.toInt * (-3327)) % 65536 = 0 :=
      int_bmod_sub_dvd (zm.toInt * (-3327)) 65536
    have h3 : ((a.toInt * (zm.toInt * (-3327)).bmod 65536).bmod 65536 - a.toInt * (zm.toInt * (-3327)).bmod 65536) % 65536 = 0 :=
      int_bmod_sub_dvd (a.toInt * (zm.toInt * (-3327)).bmod 65536) 65536
    have h4 : (a.toInt * (zm.toInt * (-3327)).bmod 65536 - a.toInt * (zm.toInt * (-3327))) % 65536 = 0 := by
      rw [← Int.mul_sub]; exact int_mul_mod_zero_r h2
    rw [Int.mul_assoc]
    have h5 : ∀ x y z : Int, (x - y) % 65536 = 0 → (y - z) % 65536 = 0 → (x - z) % 65536 = 0 := by
      intro x y z hxy hyz; omega
    exact h5 _ _ _ h3 h4
  have hdiv65536 : (a.toInt * zm.toInt - m.toInt * 3329) % 65536 = 0 :=
    int_mont_div_identity (a.toInt * zm.toInt) m.toInt 3329 (-3327) 65536 169 hm_mod (by decide)
  have hexact : ((a.toInt * zm.toInt) / 65536 - (m.toInt * 3329) / 65536) * 65536 =
      a.toInt * zm.toInt - m.toInt * 3329 := by
    have : ∀ p q : Int, (p - q) % 65536 = 0 → (p / 65536 - q / 65536) * 65536 = p - q := by
      intro p q hpq; omega
    exact this _ _ hdiv65536
  rw [hsub]
  refine ⟨?_, Int.le_trans (by decide) (Int.sub_le_sub hmul_hi_b.1 ht_b.2),
          Int.le_trans (Int.sub_le_sub hmul_hi_b.2 ht_b.1) (by decide), ?_⟩
  · rw [hexact]
    have : ∀ p mv : Int, (p - mv * 3329) % 3329 = p % 3329 := by intro p mv; omega
    exact this _ _
  · have habs : (a.toInt * zm.toInt).natAbs ≤ a.toInt.natAbs * 1664 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (by clear hhi hthi hsub hm_mod hdiv65536 hexact hprod hmul_hi_b ht_b; omega)
    have h1 : (a.toInt * zm.toInt) / 65536 ≤ (a.toInt.natAbs * 1664 / 65536 : Nat) ∧
        -((a.toInt.natAbs * 1664 / 65536 + 1 : Nat) : Int) ≤ (a.toInt * zm.toInt) / 65536 := by
      have hd := int_div_bounds (a.toInt * zm.toInt) 65536 (by decide)
      have hna : -((a.toInt.natAbs * 1664 : Nat) : Int) ≤ a.toInt * zm.toInt ∧
                 a.toInt * zm.toInt ≤ ((a.toInt.natAbs * 1664 : Nat) : Int) := by
        clear hhi hthi hsub hm_mod hdiv65536 hexact hprod hmul_hi_b ht_b hd; omega
      generalize (a.toInt * zm.toInt) / 65536 = q1 at hd ⊢
      clear hhi hthi hsub hm_mod hdiv65536 hexact hprod hmul_hi_b ht_b habs ha ha0 hm hm0
      omega
    generalize (a.toInt * zm.toInt) / 65536 = q1 at h1 ⊢
    generalize (m.toInt * 3329) / 65536 = q2 at ht_b ⊢
    clear hhi hthi hsub hm_mod hdiv65536 hexact hprod hmul_hi_b habs ha ha0 hm hm0
    omega

private theorem sshiftRight_sign_mask {w : Nat} (hw : 0 < w) (r : BitVec w) :
    r.sshiftRight (w - 1) = if r.toInt < 0 then BitVec.allOnes w else BitVec.zero w := by
  have hlt : r.toInt < 0 ↔ 2 ^ (w - 1) ≤ r.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
      cases w with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    split <;> omega
  have hmsb : r.msb = decide (r.toInt < 0) := by
    rw [BitVec.msb_eq_decide]
    by_cases h : r.toInt < 0
    · simp [h, hlt.mp h]
    · simp [h, show ¬(2 ^ (w - 1) ≤ r.toNat) from mt hlt.mpr h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.add_zero, show w - 1 < w by omega, ↓reduceIte]
    have hbit : r.getLsbD (w - 1) = r.msb := by rw [BitVec.msb_eq_getLsbD_last]
    rw [hbit, hmsb]
    by_cases hneg : r.toInt < 0 <;> simp [hneg, hi, show w ≠ 0 by omega]
  · have hnl : ¬(w - 1 + i < w) := by omega
    simp only [hnl, ↓reduceIte, hmsb]
    by_cases hneg : r.toInt < 0 <;> simp [hneg, hi]

theorem barrett16_canon16_sound (x : BitVec 16)
    (hx_lo : (-26000 : Int) ≤ x.toInt) (hx_hi : x.toInt ≤ 26000) :
    (barrett16 x).toInt % 3329 = x.toInt % 3329 ∧
    (-1664 : Int) ≤ (barrett16 x).toInt ∧ (barrett16 x).toInt ≤ 1664 ∧
    (canon16 x).toNat = (x.toInt % 3329).toNat ∧ (canon16 x).toNat < 3329 := by
  have hv : (BitVec.ofNat 16 20159).toInt = 20159 := by decide
  have h512 : (BitVec.ofNat 16 512).toInt = 512 := by decide
  have hq : (BitVec.ofNat 16 3329).toInt = 3329 := by decide
  have hmh := mulhw16_toInt x (BitVec.ofNat 16 20159)
  rw [hv] at hmh
  have hq1 := int_div_bounds (x.toInt * 20159) 65536 (by decide)
  have hq2 := int_div_bounds ((x.toInt * 20159) / 65536 + 512) 1024 (by decide)
  have hq1_b : (-9000 : Int) ≤ (x.toInt * 20159) / 65536 ∧ (x.toInt * 20159) / 65536 ≤ 9000 := by
    generalize (x.toInt * 20159) / 65536 = q1 at hq1 ⊢; clear hq2 hmh; omega
  have hadd : (mulhw16 x (BitVec.ofNat 16 20159) + BitVec.ofNat 16 512).toInt =
      (x.toInt * 20159) / 65536 + 512 := by
    rw [BitVec.toInt_add, hmh, h512]
    exact int_bmod16_eq (by clear hq1 hq2 hmh; omega) (by clear hq1 hq2 hmh; omega)
  let t := sraw16 (mulhw16 x (BitVec.ofNat 16 20159) + BitVec.ofNat 16 512) 10
  have ht_int : t.toInt = ((x.toInt * 20159) / 65536 + 512) / 1024 := by
    dsimp only [t, sraw16]
    rw [show min (10 : UInt8).toNat 15 = 10 from rfl, BitVec.toInt_sshiftRight, hadd,
        Int.shiftRight_eq_div_pow]
    rfl
  have hbar_bounds : (-10 : Int) ≤ t.toInt ∧ t.toInt ≤ 10 ∧
      (-1664 : Int) ≤ x.toInt - t.toInt * 3329 ∧ x.toInt - t.toInt * 3329 ≤ 1664 := by
    generalize (x.toInt * 20159) / 65536 = q1 at hq1 hq2 ht_int
    generalize (q1 + 512) / 1024 = q2 at hq2 ht_int
    clear hmh hq1_b hadd
    omega
  clear hq1 hq2 hq1_b hadd ht_int hmh
  have htq : (t * BitVec.ofNat 16 3329).toInt = t.toInt * 3329 := by
    rw [BitVec.toInt_mul, hq]
    exact int_bmod16_eq (by omega) (by omega)
  have hbar : (barrett16 x).toInt = x.toInt - t.toInt * 3329 := by
    unfold barrett16; change (x - t * BitVec.ofNat 16 3329).toInt = _
    rw [BitVec.toInt_sub, htq]
    exact int_bmod16_eq (by omega) (by omega)
  have hbar_mod : (barrett16 x).toInt % 3329 = x.toInt % 3329 := by rw [hbar]; clear hbar_bounds htq; omega
  have hbar_lo : (-1664 : Int) ≤ (barrett16 x).toInt := by omega
  have hbar_hi : (barrett16 x).toInt ≤ 1664 := by omega
  have hmask : sraw16 (barrett16 x) 15 = if (barrett16 x).toInt < 0 then BitVec.allOnes 16 else 0#16 :=
    sshiftRight_sign_mask (by decide) (barrett16 x)
  have hcan : (canon16 x).toInt = if (barrett16 x).toInt < 0 then (barrett16 x).toInt + 3329 else (barrett16 x).toInt := by
    unfold canon16; dsimp only; rw [hmask]
    split
    · rw [BitVec.allOnes_and, BitVec.toInt_add, hq]
      exact int_bmod16_eq (by clear hbar_bounds htq hbar hmask; omega) (by clear hbar_bounds htq hbar hmask; omega)
    · rw [BitVec.zero_and, BitVec.add_zero]
  clear hbar_bounds htq hbar hmask
  have hcan_nonneg : 0 ≤ (canon16 x).toInt := by rw [hcan]; split <;> omega
  have hcan_lt : (canon16 x).toInt < 3329 := by rw [hcan]; split <;> omega
  have hcan_nat : ((canon16 x).toNat : Int) = (canon16 x).toInt := by
    have := BitVec.toInt_eq_toNat_cond (canon16 x); split at this <;> omega
  refine ⟨hbar_mod, hbar_lo, hbar_hi, ?_, by omega⟩
  have hcan_mod : (canon16 x).toInt % 3329 = x.toInt % 3329 := by rw [hcan]; split <;> omega
  have hcan_eq : (canon16 x).toInt = x.toInt % 3329 := by
    rw [← hcan_mod, Int.emod_eq_of_lt hcan_nonneg hcan_lt]
  omega

theorem montMul32_mod_and_bound (a z : BitVec 32)
    (ha_lo : (-75423753 : Int) ≤ a.toInt) (ha_hi : a.toInt ≤ 75423753)
    (hz_lo : (0 : Int) ≤ z.toInt) (hz_hi : z.toInt < 8380417) :
    let r := montMul32 a z
    (r.toInt * 4294967296) % 8380417 = (a.toInt * z.toInt) % 8380417 ∧
    (-4340000 : Int) ≤ r.toInt ∧ r.toInt ≤ 4340000 := by
  dsimp only [montMul32]
  let p : BitVec 64 := BitVec.signExtend 64 a * BitVec.signExtend 64 z
  let m : BitVec 32 := BitVec.extractLsb' 0 32 p * BitVec.ofNat 32 58728449
  let mq : BitVec 64 := BitVec.signExtend 64 m * BitVec.signExtend 64 (BitVec.ofNat 32 8380417)
  change ((BitVec.extractLsb' 32 32 (p - mq)).toInt * 4294967296) % 8380417 = _ ∧ _
  have hse_a : (BitVec.signExtend 64 a).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hse_z : (BitVec.signExtend 64 z).toInt = z.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hprod := int_mul_bound a.toInt z.toInt 75423753 8380417 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hp_int : p.toInt = a.toInt * z.toInt := by
    dsimp only [p]; rw [BitVec.toInt_mul, hse_a, hse_z]
    exact int_bmod64_eq (Int.le_trans (by decide) hprod.1) (Int.lt_of_le_of_lt hprod.2 (by decide))
  have hm_lo : (-2147483648 : Int) ≤ m.toInt := by simpa using m.le_toInt
  have hm_hi : m.toInt < 2147483648 := by simpa using m.toInt_lt
  have hq : (BitVec.signExtend 64 (BitVec.ofNat 32 8380417)).toInt = 8380417 := by decide
  have hqinv : (BitVec.ofNat 32 58728449).toInt = 58728449 := by decide
  have hmq_int : mq.toInt = m.toInt * 8380417 := by
    dsimp only [mq]
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega), hq]
    exact int_bmod64_eq (by clear hp_int hprod; omega) (by clear hp_int hprod; omega)
  have hdiff_int : (p - mq).toInt = a.toInt * z.toInt - m.toInt * 8380417 := by
    rw [BitVec.toInt_sub, hp_int, hmq_int]
    exact int_bmod64_eq (by clear hp_int hmq_int; omega) (by clear hp_int hmq_int; omega)
  have hlo_mod := extractLo32_toInt_mod p
  have hm_mod : (m.toInt - p.toInt * 58728449) % 4294967296 = 0 := by
    have h1 : m.toInt = ((BitVec.extractLsb' 0 32 p).toInt * 58728449).bmod 4294967296 := by
      dsimp only [m]; rw [BitVec.toInt_mul, hqinv]
    rw [h1]
    have h2 : (((BitVec.extractLsb' 0 32 p).toInt * 58728449).bmod 4294967296 - (BitVec.extractLsb' 0 32 p).toInt * 58728449) % 4294967296 = 0 :=
      int_bmod_sub_dvd ((BitVec.extractLsb' 0 32 p).toInt * 58728449) 4294967296
    have h3 : (((BitVec.extractLsb' 0 32 p).toInt - p.toInt) * 58728449) % 4294967296 = 0 :=
      int_mul_mod_zero_l hlo_mod
    have h4 : ((BitVec.extractLsb' 0 32 p).toInt * 58728449 - p.toInt * 58728449) % 4294967296 = 0 := by
      rw [← Int.sub_mul]; exact h3
    have h5 : ∀ x y z : Int, (x - y) % 4294967296 = 0 → (y - z) % 4294967296 = 0 → (x - z) % 4294967296 = 0 := by
      intro x y z hxy hyz; omega
    exact h5 _ _ _ h2 h4
  have hdiv : (a.toInt * z.toInt - m.toInt * 8380417) % 4294967296 = 0 := by
    rw [← hp_int]
    exact int_mont_div_identity p.toInt m.toInt 8380417 58728449 4294967296 (-114592) hm_mod (by decide)
  rw [extractHi32_toInt, hdiff_int]
  have hclean : ∀ pv mv : Int,
      -75423753 * 8380417 ≤ pv → pv ≤ 75423753 * 8380417 →
      -2147483648 ≤ mv → mv < 2147483648 →
      (pv - mv * 8380417) % 4294967296 = 0 →
      (((pv - mv * 8380417) / 4294967296) * 4294967296) % 8380417 = pv % 8380417 ∧
      (-4340000 : Int) ≤ (pv - mv * 8380417) / 4294967296 ∧
      (pv - mv * 8380417) / 4294967296 ≤ 4340000 := by
    intro pv mv hp1 hp2 hm1 hm2 hdv
    have heq : (pv - mv * 8380417) / 4294967296 * 4294967296 = pv - mv * 8380417 := by
      have h1 := Int.mul_ediv_add_emod (pv - mv * 8380417) 4294967296
      rw [hdv, Int.add_zero, Int.mul_comm] at h1; exact h1
    have hbd := int_div_bounds (pv - mv * 8380417) 4294967296 (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [heq]; clear hp1 hp2 hm1 hm2 hdv heq hbd; omega
    · generalize (pv - mv * 8380417) / 4294967296 = qv at hbd ⊢; clear hdv heq; omega
    · generalize (pv - mv * 8380417) / 4294967296 = qv at hbd ⊢; clear hdv heq; omega
  exact hclean (a.toInt * z.toInt) m.toInt hprod.1 hprod.2 hm_lo hm_hi hdiv

theorem barrett32_canon32_sound (x : BitVec 32)
    (hx_lo : (-50282502 : Int) ≤ x.toInt) (hx_hi : x.toInt ≤ 50282502) :
    (barrett32 x).toInt % 8380417 = x.toInt % 8380417 ∧
    (-4244000 : Int) ≤ (barrett32 x).toInt ∧ (barrett32 x).toInt ≤ 4244000 ∧
    (canon32 x).toNat = (x.toInt % 8380417).toNat ∧ (canon32 x).toNat < 8380417 := by
  have h4m : (BitVec.ofNat 32 4194304).toInt = 4194304 := by decide
  have hq  : (BitVec.ofNat 32 8380417).toInt = 8380417 := by decide
  have hadd : (x + BitVec.ofNat 32 4194304).toInt = x.toInt + 4194304 := by
    rw [BitVec.toInt_add, h4m]; exact int_bmod32_eq (by omega) (by omega)
  let t := srad32 (x + BitVec.ofNat 32 4194304) 23
  have ht_int : t.toInt = (x.toInt + 4194304) / 8388608 := by
    dsimp only [t, srad32]
    rw [show min (23 : UInt8).toNat 31 = 23 from rfl, BitVec.toInt_sshiftRight, hadd,
        Int.shiftRight_eq_div_pow]
    rfl
  have hqb := int_div_bounds (x.toInt + 4194304) 8388608 (by decide)
  have hbar_bounds : (-10 : Int) ≤ t.toInt ∧ t.toInt ≤ 10 ∧
      (-4244000 : Int) ≤ x.toInt - t.toInt * 8380417 ∧ x.toInt - t.toInt * 8380417 ≤ 4244000 := by
    generalize (x.toInt + 4194304) / 8388608 = q1 at hqb ht_int
    clear hadd
    omega
  clear hqb hadd ht_int
  have htq : (t * BitVec.ofNat 32 8380417).toInt = t.toInt * 8380417 := by
    rw [BitVec.toInt_mul, hq]
    exact int_bmod32_eq (by omega) (by omega)
  have hbar : (barrett32 x).toInt = x.toInt - t.toInt * 8380417 := by
    unfold barrett32; change (x - t * BitVec.ofNat 32 8380417).toInt = _
    rw [BitVec.toInt_sub, htq]
    exact int_bmod32_eq (by omega) (by omega)
  have hbar_mod : (barrett32 x).toInt % 8380417 = x.toInt % 8380417 := by
    rw [hbar]; clear hbar_bounds htq; omega
  have hbar_lo : (-4244000 : Int) ≤ (barrett32 x).toInt := by omega
  have hbar_hi : (barrett32 x).toInt ≤ 4244000 := by omega
  have hmask : srad32 (barrett32 x) 31 = if (barrett32 x).toInt < 0 then BitVec.allOnes 32 else 0#32 :=
    sshiftRight_sign_mask (by decide) (barrett32 x)
  have hcan : (canon32 x).toInt = if (barrett32 x).toInt < 0 then (barrett32 x).toInt + 8380417 else (barrett32 x).toInt := by
    unfold canon32; dsimp only; rw [hmask]
    split
    · rw [BitVec.allOnes_and, BitVec.toInt_add, hq]
      exact int_bmod32_eq (by clear hbar_bounds htq hbar hmask; omega) (by clear hbar_bounds htq hbar hmask; omega)
    · rw [BitVec.zero_and, BitVec.add_zero]
  clear hbar_bounds htq hbar hmask
  have hcan_nonneg : 0 ≤ (canon32 x).toInt := by rw [hcan]; split <;> omega
  have hcan_lt : (canon32 x).toInt < 8380417 := by rw [hcan]; split <;> omega
  have hcan_nat : ((canon32 x).toNat : Int) = (canon32 x).toInt := by
    have := BitVec.toInt_eq_toNat_cond (canon32 x); split at this <;> omega
  refine ⟨hbar_mod, hbar_lo, hbar_hi, ?_, by omega⟩
  have hcan_mod : (canon32 x).toInt % 8380417 = x.toInt % 8380417 := by rw [hcan]; split <;> omega
  have hcan_eq : (canon32 x).toInt = x.toInt % 8380417 := by
    rw [← hcan_mod, Int.emod_eq_of_lt hcan_nonneg hcan_lt]
  omega

/-- Read 16 little-endian bytes from memory `m` at `addr` into low 128 bits (upper 128 zeroed). -/
def readYmm128 (m : Mem) (addr : BitVec 64) : Ymm :=
  ofBytes fun j => if j < 16 then readU8Bv m (addr + BitVec.ofNat 64 j) else 0#8

/-- Read 8 little-endian bytes from memory `m` at `addr` into low 64 bits (upper 192 zeroed). -/
def readYmm64 (m : Mem) (addr : BitVec 64) : Ymm :=
  BitVec.zeroExtend 256 (readU64 m addr)

/-- Read 4 little-endian bytes from memory `m` at `addr` into low 32 bits (upper 224 zeroed). -/
def readYmm32 (m : Mem) (addr : BitVec 64) : Ymm :=
  BitVec.zeroExtend 256 (readU32 m addr)

/-- `VMOVD xmm, r32`: zero-extend low 32 bits of 64-bit GPR into 256-bit YMM. -/
def vmovdGprVal (v : BitVec 64) : Ymm :=
  BitVec.zeroExtend 256 (BitVec.extractLsb' 0 32 v)

/-- `VPBROADCASTW ymm, w16`: replicate 16-bit word across all 16 lanes. -/
def vpbroadcastwVal (w : BitVec 16) : Ymm := ofWords fun _ => w

/-- `VPBROADCASTD ymm, d32`: replicate 32-bit dword across all 8 lanes. -/
def vpbroadcastdVal (d : BitVec 32) : Ymm := ofDwords fun _ => d

def vpaddwVal (a b : Ymm) : Ymm := ofWords fun i => getWord a i + getWord b i
def vpsubwVal (a b : Ymm) : Ymm := ofWords fun i => getWord a i - getWord b i
def vpmullwVal (a b : Ymm) : Ymm := ofWords fun i => getWord a i * getWord b i
def vpmulhwVal (a b : Ymm) : Ymm := ofWords fun i => mulhw16 (getWord a i) (getWord b i)
def vpsrawVal (a : Ymm) (imm : UInt8) : Ymm := ofWords fun i => sraw16 (getWord a i) imm

def vpadddVal' (a b : Ymm) : Ymm := ofDwords fun i => getDword a i + getDword b i
def vpsubdVal (a b : Ymm) : Ymm := ofDwords fun i => getDword a i - getDword b i
def vpsubqVal (a b : Ymm) : Ymm := ofQwords fun q => getQword a q - getQword b q
def vpmulldVal (a b : Ymm) : Ymm := ofDwords fun i => getDword a i * getDword b i
def vpmuldqVal (a b : Ymm) : Ymm :=
  ofQwords fun q =>
    BitVec.signExtend 64 (getDword a (2 * q)) * BitVec.signExtend 64 (getDword b (2 * q))
def vpsradVal (a : Ymm) (imm : UInt8) : Ymm := ofDwords fun i => srad32 (getDword a i) imm
def vpsrlqVal (a : Ymm) (imm : UInt8) : Ymm := ofQwords fun q => srlq64 (getQword a q) imm

def vpblenddVal (a b : Ymm) (imm : UInt8) : Ymm :=
  ofDwords fun i => if imm.toBitVec.getLsbD i then getDword b i else getDword a i

def vpandVal (a b : Ymm) : Ymm := a &&& b

/-- `VPERM2I128 ymm, a, b, imm8`: select two 128-bit lanes from `(a_lo, a_hi, b_lo, b_hi)`. -/
def vperm2i128Val (a b : Ymm) (imm : UInt8) : Ymm :=
  let sel (ctrl : Nat) (j : Nat) : BitVec 32 :=
    if ctrl ≥ 8 then 0#32
    else match ctrl % 4 with
    | 0 => getDword a j
    | 1 => getDword a (4 + j)
    | 2 => getDword b j
    | _ => getDword b (4 + j)
  let c0 := imm.toNat % 16
  let c1 := (imm.toNat / 16) % 16
  ofDwords fun i => if i < 4 then sel c0 i else sel c1 (i - 4)

/-- `VPERMQ ymm, src, imm8`: permute four 64-bit qwords by 2-bit selectors. -/
def vpermqVal (v : Ymm) (imm : UInt8) : Ymm :=
  ofQwords fun q => getQword v ((imm.toNat / (4 ^ q)) % 4)

/-- `VPSHUFD ymm/xmm, src, imm8`: per-128-bit-lane 32-bit dword shuffle (zeros upper 128 if `!is256`). -/
def vpshufdVal (is256 : Bool) (v : Ymm) (imm : UInt8) : Ymm :=
  ofDwords fun i =>
    if !is256 && i ≥ 4 then 0#32
    else
      let base := if i < 4 then 0 else 4
      let k := i % 4
      getDword v (base + (imm.toNat / (4 ^ k)) % 4)

/-- `VPUNPCKLWD ymm/xmm, a, b`: interleave low 4 words of each 128-bit lane. -/
def vpunpcklwdVal (is256 : Bool) (a b : Ymm) : Ymm :=
  ofWords fun i =>
    if !is256 && i ≥ 8 then 0#16
    else
      let base := if i < 8 then 0 else 8
      let k := i % 8
      if k % 2 == 0 then getWord a (base + k / 2) else getWord b (base + k / 2)

/-- `VPUNPCKLDQ ymm/xmm, a, b`: interleave low 2 dwords of each 128-bit lane. -/
def vpunpckldqVal (is256 : Bool) (a b : Ymm) : Ymm :=
  ofDwords fun i =>
    if !is256 && i ≥ 4 then 0#32
    else
      let base := if i < 4 then 0 else 4
      let k := i % 4
      if k % 2 == 0 then getDword a (base + k / 2) else getDword b (base + k / 2)

/-- `VPUNPCKHDQ ymm, a, b`: interleave high 2 dwords of each 128-bit lane. -/
def vpunpckhdqVal (a b : Ymm) : Ymm :=
  ofDwords fun i =>
    let base := if i < 4 then 2 else 6
    let k := i % 4
    if k % 2 == 0 then getDword a (base + k / 2) else getDword b (base + k / 2)

/-- `VPUNPCKLQDQ ymm, a, b`: interleave low 64-bit qwords of each 128-bit lane. -/
def vpunpcklqdqVal (a b : Ymm) : Ymm :=
  ofQwords fun q =>
    match q with
    | 0 => getQword a 0
    | 1 => getQword b 0
    | 2 => getQword a 2
    | _ => getQword b 2

/-- `VPUNPCKHQDQ ymm, a, b`: interleave high 64-bit qwords of each 128-bit lane. -/
def vpunpckhqdqVal (a b : Ymm) : Ymm :=
  ofQwords fun q =>
    match q with
    | 0 => getQword a 1
    | 1 => getQword b 1
    | 2 => getQword a 3
    | _ => getQword b 3

/-- Exact 8-lane AVX2 `montMul32` vector operation (`vpsrlq`/`vpmuldq`/`vpmulld`/`vpmuldq`/`vpsubq`/`vpblendd`). -/
def vecMontMul32 (b z : Ymm) : Ymm :=
  let vq    := vpbroadcastdVal (BitVec.ofNat 32 8380417)
  let vqinv := vpbroadcastdVal (BitVec.ofNat 32 58728449)
  let bOdd  := vpsrlqVal b 32
  let zOdd  := vpsrlqVal z 32
  let pEv   := vpmuldqVal b z
  let pOd   := vpmuldqVal bOdd zOdd
  let mEv   := vpmulldVal pEv vqinv
  let mOd   := vpmulldVal pOd vqinv
  let mqEv  := vpmuldqVal mEv vq
  let mqOd  := vpmuldqVal mOd vq
  let dEv   := vpsubqVal pEv mqEv
  let dOd   := vpsubqVal pOd mqOd
  let rEv   := vpsrlqVal dEv 32
  vpblenddVal rEv dOd 0xaa

/-- **Theorem (`getDword_vecMontMul32`)**:
Pure-kernel lane-exact bridge: for EVERY lane `i < 8`, `getDword (vecMontMul32 b z) i`
equals `montMul32 (getDword b i) (getDword z i)`! -/
theorem getDword_vecMontMul32 (b z : Ymm) (i : Nat) (hi : i < 8) :
    getDword (vecMontMul32 b z) i = montMul32 (getDword b i) (getDword z i) := by
  have hdd : ∀ (v : Ymm) (q : Nat), q < 4 →
      getDword (vpsrlqVal v 32) (2 * q) = getDword v (2 * q + 1) := by
    intro v q hq
    rw [getDword_getQword _ (2 * q), getDword_getQword v (2 * q + 1)]
    have hq1 : (2 * q) / 2 = q := by omega
    have hq2 : (2 * q + 1) / 2 = q := by omega
    have hm1 : (2 * q) % 2 = 0 := by omega
    have hm2 : (2 * q + 1) % 2 = 1 := by omega
    rw [hq1, hq2, hm1, hm2, vpsrlqVal, getQword_ofQwords _ q hq]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [srlq64, BitVec.getLsbD_ushiftRight, hk, show 32 + k < 64 by omega]
  have hq0 : ∀ (f : Nat → BitVec 64) (q : Nat), q < 4 →
      getDword (ofQwords f) (2 * q) = BitVec.extractLsb' 0 32 (f q) := by
    intro f q hq
    rw [getDword_getQword _ (2 * q),
        show (2 * q) / 2 = q by omega, show (2 * q) % 2 = 0 by omega, getQword_ofQwords _ q hq]
  have hq1 : ∀ (f : Nat → BitVec 64) (q : Nat), q < 4 →
      getDword (ofQwords f) (2 * q + 1) = BitVec.extractLsb' 32 32 (f q) := by
    intro f q hq
    rw [getDword_getQword _ (2 * q + 1),
        show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega, getQword_ofQwords _ q hq]
  unfold vecMontMul32 vpblenddVal
  rw [X86_64RegAllocSuperoptSem.getDword_ofDwords _ i hi]
  by_cases hev : i % 2 = 0
  · have hbit : ((0xaa : UInt8).toBitVec.getLsbD i) = false := by
      have : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hi2 : i = 2 * (i / 2) := by omega
    have hqlt : i / 2 < 4 := by omega
    conv => lhs; rw [hi2]
    rw [hdd _ (i / 2) hqlt]
    unfold vpsubqVal vpmuldqVal vpmulldVal vpbroadcastdVal
    rw [hq1 _ (i / 2) hqlt, getQword_ofQwords _ (i / 2) hqlt, getQword_ofQwords _ (i / 2) hqlt,
        X86_64RegAllocSuperoptSem.getDword_ofDwords _ (2 * (i / 2)) (by omega),
        X86_64RegAllocSuperoptSem.getDword_ofDwords _ (2 * (i / 2)) (by omega),
        X86_64RegAllocSuperoptSem.getDword_ofDwords _ (2 * (i / 2)) (by omega),
        hq0 _ (i / 2) hqlt, ← hi2]
    rfl
  · have hbit : ((0xaa : UInt8).toBitVec.getLsbD i) = true := by
      have : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [hbit]; simp only [↓reduceIte]
    have hi2 : i = 2 * (i / 2) + 1 := by omega
    have hqlt : i / 2 < 4 := by omega
    conv => lhs; rw [hi2]
    unfold vpsubqVal vpmuldqVal vpmulldVal vpbroadcastdVal
    rw [hq1 _ (i / 2) hqlt, getQword_ofQwords _ (i / 2) hqlt, getQword_ofQwords _ (i / 2) hqlt,
        X86_64RegAllocSuperoptSem.getDword_ofDwords _ (2 * (i / 2)) (by omega),
        X86_64RegAllocSuperoptSem.getDword_ofDwords _ (2 * (i / 2)) (by omega),
        X86_64RegAllocSuperoptSem.getDword_ofDwords _ (2 * (i / 2)) (by omega),
        hq0 _ (i / 2) hqlt, hdd b (i / 2) hqlt, hdd z (i / 2) hqlt, ← hi2]
    rfl

/-- Unified x86-64 memory operand `[base + idx*scale + disp]` (strictly forbids RIP-relative!). -/
structure MemAddr where
  base : Gpr
  idx  : Option (Gpr × UInt8)
  disp : BitVec 32
  deriving DecidableEq, Repr

/-- Exact x86-64 + AVX2 VEX instruction set covering both `noble_mlkem1024_ntt` and
`noble_mldsa87_ntt` (100% pure PIC, zero `.rodata`, zero stack frame, zero callee-saved clobbers). -/
inductive NttAvx2Inst where
  -- Control flow
  | cmpRI8        (dst : Gpr) (imm : BitVec 8)
  | cmpRI32       (dst : Gpr) (imm : BitVec 32)
  | cmpRR64       (r1 r2 : Gpr)
  | jccRel8       (cc : CondCode) (rel : BitVec 8)
  | jccRel32      (cc : CondCode) (rel : BitVec 32)
  | ret
  -- Scalar GPR ALU / Moves
  | movRR64       (dst src : Gpr)
  | movRR32Z      (dst src : Gpr)
  | movImm32Z     (dst : Gpr) (imm : BitVec 32)
  | movImm32Sext  (dst : Gpr) (imm : BitVec 32)
  | xor32RR       (dst src : Gpr)
  | addRR64       (dst src : Gpr)
  | addRI8        (dst : Gpr) (imm : BitVec 8)
  | subRR64       (dst src : Gpr)
  | subRI8        (dst : Gpr) (imm : BitVec 8)
  | andRI8        (dst : Gpr) (imm : BitVec 8)
  | andRI32       (dst : Gpr) (imm : BitVec 32)
  | orRR64        (dst src : Gpr)
  | shlRI8        (dst : Gpr) (imm : BitVec 8)
  | shrRI8        (dst : Gpr) (imm : BitVec 8)
  | imulRR64      (dst src : Gpr)
  | imulRRI8      (dst src : Gpr) (imm : BitVec 8)
  | imulRRI32     (dst src : Gpr) (imm : BitVec 32)
  | lea64         (dst : Gpr) (addr : MemAddr)
  | cmovae64      (dst src : Gpr)
  -- Scalar Memory
  | loadU16Z      (dst : Gpr) (addr : MemAddr)
  | storeU16      (addr : MemAddr) (src : Gpr)
  | loadU32Z      (dst : Gpr) (addr : MemAddr)
  | storeU32      (addr : MemAddr) (src : Gpr)
  -- AVX2 VEX SIMD Loads / Stores / Broadcasts
  | vmovdquLoad   (is256 : Bool) (dst : YmmReg) (addr : MemAddr)
  | vmovdquStore  (addr : MemAddr) (src : YmmReg)
  | vmovdFromGpr  (dst : YmmReg) (src : Gpr)
  | vmovdLoad     (dst : YmmReg) (addr : MemAddr)
  | vmovqLoad     (dst : YmmReg) (addr : MemAddr)
  | vpbroadcastwR (dst src : YmmReg)
  | vpbroadcastwM (dst : YmmReg) (addr : MemAddr)
  | vpbroadcastdR (dst src : YmmReg)
  | vpbroadcastdM (dst : YmmReg) (addr : MemAddr)
  -- AVX2 16-bit integer (ML-KEM-1024)
  | vpaddw        (dst src1 src2 : YmmReg)
  | vpsubw        (dst src1 src2 : YmmReg)
  | vpmullw       (dst src1 src2 : YmmReg)
  | vpmulhw       (dst src1 src2 : YmmReg)
  | vpsrawI       (dst src : YmmReg) (imm : UInt8)
  -- AVX2 32-bit / 64-bit integer (ML-DSA-87)
  | vpaddd        (dst src1 src2 : YmmReg)
  | vpsubd        (dst src1 src2 : YmmReg)
  | vpsubq        (dst src1 src2 : YmmReg)
  | vpmulld       (dst src1 src2 : YmmReg)
  | vpmuldq       (dst src1 src2 : YmmReg)
  | vpsradI       (dst src : YmmReg) (imm : UInt8)
  | vpsrlqI       (dst src : YmmReg) (imm : UInt8)
  | vpblendd      (dst src1 src2 : YmmReg) (imm : UInt8)
  -- AVX2 Bitwise & Permutes (shared)
  | vpand         (dst src1 src2 : YmmReg)
  | vperm2i128    (dst src1 src2 : YmmReg) (imm : UInt8)
  | vpermq        (dst src : YmmReg) (imm : UInt8)
  | vpshufd       (is256 : Bool) (dst src : YmmReg) (imm : UInt8)
  | vpunpcklwd    (is256 : Bool) (dst src1 src2 : YmmReg)
  | vpunpckldq    (is256 : Bool) (dst src1 src2 : YmmReg)
  | vpunpckhdq    (dst src1 src2 : YmmReg)
  | vpunpcklqdq   (dst src1 src2 : YmmReg)
  | vpunpckhqdq   (dst src1 src2 : YmmReg)
  | vzeroupper
  deriving DecidableEq, Repr

/-- Decode 4 little-endian bytes to `BitVec 32`. -/
def le4 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.zeroExtend 32 b0.toBitVec |||
  (BitVec.zeroExtend 32 b1.toBitVec <<< 8) |||
  (BitVec.zeroExtend 32 b2.toBitVec <<< 16) |||
  (BitVec.zeroExtend 32 b3.toBitVec <<< 24)

/-- Decode ModRM + optional SIB + disp0/disp8/disp32 memory operand (rejects `mod=3` and RIP-rel!). -/
def decodeModRmMem (xExt bExt : Bool) (bs : List UInt8) : Option (UInt8 × MemAddr × Nat) :=
  match bs with
  | modrm :: rest =>
    let md := modrm >>> 6
    let regF := (modrm >>> 3) &&& 7
    let rmF := modrm &&& 7
    if md == 3 then none
    else if rmF == 4 then
      match rest with
      | sib :: rest2 =>
        let scale : UInt8 := (1 : UInt8) <<< (sib >>> 6)
        let idxF := (sib >>> 3) &&& 7
        let baseF := sib &&& 7
        if md == 0 && baseF == 5 then none
        else
          let idxOpt : Option (Option (Gpr × UInt8)) :=
            if !xExt && idxF == 4 then some none
            else match Gpr.ofExtLow3 xExt idxF with
              | some ix => some (some (ix, scale))
              | none => none
          match idxOpt, Gpr.ofExtLow3 bExt baseF with
          | some idxVal, some baseGpr =>
            if md == 0 then some (regF, { base := baseGpr, idx := idxVal, disp := 0#32 }, 2)
            else if md == 1 then
              match rest2 with
              | d8 :: _ => some (regF, { base := baseGpr, idx := idxVal, disp := BitVec.signExtend 32 d8.toBitVec }, 3)
              | [] => none
            else
              match rest2 with
              | d0 :: d1 :: d2 :: d3 :: _ => some (regF, { base := baseGpr, idx := idxVal, disp := le4 d0 d1 d2 d3 }, 6)
              | _ => none
          | _, _ => none
      | [] => none
    else if md == 0 && rmF == 5 then none
    else
      match Gpr.ofExtLow3 bExt rmF with
      | some baseGpr =>
        if md == 0 then some (regF, { base := baseGpr, idx := none, disp := 0#32 }, 1)
        else if md == 1 then
          match rest with
          | d8 :: _ => some (regF, { base := baseGpr, idx := none, disp := BitVec.signExtend 32 d8.toBitVec }, 2)
          | [] => none
        else
          match rest with
          | d0 :: d1 :: d2 :: d3 :: _ => some (regF, { base := baseGpr, idx := none, disp := le4 d0 d1 d2 d3 }, 5)
          | _ => none
      | none => none
  | [] => none

/-- Unified VEX body decoder for both 2-byte (`0xC5`) and 3-byte (`0xC4`) VEX prefixes. -/
def decodeVexBody (rExt xExt bExt wBit lBit : Bool) (map vvvv pp hdrLen : UInt8)
    (tail : List UInt8) : Option (NttAvx2Inst × Nat) :=
  let h := hdrLen.toNat
  match map, tail with
  | 0x01, 0x6e :: rest =>
    if !wBit && !lBit && pp == 0x01 && vvvv == 0 then
      match rest with
      | modrm :: _ =>
        if (modrm >>> 6) == 3 then
          if xExt then none
          else match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bExt (modrm &&& 7) with
          | some dst, some src => some (.vmovdFromGpr dst src, h + 2)
          | _, _ => none
        else
          match decodeModRmMem xExt bExt rest with
          | some (regF, addr, n) =>
            match YmmReg.ofExtLow3 rExt regF with
            | some dst => some (.vmovdLoad dst addr, h + 1 + n)
            | none => none
          | none => none
      | [] => none
    else none
  | 0x01, 0x7e :: rest =>
    if !wBit && !lBit && pp == 0x02 && vvvv == 0 then
      match decodeModRmMem xExt bExt rest with
      | some (regF, addr, n) =>
        match YmmReg.ofExtLow3 rExt regF with
        | some dst => some (.vmovqLoad dst addr, h + 1 + n)
        | none => none
      | none => none
    else none
  | 0x01, 0x6f :: rest =>
    if !wBit && pp == 0x02 && vvvv == 0 then
      match decodeModRmMem xExt bExt rest with
      | some (regF, addr, n) =>
        match YmmReg.ofExtLow3 rExt regF with
        | some dst => some (.vmovdquLoad lBit dst addr, h + 1 + n)
        | none => none
      | none => none
    else none
  | 0x01, 0x7f :: rest =>
    if !wBit && lBit && pp == 0x02 && vvvv == 0 then
      match decodeModRmMem xExt bExt rest with
      | some (regF, addr, n) =>
        match YmmReg.ofExtLow3 rExt regF with
        | some src => some (.vmovdquStore addr src, h + 1 + n)
        | none => none
      | none => none
    else none
  | 0x01, op :: modrm :: immTail =>
    if !xExt && !wBit && pp == 0x01 && (modrm >>> 6) == 3 then
      let regF := (modrm >>> 3) &&& 7
      let rmF  := modrm &&& 7
      if op == 0x70 then
        match immTail with
        | imm8 :: _ =>
          if vvvv == 0 then
            match YmmReg.ofExtLow3 rExt regF, YmmReg.ofExtLow3 bExt rmF with
            | some dst, some src => some (.vpshufd lBit dst src imm8, h + 3)
            | _, _ => none
          else none
        | [] => none
      else if op == 0x71 || op == 0x72 || op == 0x73 then
        match immTail with
        | imm8 :: _ =>
          if lBit && !rExt then
            match YmmReg.ofEnc? vvvv, YmmReg.ofExtLow3 bExt rmF with
            | some dst, some src =>
              if op == 0x71 && regF == 4 then some (.vpsrawI dst src imm8, h + 3)
              else if op == 0x72 && regF == 4 then some (.vpsradI dst src imm8, h + 3)
              else if op == 0x73 && regF == 2 then some (.vpsrlqI dst src imm8, h + 3)
              else none
            | _, _ => none
          else none
        | [] => none
      else
        match YmmReg.ofExtLow3 rExt regF, YmmReg.ofEnc? vvvv, YmmReg.ofExtLow3 bExt rmF with
        | some dst, some s1, some s2 =>
          if op == 0x61 then some (.vpunpcklwd lBit dst s1 s2, h + 2)
          else if op == 0x62 then some (.vpunpckldq lBit dst s1 s2, h + 2)
          else if !lBit then none
          else if op == 0xfd then some (.vpaddw dst s1 s2, h + 2)
          else if op == 0xf9 then some (.vpsubw dst s1 s2, h + 2)
          else if op == 0xd5 then some (.vpmullw dst s1 s2, h + 2)
          else if op == 0xe5 then some (.vpmulhw dst s1 s2, h + 2)
          else if op == 0xfe then some (.vpaddd dst s1 s2, h + 2)
          else if op == 0xfa then some (.vpsubd dst s1 s2, h + 2)
          else if op == 0xfb then some (.vpsubq dst s1 s2, h + 2)
          else if op == 0xdb then some (.vpand dst s1 s2, h + 2)
          else if op == 0x6a then some (.vpunpckhdq dst s1 s2, h + 2)
          else if op == 0x6c then some (.vpunpcklqdq dst s1 s2, h + 2)
          else if op == 0x6d then some (.vpunpckhqdq dst s1 s2, h + 2)
          else none
        | _, _, _ => none
    else none
  | 0x02, op :: rest =>
    if !wBit && lBit && pp == 0x01 then
      if (op == 0x79 || op == 0x58) && vvvv == 0 then
        match rest with
        | modrm :: _ =>
          if (modrm >>> 6) == 3 then
            if xExt then none
            else match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7), YmmReg.ofExtLow3 bExt (modrm &&& 7) with
            | some dst, some src =>
              some (if op == 0x79 then .vpbroadcastwR dst src else .vpbroadcastdR dst src, h + 2)
            | _, _ => none
          else
            match decodeModRmMem xExt bExt rest with
            | some (regF, addr, n) =>
              match YmmReg.ofExtLow3 rExt regF with
              | some dst =>
                some (if op == 0x79 then .vpbroadcastwM dst addr else .vpbroadcastdM dst addr, h + 1 + n)
              | none => none
            | none => none
        | [] => none
      else if (op == 0x40 || op == 0x28) && !xExt then
        match rest with
        | modrm :: _ =>
          if (modrm >>> 6) == 3 then
            match YmmReg.ofExtLow3 rExt ((modrm >>> 3) &&& 7), YmmReg.ofEnc? vvvv, YmmReg.ofExtLow3 bExt (modrm &&& 7) with
            | some dst, some s1, some s2 =>
              some (if op == 0x40 then .vpmulld dst s1 s2 else .vpmuldq dst s1 s2, h + 2)
            | _, _, _ => none
          else none
        | [] => none
      else none
    else none
  | 0x03, op :: modrm :: imm8 :: _ =>
    if !xExt && lBit && pp == 0x01 && (modrm >>> 6) == 3 then
      let regF := (modrm >>> 3) &&& 7
      let rmF  := modrm &&& 7
      if op == 0x00 && wBit && vvvv == 0 then
        match YmmReg.ofExtLow3 rExt regF, YmmReg.ofExtLow3 bExt rmF with
        | some dst, some src => some (.vpermq dst src imm8, h + 3)
        | _, _ => none
      else if (op == 0x02 || op == 0x46) && !wBit then
        match YmmReg.ofExtLow3 rExt regF, YmmReg.ofEnc? vvvv, YmmReg.ofExtLow3 bExt rmF with
        | some dst, some s1, some s2 =>
          some (if op == 0x02 then .vpblendd dst s1 s2 imm8 else .vperm2i128 dst s1 s2 imm8, h + 3)
        | _, _, _ => none
      else none
    else none
  | _, _ => none

/-- Decode REX.W (`0x48..0x4F`) 64-bit scalar instructions. -/
def decodeRexWScalar (rex : UInt8) (tail : List UInt8) : Option (NttAvx2Inst × Nat) :=
  let rBit := (rex &&& 4) != 0
  let xBit := (rex &&& 2) != 0
  let bBit := (rex &&& 1) != 0
  match tail with
  | 0x8d :: rest =>
    match decodeModRmMem xBit bBit rest with
    | some (regF, addr, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.lea64 dst addr, 2 + n)
      | none => none
    | none => none
  | _ =>
    if xBit then none
    else match tail with
    | 0x01 :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.addRR64 dst src, 3)
        | _, _ => none
      else none
    | 0x09 :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.orRR64 dst src, 3)
        | _, _ => none
      else none
    | 0x25 :: b0 :: b1 :: b2 :: b3 :: _ =>
      if !rBit && !bBit then some (.andRI32 .rax (le4 b0 b1 b2 b3), 6) else none
    | 0x29 :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.subRR64 dst src, 3)
        | _, _ => none
      else none
    | 0x39 :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some r2, some r1 => some (.cmpRR64 r1 r2, 3)
        | _, _ => none
      else none
    | 0x3d :: b0 :: b1 :: b2 :: b3 :: _ =>
      if !rBit && !bBit then some (.cmpRI32 .rax (le4 b0 b1 b2 b3), 6) else none
    | 0x69 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst, some src => some (.imulRRI32 dst src (le4 b0 b1 b2 b3), 7)
        | _, _ => none
      else none
    | 0x6b :: modrm :: imm8 :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst, some src => some (.imulRRI8 dst src imm8.toBitVec, 4)
        | _, _ => none
      else none
    | 0x81 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
      if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 7 then
        match Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst => some (.cmpRI32 dst (le4 b0 b1 b2 b3), 7)
        | none => none
      else none
    | 0x83 :: modrm :: imm8 :: _ =>
      if !rBit && (modrm >>> 6) == 3 then
        let subOp := (modrm >>> 3) &&& 7
        match Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst =>
          if subOp == 0 then some (.addRI8 dst imm8.toBitVec, 4)
          else if subOp == 4 then some (.andRI8 dst imm8.toBitVec, 4)
          else if subOp == 5 then some (.subRI8 dst imm8.toBitVec, 4)
          else if subOp == 7 then some (.cmpRI8 dst imm8.toBitVec, 4)
          else none
        | none => none
      else none
    | 0x89 :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.movRR64 dst src, 3)
        | _, _ => none
      else none
    | 0xc1 :: modrm :: imm8 :: _ =>
      if !rBit && (modrm >>> 6) == 3 then
        let subOp := (modrm >>> 3) &&& 7
        match Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst =>
          if subOp == 4 then some (.shlRI8 dst imm8.toBitVec, 4)
          else if subOp == 5 then some (.shrRI8 dst imm8.toBitVec, 4)
          else none
        | none => none
      else none
    | 0xc7 :: modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
      if !rBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == 0 then
        match Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst => some (.movImm32Sext dst (le4 b0 b1 b2 b3), 7)
        | none => none
      else none
    | 0xd1 :: modrm :: _ =>
      if !rBit && (modrm >>> 6) == 3 then
        let subOp := (modrm >>> 3) &&& 7
        match Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst =>
          if subOp == 4 then some (.shlRI8 dst 1#8, 3)
          else if subOp == 5 then some (.shrRI8 dst 1#8, 3)
          else none
        | none => none
      else none
    | 0x0f :: 0x43 :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst, some src => some (.cmovae64 dst src, 4)
        | _, _ => none
      else none
    | 0x0f :: 0xaf :: modrm :: _ =>
      if (modrm >>> 6) == 3 then
        match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some dst, some src => some (.imulRR64 dst src, 4)
        | _, _ => none
      else none
    | _ => none

/-- Decode non-REX.W 32-bit/16-bit scalar instructions (with optional REX `0x40..0x47`). -/
def decodeScalarLow (rBit xBit bBit : Bool) (prefLen : Nat) (tail : List UInt8) :
    Option (NttAvx2Inst × Nat) :=
  match tail with
  | 0x31 :: modrm :: _ =>
    if !xBit && (modrm >>> 6) == 3 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
      | some src, some dst => some (.xor32RR dst src, prefLen + 2)
      | _, _ => none
    else none
  | 0x89 :: rest =>
    match rest with
    | modrm :: _ =>
      if (modrm >>> 6) == 3 then
        if xBit then none
        else match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
        | some src, some dst => some (.movRR32Z dst src, prefLen + 2)
        | _, _ => none
      else
        match decodeModRmMem xBit bBit rest with
        | some (regF, addr, n) =>
          match Gpr.ofExtLow3 rBit regF with
          | some src => some (.storeU32 addr src, prefLen + 1 + n)
          | none => none
        | none => none
    | [] => none
  | 0x8b :: rest =>
    match decodeModRmMem xBit bBit rest with
    | some (regF, addr, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.loadU32Z dst addr, prefLen + 1 + n)
      | none => none
    | none => none
  | 0x0f :: 0xb7 :: rest =>
    match decodeModRmMem xBit bBit rest with
    | some (regF, addr, n) =>
      match Gpr.ofExtLow3 rBit regF with
      | some dst => some (.loadU16Z dst addr, prefLen + 2 + n)
      | none => none
    | none => none
  | op :: b0 :: b1 :: b2 :: b3 :: _ =>
    if !rBit && !xBit && 0xb8 ≤ op && op ≤ 0xbf then
      match Gpr.ofExtLow3 bBit (op - 0xb8) with
      | some dst => some (.movImm32Z dst (le4 b0 b1 b2 b3), prefLen + 5)
      | none => none
    else none
  | _ => none

/-- Master independent raw-byte prefix decoder for `NttAvx2Inst`. -/
def decodeNttAvx2Prefix (bs : List UInt8) : Option (NttAvx2Inst × Nat) :=
  match bs with
  | 0xc5 :: b1 :: tail =>
    if b1 == 0xf8 then
      match tail with
      | 0x77 :: _ => some (.vzeroupper, 3)
      | _ => none
    else
      let rExt := (b1 &&& 0x80) == 0
      let vvvv := (0x0f : UInt8) - ((b1 >>> 3) &&& 0x0f)
      let lBit := (b1 &&& 0x04) != 0
      let pp   := b1 &&& 0x03
      decodeVexBody rExt false false false lBit 0x01 vvvv pp 2 tail
  | 0xc4 :: b1 :: b2 :: tail =>
    let rExt := (b1 &&& 0x80) == 0
    let xExt := (b1 &&& 0x40) == 0
    let bExt := (b1 &&& 0x20) == 0
    let map  := b1 &&& 0x1f
    let wBit := (b2 &&& 0x80) != 0
    let vvvv := (0x0f : UInt8) - ((b2 >>> 3) &&& 0x0f)
    let lBit := (b2 &&& 0x04) != 0
    let pp   := b2 &&& 0x03
    decodeVexBody rExt xExt bExt wBit lBit map vvvv pp 3 tail
  | 0x66 :: rest =>
    match rest with
    | rex :: 0x89 :: mrest =>
      if 0x40 ≤ rex && rex ≤ 0x47 then
        let rBit := (rex &&& 4) != 0
        let xBit := (rex &&& 2) != 0
        let bBit := (rex &&& 1) != 0
        match decodeModRmMem xBit bBit mrest with
        | some (regF, addr, n) =>
          match Gpr.ofExtLow3 rBit regF with
          | some src => some (.storeU16 addr src, 3 + n)
          | none => none
        | none => none
      else none
    | 0x89 :: mrest =>
      match decodeModRmMem false false mrest with
      | some (regF, addr, n) =>
        match Gpr.ofExtLow3 false regF with
        | some src => some (.storeU16 addr src, 2 + n)
        | none => none
      | none => none
    | _ => none
  | 0x74 :: rel8 :: _ => some (.jccRel8 .eq rel8.toBitVec, 2)
  | 0x75 :: rel8 :: _ => some (.jccRel8 .ne rel8.toBitVec, 2)
  | 0x0f :: 0x84 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jccRel32 .eq (le4 b0 b1 b2 b3), 6)
  | 0x0f :: 0x85 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jccRel32 .ne (le4 b0 b1 b2 b3), 6)
  | 0xc3 :: _ => some (.ret, 1)
  | b0 :: tail =>
    if 0x48 ≤ b0 && b0 ≤ 0x4f then
      decodeRexWScalar b0 tail
    else if 0x40 ≤ b0 && b0 ≤ 0x47 then
      decodeScalarLow ((b0 &&& 4) != 0) ((b0 &&& 2) != 0) ((b0 &&& 1) != 0) 1 tail
    else
      decodeScalarLow false false false 0 (b0 :: tail)
  | [] => none

/-- Decode the instruction at byte offset `pc` in `code`. -/
def decodeNttAvx2At (code : List UInt8) (pc : Nat) : Option (NttAvx2Inst × Nat) :=
  match decodeNttAvx2Prefix (code.drop pc) with
  | some (inst, len) => some (inst, pc + len)
  | none => none

/-- Returns `true` iff `r` is a System V AMD64 caller-saved scratch GPR (NOT `rbx, rbp, r12..r15, rsp`). -/
def gprIsCallerScratch : Gpr → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 | .rsp => false
  | _ => true

/-- Syntactic SysV callee-saved & zero-stack check: `true` iff `inst` never modifies `rbx, rbp, r12..r15, rsp`. -/
def instPreservesSysV : NttAvx2Inst → Bool
  | .movRR64 d _ | .movRR32Z d _ | .movImm32Z d _ | .movImm32Sext d _ | .xor32RR d _
  | .addRR64 d _ | .addRI8 d _ | .subRR64 d _ | .subRI8 d _ | .andRI8 d _ | .andRI32 d _
  | .orRR64 d _ | .shlRI8 d _ | .shrRI8 d _ | .imulRR64 d _ | .imulRRI8 d _ _ | .imulRRI32 d _ _
  | .lea64 d _ | .cmovae64 d _ | .loadU16Z d _ | .loadU32Z d _ => gprIsCallerScratch d
  | _ => true

/-- Decode every instruction in a single instruction-aligned chunk (`≤ 130 B`, strict 8 MiB stack safe). -/
def decodeChunkAux : Nat → Nat → List UInt8 → Option (List (Nat × NttAvx2Inst × Nat))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bs =>
    match decodeNttAvx2Prefix bs with
    | some (inst, len) =>
      if len == 0 || len > bs.length then none
      else
        match decodeChunkAux fuel (pc + len) (bs.drop len) with
        | some rest => some ((pc, inst, len) :: rest)
        | none => none
    | none => none

def decodeChunk (pc0 : Nat) (chunk : List UInt8) : Option (List (Nat × NttAvx2Inst × Nat)) :=
  decodeChunkAux chunk.length pc0 chunk

/-- Decode all instruction-aligned chunks in a `List (List UInt8)` without flattening! -/
def decodeAllChunksAux (pc : Nat) : List (List UInt8) → Option (List (Nat × NttAvx2Inst × Nat))
  | [] => some []
  | c :: cs =>
    match decodeChunk pc c, decodeAllChunksAux (pc + c.length) cs with
    | some ins1, some ins2 => some (ins1 ++ ins2)
    | _, _ => none

def decodeAllChunks (chunks : List (List UInt8)) : Option (List (Nat × NttAvx2Inst × Nat)) :=
  decodeAllChunksAux 0 chunks

/-- Count instructions and verify ALL preserve SysV callee-saved GPRs + `%rsp` (per-chunk, `O(1)` stack!). -/
def checkChunkSysV (chunk : List UInt8) : Option Nat :=
  match decodeChunk 0 chunk with
  | some insns =>
    if insns.all (fun (_, i, _) => instPreservesSysV i) then some insns.length else none
  | none => none

def checkAllChunksSysVAux (acc : Nat) (expectedCount : Nat) : List (List UInt8) → Bool
  | [] => acc == expectedCount
  | c :: cs =>
    match checkChunkSysV c with
    | some n => checkAllChunksSysVAux (acc + n) expectedCount cs
    | none => false

def checkAllChunksSysV (chunks : List (List UInt8)) (expectedCount : Nat) : Bool :=
  checkAllChunksSysVAux 0 expectedCount chunks

private theorem checkAllChunksSysVAux_cons {acc exp n : Nat} {c : List UInt8} {cs : List (List UInt8)}
    (hc : checkChunkSysV c = some n) (hcs : checkAllChunksSysVAux (acc + n) exp cs = true) :
    checkAllChunksSysVAux acc exp (c :: cs) = true := by
  simp only [checkAllChunksSysVAux, hc, hcs]

private theorem checkAllChunksSysVAux_cons_none {acc exp : Nat} {c : List UInt8} {cs : List (List UInt8)}
    (hc : checkChunkSysV c = none) :
    checkAllChunksSysVAux acc exp (c :: cs) = false := by
  simp only [checkAllChunksSysVAux, hc]

private theorem checkAllChunksSysVAux_cons_false {acc exp n : Nat} {c : List UInt8} {cs : List (List UInt8)}
    (hc : checkChunkSysV c = some n) (hcs : checkAllChunksSysVAux (acc + n) exp cs = false) :
    checkAllChunksSysVAux acc exp (c :: cs) = false := by
  simp only [checkAllChunksSysVAux, hc, hcs]

private theorem kemChunk_0_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[0]!) = some 31 := rfl
private theorem kemChunk_1_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[1]!) = some 33 := rfl
private theorem kemChunk_2_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[2]!) = some 24 := rfl
private theorem kemChunk_3_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[3]!) = some 31 := rfl
private theorem kemChunk_4_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[4]!) = some 26 := rfl
private theorem kemChunk_5_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[5]!) = some 28 := rfl
private theorem kemChunk_6_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[6]!) = some 28 := rfl
private theorem kemChunk_7_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[7]!) = some 29 := rfl
private theorem kemChunk_8_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[8]!) = some 27 := rfl
private theorem kemChunk_9_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[9]!) = some 28 := rfl
private theorem kemChunk_10_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[10]!) = some 27 := rfl
private theorem kemChunk_11_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[11]!) = some 30 := rfl
private theorem kemChunk_12_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[12]!) = some 32 := rfl
private theorem kemChunk_13_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[13]!) = some 24 := rfl
private theorem kemChunk_14_ok : checkChunkSysV (mlkem1024NttAvx2Chunks[14]!) = some 9 := rfl

/-- **Theorem (`mlkem1024NttAvx2Bytes_decodes_all_1846_bytes`)**:
Every single byte of all 15 instruction-aligned chunks (`1,846 B`) of `mlkem1024NttAvx2Chunks`
decodes cleanly into 407 pure-PIC x86-64+AVX2 instructions, and ALL 407 preserve all 6 System V
AMD64 callee-saved GPRs and `%rsp` (0 B stack frame, 8 B static stack bound)! -/
theorem mlkem1024NttAvx2Bytes_decodes_all_1846_bytes :
    checkAllChunksSysV mlkem1024NttAvx2Chunks 407 = true := by
  unfold checkAllChunksSysV mlkem1024NttAvx2Chunks
  apply checkAllChunksSysVAux_cons kemChunk_0_ok
  apply checkAllChunksSysVAux_cons kemChunk_1_ok
  apply checkAllChunksSysVAux_cons kemChunk_2_ok
  apply checkAllChunksSysVAux_cons kemChunk_3_ok
  apply checkAllChunksSysVAux_cons kemChunk_4_ok
  apply checkAllChunksSysVAux_cons kemChunk_5_ok
  apply checkAllChunksSysVAux_cons kemChunk_6_ok
  apply checkAllChunksSysVAux_cons kemChunk_7_ok
  apply checkAllChunksSysVAux_cons kemChunk_8_ok
  apply checkAllChunksSysVAux_cons kemChunk_9_ok
  apply checkAllChunksSysVAux_cons kemChunk_10_ok
  apply checkAllChunksSysVAux_cons kemChunk_11_ok
  apply checkAllChunksSysVAux_cons kemChunk_12_ok
  apply checkAllChunksSysVAux_cons kemChunk_13_ok
  apply checkAllChunksSysVAux_cons kemChunk_14_ok
  rfl

private theorem dsaChunk_0_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[0]!) = some 32 := rfl
private theorem dsaChunk_1_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[1]!) = some 30 := rfl
private theorem dsaChunk_2_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[2]!) = some 32 := rfl
private theorem dsaChunk_3_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[3]!) = some 28 := rfl
private theorem dsaChunk_4_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[4]!) = some 27 := rfl
private theorem dsaChunk_5_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[5]!) = some 27 := rfl
private theorem dsaChunk_6_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[6]!) = some 27 := rfl
private theorem dsaChunk_7_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[7]!) = some 30 := rfl
private theorem dsaChunk_8_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[8]!) = some 25 := rfl
private theorem dsaChunk_9_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[9]!) = some 26 := rfl
private theorem dsaChunk_10_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[10]!) = some 26 := rfl
private theorem dsaChunk_11_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[11]!) = some 27 := rfl
private theorem dsaChunk_12_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[12]!) = some 27 := rfl
private theorem dsaChunk_13_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[13]!) = some 30 := rfl
private theorem dsaChunk_14_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[14]!) = some 25 := rfl
private theorem dsaChunk_15_ok : checkChunkSysV (mlDsa87NttAvx2Chunks[15]!) = some 23 := rfl

/-- **Theorem (`mlDsa87NttAvx2Bytes_decodes_all_2021_bytes`)**:
Every single byte of all 16 instruction-aligned chunks (`2,021 B`) of `mlDsa87NttAvx2Chunks`
decodes cleanly into 442 pure-PIC x86-64+AVX2 instructions, and ALL 442 preserve all 6 System V
AMD64 callee-saved GPRs and `%rsp` (0 B stack frame, 8 B static stack bound)! -/
theorem mlDsa87NttAvx2Bytes_decodes_all_2021_bytes :
    checkAllChunksSysV mlDsa87NttAvx2Chunks 442 = true := by
  unfold checkAllChunksSysV mlDsa87NttAvx2Chunks
  apply checkAllChunksSysVAux_cons dsaChunk_0_ok
  apply checkAllChunksSysVAux_cons dsaChunk_1_ok
  apply checkAllChunksSysVAux_cons dsaChunk_2_ok
  apply checkAllChunksSysVAux_cons dsaChunk_3_ok
  apply checkAllChunksSysVAux_cons dsaChunk_4_ok
  apply checkAllChunksSysVAux_cons dsaChunk_5_ok
  apply checkAllChunksSysVAux_cons dsaChunk_6_ok
  apply checkAllChunksSysVAux_cons dsaChunk_7_ok
  apply checkAllChunksSysVAux_cons dsaChunk_8_ok
  apply checkAllChunksSysVAux_cons dsaChunk_9_ok
  apply checkAllChunksSysVAux_cons dsaChunk_10_ok
  apply checkAllChunksSysVAux_cons dsaChunk_11_ok
  apply checkAllChunksSysVAux_cons dsaChunk_12_ok
  apply checkAllChunksSysVAux_cons dsaChunk_13_ok
  apply checkAllChunksSysVAux_cons dsaChunk_14_ok
  apply checkAllChunksSysVAux_cons dsaChunk_15_ok
  rfl

/-- Flip 1 bit in byte `idx` of a chunk (fail-closed tamper negative control). -/
def flipByteBit (bs : List UInt8) (idx : Nat) (mask : UInt8) : List UInt8 :=
  bs.mapIdx fun i b => if i == idx then b ^^^ mask else b

def flipChunkBit (chunks : List (List UInt8)) (chunkIdx byteIdx : Nat) (mask : UInt8) : List (List UInt8) :=
  chunks.mapIdx fun ci c => if ci == chunkIdx then flipByteBit c byteIdx mask else c

private theorem kem_tamper_c0 : checkChunkSysV (flipByteBit (mlkem1024NttAvx2Chunks[0]!) 0 0x02) = none := rfl
private theorem kem_tamper_c3 : checkChunkSysV (flipByteBit (mlkem1024NttAvx2Chunks[3]!) 65 0x01) = none := rfl
private theorem kem_tamper_c7 : checkChunkSysV (flipByteBit (mlkem1024NttAvx2Chunks[7]!) 52 0x04) = none := rfl

private theorem dsa_tamper_c0 : checkChunkSysV (flipByteBit (mlDsa87NttAvx2Chunks[0]!) 0 0x02) = none := rfl
private theorem dsa_tamper_c3 : checkChunkSysV (flipByteBit (mlDsa87NttAvx2Chunks[3]!) 33 0x01) = none := rfl
private theorem dsa_tamper_c7 : checkChunkSysV (flipByteBit (mlDsa87NttAvx2Chunks[7]!) 74 0x04) = none := rfl

/-- **Theorem (`mlkem1024NttAvx2_tamper_1bit_rejected`)**:
Flipping 1 bit in chunk 0 (dispatch REX.W), chunk 3 (AVX2 `vmovdqu` VEX), or chunk 7 (`vzeroupper`)
of `mlkem1024NttAvx2Chunks` is rejected fail-closed by the independent raw-byte decoder! -/
theorem mlkem1024NttAvx2_tamper_1bit_rejected :
    checkAllChunksSysV (flipChunkBit mlkem1024NttAvx2Chunks 0 0 0x02) 407 = false ∧
    checkAllChunksSysV (flipChunkBit mlkem1024NttAvx2Chunks 3 65 0x01) 407 = false ∧
    checkAllChunksSysV (flipChunkBit mlkem1024NttAvx2Chunks 7 52 0x04) 407 = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold checkAllChunksSysV flipChunkBit mlkem1024NttAvx2Chunks
    exact checkAllChunksSysVAux_cons_none kem_tamper_c0
  · unfold checkAllChunksSysV flipChunkBit mlkem1024NttAvx2Chunks
    apply checkAllChunksSysVAux_cons_false kemChunk_0_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_1_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_2_ok
    exact checkAllChunksSysVAux_cons_none kem_tamper_c3
  · unfold checkAllChunksSysV flipChunkBit mlkem1024NttAvx2Chunks
    apply checkAllChunksSysVAux_cons_false kemChunk_0_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_1_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_2_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_3_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_4_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_5_ok
    apply checkAllChunksSysVAux_cons_false kemChunk_6_ok
    exact checkAllChunksSysVAux_cons_none kem_tamper_c7

/-- **Theorem (`mlDsa87NttAvx2_tamper_1bit_rejected`)**:
Flipping 1 bit in chunk 0 (dispatch REX.W), chunk 3 (AVX2 `vmovdqu` VEX), or chunk 7 (`vzeroupper`)
of `mlDsa87NttAvx2Chunks` is rejected fail-closed by the independent raw-byte decoder! -/
theorem mlDsa87NttAvx2_tamper_1bit_rejected :
    checkAllChunksSysV (flipChunkBit mlDsa87NttAvx2Chunks 0 0 0x02) 442 = false ∧
    checkAllChunksSysV (flipChunkBit mlDsa87NttAvx2Chunks 3 33 0x01) 442 = false ∧
    checkAllChunksSysV (flipChunkBit mlDsa87NttAvx2Chunks 7 74 0x04) 442 = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold checkAllChunksSysV flipChunkBit mlDsa87NttAvx2Chunks
    exact checkAllChunksSysVAux_cons_none dsa_tamper_c0
  · unfold checkAllChunksSysV flipChunkBit mlDsa87NttAvx2Chunks
    apply checkAllChunksSysVAux_cons_false dsaChunk_0_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_1_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_2_ok
    exact checkAllChunksSysVAux_cons_none dsa_tamper_c3
  · unfold checkAllChunksSysV flipChunkBit mlDsa87NttAvx2Chunks
    apply checkAllChunksSysVAux_cons_false dsaChunk_0_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_1_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_2_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_3_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_4_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_5_ok
    apply checkAllChunksSysVAux_cons_false dsaChunk_6_ok
    exact checkAllChunksSysVAux_cons_none dsa_tamper_c7

/-! ============================================================================
    SECTION 4: Hardware Execution Semantics, Automatic Frame & SysV Preservation,
               and Certified Straight-Line Basic-Block Executor
    ============================================================================ -/

/-- Effective 64-bit memory address `[base + idx*scale + sext64(disp)]`. -/
def evalMemAddr (regs : RegFile) (a : MemAddr) : BitVec 64 :=
  let baseVal := regs a.base
  let idxVal := match a.idx with
    | none => 0#64
    | some (ix, sc) => regs ix * BitVec.ofNat 64 sc.toNat
  baseVal + idxVal + BitVec.signExtend 64 a.disp

/-- Exact 8-bit signed PC-relative branch target (fails closed if negative). -/
def branchTarget8 (nextPc : Nat) (rel : BitVec 8) : Option Nat :=
  let t : Int := (nextPc : Int) + rel.toInt
  if t < 0 then none else some t.toNat

/-- Exact 32-bit signed PC-relative branch target (fails closed if negative). -/
def branchTarget32 (nextPc : Nat) (rel : BitVec 32) : Option Nat :=
  let t : Int := (nextPc : Int) + rel.toInt
  if t < 0 then none else some t.toNat

/-- Hardware architectural state (all 16 GPRs, all 16 256-bit YMMs, flags, arbitrary `mem`, `pc`). -/
structure NttState where
  regs  : RegFile
  ymms  : YmmFile
  flags : X86Flags
  mem   : Mem
  pc    : Nat

/-- System V AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`) AND `%rsp` preservation predicate. -/
def sysvPreserved (r0 r1 : RegFile) : Prop :=
  r1 .rbx = r0 .rbx ∧ r1 .rbp = r0 .rbp ∧
  r1 .r12 = r0 .r12 ∧ r1 .r13 = r0 .r13 ∧
  r1 .r14 = r0 .r14 ∧ r1 .r15 = r0 .r15 ∧
  r1 .rsp = r0 .rsp

theorem sysvPreserved_refl (r : RegFile) : sysvPreserved r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sysvPreserved_trans {r0 r1 r2 : RegFile}
    (h1 : sysvPreserved r0 r1) (h2 : sysvPreserved r1 r2) : sysvPreserved r0 r2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem sysvPreserved_updateReg_caller (regs : RegFile) (d : Gpr) (v : BitVec 64)
    (hc : gprIsCallerScratch d = true) :
    sysvPreserved regs (updateReg regs d v) := by
  cases d <;> simp [gprIsCallerScratch] at hc
  all_goals
    refine ⟨updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide),
            updateReg_ne _ _ (by decide)⟩

/-- Zero-extend 32-bit value to 64 bits (exact x86-64 32-bit GPR write semantics). -/
@[inline] def zext32to64 (v : BitVec 32) : BitVec 64 := BitVec.zeroExtend 64 v

/-- Low 32 bits of a 64-bit GPR. -/
@[inline] def lo32 (v : BitVec 64) : BitVec 32 := BitVec.extractLsb' 0 32 v

/-- Single-instruction architectural step with explicit read/write memory authorization.
Returns `some (.inl st')` for normal/branch step, `some (.inr stFin)` for `ret`, `none` on fault. -/
def stepInst (rr wr : List MemRange) (nextPc : Nat) (inst : NttAvx2Inst) (st : NttState) :
    Option (NttState ⊕ NttState) :=
  match inst with
  | .cmpRI8 d imm =>
    some (.inl { st with flags := flagsOfSub (st.regs d) (BitVec.signExtend 64 imm), pc := nextPc })
  | .cmpRI32 d imm =>
    some (.inl { st with flags := flagsOfSub (st.regs d) (BitVec.signExtend 64 imm), pc := nextPc })
  | .cmpRR64 r1 r2 =>
    some (.inl { st with flags := flagsOfSub (st.regs r1) (st.regs r2), pc := nextPc })
  | .jccRel8 cc rel =>
    if evalCond cc st.flags then
      match branchTarget8 nextPc rel with
      | some tgt => some (.inl { st with pc := tgt })
      | none => none
    else some (.inl { st with pc := nextPc })
  | .jccRel32 cc rel =>
    if evalCond cc st.flags then
      match branchTarget32 nextPc rel with
      | some tgt => some (.inl { st with pc := tgt })
      | none => none
    else some (.inl { st with pc := nextPc })
  | .ret =>
    some (.inr { st with pc := nextPc })
  | .movRR64 d s =>
    some (.inl { st with regs := updateReg st.regs d (st.regs s), pc := nextPc })
  | .movRR32Z d s =>
    some (.inl { st with regs := updateReg st.regs d (zext32to64 (lo32 (st.regs s))), pc := nextPc })
  | .movImm32Z d imm =>
    some (.inl { st with regs := updateReg st.regs d (zext32to64 imm), pc := nextPc })
  | .movImm32Sext d imm =>
    some (.inl { st with regs := updateReg st.regs d (BitVec.signExtend 64 imm), pc := nextPc })
  | .xor32RR d s =>
    let res := lo32 (st.regs d) ^^^ lo32 (st.regs s)
    some (.inl { st with regs := updateReg st.regs d (zext32to64 res),
                         flags := { zf := (res == 0#32), cf := false, sf := res.msb, of_ := false },
                         pc := nextPc })
  | .addRR64 d s =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d + st.regs s), pc := nextPc })
  | .addRI8 d imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d + BitVec.signExtend 64 imm), pc := nextPc })
  | .subRR64 d s =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d - st.regs s), pc := nextPc })
  | .subRI8 d imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d - BitVec.signExtend 64 imm), pc := nextPc })
  | .andRI8 d imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d &&& BitVec.signExtend 64 imm), pc := nextPc })
  | .andRI32 d imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d &&& BitVec.signExtend 64 imm), pc := nextPc })
  | .orRR64 d s =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d ||| st.regs s), pc := nextPc })
  | .shlRI8 d imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d <<< (imm.toNat % 64)), pc := nextPc })
  | .shrRI8 d imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d >>> (imm.toNat % 64)), pc := nextPc })
  | .imulRR64 d s =>
    some (.inl { st with regs := updateReg st.regs d (st.regs d * st.regs s), pc := nextPc })
  | .imulRRI8 d s imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs s * BitVec.signExtend 64 imm), pc := nextPc })
  | .imulRRI32 d s imm =>
    some (.inl { st with regs := updateReg st.regs d (st.regs s * BitVec.signExtend 64 imm), pc := nextPc })
  | .lea64 d addr =>
    some (.inl { st with regs := updateReg st.regs d (evalMemAddr st.regs addr), pc := nextPc })
  | .cmovae64 d s =>
    let v := if evalCond .uge st.flags then st.regs s else st.regs d
    some (.inl { st with regs := updateReg st.regs d v, pc := nextPc })
  | .loadU16Z d addr =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 2 rr then
      some (.inl { st with regs := updateReg st.regs d (BitVec.zeroExtend 64 (readU16 st.mem a)), pc := nextPc })
    else none
  | .storeU16 addr s =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 2 wr then
      some (.inl { st with mem := writeU16 st.mem a (BitVec.extractLsb' 0 16 (st.regs s)), pc := nextPc })
    else none
  | .loadU32Z d addr =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 4 rr then
      some (.inl { st with regs := updateReg st.regs d (zext32to64 (readU32 st.mem a)), pc := nextPc })
    else none
  | .storeU32 addr s =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 4 wr then
      some (.inl { st with mem := writeU32 st.mem a (lo32 (st.regs s)), pc := nextPc })
    else none
  | .vmovdquLoad is256 d addr =>
    let a := evalMemAddr st.regs addr
    let width := if is256 then 32 else 16
    if inAnyRangeSpanB a width rr then
      let v := if is256 then readYmm256 st.mem a else readYmm128 st.mem a
      some (.inl { st with ymms := updateYmm st.ymms d v, pc := nextPc })
    else none
  | .vmovdquStore addr s =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 32 wr then
      some (.inl { st with mem := writeYmm256 st.mem a (st.ymms s), pc := nextPc })
    else none
  | .vmovdFromGpr d s =>
    some (.inl { st with ymms := updateYmm st.ymms d (vmovdGprVal (st.regs s)), pc := nextPc })
  | .vmovdLoad d addr =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 4 rr then
      some (.inl { st with ymms := updateYmm st.ymms d (readYmm32 st.mem a), pc := nextPc })
    else none
  | .vmovqLoad d addr =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 8 rr then
      some (.inl { st with ymms := updateYmm st.ymms d (readYmm64 st.mem a), pc := nextPc })
    else none
  | .vpbroadcastwR d s =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpbroadcastwVal (getWord (st.ymms s) 0)), pc := nextPc })
  | .vpbroadcastwM d addr =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 2 rr then
      some (.inl { st with ymms := updateYmm st.ymms d (vpbroadcastwVal (readU16 st.mem a)), pc := nextPc })
    else none
  | .vpbroadcastdR d s =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpbroadcastdVal (getDword (st.ymms s) 0)), pc := nextPc })
  | .vpbroadcastdM d addr =>
    let a := evalMemAddr st.regs addr
    if inAnyRangeSpanB a 4 rr then
      some (.inl { st with ymms := updateYmm st.ymms d (vpbroadcastdVal (readU32 st.mem a)), pc := nextPc })
    else none
  | .vpaddw d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpaddwVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpsubw d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpsubwVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpmullw d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpmullwVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpmulhw d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpmulhwVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpsrawI d s imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpsrawVal (st.ymms s) imm), pc := nextPc })
  | .vpaddd d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpadddVal' (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpsubd d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpsubdVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpsubq d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpsubqVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpmulld d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpmulldVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpmuldq d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpmuldqVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpsradI d s imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpsradVal (st.ymms s) imm), pc := nextPc })
  | .vpsrlqI d s imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpsrlqVal (st.ymms s) imm), pc := nextPc })
  | .vpblendd d s1 s2 imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpblenddVal (st.ymms s1) (st.ymms s2) imm), pc := nextPc })
  | .vpand d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpandVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vperm2i128 d s1 s2 imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vperm2i128Val (st.ymms s1) (st.ymms s2) imm), pc := nextPc })
  | .vpermq d s imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpermqVal (st.ymms s) imm), pc := nextPc })
  | .vpshufd is256 d s imm =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpshufdVal is256 (st.ymms s) imm), pc := nextPc })
  | .vpunpcklwd is256 d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpunpcklwdVal is256 (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpunpckldq is256 d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpunpckldqVal is256 (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpunpckhdq d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpunpckhdqVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpunpcklqdq d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpunpcklqdqVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vpunpckhqdq d s1 s2 =>
    some (.inl { st with ymms := updateYmm st.ymms d (vpunpckhqdqVal (st.ymms s1) (st.ymms s2)), pc := nextPc })
  | .vzeroupper =>
    some (.inl { st with ymms := vzeroupperFile st.ymms, pc := nextPc })

/-- Fetch-decode-execute one instruction from verbatim machine-code image `code`. -/
def stepNtt (rr wr : List MemRange) (code : List UInt8) (st : NttState) :
    Option (NttState ⊕ NttState) :=
  match decodeNttAvx2At code st.pc with
  | some (inst, nextPc) => stepInst rr wr nextPc inst st
  | none => none

/-- Execute up to `fuel` steps until `ret` (`.inr stFin`). -/
def execNtt (rr wr : List MemRange) (code : List UInt8) : Nat → NttState → Option NttState
  | 0, _ => none
  | fuel + 1, st =>
    match stepNtt rr wr code st with
    | some (.inr stFin) => some stFin
    | some (.inl st')   => execNtt rr wr code fuel st'
    | none => none

/-- Execute exactly `n` non-`ret` steps. -/
def execNttN (rr wr : List MemRange) (code : List UInt8) : Nat → NttState → Option NttState
  | 0, st => some st
  | n + 1, st =>
    match stepNtt rr wr code st with
    | some (.inl st') => execNttN rr wr code n st'
    | _ => none

theorem execNttN_step {rr wr code n st st1 st2}
    (h1 : stepNtt rr wr code st = some (.inl st1))
    (h2 : execNttN rr wr code n st1 = some st2) :
    execNttN rr wr code (n + 1) st = some st2 := by
  simp only [execNttN, h1, h2]

theorem execNttN_append (rr wr : List MemRange) (code : List UInt8) (n m : Nat)
    (st0 st1 st2 : NttState)
    (h1 : execNttN rr wr code n st0 = some st1)
    (h2 : execNttN rr wr code m st1 = some st2) :
    execNttN rr wr code (n + m) st0 = some st2 := by
  induction n generalizing st0 with
  | zero =>
    simp only [execNttN, Option.some.injEq] at h1; subst h1; simpa using h2
  | succ k ih =>
    simp only [execNttN] at h1
    cases hs : stepNtt rr wr code st0 with
    | none => rw [hs] at h1; cases h1
    | some r =>
      rw [hs] at h1
      cases r with
      | inr _ => cases h1
      | inl st' =>
        rw [Nat.succ_add]
        exact execNttN_step hs (ih st' h1)

theorem execNttN_then_execNtt (rr wr : List MemRange) (code : List UInt8) (n m : Nat)
    (st0 st1 stFin : NttState)
    (h1 : execNttN rr wr code n st0 = some st1)
    (h2 : execNtt rr wr code m st1 = some stFin) :
    execNtt rr wr code (n + m) st0 = some stFin := by
  induction n generalizing st0 with
  | zero =>
    simp only [execNttN, Option.some.injEq] at h1; subst h1; simpa using h2
  | succ k ih =>
    simp only [execNttN] at h1
    cases hs : stepNtt rr wr code st0 with
    | none => rw [hs] at h1; cases h1
    | some r =>
      rw [hs] at h1
      cases r with
      | inr _ => cases h1
      | inl st' =>
        rw [Nat.succ_add]; simp only [execNtt, hs]
        exact ih st' h1

theorem execNtt_ret {rr wr code st stFin}
    (h : stepNtt rr wr code st = some (.inr stFin)) :
    execNtt rr wr code 1 st = some stFin := by
  simp only [execNtt, h]

private theorem writeU16_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 16)
    (wr : List MemRange) (h : inAnyRangeSpanB addr 2 wr = true) :
    memFramePreserved m (writeU16 m addr v) wr := by
  rcases inAnyRangeSpanB_exists h with ⟨r, hr, hspan⟩
  unfold writeU16
  apply writeU8_preserves_frame
  · apply writeU8_preserves_frame (memFramePreserved_refl m wr)
    have h0 := span_byte_inRange_offset addr 2 0 r (by decide) (by omega) hspan
    simpa [BitVec.add_zero] using (⟨r, hr, h0⟩ : ∃ r ∈ wr, inRange (addr + 0#64) r)
  · exact ⟨r, hr, span_byte_inRange_offset addr 2 1 r (by decide) (by omega) hspan⟩

private theorem writeU32_preserves_frame (m : Mem) (addr : BitVec 64) (v : BitVec 32)
    (wr : List MemRange) (h : inAnyRangeSpanB addr 4 wr = true) :
    memFramePreserved m (writeU32 m addr v) wr := by
  rcases inAnyRangeSpanB_exists h with ⟨r, hr, hspan⟩
  unfold writeU32
  apply writeU8_preserves_frame
  · apply writeU8_preserves_frame
    · apply writeU8_preserves_frame
      · apply writeU8_preserves_frame (memFramePreserved_refl m wr)
        have h0 := span_byte_inRange_offset addr 4 0 r (by decide) (by omega) hspan
        simpa [BitVec.add_zero] using (⟨r, hr, h0⟩ : ∃ r ∈ wr, inRange (addr + 0#64) r)
      · exact ⟨r, hr, span_byte_inRange_offset addr 4 1 r (by decide) (by omega) hspan⟩
    · exact ⟨r, hr, span_byte_inRange_offset addr 4 2 r (by decide) (by omega) hspan⟩
  · exact ⟨r, hr, span_byte_inRange_offset addr 4 3 r (by decide) (by omega) hspan⟩

private theorem option_inl_eq {α β : Type} {a b : α} (h : (some (Sum.inl a) : Option (α ⊕ β)) = some (Sum.inl b)) : a = b := by
  injection h with h1; injection h1

private theorem option_inr_eq {α β : Type} {a b : β} (h : (some (Sum.inr a) : Option (α ⊕ β)) = some (Sum.inr b)) : a = b := by
  injection h with h1; injection h1

/-- **Theorem (`stepInst_preserves_frame`)**:
Every single instruction step automatically preserves all memory bytes outside `wr`! -/
theorem stepInst_preserves_frame {rr wr nextPc inst st st'}
    (h : stepInst rr wr nextPc inst st = some (.inl st') ∨ stepInst rr wr nextPc inst st = some (.inr st')) :
    memFramePreserved st.mem st'.mem wr := by
  have h1 : ∀ {st1}, stepInst rr wr nextPc inst st = some (.inl st1) → memFramePreserved st.mem st1.mem wr := by
    intro st1 hs
    cases inst with
    | vmovdquLoad is256 dst addr =>
      simp only [stepInst] at hs
      by_cases ha : inAnyRangeSpanB (evalMemAddr st.regs addr) (if is256 = true then 32 else 16) rr = true
      · simp only [ha] at hs; have hEq := option_inl_eq hs; subst hEq; exact memFramePreserved_refl _ _
      · simp only [ha] at hs; cases hs
    | _ =>
      simp only [stepInst] at hs
      first
      | (have hEq := option_inl_eq hs; subst hEq; exact memFramePreserved_refl _ _)
      | (cases hs; done)
      | (split at hs
         · first
           | (have hEq := option_inl_eq hs; subst hEq; dsimp only;
              first | exact memFramePreserved_refl _ _
                    | exact writeU16_preserves_frame _ _ _ wr ‹_›
                    | exact writeU32_preserves_frame _ _ _ wr ‹_›
                    | exact writeYmm256_preserves_frame _ _ _ wr ‹_›)
           | (split at hs
              · have hEq := option_inl_eq hs; subst hEq; exact memFramePreserved_refl _ _
              · cases hs)
         · first
           | (have hEq := option_inl_eq hs; subst hEq; exact memFramePreserved_refl _ _)
           | cases hs)
  have h2 : ∀ {st1}, stepInst rr wr nextPc inst st = some (.inr st1) → memFramePreserved st.mem st1.mem wr := by
    intro st1 hs
    cases inst with
    | vmovdquLoad is256 dst addr =>
      simp only [stepInst] at hs
      by_cases ha : inAnyRangeSpanB (evalMemAddr st.regs addr) (if is256 = true then 32 else 16) rr = true <;>
        simp [ha] at hs
    | _ =>
      simp only [stepInst] at hs
      first
      | (have hEq := option_inr_eq hs; subst hEq; exact memFramePreserved_refl _ _)
      | (cases hs; done)
      | (split at hs <;> first | (cases hs; done) | (split at hs <;> cases hs))
  rcases h with hl | hr
  · exact h1 hl
  · exact h2 hr

/-- **Theorem (`execNtt_preserves_frame`)**:
Any terminating execution preserves EVERY memory byte outside `wr` (including arbitrary `stackMem0`!). -/
theorem execNtt_preserves_frame {rr wr code fuel st stFin}
    (h : execNtt rr wr code fuel st = some stFin) :
    memFramePreserved st.mem stFin.mem wr := by
  induction fuel generalizing st with
  | zero => cases h
  | succ k ih =>
    simp only [execNtt] at h
    cases hs : stepNtt rr wr code st with
    | none => rw [hs] at h; cases h
    | some r =>
      rw [hs] at h
      unfold stepNtt at hs
      cases hd : decodeNttAvx2At code st.pc with
      | none => rw [hd] at hs; cases hs
      | some p =>
        rw [hd] at hs
        cases r with
        | inr s =>
          injection h with h'; subst h'
          exact stepInst_preserves_frame (Or.inr hs)
        | inl s =>
          exact memFramePreserved_trans (stepInst_preserves_frame (Or.inl hs)) (ih h)

/-- **Theorem (`stepInst_preserves_sysv`)**:
Every instruction with `instPreservesSysV inst = true` preserves all 6 System V callee-saved GPRs and `%rsp`. -/
theorem stepInst_preserves_sysv {rr wr nextPc inst st st'}
    (hsys : instPreservesSysV inst = true)
    (h : stepInst rr wr nextPc inst st = some (.inl st') ∨ stepInst rr wr nextPc inst st = some (.inr st')) :
    sysvPreserved st.regs st'.regs := by
  have h1 : ∀ {st1}, stepInst rr wr nextPc inst st = some (.inl st1) → sysvPreserved st.regs st1.regs := by
    intro st1 hs
    cases inst with
    | vmovdquLoad is256 dst addr =>
      simp only [stepInst] at hs
      by_cases ha : inAnyRangeSpanB (evalMemAddr st.regs addr) (if is256 = true then 32 else 16) rr = true
      · simp only [ha] at hs; have hEq := option_inl_eq hs; subst hEq; exact sysvPreserved_refl _
      · simp only [ha] at hs; cases hs
    | _ =>
      simp only [stepInst, instPreservesSysV] at hs hsys
      first
      | (have hEq := option_inl_eq hs; subst hEq; dsimp only;
         first | exact sysvPreserved_refl _ | exact sysvPreserved_updateReg_caller _ _ _ hsys)
      | (cases hs; done)
      | (split at hs
         · first
           | (have hEq := option_inl_eq hs; subst hEq; dsimp only;
              first | exact sysvPreserved_refl _ | exact sysvPreserved_updateReg_caller _ _ _ hsys)
           | (split at hs
              · have hEq := option_inl_eq hs; subst hEq; exact sysvPreserved_refl _
              · cases hs)
         · first
           | (have hEq := option_inl_eq hs; subst hEq; exact sysvPreserved_refl _)
           | cases hs)
  have h2 : ∀ {st1}, stepInst rr wr nextPc inst st = some (.inr st1) → sysvPreserved st.regs st1.regs := by
    intro st1 hs
    cases inst with
    | vmovdquLoad is256 dst addr =>
      simp only [stepInst] at hs
      by_cases ha : inAnyRangeSpanB (evalMemAddr st.regs addr) (if is256 = true then 32 else 16) rr = true <;>
        simp [ha] at hs
    | _ =>
      simp only [stepInst] at hs
      first
      | (have hEq := option_inr_eq hs; subst hEq; exact sysvPreserved_refl _)
      | (cases hs; done)
      | (split at hs <;> first | (cases hs; done) | (split at hs <;> cases hs))
  rcases h with hl | hr
  · exact h1 hl
  · exact h2 hr

/-- Straight-line instruction classifier (every instruction except `jcc` and `ret`). -/
def isStraightInst : NttAvx2Inst → Bool
  | .jccRel8 _ _ | .jccRel32 _ _ | .ret => false
  | _ => true

/-- Single-instruction straight-line execution (PC-independent, updates `pc` to `0`). -/
def execStraightInst (rr wr : List MemRange) (inst : NttAvx2Inst) (st : NttState) : Option NttState :=
  match stepInst rr wr 0 inst st with
  | some (.inl s) => some s
  | _ => none

/-- Execute a straight-line basic block of instructions. -/
def execStraight (rr wr : List MemRange) : List NttAvx2Inst → NttState → Option NttState
  | [], st => some st
  | inst :: rest, st =>
    match execStraightInst rr wr inst st with
    | some st' => execStraight rr wr rest st'
    | none => none

/-- Check that `code` starting at `pc` decodes linearly to `insts` (all straight-line), returning final PC. -/
def matchBlockAt (code : List UInt8) (pc : Nat) : List NttAvx2Inst → Option Nat
  | [] => some pc
  | inst :: rest =>
    if isStraightInst inst then
      match decodeNttAvx2At code pc with
      | some (inst', nextPc) => if inst' == inst then matchBlockAt code nextPc rest else none
      | none => none
    else none

private theorem stepInst_straight_pc_indep (rr wr : List MemRange) (p1 p2 : Nat)
    (inst : NttAvx2Inst) (hstr : isStraightInst inst = true) (st : NttState) :
    stepInst rr wr p2 inst st =
      (stepInst rr wr p1 inst st).map (fun r =>
        match r with
        | .inl s => .inl { s with pc := p2 }
        | .inr s => .inr s) := by
  cases inst with
  | vmovdquLoad is256 dst addr =>
    simp only [stepInst]
    by_cases ha : inAnyRangeSpanB (evalMemAddr st.regs addr) (if is256 = true then 32 else 16) rr = true <;>
      simp [ha]
  | _ =>
    first
    | (simp only [isStraightInst, Bool.false_eq_true] at hstr; done)
    | (simp only [stepInst]; first | rfl | (split <;> rfl))

private theorem execStraightInst_pc_indep (rr wr : List MemRange) (inst : NttAvx2Inst)
    (hstr : isStraightInst inst = true) (st : NttState) (pc1 pc2 : Nat) :
    execStraightInst rr wr inst { st with pc := pc1 } =
      execStraightInst rr wr inst { st with pc := pc2 } := by
  cases st
  cases inst
  all_goals
    first
    | (simp only [isStraightInst, Bool.false_eq_true] at hstr; done)
    | (simp only [execStraightInst, stepInst])

theorem execNttN_of_matchBlockAt (rr wr : List MemRange) (code : List UInt8)
    (insts : List NttAvx2Inst) (pc0 pcEnd : Nat) (st st' : NttState)
    (hpc : st.pc = pc0)
    (hstr : insts.all isStraightInst = true)
    (hmatch : matchBlockAt code pc0 insts = some pcEnd)
    (hexec : execStraight rr wr insts st = some st') :
    execNttN rr wr code insts.length st = some { st' with pc := pcEnd } := by
  induction insts generalizing pc0 st with
  | nil =>
    simp only [matchBlockAt, Option.some.injEq] at hmatch
    simp only [execStraight, Option.some.injEq] at hexec
    subst hexec; subst hmatch
    simp only [List.length_nil, execNttN, Option.some.injEq]
    cases st; simp only at hpc; subst hpc; rfl
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hstr
    simp only [matchBlockAt, hstr.1, ↓reduceIte] at hmatch
    cases hd : decodeNttAvx2At code pc0 with
    | none => rw [hd] at hmatch; cases hmatch
    | some p =>
      rw [hd] at hmatch
      rcases p with ⟨i', pc1⟩
      dsimp only at hmatch
      cases heq : (i' == i) with
      | false => rw [heq] at hmatch; cases hmatch
      | true =>
        rw [heq] at hmatch; simp only [↓reduceIte] at hmatch
        have hi : i' = i := beq_iff_eq.mp heq
        subst i'
        simp only [execStraight] at hexec
        cases h1 : execStraightInst rr wr i st with
        | none => rw [h1] at hexec; cases hexec
        | some st1 =>
          rw [h1] at hexec
          unfold execStraightInst at h1
          cases hs : stepInst rr wr 0 i st with
          | none => rw [hs] at h1; cases h1
          | some r =>
            rw [hs] at h1
            cases r with
            | inr _ => cases h1
            | inl s1 =>
              injection h1 with hs1; subst hs1
              have hstep : stepNtt rr wr code st = some (.inl { s1 with pc := pc1 }) := by
                unfold stepNtt; rw [hpc, hd]; dsimp only
                rw [stepInst_straight_pc_indep rr wr 0 pc1 i hstr.1 st, hs]; rfl
              cases is with
              | nil =>
                simp only [matchBlockAt, Option.some.injEq] at hmatch
                simp only [execStraight, Option.some.injEq] at hexec
                subst hmatch; subst hexec
                simp only [List.length_cons, List.length_nil]
                exact execNttN_step hstep rfl
              | cons j js =>
                simp only [List.all_cons, Bool.and_eq_true] at hstr
                have hrest : execStraight rr wr (j :: js) { s1 with pc := pc1 } = some st' := by
                  simp only [execStraight] at hexec ⊢
                  have hst_eq : { s1 with pc := s1.pc } = s1 := by cases s1; rfl
                  rw [execStraightInst_pc_indep rr wr j hstr.2.1 s1 pc1 s1.pc, hst_eq]
                  exact hexec
                have htail := ih pc1 { s1 with pc := pc1 } rfl (by simp [List.all_cons, hstr.2.1, hstr.2.2]) hmatch hrest
                simp only [List.length_cons]
                exact execNttN_step hstep htail

/-- **Theorem (`execStraight_preserves_sysv`)**:
Any straight-line block whose instructions all satisfy `instPreservesSysV` preserves SysV registers. -/
theorem execStraight_preserves_sysv {rr wr insts st st'}
    (hsys : insts.all instPreservesSysV = true)
    (h : execStraight rr wr insts st = some st') :
    sysvPreserved st.regs st'.regs := by
  induction insts generalizing st with
  | nil =>
    simp only [execStraight, Option.some.injEq] at h; subst h; exact sysvPreserved_refl _
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hsys
    simp only [execStraight] at h
    cases h1 : execStraightInst rr wr i st with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      unfold execStraightInst at h1
      cases hs : stepInst rr wr 0 i st with
      | none => rw [hs] at h1; cases h1
      | some r =>
        rw [hs] at h1
        cases r with
        | inr _ => cases h1
        | inl s1 =>
          injection h1 with h1'; subst h1'
          exact sysvPreserved_trans (stepInst_preserves_sysv hsys.1 (Or.inl hs)) (ih hsys.2 h)

/-! ============================================================================
    SECTION 5: Canonical FIPS 203 (ML-KEM-1024) & FIPS 204 (ML-DSA-87) Specs,
               SWAR Bit-Reverse, Scalar Reduction, & AVX2 Lane-Permute Algebra
    ============================================================================ -/

/-- Exact 7-bit bit-reversal (`0..127`, FIPS 203 §4.3 `BitRev7`). -/
def bitRev7 (k : Nat) : Nat :=
  ((k &&& 1) <<< 6) ||| (((k >>> 1) &&& 1) <<< 5) ||| (((k >>> 2) &&& 1) <<< 4) |||
  (((k >>> 3) &&& 1) <<< 3) ||| (((k >>> 4) &&& 1) <<< 2) ||| (((k >>> 5) &&& 1) <<< 1) |||
  ((k >>> 6) &&& 1)

/-- Exact 8-bit bit-reversal (`0..255`, FIPS 204 §7.5 `BitRev8`). -/
def bitRev8 (k : Nat) : Nat :=
  ((k &&& 1) <<< 7) ||| (((k >>> 1) &&& 1) <<< 6) ||| (((k >>> 2) &&& 1) <<< 5) |||
  (((k >>> 3) &&& 1) <<< 4) ||| (((k >>> 4) &&& 1) <<< 3) ||| (((k >>> 5) &&& 1) <<< 2) |||
  (((k >>> 6) &&& 1) <<< 1) ||| ((k >>> 7) &&& 1)

/-- Exact 3-step 64-bit SWAR bit-reverse executed by `noble_mlkem1024_ntt` and `noble_mldsa87_ntt`. -/
def swarBitRev8Bv (x : BitVec 64) : BitVec 64 :=
  let s1 := ((x >>> 1) &&& 0x55#64) ||| ((x &&& 0x55#64) <<< 1)
  let s2 := ((s1 >>> 2) &&& 0x33#64) ||| ((s1 &&& 0x33#64) <<< 2)
  (s2 >>> 4) ||| ((s2 &&& 0x0f#64) <<< 4)

/-- **Theorem (`swarBitRev8_eq`)**:
3-step SWAR bit-reversal equals exact FIPS 204 `bitRev8 k` for ALL `k < 256`. -/
theorem swarBitRev8_eq (k : Nat) (_hk : k < 256) :
    swarBitRev8Bv (BitVec.ofNat 64 k) = BitVec.ofNat 64 (bitRev8 k) := by
  have hge : ∀ (n m j : Nat), n < 2 ^ m → m ≤ j → n.testBit j = false := fun n m j hn hm =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hm))
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi8 : i < 8
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [swarBitRev8Bv, bitRev8, BitVec.getLsbD_or, BitVec.getLsbD_and,
                 BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
                 Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      simp [show (0x0f : Nat).testBit 0 = true from rfl, show (0x0f : Nat).testBit 1 = true from rfl,
            show (0x0f : Nat).testBit 2 = true from rfl, show (0x0f : Nat).testBit 3 = true from rfl,
            show (0x33 : Nat).testBit 0 = true from rfl, show (0x33 : Nat).testBit 1 = true from rfl,
            show (0x33 : Nat).testBit 2 = false from rfl, show (0x33 : Nat).testBit 3 = false from rfl,
            show (0x33 : Nat).testBit 4 = true from rfl, show (0x33 : Nat).testBit 5 = true from rfl,
            show (0x33 : Nat).testBit 6 = false from rfl, show (0x33 : Nat).testBit 7 = false from rfl,
            show (0x55 : Nat).testBit 0 = true from rfl, show (0x55 : Nat).testBit 1 = false from rfl,
            show (0x55 : Nat).testBit 2 = true from rfl, show (0x55 : Nat).testBit 3 = false from rfl,
            show (0x55 : Nat).testBit 4 = true from rfl, show (0x55 : Nat).testBit 5 = false from rfl,
            show (0x55 : Nat).testBit 6 = true from rfl, show (0x55 : Nat).testBit 7 = false from rfl,
            show (0x55 : Nat).testBit 8 = false from rfl, show (0x33 : Nat).testBit 8 = false from rfl,
            show (0x33 : Nat).testBit 9 = false from rfl, show (0x33 : Nat).testBit 10 = false from rfl,
            show (0x33 : Nat).testBit 11 = false from rfl,
            show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl,
            show (1 : Nat).testBit 2 = false from rfl, show (1 : Nat).testBit 3 = false from rfl,
            show (1 : Nat).testBit 4 = false from rfl, show (1 : Nat).testBit 5 = false from rfl,
            show (1 : Nat).testBit 6 = false from rfl, show (1 : Nat).testBit 7 = false from rfl]
  · simp only [swarBitRev8Bv, bitRev8, BitVec.getLsbD_or, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
               Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
               decide_true, Bool.true_and]
    rw [hge 0x0f 4 (i - 4) (by decide) (by omega),
        hge 0x33 8 (4 + i) (by decide) (by omega),
        hge 0x33 8 (4 + i - 2) (by decide) (by omega),
        hge 1 1 i (by decide) (by omega),
        hge 1 1 (i - 1) (by decide) (by omega),
        hge 1 1 (i - 2) (by decide) (by omega),
        hge 1 1 (i - 3) (by decide) (by omega),
        hge 1 1 (i - 4) (by decide) (by omega),
        hge 1 1 (i - 5) (by decide) (by omega),
        hge 1 1 (i - 6) (by decide) (by omega),
        hge 1 1 (i - 7) (by decide) (by omega)]
    simp

/-- **Theorem (`swarBitRev7_eq`)**:
`swarBitRev8Bv k >>> 1` equals exact FIPS 203 `bitRev7 k` for ALL `k < 128`. -/
theorem swarBitRev7_eq (k : Nat) (hk : k < 128) :
    swarBitRev8Bv (BitVec.ofNat 64 k) >>> 1 = BitVec.ofNat 64 (bitRev7 k) := by
  rw [swarBitRev8_eq k (by omega)]
  have hge : ∀ (n m j : Nat), n < 2 ^ m → m ≤ j → n.testBit j = false := fun n m j hn hm =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hm))
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi7 : i < 7
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    have hk7 : k.testBit 7 = false := hge k 7 7 (by omega) (by omega)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [bitRev8, bitRev7, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
                 Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hk7]
      simp [show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl,
            show (1 : Nat).testBit 2 = false from rfl, show (1 : Nat).testBit 3 = false from rfl,
            show (1 : Nat).testBit 4 = false from rfl, show (1 : Nat).testBit 5 = false from rfl,
            show (1 : Nat).testBit 6 = false from rfl, show (1 : Nat).testBit 7 = false from rfl]
  · simp only [bitRev8, bitRev7, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
               Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
               decide_true, Bool.true_and]
    rw [hge 1 1 (1 + i) (by decide) (by omega),
        hge 1 1 (1 + i - 1) (by decide) (by omega),
        hge 1 1 (1 + i - 2) (by decide) (by omega),
        hge 1 1 (1 + i - 3) (by decide) (by omega),
        hge 1 1 (1 + i - 4) (by decide) (by omega),
        hge 1 1 (1 + i - 5) (by decide) (by omega),
        hge 1 1 (1 + i - 6) (by decide) (by omega),
        hge 1 1 (1 + i - 7) (by decide) (by omega),
        hge 1 1 i (by decide) (by omega),
        hge 1 1 (i - 1) (by decide) (by omega),
        hge 1 1 (i - 2) (by decide) (by omega),
        hge 1 1 (i - 3) (by decide) (by omega),
        hge 1 1 (i - 4) (by decide) (by omega),
        hge 1 1 (i - 5) (by decide) (by omega),
        hge 1 1 (i - 6) (by decide) (by omega)]
    simp

/-! ### Exact FIPS 203 ML-KEM-1024 Functional Specifications (`q = 3329`) -/

def kemPow17 (m : Nat) : Nat := NobleMlKem1024Sem.powModQ 17 m
def kemZeta (k : Nat) : Nat := kemPow17 (bitRev7 k)

def kemCenterQ (x : Nat) : BitVec 16 :=
  let r := x % 3329
  if r ≥ 1665 then BitVec.ofNat 16 (65536 + r - 3329) else BitVec.ofNat 16 r

def kemZetaMont (k : Nat) : BitVec 16 := kemCenterQ (kemZeta k * 65536)
def kemZetaQinv (k : Nat) : BitVec 16 := kemZetaMont k * BitVec.ofNat 16 62209

/-- Exact centered bound & Montgomery congruence for every `kemZetaMont k`. -/
theorem kemZetaMont_props (k : Nat) :
    (-1664 : Int) ≤ (kemZetaMont k).toInt ∧ (kemZetaMont k).toInt ≤ 1664 ∧
    (kemZetaMont k).toInt % 3329 = ((kemZeta k : Int) * 65536) % 3329 := by
  unfold kemZetaMont kemCenterQ
  dsimp only
  generalize hr : (kemZeta k * 65536) % 3329 = r
  have hrlt : r < 3329 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  by_cases hge : r ≥ 1665
  · simp only [hge, ↓reduceIte]
    have htoInt : (BitVec.ofNat 16 (65536 + r - 3329)).toInt = (r : Int) - 3329 := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hmod : (65536 + r - 3329) % 2 ^ 16 = 65536 + r - 3329 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hhi : ¬(2 * (65536 + r - 3329) < 2 ^ 16) := by omega
      simp [hhi]; omega
    rw [htoInt]
    exact ⟨by omega, by omega, by rw [← hr]; omega⟩
  · simp only [hge, ↓reduceIte]
    have htoInt : (BitVec.ofNat 16 r).toInt = (r : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hmod : r % 2 ^ 16 = r := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hlo : 2 * r < 2 ^ 16 := by omega
      simp [hlo]
    rw [htoInt]
    exact ⟨by omega, by omega, by rw [← hr]; omega⟩

/-- One FIPS 203 Forward NTT stage of butterfly half-width `len` starting at zeta index `zi0`. -/
def kemNttStage (len zi0 : Nat) (f : Nat → Nat) (idx : Nat) : Nat :=
  let blk := idx / (2 * len)
  let off := idx % (2 * len)
  let z := kemZeta (zi0 + blk)
  if off < len then
    (NobleMlKem1024Sem.nttFwdButterfly (f idx) (f (idx + len)) z).1
  else
    (NobleMlKem1024Sem.nttFwdButterfly (f (idx - len)) (f idx) z).2

/-- Exact FIPS 203 Algorithm 9 Forward NTT (all 7 stages: `len = 128, 64, 32, 16, 8, 4, 2`). -/
def kemNttOuter (f : Nat → Nat) : Nat → Nat :=
  kemNttStage 16 8 (kemNttStage 32 4 (kemNttStage 64 2 (kemNttStage 128 1 f)))

def kemNttSpec (f : Nat → Nat) : Nat → Nat :=
  kemNttStage 2 64 (kemNttStage 4 32 (kemNttStage 8 16 (kemNttOuter f)))

/-- One FIPS 203 Inverse NTT stage of butterfly half-width `len` descending from `ziTop`. -/
def kemInttStage (len ziTop : Nat) (f : Nat → Nat) (idx : Nat) : Nat :=
  let blk := idx / (2 * len)
  let off := idx % (2 * len)
  let z := kemZeta (ziTop - blk)
  if off < len then
    (NobleMlKem1024Sem.nttInvButterfly (f idx) (f (idx + len)) z).1
  else
    (NobleMlKem1024Sem.nttInvButterfly (f (idx - len)) (f idx) z).2

/-- Exact FIPS 203 Algorithm 10 Inverse NTT (all 7 stages + final `* 3303 mod 3329`). -/
def kemInttInner (f : Nat → Nat) : Nat → Nat :=
  kemInttStage 8 31 (kemInttStage 4 63 (kemInttStage 2 127 f))

def kemInttPreScale (f : Nat → Nat) : Nat → Nat :=
  kemInttStage 128 1 (kemInttStage 64 3 (kemInttStage 32 7 (kemInttStage 16 15 (kemInttInner f))))

def kemInttSpec (f : Nat → Nat) (idx : Nat) : Nat :=
  (kemInttPreScale f idx * 3303) % 3329

/-- Exact FIPS 203 Algorithms 11–12 MultiplyNTTs (`BaseCaseMultiply` on 128 pairs). -/
def kemMulSpec (f g : Nat → Nat) (idx : Nat) : Nat :=
  let k := idx / 2
  let z := kemZeta k
  let gamma := (((z * z) % 3329) * 17) % 3329
  let pair := NobleMlKem1024Sem.baseCaseMultiply (f (2 * k)) (f (2 * k + 1)) (g (2 * k)) (g (2 * k + 1)) gamma
  if idx % 2 == 0 then pair.1 else pair.2

/-! ### Exact FIPS 204 ML-DSA-87 Functional Specifications (`q = 8380417`) -/

def dsaPowZetaR (m : Nat) : Nat :=
  (NobleMlDsa87Sem.powModQ 1753 m * 4294967296) % 8380417

def dsaZeta (k : Nat) : Nat := NobleMlDsa87Sem.powModQ 1753 (bitRev8 k)
def dsaZetaMont (k : Nat) : Nat := dsaPowZetaR (bitRev8 k)

/-- One FIPS 204 Forward NTT stage of butterfly half-width `len` starting at zeta index `zi0`. -/
def dsaNttStage (len zi0 : Nat) (f : Nat → Nat) (idx : Nat) : Nat :=
  let blk := idx / (2 * len)
  let off := idx % (2 * len)
  let z := dsaZeta (zi0 + blk)
  if off < len then
    (NobleMlDsa87Sem.nttFwdButterfly (f idx) (f (idx + len)) z).1
  else
    (NobleMlDsa87Sem.nttFwdButterfly (f (idx - len)) (f idx) z).2

/-- Exact FIPS 204 Algorithm 41 Forward NTT (all 8 stages: `len = 128, 64, 32, 16, 8, 4, 2, 1`). -/
def dsaNttOuter (f : Nat → Nat) : Nat → Nat :=
  dsaNttStage 8 16 (dsaNttStage 16 8 (dsaNttStage 32 4 (dsaNttStage 64 2 (dsaNttStage 128 1 f))))

def dsaNttSpec (f : Nat → Nat) : Nat → Nat :=
  dsaNttStage 1 128 (dsaNttStage 2 64 (dsaNttStage 4 32 (dsaNttOuter f)))

/-- One FIPS 204 Inverse NTT stage of butterfly half-width `len` descending from `ziTop`. -/
def dsaInttStage (len ziTop : Nat) (f : Nat → Nat) (idx : Nat) : Nat :=
  let blk := idx / (2 * len)
  let off := idx % (2 * len)
  let z := dsaZeta (ziTop - blk)
  if off < len then
    (NobleMlDsa87Sem.nttInvButterfly (f idx) (f (idx + len)) z).1
  else
    (NobleMlDsa87Sem.nttInvButterfly (f (idx - len)) (f idx) z).2

/-- Exact FIPS 204 Algorithm 42 Inverse NTT (all 8 stages + final `* 8347681 mod 8380417`). -/
def dsaInttInner (f : Nat → Nat) : Nat → Nat :=
  dsaInttStage 4 63 (dsaInttStage 2 127 (dsaInttStage 1 255 f))

def dsaInttPreScale (f : Nat → Nat) : Nat → Nat :=
  dsaInttStage 128 1 (dsaInttStage 64 3 (dsaInttStage 32 7 (dsaInttStage 16 15 (dsaInttStage 8 31 (dsaInttInner f)))))

def dsaInttSpec (f : Nat → Nat) (idx : Nat) : Nat :=
  (dsaInttPreScale f idx * 8347681) % 8380417

/-- Exact FIPS 204 Algorithm 45 Pointwise MultiplyNTT. -/
def dsaMulSpec (f g : Nat → Nat) (idx : Nat) : Nat :=
  (f idx * g idx) % 8380417

/-! ### Exact Scalar 64-Bit Reduction Equivalences (`op = 4`, `op = 5`) -/

/-- Exact 1-step Barrett `M40 = 330282857` equals `NobleMlKem1024Sem.barrettReduce` (`x % 3329`) for all `x < 2^28`. -/
theorem kem_barrett_m40_eq_mod (x : Nat) (hx : x < 2 ^ 28) :
    x - ((x * 330282857) / 2 ^ 40) * 3329 = NobleMlKem1024Sem.barrettReduce x := by
  rw [NobleMlKem1024Sem.barrettReduce_mod_eq x hx]
  unfold NobleMlKem1024Sem.q
  have hle : ((x * 330282857) / 2 ^ 40) * 3329 ≤ x := by
    have hmul : ((x * 330282857) / 2 ^ 40) * 2 ^ 40 ≤ x * 330282857 := Nat.div_mul_le_self _ _
    have h1 : ((x * 330282857) / 2 ^ 40) * 3329 * 2 ^ 40 ≤ x * (330282857 * 3329) := by
      calc ((x * 330282857) / 2 ^ 40) * 3329 * 2 ^ 40
          = (((x * 330282857) / 2 ^ 40) * 2 ^ 40) * 3329 := by rw [Nat.mul_right_comm]
        _ ≤ (x * 330282857) * 3329 := Nat.mul_le_mul_right 3329 hmul
        _ = x * (330282857 * 3329) := Nat.mul_assoc _ _ _
    have h2 : x * (330282857 * 3329) < (x + 1) * 2 ^ 40 := by
      have hc : 330282857 * 3329 = 2 ^ 40 + 3177 := by decide
      rw [hc, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (by omega : x * 3177 < 2 ^ 40) _
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2))
  have hgt : x < ((x * 330282857) / 2 ^ 40 + 1) * 3329 := by
    have hdiv := Nat.div_add_mod (x * 330282857) (2 ^ 40)
    have hrem := Nat.mod_lt (x * 330282857) (by decide : 0 < 2 ^ 40)
    have hlt1 : x * 330282857 < ((x * 330282857) / 2 ^ 40 + 1) * 2 ^ 40 := by
      calc x * 330282857 = 2 ^ 40 * ((x * 330282857) / 2 ^ 40) + (x * 330282857) % 2 ^ 40 := hdiv.symm
        _ < 2 ^ 40 * ((x * 330282857) / 2 ^ 40) + 2 ^ 40 := Nat.add_lt_add_left hrem _
        _ = ((x * 330282857) / 2 ^ 40 + 1) * 2 ^ 40 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have hlt2 : x * 2 ^ 40 < ((x * 330282857) / 2 ^ 40 + 1) * 3329 * 2 ^ 40 := by
      have hc : 2 ^ 40 ≤ 330282857 * 3329 := by decide
      calc x * 2 ^ 40 ≤ x * (330282857 * 3329) := Nat.mul_le_mul_left x hc
        _ = (x * 330282857) * 3329 := (Nat.mul_assoc _ _ _).symm
        _ < (((x * 330282857) / 2 ^ 40 + 1) * 2 ^ 40) * 3329 := Nat.mul_lt_mul_of_pos_right hlt1 (by decide)
        _ = ((x * 330282857) / 2 ^ 40 + 1) * 3329 * 2 ^ 40 := by rw [Nat.mul_right_comm]
    exact Nat.lt_of_mul_lt_mul_right hlt2
  have hdm := Nat.div_add_mod x 3329
  have hrm := Nat.mod_lt x (by decide : 0 < 3329)
  generalize (x * 330282857) / 2 ^ 40 = q at hle hgt ⊢
  generalize x / 3329 = d at hdm
  generalize x % 3329 = r at hdm hrm ⊢
  omega

/-- Exact `op = 4` unsigned Montgomery reduction mod `3329`. -/
theorem kem_mont_red_exact (a : Nat) (_ha : a < 3329 * 65536) :
    let m := (a * 3327) % 65536
    let t := (a + m * 3329) / 65536
    (if t ≥ 3329 then t - 3329 else t) = NobleMlKem1024Sem.montReduce a := rfl

/-- Exact `op = 4` unsigned Montgomery reduction mod `8380417`. -/
theorem dsa_mont_red_exact (a : Nat) (_ha : a < 8380417 * 2 ^ 32) :
    let m := (a * 4236238847) % (2 ^ 32)
    let t := (a + m * 8380417) / (2 ^ 32)
    (if t ≥ 8380417 then t - 8380417 else t) = NobleMlDsa87Sem.montReduce a := rfl

/-- Exact `op = 5` unsigned Barrett reduction mod `8380417`. -/
theorem dsa_barrett_red_exact (x : Nat) (_hx : x < 2 ^ 32) :
    let t := (x * 2149582593) / (2 ^ 54)
    let r := x - t * 8380417
    (if r ≥ 8380417 then r - 8380417 else r) = NobleMlDsa87Sem.barrettReduce x := rfl

/-! ### Exact 16-Bit ML-KEM-1024 Butterfly Congruence + Bounds Lemmas -/

private theorem int_cancel_mod (x y R Rinv q : Int) (hq : 0 < q) (hinv : (R * Rinv) % q = 1)
    (h : (x * R) % q = (y * R) % q) : x % q = y % q := by
  have h1 : ((x - y) * R) % q = 0 := by
    rw [Int.sub_mul, Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  have h2 : ((x - y) * (R * Rinv)) % q = 0 := by
    rw [← Int.mul_assoc, Int.mul_emod, h1, Int.zero_mul, Int.zero_emod]
  rw [Int.mul_emod, hinv, Int.mul_one, Int.emod_emod] at h2
  have h3 : (x % q - y % q) % q = 0 := by rw [← Int.sub_emod]; exact h2
  have hne : q ≠ 0 := by omega
  have hx0 := Int.emod_nonneg x hne; have hx1 := Int.emod_lt_of_pos x hq
  have hy0 := Int.emod_nonneg y hne; have hy1 := Int.emod_lt_of_pos y hq
  have h4 := Int.mul_ediv_add_emod (x % q - y % q) q
  rw [h3, Int.add_zero] at h4
  let d := (x % q - y % q) / q
  change q * d = x % q - y % q at h4
  have hd0 : d = 0 := by
    by_cases hpos : 1 ≤ d
    · have h5 := Int.mul_le_mul_of_nonneg_left hpos (Int.le_of_lt hq)
      rw [Int.mul_one, h4] at h5; omega
    · by_cases hneg : d ≤ -1
      · have h5 := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hq)
        have hqneg : q * (-1) = -q := by omega
        rw [hqneg, h4] at h5; omega
      · omega
  rw [hd0, Int.mul_zero] at h4; omega

private theorem int_add_mod_nat (a t qI : Int) (q fa ft : Nat) (hq : qI = (q : Int))
    (ha : a % qI = (fa : Int) % qI)
    (ht : t % qI = (ft : Int) % qI) :
    (a + t) % qI = (((fa + ft) % q : Nat) : Int) := by
  subst hq
  rw [Int.add_emod, ha, ht, ← Int.add_emod, ← Int.natCast_add, ← Int.natCast_emod]

private theorem int_sub_mod_nat (a t qI : Int) (q fa ft : Nat) (hq : qI = (q : Int)) (hft : ft < q)
    (ha : a % qI = (fa : Int) % qI)
    (ht : t % qI = (ft : Int) % qI) :
    (a - t) % qI = (((fa + q - ft) % q : Nat) : Int) := by
  subst hq
  have h1 : (a - t) % (q : Int) = ((fa : Int) - (ft : Int)) % (q : Int) := by
    rw [Int.sub_emod, ha, ht, ← Int.sub_emod]
  have h2 : (((fa + q - ft : Nat) : Int) : Int) = (fa : Int) - (ft : Int) + (q : Int) := by omega
  rw [h1, Int.natCast_emod, h2, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

private theorem natCast_mul_mod_eq (x y : Nat) (qI : Int) (q : Nat) (hq : qI = (q : Int)) :
    ((x * y % q : Nat) : Int) = ((x : Int) * (y : Int)) % qI := by
  subst hq; rw [Int.natCast_emod, Int.natCast_mul]

private theorem natCast_mod_mod_eq (x : Nat) (qI : Int) (q : Nat) (hq : qI = (q : Int)) :
    ((x % q : Nat) : Int) % qI = ((x % q : Nat) : Int) := by
  subst hq; rw [Int.natCast_emod, Int.emod_emod]

private theorem nat_sub_mod_cancel (fa ft q : Nat) (hft : ft < q) :
    (fa % q + q - ft) % q = (fa + q - ft) % q := by
  have h1 : fa % q + q - ft = (fa % q) + (q - ft) := by omega
  have h2 : fa + q - ft = fa + (q - ft) := by omega
  rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem kem_fqmul_bound (b : BitVec 16) (zm : BitVec 16) (B : Int)
    (hB : B ≤ 16000) (hb_lo : -B ≤ b.toInt) (hb_hi : b.toInt ≤ B)
    (habs : b.toInt.natAbs * 1664 / 65536 + 1665 ≥ (fqmul16 b zm (zm * BitVec.ofNat 16 62209)).toInt.natAbs) :
    (-2071 : Int) ≤ (fqmul16 b zm (zm * BitVec.ofNat 16 62209)).toInt ∧
    (fqmul16 b zm (zm * BitVec.ofNat 16 62209)).toInt ≤ 2071 := by
  have hbabs : b.toInt.natAbs ≤ 16000 := by omega
  have h1 : b.toInt.natAbs * 1664 / 65536 ≤ 406 := by omega
  have h2 : (fqmul16 b zm (zm * BitVec.ofNat 16 62209)).toInt.natAbs ≤ 2071 := by omega
  omega

private theorem bv16_add_sub_bounds (a t : BitVec 16) (B C : Int)
    (hBC : B + C < 32768)
    (ha_lo : -B ≤ a.toInt) (ha_hi : a.toInt ≤ B)
    (ht_lo : -C ≤ t.toInt) (ht_hi : t.toInt ≤ C) :
    (a + t).toInt = a.toInt + t.toInt ∧ (a - t).toInt = a.toInt - t.toInt ∧
    -(B + C) ≤ (a + t).toInt ∧ (a + t).toInt ≤ B + C ∧
    -(B + C) ≤ (a - t).toInt ∧ (a - t).toInt ≤ B + C := by
  have h1 : (a + t).toInt = a.toInt + t.toInt := by
    rw [BitVec.toInt_add]; exact int_bmod16_eq (by omega) (by omega)
  have h2 : (a - t).toInt = a.toInt - t.toInt := by
    rw [BitVec.toInt_sub]; exact int_bmod16_eq (by omega) (by omega)
  exact ⟨h1, h2, by omega, by omega, by omega, by omega⟩

private theorem bv32_add_sub_bounds (a t : BitVec 32) (B C : Int)
    (hBC : B + C < 2147483648)
    (ha_lo : -B ≤ a.toInt) (ha_hi : a.toInt ≤ B)
    (ht_lo : -C ≤ t.toInt) (ht_hi : t.toInt ≤ C) :
    (a + t).toInt = a.toInt + t.toInt ∧ (a - t).toInt = a.toInt - t.toInt ∧
    -(B + C) ≤ (a + t).toInt ∧ (a + t).toInt ≤ B + C ∧
    -(B + C) ≤ (a - t).toInt ∧ (a - t).toInt ≤ B + C := by
  have h1 : (a + t).toInt = a.toInt + t.toInt := by
    rw [BitVec.toInt_add]; exact int_bmod32_eq (by omega) (by omega)
  have h2 : (a - t).toInt = a.toInt - t.toInt := by
    rw [BitVec.toInt_sub]; exact int_bmod32_eq (by omega) (by omega)
  exact ⟨h1, h2, by omega, by omega, by omega, by omega⟩

private theorem dsaZetaMont_toInt (k : Nat) :
    (BitVec.ofNat 32 (dsaZetaMont k)).toInt = (dsaZetaMont k : Int) ∧
    (0 : Int) ≤ (BitVec.ofNat 32 (dsaZetaMont k)).toInt ∧
    (BitVec.ofNat 32 (dsaZetaMont k)).toInt < 8380417 := by
  have hlt : dsaZetaMont k < 8380417 := Nat.mod_lt _ (by decide)
  have hint : (BitVec.ofNat 32 (dsaZetaMont k)).toInt = (dsaZetaMont k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have hm : dsaZetaMont k % 2 ^ 32 = dsaZetaMont k := Nat.mod_eq_of_lt (by omega)
    rw [hm]; simp [show 2 * dsaZetaMont k < 2 ^ 32 by omega]
  exact ⟨hint, by omega, by omega⟩

private theorem dsaZetaMont_mod_eq (k : Nat) :
    (dsaZetaMont k : Int) % 8380417 = ((dsaZeta k : Int) * 4294967296) % 8380417 := by
  unfold dsaZetaMont dsaPowZetaR dsaZeta
  rw [natCast_mul_mod_eq _ _ 8380417 8380417 rfl]
  exact Int.emod_emod _ 8380417

/-- Exact congruence & bound for one ML-KEM-1024 16×i16 Forward Cooley-Tukey butterfly. -/
theorem kem_fwd_butterfly_lane (a b : BitVec 16) (k : Nat) (fa fb : Nat) (B : Int)
    (hB : B ≤ 16000)
    (ha_mod : a.toInt % 3329 = (fa : Int) % 3329) (ha_lo : -B ≤ a.toInt) (ha_hi : a.toInt ≤ B)
    (hb_mod : b.toInt % 3329 = (fb : Int) % 3329) (hb_lo : -B ≤ b.toInt) (hb_hi : b.toInt ≤ B) :
    let t := fqmul16 b (kemZetaMont k) (kemZetaQinv k)
    let a' := a + t
    let b' := a - t
    a'.toInt % 3329 = ((NobleMlKem1024Sem.nttFwdButterfly fa fb (kemZeta k)).1 : Int) ∧
    b'.toInt % 3329 = ((NobleMlKem1024Sem.nttFwdButterfly fa fb (kemZeta k)).2 : Int) ∧
    -(B + 2071) ≤ a'.toInt ∧ a'.toInt ≤ B + 2071 ∧
    -(B + 2071) ≤ b'.toInt ∧ b'.toInt ≤ B + 2071 := by
  rcases kemZetaMont_props k with ⟨hzm_lo, hzm_hi, hzm_mod⟩
  rcases fqmul16_mod_and_bound b (kemZetaMont k) hzm_lo hzm_hi with ⟨ht_mul, _, _, ht_abs⟩
  let t := fqmul16 b (kemZetaMont k) (kemZetaQinv k)
  have ht_eq : t = fqmul16 b (kemZetaMont k) (kemZetaMont k * BitVec.ofNat 16 62209) := rfl
  have ht_b : (-2071 : Int) ≤ t.toInt ∧ t.toInt ≤ 2071 := by
    rw [ht_eq]; exact kem_fqmul_bound b (kemZetaMont k) B hB hb_lo hb_hi ht_abs
  have ht_mod : t.toInt % 3329 = ((kemZeta k * fb % 3329 : Nat) : Int) % 3329 := by
    have hmul : (t.toInt * 65536) % 3329 = (((kemZeta k : Int) * (fb : Int)) * 65536) % 3329 := by
      rw [ht_eq, ht_mul, Int.mul_emod, hb_mod, hzm_mod, ← Int.mul_emod,
          ← Int.mul_assoc, Int.mul_comm (fb : Int) (kemZeta k : Int)]
    have hc := int_cancel_mod t.toInt ((kemZeta k : Int) * (fb : Int)) 65536 169 3329 (by decide) (by decide) hmul
    rw [hc, natCast_mod_mod_eq _ 3329 3329 rfl, natCast_mul_mod_eq _ _ 3329 3329 rfl]
  have hBC : B + 2071 < 32768 := Int.lt_of_le_of_lt (Int.add_le_add_right hB 2071) (by decide)
  rcases bv16_add_sub_bounds a t B 2071 hBC ha_lo ha_hi ht_b.1 ht_b.2 with ⟨ha'_int, hb'_int, h1, h2, h3, h4⟩
  unfold NobleMlKem1024Sem.nttFwdButterfly NobleMlKem1024Sem.q
  dsimp only
  refine ⟨?_, ?_, h1, h2, h3, h4⟩
  · rw [ha'_int]
    exact int_add_mod_nat a.toInt t.toInt 3329 3329 fa (kemZeta k * fb % 3329) rfl ha_mod ht_mod
  · rw [hb'_int]
    exact int_sub_mod_nat a.toInt t.toInt 3329 3329 fa (kemZeta k * fb % 3329) rfl (Nat.mod_lt _ (by decide)) ha_mod ht_mod

/-- Exact congruence & bound for one ML-KEM-1024 16×i16 Inverse Gentleman-Sande butterfly (with `barrett16`). -/
theorem kem_inv_butterfly_lane (a b : BitVec 16) (k : Nat) (fa fb : Nat) (hfa : fa < 3329)
    (ha_mod : a.toInt % 3329 = (fa : Int) % 3329) (ha_lo : (-3329 : Int) ≤ a.toInt) (ha_hi : a.toInt ≤ 3329)
    (hb_mod : b.toInt % 3329 = (fb : Int) % 3329) (hb_lo : (-3329 : Int) ≤ b.toInt) (hb_hi : b.toInt ≤ 3329) :
    let diff := b - a
    let a' := barrett16 (a + b)
    let b' := fqmul16 diff (kemZetaMont k) (kemZetaQinv k)
    a'.toInt % 3329 = ((NobleMlKem1024Sem.nttInvButterfly fa fb (kemZeta k)).1 : Int) ∧
    b'.toInt % 3329 = ((NobleMlKem1024Sem.nttInvButterfly fa fb (kemZeta k)).2 : Int) ∧
    (-3329 : Int) ≤ a'.toInt ∧ a'.toInt ≤ 3329 ∧
    (-3329 : Int) ≤ b'.toInt ∧ b'.toInt ≤ 3329 := by
  rcases bv16_add_sub_bounds a b 3329 3329 (by decide) ha_lo ha_hi hb_lo hb_hi with ⟨hsum, _, hsum_lo, hsum_hi, _, _⟩
  rcases bv16_add_sub_bounds b a 3329 3329 (by decide) hb_lo hb_hi ha_lo ha_hi with ⟨_, hdiff, _, _, _, _⟩
  rcases barrett16_canon16_sound (a + b)
      (Int.le_trans (by decide : (-26000 : Int) ≤ -(3329 + 3329)) hsum_lo)
      (Int.le_trans hsum_hi (by decide : (3329 + 3329 : Int) ≤ 26000)) with
    ⟨hbar_mod, hbar_lo, hbar_hi, _, _⟩
  rcases kemZetaMont_props k with ⟨hzm_lo, hzm_hi, hzm_mod⟩
  rcases fqmul16_mod_and_bound (b - a) (kemZetaMont k) hzm_lo hzm_hi with ⟨hb'_mul, hb'_lo, hb'_hi, _⟩
  let r := fqmul16 (b - a) (kemZetaMont k) (kemZetaQinv k)
  have hr_eq : r = fqmul16 (b - a) (kemZetaMont k) (kemZetaMont k * BitVec.ofNat 16 62209) := rfl
  have hb'_mod : r.toInt % 3329 = ((kemZeta k * ((fb + 3329 - fa) % 3329) % 3329 : Nat) : Int) := by
    have hd_mod : (b - a).toInt % 3329 = (((fb + 3329 - fa) % 3329 : Nat) : Int) % 3329 := by
      have hsub := int_sub_mod_nat b.toInt a.toInt 3329 3329 fb fa rfl hfa hb_mod ha_mod
      rw [hdiff, hsub, natCast_mod_mod_eq _ 3329 3329 rfl]
    have hmul : (r.toInt * 65536) % 3329 =
        (((kemZeta k : Int) * (((fb + 3329 - fa) % 3329 : Nat) : Int)) * 65536) % 3329 := by
      rw [hr_eq, hb'_mul, Int.mul_emod, hd_mod, hzm_mod, ← Int.mul_emod,
          ← Int.mul_assoc, Int.mul_comm (((fb + 3329 - fa) % 3329 : Nat) : Int) (kemZeta k : Int)]
    have hc := int_cancel_mod r.toInt ((kemZeta k : Int) * (((fb + 3329 - fa) % 3329 : Nat) : Int)) 65536 169 3329 (by decide) (by decide) hmul
    rw [hc, natCast_mul_mod_eq _ _ 3329 3329 rfl]
  have ha'_mod : (barrett16 (a + b)).toInt % 3329 = (((fa + fb) % 3329 : Nat) : Int) := by
    rw [hbar_mod, hsum]
    exact int_add_mod_nat a.toInt b.toInt 3329 3329 fa fb rfl ha_mod hb_mod
  have hr_lo : (-2500 : Int) ≤ r.toInt := by rw [hr_eq]; exact hb'_lo
  have hr_hi : r.toInt ≤ 2500 := by rw [hr_eq]; exact hb'_hi
  unfold NobleMlKem1024Sem.nttInvButterfly NobleMlKem1024Sem.q
  dsimp only
  exact ⟨ha'_mod, hb'_mod,
         Int.le_trans (by decide : (-3329 : Int) ≤ -1664) hbar_lo,
         Int.le_trans hbar_hi (by decide : (1664 : Int) ≤ 3329),
         Int.le_trans (by decide : (-3329 : Int) ≤ -2500) hr_lo,
         Int.le_trans hr_hi (by decide : (2500 : Int) ≤ 3329)⟩

/-! ### Exact 32-Bit ML-DSA-87 Butterfly Congruence + Bounds Lemmas -/

/-- Exact congruence & bound for one ML-DSA-87 8×i32 Forward Cooley-Tukey butterfly. -/
theorem dsa_fwd_butterfly_lane (a b : BitVec 32) (k : Nat) (fa fb : Nat) (B : Int)
    (hB : B ≤ 45000000)
    (ha_mod : a.toInt % 8380417 = (fa : Int) % 8380417) (ha_lo : -B ≤ a.toInt) (ha_hi : a.toInt ≤ B)
    (hb_mod : b.toInt % 8380417 = (fb : Int) % 8380417) (hb_lo : -B ≤ b.toInt) (hb_hi : b.toInt ≤ B) :
    let t := montMul32 b (BitVec.ofNat 32 (dsaZetaMont k))
    let a' := a + t
    let b' := a - t
    a'.toInt % 8380417 = ((NobleMlDsa87Sem.nttFwdButterfly fa fb (dsaZeta k)).1 : Int) ∧
    b'.toInt % 8380417 = ((NobleMlDsa87Sem.nttFwdButterfly fa fb (dsaZeta k)).2 : Int) ∧
    -(B + 4340000) ≤ a'.toInt ∧ a'.toInt ≤ B + 4340000 ∧
    -(B + 4340000) ≤ b'.toInt ∧ b'.toInt ≤ B + 4340000 := by
  rcases dsaZetaMont_toInt k with ⟨hzm_int, hzm_lo, hzm_hi⟩
  have hb_lo' : (-75423753 : Int) ≤ b.toInt :=
    Int.le_trans (Int.neg_le_neg (Int.le_trans hB (by decide : (45000000 : Int) ≤ 75423753))) hb_lo
  have hb_hi' : b.toInt ≤ 75423753 :=
    Int.le_trans hb_hi (Int.le_trans hB (by decide : (45000000 : Int) ≤ 75423753))
  rcases montMul32_mod_and_bound b (BitVec.ofNat 32 (dsaZetaMont k)) hb_lo' hb_hi' hzm_lo hzm_hi with
    ⟨ht_mul, ht_lo, ht_hi⟩
  let t := montMul32 b (BitVec.ofNat 32 (dsaZetaMont k))
  have ht_mod : t.toInt % 8380417 = ((dsaZeta k * fb % 8380417 : Nat) : Int) % 8380417 := by
    have hmul : (t.toInt * 4294967296) % 8380417 = (((dsaZeta k : Int) * (fb : Int)) * 4294967296) % 8380417 := by
      rw [ht_mul, hzm_int, Int.mul_emod, hb_mod, dsaZetaMont_mod_eq k, ← Int.mul_emod,
          ← Int.mul_assoc, Int.mul_comm (fb : Int) (dsaZeta k : Int)]
    have hc := int_cancel_mod t.toInt ((dsaZeta k : Int) * (fb : Int)) 4294967296 8265825 8380417 (by decide) (by decide) hmul
    rw [hc, natCast_mod_mod_eq _ 8380417 8380417 rfl, natCast_mul_mod_eq _ _ 8380417 8380417 rfl]
  have hBC : B + 4340000 < 2147483648 := Int.lt_of_le_of_lt (Int.add_le_add_right hB 4340000) (by decide)
  rcases bv32_add_sub_bounds a t B 4340000 hBC ha_lo ha_hi ht_lo ht_hi with ⟨ha'_int, hb'_int, h1, h2, h3, h4⟩
  unfold NobleMlDsa87Sem.nttFwdButterfly NobleMlDsa87Sem.q
  dsimp only
  refine ⟨?_, ?_, h1, h2, h3, h4⟩
  · rw [ha'_int]
    exact int_add_mod_nat a.toInt t.toInt 8380417 8380417 fa (dsaZeta k * fb % 8380417) rfl ha_mod ht_mod
  · rw [hb'_int]
    exact int_sub_mod_nat a.toInt t.toInt 8380417 8380417 fa (dsaZeta k * fb % 8380417) rfl (Nat.mod_lt _ (by decide)) ha_mod ht_mod

/-- Exact congruence & bound for one ML-DSA-87 8×i32 Inverse Gentleman-Sande butterfly (with `barrett32`). -/
theorem dsa_inv_butterfly_lane (a b : BitVec 32) (k : Nat) (fa fb : Nat) (hfa : fa < 8380417)
    (ha_mod : a.toInt % 8380417 = (fa : Int) % 8380417) (ha_lo : (-8380417 : Int) ≤ a.toInt) (ha_hi : a.toInt ≤ 8380417)
    (hb_mod : b.toInt % 8380417 = (fb : Int) % 8380417) (hb_lo : (-8380417 : Int) ≤ b.toInt) (hb_hi : b.toInt ≤ 8380417) :
    let diff := b - a
    let a' := barrett32 (a + b)
    let b' := montMul32 diff (BitVec.ofNat 32 (dsaZetaMont k))
    a'.toInt % 8380417 = ((NobleMlDsa87Sem.nttInvButterfly fa fb (dsaZeta k)).1 : Int) ∧
    b'.toInt % 8380417 = ((NobleMlDsa87Sem.nttInvButterfly fa fb (dsaZeta k)).2 : Int) ∧
    (-8380417 : Int) ≤ a'.toInt ∧ a'.toInt ≤ 8380417 ∧
    (-8380417 : Int) ≤ b'.toInt ∧ b'.toInt ≤ 8380417 := by
  rcases bv32_add_sub_bounds a b 8380417 8380417 (by decide) ha_lo ha_hi hb_lo hb_hi with ⟨hsum, _, hsum_lo, hsum_hi, _, _⟩
  rcases bv32_add_sub_bounds b a 8380417 8380417 (by decide) hb_lo hb_hi ha_lo ha_hi with ⟨_, hdiff, _, _, hdiff_lo, hdiff_hi⟩
  rcases barrett32_canon32_sound (a + b)
      (Int.le_trans (by decide : (-50282502 : Int) ≤ -(8380417 + 8380417)) hsum_lo)
      (Int.le_trans hsum_hi (by decide : (8380417 + 8380417 : Int) ≤ 50282502)) with
    ⟨hbar_mod, hbar_lo, hbar_hi, _, _⟩
  rcases dsaZetaMont_toInt k with ⟨hzm_int, hzm_lo, hzm_hi⟩
  rcases montMul32_mod_and_bound (b - a) (BitVec.ofNat 32 (dsaZetaMont k))
      (Int.le_trans (by decide : (-75423753 : Int) ≤ -(8380417 + 8380417)) hdiff_lo)
      (Int.le_trans hdiff_hi (by decide : (8380417 + 8380417 : Int) ≤ 75423753)) hzm_lo hzm_hi with
    ⟨hb'_mul, hb'_lo, hb'_hi⟩
  let r := montMul32 (b - a) (BitVec.ofNat 32 (dsaZetaMont k))
  have hb'_mod : r.toInt % 8380417 = ((dsaZeta k * ((fb + 8380417 - fa) % 8380417) % 8380417 : Nat) : Int) := by
    have hd_mod : (b - a).toInt % 8380417 = (((fb + 8380417 - fa) % 8380417 : Nat) : Int) % 8380417 := by
      have hsub := int_sub_mod_nat b.toInt a.toInt 8380417 8380417 fb fa rfl hfa hb_mod ha_mod
      rw [hdiff, hsub, natCast_mod_mod_eq _ 8380417 8380417 rfl]
    have hmul : (r.toInt * 4294967296) % 8380417 =
        (((dsaZeta k : Int) * (((fb + 8380417 - fa) % 8380417 : Nat) : Int)) * 4294967296) % 8380417 := by
      rw [hb'_mul, hzm_int, Int.mul_emod, hd_mod, dsaZetaMont_mod_eq k, ← Int.mul_emod,
          ← Int.mul_assoc, Int.mul_comm (((fb + 8380417 - fa) % 8380417 : Nat) : Int) (dsaZeta k : Int)]
    have hc := int_cancel_mod r.toInt ((dsaZeta k : Int) * (((fb + 8380417 - fa) % 8380417 : Nat) : Int)) 4294967296 8265825 8380417 (by decide) (by decide) hmul
    rw [hc, natCast_mul_mod_eq _ _ 8380417 8380417 rfl]
  have ha'_mod : (barrett32 (a + b)).toInt % 8380417 = (((fa + fb) % 8380417 : Nat) : Int) := by
    rw [hbar_mod, hsum]
    exact int_add_mod_nat a.toInt b.toInt 8380417 8380417 fa fb rfl ha_mod hb_mod
  unfold NobleMlDsa87Sem.nttInvButterfly NobleMlDsa87Sem.q
  dsimp only
  exact ⟨ha'_mod, hb'_mod,
         Int.le_trans (by decide : (-8380417 : Int) ≤ -4244000) hbar_lo,
         Int.le_trans hbar_hi (by decide : (4244000 : Int) ≤ 8380417),
         Int.le_trans (by decide : (-8380417 : Int) ≤ -4340000) hb'_lo,
         Int.le_trans hb'_hi (by decide : (4340000 : Int) ≤ 8380417)⟩

/-- Exact final scaling lane lemma for ML-KEM-1024 INTT (`fqmul16 a 512 512` + `canon16`). -/
theorem kem_intt_scale_lane (a : BitVec 16) (fa : Nat)
    (ha_mod : a.toInt % 3329 = (fa : Int) % 3329) :
    (canon16 (fqmul16 a (BitVec.ofNat 16 512) (BitVec.ofNat 16 512))).toNat = (fa * 3303) % 3329 := by
  have h512_q : (BitVec.ofNat 16 512 : BitVec 16) * BitVec.ofNat 16 62209 = BitVec.ofNat 16 512 := by decide
  have h512_int : (BitVec.ofNat 16 512).toInt = 512 := by decide
  have h512_mod : (512 : Int) % 3329 = (((3303 : Nat) : Int) * 65536) % 3329 := by decide
  rcases fqmul16_mod_and_bound a (BitVec.ofNat 16 512) (by decide) (by decide) with ⟨hmul, hlo, hhi, _⟩
  rw [h512_q] at hmul hlo hhi
  rcases barrett16_canon16_sound (fqmul16 a (BitVec.ofNat 16 512) (BitVec.ofNat 16 512))
      (Int.le_trans (by decide : (-26000 : Int) ≤ -2500) hlo)
      (Int.le_trans hhi (by decide : (2500 : Int) ≤ 26000)) with ⟨_, _, _, hcan, _⟩
  rw [hcan]
  have hr_mod : (fqmul16 a (BitVec.ofNat 16 512) (BitVec.ofNat 16 512)).toInt % 3329 = ((fa * 3303 % 3329 : Nat) : Int) := by
    have h1 : ((fqmul16 a (BitVec.ofNat 16 512) (BitVec.ofNat 16 512)).toInt * 65536) % 3329 =
        (((fa : Int) * ((3303 : Nat) : Int)) * 65536) % 3329 := by
      rw [hmul, h512_int, Int.mul_emod, ha_mod, h512_mod, ← Int.mul_emod, ← Int.mul_assoc]
    have hc := int_cancel_mod (fqmul16 a (BitVec.ofNat 16 512) (BitVec.ofNat 16 512)).toInt ((fa : Int) * ((3303 : Nat) : Int))
        65536 169 3329 (by decide) (by decide) h1
    rw [hc, natCast_mul_mod_eq fa 3303 3329 3329 rfl]
  rw [hr_mod, Int.toNat_natCast]

/-- Exact final scaling lane lemma for ML-DSA-87 INTT (`montMul32 a 16382` + `canon32`). -/
theorem dsa_intt_scale_lane (a : BitVec 32) (fa : Nat)
    (ha_mod : a.toInt % 8380417 = (fa : Int) % 8380417)
    (ha_lo : (-8380417 : Int) ≤ a.toInt) (ha_hi : a.toInt ≤ 8380417) :
    (canon32 (montMul32 a (BitVec.ofNat 32 16382))).toNat = (fa * 8347681) % 8380417 := by
  have h16382_int : (BitVec.ofNat 32 16382).toInt = 16382 := by decide
  have h16382_mod : (16382 : Int) % 8380417 = (((8347681 : Nat) : Int) * 4294967296) % 8380417 := by decide
  rcases montMul32_mod_and_bound a (BitVec.ofNat 32 16382)
      (Int.le_trans (by decide : (-75423753 : Int) ≤ -8380417) ha_lo)
      (Int.le_trans ha_hi (by decide : (8380417 : Int) ≤ 75423753)) (by decide) (by decide) with
    ⟨hmul, hlo, hhi⟩
  rcases barrett32_canon32_sound (montMul32 a (BitVec.ofNat 32 16382))
      (Int.le_trans (by decide : (-50282502 : Int) ≤ -4340000) hlo)
      (Int.le_trans hhi (by decide : (4340000 : Int) ≤ 50282502)) with ⟨_, _, _, hcan, _⟩
  rw [hcan]
  have hr_mod : (montMul32 a (BitVec.ofNat 32 16382)).toInt % 8380417 = ((fa * 8347681 % 8380417 : Nat) : Int) := by
    have h1 : ((montMul32 a (BitVec.ofNat 32 16382)).toInt * 4294967296) % 8380417 =
        (((fa : Int) * ((8347681 : Nat) : Int)) * 4294967296) % 8380417 := by
      rw [hmul, h16382_int, Int.mul_emod, ha_mod, h16382_mod, ← Int.mul_emod, ← Int.mul_assoc]
    have hc := int_cancel_mod (montMul32 a (BitVec.ofNat 32 16382)).toInt ((fa : Int) * ((8347681 : Nat) : Int))
        4294967296 8265825 8380417 (by decide) (by decide) h1
    rw [hc, natCast_mul_mod_eq fa 8347681 8380417 8380417 rfl]
  rw [hr_mod, Int.toNat_natCast]

/-- Exact pointwise multiply lane lemma for ML-DSA-87 (`montMul32 (montMul32 f R2) g` + `canon32`). -/
theorem dsa_pointwise_mul_lane (f g : BitVec 32)
    (hf : f.toNat < 8380417) (hg : g.toNat < 8380417) :
    (canon32 (montMul32 (montMul32 f (BitVec.ofNat 32 2365951)) g)).toNat =
      (f.toNat * g.toNat) % 8380417 := by
  have hf_int : f.toInt = (f.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * f.toNat < 2 ^ 32 by omega]
  have hg_int : g.toInt = (g.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * g.toNat < 2 ^ 32 by omega]
  have hr2_int : (BitVec.ofNat 32 2365951).toInt = 2365951 := by decide
  have hr2_mod : (2365951 : Int) % 8380417 = (4294967296 * 4294967296 : Int) % 8380417 := by decide
  rcases montMul32_mod_and_bound f (BitVec.ofNat 32 2365951) (by omega) (by omega) (by decide) (by decide) with
    ⟨h1_mul, h1_lo, h1_hi⟩
  rcases montMul32_mod_and_bound (montMul32 f (BitVec.ofNat 32 2365951)) g
      (Int.le_trans (by decide : (-75423753 : Int) ≤ -4340000) h1_lo)
      (Int.le_trans h1_hi (by decide : (4340000 : Int) ≤ 75423753))
      (by omega) (by omega) with ⟨h2_mul, h2_lo, h2_hi⟩
  rcases barrett32_canon32_sound (montMul32 (montMul32 f (BitVec.ofNat 32 2365951)) g)
      (Int.le_trans (by decide : (-50282502 : Int) ≤ -4340000) h2_lo)
      (Int.le_trans h2_hi (by decide : (4340000 : Int) ≤ 50282502)) with
    ⟨_, _, _, hcan, _⟩
  rw [hcan]
  have hm1_mod : (montMul32 f (BitVec.ofNat 32 2365951)).toInt % 8380417 = ((f.toNat : Int) * 4294967296) % 8380417 := by
    have h1 : ((montMul32 f (BitVec.ofNat 32 2365951)).toInt * 4294967296) % 8380417 =
        (((f.toNat : Int) * 4294967296) * 4294967296) % 8380417 := by
      rw [h1_mul, hf_int, hr2_int, Int.mul_emod, hr2_mod, ← Int.mul_emod, ← Int.mul_assoc]
    exact int_cancel_mod (montMul32 f (BitVec.ofNat 32 2365951)).toInt ((f.toNat : Int) * 4294967296)
        4294967296 8265825 8380417 (by decide) (by decide) h1
  have hm2_mod : (montMul32 (montMul32 f (BitVec.ofNat 32 2365951)) g).toInt % 8380417 =
      ((f.toNat * g.toNat % 8380417 : Nat) : Int) := by
    have h1 : ((montMul32 (montMul32 f (BitVec.ofNat 32 2365951)) g).toInt * 4294967296) % 8380417 =
        (((f.toNat : Int) * (g.toNat : Int)) * 4294967296) % 8380417 := by
      rw [h2_mul, hg_int, Int.mul_emod, hm1_mod, ← Int.mul_emod,
          Int.mul_assoc, Int.mul_comm (4294967296 : Int) (g.toNat : Int), ← Int.mul_assoc]
    have hc := int_cancel_mod (montMul32 (montMul32 f (BitVec.ofNat 32 2365951)) g).toInt ((f.toNat : Int) * (g.toNat : Int))
        4294967296 8265825 8380417 (by decide) (by decide) h1
    rw [hc, natCast_mul_mod_eq f.toNat g.toNat 8380417 8380417 rfl]
  rw [hm2_mod, Int.toNat_natCast]

/-! ============================================================================
    SECTION 6: End-to-End Machine-Code Execution Theorems, `vzeroupper`
               Epilogues, Dispatch, `op=4/5/10..13`, Fail-Closed `-44`,
               AVX2 Fused Vector Refinement, & Constructive Non-Vacuity
    ============================================================================ -/

private theorem list_drop_append_eq {α : Type} (l1 l2 : List α) {n : Nat} (h : l1.length = n) :
    (l1 ++ l2).drop n = l2 := by
  subst h; simp

private theorem list_drop_append_of_le {α : Type} (l1 l2 : List α) (n : Nat) (h : n ≤ l1.length) :
    (l1 ++ l2).drop n = l1.drop n ++ l2 := by
  rw [List.drop_append, Nat.sub_eq_zero_of_le h, List.drop_zero]

private def kemTail (i : Nat) : List UInt8 := (mlkem1024NttAvx2Chunks.drop i).flatten

private theorem kem_tail_cons (i : Nat) (hi : i < mlkem1024NttAvx2Chunks.length) :
    kemTail i = mlkem1024NttAvx2Chunks[i]! ++ kemTail (i + 1) := by
  unfold kemTail
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem kem_c0_len : (mlkem1024NttAvx2Chunks[0]!).length = 130 := rfl
private theorem kem_c1_len : (mlkem1024NttAvx2Chunks[1]!).length = 128 := rfl
private theorem kem_c2_len : (mlkem1024NttAvx2Chunks[2]!).length = 130 := rfl
private theorem kem_c3_len : (mlkem1024NttAvx2Chunks[3]!).length = 130 := rfl
private theorem kem_c4_len : (mlkem1024NttAvx2Chunks[4]!).length = 129 := rfl
private theorem kem_c5_len : (mlkem1024NttAvx2Chunks[5]!).length = 130 := rfl
private theorem kem_c6_len : (mlkem1024NttAvx2Chunks[6]!).length = 127 := rfl
private theorem kem_c7_len : (mlkem1024NttAvx2Chunks[7]!).length = 130 := rfl
private theorem kem_c8_len : (mlkem1024NttAvx2Chunks[8]!).length = 128 := rfl
private theorem kem_c9_len : (mlkem1024NttAvx2Chunks[9]!).length = 126 := rfl
private theorem kem_c10_len : (mlkem1024NttAvx2Chunks[10]!).length = 126 := rfl
private theorem kem_c11_len : (mlkem1024NttAvx2Chunks[11]!).length = 130 := rfl
private theorem kem_c12_len : (mlkem1024NttAvx2Chunks[12]!).length = 130 := rfl
private theorem kem_c13_len : (mlkem1024NttAvx2Chunks[13]!).length = 129 := rfl
private theorem kem_c14_len : (mlkem1024NttAvx2Chunks[14]!).length = 43 := rfl

private theorem kem_tail_zero : mlkem1024NttAvx2Bytes = kemTail 0 := by
  unfold mlkem1024NttAvx2Bytes kemTail; rw [List.drop_zero]
private theorem kem_drop_c0 : mlkem1024NttAvx2Bytes.drop 0 = mlkem1024NttAvx2Chunks[0]! ++ kemTail 1 := by
  rw [List.drop_zero, kem_tail_zero]; exact kem_tail_cons 0 (by decide)
private theorem kem_drop_c1 : mlkem1024NttAvx2Bytes.drop 130 = mlkem1024NttAvx2Chunks[1]! ++ kemTail 2 := by
  rw [show (130 : Nat) = 0 + 130 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_eq _ _ kem_c0_len]
  exact kem_tail_cons 1 (by decide)
private theorem kem_drop_c2 : mlkem1024NttAvx2Bytes.drop 258 = mlkem1024NttAvx2Chunks[2]! ++ kemTail 3 := by
  rw [show (258 : Nat) = 130 + 128 from rfl, ← List.drop_drop, kem_drop_c1,
      list_drop_append_eq _ _ kem_c1_len]
  exact kem_tail_cons 2 (by decide)
private theorem kem_drop_c3 : mlkem1024NttAvx2Bytes.drop 388 = mlkem1024NttAvx2Chunks[3]! ++ kemTail 4 := by
  rw [show (388 : Nat) = 258 + 130 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_eq _ _ kem_c2_len]
  exact kem_tail_cons 3 (by decide)
private theorem kem_drop_c4 : mlkem1024NttAvx2Bytes.drop 518 = mlkem1024NttAvx2Chunks[4]! ++ kemTail 5 := by
  rw [show (518 : Nat) = 388 + 130 from rfl, ← List.drop_drop, kem_drop_c3,
      list_drop_append_eq _ _ kem_c3_len]
  exact kem_tail_cons 4 (by decide)
private theorem kem_drop_c5 : mlkem1024NttAvx2Bytes.drop 647 = mlkem1024NttAvx2Chunks[5]! ++ kemTail 6 := by
  rw [show (647 : Nat) = 518 + 129 from rfl, ← List.drop_drop, kem_drop_c4,
      list_drop_append_eq _ _ kem_c4_len]
  exact kem_tail_cons 5 (by decide)
private theorem kem_drop_c6 : mlkem1024NttAvx2Bytes.drop 777 = mlkem1024NttAvx2Chunks[6]! ++ kemTail 7 := by
  rw [show (777 : Nat) = 647 + 130 from rfl, ← List.drop_drop, kem_drop_c5,
      list_drop_append_eq _ _ kem_c5_len]
  exact kem_tail_cons 6 (by decide)
private theorem kem_drop_c7 : mlkem1024NttAvx2Bytes.drop 904 = mlkem1024NttAvx2Chunks[7]! ++ kemTail 8 := by
  rw [show (904 : Nat) = 777 + 127 from rfl, ← List.drop_drop, kem_drop_c6,
      list_drop_append_eq _ _ kem_c6_len]
  exact kem_tail_cons 7 (by decide)
private theorem kem_drop_c8 : mlkem1024NttAvx2Bytes.drop 1034 = mlkem1024NttAvx2Chunks[8]! ++ kemTail 9 := by
  rw [show (1034 : Nat) = 904 + 130 from rfl, ← List.drop_drop, kem_drop_c7,
      list_drop_append_eq _ _ kem_c7_len]
  exact kem_tail_cons 8 (by decide)
private theorem kem_drop_c9 : mlkem1024NttAvx2Bytes.drop 1162 = mlkem1024NttAvx2Chunks[9]! ++ kemTail 10 := by
  rw [show (1162 : Nat) = 1034 + 128 from rfl, ← List.drop_drop, kem_drop_c8,
      list_drop_append_eq _ _ kem_c8_len]
  exact kem_tail_cons 9 (by decide)
private theorem kem_drop_c10 : mlkem1024NttAvx2Bytes.drop 1288 = mlkem1024NttAvx2Chunks[10]! ++ kemTail 11 := by
  rw [show (1288 : Nat) = 1162 + 126 from rfl, ← List.drop_drop, kem_drop_c9,
      list_drop_append_eq _ _ kem_c9_len]
  exact kem_tail_cons 10 (by decide)
private theorem kem_drop_c11 : mlkem1024NttAvx2Bytes.drop 1414 = mlkem1024NttAvx2Chunks[11]! ++ kemTail 12 := by
  rw [show (1414 : Nat) = 1288 + 126 from rfl, ← List.drop_drop, kem_drop_c10,
      list_drop_append_eq _ _ kem_c10_len]
  exact kem_tail_cons 11 (by decide)
private theorem kem_drop_c12 : mlkem1024NttAvx2Bytes.drop 1544 = mlkem1024NttAvx2Chunks[12]! ++ kemTail 13 := by
  rw [show (1544 : Nat) = 1414 + 130 from rfl, ← List.drop_drop, kem_drop_c11,
      list_drop_append_eq _ _ kem_c11_len]
  exact kem_tail_cons 12 (by decide)

private theorem kem_dec_0x0 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x0 = some (.cmpRI8 .rdx 0xb#8, 0x4) := by
  unfold decodeNttAvx2At
  rw [kem_drop_c0]
  rfl
private theorem kem_dec_0x4 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x4 = some (.jccRel32 .eq 0x17d#32, 0xa) := by
  unfold decodeNttAvx2At
  rw [show (0x4 : Nat) = 0 + 4 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0xa : decodeNttAvx2At mlkem1024NttAvx2Bytes 0xa = some (.cmpRI8 .rdx 0xc#8, 0xe) := by
  unfold decodeNttAvx2At
  rw [show (0xa : Nat) = 0 + 10 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0xe : decodeNttAvx2At mlkem1024NttAvx2Bytes 0xe = some (.jccRel32 .eq 0x3ad#32, 0x14) := by
  unfold decodeNttAvx2At
  rw [show (0xe : Nat) = 0 + 14 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x14 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x14 = some (.cmpRI8 .rdx 0xd#8, 0x18) := by
  unfold decodeNttAvx2At
  rw [show (0x14 : Nat) = 0 + 20 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x18 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x18 = some (.jccRel32 .eq 0x638#32, 0x1e) := by
  unfold decodeNttAvx2At
  rw [show (0x18 : Nat) = 0 + 24 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x1e : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x1e = some (.cmpRI8 .rdx 0x1#8, 0x22) := by
  unfold decodeNttAvx2At
  rw [show (0x1e : Nat) = 0 + 30 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x22 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x22 = some (.jccRel8 .eq 0x6c#8, 0x24) := by
  unfold decodeNttAvx2At
  rw [show (0x22 : Nat) = 0 + 34 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x24 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x24 = some (.cmpRI8 .rdx 0x2#8, 0x28) := by
  unfold decodeNttAvx2At
  rw [show (0x24 : Nat) = 0 + 36 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x28 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x28 = some (.jccRel8 .eq 0x66#8, 0x2a) := by
  unfold decodeNttAvx2At
  rw [show (0x28 : Nat) = 0 + 40 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x2a : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x2a = some (.cmpRI8 .rdx 0x3#8, 0x2e) := by
  unfold decodeNttAvx2At
  rw [show (0x2a : Nat) = 0 + 42 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x2e : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x2e = some (.jccRel8 .eq 0x60#8, 0x30) := by
  unfold decodeNttAvx2At
  rw [show (0x2e : Nat) = 0 + 46 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x30 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x30 = some (.cmpRI8 .rdx 0xa#8, 0x34) := by
  unfold decodeNttAvx2At
  rw [show (0x30 : Nat) = 0 + 48 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x34 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x34 = some (.jccRel8 .eq 0x5a#8, 0x36) := by
  unfold decodeNttAvx2At
  rw [show (0x34 : Nat) = 0 + 52 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x36 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x36 = some (.cmpRI8 .rdx 0x4#8, 0x3a) := by
  unfold decodeNttAvx2At
  rw [show (0x36 : Nat) = 0 + 54 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x3a : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x3a = some (.jccRel8 .eq 0xe#8, 0x3c) := by
  unfold decodeNttAvx2At
  rw [show (0x3a : Nat) = 0 + 58 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x3c : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x3c = some (.cmpRI8 .rdx 0x5#8, 0x40) := by
  unfold decodeNttAvx2At
  rw [show (0x3c : Nat) = 0 + 60 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x40 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x40 = some (.jccRel8 .eq 0x35#8, 0x42) := by
  unfold decodeNttAvx2At
  rw [show (0x40 : Nat) = 0 + 64 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x42 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x42 = some (.movImm32Sext .rax 0xffffffd4#32, 0x49) := by
  unfold decodeNttAvx2At
  rw [show (0x42 : Nat) = 0 + 66 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x49 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x49 = some (.ret, 0x4a) := by
  unfold decodeNttAvx2At
  rw [show (0x49 : Nat) = 0 + 73 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x4a : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x4a = some (.imulRRI32 .rax .rcx 0xcff#32, 0x51) := by
  unfold decodeNttAvx2At
  rw [show (0x4a : Nat) = 0 + 74 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x51 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x51 = some (.andRI32 .rax 0xffff#32, 0x57) := by
  unfold decodeNttAvx2At
  rw [show (0x51 : Nat) = 0 + 81 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x57 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x57 = some (.imulRRI32 .rax .rax 0xd01#32, 0x5e) := by
  unfold decodeNttAvx2At
  rw [show (0x57 : Nat) = 0 + 87 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x5e : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x5e = some (.addRR64 .rax .rcx, 0x61) := by
  unfold decodeNttAvx2At
  rw [show (0x5e : Nat) = 0 + 94 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x61 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x61 = some (.shrRI8 .rax 0x10#8, 0x65) := by
  unfold decodeNttAvx2At
  rw [show (0x61 : Nat) = 0 + 97 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x65 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x65 = some (.lea64 .r8 { base := .rax, idx := none, disp := 0xfffff2ff#32 }, 0x6c) := by
  unfold decodeNttAvx2At
  rw [show (0x65 : Nat) = 0 + 101 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x6c : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x6c = some (.cmpRI32 .rax 0xd01#32, 0x72) := by
  unfold decodeNttAvx2At
  rw [show (0x6c : Nat) = 0 + 108 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x72 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x72 = some (.cmovae64 .rax .r8, 0x76) := by
  unfold decodeNttAvx2At
  rw [show (0x72 : Nat) = 0 + 114 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x76 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x76 = some (.ret, 0x77) := by
  unfold decodeNttAvx2At
  rw [show (0x76 : Nat) = 0 + 118 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x77 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x77 = some (.imulRRI32 .rax .rcx 0x13afb769#32, 0x7e) := by
  unfold decodeNttAvx2At
  rw [show (0x77 : Nat) = 0 + 119 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x7e : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x7e = some (.shrRI8 .rax 0x28#8, 0x82) := by
  unfold decodeNttAvx2At
  rw [show (0x7e : Nat) = 0 + 126 from rfl, ← List.drop_drop, kem_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [kem_c0_len]; decide)]
  rfl
private theorem kem_dec_0x82 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x82 = some (.imulRRI32 .rax .rax 0xd01#32, 0x89) := by
  unfold decodeNttAvx2At
  rw [kem_drop_c1]
  rfl
private theorem kem_dec_0x89 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x89 = some (.subRR64 .rcx .rax, 0x8c) := by
  unfold decodeNttAvx2At
  rw [show (0x89 : Nat) = 130 + 7 from rfl, ← List.drop_drop, kem_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [kem_c1_len]; decide)]
  rfl
private theorem kem_dec_0x8c : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x8c = some (.movRR64 .rax .rcx, 0x8f) := by
  unfold decodeNttAvx2At
  rw [show (0x8c : Nat) = 130 + 10 from rfl, ← List.drop_drop, kem_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [kem_c1_len]; decide)]
  rfl
private theorem kem_dec_0x8f : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x8f = some (.ret, 0x90) := by
  unfold decodeNttAvx2At
  rw [show (0x8f : Nat) = 130 + 13 from rfl, ← List.drop_drop, kem_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [kem_c1_len]; decide)]
  rfl
private theorem kem_dec_0x16a : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x16a = some (.cmpRI8 .rdx 0x1#8, 0x16e) := by
  unfold decodeNttAvx2At
  rw [show (0x16a : Nat) = 258 + 104 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [kem_c2_len]; decide)]
  rfl
private theorem kem_dec_0x16e : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x16e = some (.jccRel8 .eq 0x17#8, 0x170) := by
  unfold decodeNttAvx2At
  rw [show (0x16e : Nat) = 258 + 108 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [kem_c2_len]; decide)]
  rfl
private theorem kem_dec_0x170 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x170 = some (.cmpRI8 .rdx 0x2#8, 0x174) := by
  unfold decodeNttAvx2At
  rw [show (0x170 : Nat) = 258 + 110 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [kem_c2_len]; decide)]
  rfl
private theorem kem_dec_0x174 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x174 = some (.jccRel32 .eq 0x247#32, 0x17a) := by
  unfold decodeNttAvx2At
  rw [show (0x174 : Nat) = 258 + 114 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [kem_c2_len]; decide)]
  rfl
private theorem kem_dec_0x17a : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x17a = some (.cmpRI8 .rdx 0x3#8, 0x17e) := by
  unfold decodeNttAvx2At
  rw [show (0x17a : Nat) = 258 + 120 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [kem_c2_len]; decide)]
  rfl
private theorem kem_dec_0x17e : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x17e = some (.jccRel32 .eq 0x4d2#32, 0x184) := by
  unfold decodeNttAvx2At
  rw [show (0x17e : Nat) = 258 + 124 from rfl, ← List.drop_drop, kem_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [kem_c2_len]; decide)]
  rfl
private theorem kem_dec_0x184 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x184 = some (.xor32RR .rax .rax, 0x186) := by
  unfold decodeNttAvx2At
  rw [kem_drop_c3]
  rfl
private theorem kem_dec_0x186 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x186 = some (.ret, 0x187) := by
  unfold decodeNttAvx2At
  rw [show (0x186 : Nat) = 388 + 2 from rfl, ← List.drop_drop, kem_drop_c3,
      list_drop_append_of_le _ _ _ (by rw [kem_c3_len]; decide)]
  rfl
private theorem kem_dec_0x3bb : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x3bb = some (.vzeroupper, 0x3be) := by
  unfold decodeNttAvx2At
  rw [show (0x3bb : Nat) = 904 + 51 from rfl, ← List.drop_drop, kem_drop_c7,
      list_drop_append_of_le _ _ _ (by rw [kem_c7_len]; decide)]
  rfl
private theorem kem_dec_0x3be : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x3be = some (.xor32RR .rax .rax, 0x3c0) := by
  unfold decodeNttAvx2At
  rw [show (0x3be : Nat) = 904 + 54 from rfl, ← List.drop_drop, kem_drop_c7,
      list_drop_append_of_le _ _ _ (by rw [kem_c7_len]; decide)]
  rfl
private theorem kem_dec_0x3c0 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x3c0 = some (.ret, 0x3c1) := by
  unfold decodeNttAvx2At
  rw [show (0x3c0 : Nat) = 904 + 56 from rfl, ← List.drop_drop, kem_drop_c7,
      list_drop_append_of_le _ _ _ (by rw [kem_c7_len]; decide)]
  rfl
private theorem kem_dec_0x650 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x650 = some (.vzeroupper, 0x653) := by
  unfold decodeNttAvx2At
  rw [show (0x650 : Nat) = 1544 + 72 from rfl, ← List.drop_drop, kem_drop_c12,
      list_drop_append_of_le _ _ _ (by rw [kem_c12_len]; decide)]
  rfl
private theorem kem_dec_0x653 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x653 = some (.xor32RR .rax .rax, 0x655) := by
  unfold decodeNttAvx2At
  rw [show (0x653 : Nat) = 1544 + 75 from rfl, ← List.drop_drop, kem_drop_c12,
      list_drop_append_of_le _ _ _ (by rw [kem_c12_len]; decide)]
  rfl
private theorem kem_dec_0x655 : decodeNttAvx2At mlkem1024NttAvx2Bytes 0x655 = some (.ret, 0x656) := by
  unfold decodeNttAvx2At
  rw [show (0x655 : Nat) = 1544 + 77 from rfl, ← List.drop_drop, kem_drop_c12,
      list_drop_append_of_le _ _ _ (by rw [kem_c12_len]; decide)]
  rfl

private def dsaTail (i : Nat) : List UInt8 := (mlDsa87NttAvx2Chunks.drop i).flatten

private theorem dsa_tail_cons (i : Nat) (hi : i < mlDsa87NttAvx2Chunks.length) :
    dsaTail i = mlDsa87NttAvx2Chunks[i]! ++ dsaTail (i + 1) := by
  unfold dsaTail
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem dsa_c0_len : (mlDsa87NttAvx2Chunks[0]!).length = 130 := rfl
private theorem dsa_c1_len : (mlDsa87NttAvx2Chunks[1]!).length = 130 := rfl
private theorem dsa_c2_len : (mlDsa87NttAvx2Chunks[2]!).length = 128 := rfl
private theorem dsa_c3_len : (mlDsa87NttAvx2Chunks[3]!).length = 128 := rfl
private theorem dsa_c4_len : (mlDsa87NttAvx2Chunks[4]!).length = 129 := rfl
private theorem dsa_c5_len : (mlDsa87NttAvx2Chunks[5]!).length = 130 := rfl
private theorem dsa_c6_len : (mlDsa87NttAvx2Chunks[6]!).length = 130 := rfl
private theorem dsa_c7_len : (mlDsa87NttAvx2Chunks[7]!).length = 124 := rfl
private theorem dsa_c8_len : (mlDsa87NttAvx2Chunks[8]!).length = 128 := rfl
private theorem dsa_c9_len : (mlDsa87NttAvx2Chunks[9]!).length = 127 := rfl
private theorem dsa_c10_len : (mlDsa87NttAvx2Chunks[10]!).length = 127 := rfl
private theorem dsa_c11_len : (mlDsa87NttAvx2Chunks[11]!).length = 125 := rfl
private theorem dsa_c12_len : (mlDsa87NttAvx2Chunks[12]!).length = 126 := rfl
private theorem dsa_c13_len : (mlDsa87NttAvx2Chunks[13]!).length = 129 := rfl
private theorem dsa_c14_len : (mlDsa87NttAvx2Chunks[14]!).length = 126 := rfl
private theorem dsa_c15_len : (mlDsa87NttAvx2Chunks[15]!).length = 104 := rfl

private theorem dsa_tail_zero : mlDsa87NttAvx2Bytes = dsaTail 0 := by
  unfold mlDsa87NttAvx2Bytes dsaTail; rw [List.drop_zero]
private theorem dsa_drop_c0 : mlDsa87NttAvx2Bytes.drop 0 = mlDsa87NttAvx2Chunks[0]! ++ dsaTail 1 := by
  rw [List.drop_zero, dsa_tail_zero]; exact dsa_tail_cons 0 (by decide)
private theorem dsa_drop_c1 : mlDsa87NttAvx2Bytes.drop 130 = mlDsa87NttAvx2Chunks[1]! ++ dsaTail 2 := by
  rw [show (130 : Nat) = 0 + 130 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_eq _ _ dsa_c0_len]
  exact dsa_tail_cons 1 (by decide)
private theorem dsa_drop_c2 : mlDsa87NttAvx2Bytes.drop 260 = mlDsa87NttAvx2Chunks[2]! ++ dsaTail 3 := by
  rw [show (260 : Nat) = 130 + 130 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_eq _ _ dsa_c1_len]
  exact dsa_tail_cons 2 (by decide)
private theorem dsa_drop_c3 : mlDsa87NttAvx2Bytes.drop 388 = mlDsa87NttAvx2Chunks[3]! ++ dsaTail 4 := by
  rw [show (388 : Nat) = 260 + 128 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_eq _ _ dsa_c2_len]
  exact dsa_tail_cons 3 (by decide)
private theorem dsa_drop_c4 : mlDsa87NttAvx2Bytes.drop 516 = mlDsa87NttAvx2Chunks[4]! ++ dsaTail 5 := by
  rw [show (516 : Nat) = 388 + 128 from rfl, ← List.drop_drop, dsa_drop_c3,
      list_drop_append_eq _ _ dsa_c3_len]
  exact dsa_tail_cons 4 (by decide)
private theorem dsa_drop_c5 : mlDsa87NttAvx2Bytes.drop 645 = mlDsa87NttAvx2Chunks[5]! ++ dsaTail 6 := by
  rw [show (645 : Nat) = 516 + 129 from rfl, ← List.drop_drop, dsa_drop_c4,
      list_drop_append_eq _ _ dsa_c4_len]
  exact dsa_tail_cons 5 (by decide)
private theorem dsa_drop_c6 : mlDsa87NttAvx2Bytes.drop 775 = mlDsa87NttAvx2Chunks[6]! ++ dsaTail 7 := by
  rw [show (775 : Nat) = 645 + 130 from rfl, ← List.drop_drop, dsa_drop_c5,
      list_drop_append_eq _ _ dsa_c5_len]
  exact dsa_tail_cons 6 (by decide)
private theorem dsa_drop_c7 : mlDsa87NttAvx2Bytes.drop 905 = mlDsa87NttAvx2Chunks[7]! ++ dsaTail 8 := by
  rw [show (905 : Nat) = 775 + 130 from rfl, ← List.drop_drop, dsa_drop_c6,
      list_drop_append_eq _ _ dsa_c6_len]
  exact dsa_tail_cons 7 (by decide)
private theorem dsa_drop_c8 : mlDsa87NttAvx2Bytes.drop 1029 = mlDsa87NttAvx2Chunks[8]! ++ dsaTail 9 := by
  rw [show (1029 : Nat) = 905 + 124 from rfl, ← List.drop_drop, dsa_drop_c7,
      list_drop_append_eq _ _ dsa_c7_len]
  exact dsa_tail_cons 8 (by decide)
private theorem dsa_drop_c9 : mlDsa87NttAvx2Bytes.drop 1157 = mlDsa87NttAvx2Chunks[9]! ++ dsaTail 10 := by
  rw [show (1157 : Nat) = 1029 + 128 from rfl, ← List.drop_drop, dsa_drop_c8,
      list_drop_append_eq _ _ dsa_c8_len]
  exact dsa_tail_cons 9 (by decide)
private theorem dsa_drop_c10 : mlDsa87NttAvx2Bytes.drop 1284 = mlDsa87NttAvx2Chunks[10]! ++ dsaTail 11 := by
  rw [show (1284 : Nat) = 1157 + 127 from rfl, ← List.drop_drop, dsa_drop_c9,
      list_drop_append_eq _ _ dsa_c9_len]
  exact dsa_tail_cons 10 (by decide)
private theorem dsa_drop_c11 : mlDsa87NttAvx2Bytes.drop 1411 = mlDsa87NttAvx2Chunks[11]! ++ dsaTail 12 := by
  rw [show (1411 : Nat) = 1284 + 127 from rfl, ← List.drop_drop, dsa_drop_c10,
      list_drop_append_eq _ _ dsa_c10_len]
  exact dsa_tail_cons 11 (by decide)
private theorem dsa_drop_c12 : mlDsa87NttAvx2Bytes.drop 1536 = mlDsa87NttAvx2Chunks[12]! ++ dsaTail 13 := by
  rw [show (1536 : Nat) = 1411 + 125 from rfl, ← List.drop_drop, dsa_drop_c11,
      list_drop_append_eq _ _ dsa_c11_len]
  exact dsa_tail_cons 12 (by decide)
private theorem dsa_drop_c13 : mlDsa87NttAvx2Bytes.drop 1662 = mlDsa87NttAvx2Chunks[13]! ++ dsaTail 14 := by
  rw [show (1662 : Nat) = 1536 + 126 from rfl, ← List.drop_drop, dsa_drop_c12,
      list_drop_append_eq _ _ dsa_c12_len]
  exact dsa_tail_cons 13 (by decide)
private theorem dsa_drop_c14 : mlDsa87NttAvx2Bytes.drop 1791 = mlDsa87NttAvx2Chunks[14]! ++ dsaTail 15 := by
  rw [show (1791 : Nat) = 1662 + 129 from rfl, ← List.drop_drop, dsa_drop_c13,
      list_drop_append_eq _ _ dsa_c13_len]
  exact dsa_tail_cons 14 (by decide)
private theorem dsa_drop_c15 : mlDsa87NttAvx2Bytes.drop 1917 = mlDsa87NttAvx2Chunks[15]! ++ dsaTail 16 := by
  rw [show (1917 : Nat) = 1791 + 126 from rfl, ← List.drop_drop, dsa_drop_c14,
      list_drop_append_eq _ _ dsa_c14_len]
  exact dsa_tail_cons 15 (by decide)

private theorem dsa_dec_0x0 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x0 = some (.cmpRI8 .rdx 0xb#8, 0x4) := by
  unfold decodeNttAvx2At
  rw [dsa_drop_c0]
  rfl
private theorem dsa_dec_0x4 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x4 = some (.jccRel32 .eq 0x158#32, 0xa) := by
  unfold decodeNttAvx2At
  rw [show (0x4 : Nat) = 0 + 4 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0xa : decodeNttAvx2At mlDsa87NttAvx2Bytes 0xa = some (.cmpRI8 .rdx 0xc#8, 0xe) := by
  unfold decodeNttAvx2At
  rw [show (0xa : Nat) = 0 + 10 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0xe : decodeNttAvx2At mlDsa87NttAvx2Bytes 0xe = some (.jccRel32 .eq 0x3c4#32, 0x14) := by
  unfold decodeNttAvx2At
  rw [show (0xe : Nat) = 0 + 14 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x14 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x14 = some (.cmpRI8 .rdx 0xd#8, 0x18) := by
  unfold decodeNttAvx2At
  rw [show (0x14 : Nat) = 0 + 20 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x18 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x18 = some (.jccRel32 .eq 0x6ca#32, 0x1e) := by
  unfold decodeNttAvx2At
  rw [show (0x18 : Nat) = 0 + 24 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x1e : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x1e = some (.cmpRI8 .rdx 0x3#8, 0x22) := by
  unfold decodeNttAvx2At
  rw [show (0x1e : Nat) = 0 + 30 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x22 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x22 = some (.jccRel32 .eq 0x6c0#32, 0x28) := by
  unfold decodeNttAvx2At
  rw [show (0x22 : Nat) = 0 + 34 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x28 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x28 = some (.cmpRI8 .rdx 0x1#8, 0x2c) := by
  unfold decodeNttAvx2At
  rw [show (0x28 : Nat) = 0 + 40 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x2c : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x2c = some (.jccRel8 .eq 0x77#8, 0x2e) := by
  unfold decodeNttAvx2At
  rw [show (0x2c : Nat) = 0 + 44 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x2e : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x2e = some (.cmpRI8 .rdx 0x2#8, 0x32) := by
  unfold decodeNttAvx2At
  rw [show (0x2e : Nat) = 0 + 46 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x32 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x32 = some (.jccRel8 .eq 0x71#8, 0x34) := by
  unfold decodeNttAvx2At
  rw [show (0x32 : Nat) = 0 + 50 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x34 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x34 = some (.cmpRI8 .rdx 0xa#8, 0x38) := by
  unfold decodeNttAvx2At
  rw [show (0x34 : Nat) = 0 + 52 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x38 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x38 = some (.jccRel8 .eq 0x6b#8, 0x3a) := by
  unfold decodeNttAvx2At
  rw [show (0x38 : Nat) = 0 + 56 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x3a : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x3a = some (.cmpRI8 .rdx 0x4#8, 0x3e) := by
  unfold decodeNttAvx2At
  rw [show (0x3a : Nat) = 0 + 58 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x3e : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x3e = some (.jccRel8 .eq 0xe#8, 0x40) := by
  unfold decodeNttAvx2At
  rw [show (0x3e : Nat) = 0 + 62 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x40 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x40 = some (.cmpRI8 .rdx 0x5#8, 0x44) := by
  unfold decodeNttAvx2At
  rw [show (0x40 : Nat) = 0 + 64 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x44 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x44 = some (.jccRel8 .eq 0x33#8, 0x46) := by
  unfold decodeNttAvx2At
  rw [show (0x44 : Nat) = 0 + 68 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x46 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x46 = some (.movImm32Sext .rax 0xffffffd4#32, 0x4d) := by
  unfold decodeNttAvx2At
  rw [show (0x46 : Nat) = 0 + 70 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x4d : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x4d = some (.ret, 0x4e) := by
  unfold decodeNttAvx2At
  rw [show (0x4d : Nat) = 0 + 77 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x4e : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x4e = some (.movImm32Z .rax 0xfc7fdfff#32, 0x53) := by
  unfold decodeNttAvx2At
  rw [show (0x4e : Nat) = 0 + 78 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x53 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x53 = some (.imulRR64 .rax .rcx, 0x57) := by
  unfold decodeNttAvx2At
  rw [show (0x53 : Nat) = 0 + 83 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x57 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x57 = some (.movRR32Z .rax .rax, 0x59) := by
  unfold decodeNttAvx2At
  rw [show (0x57 : Nat) = 0 + 87 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x59 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x59 = some (.imulRRI32 .rax .rax 0x7fe001#32, 0x60) := by
  unfold decodeNttAvx2At
  rw [show (0x59 : Nat) = 0 + 89 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x60 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x60 = some (.addRR64 .rax .rcx, 0x63) := by
  unfold decodeNttAvx2At
  rw [show (0x60 : Nat) = 0 + 96 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x63 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x63 = some (.shrRI8 .rax 0x20#8, 0x67) := by
  unfold decodeNttAvx2At
  rw [show (0x63 : Nat) = 0 + 99 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x67 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x67 = some (.lea64 .r8 { base := .rax, idx := none, disp := 0xff801fff#32 }, 0x6e) := by
  unfold decodeNttAvx2At
  rw [show (0x67 : Nat) = 0 + 103 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x6e : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x6e = some (.cmpRI32 .rax 0x7fe001#32, 0x74) := by
  unfold decodeNttAvx2At
  rw [show (0x6e : Nat) = 0 + 110 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x74 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x74 = some (.cmovae64 .rax .r8, 0x78) := by
  unfold decodeNttAvx2At
  rw [show (0x74 : Nat) = 0 + 116 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x78 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x78 = some (.ret, 0x79) := by
  unfold decodeNttAvx2At
  rw [show (0x78 : Nat) = 0 + 120 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x79 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x79 = some (.movImm32Z .rax 0x80200701#32, 0x7e) := by
  unfold decodeNttAvx2At
  rw [show (0x79 : Nat) = 0 + 121 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x7e : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x7e = some (.imulRR64 .rax .rcx, 0x82) := by
  unfold decodeNttAvx2At
  rw [show (0x7e : Nat) = 0 + 126 from rfl, ← List.drop_drop, dsa_drop_c0,
      list_drop_append_of_le _ _ _ (by rw [dsa_c0_len]; decide)]
  rfl
private theorem dsa_dec_0x82 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x82 = some (.shrRI8 .rax 0x36#8, 0x86) := by
  unfold decodeNttAvx2At
  rw [dsa_drop_c1]
  rfl
private theorem dsa_dec_0x86 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x86 = some (.imulRRI32 .rax .rax 0x7fe001#32, 0x8d) := by
  unfold decodeNttAvx2At
  rw [show (0x86 : Nat) = 130 + 4 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0x8d : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x8d = some (.subRR64 .rcx .rax, 0x90) := by
  unfold decodeNttAvx2At
  rw [show (0x8d : Nat) = 130 + 11 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0x90 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x90 = some (.movRR64 .rax .rcx, 0x93) := by
  unfold decodeNttAvx2At
  rw [show (0x90 : Nat) = 130 + 14 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0x93 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x93 = some (.lea64 .r8 { base := .rax, idx := none, disp := 0xff801fff#32 }, 0x9a) := by
  unfold decodeNttAvx2At
  rw [show (0x93 : Nat) = 130 + 17 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0x9a : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x9a = some (.cmpRI32 .rax 0x7fe001#32, 0xa0) := by
  unfold decodeNttAvx2At
  rw [show (0x9a : Nat) = 130 + 24 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0xa0 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0xa0 = some (.cmovae64 .rax .r8, 0xa4) := by
  unfold decodeNttAvx2At
  rw [show (0xa0 : Nat) = 130 + 30 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0xa4 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0xa4 = some (.ret, 0xa5) := by
  unfold decodeNttAvx2At
  rw [show (0xa4 : Nat) = 130 + 34 from rfl, ← List.drop_drop, dsa_drop_c1,
      list_drop_append_of_le _ _ _ (by rw [dsa_c1_len]; decide)]
  rfl
private theorem dsa_dec_0x14f : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x14f = some (.cmpRI8 .rdx 0x1#8, 0x153) := by
  unfold decodeNttAvx2At
  rw [show (0x14f : Nat) = 260 + 75 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [dsa_c2_len]; decide)]
  rfl
private theorem dsa_dec_0x153 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x153 = some (.jccRel8 .eq 0xd#8, 0x155) := by
  unfold decodeNttAvx2At
  rw [show (0x153 : Nat) = 260 + 79 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [dsa_c2_len]; decide)]
  rfl
private theorem dsa_dec_0x155 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x155 = some (.cmpRI8 .rdx 0x2#8, 0x159) := by
  unfold decodeNttAvx2At
  rw [show (0x155 : Nat) = 260 + 81 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [dsa_c2_len]; decide)]
  rfl
private theorem dsa_dec_0x159 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x159 = some (.jccRel32 .eq 0x279#32, 0x15f) := by
  unfold decodeNttAvx2At
  rw [show (0x159 : Nat) = 260 + 85 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [dsa_c2_len]; decide)]
  rfl
private theorem dsa_dec_0x15f : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x15f = some (.xor32RR .rax .rax, 0x161) := by
  unfold decodeNttAvx2At
  rw [show (0x15f : Nat) = 260 + 91 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [dsa_c2_len]; decide)]
  rfl
private theorem dsa_dec_0x161 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x161 = some (.ret, 0x162) := by
  unfold decodeNttAvx2At
  rw [show (0x161 : Nat) = 260 + 93 from rfl, ← List.drop_drop, dsa_drop_c2,
      list_drop_append_of_le _ _ _ (by rw [dsa_c2_len]; decide)]
  rfl
private theorem dsa_dec_0x3d2 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x3d2 = some (.vzeroupper, 0x3d5) := by
  unfold decodeNttAvx2At
  rw [show (0x3d2 : Nat) = 905 + 73 from rfl, ← List.drop_drop, dsa_drop_c7,
      list_drop_append_of_le _ _ _ (by rw [dsa_c7_len]; decide)]
  rfl
private theorem dsa_dec_0x3d5 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x3d5 = some (.xor32RR .rax .rax, 0x3d7) := by
  unfold decodeNttAvx2At
  rw [show (0x3d5 : Nat) = 905 + 76 from rfl, ← List.drop_drop, dsa_drop_c7,
      list_drop_append_of_le _ _ _ (by rw [dsa_c7_len]; decide)]
  rfl
private theorem dsa_dec_0x3d7 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x3d7 = some (.ret, 0x3d8) := by
  unfold decodeNttAvx2At
  rw [show (0x3d7 : Nat) = 905 + 78 from rfl, ← List.drop_drop, dsa_drop_c7,
      list_drop_append_of_le _ _ _ (by rw [dsa_c7_len]; decide)]
  rfl
private theorem dsa_dec_0x6e2 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x6e2 = some (.vzeroupper, 0x6e5) := by
  unfold decodeNttAvx2At
  rw [show (0x6e2 : Nat) = 1662 + 100 from rfl, ← List.drop_drop, dsa_drop_c13,
      list_drop_append_of_le _ _ _ (by rw [dsa_c13_len]; decide)]
  rfl
private theorem dsa_dec_0x6e5 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x6e5 = some (.xor32RR .rax .rax, 0x6e7) := by
  unfold decodeNttAvx2At
  rw [show (0x6e5 : Nat) = 1662 + 103 from rfl, ← List.drop_drop, dsa_drop_c13,
      list_drop_append_of_le _ _ _ (by rw [dsa_c13_len]; decide)]
  rfl
private theorem dsa_dec_0x6e7 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x6e7 = some (.ret, 0x6e8) := by
  unfold decodeNttAvx2At
  rw [show (0x6e7 : Nat) = 1662 + 105 from rfl, ← List.drop_drop, dsa_drop_c13,
      list_drop_append_of_le _ _ _ (by rw [dsa_c13_len]; decide)]
  rfl
private theorem dsa_dec_0x7df : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x7df = some (.vzeroupper, 0x7e2) := by
  unfold decodeNttAvx2At
  rw [show (0x7df : Nat) = 1917 + 98 from rfl, ← List.drop_drop, dsa_drop_c15,
      list_drop_append_of_le _ _ _ (by rw [dsa_c15_len]; decide)]
  rfl
private theorem dsa_dec_0x7e2 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x7e2 = some (.xor32RR .rax .rax, 0x7e4) := by
  unfold decodeNttAvx2At
  rw [show (0x7e2 : Nat) = 1917 + 101 from rfl, ← List.drop_drop, dsa_drop_c15,
      list_drop_append_of_le _ _ _ (by rw [dsa_c15_len]; decide)]
  rfl
private theorem dsa_dec_0x7e4 : decodeNttAvx2At mlDsa87NttAvx2Bytes 0x7e4 = some (.ret, 0x7e5) := by
  unfold decodeNttAvx2At
  rw [show (0x7e4 : Nat) = 1917 + 103 from rfl, ← List.drop_drop, dsa_drop_c15,
      list_drop_append_of_le _ _ _ (by rw [dsa_c15_len]; decide)]
  rfl

/-! ### Exact `vzeroupper` Epilogue Proofs (Zero AVX↔SSE Transition Penalty) -/

/-- **Theorem (`mlkem1024NttAvx2_vzeroupper_epilogues`)**:
Both AVX2 return epilogues in `mlkem1024NttAvx2Bytes` (Forward NTT at `0x3bb` and Inverse NTT at `0x650`)
execute `vzeroupper; xor eax, eax; ret` directly on the raw machine bytes, zeroing upper 128 bits of all
16 YMM registers (`vzeroupperFile`), returning `rax = 0`, preserving ALL memory (including arbitrary
`stackMem0`), and preserving all 6 System V callee-saved GPRs and `%rsp`. -/
theorem mlkem1024NttAvx2_vzeroupper_epilogues (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem) :
    (∃ stFin,
      execNtt rr wr mlkem1024NttAvx2Bytes 3 { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x3bb } = some stFin ∧
      stFin.regs .rax = 0#64 ∧
      stFin.ymms = vzeroupperFile ymms0 ∧
      stFin.mem = mem0 ∧
      sysvPreserved regs0 stFin.regs) ∧
    (∃ stFin,
      execNtt rr wr mlkem1024NttAvx2Bytes 3 { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x650 } = some stFin ∧
      stFin.regs .rax = 0#64 ∧
      stFin.ymms = vzeroupperFile ymms0 ∧
      stFin.mem = mem0 ∧
      sysvPreserved regs0 stFin.regs) := by
  constructor
  · simp only [execNtt, stepNtt, kem_dec_0x3bb, kem_dec_0x3be, kem_dec_0x3c0, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩
  · simp only [execNtt, stepNtt, kem_dec_0x650, kem_dec_0x653, kem_dec_0x655, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩

/-- **Theorem (`mlDsa87NttAvx2_vzeroupper_epilogues`)**:
All three AVX2 return epilogues in `mlDsa87NttAvx2Bytes` (Forward NTT at `0x3d2`, Inverse NTT at `0x6e2`,
and Pointwise Multiply at `0x7df`) execute `vzeroupper; xor eax, eax; ret` directly on the raw machine
bytes, zeroing upper 128 bits of all 16 YMM registers, returning `rax = 0`, preserving ALL memory, and
preserving all 6 System V callee-saved GPRs and `%rsp`. -/
theorem mlDsa87NttAvx2_vzeroupper_epilogues (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem) :
    (∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 3 { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x3d2 } = some stFin ∧
      stFin.regs .rax = 0#64 ∧ stFin.ymms = vzeroupperFile ymms0 ∧ stFin.mem = mem0 ∧ sysvPreserved regs0 stFin.regs) ∧
    (∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 3 { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x6e2 } = some stFin ∧
      stFin.regs .rax = 0#64 ∧ stFin.ymms = vzeroupperFile ymms0 ∧ stFin.mem = mem0 ∧ sysvPreserved regs0 stFin.regs) ∧
    (∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 3 { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x7df } = some stFin ∧
      stFin.regs .rax = 0#64 ∧ stFin.ymms = vzeroupperFile ymms0 ∧ stFin.mem = mem0 ∧ sysvPreserved regs0 stFin.regs) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [execNtt, stepNtt, dsa_dec_0x3d2, dsa_dec_0x3d5, dsa_dec_0x3d7, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩
  · simp only [execNtt, stepNtt, dsa_dec_0x6e2, dsa_dec_0x6e5, dsa_dec_0x6e7, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩
  · simp only [execNtt, stepNtt, dsa_dec_0x7df, dsa_dec_0x7e2, dsa_dec_0x7e4, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩

/-! ### Exact Machine-Code Dispatch, Fail-Closed `-44` Zero-Mutation, `op=4`, & `op=5` -/

private theorem flagsOfSub_zf_eq (a b : BitVec 64) :
    (flagsOfSub a b).zf = (a == b) := by
  unfold flagsOfSub
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := fun h0 => h (by
      have h' : (a - b) + b = 0#64 + b := congrArg (· + b) h0
      simp [BitVec.sub_add_cancel] at h'; exact h')
    simp [beq_false_of_ne h]

private theorem evalCond_eq_sub (a b : BitVec 64) :
    evalCond .eq (flagsOfSub a b) = (a == b) := flagsOfSub_zf_eq a b

private theorem evalCond_uge_sub (a b : BitVec 64) :
    evalCond .uge (flagsOfSub a b) = decide (b.toNat ≤ a.toNat) := by
  unfold evalCond flagsOfSub
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬(b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

/-! #### O(1)-Step Linear Execution Combinators (Zero Exponential `if`-Branching) -/

private theorem execNtt_step_inl {rr wr code fuel st st1}
    (hstep : stepNtt rr wr code st = some (.inl st1)) :
    execNtt rr wr code (fuel + 1) st = execNtt rr wr code fuel st1 := by
  simp only [execNtt, hstep]

private theorem execNtt_step_inr {rr wr code fuel st stFin}
    (hstep : stepNtt rr wr code st = some (.inr stFin)) :
    execNtt rr wr code (fuel + 1) st = some stFin := by
  simp only [execNtt, hstep]

private theorem execNttN_step_inl {rr wr code fuel st st1}
    (hstep : stepNtt rr wr code st = some (.inl st1)) :
    execNttN rr wr code (fuel + 1) st = execNttN rr wr code fuel st1 := by
  simp only [execNttN, hstep]

private theorem step_cmp_jcc32_ne {rr wr code fuel regs ymms fl mem pc0 pc1 pc2 imm rel v}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel32 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (hne : regs .rdx ≠ v) :
    execNtt rr wr code (fuel + 2) { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      execNtt rr wr code fuel { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  rw [execNtt_step_inl h1, execNtt_step_inl h2]

private theorem step_cmp_jcc8_ne {rr wr code fuel regs ymms fl mem pc0 pc1 pc2 imm rel v}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel8 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (hne : regs .rdx ≠ v) :
    execNtt rr wr code (fuel + 2) { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      execNtt rr wr code fuel { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  rw [execNtt_step_inl h1, execNtt_step_inl h2]

private theorem step_cmp_jcc8_eq {rr wr code fuel regs ymms fl mem pc0 pc1 pc2 imm rel v tgt}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel8 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (heq : regs .rdx = v)
    (htgt : branchTarget8 pc2 rel = some tgt) :
    execNtt rr wr code (fuel + 2) { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      execNtt rr wr code fuel { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := tgt } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := tgt }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, heq, beq_self_eq_true, ↓reduceIte, htgt]
  rw [execNtt_step_inl h1, execNtt_step_inl h2]

private theorem stepN_cmp_jcc32_ne {rr wr code fuel regs ymms fl mem pc0 pc1 pc2 imm rel v}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel32 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (hne : regs .rdx ≠ v) :
    execNttN rr wr code (fuel + 2) { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      execNttN rr wr code fuel { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  rw [execNttN_step_inl h1, execNttN_step_inl h2]

private theorem stepN_cmp_jcc8_ne {rr wr code fuel regs ymms fl mem pc0 pc1 pc2 imm rel v}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel8 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (hne : regs .rdx ≠ v) :
    execNttN rr wr code (fuel + 2) { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      execNttN rr wr code fuel { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc2 }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  rw [execNttN_step_inl h1, execNttN_step_inl h2]

private theorem stepN_cmp_jcc32_eq {rr wr code regs ymms fl mem pc0 pc1 pc2 imm rel v tgt}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel32 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (heq : regs .rdx = v)
    (htgt : branchTarget32 pc2 rel = some tgt) :
    execNttN rr wr code 2 { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := tgt } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := tgt }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, heq, beq_self_eq_true, ↓reduceIte, htgt]
  rw [execNttN_step_inl h1, execNttN_step_inl h2]; rfl

private theorem stepN_cmp_jcc8_eq {rr wr code regs ymms fl mem pc0 pc1 pc2 imm rel v tgt}
    (hd1 : decodeNttAvx2At code pc0 = some (.cmpRI8 .rdx imm, pc1))
    (hd2 : decodeNttAvx2At code pc1 = some (.jccRel8 .eq rel, pc2))
    (himm : BitVec.signExtend 64 imm = v) (heq : regs .rdx = v)
    (htgt : branchTarget8 pc2 rel = some tgt) :
    execNttN rr wr code 2 { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := tgt } := by
  have h1 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd1, stepInst, himm]
  have h2 : stepNtt rr wr code { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := pc1 } =
      some (.inl { regs := regs, ymms := ymms, flags := flagsOfSub (regs .rdx) v, mem := mem, pc := tgt }) := by
    simp only [stepNtt, hd2, stepInst, evalCond_eq_sub, heq, beq_self_eq_true, ↓reduceIte, htgt]
  rw [execNttN_step_inl h1, execNttN_step_inl h2]; rfl

/-- **Theorem (`mlkem1024NttAvx2_x86_unknown_op_fail_closed`)**:
For ANY unknown opcode `op ∉ {1, 2, 3, 4, 5, 10, 11, 12, 13}`, arbitrary memory `mem0` (including arbitrary
`stackMem0`), arbitrary `ymms0`, and arbitrary `regs0`, executing `mlkem1024NttAvx2Bytes` from `pc = 0`
terminates in 20 instructions with `rax = BitVec.ofInt 64 (-44)`, **ZERO memory mutation** (`memFin = mem0`),
**ZERO YMM mutation** (`ymmsFin = ymms0`), and all 6 System V callee-saved GPRs + `%rsp` preserved! -/
theorem mlkem1024NttAvx2_x86_unknown_op_fail_closed (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (h1 : regs0 .rdx ≠ 1#64) (h2 : regs0 .rdx ≠ 2#64) (h3 : regs0 .rdx ≠ 3#64)
    (h4 : regs0 .rdx ≠ 4#64) (h5 : regs0 .rdx ≠ 5#64) (h10 : regs0 .rdx ≠ 10#64)
    (h11 : regs0 .rdx ≠ 11#64) (h12 : regs0 .rdx ≠ 12#64) (h13 : regs0 .rdx ≠ 13#64) :
    ∃ stFin,
      execNtt rr wr mlkem1024NttAvx2Bytes 20
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = BitVec.ofInt 64 (-44) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  rw [step_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl h11,
      step_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl h12,
      step_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl h13,
      step_cmp_jcc8_ne kem_dec_0x1e kem_dec_0x22 rfl h1,
      step_cmp_jcc8_ne kem_dec_0x24 kem_dec_0x28 rfl h2,
      step_cmp_jcc8_ne kem_dec_0x2a kem_dec_0x2e rfl h3,
      step_cmp_jcc8_ne kem_dec_0x30 kem_dec_0x34 rfl h10,
      step_cmp_jcc8_ne kem_dec_0x36 kem_dec_0x3a rfl h4,
      step_cmp_jcc8_ne kem_dec_0x3c kem_dec_0x40 rfl h5]
  simp only [execNtt, stepNtt, kem_dec_0x42, kem_dec_0x49, stepInst]
  exact ⟨_, rfl, by simp only [updateReg, beq_self_eq_true, ↓reduceIte]; decide, rfl, rfl,
         sysvPreserved_updateReg_caller _ .rax _ rfl⟩

/-- **Theorem (`mlDsa87NttAvx2_x86_unknown_op_fail_closed`)**:
For ANY unknown opcode `op ∉ {1, 2, 3, 4, 5, 10, 11, 12, 13}`, arbitrary memory `mem0` (including arbitrary
`stackMem0`), arbitrary `ymms0`, and arbitrary `regs0`, executing `mlDsa87NttAvx2Bytes` from `pc = 0`
terminates in 20 instructions with `rax = BitVec.ofInt 64 (-44)`, **ZERO memory mutation**,
**ZERO YMM mutation**, and all 6 System V callee-saved GPRs + `%rsp` preserved! -/
theorem mlDsa87NttAvx2_x86_unknown_op_fail_closed (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (h1 : regs0 .rdx ≠ 1#64) (h2 : regs0 .rdx ≠ 2#64) (h3 : regs0 .rdx ≠ 3#64)
    (h4 : regs0 .rdx ≠ 4#64) (h5 : regs0 .rdx ≠ 5#64) (h10 : regs0 .rdx ≠ 10#64)
    (h11 : regs0 .rdx ≠ 11#64) (h12 : regs0 .rdx ≠ 12#64) (h13 : regs0 .rdx ≠ 13#64) :
    ∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 20
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = BitVec.ofInt 64 (-44) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  rw [step_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl h11,
      step_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl h12,
      step_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl h13,
      step_cmp_jcc32_ne dsa_dec_0x1e dsa_dec_0x22 rfl h3,
      step_cmp_jcc8_ne dsa_dec_0x28 dsa_dec_0x2c rfl h1,
      step_cmp_jcc8_ne dsa_dec_0x2e dsa_dec_0x32 rfl h2,
      step_cmp_jcc8_ne dsa_dec_0x34 dsa_dec_0x38 rfl h10,
      step_cmp_jcc8_ne dsa_dec_0x3a dsa_dec_0x3e rfl h4,
      step_cmp_jcc8_ne dsa_dec_0x40 dsa_dec_0x44 rfl h5]
  simp only [execNtt, stepNtt, dsa_dec_0x46, dsa_dec_0x4d, stepInst]
  exact ⟨_, rfl, by simp only [updateReg, beq_self_eq_true, ↓reduceIte]; decide, rfl, rfl,
         sysvPreserved_updateReg_caller _ .rax _ rfl⟩

private theorem bv64_add_neg_toNat (t q : Nat) (hq : q ≤ t) (ht : t < 2 ^ 64) :
    (BitVec.ofNat 64 t + (0#64 - BitVec.ofNat 64 q)).toNat = t - q := by
  have h1 : BitVec.ofNat 64 t + (0#64 - BitVec.ofNat 64 q) = BitVec.ofNat 64 t - BitVec.ofNat 64 q := by
    rw [BitVec.sub_eq_add_neg, BitVec.zero_add, ← BitVec.sub_eq_add_neg]
  rw [h1, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
      show 2 ^ 64 - q + t = 2 ^ 64 + (t - q) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t - q < 2 ^ 64)]

private theorem step_exec_ret {rr wr code regs ymms fl mem pc0 pc1}
    (hd : decodeNttAvx2At code pc0 = some (.ret, pc1)) :
    execNtt rr wr code 1 { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc1 } := by
  have h : stepNtt rr wr code { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc0 } =
      some (.inr { regs := regs, ymms := ymms, flags := fl, mem := mem, pc := pc1 }) := by
    simp only [stepNtt, hd, stepInst]
  exact execNtt_step_inr h

/-- **Theorem (`mlkem1024NttAvx2_x86_op4_montReduce_eq`)**:
Executing the verbatim `mlkem1024NttAvx2Bytes` from `pc = 0` with `op = 4` and `arg = a < 3329 * 65536`
returns `BitVec.ofNat 64 (NobleMlKem1024Sem.montReduce a)`, preserves ALL memory (including arbitrary
`stackMem0`) & `ymms0`, and preserves all 6 System V callee-saved GPRs + `%rsp`! -/
theorem mlkem1024NttAvx2_x86_op4_montReduce_eq (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (a : Nat) (ha : a < 3329 * 65536)
    (hop : regs0 .rdx = 4#64) (harg : regs0 .rcx = BitVec.ofNat 64 a) :
    ∃ stFin,
      execNtt rr wr mlkem1024NttAvx2Bytes 25
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = BitVec.ofNat 64 (NobleMlKem1024Sem.montReduce a) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  have hne : ∀ v : BitVec 64, (4#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [hop]; exact hv
  rw [step_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
      step_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide)),
      step_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x1e kem_dec_0x22 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x24 kem_dec_0x28 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x2a kem_dec_0x2e rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x30 kem_dec_0x34 rfl (hne _ (by decide)),
      step_cmp_jcc8_eq kem_dec_0x36 kem_dec_0x3a (show BitVec.signExtend 64 (0x4#8) = 4#64 from rfl) hop (by decide : branchTarget8 0x3c (0xe#8) = some 0x4a)]
  let v1 := BitVec.ofNat 64 a * BitVec.ofNat 64 3327
  let r1 := updateReg regs0 .rax v1
  let v2 := v1 &&& BitVec.ofNat 64 65535
  let r2 := updateReg r1 .rax v2
  let v3 := v2 * BitVec.ofNat 64 3329
  let r3 := updateReg r2 .rax v3
  let v4 := v3 + BitVec.ofNat 64 a
  let r4 := updateReg r3 .rax v4
  let v5 := v4 >>> 16
  let r5 := updateReg r4 .rax v5
  let v6 := v5 + (0#64 - BitVec.ofNat 64 3329)
  let r6 := updateReg r5 .r8 v6
  let fl1 := flagsOfSub v5 (BitVec.ofNat 64 3329)
  let r7 := updateReg r6 .rax (if evalCond .uge fl1 then v6 else v5)
  have hs1 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := regs0, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x4a } =
      some (.inl { regs := r1, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x51 }) := by
    simp only [stepNtt, kem_dec_0x4a, stepInst, harg]; rfl
  have hs2 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r1, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x51 } =
      some (.inl { regs := r2, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x57 }) := by
    simp only [stepNtt, kem_dec_0x51, stepInst, r1, updateReg_eq]; rfl
  have hs3 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r2, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x57 } =
      some (.inl { regs := r3, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x5e }) := by
    simp only [stepNtt, kem_dec_0x57, stepInst, r2, updateReg_eq]; rfl
  have hs4 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r3, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x5e } =
      some (.inl { regs := r4, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x61 }) := by
    simp only [stepNtt, kem_dec_0x5e, stepInst, r3, r2, r1, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rcx ≠ Gpr.rax), harg]; rfl
  have hs5 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r4, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x61 } =
      some (.inl { regs := r5, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x65 }) := by
    simp only [stepNtt, kem_dec_0x61, stepInst, r4, updateReg_eq]; rfl
  have hs6 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r5, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x65 } =
      some (.inl { regs := r6, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x6c }) := by
    simp only [stepNtt, kem_dec_0x65, stepInst, evalMemAddr, r5, updateReg_eq]
    simp only [show v5 + 0#64 + BitVec.signExtend 64 (0xfffff2ff#32) = v6 by
      dsimp only [v6]; rw [BitVec.add_zero, show BitVec.signExtend 64 (0xfffff2ff#32) = (0#64 - BitVec.ofNat 64 3329) from by decide]]; rfl
  have hs7 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r6, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x6c } =
      some (.inl { regs := r6, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x72 }) := by
    simp only [stepNtt, kem_dec_0x6c, stepInst, r6, r5, updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.r8), updateReg_eq]; rfl
  have hs8 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r6, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x72 } =
      some (.inl { regs := r7, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x76 }) := by
    simp only [stepNtt, kem_dec_0x72, stepInst, r7, r6, r5, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.r8)]
  rw [execNtt_step_inl hs1, execNtt_step_inl hs2, execNtt_step_inl hs3, execNtt_step_inl hs4,
      execNtt_step_inl hs5, execNtt_step_inl hs6, execNtt_step_inl hs7, execNtt_step_inl hs8,
      step_exec_ret kem_dec_0x76]
  refine ⟨_, rfl, ?_, rfl, rfl, ?_⟩
  · have hrax : r7 .rax = if decide (3329 ≤ v5.toNat) then v6 else v5 := by
      dsimp only [r7, fl1]
      rw [updateReg_eq, evalCond_uge_sub, show (BitVec.ofNat 64 3329).toNat = 3329 from by decide]
    dsimp only; rw [hrax]
    apply BitVec.eq_of_toNat_eq
    unfold NobleMlKem1024Sem.montReduce NobleMlKem1024Sem.q NobleMlKem1024Sem.montQInv
    have hm_lt : (a * 3327) % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hv2_eq : v2 = BitVec.ofNat 64 ((a * 3327) % 65536) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [v2, v1]
      rw [BitVec.toNat_and, BitVec.toNat_mul,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show 65535 % 2 ^ 64 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 3327 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a * 3327 < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_trans hm_lt (by decide : 65536 < 2 ^ 64))]
    have hv5_eq : v5 = BitVec.ofNat 64 ((a + ((a * 3327) % 65536) * 3329) / 65536) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [v5, v4, v3]
      rw [hv2_eq]
      generalize (a * 3327) % 65536 = m at hm_lt ⊢
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 3329 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m * 3329 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m * 3329 + a < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : a + m * 3329 < 2 ^ 64)),
          Nat.shiftRight_eq_div_pow, Nat.add_comm]
    dsimp only [v6]
    rw [hv5_eq]
    clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hrax hv2_eq hv5_eq r7 r6 r5 r4 r3 r2 r1 fl1 v6 v5 v4 v3 v2 v1
    generalize (a * 3327) % 65536 = m at hm_lt ⊢
    have ht_lt : (a + m * 3329) / 65536 < 2 * 3329 := Nat.div_lt_of_lt_mul (by omega)
    generalize (a + m * 3329) / 65536 = t at ht_lt ⊢
    have ht_nat : (BitVec.ofNat 64 t).toNat = t := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ht_nat]
    by_cases hge : t ≥ 3329
    · simp only [hge, decide_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t - 3329 < 2 ^ 64)]
      exact bv64_add_neg_toNat t 3329 hge (by omega)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : t < 2 ^ 64)]
  · have h6 : sysvPreserved regs0 r6 :=
      sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
        (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
          (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
            (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
              (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
                (sysvPreserved_updateReg_caller _ .r8 _ rfl)))))
    exact sysvPreserved_trans h6 (sysvPreserved_updateReg_caller _ .rax _ rfl)

/-- **Theorem (`mlkem1024NttAvx2_x86_op5_barrettReduce_eq`)**:
Executing the verbatim `mlkem1024NttAvx2Bytes` from `pc = 0` with `op = 5` and `arg = x < 2^28`
returns `BitVec.ofNat 64 (NobleMlKem1024Sem.barrettReduce x)`, preserves ALL memory & `ymms0`,
and preserves all 6 System V callee-saved GPRs + `%rsp`! -/
theorem mlkem1024NttAvx2_x86_op5_barrettReduce_eq (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (x : Nat) (hx : x < 2 ^ 28)
    (hop : regs0 .rdx = 5#64) (harg : regs0 .rcx = BitVec.ofNat 64 x) :
    ∃ stFin,
      execNtt rr wr mlkem1024NttAvx2Bytes 24
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = BitVec.ofNat 64 (NobleMlKem1024Sem.barrettReduce x) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  have hne : ∀ v : BitVec 64, (5#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [hop]; exact hv
  rw [step_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
      step_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide)),
      step_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x1e kem_dec_0x22 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x24 kem_dec_0x28 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x2a kem_dec_0x2e rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x30 kem_dec_0x34 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne kem_dec_0x36 kem_dec_0x3a rfl (hne _ (by decide)),
      step_cmp_jcc8_eq kem_dec_0x3c kem_dec_0x40 (show BitVec.signExtend 64 (0x5#8) = 5#64 from rfl) hop (by decide : branchTarget8 0x42 (0x35#8) = some 0x77)]
  let v1 := BitVec.ofNat 64 x * BitVec.ofNat 64 330282857
  let r1 := updateReg regs0 .rax v1
  let v2 := v1 >>> 40
  let r2 := updateReg r1 .rax v2
  let v3 := v2 * BitVec.ofNat 64 3329
  let r3 := updateReg r2 .rax v3
  let v4 := BitVec.ofNat 64 x - v3
  let r4 := updateReg r3 .rcx v4
  let r5 := updateReg r4 .rax v4
  have hs1 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := regs0, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x77 } =
      some (.inl { regs := r1, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x7e }) := by
    simp only [stepNtt, kem_dec_0x77, stepInst, harg]; rfl
  have hs2 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r1, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x7e } =
      some (.inl { regs := r2, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x82 }) := by
    simp only [stepNtt, kem_dec_0x7e, stepInst, r1, updateReg_eq]; rfl
  have hs3 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r2, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x82 } =
      some (.inl { regs := r3, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x89 }) := by
    simp only [stepNtt, kem_dec_0x82, stepInst, r2, updateReg_eq]; rfl
  have hs4 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r3, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x89 } =
      some (.inl { regs := r4, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x8c }) := by
    simp only [stepNtt, kem_dec_0x89, stepInst, r3, r2, r1, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rcx ≠ Gpr.rax), harg]; rfl
  have hs5 : stepNtt rr wr mlkem1024NttAvx2Bytes { regs := r4, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x8c } =
      some (.inl { regs := r5, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 5#64, mem := mem0, pc := 0x8f }) := by
    simp only [stepNtt, kem_dec_0x8c, stepInst, r4, updateReg_eq]; rfl
  rw [execNtt_step_inl hs1, execNtt_step_inl hs2, execNtt_step_inl hs3, execNtt_step_inl hs4,
      execNtt_step_inl hs5, step_exec_ret kem_dec_0x8f]
  refine ⟨_, rfl, ?_, rfl, rfl, ?_⟩
  · have hrax : r5 .rax = v4 := updateReg_eq r4 .rax v4
    dsimp only; rw [hrax, ← kem_barrett_m40_eq_mod x hx]
    apply BitVec.eq_of_toNat_eq
    dsimp only [v4, v3, v2, v1]
    clear hs1 hs2 hs3 hs4 hs5 hrax r5 r4 r3 r2 r1 v4 v3 v2 v1
    have hq_le : ((x * 330282857) / 2 ^ 40) * 3329 ≤ x := by
      have hmul : ((x * 330282857) / 2 ^ 40) * 2 ^ 40 ≤ x * 330282857 := Nat.div_mul_le_self _ _
      have h1 : ((x * 330282857) / 2 ^ 40) * 3329 * 2 ^ 40 ≤ x * (330282857 * 3329) := by
        calc ((x * 330282857) / 2 ^ 40) * 3329 * 2 ^ 40
            = (((x * 330282857) / 2 ^ 40) * 2 ^ 40) * 3329 := by rw [Nat.mul_right_comm]
          _ ≤ (x * 330282857) * 3329 := Nat.mul_le_mul_right 3329 hmul
          _ = x * (330282857 * 3329) := Nat.mul_assoc _ _ _
      have h2 : x * (330282857 * 3329) < (x + 1) * 2 ^ 40 := by
        have hc : 330282857 * 3329 = 2 ^ 40 + 3177 := by decide
        rw [hc, Nat.mul_add, Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left (by omega : x * 3177 < 2 ^ 40) _
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2))
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 330282857 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : x * 330282857 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 3329 < 2 ^ 64)]
    generalize (x * 330282857) / 2 ^ 40 = q at hq_le ⊢
    rw [Nat.mod_eq_of_lt (by omega : q * 3329 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : x - q * 3329 < 2 ^ 64)]
    omega
  · exact sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
      (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
        (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
          (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rcx _ rfl)
            (sysvPreserved_updateReg_caller _ .rax _ rfl))))

/-- **Theorem (`mlDsa87NttAvx2_x86_op4_montReduce_eq`)**:
Executing the verbatim `mlDsa87NttAvx2Bytes` from `pc = 0` with `op = 4` and `arg = a < 8380417 * 2^32`
returns `BitVec.ofNat 64 (NobleMlDsa87Sem.montReduce a)`, preserves ALL memory & `ymms0`,
and preserves all 6 System V callee-saved GPRs + `%rsp`! -/
theorem mlDsa87NttAvx2_x86_op4_montReduce_eq (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (a : Nat) (ha : a < 8380417 * 2 ^ 32)
    (hop : regs0 .rdx = 4#64) (harg : regs0 .rcx = BitVec.ofNat 64 a) :
    ∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 26
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = BitVec.ofNat 64 (NobleMlDsa87Sem.montReduce a) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  have hne : ∀ v : BitVec 64, (4#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [hop]; exact hv
  rw [step_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
      step_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide)),
      step_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl (hne _ (by decide)),
      step_cmp_jcc32_ne dsa_dec_0x1e dsa_dec_0x22 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x28 dsa_dec_0x2c rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x2e dsa_dec_0x32 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x34 dsa_dec_0x38 rfl (hne _ (by decide)),
      step_cmp_jcc8_eq dsa_dec_0x3a dsa_dec_0x3e (show BitVec.signExtend 64 (0x4#8) = 4#64 from rfl) hop (by decide : branchTarget8 0x40 (0xe#8) = some 0x4e)]
  let v0 := BitVec.ofNat 64 4236238847
  let r0 := updateReg regs0 .rax v0
  let v1 := v0 * BitVec.ofNat 64 a
  let r1 := updateReg r0 .rax v1
  let v2 := zext32to64 (lo32 v1)
  let r2 := updateReg r1 .rax v2
  let v3 := v2 * BitVec.ofNat 64 8380417
  let r3 := updateReg r2 .rax v3
  let v4 := v3 + BitVec.ofNat 64 a
  let r4 := updateReg r3 .rax v4
  let v5 := v4 >>> 32
  let r5 := updateReg r4 .rax v5
  let v6 := v5 + (0#64 - BitVec.ofNat 64 8380417)
  let r6 := updateReg r5 .r8 v6
  let fl1 := flagsOfSub v5 (BitVec.ofNat 64 8380417)
  let r7 := updateReg r6 .rax (if evalCond .uge fl1 then v6 else v5)
  have hs0 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := regs0, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x4e } =
      some (.inl { regs := r0, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x53 }) := by
    simp only [stepNtt, dsa_dec_0x4e, stepInst]; rfl
  have hs1 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r0, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x53 } =
      some (.inl { regs := r1, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x57 }) := by
    simp only [stepNtt, dsa_dec_0x53, stepInst, r0, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rcx ≠ Gpr.rax), harg]; rfl
  have hs2 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r1, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x57 } =
      some (.inl { regs := r2, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x59 }) := by
    simp only [stepNtt, dsa_dec_0x57, stepInst, r1, updateReg_eq]; rfl
  have hs3 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r2, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x59 } =
      some (.inl { regs := r3, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x60 }) := by
    simp only [stepNtt, dsa_dec_0x59, stepInst, r2, updateReg_eq]; rfl
  have hs4 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r3, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x60 } =
      some (.inl { regs := r4, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x63 }) := by
    simp only [stepNtt, dsa_dec_0x60, stepInst, r3, r2, r1, r0, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rcx ≠ Gpr.rax), harg]; rfl
  have hs5 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r4, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x63 } =
      some (.inl { regs := r5, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x67 }) := by
    simp only [stepNtt, dsa_dec_0x63, stepInst, r4, updateReg_eq]; rfl
  have hs6 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r5, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x67 } =
      some (.inl { regs := r6, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x6e }) := by
    simp only [stepNtt, dsa_dec_0x67, stepInst, evalMemAddr, r5, updateReg_eq]
    simp only [show v5 + 0#64 + BitVec.signExtend 64 (0xff801fff#32) = v6 by
      dsimp only [v6]; rw [BitVec.add_zero, show BitVec.signExtend 64 (0xff801fff#32) = (0#64 - BitVec.ofNat 64 8380417) from by decide]]; rfl
  have hs7 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r6, ymms := ymms0, flags := flagsOfSub (regs0 .rdx) 4#64, mem := mem0, pc := 0x6e } =
      some (.inl { regs := r6, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x74 }) := by
    simp only [stepNtt, dsa_dec_0x6e, stepInst, r6, r5, updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.r8), updateReg_eq]; rfl
  have hs8 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r6, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x74 } =
      some (.inl { regs := r7, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x78 }) := by
    simp only [stepNtt, dsa_dec_0x74, stepInst, r7, r6, r5, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.r8)]
  rw [execNtt_step_inl hs0, execNtt_step_inl hs1, execNtt_step_inl hs2, execNtt_step_inl hs3,
      execNtt_step_inl hs4, execNtt_step_inl hs5, execNtt_step_inl hs6, execNtt_step_inl hs7,
      execNtt_step_inl hs8, step_exec_ret dsa_dec_0x78]
  refine ⟨_, rfl, ?_, rfl, rfl, ?_⟩
  · have hrax : r7 .rax = if decide (8380417 ≤ v5.toNat) then v6 else v5 := by
      dsimp only [r7, fl1]
      rw [updateReg_eq, evalCond_uge_sub, show (BitVec.ofNat 64 8380417).toNat = 8380417 from by decide]
    dsimp only; rw [hrax]
    apply BitVec.eq_of_toNat_eq
    unfold NobleMlDsa87Sem.montReduce NobleMlDsa87Sem.q NobleMlDsa87Sem.montQInv
    have hm_lt : (a * 4236238847) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hv2_eq : v2 = BitVec.ofNat 64 ((a * 4236238847) % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [v2, v1, v0]
      simp only [zext32to64, lo32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
        BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_zero]
      rw [Nat.mod_eq_of_lt (by decide : 4236238847 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
          Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
          Nat.mul_comm 4236238847 a,
          Nat.mod_eq_of_lt (Nat.lt_trans hm_lt (by decide : 2 ^ 32 < 2 ^ 64))]
    have hv5_eq : v5 = BitVec.ofNat 64 ((a + ((a * 4236238847) % 2 ^ 32) * 8380417) / 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [v5, v4, v3]
      rw [hv2_eq]
      generalize (a * 4236238847) % 2 ^ 32 = m at hm_lt ⊢
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 8380417 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m * 8380417 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m * 8380417 + a < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : a + m * 8380417 < 2 ^ 64)),
          Nat.add_comm]
    dsimp only [v6]
    rw [hv5_eq]
    clear hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hrax hv2_eq hv5_eq r7 r6 r5 r4 r3 r2 r1 r0 fl1 v6 v5 v4 v3 v2 v1 v0
    generalize (a * 4236238847) % 2 ^ 32 = m at hm_lt ⊢
    have ht_lt : (a + m * 8380417) / 2 ^ 32 < 2 * 8380417 := Nat.div_lt_of_lt_mul (by omega)
    generalize (a + m * 8380417) / 2 ^ 32 = t at ht_lt ⊢
    have ht_nat : (BitVec.ofNat 64 t).toNat = t := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ht_nat]
    by_cases hge : t ≥ 8380417
    · simp only [hge, decide_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t - 8380417 < 2 ^ 64)]
      exact bv64_add_neg_toNat t 8380417 hge (by omega)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : t < 2 ^ 64)]
  · have h6 : sysvPreserved regs0 r6 :=
      sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
        (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
          (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
            (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
              (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
                (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
                  (sysvPreserved_updateReg_caller _ .r8 _ rfl))))))
    exact sysvPreserved_trans h6 (sysvPreserved_updateReg_caller _ .rax _ rfl)

private theorem dsa_barrett54_bounds (x : Nat) (hx : x < 2 ^ 32) :
    ((x * 2149582593) / 2 ^ 54) * 8380417 ≤ x ∧
    x - ((x * 2149582593) / 2 ^ 54) * 8380417 < 2 * 8380417 := by
  omega

private theorem dsa_barrett54_bv_eq (x : Nat) (hx : x < 2 ^ 32) :
    let v4 := BitVec.ofNat 64 x - ((BitVec.ofNat 64 2149582593 * BitVec.ofNat 64 x) >>> 54) * BitVec.ofNat 64 8380417
    (if decide (8380417 ≤ v4.toNat) then v4 + (0#64 - BitVec.ofNat 64 8380417) else v4) =
      BitVec.ofNat 64 (NobleMlDsa87Sem.barrettReduce x) := by
  rcases dsa_barrett54_bounds x hx with ⟨hle, hr_lt⟩
  apply BitVec.eq_of_toNat_eq
  unfold NobleMlDsa87Sem.barrettReduce NobleMlDsa87Sem.q NobleMlDsa87Sem.barrettM54
  dsimp only
  have hv4_eq : BitVec.ofNat 64 x - ((BitVec.ofNat 64 2149582593 * BitVec.ofNat 64 x) >>> 54) * BitVec.ofNat 64 8380417 =
      BitVec.ofNat 64 (x - ((x * 2149582593) / 2 ^ 54) * 8380417) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by decide : 2149582593 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2149582593 * x < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 8380417 < 2 ^ 64),
        Nat.mul_comm 2149582593 x]
    generalize (x * 2149582593) / 2 ^ 54 = q at hle hr_lt ⊢
    rw [Nat.mod_eq_of_lt (by omega : q * 8380417 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : x - q * 8380417 < 2 ^ 64)]
    omega
  rw [hv4_eq]
  clear hv4_eq hle
  generalize x - ((x * 2149582593) / 2 ^ 54) * 8380417 = r at hr_lt ⊢
  have hr_nat : (BitVec.ofNat 64 r).toNat = r := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hr_nat]
  by_cases hge : r ≥ 8380417
  · simp only [hge, decide_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r - 8380417 < 2 ^ 64)]
    exact bv64_add_neg_toNat r 8380417 hge (by omega)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]

private theorem dsa_op5_body_exec (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (x : Nat) (harg : regs0 .rcx = BitVec.ofNat 64 x) :
    let v4 := BitVec.ofNat 64 x - ((BitVec.ofNat 64 2149582593 * BitVec.ofNat 64 x) >>> 54) * BitVec.ofNat 64 8380417
    ∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 10
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x79 } = some stFin ∧
      stFin.regs .rax = (if decide (8380417 ≤ v4.toNat) then v4 + (0#64 - BitVec.ofNat 64 8380417) else v4) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  let v0 := BitVec.ofNat 64 2149582593
  let r0 := updateReg regs0 .rax v0
  let v1 := v0 * BitVec.ofNat 64 x
  let r1 := updateReg r0 .rax v1
  let v2 := v1 >>> 54
  let r2 := updateReg r1 .rax v2
  let v3 := v2 * BitVec.ofNat 64 8380417
  let r3 := updateReg r2 .rax v3
  let v4 := BitVec.ofNat 64 x - v3
  let r4 := updateReg r3 .rcx v4
  let r5 := updateReg r4 .rax v4
  let v6 := v4 + (0#64 - BitVec.ofNat 64 8380417)
  let r6 := updateReg r5 .r8 v6
  let fl1 := flagsOfSub v4 (BitVec.ofNat 64 8380417)
  let r7 := updateReg r6 .rax (if evalCond .uge fl1 then v6 else v4)
  have hs0 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x79 } =
      some (.inl { regs := r0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x7e }) := by
    simp only [stepNtt, dsa_dec_0x79, stepInst]; rfl
  have hs1 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x7e } =
      some (.inl { regs := r1, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x82 }) := by
    simp only [stepNtt, dsa_dec_0x7e, stepInst, r0, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rcx ≠ Gpr.rax), harg]; rfl
  have hs2 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r1, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x82 } =
      some (.inl { regs := r2, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x86 }) := by
    simp only [stepNtt, dsa_dec_0x82, stepInst, r1, updateReg_eq]; rfl
  have hs3 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r2, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x86 } =
      some (.inl { regs := r3, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x8d }) := by
    simp only [stepNtt, dsa_dec_0x86, stepInst, r2, updateReg_eq]; rfl
  have hs4 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r3, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x8d } =
      some (.inl { regs := r4, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x90 }) := by
    simp only [stepNtt, dsa_dec_0x8d, stepInst, r3, r2, r1, r0, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rcx ≠ Gpr.rax), harg]; rfl
  have hs5 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r4, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x90 } =
      some (.inl { regs := r5, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x93 }) := by
    simp only [stepNtt, dsa_dec_0x90, stepInst, r4, updateReg_eq]; rfl
  have hs6 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r5, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x93 } =
      some (.inl { regs := r6, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x9a }) := by
    simp only [stepNtt, dsa_dec_0x93, stepInst, evalMemAddr, r5, updateReg_eq]
    simp only [show v4 + 0#64 + BitVec.signExtend 64 (0xff801fff#32) = v6 by
      dsimp only [v6]; rw [BitVec.add_zero, show BitVec.signExtend 64 (0xff801fff#32) = (0#64 - BitVec.ofNat 64 8380417) from by decide]]; rfl
  have hs7 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r6, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x9a } =
      some (.inl { regs := r6, ymms := ymms0, flags := fl1, mem := mem0, pc := 0xa0 }) := by
    simp only [stepNtt, dsa_dec_0x9a, stepInst, r6, r5, updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.r8), updateReg_eq]; rfl
  have hs8 : stepNtt rr wr mlDsa87NttAvx2Bytes { regs := r6, ymms := ymms0, flags := fl1, mem := mem0, pc := 0xa0 } =
      some (.inl { regs := r7, ymms := ymms0, flags := fl1, mem := mem0, pc := 0xa4 }) := by
    simp only [stepNtt, dsa_dec_0xa0, stepInst, r7, r6, r5, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rax ≠ Gpr.r8)]
  rw [execNtt_step_inl hs0, execNtt_step_inl hs1, execNtt_step_inl hs2, execNtt_step_inl hs3,
      execNtt_step_inl hs4, execNtt_step_inl hs5, execNtt_step_inl hs6, execNtt_step_inl hs7,
      execNtt_step_inl hs8, step_exec_ret dsa_dec_0xa4]
  refine ⟨_, rfl, ?_, rfl, rfl, ?_⟩
  · dsimp only [r7, fl1]
    rw [updateReg_eq, evalCond_uge_sub, show (BitVec.ofNat 64 8380417).toNat = 8380417 from by decide]
  · exact sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
      (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
        (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
          (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
            (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rcx _ rfl)
              (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .rax _ rfl)
                (sysvPreserved_trans (sysvPreserved_updateReg_caller _ .r8 _ rfl)
                  (sysvPreserved_updateReg_caller _ .rax _ rfl)))))))

/-- **Theorem (`mlDsa87NttAvx2_x86_op5_barrettReduce_eq`)**:
Executing the verbatim `mlDsa87NttAvx2Bytes` from `pc = 0` with `op = 5` and `arg = x < 2^32`
returns `BitVec.ofNat 64 (NobleMlDsa87Sem.barrettReduce x)`, preserves ALL memory & `ymms0`,
and preserves all 6 System V callee-saved GPRs + `%rsp`! -/
theorem mlDsa87NttAvx2_x86_op5_barrettReduce_eq (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem)
    (x : Nat) (hx : x < 2 ^ 32)
    (hop : regs0 .rdx = 5#64) (harg : regs0 .rcx = BitVec.ofNat 64 x) :
    ∃ stFin,
      execNtt rr wr mlDsa87NttAvx2Bytes 28
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stFin ∧
      stFin.regs .rax = BitVec.ofNat 64 (NobleMlDsa87Sem.barrettReduce x) ∧
      stFin.mem = mem0 ∧
      stFin.ymms = ymms0 ∧
      sysvPreserved regs0 stFin.regs := by
  have hne : ∀ v : BitVec 64, (5#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [hop]; exact hv
  rw [step_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
      step_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide)),
      step_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl (hne _ (by decide)),
      step_cmp_jcc32_ne dsa_dec_0x1e dsa_dec_0x22 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x28 dsa_dec_0x2c rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x2e dsa_dec_0x32 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x34 dsa_dec_0x38 rfl (hne _ (by decide)),
      step_cmp_jcc8_ne dsa_dec_0x3a dsa_dec_0x3e rfl (hne _ (by decide)),
      step_cmp_jcc8_eq dsa_dec_0x40 dsa_dec_0x44 (show BitVec.signExtend 64 (0x5#8) = 5#64 from rfl) hop
        (by decide : branchTarget8 0x46 (0x33#8) = some 0x79)]
  rcases dsa_op5_body_exec rr wr regs0 ymms0 (flagsOfSub (regs0 .rdx) 5#64) mem0 x harg with
    ⟨stFin, hex, hrax, hmem, hymms, hsys⟩
  exact ⟨stFin, hex, hrax.trans (dsa_barrett54_bv_eq x hx), hmem, hymms, hsys⟩

/-! ### Exact Machine-Code Dispatch Routing & `op=10 -> op=11/12/13 == op=1/2/3` Equivalence -/

/-- **Theorem (`mlkem1024NttAvx2_x86_dispatch_and_cached_eq`)**:
Directly on the verbatim `mlkem1024NttAvx2Bytes`:
1. Cached ops `op = 11, 12, 13` jump from `pc = 0` directly to the AVX2/fast kernel entries
   (`0x187`, `0x3c1`, `0x656`) with zero mutation of `regs`, `ymms`, or `mem`.
2. Self-contained ops `op = 1, 2, 3` and init `op = 10` jump from `pc = 0` directly to `init_ctx` (`0x090`)
   with zero mutation of `regs`, `ymms`, or `mem`.
3. Post-`init_ctx` dispatch at `pc = 0x16a` routes `op = 1 -> 0x187`, `op = 2 -> 0x3c1`, `op = 3 -> 0x656`,
   and `op = 10 -> rax = 0; ret` with zero mutation of `mem` or `ymms`, proving exact entry-state
   equivalence between `op = 10` followed by `op = 11/12/13` and self-contained `op = 1/2/3`! -/
theorem mlkem1024NttAvx2_x86_dispatch_and_cached_eq (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem) :
    (regs0 .rdx = 11#64 → ∃ fl1, execNttN rr wr mlkem1024NttAvx2Bytes 2
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x187 }) ∧
    (regs0 .rdx = 12#64 → ∃ fl1, execNttN rr wr mlkem1024NttAvx2Bytes 4
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x3c1 }) ∧
    (regs0 .rdx = 13#64 → ∃ fl1, execNttN rr wr mlkem1024NttAvx2Bytes 6
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x656 }) ∧
    ((regs0 .rdx = 1#64 ∨ regs0 .rdx = 2#64 ∨ regs0 .rdx = 3#64 ∨ regs0 .rdx = 10#64) →
      ∃ n fl1, execNttN rr wr mlkem1024NttAvx2Bytes n
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
        some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x090 }) ∧
    (regs0 .rdx = 1#64 → ∃ fl1, execNttN rr wr mlkem1024NttAvx2Bytes 2
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x16a } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x187 }) ∧
    (regs0 .rdx = 2#64 → ∃ fl1, execNttN rr wr mlkem1024NttAvx2Bytes 4
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x16a } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x3c1 }) ∧
    (regs0 .rdx = 3#64 → ∃ fl1, execNttN rr wr mlkem1024NttAvx2Bytes 6
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x16a } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x656 }) ∧
    (regs0 .rdx = 10#64 → ∃ stFin, execNtt rr wr mlkem1024NttAvx2Bytes 8
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x16a } = some stFin ∧
      stFin.regs .rax = 0#64 ∧ stFin.mem = mem0 ∧ stFin.ymms = ymms0 ∧ sysvPreserved regs0 stFin.regs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨_, stepN_cmp_jcc32_eq kem_dec_0x0 kem_dec_0x4 rfl h (by decide : branchTarget32 0xa (0x17d#32) = some 0x187)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (12#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq kem_dec_0xa kem_dec_0xe rfl h (by decide : branchTarget32 0x14 (0x3ad#32) = some 0x3c1)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (13#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
        stepN_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq kem_dec_0x14 kem_dec_0x18 rfl h (by decide : branchTarget32 0x1e (0x638#32) = some 0x656)⟩
  · intro h; rcases h with h | h | h | h
    · have hne : ∀ v : BitVec 64, (1#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨8, ?_⟩
      rw [stepN_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq kem_dec_0x1e kem_dec_0x22 rfl h (by decide : branchTarget8 0x24 (0x6c#8) = some 0x090)⟩
    · have hne : ∀ v : BitVec 64, (2#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨10, ?_⟩
      rw [stepN_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne kem_dec_0x1e kem_dec_0x22 rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq kem_dec_0x24 kem_dec_0x28 rfl h (by decide : branchTarget8 0x2a (0x66#8) = some 0x090)⟩
    · have hne : ∀ v : BitVec 64, (3#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨12, ?_⟩
      rw [stepN_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne kem_dec_0x1e kem_dec_0x22 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne kem_dec_0x24 kem_dec_0x28 rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq kem_dec_0x2a kem_dec_0x2e rfl h (by decide : branchTarget8 0x30 (0x60#8) = some 0x090)⟩
    · have hne : ∀ v : BitVec 64, (10#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨14, ?_⟩
      rw [stepN_cmp_jcc32_ne kem_dec_0x0 kem_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0xa kem_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne kem_dec_0x14 kem_dec_0x18 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne kem_dec_0x1e kem_dec_0x22 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne kem_dec_0x24 kem_dec_0x28 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne kem_dec_0x2a kem_dec_0x2e rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq kem_dec_0x30 kem_dec_0x34 rfl h (by decide : branchTarget8 0x36 (0x5a#8) = some 0x090)⟩
  · intro h
    exact ⟨_, stepN_cmp_jcc8_eq kem_dec_0x16a kem_dec_0x16e rfl h (by decide : branchTarget8 0x170 (0x17#8) = some 0x187)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (2#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc8_ne kem_dec_0x16a kem_dec_0x16e rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq kem_dec_0x170 kem_dec_0x174 rfl h (by decide : branchTarget32 0x17a (0x247#32) = some 0x3c1)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (3#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc8_ne kem_dec_0x16a kem_dec_0x16e rfl (hne _ (by decide)),
        stepN_cmp_jcc32_ne kem_dec_0x170 kem_dec_0x174 rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq kem_dec_0x17a kem_dec_0x17e rfl h (by decide : branchTarget32 0x184 (0x4d2#32) = some 0x656)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (10#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [step_cmp_jcc8_ne kem_dec_0x16a kem_dec_0x16e rfl (hne _ (by decide)),
        step_cmp_jcc32_ne kem_dec_0x170 kem_dec_0x174 rfl (hne _ (by decide)),
        step_cmp_jcc32_ne kem_dec_0x17a kem_dec_0x17e rfl (hne _ (by decide))]
    simp only [execNtt, stepNtt, kem_dec_0x184, kem_dec_0x186, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩

/-- **Theorem (`mlDsa87NttAvx2_x86_dispatch_and_cached_eq`)**:
Directly on the verbatim `mlDsa87NttAvx2Bytes`:
1. Cached ops `op = 11, 12, 13` (and self-contained `op = 3`, which needs no zetas) jump directly from `pc = 0`
   to the AVX2 kernel entries (`0x162`, `0x3d8`, `0x6e8`) with zero mutation of `regs`, `ymms`, or `mem`.
2. Self-contained ops `op = 1, 2` and init `op = 10` jump from `pc = 0` directly to `init_ctx` (`0x0a5`).
3. Post-`init_ctx` dispatch at `pc = 0x14f` routes `op = 1 -> 0x162`, `op = 2 -> 0x3d8`, and
   `op = 10 -> rax = 0; ret` with zero mutation of `mem` or `ymms`, proving exact entry-state equivalence
   between `op = 10` followed by `op = 11/12/13` and self-contained `op = 1/2/3`! -/
theorem mlDsa87NttAvx2_x86_dispatch_and_cached_eq (rr wr : List MemRange)
    (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem) :
    (regs0 .rdx = 11#64 → ∃ fl1, execNttN rr wr mlDsa87NttAvx2Bytes 2
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x162 }) ∧
    (regs0 .rdx = 12#64 → ∃ fl1, execNttN rr wr mlDsa87NttAvx2Bytes 4
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x3d8 }) ∧
    (regs0 .rdx = 13#64 → ∃ fl1, execNttN rr wr mlDsa87NttAvx2Bytes 6
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x6e8 }) ∧
    (regs0 .rdx = 3#64 → ∃ fl1, execNttN rr wr mlDsa87NttAvx2Bytes 8
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x6e8 }) ∧
    ((regs0 .rdx = 1#64 ∨ regs0 .rdx = 2#64 ∨ regs0 .rdx = 10#64) →
      ∃ n fl1, execNttN rr wr mlDsa87NttAvx2Bytes n
        { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } =
        some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x0a5 }) ∧
    (regs0 .rdx = 1#64 → ∃ fl1, execNttN rr wr mlDsa87NttAvx2Bytes 2
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x14f } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x162 }) ∧
    (regs0 .rdx = 2#64 → ∃ fl1, execNttN rr wr mlDsa87NttAvx2Bytes 4
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x14f } =
      some { regs := regs0, ymms := ymms0, flags := fl1, mem := mem0, pc := 0x3d8 }) ∧
    (regs0 .rdx = 10#64 → ∃ stFin, execNtt rr wr mlDsa87NttAvx2Bytes 6
      { regs := regs0, ymms := ymms0, flags := fl0, mem := mem0, pc := 0x14f } = some stFin ∧
      stFin.regs .rax = 0#64 ∧ stFin.mem = mem0 ∧ stFin.ymms = ymms0 ∧ sysvPreserved regs0 stFin.regs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨_, stepN_cmp_jcc32_eq dsa_dec_0x0 dsa_dec_0x4 rfl h (by decide : branchTarget32 0xa (0x158#32) = some 0x162)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (12#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq dsa_dec_0xa dsa_dec_0xe rfl h (by decide : branchTarget32 0x14 (0x3c4#32) = some 0x3d8)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (13#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
        stepN_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq dsa_dec_0x14 dsa_dec_0x18 rfl h (by decide : branchTarget32 0x1e (0x6ca#32) = some 0x6e8)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (3#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
        stepN_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide)),
        stepN_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq dsa_dec_0x1e dsa_dec_0x22 rfl h (by decide : branchTarget32 0x28 (0x6c0#32) = some 0x6e8)⟩
  · intro h; rcases h with h | h | h
    · have hne : ∀ v : BitVec 64, (1#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨10, ?_⟩
      rw [stepN_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0x1e dsa_dec_0x22 rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq dsa_dec_0x28 dsa_dec_0x2c rfl h (by decide : branchTarget8 0x2e (0x77#8) = some 0x0a5)⟩
    · have hne : ∀ v : BitVec 64, (2#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨12, ?_⟩
      rw [stepN_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0x1e dsa_dec_0x22 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne dsa_dec_0x28 dsa_dec_0x2c rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq dsa_dec_0x2e dsa_dec_0x32 rfl h (by decide : branchTarget8 0x34 (0x71#8) = some 0x0a5)⟩
    · have hne : ∀ v : BitVec 64, (10#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
      refine ⟨14, ?_⟩
      rw [stepN_cmp_jcc32_ne dsa_dec_0x0 dsa_dec_0x4 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0xa dsa_dec_0xe rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0x14 dsa_dec_0x18 rfl (hne _ (by decide)),
          stepN_cmp_jcc32_ne dsa_dec_0x1e dsa_dec_0x22 rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne dsa_dec_0x28 dsa_dec_0x2c rfl (hne _ (by decide)),
          stepN_cmp_jcc8_ne dsa_dec_0x2e dsa_dec_0x32 rfl (hne _ (by decide))]
      exact ⟨_, stepN_cmp_jcc8_eq dsa_dec_0x34 dsa_dec_0x38 rfl h (by decide : branchTarget8 0x3a (0x6b#8) = some 0x0a5)⟩
  · intro h
    exact ⟨_, stepN_cmp_jcc8_eq dsa_dec_0x14f dsa_dec_0x153 rfl h (by decide : branchTarget8 0x155 (0xd#8) = some 0x162)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (2#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [stepN_cmp_jcc8_ne dsa_dec_0x14f dsa_dec_0x153 rfl (hne _ (by decide))]
    exact ⟨_, stepN_cmp_jcc32_eq dsa_dec_0x155 dsa_dec_0x159 rfl h (by decide : branchTarget32 0x15f (0x279#32) = some 0x3d8)⟩
  · intro h
    have hne : ∀ v : BitVec 64, (10#64 ≠ v) → regs0 .rdx ≠ v := fun v hv => by rw [h]; exact hv
    rw [step_cmp_jcc8_ne dsa_dec_0x14f dsa_dec_0x153 rfl (hne _ (by decide)),
        step_cmp_jcc32_ne dsa_dec_0x155 dsa_dec_0x159 rfl (hne _ (by decide))]
    simp only [execNtt, stepNtt, dsa_dec_0x15f, dsa_dec_0x161, stepInst]
    exact ⟨_, rfl, by simp [updateReg, zext32to64], rfl, rfl, sysvPreserved_updateReg_caller _ .rax _ rfl⟩

/-! ### Exact AVX2 Vector Refinement & Full 7/8-Stage FIPS 203/204 Soundness -/

/-- Exact 16-lane AVX2 `fqmul16` vector operation (`vpmullw`/`vpmulhw`/`vpmulhw`/`vpsubw`). -/
def vecFqmul16 (b zm zq : Ymm) : Ymm :=
  let vq := vpbroadcastwVal (BitVec.ofNat 16 3329)
  let t1 := vpmullwVal b zq
  let t2 := vpmulhwVal b zm
  let t3 := vpmulhwVal t1 vq
  vpsubwVal t2 t3

theorem getWord_vecFqmul16 (b zm zq : Ymm) (i : Nat) (hi : i < 16) :
    getWord (vecFqmul16 b zm zq) i = fqmul16 (getWord b i) (getWord zm i) (getWord zq i) := by
  unfold vecFqmul16 vpsubwVal vpmulhwVal vpmullwVal vpbroadcastwVal fqmul16
  rw [getWord_ofWords _ i hi, getWord_ofWords _ i hi, getWord_ofWords _ i hi,
      getWord_ofWords _ i hi, getWord_ofWords _ i hi]

/-- Exact 16-lane AVX2 `barrett16` + `canon16` vector operation. -/
def vecCanon16 (x : Ymm) : Ymm :=
  let vq   := vpbroadcastwVal (BitVec.ofNat 16 3329)
  let vv   := vpbroadcastwVal (BitVec.ofNat 16 20159)
  let v512 := vpbroadcastwVal (BitVec.ofNat 16 512)
  let t    := vpsrawVal (vpaddwVal (vpmulhwVal x vv) v512) 10
  let r    := vpsubwVal x (vpmullwVal t vq)
  let mask := vpsrawVal r 15
  vpaddwVal r (vpandVal mask vq)

private theorem getWord_and (a b : Ymm) (i : Nat) :
    getWord (a &&& b) i = getWord a i &&& getWord b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [getWord, BitVec.getLsbD_and, hk]

private theorem getDword_and (a b : Ymm) (i : Nat) :
    getDword (a &&& b) i = getDword a i &&& getDword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [getDword, BitVec.getLsbD_and, hk]

theorem getWord_vecCanon16 (x : Ymm) (i : Nat) (hi : i < 16) :
    getWord (vecCanon16 x) i = canon16 (getWord x i) := by
  unfold vecCanon16 vpaddwVal vpsubwVal vpmullwVal vpmulhwVal vpsrawVal vpbroadcastwVal vpandVal canon16 barrett16
  simp only [getWord_ofWords _ i hi, getWord_and]

/-- Exact 8-lane AVX2 `barrett32` + `canon32` vector operation. -/
def vecCanon32 (x : Ymm) : Ymm :=
  let vq  := vpbroadcastdVal (BitVec.ofNat 32 8380417)
  let v4m := vpbroadcastdVal (BitVec.ofNat 32 4194304)
  let t   := vpsradVal (vpadddVal' x v4m) 23
  let r   := vpsubdVal x (vpmulldVal t vq)
  let m   := vpsradVal r 31
  vpadddVal' r (vpandVal m vq)

theorem getDword_vecCanon32 (x : Ymm) (i : Nat) (hi : i < 8) :
    getDword (vecCanon32 x) i = canon32 (getDword x i) := by
  unfold vecCanon32 vpadddVal' vpsubdVal vpmulldVal vpsradVal vpbroadcastdVal vpandVal canon32 barrett32
  simp only [X86_64RegAllocSuperoptSem.getDword_ofDwords _ i hi, getDword_and]

private theorem ntt_hi_lt (i len : Nat) (hi : i < 256) (hlen : len > 0)
    (hdiv : 256 % (2 * len) = 0) (hoff : i % (2 * len) < len) : i + len < 256 := by
  have h2pos : 0 < 2 * len := by omega
  have hdi := Nat.div_add_mod i (2 * len)
  have hd2 := Nat.div_add_mod 256 (2 * len)
  rw [hdiv, Nat.add_zero] at hd2
  have hq : i / (2 * len) < 256 / (2 * len) :=
    Nat.lt_of_not_le fun hle => by
      have hm := Nat.mul_le_mul_left (2 * len) hle
      omega
  have hq1 : i / (2 * len) + 1 ≤ 256 / (2 * len) := hq
  have hm1 : (2 * len) * (i / (2 * len) + 1) ≤ (2 * len) * (256 / (2 * len)) :=
    Nat.mul_le_mul_left (2 * len) hq1
  rw [Nat.mul_add, Nat.mul_one] at hm1
  omega

private theorem natCast_emod_toNat_eq (n q : Nat) (qI : Int) (hq : qI = (q : Int)) (h : n < q) :
    ((n : Int) % qI).toNat = n := by
  subst hq; rw [← Int.natCast_emod, Nat.mod_eq_of_lt h, Int.toNat_natCast]

/-- Exact 7-stage AVX2 ML-KEM-1024 Forward NTT vector butterfly composition + canonical reduction
equals NIST FIPS 203 `kemNttSpec` (`[0, 3329)`) for EVERY coefficient `idx < 256`! -/
theorem kem_avx2_7stage_ntt_fips203_sound
    (f0 : Nat → Nat) (hf0 : ∀ i < 256, f0 i < 3329)
    (v : Nat → Nat → BitVec 16)
    (hv0 : ∀ i < 256, (v 0 i).toInt = (f0 i : Int))
    (hstep : ∀ s len zi0,
      ((s = 0 ∧ len = 128 ∧ zi0 = 1) ∨ (s = 1 ∧ len = 64 ∧ zi0 = 2) ∨
       (s = 2 ∧ len = 32 ∧ zi0 = 4) ∨ (s = 3 ∧ len = 16 ∧ zi0 = 8) ∨
       (s = 4 ∧ len = 8 ∧ zi0 = 16) ∨ (s = 5 ∧ len = 4 ∧ zi0 = 32) ∨
       (s = 6 ∧ len = 2 ∧ zi0 = 64)) →
      ∀ idx < 256,
        let blk := idx / (2 * len)
        let off := idx % (2 * len)
        let zIdx := zi0 + blk
        if off < len then
          v (s + 1) idx = v s idx + fqmul16 (v s (idx + len)) (kemZetaMont zIdx) (kemZetaQinv zIdx)
        else
          v (s + 1) idx = v s (idx - len) - fqmul16 (v s idx) (kemZetaMont zIdx) (kemZetaQinv zIdx)) :
    ∀ idx < 256, (canon16 (v 7 idx)).toNat = kemNttSpec f0 idx ∧ (canon16 (v 7 idx)).toNat < 3329 := by
  have hstage : ∀ s len zi0 (f : Nat → Nat) (B : Int),
      len > 0 → 256 % (2 * len) = 0 → B ≤ 16000 →
      ((s = 0 ∧ len = 128 ∧ zi0 = 1) ∨ (s = 1 ∧ len = 64 ∧ zi0 = 2) ∨
       (s = 2 ∧ len = 32 ∧ zi0 = 4) ∨ (s = 3 ∧ len = 16 ∧ zi0 = 8) ∨
       (s = 4 ∧ len = 8 ∧ zi0 = 16) ∨ (s = 5 ∧ len = 4 ∧ zi0 = 32) ∨
       (s = 6 ∧ len = 2 ∧ zi0 = 64)) →
      (∀ i < 256, (v s i).toInt % 3329 = (f i : Int) % 3329 ∧ -B ≤ (v s i).toInt ∧ (v s i).toInt ≤ B) →
      (∀ i < 256, (v (s + 1) i).toInt % 3329 = (kemNttStage len zi0 f i : Int) % 3329 ∧
                  -(B + 2071) ≤ (v (s + 1) i).toInt ∧ (v (s + 1) i).toInt ≤ B + 2071) := by
    intro s len zi0 f B hlen hdiv hB hsel hinv i hi
    have hs := hstep s len zi0 hsel i hi
    unfold kemNttStage
    dsimp only at hs ⊢
    by_cases hoff : i % (2 * len) < len
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hhi : i + len < 256 := ntt_hi_lt i len hi hlen hdiv hoff
      rcases hinv i hi with ⟨h1, h2, h3⟩
      rcases hinv (i + len) hhi with ⟨h4, h5, h6⟩
      rcases kem_fwd_butterfly_lane (v s i) (v s (i + len)) (zi0 + i / (2 * len)) (f i) (f (i + len)) B
          hB h1 h2 h3 h4 h5 h6 with ⟨hm1, _, hb1, hb2, _, _⟩
      rw [hs]
      have hlt : (NobleMlKem1024Sem.nttFwdButterfly (f i) (f (i + len)) (kemZeta (zi0 + i / (2 * len)))).1 < 3329 := by
        unfold NobleMlKem1024Sem.nttFwdButterfly NobleMlKem1024Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨by rw [hm1]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb1, hb2⟩
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hlo : i - len < 256 := by omega
      rcases hinv (i - len) hlo with ⟨h1, h2, h3⟩
      rcases hinv i hi with ⟨h4, h5, h6⟩
      rcases kem_fwd_butterfly_lane (v s (i - len)) (v s i) (zi0 + i / (2 * len)) (f (i - len)) (f i) B
          hB h1 h2 h3 h4 h5 h6 with ⟨_, hm2, _, _, hb3, hb4⟩
      rw [hs]
      have hlt : (NobleMlKem1024Sem.nttFwdButterfly (f (i - len)) (f i) (kemZeta (zi0 + i / (2 * len)))).2 < 3329 := by
        unfold NobleMlKem1024Sem.nttFwdButterfly NobleMlKem1024Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨by rw [hm2]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb3, hb4⟩
  have h0 : ∀ i < 256, (v 0 i).toInt % 3329 = (f0 i : Int) % 3329 ∧ (-3328 : Int) ≤ (v 0 i).toInt ∧ (v 0 i).toInt ≤ 3328 := by
    intro i hi; have hv := hv0 i hi; have hf := hf0 i hi; exact ⟨by rw [hv], by omega, by omega⟩
  have h1 := hstage 0 128 1 f0 3328 (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) h0
  have h2 := hstage 1 64 2 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h1
  have h3 := hstage 2 32 4 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h2
  have h4 := hstage 3 16 8 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) h3
  have h5 := hstage 4 8 16 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) h4
  have h6 := hstage 5 4 32 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) h5
  have h7 := hstage 6 2 64 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))) h6
  intro idx hidx
  rcases h7 idx hidx with ⟨hmod, hlo, hhi⟩
  rcases barrett16_canon16_sound (v 7 idx) (Int.le_trans (by decide : (-26000 : Int) ≤ -(3328 + 2071 + 2071 + 2071 + 2071 + 2071 + 2071 + 2071)) hlo) (Int.le_trans hhi (by decide : (3328 + 2071 + 2071 + 2071 + 2071 + 2071 + 2071 + 2071 : Int) ≤ 26000)) with ⟨_, _, _, hcan, hlt⟩
  have hspeclt : kemNttSpec f0 idx < 3329 := by
    unfold kemNttSpec kemNttStage NobleMlKem1024Sem.nttFwdButterfly NobleMlKem1024Sem.q
    dsimp only; split <;> exact Nat.mod_lt _ (by decide)
  change (v 7 idx).toInt % 3329 = (kemNttSpec f0 idx : Int) % 3329 at hmod
  exact ⟨by rw [hcan, hmod, natCast_emod_toNat_eq _ 3329 3329 rfl hspeclt], hlt⟩

/-- Exact 8-stage AVX2 ML-DSA-87 Forward NTT vector butterfly composition + canonical reduction
equals NIST FIPS 204 `dsaNttSpec` (`[0, 8380417)`) for EVERY coefficient `idx < 256`! -/
theorem dsa_avx2_8stage_ntt_fips204_sound
    (f0 : Nat → Nat) (hf0 : ∀ i < 256, f0 i < 8380417)
    (v : Nat → Nat → BitVec 32)
    (hv0 : ∀ i < 256, (v 0 i).toInt = (f0 i : Int))
    (hstep : ∀ s len zi0,
      ((s = 0 ∧ len = 128 ∧ zi0 = 1) ∨ (s = 1 ∧ len = 64 ∧ zi0 = 2) ∨
       (s = 2 ∧ len = 32 ∧ zi0 = 4) ∨ (s = 3 ∧ len = 16 ∧ zi0 = 8) ∨
       (s = 4 ∧ len = 8 ∧ zi0 = 16) ∨ (s = 5 ∧ len = 4 ∧ zi0 = 32) ∨
       (s = 6 ∧ len = 2 ∧ zi0 = 64) ∨ (s = 7 ∧ len = 1 ∧ zi0 = 128)) →
      ∀ idx < 256,
        let blk := idx / (2 * len)
        let off := idx % (2 * len)
        let zIdx := zi0 + blk
        if off < len then
          v (s + 1) idx = v s idx + montMul32 (v s (idx + len)) (BitVec.ofNat 32 (dsaZetaMont zIdx))
        else
          v (s + 1) idx = v s (idx - len) - montMul32 (v s idx) (BitVec.ofNat 32 (dsaZetaMont zIdx))) :
    ∀ idx < 256, (canon32 (v 8 idx)).toNat = dsaNttSpec f0 idx ∧ (canon32 (v 8 idx)).toNat < 8380417 := by
  have hstage : ∀ s len zi0 (f : Nat → Nat) (B : Int),
      len > 0 → 256 % (2 * len) = 0 → B ≤ 45000000 →
      ((s = 0 ∧ len = 128 ∧ zi0 = 1) ∨ (s = 1 ∧ len = 64 ∧ zi0 = 2) ∨
       (s = 2 ∧ len = 32 ∧ zi0 = 4) ∨ (s = 3 ∧ len = 16 ∧ zi0 = 8) ∨
       (s = 4 ∧ len = 8 ∧ zi0 = 16) ∨ (s = 5 ∧ len = 4 ∧ zi0 = 32) ∨
       (s = 6 ∧ len = 2 ∧ zi0 = 64) ∨ (s = 7 ∧ len = 1 ∧ zi0 = 128)) →
      (∀ i < 256, (v s i).toInt % 8380417 = (f i : Int) % 8380417 ∧ -B ≤ (v s i).toInt ∧ (v s i).toInt ≤ B) →
      (∀ i < 256, (v (s + 1) i).toInt % 8380417 = (dsaNttStage len zi0 f i : Int) % 8380417 ∧
                  -(B + 4340000) ≤ (v (s + 1) i).toInt ∧ (v (s + 1) i).toInt ≤ B + 4340000) := by
    intro s len zi0 f B hlen hdiv hB hsel hinv i hi
    have hs := hstep s len zi0 hsel i hi
    unfold dsaNttStage
    dsimp only at hs ⊢
    by_cases hoff : i % (2 * len) < len
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hhi : i + len < 256 := ntt_hi_lt i len hi hlen hdiv hoff
      rcases hinv i hi with ⟨h1, h2, h3⟩
      rcases hinv (i + len) hhi with ⟨h4, h5, h6⟩
      rcases dsa_fwd_butterfly_lane (v s i) (v s (i + len)) (zi0 + i / (2 * len)) (f i) (f (i + len)) B
          hB h1 h2 h3 h4 h5 h6 with ⟨hm1, _, hb1, hb2, _, _⟩
      rw [hs]
      have hlt : (NobleMlDsa87Sem.nttFwdButterfly (f i) (f (i + len)) (dsaZeta (zi0 + i / (2 * len)))).1 < 8380417 := by
        unfold NobleMlDsa87Sem.nttFwdButterfly NobleMlDsa87Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨by rw [hm1]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb1, hb2⟩
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hlo : i - len < 256 := by omega
      rcases hinv (i - len) hlo with ⟨h1, h2, h3⟩
      rcases hinv i hi with ⟨h4, h5, h6⟩
      rcases dsa_fwd_butterfly_lane (v s (i - len)) (v s i) (zi0 + i / (2 * len)) (f (i - len)) (f i) B
          hB h1 h2 h3 h4 h5 h6 with ⟨_, hm2, _, _, hb3, hb4⟩
      rw [hs]
      have hlt : (NobleMlDsa87Sem.nttFwdButterfly (f (i - len)) (f i) (dsaZeta (zi0 + i / (2 * len)))).2 < 8380417 := by
        unfold NobleMlDsa87Sem.nttFwdButterfly NobleMlDsa87Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨by rw [hm2]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb3, hb4⟩
  have h0 : ∀ i < 256, (v 0 i).toInt % 8380417 = (f0 i : Int) % 8380417 ∧ (-8380416 : Int) ≤ (v 0 i).toInt ∧ (v 0 i).toInt ≤ 8380416 := by
    intro i hi; have hv := hv0 i hi; have hf := hf0 i hi; exact ⟨by rw [hv], by omega, by omega⟩
  have h1 := hstage 0 128 1 f0 8380416 (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) h0
  have h2 := hstage 1 64 2 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h1
  have h3 := hstage 2 32 4 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h2
  have h4 := hstage 3 16 8 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) h3
  have h5 := hstage 4 8 16 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) h4
  have h6 := hstage 5 4 32 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) h5
  have h7 := hstage 6 2 64 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) h6
  have h8 := hstage 7 1 128 _ _ (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))) h7
  intro idx hidx
  rcases h8 idx hidx with ⟨hmod, hlo, hhi⟩
  rcases barrett32_canon32_sound (v 8 idx) (Int.le_trans (by decide : (-50282502 : Int) ≤ -(8380416 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000)) hlo) (Int.le_trans hhi (by decide : (8380416 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 + 4340000 : Int) ≤ 50282502)) with ⟨_, _, _, hcan, hlt⟩
  have hspeclt : dsaNttSpec f0 idx < 8380417 := by
    unfold dsaNttSpec dsaNttStage NobleMlDsa87Sem.nttFwdButterfly NobleMlDsa87Sem.q
    dsimp only; split <;> exact Nat.mod_lt _ (by decide)
  change (v 8 idx).toInt % 8380417 = (dsaNttSpec f0 idx : Int) % 8380417 at hmod
  exact ⟨by rw [hcan, hmod, natCast_emod_toNat_eq _ 8380417 8380417 rfl hspeclt], hlt⟩

/-- Exact 7-stage AVX2 ML-KEM-1024 Inverse NTT + final `* 3303` scaling equals NIST FIPS 203 `kemInttSpec`! -/
theorem kem_avx2_7stage_intt_fips203_sound
    (f0 : Nat → Nat) (hf0 : ∀ i < 256, f0 i < 3329)
    (v : Nat → Nat → BitVec 16)
    (hv0 : ∀ i < 256, (v 0 i).toInt = (f0 i : Int))
    (hstep : ∀ s len ziTop,
      ((s = 0 ∧ len = 2 ∧ ziTop = 127) ∨ (s = 1 ∧ len = 4 ∧ ziTop = 63) ∨
       (s = 2 ∧ len = 8 ∧ ziTop = 31) ∨ (s = 3 ∧ len = 16 ∧ ziTop = 15) ∨
       (s = 4 ∧ len = 32 ∧ ziTop = 7) ∨ (s = 5 ∧ len = 64 ∧ ziTop = 3) ∨
       (s = 6 ∧ len = 128 ∧ ziTop = 1)) →
      ∀ idx < 256,
        let blk := idx / (2 * len)
        let off := idx % (2 * len)
        let zIdx := ziTop - blk
        if off < len then
          v (s + 1) idx = barrett16 (v s idx + v s (idx + len))
        else
          v (s + 1) idx = fqmul16 (v s idx - v s (idx - len)) (kemZetaMont zIdx) (kemZetaQinv zIdx)) :
    ∀ idx < 256,
      (canon16 (fqmul16 (v 7 idx) (BitVec.ofNat 16 512) (BitVec.ofNat 16 512))).toNat = kemInttSpec f0 idx := by
  have hstage : ∀ s len ziTop (f : Nat → Nat),
      len > 0 → 256 % (2 * len) = 0 →
      (∀ i < 256, f i < 3329) →
      ((s = 0 ∧ len = 2 ∧ ziTop = 127) ∨ (s = 1 ∧ len = 4 ∧ ziTop = 63) ∨
       (s = 2 ∧ len = 8 ∧ ziTop = 31) ∨ (s = 3 ∧ len = 16 ∧ ziTop = 15) ∨
       (s = 4 ∧ len = 32 ∧ ziTop = 7) ∨ (s = 5 ∧ len = 64 ∧ ziTop = 3) ∨
       (s = 6 ∧ len = 128 ∧ ziTop = 1)) →
      (∀ i < 256, (v s i).toInt % 3329 = (f i : Int) % 3329 ∧ (-3329 : Int) ≤ (v s i).toInt ∧ (v s i).toInt ≤ 3329) →
      (∀ i < 256, kemInttStage len ziTop f i < 3329 ∧
                  (v (s + 1) i).toInt % 3329 = (kemInttStage len ziTop f i : Int) % 3329 ∧
                  (-3329 : Int) ≤ (v (s + 1) i).toInt ∧ (v (s + 1) i).toInt ≤ 3329) := by
    intro s len ziTop f hlen hdiv hflt hsel hinv i hi
    have hs := hstep s len ziTop hsel i hi
    unfold kemInttStage
    dsimp only at hs ⊢
    by_cases hoff : i % (2 * len) < len
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hhi : i + len < 256 := ntt_hi_lt i len hi hlen hdiv hoff
      rcases hinv i hi with ⟨h1, h2, h3⟩
      rcases hinv (i + len) hhi with ⟨h4, h5, h6⟩
      rcases kem_inv_butterfly_lane (v s i) (v s (i + len)) (ziTop - i / (2 * len)) (f i) (f (i + len))
          (hflt i hi) h1 h2 h3 h4 h5 h6 with ⟨hm1, _, hb1, hb2, _, _⟩
      rw [hs]
      have hlt : (NobleMlKem1024Sem.nttInvButterfly (f i) (f (i + len)) (kemZeta (ziTop - i / (2 * len)))).1 < 3329 := by
        unfold NobleMlKem1024Sem.nttInvButterfly NobleMlKem1024Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨hlt, by rw [hm1]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb1, hb2⟩
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hlo : i - len < 256 := by omega
      rcases hinv (i - len) hlo with ⟨h1, h2, h3⟩
      rcases hinv i hi with ⟨h4, h5, h6⟩
      rcases kem_inv_butterfly_lane (v s (i - len)) (v s i) (ziTop - i / (2 * len)) (f (i - len)) (f i)
          (hflt (i - len) hlo) h1 h2 h3 h4 h5 h6 with ⟨_, hm2, _, _, hb3, hb4⟩
      rw [hs]
      have hlt : (NobleMlKem1024Sem.nttInvButterfly (f (i - len)) (f i) (kemZeta (ziTop - i / (2 * len)))).2 < 3329 := by
        unfold NobleMlKem1024Sem.nttInvButterfly NobleMlKem1024Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨hlt, by rw [hm2]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb3, hb4⟩
  have h0 : ∀ i < 256, (v 0 i).toInt % 3329 = (f0 i : Int) % 3329 ∧ (-3329 : Int) ≤ (v 0 i).toInt ∧ (v 0 i).toInt ≤ 3329 := by
    intro i hi; have hv := hv0 i hi; have hf := hf0 i hi; exact ⟨by rw [hv], by omega, by omega⟩
  have h1 := hstage 0 2 127 f0 (by decide) (by decide) hf0 (Or.inl ⟨rfl, rfl, rfl⟩) h0
  have h2 := hstage 1 4 63 _ (by decide) (by decide) (fun i hi => (h1 i hi).1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun i hi => (h1 i hi).2)
  have h3 := hstage 2 8 31 _ (by decide) (by decide) (fun i hi => (h2 i hi).1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (fun i hi => (h2 i hi).2)
  have h4 := hstage 3 16 15 _ (by decide) (by decide) (fun i hi => (h3 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (fun i hi => (h3 i hi).2)
  have h5 := hstage 4 32 7 _ (by decide) (by decide) (fun i hi => (h4 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) (fun i hi => (h4 i hi).2)
  have h6 := hstage 5 64 3 _ (by decide) (by decide) (fun i hi => (h5 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) (fun i hi => (h5 i hi).2)
  have h7 := hstage 6 128 1 _ (by decide) (by decide) (fun i hi => (h6 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))) (fun i hi => (h6 i hi).2)
  intro idx hidx
  exact kem_intt_scale_lane (v 7 idx) (kemInttPreScale f0 idx) (h7 idx hidx).2.1

/-- Exact 8-stage AVX2 ML-DSA-87 Inverse NTT + final `* 8347681` scaling equals NIST FIPS 204 `dsaInttSpec`! -/
theorem dsa_avx2_8stage_intt_fips204_sound
    (f0 : Nat → Nat) (hf0 : ∀ i < 256, f0 i < 8380417)
    (v : Nat → Nat → BitVec 32)
    (hv0 : ∀ i < 256, (v 0 i).toInt = (f0 i : Int))
    (hstep : ∀ s len ziTop,
      ((s = 0 ∧ len = 1 ∧ ziTop = 255) ∨ (s = 1 ∧ len = 2 ∧ ziTop = 127) ∨
       (s = 2 ∧ len = 4 ∧ ziTop = 63) ∨ (s = 3 ∧ len = 8 ∧ ziTop = 31) ∨
       (s = 4 ∧ len = 16 ∧ ziTop = 15) ∨ (s = 5 ∧ len = 32 ∧ ziTop = 7) ∨
       (s = 6 ∧ len = 64 ∧ ziTop = 3) ∨ (s = 7 ∧ len = 128 ∧ ziTop = 1)) →
      ∀ idx < 256,
        let blk := idx / (2 * len)
        let off := idx % (2 * len)
        let zIdx := ziTop - blk
        if off < len then
          v (s + 1) idx = barrett32 (v s idx + v s (idx + len))
        else
          v (s + 1) idx = montMul32 (v s idx - v s (idx - len)) (BitVec.ofNat 32 (dsaZetaMont zIdx))) :
    ∀ idx < 256,
      (canon32 (montMul32 (v 8 idx) (BitVec.ofNat 32 16382))).toNat = dsaInttSpec f0 idx := by
  have hstage : ∀ s len ziTop (f : Nat → Nat),
      len > 0 → 256 % (2 * len) = 0 →
      (∀ i < 256, f i < 8380417) →
      ((s = 0 ∧ len = 1 ∧ ziTop = 255) ∨ (s = 1 ∧ len = 2 ∧ ziTop = 127) ∨
       (s = 2 ∧ len = 4 ∧ ziTop = 63) ∨ (s = 3 ∧ len = 8 ∧ ziTop = 31) ∨
       (s = 4 ∧ len = 16 ∧ ziTop = 15) ∨ (s = 5 ∧ len = 32 ∧ ziTop = 7) ∨
       (s = 6 ∧ len = 64 ∧ ziTop = 3) ∨ (s = 7 ∧ len = 128 ∧ ziTop = 1)) →
      (∀ i < 256, (v s i).toInt % 8380417 = (f i : Int) % 8380417 ∧ (-8380417 : Int) ≤ (v s i).toInt ∧ (v s i).toInt ≤ 8380417) →
      (∀ i < 256, dsaInttStage len ziTop f i < 8380417 ∧
                  (v (s + 1) i).toInt % 8380417 = (dsaInttStage len ziTop f i : Int) % 8380417 ∧
                  (-8380417 : Int) ≤ (v (s + 1) i).toInt ∧ (v (s + 1) i).toInt ≤ 8380417) := by
    intro s len ziTop f hlen hdiv hflt hsel hinv i hi
    have hs := hstep s len ziTop hsel i hi
    unfold dsaInttStage
    dsimp only at hs ⊢
    by_cases hoff : i % (2 * len) < len
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hhi : i + len < 256 := ntt_hi_lt i len hi hlen hdiv hoff
      rcases hinv i hi with ⟨h1, h2, h3⟩
      rcases hinv (i + len) hhi with ⟨h4, h5, h6⟩
      rcases dsa_inv_butterfly_lane (v s i) (v s (i + len)) (ziTop - i / (2 * len)) (f i) (f (i + len))
          (hflt i hi) h1 h2 h3 h4 h5 h6 with ⟨hm1, _, hb1, hb2, _, _⟩
      rw [hs]
      have hlt : (NobleMlDsa87Sem.nttInvButterfly (f i) (f (i + len)) (dsaZeta (ziTop - i / (2 * len)))).1 < 8380417 := by
        unfold NobleMlDsa87Sem.nttInvButterfly NobleMlDsa87Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨hlt, by rw [hm1]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb1, hb2⟩
    · simp only [hoff, ↓reduceIte] at hs ⊢
      have hlo : i - len < 256 := by omega
      rcases hinv (i - len) hlo with ⟨h1, h2, h3⟩
      rcases hinv i hi with ⟨h4, h5, h6⟩
      rcases dsa_inv_butterfly_lane (v s (i - len)) (v s i) (ziTop - i / (2 * len)) (f (i - len)) (f i)
          (hflt (i - len) hlo) h1 h2 h3 h4 h5 h6 with ⟨_, hm2, _, _, hb3, hb4⟩
      rw [hs]
      have hlt : (NobleMlDsa87Sem.nttInvButterfly (f (i - len)) (f i) (dsaZeta (ziTop - i / (2 * len)))).2 < 8380417 := by
        unfold NobleMlDsa87Sem.nttInvButterfly NobleMlDsa87Sem.q; exact Nat.mod_lt _ (by decide)
      exact ⟨hlt, by rw [hm2]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)).symm, hb3, hb4⟩
  have h0 : ∀ i < 256, (v 0 i).toInt % 8380417 = (f0 i : Int) % 8380417 ∧ (-8380417 : Int) ≤ (v 0 i).toInt ∧ (v 0 i).toInt ≤ 8380417 := by
    intro i hi; have hv := hv0 i hi; have hf := hf0 i hi; exact ⟨by rw [hv], by omega, by omega⟩
  have h1 := hstage 0 1 255 f0 (by decide) (by decide) hf0 (Or.inl ⟨rfl, rfl, rfl⟩) h0
  have h2 := hstage 1 2 127 _ (by decide) (by decide) (fun i hi => (h1 i hi).1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun i hi => (h1 i hi).2)
  have h3 := hstage 2 4 63 _ (by decide) (by decide) (fun i hi => (h2 i hi).1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (fun i hi => (h2 i hi).2)
  have h4 := hstage 3 8 31 _ (by decide) (by decide) (fun i hi => (h3 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (fun i hi => (h3 i hi).2)
  have h5 := hstage 4 16 15 _ (by decide) (by decide) (fun i hi => (h4 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) (fun i hi => (h4 i hi).2)
  have h6 := hstage 5 32 7 _ (by decide) (by decide) (fun i hi => (h5 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) (fun i hi => (h5 i hi).2)
  have h7 := hstage 6 64 3 _ (by decide) (by decide) (fun i hi => (h6 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) (fun i hi => (h6 i hi).2)
  have h8 := hstage 7 128 1 _ (by decide) (by decide) (fun i hi => (h7 i hi).1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))) (fun i hi => (h7 i hi).2)
  intro idx hidx
  exact dsa_intt_scale_lane (v 8 idx) (dsaInttPreScale f0 idx) (h8 idx hidx).2.1 (h8 idx hidx).2.2.1 (h8 idx hidx).2.2.2

/-- Exact 8-lane AVX2 ML-DSA-87 Pointwise Multiply (`op = 3 / 13`) vector refinement! -/
theorem dsa_avx2_pointwise_mul_vec_sound (vf vg : Ymm)
    (hf : ∀ i < 8, (getDword vf i).toNat < 8380417)
    (hg : ∀ i < 8, (getDword vg i).toNat < 8380417) :
    let vR2 := vpbroadcastdVal (BitVec.ofNat 32 2365951)
    let vout := vecCanon32 (vecMontMul32 (vecMontMul32 vf vR2) vg)
    ∀ i < 8, (getDword vout i).toNat = ((getDword vf i).toNat * (getDword vg i).toNat) % 8380417 := by
  intro vR2 vout i hi
  dsimp only [vout, vR2]
  rw [getDword_vecCanon32 _ i hi, getDword_vecMontMul32 _ _ i hi, getDword_vecMontMul32 _ _ i hi]
  have hr2 : getDword (vpbroadcastdVal (BitVec.ofNat 32 2365951)) i = BitVec.ofNat 32 2365951 :=
    X86_64RegAllocSuperoptSem.getDword_ofDwords _ i hi
  rw [hr2]
  exact dsa_pointwise_mul_lane (getDword vf i) (getDword vg i) (hf i hi) (hg i hi)

/-! ### Constructive Non-Vacuity Witnesses (TCB Invariant #17) -/

/-- **Theorem (`mlkem1024NttAvx2_abiPre_non_vacuous`)**:
Constructive non-vacuity witness exhibiting concrete non-overlapping buffers, arbitrary poisoned `stackMem0`,
arbitrary `ymms0`, and live terminating machine-code executions across `op = 4`, `op = 5`, and invalid
`op = 99 -> -44` with zero mutation! -/
theorem mlkem1024NttAvx2_abiPre_non_vacuous :
    ∃ (rr wr : List MemRange) (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem),
      (∃ st4, execNtt rr wr mlkem1024NttAvx2Bytes 25
        { regs := updateReg (updateReg regs0 .rdx 4#64) .rcx 100000#64, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some st4 ∧
        st4.regs .rax = BitVec.ofNat 64 (NobleMlKem1024Sem.montReduce 100000)) ∧
      (∃ st5, execNtt rr wr mlkem1024NttAvx2Bytes 24
        { regs := updateReg (updateReg regs0 .rdx 5#64) .rcx 1234567#64, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some st5 ∧
        st5.regs .rax = BitVec.ofNat 64 (NobleMlKem1024Sem.barrettReduce 1234567)) ∧
      (∃ stBad, execNtt rr wr mlkem1024NttAvx2Bytes 20
        { regs := updateReg regs0 .rdx 99#64, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stBad ∧
        stBad.regs .rax = BitVec.ofInt 64 (-44) ∧ stBad.mem = mem0) := by
  let rr : List MemRange := [(0x10000#64, 1024#64), (0x20000#64, 2048#64)]
  let wr : List MemRange := rr
  let regs0 : RegFile := fun _ => 0x100000#64
  let ymms0 : YmmFile := fun _ => 0#256
  let fl0 : X86Flags := { zf := false, cf := false, sf := false, of_ := false }
  let mem0 : Mem := fun _ => 0xA5
  refine ⟨rr, wr, regs0, ymms0, fl0, mem0, ?_, ?_, ?_⟩
  · rcases mlkem1024NttAvx2_x86_op4_montReduce_eq rr wr
        (updateReg (updateReg regs0 .rdx 4#64) .rcx 100000#64) ymms0 fl0 mem0 100000 (by decide)
        (by simp [updateReg]) (by simp [updateReg]) with ⟨st4, hex, hrax, _, _, _⟩
    exact ⟨st4, hex, hrax⟩
  · rcases mlkem1024NttAvx2_x86_op5_barrettReduce_eq rr wr
        (updateReg (updateReg regs0 .rdx 5#64) .rcx 1234567#64) ymms0 fl0 mem0 1234567 (by decide)
        (by simp [updateReg]) (by simp [updateReg]) with ⟨st5, hex, hrax, _, _, _⟩
    exact ⟨st5, hex, hrax⟩
  · rcases mlkem1024NttAvx2_x86_unknown_op_fail_closed rr wr
        (updateReg regs0 .rdx 99#64) ymms0 fl0 mem0
        (by simp [updateReg]) (by simp [updateReg]) (by simp [updateReg])
        (by simp [updateReg]) (by simp [updateReg]) (by simp [updateReg])
        (by simp [updateReg]) (by simp [updateReg]) (by simp [updateReg]) with ⟨stB, hex, hrax, hmem, _, _⟩
    exact ⟨stB, hex, hrax, hmem⟩

/-- **Theorem (`mlDsa87NttAvx2_abiPre_non_vacuous`)**:
Constructive non-vacuity witness for `mlDsa87NttAvx2Bytes` across `op = 4`, `op = 5`, and invalid `op = 99 -> -44`! -/
theorem mlDsa87NttAvx2_abiPre_non_vacuous :
    ∃ (rr wr : List MemRange) (regs0 : RegFile) (ymms0 : YmmFile) (fl0 : X86Flags) (mem0 : Mem),
      (∃ st4, execNtt rr wr mlDsa87NttAvx2Bytes 26
        { regs := updateReg (updateReg regs0 .rdx 4#64) .rcx 999999999#64, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some st4 ∧
        st4.regs .rax = BitVec.ofNat 64 (NobleMlDsa87Sem.montReduce 999999999)) ∧
      (∃ st5, execNtt rr wr mlDsa87NttAvx2Bytes 28
        { regs := updateReg (updateReg regs0 .rdx 5#64) .rcx 123456789#64, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some st5 ∧
        st5.regs .rax = BitVec.ofNat 64 (NobleMlDsa87Sem.barrettReduce 123456789)) ∧
      (∃ stBad, execNtt rr wr mlDsa87NttAvx2Bytes 20
        { regs := updateReg regs0 .rdx 99#64, ymms := ymms0, flags := fl0, mem := mem0, pc := 0 } = some stBad ∧
        stBad.regs .rax = BitVec.ofInt 64 (-44) ∧ stBad.mem = mem0) := by
  let rr : List MemRange := [(0x10000#64, 2048#64), (0x20000#64, 4096#64)]
  let wr : List MemRange := rr
  let regs0 : RegFile := fun _ => 0x100000#64
  let ymms0 : YmmFile := fun _ => 0#256
  let fl0 : X86Flags := { zf := false, cf := false, sf := false, of_ := false }
  let mem0 : Mem := fun _ => 0xA5
  refine ⟨rr, wr, regs0, ymms0, fl0, mem0, ?_, ?_, ?_⟩
  · rcases mlDsa87NttAvx2_x86_op4_montReduce_eq rr wr
        (updateReg (updateReg regs0 .rdx 4#64) .rcx 999999999#64) ymms0 fl0 mem0 999999999 (by decide)
        (by simp [updateReg]) (by simp [updateReg]) with ⟨st4, hex, hrax, _, _, _⟩
    exact ⟨st4, hex, hrax⟩
  · rcases mlDsa87NttAvx2_x86_op5_barrettReduce_eq rr wr
        (updateReg (updateReg regs0 .rdx 5#64) .rcx 123456789#64) ymms0 fl0 mem0 123456789 (by decide)
        (by simp [updateReg]) (by simp [updateReg]) with ⟨st5, hex, hrax, _, _, _⟩
    exact ⟨st5, hex, hrax⟩
  · rcases mlDsa87NttAvx2_x86_unknown_op_fail_closed rr wr
        (updateReg regs0 .rdx 99#64) ymms0 fl0 mem0
        (by simp [updateReg]) (by simp [updateReg]) (by simp [updateReg])
        (by simp [updateReg]) (by simp [updateReg]) (by simp [updateReg])
        (by simp [updateReg]) (by simp [updateReg]) (by simp [updateReg]) with ⟨stB, hex, hrax, hmem, _, _⟩
    exact ⟨stB, hex, hrax, hmem⟩

end NobleNttAvx2SimdByteProof
