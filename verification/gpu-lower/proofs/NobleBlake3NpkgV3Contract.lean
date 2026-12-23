/-
  NobleBlake3NpkgV3Contract.lean
  ==============================
  Consumer-Owned `.npkg` v3 Code-Bound Refinement Contract for Official BLAKE3
  7-Round Compression (`tools/noble-spec-dossier/standards/blake3.standard.json`).

  Bridges the canonical standards reference specification (`NobleStandardsSpecLib.blake3CompressBytes`)
  directly to the real x86-64 SIMD operational semantics (`NobleBlake3FastByteProof.execBlake3`)
  and exports a uniform consumer predicate `Blake3Op1RefinesStd (codeChunks : List (List UInt8))`
  so ANY proved x86-64 machine-code candidate (`blake3CompressV1Chunks` 473 B AVX2,
  `blake3CompressFastChunks` 427 B AVX-512 EVEX, or future superoptimized candidates) can be
  admitted under the EXACT SAME consumer statement, `meaning_closure_blake3`, and dossier `spec_id`.

  Verification Discipline:
  - ZERO new `inductive`/`structure` declarations (lean-core-uniqueness clean).
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import NobleStandardsSpecLib
import NobleBlake3FastByteProof

namespace NobleBlake3NpkgV3Contract

open NobleMemSem
open X86_64RegAllocSem (RegFile X86Flags)
open X86_64RegAllocSuperoptSem (YmmFile)
open NobleBlake3FastByteProof

/-- Map `NobleBlake3FastByteProof.B3Cv` to `NobleStandardsSpecLib.StdBlake3Cv`. -/
def toStdCv (cv : B3Cv) : NobleStandardsSpecLib.StdBlake3Cv where
  c0 := cv.c0
  c1 := cv.c1
  c2 := cv.c2
  c3 := cv.c3
  c4 := cv.c4
  c5 := cv.c5
  c6 := cv.c6
  c7 := cv.c7

/-- Map `NobleBlake3FastByteProof.B3Words16` to `NobleStandardsSpecLib.StdBlake3Words16`. -/
def toStdWords16 (m : B3Words16) : NobleStandardsSpecLib.StdBlake3Words16 where
  w0  := m.w0;  w1  := m.w1;  w2  := m.w2;  w3  := m.w3
  w4  := m.w4;  w5  := m.w5;  w6  := m.w6;  w7  := m.w7
  w8  := m.w8;  w9  := m.w9;  w10 := m.w10; w11 := m.w11
  w12 := m.w12; w13 := m.w13; w14 := m.w14; w15 := m.w15

private theorem blake3G_eq_std (a b c d mx my : BitVec 32) :
    NobleBlake3FastByteProof.blake3G a b c d mx my =
    NobleStandardsSpecLib.blake3G a b c d mx my := rfl

private theorem toStdWords16_blake3Round (s m : B3Words16) :
    toStdWords16 (NobleBlake3FastByteProof.blake3Round s m) =
    NobleStandardsSpecLib.blake3Round (toStdWords16 s) (toStdWords16 m) := rfl

private theorem toStdWords16_blake3PermMsg (m : B3Words16) :
    toStdWords16 (NobleBlake3FastByteProof.blake3PermMsg m) =
    NobleStandardsSpecLib.blake3PermMsg (toStdWords16 m) := rfl

private theorem toStdWords16_blake3Rounds :
    ∀ (k : Nat) (s m : B3Words16),
      toStdWords16 (NobleBlake3FastByteProof.blake3Rounds k s m) =
      NobleStandardsSpecLib.blake3Rounds k (toStdWords16 s) (toStdWords16 m)
  | 0, _, _ => rfl
  | k + 1, s, m => by
    simp only [NobleBlake3FastByteProof.blake3Rounds, NobleStandardsSpecLib.blake3Rounds]
    rw [toStdWords16_blake3Rounds k]
    rfl

private theorem toStdWords16_blake3CompressSpec (cv : B3Cv) (block : B3Words16)
    (counter : BitVec 64) (blockLen flags : BitVec 32) :
    toStdWords16 (NobleBlake3FastByteProof.blake3CompressSpec cv block counter blockLen flags) =
    NobleStandardsSpecLib.blake3Compress (toStdCv cv) (toStdWords16 block) counter blockLen flags := by
  unfold NobleBlake3FastByteProof.blake3CompressSpec NobleStandardsSpecLib.blake3Compress
  dsimp only
  have h7 :
      toStdWords16 (NobleBlake3FastByteProof.blake3Rounds 7
        { w0 := cv.c0, w1 := cv.c1, w2 := cv.c2, w3 := cv.c3
          w4 := cv.c4, w5 := cv.c5, w6 := cv.c6, w7 := cv.c7
          w8 := 0x6a09e667#32, w9 := 0xbb67ae85#32, w10 := 0x3c6ef372#32, w11 := 0xa54ff53a#32
          w12 := BitVec.extractLsb' 0 32 counter, w13 := BitVec.extractLsb' 32 32 counter
          w14 := blockLen, w15 := flags } block) =
      NobleStandardsSpecLib.blake3Rounds 7
        { w0 := (toStdCv cv).c0, w1 := (toStdCv cv).c1, w2 := (toStdCv cv).c2, w3 := (toStdCv cv).c3
          w4 := (toStdCv cv).c4, w5 := (toStdCv cv).c5, w6 := (toStdCv cv).c6, w7 := (toStdCv cv).c7
          w8 := 0x6a09e667#32, w9 := 0xbb67ae85#32, w10 := 0x3c6ef372#32, w11 := 0xa54ff53a#32
          w12 := BitVec.extractLsb' 0 32 counter, w13 := BitVec.extractLsb' 32 32 counter
          w14 := blockLen, w15 := flags } (toStdWords16 block) :=
    toStdWords16_blake3Rounds 7 _ block
  rw [← h7]
  rfl

/-- Exact definitional equivalence between `NobleBlake3FastByteProof.blake3CompressSpecBytes`
    and the canonical standards library specification `NobleStandardsSpecLib.blake3CompressBytes`. -/
theorem blake3CompressSpecBytes_eq_std (cv : B3Cv) (block : B3Words16)
    (counter : BitVec 64) (blockLen flags : BitVec 32) :
    NobleBlake3FastByteProof.blake3CompressSpecBytes cv block counter blockLen flags =
    NobleStandardsSpecLib.blake3CompressBytes (toStdCv cv) (toStdWords16 block) counter blockLen flags := by
  unfold NobleBlake3FastByteProof.blake3CompressSpecBytes
    NobleBlake3FastByteProof.b3Words16FullBytes
    NobleBlake3FastByteProof.b3Words16CvBytes
    NobleStandardsSpecLib.blake3CompressBytes
  rw [← toStdWords16_blake3CompressSpec]
  rfl

/-- Consumer-owned `.npkg` v3 code-bound specification predicate for `noble_blake3_compress`:
    any x86-64 machine-code image `codeChunks : List (List UInt8)` satisfies this predicate iff,
    for ALL arbitrary `cv`, `block`, `counter`, `blockLen`, `flags`, `regs0`, `ymms0`, `flags0`,
    `heapMem0`, and arbitrary uninitialized `stackMem0`:
    1. Executing `codeChunks.flatten` under `execBlake3` terminates with bounded fuel.
    2. Returns `rax = 64`.
    3. Writes the EXACT 64-byte `NobleStandardsSpecLib.blake3CompressBytes` output to `io[64..128)`.
    4. Preserves all memory outside `io[64..128)` (`memFramePreserved`), preserves the entire
       4 KiB caller stack window, and preserves all System V AMD64 callee-saved GPRs + `rsp`. -/
def Blake3Op1RefinesStd (codeChunks : List (List UInt8)) : Prop :=
  ∀ (ctx io rsp0 : BitVec 64), Blake3AbiPre ctx io rsp0 →
    ∀ (regs0 : RegFile) (ymms0 : YmmFile) (flags0 : X86Flags) (heapMem0 stackMem0 : Mem),
    regs0 .rdi = ctx →
    regs0 .rsi = io →
    regs0 .rdx = 1#64 →
    regs0 .rsp = rsp0 →
    let initMem := mkBlake3InitMem heapMem0 stackMem0 rsp0
    let rr : List MemRange := [(ctx, 48#64), (io, 64#64)]
    let wr : List MemRange := [(io + 64#64, 64#64)]
    let st0 : Blake3SimdState :=
      { regs := regs0, ymms := ymms0, flags := flags0, mem := initMem, pc := 0 }
    ∃ fuel : Nat, ∃ stFin : Blake3SimdState,
      execBlake3 rr wr codeChunks.flatten fuel st0 = some stFin ∧
      stFin.regs .rax = 64#64 ∧
      readMemBytes stFin.mem (io + 64#64) 64 =
        NobleStandardsSpecLib.blake3CompressBytes
          (toStdCv (readCvFromMem initMem ctx))
          (toStdWords16 (readBlockFromMem initMem io))
          (readU64 initMem (ctx + 32#64))
          (readU32 initMem (ctx + 40#64))
          (readU32 initMem (ctx + 44#64)) ∧
      memFramePreserved initMem stFin.mem wr ∧
      (∀ a : BitVec 64, inRangeB a (rsp0 - 4096#64, 4096#64) = true → stFin.mem a = stackMem0 a) ∧
      sysvCalleeSavedPreserved regs0 stFin.regs

/-- Round-1 baseline (`473 B`, `x86_64+avx2`, 468 steps, 8 B stack) satisfies `Blake3Op1RefinesStd`. -/
theorem blake3_v1_avx2_op1_refines_std :
    Blake3Op1RefinesStd NobleBlake3FastByteProof.blake3CompressV1Chunks := by
  intro ctx io rsp0 pre regs0 ymms0 flags0 heapMem0 stackMem0 hrdi hrsi hrdx hrsp
  rcases blake3CompressV1_op1_refines_spec ctx io rsp0 pre regs0 ymms0 flags0 heapMem0 stackMem0
      hrdi hrsi hrdx hrsp with ⟨stFin, hexec, hrax, hout, hfp, hstk, hcs, _hvzu⟩
  rw [blake3CompressSpecBytes_eq_std] at hout
  exact ⟨468, stFin, hexec, hrax, hout, hfp, hstk, hcs⟩

/-- Round-2 superoptimized winner (`427 B`, `x86_64+avx2+avx512f+avx512vl`, 370 steps, 8 B stack)
    satisfies the EXACT SAME `Blake3Op1RefinesStd` contract as V1. -/
theorem blake3_fast_evex_op1_refines_std :
    Blake3Op1RefinesStd NobleBlake3FastByteProof.blake3CompressFastChunks := by
  intro ctx io rsp0 pre regs0 ymms0 flags0 heapMem0 stackMem0 hrdi hrsi hrdx hrsp
  rcases blake3CompressFast_op1_refines_spec ctx io rsp0 pre regs0 ymms0 flags0 heapMem0 stackMem0
      hrdi hrsi hrdx hrsp with ⟨stFin, hexec, hrax, hout, hfp, hstk, hcs, _hvzu⟩
  rw [blake3CompressSpecBytes_eq_std] at hout
  exact ⟨370, stFin, hexec, hrax, hout, hfp, hstk, hcs⟩

end NobleBlake3NpkgV3Contract
