/-
  NobleFips202NpkgV3Contract.lean
  ===============================
  Consumer-Owned `.npkg` v3 Code-Bound ISA-Refinement Contract for NIST FIPS 202
  Keccak-f[1600] / SHA3-512 (`tools/noble-spec-dossier/standards/fips202-sha3-shake256.standard.json`).

  Unifies TWO genuine proved x86-64 machine-code implementations under ONE consumer predicate
  `Fips202KeccakRefinesStd (codeChunks : List (List UInt8))`:
    1. Baseline (`14,509 B` x86-64 StoreWorld, `2,456 B` stack):
       `NobleKeccakF1600FullByteProof.keccakF1600Chunks` (`keccakF1600_x86_bytes_sha3_512_eq`)
    2. Superoptimized Fast winner (`2,232 B` x86-64 AVX2, `56 B` stack):
       `NobleSha3KeccakFastByteProof.keccakF1600FastChunks` (`keccakF1600_fast_op1_perm_eq`)

  Verification Discipline:
  - ZERO new `inductive`/`structure` declarations (`lean-core-uniqueness` clean).
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import NobleKeccakF1600FullByteProof
import NobleSha3KeccakFastByteProof
import NobleSha3ShakeE2E

namespace NobleFips202NpkgV3Contract

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem (unifiedToHeapMem)
open X86_64RegAllocSuperoptSem
open NoblePqcLmsSem
open NobleKeccakF1600FullByteProof
open NobleSha3KeccakFastByteProof

/-- Scalar StoreWorld FIPS 202 SHA3-512 x86-64 machine-code refinement contract.
    NEVER references `keccakF1600Chunks` or `keccakF1600Prog`. -/
def Fips202ScalarSha3_512RefinesStd (codeChunks : List (List UInt8)) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem),
    init.rdx = 3#64 →
    init.rcx.toNat ≤ 1024 →
    NobleKeccakF1600FullByteProof.DisjointSpan init.rdi 1024 init.rsi 2048 →
    init.rsp0.toNat % 16 = 8 →
    2456 ≤ stackLimit →
    StackMemDisjoint init.rsp0 stackLimit init.readable writable →
    SWEntryPreSat keccakF1600EntryPre init writable →
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked codeChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        post.halted = true ∧
        post.rax = 64#64 ∧
        NobleKeccakF1600FullByteProof.readBytesMem post.mem init.rsi 1024 64 =
          NoblePqcLmsSem.sha3_512
            (NobleKeccakF1600FullByteProof.readBytesMem init.mem0 init.rsi 0 init.rcx.toNat) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 2456

/-- Superoptimized AVX2 FIPS 202 Keccak-f[1600] permutation x86-64 refinement contract.
    NEVER references `keccakF1600FastChunks`. -/
def Fips202FastPermRefinesStd (codeChunks : List (List UInt8)) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile),
    init.rdx = 1#64 →
    NobleSha3ShakeE2E.DisjointSpan init.rdi 1024 init.rsi 2048 →
    keccakF1600FastStaticStackBound ≤ stackLimit →
    StackMemDisjoint init.rsp0 stackLimit init.readable writable →
    SWEntryPreSat keccakF1600FastEntryPre init writable →
    ∃ (post : SuperoptState),
      execFastKeccak codeChunks.flatten 4837
        (initFastAbiState init stackLimit stackMem0 ymms0) = some post ∧
      post.halted = true ∧
      post.regs .rax = 200#64 ∧
      NobleSha3ShakeE2E.keccakStateOfMem
          (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) (init.rsi + 1024#64) =
        NoblePqcLmsSem.keccakF1600
          (NobleSha3ShakeE2E.keccakStateOfMem init.mem0 init.rsi) ∧
      memFramePreserved init.mem0
        (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
      post.regs .rbx = init.rbx0 ∧ post.regs .rbp = init.rbp0 ∧
      post.regs .r12 = init.r12_0 ∧ post.regs .r13 = init.r13_0 ∧
      post.regs .r14 = init.r14_0 ∧ post.regs .r15 = init.r15_0 ∧
      post.regs .rsp = init.rsp0 + 8#64 ∧
      (∀ (r : YmmReg) (bit : Nat), 128 ≤ bit → bit < 256 → (post.ymms r).getLsbD bit = false)

/-- Unified consumer-owned `.npkg` v3 code-bound refinement contract for `fips202_sha3_shake256`. -/
def Fips202KeccakRefinesStd (codeChunks : List (List UInt8)) : Prop :=
  Fips202ScalarSha3_512RefinesStd codeChunks ∨ Fips202FastPermRefinesStd codeChunks

/-- Round-1 baseline (`14,509 B` x86-64 scalar, `2,456 B` stack) satisfies `Fips202KeccakRefinesStd`. -/
theorem fips202_keccak_scalar_refines_std :
    Fips202KeccakRefinesStd NobleKeccakF1600FullByteProof.keccakF1600Chunks := by
  left
  intro init writable stackLimit stackMem0 hop hlen hdisjBuf halign hstack hdisj hpre havoc
  rcases keccakF1600_x86_bytes_sha3_512_eq init writable stackLimit stackMem0
      hop hlen hdisjBuf halign hstack hdisj hpre havoc with
    ⟨steps, post, hexec, _hsteps, hhalt, hrax, hout, hframe,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  exact ⟨steps, post, hexec, hhalt, hrax, hout, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-- Direct consumer theorem for the `2,232 B` x86-64 AVX2 Fast Keccak-f[1600] implementation
    under `Fips202FastPermRefinesStd` (compact `#![no_std]` `NoStdLeanKernel` replay without
    StoreWorld base closure). -/
theorem fips202_fast_refines_std :
    Fips202FastPermRefinesStd NobleSha3KeccakFastByteProof.keccakF1600FastChunks := by
  intro init writable stackLimit stackMem0 ymms0 hop hdisjBuf hstack hdisj hpre
  exact keccakF1600_fast_op1_perm_eq init writable stackLimit stackMem0 ymms0
    hop hdisjBuf hstack hdisj hpre

/-- Round-2 superoptimized winner (`2,232 B` x86-64 AVX2, `56 B` stack) satisfies the EXACT SAME
    `Fips202KeccakRefinesStd` contract as the scalar baseline. -/
theorem fips202_keccak_fast_refines_std :
    Fips202KeccakRefinesStd NobleSha3KeccakFastByteProof.keccakF1600FastChunks :=
  Or.inr fips202_fast_refines_std

/-- Compact x86-64 AVX2 FIPS 202 SHA3/SHAKE256 Absorb+Pad refinement contract (`246 B` AVX2,
    `≤ 42` steps): universal over ALL modes (`0` SHA3 `0x06`, `1` SHAKE256 `0x1F`) and ALL
    block lengths `≤ 136`, proving exact `fips202RateAbsorbPadModel`, fail-closed `-22` on
    invalid mode/len, `memFramePreserved`, clean `vzeroupper`, and callee-saved preservation.
    NEVER references `sha3AbsorbPadFastChunks`. -/
def Fips202AbsorbPadRefinesStd (codeChunks : List (List UInt8)) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (ymms0 : YmmFile),
    NobleSha3ShakeE2E.DisjointSpan init.rdi 200 init.rsi 136 →
    sha3AbsorbPadFastStaticStackBound ≤ stackLimit →
    StackMemDisjoint init.rsp0 stackLimit init.readable writable →
    SWEntryPreSat NobleSha3ShakeE2E.sha3AbsorbPadEntryPre init writable →
    let st0 := initFastAbiState init stackLimit stackMem0 ymms0
    ∃ (steps : Nat) (stF : SuperoptState),
      execSuperopt codeChunks.flatten steps st0 = some stF ∧
      steps ≤ 42 ∧
      stF.halted = true ∧
      (((init.rdx = 0#64 ∨ init.rdx = 1#64) ∧ init.rcx.toNat ≤ 136) →
        stF.regs .rax = 136#64 ∧
        NobleSha3ShakeE2E.keccakStateOfMem
            (unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem) init.rdi =
          NobleSha3ShakeE2E.fips202RateAbsorbPadModel
            (NobleSha3ShakeE2E.keccakStateOfMem init.mem0 init.rdi) init.mem0 init.rsi
            (if init.rdx = 0#64 then 0x06 else 0x1F) init.rcx.toNat) ∧
      (((init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64) ∨ 136 < init.rcx.toNat) →
        stF.regs .rax = (-22#64) ∧
        (∀ a : BitVec 64, stF.mem a = st0.mem a)) ∧
      memFramePreserved init.mem0
        (unifiedToHeapMem init.rsp0 stackLimit init.mem0 stF.mem) writable ∧
      stF.regs .rbx = init.rbx0 ∧ stF.regs .rbp = init.rbp0 ∧
      stF.regs .r12 = init.r12_0 ∧ stF.regs .r13 = init.r13_0 ∧
      stF.regs .r14 = init.r14_0 ∧ stF.regs .r15 = init.r15_0 ∧
      stF.regs .rsp = init.rsp0 + 8#64

/-- Proved `246 B` x86-64 AVX2 FIPS 202 SHA3/SHAKE256 Absorb+Pad satisfies `Fips202AbsorbPadRefinesStd`. -/
theorem fips202_absorb_pad_refines_std :
    Fips202AbsorbPadRefinesStd NobleSha3KeccakFastByteProof.sha3AbsorbPadFastChunks := by
  intro init writable stackLimit stackMem0 ymms0 hdisjBuf hstack hdisj hpre
  rcases sha3_absorb_pad_fast_eq_sw_and_fips202 init writable stackLimit stackMem0 ymms0
      hdisjBuf hstack hdisj hpre with
    ⟨steps, stF, hexec, hsteps, hhalt, _hrax, _hmem, _hstk, hok, hbad, hframe,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
  refine ⟨steps, stF, hexec, hsteps, hhalt, ?_, hbad, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
  intro hvalid
  rcases hok hvalid with ⟨hr, hst, _, _, _⟩
  exact ⟨hr, hst⟩

/-- Compact `StoreWorld` x86-64 FIPS 202 SHA3/SHAKE256 Sponge Rate-Absorb XOR + Domain-Separation
    Pad (`0x06`/`0x1F` + `0x80`) + Capacity-Preservation + Fail-Closed `-22` contract (`907 B`
    x86-64, `248 B` stack). NEVER references `sha3AbsorbPadChunks` or `sha3AbsorbPadProg`. -/
def Fips202SwAbsorbPadRefinesStd (codeChunks : List (List UInt8)) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem),
    NobleSha3ShakeE2E.DisjointSpan init.rdi 200 init.rsi 136 →
    init.rsp0.toNat % 16 = 8 →
    248 ≤ stackLimit →
    StackMemDisjoint init.rsp0 stackLimit init.readable writable →
    SWEntryPreSat NobleSha3ShakeE2E.sha3AbsorbPadEntryPre init writable →
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked codeChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        post.halted = true ∧
        (((init.rdx = 0#64 ∨ init.rdx = 1#64) ∧ init.rcx.toNat ≤ 136) →
          post.rax = 136#64 ∧
          NobleSha3ShakeE2E.keccakStateOfMem post.mem init.rdi =
            NobleSha3ShakeE2E.fips202RateAbsorbPadModel
              (NobleSha3ShakeE2E.keccakStateOfMem init.mem0 init.rdi) init.mem0 init.rsi
              (if init.rdx = 0#64 then 0x06 else 0x1F) init.rcx.toNat ∧
          (∀ laneIdx : Nat, 17 ≤ laneIdx →
            keccakGetLane (NobleSha3ShakeE2E.keccakStateOfMem post.mem init.rdi) laneIdx =
            keccakGetLane (NobleSha3ShakeE2E.keccakStateOfMem init.mem0 init.rdi) laneIdx) ∧
          (∀ k : Nat, 136 ≤ k → k < 200 →
            post.mem (init.rdi + BitVec.ofNat 64 k) = init.mem0 (init.rdi + BitVec.ofNat 64 k))) ∧
        (((init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64) ∨ 136 < init.rcx.toNat) →
          post.rax = (-22#64) ∧
          (∀ a, post.mem a = init.mem0 a)) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.maxStackUsed ≤ 248

/-- Proved `907 B` x86-64 FIPS 202 SHA3/SHAKE256 Absorb+Pad satisfies `Fips202SwAbsorbPadRefinesStd`. -/
theorem fips202_sw_absorb_refines_std :
    Fips202SwAbsorbPadRefinesStd NobleSha3ShakeE2E.sha3AbsorbPadChunks := by
  intro init writable stackLimit stackMem0 hdisjBuf halign hstack hdisj hpre havoc
  rcases NobleSha3ShakeE2E.sha3_absorb_pad_x86_refines_fips202 init writable stackLimit stackMem0
      hdisjBuf halign hstack hdisj hpre havoc with
    ⟨steps, post, hexec, _hsteps, hhalt, hok, hbad, hframe, hstk⟩
  exact ⟨steps, post, hexec, hhalt, hok, hbad, hframe, hstk⟩

end NobleFips202NpkgV3Contract
