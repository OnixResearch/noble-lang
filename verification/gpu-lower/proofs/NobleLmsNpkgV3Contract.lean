/-
  NobleLmsNpkgV3Contract.lean
  ===========================
  Consumer-Owned `.npkg` v3 Code-Bound ISA-Refinement Contract for NIST SP 800-208 / RFC 8554
  LMS/HSS Constant-Time 256-Bit Merkle Root Verification Gate
  (`tools/noble-spec-dossier/standards/sp800-208-lms-hss.standard.json`).

  Verification Discipline:
  - ZERO new `inductive`/`structure` declarations (`lean-core-uniqueness` clean).
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem
import NoblePqcLmsSem

namespace NobleLmsNpkgV3Contract

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NoblePqcLmsSem

/-- Consumer-owned `.npkg` v3 code-bound ISA-refinement contract for `sp800_208_lms_hss`:
    any x86-64 machine-code image `codeChunks : List (List UInt8)` satisfies this predicate iff,
    for ALL arbitrary `init`, `writable`, `stackLimit ≥ 232`, arbitrary `stackMem0`, and universal
    `havoc`, executing `codeChunks.flatten` under `ExecStoreWorldLinked` halts with:
    1. `rax = 0` and zero memory mutation iff all 256 bits of `Tc[0..32)` equal `T[1][0..32)`.
    2. `rax = -33` and `out[0..8)` zeroed fail-closed whenever any bit differs.
    3. Exact memory frame preservation, System V AMD64 callee-saved preservation, and `maxStackUsed ≤ 232`.
    NEVER references `lmsCtRootEqChunks` or `lmsCtRootEqProg`. -/
def Sp800208LmsCtRootRefinesStd (codeChunks : List (List UInt8)) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem),
    init.rsp0.toNat % 16 = 8 →
    232 ≤ stackLimit →
    StackMemDisjoint init.rsp0 stackLimit init.readable writable →
    SWEntryPreSat lmsCtRootEqEntryPre init writable →
    let tc0 := readU64 init.mem0 init.rdi
    let tc1 := readU64 init.mem0 (init.rdi + 8#64)
    let tc2 := readU64 init.mem0 (init.rdi + 16#64)
    let tc3 := readU64 init.mem0 (init.rdi + 24#64)
    let ex0 := readU64 init.mem0 (init.rdi + 32#64)
    let ex1 := readU64 init.mem0 (init.rdi + 40#64)
    let ex2 := readU64 init.mem0 (init.rdi + 48#64)
    let ex3 := readU64 init.mem0 (init.rdi + 56#64)
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked codeChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        post.halted = true ∧
        ((tc0 = ex0 ∧ tc1 = ex1 ∧ tc2 = ex2 ∧ tc3 = ex3) →
          post.rax = 0#64 ∧ post.mem = init.mem0) ∧
        (¬(tc0 = ex0 ∧ tc1 = ex1 ∧ tc2 = ex2 ∧ tc3 = ex3) →
          post.rax = (-33#64) ∧
          post.mem = writeU64 init.mem0 init.rsi 0#64) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧
        post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧
        post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧
        post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧
        post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 232

/-- Proved 700-byte x86-64 SP 800-208 LMS constant-time root verification kernel satisfies
    `Sp800208LmsCtRootRefinesStd`. -/
theorem sp800_208_lms_ct_root_refines_std :
    Sp800208LmsCtRootRefinesStd NoblePqcLmsSem.lmsCtRootEqChunks := by
  intro init writable stackLimit stackMem0 halign hstack hdisj hpre
  dsimp only
  intro havoc
  rcases lmsCtRootEq_x86_bytes_sound init writable stackLimit stackMem0
      halign hstack hdisj hpre havoc with
    ⟨steps, post, hexec, _hsteps, hhalt, heq, hne, hframe,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  exact ⟨steps, post, hexec, hhalt, heq, hne, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

end NobleLmsNpkgV3Contract
