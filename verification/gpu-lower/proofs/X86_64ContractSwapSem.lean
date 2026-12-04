/-
  X86_64ContractSwapSem.lean — NSSA-1.6 First-Class Content-Addressed Abstract Contracts
  (`contract_blake3`) & Zero-Trust Verified Late-Binding / Implementation Swapping

  Pure Lean 4.35 kernel semantics & compositional contract-swap soundness theorem:
  - Exports `byteClassScannerContract : CalleeContract`, the canonical behavioral contract
    for the 7-byte RESP wire-control scanner (`{'\n', '\r', '$', '*', '+', '-', ':'}`) over
    `(rdi = input, rsi = out_stats, rdx = n)`.
  - Proves `CalleeSound` + `LinkedCallee` adapters for THREE completely different x86_64/SIMD
    implementations ALL against the EXACT SAME `byteClassScannerContract` in PURE Lean 4.35
    kernel (ZERO `sorryAx`, ZERO `bv_decide` / `Lean.ofReduceBool` native axioms!):
      1. `k1BaseBytes` (101 B, LLVM 21 `-O3` naive scalar equality-tree, `execX86MemAbi`)
      2. `k1FastBytes` (69 B, LLVM 21 `-O3` 64-bit bitmask-shift, `execX86MemAbi`)
      3. `k1Avx2Bytes` (231 B, Clang 21 AVX2 32B/iter `vpshufb` nibble-LUT + `popcnt`, `execX86Avx2Abi`)
  - Proves the generic `contract_swap_preserves_linked_caller` theorem: replacing any list of
    `LinkedCallee` implementations with any other list satisfying the exact same contracts
    preserves `checkProgSafe`, `staticStackBound`, `stepBound`, `evalScalarCallProg`, exact
    linked-binary return value `rax`, exact byte-for-byte final memory, frame preservation,
    and all System V AMD64 ABI invariants — without unfolding callee proofs or re-proving the caller!
  - Includes fail-closed mathematical refutations for wrong-contract substitution (`k2Avx2Bytes`),
    1-bit LUT mutation (`k1MutatedLutBytes`), and contract-hash mismatch in `validateLinkedBinary`.

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

import X86_64CallLinkSem
import X86_64Avx2Sem

namespace X86_64ContractSwapSem

open NobleMemSem
open X86_64MemSem
open X86_64LoopInv
open X86_64Avx2Sem
open X86_64CallLinkSem

/-! ============================================================================
    SECTION 1: Canonical Abstract Contract (`byteClassScannerContract`)
    ============================================================================ -/

/-- Canonical domain-separated `contract_blake3` (`blake3_domain("noble-pcc-contract/v1", ...)`)
of `byte_class_scanner` — hashes ONLY behavioral interface fields (ZERO implementation bytes!). -/
def byteClassScannerContractHash : String :=
  "a3c3979e072b2621d3341fbf2a59790fe08fe81a0321938d00cd8b86ae13f49d"

/-- Canonical raw `.text` BLAKE3 digests of the three independently proved `k1` implementations. -/
def k1BaseRawTextHash : String :=
  "8eb47303e105588033c27a895935d521a8083c89d9144cf978c52a6eaf5ed178"
def k1FastRawTextHash : String :=
  "c4173211c0c276f9de62966e8b74fe1c5ad23a4aed9466dbf1a9728850543a50"
def k1Avx2RawTextHash : String :=
  "679bf300c16de684fec0af4e39823668b6b264f2422dec880bc37b3552680d50"

/-- Canonical behavioral contract for `byte_class_scanner` (`K1_resp_wire_ctrl_scan`):
counts bytes in `{'\n', '\r', '$', '*', '+', '-', ':'}` across `[rdi, rdi + rdx)`, writes the
64-bit count to `out_stats[0]` at `[rsi, rsi + 8)`, returns the exact count in `rax`, and
bounds callee stack usage by `calleeStackBytes := 8` (covering `k1BaseBytes`'s 8B `push rbx`
as well as `k1FastBytes` 0B and `k1Avx2Bytes` 0B). -/
def byteClassScannerContract (contractHash : String := byteClassScannerContractHash) : CalleeContract where
  fnHash := contractHash
  arity := 3
  precond := fun rdi rsi rdx _ _ readable writable =>
    rdx.toNat < 2 ^ 62 ∧
    spanAuthorized rdi rdx readable ∧
    noWrapB (rsi, 8#64) = true ∧
    (rsi, 8#64) ∈ writable
  specRet := fun rdi _ rdx _ mem =>
    X86_64Avx2Sem.countRespRange mem rdi 0 rdx.toNat
  specMem := fun rdi rsi rdx _ mem =>
    writeU64 mem rsi (X86_64Avx2Sem.countRespRange mem rdi 0 rdx.toNat)
  calleeStackBytes := 8
  calleeFuel := X86_64LoopInv.linearFuel 64 32
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 _
    rw [h0 (by omega), h1 (by omega), h2 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  entryPre := some {
    readableSlices := [(0, 2, 2 ^ 62 - 1)],
    writableConst  := [(1, 8)]
  }
  entryPre_sound := by
    intro pre a0 a1 a2 a3 mem r w heq hsat
    injection heq with hpre; subst hpre
    have hs := hsat.2.2.1 (0, 2, 2 ^ 62 - 1) (List.mem_cons_self ..)
    have hw := hsat.2.1 (1, 8) (List.mem_cons_self ..)
    simp only [argAt4] at hs hw
    exact ⟨by omega, spanInRanges_to_spanAuthorized hs.2.2, hw.2.1, hw.2.2⟩
  readOnly := false
  readOnly_sound := fun h => by cases h
  calleeStepBound := fun _ _ rdx _ _ => X86_64LoopInv.linearFuel 64 32 rdx.toNat
  calleeStepBound_arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem _ _ h2 _
    rw [h2 (by omega)]

/-- Frame preservation for `byteClassScannerContract`: writes ONLY to `[rsi, rsi + 8) ∈ writable`. -/
theorem byteClassScanner_frame_preserving (contractHash : String := byteClassScannerContractHash) :
    CalleeFramePreserving (byteClassScannerContract contractHash) := by
  intro rdi rsi rdx _ mem _ writable hpre
  rcases hpre with ⟨_, _, _, hmemW⟩
  dsimp only [byteClassScannerContract]
  have hspan : inAnyRangeSpanB rsi 8 writable = true := by
    induction writable with
    | nil => cases hmemW
    | cons r rs ih =>
      simp only [inAnyRangeSpanB, Bool.or_eq_true]
      rcases List.mem_cons.mp hmemW with rfl | hrest
      · left
        simp only [inRangeSpanB, BitVec.sub_self, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
        decide
      · right; exact ih hrest
  have hfr := writeU64Cond_preserves_frame mem rsi
    (X86_64Avx2Sem.countRespRange mem rdi 0 rdx.toNat) writable
  simpa [hspan] using hfr

/-! ============================================================================
    SECTION 2: Pure-Kernel Helpers & `k1FastBytes` / `k1BaseBytes` Soundness
    (ZERO `bv_decide` native axioms!)
    ============================================================================ -/

/-- Narrowed-view x86_64 scalar executor wrapper for `k1BaseBytes` and `k1FastBytes`. -/
def execK1MemCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  execX86MemAbi bytes [(init.rsi, 8#64)] fuel { init with readable := [(init.rdi, init.rdx)] }

/-- Execution-derived peak stack observer for `X86_64MemSem.execMemLoop`: tracks the maximum
of BOTH abstract stack depth (`st.stack.length * 8 + st.stackAlloc`) AND exact `rsp`
displacement (`(rsp0 - st.rsp).toNat`) across EVERY executed machine instruction! -/
def execMemLoopPeakStack (fuel : Nat) (prog : List DecodedMemInstr) (pc : Nat)
    (retAddr rsp0 : BitVec 64) (st : MemState) (peak : Nat := 0) : Option Nat :=
  let curPeak := Nat.max peak (Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat)
  match fuel with
  | 0 => none
  | f + 1 =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              match st.rspDirty, st.stack, st.stackAlloc with
              | false, [], 0 => cond st.fault none (some curPeak)
              | _, _, _ => none
          | .jmp target => execMemLoopPeakStack f prog target retAddr rsp0 st curPeak
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b =>
                  cond b
                    (execMemLoopPeakStack f prog target retAddr rsp0 st curPeak)
                    (execMemLoopPeakStack f prog di.nextPc retAddr rsp0 st curPeak)
          | other =>
              match execMemInstr st other with
              | none => none
              | some st' => execMemLoopPeakStack f prog di.nextPc retAddr rsp0 st' curPeak

/-- Narrowed-view execution-derived peak stack observer for `execK1MemCallee`
(`k1BaseBytes` observes `0 B` on `n = 0` and `8 B` on `n > 0` due to `push rbx`;
`k1FastBytes` observes `0 B` on all inputs!). -/
def execK1MemPeakStack (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  match decodeProgram bytes with
  | none => none
  | some prog =>
      execMemLoopPeakStack fuel prog 0 init.retAddr init.rsp0
        (initMemStateFromAbi [(init.rsi, 8#64)] { init with readable := [(init.rdi, init.rdx)] }) 0

private def reg8NoRsp : Reg8 → Bool
  | .lo r => r != .rsp
  | .hi r => r != .rsp

/-- Static check that a decoded `X86MemInstr` never allocates stack (`push`, `sub rsp`, or
writing `.rsp`); `.pop dst` with `dst ≠ .rsp` is permitted because it strictly shrinks stack
depth by 8 B and restores `rsp := rsp + 8`. -/
def k1MemInstrNonAlloc : X86MemInstr → Bool
  | .aluRR _ _ dst _ => dst != .rsp
  | .movImm _ dst _ => dst != .rsp
  | .movRR _ dst _ => dst != .rsp
  | .loadZx8 dst _ => dst != .rsp
  | .shift _ _ dst _ => dst != .rsp
  | .alu8RI _ dst _ => reg8NoRsp dst
  | .alu8RR _ dst _ => reg8NoRsp dst
  | .setcc _ dst => reg8NoRsp dst
  | .movzx8 dst _ => dst != .rsp
  | .inc _ dst => dst != .rsp
  | .dec _ dst => dst != .rsp
  | .pop dst => dst != .rsp
  | .testRR _ _ _ | .store _ _ _ | .nop | .jcc _ _ | .jmp _ | .ret => true
  | _ => false

/-- Check that every instruction at offset `≥ minPc` is non-allocating and keeps control flow `≥ minPc`. -/
def k1MemProgNonAllocFrom (minPc : Nat) (prog : List DecodedMemInstr) : Bool :=
  prog.all fun di =>
    if di.offset < minPc then true
    else
      k1MemInstrNonAlloc di.instr &&
      decide (minPc ≤ di.nextPc) &&
      match di.instr with
      | .jmp tgt => decide (minPc ≤ tgt)
      | .jcc _ tgt => decide (minPc ≤ tgt)
      | _ => true

private theorem mem_setReg64_stack_ne (st : MemState) (r : Reg) (v : BitVec 64) (hr : r ≠ .rsp) :
    (setReg64 st r v).rsp = st.rsp ∧
    (setReg64 st r v).stack = st.stack ∧
    (setReg64 st r v).stackAlloc = st.stackAlloc := by
  cases r with
  | rsp => exact absurd rfl hr
  | _ => exact ⟨rfl, rfl, rfl⟩

private theorem mem_setReg8_stack_ne (st : MemState) (r : Reg8) (v : BitVec 8) (hr : reg8NoRsp r = true) :
    (setReg8 st r v).rsp = st.rsp ∧
    (setReg8 st r v).stack = st.stack ∧
    (setReg8 st r v).stackAlloc = st.stackAlloc := by
  cases r with
  | lo reg =>
      simp only [reg8NoRsp, bne_iff_ne] at hr
      simp only [setReg8]
      exact mem_setReg64_stack_ne st reg _ hr
  | hi reg =>
      simp only [reg8NoRsp, bne_iff_ne] at hr
      simp only [setReg8]
      exact mem_setReg64_stack_ne st reg _ hr

private theorem mem_readMem8Checked_stack (st : MemState) (addr : BitVec 64) :
    (readMem8Checked st addr).2.rsp = st.rsp ∧
    (readMem8Checked st addr).2.stack = st.stack ∧
    (readMem8Checked st addr).2.stackAlloc = st.stackAlloc := by
  unfold readMem8Checked
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem mem_writeMem64Checked_stack (st : MemState) (addr v : BitVec 64) :
    (writeMem64Checked st addr v).rsp = st.rsp ∧
    (writeMem64Checked st addr v).stack = st.stack ∧
    (writeMem64Checked st addr v).stackAlloc = st.stackAlloc := by
  unfold writeMem64Checked
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem mem_writeMem32Checked_stack (st : MemState) (addr : BitVec 64) (v : BitVec 32) :
    (writeMem32Checked st addr v).rsp = st.rsp ∧
    (writeMem32Checked st addr v).stack = st.stack ∧
    (writeMem32Checked st addr v).stackAlloc = st.stackAlloc := by
  unfold writeMem32Checked
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem bv64_sub_sub_cancel_nat (rsp0 : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    (rsp0 - (rsp0 - BitVec.ofNat 64 n)).toNat = n := by
  have heq : rsp0 - (rsp0 - BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
    bv_omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_sub_succ8_add8 (rsp0 : BitVec 64) (k : Nat) :
    (rsp0 - BitVec.ofNat 64 ((k + 1) * 8)) + 8#64 = rsp0 - BitVec.ofNat 64 (k * 8) := by
  have h : BitVec.ofNat 64 ((k + 1) * 8) = BitVec.ofNat 64 (k * 8) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mul, Nat.add_mod]
  rw [h]
  bv_omega

private theorem execMemInstr_nonAlloc_inv {st st' : MemState} {ins : X86MemInstr}
    {rsp0 : BitVec 64} {peak : Nat}
    (hno : k1MemInstrNonAlloc ins = true)
    (halloc : st.stackAlloc = 0)
    (hrsp : st.rsp = rsp0 - BitVec.ofNat 64 (st.stack.length * 8))
    (hpeak : st.stack.length * 8 ≤ peak)
    (hex : execMemInstr st ins = some st') :
    st'.stackAlloc = 0 ∧
    st'.rsp = rsp0 - BitVec.ofNat 64 (st'.stack.length * 8) ∧
    st'.stack.length * 8 ≤ peak := by
  cases ins with
  | aluRR sz op dst src =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      have hsr : ∀ v, (setReg64 st dst v).rsp = st.rsp ∧
          (setReg64 st dst v).stack = st.stack ∧ (setReg64 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg64_stack_ne st dst v hno
      cases sz <;> cases op <;> simp only [execMemInstr, setReg32] at hex
      all_goals
        first
        | (cases hreg : regEqb dst src <;> rw [hreg] at hex <;> simp only [Option.some.injEq] at hex <;>
            subst hex <;> simp only [hsr] <;> exact ⟨halloc, hrsp, hpeak⟩)
        | (simp only [Option.some.injEq] at hex; subst hex; (try simp only [hsr]); exact ⟨halloc, hrsp, hpeak⟩)
  | movImm sz dst imm =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      have hsr : ∀ v, (setReg64 st dst v).rsp = st.rsp ∧
          (setReg64 st dst v).stack = st.stack ∧ (setReg64 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg64_stack_ne st dst v hno
      cases sz <;> simp only [execMemInstr, setReg32, Option.some.injEq] at hex <;> subst hex <;>
      · simp only [hsr]; exact ⟨halloc, hrsp, hpeak⟩
  | movRR sz dst src =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      have hsr : ∀ v, (setReg64 st dst v).rsp = st.rsp ∧
          (setReg64 st dst v).stack = st.stack ∧ (setReg64 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg64_stack_ne st dst v hno
      cases sz <;> simp only [execMemInstr, setReg32, Option.some.injEq] at hex <;> subst hex <;>
      · simp only [hsr]; exact ⟨halloc, hrsp, hpeak⟩
  | loadZx8 dst ea =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      simp only [execMemInstr, Option.some.injEq] at hex
      subst hex
      have hs := mem_setReg64_stack_ne (readMem8Checked st (evalMemAddr st ea)).2 dst
        (BitVec.zeroExtend 64 (readMem8Checked st (evalMemAddr st ea)).1) hno
      have hr := mem_readMem8Checked_stack st (evalMemAddr st ea)
      exact ⟨(hs.2.2.trans hr.2.2).trans halloc,
        by rw [hs.1, hr.1, hs.2.1, hr.2.1]; exact hrsp,
        by rw [hs.2.1, hr.2.1]; exact hpeak⟩
  | shift sz op dst cnt =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      have hsr : ∀ v, (setReg64 st dst v).rsp = st.rsp ∧
          (setReg64 st dst v).stack = st.stack ∧ (setReg64 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg64_stack_ne st dst v hno
      cases sz <;> cases cnt <;> simp only [execMemInstr, setReg32, setReg16, Option.some.injEq] at hex <;> subst hex <;>
      · simp only [hsr]; exact ⟨halloc, hrsp, hpeak⟩
  | alu8RI op dst imm =>
      simp only [k1MemInstrNonAlloc] at hno
      have hsr : ∀ v, (setReg8 st dst v).rsp = st.rsp ∧
          (setReg8 st dst v).stack = st.stack ∧ (setReg8 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg8_stack_ne st dst v hno
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hex <;> subst hex <;>
      · (try simp only [hsr]); exact ⟨halloc, hrsp, hpeak⟩
  | alu8RR op dst src =>
      simp only [k1MemInstrNonAlloc] at hno
      have hsr : ∀ v, (setReg8 st dst v).rsp = st.rsp ∧
          (setReg8 st dst v).stack = st.stack ∧ (setReg8 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg8_stack_ne st dst v hno
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hex <;> subst hex <;>
      · (try simp only [hsr]); exact ⟨halloc, hrsp, hpeak⟩
  | setcc cc dst =>
      simp only [k1MemInstrNonAlloc] at hno
      unfold execMemInstr at hex
      dsimp only at hex
      cases hc : evalCond cc st.flags with
      | none => rw [hc] at hex; cases hex
      | some b =>
          rw [hc] at hex
          simp only [Option.some.injEq] at hex; subst hex
          have hs := mem_setReg8_stack_ne st dst (cond b 1#8 0#8) hno
          exact ⟨hs.2.2.trans halloc, by rw [hs.1, hs.2.1]; exact hrsp, by rw [hs.2.1]; exact hpeak⟩
  | movzx8 dst src =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      simp only [execMemInstr, Option.some.injEq] at hex; subst hex
      have hs := mem_setReg64_stack_ne st dst (BitVec.zeroExtend 64 (getReg8 st src)) hno
      exact ⟨hs.2.2.trans halloc, by rw [hs.1, hs.2.1]; exact hrsp, by rw [hs.2.1]; exact hpeak⟩
  | inc sz dst =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      have hsr : ∀ v, (setReg64 st dst v).rsp = st.rsp ∧
          (setReg64 st dst v).stack = st.stack ∧ (setReg64 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg64_stack_ne st dst v hno
      cases sz <;> simp only [execMemInstr, setReg32, Option.some.injEq] at hex <;> subst hex <;>
      · simp only [hsr]; exact ⟨halloc, hrsp, hpeak⟩
  | dec sz dst =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      have hsr : ∀ v, (setReg64 st dst v).rsp = st.rsp ∧
          (setReg64 st dst v).stack = st.stack ∧ (setReg64 st dst v).stackAlloc = st.stackAlloc :=
        fun v => mem_setReg64_stack_ne st dst v hno
      cases sz <;> simp only [execMemInstr, setReg32, Option.some.injEq] at hex <;> subst hex <;>
      · simp only [hsr]; exact ⟨halloc, hrsp, hpeak⟩
  | pop dst =>
      simp only [k1MemInstrNonAlloc, bne_iff_ne] at hno
      unfold execMemInstr at hex
      dsimp only at hex
      cases hrd : st.rspDirty with
      | true => rw [hrd] at hex; cases hex
      | false =>
          rw [hrd, halloc] at hex
          cases hst : st.stack with
          | nil => rw [hst] at hex; cases hex
          | cons _ rest =>
              rw [hst] at hex hrsp hpeak
              simp only [List.length_cons] at hrsp hpeak
              simp only [Option.some.injEq] at hex; subst hex
              have hs := mem_setReg64_stack_ne { st with rsp := st.rsp + 8#64, stackAlloc := 0, stack := rest, rspDirty := false } dst (readU64 st.stackMem st.rsp) hno
              refine ⟨hs.2.2, ?_, ?_⟩
              · rw [hs.1, hs.2.1]; dsimp only; rw [hrsp]; exact bv64_sub_succ8_add8 rsp0 rest.length
              · rw [hs.2.1]; dsimp only; omega
  | testRR sz lhs rhs =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex <;> subst hex <;>
        exact ⟨halloc, hrsp, hpeak⟩
  | store sz ea src =>
      cases sz with
      | w32 =>
          simp only [execMemInstr, Option.some.injEq] at hex; subst hex
          have hw := mem_writeMem32Checked_stack st (evalMemAddr st ea) (getReg32 st src)
          exact ⟨hw.2.2.trans halloc, by rw [hw.1, hw.2.1]; exact hrsp, by rw [hw.2.1]; exact hpeak⟩
      | w64 =>
          simp only [execMemInstr, Option.some.injEq] at hex; subst hex
          have hw := mem_writeMem64Checked_stack st (evalMemAddr st ea) (getReg64 st src)
          exact ⟨hw.2.2.trans halloc, by rw [hw.1, hw.2.1]; exact hrsp, by rw [hw.2.1]; exact hpeak⟩
  | nop | jcc _ _ | jmp _ | ret =>
      simp only [execMemInstr, Option.some.injEq] at hex; subst hex; exact ⟨halloc, hrsp, hpeak⟩
  | _ => simp [k1MemInstrNonAlloc] at hno

private theorem findInstr_mem_and_offset {prog : List DecodedMemInstr} {pc : Nat} {di : DecodedMemInstr}
    (h : findInstr prog pc = some di) : di ∈ prog ∧ di.offset = pc := by
  induction prog with
  | nil => simp [findInstr] at h
  | cons a rest ih =>
      simp only [findInstr] at h
      split at h
      · rename_i heq
        injection h with h; subst h
        exact ⟨List.mem_cons_self .., eq_of_beq heq⟩
      · rcases ih h with ⟨hm, ho⟩
        exact ⟨List.mem_cons_of_mem _ hm, ho⟩

private theorem execMemLoopPeakStack_of_nonAllocFrom :
    ∀ (fuel : Nat) (prog : List DecodedMemInstr) (minPc pc : Nat) (retAddr rsp0 : BitVec 64)
      (st : MemState) (peak : Nat) (post : MemAbiPostState),
      k1MemProgNonAllocFrom minPc prog = true →
      minPc ≤ pc →
      peak < 2 ^ 64 →
      st.stackAlloc = 0 →
      st.rsp = rsp0 - BitVec.ofNat 64 (st.stack.length * 8) →
      st.stack.length * 8 ≤ peak →
      execMemLoop fuel prog pc retAddr st = some post →
      execMemLoopPeakStack fuel prog pc retAddr rsp0 st peak = some peak
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hex => by simp [execMemLoop] at hex
  | fuel + 1, prog, minPc, pc, retAddr, rsp0, st, peak, post, hno, hpc, hpkLt, halloc, hrsp, hle, hex => by
      have hdisp : (rsp0 - st.rsp).toNat = st.stack.length * 8 := by
        rw [hrsp]
        exact bv64_sub_sub_cancel_nat rsp0 (st.stack.length * 8) (by omega)
      have hcur : Nat.max peak (Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat) = peak := by
        rw [halloc, hdisp, Nat.add_zero]
        simp only [Nat.max_def]
        split <;> split <;> omega
      unfold execMemLoop at hex
      unfold execMemLoopPeakStack
      dsimp only
      rw [hcur]
      cases hf : findInstr prog pc with
      | none => rw [hf] at hex; cases hex
      | some di =>
          rw [hf] at hex
          dsimp only at hex ⊢
          rcases findInstr_mem_and_offset hf with ⟨hmem, hoff⟩
          have hall := List.all_eq_true.mp hno di hmem
          have hnotlt : ¬ di.offset < minPc := by omega
          simp only [hnotlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hall
          rcases hall with ⟨⟨hinsNo, hnextGe⟩, htgtGe⟩
          cases hins : di.instr with
          | ret =>
              rw [hins] at hex
              dsimp only at hex ⊢
              cases hrd : st.rspDirty <;> cases hstk : st.stack <;> cases ha : st.stackAlloc
              · rw [hrd, hstk, ha] at hex
                cases hflt : st.fault
                · rfl
                · rw [hflt] at hex; cases hex
              all_goals
                rw [hrd, hstk, ha] at hex
                cases hex
          | jmp target =>
              rw [hins] at hex htgtGe
              simp only [decide_eq_true_eq] at htgtGe
              exact execMemLoopPeakStack_of_nonAllocFrom fuel prog minPc target retAddr rsp0 st peak post
                hno htgtGe hpkLt halloc hrsp hle hex
          | jcc cc target =>
              rw [hins] at hex htgtGe
              simp only [decide_eq_true_eq] at htgtGe
              dsimp only at hex ⊢
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at hex; cases hex
              | some b =>
                  rw [hc] at hex
                  cases b with
                  | true =>
                      exact execMemLoopPeakStack_of_nonAllocFrom fuel prog minPc target retAddr rsp0 st peak post
                        hno htgtGe hpkLt halloc hrsp hle hex
                  | false =>
                      exact execMemLoopPeakStack_of_nonAllocFrom fuel prog minPc di.nextPc retAddr rsp0 st peak post
                        hno hnextGe hpkLt halloc hrsp hle hex
          | _ =>
              rw [hins] at hex
              dsimp only at hex ⊢
              rw [← hins] at hex ⊢
              cases hst : execMemInstr st di.instr with
              | none => rw [hst] at hex; cases hex
              | some st' =>
                  rw [hst] at hex
                  rcases execMemInstr_nonAlloc_inv hinsNo halloc hrsp hle hst with ⟨halloc', hrsp', hle'⟩
                  exact execMemLoopPeakStack_of_nonAllocFrom fuel prog minPc di.nextPc retAddr rsp0 st' peak post
                    hno hnextGe hpkLt halloc' hrsp' hle' hex

private theorem inAnyRangeSpanB_self8 (addr : BitVec 64) :
    inAnyRangeSpanB addr 8 [(addr, 8#64)] = true := by
  simp only [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self, Bool.or_false,
    Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  decide

private theorem inAnyRangeSpanB_byte_self (base n : BitVec 64) (k : Nat)
    (hk : k < n.toNat) :
    inAnyRangeSpanB (base + BitVec.ofNat 64 k) 1 [(base, n)] = true := by
  have hn_lt := n.isLt
  have hk_lt : k < 2 ^ 64 := by omega
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have hsub : (base + BitVec.ofNat 64 k - base).toNat = k := by
    have heq : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
  have hnsub : (n - BitVec.ofNat 64 1).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub, h1]; omega
  simp only [inAnyRangeSpanB, inRangeSpanB, Bool.or_false, Bool.and_eq_true, BitVec.ule,
    decide_eq_true_eq]
  rw [h1, hsub, hnsub]
  exact ⟨by omega, by omega⟩

private theorem bv64_test_jle_zero :
    evalCond .le (logicFlags (0#64 &&& 0#64)) = some true := by decide

private theorem bv64_dec_zf_iff (n : BitVec 64) (k : Nat) (hk : k < n.toNat) :
    ((n - BitVec.ofNat 64 k - 1#64) == 0#64) = decide (k + 1 = n.toNat) := by
  have hn := n.isLt
  have hk_nat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub1 : (n - BitVec.ofNat 64 k).toNat = n.toNat - k := by
    rw [BitVec.toNat_sub, hk_nat]
    have h1 : 2 ^ 64 - k + n.toNat = 2 ^ 64 + (n.toNat - k) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hval : (n - BitVec.ofNat 64 k - 1#64).toNat = n.toNat - k - 1 := by
    rw [BitVec.toNat_sub, hsub1]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    have h2 : 2 ^ 64 - 1 + (n.toNat - k) = 2 ^ 64 + (n.toNat - k - 1) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  by_cases hlast : k + 1 = n.toNat
  · simp only [hlast, decide_true]
    have h0 : n - BitVec.ofNat 64 k - 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hval]; change n.toNat - k - 1 = 0; omega)
    rw [h0]; rfl
  · simp only [hlast, decide_false]
    cases hb : (n - BitVec.ofNat 64 k - 1#64 == 0#64)
    · rfl
    · have h0 := eq_of_beq hb
      have : (n - BitVec.ofNat 64 k - 1#64).toNat = 0 := by rw [h0]; rfl
      omega

private theorem bv64_dec_jne_subFlags (n : BitVec 64) (k : Nat) (hk : k < n.toNat) (cf : Option Bool) :
    evalCond .ne { subFlags (n - BitVec.ofNat 64 k) 1#64 with cf := cf } =
      some (!decide (k + 1 = n.toNat)) := by
  simp only [evalCond, subFlags, bv64_dec_zf_iff n k hk]

private theorem execMemLoop_step {f : Nat} {prog : List DecodedMemInstr} {pc : Nat}
    {retAddr : BitVec 64} {st : MemState} {di : DecodedMemInstr}
    (hf : findInstr prog pc = some di) :
    execMemLoop (f + 1) prog pc retAddr st =
      match di.instr with
      | .ret =>
          match st.rspDirty, st.stack, st.stackAlloc with
          | false, [], 0 =>
              cond st.fault none (some {
                rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12,
                r13 := st.r13, r14 := st.r14, r15 := st.r15,
                rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem })
          | _, _, _ => none
      | .jmp target => execMemLoop f prog target retAddr st
      | .jcc cc target =>
          match evalCond cc st.flags with
          | none => none
          | some b => cond b (execMemLoop f prog target retAddr st) (execMemLoop f prog di.nextPc retAddr st)
      | other =>
          match execMemInstr st other with
          | none => none
          | some st' => execMemLoop f prog di.nextPc retAddr st' := by
  show (match findInstr prog pc with
    | none => none
    | some di =>
      match di.instr with
      | .ret =>
          match st.rspDirty, st.stack, st.stackAlloc with
          | false, [], 0 =>
              cond st.fault none (some ({
                rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12,
                r13 := st.r13, r14 := st.r14, r15 := st.r15,
                rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem } : MemAbiPostState))
          | _, _, _ => none
      | .jmp target => execMemLoop f prog target retAddr st
      | .jcc cc target =>
          match evalCond cc st.flags with
          | none => none
          | some b => cond b (execMemLoop f prog target retAddr st) (execMemLoop f prog di.nextPc retAddr st)
      | other =>
          match execMemInstr st other with
          | none => none
          | some st' => execMemLoop f prog di.nextPc retAddr st') = _
  rw [hf]

/-! ### 2A. Pure-Kernel Proof for `k1FastBytes` (69 B, 64-bit bitmask-shift) -/

private def k1FastDecoded : List DecodedMemInstr := [
  ⟨0, 2, .aluRR .w32 .xor .rax .rax⟩,
  ⟨2, 5, .testRR .w64 .rdx .rdx⟩,
  ⟨5, 7, .jcc .le 65⟩,
  ⟨7, 17, .movImm .w64 .r8 0x04002c1000002400#64⟩,
  ⟨17, 27, .nop⟩,
  ⟨27, 32, .nop⟩,
  ⟨32, 35, .loadZx8 .rcx { base := some .rdi, index := none, disp := none }⟩,
  ⟨35, 38, .movRR .w64 .r9 .r8⟩,
  ⟨38, 41, .shift .w64 .shr .r9 .cl⟩,
  ⟨41, 44, .aluRR .w32 .xor .r10 .r10⟩,
  ⟨44, 47, .alu8RI .cmp (.lo .rcx) 0x40#8⟩,
  ⟨47, 51, .setcc .b (.lo .r10)⟩,
  ⟨51, 54, .aluRR .w32 .and .r10 .r9⟩,
  ⟨54, 57, .aluRR .w64 .add .rax .r10⟩,
  ⟨57, 60, .inc .w64 .rdi⟩,
  ⟨60, 63, .dec .w64 .rdx⟩,
  ⟨63, 65, .jcc .ne 32⟩,
  ⟨65, 68, .store .w64 { base := some .rsi, index := none, disp := none } .rax⟩,
  ⟨68, 69, .ret⟩
]

set_option maxRecDepth 4096 in
private theorem decodeProgram_k1FastBytes : decodeProgram k1FastBytes = some k1FastDecoded := by
  decide

private theorem find_k1Fast_0  : findInstr k1FastDecoded 0  = some ⟨0, 2, .aluRR .w32 .xor .rax .rax⟩ := rfl
private theorem find_k1Fast_2  : findInstr k1FastDecoded 2  = some ⟨2, 5, .testRR .w64 .rdx .rdx⟩ := rfl
private theorem find_k1Fast_5  : findInstr k1FastDecoded 5  = some ⟨5, 7, .jcc .le 65⟩ := rfl
private theorem find_k1Fast_7  : findInstr k1FastDecoded 7  = some ⟨7, 17, .movImm .w64 .r8 0x04002c1000002400#64⟩ := rfl
private theorem find_k1Fast_17 : findInstr k1FastDecoded 17 = some ⟨17, 27, .nop⟩ := rfl
private theorem find_k1Fast_27 : findInstr k1FastDecoded 27 = some ⟨27, 32, .nop⟩ := rfl
private theorem find_k1Fast_32 : findInstr k1FastDecoded 32 = some ⟨32, 35, .loadZx8 .rcx { base := some .rdi, index := none, disp := none }⟩ := rfl
private theorem find_k1Fast_35 : findInstr k1FastDecoded 35 = some ⟨35, 38, .movRR .w64 .r9 .r8⟩ := rfl
private theorem find_k1Fast_38 : findInstr k1FastDecoded 38 = some ⟨38, 41, .shift .w64 .shr .r9 .cl⟩ := rfl
private theorem find_k1Fast_41 : findInstr k1FastDecoded 41 = some ⟨41, 44, .aluRR .w32 .xor .r10 .r10⟩ := rfl
private theorem find_k1Fast_44 : findInstr k1FastDecoded 44 = some ⟨44, 47, .alu8RI .cmp (.lo .rcx) 0x40#8⟩ := rfl
private theorem find_k1Fast_47 : findInstr k1FastDecoded 47 = some ⟨47, 51, .setcc .b (.lo .r10)⟩ := rfl
private theorem find_k1Fast_51 : findInstr k1FastDecoded 51 = some ⟨51, 54, .aluRR .w32 .and .r10 .r9⟩ := rfl
private theorem find_k1Fast_54 : findInstr k1FastDecoded 54 = some ⟨54, 57, .aluRR .w64 .add .rax .r10⟩ := rfl
private theorem find_k1Fast_57 : findInstr k1FastDecoded 57 = some ⟨57, 60, .inc .w64 .rdi⟩ := rfl
private theorem find_k1Fast_60 : findInstr k1FastDecoded 60 = some ⟨60, 63, .dec .w64 .rdx⟩ := rfl
private theorem find_k1Fast_63 : findInstr k1FastDecoded 63 = some ⟨63, 65, .jcc .ne 32⟩ := rfl
private theorem find_k1Fast_65 : findInstr k1FastDecoded 65 = some ⟨65, 68, .store .w64 { base := some .rsi, index := none, disp := none } .rax⟩ := rfl
private theorem find_k1Fast_68 : findInstr k1FastDecoded 68 = some ⟨68, 69, .ret⟩ := rfl

private theorem k1Fast_byte_step_exact (b : BitVec 8) :
    let r9 := (0x04002c1000002400#64 : BitVec 64) >>> (BitVec.zeroExtend 64 b &&& 63#64)
    let c := BitVec.ult (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 b)) 0x40#8
    let r10 : BitVec 64 := (0#64 &&& 0xFFFFFFFFFFFFFF00#64) ||| BitVec.zeroExtend 64 (cond c 1#8 0#8)
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 r10 &&& BitVec.extractLsb' 0 32 r9) =
      (if isRespCtrlByte b then 1#64 else 0#64) := by
  revert b; decide

private theorem k1Fast_epilogue (f : Nat) (retAddr : BitVec 64) (st : MemState)
    (hwr : st.writable = [(st.rsi, 8#64)])
    (hflt : st.fault = false) (hrd : st.rspDirty = false)
    (hstk : st.stack = []) (hsa : st.stackAlloc = 0) :
    execMemLoop (f + 2) k1FastDecoded 65 retAddr st =
      some { rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12, r13 := st.r13,
             r14 := st.r14, r15 := st.r15, rsp := st.rsp + 8#64, retPc := retAddr,
             flags := st.flags, mem := writeU64 st.mem st.rsi st.rax } := by
  rw [execMemLoop_step find_k1Fast_65]; dsimp only
  simp only [execMemInstr, evalMemAddr, getReg64, writeMem64Checked, hwr, inAnyRangeSpanB_self8,
    writeU64Cond_true, hsa, hflt, Bool.not_true, Bool.or_false]
  rw [execMemLoop_step find_k1Fast_68]; dsimp only
  simp only [hrd, hstk, cond]

private theorem k1Fast_body_step (f : Nat) (retAddr : BitVec 64) (st : MemState)
    (base n : BitVec 64) (k : Nat) (hk : k < n.toNat)
    (hread : st.readable = [(base, n)])
    (hrdi : st.rdi = base + BitVec.ofNat 64 k)
    (hrdx : st.rdx = n - BitVec.ofNat 64 k)
    (hr8 : st.r8 = 0x04002c1000002400#64)
    (hflt : st.fault = false) (hsa : st.stackAlloc = 0) :
    ∃ st',
      execMemLoop (f + 11) k1FastDecoded 32 retAddr st =
        execMemLoop f k1FastDecoded (if k + 1 = n.toNat then 65 else 32) retAddr st' ∧
      st'.rax = st.rax + (if isRespCtrlByte (readU8Bv st.mem (base + BitVec.ofNat 64 k)) then 1#64 else 0#64) ∧
      st'.rdi = base + BitVec.ofNat 64 (k + 1) ∧
      st'.rdx = n - BitVec.ofNat 64 (k + 1) ∧
      st'.r8 = 0x04002c1000002400#64 ∧
      st'.rsi = st.rsi ∧ st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
      st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
      st'.rsp = st.rsp ∧ st'.mem = st.mem ∧ st'.readable = st.readable ∧
      st'.writable = st.writable ∧ st'.fault = false ∧
      st'.rspDirty = st.rspDirty ∧ st'.stack = st.stack ∧ st'.stackAlloc = st.stackAlloc := by
  have hauth : inAnyRangeSpanB (base + BitVec.ofNat 64 k) 1 st.readable = true := by
    rw [hread]; exact inAnyRangeSpanB_byte_self base n k hk
  let b := readU8Bv st.mem (base + BitVec.ofNat 64 k)
  rw [execMemLoop_step find_k1Fast_32]; dsimp only
  simp only [execMemInstr, evalMemAddr, getReg64, hrdi, readMem8Checked, canReadCaller, hauth,
    Bool.true_or, hsa, Bool.not_true, Bool.or_false, hflt, setReg64]
  rw [execMemLoop_step find_k1Fast_35]; dsimp only
  simp only [execMemInstr, getReg64, setReg64, hr8]
  rw [execMemLoop_step find_k1Fast_38]; dsimp only
  simp only [execMemInstr, execShift64, getReg64, setReg64]
  rw [execMemLoop_step find_k1Fast_41]; dsimp only
  simp only [execMemInstr, regEqb, setReg64]
  rw [execMemLoop_step find_k1Fast_44]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, aluEval, subFlags]
  rw [execMemLoop_step find_k1Fast_47]; dsimp only
  simp only [execMemInstr, evalCond, setReg8, getReg64, setReg64]
  rw [execMemLoop_step find_k1Fast_51]; dsimp only
  simp only [execMemInstr, getReg32, getReg64, setReg32, setReg64, aluEval]
  rw [execMemLoop_step find_k1Fast_54]; dsimp only
  simp only [execMemInstr, getReg64, setReg64, aluEval]
  rw [execMemLoop_step find_k1Fast_57]; dsimp only
  simp only [execMemInstr, getReg64, setReg64]
  rw [execMemLoop_step find_k1Fast_60]; dsimp only
  simp only [execMemInstr, getReg64, setReg64, hrdx]
  rw [execMemLoop_step find_k1Fast_63]; dsimp only
  rw [bv64_dec_jne_subFlags n k hk]; dsimp only
  by_cases hlast : k + 1 = n.toNat
  · have hite : (if k + 1 = n.toNat then 65 else 32) = 65 := by simp [hlast]
    rw [decide_eq_true hlast, hite]; dsimp only [Bool.not_true, cond]
    refine ⟨_, rfl, ?_, bv64_add_ofNat_succ base k, bv64_sub_ofNat_succ n k,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact congrArg (st.rax + ·) (k1Fast_byte_step_exact b)
  · have hite : (if k + 1 = n.toNat then 65 else 32) = 32 := by simp [hlast]
    rw [decide_eq_false hlast, hite]; dsimp only [Bool.not_false, cond]
    refine ⟨_, rfl, ?_, bv64_add_ofNat_succ base k, bv64_sub_ofNat_succ n k,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact congrArg (st.rax + ·) (k1Fast_byte_step_exact b)

private theorem k1Fast_loop_run (rem : Nat) :
    ∀ (k : Nat) (retAddr : BitVec 64) (st : MemState) (base n : BitVec 64),
      k + rem = n.toNat → 1 ≤ rem →
      st.rax = countRespRange st.mem base 0 k →
      st.readable = [(base, n)] →
      st.writable = [(st.rsi, 8#64)] →
      st.rdi = base + BitVec.ofNat 64 k →
      st.rdx = n - BitVec.ofNat 64 k →
      st.r8 = 0x04002c1000002400#64 →
      st.fault = false → st.rspDirty = false → st.stack = [] → st.stackAlloc = 0 →
      ∃ post,
        execMemLoop (rem * 11 + 2) k1FastDecoded 32 retAddr st = some post ∧
        post.rax = countRespRange st.mem base 0 n.toNat ∧
        post.mem = writeU64 st.mem st.rsi (countRespRange st.mem base 0 n.toNat) ∧
        post.rbx = st.rbx ∧ post.rbp = st.rbp ∧
        post.r12 = st.r12 ∧ post.r13 = st.r13 ∧
        post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
        post.rsp = st.rsp + 8#64 ∧ post.retPc = retAddr := by
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ r ih =>
    intro k retAddr st base n hsum _ hrax hread hwr hrdi hrdx hr8 hflt hrd hstk hsa
    have hk : k < n.toNat := by omega
    have hfuel_eq : (r + 1) * 11 + 2 = (r * 11 + 2) + 11 := by omega
    rw [hfuel_eq]
    rcases k1Fast_body_step (r * 11 + 2) retAddr st base n k hk hread hrdi hrdx hr8 hflt hsa with
      ⟨st', hstep, hrax', hrdi', hrdx', hr8', hrsi', hrbx', hrbp', hr12', hr13', hr14', hr15',
        hrsp', hmem', hread', hwr', hflt', hrd', hstk', hsa'⟩
    have hcnt' : st'.rax = countRespRange st.mem base 0 (k + 1) := by
      rw [hrax', hrax]; simp [countRespRange, countPredRange]
    cases r with
    | zero =>
      have hlast : k + 1 = n.toNat := by omega
      simp only [hlast, ↓reduceIte] at hstep
      rw [hstep]
      have hwr'' : st'.writable = [(st'.rsi, 8#64)] := by rw [hwr', hrsi']; exact hwr
      have hepi := k1Fast_epilogue 0 retAddr st' hwr'' hflt' (hrd'.trans hrd) (hstk'.trans hstk) (hsa'.trans hsa)
      rw [Nat.zero_add] at hepi
      refine ⟨_, hepi, ?_, ?_, hrbx', hrbp', hr12', hr13', hr14', hr15', by rw [hrsp'], rfl⟩
      · rw [hcnt', hlast]
      · rw [hmem', hrsi', hcnt', hlast]
    | succ r' =>
      have hnotlast : ¬ (k + 1 = n.toNat) := by omega
      simp only [hnotlast, ↓reduceIte] at hstep
      rw [hstep]
      have hwr'' : st'.writable = [(st'.rsi, 8#64)] := by rw [hwr', hrsi']; exact hwr
      rcases ih (k + 1) retAddr st' base n (by omega) (by omega)
          (by rw [hmem']; exact hcnt') (hread'.trans hread) hwr'' hrdi' hrdx' hr8'
          hflt' (hrd'.trans hrd) (hstk'.trans hstk) (hsa'.trans hsa) with
        ⟨post, hloop, hp_rax, hp_mem, hp_rbx, hp_rbp, hp_r12, hp_r13, hp_r14, hp_r15, hp_rsp, hp_ret⟩
      exact ⟨post, hloop, by rw [hp_rax, hmem'], by rw [hp_mem, hmem', hrsi'],
        hp_rbx.trans hrbx', hp_rbp.trans hrbp', hp_r12.trans hr12', hp_r13.trans hr13',
        hp_r14.trans hr14', hp_r15.trans hr15', hp_rsp.trans (by rw [hrsp']), hp_ret⟩

private theorem k1Fast_nonAlloc_all : k1MemProgNonAllocFrom 0 k1FastDecoded = true := by
  decide

/-- **Implementation 2 Resource-Soundness (`k1_fast_resource_sound`, 69 B bitmask-shift)**:
proves exact fuel `≤ linearFuel 64 32 n = calleeStepBound` AND execution-derived `peakStack = 0 ≤ 8`
via `execK1MemPeakStack` in **100% pure Lean 4.35 kernel**! -/
theorem k1_fast_resource_sound (contractHash : String := byteClassScannerContractHash) :
    CalleeResourceSound execK1MemCallee execK1MemPeakStack k1FastBytes
      (byteClassScannerContract contractHash) := by
  intro init _writable _halign hpre
  rcases hpre with ⟨hn, _, _, _⟩
  let st0 := initMemStateFromAbi [(init.rsi, 8#64)] { init with readable := [(init.rdi, init.rdx)] }
  have hex_top : ∀ f, execK1MemCallee k1FastBytes _writable f init =
      execMemLoop f k1FastDecoded 0 init.retAddr st0 := by
    intro f; unfold execK1MemCallee execX86MemAbi; rw [decodeProgram_k1FastBytes]; rfl
  have hpeak_top : ∀ f, execK1MemPeakStack k1FastBytes _writable f init =
      execMemLoopPeakStack f k1FastDecoded 0 init.retAddr init.rsp0 st0 0 := by
    intro f; unfold execK1MemPeakStack; rw [decodeProgram_k1FastBytes]
  by_cases h0 : init.rdx.toNat = 0
  · have hzeq : init.rdx = 0#64 := bv64_toNat_zero_eq init.rdx h0
    have hloop : execMemLoop 8 k1FastDecoded 0 init.retAddr st0 =
        some { rax := 0#64, rbx := init.rbx0, rbp := init.rbp0,
               r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
               rsp := init.rsp0 + 8#64, retPc := init.retAddr,
               flags := logicFlags (0#64 &&& 0#64),
               mem := writeU64 init.mem0 init.rsi 0#64 } := by
      rw [execMemLoop_step find_k1Fast_0]; dsimp only
      simp only [execMemInstr, regEqb, setReg64]
      rw [execMemLoop_step find_k1Fast_2]; dsimp only
      simp only [execMemInstr, getReg64, st0, initMemStateFromAbi, hzeq]
      rw [execMemLoop_step find_k1Fast_5]; dsimp only
      rw [bv64_test_jle_zero]; simp only [cond]
      exact k1Fast_epilogue 3 init.retAddr _ rfl rfl rfl rfl rfl
    have hpeak : execK1MemPeakStack k1FastBytes _writable 8 init = some 0 := by
      rw [hpeak_top]
      exact execMemLoopPeakStack_of_nonAllocFrom 8 k1FastDecoded 0 0 init.retAddr init.rsp0 st0 0 _
        k1Fast_nonAlloc_all (Nat.le_refl _) (by decide) rfl (by simp [st0]) (Nat.le_refl _) hloop
    have hfuel_le : 8 ≤ (byteClassScannerContract contractHash).calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 := by
      simp only [byteClassScannerContract, X86_64LoopInv.linearFuel]; omega
    refine ⟨8, 0, _, hfuel_le, Nat.zero_le _, by rw [hex_top]; exact hloop, hpeak, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [byteClassScannerContract, h0, countRespRange, countPredRange]
    · intro addr; simp [byteClassScannerContract, h0, countRespRange, countPredRange]
  · have hpos : 0 < init.rdx.toNat := Nat.pos_of_ne_zero h0
    have hstep0 : ∀ f, execMemLoop (f + 6) k1FastDecoded 0 init.retAddr st0 =
        execMemLoop f k1FastDecoded 32 init.retAddr
          { st0 with rax := 0#64, r8 := 0x04002c1000002400#64,
                     flags := logicFlags (init.rdx &&& init.rdx) } := by
      intro f
      rw [execMemLoop_step find_k1Fast_0]; dsimp only
      simp only [execMemInstr, regEqb, setReg64]
      rw [execMemLoop_step find_k1Fast_2]; dsimp only
      simp only [execMemInstr, getReg64, st0, initMemStateFromAbi]
      rw [execMemLoop_step find_k1Fast_5]; dsimp only
      rw [bv64_test_jle_pos init.rdx hpos hn]; simp only [cond]
      rw [execMemLoop_step find_k1Fast_7]; dsimp only
      simp only [execMemInstr, setReg64]
      rw [execMemLoop_step find_k1Fast_17]; dsimp only
      simp only [execMemInstr]
      rw [execMemLoop_step find_k1Fast_27]; dsimp only
      simp only [execMemInstr]
    rcases k1Fast_loop_run init.rdx.toNat 0 init.retAddr
        { st0 with rax := 0#64, r8 := 0x04002c1000002400#64,
                   flags := logicFlags (init.rdx &&& init.rdx) }
        init.rdi init.rdx (Nat.zero_add _) hpos (by simp [countRespRange, countPredRange])
        rfl rfl (by simp [st0]) (by simp [st0]) rfl rfl rfl rfl rfl with
      ⟨post, hloop, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hloop_full : execMemLoop ((init.rdx.toNat * 11 + 2) + 6) k1FastDecoded 0 init.retAddr st0 = some post := by
      rw [hstep0]; exact hloop
    have hpeak : execK1MemPeakStack k1FastBytes _writable ((init.rdx.toNat * 11 + 2) + 6) init = some 0 := by
      rw [hpeak_top]
      exact execMemLoopPeakStack_of_nonAllocFrom _ k1FastDecoded 0 0 init.retAddr init.rsp0 st0 0 post
        k1Fast_nonAlloc_all (Nat.le_refl _) (by decide) rfl (by simp [st0]) (Nat.le_refl _) hloop_full
    have hfuel_le : (init.rdx.toNat * 11 + 2) + 6 ≤
        (byteClassScannerContract contractHash).calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 := by
      simp only [byteClassScannerContract, X86_64LoopInv.linearFuel]; omega
    refine ⟨(init.rdx.toNat * 11 + 2) + 6, 0, post, hfuel_le, Nat.zero_le _,
      by rw [hex_top]; exact hloop_full, hpeak, ?_, ?_,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    · simpa [byteClassScannerContract, st0] using hrax
    · intro addr; simpa [byteClassScannerContract, st0] using congrFun hmem addr

/-- **Implementation 2 (`k1FastBytes`, 69 B 64-bit bitmask-shift)** satisfies `byteClassScannerContract`
in **100% pure Lean 4.35 kernel** (ZERO `bv_decide` axioms)! -/
theorem k1_fast_callee_sound (contractHash : String := byteClassScannerContractHash) :
    CalleeSound execK1MemCallee k1FastBytes (byteClassScannerContract contractHash) := by
  intro init writable halign hpre
  rcases k1_fast_resource_sound contractHash init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

/-! ### 2B. Pure-Kernel Proof for `k1BaseBytes` (101 B, naive scalar equality-tree) -/

private def k1BaseDecoded : List DecodedMemInstr := [
  ⟨0, 3, .testRR .w64 .rdx .rdx⟩,
  ⟨3, 5, .jcc .le 95⟩,
  ⟨5, 6, .push .rbx⟩,
  ⟨6, 8, .aluRR .w32 .xor .rax .rax⟩,
  ⟨8, 16, .nop⟩,
  ⟨16, 19, .loadZx8 .rcx { base := some .rdi, index := none, disp := none }⟩,
  ⟨19, 22, .alu8RI .cmp (.lo .rcx) 0x24#8⟩,
  ⟨22, 26, .setcc .e (.lo .r8)⟩,
  ⟨26, 29, .alu8RI .cmp (.lo .rcx) 0x2b#8⟩,
  ⟨29, 33, .setcc .e (.lo .r9)⟩,
  ⟨33, 36, .alu8RI .cmp (.lo .rcx) 0x3a#8⟩,
  ⟨36, 40, .setcc .e (.lo .r10)⟩,
  ⟨40, 43, .alu8RI .cmp (.lo .rcx) 0x2d#8⟩,
  ⟨43, 47, .setcc .e (.lo .r11)⟩,
  ⟨47, 50, .alu8RI .cmp (.lo .rcx) 0x0d#8⟩,
  ⟨50, 53, .setcc .e (.lo .rbx)⟩,
  ⟨53, 56, .alu8RR .or (.lo .r9) (.lo .r8)⟩,
  ⟨56, 59, .alu8RR .or (.lo .r11) (.lo .r10)⟩,
  ⟨59, 62, .alu8RR .or (.lo .r11) (.lo .r9)⟩,
  ⟨62, 65, .alu8RI .and (.lo .rcx) 0xdf#8⟩,
  ⟨65, 68, .alu8RI .cmp (.lo .rcx) 0x0a#8⟩,
  ⟨68, 71, .setcc .e (.lo .rcx)⟩,
  ⟨71, 73, .alu8RR .or (.lo .rcx) (.lo .rbx)⟩,
  ⟨73, 76, .alu8RR .or (.lo .rcx) (.lo .r11)⟩,
  ⟨76, 79, .movzx8 .rcx (.lo .rcx)⟩,
  ⟨79, 82, .aluRR .w64 .add .rax .rcx⟩,
  ⟨82, 85, .inc .w64 .rdi⟩,
  ⟨85, 88, .dec .w64 .rdx⟩,
  ⟨88, 90, .jcc .ne 16⟩,
  ⟨90, 91, .pop .rbx⟩,
  ⟨91, 94, .store .w64 { base := some .rsi, index := none, disp := none } .rax⟩,
  ⟨94, 95, .ret⟩,
  ⟨95, 97, .aluRR .w32 .xor .rax .rax⟩,
  ⟨97, 100, .store .w64 { base := some .rsi, index := none, disp := none } .rax⟩,
  ⟨100, 101, .ret⟩
]

set_option maxRecDepth 4096 in
private theorem decodeProgram_k1BaseBytes : decodeProgram k1BaseBytes = some k1BaseDecoded := by
  decide

private theorem find_k1Base_0  : findInstr k1BaseDecoded 0  = some ⟨0, 3, .testRR .w64 .rdx .rdx⟩ := rfl
private theorem find_k1Base_3  : findInstr k1BaseDecoded 3  = some ⟨3, 5, .jcc .le 95⟩ := rfl
private theorem find_k1Base_5  : findInstr k1BaseDecoded 5  = some ⟨5, 6, .push .rbx⟩ := rfl
private theorem find_k1Base_6  : findInstr k1BaseDecoded 6  = some ⟨6, 8, .aluRR .w32 .xor .rax .rax⟩ := rfl
private theorem find_k1Base_8  : findInstr k1BaseDecoded 8  = some ⟨8, 16, .nop⟩ := rfl
private theorem find_k1Base_16 : findInstr k1BaseDecoded 16 = some ⟨16, 19, .loadZx8 .rcx { base := some .rdi, index := none, disp := none }⟩ := rfl
private theorem find_k1Base_19 : findInstr k1BaseDecoded 19 = some ⟨19, 22, .alu8RI .cmp (.lo .rcx) 0x24#8⟩ := rfl
private theorem find_k1Base_22 : findInstr k1BaseDecoded 22 = some ⟨22, 26, .setcc .e (.lo .r8)⟩ := rfl
private theorem find_k1Base_26 : findInstr k1BaseDecoded 26 = some ⟨26, 29, .alu8RI .cmp (.lo .rcx) 0x2b#8⟩ := rfl
private theorem find_k1Base_29 : findInstr k1BaseDecoded 29 = some ⟨29, 33, .setcc .e (.lo .r9)⟩ := rfl
private theorem find_k1Base_33 : findInstr k1BaseDecoded 33 = some ⟨33, 36, .alu8RI .cmp (.lo .rcx) 0x3a#8⟩ := rfl
private theorem find_k1Base_36 : findInstr k1BaseDecoded 36 = some ⟨36, 40, .setcc .e (.lo .r10)⟩ := rfl
private theorem find_k1Base_40 : findInstr k1BaseDecoded 40 = some ⟨40, 43, .alu8RI .cmp (.lo .rcx) 0x2d#8⟩ := rfl
private theorem find_k1Base_43 : findInstr k1BaseDecoded 43 = some ⟨43, 47, .setcc .e (.lo .r11)⟩ := rfl
private theorem find_k1Base_47 : findInstr k1BaseDecoded 47 = some ⟨47, 50, .alu8RI .cmp (.lo .rcx) 0x0d#8⟩ := rfl
private theorem find_k1Base_50 : findInstr k1BaseDecoded 50 = some ⟨50, 53, .setcc .e (.lo .rbx)⟩ := rfl
private theorem find_k1Base_53 : findInstr k1BaseDecoded 53 = some ⟨53, 56, .alu8RR .or (.lo .r9) (.lo .r8)⟩ := rfl
private theorem find_k1Base_56 : findInstr k1BaseDecoded 56 = some ⟨56, 59, .alu8RR .or (.lo .r11) (.lo .r10)⟩ := rfl
private theorem find_k1Base_59 : findInstr k1BaseDecoded 59 = some ⟨59, 62, .alu8RR .or (.lo .r11) (.lo .r9)⟩ := rfl
private theorem find_k1Base_62 : findInstr k1BaseDecoded 62 = some ⟨62, 65, .alu8RI .and (.lo .rcx) 0xdf#8⟩ := rfl
private theorem find_k1Base_65 : findInstr k1BaseDecoded 65 = some ⟨65, 68, .alu8RI .cmp (.lo .rcx) 0x0a#8⟩ := rfl
private theorem find_k1Base_68 : findInstr k1BaseDecoded 68 = some ⟨68, 71, .setcc .e (.lo .rcx)⟩ := rfl
private theorem find_k1Base_71 : findInstr k1BaseDecoded 71 = some ⟨71, 73, .alu8RR .or (.lo .rcx) (.lo .rbx)⟩ := rfl
private theorem find_k1Base_73 : findInstr k1BaseDecoded 73 = some ⟨73, 76, .alu8RR .or (.lo .rcx) (.lo .r11)⟩ := rfl
private theorem find_k1Base_76 : findInstr k1BaseDecoded 76 = some ⟨76, 79, .movzx8 .rcx (.lo .rcx)⟩ := rfl
private theorem find_k1Base_79 : findInstr k1BaseDecoded 79 = some ⟨79, 82, .aluRR .w64 .add .rax .rcx⟩ := rfl
private theorem find_k1Base_82 : findInstr k1BaseDecoded 82 = some ⟨82, 85, .inc .w64 .rdi⟩ := rfl
private theorem find_k1Base_85 : findInstr k1BaseDecoded 85 = some ⟨85, 88, .dec .w64 .rdx⟩ := rfl
private theorem find_k1Base_88 : findInstr k1BaseDecoded 88 = some ⟨88, 90, .jcc .ne 16⟩ := rfl
private theorem find_k1Base_90 : findInstr k1BaseDecoded 90 = some ⟨90, 91, .pop .rbx⟩ := rfl
private theorem find_k1Base_91 : findInstr k1BaseDecoded 91 = some ⟨91, 94, .store .w64 { base := some .rsi, index := none, disp := none } .rax⟩ := rfl
private theorem find_k1Base_94 : findInstr k1BaseDecoded 94 = some ⟨94, 95, .ret⟩ := rfl
private theorem find_k1Base_95 : findInstr k1BaseDecoded 95 = some ⟨95, 97, .aluRR .w32 .xor .rax .rax⟩ := rfl
private theorem find_k1Base_97 : findInstr k1BaseDecoded 97 = some ⟨97, 100, .store .w64 { base := some .rsi, index := none, disp := none } .rax⟩ := rfl
private theorem find_k1Base_100 : findInstr k1BaseDecoded 100 = some ⟨100, 101, .ret⟩ := rfl

private theorem maskFF_lo8_false :
    ∀ j : Fin 8, (0xFFFFFFFFFFFFFF00#64 : BitVec 64)[j.val]'(Nat.lt_trans j.isLt (by decide : 8 < 64)) = false := by
  decide

private theorem extract8_set8_lo (x : BitVec 64) (v : BitVec 8) :
    BitVec.extractLsb' 0 8 ((x &&& 0xFFFFFFFFFFFFFF00#64) ||| BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : (0xFFFFFFFFFFFFFF00#64 : BitVec 64)[i]'(by omega) = false := maskFF_lo8_false ⟨i, hi⟩
  have hi64 : i < 64 := by omega
  simp [hi, hi64, hmask]

private theorem k1Base_byte_tree_exact (b : BitVec 8) :
    let e24 : BitVec 8 := cond (b - 0x24#8 == 0#8) 1#8 0#8
    let e2b : BitVec 8 := cond (b - 0x2b#8 == 0#8) 1#8 0#8
    let e3a : BitVec 8 := cond (b - 0x3a#8 == 0#8) 1#8 0#8
    let e2d : BitVec 8 := cond (b - 0x2d#8 == 0#8) 1#8 0#8
    let e0d : BitVec 8 := cond (b - 0x0d#8 == 0#8) 1#8 0#8
    let e0a : BitVec 8 := cond ((b &&& 0xdf#8) - 0x0a#8 == 0#8) 1#8 0#8
    let res : BitVec 8 := (e0a ||| e0d) ||| ((e2d ||| e3a) ||| (e2b ||| e24))
    BitVec.zeroExtend 64 res = (if isRespCtrlByte b then 1#64 else 0#64) := by
  revert b; decide

private theorem k1Base_epilogue (f : Nat) (retAddr : BitVec 64) (st : MemState) (rbxOrig : BitVec 64)
    (hwr : st.writable = [(st.rsi, 8#64)])
    (hflt : st.fault = false) (hrd : st.rspDirty = false)
    (hstk : st.stack = [0#64]) (hsm : readU64 st.stackMem st.rsp = rbxOrig) (hsa : st.stackAlloc = 0) :
    execMemLoop (f + 3) k1BaseDecoded 90 retAddr st =
      some { rax := st.rax, rbx := rbxOrig, rbp := st.rbp, r12 := st.r12, r13 := st.r13,
             r14 := st.r14, r15 := st.r15, rsp := st.rsp + 8#64 + 8#64, retPc := retAddr,
             flags := st.flags, mem := writeU64 st.mem st.rsi st.rax } := by
  rw [execMemLoop_step find_k1Base_90]; dsimp only
  simp only [execMemInstr, hrd, hsa, hstk, hsm, setReg64]
  rw [execMemLoop_step find_k1Base_91]; dsimp only
  simp only [execMemInstr, evalMemAddr, getReg64, writeMem64Checked, hwr, inAnyRangeSpanB_self8,
    writeU64Cond_true, hflt, Bool.not_true, Bool.or_false]
  rw [execMemLoop_step find_k1Base_94]; dsimp only
  simp only [cond]

private theorem k1Base_body_step_p1 (f : Nat) (retAddr : BitVec 64) (st : MemState)
    (base n : BitVec 64) (k : Nat) (hk : k < n.toNat)
    (hread : st.readable = [(base, n)])
    (hrdi : st.rdi = base + BitVec.ofNat 64 k)
    (hflt : st.fault = false) (hsa : st.stackAlloc = 0) :
    let b := readU8Bv st.mem (base + BitVec.ofNat 64 k)
    let e24 : BitVec 8 := cond (b - 0x24#8 == 0#8) 1#8 0#8
    let e2b : BitVec 8 := cond (b - 0x2b#8 == 0#8) 1#8 0#8
    let e3a : BitVec 8 := cond (b - 0x3a#8 == 0#8) 1#8 0#8
    let e2d : BitVec 8 := cond (b - 0x2d#8 == 0#8) 1#8 0#8
    let e0d : BitVec 8 := cond (b - 0x0d#8 == 0#8) 1#8 0#8
    ∃ st1,
      execMemLoop (f + 11) k1BaseDecoded 16 retAddr st =
        execMemLoop f k1BaseDecoded 53 retAddr st1 ∧
      BitVec.extractLsb' 0 8 st1.rcx = b ∧
      BitVec.extractLsb' 0 8 st1.r8 = e24 ∧
      BitVec.extractLsb' 0 8 st1.r9 = e2b ∧
      BitVec.extractLsb' 0 8 st1.r10 = e3a ∧
      BitVec.extractLsb' 0 8 st1.r11 = e2d ∧
      BitVec.extractLsb' 0 8 st1.rbx = e0d ∧
      st1.rax = st.rax ∧ st1.rdi = st.rdi ∧ st1.rdx = st.rdx ∧
      st1.rsi = st.rsi ∧ st1.rbp = st.rbp ∧
      st1.r12 = st.r12 ∧ st1.r13 = st.r13 ∧ st1.r14 = st.r14 ∧ st1.r15 = st.r15 ∧
      st1.rsp = st.rsp ∧ st1.mem = st.mem ∧ st1.stackMem = st.stackMem ∧ st1.readable = st.readable ∧
      st1.writable = st.writable ∧ st1.fault = false ∧
      st1.rspDirty = st.rspDirty ∧ st1.stack = st.stack ∧ st1.stackAlloc = st.stackAlloc := by
  have hauth : inAnyRangeSpanB (base + BitVec.ofNat 64 k) 1 st.readable = true := by
    rw [hread]; exact inAnyRangeSpanB_byte_self base n k hk
  let b := readU8Bv st.mem (base + BitVec.ofNat 64 k)
  have hb8 : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU8Bv st.mem (base + BitVec.ofNat 64 k))) =
      readU8Bv st.mem (base + BitVec.ofNat 64 k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
  rw [execMemLoop_step find_k1Base_16]; dsimp only
  simp only [execMemInstr, evalMemAddr, getReg64, hrdi, readMem8Checked, canReadCaller, hauth,
    Bool.true_or, hsa, Bool.not_true, Bool.or_false, hflt, setReg64]
  rw [execMemLoop_step find_k1Base_19]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, hb8]
  rw [execMemLoop_step find_k1Base_22]; dsimp only
  simp only [execMemInstr, evalCond, aluEval, subFlags, setReg8, getReg64, setReg64]
  rw [execMemLoop_step find_k1Base_26]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, hb8]
  rw [execMemLoop_step find_k1Base_29]; dsimp only
  simp only [execMemInstr, evalCond, aluEval, subFlags, setReg8, getReg64, setReg64]
  rw [execMemLoop_step find_k1Base_33]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, hb8]
  rw [execMemLoop_step find_k1Base_36]; dsimp only
  simp only [execMemInstr, evalCond, aluEval, subFlags, setReg8, getReg64, setReg64]
  rw [execMemLoop_step find_k1Base_40]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, hb8]
  rw [execMemLoop_step find_k1Base_43]; dsimp only
  simp only [execMemInstr, evalCond, aluEval, subFlags, setReg8, getReg64, setReg64]
  rw [execMemLoop_step find_k1Base_47]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, hb8]
  rw [execMemLoop_step find_k1Base_50]; dsimp only
  simp only [execMemInstr, evalCond, aluEval, subFlags, setReg8, getReg64, setReg64]
  refine ⟨_, rfl, hb8,
    extract8_set8_lo _ _, extract8_set8_lo _ _, extract8_set8_lo _ _,
    extract8_set8_lo _ _, extract8_set8_lo _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem k1Base_body_step_p2_gen (f : Nat) (retAddr : BitVec 64) (st1 : MemState)
    (base n : BitVec 64) (k : Nat) (hk : k < n.toNat)
    (b v24 v2b v3a v2d v0d : BitVec 8)
    (hrcx : BitVec.extractLsb' 0 8 st1.rcx = b)
    (hr8  : BitVec.extractLsb' 0 8 st1.r8  = v24)
    (hr9  : BitVec.extractLsb' 0 8 st1.r9  = v2b)
    (hr10 : BitVec.extractLsb' 0 8 st1.r10 = v3a)
    (hr11 : BitVec.extractLsb' 0 8 st1.r11 = v2d)
    (hrbx : BitVec.extractLsb' 0 8 st1.rbx = v0d)
    (hrdi : st1.rdi = base + BitVec.ofNat 64 k)
    (hrdx : st1.rdx = n - BitVec.ofNat 64 k) :
    let e0a : BitVec 8 := cond ((b &&& 0xdf#8) - 0x0a#8 == 0#8) 1#8 0#8
    ∃ st2,
      execMemLoop (f + 13) k1BaseDecoded 53 retAddr st1 =
        execMemLoop f k1BaseDecoded (if k + 1 = n.toNat then 90 else 16) retAddr st2 ∧
      st2.rax = st1.rax + BitVec.zeroExtend 64 ((e0a ||| v0d) ||| ((v2d ||| v3a) ||| (v2b ||| v24))) ∧
      st2.rdi = base + BitVec.ofNat 64 (k + 1) ∧
      st2.rdx = n - BitVec.ofNat 64 (k + 1) ∧
      st2.rsi = st1.rsi ∧ st2.rbp = st1.rbp ∧
      st2.r12 = st1.r12 ∧ st2.r13 = st1.r13 ∧ st2.r14 = st1.r14 ∧ st2.r15 = st1.r15 ∧
      st2.rsp = st1.rsp ∧ st2.mem = st1.mem ∧ st2.stackMem = st1.stackMem ∧ st2.readable = st1.readable ∧
      st2.writable = st1.writable ∧ st2.fault = st1.fault ∧
      st2.rspDirty = st1.rspDirty ∧ st2.stack = st1.stack ∧ st2.stackAlloc = st1.stackAlloc := by
  rw [execMemLoop_step find_k1Base_53]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg8, setReg64, aluEval, hr9, hr8]
  rw [execMemLoop_step find_k1Base_56]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg8, setReg64, aluEval, hr11, hr10]
  rw [execMemLoop_step find_k1Base_59]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg8, setReg64, aluEval, extract8_set8_lo]
  rw [execMemLoop_step find_k1Base_62]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg8, setReg64, aluEval, hrcx]
  rw [execMemLoop_step find_k1Base_65]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, aluEval, extract8_set8_lo]
  rw [execMemLoop_step find_k1Base_68]; dsimp only
  simp only [execMemInstr, evalCond, subFlags, setReg8, getReg64, setReg64]
  rw [execMemLoop_step find_k1Base_71]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg8, setReg64, aluEval, extract8_set8_lo, hrbx]
  rw [execMemLoop_step find_k1Base_73]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg8, setReg64, aluEval, extract8_set8_lo]
  rw [execMemLoop_step find_k1Base_76]; dsimp only
  simp only [execMemInstr, getReg8, getReg64, setReg64, extract8_set8_lo]
  rw [execMemLoop_step find_k1Base_79]; dsimp only
  simp only [execMemInstr, getReg64, setReg64, aluEval]
  rw [execMemLoop_step find_k1Base_82]; dsimp only
  simp only [execMemInstr, getReg64, setReg64, hrdi]
  rw [execMemLoop_step find_k1Base_85]; dsimp only
  simp only [execMemInstr, getReg64, setReg64, hrdx]
  rw [execMemLoop_step find_k1Base_88]; dsimp only
  rw [bv64_dec_jne_subFlags n k hk]; dsimp only
  by_cases hlast : k + 1 = n.toNat
  · have hite : (if k + 1 = n.toNat then 90 else 16) = 90 := by simp [hlast]
    rw [decide_eq_true hlast, hite]; dsimp only [Bool.not_true, cond]
    exact ⟨_, rfl, rfl, bv64_add_ofNat_succ base k, bv64_sub_ofNat_succ n k,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hite : (if k + 1 = n.toNat then 90 else 16) = 16 := by simp [hlast]
    rw [decide_eq_false hlast, hite]; dsimp only [Bool.not_false, cond]
    exact ⟨_, rfl, rfl, bv64_add_ofNat_succ base k, bv64_sub_ofNat_succ n k,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem k1Base_body_step_p2 (f : Nat) (retAddr : BitVec 64) (st1 : MemState)
    (base n : BitVec 64) (k : Nat) (hk : k < n.toNat) (b : BitVec 8)
    (hrcx : BitVec.extractLsb' 0 8 st1.rcx = b)
    (hr8  : BitVec.extractLsb' 0 8 st1.r8  = cond (b - 0x24#8 == 0#8) 1#8 0#8)
    (hr9  : BitVec.extractLsb' 0 8 st1.r9  = cond (b - 0x2b#8 == 0#8) 1#8 0#8)
    (hr10 : BitVec.extractLsb' 0 8 st1.r10 = cond (b - 0x3a#8 == 0#8) 1#8 0#8)
    (hr11 : BitVec.extractLsb' 0 8 st1.r11 = cond (b - 0x2d#8 == 0#8) 1#8 0#8)
    (hrbx : BitVec.extractLsb' 0 8 st1.rbx = cond (b - 0x0d#8 == 0#8) 1#8 0#8)
    (hrdi : st1.rdi = base + BitVec.ofNat 64 k)
    (hrdx : st1.rdx = n - BitVec.ofNat 64 k) :
    ∃ st2,
      execMemLoop (f + 13) k1BaseDecoded 53 retAddr st1 =
        execMemLoop f k1BaseDecoded (if k + 1 = n.toNat then 90 else 16) retAddr st2 ∧
      st2.rax = st1.rax + (if isRespCtrlByte b then 1#64 else 0#64) ∧
      st2.rdi = base + BitVec.ofNat 64 (k + 1) ∧
      st2.rdx = n - BitVec.ofNat 64 (k + 1) ∧
      st2.rsi = st1.rsi ∧ st2.rbp = st1.rbp ∧
      st2.r12 = st1.r12 ∧ st2.r13 = st1.r13 ∧ st2.r14 = st1.r14 ∧ st2.r15 = st1.r15 ∧
      st2.rsp = st1.rsp ∧ st2.mem = st1.mem ∧ st2.stackMem = st1.stackMem ∧ st2.readable = st1.readable ∧
      st2.writable = st1.writable ∧ st2.fault = st1.fault ∧
      st2.rspDirty = st1.rspDirty ∧ st2.stack = st1.stack ∧ st2.stackAlloc = st1.stackAlloc := by
  rcases k1Base_body_step_p2_gen f retAddr st1 base n k hk b _ _ _ _ _
      hrcx hr8 hr9 hr10 hr11 hrbx hrdi hrdx with
    ⟨st2, h1, h2, hrest⟩
  exact ⟨st2, h1, by rw [h2, k1Base_byte_tree_exact b], hrest⟩

private theorem k1Base_loop_run (rem : Nat) :
    ∀ (k : Nat) (retAddr : BitVec 64) (st : MemState) (base n rbxOrig : BitVec 64),
      k + rem = n.toNat → 1 ≤ rem →
      st.rax = countRespRange st.mem base 0 k →
      st.readable = [(base, n)] →
      st.writable = [(st.rsi, 8#64)] →
      st.rdi = base + BitVec.ofNat 64 k →
      st.rdx = n - BitVec.ofNat 64 k →
      st.fault = false → st.rspDirty = false →
      st.stack = [0#64] → readU64 st.stackMem st.rsp = rbxOrig → st.stackAlloc = 0 →
      ∃ post,
        execMemLoop (rem * 24 + 3) k1BaseDecoded 16 retAddr st = some post ∧
        post.rax = countRespRange st.mem base 0 n.toNat ∧
        post.mem = writeU64 st.mem st.rsi (countRespRange st.mem base 0 n.toNat) ∧
        post.rbx = rbxOrig ∧ post.rbp = st.rbp ∧
        post.r12 = st.r12 ∧ post.r13 = st.r13 ∧
        post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
        post.rsp = st.rsp + 8#64 + 8#64 ∧ post.retPc = retAddr := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ r ih =>
    intro k retAddr st base n rbxOrig hsum _ hrax hread hwr hrdi hrdx hflt hrd hstk hsm hsa
    have hk : k < n.toNat := by omega
    have hfuel_eq : (r + 1) * 24 + 3 = ((r * 24 + 3) + 13) + 11 := by omega
    rw [hfuel_eq]
    rcases k1Base_body_step_p1 ((r * 24 + 3) + 13) retAddr st base n k hk hread hrdi hflt hsa with
      ⟨st1, hp1, hrcx1, hr81, hr91, hr101, hr111, hrbx1, hrax1, hrdi1, hrdx1, hrsi1, hrbp1,
        hr121, hr131, hr141, hr151, hrsp1, hmem1, hsm1, hread1, hwr1, hflt1, hrd1, hstk1, hsa1⟩
    rw [hp1]
    rcases k1Base_body_step_p2 (r * 24 + 3) retAddr st1 base n k hk
        (readU8Bv st.mem (base + BitVec.ofNat 64 k))
        hrcx1 hr81 hr91 hr101 hr111 hrbx1 (hrdi1.trans hrdi) (hrdx1.trans hrdx) with
      ⟨st2, hp2, hrax2, hrdi2, hrdx2, hrsi2, hrbp2, hr122, hr132, hr142, hr152,
        hrsp2, hmem2, hsm2, hread2, hwr2, hflt2, hrd2, hstk2, hsa2⟩
    have hcnt2 : st2.rax = countRespRange st.mem base 0 (k + 1) := by
      rw [hrax2, hrax1, hrax]; simp [countRespRange, countPredRange]
    have hsm' : readU64 st2.stackMem st2.rsp = rbxOrig := by
      rw [hsm2, hsm1, hrsp2, hrsp1]; exact hsm
    cases r with
    | zero =>
      have hlast : k + 1 = n.toNat := by omega
      simp only [hlast, ↓reduceIte] at hp2
      rw [hp2]
      have hwr'' : st2.writable = [(st2.rsi, 8#64)] := by rw [hwr2, hwr1, hrsi2, hrsi1]; exact hwr
      have hepi := k1Base_epilogue 0 retAddr st2 rbxOrig hwr'' (hflt2.trans hflt1)
        (hrd2.trans (hrd1.trans hrd)) (hstk2.trans (hstk1.trans hstk)) hsm' (hsa2.trans (hsa1.trans hsa))
      rw [Nat.zero_add] at hepi
      refine ⟨_, hepi, ?_, ?_, rfl, hrbp2.trans hrbp1, hr122.trans hr121, hr132.trans hr131,
        hr142.trans hr141, hr152.trans hr151, by rw [hrsp2, hrsp1], rfl⟩
      · rw [hcnt2, hlast]
      · rw [hmem2, hmem1, hrsi2, hrsi1, hcnt2, hlast]
    | succ r' =>
      have hnotlast : ¬ (k + 1 = n.toNat) := by omega
      simp only [hnotlast, ↓reduceIte] at hp2
      rw [hp2]
      have hwr'' : st2.writable = [(st2.rsi, 8#64)] := by rw [hwr2, hwr1, hrsi2, hrsi1]; exact hwr
      rcases ih (k + 1) retAddr st2 base n rbxOrig (by omega) (by omega)
          (by rw [hmem2, hmem1]; exact hcnt2) (hread2.trans (hread1.trans hread)) hwr'' hrdi2 hrdx2
          (hflt2.trans hflt1) (hrd2.trans (hrd1.trans hrd))
          (hstk2.trans (hstk1.trans hstk)) hsm' (hsa2.trans (hsa1.trans hsa)) with
        ⟨post, hloop, hp_rax, hp_mem, hp_rbx, hp_rbp, hp_r12, hp_r13, hp_r14, hp_r15, hp_rsp, hp_ret⟩
      exact ⟨post, hloop, by rw [hp_rax, hmem2, hmem1],
        by rw [hp_mem, hmem2, hmem1, hrsi2, hrsi1],
        hp_rbx, hp_rbp.trans (hrbp2.trans hrbp1),
        hp_r12.trans (hr122.trans hr121), hp_r13.trans (hr132.trans hr131),
        hp_r14.trans (hr142.trans hr141), hp_r15.trans (hr152.trans hr151),
        hp_rsp.trans (by rw [hrsp2, hrsp1]), hp_ret⟩

private theorem k1Base_nonAlloc_from16 : k1MemProgNonAllocFrom 16 k1BaseDecoded = true := by
  decide

private theorem execMemLoopPeakStack_step {f : Nat} {prog : List DecodedMemInstr}
    {pc : Nat} {retAddr rsp0 : BitVec 64} {st : MemState} {peak : Nat} {di : DecodedMemInstr}
    (hf : findInstr prog pc = some di) :
    execMemLoopPeakStack (f + 1) prog pc retAddr rsp0 st peak =
      let curPeak := Nat.max peak (Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat)
      match di.instr with
      | .ret =>
          match st.rspDirty, st.stack, st.stackAlloc with
          | false, [], 0 => cond st.fault none (some curPeak)
          | _, _, _ => none
      | .jmp target => execMemLoopPeakStack f prog target retAddr rsp0 st curPeak
      | .jcc cc target =>
          match evalCond cc st.flags with
          | none => none
          | some b =>
              cond b
                (execMemLoopPeakStack f prog target retAddr rsp0 st curPeak)
                (execMemLoopPeakStack f prog di.nextPc retAddr rsp0 st curPeak)
      | other =>
          match execMemInstr st other with
          | none => none
          | some st' => execMemLoopPeakStack f prog di.nextPc retAddr rsp0 st' curPeak := by
  change (let curPeak := Nat.max peak (Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat)
          match findInstr prog pc with
          | none => none
          | some di =>
              match di.instr with
              | .ret =>
                  match st.rspDirty, st.stack, st.stackAlloc with
                  | false, [], 0 => cond st.fault none (some curPeak)
                  | _, _, _ => none
              | .jmp target => execMemLoopPeakStack f prog target retAddr rsp0 st curPeak
              | .jcc cc target =>
                  match evalCond cc st.flags with
                  | none => none
                  | some b =>
                      cond b
                        (execMemLoopPeakStack f prog target retAddr rsp0 st curPeak)
                        (execMemLoopPeakStack f prog di.nextPc retAddr rsp0 st curPeak)
              | other =>
                  match execMemInstr st other with
                  | none => none
                  | some st' => execMemLoopPeakStack f prog di.nextPc retAddr rsp0 st' curPeak) = _
  rw [hf]

/-- **Implementation 1 Resource-Soundness (`k1_base_resource_sound`, 101 B naive scalar)**:
proves exact fuel `≤ linearFuel 64 32 n = calleeStepBound` AND **execution-derived peak stack**
via `execK1MemPeakStack`: genuinely observes `peakStack = 0 B` when `rdx = 0` and
`peakStack = 8 B` when `rdx > 0` (from `push rbx`!), both `≤ 8 = calleeStackBytes`! -/
theorem k1_base_resource_sound (contractHash : String := byteClassScannerContractHash) :
    CalleeResourceSound execK1MemCallee execK1MemPeakStack k1BaseBytes
      (byteClassScannerContract contractHash) := by
  intro init _writable _halign hpre
  rcases hpre with ⟨hn, _, _, _⟩
  let st0 := initMemStateFromAbi [(init.rsi, 8#64)] { init with readable := [(init.rdi, init.rdx)] }
  have hex_top : ∀ f, execK1MemCallee k1BaseBytes _writable f init =
      execMemLoop f k1BaseDecoded 0 init.retAddr st0 := by
    intro f; unfold execK1MemCallee execX86MemAbi; rw [decodeProgram_k1BaseBytes]; rfl
  have hpeak_top : ∀ f, execK1MemPeakStack k1BaseBytes _writable f init =
      execMemLoopPeakStack f k1BaseDecoded 0 init.retAddr init.rsp0 st0 0 := by
    intro f; unfold execK1MemPeakStack; rw [decodeProgram_k1BaseBytes]
  by_cases h0 : init.rdx.toNat = 0
  · have hzeq : init.rdx = 0#64 := bv64_toNat_zero_eq init.rdx h0
    have hloop : execMemLoop 8 k1BaseDecoded 0 init.retAddr st0 =
        some { rax := 0#64, rbx := init.rbx0, rbp := init.rbp0,
               r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
               rsp := init.rsp0 + 8#64, retPc := init.retAddr,
               flags := { zf := some true, sf := some false, of := some false, cf := some false },
               mem := writeU64 init.mem0 init.rsi 0#64 } := by
      rw [execMemLoop_step find_k1Base_0]; dsimp only
      simp only [execMemInstr, getReg64, st0, initMemStateFromAbi, hzeq]
      rw [execMemLoop_step find_k1Base_3]; dsimp only
      rw [bv64_test_jle_zero]; simp only [cond]
      rw [execMemLoop_step find_k1Base_95]; dsimp only
      simp only [execMemInstr, regEqb, setReg64]
      rw [execMemLoop_step find_k1Base_97]; dsimp only
      simp only [execMemInstr, evalMemAddr, getReg64, writeMem64Checked, inAnyRangeSpanB_self8,
        writeU64Cond_true, Bool.not_true, Bool.or_false]
      rw [execMemLoop_step find_k1Base_100]; dsimp only
      simp only [cond]
    have hpeak : execK1MemPeakStack k1BaseBytes _writable 8 init = some 0 := by
      rw [hpeak_top]
      rw [execMemLoopPeakStack_step find_k1Base_0]; dsimp only
      simp only [execMemInstr, getReg64, st0, initMemStateFromAbi, hzeq, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_3]; dsimp only
      rw [bv64_test_jle_zero]; simp only [cond, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_95]; dsimp only
      simp only [execMemInstr, regEqb, setReg64, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_97]; dsimp only
      simp only [execMemInstr, evalMemAddr, getReg64, writeMem64Checked, inAnyRangeSpanB_self8,
        writeU64Cond_true, Bool.not_true, Bool.or_false, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_100]; dsimp only
      simp only [cond, BitVec.sub_self]; rfl
    have hfuel_le : 8 ≤ (byteClassScannerContract contractHash).calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 := by
      simp only [byteClassScannerContract, X86_64LoopInv.linearFuel]; omega
    refine ⟨8, 0, _, hfuel_le, Nat.zero_le _, by rw [hex_top]; exact hloop, hpeak, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [byteClassScannerContract, h0, countRespRange, countPredRange]
    · intro addr; simp [byteClassScannerContract, h0, countRespRange, countPredRange]
  · have hpos : 0 < init.rdx.toNat := Nat.pos_of_ne_zero h0
    let st16 : MemState :=
      { st0 with rax := 0#64, rsp := init.rsp0 - 8#64,
                 stackMem := writeU64 st0.stackMem (init.rsp0 - 8#64) init.rbx0,
                 stack := [0#64],
                 flags := { zf := some true, sf := some false, of := some false, cf := some false } }
    have hstep0 : ∀ f, execMemLoop (f + 5) k1BaseDecoded 0 init.retAddr st0 =
        execMemLoop f k1BaseDecoded 16 init.retAddr st16 := by
      intro f
      rw [execMemLoop_step find_k1Base_0]; dsimp only
      simp only [execMemInstr, getReg64, st0, initMemStateFromAbi]
      rw [execMemLoop_step find_k1Base_3]; dsimp only
      rw [bv64_test_jle_pos init.rdx hpos hn]; simp only [cond]
      rw [execMemLoop_step find_k1Base_5]; dsimp only
      simp only [execMemInstr, getReg64, List.length_nil, Nat.ble]
      rw [execMemLoop_step find_k1Base_6]; dsimp only
      simp only [execMemInstr, regEqb, setReg64]
      rw [execMemLoop_step find_k1Base_8]; dsimp only
      simp only [execMemInstr]
      rfl
    have hdisp8 : (init.rsp0 - (init.rsp0 - 8#64)).toNat = 8 :=
      bv64_sub_sub_cancel_nat init.rsp0 8 (by decide)
    have hpeakStep0 : ∀ f, execMemLoopPeakStack (f + 5) k1BaseDecoded 0 init.retAddr init.rsp0 st0 0 =
        execMemLoopPeakStack f k1BaseDecoded 16 init.retAddr init.rsp0 st16 8 := by
      intro f
      rw [execMemLoopPeakStack_step find_k1Base_0]; dsimp only
      simp only [execMemInstr, getReg64, st0, initMemStateFromAbi, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_3]; dsimp only
      rw [bv64_test_jle_pos init.rdx hpos hn]; simp only [cond, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_5]; dsimp only
      simp only [execMemInstr, getReg64, List.length_nil, Nat.ble, BitVec.sub_self]
      rw [execMemLoopPeakStack_step find_k1Base_6]; dsimp only
      simp only [execMemInstr, regEqb, setReg64, hdisp8]
      rw [execMemLoopPeakStack_step find_k1Base_8]; dsimp only
      simp only [execMemInstr, hdisp8]
      rfl
    rcases k1Base_loop_run init.rdx.toNat 0 init.retAddr st16
        init.rdi init.rdx init.rbx0 (Nat.zero_add _) hpos (by simp [st16, countRespRange, countPredRange])
        rfl rfl (by simp [st16, st0]) (by simp [st16, st0]) rfl rfl rfl
        (by dsimp only [st16]; exact X86_64MemSem.readU64_writeU64_same _ _ _) rfl with
      ⟨post, hloop, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hpeak : execK1MemPeakStack k1BaseBytes _writable ((init.rdx.toNat * 24 + 3) + 5) init = some 8 := by
      rw [hpeak_top, hpeakStep0]
      exact execMemLoopPeakStack_of_nonAllocFrom _ k1BaseDecoded 16 16 init.retAddr init.rsp0 st16 8 post
        k1Base_nonAlloc_from16 (Nat.le_refl _) (by decide) rfl rfl (Nat.le_refl _) hloop
    have hfuel_le : (init.rdx.toNat * 24 + 3) + 5 ≤
        (byteClassScannerContract contractHash).calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 := by
      simp only [byteClassScannerContract, X86_64LoopInv.linearFuel]; omega
    refine ⟨(init.rdx.toNat * 24 + 3) + 5, 8, post, hfuel_le, Nat.le_refl _,
      by rw [hex_top, hstep0]; exact hloop, hpeak, ?_, ?_,
      hrbx, hrbp, hr12, hr13, hr14, hr15, ?_, hret⟩
    · simpa [byteClassScannerContract, st16, st0] using hrax
    · intro addr; simpa [byteClassScannerContract, st16, st0] using congrFun hmem addr
    · rw [hrsp]; simp only [st16, BitVec.sub_add_cancel]

/-- **Implementation 1 (`k1BaseBytes`, 101 B naive scalar equality-tree)** satisfies
`byteClassScannerContract` in **100% pure Lean 4.35 kernel** (ZERO `bv_decide` axioms)! -/
theorem k1_base_callee_sound (contractHash : String := byteClassScannerContractHash) :
    CalleeSound execK1MemCallee k1BaseBytes (byteClassScannerContract contractHash) := by
  intro init writable halign hpre
  rcases k1_base_resource_sound contractHash init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

/-! ============================================================================
    SECTION 3: Pure-Kernel `k1Avx2Bytes` (231 B AVX2 SIMD) Soundness
    ============================================================================ -/

private theorem noWrapB_iff_nat (r : MemRange) :
    noWrapB r = true ↔ r.2.toNat = 0 ∨ r.1.toNat + r.2.toNat ≤ 2 ^ 64 := by
  unfold noWrapB
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq]
  have h1 := r.1.isLt
  have h2 := r.2.isLt
  by_cases hz : r.2 = 0#64
  · exact ⟨fun _ => Or.inl (by rw [hz]; rfl), fun _ => Or.inl hz⟩
  · have hnz : r.2.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    have hsub1 : (r.2 - 1#64).toNat = r.2.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    have hadd : (r.1 + (r.2 - 1#64)).toNat = (r.1.toNat + (r.2.toNat - 1)) % 2 ^ 64 := by
      rw [BitVec.toNat_add, hsub1]
    constructor
    · intro h
      rcases h with h | h
      · exact absurd h hz
      · right; rw [hadd] at h
        by_cases hlt : r.1.toNat + (r.2.toNat - 1) < 2 ^ 64
        · omega
        · have hmod : (r.1.toNat + (r.2.toNat - 1)) % 2 ^ 64 = r.1.toNat + (r.2.toNat - 1) - 2 ^ 64 := by
            have : r.1.toNat + (r.2.toNat - 1) < 2 * 2 ^ 64 := by omega
            omega
          omega
    · intro h
      rcases h with h | h
      · exact absurd h hnz
      · right; rw [hadd]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega

private theorem exists_disjoint_out8 (rdi n : BitVec 64)
    (hn : n.toNat < 2 ^ 62) (hwrap : noWrapB (rdi, n) = true) :
    ∃ rsi' : BitVec 64,
      noWrapB (rsi', 8#64) = true ∧
      rangesDisjointB (rdi, n) (rsi', 8#64) = true := by
  have h1 := rdi.isLt
  have h2 := n.isLt
  have hwrap_nat := (noWrapB_iff_nat (rdi, n)).mp hwrap
  dsimp only at hwrap_nat
  by_cases hn0 : n = 0#64
  · refine ⟨0#64, by decide, ?_⟩
    subst hn0; simp [rangesDisjointB]
  · have hnpos : 0 < n.toNat := by
      cases h : n.toNat
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
      · omega
    have hsum_le : rdi.toNat + n.toNat ≤ 2 ^ 64 := by
      rcases hwrap_nat with h0 | hle <;> omega
    by_cases hge8 : 8 ≤ rdi.toNat
    · refine ⟨0#64, by decide, ?_⟩
      unfold rangesDisjointB
      simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq]
      right
      have h7 : (0#64 + (8#64 - 1#64) : BitVec 64).toNat = 7 := by decide
      rw [h7]; omega
    · refine ⟨rdi + n, ?_, ?_⟩
      · apply (noWrapB_iff_nat (rdi + n, 8#64)).mpr
        right
        have hadd : (rdi + n).toNat = rdi.toNat + n.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
        rw [hadd, h8]; omega
      · unfold rangesDisjointB
        simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq]
        left; right
        have hsub1 : (n - 1#64).toNat = n.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
        have hend : (rdi + (n - 1#64)).toNat = rdi.toNat + (n.toNat - 1) := by
          rw [BitVec.toNat_add, hsub1, Nat.mod_eq_of_lt (by omega)]
        have hbase : (rdi + n).toNat = rdi.toNat + n.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [hend, hbase]; omega

private def regNotRsi (r : Reg) : Bool := r != .rsi
private def optRegNotRsi : Option Reg → Bool
  | none => true
  | some r => r != .rsi
private def avx2EaNotRsi (ea : Avx2MemAddr) : Bool :=
  optRegNotRsi ea.base && optRegNotRsi ea.index
private def vecSrcNotRsi : VecSrc → Bool
  | .reg _ => true
  | .mem ea => avx2EaNotRsi ea

private def avx2InstrRsiFree : Avx2Instr → Bool
  | .xor32RR dst src => regNotRsi dst && regNotRsi src
  | .and32RR dst src => regNotRsi dst && regNotRsi src
  | .and64RI dst _ => regNotRsi dst
  | .add64RR dst src => regNotRsi dst && regNotRsi src
  | .add64RI dst _ => regNotRsi dst
  | .not32R dst => regNotRsi dst
  | .inc64R dst => regNotRsi dst
  | .mov32RI dst _ => regNotRsi dst
  | .mov64RR dst src => regNotRsi dst && regNotRsi src
  | .mov64RI dst _ => regNotRsi dst
  | .movzblRM dst ea => regNotRsi dst && avx2EaNotRsi ea
  | .shr64RCl dst => regNotRsi dst
  | .test64RR lhs rhs => regNotRsi lhs && regNotRsi rhs
  | .cmp64RR lhs rhs => regNotRsi lhs && regNotRsi rhs
  | .cmp64RI lhs _ => regNotRsi lhs
  | .cmp8RI lhs _ => regNotRsi lhs
  | .setcc8 _ dst => regNotRsi dst
  | .popcnt32 dst src => regNotRsi dst && regNotRsi src
  | .nop => true
  | .vmovdquLoad _ _ src => vecSrcNotRsi src
  | .vmovdFromR32 _ src => regNotRsi src
  | .vmovqFromR64 _ src => regNotRsi src
  | .vpbroadcastb _ _ src => vecSrcNotRsi src
  | .vpunpcklqdq _ _ _ src2 => vecSrcNotRsi src2
  | .vinserti128 _ _ src2 _ => vecSrcNotRsi src2
  | .vpxor _ _ _ src2 => vecSrcNotRsi src2
  | .vpand _ _ _ src2 => vecSrcNotRsi src2
  | .vpcmpeqb _ _ _ src2 => vecSrcNotRsi src2
  | .vpsrlwImm _ _ _ _ => true
  | .vpshufb _ _ _ src2 => vecSrcNotRsi src2
  | .vpmovmskb _ dst _ => regNotRsi dst
  | .vzeroupper => true
  | _ => false

private def avx2RsiStoreAddr : Avx2MemAddr := { base := some .rsi, index := none, scale := 1, disp := 0#64 }

private def isFinalRsiStoreAvx2 (prog : List DecodedAvx2Instr) (di : DecodedAvx2Instr) : Bool :=
  (di.instr == .mov64MR avx2RsiStoreAddr .rax) &&
  match findAvx2Instr prog di.nextPc with
  | some diNext => diNext.instr == .ret
  | none => false

private def avx2ProgOnlyFinalRsiStore (prog : List DecodedAvx2Instr) : Bool :=
  prog.all fun di =>
    avx2InstrRsiFree di.instr ||
    (match di.instr with | .ret | .jmp _ | .jcc _ _ => true | _ => false) ||
    isFinalRsiStoreAvx2 prog di

/-- Non-recursive state relation: `swapRsiVec st rsi2 z2 k2` replaces `rsi`, `writable`,
upper 256-bit `zmmHi`, and AVX-512 opmasks `kregs` (for universal initial vector state!). -/
@[simp] private def swapRsiVec (st : Avx2State) (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64) : Avx2State :=
  { st with rsi := rsi2, writable := [(rsi2, 8#64)], zmmHi := z2, kregs := k2 }

private theorem getGpr64_swapRsiVec (st : Avx2State) (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64)
    {r : Reg} (hr : regNotRsi r = true) : getGpr64 (swapRsiVec st rsi2 z2 k2) r = getGpr64 st r := by
  have hne : r ≠ .rsi := bne_iff_ne.mp hr
  cases r <;> first | rfl | exact absurd rfl hne

private theorem setGpr64_swapRsiVec (st : Avx2State) (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64)
    {r : Reg} (hr : regNotRsi r = true) (v : BitVec 64) :
    setGpr64 (swapRsiVec st rsi2 z2 k2) r v = swapRsiVec (setGpr64 st r v) rsi2 z2 k2 := by
  have hne : r ≠ .rsi := bne_iff_ne.mp hr
  cases r <;> first | rfl | exact absurd rfl hne

private theorem setGpr64_rsi_eq (st : Avx2State) {r : Reg} (hr : regNotRsi r = true) (v : BitVec 64) :
    (setGpr64 st r v).rsi = st.rsi := by
  have hne : r ≠ .rsi := bne_iff_ne.mp hr
  cases r <;> first | rfl | exact absurd rfl hne

private theorem setGpr64_mem_eq (st : Avx2State) (r : Reg) (v : BitVec 64) :
    (setGpr64 st r v).mem = st.mem := by
  cases r <;> rfl

private theorem evalAvx2Addr_swapRsiVec (st : Avx2State) (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64)
    {ea : Avx2MemAddr} (hea : avx2EaNotRsi ea = true) :
    evalAvx2Addr (swapRsiVec st rsi2 z2 k2) ea = evalAvx2Addr st ea := by
  simp only [avx2EaNotRsi, Bool.and_eq_true] at hea
  unfold evalAvx2Addr
  cases hbe : ea.base <;> cases hie : ea.index
  · rfl
  · rename_i ri; rw [hie] at hea; dsimp only; rw [getGpr64_swapRsiVec st rsi2 z2 k2 hea.2]
  · rename_i rb; rw [hbe] at hea; dsimp only; rw [getGpr64_swapRsiVec st rsi2 z2 k2 hea.1]
  · rename_i rb ri; rw [hbe, hie] at hea; dsimp only
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hea.1, getGpr64_swapRsiVec st rsi2 z2 k2 hea.2]

private theorem readVecSrc_swapRsiVec (st : Avx2State) (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64)
    (is256 aligned : Bool) {src : VecSrc} (hs : vecSrcNotRsi src = true) :
    readVecSrc (swapRsiVec st rsi2 z2 k2) is256 aligned src = readVecSrc st is256 aligned src := by
  cases src with
  | reg y => rfl
  | mem ea =>
    unfold readVecSrc; dsimp only
    rw [evalAvx2Addr_swapRsiVec st rsi2 z2 k2 hs]
    rfl

private theorem execAvx2Instr_swapRsiVec {st st' : Avx2State} (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64) {ins : Avx2Instr}
    (hfree : avx2InstrRsiFree ins = true)
    (hex : execAvx2Instr st ins = some st') :
    ∃ z2',
      execAvx2Instr (swapRsiVec st rsi2 z2 k2) ins = some (swapRsiVec st' rsi2 z2' k2) ∧
      st'.rsi = st.rsi ∧ st'.mem = st.mem := by
  cases ins with
  | xor32RR dst src =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr, getGpr32, setGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.1, getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2,
      setGpr64_swapRsiVec st rsi2 z2 k2 hfree.1]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree.1 _, setGpr64_mem_eq st dst _⟩
  | and32RR dst src =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr, getGpr32, setGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.1, getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2,
      setGpr64_swapRsiVec st rsi2 z2 k2 hfree.1]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree.1 _, setGpr64_mem_eq st dst _⟩
  | and64RI dst imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree, setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | add64RR dst src =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.1, getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2,
      setGpr64_swapRsiVec st rsi2 z2 k2 hfree.1]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree.1 _, setGpr64_mem_eq st dst _⟩
  | add64RI dst imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree, setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | not32R dst =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr, getGpr32, setGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree, setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | inc64R dst =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree, setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | mov32RI dst imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr, setGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | mov64RR dst src =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2, setGpr64_swapRsiVec st rsi2 z2 k2 hfree.1]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree.1 _, setGpr64_mem_eq st dst _⟩
  | mov64RI dst imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | movzblRM dst ea =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [evalAvx2Addr_swapRsiVec st rsi2 z2 k2 hfree.2]
    have hrb : (swapRsiVec st rsi2 z2 k2).readable = st.readable := rfl
    have hme : (swapRsiVec st rsi2 z2 k2).mem = st.mem := rfl
    rw [hrb, hme]
    split at hex
    · rename_i hok
      simp only [hok, ↓reduceIte]
      injection hex with hst; subst hst
      dsimp only [setGpr32]
      rw [setGpr64_swapRsiVec st rsi2 z2 k2 hfree.1]
      exact ⟨z2, rfl, setGpr64_rsi_eq st hfree.1 _, setGpr64_mem_eq st dst _⟩
    · cases hex
  | shr64RCl dst =>
    dsimp only [avx2InstrRsiFree] at hfree
    have hrcx : getGpr8 (swapRsiVec st rsi2 z2 k2) .rcx = getGpr8 st .rcx := rfl
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree, hrcx, setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | test64RR lhs rhs =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.1, getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2]
    exact ⟨z2, rfl, rfl, rfl⟩
  | cmp64RR lhs rhs =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.1, getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2]
    exact ⟨z2, rfl, rfl, rfl⟩
  | cmp64RI lhs imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, rfl, rfl⟩
  | cmp8RI lhs imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr, getGpr8] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, rfl, rfl⟩
  | setcc8 cc dst =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    have hfl : (swapRsiVec st rsi2 z2 k2).flags = st.flags := rfl
    rw [hfl]
    cases hc : evalCond cc st.flags with
    | none => rw [hc] at hex; cases hex
    | some b =>
      rw [hc] at hex; dsimp only at hex ⊢
      injection hex with hst; subst hst
      dsimp only [setGpr8]
      rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree, setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
      exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | popcnt32 dst src =>
    simp only [avx2InstrRsiFree, Bool.and_eq_true] at hfree
    dsimp only [execAvx2Instr, getGpr32, setGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree.2, setGpr64_swapRsiVec st rsi2 z2 k2 hfree.1]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree.1 _, setGpr64_mem_eq st dst _⟩
  | nop =>
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    exact ⟨z2, rfl, rfl, rfl⟩
  | vmovdquLoad is256 dst src =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 is256 false hfree]
    cases hr : readVecSrc st is256 false src with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vmovdFromR32 dst src =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr, getGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vmovqFromR64 dst src =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    rw [getGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpbroadcastb is256 dst src =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    cases src with
    | reg y =>
      injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
    | mem ea =>
      dsimp only at hex ⊢
      rw [evalAvx2Addr_swapRsiVec st rsi2 z2 k2 hfree]
      dsimp only [swapRsiVec]
      split at hex
      · rename_i hok
        simp only [hok, ↓reduceIte]
        injection hex with hst; subst hst
        exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
      · cases hex
  | vpunpcklqdq is256 dst src1 src2 =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 is256 false hfree]
    cases hr : readVecSrc st is256 false src2 with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vinserti128 dst src1 src2 imm =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 false false hfree]
    cases hr : readVecSrc st false false src2 with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpxor is256 dst src1 src2 =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 is256 false hfree]
    cases hr : readVecSrc st is256 false src2 with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpand is256 dst src1 src2 =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 is256 false hfree]
    cases hr : readVecSrc st is256 false src2 with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpcmpeqb is256 dst src1 src2 =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 is256 false hfree]
    cases hr : readVecSrc st is256 false src2 with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpsrlwImm is256 dst src imm =>
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpshufb is256 dst src1 src2 =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr] at hex ⊢
    rw [readVecSrc_swapRsiVec st rsi2 z2 k2 is256 false hfree]
    cases hr : readVecSrc st is256 false src2 with
    | none => rw [hr] at hex; cases hex
    | some v =>
      rw [hr] at hex; injection hex with hst; subst hst
      exact ⟨fun r => if r == dst then 0#256 else z2 r, rfl, rfl, rfl⟩
  | vpmovmskb is256 dst src =>
    dsimp only [avx2InstrRsiFree] at hfree
    dsimp only [execAvx2Instr, setGpr32] at hex ⊢; injection hex with hst; subst hst
    rw [setGpr64_swapRsiVec st rsi2 z2 k2 hfree]
    exact ⟨z2, rfl, setGpr64_rsi_eq st hfree _, setGpr64_mem_eq st dst _⟩
  | vzeroupper =>
    dsimp only [execAvx2Instr] at hex ⊢; injection hex with hst; subst hst
    exact ⟨fun _ => 0#256, rfl, rfl, rfl⟩
  | _ => simp [avx2InstrRsiFree] at hfree

private def isRetAt (prog : List DecodedAvx2Instr) (pc : Nat) : Bool :=
  match findAvx2Instr prog pc with
  | some di => di.instr == .ret
  | none => false

private def avx2ProgNoJumpToRet (prog : List DecodedAvx2Instr) : Bool :=
  prog.all fun di =>
    match di.instr with
    | .ret => true
    | .mov64MR _ _ => true
    | .jmp t => !isRetAt prog t
    | .jcc _ t => !isRetAt prog t && !isRetAt prog di.nextPc
    | _ => !isRetAt prog di.nextPc

private theorem execAvx2Loop_rsi_swap
    {prog : List DecodedAvx2Instr}
    (hprog : avx2ProgOnlyFinalRsiStore prog = true)
    (hnoret : avx2ProgNoJumpToRet prog = true)
    (fuel pc : Nat) (retAddr : BitVec 64)
    (st1 : Avx2State) (rsi2 : BitVec 64)
    (z2 : YmmReg → BitVec 256) (k2 : KReg → BitVec 64) (post1 : Avx2AbiPostState)
    (hnotret : isRetAt prog pc = false)
    (hex : execAvx2Loop fuel prog pc retAddr st1 = some post1) :
    ∃ post2,
      execAvx2Loop fuel prog pc retAddr (swapRsiVec st1 rsi2 z2 k2) = some post2 ∧
      post2.rax = post1.rax ∧
      post2.mem = writeU64 st1.mem rsi2 post1.rax ∧
      post2.rbx = post1.rbx ∧ post2.rbp = post1.rbp ∧
      post2.r12 = post1.r12 ∧ post2.r13 = post1.r13 ∧
      post2.r14 = post1.r14 ∧ post2.r15 = post1.r15 ∧
      post2.rsp = post1.rsp ∧ post2.retPc = post1.retPc := by
  induction fuel generalizing pc st1 z2 with
  | zero => simp [execAvx2Loop] at hex
  | succ f ih =>
    unfold execAvx2Loop at hex ⊢
    cases hf : findAvx2Instr prog pc with
    | none => rw [hf] at hex; cases hex
    | some di =>
      rw [hf] at hex; dsimp only at hex ⊢
      have hmemDi : di ∈ prog := by
        clear hprog hnoret hnotret hex ih
        induction prog with
        | nil => simp [findAvx2Instr] at hf
        | cons d ds ihp =>
          unfold findAvx2Instr at hf
          cases hb : (d.pc == pc)
          · rw [hb] at hf; exact List.mem_cons_of_mem _ (ihp hf)
          · rw [hb] at hf; injection hf with heq; subst heq; exact List.mem_cons_self ..
      have hall := List.all_eq_true.mp hprog di hmemDi
      have hnr := List.all_eq_true.mp hnoret di hmemDi
      simp only [Bool.or_eq_true] at hall
      cases hins : di.instr with
      | ret =>
        simp only [isRetAt, hf, hins, beq_self_eq_true] at hnotret
        cases hnotret
      | jmp target =>
        rw [hins] at hex hnr; dsimp only at hex ⊢ hnr
        exact ih target st1 z2 (by simpa using hnr) hex
      | jcc cc target =>
        rw [hins] at hex hnr; dsimp only [swapRsiVec] at hex ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
        cases hc : evalCond cc st1.flags with
        | none => rw [hc] at hex; cases hex
        | some b =>
          rw [hc] at hex; dsimp only at hex ⊢
          cases b
          · exact ih di.nextPc st1 z2 hnr.2 hex
          · exact ih target st1 z2 hnr.1 hex
      | mov64MR ea src =>
        rw [hins] at hex hall; dsimp only at hex ⊢ hall
        have hfinal : isFinalRsiStoreAvx2 prog di = true := by
          rcases hall with (hfr | hbr) | hfin
          · simp [avx2InstrRsiFree] at hfr
          · cases hbr
          · exact hfin
        unfold isFinalRsiStoreAvx2 at hfinal
        rw [hins] at hfinal
        simp only [Bool.and_eq_true, beq_iff_eq] at hfinal
        rcases hfinal with ⟨hstore_eq, hnext_ret⟩
        injection hstore_eq with hea hsrc
        subst hea hsrc
        cases hfn : findAvx2Instr prog di.nextPc with
        | none => rw [hfn] at hnext_ret; cases hnext_ret
        | some diN =>
          rw [hfn] at hnext_ret
          have hretN : diN.instr = .ret := eq_of_beq hnext_ret
          cases f with
          | zero =>
            simp only [execAvx2Instr, evalAvx2Addr, avx2RsiStoreAddr, getGpr64] at hex
            split at hex
            · cases hex
            · simp [execAvx2Loop] at hex
          | succ f' =>
            have haddr2 : evalAvx2Addr (swapRsiVec st1 rsi2 z2 k2) avx2RsiStoreAddr = rsi2 := by
              simp [evalAvx2Addr, avx2RsiStoreAddr, getGpr64, swapRsiVec]
            have hself8 : inAnyRangeSpanB rsi2 8 (swapRsiVec st1 rsi2 z2 k2).writable = true :=
              inAnyRangeSpanB_self8 rsi2
            have hex2_store : execAvx2Instr (swapRsiVec st1 rsi2 z2 k2) (.mov64MR avx2RsiStoreAddr .rax) =
                some { swapRsiVec st1 rsi2 z2 k2 with mem := writeU64 st1.mem rsi2 st1.rax } := by
              dsimp only [execAvx2Instr]
              rw [haddr2, hself8]
              simp [getGpr64, swapRsiVec]
            rw [hex2_store]; dsimp only
            cases hx1 : execAvx2Instr st1 (.mov64MR avx2RsiStoreAddr .rax) with
            | none => rw [hx1] at hex; cases hex
            | some st1' =>
              rw [hx1] at hex; dsimp only at hex
              dsimp only [execAvx2Instr] at hx1
              split at hx1
              · injection hx1 with hst1'; subst hst1'
                unfold execAvx2Loop at hex ⊢
                rw [hfn] at hex ⊢; dsimp only at hex ⊢
                rw [hretN] at hex ⊢; dsimp only at hex ⊢
                split at hex
                · cases hex
                · rename_i hok
                  have hok2 : (({ swapRsiVec st1 rsi2 z2 k2 with mem := writeU64 st1.mem rsi2 st1.rax }).fault ||
                      ({ swapRsiVec st1 rsi2 z2 k2 with mem := writeU64 st1.mem rsi2 st1.rax }).rsp !=
                      ({ swapRsiVec st1 rsi2 z2 k2 with mem := writeU64 st1.mem rsi2 st1.rax }).rsp0) ≠ true := hok
                  rw [ite_eq_right (fun h => absurd h hok2)]
                  injection hex with hp; subst hp
                  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · cases hx1
      | _ =>
        rw [hins] at hex hall hnr; dsimp only at hex ⊢ hall hnr
        have hnr' : isRetAt prog di.nextPc = false := by simpa using hnr
        have hfree : avx2InstrRsiFree di.instr = true := by
          rw [hins]
          rcases hall with (hfr | hbr) | hfin
          · exact hfr
          · cases hbr
          · unfold isFinalRsiStoreAvx2 at hfin; rw [hins] at hfin; simp at hfin
        rw [← hins] at hex ⊢
        cases hx1 : execAvx2Instr st1 di.instr with
        | none => rw [hx1] at hex; cases hex
        | some st1' =>
          rw [hx1] at hex; dsimp only at hex
          rcases execAvx2Instr_swapRsiVec rsi2 z2 k2 hfree hx1 with ⟨z2', hx2', _, hm1'⟩
          rw [hx2']; dsimp only
          rcases ih di.nextPc st1' z2' hnr' hex with
            ⟨post2, hloop2, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
          refine ⟨post2, hloop2, hrax, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
          rw [hmem, hm1']

private theorem k1Avx2_only_final_rsi_store :
    avx2ProgOnlyFinalRsiStore k1Avx2ProgDecoded = true := by decide

private theorem k1Avx2_no_jump_to_ret :
    avx2ProgNoJumpToRet k1Avx2ProgDecoded = true := by decide

private theorem k1Avx2_entry_not_ret :
    isRetAt k1Avx2ProgDecoded 0 = false := by decide

private def liftAvx2Post (p : Avx2AbiPostState) : MemAbiPostState :=
  { rax := p.rax, rbx := p.rbx, rbp := p.rbp, r12 := p.r12, r13 := p.r13,
    r14 := p.r14, r15 := p.r15, rsp := p.rsp, retPc := p.retPc,
    flags := { zf := none, sf := none, of := none, cf := none }, mem := p.mem }

/-- Narrowed-view AVX2 SIMD executor wrapper parameterized by arbitrary incoming vector
and opmask register state `(ymmInit, zmmHiInit, kInit)`. -/
def execK1Avx2CalleeWithVec
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  (execX86Avx2Abi bytes [(init.rsi, 8#64)] fuel init').map liftAvx2Post

/-- Default zero-vector specialization (retained for backwards compatibility; all soundness
theorems below are proved universally over ALL `(ymmInit, zmmHiInit, kInit)`!). -/
def execK1Avx2Callee (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  execK1Avx2CalleeWithVec (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64) bytes writable fuel init

/-- Execution-derived peak stack observer for `X86_64Avx2Sem.execAvx2Loop`: tracks maximum
`(rsp0 - st.rsp).toNat` across EVERY executed scalar/AVX2 instruction step. -/
def execAvx2LoopPeakStack : Nat → List DecodedAvx2Instr → Nat → BitVec 64 → BitVec 64 →
    Avx2State → Nat → Option Nat
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, rsp0, st, peak =>
      let curPeak := Nat.max peak (rsp0 - st.rsp).toNat
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret => if st.fault || (st.rsp != st.rsp0) then none else some curPeak
          | .jmp target => execAvx2LoopPeakStack fuel prog target retAddr rsp0 st curPeak
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2LoopPeakStack fuel prog (cond b target di.nextPc) retAddr rsp0 st curPeak
          | other =>
              match execAvx2Instr st other with
              | none => none
              | some st' => execAvx2LoopPeakStack fuel prog di.nextPc retAddr rsp0 st' curPeak

/-- Narrowed-view execution-derived peak stack observer for `execK1Avx2CalleeWithVec` from
arbitrary incoming vector & opmask state `(ymmInit, zmmHiInit, kInit)`. -/
def execK1Avx2PeakStackWithVec
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  match decodeAvx2Program bytes with
  | none => none
  | some prog =>
      execAvx2LoopPeakStack fuel prog 0 init.retAddr init.rsp0
        (initAvx2StateFromAbi [(init.rsi, 8#64)] init') 0

def execK1Avx2PeakStack (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  execK1Avx2PeakStackWithVec (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64) bytes writable fuel init

def avx2InstrNoRsp : Avx2Instr → Bool
  | .xor32RR dst _ => dst != .rsp
  | .xor64RR dst _ => dst != .rsp
  | .and32RR dst _ => dst != .rsp
  | .and64RI dst _ => dst != .rsp
  | .add64RR dst _ => dst != .rsp
  | .add64RI dst _ => dst != .rsp
  | .sub64RR dst _ => dst != .rsp
  | .not32R dst => dst != .rsp
  | .not64R dst => dst != .rsp
  | .inc64R dst => dst != .rsp
  | .dec64R dst => dst != .rsp
  | .mov32RI dst _ => dst != .rsp
  | .mov64RR dst _ => dst != .rsp
  | .mov64RI dst _ => dst != .rsp
  | .movzblRM dst _ => dst != .rsp
  | .shr64RCl dst => dst != .rsp
  | .shl64RCl dst => dst != .rsp
  | .setcc8 _ dst => dst != .rsp
  | .popcnt32 dst _ => dst != .rsp
  | .popcnt64 dst _ => dst != .rsp
  | .vpmovmskb _ dst _ => dst != .rsp
  | .kmovqToR64 dst _ => dst != .rsp
  | .mov64MR _ _ | .test64RR _ _ | .cmp64RR _ _ | .cmp64RI _ _ | .cmp8RI _ _
  | .nop | .jmp _ | .jcc _ _ | .ret
  | .vmovdquLoad _ _ _ | .vmovdquStore _ _ _ | .vmovdqaLoad _ _ _ | .vmovdqaStore _ _ _
  | .vmovdFromR32 _ _ | .vmovqFromR64 _ _ | .vpbroadcastb _ _ _ | .vpunpcklqdq _ _ _ _
  | .vinserti128 _ _ _ _ | .vpxor _ _ _ _ | .vpor _ _ _ _ | .vpand _ _ _ _
  | .vpcmpeqb _ _ _ _ | .vpsrlwImm _ _ _ _ | .vpshufb _ _ _ _ | .vzeroupper
  | .kmovqFromR64 _ _ | .kmovqKK _ _ | .knotqKK _ _ => true
  | _ => false

def avx2ProgNoRsp (prog : List DecodedAvx2Instr) : Bool :=
  prog.all (fun di => avx2InstrNoRsp di.instr)

private theorem avx2_setGpr64_rsp_ne (st : Avx2State) (r : Reg) (v : BitVec 64) (hr : r ≠ .rsp) :
    (setGpr64 st r v).rsp = st.rsp := by
  cases r with
  | rsp => exact absurd rfl hr
  | _ => rfl

private theorem execAvx2Instr_preserves_rsp {st st' : Avx2State} {ins : Avx2Instr}
    (hno : avx2InstrNoRsp ins = true) (hex : execAvx2Instr st ins = some st') :
    st'.rsp = st.rsp := by
  cases ins with
  | xor32RR dst _ | xor64RR dst _ | and32RR dst _ | and64RI dst _ | add64RR dst _ | add64RI dst _
  | sub64RR dst _ | not32R dst | not64R dst | inc64R dst | dec64R dst | mov32RI dst _
  | mov64RR dst _ | mov64RI dst _ | shr64RCl dst | shl64RCl dst | popcnt32 dst _ | popcnt64 dst _
  | vpmovmskb _ dst _ | kmovqToR64 dst _ =>
      simp only [avx2InstrNoRsp, bne_iff_ne] at hno
      simp only [execAvx2Instr, setGpr32, Option.some.injEq] at hex
      subst hex
      exact avx2_setGpr64_rsp_ne st dst _ hno
  | movzblRM dst ea =>
      simp only [avx2InstrNoRsp, bne_iff_ne] at hno
      unfold execAvx2Instr at hex; dsimp only at hex
      split at hex
      · simp only [Option.some.injEq] at hex; subst hex
        exact avx2_setGpr64_rsp_ne st dst _ hno
      · cases hex
  | setcc8 cc dst =>
      simp only [avx2InstrNoRsp, bne_iff_ne] at hno
      unfold execAvx2Instr at hex; dsimp only at hex
      cases hc : evalCond cc st.flags with
      | none => rw [hc] at hex; cases hex
      | some _ =>
          rw [hc] at hex
          simp only [Option.some.injEq] at hex; subst hex
          exact avx2_setGpr64_rsp_ne st dst _ hno
  | mov64MR _ _ =>
      unfold execAvx2Instr at hex; dsimp only at hex
      split at hex
      · simp only [Option.some.injEq] at hex; subst hex; rfl
      · cases hex
  | vmovdquStore is256 _ _ | vmovdqaStore is256 _ _ =>
      cases is256 <;> simp at hex <;> rcases hex with ⟨_, rfl⟩ <;> rfl
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | cmp8RI _ _ | nop
  | vmovdFromR32 _ _ | vmovqFromR64 _ _ | vpsrlwImm _ _ _ _ | vzeroupper
  | kmovqFromR64 _ _ | kmovqKK _ _ | knotqKK _ _ =>
      simp only [execAvx2Instr, setYmm, setKreg, Option.some.injEq] at hex
      subst hex; rfl
  | vpbroadcastb _ _ src =>
      cases src <;> unfold execAvx2Instr at hex <;> dsimp only at hex
      · simp only [Option.some.injEq] at hex; subst hex; exact setYmm_rsp st _ _
      · split at hex
        · simp only [Option.some.injEq] at hex; subst hex; exact setYmm_rsp st _ _
        · cases hex
  | vmovdquLoad _ _ src | vmovdqaLoad _ _ src
  | vpunpcklqdq _ _ _ src | vinserti128 _ _ _ src | vpxor _ _ _ src | vpor _ _ _ src
  | vpand _ _ _ src | vpcmpeqb _ _ _ src | vpshufb _ _ _ src =>
      unfold execAvx2Instr at hex; dsimp only at hex
      split at hex
      · cases hex
      · simp only [Option.some.injEq] at hex; subst hex; exact setYmm_rsp st _ _
  | jmp _ | jcc _ _ | ret =>
      simp [execAvx2Instr] at hex
  | _ => simp [avx2InstrNoRsp] at hno

private theorem findAvx2Instr_mem {prog : List DecodedAvx2Instr} {pc : Nat} {di : DecodedAvx2Instr}
    (h : findAvx2Instr prog pc = some di) : di ∈ prog := by
  induction prog with
  | nil => simp [findAvx2Instr] at h
  | cons a rest ih =>
      simp only [findAvx2Instr] at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem execAvx2LoopPeakStack_of_noRsp :
    ∀ (fuel : Nat) (prog : List DecodedAvx2Instr) (pc : Nat) (retAddr rsp0 : BitVec 64)
      (st : Avx2State) (post : Avx2AbiPostState),
      avx2ProgNoRsp prog = true →
      st.rsp = rsp0 →
      execAvx2Loop fuel prog pc retAddr st = some post →
      execAvx2LoopPeakStack fuel prog pc retAddr rsp0 st 0 = some 0
  | 0, _, _, _, _, _, _, _, _, hex => by simp [execAvx2Loop] at hex
  | fuel + 1, prog, pc, retAddr, rsp0, st, post, hno, hrsp, hex => by
      have hcur : Nat.max 0 (rsp0 - st.rsp).toNat = 0 := by simp [hrsp]
      unfold execAvx2Loop at hex
      unfold execAvx2LoopPeakStack
      dsimp only
      rw [hcur]
      cases hf : findAvx2Instr prog pc with
      | none => rw [hf] at hex; cases hex
      | some di =>
          rw [hf] at hex
          dsimp only at hex ⊢
          have hdin : avx2InstrNoRsp di.instr = true :=
            List.all_eq_true.mp hno di (findAvx2Instr_mem hf)
          cases hins : di.instr with
          | ret =>
              rw [hins] at hex
              dsimp only at hex ⊢
              split at hex
              · cases hex
              · rename_i hnf; simp [hnf]
          | jmp target =>
              rw [hins] at hex
              exact execAvx2LoopPeakStack_of_noRsp fuel prog target retAddr rsp0 st post hno hrsp hex
          | jcc cc target =>
              rw [hins] at hex
              dsimp only at hex ⊢
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at hex; cases hex
              | some b =>
                  rw [hc] at hex
                  exact execAvx2LoopPeakStack_of_noRsp fuel prog (cond b target di.nextPc) retAddr rsp0 st post hno hrsp hex
          | _ =>
              rw [hins] at hex
              dsimp only at hex ⊢
              rw [← hins] at hex ⊢
              cases hst : execAvx2Instr st di.instr with
              | none => rw [hst] at hex; cases hex
              | some st' =>
                  rw [hst] at hex
                  have hrsp' := execAvx2Instr_preserves_rsp hdin hst
                  exact execAvx2LoopPeakStack_of_noRsp fuel prog di.nextPc retAddr rsp0 st' post
                    hno (hrsp'.trans hrsp) hex

private theorem k1Avx2_prog_no_rsp : avx2ProgNoRsp k1Avx2ProgDecoded = true := by
  decide

/-- **Implementation 3 Resource-Soundness (`k1_avx2_resource_sound`)**:
Universally quantified over **ANY** initial vector/opmask state `(ymmInit, zmmHiInit, kInit)`
(NOT restricted to all-zero; defaulting to zero for single-arg convenience!), proves `k1Avx2Bytes`
satisfies `CalleeResourceSound` with execution-derived peak stack observer `execK1Avx2PeakStackWithVec`
(`fuel = linearFuel 64 16 n ≤ linearFuel 64 32 n = calleeStepBound` and `peakStack = 0 ≤ 8`)! -/
theorem k1_avx2_resource_sound (contractHash : String := byteClassScannerContractHash)
    (ymmInit : YmmReg → Ymm := fun _ => 0#256)
    (zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)
    (kInit : KReg → BitVec 64 := fun _ => 0#64) :
    CalleeResourceSound (execK1Avx2CalleeWithVec ymmInit zmmHiInit kInit)
      (execK1Avx2PeakStackWithVec ymmInit zmmHiInit kInit)
      k1Avx2Bytes (byteClassScannerContract contractHash) := by
  intro init writable _halign hpre
  rcases hpre with ⟨hn, ⟨hwrapIn, _⟩, _hwrapOut, _⟩
  rcases exists_disjoint_out8 init.rdi init.rdx hn hwrapIn with ⟨rsi', hwrap', hdisj'⟩
  let init1 : MemAbiInitState := { init with rsi := rsi', readable := [(init.rdi, init.rdx)] }
  have hupre : unboundedPrecond init1 init.rdx 8#64 := ⟨rfl, hn, rfl, hwrapIn, hwrap', hdisj'⟩
  have hk1Tail : ∀ x : BitVec 8, scalarTailVal k1Avx2Params.scalarMask64 x =
      (if lutMatchByte k1Avx2Params x then 1#64 else 0#64) := by
    intro x; revert x; decide
  rcases avx2_nibble_lut_exec_correct k1Avx2Params hk1Tail init1 ymmInit init.rdx hupre with
    ⟨post1, hex1, hrax1, hmem1, _, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1, hrsp1, hret1⟩
  rw [← k1Avx2Bytes_eq_template] at hex1
  have hpred : ∀ b : BitVec 8, lutMatchByte k1Avx2Params b = isRespCtrlByte b := resp_nibble_lut_exact
  have hcnt : countPredRange (lutMatchByte k1Avx2Params) init.mem0 init.rdi 0 init.rdx.toNat =
      countRespRange init.mem0 init.rdi 0 init.rdx.toNat :=
    countPredRange_congr hpred init.mem0 init.rdi 0 init.rdx.toNat
  have hpost1_rax : post1.rax = countRespRange init.mem0 init.rdi 0 init.rdx.toNat := by
    simpa [init1] using hrax1.trans hcnt
  have hpost1_mem : post1.mem = writeU64 init.mem0 rsi' post1.rax := by
    rw [hpost1_rax]; simpa [init1, hcnt] using hmem1
  unfold execX86Avx2Abi at hex1
  rw [decodeAvx2Program_k1Avx2Bytes] at hex1
  have hswap : swapRsiVec (initAvx2StateFromAbi [(rsi', 8#64)] { base := init1, ymmInit := ymmInit })
        init.rsi zmmHiInit kInit =
      initAvx2StateFromAbi [(init.rsi, 8#64)]
        { base := { init with readable := [(init.rdi, init.rdx)] },
          ymmInit := ymmInit, zmmHiInit := zmmHiInit, kInit := kInit } := rfl
  rcases execAvx2Loop_rsi_swap k1Avx2_only_final_rsi_store k1Avx2_no_jump_to_ret
      (linearFuel 64 16 init.rdx.toNat) 0 init.retAddr _ init.rsi zmmHiInit kInit post1
      k1Avx2_entry_not_ret hex1 with
    ⟨post2, hex2, hrax2, hmem2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2, hrsp2, hret2⟩
  rw [hswap] at hex2
  have hexCallee : execK1Avx2CalleeWithVec ymmInit zmmHiInit kInit k1Avx2Bytes writable
      (linearFuel 64 16 init.rdx.toNat) init = some (liftAvx2Post post2) := by
    unfold execK1Avx2CalleeWithVec execX86Avx2Abi
    rw [decodeAvx2Program_k1Avx2Bytes]
    dsimp only
    rw [hex2]; rfl
  have hpeak : execK1Avx2PeakStackWithVec ymmInit zmmHiInit kInit k1Avx2Bytes writable
      (linearFuel 64 16 init.rdx.toNat) init = some 0 := by
    unfold execK1Avx2PeakStackWithVec
    dsimp only
    rw [decodeAvx2Program_k1Avx2Bytes]
    exact execAvx2LoopPeakStack_of_noRsp _ _ _ _ _ _ post2 k1Avx2_prog_no_rsp rfl hex2
  have hfuel_le : linearFuel 64 16 init.rdx.toNat ≤
      (byteClassScannerContract contractHash).calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 := by
    simp only [byteClassScannerContract, X86_64LoopInv.linearFuel]
    omega
  refine ⟨linearFuel 64 16 init.rdx.toNat, 0, liftAvx2Post post2, hfuel_le, Nat.zero_le _, hexCallee, hpeak, ?_, ?_,
    hrbx2.trans hrbx1, hrbp2.trans hrbp1, hr12_2.trans hr12_1, hr13_2.trans hr13_1,
    hr14_2.trans hr14_1, hr15_2.trans hr15_1, hrsp2.trans hrsp1, hret2.trans hret1⟩
  · simpa [liftAvx2Post, byteClassScannerContract] using hrax2.trans hpost1_rax
  · intro addr
    simp only [liftAvx2Post, initAvx2StateFromAbi, byteClassScannerContract] at hmem2 ⊢
    rw [hmem2, hpost1_rax]

/-- **Implementation 3 (`k1Avx2Bytes`, 231 B AVX2 32B/iter `vpshufb` nibble-LUT SIMD)**
satisfies the EXACT SAME `byteClassScannerContract` in **100% pure Lean 4.35 kernel**
universally from **ANY** incoming vector & opmask state `(ymmInit, zmmHiInit, kInit)`! -/
theorem k1_avx2_callee_sound (contractHash : String := byteClassScannerContractHash)
    (ymmInit : YmmReg → Ymm := fun _ => 0#256)
    (zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)
    (kInit : KReg → BitVec 64 := fun _ => 0#64) :
    CalleeSound (execK1Avx2CalleeWithVec ymmInit zmmHiInit kInit) k1Avx2Bytes
      (byteClassScannerContract contractHash) := by
  intro init writable halign hpre
  rcases k1_avx2_resource_sound contractHash ymmInit zmmHiInit kInit init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

/-- `LinkedCallee` adapter for `k1_base_scalar` (101 B scalar equality-tree). -/
def k1BaseLinkedCallee (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) :
    LinkedCallee where
  targetOff := targetOff
  contract := byteClassScannerContract contractHash
  calleeBytes := k1BaseBytes
  execFn := execK1MemCallee
  peakStackFn := execK1MemPeakStack
  sound := k1_base_callee_sound contractHash

/-- `LinkedCallee` adapter for `k1_fast_bitmask` (69 B 64-bit bitmask-shift). -/
def k1FastLinkedCallee (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) :
    LinkedCallee where
  targetOff := targetOff
  contract := byteClassScannerContract contractHash
  calleeBytes := k1FastBytes
  execFn := execK1MemCallee
  peakStackFn := execK1MemPeakStack
  sound := k1_fast_callee_sound contractHash

/-- `LinkedCallee` adapter for `k1_avx2_lut` (231 B AVX2 32B/iter `vpshufb` nibble-LUT SIMD),
valid for ANY incoming vector & opmask register state `(ymmInit, zmmHiInit, kInit)`! -/
def k1Avx2LinkedCallee (targetOff : Nat)
    (contractHash : String := byteClassScannerContractHash)
    (ymmInit : YmmReg → Ymm := fun _ => 0#256)
    (zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)
    (kInit : KReg → BitVec 64 := fun _ => 0#64) : LinkedCallee where
  targetOff := targetOff
  contract := byteClassScannerContract contractHash
  calleeBytes := k1Avx2Bytes
  execFn := execK1Avx2CalleeWithVec ymmInit zmmHiInit kInit
  peakStackFn := execK1Avx2PeakStackWithVec ymmInit zmmHiInit kInit
  sound := k1_avx2_callee_sound contractHash ymmInit zmmHiInit kInit

/-- All three distinct x86_64/SIMD implementations bind to the DEFINITIONALLY IDENTICAL `CalleeContract`,
for ANY initial vector/opmask state `(ymmInit, zmmHiInit, kInit)`! -/
theorem k1_three_impls_identical_contract (off1 off2 off3 : Nat) (h : String)
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
    (k1BaseLinkedCallee off1 h).contract = (k1FastLinkedCallee off2 h).contract ∧
    (k1FastLinkedCallee off2 h).contract = (k1Avx2LinkedCallee off3 h ymmInit zmmHiInit kInit).contract :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    SECTION 4: Generic `contract_swap_preserves_linked_caller` Theorem
    ============================================================================ -/

private theorem getElem?_contract_eq {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract) (idx : Nat) :
    (tA[idx]?.map LinkEntry.contract) = (tB[idx]?.map LinkEntry.contract) := by
  have hlen : tA.length = tB.length := by
    have := congrArg List.length h; simpa using this
  by_cases hi : idx < tA.length
  · have hiB : idx < tB.length := by omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiB]
    simp only [Option.map_some, Option.some.injEq]
    have hget := congrArg (fun l => l[idx]?) h
    simp [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiB] at hget
    exact hget
  · have hiB : ¬ idx < tB.length := by omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem evalForIter_congr
    {fA fB : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem}
    (hf : ∀ i e m, fB i e m = fA i e m) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      evalForIter fB base k e m = evalForIter fA base k e m := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro e m
    unfold evalForIter
    rw [hf]
    exact ih (base + 1) _ _

private theorem evalScalarCallStmt_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (stmt : ScalarCallStmt) (env : SlotEnv) (mem : Mem) :
    evalScalarCallStmt tB stmt env mem = evalScalarCallStmt tA stmt env mem := by
  induction stmt generalizing env mem with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ => rfl
  | call dst calleeIdx calleeHash args =>
    unfold evalScalarCallStmt
    have hget := getElem?_contract_eq h calleeIdx
    cases hA : tA[calleeIdx]? with
    | none =>
      rw [hA] at hget
      cases hB : tB[calleeIdx]? with
      | none => rfl
      | some _ => rw [hB] at hget; cases hget
    | some eA =>
      rw [hA] at hget
      cases hB : tB[calleeIdx]? with
      | none => rw [hB] at hget; cases hget
      | some eB =>
        rw [hB] at hget; simp only [Option.map_some, Option.some.injEq] at hget
        dsimp only; rw [hget]
  | ifNz cond t e iht ihe =>
    unfold evalScalarCallStmt
    split
    · exact iht env mem
    · exact ihe env mem
  | forLoop countSlot iterSlot body ihb =>
    unfold evalScalarCallStmt
    dsimp only
    apply evalForIter_congr
    intro i e m; rw [ihb e m]
  | pair s1 s2 ih1 ih2 =>
    unfold evalScalarCallStmt
    rw [ih1 env mem]
    exact ih2 _ _

private theorem evalScalarCallProg_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (prog : ScalarCallProg) (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalScalarCallProg prog tB a0 a1 a2 a3 mem =
      evalScalarCallProg prog tA a0 a1 a2 a3 mem := by
  unfold evalScalarCallProg
  rw [evalScalarCallStmt_congr_contracts h prog.body]

private theorem maxCalleeCallStack_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (stmt : ScalarCallStmt) :
    maxCalleeCallStack tB stmt = maxCalleeCallStack tA stmt := by
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ => rfl
  | call _ calleeIdx _ _ =>
    unfold maxCalleeCallStack
    have hget := getElem?_contract_eq h calleeIdx
    cases hA : tA[calleeIdx]? with
    | none =>
      rw [hA] at hget
      cases hB : tB[calleeIdx]? with
      | none => rfl
      | some _ => rw [hB] at hget; cases hget
    | some eA =>
      rw [hA] at hget
      cases hB : tB[calleeIdx]? with
      | none => rw [hB] at hget; cases hget
      | some eB =>
        rw [hB] at hget; simp only [Option.map_some, Option.some.injEq] at hget
        dsimp only; rw [hget]
  | ifNz _ t e iht ihe => unfold maxCalleeCallStack; rw [iht, ihe]
  | forLoop _ _ b ihb => unfold maxCalleeCallStack; exact ihb
  | pair s1 s2 ih1 ih2 => unfold maxCalleeCallStack; rw [ih1, ih2]

private theorem staticStackBound_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (prog : ScalarCallProg) :
    staticStackBound prog tB = staticStackBound prog tA := by
  unfold staticStackBound
  rw [maxCalleeCallStack_congr_contracts h prog.body]

private theorem evalForStepBound_congr
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (iterSlot : Nat) (body : ScalarCallStmt)
    {sA sB : SlotEnv → Mem → Nat}
    (hs : ∀ e m, sB e m = sA e m) :
    ∀ (k base : Nat) (e : SlotEnv) (m : Mem),
      evalForStepBound tB iterSlot body sB base k e m =
      evalForStepBound tA iterSlot body sA base k e m := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro base e m
    unfold evalForStepBound
    dsimp only
    rw [hs e m, evalScalarCallStmt_congr_contracts h body e m]
    cases evalScalarCallStmt tA body e m with
    | mk e1 m1 =>
      dsimp only
      rw [ih (base + 1) _ m1]

private theorem evalStmtStepBound_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (stmt : ScalarCallStmt) (env : SlotEnv) (mem : Mem) :
    evalStmtStepBound tB stmt env mem = evalStmtStepBound tA stmt env mem := by
  induction stmt generalizing env mem with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ | call _ _ _ _ => rfl
  | ifNz cond t e iht ihe =>
    unfold evalStmtStepBound
    split
    · rw [iht env mem]
    · rw [ihe env mem]
  | forLoop countSlot iterSlot body ihb =>
    unfold evalStmtStepBound
    rw [evalForStepBound_congr h iterSlot body ihb]
  | pair s1 s2 ih1 ih2 =>
    unfold evalStmtStepBound
    dsimp only
    rw [evalScalarCallStmt_congr_contracts h s1 env mem]
    cases evalScalarCallStmt tA s1 env mem with
    | mk e1 m1 =>
      dsimp only
      rw [ih1 env mem, ih2 e1 m1]

private theorem stepBound_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (prog : ScalarCallProg) (init : MemAbiInitState) :
    stepBound prog tB init = stepBound prog tA init := by
  unfold stepBound callerStepBound
  rw [evalStmtStepBound_congr_contracts h prog.body]

private theorem checkStmtSafe_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (pre : EntryExtentPre) (stmt : ScalarCallStmt) (st : AbsState) :
    checkStmtSafe pre tB stmt st = checkStmtSafe pre tA stmt st := by
  induction stmt generalizing st with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ => rfl
  | call dst calleeIdx calleeHash args =>
    unfold checkStmtSafe
    have hget := getElem?_contract_eq h calleeIdx
    cases hA : tA[calleeIdx]? with
    | none =>
      rw [hA] at hget
      cases hB : tB[calleeIdx]? with
      | none => rfl
      | some _ => rw [hB] at hget; cases hget
    | some eA =>
      rw [hA] at hget
      cases hB : tB[calleeIdx]? with
      | none => rw [hB] at hget; cases hget
      | some eB =>
        rw [hB] at hget; simp only [Option.map_some, Option.some.injEq] at hget
        dsimp only; rw [hget]
  | ifNz cond t e iht ihe =>
    unfold checkStmtSafe
    dsimp only
    rw [iht]
    cases checkStmtSafe pre tA t _ with
    | none => rfl
    | some stT =>
      dsimp only
      rw [ihe]
  | forLoop countSlot iterSlot body ihb =>
    unfold checkStmtSafe
    dsimp only
    split
    · rw [ihb]
    · rfl
  | pair s1 s2 ih1 ih2 =>
    unfold checkStmtSafe
    rw [ih1]
    cases checkStmtSafe pre tA s1 st with
    | none => rfl
    | some st1 => exact ih2 st1

theorem checkProgSafe_congr_contracts
    {tA tB : List LinkEntry}
    (h : tA.map LinkEntry.contract = tB.map LinkEntry.contract)
    (prog : ScalarCallProg) (pre : EntryExtentPre) :
    checkProgSafe prog tB pre = checkProgSafe prog tA pre := by
  unfold checkProgSafe
  rw [checkStmtSafe_congr_contracts h pre prog.body]

/-- **Generic Contract Verified Late-Binding / Swap Theorem (`contract_swap_preserves_linked_caller`)**:
Given ANY `ScalarCallProg`, ANY `EntryExtentPre`, and ANY two lists of separately-certified
`LinkedCallee` implementations (`calleesA` and `calleesB` — potentially completely different
x86_64/AVX2/AVX-512 machine bytes, different executors `execFn`, and even different `targetOff`s!)
that satisfy the **EXACT SAME** contract list (`calleesA.map LinkedCallee.contract = calleesB.map LinkedCallee.contract`):
- Replacing `calleesA` with `calleesB` requires **ZERO re-proving** of `checkProgSafe`,
  `CalleeFramePreserving`, `staticStackBound`, `stepBound`, or `evalScalarCallProg`,
- AND preserves the exact linked-binary return value `postB.rax = postA.rax`, exact
  byte-for-byte final memory `postB.mem = postA.mem`, `memFramePreserved`, all 6 System V
  callee-saved GPRs, stack balance (`postB.rsp = init.rsp0 + 8#64`), return address,
  exact `staticStackBound`, and `stepBound`! -/
theorem contract_swap_preserves_linked_caller
    (prog : ScalarCallProg)
    (pre : EntryExtentPre)
    (calleesA calleesB : List LinkedCallee)
    (callerChunksA linkedImageChunksA : List (List UInt8))
    (callerChunksB linkedImageChunksB : List (List UInt8))
    (hcontracts : calleesA.map LinkedCallee.contract = calleesB.map LinkedCallee.contract)
    (hvalA : validateLinkedBinary prog calleesA callerChunksA linkedImageChunksA = true)
    (hvalB : validateLinkedBinary prog calleesB callerChunksB linkedImageChunksB = true)
    (hsafeA : checkProgSafe prog (calleesA.map LinkedCallee.toLinkEntry) pre = true)
    (hframesA : ∀ lc ∈ calleesA, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog (calleesA.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat pre init writable) :
    let linkA := calleesA.map LinkedCallee.toLinkEntry
    let linkB := calleesB.map LinkedCallee.toLinkEntry
    checkProgSafe prog linkB pre = true ∧
    staticStackBound prog linkB = staticStackBound prog linkA ∧
    stepBound prog linkB init = stepBound prog linkA init ∧
    evalScalarCallProg prog linkB init.rdi init.rsi init.rdx init.rcx init.mem0 =
      evalScalarCallProg prog linkA init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (stepsA stepsB : Nat) (postA postB : CallLinkState),
      ExecLinkedBinary linkedImageChunksA.flatten calleesA havoc stepsA
        (initCallLinkState init writable stackLimit stackMem0) postA ∧
      ExecLinkedBinary linkedImageChunksB.flatten calleesB havoc stepsB
        (initCallLinkState init writable stackLimit stackMem0) postB ∧
      stepsA ≤ stepBound prog linkA init ∧
      stepsB ≤ stepBound prog linkA init ∧
      postA.halted = true ∧
      postB.halted = true ∧
      postB.rax = postA.rax ∧
      (∀ addr : BitVec 64, postB.mem addr = postA.mem addr) ∧
      memFramePreserved init.mem0 postB.mem writable ∧
      postB.rbx = init.rbx0 ∧ postB.rbp = init.rbp0 ∧
      postB.r12 = init.r12_0 ∧ postB.r13 = init.r13_0 ∧
      postB.r14 = init.r14_0 ∧ postB.r15 = init.r15_0 ∧
      postB.rsp = init.rsp0 + 8#64 ∧ postB.retPc = init.retAddr ∧
      postB.maxStackUsed ≤ staticStackBound prog linkA := by
  have hlinkEq : (calleesA.map LinkedCallee.toLinkEntry).map LinkEntry.contract =
                 (calleesB.map LinkedCallee.toLinkEntry).map LinkEntry.contract := by
    rw [List.map_map, List.map_map]
    exact hcontracts
  have hsafeB_bool : checkProgSafe prog (calleesB.map LinkedCallee.toLinkEntry) pre = true := by
    rw [checkProgSafe_congr_contracts hlinkEq prog pre]; exact hsafeA
  have hstackEq : staticStackBound prog (calleesB.map LinkedCallee.toLinkEntry) =
                  staticStackBound prog (calleesA.map LinkedCallee.toLinkEntry) :=
    staticStackBound_congr_contracts hlinkEq prog
  have hstepEq : stepBound prog (calleesB.map LinkedCallee.toLinkEntry) init =
                 stepBound prog (calleesA.map LinkedCallee.toLinkEntry) init :=
    stepBound_congr_contracts hlinkEq prog init
  have hevalEq : evalScalarCallProg prog (calleesB.map LinkedCallee.toLinkEntry)
                   init.rdi init.rsi init.rdx init.rcx init.mem0 =
                 evalScalarCallProg prog (calleesA.map LinkedCallee.toLinkEntry)
                   init.rdi init.rsi init.rdx init.rcx init.mem0 :=
    evalScalarCallProg_congr_contracts hlinkEq prog init.rdi init.rsi init.rdx init.rcx init.mem0
  have hframesB : ∀ lc ∈ calleesB, CalleeFramePreserving lc.contract := by
    intro lc hmemB
    have hcMemB : lc.contract ∈ calleesB.map LinkedCallee.contract := List.mem_map_of_mem hmemB
    rw [← hcontracts] at hcMemB
    rcases List.mem_map.mp hcMemB with ⟨lcA, hmemA, hce⟩
    rw [← hce]
    exact hframesA lcA hmemA
  have hpsA := checkProgSafe_sound prog (calleesA.map LinkedCallee.toLinkEntry) pre hsafeA init writable hpre
  have hpsB := checkProgSafe_sound prog (calleesB.map LinkedCallee.toLinkEntry) pre hsafeB_bool init writable hpre
  have hstackB : staticStackBound prog (calleesB.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hstackEq]; exact hstack
  refine ⟨hsafeB_bool, hstackEq, hstepEq, hevalEq, ?_⟩
  intro havoc
  rcases validateLinkedBinary_sound prog calleesA callerChunksA linkedImageChunksA
      hvalA hframesA init writable stackLimit stackMem0 halign hstack hdisj hpsA havoc with
    ⟨stepsA, postA, hexA, hstepA, hhaltA, hraxA, hmemA, _⟩
  rcases validateLinkedBinary_sound prog calleesB callerChunksB linkedImageChunksB
      hvalB hframesB init writable stackLimit stackMem0 halign hstackB hdisj hpsB havoc with
    ⟨stepsB, postB, hexB, hstepB, hhaltB, hraxB, hmemB, hfrB,
      hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B, hrspB, hretB, hstkB⟩
  refine ⟨stepsA, stepsB, postA, postB, hexA, hexB, hstepA, ?_, hhaltA, hhaltB, ?_, ?_, hfrB,
    hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B, hrspB, hretB, ?_⟩
  · rw [← hstepEq]; exact hstepB
  · rw [hraxB, hraxA, hevalEq]
  · intro addr; rw [hmemB addr, hmemA addr, hevalEq]
  · rw [← hstackEq]; exact hstkB

/-- Specialized single-callee corollary: verified late-binding swap from `k1BaseLinkedCallee` →
`k1Avx2LinkedCallee` behind `byteClassScannerContract` preserves all caller guarantees
universally over **ANY** initial vector/opmask state `(ymmInit, zmmHiInit, kInit)` AND
**ANY** adversarial post-call havoc schedule `havoc : Nat → CallerSavedHavoc`! -/
theorem k1_hot_swap_base_to_avx2
    (prog : ScalarCallProg) (pre : EntryExtentPre)
    (offA offB : Nat) (h : String)
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (callerChunksA linkedImageChunksA callerChunksB linkedImageChunksB : List (List UInt8))
    (hvalA : validateLinkedBinary prog [k1BaseLinkedCallee offA h] callerChunksA linkedImageChunksA = true)
    (hvalB : validateLinkedBinary prog [k1Avx2LinkedCallee offB h ymmInit zmmHiInit kInit] callerChunksB linkedImageChunksB = true)
    (hsafeA : checkProgSafe prog ([k1BaseLinkedCallee offA h].map LinkedCallee.toLinkEntry) pre = true)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog ([k1BaseLinkedCallee offA h].map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat pre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (stepsA stepsB : Nat) (postA postB : CallLinkState),
      ExecLinkedBinary linkedImageChunksA.flatten [k1BaseLinkedCallee offA h] havoc stepsA
        (initCallLinkState init writable stackLimit stackMem0) postA ∧
      ExecLinkedBinary linkedImageChunksB.flatten [k1Avx2LinkedCallee offB h ymmInit zmmHiInit kInit] havoc stepsB
        (initCallLinkState init writable stackLimit stackMem0) postB ∧
      postB.rax = postA.rax ∧
      (∀ addr : BitVec 64, postB.mem addr = postA.mem addr) ∧
      memFramePreserved init.mem0 postB.mem writable := by
  intro havoc
  have hframes : ∀ lc ∈ [k1BaseLinkedCallee offA h], CalleeFramePreserving lc.contract := by
    intro lc hlc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc; subst hlc
    exact byteClassScanner_frame_preserving h
  have hres := contract_swap_preserves_linked_caller prog pre
    [k1BaseLinkedCallee offA h] [k1Avx2LinkedCallee offB h ymmInit zmmHiInit kInit]
    callerChunksA linkedImageChunksA callerChunksB linkedImageChunksB
    rfl hvalA hvalB hsafeA hframes init writable stackLimit stackMem0 halign hstack hdisj hpre
  rcases hres.2.2.2.2 havoc with ⟨stepsA, stepsB, postA, postB, hexA, hexB, _, _, _, _, hrax, hmem, hfr, _⟩
  exact ⟨stepsA, stepsB, postA, postB, hexA, hexB, hrax, hmem, hfr⟩

/-! ============================================================================
    SECTION 5: Fail-Closed Negative Controls in Pure Lean 4.35
    ============================================================================ -/

/-- **Negative Control 1 (Wrong-Contract Substitution Refuted)**:
`k2Avx2Bytes` (`K2_resp_sigil_scan`, matching only `{'$', '+', '-', ':'}` and omitting `'\n'`)
CANNOT satisfy `CalleeSound execK1Avx2Callee k2Avx2Bytes (byteClassScannerContract h)`! -/
theorem neg_wrong_contract_k2_refutes_byte_class_scanner (h : String) :
    ¬ CalleeSound execK1Avx2Callee k2Avx2Bytes (byteClassScannerContract h) := by
  intro hsound
  let mem0 : Mem := fun _ => 10
  let init : MemAbiInitState :=
    { defaultMemAbiInit 0x10000000#64 0x20000000#64 1#64 0#64 mem0 [(0x10000000#64, 1#64)] with
      rsp0 := 0x7FFF0008#64 }
  let writable : List MemRange := [(0x20000000#64, 8#64)]
  have halign : init.rsp0.toNat % 16 = 8 := by decide
  have hpre : (byteClassScannerContract h).precond init.rdi init.rsi init.rdx init.rcx
      init.mem0 init.readable writable := by
    refine ⟨by decide, ⟨by decide, fun off hoff => ?_⟩, by decide, List.mem_cons_self ..⟩
    have hoff0 : off = 0 := by
      have : init.rdx.toNat = 1 := by decide
      omega
    subst hoff0; decide
  rcases hsound init writable halign hpre with ⟨fuel, post, hex, hrax, _⟩
  unfold execK1Avx2Callee execK1Avx2CalleeWithVec at hex
  dsimp only at hex
  cases hexA : execX86Avx2Abi k2Avx2Bytes [(init.rsi, 8#64)] fuel
      { base := { init with readable := [(init.rdi, init.rdx)] },
        ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 } with
  | none => rw [hexA] at hex; cases hex
  | some pA =>
    rw [hexA] at hex; simp only [Option.map_some, Option.some.injEq] at hex; subst hex
    have hk2Tail : ∀ x : BitVec 8, scalarTailVal k2Avx2Params.scalarMask64 x =
        (if lutMatchByte k2Avx2Params x then 1#64 else 0#64) := by
      intro x; revert x; decide
    have hupre : unboundedPrecond { init with readable := [(init.rdi, init.rdx)] } 1#64 8#64 :=
      ⟨rfl, by decide, rfl, by decide, by decide, by decide⟩
    rcases avx2_nibble_lut_exec_correct k2Avx2Params hk2Tail
        { init with readable := [(init.rdi, init.rdx)] } (fun _ => 0#256) 1#64 hupre with
      ⟨p2, hex2, hrax2, _⟩
    have hdet : pA = p2 := by
      have hmax1 := Nat.le_max_left fuel (linearFuel 64 16 1)
      have hmax2 := Nat.le_max_right fuel (linearFuel 64 16 1)
      unfold k2Avx2Bytes at hexA
      unfold execX86Avx2Abi at hexA hex2
      rw [decodeAvx2Program_buildAvx2NibbleLutBytes k2Avx2Params] at hexA hex2
      dsimp only at hexA hex2
      have h1 := execAvx2Loop_fuel_mono hmax1 hexA
      have h2 := execAvx2Loop_fuel_mono hmax2 hex2
      rw [h1] at h2
      exact Option.some.inj h2
    subst hdet
    have h0 : pA.rax = 0#64 := by rw [hrax2]; decide
    have h1 : (byteClassScannerContract h).specRet init.rdi init.rsi init.rdx init.rcx init.mem0 = 1#64 := by
      dsimp only [byteClassScannerContract]; decide
    simp only [liftAvx2Post] at hrax
    rw [h0, h1] at hrax
    cases hrax

/-- 1-bit mutated AVX2 LUT parameters (flips bit 0 of `loTblLo64` and `scalarMask64`, causing
byte `0x00` to be falsely counted as a RESP control byte). -/
def k1MutatedAvx2Params : Avx2NibbleLutParams :=
  { k1Avx2Params with
    loTblLo64 := k1Avx2Params.loTblLo64 ||| 1#64,
    scalarMask64 := k1Avx2Params.scalarMask64 ||| 1#64 }

/-- Exact 231-byte mutated AVX2 machine code built from `k1MutatedAvx2Params`. -/
def k1MutatedAvx2Bytes : List UInt8 :=
  buildAvx2NibbleLutBytes k1MutatedAvx2Params

/-- **Negative Control 2 (1-Bit Mutated AVX2 LUT Refuted)**:
Flipping bit 0 of `k1Avx2Params.loTblLo64` (`k1MutatedAvx2Bytes`) causes byte `0x00` to be falsely
counted (`n = 1` zero byte returns `1` instead of `0`) — mathematically refuting
`CalleeSound execK1Avx2Callee k1MutatedAvx2Bytes (byteClassScannerContract h)`! -/
theorem neg_mutated_lut_refutes_byte_class_scanner (h : String) :
    ¬ CalleeSound execK1Avx2Callee k1MutatedAvx2Bytes (byteClassScannerContract h) := by
  intro hsound
  let mem0 : Mem := fun _ => 0
  let init : MemAbiInitState :=
    { defaultMemAbiInit 0x10000000#64 0x20000000#64 1#64 0#64 mem0 [(0x10000000#64, 1#64)] with
      rsp0 := 0x7FFF0008#64 }
  let writable : List MemRange := [(0x20000000#64, 8#64)]
  have halign : init.rsp0.toNat % 16 = 8 := by decide
  have hpre : (byteClassScannerContract h).precond init.rdi init.rsi init.rdx init.rcx
      init.mem0 init.readable writable := by
    refine ⟨by decide, ⟨by decide, fun off hoff => ?_⟩, by decide, List.mem_cons_self ..⟩
    have hoff0 : off = 0 := by
      have : init.rdx.toNat = 1 := by decide
      omega
    subst hoff0; decide
  rcases hsound init writable halign hpre with ⟨fuel, post, hex, hrax, _⟩
  unfold execK1Avx2Callee execK1Avx2CalleeWithVec at hex
  dsimp only at hex
  cases hexA : execX86Avx2Abi k1MutatedAvx2Bytes [(init.rsi, 8#64)] fuel
      { base := { init with readable := [(init.rdi, init.rdx)] },
        ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 } with
  | none => rw [hexA] at hex; cases hex
  | some pA =>
    rw [hexA] at hex; simp only [Option.map_some, Option.some.injEq] at hex; subst hex
    have hmutTail : ∀ x : BitVec 8, scalarTailVal k1MutatedAvx2Params.scalarMask64 x =
        (if lutMatchByte k1MutatedAvx2Params x then 1#64 else 0#64) := by
      intro x; revert x; decide
    have hupre : unboundedPrecond { init with readable := [(init.rdi, init.rdx)] } 1#64 8#64 :=
      ⟨rfl, by decide, rfl, by decide, by decide, by decide⟩
    rcases avx2_nibble_lut_exec_correct k1MutatedAvx2Params hmutTail
        { init with readable := [(init.rdi, init.rdx)] } (fun _ => 0#256) 1#64 hupre with
      ⟨p2, hex2, hrax2, _⟩
    have hdet : pA = p2 := by
      have hmax1 := Nat.le_max_left fuel (linearFuel 64 16 1)
      have hmax2 := Nat.le_max_right fuel (linearFuel 64 16 1)
      unfold k1MutatedAvx2Bytes at hexA
      unfold execX86Avx2Abi at hexA hex2
      rw [decodeAvx2Program_buildAvx2NibbleLutBytes k1MutatedAvx2Params] at hexA hex2
      dsimp only at hexA hex2
      have h1 := execAvx2Loop_fuel_mono hmax1 hexA
      have h2 := execAvx2Loop_fuel_mono hmax2 hex2
      rw [h1] at h2
      exact Option.some.inj h2
    subst hdet
    have h1_val : pA.rax = 1#64 := by rw [hrax2]; decide
    have h0_val : (byteClassScannerContract h).specRet init.rdi init.rsi init.rdx init.rcx init.mem0 = 0#64 := by
      dsimp only [byteClassScannerContract]; decide
    simp only [liftAvx2Post] at hrax
    rw [h1_val, h0_val] at hrax
    cases hrax

/-- **Negative Control 3 (Contract-Hash Mismatch Rejected by Reflective Validator)**:
A caller invoking `byteClassScannerContractHash` rejects a `LinkedCallee` bound to a different
contract hash (`fnv1aHashU8DefaultHash`) via `validateLinkedBinary ... = false`! -/
theorem neg_wrong_contract_hash_rejected_by_validator :
    let prog : ScalarCallProg :=
      { numSlots := 6, frameBytes := 48, retSlot := 4,
        body := .call 4 0 byteClassScannerContractHash [0, 1, 2] }
    let wrongCallee := k1Avx2LinkedCallee 128 fnv1aHashU8DefaultHash
    validateLinkedBinary prog [wrongCallee] [[]] [[]] = false := by
  decide

/-! ============================================================================
    SECTION 6: Pure-Kernel Axiom Audit
    ============================================================================ -/

#print axioms byteClassScanner_frame_preserving
#print axioms k1_base_resource_sound
#print axioms k1_base_callee_sound
#print axioms k1_fast_resource_sound
#print axioms k1_fast_callee_sound
#print axioms k1_avx2_resource_sound
#print axioms k1_avx2_callee_sound
#print axioms contract_swap_preserves_linked_caller
#print axioms k1_hot_swap_base_to_avx2
#print axioms neg_wrong_contract_k2_refutes_byte_class_scanner
#print axioms neg_mutated_lut_refutes_byte_class_scanner
#print axioms neg_wrong_contract_hash_rejected_by_validator

end X86_64ContractSwapSem
