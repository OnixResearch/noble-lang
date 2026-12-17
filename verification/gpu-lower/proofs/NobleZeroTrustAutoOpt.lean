import NobleRewriteTrace
import NobleLeakageContract
import X86_64InclusiveAccounting
import NobleRegionBridge
import NobleModelMigrations

/-!
# Proof-Carrying Contract Auto-Optimization & Zero-Trust Adversarial Delivery (`NobleZeroTrustAutoOpt`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).

All newly introduced `structure` and `inductive` types are cleanly `Zt*`-prefixed (0 duplicate
type names across ALL `.lean` files under `verification/gpu-lower/proofs/`).

## Architecture & Formal Guarantees
1. **Zero-Trust Adversarial Producer & Network Model (`ZtIdentity4`, `ZtUntrustedProposal`, `ZtChannel`):**
   - Explicitly models an untrusted, fully adversarial remote producer / AI optimizer / network
     that can submit arbitrary candidate native bytes, arbitrary rewrite traces, arbitrary
     claimed 4-layer identities `(specId, contractId, abiId, artifactHash)`, arbitrary claimed
     inclusive step/stack bounds, and arbitrary self-attestation flags (`producerSelfAttested`,
     completely ignored by the consumer!).
   - Zero trust in producer, network, or compiler: the consumer independently checks every
     eligibility, preference, and binding condition against its frozen `ZtFrozenSlotPolicy`.
2. **Consumer-Owned 3-Stage Auto-Optimization Pipeline (`Eligibility -> Preference -> Binding`):**
   - `ztCheckEligibility` (Stage 1): verifies frozen `(specId, contractId, abiId)` immutability,
     artifact digest binding, hard caller stack capacity budget (`≤ maxStackBytes`), exact
     witness byte-binding (`candidateBytes == witness.boundBytes`), bound soundness
     (`witness.provenBound ≤ claimedBound`), layout placement (`targetOff`), and on the
     rewrite-trace path deterministic `NobleRewriteTrace.replayTrace`, `validateLayout`,
     `resourceNonRegression`, and separate instruction-derived `validateOptimizedCt`.
   - `ztCheckPreference` (Stage 2): enforces strict inclusive-bound improvement
     (`claimedBound < s.provenBound` under `.strictImprove`) or non-regressing replacement
     (`claimedBound ≤ s.provenBound` under `.nonRegressing`).
   - `ztBindSlot` (Stage 3): atomically installs the verified candidate into the active slot
     without altering frozen `(specId, contractId, abiId)`.
   - `ztAutoOptStep` / `ztAutoOptTrace` / `ztAutoOptChannelTrace`: deterministic state transition
     and trace execution over arbitrary adversarial proposal streams.
3. **Core Soundness & Security Theorems:**
   - `zero_trust_adversarial_safety`: every adversarial proposal (wrong spec/contract/ABI,
     hash mismatch, missing proof, tampered bytes, invalid rewrite trace, invalid layout,
     secret-dependent branch/load, unproved smaller bound, stack overflow, target mismatch, or
     non-improving regression) is rejected fail-closed with `s' = s`.
   - `auto_opt_step_preserves_spec_ct_and_improves_bound`: every accepted strict auto-optimization
     step preserves frozen `spec_id` functional equivalence, caller-visible `FinalMem` / `specMem`,
     ABI/stack safety, and instruction-derived CT non-interference while strictly reducing the
     proven inclusive native-instruction bound (`s'.provenBound < s.provenBound`).
   - `auto_opt_trace_invariant`: inductive invariance across arbitrary finite sequences of `k`
     untrusted proposals (and arbitrary adversarial `ZtChannel` transformations), guaranteeing
     monotonic non-increasing proven cost (`s_k.provenBound ≤ s_0.provenBound`).
   - `auto_opt_preserves_caller_without_reproof`: any linked caller certified once against the
     slot's abstract `CalleeInterfaceHolds` + `CalleeLeakageContract` remains end-to-end sound
     under `X86_64InclusiveAccounting.ExecRALinkedInclusive` + `LinkedPost` +
     `NobleLeakageContract.composed_leakage_sound` after arbitrary zero-trust auto-optimization
     steps — with **ZERO caller re-proof** and strictly improved composed inclusive bound!
4. **Concrete Verified Sequence, 4 Fail-Closed Counterexamples & Constructive Non-Vacuity:**
   - `zt_concrete_rewrite_auto_opt_sequence`: 2-wave positive auto-optimization using all three
     real proved length-changing rules from `NobleRewriteTrace` (`ruleShiftOrToRol`,
     `ruleShiftByOneCompact`, `ruleAddZeroElim`), shrinking `10 insns / 35 B -> 7 insns / 25 B
     -> 6 insns / 20 B` with verified `InclusiveCalleeInterface` and `validateOptimizedCt = true`.
   - `neg_zt_secret_branch_rejected`: secret-dependent "faster" branch rewrite rejected fail-closed.
   - `neg_zt_fake_bound_rejected`: forged smaller bound rejected fail-closed + impossibility proof.
   - `neg_zt_byte_tamper_rejected`: 1-bit byte tamper rejected fail-closed (both rewrite slot AND
     `NobleModelMigrations.clCalleeBytesTampered` via `neg_cl_bridged_callee_byte_tamper_rejected`).
   - `neg_zt_stack_budget_exceeded_rejected`: lower-step candidate exceeding stack budget rejected.
   - `zt_auto_opt_nonvacuous`: constructive end-to-end witness over a 6-proposal mixed benign +
     adversarial stream, plus `NobleRegionBridge.inst3_callee_bridge_certified` direct bridge witness.
-/

set_option autoImplicit false

namespace NobleZeroTrustAutoOpt

open NobleMemSem (Mem MemRange memFramePreserved inRange)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode evalCond updateReg updateReg_eq updateReg_ne
  flagsOfSub flagsOfTest readMem64Le writeMem64Le applyRel32)
open X86_64CallLinkSem (CalleeContract LinkEntry CalleeFramePreserving StackMemDisjoint
  linkTableWellFormed hasBytesAt)
open X86_64StoreWorldSem (StoreWorldProg StoreWorldStmt SWStmtSafe evalStoreWorldProg)
open X86_64RegAllocLinkedSem (LinkedX86Inst RALinkedState RALinkedCallee RAHavoc
  CalleeInterfaceHolds CalleeResourceSoundUnified CalleeMemLocal ExecRALinked
  RALinkedPlan validateRALinked validateRALinked_sound mkInitialRAState EntryOK LinkedPost
  raStaticStackBound raCallerStepBound unifiedToHeapMem)
open X86_64InclusiveAccounting (callInstructionCost retInstructionCost InclusiveCallee
  ExecutedCallSite sumCallSiteActual sumCallSiteBounds InclusiveCalleeInterface
  StepRALinkedInclusive ExecRALinkedInclusive execRALinkedInclusive_corresponds_to_concrete_exec
  execRALinkedInclusive_exact_decomposition)
open NobleCtLeakageByteSem (CtLeakEvent)
open NobleWholeProtocolCryptoByteProof (CtTaint CtTaintAgree CtSite decodeLinkedProgAt)
open NobleLeakageContract (SecrecyLabel ObserverModel DeclassificationPolicy
  CalleeLeakageContract CallerArgSecrecy ComposedLeakageEnv CalleeLeakageContractHolds
  fullCtObserverName mkFullCtObserver callSiteCompatible callerArgSecrecyFromTaint
  composed_leakage_sound neg_leaky_callee_witness_fails_contract
  negLeakyObserver negLeakyBranchCalleeContract)
open NobleRewriteTrace (CoreInsn insnByteLen programByteLen byteOffset validateLayout
  resourceNonRegression RtState RtLeakEvent stepOneInsn stepInsn execLogged execProg
  FunctionalEquiv RewriteRule RewriteStep RuleLocalSound replayTrace replayTrace_sound
  ruleShiftOrToRol ruleShiftByOneCompact ruleAddZeroElim
  ruleShiftOrToRol_sound ruleShiftByOneCompact_sound ruleAddZeroElim_sound
  RtSecrecyLabel labelOfList validateOptimizedCt validateOptimizedCt_sound PublicInputsAgree
  secretRdiLabels sampleOrigProg sampleOptTrace sampleOptProg origSecretIdProg
  secretBranchOptProg gate_length_changing_rewrite_accepted gate_secret_branch_rewrite_rejected
  mkInitState zeroMem regsWith)
open NobleRegionBridge (BridgeProgramClass inst3CalleeLayout inst3CalleeBytes inst3PlacedCallee
  inst3CalleeContract inst3_callee_bridge_certified)
open NobleModelMigrations (clCalleeBytes clCalleeBytesTampered clPlacedCallee clCalleeContract
  execClBridgedCallee peakStackClBridgedCallee neg_cl_bridged_callee_byte_tamper_rejected)

/-! ============================================================================
    SECTION 1: Canonical CoreInsn Byte Encoder, 4-Layer Content-Addressed
               Identity & Zero-Trust Adversarial Model
    ============================================================================ -/

/-- Build 64-bit REX prefix (`0x48 | (R << 2) | B`) where `regExt` extends ModRM.reg
    and `rmExt` extends ModRM.rm / opcode `+rd`. -/
private def ztRexW (regExt rmExt : Bool) : UInt8 :=
  (0x48 : UInt8) ||| (if regExt then (0x04 : UInt8) else 0x00) ||| (if rmExt then (0x01 : UInt8) else 0x00)

/-- Build ModRM byte `mod=11 (0xC0) | ((reg.low3) << 3) | rm.low3`. -/
private def ztModRMReg (reg rm : Gpr) : UInt8 :=
  (0xc0 : UInt8) ||| (reg.low3 <<< 3) ||| rm.low3

/-- Build ModRM byte with opcode extension `/ext`: `mod=11 (0xC0) | ((ext &&& 7) << 3) | rm.low3`. -/
private def ztModRMExt (ext : UInt8) (rm : Gpr) : UInt8 :=
  (0xc0 : UInt8) ||| ((ext &&& 7) <<< 3) ||| rm.low3

/-- Architectural x86-64 4-bit condition-code nibble `cc` (Intel SDM Vol. 2):
    `CMOVcc` opcode = `0x0F (0x40 ||| cc)`, `Jcc rel32` opcode = `0x0F (0x80 ||| cc)`. -/
private def ztCondCodeNib : CondCode → UInt8
  | .eq  => 0x04 -- E / Z
  | .ne  => 0x05 -- NE / NZ
  | .ult => 0x02 -- B / C
  | .uge => 0x03 -- AE / NC
  | .ule => 0x06 -- BE / NA
  | .ugt => 0x07 -- A / NBE
  | .slt => 0x0c -- L / NGE
  | .sge => 0x0d -- GE / NL
  | .sle => 0x0e -- LE / NG
  | .sgt => 0x0f -- G / NLE

/-- Exact architecturally valid x86-64 byte encoder for `CoreInsn` whose emitted length
    matches `insnByteLen` identically (used directly by the consumer's zero-trust `.rewrite`
    eligibility gate to bind abstract rewrite-trace outputs to exact admitted machine bytes). -/
def ztEncodeCoreInsn : CoreInsn → List UInt8
  | .movRR dst src         => [ztRexW src.isExt dst.isExt, 0x89, ztModRMReg src dst]
  | .movImm dst imm        => [ztRexW false dst.isExt, (0xb8 : UInt8) ||| dst.low3,
                               (imm >>> 0).toNat.toUInt8, (imm >>> 8).toNat.toUInt8,
                               (imm >>> 16).toNat.toUInt8, (imm >>> 24).toNat.toUInt8,
                               (imm >>> 32).toNat.toUInt8, (imm >>> 40).toNat.toUInt8,
                               (imm >>> 48).toNat.toUInt8, (imm >>> 56).toNat.toUInt8]
  | .addRR dst src         => [ztRexW src.isExt dst.isExt, 0x01, ztModRMReg src dst]
  | .addImm dst imm        => if imm == 0#64 then [ztRexW false dst.isExt, 0x83, ztModRMExt 0 dst, 0x00]
                              else [ztRexW false dst.isExt, 0x81, ztModRMExt 0 dst,
                                    (imm >>> 0).toNat.toUInt8, (imm >>> 8).toNat.toUInt8,
                                    (imm >>> 16).toNat.toUInt8, (imm >>> 24).toNat.toUInt8]
  | .xorRR dst src         => [ztRexW src.isExt dst.isExt, 0x31, ztModRMReg src dst]
  | .orRR dst src          => [ztRexW src.isExt dst.isExt, 0x09, ztModRMReg src dst]
  | .andRR dst src         => [ztRexW src.isExt dst.isExt, 0x21, ztModRMReg src dst]
  | .shlImm dst k          => [ztRexW false dst.isExt, 0xc1, ztModRMExt 4 dst, k]
  | .shrImm dst k          => [ztRexW false dst.isExt, 0xc1, ztModRMExt 5 dst, k]
  | .shlOneCompact dst     => [ztRexW false dst.isExt, 0xd1, ztModRMExt 4 dst]
  | .rolImm dst k          => if k == 1 then [ztRexW false dst.isExt, 0xd1, ztModRMExt 0 dst]
                              else [ztRexW false dst.isExt, 0xc1, ztModRMExt 0 dst, k]
  | .cmpRR lhs rhs         => [ztRexW rhs.isExt lhs.isExt, 0x39, ztModRMReg rhs lhs]
  | .cmpImm lhs imm        => if imm == 0#64 then [ztRexW false lhs.isExt, 0x83, ztModRMExt 7 lhs, 0x00]
                              else [ztRexW false lhs.isExt, 0x81, ztModRMExt 7 lhs,
                                    (imm >>> 0).toNat.toUInt8, (imm >>> 8).toNat.toUInt8,
                                    (imm >>> 16).toNat.toUInt8, (imm >>> 24).toNat.toUInt8]
  | .testSelf reg          => [ztRexW reg.isExt reg.isExt, 0x85, ztModRMReg reg reg]
  | .cmov cc dst src       => [ztRexW dst.isExt src.isExt, 0x0f, (0x40 : UInt8) ||| ztCondCodeNib cc,
                               ztModRMReg dst src]
  | .jcc cc _              => [0x0f, (0x80 : UInt8) ||| ztCondCodeNib cc, 0x00, 0x00, 0x00, 0x00]
  | .jmp _                 => [0xe9, 0x00, 0x00, 0x00, 0x00]
  | .load64 dst addrReg    =>
      if addrReg.low3 == 4 then
        -- rsp / r12 base requires SIB = 0x24 (scale=0, index=none(4), base=4)
        [ztRexW dst.isExt addrReg.isExt, 0x8b, (dst.low3 <<< 3) ||| (0x04 : UInt8), 0x24]
      else if addrReg.low3 == 5 then
        -- rbp / r13 base requires mod=01 + disp8=0x00 (mod=00, rm=5 is RIP-relative)
        [ztRexW dst.isExt addrReg.isExt, 0x8b, (0x40 : UInt8) ||| (dst.low3 <<< 3) ||| (0x05 : UInt8), 0x00]
      else
        [ztRexW dst.isExt addrReg.isExt, 0x8b, (dst.low3 <<< 3) ||| addrReg.low3]
  | .store64 addrReg valReg =>
      if addrReg.low3 == 4 then
        [ztRexW valReg.isExt addrReg.isExt, 0x89, (valReg.low3 <<< 3) ||| (0x04 : UInt8), 0x24]
      else if addrReg.low3 == 5 then
        [ztRexW valReg.isExt addrReg.isExt, 0x89, (0x40 : UInt8) ||| (valReg.low3 <<< 3) ||| (0x05 : UInt8), 0x00]
      else
        [ztRexW valReg.isExt addrReg.isExt, 0x89, (valReg.low3 <<< 3) ||| addrReg.low3]
  | .pushReg r             => if r.isExt then [0x41, (0x50 : UInt8) ||| r.low3] else [(0x50 : UInt8) ||| r.low3]
  | .popReg r              => if r.isExt then [0x41, (0x58 : UInt8) ||| r.low3] else [(0x58 : UInt8) ||| r.low3]
  | .ret                   => [0xc3]

/-- Little-endian 4-byte serialization of a signed 32-bit `BitVec 32` (`rel32` displacement). -/
def ztBv32ToLeBytes (v : BitVec 32) : List UInt8 :=
  [ (v.toNat &&& 0xff).toUInt8,
    ((v.toNat >>> 8) &&& 0xff).toUInt8,
    ((v.toNat >>> 16) &&& 0xff).toUInt8,
    ((v.toNat >>> 24) &&& 0xff).toUInt8 ]

/-- Byte offset of instruction index `pc` within `prog` (`programByteLen (prog.take pc)`). -/
def ztByteOffset (prog : List CoreInsn) (pc : Nat) : Nat :=
  programByteLen (prog.take pc)

/-- True x86-64 RIP-relative signed `rel32` byte displacement (`[R2-P0-3]`):
    `byteOffset(prog, tgt) - byteOffset(prog, pc + 1)`. -/
def ztRel32 (prog : List CoreInsn) (pc tgt : Nat) : BitVec 32 :=
  BitVec.ofInt 32 ((ztByteOffset prog tgt : Int) - (ztByteOffset prog (pc + 1) : Int))

/-- Context-aware x86-64 instruction encoder emitting TRUE RIP-relative signed `rel32`
    byte displacements for `.jcc` and `.jmp` (`[R2-P0-3]`). -/
def ztEncodeCoreInsnAt (prog : List CoreInsn) (pc : Nat) : CoreInsn → List UInt8
  | .jcc cc tgt => [0x0f, (0x80 : UInt8) ||| ztCondCodeNib cc] ++ ztBv32ToLeBytes (ztRel32 prog pc tgt)
  | .jmp tgt    => [0xe9] ++ ztBv32ToLeBytes (ztRel32 prog pc tgt)
  | ins         => ztEncodeCoreInsn ins

def ztEncodeCoreProgAux (prog : List CoreInsn) : Nat → List CoreInsn → List UInt8
  | _, [] => []
  | pc, ins :: rest => ztEncodeCoreInsnAt prog pc ins ++ ztEncodeCoreProgAux prog (pc + 1) rest

/-- Encode an entire `List CoreInsn` into exact x86-64 bytes with TRUE RIP-relative signed `rel32`
    branch displacements (`[R2-P0-3]`). -/
def ztEncodeCoreProg (prog : List CoreInsn) : List UInt8 :=
  ztEncodeCoreProgAux prog 0 prog

private theorem ztEncodeCoreInsn_len (ins : CoreInsn) :
    (ztEncodeCoreInsn ins).length = insnByteLen ins := by
  cases ins with
  | load64 _ addrReg => cases addrReg <;> rfl
  | store64 addrReg _ => cases addrReg <;> rfl
  | _ => simp only [ztEncodeCoreInsn, insnByteLen] <;> (try split) <;> rfl

private theorem ztEncodeCoreInsnAt_len (prog : List CoreInsn) (pc : Nat) (ins : CoreInsn) :
    (ztEncodeCoreInsnAt prog pc ins).length = insnByteLen ins := by
  have h := ztEncodeCoreInsn_len ins
  cases ins with
  | jcc _ _ => rfl
  | jmp _ => rfl
  | _ => exact h

/-- Architectural encoding sanity checks for `ztEncodeCoreInsn` & `ztEncodeCoreProg`
    (REX.R/REX.B, ModRM `0xC0`, SIB `0x24`, `rbp` disp8 `0x00`, sign-extended `imm32`,
    and TRUE RIP-relative `Jcc`/`JMP` `rel32` byte displacements, `[R2-P0-2]`, `[R2-P0-3]`). -/
theorem ztEncodeCoreInsn_x86_64_kat :
    ztEncodeCoreInsn (.movRR .r8 .r9) = [0x4d, 0x89, 0xc8] ∧
    ztEncodeCoreInsn (.cmov .ne .r10 .r11) = [0x4d, 0x0f, 0x45, 0xd3] ∧
    ztEncodeCoreProg [.cmpRR .rax .rdi, .jcc .slt 3, .addImm .rax (-1#64), .ret] =
      [0x48, 0x39, 0xf8,
       0x0f, 0x8c, 0x07, 0x00, 0x00, 0x00,
       0x48, 0x81, 0xc0, 0xff, 0xff, 0xff, 0xff,
       0xc3] ∧
    ztEncodeCoreInsn (.load64 .rax .rsp) = [0x48, 0x8b, 0x04, 0x24] ∧
    ztEncodeCoreInsn (.load64 .rax .rbp) = [0x48, 0x8b, 0x45, 0x00] ∧
    ztEncodeCoreInsn (.store64 .r12 .r15) = [0x4d, 0x89, 0x3c, 0x24] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact byte-length parity between `ztEncodeCoreProg` and `NobleRewriteTrace.programByteLen`. -/
theorem ztEncodeCoreProg_length_eq_programByteLen (prog : List CoreInsn) :
    (ztEncodeCoreProg prog).length = programByteLen prog := by
  have haux : ∀ (ps : List CoreInsn) (pc acc : Nat),
      acc + (ztEncodeCoreProgAux prog pc ps).length = ps.foldl (fun a i => a + insnByteLen i) acc := by
    intro ps
    induction ps with
    | nil => intro _ acc; simp [ztEncodeCoreProgAux]
    | cons ins rest ih =>
      intro pc acc
      simp only [ztEncodeCoreProgAux, List.length_append, List.foldl_cons, ztEncodeCoreInsnAt_len]
      rw [← Nat.add_assoc, ih (pc + 1) (acc + insnByteLen ins)]
  simpa [ztEncodeCoreProg, programByteLen] using haux prog 0 0

/-! ### Exact Byte-Level `CoreInsn` Decoder & Universal Roundtrip (`[P1-27b]`) -/

/-- Decode 4-bit architectural x86-64 condition-code nibble back to `CondCode`. -/
private def ztDecodeCondCodeNib : UInt8 → Option CondCode
  | 0x04 => some .eq
  | 0x05 => some .ne
  | 0x02 => some .ult
  | 0x03 => some .uge
  | 0x06 => some .ule
  | 0x07 => some .ugt
  | 0x0c => some .slt
  | 0x0d => some .sge
  | 0x0e => some .sle
  | 0x0f => some .sgt
  | _    => none

private theorem ztDecodeCondCodeNib_encode (cc : CondCode) :
    ztDecodeCondCodeNib (ztCondCodeNib cc) = some cc := by
  cases cc <;> rfl

/-- Decode 4 little-endian bytes into an unsigned 32-bit `Nat`. -/
private def ztLe4ToNat (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216

/-- Decode 8 little-endian bytes into a 64-bit `BitVec 64`. -/
private def ztLe8ToBv64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (ztLe4ToNat b0 b1 b2 b3 + ztLe4ToNat b4 b5 b6 b7 * 4294967296)

/-- Canonical sign-extended 32-bit immediate predicate (`[R2-P0-2]`):
    x86-64 `REX.W 0x81` (`add r/m64, imm32` and `cmp r/m64, imm32`) sign-extends the 32-bit
    immediate to 64 bits (`imm = BitVec.signExtend 64 (imm.setWidth 32)`). -/
def ztIsCanonicalSext32 (imm : BitVec 64) : Prop :=
  imm = BitVec.signExtend 64 (imm.setWidth 32)

/-- Exact encoding validity side-condition for context-free `ztEncodeCoreInsn` (`[R2-P0-2]`, `[R2-P0-3]`):
    - 32-bit immediates (`addImm`, `cmpImm`) MUST be canonical sign-extended 32-bit values
      (`imm = BitVec.signExtend 64 (imm.setWidth 32)`), matching x86-64 `REX.W 0x81` hardware semantics.
    - Relative branches (`jcc`, `jmp`) depend on program layout and are validated via `ztProgValidEnc`. -/
def ztInsnValidEnc : CoreInsn → Prop
  | .addImm _ imm => ztIsCanonicalSext32 imm
  | .cmpImm _ imm => ztIsCanonicalSext32 imm
  | .jcc _ _      => False
  | .jmp _        => False
  | _             => True

/-- Program-level encoding validity predicate (`[R2-P0-2]`, `[R2-P0-3]`):
    1. Total encoded byte length fits in signed 32-bit `rel32` (`< 2^31`),
    2. Every `addImm`/`cmpImm` carries a canonical sign-extended 32-bit immediate, and
    3. Every `jcc`/`jmp` targets an in-bounds instruction index `tgt ≤ prog.length`. -/
def ztProgValidEnc (prog : List CoreInsn) : Prop :=
  programByteLen prog < 2 ^ 31 ∧
  (∀ ins ∈ prog, match ins with
    | .addImm _ imm => ztIsCanonicalSext32 imm
    | .cmpImm _ imm => ztIsCanonicalSext32 imm
    | _             => True) ∧
  (∀ (i : Nat) (cc : CondCode) (tgt : Nat), prog[i]? = some (.jcc cc tgt) → tgt ≤ prog.length) ∧
  (∀ (i : Nat) (tgt : Nat), prog[i]? = some (.jmp tgt) → tgt ≤ prog.length)

/-- Helper decoding the body following a REX.W prefix (`rBit = REX.R`, `bBit = REX.B`). -/
private def ztDecodeRexW (rBit bBit : Bool) : List UInt8 → Option (CoreInsn × List UInt8)
  | 0x89 :: modrm :: rest' =>
    let md := modrm &&& 0xc0
    let reg3 := (modrm >>> 3) &&& 0x07
    let rm3 := modrm &&& 0x07
    if md == 0xc0 then
      match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit rm3 with
      | some src, some dst => some (.movRR dst src, rest')
      | _, _ => none
    else if md == 0x00 && rm3 == 0x04 then
      match rest' with
      | 0x24 :: rest2 =>
        match Gpr.ofExtLow3 bBit 0x04, Gpr.ofExtLow3 rBit reg3 with
        | some addrReg, some valReg => some (.store64 addrReg valReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x40 && rm3 == 0x05 then
      match rest' with
      | 0x00 :: rest2 =>
        match Gpr.ofExtLow3 bBit 0x05, Gpr.ofExtLow3 rBit reg3 with
        | some addrReg, some valReg => some (.store64 addrReg valReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x00 && rm3 != 0x04 && rm3 != 0x05 then
      match Gpr.ofExtLow3 bBit rm3, Gpr.ofExtLow3 rBit reg3 with
      | some addrReg, some valReg => some (.store64 addrReg valReg, rest')
      | _, _ => none
    else none
  | 0x8b :: modrm :: rest' =>
    let md := modrm &&& 0xc0
    let reg3 := (modrm >>> 3) &&& 0x07
    let rm3 := modrm &&& 0x07
    if md == 0x00 && rm3 == 0x04 then
      match rest' with
      | 0x24 :: rest2 =>
        match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit 0x04 with
        | some dst, some addrReg => some (.load64 dst addrReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x40 && rm3 == 0x05 then
      match rest' with
      | 0x00 :: rest2 =>
        match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit 0x05 with
        | some dst, some addrReg => some (.load64 dst addrReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x00 && rm3 != 0x04 && rm3 != 0x05 then
      match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit rm3 with
      | some dst, some addrReg => some (.load64 dst addrReg, rest')
      | _, _ => none
    else none
  | 0x01 :: modrm :: rest' =>
    if (modrm &&& 0xc0) == 0xc0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.addRR dst src, rest')
      | _, _ => none
    else none
  | 0x31 :: modrm :: rest' =>
    if (modrm &&& 0xc0) == 0xc0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.xorRR dst src, rest')
      | _, _ => none
    else none
  | 0x09 :: modrm :: rest' =>
    if (modrm &&& 0xc0) == 0xc0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.orRR dst src, rest')
      | _, _ => none
    else none
  | 0x21 :: modrm :: rest' =>
    if (modrm &&& 0xc0) == 0xc0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.andRR dst src, rest')
      | _, _ => none
    else none
  | 0x39 :: modrm :: rest' =>
    if (modrm &&& 0xc0) == 0xc0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some rhs, some lhs => some (.cmpRR lhs rhs, rest')
      | _, _ => none
    else none
  | 0x85 :: modrm :: rest' =>
    if (modrm &&& 0xc0) == 0xc0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some r1, some r2 => if r1 == r2 then some (.testSelf r1, rest') else none
      | _, _ => none
    else none
  | 0x0f :: op2 :: modrm :: rest' =>
    if (op2 &&& 0xf0) == 0x40 && (modrm &&& 0xc0) == 0xc0 then
      match ztDecodeCondCodeNib (op2 &&& 0x0f),
            Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07),
            Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some cc, some dst, some src => some (.cmov cc dst src, rest')
      | _, _, _ => none
    else none
  | 0x83 :: modrm :: 0x00 :: rest' =>
    if !rBit && (modrm &&& 0xc0) == 0xc0 then
      let ext := (modrm >>> 3) &&& 0x07
      match Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some dst =>
        if ext == 0x00 then some (.addImm dst 0#64, rest')
        else if ext == 0x07 then some (.cmpImm dst 0#64, rest')
        else none
      | none => none
    else none
  | 0x81 :: modrm :: i0 :: i1 :: i2 :: i3 :: rest' =>
    if !rBit && (modrm &&& 0xc0) == 0xc0 then
      let ext := (modrm >>> 3) &&& 0x07
      -- x86-64 `REX.W 0x81` sign-extends `imm32` to 64 bits (`[R2-P0-2]`)!
      let imm := BitVec.signExtend 64 (BitVec.ofNat 32 (ztLe4ToNat i0 i1 i2 i3))
      if imm != 0#64 then
        match Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
        | some dst =>
          if ext == 0x00 then some (.addImm dst imm, rest')
          else if ext == 0x07 then some (.cmpImm dst imm, rest')
          else none
        | none => none
      else none
    else none
  | 0xc1 :: modrm :: k :: rest' =>
    if !rBit && (modrm &&& 0xc0) == 0xc0 then
      let ext := (modrm >>> 3) &&& 0x07
      match Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some dst =>
        if ext == 0x04 then some (.shlImm dst k, rest')
        else if ext == 0x05 then some (.shrImm dst k, rest')
        else if ext == 0x00 && k != 1 then some (.rolImm dst k, rest')
        else none
      | none => none
    else none
  | 0xd1 :: modrm :: rest' =>
    if !rBit && (modrm &&& 0xc0) == 0xc0 then
      let ext := (modrm >>> 3) &&& 0x07
      match Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some dst =>
        if ext == 0x04 then some (.shlOneCompact dst, rest')
        else if ext == 0x00 then some (.rolImm dst 1, rest')
        else none
      | none => none
    else none
  | op :: i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: rest' =>
    if !rBit && (op &&& 0xf8) == 0xb8 then
      (Gpr.ofExtLow3 bBit (op &&& 0x07)).map fun dst =>
        (.movImm dst (ztLe8ToBv64 i0 i1 i2 i3 i4 i5 i6 i7), rest')
    else none
  | _ => none

/-- Raw decoded x86-64 instruction prior to RIP-relative `rel32` branch-target resolution (`[R2-P0-3]`). -/
inductive ZtRawCoreInsn where
  | nonBranch (ins : CoreInsn)
  | jccRel32 (cc : CondCode) (rel32 : BitVec 32)
  | jmpRel32 (rel32 : BitVec 32)
  deriving DecidableEq, Repr

/-- Real byte-level x86-64 decoder for `CoreInsn` decoding REX.W/R/B, 1- and 2-byte opcodes,
    ModRM, SIB (`0x24` for `rsp`/`r12`), disp8 (`0x00` for `rbp`/`r13`), sign-extended `imm32`
    (`REX.W 0x81`), `imm64`, architectural `CondCode` nibbles, and signed RIP-relative `rel32`
    branch displacements (`[R2-P0-2]`, `[R2-P0-3]`). Fails closed (`none`) on any malformed,
    truncated, or unknown byte sequence. -/
def ztDecodeRawCoreInsn : List UInt8 → Option (ZtRawCoreInsn × List UInt8)
  | 0xc3 :: rest => some (.nonBranch .ret, rest)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: rest =>
    some (.jmpRel32 (BitVec.ofNat 32 (ztLe4ToNat b0 b1 b2 b3)), rest)
  | 0x0f :: op2 :: b0 :: b1 :: b2 :: b3 :: rest =>
    if (op2 &&& 0xf0) == 0x80 then
      match ztDecodeCondCodeNib (op2 &&& 0x0f) with
      | some cc => some (.jccRel32 cc (BitVec.ofNat 32 (ztLe4ToNat b0 b1 b2 b3)), rest)
      | none => none
    else none
  | 0x41 :: op :: rest =>
    if (op &&& 0xf8) == 0x50 then
      (Gpr.ofExtLow3 true (op &&& 0x07)).map (fun r => (.nonBranch (.pushReg r), rest))
    else if (op &&& 0xf8) == 0x58 then
      (Gpr.ofExtLow3 true (op &&& 0x07)).map (fun r => (.nonBranch (.popReg r), rest))
    else none
  | 0x48 :: rest => (ztDecodeRexW false false rest).map (fun (i, r) => (.nonBranch i, r))
  | 0x49 :: rest => (ztDecodeRexW false true rest).map (fun (i, r) => (.nonBranch i, r))
  | 0x4c :: rest => (ztDecodeRexW true false rest).map (fun (i, r) => (.nonBranch i, r))
  | 0x4d :: rest => (ztDecodeRexW true true rest).map (fun (i, r) => (.nonBranch i, r))
  | b0 :: rest =>
    if (b0 &&& 0xf8) == 0x50 then
      (Gpr.ofExtLow3 false (b0 &&& 0x07)).map (fun r => (.nonBranch (.pushReg r), rest))
    else if (b0 &&& 0xf8) == 0x58 then
      (Gpr.ofExtLow3 false (b0 &&& 0x07)).map (fun r => (.nonBranch (.popReg r), rest))
    else none
  | [] => none

/-- Context-free single-instruction byte decoder (decodes all 20 non-branch `CoreInsn` forms;
    returns `none` on RIP-relative `jcc`/`jmp` which require program-level resolution via `ztDecodeCoreProg`). -/
def ztDecodeCoreInsn (bs : List UInt8) : Option (CoreInsn × List UInt8) :=
  match ztDecodeRawCoreInsn bs with
  | some (.nonBranch ins, rest) => some (ins, rest)
  | _ => none

private theorem ztDecodeRawCoreInsn_rexW (r b : Bool) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztRexW r b :: rest) =
      (ztDecodeRexW r b rest).map (fun (i, tl) => (.nonBranch i, tl)) := by
  cases r <;> cases b <;> rfl

/-- Fuel-bounded raw program decoder tracking exact byte offsets `(startOff, nextOff, rawInsn)`. -/
def ztDecodeRawCoreProgAux : Nat → Nat → List UInt8 → Option (List (Nat × Nat × ZtRawCoreInsn))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, off, bs =>
    match ztDecodeRawCoreInsn bs with
    | some (raw, rest) =>
      let len := bs.length - rest.length
      let nextOff := off + len
      match ztDecodeRawCoreProgAux fuel nextOff rest with
      | some entries => some ((off, nextOff, raw) :: entries)
      | none => none
    | none => none

/-- Look up an exact instruction boundary (or `endOff` for exit `entries.length`) for a resolved
    branch target byte offset `targetOff : Int`. Fails closed (`none`) on negative, out-of-range,
    or mid-instruction byte offsets (`[R2-P0-3]`). -/
def ztFindPcAtOffsetAux (endOff : Nat) (targetOff : Int) :
    Nat → List (Nat × Nat × ZtRawCoreInsn) → Option Nat
  | idx, [] => if targetOff == (endOff : Int) then some idx else none
  | idx, (startOff, _, _) :: rest =>
    if targetOff == (startOff : Int) then some idx
    else ztFindPcAtOffsetAux endOff targetOff (idx + 1) rest

/-- Resolve all RIP-relative `Jcc`/`JMP` `rel32` displacements against the decoded instruction-boundary table. -/
def ztResolveRawCoreEntries (allEntries : List (Nat × Nat × ZtRawCoreInsn)) (endOff : Nat) :
    List (Nat × Nat × ZtRawCoreInsn) → Option (List CoreInsn)
  | [] => some []
  | (_, _, .nonBranch ins) :: rest =>
    (ztResolveRawCoreEntries allEntries endOff rest).map (ins :: ·)
  | (_, nextOff, .jccRel32 cc rel32) :: rest =>
    match ztFindPcAtOffsetAux endOff ((nextOff : Int) + rel32.toInt) 0 allEntries with
    | some tgtPc =>
      (ztResolveRawCoreEntries allEntries endOff rest).map (.jcc cc tgtPc :: ·)
    | none => none
  | (_, nextOff, .jmpRel32 rel32) :: rest =>
    match ztFindPcAtOffsetAux endOff ((nextOff : Int) + rel32.toInt) 0 allEntries with
    | some tgtPc =>
      (ztResolveRawCoreEntries allEntries endOff rest).map (.jmp tgtPc :: ·)
    | none => none

/-- Full program byte decoder (`List UInt8 → Option (List CoreInsn)`) resolving TRUE x86-64
    RIP-relative signed `rel32` branch displacements against exact instruction boundaries and
    failing closed on any mid-instruction or out-of-bounds target (`[R2-P0-3]`). -/
def ztDecodeCoreProg (bs : List UInt8) : Option (List CoreInsn) :=
  match ztDecodeRawCoreProgAux bs.length 0 bs with
  | some entries => ztResolveRawCoreEntries entries bs.length entries
  | none => none

-- Factored byte-level roundtrip helpers (strict 8 MiB `nanoda_bin`-safe)
private theorem zt_nat_and_ff_toUInt8_toNat (n : Nat) :
    (n &&& 0xff).toUInt8.toNat = n % 256 := by
  have h1 : n &&& 0xff = n % 256 := by
    change n &&& (2 ^ 8 - 1) = n % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod n 8
  rw [h1]
  have hlt : n % 256 < 256 := Nat.mod_lt n (by decide)
  change (n % 256) % 256 = n % 256
  exact Nat.mod_eq_of_lt hlt

private theorem ztLe4ToNat_encode_nat (tgt : Nat) (h : tgt < 2 ^ 32) :
    ztLe4ToNat
      (tgt &&& 0xff).toUInt8
      ((tgt >>> 8) &&& 0xff).toUInt8
      ((tgt >>> 16) &&& 0xff).toUInt8
      ((tgt >>> 24) &&& 0xff).toUInt8 = tgt := by
  unfold ztLe4ToNat
  rw [zt_nat_and_ff_toUInt8_toNat, zt_nat_and_ff_toUInt8_toNat,
      zt_nat_and_ff_toUInt8_toNat, zt_nat_and_ff_toUInt8_toNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem zt_bv64_shift_byte_toNat (imm : BitVec 64) (k : Nat) :
    (imm >>> k).toNat.toUInt8.toNat = (imm.toNat / 2 ^ k) % 256 := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem ztLe4ToNat_encode_bv64_sext32 (imm : BitVec 64)
    (h : ztIsCanonicalSext32 imm) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (ztLe4ToNat
      (imm >>> 0).toNat.toUInt8 (imm >>> 8).toNat.toUInt8
      (imm >>> 16).toNat.toUInt8 (imm >>> 24).toNat.toUInt8)) = imm := by
  have hlow : BitVec.ofNat 32 (ztLe4ToNat
      (imm >>> 0).toNat.toUInt8 (imm >>> 8).toNat.toUInt8
      (imm >>> 16).toNat.toUInt8 (imm >>> 24).toNat.toUInt8) = imm.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    unfold ztLe4ToNat
    rw [zt_bv64_shift_byte_toNat, zt_bv64_shift_byte_toNat,
        zt_bv64_shift_byte_toNat, zt_bv64_shift_byte_toNat]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    have hlt : imm.toNat < 2 ^ 64 := imm.isLt
    omega
  rw [hlow, ← h]

private theorem ztLe4ToNat_encode_bv32 (v : BitVec 32) :
    BitVec.ofNat 32 (ztLe4ToNat
      (v.toNat &&& 0xff).toUInt8
      ((v.toNat >>> 8) &&& 0xff).toUInt8
      ((v.toNat >>> 16) &&& 0xff).toUInt8
      ((v.toNat >>> 24) &&& 0xff).toUInt8) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ztLe4ToNat_encode_nat v.toNat v.isLt]
  exact Nat.mod_eq_of_lt v.isLt

private theorem ztLe8ToBv64_encode (imm : BitVec 64) :
    ztLe8ToBv64
      (imm >>> 0).toNat.toUInt8 (imm >>> 8).toNat.toUInt8
      (imm >>> 16).toNat.toUInt8 (imm >>> 24).toNat.toUInt8
      (imm >>> 32).toNat.toUInt8 (imm >>> 40).toNat.toUInt8
      (imm >>> 48).toNat.toUInt8 (imm >>> 56).toNat.toUInt8 = imm := by
  apply BitVec.eq_of_toNat_eq
  unfold ztLe8ToBv64 ztLe4ToNat
  rw [zt_bv64_shift_byte_toNat, zt_bv64_shift_byte_toNat,
      zt_bv64_shift_byte_toNat, zt_bv64_shift_byte_toNat,
      zt_bv64_shift_byte_toNat, zt_bv64_shift_byte_toNat,
      zt_bv64_shift_byte_toNat, zt_bv64_shift_byte_toNat]
  simp only [BitVec.toNat_ofNat]
  have hlt : imm.toNat < 2 ^ 64 := imm.isLt
  omega

private theorem ztRexW_fields (r b : Bool) :
    ((ztRexW r b &&& 0xfa) == 0x48) = true ∧
    ((ztRexW r b &&& 0x04) != 0) = r ∧
    ((ztRexW r b &&& 0x01) != 0) = b ∧
    ((ztRexW r b &&& 0xf8) == 0x50) = false ∧
    ((ztRexW r b &&& 0xf8) == 0x58) = false ∧
    (ztRexW r b == 0xc3) = false ∧
    (ztRexW r b == 0xe9) = false ∧
    (ztRexW r b == 0x0f) = false ∧
    (ztRexW r b == 0x41) = false := by
  cases r <;> cases b <;> decide

private theorem zt_gpr_low3_lt8 (g : Gpr) : g.low3.toNat < 8 := by
  cases g <;> decide

private theorem zt_u8_eq_ofNat_toNat (x : UInt8) : UInt8.ofNat x.toNat = x := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change x.toNat % 256 = x.toNat
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem zt_u8_modrm_fields_fin :
    ∀ (x y : Fin 8),
      let a := UInt8.ofNat x.val
      let b := UInt8.ofNat y.val
      (((0xc0 : UInt8) ||| (a <<< 3) ||| b) &&& 0xc0) = 0xc0 ∧
      ((((0xc0 : UInt8) ||| (a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
      (((0xc0 : UInt8) ||| (a <<< 3) ||| b) &&& 0x07) = b := by
  decide

private theorem zt_u8_mod00_fields_fin :
    ∀ (x y : Fin 8),
      let a := UInt8.ofNat x.val
      let b := UInt8.ofNat y.val
      (((a <<< 3) ||| b) &&& 0xc0) = 0x00 ∧
      ((((a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
      (((a <<< 3) ||| b) &&& 0x07) = b := by
  decide

private theorem zt_u8_mod01_rm5_fields_fin :
    ∀ (x : Fin 8),
      let a := UInt8.ofNat x.val
      (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0xc0) = 0x40 ∧
      ((((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) >>> 3) &&& 0x07) = a ∧
      (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0x07) = 0x05 := by
  decide

private theorem zt_u8_modrm_fields (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((0xc0 : UInt8) ||| (a <<< 3) ||| b) &&& 0xc0) = 0xc0 ∧
    ((((0xc0 : UInt8) ||| (a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
    (((0xc0 : UInt8) ||| (a <<< 3) ||| b) &&& 0x07) = b := by
  have h := zt_u8_modrm_fields_fin ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [zt_u8_eq_ofNat_toNat] using h

private theorem zt_u8_mod00_fields (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((a <<< 3) ||| b) &&& 0xc0) = 0x00 ∧
    ((((a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
    (((a <<< 3) ||| b) &&& 0x07) = b := by
  have h := zt_u8_mod00_fields_fin ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [zt_u8_eq_ofNat_toNat] using h

private theorem zt_u8_mod01_rm5_fields (a : UInt8) (ha : a.toNat < 8) :
    (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0xc0) = 0x40 ∧
    ((((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) >>> 3) &&& 0x07) = a ∧
    (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0x07) = 0x05 := by
  have h := zt_u8_mod01_rm5_fields_fin ⟨a.toNat, ha⟩
  simpa only [zt_u8_eq_ofNat_toNat] using h

-- Per-family roundtrip lemmas (factored via `ztDecodeRawCoreInsn_rexW` so `nanoda_bin` stays strictly < 8 MiB!)
private theorem ztDecodeRaw_movRR (dst src : Gpr) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.movRR dst src) ++ rest) = some (.nonBranch (.movRR dst src), rest) := by
  have hrm := zt_u8_modrm_fields src.low3 dst.low3 (zt_gpr_low3_lt8 src) (zt_gpr_low3_lt8 dst)
  simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
    ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
    Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]

private theorem ztDecodeRaw_aluRR_cases (ins : CoreInsn) (rest : List UInt8)
    (h : (∃ d s, ins = .addRR d s) ∨ (∃ d s, ins = .xorRR d s) ∨ (∃ d s, ins = .orRR d s) ∨
         (∃ d s, ins = .andRR d s) ∨ (∃ d s, ins = .cmpRR d s) ∨ (∃ r, ins = .testSelf r)) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn ins ++ rest) = some (.nonBranch ins, rest) := by
  rcases h with ⟨d, s, rfl⟩ | ⟨d, s, rfl⟩ | ⟨d, s, rfl⟩ | ⟨d, s, rfl⟩ | ⟨d, s, rfl⟩ | ⟨r, rfl⟩
  · have hrm := zt_u8_modrm_fields s.low3 d.low3 (zt_gpr_low3_lt8 s) (zt_gpr_low3_lt8 d)
    simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]
  · have hrm := zt_u8_modrm_fields s.low3 d.low3 (zt_gpr_low3_lt8 s) (zt_gpr_low3_lt8 d)
    simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]
  · have hrm := zt_u8_modrm_fields s.low3 d.low3 (zt_gpr_low3_lt8 s) (zt_gpr_low3_lt8 d)
    simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]
  · have hrm := zt_u8_modrm_fields s.low3 d.low3 (zt_gpr_low3_lt8 s) (zt_gpr_low3_lt8 d)
    simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]
  · have hrm := zt_u8_modrm_fields s.low3 d.low3 (zt_gpr_low3_lt8 s) (zt_gpr_low3_lt8 d)
    simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]
  · have hrm := zt_u8_modrm_fields r.low3 r.low3 (zt_gpr_low3_lt8 r) (zt_gpr_low3_lt8 r)
    simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]

private theorem ztDecode_movImm_bytes (dst : Gpr) (i0 i1 i2 i3 i4 i5 i6 i7 : UInt8) (rest : List UInt8) :
    ztDecodeRexW false dst.isExt (((0xb8 : UInt8) ||| dst.low3) :: i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: rest) =
    some (.movImm dst (ztLe8ToBv64 i0 i1 i2 i3 i4 i5 i6 i7), rest) := by
  cases dst <;> rfl

private theorem ztDecodeRaw_movImm (dst : Gpr) (imm : BitVec 64) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.movImm dst imm) ++ rest) = some (.nonBranch (.movImm dst imm), rest) := by
  simp only [ztEncodeCoreInsn, List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW,
    ztDecode_movImm_bytes, ztLe8ToBv64_encode, Option.map_some]

private theorem ztDecodeRaw_imm32_add_cmp (dst : Gpr) (imm : BitVec 64) (rest : List UInt8)
    (himm : ztIsCanonicalSext32 imm) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.addImm dst imm) ++ rest) = some (.nonBranch (.addImm dst imm), rest) ∧
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.cmpImm dst imm) ++ rest) = some (.nonBranch (.cmpImm dst imm), rest) := by
  have hrm0 := zt_u8_modrm_fields 0 dst.low3 (by decide) (zt_gpr_low3_lt8 dst)
  have hrm7 := zt_u8_modrm_fields 7 dst.low3 (by decide) (zt_gpr_low3_lt8 dst)
  have hle := ztLe4ToNat_encode_bv64_sext32 imm himm
  by_cases hz : imm = 0#64
  · subst hz
    constructor
    · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
        ztDecodeRawCoreInsn_rexW, ztDecodeRexW, beq_self_eq_true, ↓reduceIte,
        show (0 : UInt8) &&& 7 = 0 from rfl, hrm0.1, hrm0.2.1, hrm0.2.2,
        Gpr.ofExtLow3_eq, Bool.not_false, Bool.true_and, Option.map_some]
    · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
        ztDecodeRawCoreInsn_rexW, ztDecodeRexW, beq_self_eq_true, ↓reduceIte,
        show (7 : UInt8) &&& 7 = 7 from rfl, hrm7.1, hrm7.2.1, hrm7.2.2,
        Gpr.ofExtLow3_eq, Bool.not_false, Bool.true_and, Option.map_some]
      rfl
  · have hbf : (imm == 0#64) = false := beq_false_of_ne hz
    have hbn : (imm != 0#64) = true := bne_iff_ne.mpr hz
    constructor
    · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
        hbf, Bool.false_eq_true, ↓reduceIte,
        ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        show (0 : UInt8) &&& 7 = 0 from rfl, hrm0.1, hrm0.2.1, hrm0.2.2,
        hle, hbn, Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.not_false, Bool.true_and, Option.map_some]
    · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
        hbf, Bool.false_eq_true, ↓reduceIte,
        ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        show (7 : UInt8) &&& 7 = 7 from rfl, hrm7.1, hrm7.2.1, hrm7.2.2,
        hle, hbn, Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.not_false, Bool.true_and, Option.map_some]
      rfl

private theorem ztDecodeRaw_shifts (dst : Gpr) (k : UInt8) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.shlImm dst k) ++ rest) = some (.nonBranch (.shlImm dst k), rest) ∧
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.shrImm dst k) ++ rest) = some (.nonBranch (.shrImm dst k), rest) ∧
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.shlOneCompact dst) ++ rest) = some (.nonBranch (.shlOneCompact dst), rest) ∧
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.rolImm dst k) ++ rest) = some (.nonBranch (.rolImm dst k), rest) := by
  have hrm0 := zt_u8_modrm_fields 0 dst.low3 (by decide) (zt_gpr_low3_lt8 dst)
  have hrm4 := zt_u8_modrm_fields 4 dst.low3 (by decide) (zt_gpr_low3_lt8 dst)
  have hrm5 := zt_u8_modrm_fields 5 dst.low3 (by decide) (zt_gpr_low3_lt8 dst)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
      show (4 : UInt8) &&& 7 = 4 from rfl, hrm4.1, hrm4.2.1, hrm4.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, Option.map_some]
  · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
      show (5 : UInt8) &&& 7 = 5 from rfl, hrm5.1, hrm5.2.1, hrm5.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, Option.map_some]
    rfl
  · simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
      show (4 : UInt8) &&& 7 = 4 from rfl, hrm4.1, hrm4.2.1, hrm4.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, Option.map_some]
  · by_cases hk : k = 1
    · subst hk
      simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
        ztDecodeRawCoreInsn_rexW, ztDecodeRexW, beq_self_eq_true, ↓reduceIte,
        show (0 : UInt8) &&& 7 = 0 from rfl, hrm0.1, hrm0.2.1, hrm0.2.2,
        Gpr.ofExtLow3_eq, Bool.not_false, Bool.true_and, Option.map_some]
      rfl
    · have hkf : (k == 1) = false := beq_false_of_ne hk
      have hkn : (k != 1) = true := bne_iff_ne.mpr hk
      simp only [ztEncodeCoreInsn, ztModRMExt, List.cons_append, List.nil_append,
        hkf, Bool.false_eq_true, ↓reduceIte,
        ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        show (0 : UInt8) &&& 7 = 0 from rfl, hrm0.1, hrm0.2.1, hrm0.2.2,
        hkn, Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.not_false, Bool.true_and, Option.map_some]
      rfl

private theorem ztDecodeRaw_cmov (cc : CondCode) (dst src : Gpr) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.cmov cc dst src) ++ rest) = some (.nonBranch (.cmov cc dst src), rest) := by
  have hrm := zt_u8_modrm_fields dst.low3 src.low3 (zt_gpr_low3_lt8 dst) (zt_gpr_low3_lt8 src)
  have hcc1 : (((0x40 : UInt8) ||| ztCondCodeNib cc) &&& 0xf0) = 0x40 := by cases cc <;> rfl
  have hcc2 : (((0x40 : UInt8) ||| ztCondCodeNib cc) &&& 0x0f) = ztCondCodeNib cc := by cases cc <;> rfl
  simp only [ztEncodeCoreInsn, ztModRMReg, List.cons_append, List.nil_append,
    ztDecodeRawCoreInsn_rexW, ztDecodeRexW, hcc1, hcc2, ztDecodeCondCodeNib_encode,
    hrm.1, hrm.2.1, hrm.2.2, Gpr.ofExtLow3_eq, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_some]

private theorem ztDecodeRaw_jcc_jmpAt (prog : List CoreInsn) (pc : Nat) (cc : CondCode) (tgt : Nat)
    (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsnAt prog pc (.jcc cc tgt) ++ rest) =
      some (.jccRel32 cc (ztRel32 prog pc tgt), rest) ∧
    ztDecodeRawCoreInsn (ztEncodeCoreInsnAt prog pc (.jmp tgt) ++ rest) =
      some (.jmpRel32 (ztRel32 prog pc tgt), rest) := by
  have hcc1 : (((0x80 : UInt8) ||| ztCondCodeNib cc) &&& 0xf0) = 0x80 := by cases cc <;> rfl
  have hcc2 : (((0x80 : UInt8) ||| ztCondCodeNib cc) &&& 0x0f) = ztCondCodeNib cc := by cases cc <;> rfl
  have hle := ztLe4ToNat_encode_bv32 (ztRel32 prog pc tgt)
  constructor
  · simp only [ztEncodeCoreInsnAt, ztBv32ToLeBytes, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn, hcc1, hcc2, ztDecodeCondCodeNib_encode, hle, beq_self_eq_true, ↓reduceIte]
  · simp only [ztEncodeCoreInsnAt, ztBv32ToLeBytes, List.cons_append, List.nil_append,
      ztDecodeRawCoreInsn, hle]

private theorem ztDecodeRaw_load64 (dst addrReg : Gpr) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.load64 dst addrReg) ++ rest) = some (.nonBranch (.load64 dst addrReg), rest) := by
  have h00_4 := zt_u8_mod00_fields dst.low3 0x04 (zt_gpr_low3_lt8 dst) (by decide)
  have h01_5 := zt_u8_mod01_rm5_fields dst.low3 (zt_gpr_low3_lt8 dst)
  have h00_a := zt_u8_mod00_fields dst.low3 addrReg.low3 (zt_gpr_low3_lt8 dst) (zt_gpr_low3_lt8 addrReg)
  by_cases h4 : addrReg.low3 = 4
  · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h4] at h2
    simp only [ztEncodeCoreInsn, h4, beq_self_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
      h00_4.1, h00_4.2.1, h00_4.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
  · have h4f : (addrReg.low3 == 4) = false := beq_false_of_ne h4
    by_cases h5 : addrReg.low3 = 5
    · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h5] at h2
      simp only [ztEncodeCoreInsn, h5, show ((5 : UInt8) == 4) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        h01_5.1, h01_5.2.1, h01_5.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
      rfl
    · have h5f : (addrReg.low3 == 5) = false := beq_false_of_ne h5
      have h4n : (addrReg.low3 != 4) = true := bne_iff_ne.mpr h4
      have h5n : (addrReg.low3 != 5) = true := bne_iff_ne.mpr h5
      simp only [ztEncodeCoreInsn, h4f, h5f, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        h00_a.1, h00_a.2.1, h00_a.2.2, h4n, h5n, Gpr.ofExtLow3_eq,
        beq_self_eq_true, Bool.and_false, Bool.and_true, Option.map_some]

private theorem ztDecodeRaw_store64 (addrReg valReg : Gpr) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.store64 addrReg valReg) ++ rest) = some (.nonBranch (.store64 addrReg valReg), rest) := by
  have h00_4 := zt_u8_mod00_fields valReg.low3 0x04 (zt_gpr_low3_lt8 valReg) (by decide)
  have h01_5 := zt_u8_mod01_rm5_fields valReg.low3 (zt_gpr_low3_lt8 valReg)
  have h00_a := zt_u8_mod00_fields valReg.low3 addrReg.low3 (zt_gpr_low3_lt8 valReg) (zt_gpr_low3_lt8 addrReg)
  by_cases h4 : addrReg.low3 = 4
  · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h4] at h2
    simp only [ztEncodeCoreInsn, h4, beq_self_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
      h00_4.1, h00_4.2.1, h00_4.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
    rfl
  · have h4f : (addrReg.low3 == 4) = false := beq_false_of_ne h4
    by_cases h5 : addrReg.low3 = 5
    · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h5] at h2
      simp only [ztEncodeCoreInsn, h5, show ((5 : UInt8) == 4) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        h01_5.1, h01_5.2.1, h01_5.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
      rfl
    · have h5f : (addrReg.low3 == 5) = false := beq_false_of_ne h5
      have h4n : (addrReg.low3 != 4) = true := bne_iff_ne.mpr h4
      have h5n : (addrReg.low3 != 5) = true := bne_iff_ne.mpr h5
      simp only [ztEncodeCoreInsn, h4f, h5f, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, ztDecodeRawCoreInsn_rexW, ztDecodeRexW,
        h00_a.1, h00_a.2.1, h00_a.2.2, h4n, h5n, Gpr.ofExtLow3_eq,
        beq_self_eq_true, Bool.and_false, Bool.and_true, Option.map_some]
      rfl

private theorem ztDecodeRaw_push_pop (r : Gpr) (rest : List UInt8) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.pushReg r) ++ rest) = some (.nonBranch (.pushReg r), rest) ∧
    ztDecodeRawCoreInsn (ztEncodeCoreInsn (.popReg r) ++ rest) = some (.nonBranch (.popReg r), rest) := by
  cases r <;> exact ⟨rfl, rfl⟩

private def ztRawOfInsnAt (prog : List CoreInsn) (pc : Nat) : CoreInsn → ZtRawCoreInsn
  | .jcc cc tgt => .jccRel32 cc (ztRel32 prog pc tgt)
  | .jmp tgt    => .jmpRel32 (ztRel32 prog pc tgt)
  | ins         => .nonBranch ins

private def ztInsnImmOk : CoreInsn → Prop
  | .addImm _ imm => ztIsCanonicalSext32 imm
  | .cmpImm _ imm => ztIsCanonicalSext32 imm
  | _             => True

private theorem ztDecodeRawCoreInsn_encodeAt (prog : List CoreInsn) (pc : Nat)
    (insn : CoreInsn) (rest : List UInt8)
    (himm : ztInsnImmOk insn) :
    ztDecodeRawCoreInsn (ztEncodeCoreInsnAt prog pc insn ++ rest) =
      some (ztRawOfInsnAt prog pc insn, rest) := by
  cases insn with
  | movRR dst src => exact ztDecodeRaw_movRR dst src rest
  | movImm dst imm => exact ztDecodeRaw_movImm dst imm rest
  | addRR dst src => exact ztDecodeRaw_aluRR_cases _ rest (Or.inl ⟨dst, src, rfl⟩)
  | addImm dst imm => exact (ztDecodeRaw_imm32_add_cmp dst imm rest himm).1
  | xorRR dst src => exact ztDecodeRaw_aluRR_cases _ rest (Or.inr (Or.inl ⟨dst, src, rfl⟩))
  | orRR dst src => exact ztDecodeRaw_aluRR_cases _ rest (Or.inr (Or.inr (Or.inl ⟨dst, src, rfl⟩)))
  | andRR dst src => exact ztDecodeRaw_aluRR_cases _ rest (Or.inr (Or.inr (Or.inr (Or.inl ⟨dst, src, rfl⟩))))
  | shlImm dst k => exact (ztDecodeRaw_shifts dst k rest).1
  | shrImm dst k => exact (ztDecodeRaw_shifts dst k rest).2.1
  | shlOneCompact dst => exact (ztDecodeRaw_shifts dst 0 rest).2.2.1
  | rolImm dst k => exact (ztDecodeRaw_shifts dst k rest).2.2.2
  | cmpRR lhs rhs => exact ztDecodeRaw_aluRR_cases _ rest (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lhs, rhs, rfl⟩)))))
  | cmpImm lhs imm => exact (ztDecodeRaw_imm32_add_cmp lhs imm rest himm).2
  | testSelf reg => exact ztDecodeRaw_aluRR_cases _ rest (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨reg, rfl⟩)))))
  | cmov cc dst src => exact ztDecodeRaw_cmov cc dst src rest
  | jcc cc tgt => exact (ztDecodeRaw_jcc_jmpAt prog pc cc tgt rest).1
  | jmp tgt => exact (ztDecodeRaw_jcc_jmpAt prog pc .eq tgt rest).2
  | load64 dst addrReg => exact ztDecodeRaw_load64 dst addrReg rest
  | store64 addrReg valReg => exact ztDecodeRaw_store64 addrReg valReg rest
  | pushReg r => exact (ztDecodeRaw_push_pop r rest).1
  | popReg r => exact (ztDecodeRaw_push_pop r rest).2
  | ret => rfl

/-- **Universal Single-Instruction Byte Roundtrip (`ztDecodeCoreInsn_encode_roundtrip`, `[P1-27b]`, `[R2-P0-2]`):**
    For EVERY non-branch `insn : CoreInsn` satisfying `ztInsnValidEnc insn` (including canonical
    sign-extended `imm32` for `addImm`/`cmpImm`) and ANY trailing bytes `rest`,
    `ztDecodeCoreInsn (ztEncodeCoreInsn insn ++ rest) = some (insn, rest)`. -/
theorem ztDecodeCoreInsn_encode_roundtrip (insn : CoreInsn) (rest : List UInt8)
    (hvalid : ztInsnValidEnc insn) :
    ztDecodeCoreInsn (ztEncodeCoreInsn insn ++ rest) = some (insn, rest) := by
  have himm : ztInsnImmOk insn := by
    cases insn <;> first | exact hvalid | trivial
  have h := ztDecodeRawCoreInsn_encodeAt [] 0 insn rest himm
  cases insn with
  | jcc _ _ => exact False.elim hvalid
  | jmp _ => exact False.elim hvalid
  | _ =>
    simp only [ztEncodeCoreInsnAt, ztRawOfInsnAt] at h
    simp only [ztDecodeCoreInsn, h]

private theorem ztInsnByteLen_pos (ins : CoreInsn) : 0 < insnByteLen ins := by
  cases ins <;> simp only [insnByteLen] <;> (try split) <;> (try split) <;> decide

private theorem ztEncodeCoreInsn_length_pos (ins : CoreInsn) :
    0 < (ztEncodeCoreInsn ins).length := by
  rw [ztEncodeCoreInsn_len]; exact ztInsnByteLen_pos ins

private theorem ztEncodeCoreProgAux_length_ge (prog : List CoreInsn) :
    ∀ (pc : Nat) (suffix : List CoreInsn),
      suffix.length ≤ (ztEncodeCoreProgAux prog pc suffix).length
  | _, [] => Nat.le_refl 0
  | pc, ins :: rest => by
    simp only [ztEncodeCoreProgAux, List.length_append, List.length_cons, ztEncodeCoreInsnAt_len]
    have hpos := ztInsnByteLen_pos ins
    have ih := ztEncodeCoreProgAux_length_ge prog (pc + 1) rest
    omega

private def ztExpectedRawEntries (prog : List CoreInsn) :
    Nat → Nat → List CoreInsn → List (Nat × Nat × ZtRawCoreInsn)
  | _, _, [] => []
  | pc, off, ins :: rest =>
    let nextOff := off + insnByteLen ins
    (off, nextOff, ztRawOfInsnAt prog pc ins) :: ztExpectedRawEntries prog (pc + 1) nextOff rest

private theorem ztDecodeRawCoreProgAux_encode (prog : List CoreInsn) :
    ∀ (pc off fuel : Nat) (suffix : List CoreInsn),
      suffix.length ≤ fuel →
      (∀ ins ∈ suffix, ztInsnImmOk ins) →
      ztDecodeRawCoreProgAux fuel off (ztEncodeCoreProgAux prog pc suffix) =
        some (ztExpectedRawEntries prog pc off suffix)
  | _, _, fuel, [], _, _ => by cases fuel <;> rfl
  | _, _, 0, _ :: _, hle, _ => by simp at hle
  | pc, off, fuel + 1, ins :: rest, hle, himms => by
    have hpos := ztInsnByteLen_pos ins
    have hlenIns := ztEncodeCoreInsnAt_len prog pc ins
    have hne : ztEncodeCoreInsnAt prog pc ins ++ ztEncodeCoreProgAux prog (pc + 1) rest ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_append, List.length_nil] at hlen
      omega
    have hdec := ztDecodeRawCoreInsn_encodeAt prog pc ins (ztEncodeCoreProgAux prog (pc + 1) rest)
      (himms ins (List.mem_cons_self ..))
    have hsub : (ztEncodeCoreInsnAt prog pc ins ++ ztEncodeCoreProgAux prog (pc + 1) rest).length -
        (ztEncodeCoreProgAux prog (pc + 1) rest).length = insnByteLen ins := by
      rw [List.length_append, hlenIns]; omega
    have hrestImms : ∀ x ∈ rest, ztInsnImmOk x := fun x hx => himms x (List.mem_cons_of_mem ins hx)
    have ih := ztDecodeRawCoreProgAux_encode prog (pc + 1) (off + insnByteLen ins) fuel rest
      (by simp at hle; omega) hrestImms
    cases hbytes : ztEncodeCoreInsnAt prog pc ins ++ ztEncodeCoreProgAux prog (pc + 1) rest with
    | nil => exact absurd hbytes hne
    | cons b bs =>
      have hdec' : ztDecodeRawCoreInsn (b :: bs) =
          some (ztRawOfInsnAt prog pc ins, ztEncodeCoreProgAux prog (pc + 1) rest) := by
        rw [← hbytes]; exact hdec
      have hsub' : (b :: bs).length - (ztEncodeCoreProgAux prog (pc + 1) rest).length =
          insnByteLen ins := by
        rw [← hbytes]; exact hsub
      change ztDecodeRawCoreProgAux (fuel + 1) off
          (ztEncodeCoreInsnAt prog pc ins ++ ztEncodeCoreProgAux prog (pc + 1) rest) =
        some ((off, off + insnByteLen ins, ztRawOfInsnAt prog pc ins) ::
          ztExpectedRawEntries prog (pc + 1) (off + insnByteLen ins) rest)
      rw [hbytes]
      simp only [ztDecodeRawCoreProgAux, hdec', hsub', ih]

private theorem ztProgramByteLen_foldl_shift (ps : List CoreInsn) (acc : Nat) :
    ps.foldl (fun a i => a + insnByteLen i) acc = acc + programByteLen ps := by
  induction ps generalizing acc with
  | nil => simp [programByteLen]
  | cons x xs ih =>
    simp only [programByteLen, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (acc + insnByteLen x), ih (insnByteLen x)]
    omega

private theorem ztProgramByteLen_cons (ins : CoreInsn) (rest : List CoreInsn) :
    programByteLen (ins :: rest) = insnByteLen ins + programByteLen rest := by
  simp only [programByteLen, List.foldl_cons, Nat.zero_add]
  exact ztProgramByteLen_foldl_shift rest (insnByteLen ins)

private theorem ztProgramByteLen_append (p q : List CoreInsn) :
    programByteLen (p ++ q) = programByteLen p + programByteLen q := by
  induction p with
  | nil => simp [programByteLen]
  | cons x xs ih => simp [List.cons_append, ztProgramByteLen_cons, ih, Nat.add_assoc]

private theorem ztByteOffset_le_programByteLen (prog : List CoreInsn) (k : Nat) :
    ztByteOffset prog k ≤ programByteLen prog := by
  have h := congrArg programByteLen (List.take_append_drop k prog)
  rw [ztProgramByteLen_append] at h
  unfold ztByteOffset
  omega

private theorem ztByteOffset_strict_mono (prog : List CoreInsn) {i j : Nat}
    (hij : i < j) (hj : j ≤ prog.length) :
    ztByteOffset prog i < ztByteOffset prog j := by
  induction prog generalizing i j with
  | nil => simp at hj; omega
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [ztByteOffset, List.take_zero, List.take_succ_cons, ztProgramByteLen_cons]
        have hnil : programByteLen [] = 0 := rfl
        have hpos := ztInsnByteLen_pos x
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [ztByteOffset, List.take_succ_cons, ztProgramByteLen_cons]
        have hlt := ih (i := i') (j := j') (by omega) (by simp at hj; omega)
        unfold ztByteOffset at hlt
        omega

private theorem ztByteOffset_end (prog : List CoreInsn) :
    ztByteOffset prog prog.length = programByteLen prog := by
  simp [ztByteOffset]

private theorem ztByteOffset_succ (prog : List CoreInsn) (pc : Nat) (ins : CoreInsn)
    (hget : prog[pc]? = some ins) :
    ztByteOffset prog (pc + 1) = ztByteOffset prog pc + insnByteLen ins := by
  induction prog generalizing pc with
  | nil => simp at hget
  | cons x xs ih =>
    cases pc with
    | zero =>
      simp at hget; subst hget
      simp [ztByteOffset, ztProgramByteLen_cons, programByteLen]
    | succ pc' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [ztByteOffset, List.take_succ_cons, ztProgramByteLen_cons]
      have h := ih pc' hget
      unfold ztByteOffset at h
      omega

private theorem zt_bv32_toInt_ofInt_in_range (d : Int)
    (hlo : -(2 ^ 31 : Int) ≤ d) (hhi : d < (2 ^ 31 : Int)) :
    (BitVec.ofInt 32 d).toInt = d := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem ztRel32_resolve_exact (prog : List CoreInsn) (pc tgt : Nat)
    (hlen : programByteLen prog < 2 ^ 31) :
    (ztByteOffset prog (pc + 1) : Int) + (ztRel32 prog pc tgt).toInt =
      (ztByteOffset prog tgt : Int) := by
  have h1 := ztByteOffset_le_programByteLen prog tgt
  have h2 := ztByteOffset_le_programByteLen prog (pc + 1)
  unfold ztRel32
  rw [zt_bv32_toInt_ofInt_in_range _ (by omega) (by omega)]
  omega

private theorem ztFindPcAtOffsetAux_expected (prog : List CoreInsn) :
    ∀ (pc tgt : Nat) (suffix : List CoreInsn),
      prog.drop pc = suffix →
      pc ≤ tgt → tgt ≤ prog.length →
      ztFindPcAtOffsetAux (programByteLen prog) (ztByteOffset prog tgt : Int) pc
        (ztExpectedRawEntries prog pc (ztByteOffset prog pc) suffix) = some tgt
  | pc, tgt, [], hdrop, hle, hbound => by
    have hpc : prog.length ≤ pc := by
      have := congrArg List.length hdrop
      simp at this; omega
    have hEq : tgt = pc := by omega
    subst hEq
    have hpcEq : tgt = prog.length := by omega
    subst hpcEq
    simp [ztExpectedRawEntries, ztFindPcAtOffsetAux, ztByteOffset_end]
  | pc, tgt, ins :: rest, hdrop, hle, hbound => by
    have hlt : pc < prog.length := by
      have := congrArg List.length hdrop
      simp at this; omega
    have hget : prog[pc]? = some ins := by
      have h0 : (prog.drop pc)[0]? = some ins := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      exact h0
    have hdrop' : prog.drop (pc + 1) = rest := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    have hsucc := ztByteOffset_succ prog pc ins hget
    simp only [ztExpectedRawEntries, ztFindPcAtOffsetAux]
    by_cases hEq : tgt = pc
    · subst hEq; simp
    · have hlt2 : pc < tgt := by omega
      have hmono := ztByteOffset_strict_mono prog hlt2 hbound
      have hne : ((ztByteOffset prog tgt : Int) == (ztByteOffset prog pc : Int)) = false := by
        apply beq_false_of_ne; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ← hsucc]
      exact ztFindPcAtOffsetAux_expected prog (pc + 1) tgt rest hdrop' (by omega) hbound

private theorem ztResolveRawCoreEntries_expected (prog : List CoreInsn)
    (hlen : programByteLen prog < 2 ^ 31)
    (hjcc : ∀ (i : Nat) (cc : CondCode) (tgt : Nat), prog[i]? = some (.jcc cc tgt) → tgt ≤ prog.length)
    (hjmp : ∀ (i : Nat) (tgt : Nat), prog[i]? = some (.jmp tgt) → tgt ≤ prog.length) :
    ∀ (pc : Nat) (suffix : List CoreInsn),
      prog.drop pc = suffix →
      ztResolveRawCoreEntries (ztExpectedRawEntries prog 0 0 prog) (programByteLen prog)
        (ztExpectedRawEntries prog pc (ztByteOffset prog pc) suffix) = some suffix
  | _, [], _ => rfl
  | pc, ins :: rest, hdrop => by
    have hget : prog[pc]? = some ins := by
      have h0 : (prog.drop pc)[0]? = some ins := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      exact h0
    have hdrop' : prog.drop (pc + 1) = rest := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    have hsucc := ztByteOffset_succ prog pc ins hget
    have ih := ztResolveRawCoreEntries_expected prog hlen hjcc hjmp (pc + 1) rest hdrop'
    rw [hsucc] at ih
    cases ins with
    | jcc cc tgt =>
      have htgt : tgt ≤ prog.length := hjcc pc cc tgt hget
      have hres := ztRel32_resolve_exact prog pc tgt hlen
      have hfind := ztFindPcAtOffsetAux_expected prog 0 tgt prog rfl (Nat.zero_le _) htgt
      simp only [show ztByteOffset prog 0 = 0 from rfl] at hfind
      simp only [ztExpectedRawEntries, ztRawOfInsnAt, ztResolveRawCoreEntries, ← hsucc, hres, hfind]
      rw [hsucc, ih]; rfl
    | jmp tgt =>
      have htgt : tgt ≤ prog.length := hjmp pc tgt hget
      have hres := ztRel32_resolve_exact prog pc tgt hlen
      have hfind := ztFindPcAtOffsetAux_expected prog 0 tgt prog rfl (Nat.zero_le _) htgt
      simp only [show ztByteOffset prog 0 = 0 from rfl] at hfind
      simp only [ztExpectedRawEntries, ztRawOfInsnAt, ztResolveRawCoreEntries, ← hsucc, hres, hfind]
      rw [hsucc, ih]; rfl
    | _ =>
      simp only [ztExpectedRawEntries, ztRawOfInsnAt, ztResolveRawCoreEntries, ih, Option.map_some]

/-- **Universal Full-Program Byte Roundtrip (`ztDecodeCoreProg_encode_roundtrip`, `[P1-27b]`, `[R2-P0-2]`, `[R2-P0-3]`):**
    For EVERY `prog : List CoreInsn` satisfying `ztProgValidEnc prog` (sign-extended `imm32`,
    in-bounds branch targets, total byte length `< 2^31`), `ztEncodeCoreProg prog` emits
    TRUE RIP-relative signed `rel32` branch displacements and roundtrips identically through
    `ztDecodeCoreProg (ztEncodeCoreProg prog) = some prog`. -/
theorem ztDecodeCoreProg_encode_roundtrip (prog : List CoreInsn)
    (hvalid : ztProgValidEnc prog) :
    ztDecodeCoreProg (ztEncodeCoreProg prog) = some prog := by
  obtain ⟨hlen, himms, hjcc, hjmp⟩ := hvalid
  unfold ztDecodeCoreProg ztEncodeCoreProg
  have hraw := ztDecodeRawCoreProgAux_encode prog 0 0 (ztEncodeCoreProgAux prog 0 prog).length prog
    (ztEncodeCoreProgAux_length_ge prog 0 prog) himms
  have hlenEq : (ztEncodeCoreProgAux prog 0 prog).length = programByteLen prog :=
    ztEncodeCoreProg_length_eq_programByteLen prog
  rw [hraw, hlenEq]
  exact ztResolveRawCoreEntries_expected prog hlen hjcc hjmp 0 prog rfl

/-- **Sign-Extended `imm32` KAT & Negative Control (`ztEncodeCoreInsn_imm32_sext_kat`, `[R2-P0-2]`):**
    Verifies x86-64 `REX.W 0x81` sign-extension on negative/high-bit 32-bit immediates
    (`-1#64` and `0xFFFFFFFF80000000#64`) AND proves that non-canonical zero-extended
    `0x0000000080000000#64` fails `ztInsnValidEnc`! -/
theorem ztEncodeCoreInsn_imm32_sext_kat :
    ztEncodeCoreInsn (.addImm .rax (-1#64)) = [0x48, 0x81, 0xc0, 0xff, 0xff, 0xff, 0xff] ∧
    ztDecodeCoreInsn [0x48, 0x81, 0xc0, 0xff, 0xff, 0xff, 0xff] = some (.addImm .rax (-1#64), []) ∧
    ztEncodeCoreInsn (.cmpImm .rdi (BitVec.signExtend 64 0x80000000#32)) =
      [0x48, 0x81, 0xff, 0x00, 0x00, 0x00, 0x80] ∧
    ztDecodeCoreInsn [0x48, 0x81, 0xff, 0x00, 0x00, 0x00, 0x80] =
      some (.cmpImm .rdi (BitVec.signExtend 64 0x80000000#32), []) ∧
    ¬ ztInsnValidEnc (.addImm .rax 0x0000000080000000#64) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold ztInsnValidEnc ztIsCanonicalSext32
  decide

/-- **Fail-Closed Mid-Instruction Branch Negative Control (`neg_zt_mid_insn_branch_target_rejected`, `[R2-P0-3]`):**
    A `jcc` with `rel32 = +3` landing mid-instruction inside a 7-byte `addImm` (byte offset `9 + 3 = 12`,
    which is NOT an instruction boundary `{0, 3, 9, 16, 17}`) is strictly rejected (`none`) by `ztDecodeCoreProg`! -/
theorem neg_zt_mid_insn_branch_target_rejected :
    ztDecodeCoreProg
      [0x48, 0x39, 0xf8,
       0x0f, 0x8c, 0x03, 0x00, 0x00, 0x00,
       0x48, 0x81, 0xc0, 0xff, 0xff, 0xff, 0xff,
       0xc3] = none :=
  rfl

/-- Fail-closed negative control for `ztDecodeCoreInsn` / `ztDecodeCoreProg`:
    trap byte `0xCC`, unknown opcode `0xFF`, and truncated `jcc` (`0x0F 0x84 0x01`) ALL decode
    to `none`. -/
theorem neg_zt_decode_invalid_bytes_none :
    ztDecodeCoreInsn [0xcc] = none ∧
    ztDecodeCoreInsn [0xff] = none ∧
    ztDecodeCoreInsn [0x0f, 0x84, 0x01] = none ∧
    ztDecodeCoreProg [0x48, 0x89, 0xf8, 0xcc] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 4-layer content-addressed identity matching Noble's decoupled BLAKE3 hierarchy:
- `specId`: target/ISA-agnostic frozen mathematical specification identity
- `contractId`: portable contract identity (types, ownership, capabilities, sparse grades)
- `abiId`: target ABI identity (calling convention, stack ceiling, clobbers)
- `artifactHash`: content digest of the concrete candidate native artifact bytes. -/
structure ZtIdentity4 where
  specId       : String
  contractId   : String
  abiId        : String
  artifactHash : String
  deriving DecidableEq, Repr

/-- Optimization preference mode for Stage 2 (`Preference`) of the consumer admission pipeline:
- `strictImprove`: strictly reduce the proven inclusive native-instruction bound (`new < old`)
- `nonRegressing`: admit any eligible implementation whose proven bound does not regress (`new ≤ old`). -/
inductive ZtOptMode where
  | strictImprove
  | nonRegressing
  deriving DecidableEq, Repr

/-- Exhaustive fail-closed denial reasons returned by the consumer's zero-trust admission gate. -/
inductive ZtRejectionReason where
  | identityMismatch
  | artifactHashMismatch
  | stackBudgetExceeded
  | missingOrInvalidProof
  | byteTamper
  | fakeBoundClaim
  | invalidRewriteTrace
  | invalidLayout
  | ctValidationFailed
  | layoutBindingMismatch
  | nonImprovingBound
  deriving DecidableEq, Repr

/-- Consumer-owned frozen slot policy. No untrusted producer, optimizer, or network channel
may modify any field of `ZtFrozenSlotPolicy`. -/
structure ZtFrozenSlotPolicy where
  pinnedSpecId     : String
  pinnedContractId : String
  pinnedAbiId      : String
  contract         : CalleeContract
  maxStackBytes    : Nat
  observer         : ObserverModel
  leakageContract  : CalleeLeakageContract
  pubLabels        : List RtSecrecyLabel
  hashBytes        : List UInt8 → String
  baseCoreProg     : Option (List CoreInsn) := none
  obsFullPc        : observer.observeFetchPc = true
  obsFullBr        : observer.observeBranch = true
  obsFullMem       : observer.observeMemAddr = true
  obsFullCall      : observer.observeCalleeTrace = true
  obsNameMatch     : observer.name = leakageContract.observerModelName
  contractStackOk  : contract.calleeStackBytes ≤ maxStackBytes

/-- Optional provenance tying a direct candidate back to a `NobleRegionBridge` / `NobleRegionMachine`
bridged program class (`BridgeProgramClass` + `NobleNative.ImageBound`). -/
structure ZtRegionBridgeProvenance (boundBytes : List UInt8) where
  layout       : NobleNative.Layout
  depthOf      : Nat → Nat
  inBridge     : BridgeProgramClass layout boundBytes depthOf
  flagLive     : NobleRegionBridge.checkImageFlagLivenessB layout = true

/-- Consumer-checked direct refinement witness (Option B / `NobleRegionBridge` / `NobleNativeRefine`).
Every semantic obligation is a genuine Lean proof checked against the consumer's frozen `policy`. -/
structure ZtDirectWitness (policy : ZtFrozenSlotPolicy) where
  boundBytes       : List UInt8
  targetOff        : Nat
  provenBound      : Nat
  provenStackBytes : Nat
  inclusiveCallee  : InclusiveCallee
  bytes_eq         : inclusiveCallee.callee.calleeBytes = boundBytes
  targetOff_eq     : inclusiveCallee.callee.targetOff = targetOff
  contract_eq      : inclusiveCallee.callee.contract = policy.contract
  inclusive_iface  : InclusiveCalleeInterface inclusiveCallee
  bound_sound      : ∀ a0 a1 a2 a3 m, inclusiveCallee.inclusiveBoundFn a0 a1 a2 a3 m ≤ provenBound
  peak_stack_sound : ∀ init writable fuel pk,
    inclusiveCallee.callee.peakStackFn boundBytes writable fuel init = some pk →
    pk ≤ provenStackBytes
  ct_holds         : CalleeLeakageContractHolds policy.observer inclusiveCallee.callee policy.leakageContract
  bridgeProvenance : Option (ZtRegionBridgeProvenance boundBytes) := none

/-- Consumer-checked length-changing rewrite-trace witness (`NobleRewriteTrace`).
Carries an untrusted step trace whose cited rules have one-time `RuleLocalSound` proofs;
the consumer independently replays `replayTrace` on the *current* slot program and runs
`validateLayout`, `resourceNonRegression`, and separate `validateOptimizedCt` at admission time! -/
structure ZtRewriteWitness (policy : ZtFrozenSlotPolicy) where
  steps            : List RewriteStep
  all_rules_sound  : ∀ step ∈ steps, RuleLocalSound step.rule
  boundBytes       : List UInt8
  targetOff        : Nat
  provenBound      : Nat
  provenStackBytes : Nat
  inclusiveCallee  : InclusiveCallee
  bytes_eq         : inclusiveCallee.callee.calleeBytes = boundBytes
  targetOff_eq     : inclusiveCallee.callee.targetOff = targetOff
  contract_eq      : inclusiveCallee.callee.contract = policy.contract
  inclusive_iface  : InclusiveCalleeInterface inclusiveCallee
  bound_sound      : ∀ a0 a1 a2 a3 m, inclusiveCallee.inclusiveBoundFn a0 a1 a2 a3 m ≤ provenBound
  peak_stack_sound : ∀ init writable fuel pk,
    inclusiveCallee.callee.peakStackFn boundBytes writable fuel init = some pk →
    pk ≤ provenStackBytes
  ct_holds         : CalleeLeakageContractHolds policy.observer inclusiveCallee.callee policy.leakageContract

/-- Untrusted proof payload attached to a proposal (either missing/invalid, direct refinement,
or length-changing rewrite trace). -/
inductive ZtProofPayload (policy : ZtFrozenSlotPolicy) where
  | none
  | direct  (w : ZtDirectWitness policy)
  | rewrite (w : ZtRewriteWitness policy)

/-- **Zero-Trust Untrusted Proposal (`ZtUntrustedProposal`)**:
Models a completely untrusted submission from a remote producer, AI superoptimizer, or
adversarial peer over an untrusted network. Every claimed field — identity, bytes, step bound,
stack bound, core program, and self-attestation flag — may be arbitrarily forged. -/
structure ZtUntrustedProposal (policy : ZtFrozenSlotPolicy) where
  producerLabel        : String
  claimedId            : ZtIdentity4
  candidateBytes       : List UInt8
  claimedBound         : Nat
  claimedStackBytes    : Nat
  candidateCoreProg    : Option (List CoreInsn) := none
  producerSelfAttested : Bool := true
  proofPayload         : ZtProofPayload policy := .none

/-- **Adversarial Network Channel (`ZtChannel`)**:
An untrusted network / relay / store that can arbitrarily drop, reorder, duplicate, inject,
or tamper with any stream of proposals in transit before delivery to the consumer. -/
structure ZtChannel (policy : ZtFrozenSlotPolicy) where
  channelName : String
  deliver     : List (ZtUntrustedProposal policy) → List (ZtUntrustedProposal policy)

/-- Flip bit 0 of the first byte of a byte list (preserving non-empty byte length!). -/
def ztTamperFirstBit : List UInt8 → List UInt8
  | b :: rest => (b ^^^ 1) :: rest
  | []        => [1]

theorem ztTamperFirstBit_ne {bs : List UInt8} (hne : bs ≠ []) :
    ztTamperFirstBit bs ≠ bs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    intro heq
    have hhead : b ^^^ 1 = b := (List.cons.inj heq).1
    have hbv : b.toBitVec ^^^ 1#8 = b.toBitVec := congrArg UInt8.toBitVec hhead
    have hlsb := congrArg (fun v : BitVec 8 => v.getLsbD 0) hbv
    simp only [BitVec.getLsbD_xor] at hlsb
    have h1 : (1#8 : BitVec 8).getLsbD 0 = true := rfl
    rw [h1] at hlsb
    cases hb : b.toBitVec.getLsbD 0 <;> simp_all

theorem ztTamperFirstBit_length {bs : List UInt8} (hne : bs ≠ []) :
    (ztTamperFirstBit bs).length = bs.length := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Adversarial channel helper: flips 1 bit in candidate bytes and recomputes `artifactHash`
to simulate a sophisticated network attacker trying to bypass hash-only checks. -/
def ztAdversarialTamperProposal {policy : ZtFrozenSlotPolicy}
    (p : ZtUntrustedProposal policy) : ZtUntrustedProposal policy :=
  let badBytes := ztTamperFirstBit p.candidateBytes
  { p with
    candidateBytes := badBytes
    claimedId := { p.claimedId with artifactHash := policy.hashBytes badBytes }
    producerSelfAttested := true }

/-- Adversarial helper: forges a smaller claimed step bound without changing the proof. -/
def ztAdversarialForgeBound {policy : ZtFrozenSlotPolicy}
    (fakeBound : Nat) (p : ZtUntrustedProposal policy) : ZtUntrustedProposal policy :=
  { p with claimedBound := fakeBound, producerSelfAttested := true }

/-- Adversarial helper: attempts to hijack the frozen `specId` or `contractId`. -/
def ztAdversarialHijackSpec {policy : ZtFrozenSlotPolicy}
    (evilSpecId : String) (p : ZtUntrustedProposal policy) : ZtUntrustedProposal policy :=
  { p with claimedId := { p.claimedId with specId := evilSpecId }, producerSelfAttested := true }

/-! ============================================================================
    SECTION 2: Active Verified Slot State & Consumer 3-Stage Admission Pipeline
               (`Eligibility -> Preference -> Binding`)
    ============================================================================ -/

/-- Active verified contract slot maintained by the consumer. -/
structure ZtSlotState (policy : ZtFrozenSlotPolicy) where
  identity         : ZtIdentity4
  targetOff        : Nat
  artifactBytes    : List UInt8
  provenBound      : Nat
  provenStackBytes : Nat
  inclusiveCallee  : InclusiveCallee
  coreProg         : Option (List CoreInsn)
  optCount         : Nat

/-- Complete semantic, memory, ABI/stack, resource, and constant-time invariant on an active
verified slot state `s` under frozen consumer policy `policy`. -/
structure ZtSlotInvariant (policy : ZtFrozenSlotPolicy) (s : ZtSlotState policy) : Prop where
  spec_frozen      : s.identity.specId = policy.pinnedSpecId
  contract_frozen  : s.identity.contractId = policy.pinnedContractId
  abi_frozen       : s.identity.abiId = policy.pinnedAbiId
  hash_bound       : s.identity.artifactHash = policy.hashBytes s.artifactBytes
  bytes_bound      : s.inclusiveCallee.callee.calleeBytes = s.artifactBytes
  targetOff_bound  : s.inclusiveCallee.callee.targetOff = s.targetOff
  contract_match   : s.inclusiveCallee.callee.contract = policy.contract
  inclusive_iface  : InclusiveCalleeInterface s.inclusiveCallee
  bound_sound      : ∀ a0 a1 a2 a3 m, s.inclusiveCallee.inclusiveBoundFn a0 a1 a2 a3 m ≤ s.provenBound
  stack_le_max     : s.provenStackBytes ≤ policy.maxStackBytes
  peak_stack_bound : ∀ init writable fuel pk,
    s.inclusiveCallee.callee.peakStackFn s.artifactBytes writable fuel init = some pk →
    pk ≤ s.provenStackBytes
  ct_holds         : CalleeLeakageContractHolds policy.observer s.inclusiveCallee.callee policy.leakageContract
  core_prog_valid  :
    ∀ baseP, policy.baseCoreProg = some baseP →
      ∃ curP,
        s.coreProg = some curP ∧
        s.artifactBytes = ztEncodeCoreProg curP ∧
        validateLayout curP = true ∧
        validateOptimizedCt curP policy.pubLabels = true ∧
        curP.length ≤ s.provenBound ∧
        (∀ f s0 sf, s0.pc = 0 → s0.halted = false → s0.fault = false →
          execProg baseP f s0 = some sf →
          ∃ f' sf', execProg curP f' s0 = some sf' ∧ FunctionalEquiv sf sf')

/-- Stage 1 (`Eligibility`) output carrying an authenticated candidate ready for Stage 2
(`Preference`) and Stage 3 (`Binding`). -/
structure ZtEligibleCandidate (policy : ZtFrozenSlotPolicy) where
  artifactBytes    : List UInt8
  artifactHash     : String
  targetOff        : Nat
  admittedBound    : Nat
  admittedStack    : Nat
  inclusiveCallee  : InclusiveCallee
  nextCoreProg     : Option (List CoreInsn)

/-- Result of one zero-trust admission / auto-optimization step. -/
inductive ZtAdmissionResult (policy : ZtFrozenSlotPolicy) where
  | accepted (nextState : ZtSlotState policy)
  | rejected (reason : ZtRejectionReason) (unchangedState : ZtSlotState policy)

/-- **Stage 1 (`ztCheckEligibility` — Consumer-Owned Zero-Trust Eligibility Gate):**
Independently validates EVERY security and semantic precondition WITHOUT trusting
`p.producerSelfAttested`:
1. Exact frozen `(specId, contractId, abiId)` equality (spec/contract immutability),
2. Exact artifact hash equality (`policy.hashBytes p.candidateBytes == p.claimedId.artifactHash`),
3. Hard caller stack budget (`p.claimedStackBytes ≤ policy.maxStackBytes` — checked BEFORE
   any preference comparison so lower step bound NEVER overrides stack safety!),
4. Consumer-checked proof witness:
   - `.direct w`: allowed when `policy.baseCoreProg = none`, checking exact byte equality
     (`p.candidateBytes == w.boundBytes`), bound soundness (`w.provenBound ≤ p.claimedBound`),
     stack soundness (`w.provenStackBytes ≤ p.claimedStackBytes`), and exact `targetOff` match.
   - `.rewrite w`: replays `replayTrace curProg w.steps == some optProg` over the current slot's
     verified program, checks `validateLayout optProg`, separate `validateOptimizedCt optProg
     policy.pubLabels`, `resourceNonRegression curProg optProg`, exact canonical encoding equality
     (`p.candidateBytes == ztEncodeCoreProg optProg`) AND witness byte equality
     (`p.candidateBytes == w.boundBytes`), bound soundness (`w.provenBound ≤ p.claimedBound` and
     `optProg.length ≤ p.claimedBound`), stack soundness, and exact `targetOff` match. -/
def ztCheckEligibility (policy : ZtFrozenSlotPolicy) (s : ZtSlotState policy)
    (p : ZtUntrustedProposal policy) : Except ZtRejectionReason (ZtEligibleCandidate policy) :=
  if !(p.claimedId.specId == policy.pinnedSpecId &&
       p.claimedId.contractId == policy.pinnedContractId &&
       p.claimedId.abiId == policy.pinnedAbiId) then
    .error .identityMismatch
  else if !(policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) then
    .error .artifactHashMismatch
  else if !(decide (p.claimedStackBytes ≤ policy.maxStackBytes)) then
    .error .stackBudgetExceeded
  else
    match p.proofPayload with
    | .none =>
      -- If a candidateCoreProg fails CT validation, report `.ctValidationFailed` explicitly
      match p.candidateCoreProg with
      | some candP =>
        if !validateOptimizedCt candP policy.pubLabels then
          .error .ctValidationFailed
        else
          .error .missingOrInvalidProof
      | none => .error .missingOrInvalidProof
    | .direct w =>
      if policy.baseCoreProg.isSome then
        .error .missingOrInvalidProof
      else if !(p.candidateBytes == w.boundBytes) then
        .error .byteTamper
      else if !(decide (w.targetOff == s.targetOff)) then
        .error .layoutBindingMismatch
      else if !(decide (w.provenStackBytes ≤ p.claimedStackBytes)) then
        .error .stackBudgetExceeded
      else if !(decide (w.provenBound ≤ p.claimedBound)) then
        .error .fakeBoundClaim
      else
        .ok {
          artifactBytes   := p.candidateBytes
          artifactHash    := p.claimedId.artifactHash
          targetOff       := w.targetOff
          admittedBound   := p.claimedBound
          admittedStack   := p.claimedStackBytes
          inclusiveCallee := w.inclusiveCallee
          nextCoreProg    := none
        }
    | .rewrite w =>
      match s.coreProg, p.candidateCoreProg with
      | some curP, some optP =>
        if !validateOptimizedCt optP policy.pubLabels then
          .error .ctValidationFailed
        else if !validateLayout optP then
          .error .invalidLayout
        else if !(replayTrace curP w.steps == some optP) then
          .error .invalidRewriteTrace
        else if !resourceNonRegression curP optP then
          .error .nonImprovingBound
        else if !(p.candidateBytes == ztEncodeCoreProg optP) then
          .error .byteTamper
        else if !(p.candidateBytes == w.boundBytes) then
          .error .byteTamper
        else if !(decide (w.targetOff == s.targetOff)) then
          .error .layoutBindingMismatch
        else if !(decide (w.provenStackBytes ≤ p.claimedStackBytes)) then
          .error .stackBudgetExceeded
        else if !(decide (w.provenBound ≤ p.claimedBound && optP.length ≤ p.claimedBound)) then
          .error .fakeBoundClaim
        else
          .ok {
            artifactBytes   := p.candidateBytes
            artifactHash    := p.claimedId.artifactHash
            targetOff       := w.targetOff
            admittedBound   := p.claimedBound
            admittedStack   := p.claimedStackBytes
            inclusiveCallee := w.inclusiveCallee
            nextCoreProg    := some optP
          }
      | _, _ => .error .missingOrInvalidProof

/-- **Stage 2 (`ztCheckPreference` — Improvement / Non-Regression Check):**
Evaluated ONLY on candidates that already passed Stage 1 (`Eligibility`). -/
def ztCheckPreference (mode : ZtOptMode) (oldBound newBound : Nat) : Bool :=
  match mode with
  | .strictImprove => decide (newBound < oldBound)
  | .nonRegressing => decide (newBound ≤ oldBound)

/-- **Stage 3 (`ztBindSlot` — Atomic Slot Binding):**
Installs an eligible, preferred candidate into the active slot while keeping frozen
`(specId, contractId, abiId)` strictly immutable. -/
def ztBindSlot (policy : ZtFrozenSlotPolicy) (s : ZtSlotState policy)
    (cand : ZtEligibleCandidate policy) : ZtSlotState policy where
  identity := {
    specId       := policy.pinnedSpecId
    contractId   := policy.pinnedContractId
    abiId        := policy.pinnedAbiId
    artifactHash := cand.artifactHash
  }
  targetOff        := cand.targetOff
  artifactBytes    := cand.artifactBytes
  provenBound      := cand.admittedBound
  provenStackBytes := cand.admittedStack
  inclusiveCallee  := cand.inclusiveCallee
  coreProg         := cand.nextCoreProg
  optCount         := s.optCount + 1

/-- **Complete Zero-Trust Auto-Optimization Step (`ztAutoOptStep`):**
Executes `Eligibility -> Preference -> Binding`. Any failure returns `.rejected reason s`
leaving the active verified slot `s` untouched. -/
def ztAutoOptStep (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s : ZtSlotState policy) (p : ZtUntrustedProposal policy) : ZtAdmissionResult policy :=
  match ztCheckEligibility policy s p with
  | .error reason => .rejected reason s
  | .ok cand =>
    if ztCheckPreference mode s.provenBound cand.admittedBound then
      .accepted (ztBindSlot policy s cand)
    else
      .rejected .nonImprovingBound s

/-- State projection of `ztAutoOptStep` returning the next active verified slot state. -/
def ztAutoOptNext (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s : ZtSlotState policy) (p : ZtUntrustedProposal policy) : ZtSlotState policy :=
  match ztAutoOptStep policy mode s p with
  | .accepted s'   => s'
  | .rejected _ s0 => s0

/-- **Zero-Trust Auto-Optimization Trace (`ztAutoOptTrace`):**
Processes an arbitrary finite sequence of untrusted proposals one by one through `ztAutoOptNext`. -/
def ztAutoOptTrace (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s0 : ZtSlotState policy) (proposals : List (ZtUntrustedProposal policy)) : ZtSlotState policy :=
  proposals.foldl (ztAutoOptNext policy mode) s0

/-- Trace execution over an arbitrary adversarial `ZtChannel`. -/
def ztAutoOptChannelTrace (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (ch : ZtChannel policy) (s0 : ZtSlotState policy)
    (proposals : List (ZtUntrustedProposal policy)) : ZtSlotState policy :=
  ztAutoOptTrace policy mode s0 (ch.deliver proposals)

/-! ============================================================================
    SECTION 3: Core Soundness & Security Theorems
    ============================================================================ -/

/-- Helper: any `.rejected r s'` returned by `ztAutoOptStep` always has `s' = s`. -/
theorem ztAutoOptStep_rejected_unchanged {policy : ZtFrozenSlotPolicy} {mode : ZtOptMode}
    {s s' : ZtSlotState policy} {p : ZtUntrustedProposal policy} {r : ZtRejectionReason}
    (h : ztAutoOptStep policy mode s p = .rejected r s') :
    s' = s ∧ ztAutoOptNext policy mode s p = s := by
  unfold ztAutoOptNext
  rw [h]
  unfold ztAutoOptStep at h
  cases he : ztCheckEligibility policy s p with
  | error e =>
    rw [he] at h; cases h; exact ⟨rfl, rfl⟩
  | ok cand =>
    rw [he] at h
    cases hp : ztCheckPreference mode s.provenBound cand.admittedBound with
    | true => simp [hp] at h
    | false => simp [hp] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩

/-- Unconditional frozen `(specId, contractId, abiId)` immutability: NO untrusted proposal —
whether accepted or rejected — can EVER alter the slot's pinned `(specId, contractId, abiId)`. -/
theorem ztAutoOptStep_preserves_frozen_identity {policy : ZtFrozenSlotPolicy} {mode : ZtOptMode}
    {s : ZtSlotState policy} (p : ZtUntrustedProposal policy)
    (hspec : s.identity.specId = policy.pinnedSpecId)
    (hcon : s.identity.contractId = policy.pinnedContractId)
    (habi : s.identity.abiId = policy.pinnedAbiId) :
    let s' := ztAutoOptNext policy mode s p
    s'.identity.specId = policy.pinnedSpecId ∧
    s'.identity.contractId = policy.pinnedContractId ∧
    s'.identity.abiId = policy.pinnedAbiId := by
  dsimp only [ztAutoOptNext, ztAutoOptStep]
  cases he : ztCheckEligibility policy s p with
  | error _ => exact ⟨hspec, hcon, habi⟩
  | ok cand =>
    dsimp only
    cases hp : ztCheckPreference mode s.provenBound cand.admittedBound with
    | false => exact ⟨hspec, hcon, habi⟩
    | true => exact ⟨rfl, rfl, rfl⟩

/-- Adversarial condition disjunction enumerating EVERY zero-trust failure condition
for a proposal `p` relative to consumer policy `policy`, mode `mode`, and active state `s`. -/
def ZtProposalAdversarial (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s : ZtSlotState policy) (p : ZtUntrustedProposal policy) : Prop :=
  p.claimedId.specId ≠ policy.pinnedSpecId ∨
  p.claimedId.contractId ≠ policy.pinnedContractId ∨
  p.claimedId.abiId ≠ policy.pinnedAbiId ∨
  policy.hashBytes p.candidateBytes ≠ p.claimedId.artifactHash ∨
  policy.maxStackBytes < p.claimedStackBytes ∨
  (p.proofPayload matches .none) ∨
  (∃ w, p.proofPayload = .direct w ∧
    (policy.baseCoreProg.isSome = true ∨
     p.candidateBytes ≠ w.boundBytes ∨
     w.targetOff ≠ s.targetOff ∨
     p.claimedStackBytes < w.provenStackBytes ∨
     p.claimedBound < w.provenBound)) ∨
  (∃ w, p.proofPayload = .rewrite w ∧
    (s.coreProg = none ∨
     p.candidateCoreProg = none ∨
     (∃ curP optP, s.coreProg = some curP ∧ p.candidateCoreProg = some optP ∧
       (validateOptimizedCt optP policy.pubLabels = false ∨
        validateLayout optP = false ∨
        replayTrace curP w.steps ≠ some optP ∨
        resourceNonRegression curP optP = false ∨
        p.candidateBytes ≠ ztEncodeCoreProg optP ∨
        p.candidateBytes ≠ w.boundBytes ∨
        w.targetOff ≠ s.targetOff ∨
        p.claimedStackBytes < w.provenStackBytes ∨
        p.claimedBound < w.provenBound ∨
        p.claimedBound < optP.length)))) ∨
  (mode = .strictImprove ∧ s.provenBound ≤ p.claimedBound) ∨
  (mode = .nonRegressing ∧ s.provenBound < p.claimedBound)

/-- Clean single-pass unpack of `ztCheckEligibility policy s p = .ok cand` avoiding heavy `split`/`simp`. -/
private theorem ztCheckEligibility_ok_unpack {policy : ZtFrozenSlotPolicy}
    {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    {cand : ZtEligibleCandidate policy}
    (hok : ztCheckEligibility policy s p = .ok cand) :
    p.claimedId.specId = policy.pinnedSpecId ∧
    p.claimedId.contractId = policy.pinnedContractId ∧
    p.claimedId.abiId = policy.pinnedAbiId ∧
    policy.hashBytes p.candidateBytes = p.claimedId.artifactHash ∧
    p.claimedStackBytes ≤ policy.maxStackBytes ∧
    cand.admittedBound = p.claimedBound ∧
    ((∃ w, p.proofPayload = .direct w ∧
        policy.baseCoreProg = none ∧
        p.candidateBytes = w.boundBytes ∧
        w.targetOff = s.targetOff ∧
        w.provenStackBytes ≤ p.claimedStackBytes ∧
        w.provenBound ≤ p.claimedBound ∧
        cand = {
          artifactBytes   := p.candidateBytes
          artifactHash    := p.claimedId.artifactHash
          targetOff       := w.targetOff
          admittedBound   := p.claimedBound
          admittedStack   := p.claimedStackBytes
          inclusiveCallee := w.inclusiveCallee
          nextCoreProg    := none
        }) ∨
     (∃ w curP optP, p.proofPayload = .rewrite w ∧
        s.coreProg = some curP ∧
        p.candidateCoreProg = some optP ∧
        validateOptimizedCt optP policy.pubLabels = true ∧
        validateLayout optP = true ∧
        replayTrace curP w.steps = some optP ∧
        resourceNonRegression curP optP = true ∧
        p.candidateBytes = ztEncodeCoreProg optP ∧
        p.candidateBytes = w.boundBytes ∧
        w.targetOff = s.targetOff ∧
        w.provenStackBytes ≤ p.claimedStackBytes ∧
        w.provenBound ≤ p.claimedBound ∧
        optP.length ≤ p.claimedBound ∧
        cand = {
          artifactBytes   := p.candidateBytes
          artifactHash    := p.claimedId.artifactHash
          targetOff       := w.targetOff
          admittedBound   := p.claimedBound
          admittedStack   := p.claimedStackBytes
          inclusiveCallee := w.inclusiveCallee
          nextCoreProg    := some optP
        })) := by
  unfold ztCheckEligibility at hok
  cases h1 : (p.claimedId.specId == policy.pinnedSpecId &&
      p.claimedId.contractId == policy.pinnedContractId &&
      p.claimedId.abiId == policy.pinnedAbiId) with
  | false => simp only [h1, Bool.not_false, ↓reduceIte] at hok; cases hok
  | true =>
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    cases h2 : (policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) with
    | false => simp only [h2, Bool.not_false, ↓reduceIte] at hok; cases hok
    | true =>
      simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hHash : policy.hashBytes p.candidateBytes = p.claimedId.artifactHash := beq_iff_eq.mp h2
      cases h3 : decide (p.claimedStackBytes ≤ policy.maxStackBytes) with
      | false => simp only [h3, Bool.not_false, ↓reduceIte] at hok; cases hok
      | true =>
        simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have hStk : p.claimedStackBytes ≤ policy.maxStackBytes := of_decide_eq_true h3
        cases hpp : p.proofPayload with
        | none =>
          rw [hpp] at hok
          cases hcp : p.candidateCoreProg with
          | none => simp only [hcp] at hok; cases hok
          | some candP =>
            simp only [hcp] at hok
            cases hct : validateOptimizedCt candP policy.pubLabels with
            | false => simp only [hct, Bool.not_false, ↓reduceIte] at hok; cases hok
            | true => simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
        | direct w =>
          rw [hpp] at hok
          cases hbase : policy.baseCoreProg.isSome with
          | true => simp only [hbase, ↓reduceIte] at hok; cases hok
          | false =>
            simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hok
            have hbaseNone : policy.baseCoreProg = none := by
              cases hb : policy.baseCoreProg with
              | none => rfl
              | some _ => rw [hb] at hbase; cases hbase
            cases hbytes : (p.candidateBytes == w.boundBytes) with
            | false => simp only [hbytes, Bool.not_false, ↓reduceIte] at hok; cases hok
            | true =>
              simp only [hbytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              cases htgt : decide (w.targetOff == s.targetOff) with
              | false => simp only [htgt, Bool.not_false, ↓reduceIte] at hok; cases hok
              | true =>
                simp only [htgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                cases hstkW : decide (w.provenStackBytes ≤ p.claimedStackBytes) with
                | false => simp only [hstkW, Bool.not_false, ↓reduceIte] at hok; cases hok
                | true =>
                  simp only [hstkW, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                  cases hbndW : decide (w.provenBound ≤ p.claimedBound) with
                  | false => simp only [hbndW, Bool.not_false, ↓reduceIte] at hok; cases hok
                  | true =>
                    simp only [hbndW, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                    cases hok
                    exact ⟨h1.1.1, h1.1.2, h1.2, hHash, hStk, rfl,
                      Or.inl ⟨w, rfl, hbaseNone, beq_iff_eq.mp hbytes,
                        beq_iff_eq.mp (of_decide_eq_true htgt),
                        of_decide_eq_true hstkW, of_decide_eq_true hbndW, rfl⟩⟩
        | rewrite w =>
          rw [hpp] at hok
          cases hsc : s.coreProg with
          | none => simp only [hsc] at hok; cases hok
          | some curP =>
            cases hpc : p.candidateCoreProg with
            | none => simp only [hsc, hpc] at hok; cases hok
            | some optP =>
              simp only [hsc, hpc] at hok
              cases hct : validateOptimizedCt optP policy.pubLabels with
              | false => simp only [hct, Bool.not_false, ↓reduceIte] at hok; cases hok
              | true =>
                simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                cases hlay : validateLayout optP with
                | false => simp only [hlay, Bool.not_false, ↓reduceIte] at hok; cases hok
                | true =>
                  simp only [hlay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                  cases hrep : (replayTrace curP w.steps == some optP) with
                  | false => simp only [hrep, Bool.not_false, ↓reduceIte] at hok; cases hok
                  | true =>
                    simp only [hrep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                    cases hres : resourceNonRegression curP optP with
                    | false => simp only [hres, Bool.not_false, ↓reduceIte] at hok; cases hok
                    | true =>
                      simp only [hres, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                      cases henc : (p.candidateBytes == ztEncodeCoreProg optP) with
                      | false => simp only [henc, Bool.not_false, ↓reduceIte] at hok; cases hok
                      | true =>
                        simp only [henc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                        cases hbytes : (p.candidateBytes == w.boundBytes) with
                        | false => simp only [hbytes, Bool.not_false, ↓reduceIte] at hok; cases hok
                        | true =>
                          simp only [hbytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                          cases htgt : decide (w.targetOff == s.targetOff) with
                          | false => simp only [htgt, Bool.not_false, ↓reduceIte] at hok; cases hok
                          | true =>
                            simp only [htgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                            cases hstkW : decide (w.provenStackBytes ≤ p.claimedStackBytes) with
                            | false => simp only [hstkW, Bool.not_false, ↓reduceIte] at hok; cases hok
                            | true =>
                              simp only [hstkW, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                              cases hbndW : decide (w.provenBound ≤ p.claimedBound && optP.length ≤ p.claimedBound) with
                              | false => simp only [hbndW, Bool.not_false, ↓reduceIte] at hok; cases hok
                              | true =>
                                simp only [hbndW, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                                have hbndPair := of_decide_eq_true hbndW
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbndPair
                                cases hok
                                exact ⟨h1.1.1, h1.1.2, h1.2, hHash, hStk, rfl,
                                  Or.inr ⟨w, curP, optP, rfl, rfl, rfl, hct, hlay,
                                    beq_iff_eq.mp hrep, hres, beq_iff_eq.mp henc, beq_iff_eq.mp hbytes,
                                    beq_iff_eq.mp (of_decide_eq_true htgt),
                                    of_decide_eq_true hstkW, hbndPair.1, hbndPair.2, rfl⟩⟩

/-- **Core Security Theorem 1 (`zero_trust_adversarial_safety`):**
For EVERY adversarial proposal `p` (wrong spec/contract/ABI, tampered artifact hash, tampered
bytes, missing proof, invalid rewrite trace, invalid layout, secret-dependent branch/load,
forged/unproved smaller bound, stack overflow, target offset mismatch, or non-improving
regression — even when `p.producerSelfAttested = true`!), `ztAutoOptStep` REJECTS `p`
fail-closed and preserves the active verified slot **unchanged** (`ztAutoOptNext = s`)! -/
theorem zero_trust_adversarial_safety
    (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s : ZtSlotState policy) (p : ZtUntrustedProposal policy)
    (hadv : ZtProposalAdversarial policy mode s p) :
    (∃ r : ZtRejectionReason, ztAutoOptStep policy mode s p = .rejected r s) ∧
    ztAutoOptNext policy mode s p = s := by
  suffices h : ∃ r : ZtRejectionReason, ztAutoOptStep policy mode s p = .rejected r s by
    rcases h with ⟨r, hr⟩
    exact ⟨⟨r, hr⟩, (ztAutoOptStep_rejected_unchanged hr).2⟩
  cases hstep : ztAutoOptStep policy mode s p with
  | rejected r s' =>
    have heq := (ztAutoOptStep_rejected_unchanged hstep).1
    subst heq
    exact ⟨r, rfl⟩
  | accepted s' =>
    exfalso
    unfold ztAutoOptStep at hstep
    cases helig : ztCheckEligibility policy s p with
    | error r => rw [helig] at hstep; cases hstep
    | ok cand =>
      rw [helig] at hstep
      cases hpref : ztCheckPreference mode s.provenBound cand.admittedBound with
      | false => simp [hpref] at hstep
      | true =>
        obtain ⟨hspec, hcon, habi, hhash, hstk, hboundEq, hbranch⟩ :=
          ztCheckEligibility_ok_unpack helig
        rcases hadv with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
        · exact h1 hspec
        · exact h2 hcon
        · exact h3 habi
        · exact h4 hhash
        · omega
        · rcases hbranch with ⟨_, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;> (rw [hpp] at h6; simp at h6)
        · rcases h7 with ⟨w, hpp, hbad⟩
          rcases hbranch with ⟨w', hpp', hbase, hbytes, htgt, hstkW, hbndW, _⟩ | ⟨_, _, _, hpp', _⟩
          · rw [hpp] at hpp'; injection hpp' with hweq; subst hweq
            rcases hbad with hb | hb | hb | hb | hb
            · rw [hbase] at hb; cases hb
            · exact hb hbytes
            · exact hb htgt
            · omega
            · omega
          · rw [hpp] at hpp'; cases hpp'
        · rcases h8 with ⟨w, hpp, hbad⟩
          rcases hbranch with ⟨_, hpp', _⟩ | ⟨w', curP, optP, hpp', hsc, hpc, hct, hlay, hrep, hres, henc, hbytes, htgt, hstkW, hbndW, hlenW, _⟩
          · rw [hpp] at hpp'; cases hpp'
          · rw [hpp] at hpp'; injection hpp' with hweq; subst hweq
            rcases hbad with hNone | hNone | ⟨curP', optP', hc1, hc2, hbadR⟩
            · rw [hsc] at hNone; cases hNone
            · rw [hpc] at hNone; cases hNone
            · rw [hsc] at hc1; injection hc1 with hc1; subst hc1
              rw [hpc] at hc2; injection hc2 with hc2; subst hc2
              rcases hbadR with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
              · rw [hb] at hct; cases hct
              · rw [hb] at hlay; cases hlay
              · exact hb hrep
              · rw [hb] at hres; cases hres
              · exact hb henc
              · exact hb hbytes
              · exact hb htgt
              · omega
              · omega
              · omega
        · rcases h9 with ⟨rfl, hge⟩
          rw [hboundEq] at hpref
          simp only [ztCheckPreference, decide_eq_true_eq] at hpref
          omega
        · rcases h10 with ⟨rfl, hgt⟩
          rw [hboundEq] at hpref
          simp only [ztCheckPreference, decide_eq_true_eq] at hpref
          omega

/-- General single-step preservation theorem (for BOTH `.strictImprove` and `.nonRegressing`):
every accepted proposal preserves `ZtSlotInvariant` and obeys `s'.provenBound ≤ s.provenBound`
(strictly `<` under `.strictImprove`). -/
theorem auto_opt_step_preserves_invariant
    {policy : ZtFrozenSlotPolicy} {mode : ZtOptMode}
    {s s' : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    (hinv : ZtSlotInvariant policy s)
    (hacc : ztAutoOptStep policy mode s p = .accepted s') :
    ZtSlotInvariant policy s' ∧
    s'.targetOff = s.targetOff ∧
    s'.optCount = s.optCount + 1 ∧
    s'.provenBound ≤ s.provenBound ∧
    (mode = .strictImprove → s'.provenBound < s.provenBound) := by
  unfold ztAutoOptStep at hacc
  cases helig : ztCheckEligibility policy s p with
  | error _ => rw [helig] at hacc; cases hacc
  | ok cand =>
    rw [helig] at hacc
    cases hpref : ztCheckPreference mode s.provenBound cand.admittedBound with
    | false => simp [hpref] at hacc
    | true =>
      simp only [hpref, ↓reduceIte, ZtAdmissionResult.accepted.injEq] at hacc
      subst hacc
      have hboundLe : cand.admittedBound ≤ s.provenBound := by
        cases mode <;> simp only [ztCheckPreference, decide_eq_true_eq] at hpref <;> omega
      have hboundLt : mode = .strictImprove → cand.admittedBound < s.provenBound := by
        intro hm; subst hm; simp only [ztCheckPreference, decide_eq_true_eq] at hpref; exact hpref
      obtain ⟨_, _, _, hHashOk, hStkOk, _, hbranch⟩ := ztCheckEligibility_ok_unpack helig
      rcases hbranch with ⟨w, _, hbaseNone, hbytesEq, htgtEq, hstkW, hbndW, hcandEq⟩ |
        ⟨w, curP, optP, _, hsc, _, hct, hlay, hrep, _, hencEq, hbytesEq, htgtEq, hstkW, hbndW, hlenW, hcandEq⟩
      · subst hcandEq
        refine ⟨?_, htgtEq, rfl, hboundLe, hboundLt⟩
        refine {
          spec_frozen := rfl
          contract_frozen := rfl
          abi_frozen := rfl
          hash_bound := hHashOk.symm
          bytes_bound := w.bytes_eq.trans hbytesEq.symm
          targetOff_bound := w.targetOff_eq
          contract_match := w.contract_eq
          inclusive_iface := w.inclusive_iface
          bound_sound := fun a0 a1 a2 a3 m => Nat.le_trans (w.bound_sound a0 a1 a2 a3 m) hbndW
          stack_le_max := hStkOk
          peak_stack_bound := fun init wr f pk hpk =>
            Nat.le_trans (w.peak_stack_sound init wr f pk (by rwa [← hbytesEq])) hstkW
          ct_holds := w.ct_holds
          core_prog_valid := fun baseP hbase => by
            rw [hbaseNone] at hbase; cases hbase
        }
      · subst hcandEq
        refine ⟨?_, htgtEq, rfl, hboundLe, hboundLt⟩
        refine {
          spec_frozen := rfl
          contract_frozen := rfl
          abi_frozen := rfl
          hash_bound := hHashOk.symm
          bytes_bound := w.bytes_eq.trans hbytesEq.symm
          targetOff_bound := w.targetOff_eq
          contract_match := w.contract_eq
          inclusive_iface := w.inclusive_iface
          bound_sound := fun a0 a1 a2 a3 m => Nat.le_trans (w.bound_sound a0 a1 a2 a3 m) hbndW
          stack_le_max := hStkOk
          peak_stack_bound := fun init wr f pk hpk =>
            Nat.le_trans (w.peak_stack_sound init wr f pk (by rwa [← hbytesEq])) hstkW
          ct_holds := w.ct_holds
          core_prog_valid := fun baseP hbase => by
            obtain ⟨curP0, hcurEq, _, _, _, _, hrefBase⟩ := hinv.core_prog_valid baseP hbase
            rw [hsc] at hcurEq; injection hcurEq with hcurEq; subst hcurEq
            refine ⟨optP, rfl, hencEq, hlay, hct, hlenW, ?_⟩
            intro f s0 sf hpc0 hh0 hf0 hexBase
            obtain ⟨f1, sf1, hexCur, heq1⟩ := hrefBase f s0 sf hpc0 hh0 hf0 hexBase
            obtain ⟨f2, sf2, hexOpt, heq2⟩ :=
              replayTrace_sound hrep w.all_rules_sound hpc0 hh0 hf0 hexCur
            exact ⟨f2, sf2, hexOpt, heq1.trans heq2⟩
        }

/-- **Core Soundness Theorem 2 (`auto_opt_step_preserves_spec_ct_and_improves_bound`):**
Every accepted strict zero-trust auto-optimization step (`ztAutoOptStep policy .strictImprove s p = .accepted s'`)
simultaneously guarantees:
1. Full `ZtSlotInvariant policy s'` preserved,
2. Exact frozen `(specId, contractId, abiId)` and functional `specRet` equivalence on ALL valid
   inputs (`post.rax = policy.contract.specRet ...`),
3. Exact caller-visible `FinalMem` / `specMem` + `CalleeFramePreserving` preservation,
4. Exact ABI restoration (`rbx, rbp, r12..r15, rsp, retPc`) and stack safety
   (`s'.provenStackBytes ≤ policy.maxStackBytes` and `peakStack ≤ s'.provenStackBytes`),
5. Instruction-derived constant-time non-interference (`CalleeLeakageContractHolds` AND
   `validateOptimizedCt_sound` two-run leakage trace equality whenever `coreProg = some optP`),
6. **Strictly reduced proven inclusive native-instruction bound (`s'.provenBound < s.provenBound`)!** -/
theorem auto_opt_step_preserves_spec_ct_and_improves_bound
    {policy : ZtFrozenSlotPolicy} {s s' : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    (hinv : ZtSlotInvariant policy s)
    (hacc : ztAutoOptStep policy .strictImprove s p = .accepted s') :
    ZtSlotInvariant policy s' ∧
    s'.identity.specId = policy.pinnedSpecId ∧
    s'.identity.contractId = policy.pinnedContractId ∧
    s'.identity.abiId = policy.pinnedAbiId ∧
    s'.provenBound < s.provenBound ∧
    s'.provenStackBytes ≤ policy.maxStackBytes ∧
    CalleeLeakageContractHolds policy.observer s'.inclusiveCallee.callee policy.leakageContract ∧
    (∀ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 →
      StackMemDisjoint init.rsp0 policy.contract.calleeStackBytes init.readable writable →
      policy.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      ∃ (fuel peakStack childInsns : Nat) (post : MemAbiPostState),
        s'.inclusiveCallee.callee.execFn s'.artifactBytes writable fuel init = some post ∧
        s'.inclusiveCallee.callee.peakStackFn s'.artifactBytes writable fuel init = some peakStack ∧
        s'.inclusiveCallee.inclusiveInsnsFn s'.artifactBytes writable fuel init = some childInsns ∧
        peakStack ≤ s'.provenStackBytes ∧
        peakStack ≤ policy.maxStackBytes ∧
        retInstructionCost ≤ childInsns ∧
        childInsns ≤ s'.provenBound ∧
        post.rax = policy.contract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        (∀ addr, post.mem addr = policy.contract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) ∧
    (∀ baseP, policy.baseCoreProg = some baseP →
      ∃ optP, s'.coreProg = some optP ∧
        ∀ f1 f2 st1 st2 u1 u2 tr1 tr2,
          PublicInputsAgree policy.pubLabels st1 st2 →
          execLogged optP f1 st1 = some (u1, tr1) →
          execLogged optP f2 st2 = some (u2, tr2) →
          tr1 = tr2) := by
  obtain ⟨hinv', _, _, _, hlt⟩ := auto_opt_step_preserves_invariant hinv hacc
  refine ⟨hinv', hinv'.spec_frozen, hinv'.contract_frozen, hinv'.abi_frozen,
    hlt rfl, hinv'.stack_le_max, hinv'.ct_holds, ?_, ?_⟩
  · intro init writable halign hdisj hpre
    have hres := hinv'.inclusive_iface.iface.1 init writable halign
      (by rw [hinv'.contract_match]; exact hdisj)
      (by rw [hinv'.contract_match]; exact hpre)
    obtain ⟨fuel, pk, post, _, _, hex, hpk, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, _, _⟩ := hres
    obtain ⟨childInsns, hinsns, hretLe, hbndLe⟩ :=
      hinv'.inclusive_iface.bound_sound init writable fuel post halign
        (by rw [hinv'.contract_match]; exact hdisj)
        (by rw [hinv'.contract_match]; exact hpre) hex
    rw [hinv'.bytes_bound] at hex hpk hinsns
    rw [hinv'.contract_match] at hrax hmem
    have hpkLe : pk ≤ s'.provenStackBytes := hinv'.peak_stack_bound init writable fuel pk hpk
    exact ⟨fuel, pk, childInsns, post, hex, hpk, hinsns, hpkLe, Nat.le_trans hpkLe hinv'.stack_le_max,
      hretLe, Nat.le_trans hbndLe (hinv'.bound_sound init.rdi init.rsi init.rdx init.rcx init.mem0),
      hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · intro baseP hbase
    obtain ⟨optP, hoptEq, _, _, hct, _, _⟩ := hinv'.core_prog_valid baseP hbase
    exact ⟨optP, hoptEq, fun _ _ _ _ _ _ _ _ hpub hr1 hr2 =>
      validateOptimizedCt_sound hct hpub hr1 hr2⟩

/-- **Core Invariance Theorem 3 (`auto_opt_trace_invariant`):**
By induction over an arbitrary finite sequence of `k` untrusted zero-trust proposals
(`proposals : List (ZtUntrustedProposal policy)`), EVERY reachable system state
`sK = ztAutoOptTrace policy mode s0 proposals` satisfies:
1. Full `ZtSlotInvariant policy sK` (frozen spec, caller-visible `FinalMem`, ABI/stack safety,
   instruction-derived CT non-interference),
2. Frozen `(specId, contractId, abiId)` and `targetOff` unchanged from `s0`,
3. Monotonic non-increasing proven cost (`sK.provenBound ≤ s0.provenBound`),
4. Monotonic acceptance counter (`s0.optCount ≤ sK.optCount`), AND
5. Under `.strictImprove`, if at least one proposal was accepted (`s0.optCount < sK.optCount`),
   the proven bound **strictly improved** (`sK.provenBound < s0.provenBound`)! -/
theorem auto_opt_trace_invariant
    (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s0 : ZtSlotState policy) (proposals : List (ZtUntrustedProposal policy))
    (hinv0 : ZtSlotInvariant policy s0) :
    let sK := ztAutoOptTrace policy mode s0 proposals
    ZtSlotInvariant policy sK ∧
    sK.identity.specId = s0.identity.specId ∧
    sK.identity.contractId = s0.identity.contractId ∧
    sK.identity.abiId = s0.identity.abiId ∧
    sK.targetOff = s0.targetOff ∧
    sK.provenBound ≤ s0.provenBound ∧
    s0.optCount ≤ sK.optCount ∧
    (mode = .strictImprove → s0.optCount < sK.optCount → sK.provenBound < s0.provenBound) := by
  induction proposals generalizing s0 with
  | nil =>
    change ZtSlotInvariant policy s0 ∧
      s0.identity.specId = s0.identity.specId ∧
      s0.identity.contractId = s0.identity.contractId ∧
      s0.identity.abiId = s0.identity.abiId ∧
      s0.targetOff = s0.targetOff ∧
      s0.provenBound ≤ s0.provenBound ∧
      s0.optCount ≤ s0.optCount ∧
      (mode = .strictImprove → s0.optCount < s0.optCount → s0.provenBound < s0.provenBound)
    exact ⟨hinv0, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => by omega⟩
  | cons p rest ih =>
    simp only [ztAutoOptTrace, List.foldl_cons]
    cases hstep : ztAutoOptStep policy mode s0 p with
    | rejected r sUnch =>
      have hnext : ztAutoOptNext policy mode s0 p = s0 := (ztAutoOptStep_rejected_unchanged hstep).2
      rw [hnext]
      exact ih s0 hinv0
    | accepted s1 =>
      have hnext : ztAutoOptNext policy mode s0 p = s1 := by
        unfold ztAutoOptNext; rw [hstep]
      rw [hnext]
      obtain ⟨hinv1, htgt1, hcnt1, hle1, hlt1⟩ := auto_opt_step_preserves_invariant hinv0 hstep
      obtain ⟨hinvK, hspecK, hconK, habiK, htgtK, hleK, hcntK, hltK⟩ := ih s1 hinv1
      change ZtSlotInvariant policy (ztAutoOptTrace policy mode s1 rest) ∧
        (ztAutoOptTrace policy mode s1 rest).identity.specId = s0.identity.specId ∧
        (ztAutoOptTrace policy mode s1 rest).identity.contractId = s0.identity.contractId ∧
        (ztAutoOptTrace policy mode s1 rest).identity.abiId = s0.identity.abiId ∧
        (ztAutoOptTrace policy mode s1 rest).targetOff = s0.targetOff ∧
        (ztAutoOptTrace policy mode s1 rest).provenBound ≤ s0.provenBound ∧
        s0.optCount ≤ (ztAutoOptTrace policy mode s1 rest).optCount ∧
        (mode = .strictImprove → s0.optCount < (ztAutoOptTrace policy mode s1 rest).optCount →
          (ztAutoOptTrace policy mode s1 rest).provenBound < s0.provenBound)
      refine ⟨hinvK,
        hspecK.trans (hinv1.spec_frozen.trans hinv0.spec_frozen.symm),
        hconK.trans (hinv1.contract_frozen.trans hinv0.contract_frozen.symm),
        habiK.trans (hinv1.abi_frozen.trans hinv0.abi_frozen.symm),
        htgtK.trans htgt1,
        Nat.le_trans hleK hle1,
        by omega,
        ?_⟩
      intro hm _
      exact Nat.lt_of_le_of_lt hleK (hlt1 hm)

/-- Adversarial channel corollary: arbitrary network tampering, injection, reordering, or
dropping by ANY `ch : ZtChannel policy` preserves ALL guarantees of `auto_opt_trace_invariant`! -/
theorem auto_opt_channel_trace_invariant
    (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (ch : ZtChannel policy) (s0 : ZtSlotState policy)
    (proposals : List (ZtUntrustedProposal policy))
    (hinv0 : ZtSlotInvariant policy s0) :
    let sK := ztAutoOptChannelTrace policy mode ch s0 proposals
    ZtSlotInvariant policy sK ∧
    sK.identity.specId = policy.pinnedSpecId ∧
    sK.identity.contractId = policy.pinnedContractId ∧
    sK.identity.abiId = policy.pinnedAbiId ∧
    sK.provenBound ≤ s0.provenBound := by
  have h := auto_opt_trace_invariant policy mode s0 (ch.deliver proposals) hinv0
  exact ⟨h.1, h.1.spec_frozen, h.1.contract_frozen, h.1.abi_frozen, h.2.2.2.2.2.1⟩

/-! ============================================================================
    SECTION 4: Zero-Reproof Caller Preservation (`auto_opt_preserves_caller_without_reproof`)
    ============================================================================ -/

/-- Helper: if every executed call site in `callSites` has `childBound ≤ bound`, then
`sumCallSiteBounds callSites ≤ callSites.length * (callInstructionCost + bound)`. -/
private theorem sumCallSiteBounds_le_mul (callSites : List ExecutedCallSite) (bound : Nat)
    (h : ∀ cs ∈ callSites, cs.childBound ≤ bound) :
    sumCallSiteBounds callSites ≤ callSites.length * (callInstructionCost + bound) := by
  induction callSites with
  | nil => simp [sumCallSiteBounds]
  | cons cs rest ih =>
    have h1 := h cs (List.mem_cons_self ..)
    have h2 := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [sumCallSiteBounds, List.foldr_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
    omega

/-- Helper: every `ExecutedCallSite` emitted by an `ExecRALinkedInclusive` run against a
single-callee table `[ic]` has `cs.childBound ≤ B` whenever `∀ ..., ic.inclusiveBoundFn ... ≤ B`. -/
private theorem execRALinkedInclusive_singleton_childBound_le
    {image : List UInt8} {ic : InclusiveCallee} {B : Nat}
    (hb : ∀ a0 a1 a2 a3 m, ic.inclusiveBoundFn a0 a1 a2 a3 m ≤ B)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps totalInsns nonCallInsns : Nat} {callSites : List ExecutedCallSite}
    {s0 s1 : RALinkedState}
    (hex : ExecRALinkedInclusive image [ic] readable writable havoc
      outerSteps totalInsns nonCallInsns callSites s0 s1) :
    ∀ cs ∈ callSites, cs.childBound ≤ B := by
  induction hex with
  | refl _ => intro _ hm; cases hm
  | step h1 _ ih =>
    intro cs hcs
    rcases List.mem_append.mp hcs with hL | hR
    · cases h1 with
      | nonCall => cases hL
      | callRel32 _ _ _ ic' _ _ _ _ _ _ _ _ hmemIc' =>
        rcases List.mem_singleton.mp hL with rfl
        rcases List.mem_singleton.mp hmemIc' with rfl
        exact hb _ _ _ _ _
    · exact ih cs hR

/-- Helper: `validateRALinked = true` implies `linkTableWellFormed = true`. -/
private theorem validateRALinked_implies_linkTableWellFormed
    {prog : StoreWorldProg} {plan : RALinkedPlan} {callees : List RALinkedCallee}
    {imageChunks : List (List UInt8)}
    (hval : validateRALinked prog plan callees imageChunks = true) :
    linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true := by
  unfold validateRALinked at hval
  dsimp only at hval
  cases hwf : (X86_64RegAllocLinkedSem.wfRALinkedPlan plan prog &&
      linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry)) with
  | false => rw [hwf] at hval; cases hval
  | true => exact (Bool.and_eq_true ..).mp hwf |>.2

/-- **Core Composition Theorem 4 (`auto_opt_preserves_caller_without_reproof`):**
Suppose a linked caller `(prog, plan)` and its CT-checked call-site bundle `(c0 : CtSite, env0)`
are certified **ONCE** against the slot's abstract `policy.contract` (`CalleeInterfaceHolds`) and
`policy.leakageContract` (`ComposedLeakageEnv c0 policy.observer` with `callSiteCompatible = true`)
on initial slot state `s0`.

Then after ANY finite sequence of untrusted zero-trust auto-optimization proposals
`sK = ztAutoOptTrace policy mode s0 proposals`, with **ZERO caller re-proof** (reusing `hsafe0`,
`hctChecked0`, `env0`, and `callSiteCompatible` verbatim!):
1. The link table `[sK.inclusiveCallee.callee.toLinkEntry]` equals `[s0.inclusiveCallee.callee.toLinkEntry]`
   identically — so `raStaticStackBound`, `SWStmtSafe`, `raCallerStepBound`, and `evalStoreWorldProg`
   are **unchanged** with zero re-verification!
2. `EntryOK prog plan [sK.inclusiveCallee.callee]` holds directly, and for any linked image
   `imageChunksK` placing `sK.inclusiveCallee.callee`, `ExecRALinkedInclusive` produces:
   - Exact same caller return value (`postK.regs .rax = spec0.1`) and exact same caller-visible
     `FinalMem` (`unifiedToHeapMem = spec0.2`) and `LinkedPost`,
   - Composed inclusive native-instruction bound:
     `totalNativeInsns ≤ outerNonCallInsns + callSites.length * (callInstructionCost + sK.provenBound)`!
   - **Strictly improved composed inclusive bound** whenever `sK.provenBound < s0.provenBound` and
     at least one call executes (`0 < callSites.length`)!
3. The updated CT site `cK := { c0 with image := imageK, children := [sK.inclusiveCallee.callee] }`
   (whose caller bytes at `[c0.base ..)` are unchanged) automatically satisfies `cK.Checked` AND
   `ComposedLeakageEnv cK policy.observer`, so `NobleLeakageContract.composed_leakage_sound` holds
   directly (`n = m ∧ tr = ur ∧ policy.observer.observeTrace tr = policy.observer.observeTrace ur`)! -/
theorem auto_opt_preserves_caller_without_reproof
    (policy : ZtFrozenSlotPolicy) (mode : ZtOptMode)
    (s0 : ZtSlotState policy) (proposals : List (ZtUntrustedProposal policy))
    (hinv0 : ZtSlotInvariant policy s0)
    -- Linked caller certified ONCE against `s0`'s abstract contract:
    (prog : StoreWorldProg) (plan : RALinkedPlan)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry0 : EntryOK prog plan [s0.inclusiveCallee.callee] init writable stackLimit)
    -- New linked image after swapping ONLY the callee slot bytes (caller bytes unchanged):
    (imageChunksK : List (List UInt8))
    (hvalK : validateRALinked prog plan
      [(ztAutoOptTrace policy mode s0 proposals).inclusiveCallee.callee] imageChunksK = true)
    -- CT-checked caller site certified ONCE against `s0`'s abstract `CalleeLeakageContract`:
    (c0 : CtSite)
    (hc0Children : c0.children = [s0.inclusiveCallee.callee])
    (hc0Checked : c0.Checked)
    (henv0 : ComposedLeakageEnv c0 policy.observer)
    (henv0Contract : henv0.calleeContract s0.inclusiveCallee.callee = policy.leakageContract)
    -- Unchanged caller code bytes inside `imageChunksK.flatten`:
    (hcallerCodeUnchanged :
      decodeLinkedProgAt (imageChunksK.flatten.drop c0.base) 0 c0.prog)
    (hcallerDecEq : ∀ pc, c0.atPc pc ≠ none →
      X86_64RegAllocLinkedSem.decodeLinkedAt imageChunksK.flatten pc =
      X86_64RegAllocLinkedSem.decodeLinkedAt c0.image pc) :
    let sK := ztAutoOptTrace policy mode s0 proposals
    let link0 := [s0.inclusiveCallee.callee.toLinkEntry]
    let linkK := [sK.inclusiveCallee.callee.toLinkEntry]
    let cK : CtSite := { c0 with image := imageChunksK.flatten, children := [sK.inclusiveCallee.callee] }
    -- (1) Exact link-entry / caller-spec invariance (ZERO caller re-proof!)
    linkK = link0 ∧
    EntryOK prog plan [sK.inclusiveCallee.callee] init writable stackLimit ∧
    -- (2) Inclusive linked execution with composed bound + strict improvement!
    (∃ outerSteps totalNativeInsns outerNonCallInsns callSites postK,
      ExecRALinkedInclusive imageChunksK.flatten [sK.inclusiveCallee]
        init.readable writable havoc outerSteps totalNativeInsns outerNonCallInsns callSites
        (mkInitialRAState init stackLimit stackMem0) postK ∧
      LinkedPost prog plan [sK.inclusiveCallee.callee] init writable stackLimit postK ∧
      postK.regs .rax =
        (evalStoreWorldProg prog link0 init.rdi init.rsi init.rdx init.rcx init.mem0).1 ∧
      (∀ a, unifiedToHeapMem init.rsp0 stackLimit init.mem0 postK.mem a =
        (evalStoreWorldProg prog link0 init.rdi init.rsi init.rdx init.rcx init.mem0).2 a) ∧
      totalNativeInsns ≤ outerNonCallInsns + callSites.length * (callInstructionCost + sK.provenBound) ∧
      (sK.provenBound < s0.provenBound → 0 < callSites.length →
        outerNonCallInsns + callSites.length * (callInstructionCost + sK.provenBound) <
        outerNonCallInsns + callSites.length * (callInstructionCost + s0.provenBound))) ∧
    -- (3) Compositional constant-time non-interference preserved with ZERO caller CT re-proof!
    cK.Checked ∧
    (∀ {bit : Bool} {h g : RAHavoc} {a b x y : RALinkedState} {tr ur : List CtLeakEvent} {n m : Nat},
      cK.Safe bit h a → cK.Safe bit g b →
      a.pc = cK.base → b.pc = cK.base →
      a.halted = false → b.halted = false →
      CtTaintAgree cK.entry a b →
      cK.Run h n a x tr → cK.Run g m b y ur →
      x.halted = true → y.halted = true →
      n = m ∧ tr = ur ∧ policy.observer.observeTrace tr = policy.observer.observeTrace ur) := by
  intro sK link0 linkK cK
  obtain ⟨hinvK, _, _, _, htgtK, _, _, _⟩ := auto_opt_trace_invariant policy mode s0 proposals hinv0
  -- (1) Exact link-entry equality: same `targetOff`, same frozen `policy.contract`!
  have hlinkEq : linkK = link0 := by
    show [sK.inclusiveCallee.callee.toLinkEntry] = [s0.inclusiveCallee.callee.toLinkEntry]
    unfold RALinkedCallee.toLinkEntry
    rw [hinvK.targetOff_bound, hinv0.targetOff_bound, htgtK,
        hinvK.contract_match, hinv0.contract_match]
  have hentryK : EntryOK prog plan [sK.inclusiveCallee.callee] init writable stackLimit := by
    obtain ⟨halign, hstk, hdisj, hsafe, _⟩ := hentry0
    have hmapK : [sK.inclusiveCallee.callee].map RALinkedCallee.toLinkEntry = linkK := rfl
    have hmap0 : [s0.inclusiveCallee.callee].map RALinkedCallee.toLinkEntry = link0 := rfl
    refine ⟨halign, ?_, hdisj, ?_, ?_⟩
    · rw [hmapK, hlinkEq]; exact hstk
    · rw [hmapK, hlinkEq]; exact hsafe
    · intro lc hlc
      rcases List.mem_singleton.mp hlc with rfl
      exact hinvK.inclusive_iface.iface
  -- (2) Lift `validateRALinked_sound` to `ExecRALinkedInclusive`!
  obtain ⟨steps, postK, hexRA, _, hpostK⟩ :=
    validateRALinked_sound prog plan [sK.inclusiveCallee.callee] imageChunksK hvalK
      init writable stackLimit stackMem0 havoc hentryK
  have hwfK : linkTableWellFormed (([sK.inclusiveCallee].map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = true :=
    validateRALinked_implies_linkTableWellFormed hvalK
  have hifaceK : ∀ ic ∈ [sK.inclusiveCallee], InclusiveCalleeInterface ic := by
    intro ic hic; rcases List.mem_singleton.mp hic with rfl; exact hinvK.inclusive_iface
  obtain ⟨totalInsns, nonCallInsns, callSites, hinc, _, _, hleBnd, _, _⟩ :=
    (execRALinkedInclusive_corresponds_to_concrete_exec hwfK hifaceK).1 hexRA
  have hcsBnd : ∀ cs ∈ callSites, cs.childBound ≤ sK.provenBound :=
    execRALinkedInclusive_singleton_childBound_le hinvK.bound_sound hinc
  have hsumLe : sumCallSiteBounds callSites ≤ callSites.length * (callInstructionCost + sK.provenBound) :=
    sumCallSiteBounds_le_mul callSites sK.provenBound hcsBnd
  have hspecEq :
      evalStoreWorldProg prog ([sK.inclusiveCallee.callee].map RALinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 =
      evalStoreWorldProg prog link0 init.rdi init.rsi init.rdx init.rcx init.mem0 := by
    change evalStoreWorldProg prog linkK _ _ _ _ _ = _
    rw [hlinkEq]
  -- (3) Build `ComposedLeakageEnv cK policy.observer` with ZERO caller CT re-proof!
  have hcKChecked : cK.Checked := ⟨hc0Checked.1, hcallerCodeUnchanged⟩
  have htargetEq : sK.inclusiveCallee.callee.targetOff = s0.inclusiveCallee.callee.targetOff := by
    rw [hinvK.targetOff_bound, hinv0.targetOff_bound, htgtK]
  have henvK : ComposedLeakageEnv cK policy.observer := {
    obs_full_pc := henv0.obs_full_pc
    obs_full_br := henv0.obs_full_br
    obs_full_mem := henv0.obs_full_mem
    obs_full_call := henv0.obs_full_call
    obs_matches := henv0.obs_matches
    unique_callees := by
      intro l r hl hr _
      rcases List.mem_singleton.mp hl with rfl
      rcases List.mem_singleton.mp hr with rfl
      rfl
    abi_sound := by
      intro l hl
      rcases List.mem_singleton.mp hl with rfl
      exact hinvK.inclusive_iface.iface
    calleeContract := fun _ => policy.leakageContract
    callerDeclass := henv0.callerDeclass
    callee_sound := by
      intro l hl
      rcases List.mem_singleton.mp hl with rfl
      exact hinvK.ct_holds
    call_sites_compatible := by
      intro pc rel next t lc hmem hdec htgt hat
      rcases List.mem_singleton.mp hmem with rfl
      have hhat0 : c0.atPc pc = some t := hat
      have hdec0 : X86_64RegAllocLinkedSem.decodeLinkedAt c0.image pc = some (.callRel32 rel, next) := by
        rw [← hcallerDecEq pc (by rw [hhat0]; simp)]; exact hdec
      have htgt0 : applyRel32 next rel = some s0.inclusiveCallee.callee.targetOff := by
        rw [← htargetEq]; exact htgt
      have hcomp0 := henv0.call_sites_compatible
        (by rw [hc0Children]; exact List.mem_cons_self ..) hdec0 htgt0 hhat0
      rwa [henv0Contract] at hcomp0
    call_sites_declass_agree := by
      intro a b rel next t lc hmem hdec htgt hpc hat hag
      rcases List.mem_singleton.mp hmem with rfl
      have hhat0 : c0.atPc a.pc = some t := hat
      have hdec0 : X86_64RegAllocLinkedSem.decodeLinkedAt c0.image a.pc = some (.callRel32 rel, next) := by
        rw [← hcallerDecEq a.pc (by rw [hhat0]; simp)]; exact hdec
      have htgt0 : applyRel32 next rel = some s0.inclusiveCallee.callee.targetOff := by
        rw [← htargetEq]; exact htgt
      have hdag0 := henv0.call_sites_declass_agree
        (by rw [hc0Children]; exact List.mem_cons_self ..) hdec0 htgt0 hpc hhat0 hag
      rwa [henv0Contract] at hdag0
  }
  refine ⟨hlinkEq, hentryK, ?_, hcKChecked, ?_⟩
  · refine ⟨steps, totalInsns, nonCallInsns, callSites, postK, hinc, hpostK,
      by rw [hpostK.2.2.2.1, hspecEq],
      by intro a; rw [hpostK.2.2.2.2.2.1 a, hspecEq],
      by omega, ?_⟩
    intro hlt hpos
    have hmul : callSites.length * (callInstructionCost + sK.provenBound) <
        callSites.length * (callInstructionCost + s0.provenBound) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    omega
  · intro bit h g a b x y tr ur n m sa sb aa bb la lb ag ra rb hx hy
    exact composed_leakage_sound hcKChecked henvK sa sb aa bb la lb ag ra rb hx hy

/-! ============================================================================
    SECTION 5: Concrete Verified Auto-Optimization Sequence (`NobleRewriteTrace`
               Length-Changing Rules) + Bridge Provenance + 4 Adversarial
               Counterexamples + Constructive Non-Vacuity
    ============================================================================ -/

/-- Deterministic kernel-fast hex nibble encoding (zero `Nat.toDigits` recursion). -/
def ztHexNibble (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Deterministic consumer-owned canonical hex digest on raw artifact bytes. -/
def ztCanonHashBytes (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [ztHexNibble (b.toNat / 16), ztHexNibble (b.toNat % 16)])

/-- Convert `NobleRewriteTrace.RtLeakEvent` to `NobleCtLeakageByteSem.CtLeakEvent`. -/
def ztRtEventToCtEvent : RtLeakEvent → CtLeakEvent
  | .fetch bpc         => .fetchPc bpc
  | .branch bpc taken  => .branch bpc taken
  | .memRead _ addr    => .memLoad addr 8
  | .memWrite _ addr   => .memStore addr 8

/-- Convert a complete `RtLeakEvent` trace to a `CtLeakEvent` trace. -/
def ztRtTraceToCtTrace (tr : List RtLeakEvent) : List CtLeakEvent :=
  tr.map ztRtEventToCtEvent

/-- Count exact executed native instructions from an `RtLeakEvent` trace (1 `.fetch` per instruction). -/
def ztCountFetchEvents (tr : List RtLeakEvent) : Nat :=
  (tr.filter fun ev => match ev with | .fetch _ => true | _ => false).length

/-- Build initial `RtState` from a `MemAbiInitState`. -/
def ztRtStateOfAbi (init : MemAbiInitState) : RtState where
  pc := 0
  regs := fun r => match r with
    | .rax => init.rax0 | .rcx => init.rcx | .rdx => init.rdx | .rbx => init.rbx0
    | .rsp => init.rsp0 | .rbp => init.rbp0 | .rsi => init.rsi | .rdi => init.rdi
    | .r8  => init.r8_0 | .r9  => init.r9_0 | .r10 => init.r10_0 | .r11 => init.r11_0
    | .r12 => init.r12_0 | .r13 => init.r13_0 | .r14 => init.r14_0 | .r15 => init.r15_0
  flags := none
  mem := init.mem0
  stack := init.mem0
  halted := false
  fault := false

/-- Byte-decoded concrete executor for x86-64 `CoreInsn` bytes (`[R2-P1-10]`):
    decodes `bytes` directly via `ztDecodeCoreProg bytes` (ZERO hardcoded `bytes == ztEncodeCoreProg prog`
    closure dispatch!) and executes `execLogged prog fuel`, failing closed (`none`) on ANY
    decode error or step-budget exhaustion. -/
def ztExecDecodedCallee (bytes : List UInt8) (_writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) : Option MemAbiPostState :=
  match ztDecodeCoreProg bytes with
  | none => none
  | some prog =>
    match execLogged prog fuel (ztRtStateOfAbi init) with
    | none => none
    | some (sf, _) =>
      some {
        rax := sf.regs .rax
        rbx := sf.regs .rbx
        rbp := sf.regs .rbp
        r12 := sf.regs .r12
        r13 := sf.regs .r13
        r14 := sf.regs .r14
        r15 := sf.regs .r15
        rsp := sf.regs .rsp + 8#64
        retPc := init.retAddr
        flags := { zf := none, sf := none, of := none, cf := none }
        mem := sf.mem
      }

/-- Byte-decoded peak-stack observer for a stackless `CoreInsn` kernel (`[R2-P1-10]`):
    decodes `bytes` via `ztDecodeCoreProg` and returns `some stackUsed` iff execution halts cleanly. -/
def ztPeakStackDecodedCallee (stackUsed : Nat) (bytes : List UInt8)
    (_writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) : Option Nat :=
  match ztDecodeCoreProg bytes with
  | none => none
  | some prog =>
    match execLogged prog fuel (ztRtStateOfAbi init) with
    | none => none
    | some _ => some stackUsed

/-- Byte-decoded instruction-derived native-instruction observer (`[R2-P1-10]`):
    decodes `bytes` via `ztDecodeCoreProg` and counts `.fetch` events from `execLogged`. -/
def ztInsnsDecodedCallee (bytes : List UInt8) (_writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) : Option Nat :=
  match ztDecodeCoreProg bytes with
  | none => none
  | some prog =>
    match execLogged prog fuel (ztRtStateOfAbi init) with
    | none => none
    | some (_, tr) => some (ztCountFetchEvents tr)

/-- Compatibility wrapper delegating unconditionally to `ztExecDecodedCallee` (ignores `_prog`;
    zero closure byte-equality dispatch!). -/
def ztExecCoreCallee (_prog : List CoreInsn) :
    List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState :=
  ztExecDecodedCallee

/-- Compatibility wrapper delegating unconditionally to `ztPeakStackDecodedCallee` (ignores `_prog`;
    zero closure byte-equality dispatch!). -/
def ztPeakStackCoreCallee (_prog : List CoreInsn) (stackUsed : Nat) :
    List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat :=
  ztPeakStackDecodedCallee stackUsed

/-- Compatibility wrapper delegating unconditionally to `ztInsnsDecodedCallee` (ignores `_prog`;
    zero closure byte-equality dispatch!). -/
def ztInsnsCoreCallee (_prog : List CoreInsn) :
    List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat :=
  ztInsnsDecodedCallee

/-! ### Concrete 2-Wave Length-Changing Rewrite Sequence (`10 insns / 35 B -> 7 insns / 25 B -> 6 insns / 20 B`) -/

/-- Wave 1 rewrite trace: `ruleShiftOrToRol .rax .r10 7` at offset 3 (4 insns -> 1 insn,
14 B -> 4 B, relocating `jcc .eq 8` -> `jcc .eq 5`). -/
def ztWave1Trace : List RewriteStep :=
  [ ⟨3, ruleShiftOrToRol .rax .r10 7⟩ ]

/-- Intermediate program after Wave 1 (`7` instructions, `25` bytes). -/
def ztSampleMidProg : List CoreInsn :=
  [ .movRR .rax .rdi,
    .testSelf .rsi,
    .jcc .eq 5,
    .rolImm .rax 7,
    .shlImm .rax 1,
    .addImm .rax 0#64,
    .ret ]

/-- Wave 2 rewrite trace: `ruleShiftByOneCompact .rax` (4 B -> 3 B) + `ruleAddZeroElim .rax`
(1 insn / 4 B -> 0 insns / 0 B). -/
def ztWave2Trace : List RewriteStep :=
  [ ⟨4, ruleShiftByOneCompact .rax⟩,
    ⟨5, ruleAddZeroElim .rax⟩ ]

theorem ztWave1_replay : replayTrace sampleOrigProg ztWave1Trace = some ztSampleMidProg := rfl
theorem ztWave2_replay : replayTrace ztSampleMidProg ztWave2Trace = some sampleOptProg := rfl
theorem ztMidProg_ct : validateOptimizedCt ztSampleMidProg secretRdiLabels = true := rfl
theorem ztMidProg_layout : validateLayout ztSampleMidProg = true := rfl
theorem ztOrigProg_ct : validateOptimizedCt sampleOrigProg secretRdiLabels = true := rfl
theorem ztOrigProg_layout : validateLayout sampleOrigProg = true := rfl

/-- Frozen mathematical specification for `sampleOrigProg` / `ztSampleMidProg` / `sampleOptProg`:
`if rsi == 0 then rdi else rotl64(rdi, 7) <<< 1`. -/
def ztSampleSpecRet (rdi rsi : BitVec 64) : BitVec 64 :=
  if rsi == 0#64 then rdi else (BitVec.rotateLeft rdi 7) <<< 1

/-- Frozen behavioral `CalleeContract` for the rotating kernel slot (`calleeStackBytes := 0`,
read-only memory, exact `ztSampleSpecRet`). -/
def ztSampleContract : CalleeContract where
  fnHash := "zt-contract-rotl7-shl1/v1"
  arity := 2
  precond := fun _ _ _ _ _ _ _ => True
  specRet := fun rdi rsi _ _ _ => ztSampleSpecRet rdi rsi
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := fun _ => 10
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 _ _
    rw [h0 (by decide), h1 (by decide)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  readOnly := true
  readOnly_sound := fun _ _ _ _ _ _ => rfl
  calleeStepBound := fun _ _ _ _ _ => 10
  calleeStepBound_arity_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- Frozen `CalleeLeakageContract` for the rotating kernel slot: `rdi` (arg 0) is `Secret`,
`rsi` (arg 1) is `Public`! -/
def ztSampleLeakageContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity := 2
  paramSecrecy := fun i => if i == 0 then .Secret else .Public
  retSecrecy := .Secret
  outMemSecrecy := .Public

/-- Strict fail-closed leakage trace observer (`Option (List CtLeakEvent)`, `[R2-P1-10]`):
    returns `none` on decode failure OR step-budget exhaustion (never conflated with `some []`). -/
def ztSampleCalleeTraceStrict (lc : RALinkedCallee) (cInit : MemAbiInitState) :
    Option (List CtLeakEvent) :=
  match ztDecodeCoreProg lc.calleeBytes with
  | some prog =>
    match execLogged prog 12 (ztRtStateOfAbi cInit) with
    | some (_, tr) => some (ztRtTraceToCtTrace tr)
    | none => none
  | none => none

/-- Exact instruction-derived fail-closed leakage trace observer decoding `lc.calleeBytes` via
    `ztDecodeCoreProg` and executing `execLogged` on the decoded instruction stream (`[R2-P1-10]`).
    On decode failure OR step-budget exhaustion (`ztSampleCalleeTraceStrict = none`), emits a
    secret-dependent poison event `[.fetchPc cInit.rdi.toNat, .memLoad cInit.rdi.toNat 8]` so
    failing callees can NEVER satisfy `CalleeLeakageContractHolds` vacuously! -/
def ztSampleCalleeTrace (lc : RALinkedCallee) (cInit : MemAbiInitState) : List CtLeakEvent :=
  match ztSampleCalleeTraceStrict lc cInit with
  | some tr => tr
  | none => [.fetchPc cInit.rdi.toNat, .memLoad cInit.rdi.toNat 8]

def ztSampleObserver : ObserverModel :=
  mkFullCtObserver ztSampleCalleeTrace

/-- Frozen consumer policy for the concrete auto-optimization slot (`maxStackBytes := 32`). -/
def ztSamplePolicy : ZtFrozenSlotPolicy where
  pinnedSpecId     := "spec:rotl7-shl1/v1"
  pinnedContractId := "contract:rotl7-shl1/v1"
  pinnedAbiId      := "abi:x86_64-sysv-stack32/v1"
  contract         := ztSampleContract
  maxStackBytes    := 32
  observer         := ztSampleObserver
  leakageContract  := ztSampleLeakageContract
  pubLabels        := secretRdiLabels
  hashBytes        := ztCanonHashBytes
  baseCoreProg     := some sampleOrigProg
  obsFullPc        := rfl
  obsFullBr        := rfl
  obsFullMem       := rfl
  obsFullCall      := rfl
  obsNameMatch     := rfl
  contractStackOk  := by decide

/-- Helper: pure bitvector identity `((v <<< 7) ||| (v >>> 57)) = BitVec.rotateLeft v 7`. -/
private theorem zt_shiftOr7_eq_rotl7 (v : BitVec 64) :
    (v <<< 7) ||| (v >>> 57) = BitVec.rotateLeft v 7 := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    BitVec.getElem_rotateLeft]
  by_cases hlt : i < 7
  · have h2 : 57 + i < 64 := by omega
    simp [hlt, h2]
  · have hfalse : v.getLsbD (57 + i) = false := BitVec.getLsbD_of_ge v (57 + i) (by omega)
    simp [hlt, hfalse]

/-- Helper: fuel monotonicity of `NobleRewriteTrace.execLogged` (halting at `f1` yields exact
same result for any `f2 ≥ f1`). -/
private theorem execLogged_fuel_mono {prog : List CoreInsn} :
    ∀ {f1 f2 : Nat} {s sf : RtState} {tr : List RtLeakEvent},
      f1 ≤ f2 →
      execLogged prog f1 s = some (sf, tr) →
      execLogged prog f2 s = some (sf, tr)
  | 0, f2, s, sf, tr, _, h1 => by
    simp only [execLogged] at h1
    split at h1
    · rename_i hc; cases h1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      cases f2 with
      | zero => simp [execLogged, hc.1, hc.2]
      | succ f2' => simp [execLogged, hc.1, hc.2]
    · cases h1
  | f1 + 1, 0, _, _, _, hle, _ => by omega
  | f1 + 1, f2 + 1, s, sf, tr, hle, h1 => by
    simp only [execLogged] at h1 ⊢
    split at h1
    · cases h1
    · split at h1
      · rename_i hnf hh; simp [hnf, hh] at h1 ⊢; exact h1
      · rename_i hnf hh
        simp only [hnf, hh]
        cases hr : execLogged prog f1 (stepInsn prog s).1 with
        | none => simp [hr] at h1
        | some p =>
          rcases p with ⟨sf', rest⟩
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          have ih := execLogged_fuel_mono hle' hr
          simp [ih]

/-- Determinism of `execLogged` across arbitrary fuel values `f1, f2`. -/
private theorem execLogged_fuel_det {prog : List CoreInsn} {f1 f2 : Nat} {s sf1 sf2 : RtState}
    {tr1 tr2 : List RtLeakEvent}
    (h1 : execLogged prog f1 s = some (sf1, tr1))
    (h2 : execLogged prog f2 s = some (sf2, tr2)) :
    sf1 = sf2 ∧ tr1 = tr2 := by
  have hm1 := execLogged_fuel_mono (Nat.le_max_left f1 f2) h1
  have hm2 := execLogged_fuel_mono (Nat.le_max_right f1 f2) h2
  rw [hm1] at hm2
  injection hm2 with hp
  exact Prod.mk.inj hp

/-- Helper: `ztSampleLeakageContract.pubEq c1 c2` implies `PublicInputsAgree secretRdiLabels`
on `(ztRtStateOfAbi c1, ztRtStateOfAbi c2)` (note: we use a zeroed-non-arg `RtState` for CT
checking — wait: let's check `ztRtStateOfAbi` on registers other than `rdi`/`rsi`!).
Notice `secretRdiLabels` marks ONLY `rdi` as `.sec` and ALL other registers as `.pub`, whereas
`ztSampleLeakageContract.pubEq` equates `rsi` (and `rsp0`/`retAddr`) while leaving caller-saved
scratch registers (`rax, r8..r11, rcx, rdx`) unconstrained. Let's use the exact label list
`ztSamplePubLabels` where ONLY `rsi` (enc 6) and `rsp` (enc 4) are `.pub` and all other
registers are `.sec` — strictly stronger CT (accepts ONLY code depending on public `rsi`/`rsp`)! -/
def ztSamplePubLabels : List RtSecrecyLabel :=
  [ .sec, .sec, .sec, .sec, .pub, .sec, .pub, .sec,
    .sec, .sec, .sec, .sec, .sec, .sec, .sec, .sec ]

theorem ztSampleOrig_ct_strict : validateOptimizedCt sampleOrigProg ztSamplePubLabels = true := rfl
theorem ztSampleMid_ct_strict : validateOptimizedCt ztSampleMidProg ztSamplePubLabels = true := rfl
theorem ztSampleOpt_ct_strict : validateOptimizedCt sampleOptProg ztSamplePubLabels = true := rfl

private theorem pubEq_implies_publicInputsAgree {c1 c2 : MemAbiInitState}
    (hpub : ztSampleLeakageContract.pubEq c1 c2) :
    PublicInputsAgree ztSamplePubLabels (ztRtStateOfAbi c1) (ztRtStateOfAbi c2) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  cases r with
  | rsp => exact hpub.1
  | rsi => exact hpub.2.2.1 1 (by decide) rfl
  | rax | rcx | rdx | rbx | rbp | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 =>
    simp [labelOfList, ztSamplePubLabels, Gpr.enc] at hr

/-- Exact evaluation lemma for `sampleOrigProg` (halting in `5` steps when `rsi == 0`, `10` steps
when `rsi ≠ 0`, `≤ 10` always!). -/
private theorem execLogged_sampleOrig (init : MemAbiInitState) :
    ∃ (sf : RtState) (tr : List RtLeakEvent),
      execLogged sampleOrigProg 10 (ztRtStateOfAbi init) = some (sf, tr) ∧
      sf.regs .rax = ztSampleSpecRet init.rdi init.rsi ∧
      sf.mem = init.mem0 ∧
      sf.regs .rbx = init.rbx0 ∧ sf.regs .rbp = init.rbp0 ∧
      sf.regs .r12 = init.r12_0 ∧ sf.regs .r13 = init.r13_0 ∧
      sf.regs .r14 = init.r14_0 ∧ sf.regs .r15 = init.r15_0 ∧
      sf.regs .rsp = init.rsp0 ∧
      1 ≤ ztCountFetchEvents tr ∧ ztCountFetchEvents tr ≤ 10 := by
  by_cases h : init.rsi = 0#64
  · simp only [execLogged, stepInsn, stepOneInsn, sampleOrigProg, ztRtStateOfAbi,
      flagsOfTest, evalCond, h, ↓reduceIte, Bool.false_eq_true, Bool.or_self]
    refine ⟨_, _, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [ztSampleSpecRet, updateReg, ztCountFetchEvents]
  · have hb : (init.rsi == 0#64) = false := beq_false_of_ne h
    have hrun : ∃ sf tr, execLogged sampleOrigProg 10 (ztRtStateOfAbi init) = some (sf, tr) ∧
        sf.regs .rax = ((init.rdi <<< 7) ||| (init.rdi >>> 57)) <<< 1 ∧
        sf.mem = init.mem0 ∧
        sf.regs .rbx = init.rbx0 ∧ sf.regs .rbp = init.rbp0 ∧
        sf.regs .r12 = init.r12_0 ∧ sf.regs .r13 = init.r13_0 ∧
        sf.regs .r14 = init.r14_0 ∧ sf.regs .r15 = init.r15_0 ∧
        sf.regs .rsp = init.rsp0 ∧
        1 ≤ ztCountFetchEvents tr ∧ ztCountFetchEvents tr ≤ 10 := by
      simp [execLogged, stepInsn, stepOneInsn, sampleOrigProg, ztRtStateOfAbi,
        flagsOfTest, evalCond, updateReg, ztCountFetchEvents, hb]
      refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
      all_goals simp [updateReg]
    rcases hrun with ⟨sf, tr, h1, hrax, hrest⟩
    refine ⟨sf, tr, h1, ?_, hrest⟩
    rw [hrax]
    simp only [ztSampleSpecRet, hb, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun x : BitVec 64 => x <<< 1) (zt_shiftOr7_eq_rotl7 init.rdi)

/-- Exact evaluation lemma for `ztSampleMidProg` (halting in `5` steps when `rsi == 0`, `7` steps
when `rsi ≠ 0`, `≤ 7` always!). -/
private theorem execLogged_sampleMid (init : MemAbiInitState) :
    ∃ (sf : RtState) (tr : List RtLeakEvent),
      execLogged ztSampleMidProg 7 (ztRtStateOfAbi init) = some (sf, tr) ∧
      sf.regs .rax = ztSampleSpecRet init.rdi init.rsi ∧
      sf.mem = init.mem0 ∧
      sf.regs .rbx = init.rbx0 ∧ sf.regs .rbp = init.rbp0 ∧
      sf.regs .r12 = init.r12_0 ∧ sf.regs .r13 = init.r13_0 ∧
      sf.regs .r14 = init.r14_0 ∧ sf.regs .r15 = init.r15_0 ∧
      sf.regs .rsp = init.rsp0 ∧
      1 ≤ ztCountFetchEvents tr ∧ ztCountFetchEvents tr ≤ 7 := by
  by_cases h : init.rsi = 0#64
  · simp only [execLogged, stepInsn, stepOneInsn, ztSampleMidProg, ztRtStateOfAbi,
      flagsOfTest, evalCond, h, ↓reduceIte, Bool.false_eq_true, Bool.or_self]
    refine ⟨_, _, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [ztSampleSpecRet, updateReg, ztCountFetchEvents]
  · have hb : (init.rsi == 0#64) = false := beq_false_of_ne h
    simp [execLogged, stepInsn, stepOneInsn, ztSampleMidProg, ztRtStateOfAbi,
      ztSampleSpecRet, flagsOfTest, evalCond, updateReg, ztCountFetchEvents, hb]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
    all_goals simp [updateReg]

/-- Exact evaluation lemma for `sampleOptProg` (halting in `4` steps when `rsi == 0`, `6` steps
when `rsi ≠ 0`, `≤ 6` always!). -/
private theorem execLogged_sampleOpt (init : MemAbiInitState) :
    ∃ (sf : RtState) (tr : List RtLeakEvent),
      execLogged sampleOptProg 6 (ztRtStateOfAbi init) = some (sf, tr) ∧
      sf.regs .rax = ztSampleSpecRet init.rdi init.rsi ∧
      sf.mem = init.mem0 ∧
      sf.regs .rbx = init.rbx0 ∧ sf.regs .rbp = init.rbp0 ∧
      sf.regs .r12 = init.r12_0 ∧ sf.regs .r13 = init.r13_0 ∧
      sf.regs .r14 = init.r14_0 ∧ sf.regs .r15 = init.r15_0 ∧
      sf.regs .rsp = init.rsp0 ∧
      1 ≤ ztCountFetchEvents tr ∧ ztCountFetchEvents tr ≤ 6 := by
  by_cases h : init.rsi = 0#64
  · simp only [execLogged, stepInsn, stepOneInsn, sampleOptProg, ztRtStateOfAbi,
      flagsOfTest, evalCond, h, ↓reduceIte, Bool.false_eq_true, Bool.or_self]
    refine ⟨_, _, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [ztSampleSpecRet, updateReg, ztCountFetchEvents]
  · have hb : (init.rsi == 0#64) = false := beq_false_of_ne h
    simp [execLogged, stepInsn, stepOneInsn, sampleOptProg, ztRtStateOfAbi,
      ztSampleSpecRet, flagsOfTest, evalCond, updateReg, ztCountFetchEvents, hb]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
    all_goals simp [updateReg]

/-- Generic builder constructing an `InclusiveCallee` for a stackless `CoreInsn` program
with proven worst-case bound `bound` (≤ 10). -/
def mkZtCoreInclusiveCallee (prog : List CoreInsn) (bound : Nat) (targetOff : Nat) : InclusiveCallee where
  callee := {
    targetOff   := targetOff
    contract    := ztSampleContract
    calleeBytes := ztEncodeCoreProg prog
    execFn      := ztExecCoreCallee prog
    peakStackFn := ztPeakStackCoreCallee prog 0
  }
  inclusiveInsnsFn := ztInsnsCoreCallee prog
  inclusiveBoundFn := fun _ _ _ _ _ => bound

/-- Generic helper discharging `InclusiveCalleeInterface` for any `CoreInsn` program whose encoded
bytes decode back identically (`ztDecodeCoreProg (ztEncodeCoreProg prog) = some prog`) and match
`ztSampleSpecRet` in `≤ bound ≤ 10` instructions. -/
private theorem mkZtCoreInclusiveCallee_iface
    (prog : List CoreInsn) (bound targetOff : Nat) (hbLe10 : bound ≤ 10)
    (hdec : ztDecodeCoreProg (ztEncodeCoreProg prog) = some prog)
    (heval : ∀ init : MemAbiInitState,
      ∃ (sf : RtState) (tr : List RtLeakEvent),
        execLogged prog bound (ztRtStateOfAbi init) = some (sf, tr) ∧
        sf.regs .rax = ztSampleSpecRet init.rdi init.rsi ∧
        sf.mem = init.mem0 ∧
        sf.regs .rbx = init.rbx0 ∧ sf.regs .rbp = init.rbp0 ∧
        sf.regs .r12 = init.r12_0 ∧ sf.regs .r13 = init.r13_0 ∧
        sf.regs .r14 = init.r14_0 ∧ sf.regs .r15 = init.r15_0 ∧
        sf.regs .rsp = init.rsp0 ∧
        1 ≤ ztCountFetchEvents tr ∧ ztCountFetchEvents tr ≤ bound) :
    InclusiveCalleeInterface (mkZtCoreInclusiveCallee prog bound targetOff) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- CalleeResourceSoundUnified
    intro init writable _ _ _
    obtain ⟨sf, tr, hlog, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, _, _⟩ := heval init
    refine ⟨bound, 0,
      { rax := sf.regs .rax, rbx := sf.regs .rbx, rbp := sf.regs .rbp,
        r12 := sf.regs .r12, r13 := sf.regs .r13, r14 := sf.regs .r14, r15 := sf.regs .r15,
        rsp := sf.regs .rsp + 8#64, retPc := init.retAddr,
        flags := { zf := none, sf := none, of := none, cf := none }, mem := sf.mem },
      hbLe10, Nat.le_refl 0,
      by simp [mkZtCoreInclusiveCallee, ztExecCoreCallee, ztExecDecodedCallee, hdec, hlog],
      by simp [mkZtCoreInclusiveCallee, ztPeakStackCoreCallee, ztPeakStackDecodedCallee, hdec, hlog],
      hrax, fun a => by rw [hmem]; rfl, hrbx, hrbp, hr12, hr13, hr14, hr15,
      by rw [hrsp], rfl, ?_, ?_⟩
    · intro f1 f2 p1 p2 h1 h2
      simp only [mkZtCoreInclusiveCallee, ztExecCoreCallee, ztExecDecodedCallee, hdec] at h1 h2
      cases hl1 : execLogged prog f1 (ztRtStateOfAbi init) with
      | none => rw [hl1] at h1; cases h1
      | some q1 =>
        cases hl2 : execLogged prog f2 (ztRtStateOfAbi init) with
        | none => rw [hl2] at h2; cases h2
        | some q2 =>
          rw [hl1] at h1; rw [hl2] at h2
          obtain ⟨hsf, _⟩ := execLogged_fuel_det hl1 hl2
          cases h1; cases h2; rw [hsf]
    · intro f1 f2 pk1 pk2 h1 h2
      simp only [mkZtCoreInclusiveCallee, ztPeakStackCoreCallee, ztPeakStackDecodedCallee, hdec] at h1 h2
      cases hl1 : execLogged prog f1 (ztRtStateOfAbi init) with
      | none => rw [hl1] at h1; cases h1
      | some _ =>
        cases hl2 : execLogged prog f2 (ztRtStateOfAbi init) with
        | none => rw [hl2] at h2; cases h2
        | some _ =>
          rw [hl1] at h1; rw [hl2] at h2
          cases h1; cases h2; rfl
  · -- CalleeFramePreserving
    intro _ _ _ _ _ _ _ _ _ _; rfl
  · -- CalleeMemLocal
    intro a0 a1 a2 a3 m1 m2 readable writable hcongr _
    refine ⟨trivial, rfl, fun a ha => hcongr a ?_⟩
    rcases ha with ⟨r, hr, hin⟩
    exact ⟨r, List.mem_append_right readable hr, hin⟩
  · -- bound_sound
    intro init writable fuel post _ _ _ hex
    obtain ⟨sf, tr, hlogB, _, _, _, _, _, _, _, _, _, hlo, hhi⟩ := heval init
    simp only [mkZtCoreInclusiveCallee, ztExecCoreCallee, ztExecDecodedCallee, hdec] at hex
    cases hl : execLogged prog fuel (ztRtStateOfAbi init) with
    | none => rw [hl] at hex; cases hex
    | some q =>
      rcases q with ⟨sfF, trF⟩
      obtain ⟨_, htrEq⟩ := execLogged_fuel_det hl hlogB
      refine ⟨ztCountFetchEvents trF, ?_, by rw [htrEq]; exact hlo, by rw [htrEq]; exact hhi⟩
      simp [mkZtCoreInclusiveCallee, ztInsnsCoreCallee, ztInsnsDecodedCallee, hdec, hl]
  · -- insns_det
    intro init writable f1 f2 n1 n2 h1 h2
    simp only [mkZtCoreInclusiveCallee, ztInsnsCoreCallee, ztInsnsDecodedCallee, hdec] at h1 h2
    cases hl1 : execLogged prog f1 (ztRtStateOfAbi init) with
    | none => rw [hl1] at h1; cases h1
    | some q1 =>
      cases hl2 : execLogged prog f2 (ztRtStateOfAbi init) with
      | none => rw [hl2] at h2; cases h2
      | some q2 =>
        rw [hl1] at h1; rw [hl2] at h2
        obtain ⟨_, htr⟩ := execLogged_fuel_det hl1 hl2
        cases h1; cases h2; rw [htr]

/-- Concrete policy using strict `ztSamplePubLabels` (ONLY `rsi` & `rsp` public!) so
`validateOptimizedCt_sound` directly proves `CalleeLeakageContractHolds`! -/
def ztStrictSamplePolicy : ZtFrozenSlotPolicy where
  pinnedSpecId     := "spec:rotl7-shl1/v1"
  pinnedContractId := "contract:rotl7-shl1/v1"
  pinnedAbiId      := "abi:x86_64-sysv-stack32/v1"
  contract         := ztSampleContract
  maxStackBytes    := 32
  observer         := ztSampleObserver
  leakageContract  := ztSampleLeakageContract
  pubLabels        := ztSamplePubLabels
  hashBytes        := ztCanonHashBytes
  baseCoreProg     := some sampleOrigProg
  obsFullPc        := rfl
  obsFullBr        := rfl
  obsFullMem       := rfl
  obsFullCall      := rfl
  obsNameMatch     := rfl
  contractStackOk  := by decide

private theorem ztDecode_sampleOrig :
    ztDecodeCoreProg (ztEncodeCoreProg sampleOrigProg) = some sampleOrigProg := rfl

private theorem ztDecode_sampleMid :
    ztDecodeCoreProg (ztEncodeCoreProg ztSampleMidProg) = some ztSampleMidProg := rfl

private theorem ztDecode_sampleOpt :
    ztDecodeCoreProg (ztEncodeCoreProg sampleOptProg) = some sampleOptProg := rfl

private theorem ztOrig_ct_holds (targetOff : Nat) :
    CalleeLeakageContractHolds ztSampleObserver
      (mkZtCoreInclusiveCallee sampleOrigProg 10 targetOff).callee ztSampleLeakageContract := by
  refine ⟨rfl, ?_⟩
  intro c1 c2 hpub
  have hpi := pubEq_implies_publicInputsAgree hpub
  obtain ⟨sf1, tr1, hl1, _⟩ := execLogged_sampleOrig c1
  obtain ⟨sf2, tr2, hl2, _⟩ := execLogged_sampleOrig c2
  have hm1 := execLogged_fuel_mono (show 10 ≤ 12 by decide) hl1
  have hm2 := execLogged_fuel_mono (show 10 ≤ 12 by decide) hl2
  have htr : tr1 = tr2 := validateOptimizedCt_sound ztSampleOrig_ct_strict hpi hm1 hm2
  simp [ztSampleObserver, mkFullCtObserver, ztSampleCalleeTrace, ztSampleCalleeTraceStrict,
    mkZtCoreInclusiveCallee, ztDecode_sampleOrig, hm1, hm2, htr]

private theorem ztMid_ct_holds (targetOff : Nat) :
    CalleeLeakageContractHolds ztSampleObserver
      (mkZtCoreInclusiveCallee ztSampleMidProg 7 targetOff).callee ztSampleLeakageContract := by
  refine ⟨rfl, ?_⟩
  intro c1 c2 hpub
  have hpi := pubEq_implies_publicInputsAgree hpub
  obtain ⟨sf1, tr1, hl1, _⟩ := execLogged_sampleMid c1
  obtain ⟨sf2, tr2, hl2, _⟩ := execLogged_sampleMid c2
  have hm1 := execLogged_fuel_mono (show 7 ≤ 12 by decide) hl1
  have hm2 := execLogged_fuel_mono (show 7 ≤ 12 by decide) hl2
  have htr : tr1 = tr2 := validateOptimizedCt_sound ztSampleMid_ct_strict hpi hm1 hm2
  simp [ztSampleObserver, mkFullCtObserver, ztSampleCalleeTrace, ztSampleCalleeTraceStrict,
    mkZtCoreInclusiveCallee, ztDecode_sampleMid, hm1, hm2, htr]

private theorem ztOpt_ct_holds (targetOff : Nat) :
    CalleeLeakageContractHolds ztSampleObserver
      (mkZtCoreInclusiveCallee sampleOptProg 6 targetOff).callee ztSampleLeakageContract := by
  refine ⟨rfl, ?_⟩
  intro c1 c2 hpub
  have hpi := pubEq_implies_publicInputsAgree hpub
  obtain ⟨sf1, tr1, hl1, _⟩ := execLogged_sampleOpt c1
  obtain ⟨sf2, tr2, hl2, _⟩ := execLogged_sampleOpt c2
  have hm1 := execLogged_fuel_mono (show 6 ≤ 12 by decide) hl1
  have hm2 := execLogged_fuel_mono (show 6 ≤ 12 by decide) hl2
  have htr : tr1 = tr2 := validateOptimizedCt_sound ztSampleOpt_ct_strict hpi hm1 hm2
  simp [ztSampleObserver, mkFullCtObserver, ztSampleCalleeTrace, ztSampleCalleeTraceStrict,
    mkZtCoreInclusiveCallee, ztDecode_sampleOpt, hm1, hm2, htr]

/-- Initial verified slot state `ztSampleSlot0` (`sampleOrigProg`, `10` insns, `35` bytes,
`provenBound = 10`, `provenStackBytes = 0`). -/
def ztSampleSlot0 : ZtSlotState ztStrictSamplePolicy where
  identity := {
    specId       := ztStrictSamplePolicy.pinnedSpecId
    contractId   := ztStrictSamplePolicy.pinnedContractId
    abiId        := ztStrictSamplePolicy.pinnedAbiId
    artifactHash := ztCanonHashBytes (ztEncodeCoreProg sampleOrigProg)
  }
  targetOff        := 128
  artifactBytes    := ztEncodeCoreProg sampleOrigProg
  provenBound      := 10
  provenStackBytes := 0
  inclusiveCallee  := mkZtCoreInclusiveCallee sampleOrigProg 10 128
  coreProg         := some sampleOrigProg
  optCount         := 0

theorem ztSampleSlot0_valid : ZtSlotInvariant ztStrictSamplePolicy ztSampleSlot0 := by
  refine {
    spec_frozen := rfl
    contract_frozen := rfl
    abi_frozen := rfl
    hash_bound := rfl
    bytes_bound := rfl
    targetOff_bound := rfl
    contract_match := rfl
    inclusive_iface := mkZtCoreInclusiveCallee_iface sampleOrigProg 10 128 (Nat.le_refl _)
      ztDecode_sampleOrig execLogged_sampleOrig
    bound_sound := fun _ _ _ _ _ => Nat.le_refl 10
    stack_le_max := by decide
    peak_stack_bound := fun init wr f pk hpk => by
      simp only [ztSampleSlot0, mkZtCoreInclusiveCallee, ztPeakStackCoreCallee,
        ztPeakStackDecodedCallee, ztDecode_sampleOrig] at hpk
      cases hl : execLogged sampleOrigProg f (ztRtStateOfAbi init) with
      | none => rw [hl] at hpk; cases hpk
      | some _ => rw [hl] at hpk; cases hpk; exact Nat.le_refl 0
    ct_holds := ztOrig_ct_holds 128
    core_prog_valid := fun baseP hbase => by
      injection hbase with hbase; subst hbase
      refine ⟨sampleOrigProg, rfl, rfl, ztOrigProg_layout, ztSampleOrig_ct_strict, by decide, ?_⟩
      intro f s0 sf hpc0 hh0 hf0 hex
      exact replayTrace_sound (trace := []) rfl (fun _ h => by cases h) hpc0 hh0 hf0 hex
  }

/-- Wave 1 verified rewrite witness (`ruleShiftOrToRol .rax .r10 7`: `10 -> 7` insns, `35 -> 25` B). -/
def ztWave1Witness : ZtRewriteWitness ztStrictSamplePolicy where
  steps := ztWave1Trace
  all_rules_sound := by
    intro step hmem
    rcases List.mem_singleton.mp hmem with rfl
    exact ruleShiftOrToRol_sound .rax .r10 7 (by decide) (by decide) (by decide)
  boundBytes := ztEncodeCoreProg ztSampleMidProg
  targetOff := 128
  provenBound := 7
  provenStackBytes := 0
  inclusiveCallee := mkZtCoreInclusiveCallee ztSampleMidProg 7 128
  bytes_eq := rfl
  targetOff_eq := rfl
  contract_eq := rfl
  inclusive_iface := mkZtCoreInclusiveCallee_iface ztSampleMidProg 7 128 (by decide)
    ztDecode_sampleMid execLogged_sampleMid
  bound_sound := fun _ _ _ _ _ => Nat.le_refl 7
  peak_stack_sound := fun init wr f pk hpk => by
    simp only [mkZtCoreInclusiveCallee, ztPeakStackCoreCallee, ztPeakStackDecodedCallee,
      ztDecode_sampleMid] at hpk
    cases hl : execLogged ztSampleMidProg f (ztRtStateOfAbi init) with
    | none => rw [hl] at hpk; cases hpk
    | some _ => rw [hl] at hpk; cases hpk; exact Nat.le_refl 0
  ct_holds := ztMid_ct_holds 128

/-- Wave 1 untrusted proposal delivering `ztSampleMidProg` (`7` insns, `25` B). -/
def ztWave1Proposal : ZtUntrustedProposal ztStrictSamplePolicy where
  producerLabel := "remote-ai-superopt-peer-1"
  claimedId := {
    specId       := ztStrictSamplePolicy.pinnedSpecId
    contractId   := ztStrictSamplePolicy.pinnedContractId
    abiId        := ztStrictSamplePolicy.pinnedAbiId
    artifactHash := ztCanonHashBytes (ztEncodeCoreProg ztSampleMidProg)
  }
  candidateBytes := ztEncodeCoreProg ztSampleMidProg
  claimedBound := 7
  claimedStackBytes := 0
  candidateCoreProg := some ztSampleMidProg
  producerSelfAttested := true
  proofPayload := .rewrite ztWave1Witness

/-- Wave 2 verified rewrite witness (`ruleShiftByOneCompact` + `ruleAddZeroElim`: `7 -> 6` insns,
`25 -> 20` B). -/
def ztWave2Witness : ZtRewriteWitness ztStrictSamplePolicy where
  steps := ztWave2Trace
  all_rules_sound := by
    intro step hmem
    simp only [ztWave2Trace, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ruleShiftByOneCompact_sound .rax
    · exact ruleAddZeroElim_sound .rax
  boundBytes := ztEncodeCoreProg sampleOptProg
  targetOff := 128
  provenBound := 6
  provenStackBytes := 0
  inclusiveCallee := mkZtCoreInclusiveCallee sampleOptProg 6 128
  bytes_eq := rfl
  targetOff_eq := rfl
  contract_eq := rfl
  inclusive_iface := mkZtCoreInclusiveCallee_iface sampleOptProg 6 128 (by decide)
    ztDecode_sampleOpt execLogged_sampleOpt
  bound_sound := fun _ _ _ _ _ => Nat.le_refl 6
  peak_stack_sound := fun init wr f pk hpk => by
    simp only [mkZtCoreInclusiveCallee, ztPeakStackCoreCallee, ztPeakStackDecodedCallee,
      ztDecode_sampleOpt] at hpk
    cases hl : execLogged sampleOptProg f (ztRtStateOfAbi init) with
    | none => rw [hl] at hpk; cases hpk
    | some _ => rw [hl] at hpk; cases hpk; exact Nat.le_refl 0
  ct_holds := ztOpt_ct_holds 128

/-- Wave 2 untrusted proposal delivering `sampleOptProg` (`6` insns, `20` B). -/
def ztWave2Proposal : ZtUntrustedProposal ztStrictSamplePolicy where
  producerLabel := "remote-ai-superopt-peer-2"
  claimedId := {
    specId       := ztStrictSamplePolicy.pinnedSpecId
    contractId   := ztStrictSamplePolicy.pinnedContractId
    abiId        := ztStrictSamplePolicy.pinnedAbiId
    artifactHash := ztCanonHashBytes (ztEncodeCoreProg sampleOptProg)
  }
  candidateBytes := ztEncodeCoreProg sampleOptProg
  claimedBound := 6
  claimedStackBytes := 0
  candidateCoreProg := some sampleOptProg
  producerSelfAttested := true
  proofPayload := .rewrite ztWave2Witness

/-- Concrete intermediate and final slot states for the 2-wave sequence. -/
def ztSampleSlot1 : ZtSlotState ztStrictSamplePolicy :=
  ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztWave1Proposal

def ztSampleSlot2 : ZtSlotState ztStrictSamplePolicy :=
  ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztWave2Proposal

/-- Concrete eligible candidates for Wave 1 and Wave 2 (factored for tiny 8 MiB-safe proofs). -/
private def ztWave1Cand : ZtEligibleCandidate ztStrictSamplePolicy where
  artifactBytes   := ztEncodeCoreProg ztSampleMidProg
  artifactHash    := ztCanonHashBytes (ztEncodeCoreProg ztSampleMidProg)
  targetOff       := 128
  admittedBound   := 7
  admittedStack   := 0
  inclusiveCallee := mkZtCoreInclusiveCallee ztSampleMidProg 7 128
  nextCoreProg    := some ztSampleMidProg

private def ztWave2Cand : ZtEligibleCandidate ztStrictSamplePolicy where
  artifactBytes   := ztEncodeCoreProg sampleOptProg
  artifactHash    := ztCanonHashBytes (ztEncodeCoreProg sampleOptProg)
  targetOff       := 128
  admittedBound   := 6
  admittedStack   := 0
  inclusiveCallee := mkZtCoreInclusiveCallee sampleOptProg 6 128
  nextCoreProg    := some sampleOptProg

private theorem ztWave1_resNonReg : resourceNonRegression sampleOrigProg ztSampleMidProg = true := rfl
private theorem ztWave2_resNonReg : resourceNonRegression ztSampleMidProg sampleOptProg = true := rfl
private theorem ztOptProg_layout : validateLayout sampleOptProg = true := rfl
private theorem ztMidProg_len : ztSampleMidProg.length = 7 := rfl
private theorem ztOptProg_len : sampleOptProg.length = 6 := rfl

/-- Generic clean constructor lemma for `ztCheckEligibility` on the rewrite path (never unfolds
the dependent `policy` parameter, keeping 8 MiB `nanoda_bin` proof terms tiny!). -/
private theorem ztCheckEligibility_rewrite_ok
    {policy : ZtFrozenSlotPolicy} {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    {w : ZtRewriteWitness policy} {curP optP : List CoreInsn}
    (hid : (p.claimedId.specId == policy.pinnedSpecId &&
            p.claimedId.contractId == policy.pinnedContractId &&
            p.claimedId.abiId == policy.pinnedAbiId) = true)
    (hhash : (policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) = true)
    (hstk : p.claimedStackBytes ≤ policy.maxStackBytes)
    (hpp : p.proofPayload = .rewrite w)
    (hsc : s.coreProg = some curP)
    (hpc : p.candidateCoreProg = some optP)
    (hct : validateOptimizedCt optP policy.pubLabels = true)
    (hlay : validateLayout optP = true)
    (hrep : replayTrace curP w.steps = some optP)
    (hres : resourceNonRegression curP optP = true)
    (henc : p.candidateBytes = ztEncodeCoreProg optP)
    (hbytes : p.candidateBytes = w.boundBytes)
    (htgt : w.targetOff = s.targetOff)
    (hstkW : w.provenStackBytes ≤ p.claimedStackBytes)
    (hbndW : w.provenBound ≤ p.claimedBound)
    (hlenW : optP.length ≤ p.claimedBound) :
    ztCheckEligibility policy s p =
      .ok { artifactBytes   := p.candidateBytes
            artifactHash    := p.claimedId.artifactHash
            targetOff       := w.targetOff
            admittedBound   := p.claimedBound
            admittedStack   := p.claimedStackBytes
            inclusiveCallee := w.inclusiveCallee
            nextCoreProg    := some optP } := by
  unfold ztCheckEligibility
  have hbw : ztEncodeCoreProg optP = w.boundBytes := henc.symm.trans hbytes
  rw [hid, hhash]
  simp only [decide_eq_true hstk, hpp, hsc, hpc, hct, hlay, hrep, hres, henc, hbw, htgt,
    decide_eq_true hstkW, decide_eq_true hbndW, decide_eq_true hlenW,
    beq_self_eq_true, Bool.and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem ztCheckEligibility_none_ct_err
    {policy : ZtFrozenSlotPolicy} {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    {candP : List CoreInsn}
    (hid : (p.claimedId.specId == policy.pinnedSpecId &&
            p.claimedId.contractId == policy.pinnedContractId &&
            p.claimedId.abiId == policy.pinnedAbiId) = true)
    (hhash : (policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) = true)
    (hstk : p.claimedStackBytes ≤ policy.maxStackBytes)
    (hpp : p.proofPayload = .none)
    (hpc : p.candidateCoreProg = some candP)
    (hct : validateOptimizedCt candP policy.pubLabels = false) :
    ztCheckEligibility policy s p = .error .ctValidationFailed := by
  unfold ztCheckEligibility
  simp only [hid, hhash, decide_eq_true hstk, hpp, hpc, hct,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem ztCheckEligibility_stack_err
    {policy : ZtFrozenSlotPolicy} {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    (hid : (p.claimedId.specId == policy.pinnedSpecId &&
            p.claimedId.contractId == policy.pinnedContractId &&
            p.claimedId.abiId == policy.pinnedAbiId) = true)
    (hhash : (policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) = true)
    (hstk : ¬ (p.claimedStackBytes ≤ policy.maxStackBytes)) :
    ztCheckEligibility policy s p = .error .stackBudgetExceeded := by
  unfold ztCheckEligibility
  simp only [hid, hhash, decide_eq_false hstk,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem ztCheckEligibility_rewrite_byteTamper_err
    {policy : ZtFrozenSlotPolicy} {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    {w : ZtRewriteWitness policy} {curP optP : List CoreInsn}
    (hid : (p.claimedId.specId == policy.pinnedSpecId &&
            p.claimedId.contractId == policy.pinnedContractId &&
            p.claimedId.abiId == policy.pinnedAbiId) = true)
    (hhash : (policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) = true)
    (hstk : p.claimedStackBytes ≤ policy.maxStackBytes)
    (hpp : p.proofPayload = .rewrite w)
    (hsc : s.coreProg = some curP)
    (hpc : p.candidateCoreProg = some optP)
    (hct : validateOptimizedCt optP policy.pubLabels = true)
    (hlay : validateLayout optP = true)
    (hrep : replayTrace curP w.steps = some optP)
    (hres : resourceNonRegression curP optP = true)
    (henc : (p.candidateBytes == ztEncodeCoreProg optP) = false) :
    ztCheckEligibility policy s p = .error .byteTamper := by
  unfold ztCheckEligibility
  simp only [hid, hhash, decide_eq_true hstk, hpp, hsc, hpc, hct, hlay, hrep, hres, henc,
    beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem ztCheckEligibility_rewrite_fakeBound_err
    {policy : ZtFrozenSlotPolicy} {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    {w : ZtRewriteWitness policy} {curP optP : List CoreInsn}
    (hid : (p.claimedId.specId == policy.pinnedSpecId &&
            p.claimedId.contractId == policy.pinnedContractId &&
            p.claimedId.abiId == policy.pinnedAbiId) = true)
    (hhash : (policy.hashBytes p.candidateBytes == p.claimedId.artifactHash) = true)
    (hstk : p.claimedStackBytes ≤ policy.maxStackBytes)
    (hpp : p.proofPayload = .rewrite w)
    (hsc : s.coreProg = some curP)
    (hpc : p.candidateCoreProg = some optP)
    (hct : validateOptimizedCt optP policy.pubLabels = true)
    (hlay : validateLayout optP = true)
    (hrep : replayTrace curP w.steps = some optP)
    (hres : resourceNonRegression curP optP = true)
    (henc : p.candidateBytes = ztEncodeCoreProg optP)
    (hbytes : p.candidateBytes = w.boundBytes)
    (htgt : w.targetOff = s.targetOff)
    (hstkW : w.provenStackBytes ≤ p.claimedStackBytes)
    (hbndBad : ¬ (w.provenBound ≤ p.claimedBound ∧ optP.length ≤ p.claimedBound)) :
    ztCheckEligibility policy s p = .error .fakeBoundClaim := by
  unfold ztCheckEligibility
  have hdecBad : decide (w.provenBound ≤ p.claimedBound && optP.length ≤ p.claimedBound) = false := by
    cases hd : decide (w.provenBound ≤ p.claimedBound && optP.length ≤ p.claimedBound) with
    | false => rfl
    | true =>
      exfalso; apply hbndBad
      have hpair := of_decide_eq_true hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
      exact hpair
  have hbw : ztEncodeCoreProg optP = w.boundBytes := henc.symm.trans hbytes
  rw [hid, hhash]
  simp only [decide_eq_true hstk, hpp, hsc, hpc, hct, hlay, hrep, hres, henc, hbw, htgt,
    decide_eq_true hstkW, hdecBad, beq_self_eq_true, decide_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem ztWave1_elig :
    ztCheckEligibility ztStrictSamplePolicy ztSampleSlot0 ztWave1Proposal = .ok ztWave1Cand :=
  ztCheckEligibility_rewrite_ok (w := ztWave1Witness) rfl (beq_self_eq_true _) (by decide) rfl rfl rfl
    ztSampleMid_ct_strict ztMidProg_layout ztWave1_replay ztWave1_resNonReg
    rfl rfl rfl (Nat.le_refl 0) (Nat.le_refl 7) (by decide)

private theorem ztSampleSlot1_eq :
    ztSampleSlot1 = ztBindSlot ztStrictSamplePolicy ztSampleSlot0 ztWave1Cand := by
  unfold ztSampleSlot1 ztAutoOptNext ztAutoOptStep
  rw [ztWave1_elig]
  rfl

private theorem ztWave1_accepted :
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztWave1Proposal =
      .accepted ztSampleSlot1 := by
  rw [ztSampleSlot1_eq]
  unfold ztAutoOptStep
  rw [ztWave1_elig]
  rfl

private theorem ztWave2_elig :
    ztCheckEligibility ztStrictSamplePolicy ztSampleSlot1 ztWave2Proposal = .ok ztWave2Cand :=
  ztCheckEligibility_rewrite_ok (w := ztWave2Witness) rfl (beq_self_eq_true _) (by decide) rfl
    (by rw [ztSampleSlot1_eq]; rfl) rfl
    ztSampleOpt_ct_strict ztOptProg_layout ztWave2_replay ztWave2_resNonReg
    rfl rfl (by rw [ztSampleSlot1_eq]; rfl) (Nat.le_refl 0) (Nat.le_refl 6) (by decide)

private theorem ztSampleSlot2_eq :
    ztSampleSlot2 = ztBindSlot ztStrictSamplePolicy ztSampleSlot1 ztWave2Cand := by
  unfold ztSampleSlot2 ztAutoOptNext ztAutoOptStep
  rw [ztWave2_elig, ztSampleSlot1_eq]
  rfl

private theorem ztWave2_accepted :
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztWave2Proposal =
      .accepted ztSampleSlot2 := by
  rw [ztSampleSlot2_eq]
  unfold ztAutoOptStep
  rw [ztWave2_elig]
  have hpb1 : ztSampleSlot1.provenBound = 7 := by rw [ztSampleSlot1_eq]; rfl
  simp [ztCheckPreference, ztWave2Cand, hpb1]

/-- **Concrete Positive Auto-Optimization Sequence (`zt_concrete_rewrite_auto_opt_sequence`):**
Applies ALL THREE real proved length-changing rules from `NobleRewriteTrace.lean`
(`ruleShiftOrToRol`, `ruleShiftByOneCompact`, `ruleAddZeroElim`) across two consecutive
zero-trust auto-optimization steps (`ztSampleSlot0 -> ztSampleSlot1 -> ztSampleSlot2`):
- Instruction count strictly drops: `10 -> 7 -> 6`,
- Exact encoded byte length strictly drops: `35 B -> 25 B -> 20 B`,
- Proven inclusive bound strictly drops: `10 -> 7 -> 6`,
- Both accepted steps preserve `ZtSlotInvariant`, exact frozen spec `ztSampleSpecRet`,
  and `validateOptimizedCt = true`! -/
theorem zt_concrete_rewrite_auto_opt_sequence :
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztWave1Proposal = .accepted ztSampleSlot1 ∧
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztWave2Proposal = .accepted ztSampleSlot2 ∧
    ZtSlotInvariant ztStrictSamplePolicy ztSampleSlot1 ∧
    ZtSlotInvariant ztStrictSamplePolicy ztSampleSlot2 ∧
    ztSampleSlot2.provenBound < ztSampleSlot1.provenBound ∧
    ztSampleSlot1.provenBound < ztSampleSlot0.provenBound ∧
    ztSampleSlot2.artifactBytes.length < ztSampleSlot1.artifactBytes.length ∧
    ztSampleSlot1.artifactBytes.length < ztSampleSlot0.artifactBytes.length ∧
    ztSampleSlot0.artifactBytes.length = 35 ∧
    ztSampleSlot1.artifactBytes.length = 25 ∧
    ztSampleSlot2.artifactBytes.length = 20 ∧
    validateOptimizedCt ztSampleMidProg ztSamplePubLabels = true ∧
    validateOptimizedCt sampleOptProg ztSamplePubLabels = true := by
  have h1 := ztWave1_accepted
  have h2 := ztWave2_accepted
  have hinv1 := (auto_opt_step_preserves_invariant ztSampleSlot0_valid h1).1
  have hinv2 := (auto_opt_step_preserves_invariant hinv1 h2).1
  have hpb1 : ztSampleSlot1.provenBound = 7 := by rw [ztSampleSlot1_eq]; rfl
  have hpb2 : ztSampleSlot2.provenBound = 6 := by rw [ztSampleSlot2_eq]; rfl
  have hb1 : ztSampleSlot1.artifactBytes = ztEncodeCoreProg ztSampleMidProg := by
    rw [ztSampleSlot1_eq]; rfl
  have hb2 : ztSampleSlot2.artifactBytes = ztEncodeCoreProg sampleOptProg := by
    rw [ztSampleSlot2_eq]; rfl
  have hlen0 : ztSampleSlot0.artifactBytes.length = 35 := by
    change (ztEncodeCoreProg sampleOrigProg).length = 35
    rw [ztEncodeCoreProg_length_eq_programByteLen]; rfl
  have hlen1 : ztSampleSlot1.artifactBytes.length = 25 := by
    rw [hb1, ztEncodeCoreProg_length_eq_programByteLen]; rfl
  have hlen2 : ztSampleSlot2.artifactBytes.length = 20 := by
    rw [hb2, ztEncodeCoreProg_length_eq_programByteLen]; rfl
  refine ⟨h1, h2, hinv1, hinv2,
    by rw [hpb2, hpb1]; decide,
    by rw [hpb1]; decide,
    by rw [hlen2, hlen1]; decide,
    by rw [hlen1, hlen0]; decide,
    hlen0, hlen1, hlen2,
    ztSampleMid_ct_strict, ztSampleOpt_ct_strict⟩

/-! ### 4 Fail-Closed Zero-Trust Adversarial Counterexamples -/

/-- Adversarial Proposal 1: Secret-dependent "faster" branch rewrite (`if rdi == 0 then 0 else ...`)
claiming `claimedBound = 4 < 6` with `producerSelfAttested = true`! -/
def ztAdvSecretBranchProg : List CoreInsn :=
  [ .testSelf .rdi,
    .jcc .eq 3,
    .rolImm .rax 7,
    .ret ]

def ztAdvSecretBranchProposal : ZtUntrustedProposal ztStrictSamplePolicy where
  producerLabel := "adversarial-ct-bypass-optimizer"
  claimedId := {
    specId       := ztStrictSamplePolicy.pinnedSpecId
    contractId   := ztStrictSamplePolicy.pinnedContractId
    abiId        := ztStrictSamplePolicy.pinnedAbiId
    artifactHash := ztCanonHashBytes (ztEncodeCoreProg ztAdvSecretBranchProg)
  }
  candidateBytes := ztEncodeCoreProg ztAdvSecretBranchProg
  claimedBound := 4
  claimedStackBytes := 0
  candidateCoreProg := some ztAdvSecretBranchProg
  producerSelfAttested := true
  proofPayload := .none

/-- **Adversarial Counterexample 1 (`neg_zt_secret_branch_rejected`):**
A secret-dependent "faster" branch rewrite (`claimedBound = 4 < 6`, `producerSelfAttested = true`):
1. Fails `validateOptimizedCt` (`= false`),
2. Is rejected fail-closed by `ztAutoOptStep` with `.rejected .ctValidationFailed ztSampleSlot2`,
   preserving `ztSampleSlot2` unchanged, AND
3. Exhibits a concrete leaky-branch callee refuting `CalleeLeakageContractHolds` (two public-equivalent
   runs `rdi = 0` vs `rdi = 1` with differing branch observations via `neg_leaky_callee_witness_fails_contract`)! -/
theorem neg_zt_secret_branch_rejected (lc : RALinkedCallee) :
    validateOptimizedCt ztAdvSecretBranchProg ztSamplePubLabels = false ∧
    validateOptimizedCt secretBranchOptProg secretRdiLabels = false ∧
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot2 ztAdvSecretBranchProposal =
      .rejected .ctValidationFailed ztSampleSlot2 ∧
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot2 ztAdvSecretBranchProposal =
      ztSampleSlot2 ∧
    ¬ CalleeLeakageContractHolds negLeakyObserver lc negLeakyBranchCalleeContract := by
  have hct1 : validateOptimizedCt ztAdvSecretBranchProg ztSamplePubLabels = false := rfl
  have hct2 : validateOptimizedCt secretBranchOptProg secretRdiLabels = false := rfl
  have helig : ztCheckEligibility ztStrictSamplePolicy ztSampleSlot2 ztAdvSecretBranchProposal =
      .error .ctValidationFailed :=
    ztCheckEligibility_none_ct_err rfl (beq_self_eq_true _) (by decide) rfl rfl hct1
  have hstep : ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot2 ztAdvSecretBranchProposal =
      .rejected .ctValidationFailed ztSampleSlot2 := by
    unfold ztAutoOptStep; rw [helig]
  exact ⟨hct1, hct2, hstep, (ztAutoOptStep_rejected_unchanged hstep).2,
    neg_leaky_callee_witness_fails_contract lc⟩

/-- Adversarial Proposal 2: Takes the genuine verified `ztWave2Witness` (`provenBound = 6`)
and forges a fake smaller claimed bound `claimedBound = 2 < 6`! -/
def ztAdvFakeBoundProposal : ZtUntrustedProposal ztStrictSamplePolicy :=
  ztAdversarialForgeBound 2 ztWave2Proposal

/-- **Adversarial Counterexample 2 (`neg_zt_fake_bound_rejected`):**
Forging a smaller step bound (`claimedBound = 2`) without a matching proof:
1. Is rejected fail-closed by `ztAutoOptStep` with `.rejected .fakeBoundClaim ztSampleSlot1`,
   preserving `ztSampleSlot1` unchanged, AND
2. Mathematically refutes ANY `InclusiveCalleeInterface` claiming `inclusiveBoundFn ≤ 2` for
   `sampleOptProg`, because concrete execution on `(rdi = 1, rsi = 1)` executes **6** native
   instructions (`¬ (6 ≤ 2)`)! -/
theorem neg_zt_fake_bound_rejected :
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvFakeBoundProposal =
      .rejected .fakeBoundClaim ztSampleSlot1 ∧
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvFakeBoundProposal =
      ztSampleSlot1 ∧
    ¬ (∃ (ic : InclusiveCallee),
        ic.callee = (mkZtCoreInclusiveCallee sampleOptProg 6 128).callee ∧
        ic.inclusiveInsnsFn = ztInsnsCoreCallee sampleOptProg ∧
        InclusiveCalleeInterface ic ∧
        ∀ a0 a1 a2 a3 m, ic.inclusiveBoundFn a0 a1 a2 a3 m ≤ 2) := by
  have hstep : ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvFakeBoundProposal =
      .rejected .fakeBoundClaim ztSampleSlot1 := by
    have helig : ztCheckEligibility ztStrictSamplePolicy ztSampleSlot1 ztAdvFakeBoundProposal =
        .error .fakeBoundClaim :=
      ztCheckEligibility_rewrite_fakeBound_err rfl (beq_self_eq_true _) (by decide) rfl
        (by rw [ztSampleSlot1_eq]; rfl) rfl
        ztSampleOpt_ct_strict ztOptProg_layout ztWave2_replay ztWave2_resNonReg
        rfl rfl (by rw [ztSampleSlot1_eq]; rfl) (Nat.le_refl 0) (by decide)
    unfold ztAutoOptStep
    rw [helig]
  refine ⟨hstep, (ztAutoOptStep_rejected_unchanged hstep).2, ?_⟩
  rintro ⟨ic, hcal, hins, hiface, hle2⟩
  let init : MemAbiInitState :=
    { rdi := 1#64, rsi := 1#64, rdx := 0#64, rcx := 0#64,
      rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
      r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      rsp0 := 0x8008#64, retAddr := 0x100#64, mem0 := fun _ => 0, readable := [] }
  have halign : init.rsp0.toNat % 16 = 8 := by decide
  have hdisj : StackMemDisjoint init.rsp0 ic.callee.contract.calleeStackBytes init.readable [] := by
    rw [hcal]
    refine ⟨by decide, Nat.zero_le _, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    unfold NobleMemSem.noWrapB X86_64CallLinkSem.stackRange
    decide
  have hpre : ic.callee.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable [] := by
    rw [hcal]; trivial
  obtain ⟨sf, tr, hlog6, _⟩ := execLogged_sampleOpt init
  have hex : ic.callee.execFn ic.callee.calleeBytes [] 6 init = some
      { rax := sf.regs .rax, rbx := sf.regs .rbx, rbp := sf.regs .rbp,
        r12 := sf.regs .r12, r13 := sf.regs .r13, r14 := sf.regs .r14, r15 := sf.regs .r15,
        rsp := sf.regs .rsp + 8#64, retPc := init.retAddr,
        flags := { zf := none, sf := none, of := none, cf := none }, mem := sf.mem } := by
    rw [hcal]; simp [mkZtCoreInclusiveCallee, ztExecCoreCallee, ztExecDecodedCallee,
      ztDecode_sampleOpt, hlog6]
  obtain ⟨cInsns, hobs, _, hcLe⟩ := hiface.bound_sound init [] 6 _ halign hdisj hpre hex
  have hobs6 : ic.inclusiveInsnsFn ic.callee.calleeBytes [] 6 init = some 6 := by
    rw [hins, hcal]; rfl
  rw [hobs6] at hobs
  injection hobs with h6
  have hbound2 := hle2 init.rdi init.rsi init.rdx init.rcx init.mem0
  omega

/-- Adversarial Proposal 3: 1-bit tamper on byte 0 of `ztWave2Proposal`'s candidate bytes
(preserving exact 20-byte length AND recomputing `artifactHash`!). -/
def ztAdvByteTamperProposal : ZtUntrustedProposal ztStrictSamplePolicy :=
  ztAdversarialTamperProposal ztWave2Proposal

/-- **Adversarial Counterexample 3 (`neg_zt_byte_tamper_rejected`):**
Flipping 1 bit in candidate native bytes (even with recomputed `artifactHash` and
`producerSelfAttested = true`!):
1. Preserves exact byte length (`20 B = 20 B`) while differing from the verified bytes,
2. Is rejected fail-closed by `ztAutoOptStep` with `.rejected .byteTamper ztSampleSlot1`,
   preserving `ztSampleSlot1` unchanged, AND
3. On the `NobleModelMigrations` bridged callee (`clCalleeBytes` vs 1-bit tampered
   `clCalleeBytesTampered`), `execClBridgedCallee` and `peakStackClBridgedCallee` BOTH fail
   closed (`none`) for ALL `writable`, `fuel`, `init` (`neg_cl_bridged_callee_byte_tamper_rejected`)! -/
theorem neg_zt_byte_tamper_rejected
    (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) :
    ztAdvByteTamperProposal.candidateBytes ≠ ztWave2Proposal.candidateBytes ∧
    ztAdvByteTamperProposal.candidateBytes.length = ztWave2Proposal.candidateBytes.length ∧
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvByteTamperProposal =
      .rejected .byteTamper ztSampleSlot1 ∧
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvByteTamperProposal =
      ztSampleSlot1 ∧
    clCalleeBytesTampered ≠ clCalleeBytes ∧
    execClBridgedCallee clCalleeBytesTampered writable fuel init = none ∧
    peakStackClBridgedCallee clCalleeBytesTampered writable fuel init = none := by
  have hne : ztAdvByteTamperProposal.candidateBytes ≠ ztWave2Proposal.candidateBytes :=
    ztTamperFirstBit_ne (bs := ztEncodeCoreProg sampleOptProg) (by decide)
  have hlen : ztAdvByteTamperProposal.candidateBytes.length = ztWave2Proposal.candidateBytes.length :=
    ztTamperFirstBit_length (bs := ztEncodeCoreProg sampleOptProg) (by decide)
  have hbeqFalse : (ztTamperFirstBit (ztEncodeCoreProg sampleOptProg) == ztEncodeCoreProg sampleOptProg) = false :=
    beq_eq_false_iff_ne.mpr hne
  have hstep : ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvByteTamperProposal =
      .rejected .byteTamper ztSampleSlot1 := by
    have helig : ztCheckEligibility ztStrictSamplePolicy ztSampleSlot1 ztAdvByteTamperProposal =
        .error .byteTamper :=
      ztCheckEligibility_rewrite_byteTamper_err rfl (beq_self_eq_true _) (by decide) rfl
        (by rw [ztSampleSlot1_eq]; rfl) rfl
        ztSampleOpt_ct_strict ztOptProg_layout ztWave2_replay ztWave2_resNonReg hbeqFalse
    unfold ztAutoOptStep
    rw [helig]
  obtain ⟨hclNe, _, hclExec, hclPeak⟩ := neg_cl_bridged_callee_byte_tamper_rejected writable fuel init
  exact ⟨hne, hlen, hstep, (ztAutoOptStep_rejected_unchanged hstep).2, hclNe, hclExec, hclPeak⟩

/-- **Adversarial Counterexample 3B (`neg_zt_rewrite_encoding_mismatch_rejected`):**
Even when an attacker supplies a matching witness `w` with `p.candidateBytes = w.boundBytes`
and valid `artifactHash`, ANY `.rewrite` proposal whose `candidateBytes` differs from the
canonical encoding `ztEncodeCoreProg optP` of the replayed program `optP` is REJECTED fail-closed
by `ztCheckEligibility` with `.rejected .byteTamper`! -/
theorem neg_zt_rewrite_encoding_mismatch_rejected
    {policy : ZtFrozenSlotPolicy} {mode : ZtOptMode}
    {s : ZtSlotState policy} {p : ZtUntrustedProposal policy}
    {w : ZtRewriteWitness policy} {curP optP : List CoreInsn}
    (hpp : p.proofPayload = .rewrite w)
    (hsc : s.coreProg = some curP)
    (hpc : p.candidateCoreProg = some optP)
    (hne : p.candidateBytes ≠ ztEncodeCoreProg optP) :
    (∃ r : ZtRejectionReason, ztAutoOptStep policy mode s p = .rejected r s) ∧
    ztAutoOptNext policy mode s p = s :=
  zero_trust_adversarial_safety policy mode s p
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, hpp, Or.inr (Or.inr ⟨curP, optP, hsc, hpc,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hne))))⟩)⟩))))))))

/-- Adversarial Proposal 4: Lower-step candidate (`claimedBound = 3 < 6`, `producerSelfAttested = true`)
requiring `64 B` stack against `ztStrictSamplePolicy.maxStackBytes = 32 B`! -/
def ztAdvStackOverflowProposal : ZtUntrustedProposal ztStrictSamplePolicy where
  producerLabel := "fast-but-stack-bloated-optimizer"
  claimedId := {
    specId       := ztStrictSamplePolicy.pinnedSpecId
    contractId   := ztStrictSamplePolicy.pinnedContractId
    abiId        := ztStrictSamplePolicy.pinnedAbiId
    artifactHash := ztCanonHashBytes (ztEncodeCoreProg sampleOptProg)
  }
  candidateBytes := ztEncodeCoreProg sampleOptProg
  claimedBound := 3
  claimedStackBytes := 64
  candidateCoreProg := some sampleOptProg
  producerSelfAttested := true
  proofPayload := .rewrite ztWave2Witness

/-- **Adversarial Counterexample 4 (`neg_zt_stack_budget_exceeded_rejected`):**
A lower-step candidate (`claimedBound = 3 < 6`) requiring `64 B > 32 B` stack is rejected
at Stage 1 (`Eligibility`) BEFORE Stage 2 (`Preference`) with `.rejected .stackBudgetExceeded`,
preserving `ztSampleSlot2` unchanged — proving lower step bound NEVER overrides stack safety! -/
theorem neg_zt_stack_budget_exceeded_rejected :
    ztAdvStackOverflowProposal.claimedBound < ztSampleSlot2.provenBound ∧
    ztStrictSamplePolicy.maxStackBytes < ztAdvStackOverflowProposal.claimedStackBytes ∧
    ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot2 ztAdvStackOverflowProposal =
      .rejected .stackBudgetExceeded ztSampleSlot2 ∧
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot2 ztAdvStackOverflowProposal =
      ztSampleSlot2 := by
  have hpb2 : ztSampleSlot2.provenBound = 6 := by rw [ztSampleSlot2_eq]; rfl
  have helig : ztCheckEligibility ztStrictSamplePolicy ztSampleSlot2 ztAdvStackOverflowProposal =
      .error .stackBudgetExceeded :=
    ztCheckEligibility_stack_err rfl (beq_self_eq_true _) (by decide)
  have hstep : ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot2 ztAdvStackOverflowProposal =
      .rejected .stackBudgetExceeded ztSampleSlot2 := by
    unfold ztAutoOptStep; rw [helig]
  exact ⟨by rw [hpb2]; decide, by decide, hstep, (ztAutoOptStep_rejected_unchanged hstep).2⟩

/-! ### Constructive `NobleRegionBridge` Direct-Refinement Provenance Witness -/

/-- Concrete `ZtRegionBridgeProvenance` for `NobleRegionBridge.inst3CalleeBytes` (`inst3CalleeLayout`),
proving that direct `NobleRegionBridge` / `NobleRegionMachine` bridged artifacts inhabit
`ZtDirectWitness` constructively! -/
def ztBridgeInst3Provenance : ZtRegionBridgeProvenance inst3CalleeBytes where
  layout   := inst3CalleeLayout
  depthOf  := fun _ => 0
  inBridge := NobleRegionBridge.inst3_callee_in_bridge_class.1
  flagLive := NobleRegionBridge.inst3_callee_in_bridge_class.2

/-- Mixed 6-proposal zero-trust stream combining BOTH valid length-changing optimizations AND
ALL 4 adversarial attacks (secret branch, fake bound, 1-bit byte tamper, stack overflow)
interleaved in one live channel delivery! -/
def ztMixedAdversarialStream : List (ZtUntrustedProposal ztStrictSamplePolicy) :=
  [ ztWave1Proposal,
    ztAdvSecretBranchProposal,
    ztAdvFakeBoundProposal,
    ztAdvByteTamperProposal,
    ztAdvStackOverflowProposal,
    ztWave2Proposal ]

private theorem zt_mixed_adv1_unchanged :
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvSecretBranchProposal =
      ztSampleSlot1 := by
  have helig : ztCheckEligibility ztStrictSamplePolicy ztSampleSlot1 ztAdvSecretBranchProposal =
      .error .ctValidationFailed :=
    ztCheckEligibility_none_ct_err rfl (beq_self_eq_true _) (by decide) rfl rfl rfl
  have hs : ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvSecretBranchProposal =
      .rejected .ctValidationFailed ztSampleSlot1 := by
    unfold ztAutoOptStep; rw [helig]
  exact (ztAutoOptStep_rejected_unchanged hs).2

private theorem zt_mixed_adv4_unchanged :
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvStackOverflowProposal =
      ztSampleSlot1 := by
  have helig : ztCheckEligibility ztStrictSamplePolicy ztSampleSlot1 ztAdvStackOverflowProposal =
      .error .stackBudgetExceeded :=
    ztCheckEligibility_stack_err rfl (beq_self_eq_true _) (by decide)
  have hs : ztAutoOptStep ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvStackOverflowProposal =
      .rejected .stackBudgetExceeded ztSampleSlot1 := by
    unfold ztAutoOptStep; rw [helig]
  exact (ztAutoOptStep_rejected_unchanged hs).2

private theorem ztAutoOptTrace_cons {policy : ZtFrozenSlotPolicy} {mode : ZtOptMode}
    (s : ZtSlotState policy) (p : ZtUntrustedProposal policy)
    (rest : List (ZtUntrustedProposal policy)) :
    ztAutoOptTrace policy mode s (p :: rest) =
      ztAutoOptTrace policy mode (ztAutoOptNext policy mode s p) rest := rfl

private theorem ztAutoOptTrace_nil {policy : ZtFrozenSlotPolicy} {mode : ZtOptMode}
    (s : ZtSlotState policy) :
    ztAutoOptTrace policy mode s [] = s := rfl

private theorem zt_mixed_adv2_unchanged :
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvFakeBoundProposal =
      ztSampleSlot1 :=
  neg_zt_fake_bound_rejected.2.1

private theorem zt_mixed_adv3_unchanged :
    ztAutoOptNext ztStrictSamplePolicy .strictImprove ztSampleSlot1 ztAdvByteTamperProposal =
      ztSampleSlot1 :=
  (neg_zt_byte_tamper_rejected [] 0
    { rdi := 0#64, rsi := 0#64, rdx := 0#64, rcx := 0#64,
      rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
      r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      rsp0 := 0x8008#64, retAddr := 0#64, mem0 := fun _ => 0, readable := [] }).2.2.2.1

private theorem zt_mixed_step1 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztMixedAdversarialStream =
      ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvSecretBranchProposal, ztAdvFakeBoundProposal, ztAdvByteTamperProposal,
         ztAdvStackOverflowProposal, ztWave2Proposal] :=
  ztAutoOptTrace_cons ztSampleSlot0 ztWave1Proposal _

private theorem zt_mixed_step2 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvSecretBranchProposal, ztAdvFakeBoundProposal, ztAdvByteTamperProposal,
         ztAdvStackOverflowProposal, ztWave2Proposal] =
      ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvFakeBoundProposal, ztAdvByteTamperProposal,
         ztAdvStackOverflowProposal, ztWave2Proposal] :=
  (ztAutoOptTrace_cons ztSampleSlot1 ztAdvSecretBranchProposal _).trans
    (congrArg (fun st => ztAutoOptTrace ztStrictSamplePolicy .strictImprove st _)
      zt_mixed_adv1_unchanged)

private theorem zt_mixed_step3 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvFakeBoundProposal, ztAdvByteTamperProposal,
         ztAdvStackOverflowProposal, ztWave2Proposal] =
      ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvByteTamperProposal, ztAdvStackOverflowProposal, ztWave2Proposal] :=
  (ztAutoOptTrace_cons ztSampleSlot1 ztAdvFakeBoundProposal _).trans
    (congrArg (fun st => ztAutoOptTrace ztStrictSamplePolicy .strictImprove st _)
      zt_mixed_adv2_unchanged)

private theorem zt_mixed_step4 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvByteTamperProposal, ztAdvStackOverflowProposal, ztWave2Proposal] =
      ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvStackOverflowProposal, ztWave2Proposal] :=
  (ztAutoOptTrace_cons ztSampleSlot1 ztAdvByteTamperProposal _).trans
    (congrArg (fun st => ztAutoOptTrace ztStrictSamplePolicy .strictImprove st _)
      zt_mixed_adv3_unchanged)

private theorem zt_mixed_step5 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztAdvStackOverflowProposal, ztWave2Proposal] =
      ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1
        [ztWave2Proposal] :=
  (ztAutoOptTrace_cons ztSampleSlot1 ztAdvStackOverflowProposal _).trans
    (congrArg (fun st => ztAutoOptTrace ztStrictSamplePolicy .strictImprove st _)
      zt_mixed_adv4_unchanged)

private theorem zt_mixed_step6 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot1 [ztWave2Proposal] =
      ztSampleSlot2 :=
  (ztAutoOptTrace_cons ztSampleSlot1 ztWave2Proposal []).trans (ztAutoOptTrace_nil ztSampleSlot2)

private theorem zt_mixed_stream_eq_slot2 :
    ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztMixedAdversarialStream =
      ztSampleSlot2 :=
  zt_mixed_step1.trans
    (zt_mixed_step2.trans
      (zt_mixed_step3.trans
        (zt_mixed_step4.trans
          (zt_mixed_step5.trans zt_mixed_step6))))

private theorem zt_sampleOpt_concrete_exec :
    ∃ sf tr,
      execLogged sampleOptProg 6 (ztRtStateOfAbi
        { rdi := 0x1234#64, rsi := 1#64, rdx := 0#64, rcx := 0#64,
          rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
          r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
          r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
          zf0 := none, sf0 := none, of0 := none, cf0 := none,
          rsp0 := 0x8008#64, retAddr := 0#64, mem0 := zeroMem, readable := [] }) = some (sf, tr) ∧
      sf.regs .rax = ztSampleSpecRet 0x1234#64 1#64 := by
  obtain ⟨sf, tr, hlog, hrax, _⟩ := execLogged_sampleOpt
    { rdi := 0x1234#64, rsi := 1#64, rdx := 0#64, rcx := 0#64,
      rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
      r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      rsp0 := 0x8008#64, retAddr := 0#64, mem0 := zeroMem, readable := [] }
  exact ⟨sf, tr, hlog, hrax⟩

/-- **Constructive Non-Vacuity Witness (`zt_auto_opt_nonvacuous`):**
Runs `ztAutoOptTrace` on `ztMixedAdversarialStream` (2 valid length-changing optimizations +
4 interleaved adversarial attacks) starting from verified `ztSampleSlot0`, proving constructively:
1. Initial `ZtSlotInvariant ztStrictSamplePolicy ztSampleSlot0` holds,
2. Final state `sFinal = ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztMixedAdversarialStream`
   equals `ztSampleSlot2` and satisfies `ZtSlotInvariant`,
3. All 4 adversarial proposals were rejected while both valid length-changing optimizations
   were admitted (`sFinal.optCount = 2`),
4. Proven inclusive bound strictly dropped `10 -> 6` and encoded artifact bytes strictly shrank
   `35 B -> 20 B`,
5. Frozen `(specId, contractId, abiId)` are unchanged,
6. Concrete execution on `(rdi = 0x1234#64, rsi = 1#64)` matches `ztSampleSpecRet` identically, AND
7. `NobleRegionBridge.inst3_callee_bridge_certified` provides a live direct-refinement bridge witness! -/
theorem zt_auto_opt_nonvacuous :
    let sFinal := ztAutoOptTrace ztStrictSamplePolicy .strictImprove ztSampleSlot0 ztMixedAdversarialStream
    ZtSlotInvariant ztStrictSamplePolicy ztSampleSlot0 ∧
    sFinal = ztSampleSlot2 ∧
    ZtSlotInvariant ztStrictSamplePolicy sFinal ∧
    sFinal.optCount = 2 ∧
    sFinal.provenBound = 6 ∧
    sFinal.provenBound < ztSampleSlot0.provenBound ∧
    sFinal.artifactBytes.length = 20 ∧
    sFinal.artifactBytes.length < ztSampleSlot0.artifactBytes.length ∧
    sFinal.identity.specId = ztStrictSamplePolicy.pinnedSpecId ∧
    sFinal.identity.contractId = ztStrictSamplePolicy.pinnedContractId ∧
    sFinal.identity.abiId = ztStrictSamplePolicy.pinnedAbiId ∧
    CalleeInterfaceHolds inst3PlacedCallee ∧
    BridgeProgramClass ztBridgeInst3Provenance.layout inst3CalleeBytes ztBridgeInst3Provenance.depthOf ∧
    (∃ sf tr,
      execLogged sampleOptProg 6 (ztRtStateOfAbi
        { rdi := 0x1234#64, rsi := 1#64, rdx := 0#64, rcx := 0#64,
          rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
          r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
          r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
          zf0 := none, sf0 := none, of0 := none, cf0 := none,
          rsp0 := 0x8008#64, retAddr := 0#64, mem0 := zeroMem, readable := [] }) = some (sf, tr) ∧
      sf.regs .rax = ztSampleSpecRet 0x1234#64 1#64) := by
  intro sFinal
  have hseq := zt_concrete_rewrite_auto_opt_sequence
  have hinv2 := hseq.2.2.2.1
  have hcnt2 : ztSampleSlot2.optCount = 2 := by
    rw [ztSampleSlot2_eq, ztSampleSlot1_eq]; rfl
  have hpb2 : ztSampleSlot2.provenBound = 6 := by
    rw [ztSampleSlot2_eq]; rfl
  rw [show sFinal = ztSampleSlot2 from zt_mixed_stream_eq_slot2]
  exact ⟨ztSampleSlot0_valid, rfl, hinv2, hcnt2, hpb2,
    by rw [hpb2]; decide,
    hseq.2.2.2.2.2.2.2.2.2.2.1,
    Nat.lt_trans hseq.2.2.2.2.2.2.1 hseq.2.2.2.2.2.2.2.1,
    hinv2.spec_frozen, hinv2.contract_frozen, hinv2.abi_frozen,
    inst3_callee_bridge_certified.1, ztBridgeInst3Provenance.inBridge,
    zt_sampleOpt_concrete_exec⟩

/-- **Concrete E2E Real-Decode Execution Theorem (`zt_sample_callees_decode_roundtrip`, `[P1-27b]`):**
Proves that ALL three auto-optimization wave artifacts (`ztSampleSlot0`, `ztSampleSlot1`,
`ztSampleSlot2`) decode via `ztDecodeCoreProg` directly from raw x86-64 machine bytes back
to `sampleOrigProg`, `ztSampleMidProg`, and `sampleOptProg`, AND that `ztSampleCalleeTrace`
executes the byte-decoded instruction stream cleanly on arbitrary `cInit`! -/
theorem zt_sample_callees_decode_roundtrip (cInit : MemAbiInitState) :
    ztDecodeCoreProg ztSampleSlot0.artifactBytes = some sampleOrigProg ∧
    ztDecodeCoreProg ztSampleSlot1.artifactBytes = some ztSampleMidProg ∧
    ztDecodeCoreProg ztSampleSlot2.artifactBytes = some sampleOptProg ∧
    (∃ sf tr,
      execLogged sampleOptProg 12 (ztRtStateOfAbi cInit) = some (sf, tr) ∧
      sf.regs .rax = ztSampleSpecRet cInit.rdi cInit.rsi ∧
      ztSampleCalleeTrace ztSampleSlot2.inclusiveCallee.callee cInit = ztRtTraceToCtTrace tr) := by
  have hb1 : ztSampleSlot1.artifactBytes = ztEncodeCoreProg ztSampleMidProg := by
    rw [ztSampleSlot1_eq]; rfl
  have hb2 : ztSampleSlot2.artifactBytes = ztEncodeCoreProg sampleOptProg := by
    rw [ztSampleSlot2_eq]; rfl
  have hcal2 : ztSampleSlot2.inclusiveCallee.callee.calleeBytes = ztEncodeCoreProg sampleOptProg := by
    rw [ztSampleSlot2_eq]; rfl
  obtain ⟨sf, tr, hlog6, hrax, _⟩ := execLogged_sampleOpt cInit
  have hlog12 := execLogged_fuel_mono (show 6 ≤ 12 by decide) hlog6
  refine ⟨ztDecode_sampleOrig, by rw [hb1]; exact ztDecode_sampleMid,
    by rw [hb2]; exact ztDecode_sampleOpt, sf, tr, hlog12, hrax, ?_⟩
  simp [ztSampleCalleeTrace, ztSampleCalleeTraceStrict, hcal2, ztDecode_sampleOpt, hlog12]

/-- **Concrete RIP-Relative Displacement KAT on `ztSampleMidProg` (`[R2-P0-3]`):**
    In `ztSampleMidProg` (`movRR` 3 B, `testSelf` 3 B, `jcc .eq 5` 6 B, `rolImm .rax 7` 4 B,
    `shlImm .rax 1` 4 B, `addImm .rax 0#64` 4 B, `ret` 1 B = 25 B), `jcc .eq 5` skips the
    8 bytes of `rolImm` + `shlImm` (`0x0f 0x84 0x08 0x00 0x00 0x00`, `je +8` verified via
    `llvm-mc 21.1.8`), and decodes back cleanly via `ztDecodeCoreProg`! -/
theorem ztEncodeCoreProg_sampleMid_rip_rel32_kat :
    ztEncodeCoreProg ztSampleMidProg =
      [0x48, 0x89, 0xf8,
       0x48, 0x85, 0xf6,
       0x0f, 0x84, 0x08, 0x00, 0x00, 0x00,
       0x48, 0xc1, 0xc0, 0x07,
       0x48, 0xc1, 0xe0, 0x01,
       0x48, 0x83, 0xc0, 0x00,
       0xc3] ∧
    ztDecodeCoreProg (ztEncodeCoreProg ztSampleMidProg) = some ztSampleMidProg :=
  ⟨rfl, rfl⟩

/-- **Fail-Closed Decode / Timeout CT Negative Control (`neg_zt_decode_or_timeout_fails_ct_closed`, `[R2-P1-10]`):**
    Proves that BOTH:
    1. An undecodable byte stream (`[0xff]`), AND
    2. A step-budget-exhausting loop (`ztEncodeCoreProg [.jmp 0] = [0xe9, 0xfb, 0xff, 0xff, 0xff]`, `jmp -5`)
    return `none` from `ztSampleCalleeTraceStrict` AND strictly REFUTE `CalleeLeakageContractHolds`
    under `ztSampleObserver` (zero vacuous CT on failure!), and fail closed (`none`) in
    `ztExecDecodedCallee` / `ztInsnsDecodedCallee`! -/
theorem neg_zt_decode_or_timeout_fails_ct_closed :
    let badLc : RALinkedCallee := {
      targetOff := 128, contract := ztSampleContract,
      calleeBytes := [0xff],
      execFn := ztExecDecodedCallee, peakStackFn := ztPeakStackDecodedCallee 0 }
    let loopLc : RALinkedCallee := {
      targetOff := 128, contract := ztSampleContract,
      calleeBytes := ztEncodeCoreProg [.jmp 0],
      execFn := ztExecDecodedCallee, peakStackFn := ztPeakStackDecodedCallee 0 }
    let init0 : MemAbiInitState := {
      rdi := 0#64, rsi := 0#64, rdx := 0#64, rcx := 0#64,
      rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
      r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      rsp0 := 0x8008#64, retAddr := 0x100#64, mem0 := zeroMem, readable := [] }
    let init1 : MemAbiInitState := { init0 with rdi := 1#64 }
    ztEncodeCoreProg [.jmp 0] = [0xe9, 0xfb, 0xff, 0xff, 0xff] ∧
    ztDecodeCoreProg (ztEncodeCoreProg [.jmp 0]) = some [.jmp 0] ∧
    ztSampleCalleeTraceStrict badLc init0 = none ∧
    ztSampleCalleeTraceStrict loopLc init0 = none ∧
    ztExecDecodedCallee badLc.calleeBytes [] 12 init0 = none ∧
    ztExecDecodedCallee loopLc.calleeBytes [] 12 init0 = none ∧
    ¬ CalleeLeakageContractHolds ztSampleObserver badLc ztSampleLeakageContract ∧
    ¬ CalleeLeakageContractHolds ztSampleObserver loopLc ztSampleLeakageContract := by
  intro badLc loopLc init0 init1
  have hpub : ztSampleLeakageContract.pubEq init0 init1 := by
    refine ⟨rfl, rfl, ?_, trivial⟩
    intro i hi hpi
    simp only [ztSampleLeakageContract] at hi hpi
    have hiCases : i = 0 ∨ i = 1 := by omega
    rcases hiCases with rfl | rfl
    · simp at hpi
    · rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro hct
    have heq := hct.2 init0 init1 hpub
    have hne : ztSampleObserver.calleeTrace badLc init0 ≠ ztSampleObserver.calleeTrace badLc init1 := by
      decide
    exact hne heq
  · intro hct
    have heq := hct.2 init0 init1 hpub
    have hne : ztSampleObserver.calleeTrace loopLc init0 ≠ ztSampleObserver.calleeTrace loopLc init1 := by
      decide
    exact hne heq

end NobleZeroTrustAutoOpt

#print axioms NobleZeroTrustAutoOpt.ztTamperFirstBit_ne
#print axioms NobleZeroTrustAutoOpt.ztTamperFirstBit_length
#print axioms NobleZeroTrustAutoOpt.ztAutoOptStep_rejected_unchanged
#print axioms NobleZeroTrustAutoOpt.ztAutoOptStep_preserves_frozen_identity
#print axioms NobleZeroTrustAutoOpt.zero_trust_adversarial_safety
#print axioms NobleZeroTrustAutoOpt.auto_opt_step_preserves_invariant
#print axioms NobleZeroTrustAutoOpt.auto_opt_step_preserves_spec_ct_and_improves_bound
#print axioms NobleZeroTrustAutoOpt.auto_opt_trace_invariant
#print axioms NobleZeroTrustAutoOpt.auto_opt_channel_trace_invariant
#print axioms NobleZeroTrustAutoOpt.auto_opt_preserves_caller_without_reproof
#print axioms NobleZeroTrustAutoOpt.ztEncodeCoreProg_length_eq_programByteLen
#print axioms NobleZeroTrustAutoOpt.ztDecodeCoreInsn_encode_roundtrip
#print axioms NobleZeroTrustAutoOpt.ztDecodeCoreProg_encode_roundtrip
#print axioms NobleZeroTrustAutoOpt.ztEncodeCoreInsn_imm32_sext_kat
#print axioms NobleZeroTrustAutoOpt.ztEncodeCoreProg_sampleMid_rip_rel32_kat
#print axioms NobleZeroTrustAutoOpt.neg_zt_mid_insn_branch_target_rejected
#print axioms NobleZeroTrustAutoOpt.neg_zt_decode_invalid_bytes_none
#print axioms NobleZeroTrustAutoOpt.neg_zt_decode_or_timeout_fails_ct_closed
#print axioms NobleZeroTrustAutoOpt.ztSampleSlot0_valid
#print axioms NobleZeroTrustAutoOpt.zt_concrete_rewrite_auto_opt_sequence
#print axioms NobleZeroTrustAutoOpt.neg_zt_secret_branch_rejected
#print axioms NobleZeroTrustAutoOpt.neg_zt_fake_bound_rejected
#print axioms NobleZeroTrustAutoOpt.neg_zt_byte_tamper_rejected
#print axioms NobleZeroTrustAutoOpt.neg_zt_rewrite_encoding_mismatch_rejected
#print axioms NobleZeroTrustAutoOpt.neg_zt_stack_budget_exceeded_rejected
#print axioms NobleZeroTrustAutoOpt.zt_auto_opt_nonvacuous
#print axioms NobleZeroTrustAutoOpt.zt_sample_callees_decode_roundtrip
