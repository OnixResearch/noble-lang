/-
  NobleCnsa2ChannelE2E.lean
  =========================
  Fast Pure-Lean 4.35 Reflective Composed CNSA 2.0 + IETF RFC 8439 Post-Quantum
  Authenticated Channel End-to-End Formalization & Verbatim 666-Byte x86-64
  Channel Record Gate Machine-Byte Composition Proof
  (ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`).

  Composes ALL FOUR triple-kernel proved cryptographic pillars:
    1. `NobleMlKem1024E2E`        — NIST FIPS 203 ML-KEM-1024 (`ek` modulus validation, FO `mlKemDecaps`)
    2. `NobleMlDsa87E2E`          — NIST FIPS 204 ML-DSA-87 (`mlDsa87VerifyCheck` + §7.2 `HintBitUnpack`)
    3. `NobleSha3ShakeE2E`        — NIST FIPS 202 SHA3-256 / SHAKE256 domain-separated key schedule
    4. `NobleChaCha20Poly1305E2E` — IETF RFC 8439 §2.8 ChaCha20-Poly1305 AEAD record seal/open + wipe

  Option B Isolation Guarantee:
    Sections 1-2 (`cnsa2ChannelGateProg`, `cnsa2ChannelGateEntryPre`, `cnsa2ChannelGateChunks`,
    `cnsa2_channel_gate_sw_pcc_sound`, `cnsa2_channel_gate_sw_pcc_sound_nonvacuous`) have ZERO
    references to `NobleChaCha20Poly1305E2E`, `NobleMlKem1024E2E`, `NobleMlDsa87E2E`,
    `NobleSha3ShakeE2E`, or `NobleReflectiveRingSem`, so Option B root-closure export pulls
    strictly pinned base declarations (`OptionBPinnedBaseClosure::compiled_in_store_world`)
    while full-module triple-kernel verification certifies the complete CNSA 2.0 channel
    handshake, domain-separated SHAKE256 key schedule, AEAD record layer, anti-replay,
    anti-exhaustion, fail-closed 1-bit tamper wipe, and verbatim x86-64 hardware refinement.

  Compiled artifact: `cnsa2_channel_record_gate_exec` (`noble-lower compile-store-world`)
    linked_text_len = 666 bytes (11 chunks), 23 slots, 192 B frame, 200 B static stack.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import NobleOptionBTactics
import NobleReflectiveRingSem
import NobleChaCha20Poly1305E2E
import NobleMlKem1024E2E
import NobleMlDsa87E2E
import NobleSha3ShakeE2E

namespace NobleCnsa2ChannelE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, and 666-Byte x86-64 Binary
               for `cnsa2_channel_record_gate_exec` (Option B Isolated)
    ============================================================================ -/

private def gateConsts : StoreWorldStmt :=
  .pair
    (.pair (.setConst 4 0#64) (.setConst 5 8#64))
    (.pair (.setConst 6 16#64) (.pair (.setConst 7 24#64) (.setConst 8 32#64)))

private def gateLoads : StoreWorldStmt :=
  .pair
    (.pair (.load .ram .u64 9 0 4) (.load .ram .u64 10 0 5))
    (.pair (.load .ram .u64 11 0 6) (.pair (.load .ram .u64 12 0 7) (.load .ram .u64 13 0 8)))

private def gateSeqAndTagDiff : StoreWorldStmt :=
  .pair
    (.pair (.binOp .ult 14 9 2) (.binOp .ult 15 2 3))
    (.pair (.binOp .band 16 14 15) (.pair (.binOp .bxor 17 10 12) (.binOp .bxor 18 11 13)))

private def gateDecideAndCommit : StoreWorldStmt :=
  .pair
    (.pair (.binOp .bor 19 17 18) (.binOp .eq 20 19 4))
    (.pair
      (.binOp .band 21 16 20)
      (.pair
        (.setConst 22 0xffffffffffffffd5#64)
        (.ifNz 21
          (.pair (.store .ram .u64 0 4 2) (.setConst 22 0#64))
          (.pair (.store .ram .u64 1 4 4) (.store .ram .u64 1 5 4)))))

/-- Exact `StoreWorldProg` AST of `cnsa2_channel_record_gate_exec`
(23 slots, 192 B frame, 200 B static stack, 0 callees). -/
def cnsa2ChannelGateProg : StoreWorldProg where
  numSlots := 23
  frameBytes := 192
  retSlot := 22
  body :=
    .pair
      (.pair gateConsts gateLoads)
      (.pair gateSeqAndTagDiff gateDecideAndCommit)

/-- Exact `StoreWorldEntryPre` for `cnsa2_channel_record_gate_exec`:
`%hdr` (arg 0) writable 64 B (`[0..8)` `last_seq`, `[8..24)` computed tag, `[24..40)` expected tag),
`%out` (arg 1) writable 64 B (`[0..16)` plaintext block), linear `World` token. -/
def cnsa2ChannelGateEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 64), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact 666-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `cnsa2_channel_record_gate_exec`. -/
def cnsa2ChannelGateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xd5, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x33, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0xe9, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xc0, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 2: Option B Flagship Hardware Soundness & Non-Vacuity Witness
               (Zero Crypto-Pillar / `NobleReflectiveRingSem` Dependencies)
    ============================================================================ -/

theorem cnsa2ChannelGate_validate_linked :
    validateStoreWorldLinked cnsa2ChannelGateProg [] cnsa2ChannelGateChunks cnsa2ChannelGateChunks = true := rfl

theorem cnsa2ChannelGate_safe :
    checkStoreWorldSafe cnsa2ChannelGateProg [] cnsa2ChannelGateEntryPre = true := rfl

theorem cnsa2ChannelGate_static_stack_bound :
    swStaticStackBound cnsa2ChannelGateProg [] = 200 := rfl

/-- **Theorem (`cnsa2_channel_gate_sw_pcc_sound`)**:
Flagship Option B hardware soundness theorem for the verbatim 666-byte x86-64 CNSA 2.0
channel record gate (`cnsa2_channel_record_gate_exec`: strict anti-replay `seq > lastSeq`,
hard anti-exhaustion `seq < maxSeq`, constant-time 16-byte AEAD tag compare, monotone
`lastSeq` update ONLY on accept, and fail-closed 16-byte zero-wipe on reject), proved over
arbitrary `(stackMem0 : Mem)` and universal `(havoc : Nat → CallerSavedHavoc)`. -/
theorem cnsa2_channel_gate_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 200 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat cnsa2ChannelGateEntryPre init writable) :
    let spec := evalStoreWorldProg cnsa2ChannelGateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound cnsa2ChannelGateProg [] init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ a, post.mem a = spec.2 a) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 200 := by
  have hsafe := checkStoreWorldSafe_sound cnsa2ChannelGateProg [] cnsa2ChannelGateEntryPre
    cnsa2ChannelGate_safe init writable hpre
  have hstack' : swStaticStackBound cnsa2ChannelGateProg [] ≤ stackLimit := by
    rw [cnsa2ChannelGate_static_stack_bound]; exact hstack
  have hres := validateStoreWorldLinked_sound cnsa2ChannelGateProg []
    cnsa2ChannelGateChunks cnsa2ChannelGateChunks
    cnsa2ChannelGate_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [cnsa2ChannelGate_static_stack_bound] at hres
  exact hres

private def chanVecHdrAddr : BitVec 64 := 0x0000000000010000#64
private def chanVecOutAddr : BitVec 64 := 0x0000000000020000#64
private def chanVecRsp0    : BitVec 64 := 0x0000000000080008#64
private def chanVecRetAddr : BitVec 64 := 0x0000000000040000#64
private def chanVecRanges  : List MemRange := [(chanVecHdrAddr, 64#64), (chanVecOutAddr, 64#64)]
private def chanZeroMem    : Mem := fun _ => 0

private def mkChanVecInit (mem : Mem) (seq maxSeq : BitVec 64) : MemAbiInitState where
  rdi := chanVecHdrAddr
  rsi := chanVecOutAddr
  rdx := seq
  rcx := maxSeq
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
  rsp0 := chanVecRsp0
  retAddr := chanVecRetAddr
  mem0 := mem
  readable := chanVecRanges

private theorem chanVec_stackDisjoint (mem : Mem) (seq maxSeq : BitVec 64) :
    StackMemDisjoint (mkChanVecInit mem seq maxSeq).rsp0 512
      (mkChanVecInit mem seq maxSeq).readable chanVecRanges := by
  dsimp only [StackMemDisjoint, mkChanVecInit, chanVecRanges, chanVecRsp0,
              chanVecHdrAddr, chanVecOutAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem chanVec_entryPreSat (mem : Mem) (seq maxSeq : BitVec 64) :
    SWEntryPreSat cnsa2ChannelGateEntryPre (mkChanVecInit mem seq maxSeq) chanVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkChanVecInit, chanVecRanges,
              chanVecHdrAddr, chanVecOutAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [cnsa2ChannelGateEntryPre] at hp
  · intro p hp; simp only [cnsa2ChannelGateEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [cnsa2ChannelGateEntryPre] at hp
  · intro p hp; simp [cnsa2ChannelGateEntryPre] at hp
  · intro p hp; simp [cnsa2ChannelGateEntryPre] at hp

/-- **Theorem (`cnsa2_channel_gate_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of
`cnsa2_channel_gate_sw_pcc_sound` are jointly satisfiable. -/
theorem cnsa2_channel_gate_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      200 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat cnsa2ChannelGateEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkChanVecInit chanZeroMem 1#64 100#64, chanVecRanges, 512)
    ⟨by decide, by decide,
     chanVec_stackDisjoint chanZeroMem 1#64 100#64,
     chanVec_entryPreSat chanZeroMem 1#64 100#64⟩

/-! ============================================================================
    SECTION 3: Composed CNSA 2.0 + RFC 8439 Post-Quantum Authenticated Channel
               (ML-KEM-1024 + ML-DSA-87 + SHA3/SHAKE256 + ChaCha20-Poly1305)
    ============================================================================ -/

open NobleReflectiveRingSem

/-- Handshake & transport lifecycle state machine:
`handshakeInit -> handshakeVerified -> channelOpen | channelClosed`. -/
inductive ChannelPhase where
  | handshakeInit
  | handshakeVerified
  | channelOpen
  | channelClosed
  deriving DecidableEq, Repr

/-- Endpoint role in the authenticated channel. -/
inductive ChannelRole where
  | client
  | server
  deriving DecidableEq, Repr

/-- Traffic direction with distinct domain-separation tags (`0x01` C2S vs `0x02` S2C). -/
inductive ChannelDirection where
  | clientToServer
  | serverToClient
  deriving DecidableEq, Repr

/-- Key schedule purpose tag (`0x11` ChaCha20-Poly1305 key vs `0x12` 96-bit base IV). -/
inductive KeyPurpose where
  | aeadKey
  | aeadIv
  deriving DecidableEq, Repr

def directionTag : ChannelDirection → UInt8
  | .clientToServer => 0x01
  | .serverToClient => 0x02

def purposeTag : KeyPurpose → UInt8
  | .aeadKey => 0x11
  | .aeadIv  => 0x12

/-- Domain-separated SHAKE256 key-schedule input:
`"NBC2" || dirTag (0x01/0x02) || purposeTag (0x11/0x12) || sharedSecret || transcriptHash`. -/
def kdfDomainInput (dir : ChannelDirection) (purpose : KeyPurpose)
    (sharedSecret transcriptHash : List UInt8) : List UInt8 :=
  [0x4e, 0x42, 0x43, 0x32, directionTag dir, purposeTag purpose] ++ sharedSecret ++ transcriptHash

/-- Derive directional 32-byte ChaCha20-Poly1305 key via FIPS 202 `SHAKE256`. -/
def deriveDirKey (dir : ChannelDirection) (sharedSecret transcriptHash : List UInt8) : List UInt8 :=
  NobleSha3ShakeE2E.shake256 32 (kdfDomainInput dir .aeadKey sharedSecret transcriptHash)

/-- Derive directional 12-byte RFC 8439 base IV via FIPS 202 `SHAKE256`. -/
def deriveDirIv (dir : ChannelDirection) (sharedSecret transcriptHash : List UInt8) : List UInt8 :=
  NobleSha3ShakeE2E.shake256 12 (kdfDomainInput dir .aeadIv sharedSecret transcriptHash)

/-- Transcript digest via FIPS 202 `SHA3-256`. -/
def transcriptDigest (transcript : List UInt8) : List UInt8 :=
  NobleSha3ShakeE2E.sha3_256 transcript

/-- Bidirectional channel key material (`K_tx`, `K_rx`, `iv_tx`, `iv_rx`). -/
structure ChannelKeys where
  kTx  : List UInt8
  kRx  : List UInt8
  ivTx : List UInt8
  ivRx : List UInt8
  deriving DecidableEq, Repr

/-- Zero-wiped channel keys (installed on any handshake failure or closed state). -/
def zeroChannelKeys : ChannelKeys where
  kTx  := List.replicate 32 0
  kRx  := List.replicate 32 0
  ivTx := List.replicate 12 0
  ivRx := List.replicate 12 0

/-- Derive complementary session keys for `client` (`tx = C2S, rx = S2C`) and
`server` (`tx = S2C, rx = C2S`). -/
def deriveSessionKeys (role : ChannelRole) (sharedSecret transcriptHash : List UInt8) : ChannelKeys :=
  let kC2S  := deriveDirKey .clientToServer sharedSecret transcriptHash
  let kS2C  := deriveDirKey .serverToClient sharedSecret transcriptHash
  let ivC2S := deriveDirIv  .clientToServer sharedSecret transcriptHash
  let ivS2C := deriveDirIv  .serverToClient sharedSecret transcriptHash
  match role with
  | .client => { kTx := kC2S, kRx := kS2C, ivTx := ivC2S, ivRx := ivS2C }
  | .server => { kTx := kS2C, kRx := kC2S, ivTx := ivS2C, ivRx := ivC2S }

/-- Complete authenticated channel state. -/
structure ChannelState where
  phase          : ChannelPhase
  role           : ChannelRole
  keys           : ChannelKeys
  lastSeq        : Nat
  maxSeq         : Nat
  transcriptHash : List UInt8
  deriving DecidableEq, Repr

/-- Initial pre-handshake channel state (`handshakeInit`, zero keys, `lastSeq = 0`). -/
def mkChannelInit (role : ChannelRole) (maxSeq : Nat) : ChannelState where
  phase          := .handshakeInit
  role           := role
  keys           := zeroChannelKeys
  lastSeq        := 0
  maxSeq         := maxSeq
  transcriptHash := []

/-- Closed channel state with zero-wiped keys. -/
def closeChannel (st : ChannelState) : ChannelState where
  phase          := .channelClosed
  role           := st.role
  keys           := zeroChannelKeys
  lastSeq        := st.lastSeq
  maxSeq         := st.maxSeq
  transcriptHash := []

/-- Cryptographic oracles & primitives wired into the CNSA 2.0 handshake. -/
structure HandshakeOracles where
  G              : List UInt8 → List UInt8 × List UInt8
  H              : List UInt8 → List UInt8
  J              : List UInt8 → List UInt8
  kpkeEnc        : List UInt8 → List UInt8 → List UInt8 → List UInt8
  kpkeDec        : List UInt8 → List UInt8 → List UInt8
  decodeEkCoeffs : List UInt8 → List Nat
  transcriptChall : List UInt8 → List UInt8

/-- Peer handshake transcript + ML-KEM-1024 + ML-DSA-87 authentication bundle. -/
structure HandshakeBundle where
  dkPke      : List UInt8
  ek         : List UInt8
  z          : List UInt8
  ct         : List UInt8
  transcript : List UInt8
  zNorm      : Nat
  hintWeight : Nat
  hintBytes  : List UInt8
  sigCTilde  : List UInt8

/-- Verified intermediate handshake artifact (output of `handshakeInit -> handshakeVerified`). -/
structure VerifiedHandshake where
  state        : ChannelState
  sharedSecret : List UInt8
  deriving DecidableEq, Repr

/-- **Stage 1 (`handshakeInit -> handshakeVerified | channelClosed`)**:
Validates ML-KEM-1024 `ek` (`validateEkCoeffs`, `len = 1024`, all coeffs `< 3329`), runs FO
`mlKemDecaps` (both valid `K` and implicit-reject `K_bar`), hashes `transcript` via `SHA3-256`,
and verifies the peer's ML-DSA-87 transcript signature (`mlDsa87VerifyCheck` with FIPS 204 §7.2
`HintBitUnpack` monotonicity & zero-padding). Any violation transitions fail-closed to
`channelClosed` with zero-wiped keys! -/
def handshakeVerify (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle) :
    VerifiedHandshake :=
  if st.phase != .handshakeInit then
    { state := closeChannel st, sharedSecret := [] }
  else
    let trHash := transcriptDigest b.transcript
    let expectedCTilde := oracles.transcriptChall trHash
    let sigOk := NobleMlDsa87E2E.mlDsa87VerifyCheck b.zNorm b.hintWeight b.hintBytes
                   b.sigCTilde expectedCTilde
    match NobleMlKem1024E2E.mlKemDecaps oracles.G oracles.H oracles.J
            oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
            b.dkPke b.ek b.z b.ct with
    | none =>
      { state := closeChannel st, sharedSecret := [] }
    | some ss =>
      if sigOk then
        { state := { st with phase := .handshakeVerified, transcriptHash := trHash },
          sharedSecret := ss }
      else
        { state := closeChannel st, sharedSecret := [] }

/-- Maximum permitted CNSA 2.0 record sequence ceiling (`2^64`).
Strict enforcement of `maxSeq ≤ 2^64` (so every valid sequence number satisfies
`seq < 2^64`) guarantees `u64ToLeBytes` is strictly injective and prevents 64-bit
sequence-number wraparound onto an already-used 96-bit ChaCha20-Poly1305 nonce! -/
def maxCnsa2Seq : Nat := 2 ^ 64

/-- **Stage 2 (`handshakeVerified -> channelOpen | channelClosed`)**:
Derives directional `SHAKE256` keys (`K_tx`, `K_rx`, `iv_tx`, `iv_rx`) bound to
`(sharedSecret, transcriptHash)` and opens the channel with `lastSeq = 0` iff
`phase = handshakeVerified`, `0 < maxSeq`, and `maxSeq ≤ 2^64`; otherwise fails
closed to `channelClosed` (making 64-bit nonce-wrap collision unrepresentable). -/
def handshakeFinalize (vh : VerifiedHandshake) : ChannelState :=
  if vh.state.phase == .handshakeVerified && decide (0 < vh.state.maxSeq) &&
     decide (vh.state.maxSeq ≤ maxCnsa2Seq) then
    let keys := deriveSessionKeys vh.state.role vh.sharedSecret vh.state.transcriptHash
    { vh.state with phase := .channelOpen, keys := keys, lastSeq := 0 }
  else
    closeChannel vh.state

/-- Complete two-stage CNSA 2.0 handshake:
`handshakeInit -> handshakeVerified -> channelOpen | channelClosed`. -/
def runHandshake (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle) :
    ChannelState :=
  handshakeFinalize (handshakeVerify oracles st b)

/-- Encode a 64-bit sequence number as 8 little-endian bytes. -/
def u64ToLeBytes (seq : Nat) : List UInt8 :=
  [ UInt8.ofNat (seq % 256),
    UInt8.ofNat ((seq / 256) % 256),
    UInt8.ofNat ((seq / 65536) % 256),
    UInt8.ofNat ((seq / 16777216) % 256),
    UInt8.ofNat ((seq / 4294967296) % 256),
    UInt8.ofNat ((seq / 1099511627776) % 256),
    UInt8.ofNat ((seq / 281474976710656) % 256),
    UInt8.ofNat ((seq / 72057594037927936) % 256) ]

/-- Byte-wise XOR of two `List UInt8` slices. -/
def xorBytes : List UInt8 → List UInt8 → List UInt8
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a ^^^ b) :: xorBytes as bs

/-- RFC 8439 / TLS 1.3 per-record 96-bit nonce construction:
`iv ⊕ (0x00000000 || LE64(seq))`. -/
def deriveRecordNonce (iv : List UInt8) (seq : Nat) : List UInt8 :=
  xorBytes iv ([0, 0, 0, 0] ++ u64ToLeBytes seq)

private theorem uint8_ofNat_mod256_eq {a b : Nat}
    (h : UInt8.ofNat (a % 256) = UInt8.ofNat (b % 256)) :
    a % 256 = b % 256 := by
  have ht := congrArg UInt8.toNat h
  change (a % 256) % 256 = (b % 256) % 256 at ht
  have ha : a % 256 < 256 := Nat.mod_lt a (by decide)
  have hb : b % 256 < 256 := Nat.mod_lt b (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  exact ht

/-- **64-Bit Nonce Injectivity (`u64ToLeBytes_injective`)**:
For any `seq1 < 2^64` and `seq2 < 2^64`, `u64ToLeBytes seq1 = u64ToLeBytes seq2 → seq1 = seq2`.
Thus no two sequence numbers within `[0, 2^64)` can ever collide onto the same 96-bit nonce! -/
theorem u64ToLeBytes_injective (seq1 seq2 : Nat)
    (h1 : seq1 < maxCnsa2Seq) (h2 : seq2 < maxCnsa2Seq)
    (heq : u64ToLeBytes seq1 = u64ToLeBytes seq2) :
    seq1 = seq2 := by
  unfold u64ToLeBytes at heq
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  have h0 := uint8_ofNat_mod256_eq e0
  have h1' := uint8_ofNat_mod256_eq e1
  have h2' := uint8_ofNat_mod256_eq e2
  have h3 := uint8_ofNat_mod256_eq e3
  have h4 := uint8_ofNat_mod256_eq e4
  have h5 := uint8_ofNat_mod256_eq e5
  have h6 := uint8_ofNat_mod256_eq e6
  have h7 := uint8_ofNat_mod256_eq e7
  unfold maxCnsa2Seq at h1 h2
  omega

/-- Sealed AEAD channel record carrying its explicit 64-bit sequence number, ciphertext, and
16-byte Poly1305 tag. -/
structure ChannelRecord where
  seq : Nat
  ct  : List UInt8
  tag : List UInt8
  deriving DecidableEq, Repr

/-- **ChaCha20-Poly1305 Record Seal**:
Requires `phase = channelOpen`, strict monotone `st.lastSeq < seq`, `seq < st.maxSeq`,
`seq < 2^64` (preventing 64-bit nonce wrap), and `pt.length ≤ (2^32 - 1) * 64` (preventing
32-bit ChaCha20 block counter wrap to Block 0 / Poly1305 OTK reuse!).
Returns `some (record, { st with lastSeq := seq })`, else `none`. -/
def channelSeal (st : ChannelState) (seq : Nat) (aad pt : List UInt8) :
    Option (ChannelRecord × ChannelState) :=
  if st.phase == .channelOpen && decide (st.lastSeq < seq) && decide (seq < st.maxSeq) &&
     decide (seq < maxCnsa2Seq) && decide (pt.length ≤ NobleRfc8439Sem.maxAeadPtLen) then
    let nonce := deriveRecordNonce st.keys.ivTx seq
    let sealed := NobleChaCha20Poly1305E2E.aeadSeal st.keys.kTx nonce aad pt
    some ({ seq := seq, ct := sealed.1, tag := sealed.2 }, { st with lastSeq := seq })
  else
    none

/-- **ChaCha20-Poly1305 Record Open (with Fail-Closed Anti-Replay, Anti-Exhaustion & Zero-Wipe)**:
Requires `phase = channelOpen`, strict monotone `st.lastSeq < rec.seq`, `rec.seq < st.maxSeq`,
`rec.seq < 2^64`, `rec.ct.length ≤ (2^32 - 1) * 64`, and constant-time Poly1305 tag
verification (`aeadOpenWithWipe`).
- On accept: returns `(true, pt, { st with lastSeq := rec.seq })`.
- On ANY reject (closed channel, replay `rec.seq ≤ st.lastSeq`, exhaustion `st.maxSeq ≤ rec.seq`,
  64-bit seq overflow `2^64 ≤ rec.seq`, RFC 8439 length cap overflow, or 1-bit tag tamper):
  returns `(false, List.replicate rec.ct.length 0, st)` — ZERO leaked plaintext bytes AND
  channel state strictly unmutated! -/
def channelOpenRecord (st : ChannelState) (aad : List UInt8) (rec : ChannelRecord) :
    Bool × List UInt8 × ChannelState :=
  if st.phase == .channelOpen && decide (st.lastSeq < rec.seq) && decide (rec.seq < st.maxSeq) &&
     decide (rec.seq < maxCnsa2Seq) && decide (rec.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen) then
    let nonce := deriveRecordNonce st.keys.ivRx rec.seq
    let res := NobleChaCha20Poly1305E2E.aeadOpenWithWipe st.keys.kRx nonce aad (rec.ct, rec.tag)
    if res.1 then
      (true, res.2, { st with lastSeq := rec.seq })
    else
      (false, res.2, st)
  else
    (false, List.replicate rec.ct.length 0, st)

/-! ============================================================================
    SECTION 4: End-to-End CNSA 2.0 Channel Security Theorems
               (Roundtrip, Any-1-Bit Tamper Fail-Closed, Anti-Replay,
                Anti-Exhaustion, Directional Key Separation, Non-Vacuity)
    ============================================================================ -/

/-- **Theorem 1 (`cnsa2_channel_keys_complementary_and_lengths`)**:
Honest client and server sharing `(ss, trHash)` derive strictly complementary RFC 8439
session keys (`client.kTx = server.kRx`, `client.ivTx = server.ivRx`,
`client.kRx = server.kTx`, `client.ivRx = server.ivTx`) with exact key/IV lengths
(`32` bytes for keys, `12` bytes for IVs). -/
theorem cnsa2_channel_keys_complementary_and_lengths (ss trHash : List UInt8) :
    let ck := deriveSessionKeys .client ss trHash
    let sk := deriveSessionKeys .server ss trHash
    ck.kTx = sk.kRx ∧ ck.ivTx = sk.ivRx ∧
    ck.kRx = sk.kTx ∧ ck.ivRx = sk.ivTx ∧
    ck.kTx.length = 32 ∧ ck.kRx.length = 32 ∧
    ck.ivTx.length = 12 ∧ ck.ivRx.length = 12 := by
  dsimp only [deriveSessionKeys, deriveDirKey, deriveDirIv]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (NobleSha3ShakeE2E.fips202_output_lengths 32 _).2.2.2.2
  · exact (NobleSha3ShakeE2E.fips202_output_lengths 32 _).2.2.2.2
  · exact (NobleSha3ShakeE2E.fips202_output_lengths 12 _).2.2.2.2
  · exact (NobleSha3ShakeE2E.fips202_output_lengths 12 _).2.2.2.2

/-- **Theorem 2 (`cnsa2_channel_handshake_succeeds_exact`)**:
Under valid FIPS 203 §7.2 `ek`, valid ML-KEM-1024 FO re-encryption (`ct' = ct`), valid
FIPS 204 ML-DSA-87 signature & canonical §7.2 `HintBitUnpack` encoding, and `0 < maxSeq ≤ 2^64`,
the handshake transitions `handshakeInit -> handshakeVerified -> channelOpen` and installs
exact `SHAKE256` keys bound to `(K, SHA3-256(transcript))`. -/
theorem cnsa2_channel_handshake_succeeds_exact
    (oracles : HandshakeOracles) (role : ChannelRole) (maxSeq : Nat) (b : HandshakeBundle)
    (hmax : 0 < maxSeq)
    (hmaxLe : maxSeq ≤ maxCnsa2Seq)
    (hek : NobleMlKem1024E2E.validateEkCoeffs (oracles.decodeEkCoeffs b.ek) = 0)
    (hfo :
      let mPrime := oracles.kpkeDec b.dkPke b.ct
      oracles.kpkeEnc b.ek mPrime (oracles.G (mPrime ++ oracles.H b.ek)).2 = b.ct)
    (hzNorm : b.zNorm < NobleMlDsa87E2E.dsaGamma1 - NobleMlDsa87E2E.dsaBeta)
    (hhintW : b.hintWeight ≤ NobleMlDsa87E2E.dsaOmega)
    (hhintValid : NobleMlDsa87E2E.hintBitUnpackValid b.hintBytes = true)
    (hhintMatch : b.hintWeight =
      (b.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + NobleMlDsa87E2E.dsaK - 1) 0).toNat)
    (hchall : b.sigCTilde = oracles.transcriptChall (transcriptDigest b.transcript)) :
    let mPrime := oracles.kpkeDec b.dkPke b.ct
    let K := (oracles.G (mPrime ++ oracles.H b.ek)).1
    let trHash := transcriptDigest b.transcript
    let vh := handshakeVerify oracles (mkChannelInit role maxSeq) b
    let opened := runHandshake oracles (mkChannelInit role maxSeq) b
    vh.state.phase = .handshakeVerified ∧
    vh.sharedSecret = K ∧
    opened.phase = .channelOpen ∧
    opened.lastSeq = 0 ∧
    opened.maxSeq = maxSeq ∧
    opened.transcriptHash = trHash ∧
    opened.keys = deriveSessionKeys role K trHash := by
  dsimp only at hfo ⊢
  have hkem := (NobleMlKem1024E2E.mlKemDecaps_both_branches
    oracles.G oracles.H oracles.J oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
    b.dkPke b.ek b.z b.ct hek).1 hfo
  have hdsa : NobleMlDsa87E2E.mlDsa87VerifyCheck b.zNorm b.hintWeight b.hintBytes
      b.sigCTilde (oracles.transcriptChall (transcriptDigest b.transcript)) = true :=
    (NobleMlDsa87E2E.mldsa87_verify_accept_iff _ _ _ _ _).mpr
      ⟨hzNorm, hhintW, hhintValid, hhintMatch, hchall⟩
  have hvh : handshakeVerify oracles (mkChannelInit role maxSeq) b =
      { state := { mkChannelInit role maxSeq with
                     phase := .handshakeVerified,
                     transcriptHash := transcriptDigest b.transcript },
        sharedSecret := (oracles.G (oracles.kpkeDec b.dkPke b.ct ++ oracles.H b.ek)).1 } := by
    unfold handshakeVerify mkChannelInit
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hkem, hdsa]
    rfl
  have hopen : runHandshake oracles (mkChannelInit role maxSeq) b =
      { phase := .channelOpen,
        role := role,
        keys := deriveSessionKeys role
                  (oracles.G (oracles.kpkeDec b.dkPke b.ct ++ oracles.H b.ek)).1
                  (transcriptDigest b.transcript),
        lastSeq := 0,
        maxSeq := maxSeq,
        transcriptHash := transcriptDigest b.transcript } := by
    unfold runHandshake
    rw [hvh]
    unfold handshakeFinalize
    simp [hmax, hmaxLe, mkChannelInit]
  rw [hvh, hopen]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Negative Control (`cnsa2_channel_fail_closed_maxSeq_gt_u64`)**:
Any handshake configured with `maxSeq > 2^64` fails closed to `channelClosed` with zeroed keys,
preventing 64-bit `u64ToLeBytes` sequence-number wraparound / nonce collision! -/
theorem cnsa2_channel_fail_closed_maxSeq_gt_u64 (vh : VerifiedHandshake)
    (hover : maxCnsa2Seq < vh.state.maxSeq) :
    (handshakeFinalize vh).phase = .channelClosed ∧
    (handshakeFinalize vh).keys = zeroChannelKeys := by
  unfold handshakeFinalize
  have hnot : ¬ (vh.state.maxSeq ≤ maxCnsa2Seq) := by omega
  simp [hnot, closeChannel]

/-- **Theorem 3 (`cnsa2_channel_handshake_and_record_roundtrip`)**:
End-to-end CNSA 2.0 PQ authenticated channel roundtrip:
honest client and server complete the ML-KEM-1024 + ML-DSA-87 + SHAKE256 handshake,
derive complementary keys, seal ANY RFC-8439-bounded application payload `pt : List UInt8`
(`pt.length ≤ (2^32 - 1) * 64`) at any valid sequence number `0 < seq < maxSeq ≤ 2^64`,
and open it verbatim while advancing both peers' sequence counters strictly monotonically
to `seq` (both client→server AND server→client!). -/
theorem cnsa2_channel_handshake_and_record_roundtrip
    (oracles : HandshakeOracles) (maxSeq seq : Nat)
    (bClient bServer : HandshakeBundle) (aad pt : List UInt8)
    (hseqLo : 0 < seq) (hseqHi : seq < maxSeq)
    (hmaxLe : maxSeq ≤ maxCnsa2Seq)
    (hptLen : pt.length ≤ NobleRfc8439Sem.maxAeadPtLen)
    (hTr : bClient.transcript = bServer.transcript)
    (hSameK :
      (oracles.G (oracles.kpkeDec bClient.dkPke bClient.ct ++ oracles.H bClient.ek)).1 =
      (oracles.G (oracles.kpkeDec bServer.dkPke bServer.ct ++ oracles.H bServer.ek)).1)
    (hekC : NobleMlKem1024E2E.validateEkCoeffs (oracles.decodeEkCoeffs bClient.ek) = 0)
    (hfoC :
      let mP := oracles.kpkeDec bClient.dkPke bClient.ct
      oracles.kpkeEnc bClient.ek mP (oracles.G (mP ++ oracles.H bClient.ek)).2 = bClient.ct)
    (hzC : bClient.zNorm < NobleMlDsa87E2E.dsaGamma1 - NobleMlDsa87E2E.dsaBeta)
    (hhwC : bClient.hintWeight ≤ NobleMlDsa87E2E.dsaOmega)
    (hhvC : NobleMlDsa87E2E.hintBitUnpackValid bClient.hintBytes = true)
    (hhmC : bClient.hintWeight =
      (bClient.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + NobleMlDsa87E2E.dsaK - 1) 0).toNat)
    (hcC : bClient.sigCTilde = oracles.transcriptChall (transcriptDigest bClient.transcript))
    (hekS : NobleMlKem1024E2E.validateEkCoeffs (oracles.decodeEkCoeffs bServer.ek) = 0)
    (hfoS :
      let mP := oracles.kpkeDec bServer.dkPke bServer.ct
      oracles.kpkeEnc bServer.ek mP (oracles.G (mP ++ oracles.H bServer.ek)).2 = bServer.ct)
    (hzS : bServer.zNorm < NobleMlDsa87E2E.dsaGamma1 - NobleMlDsa87E2E.dsaBeta)
    (hhwS : bServer.hintWeight ≤ NobleMlDsa87E2E.dsaOmega)
    (hhvS : NobleMlDsa87E2E.hintBitUnpackValid bServer.hintBytes = true)
    (hhmS : bServer.hintWeight =
      (bServer.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + NobleMlDsa87E2E.dsaK - 1) 0).toNat)
    (hcS : bServer.sigCTilde = oracles.transcriptChall (transcriptDigest bServer.transcript)) :
    let cSt := runHandshake oracles (mkChannelInit .client maxSeq) bClient
    let sSt := runHandshake oracles (mkChannelInit .server maxSeq) bServer
    (∃ rec cSt',
      channelSeal cSt seq aad pt = some (rec, cSt') ∧
      cSt'.lastSeq = seq ∧
      channelOpenRecord sSt aad rec = (true, pt, { sSt with lastSeq := seq })) ∧
    (∃ rec sSt',
      channelSeal sSt seq aad pt = some (rec, sSt') ∧
      sSt'.lastSeq = seq ∧
      channelOpenRecord cSt aad rec = (true, pt, { cSt with lastSeq := seq })) := by
  dsimp only
  have hmax : 0 < maxSeq := by omega
  have hseqU64 : seq < maxCnsa2Seq := by omega
  have hC := cnsa2_channel_handshake_succeeds_exact oracles .client maxSeq bClient
    hmax hmaxLe hekC hfoC hzC hhwC hhvC hhmC hcC
  have hS := cnsa2_channel_handshake_succeeds_exact oracles .server maxSeq bServer
    hmax hmaxLe hekS hfoS hzS hhwS hhvS hhmS hcS
  rcases hC with ⟨_, _, hCphase, hClast, hCmax, _, hCkeys⟩
  rcases hS with ⟨_, _, hSphase, hSlast, hSmax, _, hSkeys⟩
  let cSt := runHandshake oracles (mkChannelInit .client maxSeq) bClient
  let sSt := runHandshake oracles (mkChannelInit .server maxSeq) bServer
  have hKeq : cSt.keys.kTx = sSt.keys.kRx ∧ cSt.keys.ivTx = sSt.keys.ivRx ∧
              cSt.keys.kRx = sSt.keys.kTx ∧ cSt.keys.ivRx = sSt.keys.ivTx := by
    change (runHandshake oracles (mkChannelInit .client maxSeq) bClient).keys.kTx =
             (runHandshake oracles (mkChannelInit .server maxSeq) bServer).keys.kRx ∧
           (runHandshake oracles (mkChannelInit .client maxSeq) bClient).keys.ivTx =
             (runHandshake oracles (mkChannelInit .server maxSeq) bServer).keys.ivRx ∧
           (runHandshake oracles (mkChannelInit .client maxSeq) bClient).keys.kRx =
             (runHandshake oracles (mkChannelInit .server maxSeq) bServer).keys.kTx ∧
           (runHandshake oracles (mkChannelInit .client maxSeq) bClient).keys.ivRx =
             (runHandshake oracles (mkChannelInit .server maxSeq) bServer).keys.ivTx
    rw [hCkeys, hSkeys, hSameK, hTr]
    exact ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · -- Client -> Server record roundtrip
    let nonce := deriveRecordNonce cSt.keys.ivTx seq
    let sealed := NobleChaCha20Poly1305E2E.aeadSeal cSt.keys.kTx nonce aad pt
    let record : ChannelRecord := { seq := seq, ct := sealed.1, tag := sealed.2 }
    have hrecLen : record.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen := by
      simp only [record, sealed, NobleChaCha20Poly1305E2E.aeadSeal_ct_len]; exact hptLen
    refine ⟨record, { cSt with lastSeq := seq }, ?_, rfl, ?_⟩
    · unfold channelSeal
      change (if (runHandshake oracles (mkChannelInit .client maxSeq) bClient).phase == .channelOpen &&
                 decide ((runHandshake oracles (mkChannelInit .client maxSeq) bClient).lastSeq < seq) &&
                 decide (seq < (runHandshake oracles (mkChannelInit .client maxSeq) bClient).maxSeq) &&
                 decide (seq < maxCnsa2Seq) && decide (pt.length ≤ NobleRfc8439Sem.maxAeadPtLen)
              then some (record, { cSt with lastSeq := seq }) else none) = some (record, { cSt with lastSeq := seq })
      rw [hCphase, hClast, hCmax]
      simp [hseqLo, hseqHi, hseqU64, hptLen]
    · unfold channelOpenRecord
      change (if (runHandshake oracles (mkChannelInit .server maxSeq) bServer).phase == .channelOpen &&
                 decide ((runHandshake oracles (mkChannelInit .server maxSeq) bServer).lastSeq < record.seq) &&
                 decide (record.seq < (runHandshake oracles (mkChannelInit .server maxSeq) bServer).maxSeq) &&
                 decide (record.seq < maxCnsa2Seq) && decide (record.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen)
              then
                let n := deriveRecordNonce sSt.keys.ivRx record.seq
                let r := NobleChaCha20Poly1305E2E.aeadOpenWithWipe sSt.keys.kRx n aad (record.ct, record.tag)
                if r.1 then (true, r.2, { sSt with lastSeq := record.seq }) else (false, r.2, sSt)
              else (false, List.replicate record.ct.length 0, sSt)) =
             (true, pt, { sSt with lastSeq := seq })
      rw [hSphase, hSlast, hSmax]
      have hrecSeqLo : 0 < record.seq := hseqLo
      have hrecSeqHi : record.seq < maxSeq := hseqHi
      have hrecSeqU64 : record.seq < maxCnsa2Seq := hseqU64
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true hrecSeqLo,
                 decide_eq_true hrecSeqHi, decide_eq_true hrecSeqU64,
                 decide_eq_true hrecLen, ↓reduceIte, record]
      rw [← hKeq.1, ← hKeq.2.1]
      rw [NobleChaCha20Poly1305E2E.aead_open_with_wipe_roundtrip]
      rfl
  · -- Server -> Client record roundtrip
    let nonce := deriveRecordNonce sSt.keys.ivTx seq
    let sealed := NobleChaCha20Poly1305E2E.aeadSeal sSt.keys.kTx nonce aad pt
    let record : ChannelRecord := { seq := seq, ct := sealed.1, tag := sealed.2 }
    have hrecLen : record.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen := by
      simp only [record, sealed, NobleChaCha20Poly1305E2E.aeadSeal_ct_len]; exact hptLen
    refine ⟨record, { sSt with lastSeq := seq }, ?_, rfl, ?_⟩
    · unfold channelSeal
      change (if (runHandshake oracles (mkChannelInit .server maxSeq) bServer).phase == .channelOpen &&
                 decide ((runHandshake oracles (mkChannelInit .server maxSeq) bServer).lastSeq < seq) &&
                 decide (seq < (runHandshake oracles (mkChannelInit .server maxSeq) bServer).maxSeq) &&
                 decide (seq < maxCnsa2Seq) && decide (pt.length ≤ NobleRfc8439Sem.maxAeadPtLen)
              then some (record, { sSt with lastSeq := seq }) else none) = some (record, { sSt with lastSeq := seq })
      rw [hSphase, hSlast, hSmax]
      simp [hseqLo, hseqHi, hseqU64, hptLen]
    · unfold channelOpenRecord
      change (if (runHandshake oracles (mkChannelInit .client maxSeq) bClient).phase == .channelOpen &&
                 decide ((runHandshake oracles (mkChannelInit .client maxSeq) bClient).lastSeq < record.seq) &&
                 decide (record.seq < (runHandshake oracles (mkChannelInit .client maxSeq) bClient).maxSeq) &&
                 decide (record.seq < maxCnsa2Seq) && decide (record.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen)
              then
                let n := deriveRecordNonce cSt.keys.ivRx record.seq
                let r := NobleChaCha20Poly1305E2E.aeadOpenWithWipe cSt.keys.kRx n aad (record.ct, record.tag)
                if r.1 then (true, r.2, { cSt with lastSeq := record.seq }) else (false, r.2, cSt)
              else (false, List.replicate record.ct.length 0, cSt)) =
             (true, pt, { cSt with lastSeq := seq })
      rw [hCphase, hClast, hCmax]
      have hrecSeqLo : 0 < record.seq := hseqLo
      have hrecSeqHi : record.seq < maxSeq := hseqHi
      have hrecSeqU64 : record.seq < maxCnsa2Seq := hseqU64
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true hrecSeqLo,
                 decide_eq_true hrecSeqHi, decide_eq_true hrecSeqU64,
                 decide_eq_true hrecLen, ↓reduceIte, record]
      rw [hKeq.2.2.1, hKeq.2.2.2]
      rw [NobleChaCha20Poly1305E2E.aead_open_with_wipe_roundtrip]
      rfl

/-- **Theorem 4 (`cnsa2_channel_fail_closed_ek_invalid`)**:
Fail-closed FIPS 203 §7.2 `ek` gate: if ANY decoded 12-bit coefficient of `ek` is `≥ 3329`
OR `(decodeEkCoeffs ek).length ≠ 1024`, `runHandshake` fails closed to `channelClosed`
with `zeroChannelKeys`! -/
theorem cnsa2_channel_fail_closed_ek_invalid
    (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle)
    (hbad : (∃ c ∈ oracles.decodeEkCoeffs b.ek, NobleMlKem1024E2E.kemQ ≤ c) ∨
            (oracles.decodeEkCoeffs b.ek).length ≠ 1024) :
    let out := runHandshake oracles st b
    out.phase = .channelClosed ∧ out.keys = zeroChannelKeys := by
  have hvh : handshakeVerify oracles st b = { state := closeChannel st, sharedSecret := [] } := by
    unfold handshakeVerify
    by_cases hph : (st.phase != .handshakeInit) = true
    · rw [hph]; rfl
    · simp only [hph]
      have hnone : NobleMlKem1024E2E.mlKemDecaps oracles.G oracles.H oracles.J
          oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
          b.dkPke b.ek b.z b.ct = none := by
        rcases hbad with ⟨c, hmem, hge⟩ | hlen
        · exact NobleMlKem1024E2E.mlKemDecaps_rejects_ek_coeff_ge_q
            oracles.G oracles.H oracles.J oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
            b.dkPke b.ek b.z b.ct c hmem hge
        · exact NobleMlKem1024E2E.mlKemDecaps_rejects_ek_wrong_len
            oracles.G oracles.H oracles.J oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
            b.dkPke b.ek b.z b.ct hlen
      rw [hnone]
      rfl
  dsimp only [runHandshake]
  rw [hvh]
  simp [handshakeFinalize, closeChannel]

/-- **Theorem 5 (`cnsa2_channel_ct_1bit_tamper_fo_implicit_reject`)**:
1-bit tamper on the ML-KEM-1024 ciphertext `ct` deterministically yields the Fujisaki-Okamoto
implicit-rejection secret `J(z || badCt)` inside `handshakeVerify` (zero leak of `K'`). -/
theorem cnsa2_channel_ct_1bit_tamper_fo_implicit_reject
    (oracles : HandshakeOracles) (role : ChannelRole) (maxSeq : Nat) (b : HandshakeBundle)
    (hek : NobleMlKem1024E2E.validateEkCoeffs (oracles.decodeEkCoeffs b.ek) = 0)
    (idx bit : Nat) (hidx : idx < b.ct.length) (hbit : bit < 8)
    (hreenc :
      let badCt := flipByteBit b.ct idx bit
      let mPrime := oracles.kpkeDec b.dkPke badCt
      oracles.kpkeEnc b.ek mPrime (oracles.G (mPrime ++ oracles.H b.ek)).2 = b.ct) :
    let badCt := flipByteBit b.ct idx bit
    let bBad := { b with ct := badCt }
    let vh := handshakeVerify oracles (mkChannelInit role maxSeq) bBad
    vh.sharedSecret = oracles.J (b.z ++ badCt) ∨ vh.state.phase = .channelClosed := by
  dsimp only at hreenc ⊢
  have hfo := NobleMlKem1024E2E.mlKemDecaps_one_bit_flip_implicit_reject
    oracles.G oracles.H oracles.J oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
    b.dkPke b.ek b.z b.ct hek idx bit hidx hbit hreenc
  unfold handshakeVerify mkChannelInit
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hfo]
  dsimp only
  cases NobleMlDsa87E2E.mlDsa87VerifyCheck b.zNorm b.hintWeight b.hintBytes
      b.sigCTilde (oracles.transcriptChall (transcriptDigest b.transcript))
  · right; rfl
  · left; rfl

/-- **Theorem 6 (`cnsa2_channel_fail_closed_sig_or_hint_tamper`)**:
Fail-closed ML-DSA-87 handshake gate: ANY of the following signature or FIPS 204 §7.2
`HintBitUnpack` tampers forces `runHandshake` into `channelClosed` with `zeroChannelKeys`:
  1. 1-bit tamper on 64-byte challenge hash `sigCTilde`,
  2. Response norm violation (`zNorm ≥ γ1 - β = 524168`),
  3. Hint weight overflow (`hintWeight > ω = 75`),
  4. Non-monotonic cumulative hint cuts,
  5. Non-monotonic per-polynomial hint indices, or
  6. Non-zero trailing hint padding byte. -/
theorem cnsa2_channel_fail_closed_sig_or_hint_tamper
    (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle)
    (htamper :
      NobleMlDsa87E2E.mlDsa87VerifyCheck b.zNorm b.hintWeight b.hintBytes
        b.sigCTilde (oracles.transcriptChall (transcriptDigest b.transcript)) = false) :
    let out := runHandshake oracles st b
    out.phase = .channelClosed ∧ out.keys = zeroChannelKeys := by
  have hvh : handshakeVerify oracles st b = { state := closeChannel st, sharedSecret := [] } := by
    unfold handshakeVerify
    by_cases hph : (st.phase != .handshakeInit) = true
    · rw [hph]; rfl
    · simp only [hph]
      rw [htamper]
      cases NobleMlKem1024E2E.mlKemDecaps oracles.G oracles.H oracles.J
          oracles.kpkeEnc oracles.kpkeDec oracles.decodeEkCoeffs
          b.dkPke b.ek b.z b.ct <;> rfl
  dsimp only [runHandshake]
  rw [hvh]
  simp [handshakeFinalize, closeChannel]

/-- Corollary 6a: 1-bit tamper on ML-DSA-87 64-byte challenge hash `sigCTilde` fails closed. -/
theorem cnsa2_channel_fail_closed_sig_1bit_tamper
    (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle)
    (hlen : (oracles.transcriptChall (transcriptDigest b.transcript)).length = 64)
    (idx bit : Nat) (hidx : idx < 64) (hbit : bit < 8)
    (hflip : b.sigCTilde = flipByteBit (oracles.transcriptChall (transcriptDigest b.transcript)) idx bit) :
    let out := runHandshake oracles st b
    out.phase = .channelClosed ∧ out.keys = zeroChannelKeys := by
  apply cnsa2_channel_fail_closed_sig_or_hint_tamper
  rw [hflip]
  have hsymm :
      NobleMlDsa87E2E.mlDsa87VerifyCheck b.zNorm b.hintWeight b.hintBytes
        (flipByteBit (oracles.transcriptChall (transcriptDigest b.transcript)) idx bit)
        (oracles.transcriptChall (transcriptDigest b.transcript)) =
      NobleMlDsa87E2E.mlDsa87VerifyCheck b.zNorm b.hintWeight b.hintBytes
        (oracles.transcriptChall (transcriptDigest b.transcript))
        (flipByteBit (oracles.transcriptChall (transcriptDigest b.transcript)) idx bit) := by
    unfold NobleMlDsa87E2E.mlDsa87VerifyCheck
    rw [ctEqBytes_symm]
  rw [hsymm]
  exact NobleMlDsa87E2E.mldsa87_rejects_1bit_challenge_tamper
    b.zNorm b.hintWeight b.hintBytes _ hlen idx bit hidx hbit

/-- Corollary 6b: Non-zero trailing byte in FIPS 204 §7.2 `HintBitUnpack` fails closed. -/
theorem cnsa2_channel_fail_closed_hint_padding_tamper
    (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle)
    (j : Nat)
    (hlo : (b.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + NobleMlDsa87E2E.dsaK - 1) 0).toNat ≤ j)
    (hhi : j < NobleMlDsa87E2E.dsaOmega)
    (hnz : b.hintBytes.getD j 0 ≠ 0) :
    let out := runHandshake oracles st b
    out.phase = .channelClosed ∧ out.keys = zeroChannelKeys :=
  cnsa2_channel_fail_closed_sig_or_hint_tamper oracles st b
    (NobleMlDsa87E2E.mldsa87_rejects_trailing_nonzero_hint_padding
      b.zNorm b.hintWeight b.hintBytes b.sigCTilde
      (oracles.transcriptChall (transcriptDigest b.transcript)) j hlo hhi hnz).2

/-- Corollary 6c: Non-monotonic per-polynomial indices in FIPS 204 §7.2 `HintBitUnpack` fail closed. -/
theorem cnsa2_channel_fail_closed_hint_nonmonotonic
    (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle)
    (i j : Nat) (hi : i < NobleMlDsa87E2E.dsaK)
    (hlo : (if i = 0 then 0 else (b.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + i - 1) 0).toNat) ≤ j)
    (hhi : j + 1 < (b.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + i) 0).toNat)
    (hnoninc : (b.hintBytes.getD (j + 1) 0).toNat ≤ (b.hintBytes.getD j 0).toNat) :
    let out := runHandshake oracles st b
    out.phase = .channelClosed ∧ out.keys = zeroChannelKeys :=
  cnsa2_channel_fail_closed_sig_or_hint_tamper oracles st b
    (NobleMlDsa87E2E.mldsa87_rejects_nonmonotonic_hint_indices
      b.zNorm b.hintWeight b.hintBytes b.sigCTilde
      (oracles.transcriptChall (transcriptDigest b.transcript)) i j hi hlo hhi hnoninc).2

/-- **Theorem 7 (`cnsa2_channel_fail_closed_transcript_tamper`)**:
Whenever tampering with the handshake transcript changes the expected challenge hash
(`oracles.transcriptChall (transcriptDigest badTranscript) ≠ b.sigCTilde`), `runHandshake`
fails closed into `channelClosed` with `zeroChannelKeys`. -/
theorem cnsa2_channel_fail_closed_transcript_tamper
    (oracles : HandshakeOracles) (st : ChannelState) (b : HandshakeBundle)
    (badTranscript : List UInt8)
    (hne : b.sigCTilde ≠ oracles.transcriptChall (transcriptDigest badTranscript)) :
    let out := runHandshake oracles st { b with transcript := badTranscript }
    out.phase = .channelClosed ∧ out.keys = zeroChannelKeys := by
  apply cnsa2_channel_fail_closed_sig_or_hint_tamper
  unfold NobleMlDsa87E2E.mlDsa87VerifyCheck
  have hf : ctEqBytes b.sigCTilde (oracles.transcriptChall (transcriptDigest badTranscript)) = false := by
    cases h : ctEqBytes b.sigCTilde (oracles.transcriptChall (transcriptDigest badTranscript))
    · rfl
    · exact absurd ((ctEqBytes_iff_eq _ _).mp h) hne
  rw [hf]
  simp

/-- Concrete pure-kernel `rfl` proof that a 1-bit flip on a handshake transcript changes
`transcriptDigest` (`SHA3-256`). -/
theorem cnsa2_channel_transcript_1bit_tamper_concrete :
    let tr : List UInt8 := [0x43, 0x4e, 0x53, 0x41, 0x32, 0x2e, 0x30]
    let badTr := flipByteBit tr 0 0
    ctEqBytes (transcriptDigest tr) (transcriptDigest badTr) = false ∧
    transcriptDigest tr ≠ transcriptDigest badTr :=
  ⟨rfl, by intro h; exact absurd ((ctEqBytes_iff_eq _ _).mpr h) (by decide)⟩

/-- **Theorem 8 (`cnsa2_channel_fail_closed_aead_tag_1bit_tamper`)**:
Flipping ANY bit (`bit < 8`) at ANY byte position (`idx < 16`) in a sealed record's 16-byte
Poly1305 tag causes `channelOpenRecord` to fail closed: returns `(false, List.replicate pt.length 0, st)`
with ZERO leaked plaintext bytes AND channel state (`lastSeq`, `phase`, `keys`) strictly unmutated! -/
theorem cnsa2_channel_fail_closed_aead_tag_1bit_tamper
    (st : ChannelState) (seq : Nat) (aad pt : List UInt8)
    (idx bit : Nat) (hidx : idx < 16) (hbit : bit < 8) :
    let nonce := deriveRecordNonce st.keys.ivRx seq
    let sealed := NobleChaCha20Poly1305E2E.aeadSeal st.keys.kRx nonce aad pt
    let badRec : ChannelRecord := { seq := seq, ct := sealed.1, tag := flipByteBit sealed.2 idx bit }
    let res := channelOpenRecord st aad badRec
    res = (false, List.replicate pt.length 0, st) ∧
    (∀ b ∈ res.2.1, b = 0) := by
  dsimp only
  have hctLen : (NobleChaCha20Poly1305E2E.aeadSeal st.keys.kRx
      (deriveRecordNonce st.keys.ivRx seq) aad pt).1.length = pt.length :=
    NobleChaCha20Poly1305E2E.aeadSeal_ct_len _ _ _ _
  have htamper := NobleChaCha20Poly1305E2E.aead_tag_bitflip_fails_closed
    st.keys.kRx (deriveRecordNonce st.keys.ivRx seq) aad pt idx bit hidx hbit
  dsimp only at htamper
  unfold channelOpenRecord
  by_cases hcond : (st.phase == .channelOpen && decide (st.lastSeq < seq) && decide (seq < st.maxSeq) &&
      decide (seq < maxCnsa2Seq) &&
      decide ((NobleChaCha20Poly1305E2E.aeadSeal st.keys.kRx (deriveRecordNonce st.keys.ivRx seq) aad pt).1.length ≤
        NobleRfc8439Sem.maxAeadPtLen)) = true
  · rw [hcond]
    simp only [↓reduceIte]
    rw [htamper.2.1]
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    intro b hb
    exact List.eq_of_mem_replicate hb
  · have hf : (st.phase == .channelOpen && decide (st.lastSeq < seq) && decide (seq < st.maxSeq) &&
        decide (seq < maxCnsa2Seq) &&
        decide ((NobleChaCha20Poly1305E2E.aeadSeal st.keys.kRx (deriveRecordNonce st.keys.ivRx seq) aad pt).1.length ≤
          NobleRfc8439Sem.maxAeadPtLen)) = false := by
      cases h : (st.phase == .channelOpen && decide (st.lastSeq < seq) && decide (seq < st.maxSeq) &&
          decide (seq < maxCnsa2Seq) &&
          decide ((NobleChaCha20Poly1305E2E.aeadSeal st.keys.kRx (deriveRecordNonce st.keys.ivRx seq) aad pt).1.length ≤
            NobleRfc8439Sem.maxAeadPtLen))
      · rfl
      · exact absurd h hcond
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte, hctLen, true_and]
    intro b hb
    exact List.eq_of_mem_replicate hb

/-- **Theorem 9 (`cnsa2_channel_anti_replay_and_anti_exhaustion`)**:
Strict Anti-Replay, Anti-Exhaustion, and Closed-Channel Invariant:
  1. Replaying ANY sequence number `rec.seq ≤ st.lastSeq` fails closed: returns
     `(false, List.replicate rec.ct.length 0, st)` without mutating `st` and with zero leaked bytes.
  2. Exceeding or hitting nonce exhaustion `st.maxSeq ≤ rec.seq` fails closed: returns
     `(false, List.replicate rec.ct.length 0, st)` without mutating `st` and with zero leaked bytes.
  3. Attempting to open on any non-`channelOpen` phase (e.g. `channelClosed`) fails closed
     without mutating `st` and with zero leaked bytes.
  4. Immediately replaying a just-accepted valid record ALWAYS fails closed! -/
theorem cnsa2_channel_anti_replay_and_anti_exhaustion
    (st : ChannelState) (aad : List UInt8) (rec : ChannelRecord) :
    (rec.seq ≤ st.lastSeq →
      channelOpenRecord st aad rec = (false, List.replicate rec.ct.length 0, st) ∧
      ∀ b ∈ (channelOpenRecord st aad rec).2.1, b = 0) ∧
    (st.maxSeq ≤ rec.seq →
      channelOpenRecord st aad rec = (false, List.replicate rec.ct.length 0, st) ∧
      ∀ b ∈ (channelOpenRecord st aad rec).2.1, b = 0) ∧
    (st.phase ≠ .channelOpen →
      channelOpenRecord st aad rec = (false, List.replicate rec.ct.length 0, st) ∧
      ∀ b ∈ (channelOpenRecord st aad rec).2.1, b = 0) ∧
    (∀ pt st', channelOpenRecord st aad rec = (true, pt, st') →
      channelOpenRecord st' aad rec = (false, List.replicate rec.ct.length 0, st')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hrep
    have hf : decide (st.lastSeq < rec.seq) = false := decide_eq_false (by omega)
    unfold channelOpenRecord
    rw [hf]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, true_and]
    intro b hb; exact List.eq_of_mem_replicate hb
  · intro hexh
    have hf : decide (rec.seq < st.maxSeq) = false := decide_eq_false (by omega)
    unfold channelOpenRecord
    rw [hf]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, true_and]
    intro b hb; exact List.eq_of_mem_replicate hb
  · intro hph
    have hf : (st.phase == .channelOpen) = false := beq_false_of_ne hph
    unfold channelOpenRecord
    rw [hf]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, true_and]
    intro b hb; exact List.eq_of_mem_replicate hb
  · intro pt st' hacc
    unfold channelOpenRecord at hacc
    split at hacc
    · dsimp only at hacc
      split at hacc
      · simp only [Prod.mk.injEq] at hacc
        rcases hacc with ⟨_, _, rfl⟩
        unfold channelOpenRecord
        simp
      · simp at hacc
    · simp at hacc

/-- **Theorem 10 (`cnsa2_channel_direction_domain_separation`)**:
Domain-Separated Key Directionality (anti-reflection):
  1. For ALL `purpose`, `sharedSecret`, `transcriptHash`, the client-to-server (`dir = 0x01`)
     and server-to-client (`dir = 0x02`) key-schedule transcript inputs are strictly distinct.
  2. Their FIPS 202 `SHAKE256` (`r = 136`, `dom = 0x1F`) padded `pad10*1` first blocks differ
     at byte 4 (`0x01 ≠ 0x02`) for ALL inputs.
  3. Concrete pure-kernel `rfl` witness verifying that `deriveDirKey .clientToServer` and
     `deriveDirKey .serverToClient` (and `deriveDirIv`) produce distinct `SHAKE256` outputs! -/
theorem cnsa2_channel_direction_domain_separation
    (purpose : KeyPurpose) (sharedSecret transcriptHash : List UInt8) :
    kdfDomainInput .clientToServer purpose sharedSecret transcriptHash ≠
      kdfDomainInput .serverToClient purpose sharedSecret transcriptHash ∧
    NobleSha3ShakeE2E.pad10star1Blocks 136 0x1F
      (kdfDomainInput .clientToServer purpose sharedSecret transcriptHash) ≠
    NobleSha3ShakeE2E.pad10star1Blocks 136 0x1F
      (kdfDomainInput .serverToClient purpose sharedSecret transcriptHash) := by
  have hInNe : kdfDomainInput .clientToServer purpose sharedSecret transcriptHash ≠
      kdfDomainInput .serverToClient purpose sharedSecret transcriptHash := by
    intro h
    unfold kdfDomainInput directionTag at h
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd h.2.2.2.2.1 (by decide)
  refine ⟨hInNe, ?_⟩
  intro hblk
  have hhead := congrArg (fun bs => (bs.headD []).getD 4 0) hblk
  have hbyte : ∀ (dir : ChannelDirection),
      ((NobleSha3ShakeE2E.pad10star1Blocks 136 0x1F
          (kdfDomainInput dir purpose sharedSecret transcriptHash)).headD []).getD 4 0 =
        directionTag dir := by
    intro dir
    unfold NobleSha3ShakeE2E.pad10star1Blocks NobleSha3ShakeE2E.pad10star1BlocksAux
    split
    · simp only [List.headD_cons]
      unfold NobleSha3ShakeE2E.pad10star1FinalBlock
      split <;> simp [kdfDomainInput]
    · simp [kdfDomainInput]
  rw [hbyte .clientToServer, hbyte .serverToClient] at hhead
  exact absurd hhead (by decide)

/-- Concrete pure-kernel `rfl` proof of directional `SHAKE256` key & IV separation. -/
theorem cnsa2_channel_direction_concrete_separation :
    let ss : List UInt8 := [0x11, 0x22, 0x33, 0x44]
    let tr : List UInt8 := [0xaa, 0xbb, 0xcc, 0xdd]
    ctEqBytes (deriveDirKey .clientToServer ss tr) (deriveDirKey .serverToClient ss tr) = false ∧
    ctEqBytes (deriveDirIv  .clientToServer ss tr) (deriveDirIv  .serverToClient ss tr) = false :=
  ⟨rfl, rfl⟩

private def nonvacHintBytes : List UInt8 :=
  [3, 9] ++ List.replicate 73 0 ++ List.replicate 8 2

private def nonvacOracles : HandshakeOracles where
  G := fun input => (NobleSha3ShakeE2E.sha3_256 input, [0x77, 0x88])
  H := NobleSha3ShakeE2E.sha3_256
  J := NobleSha3ShakeE2E.sha3_256
  kpkeEnc := fun _ek m _r => m
  kpkeDec := fun _dk ct => ct
  decodeEkCoeffs := fun _ => List.replicate 1024 17
  transcriptChall := fun trHash => trHash ++ trHash

private def nonvacTranscript : List UInt8 := [0x43, 0x4e, 0x53, 0x41, 0x32]

private def nonvacClientBundle : HandshakeBundle where
  dkPke      := [0x01]
  ek         := [0x02]
  z          := [0x11]
  ct         := [0xaa, 0xbb, 0xcc, 0xdd]
  transcript := nonvacTranscript
  zNorm      := 1234
  hintWeight := 2
  hintBytes  := nonvacHintBytes
  sigCTilde  := nonvacOracles.transcriptChall (transcriptDigest nonvacTranscript)

private def nonvacServerBundle : HandshakeBundle :=
  { nonvacClientBundle with dkPke := [0x03], z := [0x22] }

private theorem nonvac_ek_valid :
    NobleMlKem1024E2E.validateEkCoeffs (List.replicate 1024 17) = 0 :=
  (NobleMlKem1024E2E.validateEkCoeffs_accept_iff (List.replicate 1024 17)).mpr
    ⟨List.length_replicate, fun c hc => by
      have h17 := List.eq_of_mem_replicate hc
      subst h17; decide⟩

/-- Constructive `NobleNonVacuous` witness proving ALL preconditions of the composed CNSA 2.0
handshake + record roundtrip (`cnsa2_channel_handshake_and_record_roundtrip`) are jointly
satisfiable by a full `(HandshakeOracles, maxSeq, seq, bClient, bServer, aad, pt)` tuple —
including `hfoC`, `hfoS`, `hSameK`, `validateEkCoeffs`, and `mlDsa87VerifyCheck` — producing
real `channelOpen` client/server states that roundtrip a non-empty payload verbatim! -/
theorem cnsa2_channel_e2e_nonvacuous :
    NobleNonVacuous (fun p : HandshakeOracles × Nat × Nat × HandshakeBundle × HandshakeBundle ×
        List UInt8 × List UInt8 =>
      let (oracles, maxSeq, seq, bClient, bServer, aad, pt) := p
      0 < seq ∧ seq < maxSeq ∧
      bClient.transcript = bServer.transcript ∧
      (oracles.G (oracles.kpkeDec bClient.dkPke bClient.ct ++ oracles.H bClient.ek)).1 =
        (oracles.G (oracles.kpkeDec bServer.dkPke bServer.ct ++ oracles.H bServer.ek)).1 ∧
      NobleMlKem1024E2E.validateEkCoeffs (oracles.decodeEkCoeffs bClient.ek) = 0 ∧
      oracles.kpkeEnc bClient.ek (oracles.kpkeDec bClient.dkPke bClient.ct)
        (oracles.G (oracles.kpkeDec bClient.dkPke bClient.ct ++ oracles.H bClient.ek)).2 = bClient.ct ∧
      NobleMlDsa87E2E.mlDsa87VerifyCheck bClient.zNorm bClient.hintWeight bClient.hintBytes
        bClient.sigCTilde (oracles.transcriptChall (transcriptDigest bClient.transcript)) = true ∧
      NobleMlKem1024E2E.validateEkCoeffs (oracles.decodeEkCoeffs bServer.ek) = 0 ∧
      oracles.kpkeEnc bServer.ek (oracles.kpkeDec bServer.dkPke bServer.ct)
        (oracles.G (oracles.kpkeDec bServer.dkPke bServer.ct ++ oracles.H bServer.ek)).2 = bServer.ct ∧
      NobleMlDsa87E2E.mlDsa87VerifyCheck bServer.zNorm bServer.hintWeight bServer.hintBytes
        bServer.sigCTilde (oracles.transcriptChall (transcriptDigest bServer.transcript)) = true ∧
      let cSt := runHandshake oracles (mkChannelInit .client maxSeq) bClient
      let sSt := runHandshake oracles (mkChannelInit .server maxSeq) bServer
      cSt.phase = .channelOpen ∧
      sSt.phase = .channelOpen ∧
      (∃ rec cSt',
        channelSeal cSt seq aad pt = some (rec, cSt') ∧
        cSt'.lastSeq = seq ∧
        channelOpenRecord sSt aad rec = (true, pt, { sSt with lastSeq := seq })) ∧
      (∃ rec sSt',
        channelSeal sSt seq aad pt = some (rec, sSt') ∧
        sSt'.lastSeq = seq ∧
        channelOpenRecord cSt aad rec = (true, pt, { cSt with lastSeq := seq }))) := by
  have hzC : nonvacClientBundle.zNorm < NobleMlDsa87E2E.dsaGamma1 - NobleMlDsa87E2E.dsaBeta := by decide
  have hhwC : nonvacClientBundle.hintWeight ≤ NobleMlDsa87E2E.dsaOmega := by decide
  have hhvC : NobleMlDsa87E2E.hintBitUnpackValid nonvacClientBundle.hintBytes = true := rfl
  have hhmC : nonvacClientBundle.hintWeight =
      (nonvacClientBundle.hintBytes.getD (NobleMlDsa87E2E.dsaOmega + NobleMlDsa87E2E.dsaK - 1) 0).toNat := by
    decide
  have hdsaC : NobleMlDsa87E2E.mlDsa87VerifyCheck nonvacClientBundle.zNorm nonvacClientBundle.hintWeight
      nonvacClientBundle.hintBytes nonvacClientBundle.sigCTilde
      (nonvacOracles.transcriptChall (transcriptDigest nonvacClientBundle.transcript)) = true :=
    (NobleMlDsa87E2E.mldsa87_verify_accept_iff _ _ _ _ _).mpr ⟨hzC, hhwC, hhvC, hhmC, rfl⟩
  have hOpenC := (cnsa2_channel_handshake_succeeds_exact nonvacOracles .client 1024 nonvacClientBundle
    (by decide) (by decide) nonvac_ek_valid rfl hzC hhwC hhvC hhmC rfl).2.2.1
  have hOpenS := (cnsa2_channel_handshake_succeeds_exact nonvacOracles .server 1024 nonvacServerBundle
    (by decide) (by decide) nonvac_ek_valid rfl hzC hhwC hhvC hhmC rfl).2.2.1
  have hRt := cnsa2_channel_handshake_and_record_roundtrip nonvacOracles 1024 1
    nonvacClientBundle nonvacServerBundle [0x0a, 0x0b] [0xde, 0xad, 0xbe, 0xef]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
    nonvac_ek_valid rfl hzC hhwC hhvC hhmC rfl
    nonvac_ek_valid rfl hzC hhwC hhvC hhmC rfl
  exact noble_nonvacuous_of_witness
    (nonvacOracles, 1024, 1, nonvacClientBundle, nonvacServerBundle, [0x0a, 0x0b], [0xde, 0xad, 0xbe, 0xef])
    ⟨by decide, by decide, rfl, rfl, nonvac_ek_valid, rfl, hdsaC,
     nonvac_ek_valid, rfl, hdsaC, hOpenC, hOpenS, hRt.1, hRt.2⟩

/-! ============================================================================
    SECTION 5: Verbatim 666-Byte x86-64 Channel Record Gate Hardware Refinement
               & Concrete Anti-Replay, Anti-Exhaustion, and 1-Bit Tamper Controls
    ============================================================================ -/

private theorem evalSW_pair_chan (lt : List LinkEntry) (s1 s2 : StoreWorldStmt)
    (env : SlotEnv) (w : World) {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem bv_ult_and_eq_accept (a b c : Bool) :
    (((if a then 1#64 else 0#64) &&& (if b then 1#64 else 0#64)) &&&
      (if c then 1#64 else 0#64) != 0#64) = (a && b && c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact symbolic evaluation of `cnsa2ChannelGateProg`:
accepts iff `lastSeq < seq` (unsigned) ∧ `seq < maxSeq` (unsigned) ∧ `ctWordPairDiff = 0#64`.
- Accept: returns `0#64` and updates `hdr[0..8) := seq` (preserving `out`).
- Reject: returns `-43#64` and wipes `out[0..16) := 0` (preserving `hdr[0..8)`). -/
private theorem cnsa2ChannelGateProg_eval_exact (hdr out seq maxSeq : BitVec 64) (mem : Mem) :
    let lastSeq := readU64 mem hdr
    let compLo  := readU64 mem (hdr + 8#64)
    let compHi  := readU64 mem (hdr + 16#64)
    let expLo   := readU64 mem (hdr + 24#64)
    let expHi   := readU64 mem (hdr + 32#64)
    let accept  := lastSeq.ult seq && seq.ult maxSeq &&
                   (ctWordPairDiff compLo compHi expLo expHi == 0#64)
    evalStoreWorldProg cnsa2ChannelGateProg [] hdr out seq maxSeq mem =
      if accept then
        (0#64, writeU64 mem hdr seq)
      else
        ((-43#64 : BitVec 64), writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64) := by
  dsimp only [ctWordPairDiff]
  let lastSeq := readU64 mem hdr
  let compLo  := readU64 mem (hdr + 8#64)
  let compHi  := readU64 mem (hdr + 16#64)
  let expLo   := readU64 mem (hdr + 24#64)
  let expHi   := readU64 mem (hdr + 32#64)
  let gtLast : BitVec 64 := if lastSeq.ult seq then 1#64 else 0#64
  let ltMax  : BitVec 64 := if seq.ult maxSeq then 1#64 else 0#64
  let seqOk  : BitVec 64 := gtLast &&& ltMax
  let xLo    : BitVec 64 := compLo ^^^ expLo
  let xHi    : BitVec 64 := compHi ^^^ expHi
  let diff   : BitVec 64 := xLo ||| xHi
  let tagOk  : BitVec 64 := if diff == 0#64 then 1#64 else 0#64
  let accBv  : BitVec 64 := seqOk &&& tagOk
  let e0 := initSlotEnv hdr out seq maxSeq
  let eC := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e0
              4 0#64) 5 8#64) 6 16#64) 7 24#64) 8 32#64
  let eL := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eC
              9 lastSeq) 10 compLo) 11 compHi) 12 expLo) 13 expHi
  let eS := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eL
              14 gtLast) 15 ltMax) 16 seqOk) 17 xLo) 18 xHi
  let eD0 := updateSlot (updateSlot (updateSlot (updateSlot eS
              19 diff) 20 tagOk) 21 accBv) 22 0xffffffffffffffd5#64
  let w0 : World := { mem := mem }
  have hC : evalStoreWorldStmt [] gateConsts e0 w0 = (eC, w0) := rfl
  have hL : evalStoreWorldStmt [] gateLoads eC w0 = (eL, w0) := by
    have h0 : hdr + 0#64 = hdr := BitVec.add_zero hdr
    change (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eC
              9 (readU64 mem (hdr + 0#64))) 10 compLo) 11 compHi) 12 expLo) 13 expHi, w0) = (eL, w0)
    rw [h0]
  have hS : evalStoreWorldStmt [] gateSeqAndTagDiff eL w0 = (eS, w0) := rfl
  have hD : evalStoreWorldStmt [] gateDecideAndCommit eS w0 =
      if accBv != 0#64 then
        (updateSlot eD0 22 0#64, { w0 with mem := writeU64 mem hdr seq })
      else
        (eD0, { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 }) := by
    have hh0 : hdr + 0#64 = hdr := BitVec.add_zero hdr
    have ho0 : out + 0#64 = out := BitVec.add_zero out
    change (if accBv != 0#64 then
              (updateSlot eD0 22 0#64, { w0 with mem := writeU64 mem (hdr + 0#64) seq })
            else
              (eD0, { w0 with mem := writeU64 (writeU64 mem (out + 0#64) 0#64) (out + 8#64) 0#64 })) = _
    rw [hh0, ho0]
  have hbody := evalSW_pair_chan [] _ _ e0 w0
    (evalSW_pair_chan [] _ _ e0 w0 hC hL)
    (evalSW_pair_chan [] _ _ eL w0 hS hD)
  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] cnsa2ChannelGateProg.body (initSlotEnv hdr out seq maxSeq) { mem := mem } =
        (if accBv != 0#64 then
          (updateSlot eD0 22 0#64, { w0 with mem := writeU64 mem hdr seq })
        else
          (eD0, { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 })) from hbody]
  have haccEq : (accBv != 0#64) =
      (lastSeq.ult seq && seq.ult maxSeq && (diff == 0#64)) :=
    bv_ult_and_eq_accept (lastSeq.ult seq) (seq.ult maxSeq) (diff == 0#64)
  rw [haccEq]
  cases hc : (lastSeq.ult seq && seq.ult maxSeq && (diff == 0#64))
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

private theorem writeU8Bv_zero_chan (m : Mem) (addr : BitVec 64) :
    writeU8Bv m addr 0#8 addr = 0 := by
  simp [writeU8Bv, writeU8]

private theorem writeU8Bv_other_chan (m : Mem) {a1 a2 : BitVec 64} (v : BitVec 8) (hne : a1 ≠ a2) :
    writeU8Bv m a2 v a1 = m a1 := by
  simp [writeU8Bv, writeU8, beq_false_of_ne hne]

private theorem bv64_add_ne_small_chan (base : BitVec 64) {i j : Nat}
    (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at hnat
  have hlt := base.isLt
  omega

private theorem writeU64_zero_byte_chan (m : Mem) (base : BitVec 64) (k : Nat) (hk : k < 8) :
    writeU64 m base 0#64 (base + BitVec.ofNat 64 k) = 0 := by
  unfold writeU64
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [BitVec.add_zero]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    rw [writeU8Bv_other_chan _ _ (by simp)]
    exact writeU8Bv_zero_chan m base
  · rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 1) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 1) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 1) (j := 5) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 1) (j := 4) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 1) (j := 3) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 1) (j := 2) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_chan _ (base + 1#64)
  · rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 2) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 2) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 2) (j := 5) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 2) (j := 4) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 2) (j := 3) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_chan _ (base + 2#64)
  · rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 3) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 3) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 3) (j := 5) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 3) (j := 4) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_chan _ (base + 3#64)
  · rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 4) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 4) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 4) (j := 5) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_chan _ (base + 4#64)
  · rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 5) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 5) (j := 6) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_chan _ (base + 5#64)
  · rw [writeU8Bv_other_chan _ _ (bv64_add_ne_small_chan base (i := 6) (j := 7) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_chan _ (base + 6#64)
  · exact writeU8Bv_zero_chan _ (base + 7#64)

private theorem writeU64_hi_preserves_lo_chan (m : Mem) (base : BitVec 64) (k : Nat) (hk : k < 8) :
    writeU64 m (base + 8#64) 0#64 (base + BitVec.ofNat 64 k) = m (base + BitVec.ofNat 64 k) := by
  have hassoc : ∀ j : Nat, (base + 8#64) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (8 + j) := by
    intro j
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold writeU64
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 7]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 6]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 5]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 4]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 3]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 2]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by rw [hassoc 1]; exact bv64_add_ne_small_chan base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other_chan _ _ (by exact bv64_add_ne_small_chan base (i := k) (j := 8) (by omega) (by omega) (by omega))]

private theorem writeU64_pair_wipes_all_16_chan (m : Mem) (base : BitVec 64) (k : Nat) (hk : k < 16) :
    writeU64 (writeU64 m base 0#64) (base + 8#64) 0#64 (base + BitVec.ofNat 64 k) = 0 := by
  by_cases hlo : k < 8
  · rw [writeU64_hi_preserves_lo_chan _ base k hlo]
    exact writeU64_zero_byte_chan m base k hlo
  · have hEq : base + BitVec.ofNat 64 k = (base + 8#64) + BitVec.ofNat 64 (k - 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hEq]
    exact writeU64_zero_byte_chan _ (base + 8#64) (k - 8) (by omega)

private theorem writeU64_preserves_disjoint_chan (m : Mem) (p a : BitVec 64) (v : BitVec 64)
    (h : ∀ j < 8, a ≠ p + BitVec.ofNat 64 j) :
    writeU64 m p v a = m a := by
  have h0 : a ≠ p := by have := h 0 (by decide); simpa using this
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp [writeU64, writeU8Bv, writeU8, h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Theorem 11 (`cnsa2_channel_gate_x86_refines_spec`)**:
End-to-end hardware refinement connecting the verbatim 666-byte x86-64 machine code
(`cnsa2ChannelGateChunks.flatten`) over arbitrary `(stackMem0 : Mem)` and universal `havoc`
directly to the CNSA 2.0 Channel Record Gate specification:
  - **Accept (`lastSeq < seq ∧ seq < maxSeq ∧ compTag = expTag`)**:
    halts with `post.rax = 0#64` and updates `hdr[0..8) = seq` (`writeU64 init.mem0 init.rdi init.rdx`).
  - **Reject (ANY replay `seq ≤ lastSeq`, exhaustion `seq ≥ maxSeq`, or 1-bit tag tamper)**:
    halts with `post.rax = (-43#64)`, wipes ALL 16 bytes of `out[0..16)` to `0`, and leaves
    `hdr[0..8)` (`lastSeq`) strictly unchanged whenever `hdr[0..8)` and `out[0..16)` are disjoint! -/
theorem cnsa2_channel_gate_x86_refines_spec
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 200 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat cnsa2ChannelGateEntryPre init writable) :
    let lastSeq := readU64 init.mem0 init.rdi
    let compLo  := readU64 init.mem0 (init.rdi + 8#64)
    let compHi  := readU64 init.mem0 (init.rdi + 16#64)
    let expLo   := readU64 init.mem0 (init.rdi + 24#64)
    let expHi   := readU64 init.mem0 (init.rdi + 32#64)
    let valid   := lastSeq.toNat < init.rdx.toNat ∧ init.rdx.toNat < init.rcx.toNat ∧
                   compLo = expLo ∧ compHi = expHi
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound cnsa2ChannelGateProg [] init ∧
      post.halted = true ∧
      (valid →
        post.rax = 0#64 ∧
        post.mem = writeU64 init.mem0 init.rdi init.rdx) ∧
      (¬valid →
        post.rax = (-43#64) ∧
        (∀ k : Nat, k < 16 → post.mem (init.rsi + BitVec.ofNat 64 k) = 0) ∧
        (NobleSha3ShakeE2E.DisjointSpan init.rdi 8 init.rsi 16 →
          ∀ k : Nat, k < 8 →
            post.mem (init.rdi + BitVec.ofNat 64 k) = init.mem0 (init.rdi + BitVec.ofNat 64 k))) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ 200 := by
  dsimp only
  intro havoc
  have hsound := cnsa2_channel_gate_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg cnsa2ChannelGateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := cnsa2ChannelGateProg_eval_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  have hcondIff :
      ((readU64 init.mem0 init.rdi).ult init.rdx &&
       init.rdx.ult init.rcx &&
       (ctWordPairDiff (readU64 init.mem0 (init.rdi + 8#64)) (readU64 init.mem0 (init.rdi + 16#64))
         (readU64 init.mem0 (init.rdi + 24#64)) (readU64 init.mem0 (init.rdi + 32#64)) == 0#64)) = true ↔
      ((readU64 init.mem0 init.rdi).toNat < init.rdx.toNat ∧
       init.rdx.toNat < init.rcx.toNat ∧
       readU64 init.mem0 (init.rdi + 8#64) = readU64 init.mem0 (init.rdi + 24#64) ∧
       readU64 init.mem0 (init.rdi + 16#64) = readU64 init.mem0 (init.rdi + 32#64)) := by
    simp only [Bool.and_eq_true, BitVec.ult_iff_toNat_lt, beq_iff_eq, ctWordPairDiff_eq_zero_iff, and_assoc]
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe, hstk⟩
  · intro hvalid
    have ht := hcondIff.mpr hvalid
    rw [ht] at hast
    simp only [↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩
  · intro hinvalid
    have hf :
        ((readU64 init.mem0 init.rdi).ult init.rdx &&
         init.rdx.ult init.rcx &&
         (ctWordPairDiff (readU64 init.mem0 (init.rdi + 8#64)) (readU64 init.mem0 (init.rdi + 16#64))
           (readU64 init.mem0 (init.rdi + 24#64)) (readU64 init.mem0 (init.rdi + 32#64)) == 0#64)) = false := by
      cases h : ((readU64 init.mem0 init.rdi).ult init.rdx &&
                 init.rdx.ult init.rcx &&
                 (ctWordPairDiff (readU64 init.mem0 (init.rdi + 8#64)) (readU64 init.mem0 (init.rdi + 16#64))
                   (readU64 init.mem0 (init.rdi + 24#64)) (readU64 init.mem0 (init.rdi + 32#64)) == 0#64))
      · rfl
      · exact absurd (hcondIff.mp h) hinvalid
    rw [hf] at hast
    simp only [Bool.false_eq_true, ↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    refine ⟨hrax, fun k hk => ?_, fun hdisjSpan k hk => ?_⟩
    · rw [hmemEq]
      exact writeU64_pair_wipes_all_16_chan init.mem0 init.rsi k hk
    · rw [hmemEq]
      dsimp only
      have hhi : writeU64 (writeU64 init.mem0 init.rsi 0#64) (init.rsi + 8#64) 0#64
          (init.rdi + BitVec.ofNat 64 k) =
          writeU64 init.mem0 init.rsi 0#64 (init.rdi + BitVec.ofNat 64 k) := by
        apply writeU64_preserves_disjoint_chan
        intro j hj
        have hassoc : (init.rsi + 8#64) + BitVec.ofNat 64 j = init.rsi + BitVec.ofNat 64 (8 + j) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [hassoc]
        exact hdisjSpan k (8 + j) hk (by omega)
      rw [hhi]
      apply writeU64_preserves_disjoint_chan
      intro j hj
      exact hdisjSpan k j hk (by omega)

/-- Build concrete channel-gate test memory holding `lastSeq`, computed tag `(cLo, cHi)`,
expected tag `(eLo, eHi)` at `chanVecHdrAddr`, and non-zero plaintext `0x4c` at `chanVecOutAddr`. -/
def mkChanGateMem (lastSeq cLo cHi eLo eHi : BitVec 64) : Mem :=
  let m0 : Mem := fun _ => 0x4c
  let m1 := writeU64 m0 chanVecHdrAddr lastSeq
  let m2 := writeU64 m1 (chanVecHdrAddr + 8#64) cLo
  let m3 := writeU64 m2 (chanVecHdrAddr + 16#64) cHi
  let m4 := writeU64 m3 (chanVecHdrAddr + 24#64) eLo
  writeU64 m4 (chanVecHdrAddr + 32#64) eHi

private theorem chanVec_hdr_out_disjoint :
    NobleSha3ShakeE2E.DisjointSpan chanVecHdrAddr 8 chanVecOutAddr 16 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [chanVecHdrAddr, chanVecOutAddr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at hnat
  omega

/-- Concrete x86-64 positive control: valid `seq = 6` (`lastSeq = 5 < 6 < maxSeq = 100`)
with matching RFC 8439 Sunscreen tag halts with `post.rax = 0#64` and advances `hdr[0..8) = 6#64`
over arbitrary `(stackMem0 : Mem)` and universal `havoc`! -/
theorem cnsa2_channel_gate_x86_valid_accept_control (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
               0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
    let init := mkChanVecInit m 6#64 100#64
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init chanVecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = 0#64 ∧
      readU64 post.mem chanVecHdrAddr = 6#64 ∧
      post.mem chanVecOutAddr = 0x4c := by
  dsimp only
  let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
             0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
  have h := cnsa2_channel_gate_x86_refines_spec (mkChanVecInit m 6#64 100#64) chanVecRanges 512
    stackMem0 (by decide) (by decide)
    (chanVec_stackDisjoint m 6#64 100#64) (chanVec_entryPreSat m 6#64 100#64) havoc
  rcases h with ⟨steps, post, hexec, _, hhalt, hacc, _, _, _⟩
  have hok : (readU64 m chanVecHdrAddr).toNat < (6#64 : BitVec 64).toNat ∧
             (6#64 : BitVec 64).toNat < (100#64 : BitVec 64).toNat ∧
             readU64 m (chanVecHdrAddr + 8#64) = readU64 m (chanVecHdrAddr + 24#64) ∧
             readU64 m (chanVecHdrAddr + 16#64) = readU64 m (chanVecHdrAddr + 32#64) := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  rcases hacc hok with ⟨hrax, hmem⟩
  refine ⟨steps, post, hexec, hhalt, hrax, ?_, ?_⟩
  · rw [hmem]; decide
  · rw [hmem]; decide

/-- Concrete x86-64 negative control #1 (1-bit tag tamper): valid `seq = 6`, 1-bit flipped
tag -> halts with `post.rax = (-43#64)`, wipes ALL 16 plaintext bytes at `out[0..16)` to `0`,
and leaves `hdr[0..8)` (`lastSeq = 5`) strictly unmutated! -/
theorem cnsa2_channel_gate_x86_1bit_tag_tamper_control (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
               (0x6ae2094f590be11a#64 ^^^ 1#64) 0x910660d0cb2e907e#64
    let init := mkChanVecInit m 6#64 100#64
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init chanVecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = (-43#64) ∧
      (∀ k : Nat, k < 16 → post.mem (chanVecOutAddr + BitVec.ofNat 64 k) = 0) ∧
      (∀ k : Nat, k < 8 → post.mem (chanVecHdrAddr + BitVec.ofNat 64 k) =
        m (chanVecHdrAddr + BitVec.ofNat 64 k)) := by
  dsimp only
  let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
             (0x6ae2094f590be11a#64 ^^^ 1#64) 0x910660d0cb2e907e#64
  have h := cnsa2_channel_gate_x86_refines_spec (mkChanVecInit m 6#64 100#64) chanVecRanges 512
    stackMem0 (by decide) (by decide)
    (chanVec_stackDisjoint m 6#64 100#64) (chanVec_entryPreSat m 6#64 100#64) havoc
  rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
  have hbad : ¬((readU64 m chanVecHdrAddr).toNat < (6#64 : BitVec 64).toNat ∧
                (6#64 : BitVec 64).toNat < (100#64 : BitVec 64).toNat ∧
                readU64 m (chanVecHdrAddr + 8#64) = readU64 m (chanVecHdrAddr + 24#64) ∧
                readU64 m (chanVecHdrAddr + 16#64) = readU64 m (chanVecHdrAddr + 32#64)) := by
    decide
  rcases hrej hbad with ⟨hrax, hwipe, hpres⟩
  exact ⟨steps, post, hexec, hhalt, hrax, hwipe, hpres chanVec_hdr_out_disjoint⟩

/-- Concrete x86-64 negative control #2 (anti-replay): matching tag, replayed `seq = 5 = lastSeq`
-> halts with `post.rax = (-43#64)`, wipes ALL 16 plaintext bytes at `out[0..16)` to `0`, and
leaves `hdr[0..8)` (`lastSeq = 5`) strictly unmutated! -/
theorem cnsa2_channel_gate_x86_replay_control (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
               0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
    let init := mkChanVecInit m 5#64 100#64
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init chanVecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = (-43#64) ∧
      (∀ k : Nat, k < 16 → post.mem (chanVecOutAddr + BitVec.ofNat 64 k) = 0) ∧
      (∀ k : Nat, k < 8 → post.mem (chanVecHdrAddr + BitVec.ofNat 64 k) =
        m (chanVecHdrAddr + BitVec.ofNat 64 k)) := by
  dsimp only
  let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
             0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
  have h := cnsa2_channel_gate_x86_refines_spec (mkChanVecInit m 5#64 100#64) chanVecRanges 512
    stackMem0 (by decide) (by decide)
    (chanVec_stackDisjoint m 5#64 100#64) (chanVec_entryPreSat m 5#64 100#64) havoc
  rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
  have hbad : ¬((readU64 m chanVecHdrAddr).toNat < (5#64 : BitVec 64).toNat ∧
                (5#64 : BitVec 64).toNat < (100#64 : BitVec 64).toNat ∧
                readU64 m (chanVecHdrAddr + 8#64) = readU64 m (chanVecHdrAddr + 24#64) ∧
                readU64 m (chanVecHdrAddr + 16#64) = readU64 m (chanVecHdrAddr + 32#64)) := by
    decide
  rcases hrej hbad with ⟨hrax, hwipe, hpres⟩
  exact ⟨steps, post, hexec, hhalt, hrax, hwipe, hpres chanVec_hdr_out_disjoint⟩

/-- Concrete x86-64 negative control #3 (anti-exhaustion): matching tag, `seq = 100 = maxSeq`
-> halts with `post.rax = (-43#64)`, wipes ALL 16 plaintext bytes at `out[0..16)` to `0`, and
leaves `hdr[0..8)` (`lastSeq = 5`) strictly unmutated! -/
theorem cnsa2_channel_gate_x86_exhaustion_control (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
               0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
    let init := mkChanVecInit m 100#64 100#64
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init chanVecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = (-43#64) ∧
      (∀ k : Nat, k < 16 → post.mem (chanVecOutAddr + BitVec.ofNat 64 k) = 0) ∧
      (∀ k : Nat, k < 8 → post.mem (chanVecHdrAddr + BitVec.ofNat 64 k) =
        m (chanVecHdrAddr + BitVec.ofNat 64 k)) := by
  dsimp only
  let m := mkChanGateMem 5#64 0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
             0x6ae2094f590be11a#64 0x910660d0cb2e907e#64
  have h := cnsa2_channel_gate_x86_refines_spec (mkChanVecInit m 100#64 100#64) chanVecRanges 512
    stackMem0 (by decide) (by decide)
    (chanVec_stackDisjoint m 100#64 100#64) (chanVec_entryPreSat m 100#64 100#64) havoc
  rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
  have hbad : ¬((readU64 m chanVecHdrAddr).toNat < (100#64 : BitVec 64).toNat ∧
                (100#64 : BitVec 64).toNat < (100#64 : BitVec 64).toNat ∧
                readU64 m (chanVecHdrAddr + 8#64) = readU64 m (chanVecHdrAddr + 24#64) ∧
                readU64 m (chanVecHdrAddr + 16#64) = readU64 m (chanVecHdrAddr + 32#64)) := by
    decide
  rcases hrej hbad with ⟨hrax, hwipe, hpres⟩
  exact ⟨steps, post, hexec, hhalt, hrax, hwipe, hpres chanVec_hdr_out_disjoint⟩

/-! ### Explicit Bridge from 666-Byte x86-64 Leaf Record Gate to `channelOpenRecord` -/

private theorem bv64_add_ofNat_assoc_chan (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv8_getLsbD_ge8_chan (x : BitVec 8) (j : Nat) (hj : 8 ≤ j) :
    x.getLsbD j = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hj))]
  rfl

private theorem getLsbD_zext8_chan (b : UInt8) (j : Nat) :
    (BitVec.zeroExtend 64 b.toBitVec).getLsbD j = (decide (j < 8) && b.toBitVec.getLsbD j) := by
  by_cases hj : j < 8
  · simp [hj, show j < 64 by omega]
  · simp only [hj, decide_false, Bool.false_and]
    by_cases h64 : j < 64
    · simp [h64, bv8_getLsbD_ge8_chan b.toBitVec j (by omega)]
    · simp [h64]

private theorem readU64_getLsbD_byte_chan (m : Mem) (p : BitVec 64) (k i : Nat)
    (hk : k < 8) (hi : i < 8) :
    (readU64 m p).getLsbD (8 * k + i) = (m (p + BitVec.ofNat 64 k)).toBitVec.getLsbD i := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [readU64, BitVec.add_zero, BitVec.getLsbD_or, getLsbD_zext8_chan]
  · simp [hi, show i < 64 by omega, show i < 16 by omega,
      show i < 24 by omega, show i < 32 by omega, show i < 40 by omega,
      show i < 48 by omega, show i < 56 by omega]
  · simp [hi, show 8 + i < 64 by omega, show ¬ (8 + i < 8) by omega,
      show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega,
      show 8 + i < 40 by omega, show 8 + i < 48 by omega, show 8 + i < 56 by omega,
      show 8 + i - 8 = i by omega]
  · simp [hi, show 16 + i < 64 by omega, show ¬ (16 + i < 8) by omega,
      show ¬ (16 + i < 16) by omega,
      show 16 + i < 24 by omega, show 16 + i < 32 by omega, show 16 + i < 40 by omega,
      show 16 + i < 48 by omega, show 16 + i < 56 by omega, show 16 + i - 16 = i by omega,
      bv8_getLsbD_ge8_chan _ (16 + i - 8) (by omega)]
  · simp [hi, show 24 + i < 64 by omega, show ¬ (24 + i < 8) by omega,
      show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega,
      show 24 + i < 32 by omega, show 24 + i < 40 by omega, show 24 + i < 48 by omega,
      show 24 + i < 56 by omega, show 24 + i - 24 = i by omega,
      bv8_getLsbD_ge8_chan _ (24 + i - 8) (by omega),
      bv8_getLsbD_ge8_chan _ (24 + i - 16) (by omega)]
  · simp [hi, show 32 + i < 64 by omega, show ¬ (32 + i < 8) by omega,
      show ¬ (32 + i < 16) by omega, show ¬ (32 + i < 24) by omega, show ¬ (32 + i < 32) by omega,
      show 32 + i < 40 by omega, show 32 + i < 48 by omega, show 32 + i < 56 by omega,
      show 32 + i - 32 = i by omega,
      bv8_getLsbD_ge8_chan _ (32 + i - 8) (by omega),
      bv8_getLsbD_ge8_chan _ (32 + i - 16) (by omega),
      bv8_getLsbD_ge8_chan _ (32 + i - 24) (by omega)]
  · simp [hi, show 40 + i < 64 by omega, show ¬ (40 + i < 8) by omega,
      show ¬ (40 + i < 16) by omega, show ¬ (40 + i < 24) by omega,
      show ¬ (40 + i < 32) by omega, show ¬ (40 + i < 40) by omega,
      show 40 + i < 48 by omega, show 40 + i < 56 by omega, show 40 + i - 40 = i by omega,
      bv8_getLsbD_ge8_chan _ (40 + i - 8) (by omega),
      bv8_getLsbD_ge8_chan _ (40 + i - 16) (by omega),
      bv8_getLsbD_ge8_chan _ (40 + i - 24) (by omega),
      bv8_getLsbD_ge8_chan _ (40 + i - 32) (by omega)]
  · simp [hi, show 48 + i < 64 by omega, show ¬ (48 + i < 8) by omega,
      show ¬ (48 + i < 16) by omega, show ¬ (48 + i < 24) by omega,
      show ¬ (48 + i < 32) by omega, show ¬ (48 + i < 40) by omega,
      show ¬ (48 + i < 48) by omega, show 48 + i < 56 by omega, show 48 + i - 48 = i by omega,
      bv8_getLsbD_ge8_chan _ (48 + i - 8) (by omega),
      bv8_getLsbD_ge8_chan _ (48 + i - 16) (by omega),
      bv8_getLsbD_ge8_chan _ (48 + i - 24) (by omega),
      bv8_getLsbD_ge8_chan _ (48 + i - 32) (by omega),
      bv8_getLsbD_ge8_chan _ (48 + i - 40) (by omega)]
  · simp [hi, show 56 + i < 64 by omega, show ¬ (56 + i < 8) by omega,
      show ¬ (56 + i < 16) by omega, show ¬ (56 + i < 24) by omega,
      show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 40) by omega,
      show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega,
      show 56 + i - 56 = i by omega,
      bv8_getLsbD_ge8_chan _ (56 + i - 8) (by omega),
      bv8_getLsbD_ge8_chan _ (56 + i - 16) (by omega),
      bv8_getLsbD_ge8_chan _ (56 + i - 24) (by omega),
      bv8_getLsbD_ge8_chan _ (56 + i - 32) (by omega),
      bv8_getLsbD_ge8_chan _ (56 + i - 40) (by omega),
      bv8_getLsbD_ge8_chan _ (56 + i - 48) (by omega)]

private theorem getD_replicate_zero_chan (n k : Nat) :
    (List.replicate n (0 : UInt8)).getD k 0 = 0 := by
  by_cases hlt : k < n
  · simp [List.getD, hlt]
  · simp [List.getD, hlt]

private theorem readU64_eq_iff_bytes8_eq_chan (m : Mem) (p q : BitVec 64) :
    readU64 m p = readU64 m q ↔ ∀ k : Nat, k < 8 → m (p + BitVec.ofNat 64 k) = m (q + BitVec.ofNat 64 k) := by
  constructor
  · intro heq k hk
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := readU64_getLsbD_byte_chan m p k i hk hi
    have h2 := readU64_getLsbD_byte_chan m q k i hk hi
    rw [← h1, ← h2, heq]
  · intro hall
    have h0 : m p = m q := by simpa [BitVec.add_zero] using hall 0 (by omega)
    have h1 := hall 1 (by omega); have h2 := hall 2 (by omega); have h3 := hall 3 (by omega)
    have h4 := hall 4 (by omega); have h5 := hall 5 (by omega); have h6 := hall 6 (by omega)
    have h7 := hall 7 (by omega)
    simp only [readU64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem tag16_words_eq_iff_list_eq_chan (m : Mem) (p q : BitVec 64) (xs ys : List UInt8)
    (hxLen : xs.length = 16) (hyLen : ys.length = 16)
    (hxs : ∀ k : Nat, k < 16 → m (p + BitVec.ofNat 64 k) = xs.getD k 0)
    (hys : ∀ k : Nat, k < 16 → m (q + BitVec.ofNat 64 k) = ys.getD k 0) :
    (readU64 m p = readU64 m q ∧ readU64 m (p + 8#64) = readU64 m (q + 8#64)) ↔ xs = ys := by
  constructor
  · intro ⟨hLo, hHi⟩
    have hLoB := (readU64_eq_iff_bytes8_eq_chan m p q).mp hLo
    have hHiB := (readU64_eq_iff_bytes8_eq_chan m (p + 8#64) (q + 8#64)).mp hHi
    apply List.ext_getElem (by omega)
    intro k hk1 hk2
    have hget : xs.getD k 0 = ys.getD k 0 := by
      by_cases hlt : k < 8
      · rw [← hxs k (by omega), ← hys k (by omega)]
        exact hLoB k hlt
      · have hk' : k - 8 < 8 := by omega
        have hEqK : 8 + (k - 8) = k := by omega
        have hb := hHiB (k - 8) hk'
        rw [bv64_add_ofNat_assoc_chan, bv64_add_ofNat_assoc_chan, hEqK] at hb
        rw [← hxs k (by omega), ← hys k (by omega)]
        exact hb
    simpa [List.getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] using hget
  · intro hxy
    subst hxy
    constructor
    · exact (readU64_eq_iff_bytes8_eq_chan m p q).mpr (fun k hk => by
        rw [hxs k (by omega), hys k (by omega)])
    · exact (readU64_eq_iff_bytes8_eq_chan m (p + 8#64) (q + 8#64)).mpr (fun k hk => by
        rw [bv64_add_ofNat_assoc_chan, bv64_add_ofNat_assoc_chan,
            hxs (8 + k) (by omega), hys (8 + k) (by omega)])

private theorem aeadTag_len16_chan (key nonce aad ct : List UInt8) :
    (NobleChaCha20Poly1305E2E.aeadTag key nonce aad ct).length = 16 := by
  unfold NobleChaCha20Poly1305E2E.aeadTag NobleChaCha20Poly1305E2E.ofNatBytes
  rw [List.length_map]
  exact NobleRfc8439Sem.poly1305Mac_len _ _

/-- **Theorem 12 (`cnsa2_channel_gate_x86_bridges_channelOpenRecord`)**:
Explicit end-to-end bridge connecting the verbatim 666-byte x86-64 leaf record gate
(`cnsa2_channel_record_gate_exec` / `cnsa2ChannelGateChunks.flatten`) directly to
`channelOpenRecord`'s `seq`/`maxSeq`/tag-check decision, monotone `lastSeq` update, and
fail-closed zero-wipe output.

**Honest Leaf Gate Scope:**
- `cnsa2_channel_record_gate_exec` is the verified record-admission leaf gate invoked ONLY
  while the channel is already in `st.phase = .channelOpen` (caller enforces lifecycle phase
  and computes `compTag = aeadTag st.keys.kRx nonce aad rec.ct` and candidate plaintext
  `rawPt = chacha20Xor st.keys.kRx 1 nonce rec.ct` into `out[0..16)`).
- Its x86-64 reject wipe clears a fixed **16-byte** record plaintext block (`out[0..16)`),
  corresponding to `rec.ct.length = 16` (longer multi-block records wipe each 16-byte block
  or invoke the full multi-block AEAD kernel).
- Under these exact bindings over arbitrary `(stackMem0 : Mem)` and universal `havoc`, the
  666-byte x86-64 binary's accept/reject return code (`0#64` vs `-43#64`), updated `hdr[0..8)`
  `lastSeq`, and 16-byte `out[0..16)` buffer match `channelOpenRecord st aad rec` identically! -/
theorem cnsa2_channel_gate_x86_bridges_channelOpenRecord
    (st : ChannelState) (aad : List UInt8) (rec : ChannelRecord)
    (hOpen : st.phase = .channelOpen)
    (hLastU64 : st.lastSeq < 2 ^ 64)
    (hSeqU64 : rec.seq < 2 ^ 64)
    (hMaxU64 : st.maxSeq < 2 ^ 64)
    (hTagLen : rec.tag.length = 16)
    (hCtLen : rec.ct.length = 16)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 200 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat cnsa2ChannelGateEntryPre init writable)
    (hHdrOutDisj : NobleSha3ShakeE2E.DisjointSpan init.rdi 8 init.rsi 16)
    (hLastMem : readU64 init.mem0 init.rdi = BitVec.ofNat 64 st.lastSeq)
    (hSeqArg : init.rdx = BitVec.ofNat 64 rec.seq)
    (hMaxArg : init.rcx = BitVec.ofNat 64 st.maxSeq)
    (hCompTagMem :
      let nonce := deriveRecordNonce st.keys.ivRx rec.seq
      let compTag := NobleChaCha20Poly1305E2E.aeadTag st.keys.kRx nonce aad rec.ct
      ∀ k : Nat, k < 16 → init.mem0 (init.rdi + 8#64 + BitVec.ofNat 64 k) = compTag.getD k 0)
    (hRecTagMem :
      ∀ k : Nat, k < 16 → init.mem0 (init.rdi + 24#64 + BitVec.ofNat 64 k) = rec.tag.getD k 0)
    (hOutCandMem :
      let nonce := deriveRecordNonce st.keys.ivRx rec.seq
      let rawPt := NobleChaCha20Poly1305E2E.ofNatBytes
        (NobleRfc8439Sem.chacha20Xor (NobleChaCha20Poly1305E2E.toNatBytes st.keys.kRx) 1
          (NobleChaCha20Poly1305E2E.toNatBytes nonce) (NobleChaCha20Poly1305E2E.toNatBytes rec.ct))
      ∀ k : Nat, k < 16 → init.mem0 (init.rsi + BitVec.ofNat 64 k) = rawPt.getD k 0) :
    let openRes := channelOpenRecord st aad rec
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked cnsa2ChannelGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound cnsa2ChannelGateProg [] init ∧
      post.halted = true ∧
      ((post.rax == 0#64) = openRes.1) ∧
      openRes.2.1.length = 16 ∧
      (openRes.1 = true →
        post.rax = 0#64 ∧
        (readU64 post.mem init.rdi).toNat = openRes.2.2.lastSeq ∧
        ∀ k : Nat, k < 16 → post.mem (init.rsi + BitVec.ofNat 64 k) = openRes.2.1.getD k 0) ∧
      (openRes.1 = false →
        post.rax = (-43#64) ∧
        (readU64 post.mem init.rdi).toNat = openRes.2.2.lastSeq ∧
        ∀ k : Nat, k < 16 → post.mem (init.rsi + BitVec.ofNat 64 k) = openRes.2.1.getD k 0) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ 200 := by
  dsimp only
  intro havoc
  let nonce := deriveRecordNonce st.keys.ivRx rec.seq
  let compTag := NobleChaCha20Poly1305E2E.aeadTag st.keys.kRx nonce aad rec.ct
  let rawPt := NobleChaCha20Poly1305E2E.ofNatBytes
    (NobleRfc8439Sem.chacha20Xor (NobleChaCha20Poly1305E2E.toNatBytes st.keys.kRx) 1
      (NobleChaCha20Poly1305E2E.toNatBytes nonce) (NobleChaCha20Poly1305E2E.toNatBytes rec.ct))
  have hRawLen : rawPt.length = 16 := by
    have hEq := NobleChaCha20Poly1305E2E.aeadSeal_ct_len st.keys.kRx nonce aad rec.ct
    rw [hCtLen] at hEq
    exact hEq
  have hRef := cnsa2_channel_gate_x86_refines_spec init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hRef with ⟨steps, post, hexec, hsteps, hhalt, hAcc, hRej, hframe, hstk⟩
  have hLastNat : (readU64 init.mem0 init.rdi).toNat = st.lastSeq := by
    rw [hLastMem]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLastU64]
  have hSeqNat : init.rdx.toNat = rec.seq := by
    rw [hSeqArg]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSeqU64]
  have hMaxNat : init.rcx.toNat = st.maxSeq := by
    rw [hMaxArg]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMaxU64]
  have hTagIff :
      (readU64 init.mem0 (init.rdi + 8#64) = readU64 init.mem0 (init.rdi + 24#64) ∧
       readU64 init.mem0 (init.rdi + 16#64) = readU64 init.mem0 (init.rdi + 32#64)) ↔
      ctEqBytes compTag rec.tag = true := by
    have h16 : (init.rdi + 8#64) + 8#64 = init.rdi + 16#64 :=
      bv64_add_ofNat_assoc_chan init.rdi 8 8
    have h32 : (init.rdi + 24#64) + 8#64 = init.rdi + 32#64 :=
      bv64_add_ofNat_assoc_chan init.rdi 24 8
    rw [← h16, ← h32]
    rw [tag16_words_eq_iff_list_eq_chan init.mem0 (init.rdi + 8#64) (init.rdi + 24#64)
          compTag rec.tag (aeadTag_len16_chan _ _ _ _) hTagLen hCompTagMem hRecTagMem]
    exact (ctEqBytes_iff_eq compTag rec.tag).symm
  have hValidIff :
      ((readU64 init.mem0 init.rdi).toNat < init.rdx.toNat ∧
       init.rdx.toNat < init.rcx.toNat ∧
       readU64 init.mem0 (init.rdi + 8#64) = readU64 init.mem0 (init.rdi + 24#64) ∧
       readU64 init.mem0 (init.rdi + 16#64) = readU64 init.mem0 (init.rdi + 32#64)) ↔
      (st.lastSeq < rec.seq ∧ rec.seq < st.maxSeq ∧ ctEqBytes compTag rec.tag = true) := by
    rw [hLastNat, hSeqNat, hMaxNat]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, hTagIff.mp ⟨h3, h4⟩⟩,
           fun ⟨h1, h2, h3⟩ => let ⟨ha, hb⟩ := hTagIff.mpr h3; ⟨h1, h2, ha, hb⟩⟩
  have hSeqCap : rec.seq < maxCnsa2Seq := hSeqU64
  have hCtCap : rec.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen := by rw [hCtLen]; decide
  by_cases hOk : st.lastSeq < rec.seq ∧ rec.seq < st.maxSeq ∧ ctEqBytes compTag rec.tag = true
  · rcases hOk with ⟨hLo, hHi, hTagOk⟩
    have hOpenEq : channelOpenRecord st aad rec = (true, rawPt, { st with lastSeq := rec.seq }) := by
      unfold channelOpenRecord NobleChaCha20Poly1305E2E.aeadOpenWithWipe
      have hCond : (st.phase == .channelOpen && decide (st.lastSeq < rec.seq) && decide (rec.seq < st.maxSeq) &&
          decide (rec.seq < maxCnsa2Seq) && decide (rec.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen)) = true := by
        simp [hOpen, hLo, hHi, hSeqCap, hCtCap]
      rw [hCond]
      simp only [↓reduceIte]
      have hTagT : ctEqBytes (NobleChaCha20Poly1305E2E.aeadTag st.keys.kRx (deriveRecordNonce st.keys.ivRx rec.seq) aad rec.ct) rec.tag = true :=
        hTagOk
      rw [hTagT]
      rfl
    have ⟨hRax, hMem⟩ := hAcc (hValidIff.mpr ⟨hLo, hHi, hTagOk⟩)
    refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, ?_, ?_, hframe, hstk⟩
    · rw [hRax, hOpenEq]; rfl
    · rw [hOpenEq]; exact hRawLen
    · intro _
      refine ⟨hRax, ?_, ?_⟩
      · rw [hMem, hOpenEq, NobleMemSem.readU64_writeU64_same]
        exact hSeqNat
      · intro k hk
        rw [hMem, hOpenEq]
        dsimp only
        rw [writeU64_preserves_disjoint_chan init.mem0 init.rdi (init.rsi + BitVec.ofNat 64 k) init.rdx
              (fun j hj heq => hHdrOutDisj j k hj hk heq.symm)]
        exact hOutCandMem k hk
    · intro hF; rw [hOpenEq] at hF; cases hF
  · have hOpenFalse : (channelOpenRecord st aad rec).1 = false ∧
        (channelOpenRecord st aad rec).2.1.length = 16 ∧
        (channelOpenRecord st aad rec).2.2.lastSeq = st.lastSeq ∧
        (∀ k : Nat, k < 16 → (channelOpenRecord st aad rec).2.1.getD k 0 = 0) := by
      by_cases hSeq : st.lastSeq < rec.seq ∧ rec.seq < st.maxSeq
      · have hTagFalse : ctEqBytes compTag rec.tag = false := by
          cases hc : ctEqBytes compTag rec.tag
          · rfl
          · exact absurd ⟨hSeq.1, hSeq.2, hc⟩ hOk
        have hOpenEq : channelOpenRecord st aad rec = (false, List.replicate rawPt.length 0, st) := by
          unfold channelOpenRecord NobleChaCha20Poly1305E2E.aeadOpenWithWipe
          have hCond : (st.phase == .channelOpen && decide (st.lastSeq < rec.seq) && decide (rec.seq < st.maxSeq) &&
              decide (rec.seq < maxCnsa2Seq) && decide (rec.ct.length ≤ NobleRfc8439Sem.maxAeadPtLen)) = true := by
            simp [hOpen, hSeq.1, hSeq.2, hSeqCap, hCtCap]
          rw [hCond]
          simp only [↓reduceIte]
          have hTagF : ctEqBytes (NobleChaCha20Poly1305E2E.aeadTag st.keys.kRx (deriveRecordNonce st.keys.ivRx rec.seq) aad rec.ct) rec.tag = false :=
            hTagFalse
          rw [hTagF]; rfl
        rw [hOpenEq]
        exact ⟨rfl, by rw [List.length_replicate, hRawLen], rfl, fun k _ => getD_replicate_zero_chan rawPt.length k⟩
      · have hCondF : (decide (st.lastSeq < rec.seq) && decide (rec.seq < st.maxSeq)) = false := by
          by_cases h1 : st.lastSeq < rec.seq
          · have h2 : ¬ rec.seq < st.maxSeq := fun h => hSeq ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        have hOpenEq : channelOpenRecord st aad rec = (false, List.replicate rec.ct.length 0, st) := by
          unfold channelOpenRecord
          simp only [hOpen, beq_self_eq_true, Bool.true_and]
          rw [hCondF]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hOpenEq]
        exact ⟨rfl, by rw [List.length_replicate, hCtLen], rfl, fun k _ => getD_replicate_zero_chan rec.ct.length k⟩
    have ⟨hRax, hWipe, hPres⟩ := hRej (fun hv => hOk (hValidIff.mp hv))
    have hPresHdr := hPres hHdrOutDisj
    refine ⟨steps, post, hexec, hsteps, hhalt, ?_, hOpenFalse.2.1, ?_, ?_, hframe, hstk⟩
    · rw [hRax, hOpenFalse.1]; decide
    · intro hT; rw [hOpenFalse.1] at hT; cases hT
    · intro _
      refine ⟨hRax, ?_, ?_⟩
      · have hReadEq : readU64 post.mem init.rdi = readU64 init.mem0 init.rdi := by
          have h0 : post.mem init.rdi = init.mem0 init.rdi := by
            simpa [BitVec.add_zero] using hPresHdr 0 (by omega)
          have h1 := hPresHdr 1 (by omega); have h2 := hPresHdr 2 (by omega)
          have h3 := hPresHdr 3 (by omega); have h4 := hPresHdr 4 (by omega)
          have h5 := hPresHdr 5 (by omega); have h6 := hPresHdr 6 (by omega)
          have h7 := hPresHdr 7 (by omega)
          simp only [readU64, h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hReadEq, hLastNat, hOpenFalse.2.2.1]
      · intro k hk
        rw [hWipe k hk, hOpenFalse.2.2.2 k hk]

end NobleCnsa2ChannelE2E
