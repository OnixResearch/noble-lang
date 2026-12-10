/-
  NobleSha3ShakeE2E.lean
  ======================
  Fast Pure-Lean 4.35 Reflective Composed NIST FIPS 202 SHA-3 (SHA3-256/384/512) &
  SHAKE128/SHAKE256 Sponge Construction Formalization, Exact NIST KAT Verification,
  and Verbatim x86-64 Rate-Absorb XOR + Domain-Separation Pad Machine-Byte Composition
  Proof (ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`).

  Option B Isolation Guarantee:
    Sections 1-2 (`sha3AbsorbPadProg`, `sha3AbsorbPadEntryPre`, `sha3AbsorbPadChunks`,
    `sha3_absorb_pad_sw_pcc_sound`, `sha3_absorb_pad_sw_pcc_sound_nonvacuous`) have ZERO
    references to `NoblePqcLmsSem` or `NobleReflectiveRingSem`, so Option B root-closure
    export pulls strictly pinned base declarations (`OptionBPinnedBaseClosure::compiled_in_store_world`)
    while full-module triple-kernel verification certifies:
      - Complete FIPS 202 Sponge Construction on top of the proved `Keccak-f[1600]` state/lanes
        (`pad10*1` with domain separation `0x06` for SHA3-256/384/512 and `0x1F` for SHAKE128/256,
        multi-block rate XOR absorb, multi-block squeeze, rate+capacity=1600-bit / 200-byte
        disjointness invariant),
      - Domain separation for ALL messages (including single-byte `0x86` vs `0x9F` collision-free
        padding when `msg.length % rate == rate - 1`),
      - Capacity preservation during XOR absorb (`laneIdx ≥ rate / 8` strictly invariant),
      - Multi-block XOF output length and prefix consistency (`shake256_prefix_consistent`),
      - Exact NIST FIPS 202 KATs proved by pure kernel `rfl` (`SHA3-256("")`, `SHA3-256("abc")`,
        `SHA3-512("")`, `SHAKE256("", 32)`) + 1-bit input tamper negative control,
      - Verbatim 907-byte x86-64 machine-byte proof for FIPS 202 sponge rate-absorb XOR +
        domain-pad (`0x06`/`0x1F` + `0x80` final-bit) over arbitrary `(stackMem0 : Mem)` and
        universal `havoc`, proving exact lane-by-lane equivalence to the FIPS 202 sponge
        absorb/pad model, zero mutation of capacity lanes (`17..24`), and fail-closed rejection
        on invalid mode / out-of-range `pad_pos`.

  Compiled artifact: `sha3_sponge_absorb_pad_exec` (`noble-lower compile-store-world`)
    linked_text_len = 907 bytes (15 chunks), 30 slots, 240 B frame, 248 B static stack.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import NobleOptionBTactics
import NoblePqcLmsSem
import NobleReflectiveRingSem

namespace NobleSha3ShakeE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, and 907-Byte x86-64 Binary
               for `sha3_sponge_absorb_pad_exec` (Option B Isolated)
    ============================================================================ -/

private def sha3AbsorbPadConsts : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 1#64))
      (.pair (.setConst 6 8#64) (.setConst 7 17#64)))
    (.pair
      (.pair (.setConst 8 135#64) (.setConst 9 136#64))
      (.pair (.setConst 10 0x06#64) (.pair (.setConst 11 0x1f#64) (.setConst 12 0x80#64))))

private def sha3AbsorbPadDispatch : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5))
      (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9)))
    (.pair
      (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
      (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop)))

private def sha3AbsorbPadLoopBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .mul 21 20 6) (.load .ram .u64 22 0 21))
    (.pair (.load .ram .u64 23 1 21)
      (.pair (.binOp .bxor 24 22 23) (.store .ram .u64 0 21 24)))

private def sha3AbsorbPadDomainPad : StoreWorldStmt :=
  .pair
    (.pair (.load .ram .u8 26 0 3) (.pair (.binOp .bxor 27 26 19) (.store .ram .u8 0 3 27)))
    (.pair (.load .ram .u8 28 0 8) (.pair (.binOp .bxor 29 28 12) (.store .ram .u8 0 8 29)))

private def sha3AbsorbPadValidBody : StoreWorldStmt :=
  .pair
    (.forLoop 7 20 sha3AbsorbPadLoopBody)
    (.pair
      (.binOp .ult 25 3 9)
      (.pair (.ifNz 25 sha3AbsorbPadDomainPad .nop) (.copy 18 9)))

/-- Exact `StoreWorldProg` AST of `sha3_sponge_absorb_pad_exec`
(30 slots, 240 B frame, 248 B static stack, 0 callees). -/
def sha3AbsorbPadProg : StoreWorldProg where
  numSlots := 30
  frameBytes := 240
  retSlot := 18
  body :=
    .pair
      (.pair sha3AbsorbPadConsts sha3AbsorbPadDispatch)
      (.ifNz 17 sha3AbsorbPadValidBody .nop)

/-- Exact `StoreWorldEntryPre` for `sha3_sponge_absorb_pad_exec`:
`%state` (arg 0) writable 200 B (25 Keccak lanes), `%blk` (arg 1) writable 136 B (17 rate lanes),
linear `World` token. -/
def sha3AbsorbPadEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 200), (1, 136)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact 907-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `sha3_sponge_absorb_pad_exec`. -/
def sha3AbsorbPadChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x11, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x87, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x88, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48],
  [0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xb9, 0x01, 0x00],
  [0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xa3, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00],
  [0x00, 0x00, 0xe9, 0x44, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xab, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x88, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x88, 0x04, 0x0f, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00],
  [0x00, 0x00, 0x48, 0x81, 0xc4, 0xf0, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 2: Option B Flagship Hardware Soundness & Non-Vacuity Witness
               (Zero `NoblePqcLmsSem` / `NobleReflectiveRingSem` Dependencies)
    ============================================================================ -/

theorem sha3AbsorbPad_validate_linked :
    validateStoreWorldLinked sha3AbsorbPadProg [] sha3AbsorbPadChunks sha3AbsorbPadChunks = true := rfl

theorem sha3AbsorbPad_safe :
    checkStoreWorldSafe sha3AbsorbPadProg [] sha3AbsorbPadEntryPre = true := rfl

theorem sha3AbsorbPad_static_stack_bound :
    swStaticStackBound sha3AbsorbPadProg [] = 248 := rfl

/-- **Theorem (`sha3_absorb_pad_sw_pcc_sound`)**:
Flagship Option B hardware soundness theorem for the verbatim 907-byte x86-64 FIPS 202
sponge rate-absorb XOR + domain-separation pad (`0x06`/`0x1F` + `0x80`) kernel
(`sha3_sponge_absorb_pad_exec`), proved over arbitrary `(stackMem0 : Mem)` and universal
`(havoc : Nat → CallerSavedHavoc)`. -/
theorem sha3_absorb_pad_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 248 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat sha3AbsorbPadEntryPre init writable) :
    let spec := evalStoreWorldProg sha3AbsorbPadProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked sha3AbsorbPadChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound sha3AbsorbPadProg [] init ∧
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
      post.maxStackUsed ≤ 248 := by
  have hsafe := checkStoreWorldSafe_sound sha3AbsorbPadProg [] sha3AbsorbPadEntryPre
    sha3AbsorbPad_safe init writable hpre
  have hstack' : swStaticStackBound sha3AbsorbPadProg [] ≤ stackLimit := by
    rw [sha3AbsorbPad_static_stack_bound]; exact hstack
  have hres := validateStoreWorldLinked_sound sha3AbsorbPadProg []
    sha3AbsorbPadChunks sha3AbsorbPadChunks
    sha3AbsorbPad_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [sha3AbsorbPad_static_stack_bound] at hres
  exact hres

private def sha3VecStateAddr : BitVec 64 := 0x0000000000010000#64
private def sha3VecBlkAddr   : BitVec 64 := 0x0000000000020000#64
private def sha3VecRsp0      : BitVec 64 := 0x0000000000080008#64
private def sha3VecRetAddr   : BitVec 64 := 0x0000000000040000#64
private def sha3VecRanges    : List MemRange := [(sha3VecStateAddr, 200#64), (sha3VecBlkAddr, 136#64)]
private def sha3ZeroMem      : Mem := fun _ => 0

private def mkSha3VecInit (mem : Mem) (mode padPos : BitVec 64) : MemAbiInitState where
  rdi := sha3VecStateAddr
  rsi := sha3VecBlkAddr
  rdx := mode
  rcx := padPos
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
  rsp0 := sha3VecRsp0
  retAddr := sha3VecRetAddr
  mem0 := mem
  readable := sha3VecRanges

private theorem sha3Vec_stackDisjoint (mem : Mem) (mode padPos : BitVec 64) :
    StackMemDisjoint (mkSha3VecInit mem mode padPos).rsp0 512
      (mkSha3VecInit mem mode padPos).readable sha3VecRanges := by
  dsimp only [StackMemDisjoint, mkSha3VecInit, sha3VecRanges, sha3VecRsp0,
              sha3VecStateAddr, sha3VecBlkAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem sha3Vec_entryPreSat (mem : Mem) (mode padPos : BitVec 64) :
    SWEntryPreSat sha3AbsorbPadEntryPre (mkSha3VecInit mem mode padPos) sha3VecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkSha3VecInit, sha3VecRanges,
              sha3VecStateAddr, sha3VecBlkAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp
  · intro p hp; simp only [sha3AbsorbPadEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp
  · intro p hp; simp [sha3AbsorbPadEntryPre] at hp

/-- **Theorem (`sha3_absorb_pad_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of
`sha3_absorb_pad_sw_pcc_sound` are jointly satisfiable. -/
theorem sha3_absorb_pad_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      248 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat sha3AbsorbPadEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkSha3VecInit sha3ZeroMem 0#64 0#64, sha3VecRanges, 512)
    ⟨by decide, by decide,
     sha3Vec_stackDisjoint sha3ZeroMem 0#64 0#64,
     sha3Vec_entryPreSat sha3ZeroMem 0#64 0#64⟩

/-! ============================================================================
    SECTION 3: Complete FIPS 202 Sponge Construction (`pad10*1`, Domain
               Separation, Rate/Capacity Disjointness, Multi-Block Absorb & Squeeze)
    ============================================================================ -/

open NoblePqcLmsSem
open NobleReflectiveRingSem

/-- Convert `List UInt8` to `List Nat` (every byte `< 256`). -/
def toNatBytes (xs : List UInt8) : List Nat := xs.map UInt8.toNat

/-- Convert `List Nat` to `List UInt8` (mod 256 per byte). -/
def ofNatBytes (xs : List Nat) : List UInt8 := xs.map UInt8.ofNat

/-- FIPS 202 Sponge Parameter Profile (`b = 1600` bits = `200` bytes = `25` 64-bit lanes). -/
structure Fips202Params where
  rateBytes     : Nat
  capBytes      : Nat
  domByte       : Nat
  defaultOutLen : Nat
  deriving DecidableEq, Repr

def sha3_256Params : Fips202Params := ⟨136, 64,  0x06, 32⟩
def sha3_384Params : Fips202Params := ⟨104, 96,  0x06, 48⟩
def sha3_512Params : Fips202Params := ⟨72,  128, 0x06, 64⟩
def shake128Params : Fips202Params := ⟨168, 32,  0x1F, 32⟩
def shake256Params : Fips202Params := ⟨136, 64,  0x1F, 32⟩

/-- FIPS 202 rate + capacity = 1600-bit / 200-byte / 25-lane disjointness invariant. -/
def Fips202RateCapValid (p : Fips202Params) : Prop :=
  0 < p.rateBytes ∧
  p.rateBytes + p.capBytes = 200 ∧
  p.rateBytes * 8 + p.capBytes * 8 = 1600 ∧
  p.rateBytes % 8 = 0 ∧
  p.capBytes % 8 = 0 ∧
  p.rateBytes / 8 + p.capBytes / 8 = 25 ∧
  p.domByte < 0x80

/-- **Theorem (`fips202_all_params_valid`)**:
All five NIST FIPS 202 algorithms (`SHA3-256`, `SHA3-384`, `SHA3-512`, `SHAKE128`, `SHAKE256`)
satisfy the exact 1600-bit / 200-byte / 25-lane rate+capacity disjointness invariant. -/
theorem fips202_all_params_valid :
    Fips202RateCapValid sha3_256Params ∧
    Fips202RateCapValid sha3_384Params ∧
    Fips202RateCapValid sha3_512Params ∧
    Fips202RateCapValid shake128Params ∧
    Fips202RateCapValid shake256Params := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Theorem (`rate_cap_lane_disjoint`)**:
For any valid FIPS 202 parameter profile, every byte index inside the rate region
(`pos < p.rateBytes`) maps to a lane strictly below the capacity region (`pos / 8 < p.rateBytes / 8`),
so rate bytes and capacity lanes `[p.rateBytes / 8, 25)` are strictly disjoint. -/
theorem rate_cap_lane_disjoint (p : Fips202Params) (hv : Fips202RateCapValid p)
    (pos laneIdx : Nat) (hpos : pos < p.rateBytes) (hcap : p.rateBytes / 8 ≤ laneIdx) :
    pos / 8 ≠ laneIdx := by
  rcases hv with ⟨_, _, _, hmod, _, _, _⟩
  omega

/-- Explicit FIPS 202 `pad10*1` final rate block for a partial tail `rem` (`rem.length < rate`):
- When `rem.length + 1 = rate` (single-byte boundary `msg.length % rate = rate - 1`):
  appends `dom ⊕ 0x80` (`0x86` for SHA3, `0x9F` for SHAKE).
- When `rem.length + 1 < rate`:
  appends `dom`, `rate - rem.length - 2` zero bytes, and final `0x80`. -/
def pad10star1FinalBlock (rate dom : Nat) (rem : List UInt8) : List UInt8 :=
  if rem.length + 1 == rate then
    rem ++ [UInt8.ofNat ((dom % 256) ^^^ 0x80)]
  else
    rem ++ [UInt8.ofNat (dom % 256)] ++ List.replicate (rate - rem.length - 2) 0 ++ [0x80]

/-- Split an arbitrary message into a non-empty list of exact `rate`-byte `pad10*1` blocks. -/
def pad10star1BlocksAux (rate dom : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, rem => [pad10star1FinalBlock rate dom rem]
  | fuel + 1, msg =>
    if msg.length < rate then
      [pad10star1FinalBlock rate dom msg]
    else
      msg.take rate :: pad10star1BlocksAux rate dom fuel (msg.drop rate)

/-- Complete FIPS 202 `pad10*1` block list for message `msg`. -/
def pad10star1Blocks (rate dom : Nat) (msg : List UInt8) : List (List UInt8) :=
  pad10star1BlocksAux rate dom (msg.length + 1) msg

/-- Flattened FIPS 202 `pad10*1` padded byte stream. -/
def pad10star1 (rate dom : Nat) (msg : List UInt8) : List UInt8 :=
  (pad10star1Blocks rate dom msg).flatten

theorem pad10star1FinalBlock_length (rate dom : Nat) (rem : List UInt8) (hrem : rem.length < rate) :
    (pad10star1FinalBlock rate dom rem).length = rate := by
  unfold pad10star1FinalBlock
  split
  · rename_i heq
    have h1 : rem.length + 1 = rate := eq_of_beq heq
    simp [h1]
  · rename_i hne
    have h1 : rem.length + 1 ≠ rate := fun h => hne (beq_iff_eq.mpr h)
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega

private theorem u8_ofNat_lt256_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (heq : UInt8.ofNat a = UInt8.ofNat b) : a = b := by
  have h := congrArg UInt8.toNat heq
  have h1 : (UInt8.ofNat a).toNat = a % 256 := rfl
  have h2 : (UInt8.ofNat b).toNat = b % 256 := rfl
  rw [h1, h2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

private theorem nat_xor_0x80_inj {a b : Nat}
    (heq : a ^^^ 0x80 = b ^^^ 0x80) : a = b := by
  have h1 : (a ^^^ 0x80) ^^^ 0x80 = (b ^^^ 0x80) ^^^ 0x80 := congrArg (· ^^^ 0x80) heq
  have hcancel : ∀ x : Nat, (x ^^^ 0x80) ^^^ 0x80 = x := fun x => by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    cases x.testBit k <;> cases (0x80 : Nat).testBit k <;> rfl
  rw [hcancel a, hcancel b] at h1
  exact h1

/-- **Theorem (`pad10star1FinalBlock_domain_separation`)**:
For ANY rate `rate > 0`, ANY distinct domain bytes `dom1 ≠ dom2` (`< 0x80`), and ANY partial
remainder `rem` (`rem.length < rate`), the padded final blocks are strictly distinct —
including the single-byte boundary case `rem.length = rate - 1` where `dom ⊕ 0x80` merges
into the final byte (`0x86` vs `0x9F`). -/
theorem pad10star1FinalBlock_domain_separation (rate dom1 dom2 : Nat) (rem : List UInt8)
    (_hrem : rem.length < rate) (hd1 : dom1 < 0x80) (hd2 : dom2 < 0x80) (hne : dom1 ≠ dom2) :
    pad10star1FinalBlock rate dom1 rem ≠ pad10star1FinalBlock rate dom2 rem := by
  intro heq
  unfold pad10star1FinalBlock at heq
  split at heq
  · have hcons := List.append_cancel_left heq
    have hbyte : UInt8.ofNat ((dom1 % 256) ^^^ 0x80) = UInt8.ofNat ((dom2 % 256) ^^^ 0x80) := by
      simpa using hcons
    have hlt1 : dom1 ^^^ 0x80 < 256 := Nat.xor_lt_two_pow (n := 8) (by omega) (by decide)
    have hlt2 : dom2 ^^^ 0x80 < 256 := Nat.xor_lt_two_pow (n := 8) (by omega) (by decide)
    rw [Nat.mod_eq_of_lt (by omega : dom1 < 256), Nat.mod_eq_of_lt (by omega : dom2 < 256)] at hbyte
    exact hne (nat_xor_0x80_inj (u8_ofNat_lt256_inj hlt1 hlt2 hbyte))
  · simp only [List.append_assoc] at heq
    have htail := List.append_cancel_left heq
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
    rw [Nat.mod_eq_of_lt (by omega : dom1 < 256), Nat.mod_eq_of_lt (by omega : dom2 < 256)] at htail
    exact hne (u8_ofNat_lt256_inj (by omega) (by omega) htail.1)

private theorem pad10star1BlocksAux_domain_sep (rate dom1 dom2 : Nat)
    (hd1 : dom1 < 0x80) (hd2 : dom2 < 0x80) (hne : dom1 ≠ dom2) :
    ∀ (fuel : Nat) (msg : List UInt8), msg.length < fuel → 0 < rate →
      pad10star1BlocksAux rate dom1 fuel msg ≠ pad10star1BlocksAux rate dom2 fuel msg
  | 0, _, hlt, _ => by omega
  | fuel + 1, msg, hlt, hrate => by
    unfold pad10star1BlocksAux
    split
    · rename_i hshort
      intro heq
      simp only [List.cons.injEq, and_true] at heq
      exact pad10star1FinalBlock_domain_separation rate dom1 dom2 msg hshort hd1 hd2 hne heq
    · rename_i hlong
      intro heq
      simp only [List.cons.injEq, true_and] at heq
      have hdropLen : (msg.drop rate).length < fuel := by
        rw [List.length_drop]; omega
      exact pad10star1BlocksAux_domain_sep rate dom1 dom2 hd1 hd2 hne fuel (msg.drop rate) hdropLen hrate heq

/-- **Theorem (`sha3_vs_shake_domain_separation`)**:
For EVERY valid rate (`rate > 0`) and EVERY message `msg : List UInt8`, SHA3 (`0x06`) and
SHAKE (`0x1F`) produce strictly distinct padded final block sequences (`pad10star1Blocks`),
including the single-byte boundary case `msg.length % rate = rate - 1`. -/
theorem sha3_vs_shake_domain_separation (rate : Nat) (hrate : 0 < rate) (msg : List UInt8) :
    pad10star1Blocks rate 0x06 msg ≠ pad10star1Blocks rate 0x1F msg :=
  pad10star1BlocksAux_domain_sep rate 0x06 0x1F (by decide) (by decide) (by decide)
    (msg.length + 1) msg (Nat.lt_succ_self _) hrate

/-- **Theorem (`sha3_vs_shake_single_byte_pad_collision_free`)**:
At the single-byte `pad10*1` boundary (`rem.length = rate - 1`, i.e., `msg.length % rate = rate - 1`),
SHA3 appends `0x06 ⊕ 0x80 = 0x86` while SHAKE appends `0x1F ⊕ 0x80 = 0x9F`, which are collision-free
and yield distinct final blocks for EVERY boundary remainder `rem`. -/
theorem sha3_vs_shake_single_byte_pad_collision_free (rate : Nat) (rem : List UInt8)
    (hbound : rem.length + 1 = rate) :
    pad10star1FinalBlock rate 0x06 rem = rem ++ [0x86] ∧
    pad10star1FinalBlock rate 0x1F rem = rem ++ [0x9F] ∧
    pad10star1FinalBlock rate 0x06 rem ≠ pad10star1FinalBlock rate 0x1F rem := by
  have hbeq : (rem.length + 1 == rate) = true := beq_iff_eq.mpr hbound
  refine ⟨?_, ?_, ?_⟩
  · unfold pad10star1FinalBlock; rw [hbeq]; rfl
  · unfold pad10star1FinalBlock; rw [hbeq]; rfl
  · exact pad10star1FinalBlock_domain_separation rate 0x06 0x1F rem (by omega)
      (by decide) (by decide) (by decide)

/-- XOR a rate-sized byte block into a `KeccakState` starting at byte offset 0. -/
def spongeXorRateBlock (st : KeccakState) (blk : List UInt8) : KeccakState :=
  keccakXorBytes st 0 (toNatBytes blk)

/-- Multi-block FIPS 202 sponge absorb phase: for each rate block, XOR into state then apply
`Keccak-f[1600]`. -/
def spongeAbsorbBlocks (st : KeccakState) : List (List UInt8) → KeccakState
  | [] => st
  | blk :: rest => spongeAbsorbBlocks (keccakF1600 (spongeXorRateBlock st blk)) rest

/-- Multi-block FIPS 202 sponge squeeze phase returning `outLen` bytes as `List UInt8`. -/
def spongeSqueezeBytes (rate outLen : Nat) (st : KeccakState) : List UInt8 :=
  ofNatBytes (keccakSqueeze rate (outLen + 1) st outLen)

/-- Complete FIPS 202 Sponge Construction via explicit `pad10*1` blocks + multi-block absorb +
multi-block squeeze. -/
def fips202Sponge (rate dom outLen : Nat) (msg : List UInt8) : List UInt8 :=
  spongeSqueezeBytes rate outLen (spongeAbsorbBlocks keccakZero (pad10star1Blocks rate dom msg))

private def keccakXorLaneIf (st : KeccakState) (idx v : Nat) : KeccakState :=
  ⟨if idx == 0  then st.a0  ^^^ v else st.a0,
   if idx == 1  then st.a1  ^^^ v else st.a1,
   if idx == 2  then st.a2  ^^^ v else st.a2,
   if idx == 3  then st.a3  ^^^ v else st.a3,
   if idx == 4  then st.a4  ^^^ v else st.a4,
   if idx == 5  then st.a5  ^^^ v else st.a5,
   if idx == 6  then st.a6  ^^^ v else st.a6,
   if idx == 7  then st.a7  ^^^ v else st.a7,
   if idx == 8  then st.a8  ^^^ v else st.a8,
   if idx == 9  then st.a9  ^^^ v else st.a9,
   if idx == 10 then st.a10 ^^^ v else st.a10,
   if idx == 11 then st.a11 ^^^ v else st.a11,
   if idx == 12 then st.a12 ^^^ v else st.a12,
   if idx == 13 then st.a13 ^^^ v else st.a13,
   if idx == 14 then st.a14 ^^^ v else st.a14,
   if idx == 15 then st.a15 ^^^ v else st.a15,
   if idx == 16 then st.a16 ^^^ v else st.a16,
   if idx == 17 then st.a17 ^^^ v else st.a17,
   if idx == 18 then st.a18 ^^^ v else st.a18,
   if idx == 19 then st.a19 ^^^ v else st.a19,
   if idx == 20 then st.a20 ^^^ v else st.a20,
   if idx == 21 then st.a21 ^^^ v else st.a21,
   if idx == 22 then st.a22 ^^^ v else st.a22,
   if idx == 23 then st.a23 ^^^ v else st.a23,
   if idx == 24 then st.a24 ^^^ v else st.a24⟩

private theorem keccakXorLane_eq_if (st : KeccakState) (idx v : Nat) :
    keccakXorLane st idx v = keccakXorLaneIf st idx v := by
  match idx with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => rfl
  | k + 25 =>
    have h : ∀ n < 25, (k + 25 == n) = false := fun n hn => beq_false_of_ne (by omega)
    unfold keccakXorLane keccakXorLaneIf
    simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
               h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
               h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
               h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide),
               h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide),
               h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide),
               h 24 (by decide), Bool.false_eq_true, ↓reduceIte]

private theorem keccakGetLane_xorLaneIf (st : KeccakState) (idx laneIdx v : Nat) :
    keccakGetLane (keccakXorLaneIf st idx v) laneIdx =
      if laneIdx < 25 then (if idx == laneIdx then keccakGetLane st laneIdx ^^^ v else keccakGetLane st laneIdx)
      else 0 := by
  match laneIdx with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => rfl
  | k + 25 =>
    have h : ¬(k + 25 < 25) := by omega
    simp only [keccakGetLane, h, ↓reduceIte]

/-- **Theorem (`keccakGetLane_xorLane_ne`)**:
XORing lane `idx` leaves every other lane `laneIdx ≠ idx` strictly unchanged. -/
theorem keccakGetLane_xorLane_ne (st : KeccakState) (idx laneIdx v : Nat) (hne : idx ≠ laneIdx) :
    keccakGetLane (keccakXorLane st idx v) laneIdx = keccakGetLane st laneIdx := by
  rw [keccakXorLane_eq_if, keccakGetLane_xorLaneIf]
  by_cases hlt : laneIdx < 25
  · simp only [hlt, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
  · simp only [hlt, ↓reduceIte]
    match laneIdx, hlt with
    | k + 25, _ => rfl

/-- **Theorem (`keccakGetLane_xorByte_preserves_cap`)**:
XORing any byte at `pos < rate` (`rate % 8 = 0`) never mutates any capacity lane `laneIdx ≥ rate / 8`. -/
theorem keccakGetLane_xorByte_preserves_cap (st : KeccakState) (rate pos b laneIdx : Nat)
    (hmod : rate % 8 = 0) (hpos : pos < rate) (hcap : rate / 8 ≤ laneIdx) :
    keccakGetLane (keccakXorByte st pos b) laneIdx = keccakGetLane st laneIdx :=
  keccakGetLane_xorLane_ne st (pos / 8) laneIdx _ (by omega)

/-- **Theorem (`keccakXorBytes_preserves_capacity`)**:
XORing any byte list `bs` starting at `pos` with `pos + bs.length ≤ rate` (`rate % 8 = 0`)
NEVER mutates any capacity lane `laneIdx ≥ rate / 8`. -/
theorem keccakXorBytes_preserves_capacity (rate laneIdx : Nat)
    (hmod : rate % 8 = 0) (hcap : rate / 8 ≤ laneIdx) :
    ∀ (st : KeccakState) (pos : Nat) (bs : List Nat),
      pos + bs.length ≤ rate →
      keccakGetLane (keccakXorBytes st pos bs) laneIdx = keccakGetLane st laneIdx
  | _, _, [], _ => rfl
  | st, pos, b :: bs, hfit => by
    simp only [keccakXorBytes]
    have htail := keccakXorBytes_preserves_capacity rate laneIdx hmod hcap
      (keccakXorByte st pos b) (pos + 1) bs (by simp at hfit; omega)
    rw [htail]
    exact keccakGetLane_xorByte_preserves_cap st rate pos b laneIdx hmod (by simp at hfit; omega) hcap

/-- **Theorem (`spongeXorRateBlock_preserves_capacity`)**:
Absorbing ANY rate-sized block (`blk.length ≤ rate`, `rate % 8 = 0`) into a `KeccakState`
NEVER mutates ANY capacity lane (`laneIdx ≥ rate / 8`). -/
theorem spongeXorRateBlock_preserves_capacity (st : KeccakState) (rate laneIdx : Nat)
    (blk : List UInt8) (hmod : rate % 8 = 0) (hlen : blk.length ≤ rate)
    (hcap : rate / 8 ≤ laneIdx) :
    keccakGetLane (spongeXorRateBlock st blk) laneIdx = keccakGetLane st laneIdx := by
  unfold spongeXorRateBlock toNatBytes
  exact keccakXorBytes_preserves_capacity rate laneIdx hmod hcap st 0 (blk.map UInt8.toNat)
    (by simp [hlen])

/-- **Theorem (`spongeAbsorbPad_preserves_capacity`)**:
Absorbing a partial remainder `rem` (`rem.length < rate`) plus `pad10*1` domain byte `dom`
and final `0x80` bit NEVER mutates ANY capacity lane (`laneIdx ≥ rate / 8`) prior to `Keccak-f[1600]`. -/
theorem spongeAbsorbPad_preserves_capacity (st : KeccakState) (rate dom laneIdx : Nat)
    (rem : List UInt8) (hmod : rate % 8 = 0) (hrem : rem.length < rate)
    (hcap : rate / 8 ≤ laneIdx) :
    let st1 := keccakXorBytes st 0 (toNatBytes rem)
    let st2 := keccakXorByte st1 rem.length dom
    let st3 := keccakXorByte st2 (rate - 1) 0x80
    keccakGetLane st3 laneIdx = keccakGetLane st laneIdx := by
  dsimp only
  rw [keccakGetLane_xorByte_preserves_cap _ rate (rate - 1) 0x80 laneIdx hmod (by omega) hcap]
  rw [keccakGetLane_xorByte_preserves_cap _ rate rem.length dom laneIdx hmod hrem hcap]
  exact keccakXorBytes_preserves_capacity rate laneIdx hmod hcap st 0 (toNatBytes rem)
    (by unfold toNatBytes; simp; omega)

/-! ### Exact Algebraic Equivalence between Explicit `pad10*1` Sponge and Streaming `keccakAbsorb` -/

private theorem keccakState_ext (s1 s2 : KeccakState)
    (h : ∀ i < 25, keccakGetLane s1 i = keccakGetLane s2 i) : s1 = s2 := by
  cases s1; cases s2
  congr 1
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact h 7 (by decide)
  · exact h 8 (by decide)
  · exact h 9 (by decide)
  · exact h 10 (by decide)
  · exact h 11 (by decide)
  · exact h 12 (by decide)
  · exact h 13 (by decide)
  · exact h 14 (by decide)
  · exact h 15 (by decide)
  · exact h 16 (by decide)
  · exact h 17 (by decide)
  · exact h 18 (by decide)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact h 21 (by decide)
  · exact h 22 (by decide)
  · exact h 23 (by decide)
  · exact h 24 (by decide)

private theorem keccakGetLane_xorLane_same (st : KeccakState) (idx v : Nat) (hidx : idx < 25) :
    keccakGetLane (keccakXorLane st idx v) idx = keccakGetLane st idx ^^^ v := by
  match idx with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

private theorem keccakXorLane_zero (st : KeccakState) (idx : Nat) :
    keccakXorLane st idx 0 = st := by
  apply keccakState_ext; intro i hi
  by_cases h : idx = i
  · subst h; rw [keccakGetLane_xorLane_same st idx 0 hi, Nat.xor_zero]
  · exact keccakGetLane_xorLane_ne st idx i 0 h

private theorem keccakXorByte_zero (st : KeccakState) (pos : Nat) :
    keccakXorByte st pos 0 = st := by
  unfold keccakXorByte
  have hz : (0 % 256) <<< ((pos % 8) * 8) = 0 := by simp
  rw [hz]
  exact keccakXorLane_zero st (pos / 8)

private theorem keccakXorBytes_append (st : KeccakState) (pos : Nat) (xs ys : List Nat) :
    keccakXorBytes st pos (xs ++ ys) = keccakXorBytes (keccakXorBytes st pos xs) (pos + xs.length) ys := by
  induction xs generalizing st pos with
  | nil => simp [keccakXorBytes]
  | cons x xs ih =>
    simp only [List.cons_append, keccakXorBytes, List.length_cons]
    rw [ih (keccakXorByte st pos x) (pos + 1)]
    congr 1; omega

private theorem keccakXorBytes_replicate_zero (st : KeccakState) (pos n : Nat) :
    keccakXorBytes st pos (List.replicate n 0) = st := by
  induction n generalizing st pos with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, keccakXorBytes, keccakXorByte_zero]
    exact ih st (pos + 1)

private theorem keccakXorLane_same (st : KeccakState) (idx v1 v2 : Nat) :
    keccakXorLane (keccakXorLane st idx v1) idx v2 = keccakXorLane st idx (v1 ^^^ v2) := by
  apply keccakState_ext; intro i hi
  by_cases h : idx = i
  · subst h
    rw [keccakGetLane_xorLane_same _ idx v2 hi, keccakGetLane_xorLane_same st idx v1 hi,
        keccakGetLane_xorLane_same st idx (v1 ^^^ v2) hi, Nat.xor_assoc]
  · rw [keccakGetLane_xorLane_ne _ idx i v2 h, keccakGetLane_xorLane_ne st idx i v1 h,
        keccakGetLane_xorLane_ne st idx i (v1 ^^^ v2) h]

private theorem keccakXorByte_same (st : KeccakState) (pos b1 b2 : Nat) :
    keccakXorByte (keccakXorByte st pos b1) pos b2 =
      keccakXorByte st pos ((b1 % 256) ^^^ (b2 % 256)) := by
  unfold keccakXorByte
  rw [keccakXorLane_same]
  congr 1
  have hlt : (b1 % 256) ^^^ (b2 % 256) < 256 :=
    Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt b1 (by decide)) (Nat.mod_lt b2 (by decide))
  rw [Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases h : (pos % 8) * 8 ≤ k
  · simp [h]
  · simp [h]

private theorem spongeXorRateBlock_pad10star1FinalBlock (st : KeccakState) (rate dom : Nat)
    (rem : List UInt8) (hrem : rem.length < rate) :
    spongeXorRateBlock st (pad10star1FinalBlock rate dom rem) =
      keccakXorByte (keccakXorByte (keccakXorBytes st 0 (toNatBytes rem)) rem.length dom) (rate - 1) 0x80 := by
  unfold spongeXorRateBlock pad10star1FinalBlock toNatBytes
  split
  · rename_i heq
    have h1 : rem.length + 1 = rate := eq_of_beq heq
    have hpos : rate - 1 = rem.length := by omega
    rw [hpos, List.map_append, keccakXorBytes_append]
    simp only [Nat.zero_add, List.length_map, List.map_cons, List.map_nil, keccakXorBytes]
    have hlt : (dom % 256) ^^^ 0x80 < 256 :=
      Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt dom (by decide)) (by decide)
    have hbyte : (UInt8.ofNat ((dom % 256) ^^^ 0x80)).toNat = (dom % 256) ^^^ (0x80 % 256) := by
      have hm : (UInt8.ofNat ((dom % 256) ^^^ 0x80)).toNat = ((dom % 256) ^^^ 0x80) % 256 := rfl
      rw [hm, Nat.mod_eq_of_lt hlt]
    rw [hbyte, ← keccakXorByte_same]
  · rename_i hne
    have h1 : rem.length + 1 ≠ rate := fun h => hne (beq_iff_eq.mpr h)
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]
    rw [keccakXorBytes_append, keccakXorBytes_append, keccakXorBytes_append]
    simp only [Nat.zero_add, List.length_map, keccakXorBytes]
    have hdom : (UInt8.ofNat (dom % 256)).toNat = dom % 256 := by
      have hm : (UInt8.ofNat (dom % 256)).toNat = (dom % 256) % 256 := rfl
      rw [hm, Nat.mod_mod]
    have h0 : (0 : UInt8).toNat = 0 := rfl
    have h80 : (0x80 : UInt8).toNat = 0x80 := rfl
    rw [hdom, h0, h80, keccakXorBytes_replicate_zero]
    have hdomEq : keccakXorByte (keccakXorBytes st 0 (rem.map UInt8.toNat)) rem.length (dom % 256) =
        keccakXorByte (keccakXorBytes st 0 (rem.map UInt8.toNat)) rem.length dom := by
      unfold keccakXorByte; rw [Nat.mod_mod]
    rw [hdomEq]
    simp only [List.length_append, List.length_map, List.length_singleton, List.length_replicate]
    have hpos : rem.length + 1 + (rate - rem.length - 2) = rate - 1 := by omega
    rw [hpos]

private theorem spongeAbsorbBlocks_aux_eq (rate dom : Nat) :
    ∀ (fuel : Nat) (st : KeccakState) (msg : List UInt8),
      msg.length < fuel → 0 < rate →
      spongeAbsorbBlocks st (pad10star1BlocksAux rate dom fuel msg) =
        keccakAbsorb rate dom fuel st (toNatBytes msg)
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, st, msg, hlt, hrate => by
    unfold pad10star1BlocksAux keccakAbsorb
    have hlenMap : (toNatBytes msg).length = msg.length := List.length_map _
    rw [hlenMap]
    split
    · rename_i hshort
      simp only [spongeAbsorbBlocks]
      rw [spongeXorRateBlock_pad10star1FinalBlock st rate dom msg hshort]
    · rename_i hlong
      simp only [spongeAbsorbBlocks, spongeXorRateBlock, toNatBytes]
      have htake : (msg.take rate).map UInt8.toNat = (msg.map UInt8.toNat).take rate :=
        List.map_take
      have hdrop : (msg.drop rate).map UInt8.toNat = (msg.map UInt8.toNat).drop rate :=
        List.map_drop
      rw [htake]
      have ih := spongeAbsorbBlocks_aux_eq rate dom fuel
        (keccakF1600 (keccakXorBytes st 0 ((msg.map UInt8.toNat).take rate)))
        (msg.drop rate) (by rw [List.length_drop]; omega) hrate
      rw [ih]
      unfold toNatBytes
      rw [hdrop]

/-- **Theorem (`fips202Sponge_eq_keccakSponge`)**:
Exact algebraic equivalence between our explicit multi-block `pad10*1` sponge construction
(`fips202Sponge`) and `NoblePqcLmsSem.keccakSponge` for ALL `rate > 0`, `dom`, `outLen`, and
`msg : List UInt8`. -/
theorem fips202Sponge_eq_keccakSponge (rate dom outLen : Nat) (hrate : 0 < rate) (msg : List UInt8) :
    fips202Sponge rate dom outLen msg =
      ofNatBytes (keccakSponge rate dom outLen (toNatBytes msg)) := by
  unfold fips202Sponge spongeSqueezeBytes pad10star1Blocks keccakSponge
  have hlen : (toNatBytes msg).length = msg.length := List.length_map _
  rw [hlen, spongeAbsorbBlocks_aux_eq rate dom (msg.length + 1) keccakZero msg (Nat.lt_succ_self _) hrate]

/-- NIST FIPS 202 `SHA3-256` (`r = 136`, `c = 64`, `dom = 0x06`, 32-byte digest). -/
def sha3_256 (msg : List UInt8) : List UInt8 :=
  ofNatBytes (keccakSponge 136 0x06 32 (toNatBytes msg))

/-- NIST FIPS 202 `SHA3-384` (`r = 104`, `c = 96`, `dom = 0x06`, 48-byte digest). -/
def sha3_384 (msg : List UInt8) : List UInt8 :=
  ofNatBytes (keccakSponge 104 0x06 48 (toNatBytes msg))

/-- NIST FIPS 202 `SHA3-512` (`r = 72`, `c = 128`, `dom = 0x06`, 64-byte digest). -/
def sha3_512 (msg : List UInt8) : List UInt8 :=
  ofNatBytes (keccakSponge 72 0x06 64 (toNatBytes msg))

/-- NIST FIPS 202 `SHAKE128` XOF (`r = 168`, `c = 32`, `dom = 0x1F`, `outLen`-byte output). -/
def shake128 (outLen : Nat) (msg : List UInt8) : List UInt8 :=
  ofNatBytes (keccakSponge 168 0x1F outLen (toNatBytes msg))

/-- NIST FIPS 202 `SHAKE256` XOF (`r = 136`, `c = 64`, `dom = 0x1F`, `outLen`-byte output). -/
def shake256 (outLen : Nat) (msg : List UInt8) : List UInt8 :=
  ofNatBytes (keccakSponge 136 0x1F outLen (toNatBytes msg))

/-! ### Multi-Block Squeeze Length & XOF Prefix Consistency Theorems -/

private theorem keccakReadBlockAux_len (st : KeccakState) (pos k : Nat) :
    (keccakReadBlockAux st pos k).length = k := by
  induction k generalizing pos with
  | zero => rfl
  | succ n ih => simp [keccakReadBlockAux, ih]

private theorem keccakReadBlockAux_take (st : KeccakState) (pos k1 k2 : Nat) (h : k1 ≤ k2) :
    (keccakReadBlockAux st pos k2).take k1 = keccakReadBlockAux st pos k1 := by
  induction k1 generalizing pos k2 with
  | zero => rfl
  | succ n ih =>
    cases k2 with
    | zero => omega
    | succ m =>
      simp only [keccakReadBlockAux, List.take_succ_cons]
      congr 1
      exact ih (pos + 1) m (by omega)

theorem keccakSqueeze_length (rate : Nat) (hrate : 0 < rate) :
    ∀ (fuel : Nat) (st : KeccakState) (rem : Nat), rem < fuel →
      (keccakSqueeze rate fuel st rem).length = rem
  | 0, _, _, h => by omega
  | fuel + 1, st, rem, h => by
    unfold keccakSqueeze
    split
    · rename_i hz; exact (eq_of_beq hz).symm
    · rename_i hnz
      split
      · exact keccakReadBlockAux_len st 0 rem
      · rename_i hgt
        rw [List.length_append, keccakReadBlockAux_len,
            keccakSqueeze_length rate hrate fuel (keccakF1600 st) (rem - rate) (by omega)]
        omega

/-- **Theorem (`fips202_output_lengths`)**:
Exact output lengths for all five FIPS 202 functions (including arbitrary multi-block XOF outputs). -/
theorem fips202_output_lengths (outLen : Nat) (msg : List UInt8) :
    (sha3_256 msg).length = 32 ∧
    (sha3_384 msg).length = 48 ∧
    (sha3_512 msg).length = 64 ∧
    (shake128 outLen msg).length = outLen ∧
    (shake256 outLen msg).length = outLen := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [sha3_256, sha3_384, sha3_512, shake128, shake256, ofNatBytes, keccakSponge];
     rw [List.length_map];
     exact keccakSqueeze_length _ (by decide) _ _ _ (Nat.lt_succ_self _))

private theorem keccakSqueeze_take_prefix (rate : Nat) (hrate : 0 < rate) :
    ∀ (fuel2 fuel1 : Nat) (st : KeccakState) (d1 d2 : Nat),
      d1 ≤ d2 → d1 < fuel1 → d2 < fuel2 →
      (keccakSqueeze rate fuel2 st d2).take d1 = keccakSqueeze rate fuel1 st d1
  | 0, _, _, _, _, _, _, h2 => by omega
  | _, 0, _, _, _, _, h1, _ => by omega
  | fuel2 + 1, fuel1 + 1, st, d1, d2, hle, h1, h2 => by
    unfold keccakSqueeze
    by_cases hd1z : d1 = 0
    · subst hd1z
      simp
    · have hd1nz : (d1 == 0) = false := beq_false_of_ne hd1z
      have hd2nz : (d2 == 0) = false := beq_false_of_ne (by omega)
      simp only [hd1nz, hd2nz, Bool.false_eq_true, ↓reduceIte]
      by_cases h1le : d1 ≤ rate
      · simp only [h1le, ↓reduceIte]
        by_cases h2le : d2 ≤ rate
        · simp only [h2le, ↓reduceIte]
          exact keccakReadBlockAux_take st 0 d1 d2 hle
        · simp only [h2le, ↓reduceIte]
          rw [List.take_append_of_le_length (by rw [keccakReadBlockAux_len]; exact h1le)]
          exact keccakReadBlockAux_take st 0 d1 rate h1le
      · have h2gt : ¬(d2 ≤ rate) := by omega
        simp only [h1le, h2gt, ↓reduceIte]
        rw [List.take_append, List.take_of_length_le (by rw [keccakReadBlockAux_len]; omega),
            keccakReadBlockAux_len]
        congr 1
        exact keccakSqueeze_take_prefix rate hrate fuel2 fuel1 (keccakF1600 st)
          (d1 - rate) (d2 - rate) (by omega) (by omega) (by omega)

/-- **Theorem (`shake256_prefix_consistent`)**:
FIPS 202 XOF Prefix Consistency: for ANY `d1 ≤ d2` (including multi-block squeezes crossing
the 136-byte rate boundary!) and ANY message `msg`, taking the first `d1` bytes of
`shake256 d2 msg` equals `shake256 d1 msg`. -/
theorem shake256_prefix_consistent (d1 d2 : Nat) (hle : d1 ≤ d2) (msg : List UInt8) :
    (shake256 d2 msg).take d1 = shake256 d1 msg := by
  unfold shake256 ofNatBytes keccakSponge
  rw [← List.map_take]
  congr 1
  exact keccakSqueeze_take_prefix 136 (by decide) (d2 + 1) (d1 + 1) _ d1 d2 hle
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)

/-- **Theorem (`shake128_prefix_consistent`)**:
FIPS 202 XOF Prefix Consistency for `SHAKE128` across arbitrary multi-block output lengths. -/
theorem shake128_prefix_consistent (d1 d2 : Nat) (hle : d1 ≤ d2) (msg : List UInt8) :
    (shake128 d2 msg).take d1 = shake128 d1 msg := by
  unfold shake128 ofNatBytes keccakSponge
  rw [← List.map_take]
  congr 1
  exact keccakSqueeze_take_prefix 168 (by decide) (d2 + 1) (d1 + 1) _ d1 d2 hle
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)

/-! ============================================================================
    SECTION 4: Exact NIST FIPS 202 Known-Answer Tests (Pure Kernel `rfl`)
               & 1-Bit Input Tamper Negative Control
    ============================================================================ -/

/-- Official NIST FIPS 202 `SHA3-256("")`:
`a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a`. -/
def expectedSha3_256Empty : List UInt8 :=
[
  0xa7, 0xff, 0xc6, 0xf8, 0xbf, 0x1e, 0xd7, 0x66,
  0x51, 0xc1, 0x47, 0x56, 0xa0, 0x61, 0xd6, 0x62,
  0xf5, 0x80, 0xff, 0x4d, 0xe4, 0x3b, 0x49, 0xfa,
  0x82, 0xd8, 0x0a, 0x4b, 0x80, 0xf8, 0x43, 0x4a
]

/-- Official NIST FIPS 202 `SHA3-256("abc")`:
`3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532`. -/
def expectedSha3_256Abc : List UInt8 :=
[
  0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2,
  0x04, 0x5c, 0x17, 0x2d, 0x6b, 0xd3, 0x90, 0xbd,
  0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d, 0x52, 0x5b,
  0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32
]

/-- Official NIST FIPS 202 `SHA3-512("")`:
`a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26`. -/
def expectedSha3_512EmptyBytes : List UInt8 :=
[
  0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5,
  0xc8, 0xb5, 0x67, 0xdc, 0x18, 0x5a, 0x75, 0x6e,
  0x97, 0xc9, 0x82, 0x16, 0x4f, 0xe2, 0x58, 0x59,
  0xe0, 0xd1, 0xdc, 0xc1, 0x47, 0x5c, 0x80, 0xa6,
  0x15, 0xb2, 0x12, 0x3a, 0xf1, 0xf5, 0xf9, 0x4c,
  0x11, 0xe3, 0xe9, 0x40, 0x2c, 0x3a, 0xc5, 0x58,
  0xf5, 0x00, 0x19, 0x9d, 0x95, 0xb6, 0xd3, 0xe3,
  0x01, 0x75, 0x85, 0x86, 0x28, 0x1d, 0xcd, 0x26
]

/-- Official NIST FIPS 202 `SHAKE256("", 32 bytes)`:
`46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f`. -/
def expectedShake256Empty32Bytes : List UInt8 :=
[
  0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
  0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
  0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
  0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f
]

/-- **KAT 1 (`sha3_256_empty_kat`)**: Official NIST FIPS 202 `SHA3-256("")` by pure kernel `rfl`. -/
theorem sha3_256_empty_kat : sha3_256 [] = expectedSha3_256Empty := rfl

/-- **KAT 2 (`sha3_256_abc_kat`)**: Official NIST FIPS 202 `SHA3-256("abc")` by pure kernel `rfl`. -/
theorem sha3_256_abc_kat : sha3_256 [0x61, 0x62, 0x63] = expectedSha3_256Abc := rfl

/-- **KAT 3 (`sha3_512_empty_kat`)**: Official NIST FIPS 202 `SHA3-512("")` by pure kernel `rfl`. -/
theorem sha3_512_empty_kat : sha3_512 [] = expectedSha3_512EmptyBytes := rfl

/-- **KAT 4 (`shake256_empty_32_kat`)**: Official NIST FIPS 202 `SHAKE256("", 32)` by pure kernel `rfl`. -/
theorem shake256_empty_32_kat : shake256 32 [] = expectedShake256Empty32Bytes := rfl

/-- **Negative Control (`sha3_256_abc_1bit_tamper_control`)**:
Flipping bit 0 of byte 0 of `"abc"` (`0x61 -> 0x60`, `"``bc"`) yields a completely different
`SHA3-256` digest rejected by `ctEqBytes` (pure kernel `rfl`). -/
theorem sha3_256_abc_1bit_tamper_control :
    let msg : List UInt8 := [0x61, 0x62, 0x63]
    let bad := flipByteBit msg 0 0
    ctEqBytes (sha3_256 msg) (sha3_256 bad) = false ∧
    sha3_256 msg ≠ sha3_256 bad :=
  ⟨rfl, by intro h; exact absurd ((ctEqBytes_iff_eq _ _).mpr h) (by decide)⟩

/-! ============================================================================
    SECTION 5: Verbatim 907-Byte x86-64 Sponge Rate-Absorb XOR + Domain-Pad
               Hardware Refinement, Capacity Invariance & Negative Controls
    ============================================================================ -/

/-- Two memory spans `[base1, base1 + len1)` and `[base2, base2 + len2)` are disjoint. -/
def DisjointSpan (base1 : BitVec 64) (len1 : Nat) (base2 : BitVec 64) (len2 : Nat) : Prop :=
  ∀ i j : Nat, i < len1 → j < len2 → base1 + BitVec.ofNat 64 i ≠ base2 + BitVec.ofNat 64 j

/-- Little-endian 25-lane `KeccakState` read from `base[0..200)` in memory `mem`. -/
def keccakStateOfMem (mem : Mem) (base : BitVec 64) : KeccakState :=
  ⟨(readU64 mem (base + 0#64)).toNat,   (readU64 mem (base + 8#64)).toNat,
   (readU64 mem (base + 16#64)).toNat,  (readU64 mem (base + 24#64)).toNat,
   (readU64 mem (base + 32#64)).toNat,  (readU64 mem (base + 40#64)).toNat,
   (readU64 mem (base + 48#64)).toNat,  (readU64 mem (base + 56#64)).toNat,
   (readU64 mem (base + 64#64)).toNat,  (readU64 mem (base + 72#64)).toNat,
   (readU64 mem (base + 80#64)).toNat,  (readU64 mem (base + 88#64)).toNat,
   (readU64 mem (base + 96#64)).toNat,  (readU64 mem (base + 104#64)).toNat,
   (readU64 mem (base + 112#64)).toNat, (readU64 mem (base + 120#64)).toNat,
   (readU64 mem (base + 128#64)).toNat, (readU64 mem (base + 136#64)).toNat,
   (readU64 mem (base + 144#64)).toNat, (readU64 mem (base + 152#64)).toNat,
   (readU64 mem (base + 160#64)).toNat, (readU64 mem (base + 168#64)).toNat,
   (readU64 mem (base + 176#64)).toNat, (readU64 mem (base + 184#64)).toNat,
   (readU64 mem (base + 192#64)).toNat⟩

/-- Pure lane-wise XOR of the 17 rate lanes (`0..16`, 136 B) from `blkMem[blkBase..blkBase+136)`
into `st`, leaving capacity lanes `17..24` identically unchanged. -/
def fips202XorRateLanesAux (blkMem : Mem) (blkBase : BitVec 64) :
    Nat → Nat → KeccakState → KeccakState
  | _, 0, st => st
  | idx, k + 1, st =>
    let blkLane := (readU64 blkMem (blkBase + BitVec.ofNat 64 (8 * idx))).toNat
    fips202XorRateLanesAux blkMem blkBase (idx + 1) k (keccakXorLane st idx blkLane)

/-- Pure FIPS 202 sponge rate-absorb XOR + domain-separation pad (`0x06`/`0x1F` + `0x80`) model
over 25 Keccak lanes. -/
def fips202RateAbsorbPadModel (st : KeccakState) (blkMem : Mem) (blkBase : BitVec 64)
    (dom padPos : Nat) : KeccakState :=
  let st1 := fips202XorRateLanesAux blkMem blkBase 0 17 st
  if padPos < 136 then
    keccakXorByte (keccakXorByte st1 padPos dom) 135 0x80
  else
    st1

private theorem bv64_add_ofNat_assoc (b : BitVec 64) (x y : Nat) :
    (b + BitVec.ofNat 64 x) + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem bv64_add_ofNat_ne {b : BitVec 64} {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hne : x ≠ y) :
    b + BitVec.ofNat 64 x ≠ b + BitVec.ofNat 64 y := by
  intro h
  have h1 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by
    have := congrArg (fun z => z - b) h
    simpa [BitVec.add_comm] using this
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2
  exact hne h2

private def MemAgreesOutside (m1 m2 : Mem) (base : BitVec 64) (lo hi : Nat) : Prop :=
  ∀ addr : BitVec 64, (∀ off : Nat, lo ≤ off → off < hi → addr ≠ base + BitVec.ofNat 64 off) →
    m1 addr = m2 addr

private theorem memAgreesOutside_refl (m : Mem) (base : BitVec 64) (lo hi : Nat) :
    MemAgreesOutside m m base lo hi := fun _ _ => rfl

private theorem memAgreesOutside_trans {m1 m2 m3 : Mem} {base : BitVec 64} {lo hi : Nat}
    (h12 : MemAgreesOutside m1 m2 base lo hi) (h23 : MemAgreesOutside m2 m3 base lo hi) :
    MemAgreesOutside m1 m3 base lo hi :=
  fun a ha => (h12 a ha).trans (h23 a ha)

private theorem writeU8Bv_apply_ne (m : Mem) (p a : BitVec 64) (v : BitVec 8) (hne : a ≠ p) :
    writeU8Bv m p v a = m a := by
  simp [writeU8Bv, writeU8, hne]

private theorem writeU8Bv_agreesOutside (m : Mem) (base : BitVec 64) (off lo hi : Nat) (v : BitVec 8)
    (hlo : lo ≤ off) (hhi : off < hi) :
    MemAgreesOutside (writeU8Bv m (base + BitVec.ofNat 64 off) v) m base lo hi :=
  fun a ha => writeU8Bv_apply_ne m _ a v (ha off hlo hhi)

private theorem writeU64_apply_ne (m : Mem) (p a : BitVec 64) (v : BitVec 64)
    (h : ∀ k < 8, a ≠ p + BitVec.ofNat 64 k) :
    writeU64 m p v a = m a := by
  have h0 : a ≠ p := by have := h 0 (by decide); simpa using this
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp [writeU64, writeU8Bv, writeU8, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem writeU64_agreesOutside (m : Mem) (base : BitVec 64) (off lo hi : Nat) (v : BitVec 64)
    (hlo : lo ≤ off) (hhi : off + 8 ≤ hi) :
    MemAgreesOutside (writeU64 m (base + BitVec.ofNat 64 off) v) m base lo hi := by
  intro a ha
  apply writeU64_apply_ne
  intro k hk
  rw [bv64_add_ofNat_assoc]
  exact ha (off + k) (by omega) (by omega)

private theorem readU64_congr_bytes {m1 m2 : Mem} {p : BitVec 64}
    (h : ∀ k < 8, m1 (p + BitVec.ofNat 64 k) = m2 (p + BitVec.ofNat 64 k)) :
    readU64 m1 p = readU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa using h 0 (by decide)
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [readU64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readU64_eq_of_agreesOutside {m1 m2 : Mem} {base : BitVec 64} {lo hi off : Nat}
    (hag : MemAgreesOutside m1 m2 base lo hi)
    (hhi : hi < 2 ^ 64) (hoff : off + 8 ≤ 2 ^ 64)
    (hdisj : off + 8 ≤ lo ∨ hi ≤ off) :
    readU64 m1 (base + BitVec.ofNat 64 off) = readU64 m2 (base + BitVec.ofNat 64 off) := by
  apply readU64_congr_bytes
  intro k hk
  rw [bv64_add_ofNat_assoc]
  apply hag
  intro j hj1 hj2
  exact bv64_add_ofNat_ne (by omega) (by omega) (by omega)

private theorem readU64_eq_of_disjoint {m1 m2 : Mem} {base1 base2 : BitVec 64} {len1 len2 off : Nat}
    (hdisj : DisjointSpan base1 len1 base2 len2)
    (hag : MemAgreesOutside m1 m2 base1 0 len1)
    (hoff : off + 8 ≤ len2) :
    readU64 m1 (base2 + BitVec.ofNat 64 off) = readU64 m2 (base2 + BitVec.ofNat 64 off) := by
  apply readU64_congr_bytes
  intro k hk
  rw [bv64_add_ofNat_assoc]
  apply hag
  intro j _ hj
  exact (hdisj j (off + k) hj (by omega)).symm

private theorem getLsbD_zext8_shl (u : UInt8) (sh k : Nat) (hsh : sh < 64) (hk : k < 64) :
    (BitVec.zeroExtend 64 u.toBitVec <<< BitVec.ofNat 64 sh).getLsbD k =
      if sh ≤ k ∧ k < sh + 8 then u.toBitVec.getLsbD (k - sh) else false := by
  unfold BitVec.zeroExtend
  have hshNat : (BitVec.ofNat 64 sh).toNat = sh := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  change (BitVec.setWidth 64 u.toBitVec <<< (BitVec.ofNat 64 sh).toNat).getLsbD k = _
  rw [hshNat, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : sh ≤ k
  · by_cases h2 : k < sh + 8
    · have hlt : ¬(k < sh) := by omega
      have h64 : k - sh < 64 := by omega
      simp only [hk, hlt, h1, h2, and_self, h64, decide_true, decide_false, Bool.not_false,
                 Bool.true_and, ↓reduceIte]
    · have hlt : ¬(k < sh) := by omega
      have hge8 : 8 ≤ k - sh := by omega
      have hb0 : u.toBitVec.getLsbD (k - sh) = false := BitVec.getLsbD_of_ge _ _ hge8
      simp only [hlt, h2, and_false, hb0, Bool.and_false, ↓reduceIte]
  · have hlt : k < sh := by omega
    simp only [hk, hlt, h1, false_and, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte]

private theorem readU64_getLsbD_byte (mem : Mem) (p : BitVec 64) (k : Nat) (hk : k < 64) :
    (readU64 mem p).getLsbD k = (mem (p + BitVec.ofNat 64 (k / 8))).toBitVec.getLsbD (k % 8) := by
  unfold readU64
  have h0 : (BitVec.zeroExtend 64 (mem p).toBitVec).getLsbD k =
      if k < 8 then (mem p).toBitVec.getLsbD k else false := by
    unfold BitVec.zeroExtend
    rw [BitVec.getLsbD_setWidth]
    by_cases h : k < 8
    · simp only [hk, h, decide_true, Bool.true_and, ↓reduceIte]
    · simp only [hk, h, BitVec.getLsbD_of_ge _ _ (show 8 ≤ k by omega), Bool.and_false, ↓reduceIte]
  have h1 := getLsbD_zext8_shl (mem (p + 1#64)) 8 k (by decide) hk
  have h2 := getLsbD_zext8_shl (mem (p + 2#64)) 16 k (by decide) hk
  have h3 := getLsbD_zext8_shl (mem (p + 3#64)) 24 k (by decide) hk
  have h4 := getLsbD_zext8_shl (mem (p + 4#64)) 32 k (by decide) hk
  have h5 := getLsbD_zext8_shl (mem (p + 5#64)) 40 k (by decide) hk
  have h6 := getLsbD_zext8_shl (mem (p + 6#64)) 48 k (by decide) hk
  have h7 := getLsbD_zext8_shl (mem (p + 7#64)) 56 k (by decide) hk
  simp only [BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases c0 : k < 8
  · rw [show k / 8 = 0 by omega, show k % 8 = k by omega, BitVec.add_zero]
    simp only [c0, show ¬(8 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega,
               show ¬(32 ≤ k) by omega, show ¬(40 ≤ k) by omega, show ¬(48 ≤ k) by omega,
               show ¬(56 ≤ k) by omega, false_and, ↓reduceIte, Bool.or_false]
  · by_cases c1 : k < 16
    · rw [show k / 8 = 1 by omega, show k % 8 = k - 8 by omega]
      simp only [c0, c1, show 8 ≤ k by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega,
                 show ¬(32 ≤ k) by omega, show ¬(40 ≤ k) by omega, show ¬(48 ≤ k) by omega,
                 show ¬(56 ≤ k) by omega, and_self, false_and, ↓reduceIte, Bool.false_or, Bool.or_false]
    · by_cases c2 : k < 24
      · rw [show k / 8 = 2 by omega, show k % 8 = k - 16 by omega]
        simp only [c0, c1, c2, show 16 ≤ k by omega, show ¬(24 ≤ k) by omega, show ¬(32 ≤ k) by omega,
                   show ¬(40 ≤ k) by omega, show ¬(48 ≤ k) by omega, show ¬(56 ≤ k) by omega,
                   and_self, and_false, false_and, ↓reduceIte, Bool.false_or, Bool.or_false]
      · by_cases c3 : k < 32
        · rw [show k / 8 = 3 by omega, show k % 8 = k - 24 by omega]
          simp only [c0, c1, c2, c3, show 24 ≤ k by omega, show ¬(32 ≤ k) by omega,
                     show ¬(40 ≤ k) by omega, show ¬(48 ≤ k) by omega, show ¬(56 ≤ k) by omega,
                     and_self, and_false, false_and, ↓reduceIte, Bool.false_or, Bool.or_false]
        · by_cases c4 : k < 40
          · rw [show k / 8 = 4 by omega, show k % 8 = k - 32 by omega]
            simp only [c0, c1, c2, c3, c4, show 32 ≤ k by omega, show ¬(40 ≤ k) by omega,
                       show ¬(48 ≤ k) by omega, show ¬(56 ≤ k) by omega,
                       and_self, and_false, false_and, ↓reduceIte, Bool.false_or, Bool.or_false]
          · by_cases c5 : k < 48
            · rw [show k / 8 = 5 by omega, show k % 8 = k - 40 by omega]
              simp only [c0, c1, c2, c3, c4, c5, show 40 ≤ k by omega, show ¬(48 ≤ k) by omega,
                         show ¬(56 ≤ k) by omega, and_self, and_false, false_and, ↓reduceIte,
                         Bool.false_or, Bool.or_false]
            · by_cases c6 : k < 56
              · rw [show k / 8 = 6 by omega, show k % 8 = k - 48 by omega]
                simp only [c0, c1, c2, c3, c4, c5, c6, show 48 ≤ k by omega, show ¬(56 ≤ k) by omega,
                           and_self, and_false, false_and, ↓reduceIte, Bool.false_or, Bool.or_false]
              · rw [show k / 8 = 7 by omega, show k % 8 = k - 56 by omega]
                simp only [c0, c1, c2, c3, c4, c5, c6, hk, show 56 ≤ k by omega,
                           and_self, and_false, ↓reduceIte, Bool.false_or, Bool.or_false]

private theorem readU64_writeU8Bv_xor (mem : Mem) (p : BitVec 64) (j : Nat) (hj : j < 8) (b : BitVec 8) :
    readU64 (writeU8Bv mem (p + BitVec.ofNat 64 j) (readU8Bv mem (p + BitVec.ofNat 64 j) ^^^ b)) p =
      readU64 mem p ^^^ (BitVec.setWidth 64 b <<< (j * 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [readU64_getLsbD_byte _ p k hk, BitVec.getLsbD_xor, readU64_getLsbD_byte mem p k hk,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hdiv : k / 8 = j
  · rw [hdiv]
    have hge : ¬ k < j * 8 := by omega
    have hsub : k - j * 8 = k % 8 := by omega
    have hmod64 : k % 8 < 64 := by omega
    simp [writeU8Bv, writeU8, readU8Bv, hge, hsub, hmod64, hk]
  · have hne : p + BitVec.ofNat 64 (k / 8) ≠ p + BitVec.ofNat 64 j :=
      bv64_add_ofNat_ne (by omega) (by omega) hdiv
    rw [writeU8Bv_apply_ne _ _ _ _ hne]
    by_cases hlt : k < j * 8
    · simp [hlt, hk]
    · have hge8 : 8 ≤ k - j * 8 := by omega
      have hb0 : b.getLsbD (k - j * 8) = false := BitVec.getLsbD_of_ge _ _ hge8
      simp [hlt, hb0, hk]

private theorem keccakGetLane_stateOfMem (mem : Mem) (base : BitVec 64) (i : Nat) (hi : i < 25) :
    keccakGetLane (keccakStateOfMem mem base) i = (readU64 mem (base + BitVec.ofNat 64 (8 * i))).toNat := by
  match i with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8  | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

private theorem keccakStateOfMem_xorLane (mem : Mem) (base : BitVec 64) (lane : Nat)
    (hlane : lane < 25) (v : BitVec 64) :
    keccakStateOfMem
      (writeU64 mem (base + BitVec.ofNat 64 (8 * lane))
        (readU64 mem (base + BitVec.ofNat 64 (8 * lane)) ^^^ v)) base =
      keccakXorLane (keccakStateOfMem mem base) lane v.toNat := by
  apply keccakState_ext
  intro i hi
  rw [keccakGetLane_stateOfMem _ base i hi]
  by_cases heq : i = lane
  · subst heq
    rw [keccakGetLane_xorLane_same _ i _ hi, keccakGetLane_stateOfMem mem base i hi,
        NobleMemSem.readU64_writeU64_same, BitVec.toNat_xor]
  · rw [keccakGetLane_xorLane_ne _ lane i _ (Ne.symm heq), keccakGetLane_stateOfMem mem base i hi]
    exact congrArg BitVec.toNat (readU64_eq_of_agreesOutside (lo := 8 * lane) (hi := 8 * lane + 8) (off := 8 * i)
      (writeU64_agreesOutside mem base (8 * lane) (8 * lane) (8 * lane + 8)
        (readU64 mem (base + BitVec.ofNat 64 (8 * lane)) ^^^ v) (Nat.le_refl _) (Nat.le_refl _))
      (by omega) (by omega) (by omega))

private theorem keccakStateOfMem_xorByte (mem : Mem) (base : BitVec 64) (pos : Nat)
    (hpos : pos < 200) (b : BitVec 8) :
    keccakStateOfMem
      (writeU8Bv mem (base + BitVec.ofNat 64 pos) (readU8Bv mem (base + BitVec.ofNat 64 pos) ^^^ b)) base =
      keccakXorByte (keccakStateOfMem mem base) pos b.toNat := by
  let mem' := writeU8Bv mem (base + BitVec.ofNat 64 pos) (readU8Bv mem (base + BitVec.ofNat 64 pos) ^^^ b)
  apply keccakState_ext
  intro i hi
  rw [keccakGetLane_stateOfMem mem' base i hi]
  unfold keccakXorByte
  by_cases heq : i = pos / 8
  · subst heq
    rw [keccakGetLane_xorLane_same _ (pos / 8) _ hi, keccakGetLane_stateOfMem mem base (pos / 8) hi]
    have hposEq : base + BitVec.ofNat 64 pos = (base + BitVec.ofNat 64 (8 * (pos / 8))) + BitVec.ofNat 64 (pos % 8) := by
      rw [bv64_add_ofNat_assoc]; congr 2; omega
    have hxor := readU64_writeU8Bv_xor mem (base + BitVec.ofNat 64 (8 * (pos / 8))) (pos % 8) (by omega) b
    rw [← hposEq] at hxor
    change (readU64 mem' (base + BitVec.ofNat 64 (8 * (pos / 8)))).toNat = _
    rw [hxor, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have hb : b.toNat % 256 = b.toNat := Nat.mod_eq_of_lt b.isLt
    have hb64 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by have := b.isLt; omega)
    rw [hb, hb64, Nat.mod_eq_of_lt]
    have hlt : b.toNat < 256 := b.isLt
    have hsh : (pos % 8) * 8 ≤ 56 := by omega
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ ((pos % 8) * 8) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide : 0 < 2) hsh
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))) (by omega)
  · rw [keccakGetLane_xorLane_ne _ (pos / 8) i _ (Ne.symm heq), keccakGetLane_stateOfMem mem base i hi]
    exact congrArg BitVec.toNat (readU64_eq_of_agreesOutside
      (writeU8Bv_agreesOutside mem base pos pos (pos + 1) _ (Nat.le_refl _) (by omega))
      (by omega) (by omega) (by omega))

private theorem evalSW_pair_sha3 (lt : List LinkEntry) (s1 s2 : StoreWorldStmt)
    (env : SlotEnv) (w : World) {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

/-- Loop invariant for the 17-iteration rate-absorb XOR loop (`for %i in 0..17`). -/
private def LoopEnvInv (e : SlotEnv) (statePtr blkPtr padPos dom : BitVec 64) (idx : Nat) : Prop :=
  e 0 = statePtr ∧ e 1 = blkPtr ∧ e 3 = padPos ∧ e 6 = 8#64 ∧ e 7 = 17#64 ∧
  e 8 = 135#64 ∧ e 9 = 136#64 ∧ e 12 = 0x80#64 ∧ e 19 = dom ∧ e 20 = BitVec.ofNat 64 idx

private theorem sha3AbsorbLoop_iter_spec (statePtr blkPtr padPos dom : BitVec 64) (mem0 : Mem)
    (hdisj : DisjointSpan statePtr 200 blkPtr 136) :
    ∀ (k idx : Nat) (e : SlotEnv) (w : World),
      idx + k ≤ 17 →
      LoopEnvInv e statePtr blkPtr padPos dom idx →
      MemAgreesOutside w.mem mem0 statePtr 0 136 →
      let res := evalSWForIter
        (fun i e1 w1 =>
          let r := evalStoreWorldStmt [] sha3AbsorbPadLoopBody e1 w1
          (updateSlot r.1 20 (i + 1#64), r.2))
        idx k e w
      LoopEnvInv res.1 statePtr blkPtr padPos dom (idx + k) ∧
      MemAgreesOutside res.2.mem mem0 statePtr 0 136 ∧
      keccakStateOfMem res.2.mem statePtr =
        fips202XorRateLanesAux mem0 blkPtr idx k (keccakStateOfMem w.mem statePtr)
  | 0, _, e, w, _, hinv, hag => ⟨hinv, hag, rfl⟩
  | k + 1, idx, e, w, hfit, hinv, hag => by
    rcases hinv with ⟨h0, h1, h3, h6, h7, h8, h9, h12, h19, h20⟩
    dsimp only [evalSWForIter]
    have hmul : BitVec.ofNat 64 idx * 8#64 = BitVec.ofNat 64 (8 * idx) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      have h1' : idx < 2 ^ 64 := by omega
      have h2' : 8 * idx < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
          Nat.mul_comm, Nat.mod_eq_of_lt h2']
    have hinc : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
    have hdisj136 : DisjointSpan statePtr 136 blkPtr 136 :=
      fun i j hi hj => hdisj i j (by omega) hj
    have hblkRead : readU64 w.mem (blkPtr + BitVec.ofNat 64 (8 * idx)) =
        readU64 mem0 (blkPtr + BitVec.ofNat 64 (8 * idx)) :=
      readU64_eq_of_disjoint hdisj136 hag (by omega)
    let off := BitVec.ofNat 64 (8 * idx)
    let sLane := readU64 w.mem (statePtr + off)
    let bLane := readU64 mem0 (blkPtr + off)
    let xLane := sLane ^^^ bLane
    let eBody := updateSlot (updateSlot (updateSlot (updateSlot e 21 off) 22 sLane) 23 bLane) 24 xLane
    let e' := updateSlot eBody 20 (BitVec.ofNat 64 (idx + 1))
    let mem' := writeU64 w.mem (statePtr + off) xLane
    have hstep : evalStoreWorldStmt [] sha3AbsorbPadLoopBody e w = (eBody, { w with mem := mem' }) := by
      unfold sha3AbsorbPadLoopBody
      simp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth, updateSlot,
                 Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                 h0, h1, h6, h20, hmul, hblkRead]
      rfl
    rw [hstep, hinc]
    have hinv' : LoopEnvInv e' statePtr blkPtr padPos dom (idx + 1) :=
      ⟨h0, h1, h3, h6, h7, h8, h9, h12, h19, rfl⟩
    have hagStep : MemAgreesOutside mem' w.mem statePtr 0 136 :=
      writeU64_agreesOutside w.mem statePtr (8 * idx) 0 136 xLane (by omega) (by omega)
    have hag' : MemAgreesOutside mem' mem0 statePtr 0 136 :=
      memAgreesOutside_trans hagStep hag
    have hstStep : keccakStateOfMem mem' statePtr =
        keccakXorLane (keccakStateOfMem w.mem statePtr) idx bLane.toNat :=
      keccakStateOfMem_xorLane w.mem statePtr idx (by omega) bLane
    have ih := sha3AbsorbLoop_iter_spec statePtr blkPtr padPos dom mem0 hdisj k (idx + 1) e'
      { w with mem := mem' } (by omega) hinv' hag'
    dsimp only [fips202XorRateLanesAux]
    rw [show idx + 1 + k = idx + (k + 1) by omega] at ih
    rw [← hstStep]
    exact ih

private theorem extractLsb8_xor_u8 (x : BitVec 8) (d : Nat) :
    BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 x ^^^ BitVec.ofNat 64 d) = x ^^^ BitVec.ofNat 8 d := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold BitVec.zeroExtend
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ofNat, Nat.zero_add, hk,
             show k < 64 by omega, decide_true, Bool.true_and]

private theorem sha3AbsorbPadProg_eval_valid (statePtr blkPtr mode padPos : BitVec 64) (mem : Mem)
    (hdisj : DisjointSpan statePtr 200 blkPtr 136)
    (hmode : mode = 0#64 ∨ mode = 1#64) (hpos : padPos.toNat ≤ 136) :
    let res := evalStoreWorldProg sha3AbsorbPadProg [] statePtr blkPtr mode padPos mem
    let dom := if mode = 0#64 then 0x06 else 0x1F
    res.1 = 136#64 ∧
    MemAgreesOutside res.2 mem statePtr 0 136 ∧
    keccakStateOfMem res.2 statePtr =
      fips202RateAbsorbPadModel (keccakStateOfMem mem statePtr) mem blkPtr dom padPos.toNat := by
  dsimp only
  let domNat : Nat := if mode = 0#64 then 0x06 else 0x1F
  let domBv : BitVec 64 := BitVec.ofNat 64 domNat
  let e0 := initSlotEnv statePtr blkPtr mode padPos
  let w0 : World := { mem := mem }
  let isSha3  := if mode == 0#64 then 1#64 else 0#64
  let isShake := if mode == 1#64 then 1#64 else 0#64
  let modeOk  := isSha3 ||| isShake
  let posOk   := if BitVec.ule padPos 136#64 then 1#64 else 0#64
  let okVal   := modeOk &&& posOk
  let eC := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot (updateSlot e0 4 0#64) 5 1#64) 6 8#64) 7 17#64)
              8 135#64) 9 136#64) 10 0x06#64) 11 0x1f#64) 12 0x80#64
  let eD0 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) 17 okVal)
               18 (0xffffffffffffffea#64)) 19 0x06#64
  let eD := if isShake != 0#64 then updateSlot eD0 19 0x1f#64 else eD0
  have hC : evalStoreWorldStmt [] sha3AbsorbPadConsts e0 w0 = (eC, w0) := rfl
  have hD : evalStoreWorldStmt [] sha3AbsorbPadDispatch eC w0 = (eD, w0) := by
    have hD1 : evalStoreWorldStmt []
        (.pair (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5))
               (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9))) eC w0 =
        (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk, w0) := rfl
    have hD2 : evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
               (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop)))
        (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) w0 =
        (eD, w0) := by
      have hpre : evalStoreWorldStmt []
          (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
          (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) w0 =
          (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) 17 okVal) 18 (0xffffffffffffffea#64), w0) := rfl
      apply evalSW_pair_sha3 [] _ _ _ w0 hpre
      apply evalSW_pair_sha3 [] _ _ _ w0 rfl
      change (if isShake != 0#64 then (updateSlot eD0 19 0x1f#64, w0) else (eD0, w0)) = (eD, w0)
      cases hc : (isShake != 0#64) <;> simp [eD, hc]
    exact evalSW_pair_sha3 [] _ _ eC w0 hD1 hD2
  have hposOk1 : posOk = 1#64 := by
    have hule : BitVec.ule padPos 136#64 = true := by
      unfold BitVec.ule; exact decide_eq_true hpos
    simp [posOk, hule]
  have heD17 : (eD 17 != 0#64) = true := by
    rcases hmode with rfl | rfl <;>
      simp only [eD, eD0, isShake, isSha3, modeOk, okVal, hposOk1, beq_self_eq_true, ↓reduceIte] <;>
      rfl
  have heD7 : (eD 7).toNat = 17 := by
    rcases hmode with rfl | rfl <;> rfl
  have heDInv : LoopEnvInv (updateSlot eD 20 0#64) statePtr blkPtr padPos domBv 0 := by
    rcases hmode with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  -- Evaluate the 17-lane rate-absorb loop
  have hloop := sha3AbsorbLoop_iter_spec statePtr blkPtr padPos domBv mem hdisj 17 0
    (updateSlot eD 20 0#64) w0 (by decide) heDInv (memAgreesOutside_refl mem statePtr 0 136)
  generalize hlRes : evalSWForIter
    (fun i e1 w1 =>
      let r := evalStoreWorldStmt [] sha3AbsorbPadLoopBody e1 w1
      (updateSlot r.1 20 (i + 1#64), r.2))
    0 17 (updateSlot eD 20 0#64) w0 = lRes at hloop
  rcases hloop with ⟨hinvL, hagL, hstL⟩
  rcases hinvL with ⟨hl0, hl1, hl3, _, hl7, hl8, hl9, hl12, hl19, _⟩
  have hforEq : evalStoreWorldStmt [] (.forLoop 7 20 sha3AbsorbPadLoopBody) eD w0 = lRes := by
    simp only [evalStoreWorldStmt, heD7]
    exact hlRes
  -- Evaluate optional domain-pad (`if padPos < 136`)
  have hposOfNat : padPos = BitVec.ofNat 64 padPos.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hdomLt : domNat < 256 := by unfold domNat; split <;> decide
  unfold evalStoreWorldProg
  change (let r := evalStoreWorldStmt [] sha3AbsorbPadProg.body e0 w0; (r.1 18, r.2.mem)).1 = 136#64 ∧ _
  have hbodySplit : evalStoreWorldStmt [] sha3AbsorbPadProg.body e0 w0 =
      evalStoreWorldStmt [] sha3AbsorbPadValidBody eD w0 := by
    unfold sha3AbsorbPadProg
    dsimp only
    exact evalSW_pair_sha3 [] _ _ e0 w0 (evalSW_pair_sha3 [] _ _ e0 w0 hC hD) (by
      simp only [evalStoreWorldStmt, heD17, ↓reduceIte])
  rw [hbodySplit]
  unfold sha3AbsorbPadValidBody
  have hult : evalStoreWorldStmt [] (.binOp .ult 25 3 9) lRes.1 lRes.2 =
      (updateSlot lRes.1 25 (if BitVec.ult padPos 136#64 then 1#64 else 0#64), lRes.2) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, hl3, hl9]
  let eU := updateSlot lRes.1 25 (if BitVec.ult padPos 136#64 then 1#64 else 0#64)
  by_cases hlt136 : padPos.toNat < 136
  · -- Branch 1: `padPos < 136` -> XOR `dom` at `padPos` and `0x80` at `135`
    have hultTrue : BitVec.ult padPos 136#64 = true := by
      unfold BitVec.ult; exact decide_eq_true hlt136
    have hcond : (eU 25 != 0#64) = true := by simp [eU, updateSlot, hultTrue]
    let m1 := writeU8Bv lRes.2.mem (statePtr + BitVec.ofNat 64 padPos.toNat)
      (readU8Bv lRes.2.mem (statePtr + BitVec.ofNat 64 padPos.toNat) ^^^ BitVec.ofNat 8 domNat)
    let m2 := writeU8Bv m1 (statePtr + BitVec.ofNat 64 135)
      (readU8Bv m1 (statePtr + BitVec.ofNat 64 135) ^^^ 0x80#8)
    have hpadExec : (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).2.mem = m2 := by
      unfold sha3AbsorbPadDomainPad
      simp only [evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth, eU, updateSlot,
                 Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                 hl0, hl3, hl8, hl12, hl19, domBv]
      have hb1 : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU8Bv lRes.2.mem (statePtr + padPos)) ^^^ BitVec.ofNat 64 domNat) =
          readU8Bv lRes.2.mem (statePtr + padPos) ^^^ BitVec.ofNat 8 domNat :=
        extractLsb8_xor_u8 _ domNat
      rw [hb1]
      have hm1Eq : writeU8Bv lRes.2.mem (statePtr + padPos)
          (readU8Bv lRes.2.mem (statePtr + padPos) ^^^ BitVec.ofNat 8 domNat) = m1 := by
        simp only [m1, ← hposOfNat]
      rw [hm1Eq]
      have hb2 : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (readU8Bv m1 (statePtr + 135#64)) ^^^ 0x80#64) =
          readU8Bv m1 (statePtr + 135#64) ^^^ 0x80#8 :=
        extractLsb8_xor_u8 _ 0x80
      rw [hb2]
    have hpadSlot9 : (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).1 9 = 136#64 := by
      unfold sha3AbsorbPadDomainPad
      simp only [evalStoreWorldStmt, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, eU, hl9]
    have hifPad : evalStoreWorldStmt [] (.ifNz 25 sha3AbsorbPadDomainPad .nop) eU lRes.2 =
        evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2 := by
      simp only [evalStoreWorldStmt, hcond, ↓reduceIte]
    have hcopy1 : evalStoreWorldStmt [] (.copy 18 9)
        (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).1
        (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).2 =
        (updateSlot (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).1 18 136#64,
         (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).2) := by
      simp only [evalStoreWorldStmt, hpadSlot9]
    have hfull : evalStoreWorldStmt []
        (.pair (.forLoop 7 20 sha3AbsorbPadLoopBody)
               (.pair (.binOp .ult 25 3 9) (.pair (.ifNz 25 sha3AbsorbPadDomainPad .nop) (.copy 18 9)))) eD w0 =
        (updateSlot (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).1 18 136#64,
         (evalStoreWorldStmt [] sha3AbsorbPadDomainPad eU lRes.2).2) :=
      evalSW_pair_sha3 [] _ _ eD w0 hforEq
        (evalSW_pair_sha3 [] _ _ lRes.1 lRes.2 hult
          (evalSW_pair_sha3 [] _ _ eU lRes.2 hifPad hcopy1))
    rw [hfull]
    dsimp only
    rw [hpadExec]
    refine ⟨by simp [updateSlot], ?_, ?_⟩
    · exact memAgreesOutside_trans
        (writeU8Bv_agreesOutside m1 statePtr 135 0 136 _ (by decide) (by decide))
        (memAgreesOutside_trans
          (writeU8Bv_agreesOutside lRes.2.mem statePtr padPos.toNat 0 136 _ (by omega) hlt136)
          hagL)
    · unfold fips202RateAbsorbPadModel
      simp only [hlt136, ↓reduceIte]
      rw [keccakStateOfMem_xorByte m1 statePtr 135 (by decide) 0x80#8]
      rw [keccakStateOfMem_xorByte lRes.2.mem statePtr padPos.toNat (by omega) (BitVec.ofNat 8 domNat)]
      rw [hstL]
      have hdToNat : (BitVec.ofNat 8 domNat).toNat = domNat := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdomLt]
      rw [hdToNat]; rfl
  · -- Branch 2: `padPos = 136` -> full rate block, no pad10*1
    have hultFalse : BitVec.ult padPos 136#64 = false := by
      unfold BitVec.ult; exact decide_eq_false hlt136
    have hcond : (eU 25 != 0#64) = false := by simp [eU, updateSlot, hultFalse]
    have hifNoPad : evalStoreWorldStmt [] (.ifNz 25 sha3AbsorbPadDomainPad .nop) eU lRes.2 = (eU, lRes.2) := by
      simp only [evalStoreWorldStmt, hcond, Bool.false_eq_true, ↓reduceIte]
    have hcopy2 : evalStoreWorldStmt [] (.copy 18 9) eU lRes.2 = (updateSlot eU 18 136#64, lRes.2) := by
      simp only [evalStoreWorldStmt, eU, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl9]
    have hfull : evalStoreWorldStmt []
        (.pair (.forLoop 7 20 sha3AbsorbPadLoopBody)
               (.pair (.binOp .ult 25 3 9) (.pair (.ifNz 25 sha3AbsorbPadDomainPad .nop) (.copy 18 9)))) eD w0 =
        (updateSlot eU 18 136#64, lRes.2) :=
      evalSW_pair_sha3 [] _ _ eD w0 hforEq
        (evalSW_pair_sha3 [] _ _ lRes.1 lRes.2 hult
          (evalSW_pair_sha3 [] _ _ eU lRes.2 hifNoPad hcopy2))
    rw [hfull]
    dsimp only
    refine ⟨by simp [updateSlot], hagL, ?_⟩
    unfold fips202RateAbsorbPadModel
    simp only [hlt136, ↓reduceIte]
    exact hstL

private theorem sha3AbsorbPadProg_eval_invalid (statePtr blkPtr mode padPos : BitVec 64) (mem : Mem)
    (hbad : (mode ≠ 0#64 ∧ mode ≠ 1#64) ∨ 136 < padPos.toNat) :
    evalStoreWorldProg sha3AbsorbPadProg [] statePtr blkPtr mode padPos mem = ((-22#64), mem) := by
  let e0 := initSlotEnv statePtr blkPtr mode padPos
  let w0 : World := { mem := mem }
  let isSha3  := if mode == 0#64 then 1#64 else 0#64
  let isShake := if mode == 1#64 then 1#64 else 0#64
  let modeOk  := isSha3 ||| isShake
  let posOk   := if BitVec.ule padPos 136#64 then 1#64 else 0#64
  let okVal   := modeOk &&& posOk
  let eC := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
              (updateSlot (updateSlot (updateSlot e0 4 0#64) 5 1#64) 6 8#64) 7 17#64)
              8 135#64) 9 136#64) 10 0x06#64) 11 0x1f#64) 12 0x80#64
  let eD0 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) 17 okVal)
               18 (0xffffffffffffffea#64)) 19 0x06#64
  let eD := if isShake != 0#64 then updateSlot eD0 19 0x1f#64 else eD0
  have hC : evalStoreWorldStmt [] sha3AbsorbPadConsts e0 w0 = (eC, w0) := rfl
  have hD : evalStoreWorldStmt [] sha3AbsorbPadDispatch eC w0 = (eD, w0) := by
    have hD1 : evalStoreWorldStmt []
        (.pair (.pair (.binOp .eq 13 2 4) (.binOp .eq 14 2 5))
               (.pair (.binOp .bor 15 13 14) (.binOp .ule 16 3 9))) eC w0 =
        (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk, w0) := rfl
    have hD2 : evalStoreWorldStmt []
        (.pair (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
               (.pair (.setConst 19 0x06#64) (.ifNz 14 (.copy 19 11) .nop)))
        (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) w0 =
        (eD, w0) := by
      have hpre : evalStoreWorldStmt []
          (.pair (.binOp .band 17 15 16) (.setConst 18 (0xffffffffffffffea#64)))
          (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) w0 =
          (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eC 13 isSha3) 14 isShake) 15 modeOk) 16 posOk) 17 okVal) 18 (0xffffffffffffffea#64), w0) := rfl
      apply evalSW_pair_sha3 [] _ _ _ w0 hpre
      apply evalSW_pair_sha3 [] _ _ _ w0 rfl
      change (if isShake != 0#64 then (updateSlot eD0 19 0x1f#64, w0) else (eD0, w0)) = (eD, w0)
      cases hc : (isShake != 0#64) <;> simp [eD, hc]
    exact evalSW_pair_sha3 [] _ _ eC w0 hD1 hD2
  have hok0 : okVal = 0#64 := by
    rcases hbad with ⟨h0, h1⟩ | hgt
    · have hb0 : (mode == 0#64) = false := beq_false_of_ne h0
      have hb1 : (mode == 1#64) = false := beq_false_of_ne h1
      simp [okVal, modeOk, isSha3, isShake, hb0, hb1]
    · have hule : BitVec.ule padPos 136#64 = false := by
        unfold BitVec.ule
        exact decide_eq_false (show ¬(padPos.toNat ≤ (136#64 : BitVec 64).toNat) by
          change ¬(padPos.toNat ≤ 136); omega)
      simp [okVal, posOk, hule]
  have heD17 : (eD 17 != 0#64) = false := by
    have h17 : eD 17 = 0#64 := by
      cases hc : (isShake != 0#64) <;> simp [eD, eD0, hc, updateSlot, hok0]
    rw [h17]; rfl
  have heD18 : eD 18 = (-22#64) := by
    cases hc : (isShake != 0#64) <;> simp [eD, eD0, hc, updateSlot]
  unfold evalStoreWorldProg
  change (let r := evalStoreWorldStmt [] sha3AbsorbPadProg.body e0 w0; (r.1 18, r.2.mem)) = ((-22#64), mem)
  have hbody : evalStoreWorldStmt [] sha3AbsorbPadProg.body e0 w0 = (eD, w0) := by
    unfold sha3AbsorbPadProg; dsimp only
    exact evalSW_pair_sha3 [] _ _ e0 w0 (evalSW_pair_sha3 [] _ _ e0 w0 hC hD) (by
      simp only [evalStoreWorldStmt, heD17, Bool.false_eq_true, ↓reduceIte])
  rw [hbody]
  dsimp only
  rw [heD18]

private theorem fips202XorRateLanesAux_preserves_cap (blkMem : Mem) (blkBase : BitVec 64)
    (laneIdx : Nat) (hcap : 17 ≤ laneIdx) :
    ∀ (idx k : Nat) (st : KeccakState), idx + k ≤ 17 →
      keccakGetLane (fips202XorRateLanesAux blkMem blkBase idx k st) laneIdx = keccakGetLane st laneIdx
  | _, 0, _, _ => rfl
  | idx, k + 1, st, hfit => by
    simp only [fips202XorRateLanesAux]
    rw [fips202XorRateLanesAux_preserves_cap blkMem blkBase laneIdx hcap (idx + 1) k _ (by omega)]
    exact keccakGetLane_xorLane_ne st idx laneIdx _ (by omega)

/-- **Theorem (`fips202RateAbsorbPadModel_preserves_capacity`)**:
The lane-level FIPS 202 sponge rate-absorb XOR + domain-pad model preserves ALL capacity lanes
`laneIdx ≥ 17` identically. -/
theorem fips202RateAbsorbPadModel_preserves_capacity (st : KeccakState) (blkMem : Mem)
    (blkBase : BitVec 64) (dom padPos laneIdx : Nat) (hcap : 17 ≤ laneIdx) :
    keccakGetLane (fips202RateAbsorbPadModel st blkMem blkBase dom padPos) laneIdx =
      keccakGetLane st laneIdx := by
  unfold fips202RateAbsorbPadModel
  split
  · rename_i hlt
    rw [keccakGetLane_xorByte_preserves_cap _ 136 135 0x80 laneIdx (by decide) (by decide) (by omega)]
    rw [keccakGetLane_xorByte_preserves_cap _ 136 padPos dom laneIdx (by decide) hlt (by omega)]
    exact fips202XorRateLanesAux_preserves_cap blkMem blkBase laneIdx hcap 0 17 st (by decide)
  · exact fips202XorRateLanesAux_preserves_cap blkMem blkBase laneIdx hcap 0 17 st (by decide)

/-- **Theorem (`sha3_absorb_pad_x86_refines_fips202`)**:
End-to-end hardware refinement connecting the verbatim 907-byte x86-64 machine code
(`sha3AbsorbPadChunks.flatten`) over arbitrary `(stackMem0 : Mem)` and universal `havoc`
directly to the FIPS 202 sponge rate-absorb XOR + domain-separation pad (`0x06`/`0x1F` + `0x80`):
  1. Valid mode (`0` = SHA3-256 `0x06`, `1` = SHAKE256 `0x1F`) and `padPos ≤ 136`:
     - Returns `post.rax = 136#64`,
     - Produces the EXACT 25-lane `KeccakState` of `fips202RateAbsorbPadModel`,
     - Mutates ZERO capacity lanes (`∀ laneIdx ≥ 17, keccakGetLane ... = keccakGetLane ...`),
     - Mutates ZERO capacity bytes (`∀ k ∈ [136, 200), post.mem (state + k) = init.mem0 (state + k)`).
  2. Invalid mode (`mode ∉ {0, 1}`) or out-of-range `padPos > 136`:
     - Fails closed with `post.rax = (-22#64)` and ZERO memory mutation (`∀ a, post.mem a = init.mem0 a`). -/
theorem sha3_absorb_pad_x86_refines_fips202
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hdisjBuf : DisjointSpan init.rdi 200 init.rsi 136)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 248 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat sha3AbsorbPadEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked sha3AbsorbPadChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound sha3AbsorbPadProg [] init ∧
      post.halted = true ∧
      (((init.rdx = 0#64 ∨ init.rdx = 1#64) ∧ init.rcx.toNat ≤ 136) →
        post.rax = 136#64 ∧
        keccakStateOfMem post.mem init.rdi =
          fips202RateAbsorbPadModel (keccakStateOfMem init.mem0 init.rdi) init.mem0 init.rsi
            (if init.rdx = 0#64 then 0x06 else 0x1F) init.rcx.toNat ∧
        (∀ laneIdx : Nat, 17 ≤ laneIdx →
          keccakGetLane (keccakStateOfMem post.mem init.rdi) laneIdx =
          keccakGetLane (keccakStateOfMem init.mem0 init.rdi) laneIdx) ∧
        (∀ k : Nat, 136 ≤ k → k < 200 →
          post.mem (init.rdi + BitVec.ofNat 64 k) = init.mem0 (init.rdi + BitVec.ofNat 64 k))) ∧
      (((init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64) ∨ 136 < init.rcx.toNat) →
        post.rax = (-22#64) ∧
        (∀ a, post.mem a = init.mem0 a)) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ 248 := by
  intro havoc
  rcases sha3_absorb_pad_sw_pcc_sound init writable stackLimit stackMem0
      halign hstack hdisj hpre havoc with
    ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe, _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg sha3AbsorbPadProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe, hstk⟩
  · rintro ⟨hmode, hpos⟩
    rcases sha3AbsorbPadProg_eval_valid init.rdi init.rsi init.rdx init.rcx init.mem0
        hdisjBuf hmode hpos with ⟨hret, hag, hstate⟩
    refine ⟨by rw [hrax, hret], by rw [hmemEq]; exact hstate, ?_, ?_⟩
    · intro laneIdx hcap
      rw [hmemEq, hstate]
      exact fips202RateAbsorbPadModel_preserves_capacity _ _ _ _ _ laneIdx hcap
    · intro k hk1 hk2
      rw [hmemEq]
      exact hag (init.rdi + BitVec.ofNat 64 k) (fun off _ ho => bv64_add_ofNat_ne (by omega) (by omega) (by omega))
  · intro hbad
    have hinv := sha3AbsorbPadProg_eval_invalid init.rdi init.rsi init.rdx init.rcx init.mem0 hbad
    rw [hinv] at hrax hmemEq
    exact ⟨hrax, fun a => congrFun hmemEq a⟩

private theorem sha3Vec_bufDisjoint : DisjointSpan sha3VecStateAddr 200 sha3VecBlkAddr 136 := by
  intro i j hi hj h
  have h1 := congrArg BitVec.toNat h
  simp only [sha3VecStateAddr, sha3VecBlkAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- **Concrete x86-64 Boundary Control (`sha3_absorb_pad_x86_boundary_135_domain_sep`)**:
On the verbatim 907-byte x86-64 binary at the single-byte `pad10*1` boundary (`pad_pos = 135`)
with zero initial state and zero block, SHA3-256 (`mode = 0`) writes `0x86` at byte `135`
while SHAKE256 (`mode = 1`) writes `0x9F` at byte `135`, with ZERO mutation of capacity bytes `[136..200)`. -/
theorem sha3_absorb_pad_x86_boundary_135_domain_sep (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked sha3AbsorbPadChunks.flatten [] havoc steps
        (initCallLinkState (mkSha3VecInit sha3ZeroMem 0#64 135#64) sha3VecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = 136#64 ∧
      keccakReadByte (keccakStateOfMem post.mem sha3VecStateAddr) 135 = 0x86 ∧
      (∀ k : Nat, 136 ≤ k → k < 200 → post.mem (sha3VecStateAddr + BitVec.ofNat 64 k) = 0)) ∧
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked sha3AbsorbPadChunks.flatten [] havoc steps
        (initCallLinkState (mkSha3VecInit sha3ZeroMem 1#64 135#64) sha3VecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = 136#64 ∧
      keccakReadByte (keccakStateOfMem post.mem sha3VecStateAddr) 135 = 0x9F ∧
      (∀ k : Nat, 136 ≤ k → k < 200 → post.mem (sha3VecStateAddr + BitVec.ofNat 64 k) = 0)) := by
  constructor
  · rcases sha3_absorb_pad_x86_refines_fips202 (mkSha3VecInit sha3ZeroMem 0#64 135#64) sha3VecRanges 512
        stackMem0 sha3Vec_bufDisjoint (by decide) (by decide)
        (sha3Vec_stackDisjoint sha3ZeroMem 0#64 135#64)
        (sha3Vec_entryPreSat sha3ZeroMem 0#64 135#64) havoc with
      ⟨steps, post, hexec, _, hhalt, hval, _, _, _⟩
    rcases hval ⟨Or.inl rfl, by decide⟩ with ⟨hrax, hst, _, hcap⟩
    dsimp only [mkSha3VecInit] at hst
    exact ⟨steps, post, hexec, hhalt, hrax, by rw [hst]; rfl, hcap⟩
  · rcases sha3_absorb_pad_x86_refines_fips202 (mkSha3VecInit sha3ZeroMem 1#64 135#64) sha3VecRanges 512
        stackMem0 sha3Vec_bufDisjoint (by decide) (by decide)
        (sha3Vec_stackDisjoint sha3ZeroMem 1#64 135#64)
        (sha3Vec_entryPreSat sha3ZeroMem 1#64 135#64) havoc with
      ⟨steps, post, hexec, _, hhalt, hval, _, _, _⟩
    rcases hval ⟨Or.inr rfl, by decide⟩ with ⟨hrax, hst, _, hcap⟩
    dsimp only [mkSha3VecInit] at hst
    exact ⟨steps, post, hexec, hhalt, hrax, by rw [hst]; rfl, hcap⟩

/-- **Concrete x86-64 Negative Control (`sha3_absorb_pad_x86_invalid_mode_fail_closed`)**:
Passing invalid mode `2` to the verbatim 907-byte x86-64 binary fails closed with
`post.rax = (-22#64)` and ZERO memory mutation under arbitrary `(stackMem0 : Mem)` and `havoc`. -/
theorem sha3_absorb_pad_x86_invalid_mode_fail_closed (mem : Mem) (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked sha3AbsorbPadChunks.flatten [] havoc steps
        (initCallLinkState (mkSha3VecInit mem 2#64 0#64) sha3VecRanges 512 stackMem0) post ∧
      post.halted = true ∧
      post.rax = (-22#64) ∧
      (∀ a, post.mem a = mem a) := by
  rcases sha3_absorb_pad_x86_refines_fips202 (mkSha3VecInit mem 2#64 0#64) sha3VecRanges 512
      stackMem0 sha3Vec_bufDisjoint (by dsimp [mkSha3VecInit]; decide) (by decide)
      (sha3Vec_stackDisjoint mem 2#64 0#64)
      (sha3Vec_entryPreSat mem 2#64 0#64) havoc with
    ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
  rcases hrej (Or.inl ⟨by dsimp [mkSha3VecInit]; decide, by dsimp [mkSha3VecInit]; decide⟩) with ⟨hrax, hmem⟩
  exact ⟨steps, post, hexec, hhalt, hrax, hmem⟩

/-- Constructive `NobleNonVacuous` witness proving ALL preconditions of the full FIPS 202
sponge + x86-64 hardware refinement theorem (`sha3_absorb_pad_x86_refines_fips202`) are
jointly satisfiable. -/
theorem sha3_shake_e2e_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      DisjointSpan p.1.rdi 200 p.1.rsi 136 ∧
      (p.1.rdx = 0#64 ∨ p.1.rdx = 1#64) ∧
      p.1.rcx.toNat ≤ 136 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      248 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat sha3AbsorbPadEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkSha3VecInit sha3ZeroMem 0#64 135#64, sha3VecRanges, 512)
    ⟨sha3Vec_bufDisjoint, Or.inl rfl, by decide, by decide, by decide,
     sha3Vec_stackDisjoint sha3ZeroMem 0#64 135#64,
     sha3Vec_entryPreSat sha3ZeroMem 0#64 135#64⟩

end NobleSha3ShakeE2E
