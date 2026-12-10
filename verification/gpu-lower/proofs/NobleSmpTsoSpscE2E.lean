/-
  NobleSmpTsoSpscE2E.lean
  =======================
  Wave 13: Verified Share-Nothing Multicore SPSC Linear-Ownership Handoff over x86-64 TSO
  with Verbatim 1,002-Byte x86-64 Machine-Byte Proof (`smp_tso_spsc_handoff_exec`).

  Demonstrates that Noble scales cleanly across multiple CPU cores WITHOUT general
  shared-memory multithreading — via share-nothing per-core disjoint arenas + proved
  x86-64 TSO SPSC linear-ownership ring handoff (zero `mfence` required on x86-64 TSO!).

  Option B Isolation Guarantee:
    Imports ONLY `X86_64StoreWorldSem` and `NobleOptionBTactics` (100% inside
    `OptionBPinnedBaseClosure::compiled_in_store_world`), so Option B root-closure export
    pulls strictly pinned base declarations while full-module triple-kernel verification
    certifies:
      - Theorem 1 (`smp_tso_ownership_disjoint_zero_data_race`):
          Exclusive 3-way slot ownership partition (`producerOwned | inFlight | consumerOwned`),
          zero simultaneous ownership, zero Producer writes to `inFlight`/`consumerOwned` slots
          or `consArena`, zero Consumer writes to `producerOwned` slots or `prodArena`.
      - Theorem 2 (`smp_tso_fifo_release_acquire_visibility`):
          x86-64 TSO FIFO Release/Acquire visibility with ZERO `mfence` — if Producer writes
          payload to `slotAddr (tail % cap)` and then publishes `tail + 1` into its FIFO store
          buffer (plain aligned `mov`), then in ANY reachable TSO state where Consumer observes
          `tsoRead consumer tailAddr ≥ k + 1`, the payload write MUST already have drained to
          coherent `sharedMem` (FIFO order), so Consumer reads the exact written payload.
      - Theorem 3 (`smp_tso_fifo_conservation_and_bounded_capacity`):
          `0 ≤ prodTail - consHead ≤ cap` holds invariantly; full ring (`prodTail - visHead = cap`)
          rejects push fail-closed; empty ring (`consHead = visTail`) rejects pop fail-closed;
          dequeued sequence equals exact prefix `enqueued.take deqCount` in strict FIFO order.
      - Theorem 4 (`smp_tso_sequential_storeworld_lift`):
          Compositionality with `X86_64StoreWorldSem` — once a slot transitions to `consumerOwned`,
          any concurrent sequence of Producer pushes/drains/local writes leaves the Consumer's
          owned slot + `consArena` byte-for-byte untouched, and any verified `X86_64StoreWorldSem`
          kernel executing on `consArena` + the `consumerOwned` slot preserves `SpscTsoInv` with
          exact sequential `(post.rax, post.mem)` semantics (and symmetrically for Producer on
          `prodArena`).
      - Theorem 5 (`smp_tso_spsc_sw_pcc_sound` + `smp_tso_spsc_sw_pcc_sound_nonvacuous` +
          store-order & fail-closed refinement theorems):
          Verbatim 1,002-byte x86-64 machine-byte proof for `smp_tso_spsc_handoff_exec`
          (`op=0` try_push, `op=1` try_pop, `-11` full/empty fail-closed, `-22` invalid op,
          31 slots, 256 B frame, 264 B static stack, 0 callees) over arbitrary `(stackMem0 : Mem)`
          and universal `havoc`, proving exact store order (payload write strictly precedes tail
          index publish; payload load strictly precedes head index publish).

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import NobleOptionBTactics

namespace NobleSmpTsoSpscE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, and 1,002-Byte x86-64 Binary
               for `smp_tso_spsc_handoff_exec` (Option B Isolated)
    ============================================================================ -/

private def smpSpscConsts : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 1#64))
      (.pair (.setConst 6 3#64) (.setConst 7 64#64)))
    (.pair
      (.pair (.setConst 8 128#64) (.setConst 9 256#64))
      (.pair (.setConst 10 255#64) (.setConst 11 0xfffffffffffffff5#64)))

private def smpSpscDispatch : StoreWorldStmt :=
  .pair
    (.pair (.binOp .eq 12 2 4) (.binOp .eq 13 2 5))
    (.setConst 14 0xffffffffffffffea#64)

private def smpSpscPushWrite : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .band 19 16 10) (.binOp .shl 20 19 6))
      (.pair (.binOp .add 21 20 8) (.store .ram .u64 0 21 3)))
    (.pair
      (.binOp .add 22 16 5)
      (.pair (.store .ram .u64 0 7 22) (.copy 14 4)))

private def smpSpscPushBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.copy 14 11) (.load .ram .u64 15 0 4))
      (.pair (.load .ram .u64 16 0 7) (.binOp .sub 17 16 15)))
    (.pair
      (.binOp .ult 18 17 9)
      (.ifNz 18 smpSpscPushWrite .nop))

private def smpSpscPopRead : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .band 26 23 10) (.binOp .shl 27 26 6))
      (.pair (.binOp .add 28 27 8) (.load .ram .u64 29 0 28)))
    (.pair
      (.pair (.store .ram .u64 1 4 29) (.binOp .add 30 23 5))
      (.pair (.store .ram .u64 0 4 30) (.copy 14 4)))

private def smpSpscPopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.copy 14 11) (.load .ram .u64 23 0 4))
      (.pair (.load .ram .u64 24 0 7) (.binOp .ult 25 23 24)))
    (.ifNz 25 smpSpscPopRead .nop)

/-- Exact `StoreWorldProg` AST of `smp_tso_spsc_handoff_exec`
(31 slots, 256 B frame, 264 B static stack, 0 callees).
Cache-line-separated SPSC ring layout in `%ring` (`arg 0`, 2176 B):
- offset `0..8`:     `head : u64` (Consumer-written, Producer-read)
- offset `64..72`:   `tail : u64` (Producer-written, Consumer-read)
- offset `128..2176`: `slots[0..256]` (256 × 8-byte payload slots)
and `%out` (`arg 1`, 8 B): Consumer's private popped-value output slot. -/
def smpSpscProg : StoreWorldProg where
  numSlots := 31
  frameBytes := 256
  retSlot := 14
  body :=
    .pair
      (.pair smpSpscConsts smpSpscDispatch)
      (.pair (.ifNz 12 smpSpscPushBody .nop) (.ifNz 13 smpSpscPopBody .nop))

/-- Exact `StoreWorldEntryPre` for `smp_tso_spsc_handoff_exec`:
`%ring` (arg 0) writable 2176 B, `%out` (arg 1) writable 8 B, linear `World` token. -/
def smpSpscEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 2176), (1, 8)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact 1,002-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `smp_tso_spsc_handoff_exec` (16 chunks of `≤ 64` bytes). -/
def smpSpscChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x00, 0x01, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x54, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xb9, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x55, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd5, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xe8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x00, 0x01, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 2: Theorem 5 — Option B Flagship Hardware Soundness, Non-Vacuity
               Witness, Store-Order Trace & Fail-Closed Functional Refinement
    ============================================================================ -/

theorem smpSpsc_validate_linked :
    validateStoreWorldLinked smpSpscProg [] smpSpscChunks smpSpscChunks = true := rfl

theorem smpSpsc_safe :
    checkStoreWorldSafe smpSpscProg [] smpSpscEntryPre = true := rfl

theorem smpSpsc_static_stack_bound :
    swStaticStackBound smpSpscProg [] = 264 := rfl

/-- **Theorem 5 (`smp_tso_spsc_sw_pcc_sound`)**:
Flagship Option B hardware soundness theorem for the verbatim 1,002-byte x86-64 SPSC
linear-ownership ring push/pop handoff kernel (`smp_tso_spsc_handoff_exec`), proved over
arbitrary `(stackMem0 : Mem)` and universal `(havoc : Nat → CallerSavedHavoc)`. -/
theorem smp_tso_spsc_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 264 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable) :
    let spec := evalStoreWorldProg smpSpscProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked smpSpscChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound smpSpscProg [] init ∧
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
      post.maxStackUsed ≤ 264 := by
  have hsafe := checkStoreWorldSafe_sound smpSpscProg [] smpSpscEntryPre
    smpSpsc_safe init writable hpre
  have hstack' : swStaticStackBound smpSpscProg [] ≤ stackLimit := by
    rw [smpSpsc_static_stack_bound]; exact hstack
  have hres := validateStoreWorldLinked_sound smpSpscProg []
    smpSpscChunks smpSpscChunks
    smpSpsc_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [smpSpsc_static_stack_bound] at hres
  exact hres

private def spscVecRingAddr : BitVec 64 := 0x0000000000010000#64
private def spscVecOutAddr  : BitVec 64 := 0x0000000000020000#64
private def spscVecRsp0     : BitVec 64 := 0x0000000000080008#64
private def spscVecRetAddr  : BitVec 64 := 0x0000000000040000#64
private def spscVecRanges   : List MemRange := [(spscVecRingAddr, 2176#64), (spscVecOutAddr, 8#64)]
private def spscZeroMem     : Mem := fun _ => 0

private def mkSpscVecInit (mem : Mem) (op payload : BitVec 64) : MemAbiInitState where
  rdi := spscVecRingAddr
  rsi := spscVecOutAddr
  rdx := op
  rcx := payload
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
  rsp0 := spscVecRsp0
  retAddr := spscVecRetAddr
  mem0 := mem
  readable := spscVecRanges

private theorem spscVec_stackDisjoint (mem : Mem) (op payload : BitVec 64) :
    StackMemDisjoint (mkSpscVecInit mem op payload).rsp0 512
      (mkSpscVecInit mem op payload).readable spscVecRanges := by
  dsimp only [StackMemDisjoint, mkSpscVecInit, spscVecRanges, spscVecRsp0,
              spscVecRingAddr, spscVecOutAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem spscVec_entryPreSat (mem : Mem) (op payload : BitVec 64) :
    SWEntryPreSat smpSpscEntryPre (mkSpscVecInit mem op payload) spscVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkSpscVecInit, spscVecRanges,
              spscVecRingAddr, spscVecOutAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [smpSpscEntryPre] at hp
  · intro p hp; simp only [smpSpscEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [smpSpscEntryPre] at hp
  · intro p hp; simp [smpSpscEntryPre] at hp
  · intro p hp; simp [smpSpscEntryPre] at hp

/-- Constructive `NobleNonVacuous` witness proving ALL preconditions of
`smp_tso_spsc_sw_pcc_sound` are jointly satisfiable. -/
theorem smp_tso_spsc_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      264 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat smpSpscEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkSpscVecInit spscZeroMem 0#64 0x123456789abcdef0#64, spscVecRanges, 512)
    ⟨by decide, by decide,
     spscVec_stackDisjoint spscZeroMem 0#64 0x123456789abcdef0#64,
     spscVec_entryPreSat spscZeroMem 0#64 0x123456789abcdef0#64⟩

/-- Pure executable iteration helper threading store trace + linear `World` across `forLoop`. -/
def execSwStoreTraceFor
    (step : BitVec 64 → SlotEnv → World → List (BitVec 64 × BitVec 64) × SlotEnv × World)
    (base : Nat) : Nat → SlotEnv → World → List (BitVec 64 × BitVec 64) × SlotEnv × World
  | 0, env, w => ([], env, w)
  | k + 1, env, w =>
    let (tr1, env1, w1) := step (BitVec.ofNat 64 base) env w
    let (tr2, env2, w2) := execSwStoreTraceFor step (base + 1) k env1 w1
    (tr1 ++ tr2, env2, w2)

/-- Instruction-derived exact store-order trace of a `StoreWorldStmt` (callee-free):
records every executed store `(addr, val)` in strict program execution order. -/
def execSwStoreTrace : StoreWorldStmt → SlotEnv → World →
    List (BitVec 64 × BitVec 64) × SlotEnv × World
  | .nop, env, w => ([], env, w)
  | .setConst dst imm, env, w => ([], updateSlot env dst imm, w)
  | .copy dst src, env, w => ([], updateSlot env dst (env src), w)
  | .binOp op dst lhs rhs, env, w =>
    ([], updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w)
  | .load _ lw dst base idx, env, w =>
    ([], updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w)
  | .loadBE _ lw dst base idx, env, w =>
    ([], updateSlot env dst (readLoadWidthBE w.mem (env base + env idx) lw), w)
  | .store _ sw base idx val, env, w =>
    let addr := env base + env idx
    let v := env val
    ([(addr, v)], env, { mem := writeStoreWidth w.mem addr sw v })
  | .storeBE _ sw base idx val, env, w =>
    let addr := env base + env idx
    let v := env val
    ([(addr, v)], env, { mem := writeStoreWidthBE w.mem addr sw v })
  | .call _ _ _ _, env, w => ([], env, w)
  | .callSW _ _ _ _, env, w => ([], env, w)
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then execSwStoreTrace t env w else execSwStoreTrace e env w
  | .forLoop countSlot iterSlot body, env, w =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (tr1, e1, w1) := execSwStoreTrace body e w0
      (tr1, updateSlot e1 iterSlot (i + 1#64), w1)
    execSwStoreTraceFor stepFn 0 cnt env0 w
  | .pair s1 s2, env, w =>
    let (tr1, env1, w1) := execSwStoreTrace s1 env w
    let (tr2, env2, w2) := execSwStoreTrace s2 env1 w1
    (tr1 ++ tr2, env2, w2)

private theorem execSwStoreTrace_for_snd
    (stepT : BitVec 64 → SlotEnv → World → List (BitVec 64 × BitVec 64) × SlotEnv × World)
    (stepE : BitVec 64 → SlotEnv → World → SlotEnv × World)
    (hStep : ∀ i e w, (stepT i e w).2 = stepE i e w)
    (base k : Nat) (e : SlotEnv) (w : World) :
    (execSwStoreTraceFor stepT base k e w).2 = evalSWForIter stepE base k e w := by
  induction k generalizing base e w with
  | zero => rfl
  | succ k ih =>
    dsimp only [execSwStoreTraceFor, evalSWForIter]
    have h1 := hStep (BitVec.ofNat 64 base) e w
    cases htr : stepT (BitVec.ofNat 64 base) e w with
    | mk tr1 rw1 =>
      rcases rw1 with ⟨e1, w1⟩
      rw [htr] at h1
      dsimp only at h1
      rw [h1]
      exact ih (base + 1) (stepE (BitVec.ofNat 64 base) e w).1 (stepE (BitVec.ofNat 64 base) e w).2

/-- `execSwStoreTrace` matches `evalStoreWorldStmt []` identically on final `(env, world)`. -/
theorem execSwStoreTrace_snd_eq_eval (s : StoreWorldStmt) (env : SlotEnv) (w : World) :
    (execSwStoreTrace s env w).2 = evalStoreWorldStmt [] s env w := by
  induction s generalizing env w with
  | nop => rfl
  | setConst _ _ => rfl
  | copy _ _ => rfl
  | binOp _ _ _ _ => rfl
  | load _ _ _ _ _ => rfl
  | loadBE _ _ _ _ _ => rfl
  | store _ _ _ _ _ => rfl
  | storeBE _ _ _ _ _ => rfl
  | call _ _ _ _ => rfl
  | callSW _ _ _ _ => rfl
  | ifNz cond t e iht ihe =>
    dsimp only [execSwStoreTrace, evalStoreWorldStmt]
    split
    · exact iht env w
    · exact ihe env w
  | forLoop cnt it body ih =>
    dsimp only [execSwStoreTrace, evalStoreWorldStmt]
    apply execSwStoreTrace_for_snd
    intro i e0 w0
    have h1 := ih e0 w0
    cases htr : execSwStoreTrace body e0 w0 with
    | mk tr1 rw1 =>
      rcases rw1 with ⟨e1, w1⟩
      rw [htr] at h1
      dsimp only at h1 ⊢
      have he : e1 = (evalStoreWorldStmt [] body e0 w0).1 := congrArg Prod.fst h1
      have hw : w1 = (evalStoreWorldStmt [] body e0 w0).2 := congrArg Prod.snd h1
      rw [he, hw]
  | pair s1 s2 ih1 ih2 =>
    dsimp only [execSwStoreTrace, evalStoreWorldStmt]
    have h1 := ih1 env w
    cases htr1 : execSwStoreTrace s1 env w with
    | mk tr1 rw1 =>
      rcases rw1 with ⟨e1, w1⟩
      rw [htr1] at h1
      dsimp only at h1 ⊢
      have he : e1 = (evalStoreWorldStmt [] s1 env w).1 := congrArg Prod.fst h1
      have hw : w1 = (evalStoreWorldStmt [] s1 env w).2 := congrArg Prod.snd h1
      rw [he, hw]
      exact ih2 (evalStoreWorldStmt [] s1 env w).1 (evalStoreWorldStmt [] s1 env w).2

/-- Concrete post-dispatch `SlotEnv` after executing `smpSpscConsts` + `smpSpscDispatch`. -/
private def spscDispatchEnv (ring out op payload : BitVec 64) : SlotEnv := fun s =>
  match s with
  | 0  => ring
  | 1  => out
  | 2  => op
  | 3  => payload
  | 4  => 0#64
  | 5  => 1#64
  | 6  => 3#64
  | 7  => 64#64
  | 8  => 128#64
  | 9  => 256#64
  | 10 => 255#64
  | 11 => 0xfffffffffffffff5#64
  | 12 => if op == 0#64 then 1#64 else 0#64
  | 13 => if op == 1#64 then 1#64 else 0#64
  | 14 => 0xffffffffffffffea#64
  | _  => 0#64

private theorem execSwStoreTrace_consts_dispatch (ring out op payload : BitVec 64) (mem : Mem) :
    execSwStoreTrace (.pair smpSpscConsts smpSpscDispatch)
      (initSlotEnv ring out op payload) { mem := mem } =
    ([], spscDispatchEnv ring out op payload, { mem := mem }) := by
  dsimp only [smpSpscConsts, smpSpscDispatch, execSwStoreTrace, evalScalarBinOp, List.append_nil]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext s
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    simp [spscDispatchEnv, updateSlot, initSlotEnv]
  | n + 15 =>
    simp [spscDispatchEnv, updateSlot, initSlotEnv]

private theorem execSwStoreTrace_pair (s1 s2 : StoreWorldStmt) (env : SlotEnv) (w : World) :
    execSwStoreTrace (.pair s1 s2) env w =
      let r1 := execSwStoreTrace s1 env w
      let r2 := execSwStoreTrace s2 r1.2.1 r1.2.2
      (r1.1 ++ r2.1, r2.2.1, r2.2.2) := rfl

private theorem execSwStoreTrace_smpSpscBody (ring out op payload : BitVec 64) (mem : Mem) :
    execSwStoreTrace smpSpscProg.body (initSlotEnv ring out op payload) { mem := mem } =
    execSwStoreTrace (.pair (.ifNz 12 smpSpscPushBody .nop) (.ifNz 13 smpSpscPopBody .nop))
      (spscDispatchEnv ring out op payload) { mem := mem } := by
  have hBody : smpSpscProg.body =
      .pair (.pair smpSpscConsts smpSpscDispatch)
        (.pair (.ifNz 12 smpSpscPushBody .nop) (.ifNz 13 smpSpscPopBody .nop)) := rfl
  rw [hBody, execSwStoreTrace_pair, execSwStoreTrace_consts_dispatch]
  rfl

private theorem execSwStoreTrace_ifNz_true (c : Nat) (t e : StoreWorldStmt)
    (env : SlotEnv) (w : World) (hc : (env c != 0#64) = true) :
    execSwStoreTrace (.ifNz c t e) env w = execSwStoreTrace t env w := by
  simp only [execSwStoreTrace, hc, ↓reduceIte]

private theorem execSwStoreTrace_ifNz_false (c : Nat) (t e : StoreWorldStmt)
    (env : SlotEnv) (w : World) (hc : (env c != 0#64) = false) :
    execSwStoreTrace (.ifNz c t e) env w = execSwStoreTrace e env w := by
  simp only [execSwStoreTrace, hc, Bool.false_eq_true, ↓reduceIte]

private theorem execSwStoreTrace_nop (env : SlotEnv) (w : World) :
    execSwStoreTrace .nop env w = ([], env, w) := rfl

private theorem bv64_shl_3_mod64 (x : BitVec 64) :
    x <<< ((3#64 : BitVec 64).toNat % 64) = x <<< 3#64 := rfl

private theorem execSwStoreTrace_pushBody_ok
    (ring out payload : BitVec 64) (mem : Mem)
    (hSpace : BitVec.ult (readU64 mem (ring + 64#64) - readU64 mem ring) 256#64 = true) :
    let tail := readU64 mem (ring + 64#64)
    let slotOff := ((tail &&& 255#64) <<< 3#64) + 128#64
    let r := execSwStoreTrace smpSpscPushBody (spscDispatchEnv ring out 0#64 payload) { mem := mem }
    r.1 = [(ring + slotOff, payload), (ring + 64#64, tail + 1#64)] ∧
    r.2.1 13 = 0#64 ∧
    r.2.1 14 = 0#64 ∧
    r.2.2.mem = writeU64 (writeU64 mem (ring + slotOff) payload) (ring + 64#64) (tail + 1#64) := by
  dsimp only [smpSpscPushBody, smpSpscPushWrite, execSwStoreTrace, evalScalarBinOp,
              readLoadWidth, writeStoreWidth]
  simp only [updateSlot, spscDispatchEnv, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
             ↓reduceIte, BitVec.add_zero,
             show ((0#64 : BitVec 64) == 1#64) = false by decide,
             hSpace,
             show ((1#64 : BitVec 64) != 0#64) = true by decide,
             bv64_shl_3_mod64,
             List.append_nil, List.nil_append, List.cons_append, and_self]

private theorem execSwStoreTrace_pushBody_full
    (ring out payload : BitVec 64) (mem : Mem)
    (hFull : BitVec.ult (readU64 mem (ring + 64#64) - readU64 mem ring) 256#64 = false) :
    let r := execSwStoreTrace smpSpscPushBody (spscDispatchEnv ring out 0#64 payload) { mem := mem }
    r.1 = [] ∧
    r.2.1 13 = 0#64 ∧
    r.2.1 14 = 0xfffffffffffffff5#64 ∧
    r.2.2.mem = mem := by
  dsimp only [smpSpscPushBody, execSwStoreTrace, evalScalarBinOp, readLoadWidth]
  simp only [updateSlot, spscDispatchEnv, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
             ↓reduceIte, BitVec.add_zero,
             show ((0#64 : BitVec 64) == 1#64) = false by decide,
             hFull,
             show ((0#64 : BitVec 64) != 0#64) = false by decide,
             List.append_nil, and_self]

private theorem execSwStoreTrace_popBody_ok
    (ring out payload : BitVec 64) (mem : Mem)
    (hNonEmpty : BitVec.ult (readU64 mem ring) (readU64 mem (ring + 64#64)) = true) :
    let head := readU64 mem ring
    let slotOff := ((head &&& 255#64) <<< 3#64) + 128#64
    let v := readU64 mem (ring + slotOff)
    let r := execSwStoreTrace smpSpscPopBody (spscDispatchEnv ring out 1#64 payload) { mem := mem }
    r.1 = [(out, v), (ring, head + 1#64)] ∧
    r.2.1 14 = 0#64 ∧
    r.2.2.mem = writeU64 (writeU64 mem out v) ring (head + 1#64) := by
  dsimp only [smpSpscPopBody, smpSpscPopRead, execSwStoreTrace, evalScalarBinOp,
              readLoadWidth, writeStoreWidth]
  simp only [updateSlot, spscDispatchEnv, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
             ↓reduceIte, BitVec.add_zero,
             hNonEmpty,
             show ((1#64 : BitVec 64) != 0#64) = true by decide,
             bv64_shl_3_mod64,
             List.append_nil, List.nil_append, List.cons_append, and_self]

private theorem execSwStoreTrace_popBody_empty
    (ring out payload : BitVec 64) (mem : Mem)
    (hEmpty : BitVec.ult (readU64 mem ring) (readU64 mem (ring + 64#64)) = false) :
    let r := execSwStoreTrace smpSpscPopBody (spscDispatchEnv ring out 1#64 payload) { mem := mem }
    r.1 = [] ∧
    r.2.1 14 = 0xfffffffffffffff5#64 ∧
    r.2.2.mem = mem := by
  dsimp only [smpSpscPopBody, execSwStoreTrace, evalScalarBinOp, readLoadWidth]
  simp only [updateSlot, spscDispatchEnv, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
             ↓reduceIte, BitVec.add_zero,
             hEmpty,
             show ((0#64 : BitVec 64) != 0#64) = false by decide,
             List.append_nil, and_self]

/-- Exact store trace & post-state of `smpSpscProg` on `op = 0` (`try_push`) when space is available:
proves the payload write to `ring + (((tail &&& 255) <<< 3) + 128)` STRICTLY PRECEDES
the release-store publishing `tail + 1` to `ring + 64`, and return value is `0`. -/
theorem smpSpsc_push_store_order_payload_before_tail
    (ring out payload : BitVec 64) (mem : Mem)
    (hSpace : BitVec.ult (readU64 mem (ring + 64#64) - readU64 mem ring) 256#64 = true) :
    let tail := readU64 mem (ring + 64#64)
    let slotOff := ((tail &&& 255#64) <<< 3#64) + 128#64
    let res := execSwStoreTrace smpSpscProg.body (initSlotEnv ring out 0#64 payload) { mem := mem }
    res.1 = [(ring + slotOff, payload), (ring + 64#64, tail + 1#64)] ∧
    res.2.1 smpSpscProg.retSlot = 0#64 ∧
    res.2.2.mem = writeU64 (writeU64 mem (ring + slotOff) payload) (ring + 64#64) (tail + 1#64) := by
  dsimp only
  rw [execSwStoreTrace_smpSpscBody, execSwStoreTrace_pair]
  rw [execSwStoreTrace_ifNz_true 12 _ _ _ _ (by simp [spscDispatchEnv])]
  have ⟨h1, h13, h14, hMem⟩ := execSwStoreTrace_pushBody_ok ring out payload mem hSpace
  dsimp only
  rw [execSwStoreTrace_ifNz_false 13 _ _ _ _ (by rw [h13]; decide)]
  rw [execSwStoreTrace_nop]
  dsimp only [smpSpscProg]
  rw [List.append_nil]
  exact ⟨h1, h14, hMem⟩

/-- Exact store trace & fail-closed rejection of `smpSpscProg` on `op = 0` when ring is FULL:
returns `-11` (`0xfffffffffffffff5#64`), emits ZERO stores (`[]`), and leaves `mem` unchanged. -/
theorem smpSpsc_push_full_fail_closed
    (ring out payload : BitVec 64) (mem : Mem)
    (hFull : BitVec.ult (readU64 mem (ring + 64#64) - readU64 mem ring) 256#64 = false) :
    let res := execSwStoreTrace smpSpscProg.body (initSlotEnv ring out 0#64 payload) { mem := mem }
    res.1 = [] ∧
    res.2.1 smpSpscProg.retSlot = 0xfffffffffffffff5#64 ∧
    res.2.2.mem = mem := by
  dsimp only
  rw [execSwStoreTrace_smpSpscBody, execSwStoreTrace_pair]
  rw [execSwStoreTrace_ifNz_true 12 _ _ _ _ (by simp [spscDispatchEnv])]
  have ⟨h1, h13, h14, hMem⟩ := execSwStoreTrace_pushBody_full ring out payload mem hFull
  dsimp only
  rw [execSwStoreTrace_ifNz_false 13 _ _ _ _ (by rw [h13]; decide)]
  rw [execSwStoreTrace_nop]
  dsimp only [smpSpscProg]
  rw [List.append_nil]
  exact ⟨h1, h14, hMem⟩

/-- Exact store trace & post-state of `smpSpscProg` on `op = 1` (`try_pop`) when non-empty:
proves the payload is loaded from `ring + (((head &&& 255) <<< 3) + 128)` and written to `out`
STRICTLY BEFORE publishing `head + 1` to `ring + 0`, and return value is `0`. -/
theorem smpSpsc_pop_store_order_out_before_head
    (ring out payload : BitVec 64) (mem : Mem)
    (hNonEmpty : BitVec.ult (readU64 mem ring) (readU64 mem (ring + 64#64)) = true) :
    let head := readU64 mem ring
    let slotOff := ((head &&& 255#64) <<< 3#64) + 128#64
    let v := readU64 mem (ring + slotOff)
    let res := execSwStoreTrace smpSpscProg.body (initSlotEnv ring out 1#64 payload) { mem := mem }
    res.1 = [(out, v), (ring, head + 1#64)] ∧
    res.2.1 smpSpscProg.retSlot = 0#64 ∧
    res.2.2.mem = writeU64 (writeU64 mem out v) ring (head + 1#64) := by
  dsimp only
  rw [execSwStoreTrace_smpSpscBody, execSwStoreTrace_pair]
  rw [execSwStoreTrace_ifNz_false 12 _ _ _ _ (by simp [spscDispatchEnv])]
  rw [execSwStoreTrace_nop]
  dsimp only
  rw [execSwStoreTrace_ifNz_true 13 _ _ _ _ (by simp [spscDispatchEnv])]
  have ⟨h1, h14, hMem⟩ := execSwStoreTrace_popBody_ok ring out payload mem hNonEmpty
  dsimp only [smpSpscProg]
  rw [List.nil_append]
  exact ⟨h1, h14, hMem⟩

/-- Exact store trace & fail-closed rejection of `smpSpscProg` on `op = 1` when ring is EMPTY:
returns `-11` (`0xfffffffffffffff5#64`), emits ZERO stores (`[]`), and leaves `mem` unchanged. -/
theorem smpSpsc_pop_empty_fail_closed
    (ring out payload : BitVec 64) (mem : Mem)
    (hEmpty : BitVec.ult (readU64 mem ring) (readU64 mem (ring + 64#64)) = false) :
    let res := execSwStoreTrace smpSpscProg.body (initSlotEnv ring out 1#64 payload) { mem := mem }
    res.1 = [] ∧
    res.2.1 smpSpscProg.retSlot = 0xfffffffffffffff5#64 ∧
    res.2.2.mem = mem := by
  dsimp only
  rw [execSwStoreTrace_smpSpscBody, execSwStoreTrace_pair]
  rw [execSwStoreTrace_ifNz_false 12 _ _ _ _ (by simp [spscDispatchEnv])]
  rw [execSwStoreTrace_nop]
  dsimp only
  rw [execSwStoreTrace_ifNz_true 13 _ _ _ _ (by simp [spscDispatchEnv])]
  have ⟨h1, h14, hMem⟩ := execSwStoreTrace_popBody_empty ring out payload mem hEmpty
  dsimp only [smpSpscProg]
  rw [List.nil_append]
  exact ⟨h1, h14, hMem⟩

/-- Exact store trace & fail-closed rejection of `smpSpscProg` on invalid `op` (`op ≠ 0 ∧ op ≠ 1`):
returns `-22` (`0xffffffffffffffea#64`), emits ZERO stores (`[]`), and leaves `mem` unchanged. -/
theorem smpSpsc_invalid_op_fail_closed
    (ring out op payload : BitVec 64) (mem : Mem)
    (hNe0 : op ≠ 0#64) (hNe1 : op ≠ 1#64) :
    let res := execSwStoreTrace smpSpscProg.body (initSlotEnv ring out op payload) { mem := mem }
    res.1 = [] ∧
    res.2.1 smpSpscProg.retSlot = 0xffffffffffffffea#64 ∧
    res.2.2.mem = mem := by
  have hEq0 : (op == 0#64) = false := beq_false_of_ne hNe0
  have hEq1 : (op == 1#64) = false := beq_false_of_ne hNe1
  dsimp only
  rw [execSwStoreTrace_smpSpscBody, execSwStoreTrace_pair]
  rw [execSwStoreTrace_ifNz_false 12 _ _ _ _ (by simp [spscDispatchEnv, hEq0])]
  rw [execSwStoreTrace_nop]
  dsimp only
  rw [execSwStoreTrace_ifNz_false 13 _ _ _ _ (by simp [spscDispatchEnv, hEq1])]
  rw [execSwStoreTrace_nop]
  dsimp only [smpSpscProg, spscDispatchEnv]
  exact ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    SECTION 3: Byte-Addressable x86-64 TSO Operational Memory Model
               (Directly over `NobleMemSem.Mem` for Zero-Impedance Composition)
    ============================================================================ -/

/-- Two physical CPU cores executing the share-nothing SPSC handoff protocol. -/
inductive CoreId where
  | producer
  | consumer
  deriving DecidableEq, Repr

/-- A single aligned 64-bit write queued in a core's x86-64 TSO FIFO store buffer. -/
structure TsoWrite where
  addr : BitVec 64
  val  : BitVec 64
  deriving DecidableEq, Repr

/-- x86-64 TSO operational machine state:
coherent byte-addressed shared memory `sharedMem : Mem` + per-core FIFO store buffer. -/
structure TsoState where
  sharedMem : Mem
  sb        : CoreId → List TsoWrite

/-- Store-buffer forwarding lookup: returns the NEWEST buffered write to `a` (if any).
The list is ordered oldest-first (`head` = oldest write to drain next, `tail` = newest write). -/
def sbLookupNewest : List TsoWrite → BitVec 64 → Option (BitVec 64)
  | [], _ => none
  | w :: rest, a =>
    match sbLookupNewest rest a with
    | some v => some v
    | none => if w.addr == a then some w.val else none

/-- x86-64 TSO 64-bit aligned read on core `c`: checks core `c`'s own store buffer first
(store-buffer forwarding), otherwise reads coherent `sharedMem`. -/
def tsoRead (s : TsoState) (c : CoreId) (a : BitVec 64) : BitVec 64 :=
  match sbLookupNewest (s.sb c) a with
  | some v => v
  | none => readU64 s.sharedMem a

/-- x86-64 TSO 64-bit aligned write on core `c`: appends `{ addr := a, val := v }` to the
tail of core `c`'s FIFO store buffer (plain `mov [a], v`; zero `mfence`). -/
def tsoWrite (s : TsoState) (c : CoreId) (a : BitVec 64) (v : BitVec 64) : TsoState :=
  { s with sb := fun c' => if c' == c then s.sb c' ++ [{ addr := a, val := v }] else s.sb c' }

/-- Nondeterministic x86-64 TSO FIFO store-buffer drain: pops the OLDEST write from core `c`'s
store buffer and commits it to coherent `sharedMem` via `writeU64`. -/
def tsoDrain (s : TsoState) (c : CoreId) : TsoState :=
  match s.sb c with
  | [] => s
  | w :: rest =>
    { sharedMem := writeU64 s.sharedMem w.addr w.val
      sb := fun c' => if c' == c then rest else s.sb c' }

private theorem writeU64Cond_true_eq (m : Mem) (p v : BitVec 64) :
    writeU64Cond true m p v = writeU64 m p v := by
  funext a
  simp only [writeU64Cond, writeU64, writeU8BvCond, writeU8Bv, writeU8Cond, writeU8, Bool.true_and]

private theorem readU64_writeU64_disjoint (m : Mem) (p q v : BitVec 64)
    (h : (BitVec.ule 8#64 (q - p) && BitVec.ule 8#64 (p - q)) = true) :
    readU64 (writeU64 m p v) q = readU64 m q := by
  rw [← writeU64Cond_true_eq]
  exact readU64_writeU64Cond_disjoint true m p q v h

private theorem bv64_ule_iff (a b : BitVec 64) :
    BitVec.ule a b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

private theorem bv64_disjoint_base_off (base : BitVec 64) (o1 o2 : Nat)
    (h1 : o1 < 2 ^ 63) (h2 : o2 < 2 ^ 63) (hSep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    (BitVec.ule 8#64 ((base + BitVec.ofNat 64 o2) - (base + BitVec.ofNat 64 o1)) &&
     BitVec.ule 8#64 ((base + BitVec.ofNat 64 o1) - (base + BitVec.ofNat 64 o2))) = true := by
  have hd1 : ((base + BitVec.ofNat 64 o2) - (base + BitVec.ofNat 64 o1)).toNat =
      (o2 + 2 ^ 64 - o1) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  have hd2 : ((base + BitVec.ofNat 64 o1) - (base + BitVec.ofNat 64 o2)).toNat =
      (o1 + 2 ^ 64 - o2) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  rw [Bool.and_eq_true, bv64_ule_iff, bv64_ule_iff, hd1, hd2]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bv64_base_off_ne (base : BitVec 64) (o1 o2 : Nat)
    (h1 : o1 < 2 ^ 64) (h2 : o2 < 2 ^ 64) (hNe : o1 ≠ o2) :
    base + BitVec.ofNat 64 o1 ≠ base + BitVec.ofNat 64 o2 := by
  intro hEq
  have hN := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN
  have hb := base.isLt
  omega

private theorem writeU64_outside_byte (m : Mem) (p a v : BitVec 64)
    (hOut : ¬ inRange a (p, 8#64)) :
    writeU64 m p v a = m a := by
  have hIn : inAnyRangeSpanB p 8 [(p, 8#64)] = true := by
    simp [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self]
  have hFrame := writeU64_preserves_frame (m0 := m) (m1 := m) (addr := p) (v := v)
    (ranges := [(p, 8#64)]) (fun _ _ => rfl) hIn
  exact hFrame a (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hOut)

/-! ============================================================================
    SECTION 4: Share-Nothing Disjoint-Arena + Linear-Ownership SPSC Ring Protocol
    ============================================================================ -/

/-- Memory layout of a share-nothing 2-core system:
- Cache-line-separated SPSC ring at `ringBase` with power-of-two capacity `2 ^ capPow`
- Producer's private arena `prodArena`
- Consumer's private arena `consArena` -/
structure RingLayout where
  ringBase  : BitVec 64
  capPow    : Nat
  prodArena : MemRange
  consArena : MemRange
  deriving DecidableEq, Repr

def RingLayout.cap (L : RingLayout) : Nat := 2 ^ L.capPow
def RingLayout.headAddr (L : RingLayout) : BitVec 64 := L.ringBase
def RingLayout.tailAddr (L : RingLayout) : BitVec 64 := L.ringBase + 64#64
def RingLayout.slotAddr (L : RingLayout) (idx : Nat) : BitVec 64 :=
  L.ringBase + BitVec.ofNat 64 (128 + idx * 8)
def RingLayout.slotRange (L : RingLayout) (idx : Nat) : MemRange := (L.slotAddr idx, 8#64)
def RingLayout.ringBytes (L : RingLayout) : Nat := 128 + L.cap * 8
def RingLayout.ringRange (L : RingLayout) : MemRange :=
  (L.ringBase, BitVec.ofNat 64 L.ringBytes)

/-- Layout well-formedness: power-of-two capacity `1 ≤ cap < 2^58`, non-wrapping ring &
private core arenas, and strict pairwise disjointness between `ringRange`, `prodArena`,
and `consArena`. -/
structure WfLayout (L : RingLayout) : Prop where
  hCapPos    : 1 ≤ L.cap
  hCapBound  : L.cap < 2 ^ 58
  hRingNoW   : noWrapB L.ringRange = true
  hProdNoW   : noWrapB L.prodArena = true
  hConsNoW   : noWrapB L.consArena = true
  hDisjRP    : rangesDisjointB L.ringRange L.prodArena = true
  hDisjRC    : rangesDisjointB L.ringRange L.consArena = true
  hDisjPC    : rangesDisjointB L.prodArena L.consArena = true

/-- Linear 3-state ownership partition of every ring slot `i < L.cap`. -/
inductive SlotOwner where
  | producerOwned
  | inFlight
  | consumerOwned
  deriving DecidableEq, Repr

/-- Full multi-core SPSC TSO system state over a share-nothing layout `L`. -/
structure SpscTsoState (L : RingLayout) where
  tso            : TsoState
  enqueued       : List (BitVec 64)
  dequeued       : List (BitVec 64)
  prodTail       : Nat
  consHead       : Nat
  activeConsSlot : Option Nat

/-- Globally coherent `head` and `tail` counters in `sharedMem`. -/
def visHead {L : RingLayout} (s : SpscTsoState L) : Nat :=
  (readU64 s.tso.sharedMem L.headAddr).toNat

def visTail {L : RingLayout} (s : SpscTsoState L) : Nat :=
  (readU64 s.tso.sharedMem L.tailAddr).toNat

/-- Number of dequeued payloads observed so far (`consHead + 1` while Consumer holds an
acquired slot mid-processing, or `consHead` otherwise). -/
def deqCount {L : RingLayout} (s : SpscTsoState L) : Nat :=
  match s.activeConsSlot with
  | some _ => s.consHead + 1
  | none => s.consHead

/-- Total, unique ownership partition for every ring slot `i < L.cap`:
- `.consumerOwned`: currently acquired by Consumer (`activeConsSlot = some idx ∧ idx % cap = i`)
- `.inFlight`: between `visHead` and `prodTail` (awaiting Consumer read or `head` drain)
- `.producerOwned`: exclusively free for Producer. -/
noncomputable def slotOwner (L : RingLayout) (s : SpscTsoState L) (i : Nat) : SlotOwner :=
  open Classical in
  if ∃ idx, s.activeConsSlot = some idx ∧ idx % L.cap = i then
    .consumerOwned
  else if ∃ k, visHead s ≤ k ∧ k < s.prodTail ∧ k % L.cap = i then
    .inFlight
  else
    .producerOwned

/-- Initial empty SPSC ring state with `head = 0`, `tail = 0`, empty store buffers, and
arbitrary initial memory `m0` everywhere outside `headAddr`/`tailAddr`. -/
def spscInit (L : RingLayout) (m0 : Mem) : SpscTsoState L :=
  { tso := { sharedMem := writeU64 (writeU64 m0 L.headAddr 0#64) L.tailAddr 0#64
             sb := fun _ => [] }
    enqueued := []
    dequeued := []
    prodTail := 0
    consHead := 0
    activeConsSlot := none }

/-- Canonical FIFO write stream in Producer's store buffer for indices `k ∈ [lo, hi)`:
payload write `slotAddr (k % cap) := enq[k]` STRICTLY precedes tail publish `tailAddr := k + 1`. -/
def canonicalProdWrites (L : RingLayout) (enq : List (BitVec 64)) (lo hi : Nat) : List TsoWrite :=
  if _ : lo < hi then
    { addr := L.slotAddr (lo % L.cap), val := enq.getD lo 0#64 } ::
    { addr := L.tailAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalProdWrites L enq (lo + 1) hi
  else
    []
termination_by hi - lo

/-- Canonical FIFO write stream in Consumer's store buffer for `headAddr` updates `[lo, hi)`. -/
def canonicalConsWrites (L : RingLayout) (lo hi : Nat) : List TsoWrite :=
  if _ : lo < hi then
    { addr := L.headAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalConsWrites L (lo + 1) hi
  else
    []
termination_by hi - lo

/-- Arbitrary interleaved multi-core x86-64 TSO transition relation (`TsoStep`), including:
1. `prodPush`: Producer plain aligned writes (`payload` then `tail + 1`) into FIFO store buffer (zero `mfence`!).
2. `consAcquire`: Consumer observes `consHead < tail`, acquires slot `consHead % cap` as `.consumerOwned`,
   reads exact payload via `tsoRead`.
3. `consLocalExec`: Consumer runs ANY frame-preserving sequential step (e.g. verified `X86_64StoreWorldSem`
   kernel!) modifying `sharedMem` strictly inside `consArena` and the exclusively `.consumerOwned` slot.
4. `consRelease`: Consumer publishes `head + 1` into its FIFO store buffer and releases ownership.
5. `prodLocalExec`: Producer runs ANY frame-preserving sequential step modifying `sharedMem` strictly inside
   `prodArena`.
6. `drainProducer` / `drainConsumer`: Nondeterministic x86-64 TSO FIFO store-buffer flush of oldest entry. -/
inductive TsoStep (L : RingLayout) : SpscTsoState L → SpscTsoState L → Prop where
  | prodPush (s : SpscTsoState L) (payload : BitVec 64)
      (hSpace : s.prodTail - (tsoRead s.tso .producer L.headAddr).toNat < L.cap)
      (hNoWrap : s.prodTail + 1 < 2 ^ 64) :
      TsoStep L s {
        tso := tsoWrite (tsoWrite s.tso .producer (L.slotAddr (s.prodTail % L.cap)) payload)
                        .producer L.tailAddr (BitVec.ofNat 64 (s.prodTail + 1))
        enqueued := s.enqueued ++ [payload]
        dequeued := s.dequeued
        prodTail := s.prodTail + 1
        consHead := s.consHead
        activeConsSlot := s.activeConsSlot
      }
  | consAcquire (s : SpscTsoState L)
      (hIdle : s.activeConsSlot = none)
      (hNonEmpty : s.consHead < (tsoRead s.tso .consumer L.tailAddr).toNat) :
      TsoStep L s {
        tso := s.tso
        enqueued := s.enqueued
        dequeued := s.dequeued ++ [tsoRead s.tso .consumer (L.slotAddr (s.consHead % L.cap))]
        prodTail := s.prodTail
        consHead := s.consHead
        activeConsSlot := some s.consHead
      }
  | consLocalExec (s : SpscTsoState L) (c : Nat) (mem' : Mem)
      (hActive : s.activeConsSlot = some c)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.consArena, L.slotRange (c % L.cap)]) :
      TsoStep L s { s with tso := { s.tso with sharedMem := mem' } }
  | consRelease (s : SpscTsoState L) (c : Nat)
      (hActive : s.activeConsSlot = some c) :
      TsoStep L s {
        tso := tsoWrite s.tso .consumer L.headAddr (BitVec.ofNat 64 (s.consHead + 1))
        enqueued := s.enqueued
        dequeued := s.dequeued
        prodTail := s.prodTail
        consHead := s.consHead + 1
        activeConsSlot := none
      }
  | prodLocalExec (s : SpscTsoState L) (mem' : Mem)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.prodArena]) :
      TsoStep L s { s with tso := { s.tso with sharedMem := mem' } }
  | drainProducer (s : SpscTsoState L) :
      TsoStep L s { s with tso := tsoDrain s.tso .producer }
  | drainConsumer (s : SpscTsoState L) :
      TsoStep L s { s with tso := tsoDrain s.tso .consumer }

/-- Reflexive-transitive closure of `TsoStep` (arbitrary finite interleaved multi-core trace). -/
inductive TsoSteps (L : RingLayout) : SpscTsoState L → SpscTsoState L → Prop where
  | refl (s : SpscTsoState L) : TsoSteps L s s
  | step {s1 s2 s3 : SpscTsoState L} :
      TsoStep L s1 s2 → TsoSteps L s2 s3 → TsoSteps L s1 s3

/-! ### Helper Lemmas for Layout Disjointness & Canonical Store Buffers -/

private theorem head_ne_tail (L : RingLayout) : L.headAddr ≠ L.tailAddr := by
  simp [RingLayout.headAddr, RingLayout.tailAddr]

private theorem slot_ne_head (L : RingLayout) (hWf : WfLayout L) (i : Nat) (hi : i < L.cap) :
    L.slotAddr i ≠ L.headAddr := by
  have hCap := hWf.hCapBound
  have h := bv64_base_off_ne L.ringBase (128 + i * 8) 0 (by omega) (by omega) (by omega)
  simpa [RingLayout.slotAddr, RingLayout.headAddr, BitVec.add_zero] using h

private theorem slot_ne_tail (L : RingLayout) (hWf : WfLayout L) (i : Nat) (hi : i < L.cap) :
    L.slotAddr i ≠ L.tailAddr := by
  have hCap := hWf.hCapBound
  have h := bv64_base_off_ne L.ringBase (128 + i * 8) 64 (by omega) (by omega) (by omega)
  simpa [RingLayout.slotAddr, RingLayout.tailAddr] using h

private theorem head_disj_tail (L : RingLayout) :
    (BitVec.ule 8#64 (L.tailAddr - L.headAddr) && BitVec.ule 8#64 (L.headAddr - L.tailAddr)) = true := by
  have h := bv64_disjoint_base_off L.ringBase 0 64 (by omega) (by omega) (Or.inl (by omega))
  simpa [RingLayout.headAddr, RingLayout.tailAddr, BitVec.add_zero] using h

private theorem head_disj_slot (L : RingLayout) (hWf : WfLayout L) (i : Nat) (hi : i < L.cap) :
    (BitVec.ule 8#64 (L.slotAddr i - L.headAddr) && BitVec.ule 8#64 (L.headAddr - L.slotAddr i)) = true := by
  have hCap := hWf.hCapBound
  have h := bv64_disjoint_base_off L.ringBase 0 (128 + i * 8) (by omega) (by omega) (Or.inl (by omega))
  simpa [RingLayout.headAddr, RingLayout.slotAddr, BitVec.add_zero] using h

private theorem tail_disj_slot (L : RingLayout) (hWf : WfLayout L) (i : Nat) (hi : i < L.cap) :
    (BitVec.ule 8#64 (L.slotAddr i - L.tailAddr) && BitVec.ule 8#64 (L.tailAddr - L.slotAddr i)) = true := by
  have hCap := hWf.hCapBound
  have h := bv64_disjoint_base_off L.ringBase 64 (128 + i * 8) (by omega) (by omega) (Or.inl (by omega))
  simpa [RingLayout.tailAddr, RingLayout.slotAddr] using h

private theorem slot_disj_slot (L : RingLayout) (hWf : WfLayout L) (i j : Nat)
    (hi : i < L.cap) (hj : j < L.cap) (hNe : i ≠ j) :
    (BitVec.ule 8#64 (L.slotAddr j - L.slotAddr i) && BitVec.ule 8#64 (L.slotAddr i - L.slotAddr j)) = true := by
  have hCap := hWf.hCapBound
  have hSep : (128 + i * 8) + 8 ≤ 128 + j * 8 ∨ (128 + j * 8) + 8 ≤ 128 + i * 8 := by omega
  exact bv64_disjoint_base_off L.ringBase (128 + i * 8) (128 + j * 8) (by omega) (by omega) hSep

private theorem inRange_base_off_of_ring (L : RingLayout) (hWf : WfLayout L) (off : Nat)
    (hOff : off + 8 ≤ L.ringBytes) (k : Nat) (hk : k < 8) :
    inRange (L.ringBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k) L.ringRange := by
  have hCap := hWf.hCapBound
  have hRB : L.ringBytes < 2 ^ 64 := by unfold RingLayout.ringBytes; omega
  have hsub : ((L.ringBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k) - L.ringBase).toNat = off + k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := L.ringBase.isLt
    omega
  simp only [inRange, inRangeB, RingLayout.ringRange, BitVec.ult]
  apply decide_eq_true
  rw [hsub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRB]
  omega

private theorem readU64_eq_of_mem_eq_bytes (m1 m2 : Mem) (p : BitVec 64)
    (h : ∀ k : Nat, k < 8 → m1 (p + BitVec.ofNat 64 k) = m2 (p + BitVec.ofNat 64 k)) :
    readU64 m1 p = readU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa [BitVec.add_zero] using h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  simp only [readU64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem not_inRange_of_disj (a : BitVec 64) (r1 r2 : MemRange)
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true) (hDisj : rangesDisjointB r1 r2 = true)
    (ha : inRange a r1) : ¬ inRange a r2 :=
  fun ha2 => rangesDisjointB_sound r1 r2 a hw1 hw2 hDisj ha ha2

private theorem readU64_frame_disj_ring_off (L : RingLayout) (hWf : WfLayout L)
    (m0 m1 : Mem) (arena : MemRange) (hArenaNoW : noWrapB arena = true)
    (hDisj : rangesDisjointB L.ringRange arena = true)
    (hFrame : memFramePreserved m0 m1 [arena])
    (off : Nat) (hOff : off + 8 ≤ L.ringBytes) :
    readU64 m1 (L.ringBase + BitVec.ofNat 64 off) = readU64 m0 (L.ringBase + BitVec.ofNat 64 off) := by
  apply readU64_eq_of_mem_eq_bytes
  intro k hk
  apply hFrame
  intro r hr
  simp only [List.mem_singleton] at hr; subst r
  exact not_inRange_of_disj _ L.ringRange arena hWf.hRingNoW hArenaNoW hDisj
    (inRange_base_off_of_ring L hWf off hOff k hk)

private theorem not_inRange_slot_of_disj_off (L : RingLayout) (hWf : WfLayout L)
    (off1 off2 : Nat) (h1 : off1 + 8 ≤ L.ringBytes) (h2 : off2 + 8 ≤ L.ringBytes)
    (hSep : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (k : Nat) (hk : k < 8) :
    ¬ inRange (L.ringBase + BitVec.ofNat 64 off1 + BitVec.ofNat 64 k)
              (L.ringBase + BitVec.ofNat 64 off2, 8#64) := by
  have hCap := hWf.hCapBound
  have hRB : L.ringBytes < 2 ^ 63 := by unfold RingLayout.ringBytes; omega
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
  have hsub : ((L.ringBase + BitVec.ofNat 64 off1 + BitVec.ofNat 64 k) -
      (L.ringBase + BitVec.ofNat 64 off2)).toNat =
      ((off1 + k) + 2 ^ 64 - off2) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := L.ringBase.isLt
    omega
  rw [hsub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem readU64_frame_cons_slot (L : RingLayout) (hWf : WfLayout L)
    (m0 m1 : Mem) (cIdx : Nat) (hc : cIdx < L.cap)
    (hFrame : memFramePreserved m0 m1 [L.consArena, L.slotRange cIdx])
    (off : Nat) (hOff : off + 8 ≤ L.ringBytes)
    (hSep : off + 8 ≤ 128 + cIdx * 8 ∨ (128 + cIdx * 8) + 8 ≤ off) :
    readU64 m1 (L.ringBase + BitVec.ofNat 64 off) = readU64 m0 (L.ringBase + BitVec.ofNat 64 off) := by
  apply readU64_eq_of_mem_eq_bytes
  intro k hk
  apply hFrame
  intro r hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact not_inRange_of_disj _ L.ringRange L.consArena hWf.hRingNoW hWf.hConsNoW hWf.hDisjRC
      (inRange_base_off_of_ring L hWf off hOff k hk)
  · exact not_inRange_slot_of_disj_off L hWf off (128 + cIdx * 8) hOff
      (by unfold RingLayout.ringBytes; omega) hSep k hk

private theorem mod_ne_of_sub_lt {a b N : Nat} (hLt : a < b) (hDiff : b - a < N) :
    a % N ≠ b % N := by
  intro hEq
  have h1 : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  have h2 : b = N * (b / N) + b % N := (Nat.div_add_mod b N).symm
  cases Nat.lt_or_ge (a / N) (b / N) with
  | inl hDivLt =>
    have hStep : N * (a / N) + N ≤ N * (b / N) := by
      calc N * (a / N) + N = N * (a / N + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ N * (b / N) := Nat.mul_le_mul_left N hDivLt
    omega
  | inr hDivGe =>
    have hMul : N * (b / N) ≤ N * (a / N) := Nat.mul_le_mul_left N hDivGe
    omega

private theorem canonicalProdWrites_pos (L : RingLayout) (enq : List (BitVec 64)) (lo hi : Nat)
    (h : lo < hi) :
    canonicalProdWrites L enq lo hi =
    { addr := L.slotAddr (lo % L.cap), val := enq.getD lo 0#64 } ::
    { addr := L.tailAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalProdWrites L enq (lo + 1) hi := by
  rw [canonicalProdWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalProdWrites_neg (L : RingLayout) (enq : List (BitVec 64)) (lo hi : Nat)
    (h : ¬ lo < hi) :
    canonicalProdWrites L enq lo hi = [] := by
  rw [canonicalProdWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalConsWrites_pos (L : RingLayout) (lo hi : Nat) (h : lo < hi) :
    canonicalConsWrites L lo hi =
    { addr := L.headAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalConsWrites L (lo + 1) hi := by
  rw [canonicalConsWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalConsWrites_neg (L : RingLayout) (lo hi : Nat) (h : ¬ lo < hi) :
    canonicalConsWrites L lo hi = [] := by
  rw [canonicalConsWrites]; simp only [h, ↓reduceDIte]

private theorem sbLookupNewest_canonicalProdWrites_head
    (L : RingLayout) (hWf : WfLayout L) (enq : List (BitVec 64)) (lo hi : Nat) :
    sbLookupNewest (canonicalProdWrites L enq lo hi) L.headAddr = none := by
  by_cases h : lo < hi
  · rw [canonicalProdWrites_pos L enq lo hi h]
    have ih := sbLookupNewest_canonicalProdWrites_head L hWf enq (lo + 1) hi
    simp only [sbLookupNewest, ih]
    have h1 : (L.tailAddr == L.headAddr) = false := beq_false_of_ne (Ne.symm (head_ne_tail L))
    have hMod : lo % L.cap < L.cap := Nat.mod_lt lo hWf.hCapPos
    have h2 : (L.slotAddr (lo % L.cap) == L.headAddr) = false :=
      beq_false_of_ne (slot_ne_head L hWf (lo % L.cap) hMod)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalProdWrites_neg L enq lo hi h]; rfl
termination_by hi - lo

private theorem sbLookupNewest_canonicalConsWrites_ne
    (L : RingLayout) (lo hi : Nat) (a : BitVec 64) (hNe : a ≠ L.headAddr) :
    sbLookupNewest (canonicalConsWrites L lo hi) a = none := by
  by_cases h : lo < hi
  · rw [canonicalConsWrites_pos L lo hi h]
    have ih := sbLookupNewest_canonicalConsWrites_ne L (lo + 1) hi a hNe
    simp only [sbLookupNewest, ih]
    have h1 : (L.headAddr == a) = false := beq_false_of_ne (Ne.symm hNe)
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalConsWrites_neg L lo hi h]; rfl
termination_by hi - lo

private theorem canonicalProdWrites_append_one
    (L : RingLayout) (enq : List (BitVec 64)) (lo hi : Nat) (msg : BitVec 64)
    (hLen : enq.length = hi) (hLe : lo ≤ hi) :
    canonicalProdWrites L (enq ++ [msg]) lo (hi + 1) =
    canonicalProdWrites L enq lo hi ++
      [{ addr := L.slotAddr (hi % L.cap), val := msg },
       { addr := L.tailAddr, val := BitVec.ofNat 64 (hi + 1) }] := by
  by_cases hLt : lo < hi
  · rw [canonicalProdWrites_pos L (enq ++ [msg]) lo (hi + 1) (by omega)]
    rw [canonicalProdWrites_pos L enq lo hi hLt]
    have hGet : (enq ++ [msg]).getD lo 0#64 = enq.getD lo 0#64 := by
      simp only [List.getD, List.getElem?_append_left (by omega : lo < enq.length)]
    rw [hGet, canonicalProdWrites_append_one L enq (lo + 1) hi msg hLen (by omega)]
    rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalProdWrites_pos L (enq ++ [msg]) lo (lo + 1) (by omega)]
    rw [canonicalProdWrites_neg L (enq ++ [msg]) (lo + 1) (lo + 1) (by omega)]
    rw [canonicalProdWrites_neg L enq lo lo (by omega)]
    have hGet : (enq ++ [msg]).getD lo 0#64 = msg := by simp [List.getD, hLen]
    rw [hGet]; rfl
termination_by hi - lo

private theorem canonicalConsWrites_append_one (L : RingLayout) (lo hi : Nat) (hLe : lo ≤ hi) :
    canonicalConsWrites L lo (hi + 1) =
    canonicalConsWrites L lo hi ++ [{ addr := L.headAddr, val := BitVec.ofNat 64 (hi + 1) }] := by
  by_cases hLt : lo < hi
  · rw [canonicalConsWrites_pos L lo (hi + 1) (by omega)]
    rw [canonicalConsWrites_pos L lo hi hLt]
    rw [canonicalConsWrites_append_one L (lo + 1) hi (by omega)]
    rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalConsWrites_pos L lo (lo + 1) (by omega)]
    rw [canonicalConsWrites_neg L (lo + 1) (lo + 1) (by omega)]
    rw [canonicalConsWrites_neg L lo lo (by omega)]
    rfl
termination_by hi - lo

private theorem getD_append_left (l : List (BitVec 64)) (msg : BitVec 64) (k : Nat)
    (h : k < l.length) :
    (l ++ [msg]).getD k 0#64 = l.getD k 0#64 := by
  simp only [List.getD, List.getElem?_append_left h]

private theorem take_append_one_eq {l : List (BitVec 64)} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0#64] := by
  have hGet : l.getD k 0#64 = l[k] := by simp [List.getD, List.getElem?_eq_getElem h]
  rw [hGet, List.take_succ_eq_append_getElem h]

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ### Complete Inductive Invariant `SpscTsoInv` -/

/-- Producer store-buffer FIFO shape invariant:
either `sb producer` starts with the payload write for `visTail s`, OR the payload write for
`visTail s` has ALREADY drained into coherent `sharedMem` and `sb producer` starts with
the corresponding `tailAddr` release-store! -/
def ProdSbShape (L : RingLayout) (s : SpscTsoState L) : Prop :=
  (s.tso.sb .producer = canonicalProdWrites L s.enqueued (visTail s) s.prodTail) ∨
  (visTail s < s.prodTail ∧
   readU64 s.tso.sharedMem (L.slotAddr (visTail s % L.cap)) = s.enqueued.getD (visTail s) 0#64 ∧
   s.tso.sb .producer =
     { addr := L.tailAddr, val := BitVec.ofNat 64 (visTail s + 1) } ::
     canonicalProdWrites L s.enqueued (visTail s + 1) s.prodTail)

/-- Complete inductive invariant of the share-nothing x86-64 TSO SPSC ring system. -/
structure SpscTsoInv (L : RingLayout) (s : SpscTsoState L) : Prop where
  hOrder      : visHead s ≤ s.consHead ∧ deqCount s ≤ visTail s ∧ visTail s ≤ s.prodTail
  hActiveForm : ∀ c, s.activeConsSlot = some c → c = s.consHead
  hBounded    : s.prodTail - visHead s ≤ L.cap
  hNoWrap     : s.prodTail < 2 ^ 64
  hEnqLen     : s.enqueued.length = s.prodTail
  hDeqPrefix  : s.dequeued = s.enqueued.take (deqCount s)
  hMainSlots  : ∀ k, deqCount s ≤ k → k < visTail s →
                  readU64 s.tso.sharedMem (L.slotAddr (k % L.cap)) = s.enqueued.getD k 0#64
  hProdSb     : ProdSbShape L s
  hConsSb     : s.tso.sb .consumer = canonicalConsWrites L (visHead s) s.consHead

private theorem deqCount_ge_consHead {L : RingLayout} (s : SpscTsoState L) :
    s.consHead ≤ deqCount s := by
  unfold deqCount; cases s.activeConsSlot <;> dsimp only <;> omega

private theorem prod_reads_visHead {L : RingLayout} (hWf : WfLayout L)
    {s : SpscTsoState L} (hInv : SpscTsoInv L s) :
    (tsoRead s.tso .producer L.headAddr).toNat = visHead s := by
  unfold tsoRead visHead
  have hLook : sbLookupNewest (s.tso.sb .producer) L.headAddr = none := by
    cases hInv.hProdSb with
    | inl hEq =>
      rw [hEq]
      exact sbLookupNewest_canonicalProdWrites_head L hWf s.enqueued (visTail s) s.prodTail
    | inr hCase =>
      rcases hCase with ⟨_, _, hEq⟩
      rw [hEq, sbLookupNewest, sbLookupNewest_canonicalProdWrites_head L hWf]
      have hNe : (L.tailAddr == L.headAddr) = false := beq_false_of_ne (Ne.symm (head_ne_tail L))
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  rw [hLook]

private theorem cons_reads_visTail {L : RingLayout}
    {s : SpscTsoState L} (hInv : SpscTsoInv L s) :
    (tsoRead s.tso .consumer L.tailAddr).toNat = visTail s := by
  unfold tsoRead visTail
  rw [hInv.hConsSb, sbLookupNewest_canonicalConsWrites_ne L _ _ L.tailAddr (Ne.symm (head_ne_tail L))]

private theorem cons_reads_slot {L : RingLayout} (hWf : WfLayout L)
    {s : SpscTsoState L} (hInv : SpscTsoInv L s) (i : Nat) (hi : i < L.cap) :
    tsoRead s.tso .consumer (L.slotAddr i) = readU64 s.tso.sharedMem (L.slotAddr i) := by
  unfold tsoRead
  rw [hInv.hConsSb, sbLookupNewest_canonicalConsWrites_ne L _ _ (L.slotAddr i) (slot_ne_head L hWf i hi)]

/-- Base case: `spscInit L m0` satisfies `SpscTsoInv L`. -/
theorem spscTsoInv_init (L : RingLayout) (_hWf : WfLayout L) (m0 : Mem) :
    SpscTsoInv L (spscInit L m0) := by
  have hH : visHead (spscInit L m0) = 0 := by
    unfold visHead spscInit
    dsimp only
    rw [readU64_writeU64_disjoint _ L.tailAddr L.headAddr 0#64
      (by rw [Bool.and_comm]; exact head_disj_tail L)]
    rw [NobleMemSem.readU64_writeU64_same]
    rfl
  have hT : visTail (spscInit L m0) = 0 := by
    unfold visTail spscInit
    dsimp only
    rw [NobleMemSem.readU64_writeU64_same]
    rfl
  exact {
    hOrder := by
      have hD : deqCount (spscInit L m0) = 0 := rfl
      rw [hH, hT, hD]; exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
    hActiveForm := fun _ h => by cases h
    hBounded := by rw [hH]; exact Nat.zero_le L.cap
    hNoWrap := by change 0 < 2 ^ 64; decide
    hEnqLen := rfl
    hDeqPrefix := rfl
    hMainSlots := fun _ _ hLt => by rw [hT] at hLt; exact absurd hLt (Nat.not_lt_zero _)
    hProdSb := Or.inl (by
      rw [hT]
      dsimp only [spscInit]
      rw [canonicalProdWrites_neg L [] 0 0 (by omega)])
    hConsSb := by
      rw [hH]
      dsimp only [spscInit]
      rw [canonicalConsWrites_neg L 0 0 (by omega)]
  }

/-- Inductive preservation of `SpscTsoInv` under every single `TsoStep`. -/
theorem spscTsoInv_step {L : RingLayout} (hWf : WfLayout L) {s1 s2 : SpscTsoState L}
    (hInv : SpscTsoInv L s1) (hStep : TsoStep L s1 s2) :
    SpscTsoInv L s2 := by
  cases hStep with
  | prodPush payload hSpace hNoWrap =>
    have hReadH := prod_reads_visHead hWf hInv
    rw [hReadH] at hSpace
    have hProdSb' : ProdSbShape L
        { tso := tsoWrite (tsoWrite s1.tso .producer (L.slotAddr (s1.prodTail % L.cap)) payload)
                          .producer L.tailAddr (BitVec.ofNat 64 (s1.prodTail + 1))
          enqueued := s1.enqueued ++ [payload]
          dequeued := s1.dequeued
          prodTail := s1.prodTail + 1
          consHead := s1.consHead
          activeConsSlot := s1.activeConsSlot } := by
      cases hInv.hProdSb with
      | inl hEq =>
        left
        dsimp only [tsoWrite, visTail]
        simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        rw [hEq]
        exact (canonicalProdWrites_append_one L s1.enqueued (visTail s1) s1.prodTail payload
          hInv.hEnqLen hInv.hOrder.2.2).symm
      | inr hCase =>
        rcases hCase with ⟨hLt, hSlot, hEq⟩
        right
        refine ⟨by change visTail s1 < s1.prodTail + 1; omega, ?_, ?_⟩
        · dsimp only [tsoWrite, visTail]
          rw [getD_append_left _ _ _ (by rw [hInv.hEnqLen]; exact hLt)]
          exact hSlot
        · dsimp only [tsoWrite, visTail]
          simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
          rw [hEq, List.cons_append]
          congr 1
          exact (canonicalProdWrites_append_one L s1.enqueued (visTail s1 + 1) s1.prodTail payload
            hInv.hEnqLen (by omega)).symm
    exact {
      hOrder := ⟨hInv.hOrder.1, hInv.hOrder.2.1, by change visTail s1 ≤ s1.prodTail + 1; have := hInv.hOrder; omega⟩
      hActiveForm := hInv.hActiveForm
      hBounded := by change s1.prodTail + 1 - visHead s1 ≤ L.cap; omega
      hNoWrap := hNoWrap
      hEnqLen := by simp [hInv.hEnqLen]
      hDeqPrefix := by
        change s1.dequeued = (s1.enqueued ++ [payload]).take (deqCount s1)
        rw [List.take_append_of_le_length (by rw [hInv.hEnqLen]; have := hInv.hOrder; omega)]
        exact hInv.hDeqPrefix
      hMainSlots := fun k hCk hKv => by
        change deqCount s1 ≤ k at hCk
        change k < visTail s1 at hKv
        dsimp only [tsoWrite]
        rw [getD_append_left _ _ _ (by rw [hInv.hEnqLen]; have := hInv.hOrder; omega)]
        exact hInv.hMainSlots k hCk hKv
      hProdSb := hProdSb'
      hConsSb := by
        dsimp only [tsoWrite, visHead]
        have hNe : (CoreId.consumer == CoreId.producer) = false := by decide
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        exact hInv.hConsSb
    }
  | consAcquire hIdle hNonEmpty =>
    have hReadT := cons_reads_visTail hInv
    rw [hReadT] at hNonEmpty
    have hDC1 : deqCount s1 = s1.consHead := by simp [deqCount, hIdle]
    have hMod : s1.consHead % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
    have hMsgEq : tsoRead s1.tso .consumer (L.slotAddr (s1.consHead % L.cap)) =
        s1.enqueued.getD s1.consHead 0#64 := by
      rw [cons_reads_slot hWf hInv _ hMod]
      exact hInv.hMainSlots s1.consHead (by omega) hNonEmpty
    have hDeq' : s1.dequeued ++ [tsoRead s1.tso .consumer (L.slotAddr (s1.consHead % L.cap))] =
        s1.enqueued.take (s1.consHead + 1) := by
      rw [hMsgEq, hInv.hDeqPrefix, hDC1]
      have hLenLt : s1.consHead < s1.enqueued.length := by
        rw [hInv.hEnqLen]; have := hInv.hOrder; omega
      exact (take_append_one_eq hLenLt).symm
    exact {
      hOrder := by
        refine ⟨hInv.hOrder.1, ?_, hInv.hOrder.2.2⟩
        change s1.consHead + 1 ≤ visTail s1; omega
      hActiveForm := fun c hc => by simp at hc; exact hc.symm
      hBounded := hInv.hBounded
      hNoWrap := hInv.hNoWrap
      hEnqLen := hInv.hEnqLen
      hDeqPrefix := by change _ = s1.enqueued.take (s1.consHead + 1); exact hDeq'
      hMainSlots := fun k hCk hKv => by
        change s1.consHead + 1 ≤ k at hCk
        change k < visTail s1 at hKv
        exact hInv.hMainSlots k (by omega) hKv
      hProdSb := hInv.hProdSb
      hConsSb := hInv.hConsSb
    }
  | consLocalExec c mem' hActive hFrame =>
    have hCeq : c = s1.consHead := hInv.hActiveForm c hActive
    subst hCeq
    have hMod : s1.consHead % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
    have hCap := hWf.hCapBound
    have hVh' : visHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : SpscTsoState L) = visHead s1 := by
      unfold visHead
      have hEq := readU64_frame_cons_slot L hWf s1.tso.sharedMem mem' (s1.consHead % L.cap) hMod hFrame 0
        (by unfold RingLayout.ringBytes; omega) (Or.inl (by omega))
      simpa [RingLayout.headAddr, BitVec.add_zero] using congrArg BitVec.toNat hEq
    have hVt' : visTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : SpscTsoState L) = visTail s1 := by
      unfold visTail
      have hEq := readU64_frame_cons_slot L hWf s1.tso.sharedMem mem' (s1.consHead % L.cap) hMod hFrame 64
        (by unfold RingLayout.ringBytes; omega) (Or.inl (by omega))
      simpa [RingLayout.tailAddr] using congrArg BitVec.toNat hEq
    have hDC1 : deqCount s1 = s1.consHead + 1 := by simp [deqCount, hActive]
    exact {
      hOrder := by rw [hVh', hVt']; exact hInv.hOrder
      hActiveForm := hInv.hActiveForm
      hBounded := by rw [hVh']; exact hInv.hBounded
      hNoWrap := hInv.hNoWrap
      hEnqLen := hInv.hEnqLen
      hDeqPrefix := hInv.hDeqPrefix
      hMainSlots := fun k hCk hKv => by
        change deqCount s1 ≤ k at hCk
        rw [hVt'] at hKv
        have hKMod : k % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        have hModNe : s1.consHead % L.cap ≠ k % L.cap :=
          mod_ne_of_sub_lt (by omega) (by have := hInv.hOrder; have := hInv.hBounded; omega)
        have hSep : (128 + k % L.cap * 8) + 8 ≤ 128 + s1.consHead % L.cap * 8 ∨
                    (128 + s1.consHead % L.cap * 8) + 8 ≤ 128 + k % L.cap * 8 := by omega
        have hEq := readU64_frame_cons_slot L hWf s1.tso.sharedMem mem' (s1.consHead % L.cap) hMod hFrame
          (128 + k % L.cap * 8) (by unfold RingLayout.ringBytes; omega) hSep
        dsimp only [RingLayout.slotAddr] at hEq ⊢
        rw [hEq]
        exact hInv.hMainSlots k hCk hKv
      hProdSb := by
        unfold ProdSbShape
        rw [hVt']
        cases hInv.hProdSb with
        | inl hEq => left; exact hEq
        | inr hCase =>
          rcases hCase with ⟨hLt, hSlot, hEq⟩
          right
          refine ⟨hLt, ?_, hEq⟩
          have hVMod : visTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          have hModNe : s1.consHead % L.cap ≠ visTail s1 % L.cap :=
            mod_ne_of_sub_lt (by have := hInv.hOrder; omega) (by have := hInv.hOrder; have := hInv.hBounded; omega)
          have hSep : (128 + visTail s1 % L.cap * 8) + 8 ≤ 128 + s1.consHead % L.cap * 8 ∨
                      (128 + s1.consHead % L.cap * 8) + 8 ≤ 128 + visTail s1 % L.cap * 8 := by omega
          have hEqR := readU64_frame_cons_slot L hWf s1.tso.sharedMem mem' (s1.consHead % L.cap) hMod hFrame
            (128 + visTail s1 % L.cap * 8) (by unfold RingLayout.ringBytes; omega) hSep
          dsimp only [RingLayout.slotAddr] at hEqR ⊢
          rw [hEqR]
          exact hSlot
      hConsSb := by rw [hVh']; exact hInv.hConsSb
    }
  | consRelease c hActive =>
    have hDC1 : deqCount s1 = s1.consHead + 1 := by simp [deqCount, hActive]
    exact {
      hOrder := by
        have hOrd := hInv.hOrder
        refine ⟨by change visHead s1 ≤ s1.consHead + 1; omega,
                by change s1.consHead + 1 ≤ visTail s1; omega,
                hOrd.2.2⟩
      hActiveForm := fun _ h => by cases h
      hBounded := hInv.hBounded
      hNoWrap := hInv.hNoWrap
      hEnqLen := hInv.hEnqLen
      hDeqPrefix := by
        change s1.dequeued = s1.enqueued.take (s1.consHead + 1)
        rw [← hDC1]; exact hInv.hDeqPrefix
      hMainSlots := fun k hCk hKv => by
        change s1.consHead + 1 ≤ k at hCk
        change k < visTail s1 at hKv
        exact hInv.hMainSlots k (by omega) hKv
      hProdSb := by
        have hNe : (CoreId.producer == CoreId.consumer) = false := by decide
        cases hInv.hProdSb with
        | inl hEq =>
          left; dsimp only [tsoWrite, visTail]; simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq
        | inr hCase =>
          right
          rcases hCase with ⟨hLt, hSlot, hEq⟩
          exact ⟨hLt, hSlot, by dsimp only [tsoWrite, visTail]; simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq⟩
      hConsSb := by
        dsimp only [tsoWrite, visHead]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hInv.hConsSb]
        exact (canonicalConsWrites_append_one L (visHead s1) s1.consHead hInv.hOrder.1).symm
    }
  | prodLocalExec mem' hFrame =>
    have hCap := hWf.hCapBound
    have hVh' : visHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : SpscTsoState L) = visHead s1 := by
      unfold visHead
      have hEq := readU64_frame_disj_ring_off L hWf s1.tso.sharedMem mem' L.prodArena hWf.hProdNoW hWf.hDisjRP hFrame 0
        (by unfold RingLayout.ringBytes; omega)
      simpa [RingLayout.headAddr, BitVec.add_zero] using congrArg BitVec.toNat hEq
    have hVt' : visTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : SpscTsoState L) = visTail s1 := by
      unfold visTail
      have hEq := readU64_frame_disj_ring_off L hWf s1.tso.sharedMem mem' L.prodArena hWf.hProdNoW hWf.hDisjRP hFrame 64
        (by unfold RingLayout.ringBytes; omega)
      simpa [RingLayout.tailAddr] using congrArg BitVec.toNat hEq
    exact {
      hOrder := by rw [hVh', hVt']; exact hInv.hOrder
      hActiveForm := hInv.hActiveForm
      hBounded := by rw [hVh']; exact hInv.hBounded
      hNoWrap := hInv.hNoWrap
      hEnqLen := hInv.hEnqLen
      hDeqPrefix := hInv.hDeqPrefix
      hMainSlots := fun k hCk hKv => by
        rw [hVt'] at hKv
        have hKMod : k % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        have hEq := readU64_frame_disj_ring_off L hWf s1.tso.sharedMem mem' L.prodArena hWf.hProdNoW hWf.hDisjRP hFrame
          (128 + k % L.cap * 8) (by unfold RingLayout.ringBytes; omega)
        dsimp only [RingLayout.slotAddr] at hEq ⊢
        rw [hEq]
        exact hInv.hMainSlots k hCk hKv
      hProdSb := by
        unfold ProdSbShape
        rw [hVt']
        cases hInv.hProdSb with
        | inl hEq => left; exact hEq
        | inr hCase =>
          rcases hCase with ⟨hLt, hSlot, hEq⟩
          right
          refine ⟨hLt, ?_, hEq⟩
          have hVMod : visTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          have hEqR := readU64_frame_disj_ring_off L hWf s1.tso.sharedMem mem' L.prodArena hWf.hProdNoW hWf.hDisjRP hFrame
            (128 + visTail s1 % L.cap * 8) (by unfold RingLayout.ringBytes; omega)
          dsimp only [RingLayout.slotAddr] at hEqR ⊢
          rw [hEqR]
          exact hSlot
      hConsSb := by rw [hVh']; exact hInv.hConsSb
    }
  | drainProducer =>
    cases hInv.hProdSb with
    | inl hEq =>
      by_cases hLt : visTail s1 < s1.prodTail
      · have hUnfold : s1.tso.sb .producer =
            { addr := L.slotAddr (visTail s1 % L.cap), val := s1.enqueued.getD (visTail s1) 0#64 } ::
            { addr := L.tailAddr, val := BitVec.ofNat 64 (visTail s1 + 1) } ::
            canonicalProdWrites L s1.enqueued (visTail s1 + 1) s1.prodTail := by
          rw [hEq, canonicalProdWrites_pos L s1.enqueued (visTail s1) s1.prodTail hLt]
        have hVMod : visTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        have hVh' : visHead ({ s1 with tso := tsoDrain s1.tso .producer } : SpscTsoState L) = visHead s1 := by
          unfold visHead tsoDrain; rw [hUnfold]; dsimp only
          rw [readU64_writeU64_disjoint _ _ _ _ (by rw [Bool.and_comm]; exact head_disj_slot L hWf _ hVMod)]
        have hVt' : visTail ({ s1 with tso := tsoDrain s1.tso .producer } : SpscTsoState L) = visTail s1 := by
          unfold visTail tsoDrain; rw [hUnfold]; dsimp only
          rw [readU64_writeU64_disjoint _ _ _ _ (by rw [Bool.and_comm]; exact tail_disj_slot L hWf _ hVMod)]
        exact {
          hOrder := by rw [hVh', hVt']; exact hInv.hOrder
          hActiveForm := hInv.hActiveForm
          hBounded := by rw [hVh']; exact hInv.hBounded
          hNoWrap := hInv.hNoWrap
          hEnqLen := hInv.hEnqLen
          hDeqPrefix := hInv.hDeqPrefix
          hMainSlots := fun k hCk hKv => by
            change deqCount s1 ≤ k at hCk
            rw [hVt'] at hKv
            dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
            have hKMod : k % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            have hModNe : k % L.cap ≠ visTail s1 % L.cap :=
              mod_ne_of_sub_lt hKv (by have := deqCount_ge_consHead s1; have := hInv.hOrder; have := hInv.hBounded; omega)
            rw [readU64_writeU64_disjoint _ _ _ _ (slot_disj_slot L hWf _ _ hVMod hKMod (Ne.symm hModNe))]
            exact hInv.hMainSlots k hCk hKv
          hProdSb := Or.inr ⟨by rw [hVt']; exact hLt,
            by rw [hVt']; dsimp only [tsoDrain]; rw [hUnfold]; dsimp only; exact NobleMemSem.readU64_writeU64_same _ _ _,
            by rw [hVt']; dsimp only [tsoDrain]; rw [hUnfold]; simp⟩
          hConsSb := by
            rw [hVh']
            dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
            have hNe : (CoreId.consumer == CoreId.producer) = false := by decide
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]
            exact hInv.hConsSb
        }
      · have hEmpty : s1.tso.sb .producer = [] := by
          rw [hEq, canonicalProdWrites_neg L s1.enqueued (visTail s1) s1.prodTail hLt]
        have hId : tsoDrain s1.tso .producer = s1.tso := by unfold tsoDrain; rw [hEmpty]
        simpa [hId] using hInv
    | inr hCase =>
      rcases hCase with ⟨hLt, hSlot, hEq⟩
      have hVh' : visHead ({ s1 with tso := tsoDrain s1.tso .producer } : SpscTsoState L) = visHead s1 := by
        unfold visHead tsoDrain; rw [hEq]; dsimp only
        rw [readU64_writeU64_disjoint _ _ _ _ (by rw [Bool.and_comm]; exact head_disj_tail L)]
      have hVt' : visTail ({ s1 with tso := tsoDrain s1.tso .producer } : SpscTsoState L) = visTail s1 + 1 := by
        unfold visTail tsoDrain; rw [hEq]; dsimp only
        rw [NobleMemSem.readU64_writeU64_same]
        exact bv64_toNat_ofNat_lt (by have := hInv.hNoWrap; omega)
      exact {
        hOrder := by
          rw [hVh', hVt']
          have hDC : deqCount ({ s1 with tso := tsoDrain s1.tso .producer } : SpscTsoState L) = deqCount s1 := rfl
          rw [hDC]; dsimp only; have := hInv.hOrder; exact ⟨by omega, by omega, by omega⟩
        hActiveForm := hInv.hActiveForm
        hBounded := by rw [hVh']; exact hInv.hBounded
        hNoWrap := hInv.hNoWrap
        hEnqLen := hInv.hEnqLen
        hDeqPrefix := hInv.hDeqPrefix
        hMainSlots := fun k hCk hKv => by
          rw [hVt'] at hKv
          dsimp only [tsoDrain]; rw [hEq]; dsimp only
          have hKMod : k % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          rw [readU64_writeU64_disjoint _ _ _ _ (tail_disj_slot L hWf _ hKMod)]
          by_cases hEqK : k = visTail s1
          · subst hEqK; exact hSlot
          · exact hInv.hMainSlots k hCk (by omega)
        hProdSb := Or.inl (by rw [hVt']; dsimp only [tsoDrain]; rw [hEq]; simp)
        hConsSb := by
          rw [hVh']
          dsimp only [tsoDrain]; rw [hEq]; dsimp only
          have hNe : (CoreId.consumer == CoreId.producer) = false := by decide
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          exact hInv.hConsSb
      }
  | drainConsumer =>
    by_cases hLt : visHead s1 < s1.consHead
    · have hUnfold : s1.tso.sb .consumer =
          { addr := L.headAddr, val := BitVec.ofNat 64 (visHead s1 + 1) } ::
          canonicalConsWrites L (visHead s1 + 1) s1.consHead := by
        rw [hInv.hConsSb, canonicalConsWrites_pos L (visHead s1) s1.consHead hLt]
      have hVh' : visHead ({ s1 with tso := tsoDrain s1.tso .consumer } : SpscTsoState L) = visHead s1 + 1 := by
        unfold visHead tsoDrain; rw [hUnfold]; dsimp only
        rw [NobleMemSem.readU64_writeU64_same]
        exact bv64_toNat_ofNat_lt (by have := deqCount_ge_consHead s1; have := hInv.hOrder; have := hInv.hNoWrap; omega)
      have hVt' : visTail ({ s1 with tso := tsoDrain s1.tso .consumer } : SpscTsoState L) = visTail s1 := by
        unfold visTail tsoDrain; rw [hUnfold]; dsimp only
        rw [readU64_writeU64_disjoint _ _ _ _ (head_disj_tail L)]
      exact {
        hOrder := by
          rw [hVh', hVt']
          have hDC : deqCount ({ s1 with tso := tsoDrain s1.tso .consumer } : SpscTsoState L) = deqCount s1 := rfl
          rw [hDC]; dsimp only; have := hInv.hOrder; exact ⟨by omega, by omega, by omega⟩
        hActiveForm := hInv.hActiveForm
        hBounded := by rw [hVh']; dsimp only; have := hInv.hBounded; omega
        hNoWrap := hInv.hNoWrap
        hEnqLen := hInv.hEnqLen
        hDeqPrefix := hInv.hDeqPrefix
        hMainSlots := fun k hCk hKv => by
          rw [hVt'] at hKv
          dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
          have hKMod : k % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          rw [readU64_writeU64_disjoint _ _ _ _ (head_disj_slot L hWf _ hKMod)]
          exact hInv.hMainSlots k hCk hKv
        hProdSb := by
          unfold ProdSbShape
          rw [hVt']
          have hNe : (CoreId.producer == CoreId.consumer) = false := by decide
          cases hInv.hProdSb with
          | inl hEq =>
            left; dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq
          | inr hCase =>
            right
            rcases hCase with ⟨hLtP, hSlot, hEq⟩
            have hVMod : visTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            refine ⟨hLtP, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
              rw [readU64_writeU64_disjoint _ _ _ _ (head_disj_slot L hWf _ hVMod)]
              exact hSlot
            · dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
              simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq
        hConsSb := by
          rw [hVh']
          dsimp only [tsoDrain]; rw [hUnfold]; simp
      }
    · have hEmpty : s1.tso.sb .consumer = [] := by
        rw [hInv.hConsSb, canonicalConsWrites_neg L (visHead s1) s1.consHead hLt]
      have hId : tsoDrain s1.tso .consumer = s1.tso := by unfold tsoDrain; rw [hEmpty]
      simpa [hId] using hInv

/-- Multi-step preservation of `SpscTsoInv` over arbitrary interleaved multi-core TSO traces. -/
theorem spscTsoInv_steps {L : RingLayout} (hWf : WfLayout L) {s1 s2 : SpscTsoState L}
    (hInv : SpscTsoInv L s1) (hSteps : TsoSteps L s1 s2) :
    SpscTsoInv L s2 := by
  induction hSteps with
  | refl _ => exact hInv
  | step h1 _ ih => exact ih (spscTsoInv_step hWf hInv h1)

/-! ============================================================================
    SECTION 5: Flagship Multi-Core x86-64 TSO Theorems (Theorems 1–4)
    ============================================================================ -/

private theorem canonicalProdWrites_mem_spec (L : RingLayout) (enq : List (BitVec 64))
    (lo hi : Nat) (w : TsoWrite) (hw : w ∈ canonicalProdWrites L enq lo hi) :
    w.addr = L.tailAddr ∨ ∃ k, lo ≤ k ∧ k < hi ∧ w.addr = L.slotAddr (k % L.cap) := by
  by_cases h : lo < hi
  · rw [canonicalProdWrites_pos L enq lo hi h] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | hw'
    · exact Or.inr ⟨lo, Nat.le_refl _, h, rfl⟩
    · exact Or.inl rfl
    · rcases canonicalProdWrites_mem_spec L enq (lo + 1) hi w hw' with hT | ⟨k, hk1, hk2, hS⟩
      · exact Or.inl hT
      · exact Or.inr ⟨k, by omega, hk2, hS⟩
  · rw [canonicalProdWrites_neg L enq lo hi h] at hw; cases hw
termination_by hi - lo

private theorem canonicalConsWrites_mem_spec (L : RingLayout) (lo hi : Nat)
    (w : TsoWrite) (hw : w ∈ canonicalConsWrites L lo hi) :
    w.addr = L.headAddr := by
  by_cases h : lo < hi
  · rw [canonicalConsWrites_pos L lo hi h] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · rfl
    · exact canonicalConsWrites_mem_spec L (lo + 1) hi w hw'
  · rw [canonicalConsWrites_neg L lo hi h] at hw; cases hw
termination_by hi - lo

/-- **Theorem 1 (`smp_tso_ownership_disjoint_zero_data_race`)**:
For every reachable x86-64 TSO execution (`TsoSteps`):
1. **Exclusive Ownership Partition**: No slot `i` is ever simultaneously `producerOwned` and
   `consumerOwned` (each slot has a unique `SlotOwner`).
2. **Producer Never Writes `inFlight` / `consumerOwned` Slots**: Whenever Producer has space
   (`prodTail - tsoRead producer headAddr < cap`), its target slot `prodTail % cap` is strictly
   `.producerOwned`, and every write queued in Producer's store buffer targets ONLY `tailAddr`
   or slots `k ∈ [visTail, prodTail)` (never `headAddr`, never `consArena`, never any
   `consumerOwned` slot!).
3. **Consumer Never Writes `producerOwned` Slots**: Every write queued in Consumer's store
   buffer targets ONLY `headAddr` (never any `producerOwned` slot or `prodArena`), and any
   `activeConsSlot = some c` is strictly `.consumerOwned`. -/
theorem smp_tso_ownership_disjoint_zero_data_race
    (L : RingLayout) (hWf : WfLayout L) (m0 : Mem) (s : SpscTsoState L)
    (hReach : TsoSteps L (spscInit L m0) s) :
    (∀ i, ¬ (slotOwner L s i = .producerOwned ∧ slotOwner L s i = .consumerOwned)) ∧
    (s.prodTail - (tsoRead s.tso .producer L.headAddr).toNat < L.cap →
      slotOwner L s (s.prodTail % L.cap) = .producerOwned) ∧
    (∀ w ∈ s.tso.sb .producer,
      w.addr = L.tailAddr ∨
      ∃ k, visTail s ≤ k ∧ k < s.prodTail ∧ w.addr = L.slotAddr (k % L.cap) ∧
           slotOwner L s (k % L.cap) ≠ .consumerOwned) ∧
    (∀ w ∈ s.tso.sb .consumer, w.addr = L.headAddr) ∧
    (∀ c, s.activeConsSlot = some c → slotOwner L s (c % L.cap) = .consumerOwned) := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ⟨h1, h2⟩; rw [h1] at h2; cases h2
  · intro hSpace
    rw [prod_reads_visHead hWf hInv] at hSpace
    unfold slotOwner
    have hNotCons : ¬ ∃ idx, s.activeConsSlot = some idx ∧ idx % L.cap = s.prodTail % L.cap := by
      rintro ⟨idx, hAct, hModEq⟩
      have hIdxEq := hInv.hActiveForm idx hAct
      subst hIdxEq
      have hDC : deqCount s = s.consHead + 1 := by simp [deqCount, hAct]
      have hOrd := hInv.hOrder
      exact mod_ne_of_sub_lt (by omega) (by omega) hModEq
    have hNotInFlight : ¬ ∃ k, visHead s ≤ k ∧ k < s.prodTail ∧ k % L.cap = s.prodTail % L.cap := by
      rintro ⟨k, hGe, hLt, hModEq⟩
      exact mod_ne_of_sub_lt hLt (by omega) hModEq
    simp only [hNotCons, hNotInFlight, ↓reduceIte]
  · intro w hw
    have hSpec : w.addr = L.tailAddr ∨ ∃ k, visTail s ≤ k ∧ k < s.prodTail ∧ w.addr = L.slotAddr (k % L.cap) := by
      cases hInv.hProdSb with
      | inl hEq =>
        rw [hEq] at hw
        exact canonicalProdWrites_mem_spec L s.enqueued (visTail s) s.prodTail w hw
      | inr hCase =>
        rcases hCase with ⟨_, _, hEq⟩
        rw [hEq] at hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact Or.inl rfl
        · rcases canonicalProdWrites_mem_spec L s.enqueued (visTail s + 1) s.prodTail w hw' with hT | ⟨k, hk1, hk2, hS⟩
          · exact Or.inl hT
          · exact Or.inr ⟨k, by omega, hk2, hS⟩
    rcases hSpec with hT | ⟨k, hk1, hk2, hS⟩
    · exact Or.inl hT
    · refine Or.inr ⟨k, hk1, hk2, hS, ?_⟩
      unfold slotOwner
      have hNotCons : ¬ ∃ idx, s.activeConsSlot = some idx ∧ idx % L.cap = k % L.cap := by
        rintro ⟨idx, hAct, hModEq⟩
        have hIdxEq := hInv.hActiveForm idx hAct
        subst hIdxEq
        have hDC : deqCount s = s.consHead + 1 := by simp [deqCount, hAct]
        have hOrd := hInv.hOrder
        have hBnd := hInv.hBounded
        exact mod_ne_of_sub_lt (by omega) (by omega) hModEq
      simp only [hNotCons, ↓reduceIte]
      split <;> intro h <;> cases h
  · intro w hw
    rw [hInv.hConsSb] at hw
    exact canonicalConsWrites_mem_spec L (visHead s) s.consHead w hw
  · intro c hAct
    unfold slotOwner
    have hEx : ∃ idx, s.activeConsSlot = some idx ∧ idx % L.cap = c % L.cap := ⟨c, hAct, rfl⟩
    simp only [hEx, ↓reduceIte]

/-- **Theorem 2 (`smp_tso_fifo_release_acquire_visibility`)**:
x86-64 TSO FIFO Release/Acquire Visibility — ZERO `mfence` required!
In ANY reachable TSO state where Consumer observes `(tsoRead s.tso .consumer L.tailAddr).toNat ≥ k + 1`
(for any unconsumed index `deqCount s ≤ k`), the payload write to `L.slotAddr (k % L.cap)` MUST
already have drained to coherent `sharedMem` (FIFO store-buffer order), so Consumer's read of
`L.slotAddr (k % L.cap)` equals the EXACT written payload `s.enqueued.getD k 0#64`!
(Specializes immediately to `k = s.consHead` when `s.activeConsSlot = none`.) -/
theorem smp_tso_fifo_release_acquire_visibility
    (L : RingLayout) (hWf : WfLayout L) (m0 : Mem) (s : SpscTsoState L)
    (hReach : TsoSteps L (spscInit L m0) s)
    (k : Nat) (hUnconsumed : deqCount s ≤ k)
    (hObs : k + 1 ≤ (tsoRead s.tso .consumer L.tailAddr).toNat) :
    tsoRead s.tso .consumer (L.slotAddr (k % L.cap)) = s.enqueued.getD k 0#64 ∧
    readU64 s.tso.sharedMem (L.slotAddr (k % L.cap)) = s.enqueued.getD k 0#64 := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  rw [cons_reads_visTail hInv] at hObs
  have hMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
  have hMem := hInv.hMainSlots k hUnconsumed (by omega)
  rw [cons_reads_slot hWf hInv (k % L.cap) hMod]
  exact ⟨hMem, hMem⟩

/-- **Theorem 3 (`smp_tso_fifo_conservation_and_bounded_capacity`)**:
For every reachable x86-64 TSO execution:
1. Bounded capacity: `s.consHead ≤ s.prodTail ∧ s.prodTail - s.consHead ≤ L.cap`
   (and `s.prodTail - visHead s ≤ L.cap`).
2. Strict FIFO value conservation: `s.dequeued = s.enqueued.take (deqCount s)`
   (when `s.activeConsSlot = none`, `s.dequeued = s.enqueued.take s.consHead`).
3. Full ring fails closed: if `s.prodTail - (tsoRead s.tso .producer L.headAddr).toNat = L.cap`,
   no `prodPush` guard (`< L.cap`) can fire.
4. Empty ring fails closed: if `s.consHead = (tsoRead s.tso .consumer L.tailAddr).toNat`,
   no `consAcquire` guard (`consHead < tail`) can fire. -/
theorem smp_tso_fifo_conservation_and_bounded_capacity
    (L : RingLayout) (hWf : WfLayout L) (m0 : Mem) (s : SpscTsoState L)
    (hReach : TsoSteps L (spscInit L m0) s) :
    (s.consHead ≤ s.prodTail ∧ s.prodTail - s.consHead ≤ L.cap ∧ s.prodTail - visHead s ≤ L.cap) ∧
    (s.dequeued = s.enqueued.take (deqCount s)) ∧
    (s.prodTail - (tsoRead s.tso .producer L.headAddr).toNat = L.cap →
      ¬ (s.prodTail - (tsoRead s.tso .producer L.headAddr).toNat < L.cap)) ∧
    (s.consHead = (tsoRead s.tso .consumer L.tailAddr).toNat →
      ¬ (s.consHead < (tsoRead s.tso .consumer L.tailAddr).toNat)) := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  have hDC := deqCount_ge_consHead s
  have hOrd := hInv.hOrder
  have hBnd := hInv.hBounded
  exact ⟨⟨by omega, by omega, hBnd⟩, hInv.hDeqPrefix, fun h => by omega, fun h => by omega⟩

/-! ### Theorem 4: Sequential Lift / Compositionality with `X86_64StoreWorldSem` -/

/-- A Producer-side concurrent action (`prodPush`, `prodLocalExec`, or `drainProducer`). -/
inductive ProducerOnlyStep (L : RingLayout) : SpscTsoState L → SpscTsoState L → Prop where
  | prodPush (s : SpscTsoState L) (payload : BitVec 64)
      (hSpace : s.prodTail - (tsoRead s.tso .producer L.headAddr).toNat < L.cap)
      (hNoWrap : s.prodTail + 1 < 2 ^ 64) :
      ProducerOnlyStep L s {
        tso := tsoWrite (tsoWrite s.tso .producer (L.slotAddr (s.prodTail % L.cap)) payload)
                        .producer L.tailAddr (BitVec.ofNat 64 (s.prodTail + 1))
        enqueued := s.enqueued ++ [payload]
        dequeued := s.dequeued
        prodTail := s.prodTail + 1
        consHead := s.consHead
        activeConsSlot := s.activeConsSlot
      }
  | prodLocalExec (s : SpscTsoState L) (mem' : Mem)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.prodArena]) :
      ProducerOnlyStep L s { s with tso := { s.tso with sharedMem := mem' } }
  | drainProducer (s : SpscTsoState L) :
      ProducerOnlyStep L s { s with tso := tsoDrain s.tso .producer }

/-- Any `ProducerOnlyStep` is a valid `TsoStep`. -/
theorem ProducerOnlyStep.toTsoStep {L : RingLayout} {s1 s2 : SpscTsoState L}
    (h : ProducerOnlyStep L s1 s2) : TsoStep L s1 s2 := by
  cases h with
  | prodPush p hS hN => exact TsoStep.prodPush s1 p hS hN
  | prodLocalExec m' hF => exact TsoStep.prodLocalExec s1 m' hF
  | drainProducer => exact TsoStep.drainProducer s1

/-- Multi-step concurrent Producer-only trace. -/
inductive ProducerOnlySteps (L : RingLayout) : SpscTsoState L → SpscTsoState L → Prop where
  | refl (s : SpscTsoState L) : ProducerOnlySteps L s s
  | step {s1 s2 s3 : SpscTsoState L} :
      ProducerOnlyStep L s1 s2 → ProducerOnlySteps L s2 s3 → ProducerOnlySteps L s1 s3

/-- Single-step Zero Producer Interference: while Consumer owns `activeConsSlot = some c`,
NO Producer push, Producer local execution, or Producer TSO store-buffer drain can alter
ANY byte inside `L.consArena` OR `L.slotRange (c % L.cap)`! -/
private theorem producer_step_zero_interference_cons
    (L : RingLayout) (hWf : WfLayout L) {s1 s2 : SpscTsoState L}
    (hInv : SpscTsoInv L s1) (c : Nat) (hActive : s1.activeConsSlot = some c)
    (hStep : ProducerOnlyStep L s1 s2) :
    s2.activeConsSlot = some c ∧
    (∀ a, inRange a L.consArena ∨ inRange a (L.slotRange (c % L.cap)) →
      s2.tso.sharedMem a = s1.tso.sharedMem a) := by
  have hCeq := hInv.hActiveForm c hActive
  subst hCeq
  have hMod : s1.consHead % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
  have hCap := hWf.hCapBound
  cases hStep with
  | prodPush _ _ _ =>
    exact ⟨hActive, fun _ _ => rfl⟩
  | prodLocalExec mem' hFrame =>
    refine ⟨hActive, fun a ha => hFrame a ?_⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    rcases ha with hInCons | hInSlot
    · exact not_inRange_of_disj a L.consArena L.prodArena hWf.hConsNoW hWf.hProdNoW
        (by
          have h := hWf.hDisjPC
          unfold rangesDisjointB at h ⊢
          simp only [Bool.or_eq_true] at h ⊢
          rcases h with ((h1 | h2) | h3) | h4
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inl (Or.inl h2))
          · exact Or.inr h3
          · exact Or.inl (Or.inr h4))
        hInCons
    · have hInRing : inRange a L.ringRange := by
        -- every byte in slotRange (consHead % cap) is in ringRange
        simp only [RingLayout.slotRange, RingLayout.slotAddr, inRange, inRangeB, BitVec.ult] at hInSlot
        have hk : (a - (L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8))).toNat < 8 := by
          simpa [BitVec.toNat_ofNat] using hInSlot
        have hEqA : a = L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8) +
            BitVec.ofNat 64 (a - (L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8))).toNat := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := a.isLt; have := L.ringBase.isLt; omega
        rw [hEqA]
        exact inRange_base_off_of_ring L hWf (128 + s1.consHead % L.cap * 8)
          (by unfold RingLayout.ringBytes; omega) _ hk
      exact not_inRange_of_disj a L.ringRange L.prodArena hWf.hRingNoW hWf.hProdNoW hWf.hDisjRP hInRing
  | drainProducer =>
    refine ⟨hActive, fun a ha => ?_⟩
    cases hInv.hProdSb with
    | inl hEq =>
      by_cases hLt : visTail s1 < s1.prodTail
      · have hUnfold : s1.tso.sb .producer =
            { addr := L.slotAddr (visTail s1 % L.cap), val := s1.enqueued.getD (visTail s1) 0#64 } ::
            { addr := L.tailAddr, val := BitVec.ofNat 64 (visTail s1 + 1) } ::
            canonicalProdWrites L s1.enqueued (visTail s1 + 1) s1.prodTail := by
          rw [hEq, canonicalProdWrites_pos L s1.enqueued (visTail s1) s1.prodTail hLt]
        dsimp only [tsoDrain]; rw [hUnfold]; dsimp only
        apply writeU64_outside_byte
        have hVMod : visTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        rcases ha with hInCons | hInSlot
        · intro hInV
          have hInRing : inRange a L.ringRange := by
            simp only [RingLayout.slotAddr, inRange, inRangeB, BitVec.ult] at hInV
            have hk : (a - (L.ringBase + BitVec.ofNat 64 (128 + visTail s1 % L.cap * 8))).toNat < 8 := by
              simpa [BitVec.toNat_ofNat] using hInV
            have hEqA : a = L.ringBase + BitVec.ofNat 64 (128 + visTail s1 % L.cap * 8) +
                BitVec.ofNat 64 (a - (L.ringBase + BitVec.ofNat 64 (128 + visTail s1 % L.cap * 8))).toNat := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
              have := a.isLt; have := L.ringBase.isLt; omega
            rw [hEqA]
            exact inRange_base_off_of_ring L hWf (128 + visTail s1 % L.cap * 8)
              (by unfold RingLayout.ringBytes; omega) _ hk
          exact not_inRange_of_disj a L.ringRange L.consArena hWf.hRingNoW hWf.hConsNoW hWf.hDisjRC hInRing hInCons
        · have hDC : deqCount s1 = s1.consHead + 1 := by simp [deqCount, hActive]
          have hModNe : s1.consHead % L.cap ≠ visTail s1 % L.cap :=
            mod_ne_of_sub_lt (by have := hInv.hOrder; omega) (by have := hInv.hOrder; have := hInv.hBounded; omega)
          simp only [RingLayout.slotRange, RingLayout.slotAddr, inRange, inRangeB, BitVec.ult] at hInSlot
          have hk : (a - (L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8))).toNat < 8 := by
            simpa [BitVec.toNat_ofNat] using hInSlot
          have hEqA : a = L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8) +
              BitVec.ofNat 64 (a - (L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8))).toNat := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            have := a.isLt; have := L.ringBase.isLt; omega
          rw [hEqA]
          exact not_inRange_slot_of_disj_off L hWf (128 + s1.consHead % L.cap * 8) (128 + visTail s1 % L.cap * 8)
            (by unfold RingLayout.ringBytes; omega) (by unfold RingLayout.ringBytes; omega)
            (by omega) _ hk
      · have hEmpty : s1.tso.sb .producer = [] := by
          rw [hEq, canonicalProdWrites_neg L s1.enqueued (visTail s1) s1.prodTail hLt]
        dsimp only [tsoDrain]; rw [hEmpty]
    | inr hCase =>
      rcases hCase with ⟨_, _, hEq⟩
      dsimp only [tsoDrain]; rw [hEq]; dsimp only
      apply writeU64_outside_byte
      rcases ha with hInCons | hInSlot
      · intro hInT
        have hInRing : inRange a L.ringRange := by
          simp only [RingLayout.tailAddr, inRange, inRangeB, BitVec.ult] at hInT
          have hk : (a - (L.ringBase + 64#64)).toNat < 8 := by simpa [BitVec.toNat_ofNat] using hInT
          have hEqA : a = L.ringBase + BitVec.ofNat 64 64 + BitVec.ofNat 64 (a - (L.ringBase + 64#64)).toNat := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            have := a.isLt; have := L.ringBase.isLt; omega
          rw [hEqA]
          exact inRange_base_off_of_ring L hWf 64 (by unfold RingLayout.ringBytes; omega) _ hk
        exact not_inRange_of_disj a L.ringRange L.consArena hWf.hRingNoW hWf.hConsNoW hWf.hDisjRC hInRing hInCons
      · simp only [RingLayout.slotRange, RingLayout.slotAddr, inRange, inRangeB, BitVec.ult] at hInSlot
        have hk : (a - (L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8))).toNat < 8 := by
          simpa [BitVec.toNat_ofNat] using hInSlot
        have hEqA : a = L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8) +
            BitVec.ofNat 64 (a - (L.ringBase + BitVec.ofNat 64 (128 + s1.consHead % L.cap * 8))).toNat := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := a.isLt; have := L.ringBase.isLt; omega
        rw [hEqA]
        exact not_inRange_slot_of_disj_off L hWf (128 + s1.consHead % L.cap * 8) 64
          (by unfold RingLayout.ringBytes; omega) (by unfold RingLayout.ringBytes; omega)
          (Or.inr (by omega)) _ hk

/-- Multi-step Zero Producer Interference on `consArena` + `.consumerOwned` slot. -/
theorem producer_steps_zero_interference_cons
    (L : RingLayout) (hWf : WfLayout L) {s1 s2 : SpscTsoState L}
    (hInv : SpscTsoInv L s1) (c : Nat) (hActive : s1.activeConsSlot = some c)
    (hSteps : ProducerOnlySteps L s1 s2) :
    s2.activeConsSlot = some c ∧
    SpscTsoInv L s2 ∧
    (∀ a, inRange a L.consArena ∨ inRange a (L.slotRange (c % L.cap)) →
      s2.tso.sharedMem a = s1.tso.sharedMem a) := by
  induction hSteps with
  | refl _ => exact ⟨hActive, hInv, fun _ _ => rfl⟩
  | @step sa sb sc h1 hRest ih =>
    have hInvB := spscTsoInv_step hWf hInv h1.toTsoStep
    have ⟨hActB, hEqB⟩ := producer_step_zero_interference_cons L hWf hInv c hActive h1
    have ⟨hActC, hInvC, hEqC⟩ := ih hInvB hActB
    exact ⟨hActC, hInvC, fun a ha => (hEqC a ha).trans (hEqB a ha)⟩

/-- **Theorem 4 (`smp_tso_sequential_storeworld_lift`)**:
Compositionality with `X86_64StoreWorldSem`!
Given ANY reachable multi-core x86-64 TSO state `s` where Consumer holds `activeConsSlot = some c`
(so slot `c % L.cap` is `.consumerOwned`) and ANY validated, memory-safe `X86_64StoreWorldSem`
kernel `(prog, chunks, entryPre)` whose writable domain is `[L.consArena, L.slotRange (c % L.cap)]`:
1. Any interleaved concurrent Producer trace `ProducerOnlySteps L s s'` leaves EVERY byte of
   `L.consArena` and `L.slotRange (c % L.cap)` completely unchanged (`0` concurrent interference).
2. Executing the real x86-64 machine bytes `chunks.flatten` on `s'.tso.sharedMem` (over arbitrary
   `stackMem0` and universal `havoc`) terminates with exact sequential `(post.rax, post.mem)` matching
   `evalStoreWorldProg prog []`, preserves all 6 SysV callee-saved registers, AND installing
   `post.mem` as a `TsoStep.consLocalExec` transition preserves `SpscTsoInv L` completely! -/
theorem smp_tso_sequential_storeworld_lift
    (L : RingLayout) (hWf : WfLayout L) (m0 : Mem) (s s' : SpscTsoState L) (c : Nat)
    (hReach : TsoSteps L (spscInit L m0) s)
    (hActive : s.activeConsSlot = some c)
    (hProdRun : ProducerOnlySteps L s s')
    (prog : StoreWorldProg) (chunks : List (List UInt8)) (entryPre : StoreWorldEntryPre)
    (hVal : validateStoreWorldLinked prog [] chunks chunks = true)
    (hSafe : checkStoreWorldSafe prog [] entryPre = true)
    (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem)
    (hMemInit : init.mem0 = s'.tso.sharedMem)
    (hAlign : init.rsp0.toNat % 16 = 8)
    (hStack : swStaticStackBound prog [] ≤ stackLimit)
    (hDisj : StackMemDisjoint init.rsp0 stackLimit init.readable [L.consArena, L.slotRange (c % L.cap)])
    (hPre : SWEntryPreSat entryPre init [L.consArena, L.slotRange (c % L.cap)]) :
    (∀ a, inRange a L.consArena ∨ inRange a (L.slotRange (c % L.cap)) →
      s'.tso.sharedMem a = s.tso.sharedMem a) ∧
    (∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked chunks.flatten [] havoc steps
          (initCallLinkState init [L.consArena, L.slotRange (c % L.cap)] stackLimit stackMem0) post ∧
        post.halted = true ∧
        post.rax = (evalStoreWorldProg prog [] init.rdi init.rsi init.rdx init.rcx s'.tso.sharedMem).1 ∧
        (∀ a, post.mem a = (evalStoreWorldProg prog [] init.rdi init.rsi init.rdx init.rcx s'.tso.sharedMem).2 a) ∧
        TsoStep L s' { s' with tso := { s'.tso with sharedMem := post.mem } } ∧
        SpscTsoInv L { s' with tso := { s'.tso with sharedMem := post.mem } }) := by
  have hInvS := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  have ⟨hActS', hInvS', hZeroInt⟩ := producer_steps_zero_interference_cons L hWf hInvS c hActive hProdRun
  refine ⟨hZeroInt, ?_⟩
  intro havoc
  have hSafeSem := checkStoreWorldSafe_sound prog [] entryPre hSafe init
    [L.consArena, L.slotRange (c % L.cap)] hPre
  have hExec := validateStoreWorldLinked_sound prog [] chunks chunks hVal (fun _ h => by cases h)
    init [L.consArena, L.slotRange (c % L.cap)] stackLimit stackMem0 hAlign hStack hDisj hSafeSem havoc
  rcases hExec with ⟨steps, post, hRun, _, hHalt, hRax, hMem, hFrame, _, _, _, _, _, _, _, _, _⟩
  rw [hMemInit] at hRax hMem hFrame
  have hTso : TsoStep L s' { s' with tso := { s'.tso with sharedMem := post.mem } } :=
    TsoStep.consLocalExec s' c post.mem hActS' hFrame
  exact ⟨steps, post, hRun, hHalt, hRax, hMem, hTso, spscTsoInv_step hWf hInvS' hTso⟩

/-- Concrete well-formed 256-slot share-nothing layout matching `smp_tso_spsc_handoff_exec`
(2176 B ring at `0x10000`, 4 KiB Producer arena at `0x20000`, 4 KiB Consumer arena at `0x30000`). -/
def concreteSpscLayout : RingLayout where
  ringBase  := 0x0000000000010000#64
  capPow    := 8
  prodArena := (0x0000000000020000#64, 4096#64)
  consArena := (0x0000000000030000#64, 4096#64)

/-- Constructive `NobleNonVacuous` witness proving `WfLayout` is inhabited by our exact
256-slot SPSC ring + disjoint dual-core arena configuration. -/
theorem smp_tso_layout_nonvacuous : NobleNonVacuous WfLayout :=
  noble_nonvacuous_of_witness concreteSpscLayout
    { hCapPos   := by decide
      hCapBound := by decide
      hRingNoW  := by decide
      hProdNoW  := by decide
      hConsNoW  := by decide
      hDisjRP   := by decide
      hDisjRC   := by decide
      hDisjPC   := by decide }

end NobleSmpTsoSpscE2E
