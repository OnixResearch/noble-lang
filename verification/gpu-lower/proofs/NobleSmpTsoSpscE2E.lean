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
      - Theorem 4 (`smp_tso_sequential_storeworld_lift` +
          `tso_buffered_local_writes_equiv_and_safe_drain`):
          Compositionality with `X86_64StoreWorldSem` — once a slot transitions to `consumerOwned`,
          any concurrent sequence of Producer pushes/drains/local writes leaves the Consumer's
          owned slot + `consArena` byte-for-byte untouched, and any verified `X86_64StoreWorldSem`
          kernel executing on `consArena` + the `consumerOwned` slot preserves `SpscTsoInv` with
          exact sequential `(post.rax, post.mem)` semantics (and symmetrically for Producer on
          `prodArena`), plus an explicit TSO-buffer-equivalence theorem proving buffered local
          arena writes queued in `s.tso.sb` are invisible to the remote core and drain FIFO to the
          exact same coherent `sharedMem` state.
      - Theorem 5 (`smp_tso_spsc_sw_pcc_sound` + `smp_tso_spsc_sw_pcc_sound_nonvacuous` +
          instruction-derived `ExecStoreWorldLogged` machine-code-to-TSO store-order bridges):
          Verbatim 1,002-byte x86-64 machine-byte proof for `smp_tso_spsc_handoff_exec`
          (`op=0` try_push, `op=1` try_pop, `-11` full/empty fail-closed, `-22` invalid op,
          31 slots, 256 B frame, 264 B static stack, 0 callees) over arbitrary `(stackMem0 : Mem)`
          and universal `havoc`, proving instruction-derived x86-64 store order (decoded
          `48 89 04 0f` payload store strictly precedes tail publish; payload load strictly
          precedes head publish), `sbLookupNewest = some v` store-buffer forwarding for `tsoRead`,
          and direct machine-trace-to-`TsoStep` refinement.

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

/-! ### Machine-Instruction Store-Order Bridge (`ExecStoreWorldLogged` over `smpSpscChunks`)
Connects the verbatim 1,002-byte x86-64 machine code (`smpSpscChunks.flatten`) decoded via
`X86_64StoreWorldSem.decodeStoreWorldAt` and executed via `StepStoreWorldNonCall` directly to
`execSwStoreTrace` (proving every executed `48 89 04 0f` `movq %rax, (%rdi,%rcx)` machine store
occurs in the exact program order `(payload, then tail)` / `(out, then head)` with zero gap
between machine execution and AST store trace). -/

/-- Single-step x86-64 machine store event extracted directly from `decodeStoreWorldAt`:
records `(st.rdi + st.rcx, st.rax)` iff the decoded machine instruction at `st.pc` is a
64-bit RAM store (`storeMem .u64`, machine bytes `48 89 04 0f`), and `[]` otherwise. -/
def stepMachineStoreEvents (code : List UInt8) (st : CallLinkState) :
    List (BitVec 64 × BitVec 64) :=
  match decodeStoreWorldAt code st.pc with
  | some (.storeMem .u64, _) => [(st.rdi + st.rcx, st.rax)]
  | _ => []

/-- Instruction-derived x86-64 machine-execution trace relation (`ExecStoreWorldLogged`):
executes verbatim `StepStoreWorldNonCall code` steps on raw machine bytes `code` and records
every executed 64-bit RAM store `(addr, val)` in strict x86-64 program execution order. -/
inductive ExecStoreWorldLogged (code : List UInt8) :
    Nat → List (BitVec 64 × BitVec 64) → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecStoreWorldLogged code 0 [] st st
  | step {n : Nat} {log : List (BitVec 64 × BitVec 64)} {s0 s1 s2 : CallLinkState}
      (h1 : StepStoreWorldNonCall code s0 s1)
      (h2 : ExecStoreWorldLogged code n log s1 s2) :
      ExecStoreWorldLogged code (n + 1) (stepMachineStoreEvents code s0 ++ log) s0 s2

theorem ExecStoreWorldLogged.trans {code : List UInt8} {n1 n2 : Nat}
    {l1 l2 : List (BitVec 64 × BitVec 64)} {s0 s1 s2 : CallLinkState}
    (h1 : ExecStoreWorldLogged code n1 l1 s0 s1)
    (h2 : ExecStoreWorldLogged code n2 l2 s1 s2) :
    ExecStoreWorldLogged code (n1 + n2) (l1 ++ l2) s0 s2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hs _ ih =>
    have htr := ih h2
    rw [Nat.add_right_comm, List.append_assoc]
    exact .step hs htr

theorem ExecStoreWorldLogged.single {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) :
    ExecStoreWorldLogged code 1 (stepMachineStoreEvents code s0) s0 s1 := by
  simpa using ExecStoreWorldLogged.step h (.zero s1)

theorem ExecStoreWorldLogged.toExecStoreWorldLinked {code : List UInt8}
    (havoc : Nat → CallerSavedHavoc) {n : Nat} {log : List (BitVec 64 × BitVec 64)}
    {s0 s1 : CallLinkState} (h : ExecStoreWorldLogged code n log s0 s1) :
    ExecStoreWorldLinked code [] havoc n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih => exact .step (.callerInstr hs) ih

theorem ExecStoreWorldLinked_nil_to_logged {code : List UInt8}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (h : ExecStoreWorldLinked code [] havoc n s0 s1) :
    ∃ log, ExecStoreWorldLogged code n log s0 s1 := by
  induction h with
  | zero st => exact ⟨[], .zero st⟩
  | step h1 _ ih =>
    cases h1 with
    | callerInstr hs =>
      rcases ih with ⟨log, hlog⟩
      exact ⟨stepMachineStoreEvents code _ ++ log, .step hs hlog⟩
    | concreteCall _ _ _ hmem => cases hmem

private theorem stepStoreWorldNonCall_halted_false {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) : s0.halted = false := by
  cases h <;> assumption

private theorem stepStoreWorldNonCall_det {code : List UInt8} {s0 s1 s2 : CallLinkState}
    (h1 : StepStoreWorldNonCall code s0 s1) (h2 : StepStoreWorldNonCall code s0 s2) :
    s1 = s2 := by
  cases h1 <;> cases h2 <;> simp_all <;> omega

theorem execStoreWorldLogged_unique_halted {code : List UInt8}
    {n1 n2 : Nat} {l1 l2 : List (BitVec 64 × BitVec 64)} {s0 p1 p2 : CallLinkState}
    (h1 : ExecStoreWorldLogged code n1 l1 s0 p1) (hh1 : p1.halted = true)
    (h2 : ExecStoreWorldLogged code n2 l2 s0 p2) (hh2 : p2.halted = true) :
    n1 = n2 ∧ l1 = l2 ∧ p1 = p2 := by
  induction h1 generalizing n2 l2 with
  | zero st =>
    cases h2 with
    | zero _ => exact ⟨rfl, rfl, rfl⟩
    | step hs _ =>
      have hf := stepStoreWorldNonCall_halted_false hs
      rw [hh1] at hf; cases hf
  | step hs1 _ ih =>
    cases h2 with
    | zero _ =>
      have hf := stepStoreWorldNonCall_halted_false hs1
      rw [hh2] at hf; cases hf
    | step hs2 hrest2 =>
      have hEq := stepStoreWorldNonCall_det hs1 hs2
      subst hEq
      rcases ih hh1 hrest2 with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

/-- Predicate identifying the callee-free, loop-free u64 RAM `StoreWorldStmt` fragment
used by `smp_tso_spsc_handoff_exec`. -/
private def swStmtSimpleLogged : StoreWorldStmt → Bool
  | .nop => true
  | .setConst _ _ => true
  | .copy _ _ => true
  | .binOp .add _ _ _ | .binOp .sub _ _ _ | .binOp .band _ _ _
  | .binOp .shl _ _ _ | .binOp .eq _ _ _ | .binOp .ult _ _ _ => true
  | .load .ram .u64 _ _ _ => true
  | .store .ram .u64 _ _ _ => true
  | .ifNz _ t e => swStmtSimpleLogged t && swStmtSimpleLogged e
  | .pair s1 s2 => swStmtSimpleLogged s1 && swStmtSimpleLogged s2
  | _ => false

private theorem smpSpsc_simple_logged : swStmtSimpleLogged smpSpscProg.body = true := rfl

private theorem smpSpsc_validate_prog :
    validateStoreWorldProg smpSpscProg [] smpSpscChunks = true := rfl

private structure LocalCursor (code : List UInt8) (cur : List UInt8)
    (rest : List (List UInt8)) (pc : Nat) : Prop where
  hdrop : code.drop pc = cur ++ rest.flatten
  hle   : pc ≤ code.length

private theorem local_popFromRest_sound (rest : List (List UInt8)) (b : UInt8)
    (bs : List UInt8) (rs : List (List UInt8))
    (h : popFromRest rest = .some b bs rs) :
    rest.flatten = b :: (bs ++ rs.flatten) := by
  induction rest with
  | nil => simp [popFromRest] at h
  | cons c r ih =>
    cases c with
    | nil => simpa [popFromRest] using ih h
    | cons x xs =>
      simp only [popFromRest, PopRes.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp

private theorem local_consumeBytes_sound (expected : List UInt8) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur cur' rest rest' h
    simp only [consumeBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons e es ih =>
    intro cur cur' rest rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases heq : (b == e) with
      | false => rw [heq] at h; cases h
      | true =>
        rw [heq] at h; have hbe : b = e := eq_of_beq heq; subst hbe
        simpa [List.cons_append] using ih bs cur' rest rest' h
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases heq : (b == e) with
        | false => rw [heq] at h; cases h
        | true =>
          rw [heq] at h; have hbe : b = e := eq_of_beq heq; subst hbe
          have hflat := local_popFromRest_sound rest b bs rs hp
          simpa [hflat, List.cons_append] using ih bs cur' rs rest' h

private theorem local_consumeBytesAt_sound {code : List UInt8}
    {expected cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    (hm : LocalCursor code cur rest pc)
    (h : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧
    LocalCursor code cur' rest' pc' ∧
    pc' = pc + expected.length ∧
    pc' < 2 ^ 31 := by
  unfold consumeBytesAt at h
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h; dsimp only at h
    split at h
    · rename_i hlt
      injection h with hc1 hr1 hpc
      subst hc1; subst hr1
      have hflat := local_consumeBytes_sound expected cur c1 rest r1 hc
      have hdrop_eq : code.drop pc = expected ++ (c1 ++ r1.flatten) := by rw [hm.hdrop, hflat]
      have hdrop' : code.drop (pc + expected.length) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop expected.length) hdrop_eq
        rw [List.drop_drop, List.drop_left] at hd; exact hd
      have hle' : pc + expected.length ≤ code.length := by
        have hlen := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append] at hlen
        have := hm.hle; omega
      refine ⟨?_, ⟨by rw [← hpc]; exact hdrop', by omega⟩, hpc.symm, by omega⟩
      unfold hasBytesAt; rw [hdrop_eq, hdrop']
    · cases h

private theorem decode_loadSlot {code : List UInt8} {pc s : Nat} {r : SlotReg}
    (hs : 8 * s < 2 ^ 32) (hb : hasBytesAt code pc (loadSlotBytes r s)) :
    decodeStoreWorldAt code pc = some (.base (.loadSlot r (8 * s)), 8) := by
  unfold hasBytesAt at hb
  have hle := leBytesToU32_u32le (8 * s) hs
  have hnat : (leBytesToU32
      (UInt8.ofNat (8 * s % 256))
      (UInt8.ofNat (8 * s / 256 % 256))
      (UInt8.ofNat (8 * s / 65536 % 256))
      (UInt8.ofNat (8 * s / 16777216 % 256))).toNat = 8 * s := by
    rw [hle]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;>
    simp only [decodeStoreWorldAt, hb, loadSlotBytes, u32le, List.cons_append, List.nil_append,
               decodeStoreWorldBytes] <;>
    exact congrArg (fun n => some (StoreWorldInstr.base (CallLinkInstr.loadSlot _ n), 8)) hnat

private theorem decode_storeSlot {code : List UInt8} {pc s : Nat} {r : SlotReg}
    (hs : 8 * s < 2 ^ 32) (hb : hasBytesAt code pc (storeSlotBytes r s)) :
    decodeStoreWorldAt code pc = some (.base (.storeSlot r (8 * s)), 8) := by
  unfold hasBytesAt at hb
  have hle := leBytesToU32_u32le (8 * s) hs
  have hnat : (leBytesToU32
      (UInt8.ofNat (8 * s % 256))
      (UInt8.ofNat (8 * s / 256 % 256))
      (UInt8.ofNat (8 * s / 65536 % 256))
      (UInt8.ofNat (8 * s / 16777216 % 256))).toNat = 8 * s := by
    rw [hle]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;>
    simp only [decodeStoreWorldAt, hb, storeSlotBytes, u32le, List.cons_append, List.nil_append,
               decodeStoreWorldBytes] <;>
    exact congrArg (fun n => some (StoreWorldInstr.base (CallLinkInstr.storeSlot _ n), 8)) hnat

private theorem decode_movabs {code : List UInt8} {pc : Nat} {imm : BitVec 64}
    (hb : hasBytesAt code pc ([0x48, 0xb8] ++ u64le imm)) :
    decodeStoreWorldAt code pc = some (.base (.movabsRax imm), 10) := by
  unfold hasBytesAt at hb
  simp only [decodeStoreWorldAt, hb, u64le, List.cons_append, List.nil_append, decodeStoreWorldBytes]
  exact congrArg (fun v => some (StoreWorldInstr.base (CallLinkInstr.movabsRax v), 10))
    (leBytesToU64_u64le imm)

private theorem decode_pushRbx {code : List UInt8} {pc : Nat} (hb : hasBytesAt code pc [0x53]) :
    decodeStoreWorldAt code pc = some (.base .pushRbx, 1) := by
  unfold hasBytesAt at hb; simp [decodeStoreWorldAt, hb, decodeStoreWorldBytes]

private theorem decode_popRbx {code : List UInt8} {pc : Nat} (hb : hasBytesAt code pc [0x5b]) :
    decodeStoreWorldAt code pc = some (.base .popRbx, 1) := by
  unfold hasBytesAt at hb; simp [decodeStoreWorldAt, hb, decodeStoreWorldBytes]

private theorem decode_ret {code : List UInt8} {pc : Nat} (hb : hasBytesAt code pc [0xc3]) :
    decodeStoreWorldAt code pc = some (.base .ret, 1) := by
  unfold hasBytesAt at hb; simp [decodeStoreWorldAt, hb, decodeStoreWorldBytes]

private theorem decode_subRsp {code : List UInt8} {pc fb : Nat} (hfb : fb < 2 ^ 32)
    (hb : hasBytesAt code pc ([0x48, 0x81, 0xec] ++ u32le fb)) :
    decodeStoreWorldAt code pc = some (.base (.subRspImm32 fb), 7) := by
  unfold hasBytesAt at hb
  have hle := leBytesToU32_u32le fb hfb
  have hnat : (leBytesToU32
      (UInt8.ofNat (fb % 256))
      (UInt8.ofNat (fb / 256 % 256))
      (UInt8.ofNat (fb / 65536 % 256))
      (UInt8.ofNat (fb / 16777216 % 256))).toNat = fb := by
    rw [hle]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb]
  simp only [decodeStoreWorldAt, hb, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes]
  exact congrArg (fun n => some (StoreWorldInstr.base (CallLinkInstr.subRspImm32 n), 7)) hnat

private theorem decode_addRsp {code : List UInt8} {pc fb : Nat} (hfb : fb < 2 ^ 32)
    (hb : hasBytesAt code pc ([0x48, 0x81, 0xc4] ++ u32le fb)) :
    decodeStoreWorldAt code pc = some (.base (.addRspImm32 fb), 7) := by
  unfold hasBytesAt at hb
  have hle := leBytesToU32_u32le fb hfb
  have hnat : (leBytesToU32
      (UInt8.ofNat (fb % 256))
      (UInt8.ofNat (fb / 256 % 256))
      (UInt8.ofNat (fb / 65536 % 256))
      (UInt8.ofNat (fb / 16777216 % 256))).toNat = fb := by
    rw [hle]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb]
  simp only [decodeStoreWorldAt, hb, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes]
  exact congrArg (fun n => some (StoreWorldInstr.base (CallLinkInstr.addRspImm32 n), 7)) hnat

private theorem decode_jeRel32 {code : List UInt8} {pc : Nat} {disp : Int}
    (hlo : -(2 ^ 31 : Int) ≤ disp) (hhi : disp < 2 ^ 31)
    (hb : hasBytesAt code pc ([0x0f, 0x84] ++ i32le disp)) :
    ∃ d : BitVec 32, decodeStoreWorldAt code pc = some (.base (.jeRel32 d), 6) ∧ d.toInt = disp := by
  unfold hasBytesAt at hb
  let n := (BitVec.ofInt 32 disp).toNat
  let d := leBytesToU32
    (UInt8.ofNat (n % 256))
    (UInt8.ofNat (n / 256 % 256))
    (UInt8.ofNat (n / 65536 % 256))
    (UInt8.ofNat (n / 16777216 % 256))
  refine ⟨d, ?_, ?_⟩
  · rw [decodeStoreWorldAt, hb]; rfl
  · exact leBytesToU32_i32le_toInt disp hlo hhi

private theorem decode_jmpRel32 {code : List UInt8} {pc : Nat} {disp : Int}
    (hlo : -(2 ^ 31 : Int) ≤ disp) (hhi : disp < 2 ^ 31)
    (hb : hasBytesAt code pc ([0xe9] ++ i32le disp)) :
    ∃ d : BitVec 32, decodeStoreWorldAt code pc = some (.base (.jmpRel32 d), 5) ∧ d.toInt = disp := by
  unfold hasBytesAt at hb
  let n := (BitVec.ofInt 32 disp).toNat
  let d := leBytesToU32
    (UInt8.ofNat (n % 256))
    (UInt8.ofNat (n / 256 % 256))
    (UInt8.ofNat (n / 65536 % 256))
    (UInt8.ofNat (n / 16777216 % 256))
  refine ⟨d, ?_, ?_⟩
  · rw [decodeStoreWorldAt, hb]; rfl
  · exact leBytesToU32_i32le_toInt disp hlo hhi

private theorem readU64_writeU64_slot_ne (m : Mem) (rsp : BitVec 64) (s1 s2 : Nat)
    (hs1 : 8 * s1 < 2 ^ 31) (hs2 : 8 * s2 < 2 ^ 31) (hNe : s1 ≠ s2) (v : BitVec 64) :
    readU64 (writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v) (rsp + BitVec.ofNat 64 (8 * s2)) =
    readU64 m (rsp + BitVec.ofNat 64 (8 * s2)) := by
  have hCond : writeU64Cond true m (rsp + BitVec.ofNat 64 (8 * s1)) v =
      writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v := by
    funext a
    simp only [writeU64Cond, writeU64, writeU8BvCond, writeU8Bv, writeU8Cond, writeU8, Bool.true_and]
  rw [← hCond]
  apply readU64_writeU64Cond_disjoint
  have hSep : 8 * s1 + 8 ≤ 8 * s2 ∨ 8 * s2 + 8 ≤ 8 * s1 := by omega
  have hd1 : ((rsp + BitVec.ofNat 64 (8 * s2)) - (rsp + BitVec.ofNat 64 (8 * s1))).toNat =
      (8 * s2 + 2 ^ 64 - 8 * s1) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := rsp.isLt; omega
  have hd2 : ((rsp + BitVec.ofNat 64 (8 * s1)) - (rsp + BitVec.ofNat 64 (8 * s2))).toNat =
      (8 * s1 + 2 ^ 64 - 8 * s2) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := rsp.isLt; omega
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, hd1, hd2, BitVec.toNat_ofNat]
  omega

private structure SlotFrameInv (st : CallLinkState) (numSlots frameBytes : Nat)
    (defInit : List Nat) (env : SlotEnv) (w : World) : Prop where
  hHalted : st.halted = false
  hAlloc  : st.stackAlloc = frameBytes
  hMem    : st.mem = w.mem
  hSlots  : ∀ s, s ∈ defInit → s < numSlots →
              readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s)) = env s

private theorem slotFrame_storeSlot (code : List UInt8) (st : CallLinkState)
    (numSlots frameBytes dst : Nat) (r : SlotReg) (defInit : List Nat) (env : SlotEnv) (w : World)
    (hInv : SlotFrameInv st numSlots frameBytes defInit env w)
    (hFb : 8 * numSlots ≤ frameBytes) (hFbLim : frameBytes < 2 ^ 31)
    (hDst : dst < numSlots)
    (hb : hasBytesAt code st.pc (storeSlotBytes r dst)) :
    let st' : CallLinkState :=
      { st with
        stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * dst)) (getSlotReg st r),
        pc := st.pc + 8 }
    ExecStoreWorldLogged code 1 [] st st' ∧
    SlotFrameInv st' numSlots frameBytes (addUniqueNat dst defInit)
      (updateSlot env dst (getSlotReg st r)) w := by
  have hDec := decode_storeSlot (r := r) (by omega) hb
  have hEv : stepMachineStoreEvents code st = [] := by
    unfold stepMachineStoreEvents; rw [hDec]
  have hStep : StepStoreWorldNonCall code st
      { st with
        stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * dst)) (getSlotReg st r),
        pc := st.pc + 8 } :=
    StepStoreWorldNonCall.storeSlot hInv.hHalted hDec (by rw [hInv.hAlloc]; omega)
  refine ⟨by rw [← hEv]; exact ExecStoreWorldLogged.single hStep, ?_⟩
  refine ⟨hInv.hHalted, hInv.hAlloc, hInv.hMem, fun s hs hlt => ?_⟩
  by_cases hEq : s = dst
  · subst hEq
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · have hsOld : s ∈ defInit := by
      have hm := (mem_addUniqueNat (s := dst) (x := s) (l := defInit)).mp hs
      rcases hm with rfl | hOld
      · exact absurd rfl hEq
      · exact hOld
    simp only [updateSlot, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
    rw [readU64_writeU64_slot_ne _ _ dst s (by omega) (by omega) (Ne.symm hEq)]
    exact hInv.hSlots s hsOld hlt

private theorem slotFrame_loadSlot (code : List UInt8) (st : CallLinkState)
    (numSlots frameBytes src : Nat) (r : SlotReg) (defInit : List Nat) (env : SlotEnv) (w : World)
    (hInv : SlotFrameInv st numSlots frameBytes defInit env w)
    (hFb : 8 * numSlots ≤ frameBytes) (hFbLim : frameBytes < 2 ^ 31)
    (hSrc : src < numSlots) (hSrcDef : src ∈ defInit)
    (hb : hasBytesAt code st.pc (loadSlotBytes r src)) :
    let st' : CallLinkState := { setSlotReg st r (env src) with pc := st.pc + 8 }
    ExecStoreWorldLogged code 1 [] st st' ∧
    SlotFrameInv st' numSlots frameBytes defInit env w := by
  have hDec := decode_loadSlot (r := r) (by omega) hb
  have hEv : stepMachineStoreEvents code st = [] := by
    unfold stepMachineStoreEvents; rw [hDec]
  have hRead : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * src)) = env src :=
    hInv.hSlots src hSrcDef hSrc
  have hStep : StepStoreWorldNonCall code st { setSlotReg st r (env src) with pc := st.pc + 8 } := by
    rw [← hRead]
    exact StepStoreWorldNonCall.loadSlot hInv.hHalted hDec (by rw [hInv.hAlloc]; omega)
  refine ⟨by rw [← hEv]; exact ExecStoreWorldLogged.single hStep, ?_⟩
  cases r <;> exact ⟨hInv.hHalted, hInv.hAlloc, hInv.hMem, hInv.hSlots⟩

private theorem exec_binOp_core_logged (code : List UInt8) (st : CallLinkState)
    (op : ScalarBinOp)
    (hOp : op = .add ∨ op = .sub ∨ op = .band ∨ op = .shl ∨ op = .eq ∨ op = .ult)
    (hRun : st.halted = false)
    (hb : hasBytesAt code st.pc (binOpCoreBytes op)) :
    ∃ n st',
      ExecStoreWorldLogged code n [] st st' ∧
      st'.pc = st.pc + (binOpCoreBytes op).length ∧
      st'.rax = evalScalarBinOp op st.rax st.rcx ∧
      st'.halted = false ∧
      st'.rsp = st.rsp ∧
      st'.stackMem = st.stackMem ∧
      st'.stackAlloc = st.stackAlloc ∧
      st'.stackDepth = st.stackDepth ∧
      st'.stackLimit = st.stackLimit ∧
      st'.savedRbx = st.savedRbx ∧
      st'.mem = st.mem ∧
      st'.readable = st.readable ∧
      st'.writable = st.writable := by
  have hMask : ∀ (x : BitVec 64) (b : Bool),
      ((x &&& 0xFFFFFFFFFFFFFF00#64) ||| (if b then 1#64 else 0#64)) &&& 0xFF#64 =
      if b then 1#64 else 0#64 := by
    intro x b
    cases b <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      (simp only [BitVec.getLsbD_and, BitVec.getLsbD_or];
       by_cases h8 : i < 8
       · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
             i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
         rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
       · have hff : (0xFF#64 : BitVec 64).getLsbD i = false := by
           simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
           rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show (0xFF#64 : BitVec 64).toNat < 2 ^ 8 by decide)
             (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))]; rfl
         have h01 : (1#64 : BitVec 64).getLsbD i = false := by
           simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
           rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show (1#64 : BitVec 64).toNat < 2 ^ 8 by decide)
             (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))]; rfl
         simp [hff, h01])
  rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl
  · -- .add
    unfold hasBytesAt at hb
    have hDec : decodeStoreWorldAt code st.pc = some (.base .addRaxRcx, 3) := by
      rw [decodeStoreWorldAt, hb]; rfl
    have hEv : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec]
    exact ⟨1, { st with rax := st.rax + st.rcx, pc := st.pc + 3 },
      by rw [← hEv]; exact .single (.addRaxRcx hRun hDec), rfl, rfl,
      hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- .sub
    unfold hasBytesAt at hb
    have hDec : decodeStoreWorldAt code st.pc = some (.base .subRaxRcx, 3) := by
      rw [decodeStoreWorldAt, hb]; rfl
    have hEv : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec]
    exact ⟨1, { st with rax := st.rax - st.rcx, pc := st.pc + 3 },
      by rw [← hEv]; exact .single (.subRaxRcx hRun hDec), rfl, rfl,
      hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- .band
    unfold hasBytesAt at hb
    have hDec : decodeStoreWorldAt code st.pc = some (.base .andRaxRcx, 3) := by
      rw [decodeStoreWorldAt, hb]; rfl
    have hEv : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec]
    exact ⟨1, { st with rax := st.rax &&& st.rcx, pc := st.pc + 3 },
      by rw [← hEv]; exact .single (.andRaxRcx hRun hDec), rfl, rfl,
      hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- .shl
    unfold hasBytesAt at hb
    have hDec : decodeStoreWorldAt code st.pc = some (.base .shlRaxCl, 3) := by
      rw [decodeStoreWorldAt, hb]; rfl
    have hEv : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec]
    exact ⟨1, { st with rax := st.rax <<< (st.rcx.toNat % 64), pc := st.pc + 3 },
      by rw [← hEv]; exact .single (.shlRaxCl hRun hDec), rfl, rfl,
      hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- .eq: cmp rax, rcx (3) ; sete al (3) ; movzx rax, al (4)
    have hSplit : binOpCoreBytes .eq = [0x48, 0x39, 0xc8] ++ ([0x0f, 0x94, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0]) := rfl
    rw [hSplit] at hb
    have ⟨hb1, hb23⟩ := hasBytesAt_append.mp hb
    have ⟨hb2, hb3⟩ := hasBytesAt_append.mp hb23
    dsimp only [List.length] at hb2 hb3
    have hDec1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by
      unfold hasBytesAt at hb1; rw [decodeStoreWorldAt, hb1]; rfl
    have hDec2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .seteAl, 3) := by
      unfold hasBytesAt at hb2; rw [decodeStoreWorldAt, hb2]; rfl
    have hDec3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by
      unfold hasBytesAt at hb3; rw [decodeStoreWorldAt, hb3]; rfl
    let st1 : CallLinkState := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }
    let st2 : CallLinkState :=
      { st1 with rax := (st1.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st1.flags.zf then 1#64 else 0#64),
                 pc := st1.pc + 3 }
    let st3 : CallLinkState := { st2 with rax := st2.rax &&& 0xFF#64, pc := st2.pc + 4 }
    have hs1 : StepStoreWorldNonCall code st st1 := .cmpRaxRcx hRun hDec1
    have hs2 : StepStoreWorldNonCall code st1 st2 := .seteAl (st := st1) hRun hDec2
    have hs3 : StepStoreWorldNonCall code st2 st3 := .movzxRaxAl (st := st2) hRun hDec3
    have hEv1 : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec1]
    have hEv2 : stepMachineStoreEvents code st1 = [] := by unfold stepMachineStoreEvents; dsimp only [st1]; rw [hDec2]
    have hEv3 : stepMachineStoreEvents code st2 = [] := by unfold stepMachineStoreEvents; dsimp only [st2, st1]; rw [hDec3]
    have hRun3 : ExecStoreWorldLogged code 3 [] st st3 := by
      have h1 := ExecStoreWorldLogged.single hs1; rw [hEv1] at h1
      have h2 := ExecStoreWorldLogged.single hs2; rw [hEv2] at h2
      have h3 := ExecStoreWorldLogged.single hs3; rw [hEv3] at h3
      simpa using h1.trans (h2.trans h3)
    have hZf : (st.rax - st.rcx == 0#64) = (st.rax == st.rcx) := by
      by_cases hEq : st.rax = st.rcx
      · rw [hEq]; simp
      · have hNe : st.rax - st.rcx ≠ 0#64 := by
          intro hSub
          apply hEq
          apply BitVec.eq_of_toNat_eq
          have h0 := congrArg BitVec.toNat hSub
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h0
          have := st.rax.isLt; have := st.rcx.isLt; omega
        simp [beq_false_of_ne hEq, beq_false_of_ne hNe]
    refine ⟨3, st3, hRun3, by dsimp only [st3, st2, st1, binOpCoreBytes, List.length], ?_,
      hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hM := hMask st.rax (st.rax - st.rcx == 0#64)
    have hEqRes : (if (st.rax - st.rcx == 0#64) = true then 1#64 else 0#64) =
        (if (st.rax == st.rcx) = true then 1#64 else 0#64) := by rw [hZf]
    exact hM.trans hEqRes
  · -- .ult: cmp rax, rcx (3) ; setb al (3) ; movzx rax, al (4)
    have hSplit : binOpCoreBytes .ult = [0x48, 0x39, 0xc8] ++ ([0x0f, 0x92, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0]) := rfl
    rw [hSplit] at hb
    have ⟨hb1, hb23⟩ := hasBytesAt_append.mp hb
    have ⟨hb2, hb3⟩ := hasBytesAt_append.mp hb23
    dsimp only [List.length] at hb2 hb3
    have hDec1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by
      unfold hasBytesAt at hb1; rw [decodeStoreWorldAt, hb1]; rfl
    have hDec2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setbAl, 3) := by
      unfold hasBytesAt at hb2; rw [decodeStoreWorldAt, hb2]; rfl
    have hDec3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by
      unfold hasBytesAt at hb3; rw [decodeStoreWorldAt, hb3]; rfl
    let st1 : CallLinkState := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }
    let st2 : CallLinkState :=
      { st1 with rax := (st1.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st1.flags.cf then 1#64 else 0#64),
                 pc := st1.pc + 3 }
    let st3 : CallLinkState := { st2 with rax := st2.rax &&& 0xFF#64, pc := st2.pc + 4 }
    have hs1 : StepStoreWorldNonCall code st st1 := .cmpRaxRcx hRun hDec1
    have hs2 : StepStoreWorldNonCall code st1 st2 := .setbAl (st := st1) hRun hDec2
    have hs3 : StepStoreWorldNonCall code st2 st3 := .movzxRaxAl (st := st2) hRun hDec3
    have hEv1 : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec1]
    have hEv2 : stepMachineStoreEvents code st1 = [] := by unfold stepMachineStoreEvents; dsimp only [st1]; rw [hDec2]
    have hEv3 : stepMachineStoreEvents code st2 = [] := by unfold stepMachineStoreEvents; dsimp only [st2, st1]; rw [hDec3]
    have hRun3 : ExecStoreWorldLogged code 3 [] st st3 := by
      have h1 := ExecStoreWorldLogged.single hs1; rw [hEv1] at h1
      have h2 := ExecStoreWorldLogged.single hs2; rw [hEv2] at h2
      have h3 := ExecStoreWorldLogged.single hs3; rw [hEv3] at h3
      simpa using h1.trans (h2.trans h3)
    refine ⟨3, st3, hRun3, by dsimp only [st3, st2, st1, binOpCoreBytes, List.length], ?_,
      hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hMask st.rax (st.rax.ult st.rcx)

private theorem validateStoreWorldStmt_localCursor
    (code : List UInt8) (numSlots : Nat) (s : StoreWorldStmt) :
    ∀ c1 c2 r1 r2 p1 p2,
      LocalCursor code c1 r1 p1 →
      validateStoreWorldStmt numSlots [] s c1 r1 p1 = .ok c2 r2 p2 →
      LocalCursor code c2 r2 p2 := by
  induction s with
  | nop =>
    intro c1 c2 r1 r2 p1 p2 hc hv
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩; exact hc
  | setConst _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | copy _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | binOp _ _ _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | load _ _ _ _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | loadBE _ _ _ _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | store _ _ _ _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | storeBE _ _ _ _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; exact (local_consumeBytesAt_sound hc hv).2.1; cases hv
  | call _ idx _ _ | callSW _ idx _ _ =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; cases ([] : List LinkEntry)[idx]? <;> simp at hv; cases hv
  | ifNz _ a b iha ihb =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; split at hv
    · cases h1 : consumeBytesAt _ c1 r1 p1 with
      | err => rw [h1] at hv; cases hv
      | ok ca ra pa =>
        rw [h1] at hv; dsimp only at hv
        cases h2 : validateStoreWorldStmt numSlots [] a ca ra pa with
        | err => rw [h2] at hv; cases hv
        | ok cb rb pb =>
          rw [h2] at hv; dsimp only at hv
          split at hv
          · cases h3 : consumeBytesAt _ cb rb pb with
            | err => rw [h3] at hv; cases hv
            | ok cc rc pc_ =>
              rw [h3] at hv; dsimp only at hv
              cases h4 : validateStoreWorldStmt numSlots [] b cc rc pc_ with
              | err => rw [h4] at hv; cases hv
              | ok cd rd pd =>
                rw [h4] at hv; dsimp only at hv
                split at hv
                · injection hv with ha1 ha2 ha3; subst ha1 ha2 ha3
                  exact ihb cc cd rc rd pc_ pd
                    (local_consumeBytesAt_sound (iha ca cb ra rb pa pb (local_consumeBytesAt_sound hc h1).2.1 h2) h3).2.1 h4
                · cases hv
          · cases hv
    · cases hv
    · cases hv
  | forLoop _ _ b ihb =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    split at hv; split at hv
    · cases h1 : consumeBytesAt _ c1 r1 p1 with
      | err => rw [h1] at hv; cases hv
      | ok ca ra pa =>
        rw [h1] at hv; dsimp only at hv
        cases h2 : validateStoreWorldStmt numSlots [] b ca ra pa with
        | err => rw [h2] at hv; cases hv
        | ok cb rb pb =>
          rw [h2] at hv; dsimp only at hv
          split at hv
          · exact (local_consumeBytesAt_sound (ihb ca cb ra rb pa pb (local_consumeBytesAt_sound hc h1).2.1 h2) hv).2.1
          · cases hv
    · cases hv
    · cases hv
  | pair a b iha ihb =>
    intro c1 c2 r1 r2 p1 p2 hc hv; simp only [validateStoreWorldStmt] at hv
    cases h1 : validateStoreWorldStmt numSlots [] a c1 r1 p1 with
    | err => rw [h1] at hv; cases hv
    | ok ca ra pa =>
      rw [h1] at hv; exact ihb ca c2 ra r2 pa p2 (iha c1 ca r1 ra p1 pa hc h1) hv

private theorem validateStoreWorldStmt_logged_sound
    (code : List UInt8) (numSlots frameBytes : Nat)
    (hFb : 8 * numSlots ≤ frameBytes) (hFbLim : frameBytes < 2 ^ 31)
    (stmt : StoreWorldStmt) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat)
      (defInit defEnd : List Nat) (st : CallLinkState) (env : SlotEnv) (w : World),
      LocalCursor code cur rest pc →
      validateStoreWorldStmt numSlots [] stmt cur rest pc = .ok cur' rest' pc' →
      swStmtSimpleLogged stmt = true →
      checkSWStmtDefInit defInit stmt = some defEnd →
      SWStmtSafe [] st.readable st.writable stmt env w →
      st.pc = pc →
      SlotFrameInv st numSlots frameBytes defInit env w →
      let tr := execSwStoreTrace stmt env w
      ∃ (n : Nat) (st' : CallLinkState),
        ExecStoreWorldLogged code n tr.1 st st' ∧
        LocalCursor code cur' rest' pc' ∧
        st'.pc = pc' ∧
        st'.rsp = st.rsp ∧
        st'.stackDepth = st.stackDepth ∧
        st'.stackLimit = st.stackLimit ∧
        st'.savedRbx = st.savedRbx ∧
        st'.readable = st.readable ∧
        st'.writable = st.writable ∧
        SlotFrameInv st' numSlots frameBytes defEnd tr.2.1 tr.2.2 := by
  induction stmt with
  | nop =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal _ hDef _ hPc hInv
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hVal
    rcases hVal with ⟨rfl, rfl, rfl⟩
    simp only [checkSWStmtDefInit, Option.some.injEq] at hDef; subst hDef
    exact ⟨0, st, .zero st, hCur, hPc, rfl, rfl, rfl, rfl, rfl, rfl, hInv⟩
  | setConst dst imm =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal _ hDef _ hPc hInv
    simp only [validateStoreWorldStmt] at hVal
    split at hVal
    · rename_i hDst
      have ⟨hbAll, hCur', hPc', _⟩ := local_consumeBytesAt_sound hCur hVal
      simp only [checkSWStmtDefInit, Option.some.injEq] at hDef; subst hDef
      have hSplit : [0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst =
          ([0x48, 0xb8] ++ u64le imm) ++ storeSlotBytes .rax dst := rfl
      rw [hSplit] at hbAll
      have ⟨hb1, hb2⟩ := hasBytesAt_append.mp hbAll
      rw [← hPc] at hb1
      have hDec1 := decode_movabs hb1
      have hEv1 : stepMachineStoreEvents code st = [] := by unfold stepMachineStoreEvents; rw [hDec1]
      have hs1 := StepStoreWorldNonCall.movabsRax hInv.hHalted hDec1
      have hRun1 : ExecStoreWorldLogged code 1 [] st { st with rax := imm, pc := st.pc + 10 } := by
        rw [← hEv1]; exact .single hs1
      have hInv1 : SlotFrameInv { st with rax := imm, pc := st.pc + 10 } numSlots frameBytes defInit env w :=
        ⟨hInv.hHalted, hInv.hAlloc, hInv.hMem, hInv.hSlots⟩
      have hLen1 : ([0x48, 0xb8] ++ u64le imm).length = 10 := rfl
      rw [hLen1, ← hPc] at hb2
      have ⟨hRun2, hInv2⟩ := slotFrame_storeSlot code { st with rax := imm, pc := st.pc + 10 }
        numSlots frameBytes dst .rax defInit env w hInv1 hFb hFbLim hDst hb2
      have hTotLen : ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst).length = 18 := rfl
      let stEnd : CallLinkState :=
        { { st with rax := imm, pc := st.pc + 10 } with
          stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * dst)) imm,
          pc := st.pc + 10 + 8 }
      exact ⟨2, stEnd, hRun1.trans hRun2, hCur',
        by dsimp only [stEnd]; omega, rfl, rfl, rfl, rfl, rfl, rfl, hInv2⟩
    · cases hVal
  | copy dst src =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal _ hDef _ hPc hInv
    simp only [validateStoreWorldStmt] at hVal
    split at hVal
    · rename_i hBnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      have ⟨hbAll, hCur', hPc', _⟩ := local_consumeBytesAt_sound hCur hVal
      simp only [checkSWStmtDefInit] at hDef
      split at hDef
      · rename_i hSrcMem
        injection hDef with hDefEq; subst hDefEq
        have hSrcIn : src ∈ defInit := List.contains_iff_mem.mp hSrcMem
        have ⟨hb1, hb2⟩ := hasBytesAt_append.mp hbAll
        rw [← hPc] at hb1
        have ⟨hRun1, hInv1⟩ := slotFrame_loadSlot code st numSlots frameBytes src .rax defInit env w
          hInv hFb hFbLim hBnd.2 hSrcIn hb1
        have hLen1 : (loadSlotBytes .rax src).length = 8 := rfl
        rw [hLen1, ← hPc] at hb2
        let st1 : CallLinkState := { setSlotReg st .rax (env src) with pc := st.pc + 8 }
        have ⟨hRun2, hInv2⟩ := slotFrame_storeSlot code st1
          numSlots frameBytes dst .rax defInit env w hInv1 hFb hFbLim hBnd.1 hb2
        have hTotLen : (loadSlotBytes .rax src ++ storeSlotBytes .rax dst).length = 16 := rfl
        let stEnd : CallLinkState :=
          { st1 with
            stackMem := writeU64 st1.stackMem (st1.rsp + BitVec.ofNat 64 (8 * dst)) (getSlotReg st1 .rax),
            pc := st1.pc + 8 }
        exact ⟨2, stEnd, hRun1.trans hRun2, hCur',
          by dsimp only [stEnd, st1]; omega, rfl, rfl, rfl, rfl, rfl, rfl, hInv2⟩
      · cases hDef
    · cases hVal
  | binOp op dst lhs rhs =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal hSimp hDef _ hPc hInv
    have hOp : op = .add ∨ op = .sub ∨ op = .band ∨ op = .shl ∨ op = .eq ∨ op = .ult := by
      cases op <;> simp [swStmtSimpleLogged] at hSimp ⊢
    simp only [validateStoreWorldStmt] at hVal
    split at hVal
    · rename_i hBnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      have ⟨hbAll, hCur', hPc', _⟩ := local_consumeBytesAt_sound hCur hVal
      simp only [checkSWStmtDefInit] at hDef
      split at hDef
      · rename_i hLR
        simp only [Bool.and_eq_true] at hLR
        injection hDef with hDefEq; subst hDefEq
        have hLIn : lhs ∈ defInit := List.contains_iff_mem.mp hLR.1
        have hRIn : rhs ∈ defInit := List.contains_iff_mem.mp hLR.2
        rw [List.append_assoc, List.append_assoc] at hbAll
        have ⟨hb1, hb234⟩ := hasBytesAt_append.mp hbAll
        have ⟨hb2, hb34⟩ := hasBytesAt_append.mp hb234
        have ⟨hb3, hb4⟩ := hasBytesAt_append.mp hb34
        rw [← hPc] at hb1
        have ⟨hRun1, hInv1⟩ := slotFrame_loadSlot code st numSlots frameBytes lhs .rax defInit env w
          hInv hFb hFbLim hBnd.1.2 hLIn hb1
        have hLen1 : (loadSlotBytes .rax lhs).length = 8 := rfl
        rw [hLen1, ← hPc] at hb2
        let st1 : CallLinkState := { setSlotReg st .rax (env lhs) with pc := st.pc + 8 }
        have ⟨hRun2, hInv2⟩ := slotFrame_loadSlot code st1 numSlots frameBytes rhs .rcx defInit env w
          hInv1 hFb hFbLim hBnd.2 hRIn hb2
        have hLen2 : (loadSlotBytes .rcx rhs).length = 8 := rfl
        let st2 : CallLinkState := { setSlotReg st1 .rcx (env rhs) with pc := st1.pc + 8 }
        have hPc2 : st2.pc = pc + (loadSlotBytes .rax lhs).length + (loadSlotBytes .rcx rhs).length := by
          dsimp only [st2, st1]; rw [hLen1, hLen2, hPc]
        rw [← hPc2] at hb3
        have ⟨n3, st3, hRun3, hPc3, hRax3, hHalt3, hRsp3, hSM3, hSA3, hSD3, hSL3, hRB3, hMem3, hRd3, hWr3⟩ :=
          exec_binOp_core_logged code st2 op hOp hInv2.hHalted hb3
        have hRax3' : st3.rax = evalScalarBinOp op (env lhs) (env rhs) := hRax3
        have hInv3 : SlotFrameInv st3 numSlots frameBytes defInit env w := by
          refine ⟨hHalt3, by rw [hSA3]; exact hInv2.hAlloc, by rw [hMem3]; exact hInv2.hMem, ?_⟩
          intro s hs hlt; rw [hSM3, hRsp3]; exact hInv2.hSlots s hs hlt
        rw [← hPc2, ← hPc3] at hb4
        have ⟨hRun4, hInv4⟩ := slotFrame_storeSlot code st3 numSlots frameBytes dst .rax defInit env w
          hInv3 hFb hFbLim hBnd.1.1 hb4
        let stEnd : CallLinkState :=
          { st3 with stackMem := writeU64 st3.stackMem (st3.rsp + BitVec.ofNat 64 (8 * dst)) (getSlotReg st3 .rax),
                     pc := st3.pc + 8 }
        have hInv4' : SlotFrameInv stEnd
            numSlots frameBytes (addUniqueNat dst defInit)
            (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs))) w := by
          have hEqSlot : updateSlot env dst (getSlotReg st3 .rax) =
              updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)) :=
            congrArg (updateSlot env dst) hRax3'
          rw [← hEqSlot]
          exact hInv4
        have hTot : (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++ binOpCoreBytes op ++ storeSlotBytes .rax dst).length =
            8 + 8 + (binOpCoreBytes op).length + 8 := by
          simp only [List.length_append, hLen1, hLen2, storeSlotBytes, u32le,
            List.length_cons, List.length_nil]
        exact ⟨1 + 1 + n3 + 1, stEnd, ((hRun1.trans hRun2).trans hRun3).trans hRun4,
          hCur', by dsimp only [stEnd]; rw [hPc3, hPc2, hLen1, hLen2, hPc', hTot]; omega,
          by dsimp only [stEnd]; rw [hRsp3]; rfl,
          by dsimp only [stEnd]; rw [hSD3]; rfl,
          by dsimp only [stEnd]; rw [hSL3]; rfl,
          by dsimp only [stEnd]; rw [hRB3]; rfl,
          by dsimp only [stEnd]; rw [hRd3]; rfl,
          by dsimp only [stEnd]; rw [hWr3]; rfl, hInv4'⟩
      · cases hDef
    · cases hVal
  | load rc lw dst base idx =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal hSimp hDef hSafe hPc hInv
    cases rc with
    | mmioVolatile => simp [swStmtSimpleLogged] at hSimp
    | ram =>
      cases lw with
      | u8 | u16 | u32 => simp [swStmtSimpleLogged] at hSimp
      | u64 =>
        simp only [validateStoreWorldStmt] at hVal
        split at hVal
        · rename_i hBnd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
          have ⟨hbAll, hCur', hPc', _⟩ := local_consumeBytesAt_sound hCur hVal
          simp only [checkSWStmtDefInit] at hDef
          split at hDef
          · rename_i hBI
            simp only [Bool.and_eq_true] at hBI
            injection hDef with hDefEq; subst hDefEq
            have hBIn : base ∈ defInit := List.contains_iff_mem.mp hBI.1
            have hIIn : idx ∈ defInit := List.contains_iff_mem.mp hBI.2
            rw [List.append_assoc, List.append_assoc] at hbAll
            have ⟨hb1, hb234⟩ := hasBytesAt_append.mp hbAll
            have ⟨hb2, hb34⟩ := hasBytesAt_append.mp hb234
            have ⟨hb3, hb4⟩ := hasBytesAt_append.mp hb34
            rw [← hPc] at hb1
            have ⟨hRun1, hInv1⟩ := slotFrame_loadSlot code st numSlots frameBytes base .rdi defInit env w
              hInv hFb hFbLim hBnd.1.2 hBIn hb1
            have hLen1 : (loadSlotBytes .rdi base).length = 8 := rfl
            rw [hLen1, ← hPc] at hb2
            let st1 : CallLinkState := { setSlotReg st .rdi (env base) with pc := st.pc + 8 }
            have ⟨hRun2, hInv2⟩ := slotFrame_loadSlot code st1 numSlots frameBytes idx .rcx defInit env w
              hInv1 hFb hFbLim hBnd.2 hIIn hb2
            have hLen2 : (loadSlotBytes .rcx idx).length = 8 := rfl
            let st2 : CallLinkState := { setSlotReg st1 .rcx (env idx) with pc := st1.pc + 8 }
            have hPc2 : st2.pc = pc + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length := by
              dsimp only [st2, st1]; rw [hLen1, hLen2, hPc]
            rw [← hPc2] at hb3
            have hDec3 : decodeStoreWorldAt code st2.pc = some (.base (.loadMem .u64), 4) := by
              unfold hasBytesAt at hb3; rw [decodeStoreWorldAt, hb3]; rfl
            have hEv3 : stepMachineStoreEvents code st2 = [] := by unfold stepMachineStoreEvents; rw [hDec3]
            have hAuth : inAnyRangeSpanB (st2.rdi + st2.rcx) LoadWidth.u64.byteWidth st2.readable = true :=
              hSafe.2
            let st3 : CallLinkState := { st2 with rax := readLoadWidth st2.mem (st2.rdi + st2.rcx) .u64, pc := st2.pc + 4 }
            have hs3 : StepStoreWorldNonCall code st2 st3 := .loadMem hInv2.hHalted hDec3 hAuth
            have hRun3 : ExecStoreWorldLogged code 1 [] st2 st3 := by rw [← hEv3]; exact .single hs3
            have hInv3 : SlotFrameInv st3 numSlots frameBytes defInit env w :=
              ⟨hInv2.hHalted, hInv2.hAlloc, hInv2.hMem, hInv2.hSlots⟩
            have hLen3 : (loadCoreBytes .u64).length = 4 := rfl
            have hPc3 : st3.pc = pc + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length + (loadCoreBytes .u64).length := by
              dsimp only [st3]; rw [hPc2, hLen3]
            rw [← hPc3] at hb4
            have ⟨hRun4, hInv4⟩ := slotFrame_storeSlot code st3 numSlots frameBytes dst .rax defInit env w
              hInv3 hFb hFbLim hBnd.1.1 hb4
            let stEnd : CallLinkState :=
              { st3 with stackMem := writeU64 st3.stackMem (st3.rsp + BitVec.ofNat 64 (8 * dst)) (getSlotReg st3 .rax),
                         pc := st3.pc + 8 }
            have hInv4' : SlotFrameInv stEnd
                numSlots frameBytes (addUniqueNat dst defInit)
                (updateSlot env dst (readLoadWidth w.mem (env base + env idx) .u64)) w := by
              have hEqSlot : updateSlot env dst (getSlotReg st3 .rax) =
                  updateSlot env dst (readLoadWidth w.mem (env base + env idx) .u64) :=
                congrArg (updateSlot env dst) (by dsimp only [st3, st2, st1, getSlotReg, setSlotReg]; rw [hInv.hMem])
              rw [← hEqSlot]
              exact hInv4
            have hTot : (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadCoreBytes .u64 ++ storeSlotBytes .rax dst).length = 28 := rfl
            exact ⟨4, stEnd, ((hRun1.trans hRun2).trans hRun3).trans hRun4,
              hCur', by dsimp only [stEnd, st3, st2, st1]; omega,
              rfl, rfl, rfl, rfl, rfl, rfl, hInv4'⟩
          · cases hDef
        · cases hVal
  | loadBE _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hSimp; simp [swStmtSimpleLogged] at hSimp
  | store rc sw base idx val =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal hSimp hDef hSafe hPc hInv
    cases rc with
    | mmioVolatile => simp [swStmtSimpleLogged] at hSimp
    | ram =>
      cases sw with
      | u8 | u16 | u32 => simp [swStmtSimpleLogged] at hSimp
      | u64 =>
        simp only [validateStoreWorldStmt] at hVal
        split at hVal
        · rename_i hBnd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
          have ⟨hbAll, hCur', hPc', _⟩ := local_consumeBytesAt_sound hCur hVal
          simp only [checkSWStmtDefInit] at hDef
          split at hDef
          · rename_i hBIV
            simp only [Bool.and_eq_true] at hBIV
            injection hDef with hDefEq; subst hDefEq
            have hBIn : base ∈ defInit := List.contains_iff_mem.mp hBIV.1.1
            have hIIn : idx ∈ defInit := List.contains_iff_mem.mp hBIV.1.2
            have hVIn : val ∈ defInit := List.contains_iff_mem.mp hBIV.2
            rw [List.append_assoc, List.append_assoc] at hbAll
            have ⟨hb1, hb234⟩ := hasBytesAt_append.mp hbAll
            have ⟨hb2, hb34⟩ := hasBytesAt_append.mp hb234
            have ⟨hb3, hb4⟩ := hasBytesAt_append.mp hb34
            rw [← hPc] at hb1
            have ⟨hRun1, hInv1⟩ := slotFrame_loadSlot code st numSlots frameBytes base .rdi defInit env w
              hInv hFb hFbLim hBnd.1.1 hBIn hb1
            have hLen1 : (loadSlotBytes .rdi base).length = 8 := rfl
            rw [hLen1, ← hPc] at hb2
            let st1 : CallLinkState := { setSlotReg st .rdi (env base) with pc := st.pc + 8 }
            have ⟨hRun2, hInv2⟩ := slotFrame_loadSlot code st1 numSlots frameBytes idx .rcx defInit env w
              hInv1 hFb hFbLim hBnd.1.2 hIIn hb2
            have hLen2 : (loadSlotBytes .rcx idx).length = 8 := rfl
            let st2 : CallLinkState := { setSlotReg st1 .rcx (env idx) with pc := st1.pc + 8 }
            have hPc2 : st2.pc = pc + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length := by
              dsimp only [st2, st1]; rw [hLen1, hLen2, hPc]
            rw [← hPc2] at hb3
            have ⟨hRun3, hInv3⟩ := slotFrame_loadSlot code st2 numSlots frameBytes val .rax defInit env w
              hInv2 hFb hFbLim hBnd.2 hVIn hb3
            have hLen3 : (loadSlotBytes .rax val).length = 8 := rfl
            let st3 : CallLinkState := { setSlotReg st2 .rax (env val) with pc := st2.pc + 8 }
            have hPc3 : st3.pc = pc + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length +
                (loadSlotBytes .rax val).length := by
              dsimp only [st3]; rw [hPc2, hLen3]
            rw [← hPc3] at hb4
            have hDec4 : decodeStoreWorldAt code st3.pc = some (.storeMem .u64, 4) := by
              unfold hasBytesAt at hb4; rw [decodeStoreWorldAt, hb4]; rfl
            have hEv4 : stepMachineStoreEvents code st3 = [(env base + env idx, env val)] := by
              unfold stepMachineStoreEvents; rw [hDec4]; rfl
            have hAuth : inAnyRangeSpanB (st3.rdi + st3.rcx) StoreWidth.u64.byteWidth st3.writable = true :=
              hSafe.2
            let st4 : CallLinkState :=
              { st3 with mem := writeStoreWidth st3.mem (st3.rdi + st3.rcx) .u64 st3.rax, pc := st3.pc + 4 }
            have hs4 : StepStoreWorldNonCall code st3 st4 := .storeMem hInv3.hHalted hDec4 hAuth
            have hRun4 : ExecStoreWorldLogged code 1 [(env base + env idx, env val)] st3 st4 := by
              rw [← hEv4]; exact .single hs4
            have hInv4 : SlotFrameInv st4
                numSlots frameBytes defInit env { mem := writeStoreWidth w.mem (env base + env idx) .u64 (env val) } := by
              exact ⟨hInv3.hHalted, hInv3.hAlloc, by dsimp only [st4, st3, st2, st1, setSlotReg]; rw [hInv.hMem], hInv3.hSlots⟩
            have hTot : (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadSlotBytes .rax val ++ storeCoreBytes .u64).length = 28 := rfl
            exact ⟨4, st4, ((hRun1.trans hRun2).trans hRun3).trans hRun4,
              hCur', by dsimp only [st4, st3, st2, st1]; omega,
              rfl, rfl, rfl, rfl, rfl, rfl, hInv4⟩
          · cases hDef
        · cases hVal
  | storeBE _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hSimp; simp [swStmtSimpleLogged] at hSimp
  | call _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hSimp; simp [swStmtSimpleLogged] at hSimp
  | callSW _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hSimp; simp [swStmtSimpleLogged] at hSimp
  | forLoop _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hSimp; simp [swStmtSimpleLogged] at hSimp
  | ifNz cond t e iht ihe =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal hSimp hDef hSafe hPc hInv
    simp only [swStmtSimpleLogged, Bool.and_eq_true] at hSimp
    simp only [validateStoreWorldStmt] at hVal
    split at hVal
    · rename_i hCondLt
      split at hVal
      · rename_i hLens
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hLens
        cases hc1 : consumeBytesAt (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++
            i32le (swStmtByteLen t + 5 : Nat)) cur rest pc with
        | err => rw [hc1] at hVal; cases hVal
        | ok cur1 rest1 pc1 =>
          rw [hc1] at hVal; dsimp only at hVal
          cases hvT : validateStoreWorldStmt numSlots [] t cur1 rest1 pc1 with
          | err => rw [hvT] at hVal; cases hVal
          | ok cur2 rest2 pc2 =>
            rw [hvT] at hVal; dsimp only at hVal
            split at hVal
            · rename_i hPc2Eq
              have hPc2 : pc2 = pc1 + swStmtByteLen t := eq_of_beq hPc2Eq
              cases hc3 : consumeBytesAt ([0xe9] ++ i32le (swStmtByteLen e : Nat)) cur2 rest2 pc2 with
              | err => rw [hc3] at hVal; cases hVal
              | ok cur3 rest3 pc3 =>
                rw [hc3] at hVal; dsimp only at hVal
                cases hvE : validateStoreWorldStmt numSlots [] e cur3 rest3 pc3 with
                | err => rw [hvE] at hVal; cases hVal
                | ok cur4 rest4 pc4 =>
                  rw [hvE] at hVal; dsimp only at hVal
                  split at hVal
                  · rename_i hPc4Eq
                    have hPc4 : pc4 = pc3 + swStmtByteLen e := eq_of_beq hPc4Eq
                    injection hVal with hC4 hR4 hP4; subst hC4 hR4 hP4
                    -- Extract defInit checks
                    simp only [checkSWStmtDefInit] at hDef
                    split at hDef
                    · rename_i hCondMem
                      have hCondIn : cond ∈ defInit := List.contains_iff_mem.mp hCondMem
                      cases hdT : checkSWStmtDefInit defInit t with
                      | none => rw [hdT] at hDef; cases hDef
                      | some dT =>
                        rw [hdT] at hDef
                        cases hdE : checkSWStmtDefInit defInit e with
                        | none => rw [hdE] at hDef; cases hDef
                        | some dE =>
                          rw [hdE] at hDef
                          simp only [Option.some.injEq] at hDef; subst hDef
                          -- Decode header: loadSlot rax cond (8), test rax, rax (3), je rel32 (6)
                          have ⟨hbHdr, hCur1, hPc1, _⟩ := local_consumeBytesAt_sound hCur hc1
                          rw [List.append_assoc] at hbHdr
                          have ⟨hbLoad, hbTJ⟩ := hasBytesAt_append.mp hbHdr
                          have hSplitTJ : [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (swStmtByteLen t + 5 : Nat) =
                              [0x48, 0x85, 0xc0] ++ ([0x0f, 0x84] ++ i32le (swStmtByteLen t + 5 : Nat)) := rfl
                          rw [hSplitTJ] at hbTJ
                          have ⟨hbTest, hbJe⟩ := hasBytesAt_append.mp hbTJ
                          rw [← hPc] at hbLoad
                          have ⟨hRunL, hInvL⟩ := slotFrame_loadSlot code st numSlots frameBytes cond .rax
                            defInit env w hInv hFb hFbLim hCondLt hCondIn hbLoad
                          let st1 : CallLinkState := { setSlotReg st .rax (env cond) with pc := st.pc + 8 }
                          have hLenL : (loadSlotBytes .rax cond).length = 8 := rfl
                          rw [hLenL, ← hPc] at hbTest
                          have hDecTest : decodeStoreWorldAt code st1.pc = some (.base .testRaxRax, 3) := by
                            unfold hasBytesAt at hbTest; rw [decodeStoreWorldAt, hbTest]; rfl
                          have hEvTest : stepMachineStoreEvents code st1 = [] := by
                            unfold stepMachineStoreEvents; rw [hDecTest]
                          let st2 : CallLinkState :=
                            { st1 with flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false },
                                       pc := st1.pc + 3 }
                          have hsTest : StepStoreWorldNonCall code st1 st2 := .testRaxRax hInvL.hHalted hDecTest
                          have hRunT : ExecStoreWorldLogged code 1 [] st1 st2 := by rw [← hEvTest]; exact .single hsTest
                          dsimp only [List.length] at hbJe
                          rw [hLenL, ← hPc] at hbJe
                          have hPc2st : st2.pc = st.pc + 8 + 3 := rfl
                          rw [← hPc2st] at hbJe
                          have ⟨dJe, hDecJe, hdJeInt⟩ := decode_jeRel32 (by omega) (by omega) hbJe
                          have hEvJe : stepMachineStoreEvents code st2 = [] := by
                            unfold stepMachineStoreEvents; rw [hDecJe]
                          have hHdrLen : (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++
                              i32le (swStmtByteLen t + 5 : Nat)).length = 17 := rfl
                          have hPc1Val : pc1 = pc + 17 := by rw [hPc1, hHdrLen]
                          by_cases hNz : (env cond != 0#64) = true
                          · -- Then branch taken
                            have hZfF : st2.flags.zf = false := by
                              dsimp only [st2]
                              simp only [bne] at hNz; cases h : (env cond == 0#64) <;> simp_all
                            have hNextJe : (if st2.flags.zf then (st2.pc + 6 : Int) + dJe.toInt else (st2.pc + 6 : Int)) = (pc1 : Int) := by
                              rw [hZfF]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [st2, st1]; omega
                            have hsJe := StepStoreWorldNonCall.jeRel32 (st := st2) hInvL.hHalted hDecJe hNextJe
                            have hRunJe : ExecStoreWorldLogged code 1 [] st2 { st2 with pc := pc1 } := by
                              rw [← hEvJe]; exact .single hsJe
                            have hSafeT : SWStmtSafe [] st.readable st.writable t env w := by
                              simp only [SWStmtSafe, hNz, ↓reduceIte] at hSafe; exact hSafe
                            have hInvT0 : SlotFrameInv { st2 with pc := pc1 } numSlots frameBytes defInit env w :=
                              ⟨hInvL.hHalted, hInvL.hAlloc, hInvL.hMem, hInvL.hSlots⟩
                            have ⟨nT, stT, hRunBody, hCur2, hPcT, hRspT, hSDT, hSLT, hRBT, hRdT, hWrT, hInvT⟩ :=
                              iht cur1 cur2 rest1 rest2 pc1 pc2 defInit dT { st2 with pc := pc1 } env w
                                hCur1 hvT hSimp.1 hdT hSafeT rfl hInvT0
                            -- Decode jmp over else + advance cursor across else
                            have ⟨hbJmp, hCur3, hPc3, _⟩ := local_consumeBytesAt_sound hCur2 hc3
                            have hJmpLen : ([0xe9] ++ i32le (swStmtByteLen e : Nat)).length = 5 := rfl
                            have hPc3Val : pc3 = pc2 + 5 := by rw [hPc3, hJmpLen]
                            have hCur4 : LocalCursor code cur4 rest4 pc4 :=
                              validateStoreWorldStmt_localCursor code numSlots e cur3 cur4 rest3 rest4 pc3 pc4 hCur3 hvE
                            rw [← hPcT] at hbJmp
                            have ⟨dJmp, hDecJmp, hdJmpInt⟩ := decode_jmpRel32 (by omega) (by omega) hbJmp
                            have hEvJmp : stepMachineStoreEvents code stT = [] := by
                              unfold stepMachineStoreEvents; rw [hDecJmp]
                            have hNextJmp : (stT.pc + 5 : Int) + dJmp.toInt = (pc4 : Int) := by omega
                            have hsJmp := StepStoreWorldNonCall.jmpRel32 hInvT.hHalted hDecJmp hNextJmp
                            have hRunJmp : ExecStoreWorldLogged code 1 [] stT { stT with pc := pc4 } := by
                              rw [← hEvJmp]; exact .single hsJmp
                            have hInvFinal : SlotFrameInv { stT with pc := pc4 } numSlots frameBytes
                                (listInterNat dT dE) (execSwStoreTrace t env w).2.1 (execSwStoreTrace t env w).2.2 :=
                              ⟨hInvT.hHalted, hInvT.hAlloc, hInvT.hMem, fun s hs hlt =>
                                hInvT.hSlots s ((mem_listInterNat.mp hs).1) hlt⟩
                            simp only [execSwStoreTrace, hNz, ↓reduceIte]
                            refine ⟨1 + 1 + 1 + nT + 1, { stT with pc := pc4 },
                              by simpa using (((hRunL.trans hRunT).trans hRunJe).trans hRunBody).trans hRunJmp,
                              hCur4, rfl, hRspT, hSDT, hSLT, hRBT, hRdT, hWrT, hInvFinal⟩
                          · -- Else branch taken
                            have hNzF : (env cond != 0#64) = false := by
                              cases h : (env cond != 0#64) <;> simp_all
                            have hZfT : st2.flags.zf = true := by
                              dsimp only [st2]
                              simp only [bne, Bool.not_eq_false'] at hNzF; exact hNzF
                            -- Advance cursor through t and jmp to get pc3 = pc1 + swStmtByteLen t + 5
                            have hCur2 : LocalCursor code cur2 rest2 pc2 :=
                              validateStoreWorldStmt_localCursor code numSlots t cur1 cur2 rest1 rest2 pc1 pc2 hCur1 hvT
                            have ⟨_, hCur3, hPc3, _⟩ := local_consumeBytesAt_sound hCur2 hc3
                            have hJmpLen : ([0xe9] ++ i32le (swStmtByteLen e : Nat)).length = 5 := rfl
                            have hPc3Val : pc3 = pc2 + 5 := by rw [hPc3, hJmpLen]
                            have hNextJe : (if st2.flags.zf then (st2.pc + 6 : Int) + dJe.toInt else (st2.pc + 6 : Int)) = (pc3 : Int) := by
                              rw [hZfT]; simp only [↓reduceIte]; dsimp only [st2, st1]; omega
                            have hsJe := StepStoreWorldNonCall.jeRel32 (st := st2) hInvL.hHalted hDecJe hNextJe
                            have hRunJe : ExecStoreWorldLogged code 1 [] st2 { st2 with pc := pc3 } := by
                              rw [← hEvJe]; exact .single hsJe
                            have hSafeE : SWStmtSafe [] st.readable st.writable e env w := by
                              simp only [SWStmtSafe, hNzF, Bool.false_eq_true, ↓reduceIte] at hSafe; exact hSafe
                            have hInvE0 : SlotFrameInv { st2 with pc := pc3 } numSlots frameBytes defInit env w :=
                              ⟨hInvL.hHalted, hInvL.hAlloc, hInvL.hMem, hInvL.hSlots⟩
                            have ⟨nE, stE, hRunBody, hCur4, hPcE, hRspE, hSDE, hSLE, hRBE, hRdE, hWrE, hInvE⟩ :=
                              ihe cur3 cur4 rest3 rest4 pc3 pc4 defInit dE { st2 with pc := pc3 } env w
                                hCur3 hvE hSimp.2 hdE hSafeE rfl hInvE0
                            have hInvFinal : SlotFrameInv stE numSlots frameBytes
                                (listInterNat dT dE) (execSwStoreTrace e env w).2.1 (execSwStoreTrace e env w).2.2 :=
                              ⟨hInvE.hHalted, hInvE.hAlloc, hInvE.hMem, fun s hs hlt =>
                                hInvE.hSlots s ((mem_listInterNat.mp hs).2) hlt⟩
                            simp only [execSwStoreTrace, hNzF, Bool.false_eq_true, ↓reduceIte]
                            refine ⟨1 + 1 + 1 + nE, stE,
                              by simpa using ((hRunL.trans hRunT).trans hRunJe).trans hRunBody,
                              hCur4, hPcE, hRspE, hSDE, hSLE, hRBE, hRdE, hWrE, hInvFinal⟩
                    · cases hDef
                  · cases hVal
            · cases hVal
      · cases hVal
    · cases hVal
  | pair s1 s2 ih1 ih2 =>
    intro cur cur' rest rest' pc pc' defInit defEnd st env w hCur hVal hSimp hDef hSafe hPc hInv
    simp only [swStmtSimpleLogged, Bool.and_eq_true] at hSimp
    simp only [validateStoreWorldStmt] at hVal
    cases hv1 : validateStoreWorldStmt numSlots [] s1 cur rest pc with
    | err => rw [hv1] at hVal; cases hVal
    | ok cur1 rest1 pc1 =>
      rw [hv1] at hVal
      simp only [checkSWStmtDefInit] at hDef
      cases hd1 : checkSWStmtDefInit defInit s1 with
      | none => rw [hd1] at hDef; cases hDef
      | some d1 =>
        rw [hd1] at hDef
        have hSafe1 := hSafe.1
        have hSafe2 : SWStmtSafe [] st.readable st.writable s2
            (execSwStoreTrace s1 env w).2.1 (execSwStoreTrace s1 env w).2.2 := by
          have hEq := execSwStoreTrace_snd_eq_eval s1 env w
          have h2 := hSafe.2
          rw [← hEq] at h2
          exact h2
        have ⟨n1, st1, hRun1, hCur1, hPc1, hRsp1, hSD1, hSL1, hRB1, hRd1, hWr1, hInv1⟩ :=
          ih1 cur cur1 rest rest1 pc pc1 defInit d1 st env w hCur hv1 hSimp.1 hd1 hSafe1 hPc hInv
        rw [← hRd1, ← hWr1] at hSafe2
        have ⟨n2, st2, hRun2, hCur2, hPc2, hRsp2, hSD2, hSL2, hRB2, hRd2, hWr2, hInv2⟩ :=
          ih2 cur1 cur' rest1 rest' pc1 pc' d1 defEnd st1 (execSwStoreTrace s1 env w).2.1
            (execSwStoreTrace s1 env w).2.2 hCur1 hVal hSimp.2 hDef hSafe2 hPc1 hInv1
        dsimp only [execSwStoreTrace]
        exact ⟨n1 + n2, st2, hRun1.trans hRun2, hCur2, hPc2,
          hRsp2.trans hRsp1, hSD2.trans hSD1, hSL2.trans hSL1, hRB2.trans hRB1,
          hRd2.trans hRd1, hWr2.trans hWr1, hInv2⟩

private theorem validateStoreWorldProg_logged_sound
    (prog : StoreWorldProg) (chunks : List (List UInt8))
    (hVal : validateStoreWorldProg prog [] chunks = true)
    (hSimp : swStmtSimpleLogged prog.body = true)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hStack : 8 + prog.frameBytes ≤ stackLimit)
    (hSafe : SWProgSafe prog [] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let tr := execSwStoreTrace prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged chunks.flatten steps tr.1
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = tr.2.1 prog.retSlot ∧
      post.mem = tr.2.2.mem := by
  unfold validateStoreWorldProg at hVal
  split at hVal
  · rename_i hHdr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHdr
    have hSlots4 : 4 ≤ prog.numSlots := hHdr.1.1.1.1.1
    have hRetLt : prog.retSlot < prog.numSlots := hHdr.1.1.1.1.2
    have hFbGe : 8 * prog.numSlots ≤ prog.frameBytes := hHdr.1.1.2
    have hFbLim : prog.frameBytes < 2 ^ 31 := hHdr.1.2
    cases hP : consumeBytesAt (prologueBytes prog.frameBytes) [] chunks 0 with
    | err => rw [hP] at hVal; cases hVal
    | ok cur1 rest1 pc1 =>
      rw [hP] at hVal; dsimp only at hVal
      cases hB : validateStoreWorldStmt prog.numSlots [] prog.body cur1 rest1 pc1 with
      | err => rw [hB] at hVal; cases hVal
      | ok cur2 rest2 pc2 =>
        rw [hB] at hVal; dsimp only at hVal
        cases hE : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2 with
        | err => rw [hE] at hVal; cases hVal
        | ok cur3 rest3 pc3 =>
          rw [hE] at hVal
          -- Extract defInit end set from hSafe.1
          have hDefProg := hSafe.1
          unfold checkSWProgDefInit at hDefProg
          cases hDefB : checkSWStmtDefInit [0, 1, 2, 3] prog.body with
          | none => rw [hDefB] at hDefProg; cases hDefProg
          | some dEnd =>
            rw [hDefB] at hDefProg
            have hRetDef : prog.retSlot ∈ dEnd := List.contains_iff_mem.mp hDefProg
            -- Prologue cursor
            have hCur0 : LocalCursor chunks.flatten [] chunks 0 := ⟨by simp, Nat.zero_le _⟩
            have ⟨hbPro, hCur1, hPc1, _⟩ := local_consumeBytesAt_sound hCur0 hP
            -- Split prologueBytes: [0x53], [0x48,0x81,0xec] ++ u32le fb, storeSlot 0, 1, 2, 3
            have hProSplit : prologueBytes prog.frameBytes =
                [0x53] ++ (([0x48, 0x81, 0xec] ++ u32le prog.frameBytes) ++
                (storeSlotBytes .rdi 0 ++ (storeSlotBytes .rsi 1 ++
                (storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)))) := by
              simp [prologueBytes]
            rw [hProSplit] at hbPro
            have ⟨hbPush, hbPro1⟩ := hasBytesAt_append.mp hbPro
            have ⟨hbSub, hbPro2⟩ := hasBytesAt_append.mp hbPro1
            have ⟨hbS0, hbPro3⟩ := hasBytesAt_append.mp hbPro2
            have ⟨hbS1, hbPro4⟩ := hasBytesAt_append.mp hbPro3
            have ⟨hbS2, hbS3⟩ := hasBytesAt_append.mp hbPro4
            have hLenSub : ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length = 7 := rfl
            have hLenS0 : (storeSlotBytes .rdi 0).length = 8 := rfl
            have hLenS1 : (storeSlotBytes .rsi 1).length = 8 := rfl
            have hLenS2 : (storeSlotBytes .rdx 2).length = 8 := rfl
            simp only [List.length_cons, List.length_nil, Nat.zero_add, hLenSub, hLenS0, hLenS1, hLenS2] at hbSub hbS0 hbS1 hbS2 hbS3
            let s0 := initCallLinkState init writable stackLimit stackMem0
            let s1 : CallLinkState :=
              { s0 with rsp := s0.rsp - 8#64, stackDepth := s0.stackDepth + 8,
                        maxStackUsed := Nat.max s0.maxStackUsed (s0.stackDepth + 8),
                        savedRbx := s0.rbx :: s0.savedRbx, pc := s0.pc + 1 }
            let s2 : CallLinkState :=
              { s1 with rsp := s1.rsp - BitVec.ofNat 64 prog.frameBytes,
                        stackDepth := s1.stackDepth + prog.frameBytes,
                        stackAlloc := s1.stackAlloc + prog.frameBytes,
                        maxStackUsed := Nat.max s1.maxStackUsed (s1.stackDepth + prog.frameBytes),
                        pc := s1.pc + 7 }
            let s3 : CallLinkState :=
              { s2 with stackMem := writeU64 s2.stackMem (s2.rsp + BitVec.ofNat 64 (8 * 0)) (getSlotReg s2 .rdi),
                        pc := s2.pc + 8 }
            let s4 : CallLinkState :=
              { s3 with stackMem := writeU64 s3.stackMem (s3.rsp + BitVec.ofNat 64 (8 * 1)) (getSlotReg s3 .rsi),
                        pc := s3.pc + 8 }
            let s5 : CallLinkState :=
              { s4 with stackMem := writeU64 s4.stackMem (s4.rsp + BitVec.ofNat 64 (8 * 2)) (getSlotReg s4 .rdx),
                        pc := s4.pc + 8 }
            let s6 : CallLinkState :=
              { s5 with stackMem := writeU64 s5.stackMem (s5.rsp + BitVec.ofNat 64 (8 * 3)) (getSlotReg s5 .rcx),
                        pc := s5.pc + 8 }
            have hPcS0 : s0.pc = 0 := rfl
            have hPcS1 : s1.pc = 1 := rfl
            have hPcS2 : s2.pc = 8 := rfl
            have hPcS3 : s3.pc = 16 := rfl
            have hPcS4 : s4.pc = 24 := rfl
            have hPcS5 : s5.pc = 32 := rfl
            have hAllocS2 : s2.stackAlloc = prog.frameBytes := by
              change 0 + prog.frameBytes = prog.frameBytes; omega
            have hDecPush := decode_pushRbx hbPush
            have hEvPush : stepMachineStoreEvents chunks.flatten s0 = [] := by
              unfold stepMachineStoreEvents; rw [hPcS0, hDecPush]
            have hsPush : StepStoreWorldNonCall chunks.flatten s0 s1 :=
              .pushRbx (st := s0) rfl (by rw [hPcS0]; exact hDecPush) (by change 0 + 8 ≤ stackLimit; omega)
            have hRunPush : ExecStoreWorldLogged chunks.flatten 1 [] s0 s1 := by
              rw [← hEvPush]; exact .single hsPush
            have hDecSub := decode_subRsp (by omega) hbSub
            have hEvSub : stepMachineStoreEvents chunks.flatten s1 = [] := by
              unfold stepMachineStoreEvents; rw [hPcS1, hDecSub]
            have hsSub : StepStoreWorldNonCall chunks.flatten s1 s2 :=
              .subRspImm32 (st := s1) rfl (by rw [hPcS1]; exact hDecSub) (by change 0 + 8 + prog.frameBytes ≤ stackLimit; omega)
            have hRunSub : ExecStoreWorldLogged chunks.flatten 1 [] s1 s2 := by
              rw [← hEvSub]; exact .single hsSub
            have hDecS0 := decode_storeSlot (r := .rdi) (s := 0) (by omega) hbS0
            have hEvS0 : stepMachineStoreEvents chunks.flatten s2 = [] := by
              unfold stepMachineStoreEvents; rw [hPcS2, hDecS0]
            have hsS0 : StepStoreWorldNonCall chunks.flatten s2 s3 :=
              .storeSlot (st := s2) rfl (by rw [hPcS2]; exact hDecS0) (by rw [hAllocS2]; omega)
            have hRunS0 : ExecStoreWorldLogged chunks.flatten 1 [] s2 s3 := by
              rw [← hEvS0]; exact .single hsS0
            have hDecS1 := decode_storeSlot (r := .rsi) (s := 1) (by omega) hbS1
            have hEvS1 : stepMachineStoreEvents chunks.flatten s3 = [] := by
              unfold stepMachineStoreEvents; rw [hPcS3, hDecS1]
            have hsS1 : StepStoreWorldNonCall chunks.flatten s3 s4 :=
              .storeSlot (st := s3) rfl (by rw [hPcS3]; exact hDecS1) (by change s2.stackAlloc ≥ _; rw [hAllocS2]; omega)
            have hRunS1 : ExecStoreWorldLogged chunks.flatten 1 [] s3 s4 := by
              rw [← hEvS1]; exact .single hsS1
            have hDecS2 := decode_storeSlot (r := .rdx) (s := 2) (by omega) hbS2
            have hEvS2 : stepMachineStoreEvents chunks.flatten s4 = [] := by
              unfold stepMachineStoreEvents; rw [hPcS4, hDecS2]
            have hsS2 : StepStoreWorldNonCall chunks.flatten s4 s5 :=
              .storeSlot (st := s4) rfl (by rw [hPcS4]; exact hDecS2) (by change s2.stackAlloc ≥ _; rw [hAllocS2]; omega)
            have hRunS2 : ExecStoreWorldLogged chunks.flatten 1 [] s4 s5 := by
              rw [← hEvS2]; exact .single hsS2
            have hDecS3 := decode_storeSlot (r := .rcx) (s := 3) (by omega) hbS3
            have hEvS3 : stepMachineStoreEvents chunks.flatten s5 = [] := by
              unfold stepMachineStoreEvents; rw [hPcS5, hDecS3]
            have hsS3 : StepStoreWorldNonCall chunks.flatten s5 s6 :=
              .storeSlot (st := s5) rfl (by rw [hPcS5]; exact hDecS3) (by change s2.stackAlloc ≥ _; rw [hAllocS2]; omega)
            have hRunS3 : ExecStoreWorldLogged chunks.flatten 1 [] s5 s6 := by
              rw [← hEvS3]; exact .single hsS3
            have hRunPro : ExecStoreWorldLogged chunks.flatten 6 [] s0 s6 :=
              ((((hRunPush.trans hRunSub).trans hRunS0).trans hRunS1).trans hRunS2).trans hRunS3
            have hProLen : (prologueBytes prog.frameBytes).length = 40 := by
              simp [prologueBytes, storeSlotBytes, u32le]
            have hPc6 : s6.pc = pc1 := by change 40 = pc1; omega
            have hInv6 : SlotFrameInv s6 prog.numSlots prog.frameBytes [0, 1, 2, 3]
                (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } := by
              refine ⟨rfl, hAllocS2, rfl, fun s hs _ => ?_⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl
              · change readU64 (writeU64 (writeU64 (writeU64 (writeU64 s2.stackMem
                    (s2.rsp + BitVec.ofNat 64 (8 * 0)) init.rdi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 1)) init.rsi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 2)) init.rdx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 3)) init.rcx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 0)) = init.rdi
                rw [readU64_writeU64_slot_ne _ _ 3 0 (by omega) (by omega) (by decide)]
                rw [readU64_writeU64_slot_ne _ _ 2 0 (by omega) (by omega) (by decide)]
                rw [readU64_writeU64_slot_ne _ _ 1 0 (by omega) (by omega) (by decide)]
                exact NobleMemSem.readU64_writeU64_same _ _ _
              · change readU64 (writeU64 (writeU64 (writeU64 (writeU64 s2.stackMem
                    (s2.rsp + BitVec.ofNat 64 (8 * 0)) init.rdi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 1)) init.rsi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 2)) init.rdx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 3)) init.rcx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 1)) = init.rsi
                rw [readU64_writeU64_slot_ne _ _ 3 1 (by omega) (by omega) (by decide)]
                rw [readU64_writeU64_slot_ne _ _ 2 1 (by omega) (by omega) (by decide)]
                exact NobleMemSem.readU64_writeU64_same _ _ _
              · change readU64 (writeU64 (writeU64 (writeU64 (writeU64 s2.stackMem
                    (s2.rsp + BitVec.ofNat 64 (8 * 0)) init.rdi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 1)) init.rsi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 2)) init.rdx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 3)) init.rcx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 2)) = init.rdx
                rw [readU64_writeU64_slot_ne _ _ 3 2 (by omega) (by omega) (by decide)]
                exact NobleMemSem.readU64_writeU64_same _ _ _
              · change readU64 (writeU64 (writeU64 (writeU64 (writeU64 s2.stackMem
                    (s2.rsp + BitVec.ofNat 64 (8 * 0)) init.rdi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 1)) init.rsi)
                    (s2.rsp + BitVec.ofNat 64 (8 * 2)) init.rdx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 3)) init.rcx)
                    (s2.rsp + BitVec.ofNat 64 (8 * 3)) = init.rcx
                exact NobleMemSem.readU64_writeU64_same _ _ _
            -- Execute body with logged store trace
            have ⟨nB, stB, hRunB, hCur2, hPcB, _, hSDB, _, hRBB, _, _, hInvB⟩ :=
              validateStoreWorldStmt_logged_sound chunks.flatten prog.numSlots prog.frameBytes
                hFbGe hFbLim prog.body cur1 cur2 rest1 rest2 pc1 pc2 [0, 1, 2, 3] dEnd
                s6 (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
                hCur1 hB hSimp hDefB hSafe.2 hPc6 hInv6
            -- Execute epilogue: loadSlot rax retSlot (8), addRsp fb (7), popRbx (1), ret (1)
            have ⟨hbEpi, _, _, _⟩ := local_consumeBytesAt_sound hCur2 hE
            have hEpiSplit : epilogueBytes prog.retSlot prog.frameBytes =
                loadSlotBytes .rax prog.retSlot ++ (([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes) ++
                ([0x5b] ++ [0xc3])) := by
              simp [epilogueBytes]
            rw [hEpiSplit] at hbEpi
            have ⟨hbRetL, hbEpi1⟩ := hasBytesAt_append.mp hbEpi
            have ⟨hbAdd, hbEpi2⟩ := hasBytesAt_append.mp hbEpi1
            have ⟨hbPop, hbRet⟩ := hasBytesAt_append.mp hbEpi2
            have hS6Depth : s6.stackDepth = 8 + prog.frameBytes := by
              change 0 + 8 + prog.frameBytes = 8 + prog.frameBytes; omega
            rw [← hPcB] at hbRetL
            have ⟨hRunEL, hInvEL⟩ := slotFrame_loadSlot chunks.flatten stB prog.numSlots prog.frameBytes
              prog.retSlot .rax dEnd (execSwStoreTrace prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2.1
              (execSwStoreTrace prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2.2
              hInvB hFbGe hFbLim hRetLt hRetDef hbRetL
            let stE1 : CallLinkState :=
              { setSlotReg stB .rax ((execSwStoreTrace prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2.1 prog.retSlot) with
                pc := stB.pc + 8 }
            let stE2 : CallLinkState :=
              { stE1 with rsp := stE1.rsp + BitVec.ofNat 64 prog.frameBytes,
                          stackDepth := stE1.stackDepth - prog.frameBytes,
                          stackAlloc := stE1.stackAlloc - prog.frameBytes,
                          pc := stE1.pc + 7 }
            let stE3 : CallLinkState :=
              { stE2 with rbx := s0.rbx, rsp := stE2.rsp + 8#64,
                          stackDepth := stE2.stackDepth - 8, savedRbx := [], pc := stE2.pc + 1 }
            let stE4 : CallLinkState := { stE3 with rsp := stE3.rsp + 8#64, halted := true }
            have hLenRetL : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            rw [hLenRetL, ← hPcB] at hbAdd
            have hDecAdd := decode_addRsp (by omega) hbAdd
            have hEvAdd : stepMachineStoreEvents chunks.flatten stE1 = [] := by
              unfold stepMachineStoreEvents; dsimp only [stE1]; rw [hDecAdd]
            have hsAdd : StepStoreWorldNonCall chunks.flatten stE1 stE2 :=
              .addRspImm32 (st := stE1) hInvEL.hHalted hDecAdd
                (by rw [hInvEL.hAlloc]; exact Nat.le_refl _)
                (by dsimp only [stE1, setSlotReg]; rw [hSDB, hS6Depth]; omega)
            have hRunEA : ExecStoreWorldLogged chunks.flatten 1 [] stE1 stE2 := by
              rw [← hEvAdd]; exact .single hsAdd
            have hAddLen : ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length = 7 := rfl
            rw [hLenRetL, hAddLen, ← hPcB] at hbPop
            have hDecPop := decode_popRbx hbPop
            have hEvPop : stepMachineStoreEvents chunks.flatten stE2 = [] := by
              unfold stepMachineStoreEvents; dsimp only [stE2, stE1]; rw [hDecPop]
            have hPopSaved : stE2.savedRbx = [s0.rbx] := by
              dsimp only [stE2, stE1, setSlotReg]; exact hRBB
            have hPopAlloc : stE2.stackAlloc = 0 := by
              dsimp only [stE2]; rw [hInvEL.hAlloc, Nat.sub_self]
            have hPopDepth : 8 ≤ stE2.stackDepth := by
              dsimp only [stE2, stE1, setSlotReg]; rw [hSDB, hS6Depth]; omega
            have hsPop : StepStoreWorldNonCall chunks.flatten stE2 stE3 :=
              .popRbx (st := stE2) hInvEL.hHalted hDecPop hPopSaved hPopAlloc hPopDepth
            have hRunEP : ExecStoreWorldLogged chunks.flatten 1 [] stE2 stE3 := by
              rw [← hEvPop]; exact .single hsPop
            have hPopLen : ([0x5b] : List UInt8).length = 1 := rfl
            rw [hLenRetL, hAddLen, hPopLen, ← hPcB] at hbRet
            have hDecRet := decode_ret hbRet
            have hEvRet : stepMachineStoreEvents chunks.flatten stE3 = [] := by
              unfold stepMachineStoreEvents; dsimp only [stE3, stE2, stE1]; rw [hDecRet]
            have hRetDepth : stE3.stackDepth = 0 := by
              dsimp only [stE3, stE2, stE1, setSlotReg]; rw [hSDB, hS6Depth]; omega
            have hsRet : StepStoreWorldNonCall chunks.flatten stE3 stE4 :=
              .ret (st := stE3) hInvEL.hHalted hDecRet hRetDepth hPopAlloc rfl
            have hRunER : ExecStoreWorldLogged chunks.flatten 1 [] stE3 stE4 := by
              rw [← hEvRet]; exact .single hsRet
            have hRunAll : ExecStoreWorldLogged chunks.flatten (6 + nB + 4)
                (execSwStoreTrace prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1
                s0 stE4 := by
              simpa using (hRunPro.trans hRunB).trans (((hRunEL.trans hRunEA).trans hRunEP).trans hRunER)
            exact ⟨6 + nB + 4, stE4, hRunAll, rfl, rfl, hInvEL.hMem⟩
  · cases hVal

/-- **Machine-Instruction Store-Order Bridge (`smp_tso_spsc_machine_store_trace_eq_ast`)**:
Connects the verbatim 1,002-byte x86-64 machine code (`smpSpscChunks.flatten`) directly to
`execSwStoreTrace smpSpscProg.body`:
1. Over arbitrary `(stackMem0 : Mem)` and universal `havoc`, `smpSpscChunks.flatten` executes
   under `ExecStoreWorldLogged` (recording EVERY decoded `48 89 04 0f` `movq %rax, (%rdi,%rcx)`
   instruction in strict program order) with exact store trace equal to
   `(execSwStoreTrace smpSpscProg.body ...).1`.
2. For EVERY halting `ExecStoreWorldLinked smpSpscChunks.flatten [] havoc` run from the same
   initial state, its unique decoded x86-64 machine-instruction store trace `log` is guaranteed
   identical to `(execSwStoreTrace smpSpscProg.body ...).1`! -/
theorem smp_tso_spsc_machine_store_trace_eq_ast
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hstack : 264 ≤ stackLimit)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable) :
    let tr := execSwStoreTrace smpSpscProg.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged smpSpscChunks.flatten steps tr.1
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = tr.2.1 smpSpscProg.retSlot ∧
      post.mem = tr.2.2.mem) ∧
    (∀ (havoc : Nat → CallerSavedHavoc) (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked smpSpscChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post →
      post.halted = true →
      ExecStoreWorldLogged smpSpscChunks.flatten steps tr.1
        (initCallLinkState init writable stackLimit stackMem0) post) := by
  have hSafe := checkStoreWorldSafe_sound smpSpscProg [] smpSpscEntryPre
    smpSpsc_safe init writable hpre
  have hLogged := validateStoreWorldProg_logged_sound smpSpscProg smpSpscChunks
    smpSpsc_validate_prog smpSpsc_simple_logged init writable stackLimit stackMem0 hstack hSafe
  refine ⟨hLogged, fun havoc steps post hExec hHalt => ?_⟩
  rcases hLogged with ⟨steps0, post0, hLog0, hHalt0, _, _⟩
  rcases ExecStoreWorldLinked_nil_to_logged hExec with ⟨log, hLog⟩
  rcases execStoreWorldLogged_unique_halted hLog hHalt hLog0 hHalt0 with ⟨rfl, rfl, rfl⟩
  exact hLog

/-- Machine-instruction store-order theorem for `op = 0` (`try_push`, space available):
on verbatim 1,002-byte x86-64 machine code `smpSpscChunks.flatten`, the ONLY RAM store
instructions (`48 89 04 0f`) executed are:
  1. Payload store to `init.rdi + (((tail &&& 255) <<< 3) + 128)` with value `init.rcx`
  2. Tail release-store to `init.rdi + 64` with value `tail + 1`
strictly in that hardware program order! -/
theorem smpSpsc_machine_push_store_order_payload_before_tail
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hstack : 264 ≤ stackLimit)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable)
    (hOp : init.rdx = 0#64)
    (hSpace : BitVec.ult (readU64 init.mem0 (init.rdi + 64#64) - readU64 init.mem0 init.rdi) 256#64 = true) :
    let tail := readU64 init.mem0 (init.rdi + 64#64)
    let slotOff := ((tail &&& 255#64) <<< 3#64) + 128#64
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged smpSpscChunks.flatten steps
        [(init.rdi + slotOff, init.rcx), (init.rdi + 64#64, tail + 1#64)]
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = 0#64 ∧
      post.mem = writeU64 (writeU64 init.mem0 (init.rdi + slotOff) init.rcx) (init.rdi + 64#64) (tail + 1#64) := by
  have ⟨hLog, _⟩ := smp_tso_spsc_machine_store_trace_eq_ast init writable stackLimit stackMem0 hstack hpre
  rcases hLog with ⟨steps, post, hExec, hHalt, hRax, hMem⟩
  rw [hOp] at hExec hRax hMem
  have ⟨hTr, hRet, hMemEq⟩ := smpSpsc_push_store_order_payload_before_tail init.rdi init.rsi init.rcx init.mem0 hSpace
  rw [hTr] at hExec; rw [hRet] at hRax; rw [hMemEq] at hMem
  exact ⟨steps, post, hExec, hHalt, hRax, hMem⟩

/-- Machine-instruction store-order theorem for `op = 1` (`try_pop`, non-empty):
on verbatim 1,002-byte x86-64 machine code `smpSpscChunks.flatten`, the ONLY RAM store
instructions (`48 89 04 0f`) executed are:
  1. Output store to `init.rsi` with loaded payload `v`
  2. Head release-store to `init.rdi` with value `head + 1`
strictly in that hardware program order! -/
theorem smpSpsc_machine_pop_store_order_out_before_head
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hstack : 264 ≤ stackLimit)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable)
    (hOp : init.rdx = 1#64)
    (hNonEmpty : BitVec.ult (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 64#64)) = true) :
    let head := readU64 init.mem0 init.rdi
    let slotOff := ((head &&& 255#64) <<< 3#64) + 128#64
    let v := readU64 init.mem0 (init.rdi + slotOff)
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged smpSpscChunks.flatten steps
        [(init.rsi, v), (init.rdi, head + 1#64)]
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = 0#64 ∧
      post.mem = writeU64 (writeU64 init.mem0 init.rsi v) init.rdi (head + 1#64) := by
  have ⟨hLog, _⟩ := smp_tso_spsc_machine_store_trace_eq_ast init writable stackLimit stackMem0 hstack hpre
  rcases hLog with ⟨steps, post, hExec, hHalt, hRax, hMem⟩
  rw [hOp] at hExec hRax hMem
  have ⟨hTr, hRet, hMemEq⟩ := smpSpsc_pop_store_order_out_before_head init.rdi init.rsi init.rcx init.mem0 hNonEmpty
  rw [hTr] at hExec; rw [hRet] at hRax; rw [hMemEq] at hMem
  exact ⟨steps, post, hExec, hHalt, hRax, hMem⟩

/-- Machine-instruction fail-closed zero-store theorem: on full push, empty pop, or invalid op,
the verbatim 1,002-byte x86-64 binary `smpSpscChunks.flatten` executes ZERO `storeMem` instructions! -/
theorem smpSpsc_machine_fail_closed_zero_stores
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (hstack : 264 ≤ stackLimit)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable)
    (hFail :
      (init.rdx = 0#64 ∧ BitVec.ult (readU64 init.mem0 (init.rdi + 64#64) - readU64 init.mem0 init.rdi) 256#64 = false) ∨
      (init.rdx = 1#64 ∧ BitVec.ult (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 64#64)) = false) ∨
      (init.rdx ≠ 0#64 ∧ init.rdx ≠ 1#64)) :
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged smpSpscChunks.flatten steps []
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.mem = init.mem0 := by
  have ⟨hLog, _⟩ := smp_tso_spsc_machine_store_trace_eq_ast init writable stackLimit stackMem0 hstack hpre
  rcases hLog with ⟨steps, post, hExec, hHalt, _, hMem⟩
  rcases hFail with ⟨hOp, hFull⟩ | ⟨hOp, hEmpty⟩ | ⟨hNe0, hNe1⟩
  · rw [hOp] at hExec hMem
    have ⟨hTr, _, hMemEq⟩ := smpSpsc_push_full_fail_closed init.rdi init.rsi init.rcx init.mem0 hFull
    rw [hTr] at hExec; rw [hMemEq] at hMem
    exact ⟨steps, post, hExec, hHalt, hMem⟩
  · rw [hOp] at hExec hMem
    have ⟨hTr, _, hMemEq⟩ := smpSpsc_pop_empty_fail_closed init.rdi init.rsi init.rcx init.mem0 hEmpty
    rw [hTr] at hExec; rw [hMemEq] at hMem
    exact ⟨steps, post, hExec, hHalt, hMem⟩
  · have ⟨hTr, _, hMemEq⟩ := smpSpsc_invalid_op_fail_closed init.rdi init.rsi init.rdx init.rcx init.mem0 hNe0 hNe1
    rw [hTr] at hExec; rw [hMemEq] at hMem
    exact ⟨steps, post, hExec, hHalt, hMem⟩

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

/-- Queue an ordered list of machine-level `(addr, val)` 64-bit stores into core `c`'s FIFO
store buffer in exact program execution order (`applyTsoWrites`). -/
def applyTsoWrites (s : TsoState) (c : CoreId) : List (BitVec 64 × BitVec 64) → TsoState
  | [] => s
  | (a, v) :: rest => applyTsoWrites (tsoWrite s c a v) c rest

/-- Drain `n` oldest entries from core `c`'s FIFO store buffer into coherent `sharedMem`. -/
def tsoDrainN : Nat → TsoState → CoreId → TsoState
  | 0, s, _ => s
  | n + 1, s, c => tsoDrainN n (tsoDrain s c) c

/-- Sequentially commit a list of aligned 64-bit `TsoWrite` entries into `mem`. -/
def commitWritesMem (m : Mem) : List TsoWrite → Mem
  | [] => m
  | w :: rest => commitWritesMem (writeU64 m w.addr w.val) rest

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

/-- Arbitrary interleaved multi-core x86-64 TSO transition relation (`TsoStep`), with all
ring-protocol guards and index updates phrased strictly in terms of `tsoRead` (exercising
store-buffer forwarding `sbLookupNewest = some v` on undrained `tailAddr`/`headAddr` writes):
1. `prodPush`: Producer reads `tail` & `head` via `tsoRead`, checks space, and queues plain
   aligned writes (`payload`, then `tail + 1`) into its FIFO store buffer (zero `mfence`!).
2. `consAcquire`: Consumer reads `head` & `tail` via `tsoRead`, observes `head < tail`,
   acquires slot `head % cap` as `.consumerOwned`, and reads the payload via `tsoRead`.
3. `consLocalExec`: Consumer runs ANY frame-preserving sequential step (e.g. verified
   `X86_64StoreWorldSem` kernel!) modifying `sharedMem` strictly inside `consArena` and the
   exclusively `.consumerOwned` slot (justified for TSO-buffered local writes by
   `tso_buffered_local_writes_equiv_and_safe_drain` below).
4. `consRelease`: Consumer reads `head` via `tsoRead`, publishes `head + 1` into its FIFO
   store buffer, and releases ownership.
5. `prodLocalExec`: Producer runs ANY frame-preserving sequential step modifying `sharedMem`
   strictly inside `prodArena` (justified for TSO-buffered local writes by
   `tso_buffered_local_writes_equiv_and_safe_drain` below).
6. `drainProducer` / `drainConsumer`: Nondeterministic x86-64 TSO FIFO store-buffer flush of oldest entry. -/
inductive TsoStep (L : RingLayout) : SpscTsoState L → SpscTsoState L → Prop where
  | prodPush (s : SpscTsoState L) (payload : BitVec 64)
      (hSpace : (tsoRead s.tso .producer L.tailAddr).toNat - (tsoRead s.tso .producer L.headAddr).toNat < L.cap)
      (hNoWrap : (tsoRead s.tso .producer L.tailAddr).toNat + 1 < 2 ^ 64) :
      TsoStep L s {
        tso := tsoWrite (tsoWrite s.tso .producer (L.slotAddr ((tsoRead s.tso .producer L.tailAddr).toNat % L.cap)) payload)
                        .producer L.tailAddr (tsoRead s.tso .producer L.tailAddr + 1#64)
        enqueued := s.enqueued ++ [payload]
        dequeued := s.dequeued
        prodTail := (tsoRead s.tso .producer L.tailAddr).toNat + 1
        consHead := s.consHead
        activeConsSlot := s.activeConsSlot
      }
  | consAcquire (s : SpscTsoState L)
      (hIdle : s.activeConsSlot = none)
      (hNonEmpty : (tsoRead s.tso .consumer L.headAddr).toNat < (tsoRead s.tso .consumer L.tailAddr).toNat) :
      TsoStep L s {
        tso := s.tso
        enqueued := s.enqueued
        dequeued := s.dequeued ++ [tsoRead s.tso .consumer (L.slotAddr ((tsoRead s.tso .consumer L.headAddr).toNat % L.cap))]
        prodTail := s.prodTail
        consHead := s.consHead
        activeConsSlot := some (tsoRead s.tso .consumer L.headAddr).toNat
      }
  | consLocalExec (s : SpscTsoState L) (c : Nat) (mem' : Mem)
      (hActive : s.activeConsSlot = some c)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.consArena, L.slotRange (c % L.cap)]) :
      TsoStep L s { s with tso := { s.tso with sharedMem := mem' } }
  | consRelease (s : SpscTsoState L) (c : Nat)
      (hActive : s.activeConsSlot = some c) :
      TsoStep L s {
        tso := tsoWrite s.tso .consumer L.headAddr (tsoRead s.tso .consumer L.headAddr + 1#64)
        enqueued := s.enqueued
        dequeued := s.dequeued
        prodTail := s.prodTail
        consHead := (tsoRead s.tso .consumer L.headAddr).toNat + 1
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

/-- Store-buffer forwarding (`sbLookupNewest = some v`) on Producer's `canonicalProdWrites`:
whenever `lo < hi`, the newest write to `L.tailAddr` in the FIFO store buffer is `BitVec.ofNat 64 hi`! -/
private theorem sbLookupNewest_canonicalProdWrites_tail
    (L : RingLayout) (enq : List (BitVec 64)) (lo hi : Nat) (hLt : lo < hi) :
    sbLookupNewest (canonicalProdWrites L enq lo hi) L.tailAddr = some (BitVec.ofNat 64 hi) := by
  rw [canonicalProdWrites_pos L enq lo hi hLt]
  by_cases hNext : lo + 1 < hi
  · have ih := sbLookupNewest_canonicalProdWrites_tail L enq (lo + 1) hi hNext
    simp only [sbLookupNewest, ih]
  · have hEq : lo + 1 = hi := by omega
    rw [canonicalProdWrites_neg L enq (lo + 1) hi hNext]
    simp [sbLookupNewest, hEq]
termination_by hi - lo

/-- Store-buffer forwarding (`sbLookupNewest = some v`) on Consumer's `canonicalConsWrites`:
whenever `lo < hi`, the newest write to `L.headAddr` in the FIFO store buffer is `BitVec.ofNat 64 hi`! -/
private theorem sbLookupNewest_canonicalConsWrites_head
    (L : RingLayout) (lo hi : Nat) (hLt : lo < hi) :
    sbLookupNewest (canonicalConsWrites L lo hi) L.headAddr = some (BitVec.ofNat 64 hi) := by
  rw [canonicalConsWrites_pos L lo hi hLt]
  by_cases hNext : lo + 1 < hi
  · have ih := sbLookupNewest_canonicalConsWrites_head L (lo + 1) hi hNext
    simp only [sbLookupNewest, ih]
  · have hEq : lo + 1 = hi := by omega
    rw [canonicalConsWrites_neg L (lo + 1) hi hNext]
    simp [sbLookupNewest, hEq]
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

/-- **Store-Buffer Forwarding Hit (Producer `tailAddr`)**:
Whenever Producer has undrained writes (`visTail s < s.prodTail`), `sbLookupNewest` genuinely
takes its `some v` store-buffer-forwarding branch and returns `some (BitVec.ofNat 64 s.prodTail)`! -/
theorem prod_tsoRead_tail_forwarding_hit {L : RingLayout} {s : SpscTsoState L}
    (hInv : SpscTsoInv L s) (hUndrained : visTail s < s.prodTail) :
    sbLookupNewest (s.tso.sb .producer) L.tailAddr = some (BitVec.ofNat 64 s.prodTail) := by
  cases hInv.hProdSb with
  | inl hEq =>
    rw [hEq]
    exact sbLookupNewest_canonicalProdWrites_tail L s.enqueued (visTail s) s.prodTail hUndrained
  | inr hCase =>
    rcases hCase with ⟨_, _, hEq⟩
    rw [hEq]
    by_cases hMore : visTail s + 1 < s.prodTail
    · have hTail := sbLookupNewest_canonicalProdWrites_tail L s.enqueued (visTail s + 1) s.prodTail hMore
      simp only [sbLookupNewest, hTail]
    · have hEqTail : visTail s + 1 = s.prodTail := by omega
      rw [canonicalProdWrites_neg L s.enqueued (visTail s + 1) s.prodTail hMore]
      simp [sbLookupNewest, hEqTail]

/-- **Store-Buffer Forwarding Hit (Consumer `headAddr`)**:
Whenever Consumer has undrained writes (`visHead s < s.consHead`), `sbLookupNewest` genuinely
takes its `some v` store-buffer-forwarding branch and returns `some (BitVec.ofNat 64 s.consHead)`! -/
theorem cons_tsoRead_head_forwarding_hit {L : RingLayout} {s : SpscTsoState L}
    (hInv : SpscTsoInv L s) (hUndrained : visHead s < s.consHead) :
    sbLookupNewest (s.tso.sb .consumer) L.headAddr = some (BitVec.ofNat 64 s.consHead) := by
  rw [hInv.hConsSb]
  exact sbLookupNewest_canonicalConsWrites_head L (visHead s) s.consHead hUndrained

/-- **Producer Own-Tail Read Theorem (`prod_reads_prodTail`)**:
Under `SpscTsoInv`, Producer's `tsoRead` of `L.tailAddr` ALWAYS equals `BitVec.ofNat 64 s.prodTail`
(with `.toNat = s.prodTail`), via store-buffer forwarding (`some v`) when `visTail s < s.prodTail`
and coherent `sharedMem` (`none`) when `visTail s = s.prodTail`. -/
theorem prod_reads_prodTail {L : RingLayout} {s : SpscTsoState L}
    (hInv : SpscTsoInv L s) :
    tsoRead s.tso .producer L.tailAddr = BitVec.ofNat 64 s.prodTail ∧
    (tsoRead s.tso .producer L.tailAddr).toNat = s.prodTail := by
  have hBv : tsoRead s.tso .producer L.tailAddr = BitVec.ofNat 64 s.prodTail := by
    by_cases hLt : visTail s < s.prodTail
    · unfold tsoRead
      rw [prod_tsoRead_tail_forwarding_hit hInv hLt]
    · have hEqV : visTail s = s.prodTail := by have := hInv.hOrder; omega
      have hEmpty : s.tso.sb .producer = [] := by
        cases hInv.hProdSb with
        | inl hEq => rw [hEq, canonicalProdWrites_neg L s.enqueued (visTail s) s.prodTail hLt]
        | inr hCase => exact absurd hCase.1 hLt
      unfold tsoRead
      rw [hEmpty]
      dsimp only [sbLookupNewest]
      rw [← hEqV]
      unfold visTail
      exact BitVec.eq_of_toNat_eq (by simp)
  exact ⟨hBv, by rw [hBv]; exact bv64_toNat_ofNat_lt hInv.hNoWrap⟩

/-- **Consumer Own-Head Read Theorem (`cons_reads_consHead`)**:
Under `SpscTsoInv`, Consumer's `tsoRead` of `L.headAddr` ALWAYS equals `BitVec.ofNat 64 s.consHead`
(with `.toNat = s.consHead`), via store-buffer forwarding (`some v`) when `visHead s < s.consHead`
and coherent `sharedMem` (`none`) when `visHead s = s.consHead`. -/
theorem cons_reads_consHead {L : RingLayout} {s : SpscTsoState L}
    (hInv : SpscTsoInv L s) :
    tsoRead s.tso .consumer L.headAddr = BitVec.ofNat 64 s.consHead ∧
    (tsoRead s.tso .consumer L.headAddr).toNat = s.consHead := by
  have hHeadLt : s.consHead < 2 ^ 64 := by
    have := deqCount_ge_consHead s; have := hInv.hOrder; have := hInv.hNoWrap; omega
  have hBv : tsoRead s.tso .consumer L.headAddr = BitVec.ofNat 64 s.consHead := by
    by_cases hLt : visHead s < s.consHead
    · unfold tsoRead
      rw [cons_tsoRead_head_forwarding_hit hInv hLt]
    · have hEqV : visHead s = s.consHead := by have := hInv.hOrder; omega
      have hEmpty : s.tso.sb .consumer = [] := by
        rw [hInv.hConsSb, canonicalConsWrites_neg L (visHead s) s.consHead hLt]
      unfold tsoRead
      rw [hEmpty]
      dsimp only [sbLookupNewest]
      rw [← hEqV]
      unfold visHead
      exact BitVec.eq_of_toNat_eq (by simp)
  exact ⟨hBv, by rw [hBv]; exact bv64_toNat_ofNat_lt hHeadLt⟩

private theorem bv64_ofNat_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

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
    have ⟨hReadTBv, hReadTNat⟩ := prod_reads_prodTail hInv
    rw [hReadH, hReadTNat] at hSpace
    rw [hReadTNat] at hNoWrap
    have hTailAdd : tsoRead s1.tso .producer L.tailAddr + 1#64 = BitVec.ofNat 64 (s1.prodTail + 1) := by
      rw [hReadTBv, bv64_ofNat_add_one]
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
    rw [hReadTNat, hTailAdd]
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
    have ⟨_, hReadHNat⟩ := cons_reads_consHead hInv
    rw [hReadT, hReadHNat] at hNonEmpty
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
    rw [hReadHNat]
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
    have ⟨hReadHBv, hReadHNat⟩ := cons_reads_consHead hInv
    have hHeadAdd : tsoRead s1.tso .consumer L.headAddr + 1#64 = BitVec.ofNat 64 (s1.consHead + 1) := by
      rw [hReadHBv, bv64_ofNat_add_one]
    rw [hReadHNat, hHeadAdd]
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

/-- A Producer-side concurrent action (`prodPush`, `prodLocalExec`, or `drainProducer`),
with `prodPush` reading `tailAddr` & `headAddr` strictly via `tsoRead`. -/
inductive ProducerOnlyStep (L : RingLayout) : SpscTsoState L → SpscTsoState L → Prop where
  | prodPush (s : SpscTsoState L) (payload : BitVec 64)
      (hSpace : (tsoRead s.tso .producer L.tailAddr).toNat - (tsoRead s.tso .producer L.headAddr).toNat < L.cap)
      (hNoWrap : (tsoRead s.tso .producer L.tailAddr).toNat + 1 < 2 ^ 64) :
      ProducerOnlyStep L s {
        tso := tsoWrite (tsoWrite s.tso .producer (L.slotAddr ((tsoRead s.tso .producer L.tailAddr).toNat % L.cap)) payload)
                        .producer L.tailAddr (tsoRead s.tso .producer L.tailAddr + 1#64)
        enqueued := s.enqueued ++ [payload]
        dequeued := s.dequeued
        prodTail := (tsoRead s.tso .producer L.tailAddr).toNat + 1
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

/-! ============================================================================
    SECTION 6: End-to-End Machine-Code-to-TSO Bridge & Buffered Local-Write
               Observational Equivalence (Closures for P1-2 & P2-2)
    ============================================================================ -/

private theorem bv64_slotOff_eq_ring256 (x : BitVec 64) :
    ((x &&& 255#64) <<< 3#64) + 128#64 = BitVec.ofNat 64 (128 + x.toNat % 256 * 8) := by
  have hAnd : (x &&& 255#64).toNat = x.toNat % 256 := by
    rw [BitVec.toNat_and]
    simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  have hShl : ((x &&& 255#64) <<< 3#64).toNat = x.toNat % 256 * 8 := by
    change ((x &&& 255#64) <<< (3#64 : BitVec 64).toNat).toNat = x.toNat % 256 * 8
    rw [BitVec.toNat_shiftLeft]
    simp only [hAnd, BitVec.toNat_ofNat]
    have hMod : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [Nat.shiftLeft_eq]
    have hPow8 : 2 ^ (3 % 2 ^ 64) = 8 := by decide
    rw [hPow8]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hShl]
  have hMod : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  omega

/-- **Machine-Code-to-TSO Producer Push Bridge (`smp_tso_machine_push_matches_tsoStep`)**:
Bridges the verbatim 1,002-byte x86-64 machine binary (`smpSpscChunks.flatten`, executed under
`ExecStoreWorldLogged`) directly to `TsoStep.prodPush`:
In ANY reachable `SpscTsoInv L s` state for a 256-slot ring (`L.capPow = 8`), if Producer runs
`smpSpscChunks.flatten` (`op = 0`) over its TSO-forwarded memory view `init.mem0`
(matching `tsoRead s.tso .producer` on `L.headAddr` and `L.tailAddr` — genuinely using
`sbLookupNewest = some v` store-buffer forwarding whenever `visTail s < s.prodTail`!),
with space available and no 64-bit wraparound:
1. The decoded x86-64 `48 89 04 0f` store instructions emitted by `smpSpscChunks.flatten` are
   EXACTLY `log = [(L.slotAddr (curTail % L.cap), payload), (L.tailAddr, curTailBv + 1#64)]`.
2. Queuing that exact machine-instruction store trace into Producer's TSO store buffer via
   `applyTsoWrites s.tso .producer log` produces the EXACT post-`tso` state of `TsoStep.prodPush`,
   which is a valid `TsoStep L` transition preserving `SpscTsoInv L`! -/
theorem smp_tso_machine_push_matches_tsoStep
    (L : RingLayout) (hWf : WfLayout L) (hCap256 : L.capPow = 8)
    (m0 : Mem) (s : SpscTsoState L) (hReach : TsoSteps L (spscInit L m0) s)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hstack : 264 ≤ stackLimit)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable)
    (hRing : init.rdi = L.ringBase)
    (hOp : init.rdx = 0#64)
    (hViewHead : readU64 init.mem0 L.headAddr = tsoRead s.tso .producer L.headAddr)
    (hViewTail : readU64 init.mem0 L.tailAddr = tsoRead s.tso .producer L.tailAddr)
    (hSpace : (tsoRead s.tso .producer L.tailAddr).toNat - (tsoRead s.tso .producer L.headAddr).toNat < L.cap)
    (hNoWrap : (tsoRead s.tso .producer L.tailAddr).toNat + 1 < 2 ^ 64) :
    let curTailBv := tsoRead s.tso .producer L.tailAddr
    let curTail := curTailBv.toNat
    let log := [(L.slotAddr (curTail % L.cap), init.rcx), (L.tailAddr, curTailBv + 1#64)]
    let sNext : SpscTsoState L := {
      tso := applyTsoWrites s.tso .producer log
      enqueued := s.enqueued ++ [init.rcx]
      dequeued := s.dequeued
      prodTail := curTail + 1
      consHead := s.consHead
      activeConsSlot := s.activeConsSlot
    }
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged smpSpscChunks.flatten steps log
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = 0#64) ∧
    TsoStep L s sNext ∧
    SpscTsoInv L sNext := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  have hCapEq : L.cap = 256 := by unfold RingLayout.cap; rw [hCap256]
  have hReadH := prod_reads_visHead hWf hInv
  have ⟨hReadTBv, hReadTNat⟩ := prod_reads_prodTail hInv
  have hGe : (tsoRead s.tso .producer L.headAddr).toNat ≤ (tsoRead s.tso .producer L.tailAddr).toNat := by
    have := deqCount_ge_consHead s; have := hInv.hOrder; omega
  have hUlt : BitVec.ult (readU64 init.mem0 (init.rdi + 64#64) - readU64 init.mem0 init.rdi) 256#64 = true := by
    have hH : readU64 init.mem0 init.rdi = tsoRead s.tso .producer L.headAddr := by
      rw [hRing]; exact hViewHead
    have hT : readU64 init.mem0 (init.rdi + 64#64) = tsoRead s.tso .producer L.tailAddr := by
      rw [hRing]; exact hViewTail
    rw [hH, hT, BitVec.ult_iff_toNat_lt, BitVec.toNat_sub_of_le hGe]
    simp only [BitVec.toNat_ofNat]
    omega
  have hMach := smpSpsc_machine_push_store_order_payload_before_tail
    init writable stackLimit stackMem0 hstack hpre hOp hUlt
  rcases hMach with ⟨steps, post, hExec, hHalt, hRax, _⟩
  have hTAddr : init.rdi + 64#64 = L.tailAddr := by rw [hRing]; rfl
  have hTailEq : readU64 init.mem0 (init.rdi + 64#64) = tsoRead s.tso .producer L.tailAddr := by
    rw [hTAddr]; exact hViewTail
  have hSlotEq : init.rdi + (((readU64 init.mem0 (init.rdi + 64#64) &&& 255#64) <<< 3#64) + 128#64) =
      L.slotAddr ((tsoRead s.tso .producer L.tailAddr).toNat % L.cap) := by
    rw [hTailEq, hRing, bv64_slotOff_eq_ring256, hCapEq]
    rfl
  rw [hSlotEq, hTailEq, hTAddr] at hExec
  have hStep : TsoStep L s
      { tso := applyTsoWrites s.tso .producer
          [(L.slotAddr ((tsoRead s.tso .producer L.tailAddr).toNat % L.cap), init.rcx),
           (L.tailAddr, tsoRead s.tso .producer L.tailAddr + 1#64)]
        enqueued := s.enqueued ++ [init.rcx]
        dequeued := s.dequeued
        prodTail := (tsoRead s.tso .producer L.tailAddr).toNat + 1
        consHead := s.consHead
        activeConsSlot := s.activeConsSlot } :=
    TsoStep.prodPush s init.rcx hSpace hNoWrap
  exact ⟨⟨steps, post, hExec, hHalt, hRax⟩, hStep, spscTsoInv_step hWf hInv hStep⟩

/-- **Machine-Code-to-TSO Consumer Pop Bridge (`smp_tso_machine_pop_matches_tsoStep`)**:
Bridges the verbatim 1,002-byte x86-64 machine binary (`smpSpscChunks.flatten`, `op = 1`,
`ExecStoreWorldLogged`) directly to Consumer's `consAcquire` + `consRelease` TSO transitions:
In ANY reachable `SpscTsoInv L s` state (`activeConsSlot = none`) for a 256-slot ring where
Consumer observes `head < tail` over its TSO-forwarded memory view `init.mem0`:
1. The decoded x86-64 `48 89 04 0f` store instructions emitted by `smpSpscChunks.flatten` are
   EXACTLY `[(init.rsi, s.enqueued.getD curHead 0#64), (L.headAddr, curHeadBv + 1#64)]` —
   writing the exact FIFO payload to Consumer's output slot STRICTLY BEFORE publishing `head + 1`!
2. Taking `TsoStep.consAcquire` followed by `TsoStep.consRelease` queues the exact release store
   `(L.headAddr, curHeadBv + 1#64)` into `s.tso.sb .consumer`, appends the exact popped payload
   to `s.dequeued`, and preserves `SpscTsoInv L`! -/
theorem smp_tso_machine_pop_matches_tsoStep
    (L : RingLayout) (hWf : WfLayout L) (hCap256 : L.capPow = 8)
    (m0 : Mem) (s : SpscTsoState L) (hReach : TsoSteps L (spscInit L m0) s)
    (hIdle : s.activeConsSlot = none)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (hstack : 264 ≤ stackLimit)
    (hpre : SWEntryPreSat smpSpscEntryPre init writable)
    (hRing : init.rdi = L.ringBase)
    (hOp : init.rdx = 1#64)
    (hViewHead : readU64 init.mem0 L.headAddr = tsoRead s.tso .consumer L.headAddr)
    (hViewTail : readU64 init.mem0 L.tailAddr = tsoRead s.tso .consumer L.tailAddr)
    (hViewSlot : readU64 init.mem0 (L.slotAddr ((tsoRead s.tso .consumer L.headAddr).toNat % L.cap)) =
      tsoRead s.tso .consumer (L.slotAddr ((tsoRead s.tso .consumer L.headAddr).toNat % L.cap)))
    (hNonEmpty : (tsoRead s.tso .consumer L.headAddr).toNat < (tsoRead s.tso .consumer L.tailAddr).toNat) :
    let curHeadBv := tsoRead s.tso .consumer L.headAddr
    let curHead := curHeadBv.toNat
    let payload := s.enqueued.getD curHead 0#64
    let log := [(init.rsi, payload), (L.headAddr, curHeadBv + 1#64)]
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLogged smpSpscChunks.flatten steps log
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = 0#64) ∧
    (∃ sMid sFinal,
      TsoStep L s sMid ∧
      TsoStep L sMid sFinal ∧
      sFinal.tso = applyTsoWrites s.tso .consumer [(L.headAddr, curHeadBv + 1#64)] ∧
      sFinal.dequeued = s.dequeued ++ [payload] ∧
      SpscTsoInv L sFinal) := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  have hCapEq : L.cap = 256 := by unfold RingLayout.cap; rw [hCap256]
  have ⟨hReadHBv, hReadHNat⟩ := cons_reads_consHead hInv
  have hReadT := cons_reads_visTail hInv
  have hHAddr : init.rdi = L.headAddr := hRing
  have hTAddr : init.rdi + 64#64 = L.tailAddr := by rw [hRing]; rfl
  have hUlt : BitVec.ult (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 64#64)) = true := by
    rw [hTAddr, hHAddr, hViewHead, hViewTail, BitVec.ult_iff_toNat_lt]
    exact hNonEmpty
  have hMach := smpSpsc_machine_pop_store_order_out_before_head
    init writable stackLimit stackMem0 hstack hpre hOp hUlt
  rcases hMach with ⟨steps, post, hExec, hHalt, hRax, _⟩
  have hDC : deqCount s = s.consHead := by simp [deqCount, hIdle]
  have hVis := smp_tso_fifo_release_acquire_visibility L hWf m0 s hReach
    s.consHead (by omega) (by rw [hReadT]; omega)
  have hPayEq : readU64 init.mem0 (init.rdi + (((readU64 init.mem0 init.rdi &&& 255#64) <<< 3#64) + 128#64)) =
      s.enqueued.getD (tsoRead s.tso .consumer L.headAddr).toNat 0#64 := by
    rw [hHAddr, hViewHead, bv64_slotOff_eq_ring256, ← hCapEq]
    change readU64 init.mem0 (L.slotAddr ((tsoRead s.tso .consumer L.headAddr).toNat % L.cap)) = _
    rw [hViewSlot, hReadHNat]
    exact hVis.1
  rw [hPayEq, hHAddr, hViewHead] at hExec
  -- Two-step TSO protocol transition: consAcquire then consRelease
  let sMid : SpscTsoState L := {
    tso := s.tso
    enqueued := s.enqueued
    dequeued := s.dequeued ++ [tsoRead s.tso .consumer (L.slotAddr ((tsoRead s.tso .consumer L.headAddr).toNat % L.cap))]
    prodTail := s.prodTail
    consHead := s.consHead
    activeConsSlot := some (tsoRead s.tso .consumer L.headAddr).toNat
  }
  have hAcq : TsoStep L s sMid := TsoStep.consAcquire s hIdle hNonEmpty
  have hInvMid := spscTsoInv_step hWf hInv hAcq
  let sFinal : SpscTsoState L := {
    tso := tsoWrite sMid.tso .consumer L.headAddr (tsoRead sMid.tso .consumer L.headAddr + 1#64)
    enqueued := sMid.enqueued
    dequeued := sMid.dequeued
    prodTail := sMid.prodTail
    consHead := (tsoRead sMid.tso .consumer L.headAddr).toNat + 1
    activeConsSlot := none
  }
  have hRel : TsoStep L sMid sFinal := TsoStep.consRelease sMid (tsoRead s.tso .consumer L.headAddr).toNat rfl
  have hInvFin := spscTsoInv_step hWf hInvMid hRel
  refine ⟨⟨steps, post, hExec, hHalt, hRax⟩, sMid, sFinal, hAcq, hRel, rfl, ?_, hInvFin⟩
  dsimp only [sFinal, sMid]
  rw [hReadHNat, hVis.1]

/-! ### P2-2: TSO-Buffered Local-Write Equivalence & Safe-Drain Theorem
Justifies `TsoStep.{consLocalExec, prodLocalExec}` under x86-64 TSO store buffering:
any finite sequence of aligned 64-bit local writes targeting `L.consArena` (or `L.prodArena`),
even when queued into `s.tso.sb` BEHIND older undrained ring writes (`headAddr` / `tailAddr` /
`slotAddr`), is:
  1. Completely invisible to the remote core (`tsoRead` identical on every address),
  2. Transparent to the local core's ring reads (`tsoRead` identical on `headAddr`, `tailAddr`,
     and every `slotAddr i`),
  3. Observationally identical on coherent `sharedMem` after FIFO drain (`tsoDrainN`) to
     committing the local writes immediately via `TsoStep.{consLocalExec, prodLocalExec}` and
     then draining the original ring store buffer (by commutativity of `writeU64` on disjoint
     memory spans)! -/

/-- A 64-bit aligned write `(w.addr, 8#64)` lies wholly inside memory range `r`. -/
def WriteInArena (w : TsoWrite) (r : MemRange) : Prop :=
  ∀ k : Nat, k < 8 → inRange (w.addr + BitVec.ofNat 64 k) r

private theorem writeU64_overwrite_in_span (m1 m2 : Mem) (p v a : BitVec 64)
    (hIn : inRange a (p, 8#64)) :
    writeU64 m1 p v a = writeU64 m2 p v a := by
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at hIn
  have hk : (a - p).toNat < 8 := by simpa [BitVec.toNat_ofNat] using hIn
  have haP : a = p + BitVec.ofNat 64 (a - p).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := a.isLt; have := p.isLt; omega
  have hcases : (a - p).toNat = 0 ∨ (a - p).toNat = 1 ∨ (a - p).toNat = 2 ∨ (a - p).toNat = 3 ∨
      (a - p).toNat = 4 ∨ (a - p).toNat = 5 ∨ (a - p).toNat = 6 ∨ (a - p).toNat = 7 := by omega
  unfold writeU64 writeU8Bv writeU8
  cases h7 : (a == p + 7#64)
  · cases h6 : (a == p + 6#64)
    · cases h5 : (a == p + 5#64)
      · cases h4 : (a == p + 4#64)
        · cases h3 : (a == p + 3#64)
          · cases h2 : (a == p + 2#64)
            · cases h1 : (a == p + 1#64)
              · cases h0 : (a == p)
                · exfalso
                  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at haP
                  · rw [BitVec.add_zero] at haP; subst haP; simp at h0
                  · subst haP; simp at h1
                  · subst haP; simp at h2
                  · subst haP; simp at h3
                  · subst haP; simp at h4
                  · subst haP; simp at h5
                  · subst haP; simp at h6
                  · subst haP; simp at h7
                · rfl
              · rfl
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

private theorem writeU64_comm_disjoint_ranges (m : Mem) (p q v1 v2 : BitVec 64)
    (r1 r2 : MemRange) (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true)
    (hDisj : rangesDisjointB r1 r2 = true)
    (hp : ∀ k : Nat, k < 8 → inRange (p + BitVec.ofNat 64 k) r1)
    (hq : ∀ k : Nat, k < 8 → inRange (q + BitVec.ofNat 64 k) r2) :
    writeU64 (writeU64 m p v1) q v2 = writeU64 (writeU64 m q v2) p v1 := by
  funext a
  by_cases ha1 : inRange a (p, 8#64)
  · have hNotQ : ¬ inRange a (q, 8#64) := by
      intro ha2
      simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at ha1 ha2
      have hk1 : (a - p).toNat < 8 := by simpa [BitVec.toNat_ofNat] using ha1
      have hk2 : (a - q).toNat < 8 := by simpa [BitVec.toNat_ofNat] using ha2
      have haP : a = p + BitVec.ofNat 64 (a - p).toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := a.isLt; have := p.isLt; omega
      have haQ : a = q + BitVec.ofNat 64 (a - q).toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := a.isLt; have := q.isLt; omega
      exact rangesDisjointB_sound r1 r2 a hw1 hw2 hDisj
        (by rw [haP]; exact hp _ hk1) (by rw [haQ]; exact hq _ hk2)
    rw [writeU64_outside_byte _ q a v2 hNotQ]
    exact writeU64_overwrite_in_span m (writeU64 m q v2) p v1 a ha1
  · rw [writeU64_outside_byte _ p a v1 ha1]
    by_cases ha2 : inRange a (q, 8#64)
    · exact writeU64_overwrite_in_span (writeU64 m p v1) m q v2 a ha2
    · rw [writeU64_outside_byte _ q a v2 ha2, writeU64_outside_byte _ p a v1 ha1,
          writeU64_outside_byte _ q a v2 ha2]

private theorem commitWritesMem_append (m : Mem) (l1 l2 : List TsoWrite) :
    commitWritesMem m (l1 ++ l2) = commitWritesMem (commitWritesMem m l1) l2 := by
  induction l1 generalizing m with
  | nil => rfl
  | cons w ws ih => exact ih (writeU64 m w.addr w.val)

private theorem commitWritesMem_comm_disjoint (m : Mem) (l1 l2 : List TsoWrite)
    (r1 r2 : MemRange) (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true)
    (hDisj : rangesDisjointB r1 r2 = true)
    (hl1 : ∀ w ∈ l1, WriteInArena w r1)
    (hl2 : ∀ w ∈ l2, WriteInArena w r2) :
    commitWritesMem (commitWritesMem m l1) l2 = commitWritesMem (commitWritesMem m l2) l1 := by
  induction l1 generalizing m with
  | nil => rfl
  | cons w1 ws1 ih1 =>
    have hComm1 : ∀ (m0 : Mem) (l : List TsoWrite), (∀ w ∈ l, WriteInArena w r2) →
        commitWritesMem (writeU64 m0 w1.addr w1.val) l =
        writeU64 (commitWritesMem m0 l) w1.addr w1.val := by
      intro m0 l hl
      induction l generalizing m0 with
      | nil => rfl
      | cons w2 ws2 ih2 =>
        dsimp only [commitWritesMem]
        rw [writeU64_comm_disjoint_ranges m0 w1.addr w2.addr w1.val w2.val r1 r2 hw1 hw2 hDisj
              (hl1 w1 (List.mem_cons_self ..)) (hl w2 (List.mem_cons_self ..))]
        exact ih2 (writeU64 m0 w2.addr w2.val) (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    dsimp only [commitWritesMem]
    rw [ih1 (writeU64 m w1.addr w1.val) (fun w hw => hl1 w (List.mem_cons_of_mem _ hw))]
    rw [hComm1 m l2 hl2]

private theorem tsoDrainN_exact_len (s : TsoState) (c : CoreId) :
    (tsoDrainN (s.sb c).length s c).sharedMem = commitWritesMem s.sharedMem (s.sb c) := by
  suffices h : ∀ (l : List TsoWrite) (st : TsoState), st.sb c = l →
      (tsoDrainN l.length st c).sharedMem = commitWritesMem st.sharedMem l from
    h (s.sb c) s rfl
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons w ws ih =>
    intro st hsb
    dsimp only [List.length, tsoDrainN, tsoDrain]
    rw [hsb]
    dsimp only
    exact ih _ (by simp)

private theorem sbLookupNewest_append_none (l1 l2 : List TsoWrite) (a : BitVec 64)
    (hNone : sbLookupNewest l2 a = none) :
    sbLookupNewest (l1 ++ l2) a = sbLookupNewest l1 a := by
  induction l1 with
  | nil => exact hNone
  | cons w ws ih =>
    dsimp only [List.cons_append, sbLookupNewest]
    rw [ih]

private theorem sbLookupNewest_none_of_disjoint (l : List TsoWrite) (a : BitVec 64)
    (r1 r2 : MemRange) (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true)
    (hDisj : rangesDisjointB r1 r2 = true)
    (ha : inRange a r1) (hl : ∀ w ∈ l, WriteInArena w r2) :
    sbLookupNewest l a = none := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    dsimp only [sbLookupNewest]
    rw [ih (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))]
    have hNe : w.addr ≠ a := by
      intro hEq
      have hw0 : inRange w.addr r2 := by
        simpa [BitVec.add_zero] using hl w (List.mem_cons_self ..) 0 (by decide)
      rw [hEq] at hw0
      exact rangesDisjointB_sound r1 r2 a hw1 hw2 hDisj ha hw0
    simp [beq_false_of_ne hNe]

private theorem commitWritesMem_frame_preserved (m : Mem) (l : List TsoWrite) (arena : MemRange)
    (hl : ∀ w ∈ l, WriteInArena w arena) :
    memFramePreserved m (commitWritesMem m l) [arena] := by
  induction l generalizing m with
  | nil => exact memFramePreserved_refl m [arena]
  | cons w ws ih =>
    have hStep : memFramePreserved m (writeU64 m w.addr w.val) [arena] := by
      intro a ha
      apply writeU64_outside_byte
      intro hInW
      simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at hInW
      have hk : (a - w.addr).toNat < 8 := by simpa [BitVec.toNat_ofNat] using hInW
      have haW : a = w.addr + BitVec.ofNat 64 (a - w.addr).toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := a.isLt; have := w.addr.isLt; omega
      have hInA : inRange a arena := by
        rw [haW]; exact hl w (List.mem_cons_self ..) _ hk
      exact ha arena (List.mem_cons_self ..) hInA
    exact memFramePreserved_trans hStep
      (ih (writeU64 m w.addr w.val) (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw')))

private theorem sb_producer_writes_in_ring {L : RingLayout} (hWf : WfLayout L)
    (m0 : Mem) {s : SpscTsoState L} (hReach : TsoSteps L (spscInit L m0) s) :
    ∀ w ∈ s.tso.sb .producer, WriteInArena w L.ringRange := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  have hCap := hWf.hCapBound
  have hOwn := (smp_tso_ownership_disjoint_zero_data_race L hWf m0 s hReach).2.2.1
  intro w hw k hk
  rcases hOwn w hw with hT | ⟨idx, _, _, hS, _⟩
  · rw [hT]; exact inRange_base_off_of_ring L hWf 64 (by unfold RingLayout.ringBytes; omega) k hk
  · rw [hS]
    have hMod : idx % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
    exact inRange_base_off_of_ring L hWf (128 + idx % L.cap * 8)
      (by unfold RingLayout.ringBytes; omega) k hk

private theorem sb_consumer_writes_in_ring {L : RingLayout} (hWf : WfLayout L)
    (m0 : Mem) {s : SpscTsoState L} (hReach : TsoSteps L (spscInit L m0) s) :
    ∀ w ∈ s.tso.sb .consumer, WriteInArena w L.ringRange := by
  have hCap := hWf.hCapBound
  have hOwn := (smp_tso_ownership_disjoint_zero_data_race L hWf m0 s hReach).2.2.2.1
  intro w hw k hk
  rw [hOwn w hw]
  simpa [RingLayout.headAddr, BitVec.add_zero] using
    inRange_base_off_of_ring L hWf 0 (by unfold RingLayout.ringBytes; omega) k hk

/-- **P2-2 Closure (`tso_buffered_local_writes_equiv_and_safe_drain`)**:
Explicit TSO store-buffer equivalence & safe-drain theorem for local arena writes on BOTH cores:
- **Producer local arena (`L.prodArena`)**: queuing any finite sequence `wsP` of local writes
  inside `L.prodArena` into `s.tso.sb .producer` (even behind undrained `canonicalProdWrites`!):
  1. Leaves EVERY `tsoRead` on `.consumer` bit-for-bit unchanged (zero remote visibility),
  2. Leaves EVERY `tsoRead` on `.producer` for `L.ringRange` addresses (`headAddr`, `tailAddr`,
     `slotAddr i`) bit-for-bit unchanged,
  3. Drains in strict FIFO order (`tsoDrainN`) to the EXACT SAME `sharedMem` as committing `wsP`
     via `TsoStep.prodLocalExec` and then draining `s.tso.sb .producer`, AND `TsoStep.prodLocalExec`
     preserves `SpscTsoInv L`!
- **Consumer local arena (`L.consArena`)**: symmetrically, queuing any finite sequence `wsC` of
  local writes inside `L.consArena` into `s.tso.sb .consumer` (even behind undrained `headAddr`
  writes!) leaves EVERY remote `.producer` `tsoRead` and EVERY local `.consumer` ring `tsoRead`
  bit-for-bit unchanged, and drains in strict FIFO order to the EXACT SAME `sharedMem` as
  committing `wsC` directly and then draining `s.tso.sb .consumer` (and when `activeConsSlot = some c`,
  matches `TsoStep.consLocalExec` and preserves `SpscTsoInv L`)! -/
theorem tso_buffered_local_writes_equiv_and_safe_drain
    (L : RingLayout) (hWf : WfLayout L) (m0 : Mem) (s : SpscTsoState L)
    (hReach : TsoSteps L (spscInit L m0) s)
    (wsP wsC : List TsoWrite)
    (hWsP : ∀ w ∈ wsP, WriteInArena w L.prodArena)
    (hWsC : ∀ w ∈ wsC, WriteInArena w L.consArena) :
    let tsoWithP : TsoState :=
      { s.tso with sb := fun c => if c == .producer then s.tso.sb .producer ++ wsP else s.tso.sb c }
    let tsoWithC : TsoState :=
      { s.tso with sb := fun c => if c == .consumer then s.tso.sb .consumer ++ wsC else s.tso.sb c }
    let sProdDirect : SpscTsoState L :=
      { s with tso := { s.tso with sharedMem := commitWritesMem s.tso.sharedMem wsP } }
    -- Producer buffered local writes: remote invisibility + local ring invariance + FIFO drain equivalence
    (∀ a, tsoRead tsoWithP .consumer a = tsoRead s.tso .consumer a) ∧
    (∀ a, inRange a L.ringRange → tsoRead tsoWithP .producer a = tsoRead s.tso .producer a) ∧
    ((tsoDrainN (tsoWithP.sb .producer).length tsoWithP .producer).sharedMem =
     (tsoDrainN (sProdDirect.tso.sb .producer).length sProdDirect.tso .producer).sharedMem) ∧
    TsoStep L s sProdDirect ∧
    SpscTsoInv L sProdDirect ∧
    -- Consumer buffered local writes: remote invisibility + local ring invariance + FIFO drain equivalence
    (∀ a, tsoRead tsoWithC .producer a = tsoRead s.tso .producer a) ∧
    (∀ a, inRange a L.ringRange → tsoRead tsoWithC .consumer a = tsoRead s.tso .consumer a) ∧
    ((tsoDrainN (tsoWithC.sb .consumer).length tsoWithC .consumer).sharedMem =
     (tsoDrainN (s.tso.sb .consumer).length
       { s.tso with sharedMem := commitWritesMem s.tso.sharedMem wsC } .consumer).sharedMem) ∧
    (∀ c, s.activeConsSlot = some c →
      let sConsDirect : SpscTsoState L :=
        { s with tso := { s.tso with sharedMem := commitWritesMem s.tso.sharedMem wsC } }
      TsoStep L s sConsDirect ∧ SpscTsoInv L sConsDirect) := by
  have hInv := spscTsoInv_steps hWf (spscTsoInv_init L hWf m0) hReach
  have hProdRing := sb_producer_writes_in_ring hWf m0 hReach
  have hConsRing := sb_consumer_writes_in_ring hWf m0 hReach
  have hFrameP : memFramePreserved s.tso.sharedMem (commitWritesMem s.tso.sharedMem wsP) [L.prodArena] :=
    commitWritesMem_frame_preserved s.tso.sharedMem wsP L.prodArena hWsP
  have hStepP : TsoStep L s { s with tso := { s.tso with sharedMem := commitWritesMem s.tso.sharedMem wsP } } :=
    TsoStep.prodLocalExec s (commitWritesMem s.tso.sharedMem wsP) hFrameP
  refine ⟨?_, ?_, ?_, hStepP, spscTsoInv_step hWf hInv hStepP, ?_, ?_, ?_, ?_⟩
  · intro a; unfold tsoRead; simp
  · intro a ha
    unfold tsoRead
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [sbLookupNewest_append_none _ _ a
      (sbLookupNewest_none_of_disjoint wsP a L.ringRange L.prodArena hWf.hRingNoW hWf.hProdNoW hWf.hDisjRP ha hWsP)]
  · rw [tsoDrainN_exact_len, tsoDrainN_exact_len]
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [commitWritesMem_append]
    exact commitWritesMem_comm_disjoint s.tso.sharedMem (s.tso.sb .producer) wsP
      L.ringRange L.prodArena hWf.hRingNoW hWf.hProdNoW hWf.hDisjRP hProdRing hWsP
  · intro a; unfold tsoRead; simp
  · intro a ha
    unfold tsoRead
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [sbLookupNewest_append_none _ _ a
      (sbLookupNewest_none_of_disjoint wsC a L.ringRange L.consArena hWf.hRingNoW hWf.hConsNoW hWf.hDisjRC ha hWsC)]
  · rw [tsoDrainN_exact_len
          { s.tso with sb := fun c => if c == .consumer then s.tso.sb .consumer ++ wsC else s.tso.sb c }
          .consumer,
        tsoDrainN_exact_len
          { s.tso with sharedMem := commitWritesMem s.tso.sharedMem wsC }
          .consumer]
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [commitWritesMem_append]
    exact commitWritesMem_comm_disjoint s.tso.sharedMem (s.tso.sb .consumer) wsC
      L.ringRange L.consArena hWf.hRingNoW hWf.hConsNoW hWf.hDisjRC hConsRing hWsC
  · intro c hAct
    have hFrameC0 : memFramePreserved s.tso.sharedMem (commitWritesMem s.tso.sharedMem wsC) [L.consArena] :=
      commitWritesMem_frame_preserved s.tso.sharedMem wsC L.consArena hWsC
    have hFrameC : memFramePreserved s.tso.sharedMem (commitWritesMem s.tso.sharedMem wsC)
        [L.consArena, L.slotRange (c % L.cap)] :=
      fun a ha => hFrameC0 a (fun r hr => ha r (by simp only [List.mem_singleton] at hr; subst r; exact List.mem_cons_self ..))
    have hStepC := TsoStep.consLocalExec s c (commitWritesMem s.tso.sharedMem wsC) hAct hFrameC
    exact ⟨hStepC, spscTsoInv_step hWf hInv hStepC⟩

end NobleSmpTsoSpscE2E
