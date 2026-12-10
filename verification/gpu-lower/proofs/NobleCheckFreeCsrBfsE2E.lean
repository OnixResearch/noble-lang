/-
  NobleCheckFreeCsrBfsE2E.lean
  ============================
  Wave 15 Goose-Inspired Track #1: Verified `checkfree` Validated-Index Domain
  (`u32 in nodes`, `u32 upto edges`) CSR Graph BFS with Statically-Elided
  Inner-Loop Bounds Checks & Verbatim 2,790-Byte RegAlloc x86-64 Machine-Byte Proof
  (`csr_bfs_checkfree_exec`).

  Inspired by Goose (`aardappel/goose`) validated index domains + `checkfree fn bfs`:
  - `op = 0` (`validate_csr`): validates `CsrValid` ONCE at the boundary (`1 ≤ num_nodes ≤ 1024`,
    `num_edges ≤ 4096`, `row_offsets[0] = 0`, monotone `row_offsets[u] ≤ row_offsets[u+1] ≤ num_edges`,
    `row_offsets[num_nodes] = num_edges`, and `col_idx[e] < num_nodes`), returning `0` iff valid
    and `-22` (`0xffffffffffffffea`) fail-closed with ZERO mutation otherwise.
  - `op = 1` (`bfs_checkfree`): executes CSR BFS with ZERO per-edge or per-vertex bounds checks
    or masks inside the hot inner relaxation loop; proved memory-safe (`SWStmtSafe`) purely from
    `CsrValid` + `DisjointGraphWork` (via injective vertex-discovery pigeonhole `q_tail < num_nodes`),
    proved bit-for-bit equivalent to `op = 2` (`bfs_checked`), and proved to satisfy `dist[src] = 0`
    and the BFS shortest-path triangle inequality (`dist[v] ≤ dist[u] + 1`) on all reached vertices.
  - `op = 2` (`bfs_checked`): exact same BFS WITH defensive per-edge bounds checks
    (`e < num_edges`, `v < num_nodes`, `q_tail < num_nodes`), memory-safe even on hostile CSRs.
  - Invalid `op ∉ {0, 1, 2}`: returns `-44` (`0xffffffffffffffd4`) fail-closed with ZERO mutation.

  Imports `X86_64StoreWorldSem` and `X86_64RegAllocLinkedSem` strictly read-only.
  Verification discipline:
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh --verbose NobleCheckFreeCsrBfsE2E`.
-/

import X86_64StoreWorldSem
import X86_64RegAllocLinkedSem

namespace NobleCheckFreeCsrBfsE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem
open X86_64RegAllocSem (Gpr)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, RALinkedPlan & 2,790-Byte
               x86-64 Machine Code for `csr_bfs_checkfree_exec`
    ============================================================================ -/

private def csrBfsPrologueL : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.setConst 4 (0x0000000000000000#64))
        (.pair
          (.setConst 5 (0x0000000000000001#64))
          (.setConst 6 (0x0000000000000002#64))))
      (.pair
        (.setConst 7 (0x0000000000000004#64))
        (.pair
          (.setConst 8 (0x0000000000000008#64))
          (.setConst 9 (0x000000000000000c#64)))))
    (.pair
      (.pair
        (.setConst 10 (0x0000000000000400#64))
        (.pair
          (.setConst 11 (0x0000000000001000#64))
          (.setConst 12 (0x0000000000001010#64))))
      (.pair
        (.setConst 13 (0x00000000ffffffff#64))
        (.pair
          (.setConst 14 (0xffffffffffffffea#64))
          (.binOp .add 15 0 8))))

private def csrBfsPrologueR1 : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .add 16 0 9)
      (.pair
        (.binOp .add 17 0 12)
        (.binOp .add 18 1 11)))
    (.pair
      (.setConst 19 (0xffffffffffffffd4#64))
      (.pair
        (.setConst 20 (0x0000000000000000#64))
        (.setConst 21 (0x0000000000000000#64))))

private def csrBfsPrologueR2Init : StoreWorldStmt :=
  .pair
    (.setConst 22 (0x0000000000000000#64))
    (.pair
      (.setConst 23 (0x0000000000000000#64))
      (.setConst 24 (0x0000000000000000#64)))

private def op0RowLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 42 41 6)
      (.pair
        (.load .ram .u32 43 15 42)
        (.load .ram .u32 44 16 42)))
    (.pair
      (.pair
        (.binOp .ule 45 43 44)
        (.binOp .ule 46 44 28))
      (.pair
        (.binOp .band 47 45 46)
        (.binOp .band 39 39 47)))

private def op0EdgeLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 49 48 6)
      (.load .ram .u32 50 17 49))
    (.pair
      (.binOp .ult 51 50 27)
      (.binOp .band 39 39 51))

private def op0CheckedBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.load .ram .u32 34 15 4)
        (.binOp .eq 35 34 4))
      (.pair
        (.binOp .shl 36 27 6)
        (.pair
          (.load .ram .u32 37 15 36)
          (.binOp .eq 38 37 28))))
    (.pair
      (.pair
        (.setConst 39 (0x0000000000000000#64))
        (.pair
          (.binOp .band 40 35 38)
          (.copy 39 40)))
      (.pair
        (.forLoop 27 41 op0RowLoopBody)
        (.pair
          (.forLoop 28 48 op0EdgeLoopBody)
          (.ifNz 39 (.copy 19 4) .nop))))

private def op0Body : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.copy 19 14)
        (.load .ram .u32 27 0 4))
      (.pair
        (.load .ram .u32 28 0 7)
        (.binOp .ule 29 5 27)))
    (.pair
      (.pair
        (.binOp .ule 30 27 10)
        (.binOp .ule 31 28 11))
      (.pair
        (.binOp .band 32 29 30)
        (.pair
          (.binOp .band 33 32 31)
          (.ifNz 33 op0CheckedBody .nop))))

private def op1InitLoopBody : StoreWorldStmt :=
  .pair
    (.binOp .shl 23 59 6)
    (.store .ram .u32 1 23 13)

private def op1InnerLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 23 69 6)
      (.pair
        (.load .ram .u32 22 68 23)
        (.binOp .shl 23 22 6)))
    (.pair
      (.load .ram .u32 24 1 23)
      (.pair
        (.binOp .eq 24 24 13)
        (.ifNz 24
          (.pair
            (.pair
              (.store .ram .u32 1 23 25)
              (.binOp .shl 23 21 6))
            (.pair
              (.store .ram .u32 18 23 22)
              (.binOp .add 21 21 5)))
          .nop)))

private def op1OuterLoopBody : StoreWorldStmt :=
  .pair
    (.binOp .ult 61 20 21)
    (.ifNz 61
      (.pair
        (.pair
          (.pair
            (.binOp .shl 23 20 6)
            (.pair
              (.load .ram .u32 62 18 23)
              (.binOp .add 20 20 5)))
          (.pair
            (.binOp .shl 23 62 6)
            (.pair
              (.load .ram .u32 63 1 23)
              (.binOp .add 25 63 5))))
        (.pair
          (.pair
            (.load .ram .u32 64 15 23)
            (.pair
              (.load .ram .u32 65 16 23)
              (.binOp .sub 66 65 64)))
          (.pair
            (.binOp .shl 67 64 6)
            (.pair
              (.binOp .add 68 17 67)
              (.forLoop 66 69 op1InnerLoopBody)))))
      .nop)

private def op1RunBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.forLoop 53 59 op1InitLoopBody)
        (.binOp .shl 23 3 6))
      (.pair
        (.store .ram .u32 1 23 4)
        (.store .ram .u32 18 4 3)))
    (.pair
      (.pair
        (.copy 20 4)
        (.copy 21 5))
      (.pair
        (.forLoop 53 60 op1OuterLoopBody)
        (.copy 19 21)))

private def op1Body : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.copy 19 14)
        (.load .ram .u32 53 0 4))
      (.pair
        (.binOp .ule 54 5 53)
        (.binOp .ule 55 53 10)))
    (.pair
      (.pair
        (.binOp .ult 56 3 53)
        (.binOp .band 57 54 55))
      (.pair
        (.binOp .band 58 57 56)
        (.ifNz 58 op1RunBody .nop)))

private def op2InitLoopBody : StoreWorldStmt :=
  .pair
    (.binOp .shl 23 80 6)
    (.store .ram .u32 1 23 13)

private def op2InnerLoopBody : StoreWorldStmt :=
  .pair
    (.binOp .add 95 88 94)
    (.pair
      (.binOp .ult 24 95 72)
      (.ifNz 24
        (.pair
          (.pair
            (.binOp .shl 23 95 6)
            (.load .ram .u32 22 17 23))
          (.pair
            (.binOp .ult 24 22 71)
            (.ifNz 24
              (.pair
                (.pair
                  (.binOp .shl 23 22 6)
                  (.load .ram .u32 24 1 23))
                (.pair
                  (.binOp .eq 24 24 13)
                  (.ifNz 24
                    (.pair
                      (.store .ram .u32 1 23 25)
                      (.pair
                        (.binOp .ult 24 21 71)
                        (.ifNz 24
                          (.pair
                            (.binOp .shl 23 21 6)
                            (.pair
                              (.store .ram .u32 18 23 22)
                              (.binOp .add 21 21 5)))
                          .nop)))
                    .nop)))
              .nop)))
        .nop))

private def op2OuterLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .ult 82 20 21)
      (.binOp .ult 83 20 71))
    (.pair
      (.binOp .band 84 82 83)
      (.ifNz 84
        (.pair
          (.pair
            (.binOp .shl 23 20 6)
            (.load .ram .u32 85 18 23))
          (.pair
            (.binOp .add 20 20 5)
            (.pair
              (.binOp .ult 86 85 71)
              (.ifNz 86
                (.pair
                  (.pair
                    (.pair
                      (.binOp .shl 23 85 6)
                      (.load .ram .u32 87 1 23))
                    (.pair
                      (.binOp .add 25 87 5)
                      (.load .ram .u32 88 15 23)))
                  (.pair
                    (.pair
                      (.load .ram .u32 89 16 23)
                      (.binOp .ule 90 88 89))
                    (.pair
                      (.binOp .ule 91 89 72)
                      (.pair
                        (.binOp .band 92 90 91)
                        (.ifNz 92
                          (.pair
                            (.binOp .sub 93 89 88)
                            (.forLoop 93 94 op2InnerLoopBody))
                          .nop)))))
                .nop))))
        .nop))

private def op2RunBody : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.forLoop 71 80 op2InitLoopBody)
        (.binOp .shl 23 3 6))
      (.pair
        (.store .ram .u32 1 23 4)
        (.store .ram .u32 18 4 3)))
    (.pair
      (.pair
        (.copy 20 4)
        (.copy 21 5))
      (.pair
        (.forLoop 71 81 op2OuterLoopBody)
        (.copy 19 21)))

private def op2Body : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.copy 19 14)
        (.load .ram .u32 71 0 4))
      (.pair
        (.load .ram .u32 72 0 7)
        (.pair
          (.binOp .ule 73 5 71)
          (.binOp .ule 74 71 10))))
    (.pair
      (.pair
        (.binOp .ule 75 72 11)
        (.pair
          (.binOp .ult 76 3 71)
          (.binOp .band 77 73 74)))
      (.pair
        (.binOp .band 78 77 75)
        (.pair
          (.binOp .band 79 78 76)
          (.ifNz 79 op2RunBody .nop))))

/-- Exact `StoreWorldProg` AST of `kernels/graph/csr_bfs_checkfree.nssa`
(`csr_bfs_checkfree_exec`: 96 slots, 768 B baseline frame, retSlot 19, 0 callees). -/
def csrBfsProg : StoreWorldProg where
  numSlots := 96
  frameBytes := 768
  retSlot := 19
  body :=
    .pair
      csrBfsPrologueL
      (.pair
        csrBfsPrologueR1
        (.pair
          csrBfsPrologueR2Init
          (.pair
            (.setConst 25 (0x0000000000000000#64))
            (.pair
              (.binOp .eq 26 2 4)
              (.ifNz 26
                op0Body
                (.pair
                  (.binOp .eq 52 2 5)
                  (.ifNz 52
                    op1Body
                    (.pair
                      (.binOp .eq 70 2 6)
                      (.ifNz 70 op2Body .nop)))))))))

/-- Exact `StoreWorldEntryPre` for `csr_bfs_checkfree_exec`:
`%graph` (arg 0) read-only 20,496 B, `%work` (arg 1) writable 8,192 B, linear `World` token. -/
def csrBfsEntryPre : StoreWorldEntryPre where
  readableConst := [(0, 20496)]
  writableConst := [(1, 8192)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact canonical linked register-allocation plan (`RALinkedPlan`) emitted by
`noble-lower compile-store-world-regalloc --canonical-linked-pcc`
(96 slots, 288 B spill frame, 5 saved GPRs, 336 B static stack). -/
def csrBfsPlan : RALinkedPlan where
  numSlots := 96
  argCount := 4
  slotLocs := [
    RALinkedSlotLoc.spill 224, RALinkedSlotLoc.reg Gpr.r13, RALinkedSlotLoc.spill 248, RALinkedSlotLoc.spill 240,
    RALinkedSlotLoc.const (0x0000000000000000#64), RALinkedSlotLoc.const (0x0000000000000001#64),
    RALinkedSlotLoc.const (0x0000000000000002#64), RALinkedSlotLoc.const (0x0000000000000004#64),
    RALinkedSlotLoc.const (0x0000000000000008#64), RALinkedSlotLoc.const (0x000000000000000c#64),
    RALinkedSlotLoc.const (0x0000000000000400#64), RALinkedSlotLoc.const (0x0000000000001000#64),
    RALinkedSlotLoc.const (0x0000000000001010#64), RALinkedSlotLoc.const (0x00000000ffffffff#64),
    RALinkedSlotLoc.const (0xffffffffffffffea#64), RALinkedSlotLoc.spill 128,
    RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 24, RALinkedSlotLoc.reg Gpr.r15, RALinkedSlotLoc.spill 232,
    RALinkedSlotLoc.spill 32, RALinkedSlotLoc.reg Gpr.r10, RALinkedSlotLoc.reg Gpr.r11, RALinkedSlotLoc.reg Gpr.r8,
    RALinkedSlotLoc.reg Gpr.r9, RALinkedSlotLoc.spill 8, RALinkedSlotLoc.spill 160, RALinkedSlotLoc.spill 160,
    RALinkedSlotLoc.spill 168, RALinkedSlotLoc.spill 256, RALinkedSlotLoc.spill 264, RALinkedSlotLoc.spill 272,
    RALinkedSlotLoc.spill 280, RALinkedSlotLoc.spill 256, RALinkedSlotLoc.spill 256, RALinkedSlotLoc.spill 264,
    RALinkedSlotLoc.spill 256, RALinkedSlotLoc.spill 272, RALinkedSlotLoc.spill 256, RALinkedSlotLoc.spill 96,
    RALinkedSlotLoc.spill 272, RALinkedSlotLoc.spill 64, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 176,
    RALinkedSlotLoc.spill 152, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 176, RALinkedSlotLoc.spill 152,
    RALinkedSlotLoc.spill 72, RALinkedSlotLoc.spill 184, RALinkedSlotLoc.spill 192, RALinkedSlotLoc.spill 184,
    RALinkedSlotLoc.spill 64, RALinkedSlotLoc.spill 64, RALinkedSlotLoc.spill 72, RALinkedSlotLoc.spill 96,
    RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 152, RALinkedSlotLoc.spill 72, RALinkedSlotLoc.spill 80,
    RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 40,
    RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 200, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 200,
    RALinkedSlotLoc.spill 48, RALinkedSlotLoc.reg Gpr.rbx, RALinkedSlotLoc.reg Gpr.rbx, RALinkedSlotLoc.reg Gpr.rbx,
    RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 64, RALinkedSlotLoc.spill 72,
    RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 96, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 64,
    RALinkedSlotLoc.spill 88, RALinkedSlotLoc.spill 112, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 56,
    RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.spill 16,
    RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.spill 208,
    RALinkedSlotLoc.spill 216, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.reg Gpr.r12, RALinkedSlotLoc.reg Gpr.r14
  ]
  savedRegs := [Gpr.rbx, Gpr.r12, Gpr.r13, Gpr.r14, Gpr.r15]
  frameBytes := 288

/-- Exact 2,790-byte canonical register-allocated x86-64 machine code emitted by
`noble-lower compile-store-world-regalloc --canonical-linked-pcc` for `csr_bfs_checkfree_exec`
(88 chunks of `≤ 32` bytes for strict 8 MiB `nanoda_bin` stack safety). -/
def csrBfsChunks : List (List UInt8) := [
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x20, 0x01, 0x00, 0x00, 0x48, 0x89, 0xbd, 0x20, 0xff, 0xff, 0xff, 0x49, 0x89, 0xf5, 0x48, 0x89],
  [0x95, 0x08, 0xff, 0xff, 0xff, 0x48, 0x89, 0x8d, 0x10, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x80, 0x48],
  [0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0xb9, 0x10, 0x10, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x10, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc7, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xdb, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0x48],
  [0x8b, 0x85, 0x08, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0x48],
  [0x85, 0xc0, 0x0f, 0x84, 0xe7, 0x02, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff],
  [0x31, 0xc9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85],
  [0x58, 0xff, 0xff, 0xff, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8d, 0x60, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x00, 0xff, 0xff, 0xff],
  [0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb9, 0x00, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xf8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x58],
  [0xff, 0xff, 0xff, 0xb9, 0x00, 0x10, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48],
  [0x8b, 0x8d, 0xf8, 0xfe, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0xe8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0xf0, 0xfe, 0xff, 0xff, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x12, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x80, 0x31, 0xc9, 0x40, 0x8b],
  [0x04, 0x08, 0x48, 0x89, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x00, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xf8, 0xfe],
  [0xff, 0xff, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0x80, 0x48, 0x8b, 0x8d, 0x00],
  [0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x58, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f],
  [0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x00, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x85, 0xf8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x00, 0xff, 0xff, 0xff],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x48, 0x89, 0x45, 0xa0, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x48],
  [0x8b, 0x8d, 0x60, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x85, 0x70, 0xff],
  [0xff, 0xff, 0x48, 0x8b, 0x45, 0x80, 0x48, 0x8b, 0x8d, 0x70, 0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x50, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48],
  [0x8b, 0x8d, 0x70, 0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x68, 0xff, 0xff, 0xff, 0x48],
  [0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x58, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8],
  [0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x50, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x50, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xa0, 0x48, 0x8b, 0x8d, 0x68, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0xff, 0xc0, 0x48, 0x89],
  [0x45, 0xc0, 0xe9, 0x34, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x8b, 0x8d, 0x58, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x69, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x45, 0xb8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x8d, 0x48, 0xff, 0xff, 0xff, 0x40],
  [0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x60, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xa0, 0x48, 0x8b, 0x8d, 0x48, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0xff],
  [0xc0, 0x48, 0x89, 0x45, 0xb8, 0xe9, 0x83, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xa0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0e, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff],
  [0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x1e, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x08, 0xff, 0xff, 0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xe6, 0x02, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48],
  [0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xc0, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xc0],
  [0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x00, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x45, 0xa0, 0x48, 0x8b, 0x85, 0x10, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b],
  [0x45, 0xb8, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x70, 0xff, 0xff, 0xff, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x44, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0x8b, 0x4d, 0xc0],
  [0x48, 0x39, 0xc8, 0x0f, 0x83, 0x33, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x48, 0xba],
  [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x40, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xb0, 0xe9, 0xbc, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x10],
  [0xff, 0xff, 0xff, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x31, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xf8, 0x31, 0xc9, 0x48],
  [0x8b, 0x95, 0x10, 0xff, 0xff, 0xff, 0x40, 0x89, 0x14, 0x08, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98],
  [0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9a, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe0, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45],
  [0xd8, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x69, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xf8],
  [0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xe0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xd8, 0xb9],
  [0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xd8, 0xb9, 0x01, 0x00, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0x80, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4c, 0x89],
  [0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b],
  [0x45, 0xd0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x8b, 0x8d, 0x38, 0xff, 0xff, 0xff, 0x48, 0x01, 0xc8, 0x48],
  [0x89, 0x45, 0xd0, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9d, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0],
  [0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xd0, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c],
  [0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f],
  [0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x3c, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x48, 0x8b, 0x55, 0xf8, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0xb9],
  [0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x4c, 0x89, 0xda, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x49, 0x89, 0xc2, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0xff, 0xc3, 0xe9, 0x53, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x98, 0x48, 0xff, 0xc0, 0x48, 0x89],
  [0x45, 0x98, 0xe9, 0x55, 0xfe, 0xff, 0xff, 0x4c, 0x89, 0xd0, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x08, 0xff],
  [0xff, 0xff, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0xf1, 0x03, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0x31, 0xc9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0xc3, 0x48, 0x8b, 0x85],
  [0x20, 0xff, 0xff, 0xff, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x89, 0xd8, 0xb9, 0x00, 0x04, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xd8, 0xb9],
  [0x00, 0x10, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x85, 0x10, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x92],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xa0, 0x48, 0x8b, 0x4d, 0xb8, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x26, 0x03],
  [0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x33, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x02, 0x00, 0x00],
  [0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x48, 0xba, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x40, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xa8, 0x48],
  [0xff, 0xc0, 0x48, 0x89, 0x45, 0xa8, 0xe9, 0xbd, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x10, 0xff, 0xff, 0xff, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8],
  [0x4c, 0x89, 0xc1, 0x31, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xf8, 0x31, 0xc9, 0x48, 0x8b, 0x95, 0x10, 0xff, 0xff, 0xff, 0x40, 0x89, 0x14, 0x08, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x41],
  [0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0x48, 0x8b, 0x45, 0x90, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x7e, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe0, 0x4c],
  [0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x2a, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x45, 0xe0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xe0],
  [0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc8],
  [0x48, 0x8b, 0x45, 0xc8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd7, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c],
  [0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0x80, 0x4c, 0x89],
  [0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0xf0, 0x48],
  [0x8b, 0x4d, 0x88, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x8b, 0x8d, 0x30, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x28, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85],
  [0x28, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x32, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0xc8, 0x45, 0x31, 0xe4, 0x4c],
  [0x89, 0xe0, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x0b, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xe1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xf0, 0x48],
  [0x8b, 0x4d, 0xd8, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0xda, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xf0, 0xb9, 0x02, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x9e, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8],
  [0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
  [0x49, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x5c, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xc1, 0x48, 0x8b, 0x55, 0xf8, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0x48, 0x89, 0xd9],
  [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x2e, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0],
  [0x49, 0x89, 0xc0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x4c, 0x89, 0xda, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0xe9, 0x00],
  [0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x49, 0xff, 0xc4, 0xe9, 0xe5, 0xfe, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9],
  [0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x90, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x72, 0xfd, 0xff, 0xff, 0x4c, 0x89, 0xd0, 0x48, 0x89, 0x85, 0x18],
  [0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x81, 0xc4, 0x20, 0x01, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41, 0x5e],
  [0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]

/-- Reflective independent machine-byte validation of the verbatim 2,790-byte x86-64 binary. -/
theorem csrBfs_validate_ralinked :
    validateRALinked csrBfsProg csrBfsPlan [] csrBfsChunks = true := rfl

/-- Concrete static stack bound for the regalloc x86-64 binary (`336 B` = 5 saved regs + rbp + 288 B frame). -/
theorem csrBfs_static_stack_bound :
    raStaticStackBound csrBfsPlan csrBfsProg [] = 336 := rfl

/-- Baseline unallocated StoreWorld static stack bound (`776 B`). -/
theorem csrBfs_sw_static_stack_bound :
    swStaticStackBound csrBfsProg [] = 776 := rfl

/-! ============================================================================
    SECTION 2: Validated-Index CSR Domain (`CsrValid`), Disjointness,
               BitVec/U32 Memory Lemmas & Elementary Pigeonhole
    ============================================================================ -/

/-- Unvisited sentinel distance (`0xFFFFFFFF`). -/
def UNVISITED_U32 : Nat := 4294967295

/-- Little-endian `u32` value at `base + byteOff`. -/
def u32At (m : Mem) (base : BitVec 64) (byteOff : Nat) : Nat :=
  (readU32 m (base + BitVec.ofNat 64 byteOff)).toNat

/-- CSR `row_offsets[u]` at `%graph + 8 + 4 * u`. -/
def rowOffAt (m : Mem) (graphBase : BitVec 64) (u : Nat) : Nat :=
  u32At m graphBase (8 + 4 * u)

/-- CSR `col_idx[e]` at `%graph + 4112 + 4 * e`. -/
def colIdxAt (m : Mem) (graphBase : BitVec 64) (e : Nat) : Nat :=
  u32At m graphBase (4112 + 4 * e)

/-- BFS `dist[u]` at `%work + 4 * u`. -/
def distAt (m : Mem) (workBase : BitVec 64) (u : Nat) : Nat :=
  u32At m workBase (4 * u)

/-- BFS `queue[i]` at `%work + 4096 + 4 * i`. -/
def queueAt (m : Mem) (workBase : BitVec 64) (i : Nat) : Nat :=
  u32At m workBase (4096 + 4 * i)

/-- **Validated-Index CSR Domain (`CsrValid`)**:
Goose-inspired boundary validity predicate (`u32 upto edges` row offsets + `u32 in nodes` edge targets):
1. `1 ≤ numNodes ≤ 1024`, `numEdges ≤ 4096`, matching header words at `[0..4)` and `[4..8)`.
2. `row_offsets[0] = 0` and `row_offsets[numNodes] = numEdges`.
3. Monotone bounded row offsets: `∀ u < numNodes, row_offsets[u] ≤ row_offsets[u + 1] ≤ numEdges`.
4. In-domain edge targets: `∀ e < numEdges, col_idx[e] < numNodes`. -/
def CsrValid (graphMem : Mem) (graphBase : BitVec 64) (numNodes numEdges : Nat) : Prop :=
  1 ≤ numNodes ∧ numNodes ≤ 1024 ∧
  numEdges ≤ 4096 ∧
  u32At graphMem graphBase 0 = numNodes ∧
  u32At graphMem graphBase 4 = numEdges ∧
  rowOffAt graphMem graphBase 0 = 0 ∧
  rowOffAt graphMem graphBase numNodes = numEdges ∧
  (∀ u, u < numNodes →
    rowOffAt graphMem graphBase u ≤ rowOffAt graphMem graphBase (u + 1) ∧
    rowOffAt graphMem graphBase (u + 1) ≤ numEdges) ∧
  (∀ e, e < numEdges → colIdxAt graphMem graphBase e < numNodes)

/-- Disjointness of `%graph` (`[graphBase, graphBase + 20496)`) and `%work` (`[workBase, workBase + 8192)`). -/
def DisjointGraphWork (graphBase workBase : BitVec 64) : Prop :=
  ∀ gOff wOff : Nat, gOff < 20496 → wOff < 8192 →
    graphBase + BitVec.ofNat 64 gOff ≠ workBase + BitVec.ofNat 64 wOff

/-- Byte-for-byte preservation of `%graph` (`20,496` bytes) between `mem0` and `mem`. -/
def GraphPreserved (mem0 mem : Mem) (graphBase : BitVec 64) : Prop :=
  ∀ gOff : Nat, gOff < 20496 →
    mem (graphBase + BitVec.ofNat 64 gOff) = mem0 (graphBase + BitVec.ofNat 64 gOff)

/-- Elementary pigeonhole principle (zero Mathlib): any injective map `g : [0, n) → [0, m)`
forces `n ≤ m`. Used to prove `q_tail < num_nodes` in `bfs_checkfree` with zero runtime check! -/
private theorem inj_range_le :
    ∀ (m n : Nat) (g : Nat → Nat),
      (∀ i, i < n → g i < m) →
      (∀ i j, i < n → j < n → i ≠ j → g i ≠ g j) →
      n ≤ m := by
  intro m
  induction m with
  | zero =>
    intro n g hlt _
    cases n with
    | zero => omega
    | succ k => have := hlt 0 (by omega); omega
  | succ m ih =>
    intro n g hlt hinj
    -- Check whether `m` appears in `{g 0, ..., g (n-1)}`.
    have hex : (∃ k, k < n ∧ g k = m) ∨ (∀ i, i < n → g i < m) := by
      clear ih hinj
      induction n with
      | zero => exact Or.inr (fun i hi => by omega)
      | succ n ihn =>
        rcases ihn (fun i hi => hlt i (by omega)) with ⟨k, hk, hgk⟩ | hall
        · exact Or.inl ⟨k, by omega, hgk⟩
        · have hn := hlt n (by omega)
          by_cases hgm : g n = m
          · exact Or.inl ⟨n, by omega, hgm⟩
          · exact Or.inr (fun i hi => by
              by_cases hin : i = n
              · subst hin; omega
              · exact hall i (by omega))
    rcases hex with ⟨k, hk, hgk⟩ | hall
    · cases n with
      | zero => omega
      | succ n' =>
        let g' : Nat → Nat := fun i => if i = k then g n' else g i
        have hlt' : ∀ i, i < n' → g' i < m := by
          intro i hi
          dsimp only [g']
          split
          · rename_i hik
            have hne : n' ≠ k := by omega
            have hgn := hlt n' (by omega)
            have hgnne : g n' ≠ m := by rw [← hgk]; exact hinj n' k (by omega) hk hne
            omega
          · rename_i hik
            have hgi := hlt i (by omega)
            have hgine : g i ≠ m := by rw [← hgk]; exact hinj i k (by omega) hk hik
            omega
        have hinj' : ∀ i j, i < n' → j < n' → i ≠ j → g' i ≠ g' j := by
          intro i j hi hj hij
          dsimp only [g']
          by_cases hik : i = k <;> by_cases hjk : j = k
          · omega
          · simp only [hik, hjk, ↓reduceIte]
            exact hinj n' j (by omega) (by omega) (by omega)
          · simp only [hik, hjk, ↓reduceIte]
            exact hinj i n' (by omega) (by omega) (by omega)
          · simp only [hik, hjk, ↓reduceIte]
            exact hinj i j (by omega) (by omega) hij
        have hle := ih n' g' hlt' hinj'
        omega
    · have hle := ih n g hall hinj
      omega

private theorem evalScalar_shl2_ofNat (x : Nat) (hx : x < 2 ^ 62) :
    evalScalarBinOp .shl (BitVec.ofNat 64 x) 2#64 = BitVec.ofNat 64 (4 * x) := by
  unfold evalScalarBinOp
  apply BitVec.eq_of_toNat_eq
  have hsh : ((2#64 : BitVec 64).toNat % 64) = 2 := by decide
  rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x * 2 ^ 2 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 4 * x < 2 ^ 64 by omega)]
  omega

private theorem bv64_shl2_mod64 (x : Nat) (hx : x < 2 ^ 62) :
    BitVec.ofNat 64 x <<< ((2#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (4 * x) :=
  evalScalar_shl2_ofNat x hx

private theorem bv64_add_ofNat_assoc (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

private theorem readU32_eq_of_bytes_eq {m1 m2 : Mem} {addr : BitVec 64}
    (h : ∀ k : Nat, k < 4 → m1 (addr + BitVec.ofNat 64 k) = m2 (addr + BitVec.ofNat 64 k)) :
    readU32 m1 addr = readU32 m2 addr := by
  have h0 : m1 addr = m2 addr := by simpa [BitVec.add_zero] using h 0 (by omega)
  have h1 : m1 (addr + 1#64) = m2 (addr + 1#64) := h 1 (by omega)
  have h2 : m1 (addr + 2#64) = m2 (addr + 2#64) := h 2 (by omega)
  have h3 : m1 (addr + 3#64) = m2 (addr + 3#64) := h 3 (by omega)
  unfold readU32
  rw [h0, h1, h2, h3]

private theorem writeU8_ne (m : Mem) (p q : BitVec 64) (v : UInt8) (hne : q ≠ p) :
    writeU8 m p v q = m q := by
  simp [writeU8, beq_false_of_ne hne]

private theorem writeU32_read_byte_disjoint (m : Mem) (p q : BitVec 64) (v : BitVec 32)
    (hne : ∀ k : Nat, k < 4 → q ≠ p + BitVec.ofNat 64 k) :
    writeU32 m p v q = m q := by
  unfold writeU32 writeU8Bv
  rw [writeU8_ne _ _ _ _ (hne 3 (by omega))]
  rw [writeU8_ne _ _ _ _ (hne 2 (by omega))]
  rw [writeU8_ne _ _ _ _ (hne 1 (by omega))]
  have h0 : q ≠ p := by simpa [BitVec.add_zero] using hne 0 (by omega)
  rw [writeU8_ne _ _ _ _ h0]

private theorem writeU32_readU32_disjoint (m : Mem) (p q : BitVec 64) (v : BitVec 32)
    (hne : ∀ j k : Nat, j < 4 → k < 4 → q + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 k) :
    readU32 (writeU32 m p v) q = readU32 m q := by
  apply readU32_eq_of_bytes_eq
  intro j hj
  exact writeU32_read_byte_disjoint m p (q + BitVec.ofNat 64 j) v (fun k hk => hne j k hj hk)

private theorem bv64_add_ne_of_off_ne (base : BitVec 64) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  have hbase := base.isLt
  omega

private theorem u32At_writeU32_same (m : Mem) (base : BitVec 64) (off : Nat) (v : BitVec 64)
    (hv : v.toNat < 2 ^ 32) :
    u32At (writeU32 m (base + BitVec.ofNat 64 off) (BitVec.extractLsb' 0 32 v)) base off = v.toNat := by
  unfold u32At
  rw [readU32_writeU32_same]
  simp [BitVec.extractLsb', Nat.mod_eq_of_lt hv]

private theorem u32At_writeU32_other (m : Mem) (base : BitVec 64) (off1 off2 : Nat) (v : BitVec 32)
    (h1 : off1 + 4 ≤ 8192) (h2 : off2 + 4 ≤ 8192)
    (hdisj : off2 + 4 ≤ off1 ∨ off1 + 4 ≤ off2) :
    u32At (writeU32 m (base + BitVec.ofNat 64 off1) v) base off2 = u32At m base off2 := by
  unfold u32At
  congr 1
  apply writeU32_readU32_disjoint
  intro j k hj hk
  rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
  exact bv64_add_ne_of_off_ne base (by omega) (by omega) (by omega)

private theorem graphPreserved_writeWork {mem0 mem : Mem} {graphBase workBase : BitVec 64}
    (hdisj : DisjointGraphWork graphBase workBase)
    (hpres : GraphPreserved mem0 mem graphBase)
    {wOff : Nat} (hw : wOff + 4 ≤ 8192) (v : BitVec 32) :
    GraphPreserved mem0 (writeU32 mem (workBase + BitVec.ofNat 64 wOff) v) graphBase := by
  intro gOff hg
  rw [writeU32_read_byte_disjoint]
  · exact hpres gOff hg
  · intro k hk
    rw [bv64_add_ofNat_assoc]
    exact hdisj gOff (wOff + k) hg (by omega)

private theorem u32At_of_graphPreserved {mem0 mem : Mem} {graphBase : BitVec 64}
    (hpres : GraphPreserved mem0 mem graphBase) {off : Nat} (hoff : off + 4 ≤ 20496) :
    u32At mem graphBase off = u32At mem0 graphBase off := by
  unfold u32At
  congr 1
  apply readU32_eq_of_bytes_eq
  intro k hk
  rw [bv64_add_ofNat_assoc]
  exact hpres (off + k) (by omega)

private theorem readLoadWidth_u32_eq (m : Mem) (base : BitVec 64) (off : Nat) :
    readLoadWidth m (base + BitVec.ofNat 64 off) .u32 = BitVec.ofNat 64 (u32At m base off) := by
  unfold readLoadWidth u32At
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_ofNat]

private theorem readLoadWidth_u32_zero (m : Mem) (base : BitVec 64) :
    readLoadWidth m (base + 0#64) .u32 = BitVec.ofNat 64 (u32At m base 0) := by
  simpa using readLoadWidth_u32_eq m base 0

private theorem inAnyRange_sub_u32 {base : BitVec 64} {len off : Nat} {ranges : List MemRange}
    (h : spanInRanges base (BitVec.ofNat 64 len) ranges)
    (hlen : len < 2 ^ 62) (hoff : off + 4 ≤ len) :
    inAnyRangeSpanB (base + BitVec.ofNat 64 off) 4 ranges = true := by
  apply spanInRanges_subspan h
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
    exact hoff
  · omega
  · decide

private theorem evalScalar_ule_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalScalarBinOp .ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      if a ≤ b then 1#64 else 0#64 := by
  simp only [evalScalarBinOp, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]

private theorem evalScalar_ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalScalarBinOp .ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      if a < b then 1#64 else 0#64 := by
  simp only [evalScalarBinOp, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem evalScalar_ult_bv_nat (x : BitVec 64) (b : Nat) (hb : b < 2 ^ 64) :
    evalScalarBinOp .ult x (BitVec.ofNat 64 b) = if x.toNat < b then 1#64 else 0#64 := by
  have h := evalScalar_ult_ofNat x.toNat b x.isLt hb
  rwa [bv64_ofNat_toNat] at h

private theorem evalScalar_ule_bv_nat (x : BitVec 64) (b : Nat) (hb : b < 2 ^ 64) :
    evalScalarBinOp .ule x (BitVec.ofNat 64 b) = if x.toNat ≤ b then 1#64 else 0#64 := by
  have h := evalScalar_ule_ofNat x.toNat b x.isLt hb
  rwa [bv64_ofNat_toNat] at h

private theorem evalScalar_ule_bv_bv (x y : BitVec 64) :
    evalScalarBinOp .ule x y = if x.toNat ≤ y.toNat then 1#64 else 0#64 := by
  have h := evalScalar_ule_ofNat x.toNat y.toNat x.isLt y.isLt
  rwa [bv64_ofNat_toNat, bv64_ofNat_toNat] at h

private theorem evalScalar_shl2_bv (x : BitVec 64) (hx : x.toNat < 2 ^ 62) :
    evalScalarBinOp .shl x 2#64 = BitVec.ofNat 64 (4 * x.toNat) := by
  have h := evalScalar_shl2_ofNat x.toNat hx
  rwa [bv64_ofNat_toNat] at h

private theorem evalScalar_eq_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalScalarBinOp .eq (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      if a = b then 1#64 else 0#64 := by
  simp only [evalScalarBinOp]
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
      exact h ht
    simp [h, beq_false_of_ne hne]

private theorem evalScalar_band_bool (p q : Bool) :
    evalScalarBinOp .band (if p then 1#64 else 0#64) (if q then 1#64 else 0#64) =
      if (p && q) then 1#64 else 0#64 := by
  cases p <;> cases q <;> rfl

private theorem bv_bool_ne_zero (p : Bool) :
    ((if p then 1#64 else 0#64) != 0#64) = p := by
  cases p <;> rfl

private theorem bv_bool_eq_one (p : Bool) :
    ((if p then 1#64 else 0#64) = 1#64) ↔ p = true := by
  cases p <;> simp

private theorem u32At_lt_2p32 (m : Mem) (base : BitVec 64) (off : Nat) :
    u32At m base off < 2 ^ 32 := (readU32 m _).isLt

/-! ============================================================================
    SECTION 3: Prologue Evaluation & Theorem 1 (`validate_csr_establishes_CsrValid`)
    ============================================================================ -/

/-- Exact slot environment after evaluating the shared prologue of `csrBfsProg`
(sets constants `4..14`, derived base pointers `15..18`, default `ret = -44`, locals `20..25`,
and `slot 26 = (op == 0)`). Performs zero memory loads or stores. -/
private def prologueEnv (graphBase workBase op src : BitVec 64) : SlotEnv :=
  fun s =>
    match s with
    | 0 => graphBase
    | 1 => workBase
    | 2 => op
    | 3 => src
    | 4 => 0#64
    | 5 => 1#64
    | 6 => 2#64
    | 7 => 4#64
    | 8 => 8#64
    | 9 => 12#64
    | 10 => 1024#64
    | 11 => 4096#64
    | 12 => 4112#64
    | 13 => 0x00000000ffffffff#64
    | 14 => 0xffffffffffffffea#64
    | 15 => graphBase + 8#64
    | 16 => graphBase + 12#64
    | 17 => graphBase + 4112#64
    | 18 => workBase + 4096#64
    | 19 => 0xffffffffffffffd4#64
    | 20 => 0#64
    | 21 => 0#64
    | 22 => 0#64
    | 23 => 0#64
    | 24 => 0#64
    | 25 => 0#64
    | 26 => if op == 0#64 then 1#64 else 0#64
    | _ => 0#64

private def dispatchStmt : StoreWorldStmt :=
  .ifNz 26
    op0Body
    (.pair
      (.binOp .eq 52 2 5)
      (.ifNz 52
        op1Body
        (.pair
          (.binOp .eq 70 2 6)
          (.ifNz 70 op2Body .nop))))

private theorem eval_prologue_step (graphBase workBase op src : BitVec 64) (mem : Mem) :
    evalStoreWorldStmt [] csrBfsProg.body (initSlotEnv graphBase workBase op src) { mem := mem } =
    evalStoreWorldStmt [] dispatchStmt (prologueEnv graphBase workBase op src) { mem := mem } := by
  have henv :
      evalStoreWorldStmt []
        (.pair csrBfsPrologueL
          (.pair csrBfsPrologueR1
            (.pair csrBfsPrologueR2Init
              (.pair (.setConst 25 0#64) (.binOp .eq 26 2 4)))))
        (initSlotEnv graphBase workBase op src) { mem := mem } =
      (prologueEnv graphBase workBase op src, { mem := mem }) := by
    apply Prod.ext
    · funext s
      simp only [evalStoreWorldStmt, csrBfsPrologueL, csrBfsPrologueR1, csrBfsPrologueR2Init,
        evalScalarBinOp, updateSlot, initSlotEnv, prologueEnv]
      match s with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
      | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => rfl
      | 26 =>
        simp only [beq_iff_eq]
        by_cases h : op = 0#64 <;> simp [h]
      | n + 27 => simp
    · rfl
  change evalStoreWorldStmt []
    (.pair csrBfsPrologueL
      (.pair csrBfsPrologueR1
        (.pair csrBfsPrologueR2Init
          (.pair (.setConst 25 0#64) (.pair (.binOp .eq 26 2 4) dispatchStmt)))))
    (initSlotEnv graphBase workBase op src) { mem := mem } = _
  simp only [evalStoreWorldStmt] at henv ⊢
  have h1 := congrArg Prod.fst henv
  have h2 := congrArg Prod.snd henv
  dsimp only at h1 h2
  rw [h1, h2]

private theorem safe_prologue_L (readable writable : List MemRange) (env : SlotEnv) (w : World) :
    SWStmtSafe [] readable writable csrBfsPrologueL env w := by
  simp [SWStmtSafe, csrBfsPrologueL]

private theorem safe_prologue_R1 (readable writable : List MemRange) (env : SlotEnv) (w : World) :
    SWStmtSafe [] readable writable csrBfsPrologueR1 env w := by
  simp [SWStmtSafe, csrBfsPrologueR1]

private theorem safe_prologue_R2Init (readable writable : List MemRange) (env : SlotEnv) (w : World) :
    SWStmtSafe [] readable writable csrBfsPrologueR2Init env w := by
  simp [SWStmtSafe, csrBfsPrologueR2Init]

private theorem safe_prologue_iff (readable writable : List MemRange)
    (graphBase workBase op src : BitVec 64) (mem : Mem) :
    SWStmtSafe [] readable writable csrBfsProg.body (initSlotEnv graphBase workBase op src) { mem := mem } ↔
    SWStmtSafe [] readable writable dispatchStmt (prologueEnv graphBase workBase op src) { mem := mem } := by
  have henv :
      evalStoreWorldStmt []
        (.pair csrBfsPrologueL
          (.pair csrBfsPrologueR1
            (.pair csrBfsPrologueR2Init
              (.pair (.setConst 25 0#64) (.binOp .eq 26 2 4)))))
        (initSlotEnv graphBase workBase op src) { mem := mem } =
      (prologueEnv graphBase workBase op src, { mem := mem }) := by
    apply Prod.ext
    · funext s
      simp only [evalStoreWorldStmt, csrBfsPrologueL, csrBfsPrologueR1, csrBfsPrologueR2Init,
        evalScalarBinOp, updateSlot, initSlotEnv, prologueEnv]
      match s with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
      | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => rfl
      | 26 =>
        simp only [beq_iff_eq]
        by_cases h : op = 0#64 <;> simp [h]
      | n + 27 => simp
    · rfl
  change SWStmtSafe [] readable writable
    (.pair csrBfsPrologueL
      (.pair csrBfsPrologueR1
        (.pair csrBfsPrologueR2Init
          (.pair (.setConst 25 0#64) (.pair (.binOp .eq 26 2 4) dispatchStmt)))))
    (initSlotEnv graphBase workBase op src) { mem := mem } ↔ _
  simp only [SWStmtSafe, safe_prologue_L, safe_prologue_R1, safe_prologue_R2Init, true_and]
  simp only [evalStoreWorldStmt] at henv ⊢
  have h1 := congrArg Prod.fst henv
  have h2 := congrArg Prod.snd henv
  dsimp only at h1 h2
  rw [h1, h2]

/-- Loop 1 invariant for `op = 0` (`validate_csr`): checks `row_offsets[u] ≤ row_offsets[u+1] ≤ ne`
for `u ∈ [base, base + k)` with zero memory mutation and full read safety when `base + k ≤ 1024`. -/
private theorem op0_row_loop_spec
    (readable writable : List MemRange) (graphBase : BitVec 64) (mem : Mem)
    (nn ne : Nat) (hne : ne ≤ 4096) :
    ∀ (base k : Nat) (env : SlotEnv) (ok0 : Bool),
      base + k ≤ 1024 →
      env 4 = 0#64 → env 6 = 2#64 →
      env 15 = graphBase + 8#64 → env 16 = graphBase + 12#64 →
      env 17 = graphBase + 4112#64 →
      env 19 = 0xffffffffffffffea#64 →
      env 27 = BitVec.ofNat 64 nn → env 28 = BitVec.ofNat 64 ne →
      env 39 = (if ok0 then 1#64 else 0#64) →
      env 41 = BitVec.ofNat 64 base →
      let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e1, w1) := evalStoreWorldStmt [] op0RowLoopBody e w0
        (updateSlot e1 41 (i + 1#64), w1)
      let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op0RowLoopBody e w0
      let res := evalSWForIter stepEval base k env { mem := mem }
      (spanInRanges graphBase 20496#64 readable →
        SWForIterSafe stepEval stepSafe base k env { mem := mem }) ∧
      res.2.mem = mem ∧
      res.1 4 = 0#64 ∧ res.1 6 = 2#64 ∧ res.1 17 = graphBase + 4112#64 ∧
      res.1 19 = 0xffffffffffffffea#64 ∧
      res.1 27 = BitVec.ofNat 64 nn ∧ res.1 28 = BitVec.ofNat 64 ne ∧
      ∃ ok1 : Bool,
        res.1 39 = (if ok1 then 1#64 else 0#64) ∧
        (ok1 = true ↔
          ok0 = true ∧
          ∀ u, base ≤ u → u < base + k →
            rowOffAt mem graphBase u ≤ rowOffAt mem graphBase (u + 1) ∧
            rowOffAt mem graphBase (u + 1) ≤ ne) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro env ok0 _ h4 h6 h15 h16 h17 h19 h27 h28 h39 _
    refine ⟨fun _ => trivial, rfl, h4, h6, h17, h19, h27, h28, ok0, h39, ?_⟩
    exact ⟨fun h => ⟨h, fun u hu1 hu2 => by omega⟩, fun h => h.1⟩
  | succ k ih =>
    intro env ok0 hbk h4 h6 h15 h16 h17 h19 h27 h28 h39 h41
    have hshl : evalScalarBinOp .shl (env 41) (env 6) = BitVec.ofNat 64 (4 * base) := by
      rw [h41, h6]; exact evalScalar_shl2_ofNat base (by omega)
    have haddr1 : env 15 + BitVec.ofNat 64 (4 * base) = graphBase + BitVec.ofNat 64 (8 + 4 * base) := by
      rw [h15]; exact bv64_add_ofNat_assoc graphBase 8 (4 * base)
    have haddr2 : env 16 + BitVec.ofNat 64 (4 * base) = graphBase + BitVec.ofNat 64 (8 + 4 * (base + 1)) := by
      rw [h16]
      have h := bv64_add_ofNat_assoc graphBase 12 (4 * base)
      rw [show 12 + 4 * base = 8 + 4 * (base + 1) by omega] at h
      exact h
    let ru := rowOffAt mem graphBase base
    let ru1 := rowOffAt mem graphBase (base + 1)
    have hru_lt : ru < 2 ^ 32 := u32At_lt_2p32 mem graphBase (8 + 4 * base)
    have hru1_lt : ru1 < 2 ^ 32 := u32At_lt_2p32 mem graphBase (8 + 4 * (base + 1))
    let stepB : Bool := decide (ru ≤ ru1) && decide (ru1 ≤ ne)
    let okNext : Bool := ok0 && stepB
    have hbodySafe : spanInRanges graphBase 20496#64 readable →
        SWStmtSafe [] readable writable op0RowLoopBody env { mem := mem } := by
      intro hgraph
      have hsafe1 : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (8 + 4 * base)) 4 readable = true :=
        inAnyRange_sub_u32 hgraph (by omega) (by omega)
      have hsafe2 : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (8 + 4 * (base + 1))) 4 readable = true :=
        inAnyRange_sub_u32 hgraph (by omega) (by omega)
      simp only [SWStmtSafe, op0RowLoopBody, evalStoreWorldStmt, updateSlot,
        LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        hshl, haddr1, haddr2, hsafe1, hsafe2, and_self]
    have hstepEq :
        let (e1, w1) := evalStoreWorldStmt [] op0RowLoopBody env { mem := mem }
        let e2 := updateSlot e1 41 (BitVec.ofNat 64 base + 1#64)
        w1.mem = mem ∧
        e2 4 = 0#64 ∧ e2 6 = 2#64 ∧ e2 15 = graphBase + 8#64 ∧ e2 16 = graphBase + 12#64 ∧
        e2 17 = graphBase + 4112#64 ∧ e2 19 = 0xffffffffffffffea#64 ∧
        e2 27 = BitVec.ofNat 64 nn ∧ e2 28 = BitVec.ofNat 64 ne ∧
        e2 39 = (if okNext then 1#64 else 0#64) ∧
        e2 41 = BitVec.ofNat 64 (base + 1) := by
      dsimp only
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h4]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h6]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h15]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h16]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h17]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h19]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h27]
      · simp [evalStoreWorldStmt, op0RowLoopBody, updateSlot, h28]
      · simp only [evalStoreWorldStmt, op0RowLoopBody, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [hshl, haddr1, haddr2, readLoadWidth_u32_eq, readLoadWidth_u32_eq, h28, h39]
        change evalScalarBinOp .band (if ok0 then 1#64 else 0#64)
          (evalScalarBinOp .band
            (evalScalarBinOp .ule (BitVec.ofNat 64 ru) (BitVec.ofNat 64 ru1))
            (evalScalarBinOp .ule (BitVec.ofNat 64 ru1) (BitVec.ofNat 64 ne))) =
          if okNext then 1#64 else 0#64
        rw [evalScalar_ule_ofNat ru ru1 (by omega) (by omega),
            evalScalar_ule_ofNat ru1 ne (by omega) (by omega)]
        have hb1 : (if ru ≤ ru1 then (1#64 : BitVec 64) else 0#64) =
            (if decide (ru ≤ ru1) then 1#64 else 0#64) := by
          by_cases h : ru ≤ ru1 <;> simp [h]
        have hb2 : (if ru1 ≤ ne then (1#64 : BitVec 64) else 0#64) =
            (if decide (ru1 ≤ ne) then 1#64 else 0#64) := by
          by_cases h : ru1 ≤ ne <;> simp [h]
        rw [hb1, hb2, evalScalar_band_bool, evalScalar_band_bool]
      · simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hstepEq with ⟨hwm, h4', h6', h15', h16', h17', h19', h27', h28', h39', h41'⟩
    have hrec := ih (base + 1)
      (updateSlot (evalStoreWorldStmt [] op0RowLoopBody env { mem := mem }).1 41 (BitVec.ofNat 64 base + 1#64))
      okNext (by omega) h4' h6' h15' h16' h17' h19' h27' h28' h39' h41'
    rcases hrec with ⟨hsafeRec, hmemRec, h4r, h6r, h17r, h19r, h27r, h28r, ok1, h39r, hiffRec⟩
    have hwEq : (evalStoreWorldStmt [] op0RowLoopBody env { mem := mem }).2 = { mem := mem } := rfl
    refine ⟨fun hgraph => ⟨hbodySafe hgraph, by dsimp only; rw [hwEq]; exact hsafeRec hgraph⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ok1, ?_, ?_⟩
    · simp only [evalSWForIter]; rw [hwEq]; exact hmemRec
    · simp only [evalSWForIter]; rw [hwEq]; exact h4r
    · simp only [evalSWForIter]; rw [hwEq]; exact h6r
    · simp only [evalSWForIter]; rw [hwEq]; exact h17r
    · simp only [evalSWForIter]; rw [hwEq]; exact h19r
    · simp only [evalSWForIter]; rw [hwEq]; exact h27r
    · simp only [evalSWForIter]; rw [hwEq]; exact h28r
    · simp only [evalSWForIter]; rw [hwEq]; exact h39r
    · rw [hiffRec]
      simp only [okNext, stepB, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hok0, hcur1, hcur2⟩, hrest⟩
        refine ⟨hok0, fun u hu1 hu2 => ?_⟩
        by_cases hub : u = base
        · subst hub; exact ⟨hcur1, hcur2⟩
        · exact hrest u (by omega) (by omega)
      · rintro ⟨hok0, hall⟩
        refine ⟨⟨hok0, hall base (by omega) (by omega)⟩, fun u hu1 hu2 => hall u (by omega) (by omega)⟩

/-- Loop 2 invariant for `op = 0` (`validate_csr`): checks `col_idx[e] < nn`
for `e ∈ [base, base + k)` with zero memory mutation and full read safety when `base + k ≤ 4096`. -/
private theorem op0_edge_loop_spec
    (readable writable : List MemRange) (graphBase : BitVec 64) (mem : Mem)
    (nn : Nat) (hnn : nn ≤ 1024) :
    ∀ (base k : Nat) (env : SlotEnv) (ok0 : Bool),
      base + k ≤ 4096 →
      env 4 = 0#64 → env 6 = 2#64 →
      env 17 = graphBase + 4112#64 →
      env 19 = 0xffffffffffffffea#64 →
      env 27 = BitVec.ofNat 64 nn →
      env 39 = (if ok0 then 1#64 else 0#64) →
      env 48 = BitVec.ofNat 64 base →
      let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e1, w1) := evalStoreWorldStmt [] op0EdgeLoopBody e w0
        (updateSlot e1 48 (i + 1#64), w1)
      let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op0EdgeLoopBody e w0
      let res := evalSWForIter stepEval base k env { mem := mem }
      (spanInRanges graphBase 20496#64 readable →
        SWForIterSafe stepEval stepSafe base k env { mem := mem }) ∧
      res.2.mem = mem ∧
      res.1 4 = 0#64 ∧ res.1 19 = 0xffffffffffffffea#64 ∧
      ∃ ok1 : Bool,
        res.1 39 = (if ok1 then 1#64 else 0#64) ∧
        (ok1 = true ↔
          ok0 = true ∧
          ∀ e, base ≤ e → e < base + k → colIdxAt mem graphBase e < nn) := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro env ok0 _ h4 _ _ h19 _ h39 _
    refine ⟨fun _ => trivial, rfl, h4, h19, ok0, h39, ?_⟩
    exact ⟨fun h => ⟨h, fun e he1 he2 => by omega⟩, fun h => h.1⟩
  | succ k ih =>
    intro env ok0 hbk h4 h6 h17 h19 h27 h39 h48
    have hshl : evalScalarBinOp .shl (env 48) (env 6) = BitVec.ofNat 64 (4 * base) := by
      rw [h48, h6]; exact evalScalar_shl2_ofNat base (by omega)
    have haddr : env 17 + BitVec.ofNat 64 (4 * base) = graphBase + BitVec.ofNat 64 (4112 + 4 * base) := by
      rw [h17]; exact bv64_add_ofNat_assoc graphBase 4112 (4 * base)
    let dst := colIdxAt mem graphBase base
    have hdst_lt : dst < 2 ^ 32 := u32At_lt_2p32 mem graphBase (4112 + 4 * base)
    let okNext : Bool := ok0 && decide (dst < nn)
    have hbodySafe : spanInRanges graphBase 20496#64 readable →
        SWStmtSafe [] readable writable op0EdgeLoopBody env { mem := mem } := by
      intro hgraph
      have hsafe : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (4112 + 4 * base)) 4 readable = true :=
        inAnyRange_sub_u32 hgraph (by omega) (by omega)
      simp only [SWStmtSafe, op0EdgeLoopBody, evalStoreWorldStmt, updateSlot,
        LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        hshl, haddr, hsafe, and_self]
    have hstepEq :
        let (e1, w1) := evalStoreWorldStmt [] op0EdgeLoopBody env { mem := mem }
        let e2 := updateSlot e1 48 (BitVec.ofNat 64 base + 1#64)
        w1.mem = mem ∧
        e2 4 = 0#64 ∧ e2 6 = 2#64 ∧ e2 17 = graphBase + 4112#64 ∧
        e2 19 = 0xffffffffffffffea#64 ∧ e2 27 = BitVec.ofNat 64 nn ∧
        e2 39 = (if okNext then 1#64 else 0#64) ∧
        e2 48 = BitVec.ofNat 64 (base + 1) := by
      dsimp only
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [evalStoreWorldStmt, op0EdgeLoopBody, updateSlot, h4]
      · simp [evalStoreWorldStmt, op0EdgeLoopBody, updateSlot, h6]
      · simp [evalStoreWorldStmt, op0EdgeLoopBody, updateSlot, h17]
      · simp [evalStoreWorldStmt, op0EdgeLoopBody, updateSlot, h19]
      · simp [evalStoreWorldStmt, op0EdgeLoopBody, updateSlot, h27]
      · simp only [evalStoreWorldStmt, op0EdgeLoopBody, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [hshl, haddr, readLoadWidth_u32_eq, h27, h39]
        change evalScalarBinOp .band (if ok0 then 1#64 else 0#64)
          (evalScalarBinOp .ult (BitVec.ofNat 64 dst) (BitVec.ofNat 64 nn)) =
          if okNext then 1#64 else 0#64
        rw [evalScalar_ult_ofNat dst nn (by omega) (by omega)]
        have hb : (if dst < nn then (1#64 : BitVec 64) else 0#64) =
            (if decide (dst < nn) then 1#64 else 0#64) := by
          by_cases h : dst < nn <;> simp [h]
        rw [hb, evalScalar_band_bool]
      · simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hstepEq with ⟨hwm, h4', h6', h17', h19', h27', h39', h48'⟩
    have hrec := ih (base + 1)
      (updateSlot (evalStoreWorldStmt [] op0EdgeLoopBody env { mem := mem }).1 48 (BitVec.ofNat 64 base + 1#64))
      okNext (by omega) h4' h6' h17' h19' h27' h39' h48'
    rcases hrec with ⟨hsafeRec, hmemRec, h4r, h19r, ok1, h39r, hiffRec⟩
    have hwEq : (evalStoreWorldStmt [] op0EdgeLoopBody env { mem := mem }).2 = { mem := mem } := rfl
    refine ⟨fun hgraph => ⟨hbodySafe hgraph, by dsimp only; rw [hwEq]; exact hsafeRec hgraph⟩,
      ?_, ?_, ?_, ok1, ?_, ?_⟩
    · simp only [evalSWForIter]; rw [hwEq]; exact hmemRec
    · simp only [evalSWForIter]; rw [hwEq]; exact h4r
    · simp only [evalSWForIter]; rw [hwEq]; exact h19r
    · simp only [evalSWForIter]; rw [hwEq]; exact h39r
    · rw [hiffRec]
      simp only [okNext, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hok0, hcur⟩, hrest⟩
        refine ⟨hok0, fun e he1 he2 => ?_⟩
        by_cases heb : e = base
        · subst heb; exact hcur
        · exact hrest e (by omega) (by omega)
      · rintro ⟨hok0, hall⟩
        refine ⟨⟨hok0, hall base (by omega) (by omega)⟩, fun e he1 he2 => hall e (by omega) (by omega)⟩

/-- Combined safety, zero-mutation, and exact `CsrValid` iff characterization for `op = 0`
(`validate_csr`). Holds unconditionally on ANY 20,496-byte `%graph` buffer (including hostile,
non-monotone, or out-of-bounds CSRs!). -/
private theorem op0_complete_spec
    (readable writable : List MemRange)
    (graphBase workBase src : BitVec 64) (mem : Mem) :
    let res := evalStoreWorldProg csrBfsProg [] graphBase workBase 0#64 src mem
    (spanInRanges graphBase 20496#64 readable →
      SWStmtSafe [] readable writable csrBfsProg.body
        (initSlotEnv graphBase workBase 0#64 src) { mem := mem }) ∧
    res.2 = mem ∧
    (res.1 = 0#64 ↔ CsrValid mem graphBase (u32At mem graphBase 0) (u32At mem graphBase 4)) ∧
    (¬ CsrValid mem graphBase (u32At mem graphBase 0) (u32At mem graphBase 4) →
      res.1 = 0xffffffffffffffea#64) := by
  dsimp only [evalStoreWorldProg]
  rw [eval_prologue_step, safe_prologue_iff]
  simp only [dispatchStmt, evalStoreWorldStmt, SWStmtSafe, prologueEnv, beq_self_eq_true,
    ↓reduceIte, bne_iff_ne, ne_eq]
  have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  simp only [h1ne0, not_false_eq_true, ↓reduceIte]
  let nn := u32At mem graphBase 0
  let ne := u32At mem graphBase 4
  have hnn_lt : nn < 2 ^ 32 := u32At_lt_2p32 mem graphBase 0
  have hne_lt : ne < 2 ^ 32 := u32At_lt_2p32 mem graphBase 4
  let hdrB : Bool := decide (1 ≤ nn) && decide (nn ≤ 1024) && decide (ne ≤ 4096)
  have hhdr_val :
      evalScalarBinOp .band
        (evalScalarBinOp .band
          (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn))
          (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64))
        (evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64) =
      if hdrB then 1#64 else 0#64 := by
    change evalScalarBinOp .band
      (evalScalarBinOp .band
        (evalScalarBinOp .ule (BitVec.ofNat 64 1) (BitVec.ofNat 64 nn))
        (evalScalarBinOp .ule (BitVec.ofNat 64 nn) (BitVec.ofNat 64 1024)))
      (evalScalarBinOp .ule (BitVec.ofNat 64 ne) (BitVec.ofNat 64 4096)) = _
    rw [evalScalar_ule_ofNat 1 nn (by omega) (by omega),
        evalScalar_ule_ofNat nn 1024 (by omega) (by omega),
        evalScalar_ule_ofNat ne 4096 (by omega) (by omega)]
    have hb1 : (if 1 ≤ nn then (1#64 : BitVec 64) else 0#64) = (if decide (1 ≤ nn) then 1#64 else 0#64) := by
      by_cases h : 1 ≤ nn <;> simp [h]
    have hb2 : (if nn ≤ 1024 then (1#64 : BitVec 64) else 0#64) = (if decide (nn ≤ 1024) then 1#64 else 0#64) := by
      by_cases h : nn ≤ 1024 <;> simp [h]
    have hb3 : (if ne ≤ 4096 then (1#64 : BitVec 64) else 0#64) = (if decide (ne ≤ 4096) then 1#64 else 0#64) := by
      by_cases h : ne ≤ 4096 <;> simp [h]
    rw [hb1, hb2, hb3, evalScalar_band_bool, evalScalar_band_bool]
  simp only [op0Body, evalStoreWorldStmt, SWStmtSafe, updateSlot, prologueEnv,
    LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    readLoadWidth_u32_eq, and_self, true_and, and_true]
  have hhdr_val' :
      evalScalarBinOp .band
        (evalScalarBinOp .band
          (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 (u32At mem graphBase 0)))
          (evalScalarBinOp .ule (BitVec.ofNat 64 (u32At mem graphBase 0)) 1024#64))
        (evalScalarBinOp .ule (BitVec.ofNat 64 (u32At mem graphBase 4)) 4096#64) =
      if hdrB then 1#64 else 0#64 := hhdr_val
  rw [hhdr_val']
  by_cases hhdr : hdrB = true
  · simp only [hhdr, ↓reduceIte, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true]
    have hhdr_parts : 1 ≤ nn ∧ nn ≤ 1024 ∧ ne ≤ 4096 := by
      simp only [hdrB, Bool.and_eq_true, decide_eq_true_eq] at hhdr
      exact ⟨hhdr.1.1, hhdr.1.2, hhdr.2⟩
    rcases hhdr_parts with ⟨hnn1, hnn1024, hne4096⟩
    have haddr_r0 : (graphBase + 8#64) + 0#64 = graphBase + BitVec.ofNat 64 8 := by simp
    have hshl_nn : evalScalarBinOp .shl (BitVec.ofNat 64 nn) 2#64 = BitVec.ofNat 64 (4 * nn) :=
      evalScalar_shl2_ofNat nn (by omega)
    have haddr_rn : (graphBase + 8#64) + BitVec.ofNat 64 (4 * nn) = graphBase + BitVec.ofNat 64 (8 + 4 * nn) :=
      bv64_add_ofNat_assoc graphBase 8 (4 * nn)
    let r0 := rowOffAt mem graphBase 0
    let rn := rowOffAt mem graphBase nn
    have hr0_lt : r0 < 2 ^ 32 := u32At_lt_2p32 mem graphBase 8
    have hrn_lt : rn < 2 ^ 32 := u32At_lt_2p32 mem graphBase (8 + 4 * nn)
    let endB : Bool := decide (r0 = 0) && decide (rn = ne)
    have hend_val :
        evalScalarBinOp .band
          (evalScalarBinOp .eq (BitVec.ofNat 64 r0) 0#64)
          (evalScalarBinOp .eq (BitVec.ofNat 64 rn) (BitVec.ofNat 64 ne)) =
        if endB then 1#64 else 0#64 := by
      change evalScalarBinOp .band
        (evalScalarBinOp .eq (BitVec.ofNat 64 r0) (BitVec.ofNat 64 0))
        (evalScalarBinOp .eq (BitVec.ofNat 64 rn) (BitVec.ofNat 64 ne)) = _
      rw [evalScalar_eq_ofNat r0 0 (by omega) (by omega),
          evalScalar_eq_ofNat rn ne (by omega) (by omega)]
      have hb1 : (if r0 = 0 then (1#64 : BitVec 64) else 0#64) = (if decide (r0 = 0) then 1#64 else 0#64) := by
        by_cases h : r0 = 0 <;> simp [h]
      have hb2 : (if rn = ne then (1#64 : BitVec 64) else 0#64) = (if decide (rn = ne) then 1#64 else 0#64) := by
        by_cases h : rn = ne <;> simp [h]
      rw [hb1, hb2, evalScalar_band_bool]
    let env0Pre : SlotEnv :=
      updateSlot
        (updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot (prologueEnv graphBase workBase 0#64 src) 19 0xffffffffffffffea#64)
                    27 (BitVec.ofNat 64 nn))
                  28 (BitVec.ofNat 64 ne))
                29 (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn)))
              30 (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64))
            31 (evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64))
          32 (evalScalarBinOp .band (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn))
                (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64)))
        33 1#64
    let envRowStart : SlotEnv :=
      updateSlot
        (updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot env0Pre 34 (BitVec.ofNat 64 r0))
                      35 (evalScalarBinOp .eq (BitVec.ofNat 64 r0) 0#64))
                    36 (BitVec.ofNat 64 (4 * nn)))
                  37 (BitVec.ofNat 64 rn))
                38 (evalScalarBinOp .eq (BitVec.ofNat 64 rn) (BitVec.ofNat 64 ne)))
              39 0#64)
            40 (if endB then 1#64 else 0#64))
          39 (if endB then 1#64 else 0#64))
        41 0#64
    have hnn_toNat : (BitVec.ofNat 64 nn).toNat = nn := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show nn < 2 ^ 64 by omega)]
    have hne_toNat : (BitVec.ofNat 64 ne).toNat = ne := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ne < 2 ^ 64 by omega)]
    have hrow := op0_row_loop_spec readable writable graphBase mem nn ne hne4096 0 nn
      envRowStart endB (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rcases hrow with ⟨hsafeRow, hmemRow, h4Row, h6Row, h17Row, h19Row, h27Row, h28Row, ok1, h39Row, hiffRow⟩
    let resRow := evalSWForIter
      (fun i e w0 =>
        let x := evalStoreWorldStmt [] op0RowLoopBody e w0
        (updateSlot x.1 41 (i + 1#64), x.2))
      0 nn envRowStart { mem := mem }
    have hwRowEq : resRow.2 = { mem := mem } := by
      cases h : resRow.2
      rw [h] at hmemRow; simp at hmemRow; rw [hmemRow]
    have hedge := op0_edge_loop_spec readable writable graphBase mem nn hnn1024 0 ne
      (updateSlot resRow.1 48 0#64) ok1 (by omega)
      (by simpa [updateSlot, resRow] using h4Row) (by simpa [updateSlot, resRow] using h6Row)
      (by simpa [updateSlot, resRow] using h17Row) (by simpa [updateSlot, resRow] using h19Row)
      (by simpa [updateSlot, resRow] using h27Row) (by simpa [updateSlot, resRow] using h39Row) rfl
    rcases hedge with ⟨hsafeEdge, hmemEdge, h4Edge, h19Edge, ok2, h39Edge, hiffEdge⟩
    have hok2_iff : ok2 = true ↔ CsrValid mem graphBase nn ne := by
      rw [hiffEdge, hiffRow]
      simp only [endB, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add, Nat.zero_le, true_imp_iff, CsrValid]
      constructor
      · rintro ⟨⟨⟨hr0, hrn⟩, hmono⟩, hedg⟩
        exact ⟨hnn1, hnn1024, hne4096, rfl, rfl, hr0, hrn, hmono, hedg⟩
      · rintro ⟨_, _, _, _, _, hr0, hrn, hmono, hedg⟩
        exact ⟨⟨⟨hr0, hrn⟩, hmono⟩, hedg⟩
    have hchkStep :
        evalStoreWorldStmt [] op0CheckedBody env0Pre { mem := mem } =
        (let resEdge := evalSWForIter
            (fun i e w0 =>
              let x := evalStoreWorldStmt [] op0EdgeLoopBody e w0
              (updateSlot x.1 48 (i + 1#64), x.2))
            0 ne (updateSlot resRow.1 48 0#64) { mem := mem }
         if resEdge.1 39 != 0#64 then (updateSlot resEdge.1 19 (resEdge.1 4), resEdge.2)
         else resEdge) := by
      simp only [op0CheckedBody, evalStoreWorldStmt, updateSlot, env0Pre, prologueEnv,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        haddr_r0, hshl_nn, haddr_rn, readLoadWidth_u32_eq]
      change evalStoreWorldStmt [] (.pair (.forLoop 28 48 op0EdgeLoopBody) (.ifNz 39 (.copy 19 4) .nop))
        _ _ = _
      have hend_eq :
          evalScalarBinOp .band
            (evalScalarBinOp .eq (BitVec.ofNat 64 (u32At mem graphBase 8)) 0#64)
            (evalScalarBinOp .eq (BitVec.ofNat 64 (u32At mem graphBase (8 + 4 * nn))) (BitVec.ofNat 64 ne)) =
          if endB then 1#64 else 0#64 := hend_val
      simp only [evalStoreWorldStmt, hend_eq, hnn_toNat]
      change (let rE := evalSWForIter
                (fun i e w0 =>
                  let x := evalStoreWorldStmt [] op0EdgeLoopBody e w0
                  (updateSlot x.1 48 (i + 1#64), x.2))
                0 (resRow.1 28).toNat (updateSlot resRow.1 48 0#64) resRow.2
              if rE.1 39 != 0#64 then (updateSlot rE.1 19 (rE.1 4), rE.2) else rE) = _
      rw [h28Row, hne_toNat, hwRowEq]
    have hchkSafe : spanInRanges graphBase 20496#64 readable →
        SWStmtSafe [] readable writable op0CheckedBody env0Pre { mem := mem } := by
      intro hgraph
      have hsafe_r0 : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 8) 4 readable = true :=
        inAnyRange_sub_u32 hgraph (by omega) (by omega)
      have hsafe_rn : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (8 + 4 * nn)) 4 readable = true :=
        inAnyRange_sub_u32 hgraph (by omega) (by omega)
      simp only [op0CheckedBody, SWStmtSafe, evalStoreWorldStmt, updateSlot, env0Pre, prologueEnv,
        LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        haddr_r0, hshl_nn, haddr_rn, readLoadWidth_u32_eq, hsafe_r0, hsafe_rn,
        and_self, true_and]
      have hend_eq :
          evalScalarBinOp .band
            (evalScalarBinOp .eq (BitVec.ofNat 64 (u32At mem graphBase 8)) 0#64)
            (evalScalarBinOp .eq (BitVec.ofNat 64 (u32At mem graphBase (8 + 4 * nn))) (BitVec.ofNat 64 ne)) =
          if endB then 1#64 else 0#64 := hend_val
      simp only [hend_eq, hnn_toNat]
      refine ⟨⟨by omega, hsafeRow hgraph⟩, ?_⟩
      change ((resRow.1 28).toNat < 2 ^ 62 ∧
        SWForIterSafe _ _ 0 (resRow.1 28).toNat (updateSlot resRow.1 48 0#64) resRow.2) ∧ _
      rw [h28Row, hne_toNat, hwRowEq]
      refine ⟨⟨by omega, hsafeEdge hgraph⟩, ?_⟩
      by_cases h : ok2 = true <;> simp
    change (spanInRanges graphBase 20496#64 readable →
        (inAnyRangeSpanB (graphBase + 0#64) 4 readable = true ∧
         inAnyRangeSpanB (graphBase + 4#64) 4 readable = true) ∧
        SWStmtSafe [] readable writable op0CheckedBody env0Pre { mem := mem }) ∧
      (evalStoreWorldStmt [] op0CheckedBody env0Pre { mem := mem }).2.mem = mem ∧
      ((evalStoreWorldStmt [] op0CheckedBody env0Pre { mem := mem }).1 19 = 0#64 ↔
        CsrValid mem graphBase nn ne) ∧
      (¬ CsrValid mem graphBase nn ne →
        (evalStoreWorldStmt [] op0CheckedBody env0Pre { mem := mem }).1 19 = 0xffffffffffffffea#64)
    rw [hchkStep]
    refine ⟨fun hgraph => ⟨⟨inAnyRange_sub_u32 (off := 0) hgraph (by omega) (by omega),
      inAnyRange_sub_u32 (off := 4) hgraph (by omega) (by omega)⟩, hchkSafe hgraph⟩, ?_, ?_, ?_⟩
    · by_cases h : ok2 = true
      · simp [h39Edge, h, hmemEdge]
      · simp [h39Edge, h, hmemEdge]
    · by_cases h : ok2 = true
      · simp only [h39Edge, h, ↓reduceIte, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true,
          updateSlot, beq_self_eq_true, h4Edge, true_iff]
        exact hok2_iff.mp h
      · have hfalse : ok2 = false := Bool.eq_false_iff.mpr h
        simp only [h39Edge, hfalse, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, h19Edge]
        constructor
        · intro hcon; exact absurd hcon (by decide)
        · intro hv; exact absurd (hok2_iff.mpr hv) h
    · intro hnotv
      have hfalse : ok2 = false := Bool.eq_false_iff.mpr (fun h => hnotv (hok2_iff.mp h))
      simp [h39Edge, hfalse, h19Edge]
  · have hfalse : hdrB = false := Bool.eq_false_iff.mpr hhdr
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, csrBfsProg,
      updateSlot, Nat.reduceBEq, beq_self_eq_true, and_true]
    have hnotv : ¬ CsrValid mem graphBase nn ne := by
      intro hv
      have ht : hdrB = true := by
        simp only [hdrB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩
      exact hhdr ht
    refine ⟨fun hgraph => ⟨inAnyRange_sub_u32 (off := 0) hgraph (by omega) (by omega),
      inAnyRange_sub_u32 (off := 4) hgraph (by omega) (by omega)⟩, trivial, ?_, fun _ => trivial⟩
    constructor
    · intro hcon; exact absurd hcon (by decide)
    · intro hv; exact absurd hv hnotv

/-- **Theorem 1 (`validate_csr_establishes_CsrValid`)**:
Running `csr_bfs_checkfree_exec` with `op = 0` (`validate_csr`) on ANY 20,496-byte `%graph` buffer:
1. mutates ZERO memory bytes (`finalMem = mem`),
2. returns `0#64` IF AND ONLY IF `CsrValid mem graphBase numNodes numEdges` holds, and
3. returns `-22` (`0xffffffffffffffea#64`) fail-closed on ANY invalid/hostile/OOB/non-monotone CSR! -/
theorem validate_csr_establishes_CsrValid
    (graphBase workBase src : BitVec 64) (mem : Mem) :
    let res := evalStoreWorldProg csrBfsProg [] graphBase workBase 0#64 src mem
    res.2 = mem ∧
    (res.1 = 0#64 ↔ CsrValid mem graphBase (u32At mem graphBase 0) (u32At mem graphBase 4)) ∧
    (¬ CsrValid mem graphBase (u32At mem graphBase 0) (u32At mem graphBase 4) →
      res.1 = 0xffffffffffffffea#64) :=
  (op0_complete_spec [] [] graphBase workBase src mem).2

/-! ============================================================================
    SECTION 4: Theorem 2 (`bfs_checkfree_safe_and_equiv_checked`) &
               Unconditional Memory Safety of `op = 2` (`bfs_checked`)
    ============================================================================ -/

/-- BFS outer-loop invariant holding under `CsrValid` + `DisjointGraphWork`.
Proves zero out-of-bounds accesses in `op = 1` (`bfs_checkfree`) via injective discovery
pigeonhole, exact lockstep equivalence with `op = 2` (`bfs_checked`), `dist[src] = 0`,
and the shortest-path triangle inequality on all expanded vertices. -/
private structure BfsInv (mem0 mem : Mem) (graphBase workBase : BitVec 64)
    (nn ne srcNat qh qt : Nat) : Prop where
  graphPres : GraphPreserved mem0 mem graphBase
  qhLeQt : qh ≤ qt
  qtLeNn : qt ≤ nn
  srcDist : distAt mem workBase srcNat = 0
  queueInDom : ∀ i, i < qt → queueAt mem workBase i < nn
  queueDistLeIdx : ∀ i, i < qt → distAt mem workBase (queueAt mem workBase i) ≤ i
  queueInj : ∀ i j, i < qt → j < qt → i ≠ j → queueAt mem workBase i ≠ queueAt mem workBase j
  visitedInQueue : ∀ v, v < nn → distAt mem workBase v ≠ UNVISITED_U32 →
    ∃ i, i < qt ∧ queueAt mem workBase i = v
  queueMono : ∀ i j, i ≤ j → j < qt →
    distAt mem workBase (queueAt mem workBase i) ≤ distAt mem workBase (queueAt mem workBase j)
  frontierBound : qh < qt → ∀ j, j < qt →
    distAt mem workBase (queueAt mem workBase j) ≤ distAt mem workBase (queueAt mem workBase qh) + 1
  expandedTri : ∀ i, i < qh →
    let u := queueAt mem workBase i
    ∀ e, rowOffAt mem0 graphBase u ≤ e → e < rowOffAt mem0 graphBase (u + 1) →
      let v := colIdxAt mem0 graphBase e
      distAt mem workBase v ≠ UNVISITED_U32 ∧
      distAt mem workBase v ≤ distAt mem workBase u + 1

/-- Inner-loop BFS invariant while expanding vertex `u = queue[qhPop]` across edges
`[rs, rs + eRel)` (`rs = rowOff[u]`, `re = rowOff[u + 1]`). -/
private structure InnerBfsInv (mem0 mem : Mem) (graphBase workBase : BitVec 64)
    (nn ne srcNat qhPop u du rs re eRel qt : Nat) : Prop where
  graphPres : GraphPreserved mem0 mem graphBase
  qhPopLtQt : qhPop < qt
  qtLeNn : qt ≤ nn
  srcDist : distAt mem workBase srcNat = 0
  uEq : queueAt mem workBase qhPop = u
  duEq : distAt mem workBase u = du
  queueInDom : ∀ i, i < qt → queueAt mem workBase i < nn
  queueDistLeIdx : ∀ i, i < qt → distAt mem workBase (queueAt mem workBase i) ≤ i
  queueInj : ∀ i j, i < qt → j < qt → i ≠ j → queueAt mem workBase i ≠ queueAt mem workBase j
  visitedInQueue : ∀ v, v < nn → distAt mem workBase v ≠ UNVISITED_U32 →
    ∃ i, i < qt ∧ queueAt mem workBase i = v
  queueMono : ∀ i j, i ≤ j → j < qt →
    distAt mem workBase (queueAt mem workBase i) ≤ distAt mem workBase (queueAt mem workBase j)
  curBound : ∀ j, j < qt → distAt mem workBase (queueAt mem workBase j) ≤ du + 1
  prevExpandedTri : ∀ i, i < qhPop →
    let u' := queueAt mem workBase i
    ∀ e, rowOffAt mem0 graphBase u' ≤ e → e < rowOffAt mem0 graphBase (u' + 1) →
      let v := colIdxAt mem0 graphBase e
      distAt mem workBase v ≠ UNVISITED_U32 ∧
      distAt mem workBase v ≤ distAt mem workBase u' + 1
  curExpandedTri : ∀ e, rs ≤ e → e < rs + eRel →
    let v := colIdxAt mem0 graphBase e
    distAt mem workBase v ≠ UNVISITED_U32 ∧
    distAt mem workBase v ≤ du + 1

/-- Pigeonhole corollary: discovering an unvisited vertex `v < nn` implies `qt < nn`!
This is the mathematical heart of why `bfs_checkfree` (`op = 1`) requires ZERO queue bounds check. -/
private theorem innerInv_qt_lt_nn {mem0 mem : Mem} {graphBase workBase : BitVec 64}
    {nn ne srcNat qhPop u du rs re eRel qt v : Nat}
    (hnn : nn ≤ 1024) (hinv : InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qhPop u du rs re eRel qt)
    (hv : v < nn) (hunv : distAt mem workBase v = UNVISITED_U32) :
    qt < nn := by
  let g : Nat → Nat := fun i => if i < qt then queueAt mem workBase i else v
  have hlt : ∀ i, i < qt + 1 → g i < nn := by
    intro i hi
    dsimp only [g]
    by_cases h : i < qt
    · simp only [h, ↓reduceIte]; exact hinv.queueInDom i h
    · simp only [h, ↓reduceIte]; exact hv
  have hv_fresh : ∀ i, i < qt → queueAt mem workBase i ≠ v := by
    intro i hi heq
    have hdi := hinv.queueDistLeIdx i hi
    rw [heq, hunv] at hdi
    have := hinv.qtLeNn
    unfold UNVISITED_U32 at hdi
    omega
  have hinj : ∀ i j, i < qt + 1 → j < qt + 1 → i ≠ j → g i ≠ g j := by
    intro i j hi hj hij
    dsimp only [g]
    by_cases hiq : i < qt <;> by_cases hjq : j < qt
    · simp only [hiq, hjq, ↓reduceIte]; exact hinv.queueInj i j hiq hjq hij
    · simp only [hiq, hjq, ↓reduceIte]; exact hv_fresh i hiq
    · simp only [hiq, hjq, ↓reduceIte]; exact Ne.symm (hv_fresh j hjq)
    · omega
  have hle := inj_range_le nn (qt + 1) g hlt hinj
  omega

/-- Updating `dist[v] := du + 1` and `queue[qt] := v` on an unvisited vertex `v < nn`
preserves `InnerBfsInv` with `qt' = qt + 1` and extends `curExpandedTri` to `eRel + 1`. -/
private theorem innerInv_step_discover {mem0 mem : Mem} {graphBase workBase : BitVec 64}
    {nn ne srcNat qhPop u du rs re eRel qt v : Nat}
    (hcsr : CsrValid mem0 graphBase nn ne)
    (hsrc : srcNat < nn)
    (hdisj : DisjointGraphWork graphBase workBase)
    (hinv : InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qhPop u du rs re eRel qt)
    (hreLe : rs + eRel < ne)
    (hv : v < nn) (hunv : distAt mem workBase v = UNVISITED_U32)
    (hvEdge : colIdxAt mem0 graphBase (rs + eRel) = v) :
    let m1 := writeU32 mem (workBase + BitVec.ofNat 64 (4 * v)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (du + 1)))
    let m2 := writeU32 m1 (workBase + BitVec.ofNat 64 (4096 + 4 * qt)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))
    qt < nn ∧
    InnerBfsInv mem0 m2 graphBase workBase nn ne srcNat qhPop u du rs re (eRel + 1) (qt + 1) := by
  have hnn : nn ≤ 1024 := hcsr.2.1
  have hqtLt : qt < nn := innerInv_qt_lt_nn hnn hinv hv hunv
  have hduLe : du ≤ qhPop := by
    rw [← hinv.duEq, ← hinv.uEq]; exact hinv.queueDistLeIdx qhPop hinv.qhPopLtQt
  have hdu1Lt : du + 1 < 2 ^ 32 := by have := hinv.qhPopLtQt; omega
  have hvLt : v < 2 ^ 32 := by omega
  have hvFresh : ∀ i, i < qt → queueAt mem workBase i ≠ v := by
    intro i hi heq
    have hdi := hinv.queueDistLeIdx i hi
    rw [heq, hunv] at hdi
    unfold UNVISITED_U32 at hdi
    omega
  have hvNeSrc : v ≠ srcNat := by
    intro heq; rw [heq, hinv.srcDist] at hunv; unfold UNVISITED_U32 at hunv; omega
  have hvNeU : v ≠ u := by
    rw [← hinv.uEq]; exact Ne.symm (hvFresh qhPop hinv.qhPopLtQt)
  let m1 := writeU32 mem (workBase + BitVec.ofNat 64 (4 * v)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (du + 1)))
  let m2 := writeU32 m1 (workBase + BitVec.ofNat 64 (4096 + 4 * qt)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))
  have hdist_m2_v : distAt m2 workBase v = du + 1 := by
    unfold distAt
    rw [u32At_writeU32_other m1 workBase (4096 + 4 * qt) (4 * v) _ (by omega) (by omega) (Or.inl (by omega))]
    have h := u32At_writeU32_same mem workBase (4 * v) (BitVec.ofNat 64 (du + 1))
      (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show du + 1 < 2 ^ 64 by omega)]; omega)
    change u32At (writeU32 mem (workBase + BitVec.ofNat 64 (4 * v)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (du + 1)))) workBase (4 * v) = du + 1
    rw [h]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show du + 1 < 2 ^ 64 by omega)]
  have hdist_m2_ne : ∀ w, w < nn → w ≠ v → distAt m2 workBase w = distAt mem workBase w := by
    intro w hw hne
    unfold distAt
    rw [u32At_writeU32_other m1 workBase (4096 + 4 * qt) (4 * w) _ (by omega) (by omega) (Or.inl (by omega))]
    exact u32At_writeU32_other mem workBase (4 * v) (4 * w) _ (by omega) (by omega) (by omega)
  have hq_m2_qt : queueAt m2 workBase qt = v := by
    unfold queueAt
    have h := u32At_writeU32_same m1 workBase (4096 + 4 * qt) (BitVec.ofNat 64 v)
      (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]; omega)
    change u32At (writeU32 m1 (workBase + BitVec.ofNat 64 (4096 + 4 * qt)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))) workBase (4096 + 4 * qt) = v
    rw [h]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
  have hq_m2_lt : ∀ i, i < qt → queueAt m2 workBase i = queueAt mem workBase i := by
    intro i hi
    unfold queueAt
    rw [u32At_writeU32_other m1 workBase (4096 + 4 * qt) (4096 + 4 * i) _ (by omega) (by omega) (Or.inl (by omega))]
    exact u32At_writeU32_other mem workBase (4 * v) (4096 + 4 * i) _ (by omega) (by omega) (Or.inr (by omega))
  refine ⟨hqtLt, ?_⟩
  refine {
    graphPres := graphPreserved_writeWork hdisj
      (graphPreserved_writeWork hdisj hinv.graphPres (by omega) _) (by omega) _
    qhPopLtQt := by have := hinv.qhPopLtQt; omega
    qtLeNn := by omega
    srcDist := by rw [hdist_m2_ne srcNat hsrc (Ne.symm hvNeSrc), hinv.srcDist]
    queueInDom := by
      intro i hi
      by_cases hiq : i < qt
      · rw [hq_m2_lt i hiq]; exact hinv.queueInDom i hiq
      · have hieq : i = qt := by omega
        rw [hieq, hq_m2_qt]; exact hv
    queueDistLeIdx := by
      intro i hi
      by_cases hiq : i < qt
      · rw [hq_m2_lt i hiq, hdist_m2_ne _ (hinv.queueInDom i hiq) (hvFresh i hiq)]
        exact hinv.queueDistLeIdx i hiq
      · have hieq : i = qt := by omega
        rw [hieq, hq_m2_qt, hdist_m2_v]; have := hinv.qhPopLtQt; omega
    queueInj := by
      intro i j hi hj hij
      by_cases hiq : i < qt <;> by_cases hjq : j < qt
      · rw [hq_m2_lt i hiq, hq_m2_lt j hjq]; exact hinv.queueInj i j hiq hjq hij
      · have hjeq : j = qt := by omega
        rw [hjeq, hq_m2_lt i hiq, hq_m2_qt]; exact hvFresh i hiq
      · have hieq : i = qt := by omega
        rw [hieq, hq_m2_qt, hq_m2_lt j hjq]; exact Ne.symm (hvFresh j hjq)
      · omega
    visitedInQueue := by
      intro w hw hdw
      by_cases hwv : w = v
      · subst hwv; exact ⟨qt, by omega, hq_m2_qt⟩
      · rw [hdist_m2_ne w hw hwv] at hdw
        rcases hinv.visitedInQueue w hw hdw with ⟨i, hi, hqi⟩
        exact ⟨i, by omega, by rw [hq_m2_lt i hi, hqi]⟩
    queueMono := by
      intro i j hij hj
      by_cases hjq : j < qt
      · have hiq : i < qt := by omega
        rw [hq_m2_lt i hiq, hq_m2_lt j hjq,
            hdist_m2_ne _ (hinv.queueInDom i hiq) (hvFresh i hiq),
            hdist_m2_ne _ (hinv.queueInDom j hjq) (hvFresh j hjq)]
        exact hinv.queueMono i j hij hjq
      · have hjeq : j = qt := by omega
        rw [hjeq, hq_m2_qt, hdist_m2_v]
        by_cases hiq : i < qt
        · rw [hq_m2_lt i hiq, hdist_m2_ne _ (hinv.queueInDom i hiq) (hvFresh i hiq)]
          exact hinv.curBound i hiq
        · have hieq : i = qt := by omega
          rw [hieq, hq_m2_qt, hdist_m2_v]
          exact Nat.le_refl _
    curBound := by
      intro j hj
      by_cases hjq : j < qt
      · rw [hq_m2_lt j hjq, hdist_m2_ne _ (hinv.queueInDom j hjq) (hvFresh j hjq)]
        exact hinv.curBound j hjq
      · have hjeq : j = qt := by omega
        rw [hjeq, hq_m2_qt, hdist_m2_v]
        exact Nat.le_refl _
    uEq := by rw [hq_m2_lt qhPop hinv.qhPopLtQt, hinv.uEq]
    duEq := by
      have huLt : u < nn := by rw [← hinv.uEq]; exact hinv.queueInDom qhPop hinv.qhPopLtQt
      rw [hdist_m2_ne u huLt (Ne.symm hvNeU), hinv.duEq]
    prevExpandedTri := by
      intro i hi
      dsimp only
      have hiq : i < qt := by have := hinv.qhPopLtQt; omega
      rw [hq_m2_lt i hiq]
      intro e he1 he2
      have hprev := hinv.prevExpandedTri i hi e he1 he2
      dsimp only at hprev
      have h_u'_lt : queueAt mem workBase i < nn := hinv.queueInDom i hiq
      have heLt : e < ne := by have := (hcsr.2.2.2.2.2.2.2.1 _ h_u'_lt).2; omega
      have hwLt : colIdxAt mem0 graphBase e < nn := hcsr.2.2.2.2.2.2.2.2 e heLt
      have hne_u' : queueAt mem workBase i ≠ v := hvFresh i hiq
      have hne_w : colIdxAt mem0 graphBase e ≠ v := by
        intro heq; rw [heq, hunv] at hprev; exact hprev.1 rfl
      rw [hdist_m2_ne _ hwLt hne_w, hdist_m2_ne _ h_u'_lt hne_u']
      exact hprev
    curExpandedTri := by
      intro e he1 he2
      dsimp only
      by_cases heLast : e = rs + eRel
      · subst heLast
        rw [hvEdge, hdist_m2_v]
        refine ⟨?_, Nat.le_refl _⟩
        have := hinv.qhPopLtQt; have := hinv.qtLeNn
        unfold UNVISITED_U32; omega
      · have hePrev := hinv.curExpandedTri e he1 (by omega)
        dsimp only at hePrev
        have hwLt : colIdxAt mem0 graphBase e < nn := hcsr.2.2.2.2.2.2.2.2 e (by omega)
        have hne_w : colIdxAt mem0 graphBase e ≠ v := by
          intro heq; rw [heq, hunv] at hePrev; exact hePrev.1 rfl
        rw [hdist_m2_ne _ hwLt hne_w]
        exact hePrev
  }

/-- Scanning an already-visited edge target `v < nn` (`dist[v] ≠ UNVISITED_U32`) leaves memory
and `qt` unchanged while extending `curExpandedTri` to `eRel + 1` via `curBound`! -/
private theorem innerInv_step_visited {mem0 mem : Mem} {graphBase workBase : BitVec 64}
    {nn ne srcNat qhPop u du rs re eRel qt v : Nat}
    (hinv : InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qhPop u du rs re eRel qt)
    (hv : v < nn) (hvis : distAt mem workBase v ≠ UNVISITED_U32)
    (hvEdge : colIdxAt mem0 graphBase (rs + eRel) = v) :
    InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qhPop u du rs re (eRel + 1) qt := by
  refine {
    graphPres := hinv.graphPres
    qhPopLtQt := hinv.qhPopLtQt
    qtLeNn := hinv.qtLeNn
    srcDist := hinv.srcDist
    uEq := hinv.uEq
    duEq := hinv.duEq
    queueInDom := hinv.queueInDom
    queueDistLeIdx := hinv.queueDistLeIdx
    queueInj := hinv.queueInj
    visitedInQueue := hinv.visitedInQueue
    queueMono := hinv.queueMono
    curBound := hinv.curBound
    prevExpandedTri := hinv.prevExpandedTri
    curExpandedTri := by
      intro e he1 he2
      dsimp only
      by_cases heLast : e = rs + eRel
      · subst heLast
        rw [hvEdge]
        rcases hinv.visitedInQueue v hv hvis with ⟨j, hj, hqj⟩
        have hbd := hinv.curBound j hj
        rw [hqj] at hbd
        exact ⟨hvis, hbd⟩
      · exact hinv.curExpandedTri e he1 (by omega)
  }

/-- Converting `InnerBfsInv` after scanning all `re - rs` outgoing edges of `u = queue[qhPop]`
back into outer-loop `BfsInv` at `qh = qhPop + 1`. -/
private theorem innerInv_to_bfsInv {mem0 mem : Mem} {graphBase workBase : BitVec 64}
    {nn ne srcNat qhPop u du rs re qt : Nat}
    (hrs : rs = rowOffAt mem0 graphBase u)
    (hre : re = rowOffAt mem0 graphBase (u + 1))
    (hmono : rs ≤ re)
    (hinv : InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qhPop u du rs re (re - rs) qt) :
    BfsInv mem0 mem graphBase workBase nn ne srcNat (qhPop + 1) qt := by
  refine {
    graphPres := hinv.graphPres
    qhLeQt := hinv.qhPopLtQt
    qtLeNn := hinv.qtLeNn
    srcDist := hinv.srcDist
    queueInDom := hinv.queueInDom
    queueDistLeIdx := hinv.queueDistLeIdx
    queueInj := hinv.queueInj
    visitedInQueue := hinv.visitedInQueue
    queueMono := hinv.queueMono
    frontierBound := by
      intro hlt j hj
      have hstep : distAt mem workBase (queueAt mem workBase qhPop) ≤
          distAt mem workBase (queueAt mem workBase (qhPop + 1)) :=
        hinv.queueMono qhPop (qhPop + 1) (by omega) hlt
      rw [hinv.uEq, hinv.duEq] at hstep
      have hjb := hinv.curBound j hj
      omega
    expandedTri := by
      intro i hi
      dsimp only
      by_cases hip : i < qhPop
      · exact hinv.prevExpandedTri i hip
      · have hieq : i = qhPop := by omega
        subst hieq
        rw [hinv.uEq, hinv.duEq]
        intro e he1 he2
        rw [← hrs] at he1
        rw [← hre] at he2
        exact hinv.curExpandedTri e he1 (by omega)
  }

/-- Lockstep inner-loop simulation between `op = 1` (`bfs_checkfree`, ZERO bounds checks) and
`op = 2` (`bfs_checked`, defensive per-edge checks) under `CsrValid` + `DisjointGraphWork`. -/
private theorem bfs_inner_loop_lockstep
    (readable writable : List MemRange)
    (graphBase workBase : BitVec 64) (mem0 : Mem)
    (nn ne srcNat qhPop u du rs re : Nat)
    (hcsr : CsrValid mem0 graphBase nn ne)
    (hsrc : srcNat < nn)
    (hdisj : DisjointGraphWork graphBase workBase)
    (hreLe : re ≤ ne) (hmono : rs ≤ re)
    (hgraph : spanInRanges graphBase 20496#64 readable)
    (hworkR : spanInRanges workBase 8192#64 readable)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    ∀ (base k qt : Nat) (e1 e2 : SlotEnv) (mem : Mem),
      rs + base + k ≤ re →
      InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qhPop u du rs re base qt →
      -- Shared / op1 slots
      e1 1 = workBase → e1 5 = 1#64 → e1 6 = 2#64 → e1 13 = 0x00000000ffffffff#64 →
      e1 15 = graphBase + 8#64 → e1 16 = graphBase + 12#64 → e1 17 = graphBase + 4112#64 →
      e1 18 = workBase + 4096#64 → e1 20 = BitVec.ofNat 64 (qhPop + 1) →
      e1 21 = BitVec.ofNat 64 qt → e1 25 = BitVec.ofNat 64 (du + 1) →
      e1 53 = BitVec.ofNat 64 nn →
      e1 68 = graphBase + BitVec.ofNat 64 (4112 + 4 * rs) →
      e1 69 = BitVec.ofNat 64 base →
      -- Shared / op2 slots
      e2 1 = workBase → e2 5 = 1#64 → e2 6 = 2#64 → e2 13 = 0x00000000ffffffff#64 →
      e2 15 = graphBase + 8#64 → e2 16 = graphBase + 12#64 → e2 17 = graphBase + 4112#64 →
      e2 18 = workBase + 4096#64 → e2 20 = BitVec.ofNat 64 (qhPop + 1) →
      e2 21 = BitVec.ofNat 64 qt → e2 25 = BitVec.ofNat 64 (du + 1) →
      e2 71 = BitVec.ofNat 64 nn → e2 72 = BitVec.ofNat 64 ne →
      e2 88 = BitVec.ofNat 64 rs →
      e2 94 = BitVec.ofNat 64 base →
      let step1 := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op1InnerLoopBody e w0
        (updateSlot e' 69 (i + 1#64), w')
      let safe1 := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op1InnerLoopBody e w0
      let step2 := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op2InnerLoopBody e w0
        (updateSlot e' 94 (i + 1#64), w')
      let r1 := evalSWForIter step1 base k e1 { mem := mem }
      let r2 := evalSWForIter step2 base k e2 { mem := mem }
      SWForIterSafe step1 safe1 base k e1 { mem := mem } ∧
      r1.2.mem = r2.2.mem ∧
      ∃ qt',
        InnerBfsInv mem0 r1.2.mem graphBase workBase nn ne srcNat qhPop u du rs re (base + k) qt' ∧
        r1.1 1 = workBase ∧ r1.1 5 = 1#64 ∧ r1.1 6 = 2#64 ∧ r1.1 13 = 0x00000000ffffffff#64 ∧
        r1.1 15 = graphBase + 8#64 ∧ r1.1 16 = graphBase + 12#64 ∧ r1.1 17 = graphBase + 4112#64 ∧
        r1.1 18 = workBase + 4096#64 ∧ r1.1 20 = BitVec.ofNat 64 (qhPop + 1) ∧
        r1.1 21 = BitVec.ofNat 64 qt' ∧ r1.1 53 = BitVec.ofNat 64 nn ∧
        r2.1 1 = workBase ∧ r2.1 5 = 1#64 ∧ r2.1 6 = 2#64 ∧ r2.1 13 = 0x00000000ffffffff#64 ∧
        r2.1 15 = graphBase + 8#64 ∧ r2.1 16 = graphBase + 12#64 ∧ r2.1 17 = graphBase + 4112#64 ∧
        r2.1 18 = workBase + 4096#64 ∧ r2.1 20 = BitVec.ofNat 64 (qhPop + 1) ∧
        r2.1 21 = BitVec.ofNat 64 qt' ∧ r2.1 71 = BitVec.ofNat 64 nn ∧ r2.1 72 = BitVec.ofNat 64 ne := by
  have hnn : nn ≤ 1024 := hcsr.2.1
  have hne : ne ≤ 4096 := hcsr.2.2.1
  intro base k
  induction k generalizing base with
  | zero =>
    intro qt e1 e2 mem _ hinv
      h1_1 h1_5 h1_6 h1_13 h1_15 h1_16 h1_17 h1_18 h1_20 h1_21 _ h1_53 _ _
      h2_1 h2_5 h2_6 h2_13 h2_15 h2_16 h2_17 h2_18 h2_20 h2_21 _ h2_71 h2_72 _ _
    exact ⟨trivial, rfl, qt, hinv,
      h1_1, h1_5, h1_6, h1_13, h1_15, h1_16, h1_17, h1_18, h1_20, h1_21, h1_53,
      h2_1, h2_5, h2_6, h2_13, h2_15, h2_16, h2_17, h2_18, h2_20, h2_21, h2_71, h2_72⟩
  | succ k ih =>
    intro qt e1 e2 mem hbk hinv
      h1_1 h1_5 h1_6 h1_13 h1_15 h1_16 h1_17 h1_18 h1_20 h1_21 h1_25 h1_53 h1_68 h1_69
      h2_1 h2_5 h2_6 h2_13 h2_15 h2_16 h2_17 h2_18 h2_20 h2_21 h2_25 h2_71 h2_72 h2_88 h2_94
    have heLt : rs + base < ne := by omega
    have hvEdgeEq : colIdxAt mem graphBase (rs + base) = colIdxAt mem0 graphBase (rs + base) :=
      u32At_of_graphPreserved hinv.graphPres (by omega)
    let v := colIdxAt mem0 graphBase (rs + base)
    have hvLt : v < nn := hcsr.2.2.2.2.2.2.2.2 (rs + base) heLt
    let dv := distAt mem workBase v
    have hdvLt : dv < 2 ^ 32 := u32At_lt_2p32 mem workBase (4 * v)
    have h1_shl_er : evalScalarBinOp .shl (BitVec.ofNat 64 base) 2#64 = BitVec.ofNat 64 (4 * base) :=
      evalScalar_shl2_ofNat base (by omega)
    have h1_eAddr : graphBase + BitVec.ofNat 64 (4112 + 4 * rs) + BitVec.ofNat 64 (4 * base) =
        graphBase + BitVec.ofNat 64 (4112 + 4 * (rs + base)) := by
      have h := bv64_add_ofNat_assoc graphBase (4112 + 4 * rs) (4 * base)
      rw [show 4112 + 4 * rs + 4 * base = 4112 + 4 * (rs + base) by omega] at h
      exact h
    have h1_shl_v : evalScalarBinOp .shl (BitVec.ofNat 64 v) 2#64 = BitVec.ofNat 64 (4 * v) :=
      evalScalar_shl2_ofNat v (by omega)
    have h1_eq_inf : evalScalarBinOp .eq (BitVec.ofNat 64 dv) 0x00000000ffffffff#64 =
        if dv = UNVISITED_U32 then 1#64 else 0#64 := by
      change evalScalarBinOp .eq (BitVec.ofNat 64 dv) (BitVec.ofNat 64 UNVISITED_U32) = _
      exact evalScalar_eq_ofNat dv UNVISITED_U32 (by omega) (by unfold UNVISITED_U32; omega)
    have h2_add_e : evalScalarBinOp .add (BitVec.ofNat 64 rs) (BitVec.ofNat 64 base) = BitVec.ofNat 64 (rs + base) := by
      simp only [evalScalarBinOp]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h2_eOk : evalScalarBinOp .ult (BitVec.ofNat 64 (rs + base)) (BitVec.ofNat 64 ne) = 1#64 := by
      rw [evalScalar_ult_ofNat (rs + base) ne (by omega) (by omega)]
      simp [heLt]
    have h2_shl_e : evalScalarBinOp .shl (BitVec.ofNat 64 (rs + base)) 2#64 = BitVec.ofNat 64 (4 * (rs + base)) :=
      evalScalar_shl2_ofNat (rs + base) (by omega)
    have h2_eAddr : graphBase + 4112#64 + BitVec.ofNat 64 (4 * (rs + base)) =
        graphBase + BitVec.ofNat 64 (4112 + 4 * (rs + base)) :=
      bv64_add_ofNat_assoc graphBase 4112 (4 * (rs + base))
    have h2_vOk : evalScalarBinOp .ult (BitVec.ofNat 64 v) (BitVec.ofNat 64 nn) = 1#64 := by
      rw [evalScalar_ult_ofNat v nn (by omega) (by omega)]
      simp [hvLt]
    have hsafe_col : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (4112 + 4 * (rs + base))) 4 readable = true :=
      inAnyRange_sub_u32 hgraph (by omega) (by omega)
    have hsafe_distR : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * v)) 4 readable = true :=
      inAnyRange_sub_u32 hworkR (by omega) (by omega)
    have hsafe_distW : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * v)) 4 writable = true :=
      inAnyRange_sub_u32 hworkW (by omega) (by omega)
    have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hv' : u32At mem graphBase (4112 + 4 * (rs + base)) = v := hvEdgeEq
    by_cases hunv : dv = UNVISITED_U32
    · -- Unvisited branch: `innerInv_step_discover` proves `qt < nn` by pigeonhole!
      have hdisc := innerInv_step_discover hcsr hsrc hdisj hinv heLt hvLt hunv rfl
      rcases hdisc with ⟨hqtLt, hinvNext⟩
      have hqtOk : evalScalarBinOp .ult (BitVec.ofNat 64 qt) (BitVec.ofNat 64 nn) = 1#64 := by
        rw [evalScalar_ult_ofNat qt nn (by omega) (by omega)]
        simp [hqtLt]
      have hshl_qt : evalScalarBinOp .shl (BitVec.ofNat 64 qt) 2#64 = BitVec.ofNat 64 (4 * qt) :=
        evalScalar_shl2_ofNat qt (by omega)
      have hqAddr : workBase + 4096#64 + BitVec.ofNat 64 (4 * qt) = workBase + BitVec.ofNat 64 (4096 + 4 * qt) :=
        bv64_add_ofNat_assoc workBase 4096 (4 * qt)
      have hsafe_qW : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4096 + 4 * qt)) 4 writable = true :=
        inAnyRange_sub_u32 hworkW (by omega) (by omega)
      have hqt_add1 : evalScalarBinOp .add (BitVec.ofNat 64 qt) 1#64 = BitVec.ofNat 64 (qt + 1) := by
        simp only [evalScalarBinOp]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      let m1 := writeU32 mem (workBase + BitVec.ofNat 64 (4 * v)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (du + 1)))
      let m2 := writeU32 m1 (workBase + BitVec.ofNat 64 (4096 + 4 * qt)) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))
      have hdvDef : u32At mem workBase (4 * v) = dv := rfl
      have hinfEq : evalScalarBinOp .eq (BitVec.ofNat 64 UNVISITED_U32) 0x00000000ffffffff#64 = 1#64 := rfl
      have hbodySafe : SWStmtSafe [] readable writable op1InnerLoopBody e1 { mem := mem } := by
        simp only [SWStmtSafe, op1InnerLoopBody, evalStoreWorldStmt, updateSlot,
          LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true, h1_69, h1_6, h1_shl_er, h1_68, h1_eAddr,
          readLoadWidth_u32_eq, hv', h1_1, h1_13, h1_18, h1_21, h1_25,
          h1_shl_v, hsafe_col, hsafe_distR, hsafe_distW, hdvDef, hunv, hinfEq,
          bne_iff_ne, ne_eq, h1ne0, not_false_eq_true, hshl_qt, hqAddr, hsafe_qW,
          and_self]
      let e1After : SlotEnv :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot e1 23 (BitVec.ofNat 64 (4 * base)))
                    22 (BitVec.ofNat 64 v))
                  23 (BitVec.ofNat 64 (4 * v)))
                24 (BitVec.ofNat 64 UNVISITED_U32))
              24 1#64)
            23 (BitVec.ofNat 64 (4 * qt)))
          21 (BitVec.ofNat 64 (qt + 1))
      have hstep1Body :
          evalStoreWorldStmt [] op1InnerLoopBody e1 { mem := mem } = (e1After, { mem := m2 }) := by
        simp only [op1InnerLoopBody, evalStoreWorldStmt, updateSlot, writeStoreWidth,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_69, h1_6, h1_shl_er, h1_68, h1_eAddr, readLoadWidth_u32_eq, hv',
          h1_1, h1_5, h1_13, h1_18, h1_21, h1_25, h1_shl_v, hdvDef, hunv, hinfEq,
          bne_iff_ne, ne_eq, h1ne0, not_false_eq_true, hshl_qt, hqAddr, hqt_add1]
        rfl
      let e2After : SlotEnv :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot
                          (updateSlot
                            (updateSlot e2 95 (BitVec.ofNat 64 (rs + base)))
                            24 1#64)
                          23 (BitVec.ofNat 64 (4 * (rs + base))))
                        22 (BitVec.ofNat 64 v))
                      24 1#64)
                    23 (BitVec.ofNat 64 (4 * v)))
                  24 (BitVec.ofNat 64 UNVISITED_U32))
                24 1#64)
              24 1#64)
            23 (BitVec.ofNat 64 (4 * qt)))
          21 (BitVec.ofNat 64 (qt + 1))
      have hstep2Body :
          evalStoreWorldStmt [] op2InnerLoopBody e2 { mem := mem } = (e2After, { mem := m2 }) := by
        simp only [op2InnerLoopBody, evalStoreWorldStmt, updateSlot, writeStoreWidth,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h2_88, h2_94, h2_add_e, h2_72, h2_eOk, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true,
          h2_6, h2_shl_e, h2_17, h2_eAddr, readLoadWidth_u32_eq, hv', h2_71, h2_vOk,
          h1_shl_v, h2_1, h2_13, hdvDef, hunv, hinfEq, h2_25, h2_21, hqtOk, hshl_qt,
          h2_18, hqAddr, h2_5, hqt_add1]
        rfl
      have hrec := ih (base + 1) (qt + 1)
        (updateSlot e1After 69 (BitVec.ofNat 64 base + 1#64))
        (updateSlot e2After 94 (BitVec.ofNat 64 base + 1#64))
        m2 (by omega) hinvNext
        (by simp [e1After, updateSlot, h1_1]) (by simp [e1After, updateSlot, h1_5])
        (by simp [e1After, updateSlot, h1_6]) (by simp [e1After, updateSlot, h1_13])
        (by simp [e1After, updateSlot, h1_15]) (by simp [e1After, updateSlot, h1_16])
        (by simp [e1After, updateSlot, h1_17]) (by simp [e1After, updateSlot, h1_18])
        (by simp [e1After, updateSlot, h1_20]) (by simp [e1After, updateSlot])
        (by simp [e1After, updateSlot, h1_25]) (by simp [e1After, updateSlot, h1_53])
        (by simp [e1After, updateSlot, h1_68])
        (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
        (by simp [e2After, updateSlot, h2_1]) (by simp [e2After, updateSlot, h2_5])
        (by simp [e2After, updateSlot, h2_6]) (by simp [e2After, updateSlot, h2_13])
        (by simp [e2After, updateSlot, h2_15]) (by simp [e2After, updateSlot, h2_16])
        (by simp [e2After, updateSlot, h2_17]) (by simp [e2After, updateSlot, h2_18])
        (by simp [e2After, updateSlot, h2_20]) (by simp [e2After, updateSlot])
        (by simp [e2After, updateSlot, h2_25]) (by simp [e2After, updateSlot, h2_71])
        (by simp [e2After, updateSlot, h2_72]) (by simp [e2After, updateSlot, h2_88])
        (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
      rcases hrec with ⟨hsafeRec, hmemEqRec, qt', hinvRec, restRec⟩
      refine ⟨⟨hbodySafe, by dsimp only; rw [hstep1Body]; exact hsafeRec⟩, ?_, qt', ?_, ?_⟩
      · simp only [evalSWForIter]; rw [hstep1Body, hstep2Body]; exact hmemEqRec
      · simp only [evalSWForIter]; rw [hstep1Body]; exact by rw [show base + (k + 1) = base + 1 + k by omega]; exact hinvRec
      · simp only [evalSWForIter]; rw [hstep1Body, hstep2Body]; exact restRec
    · -- Already-visited branch: zero writes, `innerInv_step_visited` extends `curExpandedTri`!
      have hinvNext := innerInv_step_visited hinv hvLt hunv rfl
      have hdvDef : u32At mem workBase (4 * v) = dv := rfl
      have hbodySafe : SWStmtSafe [] readable writable op1InnerLoopBody e1 { mem := mem } := by
        simp only [SWStmtSafe, op1InnerLoopBody, evalStoreWorldStmt, updateSlot,
          LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_69, h1_6, h1_shl_er, h1_68, h1_eAddr, readLoadWidth_u32_eq, hv',
          h1_1, h1_13, h1_shl_v, hsafe_col, hsafe_distR, hdvDef, h1_eq_inf, hunv,
          bne_self_eq_false, and_self]
      let e1After : SlotEnv :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot e1 23 (BitVec.ofNat 64 (4 * base)))
                22 (BitVec.ofNat 64 v))
              23 (BitVec.ofNat 64 (4 * v)))
            24 (BitVec.ofNat 64 dv))
          24 0#64
      have hstep1Body :
          evalStoreWorldStmt [] op1InnerLoopBody e1 { mem := mem } = (e1After, { mem := mem }) := by
        simp only [op1InnerLoopBody, evalStoreWorldStmt, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_69, h1_6, h1_shl_er, h1_68, h1_eAddr, readLoadWidth_u32_eq, hv',
          h1_1, h1_13, h1_shl_v, hdvDef, h1_eq_inf, hunv, bne_self_eq_false]
        rfl
      let e2After : SlotEnv :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot e2 95 (BitVec.ofNat 64 (rs + base)))
                      24 1#64)
                    23 (BitVec.ofNat 64 (4 * (rs + base))))
                  22 (BitVec.ofNat 64 v))
                24 1#64)
              23 (BitVec.ofNat 64 (4 * v)))
            24 (BitVec.ofNat 64 dv))
          24 0#64
      have hstep2Body :
          evalStoreWorldStmt [] op2InnerLoopBody e2 { mem := mem } = (e2After, { mem := mem }) := by
        simp only [op2InnerLoopBody, evalStoreWorldStmt, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h2_88, h2_94, h2_add_e, h2_72, h2_eOk, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true,
          h2_6, h2_shl_e, h2_17, h2_eAddr, readLoadWidth_u32_eq, hv', h2_71, h2_vOk,
          h1_shl_v, h2_1, h2_13, hdvDef, h1_eq_inf, hunv, bne_self_eq_false]
        rfl
      have hrec := ih (base + 1) qt
        (updateSlot e1After 69 (BitVec.ofNat 64 base + 1#64))
        (updateSlot e2After 94 (BitVec.ofNat 64 base + 1#64))
        mem (by omega) hinvNext
        (by simp [e1After, updateSlot, h1_1]) (by simp [e1After, updateSlot, h1_5])
        (by simp [e1After, updateSlot, h1_6]) (by simp [e1After, updateSlot, h1_13])
        (by simp [e1After, updateSlot, h1_15]) (by simp [e1After, updateSlot, h1_16])
        (by simp [e1After, updateSlot, h1_17]) (by simp [e1After, updateSlot, h1_18])
        (by simp [e1After, updateSlot, h1_20]) (by simp [e1After, updateSlot, h1_21])
        (by simp [e1After, updateSlot, h1_25]) (by simp [e1After, updateSlot, h1_53])
        (by simp [e1After, updateSlot, h1_68])
        (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
        (by simp [e2After, updateSlot, h2_1]) (by simp [e2After, updateSlot, h2_5])
        (by simp [e2After, updateSlot, h2_6]) (by simp [e2After, updateSlot, h2_13])
        (by simp [e2After, updateSlot, h2_15]) (by simp [e2After, updateSlot, h2_16])
        (by simp [e2After, updateSlot, h2_17]) (by simp [e2After, updateSlot, h2_18])
        (by simp [e2After, updateSlot, h2_20]) (by simp [e2After, updateSlot, h2_21])
        (by simp [e2After, updateSlot, h2_25]) (by simp [e2After, updateSlot, h2_71])
        (by simp [e2After, updateSlot, h2_72]) (by simp [e2After, updateSlot, h2_88])
        (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
      rcases hrec with ⟨hsafeRec, hmemEqRec, qt', hinvRec, restRec⟩
      refine ⟨⟨hbodySafe, by dsimp only; rw [hstep1Body]; exact hsafeRec⟩, ?_, qt', ?_, ?_⟩
      · simp only [evalSWForIter]; rw [hstep1Body, hstep2Body]; exact hmemEqRec
      · simp only [evalSWForIter]; rw [hstep1Body]; exact by rw [show base + (k + 1) = base + 1 + k by omega]; exact hinvRec
      · simp only [evalSWForIter]; rw [hstep1Body, hstep2Body]; exact restRec

/-- Init loop (`dist[0..nn] = UNVISITED_U32`) lockstep simulation for `op = 1` and `op = 2`. -/
private theorem bfs_init_loop_lockstep
    (readable writable : List MemRange)
    (graphBase workBase : BitVec 64) (mem0 : Mem) (nn : Nat) (hnn : nn ≤ 1024)
    (hdisj : DisjointGraphWork graphBase workBase)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    ∀ (base k : Nat) (e1 e2 : SlotEnv) (mem : Mem),
      base + k ≤ nn →
      GraphPreserved mem0 mem graphBase →
      (∀ i, i < base → distAt mem workBase i = UNVISITED_U32) →
      e1 1 = workBase → e1 3 = e2 3 → e1 4 = 0#64 → e1 5 = 1#64 → e1 6 = 2#64 →
      e1 13 = 0x00000000ffffffff#64 →
      e1 15 = graphBase + 8#64 → e1 16 = graphBase + 12#64 → e1 17 = graphBase + 4112#64 →
      e1 18 = workBase + 4096#64 → e1 53 = BitVec.ofNat 64 nn → e1 59 = BitVec.ofNat 64 base →
      e2 1 = workBase → e2 4 = 0#64 → e2 5 = 1#64 → e2 6 = 2#64 →
      e2 13 = 0x00000000ffffffff#64 →
      e2 15 = graphBase + 8#64 → e2 16 = graphBase + 12#64 → e2 17 = graphBase + 4112#64 →
      e2 18 = workBase + 4096#64 → e2 71 = BitVec.ofNat 64 nn → e2 72 = e2 72 → e2 80 = BitVec.ofNat 64 base →
      let step1 := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op1InitLoopBody e w0
        (updateSlot e' 59 (i + 1#64), w')
      let safe1 := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op1InitLoopBody e w0
      let step2 := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op2InitLoopBody e w0
        (updateSlot e' 80 (i + 1#64), w')
      let r1 := evalSWForIter step1 base k e1 { mem := mem }
      let r2 := evalSWForIter step2 base k e2 { mem := mem }
      SWForIterSafe step1 safe1 base k e1 { mem := mem } ∧
      r1.2.mem = r2.2.mem ∧
      GraphPreserved mem0 r1.2.mem graphBase ∧
      (∀ i, i < base + k → distAt r1.2.mem workBase i = UNVISITED_U32) ∧
      r1.1 1 = workBase ∧ r1.1 3 = e1 3 ∧ r1.1 4 = 0#64 ∧ r1.1 5 = 1#64 ∧ r1.1 6 = 2#64 ∧
      r1.1 13 = 0x00000000ffffffff#64 ∧ r1.1 15 = graphBase + 8#64 ∧
      r1.1 16 = graphBase + 12#64 ∧ r1.1 17 = graphBase + 4112#64 ∧
      r1.1 18 = workBase + 4096#64 ∧ r1.1 53 = BitVec.ofNat 64 nn ∧
      r2.1 1 = workBase ∧ r2.1 3 = e2 3 ∧ r2.1 4 = 0#64 ∧ r2.1 5 = 1#64 ∧ r2.1 6 = 2#64 ∧
      r2.1 13 = 0x00000000ffffffff#64 ∧ r2.1 15 = graphBase + 8#64 ∧
      r2.1 16 = graphBase + 12#64 ∧ r2.1 17 = graphBase + 4112#64 ∧
      r2.1 18 = workBase + 4096#64 ∧ r2.1 71 = BitVec.ofNat 64 nn ∧ r2.1 72 = e2 72 := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e1 e2 mem _ hgp hdist
      h1_1 _ h1_4 h1_5 h1_6 h1_13 h1_15 h1_16 h1_17 h1_18 h1_53 _
      h2_1 h2_4 h2_5 h2_6 h2_13 h2_15 h2_16 h2_17 h2_18 h2_71 _ _
    exact ⟨trivial, rfl, hgp, hdist,
      h1_1, rfl, h1_4, h1_5, h1_6, h1_13, h1_15, h1_16, h1_17, h1_18, h1_53,
      h2_1, rfl, h2_4, h2_5, h2_6, h2_13, h2_15, h2_16, h2_17, h2_18, h2_71, rfl⟩
  | succ k ih =>
    intro e1 e2 mem hbk hgp hdist
      h1_1 h3eq h1_4 h1_5 h1_6 h1_13 h1_15 h1_16 h1_17 h1_18 h1_53 h1_59
      h2_1 h2_4 h2_5 h2_6 h2_13 h2_15 h2_16 h2_17 h2_18 h2_71 h2_72 h2_80
    have hshl1 : evalScalarBinOp .shl (e1 59) (e1 6) = BitVec.ofNat 64 (4 * base) := by
      rw [h1_59, h1_6]; exact evalScalar_shl2_ofNat base (by omega)
    have hshl2 : evalScalarBinOp .shl (e2 80) (e2 6) = BitVec.ofNat 64 (4 * base) := by
      rw [h2_80, h2_6]; exact evalScalar_shl2_ofNat base (by omega)
    have hsafeW : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * base)) 4 writable = true :=
      inAnyRange_sub_u32 hworkW (by omega) (by omega)
    let m' := writeU32 mem (workBase + BitVec.ofNat 64 (4 * base)) (BitVec.extractLsb' 0 32 0x00000000ffffffff#64)
    have hbodySafe : SWStmtSafe [] readable writable op1InitLoopBody e1 { mem := mem } := by
      simp only [SWStmtSafe, op1InitLoopBody, evalStoreWorldStmt, updateSlot,
        StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        hshl1, h1_1, hsafeW, and_self]
    have hgp' : GraphPreserved mem0 m' graphBase :=
      graphPreserved_writeWork hdisj hgp (by omega) _
    have hdist' : ∀ i, i < base + 1 → distAt m' workBase i = UNVISITED_U32 := by
      intro i hi
      by_cases hib : i = base
      · subst hib
        unfold distAt
        have h := u32At_writeU32_same mem workBase (4 * i) 0x00000000ffffffff#64 (by decide)
        change u32At (writeU32 mem (workBase + BitVec.ofNat 64 (4 * i)) (BitVec.extractLsb' 0 32 0x00000000ffffffff#64)) workBase (4 * i) = UNVISITED_U32
        rw [h]; decide
      · unfold distAt
        rw [u32At_writeU32_other mem workBase (4 * base) (4 * i) _ (by omega) (by omega) (by omega)]
        exact hdist i (by omega)
    have hstep1 :
        evalStoreWorldStmt [] op1InitLoopBody e1 { mem := mem } =
        (updateSlot e1 23 (BitVec.ofNat 64 (4 * base)), { mem := m' }) := by
      simp only [op1InitLoopBody, evalStoreWorldStmt, updateSlot, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hshl1, h1_1, h1_13]
      rfl
    have hstep2 :
        evalStoreWorldStmt [] op2InitLoopBody e2 { mem := mem } =
        (updateSlot e2 23 (BitVec.ofNat 64 (4 * base)), { mem := m' }) := by
      simp only [op2InitLoopBody, evalStoreWorldStmt, updateSlot, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hshl2, h2_1, h2_13]
      rfl
    have hrec := ih (base + 1)
      (updateSlot (updateSlot e1 23 (BitVec.ofNat 64 (4 * base))) 59 (BitVec.ofNat 64 base + 1#64))
      (updateSlot (updateSlot e2 23 (BitVec.ofNat 64 (4 * base))) 80 (BitVec.ofNat 64 base + 1#64))
      m' (by omega) hgp' hdist'
      (by simp [updateSlot, h1_1]) (by simp [updateSlot, h3eq])
      (by simp [updateSlot, h1_4]) (by simp [updateSlot, h1_5])
      (by simp [updateSlot, h1_6]) (by simp [updateSlot, h1_13])
      (by simp [updateSlot, h1_15]) (by simp [updateSlot, h1_16])
      (by simp [updateSlot, h1_17]) (by simp [updateSlot, h1_18])
      (by simp [updateSlot, h1_53])
      (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
      (by simp [updateSlot, h2_1]) (by simp [updateSlot, h2_4])
      (by simp [updateSlot, h2_5]) (by simp [updateSlot, h2_6])
      (by simp [updateSlot, h2_13]) (by simp [updateSlot, h2_15])
      (by simp [updateSlot, h2_16]) (by simp [updateSlot, h2_17])
      (by simp [updateSlot, h2_18]) (by simp [updateSlot, h2_71]) rfl
      (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
    rcases hrec with ⟨hsafeRec, hmemEqRec, hgpRec, hdistRec, hr1_1, hr1_3, hr1_rest, hr2_1, hr2_3, hr2_4, hr2_5, hr2_6, hr2_13, hr2_15, hr2_16, hr2_17, hr2_18, hr2_71, hr2_72⟩
    refine ⟨⟨hbodySafe, by dsimp only; rw [hstep1]; exact hsafeRec⟩, ?_, ?_, ?_, ?_⟩
    · simp only [evalSWForIter]; rw [hstep1, hstep2]; exact hmemEqRec
    · simp only [evalSWForIter]; rw [hstep1]; exact hgpRec
    · intro i hi; simp only [evalSWForIter]; rw [hstep1]; exact hdistRec i (by omega)
    · simp only [evalSWForIter]; rw [hstep1, hstep2]
      refine ⟨hr1_1, ?_, hr1_rest, hr2_1, ?_, hr2_4, hr2_5, hr2_6, hr2_13, hr2_15, hr2_16, hr2_17, hr2_18, hr2_71, ?_⟩
      · simpa [updateSlot] using hr1_3
      · simpa [updateSlot] using hr2_3
      · simpa [updateSlot] using hr2_72

/-- Outer BFS loop lockstep simulation between `op = 1` (`bfs_checkfree`) and `op = 2` (`bfs_checked`),
tracking `qh = qt ∨ base ≤ qh` so after `nn` iterations `qh = qt` (all reachable vertices expanded!). -/
private theorem bfs_outer_loop_lockstep
    (readable writable : List MemRange)
    (graphBase workBase : BitVec 64) (mem0 : Mem)
    (nn ne srcNat : Nat)
    (hcsr : CsrValid mem0 graphBase nn ne)
    (hsrc : srcNat < nn)
    (hdisj : DisjointGraphWork graphBase workBase)
    (hgraph : spanInRanges graphBase 20496#64 readable)
    (hworkR : spanInRanges workBase 8192#64 readable)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    ∀ (base k qh qt : Nat) (e1 e2 : SlotEnv) (mem : Mem),
      base + k ≤ nn →
      BfsInv mem0 mem graphBase workBase nn ne srcNat qh qt →
      (qh = qt ∨ base ≤ qh) →
      e1 1 = workBase → e1 5 = 1#64 → e1 6 = 2#64 → e1 13 = 0x00000000ffffffff#64 →
      e1 15 = graphBase + 8#64 → e1 16 = graphBase + 12#64 → e1 17 = graphBase + 4112#64 →
      e1 18 = workBase + 4096#64 → e1 20 = BitVec.ofNat 64 qh → e1 21 = BitVec.ofNat 64 qt →
      e1 53 = BitVec.ofNat 64 nn →
      e2 1 = workBase → e2 5 = 1#64 → e2 6 = 2#64 → e2 13 = 0x00000000ffffffff#64 →
      e2 15 = graphBase + 8#64 → e2 16 = graphBase + 12#64 → e2 17 = graphBase + 4112#64 →
      e2 18 = workBase + 4096#64 → e2 20 = BitVec.ofNat 64 qh → e2 21 = BitVec.ofNat 64 qt →
      e2 71 = BitVec.ofNat 64 nn → e2 72 = BitVec.ofNat 64 ne →
      let step1 := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op1OuterLoopBody e w0
        (updateSlot e' 60 (i + 1#64), w')
      let safe1 := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op1OuterLoopBody e w0
      let step2 := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op2OuterLoopBody e w0
        (updateSlot e' 81 (i + 1#64), w')
      let r1 := evalSWForIter step1 base k e1 { mem := mem }
      let r2 := evalSWForIter step2 base k e2 { mem := mem }
      SWForIterSafe step1 safe1 base k e1 { mem := mem } ∧
      r1.2.mem = r2.2.mem ∧
      ∃ qh' qt',
        BfsInv mem0 r1.2.mem graphBase workBase nn ne srcNat qh' qt' ∧
        (qh' = qt' ∨ base + k ≤ qh') ∧
        r1.1 21 = BitVec.ofNat 64 qt' ∧ r2.1 21 = BitVec.ofNat 64 qt' := by
  have hnn : nn ≤ 1024 := hcsr.2.1
  have hne : ne ≤ 4096 := hcsr.2.2.1
  have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  intro base k
  induction k generalizing base with
  | zero =>
    intro qh qt e1 e2 mem _ hinv hprog _ _ _ _ _ _ _ _ _ h1_21 _ _ _ _ _ _ _ _ _ _ h2_21 _ _
    exact ⟨trivial, rfl, qh, qt, hinv, hprog, h1_21, h2_21⟩
  | succ k ih =>
    intro qh qt e1 e2 mem hbk hinv hprog
      h1_1 h1_5 h1_6 h1_13 h1_15 h1_16 h1_17 h1_18 h1_20 h1_21 h1_53
      h2_1 h2_5 h2_6 h2_13 h2_15 h2_16 h2_17 h2_18 h2_20 h2_21 h2_71 h2_72
    have hqhLe : qh ≤ qt := hinv.qhLeQt
    have hqtLe : qt ≤ nn := hinv.qtLeNn
    by_cases hlt : qh < qt
    · -- Active pop: dequeue `u = queue[qh]` and run lockstep inner loop!
      have hhas : evalScalarBinOp .ult (BitVec.ofNat 64 qh) (BitVec.ofNat 64 qt) = 1#64 := by
        rw [evalScalar_ult_ofNat qh qt (by omega) (by omega)]; simp [hlt]
      have hqhIn : evalScalarBinOp .ult (BitVec.ofNat 64 qh) (BitVec.ofNat 64 nn) = 1#64 := by
        rw [evalScalar_ult_ofNat qh nn (by omega) (by omega)]; simp [show qh < nn by omega]
      have hshl_qh : evalScalarBinOp .shl (BitVec.ofNat 64 qh) 2#64 = BitVec.ofNat 64 (4 * qh) :=
        evalScalar_shl2_ofNat qh (by omega)
      have hqAddr : workBase + 4096#64 + BitVec.ofNat 64 (4 * qh) = workBase + BitVec.ofNat 64 (4096 + 4 * qh) :=
        bv64_add_ofNat_assoc workBase 4096 (4 * qh)
      let u := queueAt mem workBase qh
      have huLt : u < nn := hinv.queueInDom qh hlt
      have huIn : evalScalarBinOp .ult (BitVec.ofNat 64 u) (BitVec.ofNat 64 nn) = 1#64 := by
        rw [evalScalar_ult_ofNat u nn (by omega) (by omega)]; simp [huLt]
      have hqh_add1 : evalScalarBinOp .add (BitVec.ofNat 64 qh) 1#64 = BitVec.ofNat 64 (qh + 1) := by
        simp only [evalScalarBinOp]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hshl_u : evalScalarBinOp .shl (BitVec.ofNat 64 u) 2#64 = BitVec.ofNat 64 (4 * u) :=
        evalScalar_shl2_ofNat u (by omega)
      let du := distAt mem workBase u
      have hduLe : du ≤ qh := hinv.queueDistLeIdx qh hlt
      have hdu_add1 : evalScalarBinOp .add (BitVec.ofNat 64 du) 1#64 = BitVec.ofNat 64 (du + 1) := by
        simp only [evalScalarBinOp]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hrAddr1 : graphBase + 8#64 + BitVec.ofNat 64 (4 * u) = graphBase + BitVec.ofNat 64 (8 + 4 * u) :=
        bv64_add_ofNat_assoc graphBase 8 (4 * u)
      have hrAddr2 : graphBase + 12#64 + BitVec.ofNat 64 (4 * u) = graphBase + BitVec.ofNat 64 (8 + 4 * (u + 1)) := by
        have h := bv64_add_ofNat_assoc graphBase 12 (4 * u)
        rw [show 12 + 4 * u = 8 + 4 * (u + 1) by omega] at h; exact h
      have hrsEq : rowOffAt mem graphBase u = rowOffAt mem0 graphBase u :=
        u32At_of_graphPreserved hinv.graphPres (by omega)
      have hreEq : rowOffAt mem graphBase (u + 1) = rowOffAt mem0 graphBase (u + 1) :=
        u32At_of_graphPreserved hinv.graphPres (by omega)
      let rs := rowOffAt mem0 graphBase u
      let re := rowOffAt mem0 graphBase (u + 1)
      have hrowProp := hcsr.2.2.2.2.2.2.2.1 u huLt
      have hmono : rs ≤ re := hrowProp.1
      have hreLe : re ≤ ne := hrowProp.2
      have hdeg : evalScalarBinOp .sub (BitVec.ofNat 64 re) (BitVec.ofNat 64 rs) = BitVec.ofNat 64 (re - rs) := by
        simp only [evalScalarBinOp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show rs < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show re < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show re - rs < 2 ^ 64 by omega)]
        omega
      have hdegToNat : (BitVec.ofNat 64 (re - rs)).toNat = re - rs := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show re - rs < 2 ^ 64 by omega)]
      have hshl_rs : evalScalarBinOp .shl (BitVec.ofNat 64 rs) 2#64 = BitVec.ofNat 64 (4 * rs) :=
        evalScalar_shl2_ofNat rs (by omega)
      have hebAddr : evalScalarBinOp .add (graphBase + 4112#64) (BitVec.ofNat 64 (4 * rs)) =
          graphBase + BitVec.ofNat 64 (4112 + 4 * rs) := by
        simp only [evalScalarBinOp]; exact bv64_add_ofNat_assoc graphBase 4112 (4 * rs)
      have hr2Mono : evalScalarBinOp .ule (BitVec.ofNat 64 rs) (BitVec.ofNat 64 re) = 1#64 := by
        rw [evalScalar_ule_ofNat rs re (by omega) (by omega)]; simp [hmono]
      have hr2Bnd : evalScalarBinOp .ule (BitVec.ofNat 64 re) (BitVec.ofNat 64 ne) = 1#64 := by
        rw [evalScalar_ule_ofNat re ne (by omega) (by omega)]; simp [hreLe]
      -- Build InnerBfsInv at eRel = 0
      have hinner0 : InnerBfsInv mem0 mem graphBase workBase nn ne srcNat qh u du rs re 0 qt := {
        graphPres := hinv.graphPres
        qhPopLtQt := hlt
        qtLeNn := hinv.qtLeNn
        srcDist := hinv.srcDist
        uEq := rfl
        duEq := rfl
        queueInDom := hinv.queueInDom
        queueDistLeIdx := hinv.queueDistLeIdx
        queueInj := hinv.queueInj
        visitedInQueue := hinv.visitedInQueue
        queueMono := hinv.queueMono
        curBound := hinv.frontierBound hlt
        prevExpandedTri := hinv.expandedTri
        curExpandedTri := fun e he1 he2 => by omega
      }
      -- Construct exact pre-inner environments for op1 and op2
      let e1Pre : SlotEnv :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot
                          (updateSlot
                            (updateSlot
                              (updateSlot (updateSlot e1 61 1#64) 23 (BitVec.ofNat 64 (4 * qh)))
                              62 (BitVec.ofNat 64 u))
                            20 (BitVec.ofNat 64 (qh + 1)))
                          23 (BitVec.ofNat 64 (4 * u)))
                        63 (BitVec.ofNat 64 du))
                      25 (BitVec.ofNat 64 (du + 1)))
                    64 (BitVec.ofNat 64 rs))
                  65 (BitVec.ofNat 64 re))
                66 (BitVec.ofNat 64 (re - rs)))
              67 (BitVec.ofNat 64 (4 * rs)))
            68 (graphBase + BitVec.ofNat 64 (4112 + 4 * rs)))
          69 0#64
      let e2Pre : SlotEnv :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot
                          (updateSlot
                            (updateSlot
                              (updateSlot
                                (updateSlot
                                  (updateSlot
                                    (updateSlot
                                      (updateSlot (updateSlot e2 82 1#64) 83 1#64)
                                      84 1#64)
                                    23 (BitVec.ofNat 64 (4 * qh)))
                                  85 (BitVec.ofNat 64 u))
                                20 (BitVec.ofNat 64 (qh + 1)))
                              86 1#64)
                            23 (BitVec.ofNat 64 (4 * u)))
                          87 (BitVec.ofNat 64 du))
                        25 (BitVec.ofNat 64 (du + 1)))
                      88 (BitVec.ofNat 64 rs))
                    89 (BitVec.ofNat 64 re))
                  90 1#64)
                91 1#64)
              92 1#64)
            93 (BitVec.ofNat 64 (re - rs)))
          94 0#64
      have hinner := bfs_inner_loop_lockstep readable writable graphBase workBase mem0
        nn ne srcNat qh u du rs re hcsr hsrc hdisj hreLe hmono hgraph hworkR hworkW
        0 (re - rs) qt e1Pre e2Pre mem (by omega) hinner0
        (by simp [e1Pre, updateSlot, h1_1]) (by simp [e1Pre, updateSlot, h1_5])
        (by simp [e1Pre, updateSlot, h1_6]) (by simp [e1Pre, updateSlot, h1_13])
        (by simp [e1Pre, updateSlot, h1_15]) (by simp [e1Pre, updateSlot, h1_16])
        (by simp [e1Pre, updateSlot, h1_17]) (by simp [e1Pre, updateSlot, h1_18])
        (by simp [e1Pre, updateSlot]) (by simp [e1Pre, updateSlot, h1_21])
        (by simp [e1Pre, updateSlot]) (by simp [e1Pre, updateSlot, h1_53])
        (by simp [e1Pre, updateSlot]) (by simp [e1Pre, updateSlot])
        (by simp [e2Pre, updateSlot, h2_1]) (by simp [e2Pre, updateSlot, h2_5])
        (by simp [e2Pre, updateSlot, h2_6]) (by simp [e2Pre, updateSlot, h2_13])
        (by simp [e2Pre, updateSlot, h2_15]) (by simp [e2Pre, updateSlot, h2_16])
        (by simp [e2Pre, updateSlot, h2_17]) (by simp [e2Pre, updateSlot, h2_18])
        (by simp [e2Pre, updateSlot]) (by simp [e2Pre, updateSlot, h2_21])
        (by simp [e2Pre, updateSlot]) (by simp [e2Pre, updateSlot, h2_71])
        (by simp [e2Pre, updateSlot, h2_72]) (by simp [e2Pre, updateSlot])
        (by simp [e2Pre, updateSlot])
      rcases hinner with ⟨hsafeIn, hmemInEq, qtMid, hinvIn,
        h1m_1, h1m_5, h1m_6, h1m_13, h1m_15, h1m_16, h1m_17, h1m_18, h1m_20, h1m_21, h1m_53,
        h2m_1, h2m_5, h2m_6, h2m_13, h2m_15, h2m_16, h2m_17, h2m_18, h2m_20, h2m_21, h2m_71, h2m_72⟩
      have hbfsMid : BfsInv mem0 _ graphBase workBase nn ne srcNat (qh + 1) qtMid :=
        innerInv_to_bfsInv rfl rfl hmono (by simpa using hinvIn)
      have hband11 : evalScalarBinOp .band 1#64 1#64 = 1#64 := rfl
      have huDef : u32At mem workBase (4096 + 4 * qh) = u := rfl
      have hduDef : u32At mem workBase (4 * u) = du := rfl
      have hrsDef : u32At mem graphBase (8 + 4 * u) = rs := hrsEq
      have hreDef : u32At mem graphBase (8 + 4 * (u + 1)) = re := hreEq
      have houter1 :
          evalStoreWorldStmt [] op1OuterLoopBody e1 { mem := mem } =
          evalSWForIter
            (fun i e w0 =>
              let x := evalStoreWorldStmt [] op1InnerLoopBody e w0
              (updateSlot x.1 69 (i + 1#64), x.2))
            0 (re - rs) e1Pre { mem := mem } := by
        simp only [op1OuterLoopBody, evalStoreWorldStmt, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_20, h1_21, hhas, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true,
          h1_6, hshl_qh, h1_18, hqAddr, readLoadWidth_u32_eq, huDef, h1_5, hqh_add1,
          hshl_u, h1_1, hduDef, hdu_add1, h1_15, hrAddr1, h1_16, hrAddr2, hrsDef, hreDef,
          hdeg, hshl_rs, h1_17, hebAddr, hdegToNat]
        rfl
      have houter2 :
          evalStoreWorldStmt [] op2OuterLoopBody e2 { mem := mem } =
          evalSWForIter
            (fun i e w0 =>
              let x := evalStoreWorldStmt [] op2InnerLoopBody e w0
              (updateSlot x.1 94 (i + 1#64), x.2))
            0 (re - rs) e2Pre { mem := mem } := by
        simp only [op2OuterLoopBody, evalStoreWorldStmt, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h2_20, h2_21, h2_71, hhas, hqhIn, hband11, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true,
          h2_6, hshl_qh, h2_18, hqAddr, readLoadWidth_u32_eq, huDef, h2_5, hqh_add1, huIn,
          hshl_u, h2_1, hduDef, hdu_add1, h2_15, hrAddr1, h2_16, hrAddr2, hrsDef, hreDef,
          h2_72, hr2Mono, hr2Bnd, hdeg, hdegToNat]
        rfl
      have hbodySafe : SWStmtSafe [] readable writable op1OuterLoopBody e1 { mem := mem } := by
        have hsafe_q : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4096 + 4 * qh)) 4 readable = true :=
          inAnyRange_sub_u32 hworkR (by omega) (by omega)
        have hsafe_d : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * u)) 4 readable = true :=
          inAnyRange_sub_u32 hworkR (by omega) (by omega)
        have hsafe_r1 : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (8 + 4 * u)) 4 readable = true :=
          inAnyRange_sub_u32 hgraph (by omega) (by omega)
        have hsafe_r2 : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (8 + 4 * (u + 1))) 4 readable = true :=
          inAnyRange_sub_u32 hgraph (by omega) (by omega)
        simp only [SWStmtSafe, op1OuterLoopBody, evalStoreWorldStmt, updateSlot,
          LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_20, h1_21, hhas, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true,
          h1_6, hshl_qh, h1_18, hqAddr, readLoadWidth_u32_eq, huDef, h1_5, hqh_add1,
          hshl_u, h1_1, hduDef, hdu_add1, h1_15, hrAddr1, h1_16, hrAddr2, hrsDef, hreDef,
          hdeg, hshl_rs, h1_17, hebAddr, hdegToNat, hsafe_q, hsafe_d, hsafe_r1, hsafe_r2,
          and_self, true_and]
        exact ⟨by omega, hsafeIn⟩
      let r1In := evalSWForIter
        (fun i e w0 =>
          let x := evalStoreWorldStmt [] op1InnerLoopBody e w0
          (updateSlot x.1 69 (i + 1#64), x.2))
        0 (re - rs) e1Pre { mem := mem }
      let r2In := evalSWForIter
        (fun i e w0 =>
          let x := evalStoreWorldStmt [] op2InnerLoopBody e w0
          (updateSlot x.1 94 (i + 1#64), x.2))
        0 (re - rs) e2Pre { mem := mem }
      have hwInEq : r2In.2 = r1In.2 := by
        cases h1 : r1In.2; cases h2 : r2In.2
        have h : r1In.2.mem = r2In.2.mem := hmemInEq
        rw [h1, h2] at h; simp at h; rw [h]
      have hrec := ih (base + 1) (qh + 1) qtMid
        (updateSlot r1In.1 60 (BitVec.ofNat 64 base + 1#64))
        (updateSlot r2In.1 81 (BitVec.ofNat 64 base + 1#64))
        r1In.2.mem (by omega) hbfsMid (by omega)
        (by simpa [updateSlot, r1In] using h1m_1) (by simpa [updateSlot, r1In] using h1m_5)
        (by simpa [updateSlot, r1In] using h1m_6) (by simpa [updateSlot, r1In] using h1m_13)
        (by simpa [updateSlot, r1In] using h1m_15) (by simpa [updateSlot, r1In] using h1m_16)
        (by simpa [updateSlot, r1In] using h1m_17) (by simpa [updateSlot, r1In] using h1m_18)
        (by simpa [updateSlot, r1In] using h1m_20) (by simpa [updateSlot, r1In] using h1m_21)
        (by simpa [updateSlot, r1In] using h1m_53)
        (by simpa [updateSlot, r2In] using h2m_1) (by simpa [updateSlot, r2In] using h2m_5)
        (by simpa [updateSlot, r2In] using h2m_6) (by simpa [updateSlot, r2In] using h2m_13)
        (by simpa [updateSlot, r2In] using h2m_15) (by simpa [updateSlot, r2In] using h2m_16)
        (by simpa [updateSlot, r2In] using h2m_17) (by simpa [updateSlot, r2In] using h2m_18)
        (by simpa [updateSlot, r2In] using h2m_20) (by simpa [updateSlot, r2In] using h2m_21)
        (by simpa [updateSlot, r2In] using h2m_71) (by simpa [updateSlot, r2In] using h2m_72)
      rcases hrec with ⟨hsafeRec, hmemEqRec, qh', qt', hinvRec, hprogRec, h1_21r, h2_21r⟩
      have hw1Form : r1In.2 = { mem := r1In.2.mem } := by cases r1In.2; rfl
      refine ⟨⟨hbodySafe, by dsimp only; rw [houter1]; change SWForIterSafe _ _ _ _ _ r1In.2; rw [hw1Form]; exact hsafeRec⟩,
        ?_, qh', qt', ?_, by omega, ?_, ?_⟩
      · simp only [evalSWForIter]; rw [houter1, houter2]; change (evalSWForIter _ _ _ _ r1In.2).2.mem = (evalSWForIter _ _ _ _ r2In.2).2.mem
        rw [hwInEq, hw1Form]; exact hmemEqRec
      · simp only [evalSWForIter]; rw [houter1]; change BfsInv _ (evalSWForIter _ _ _ _ r1In.2).2.mem _ _ _ _ _ _ _
        rw [hw1Form]; exact hinvRec
      · simp only [evalSWForIter]; rw [houter1]; change (evalSWForIter _ _ _ _ r1In.2).1 21 = _
        rw [hw1Form]; exact h1_21r
      · simp only [evalSWForIter]; rw [houter2]; change (evalSWForIter _ _ _ _ r2In.2).1 21 = _
        rw [hwInEq, hw1Form]; exact h2_21r
    · -- Queue exhausted (`qh = qt`): no-op step for BOTH `op = 1` and `op = 2`!
      have hqEq : qh = qt := by omega
      have hhas0 : evalScalarBinOp .ult (BitVec.ofNat 64 qh) (BitVec.ofNat 64 qt) = 0#64 := by
        rw [evalScalar_ult_ofNat qh qt (by omega) (by omega)]; simp [hlt]
      have hband0 : ∀ x, evalScalarBinOp .band 0#64 x = 0#64 := fun x => by
        simp [evalScalarBinOp]
      have hbodySafe : SWStmtSafe [] readable writable op1OuterLoopBody e1 { mem := mem } := by
        simp only [SWStmtSafe, op1OuterLoopBody, evalStoreWorldStmt, updateSlot,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_20, h1_21, hhas0, bne_self_eq_false, and_self]
      have hstep1 : evalStoreWorldStmt [] op1OuterLoopBody e1 { mem := mem } = (updateSlot e1 61 0#64, { mem := mem }) := by
        simp only [op1OuterLoopBody, evalStoreWorldStmt, updateSlot,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h1_20, h1_21, hhas0, bne_self_eq_false]
      have hstep2 : evalStoreWorldStmt [] op2OuterLoopBody e2 { mem := mem } =
          (updateSlot (updateSlot (updateSlot e2 82 0#64) 83 (evalScalarBinOp .ult (BitVec.ofNat 64 qh) (BitVec.ofNat 64 nn))) 84 0#64,
           { mem := mem }) := by
        simp only [op2OuterLoopBody, evalStoreWorldStmt, updateSlot,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          h2_20, h2_21, h2_71, hhas0, hband0, bne_self_eq_false]
      have hrec := ih (base + 1) qh qt
        (updateSlot (updateSlot e1 61 0#64) 60 (BitVec.ofNat 64 base + 1#64))
        (updateSlot (updateSlot (updateSlot (updateSlot e2 82 0#64) 83 (evalScalarBinOp .ult (BitVec.ofNat 64 qh) (BitVec.ofNat 64 nn))) 84 0#64) 81 (BitVec.ofNat 64 base + 1#64))
        mem (by omega) hinv (Or.inl hqEq)
        (by simp [updateSlot, h1_1]) (by simp [updateSlot, h1_5])
        (by simp [updateSlot, h1_6]) (by simp [updateSlot, h1_13])
        (by simp [updateSlot, h1_15]) (by simp [updateSlot, h1_16])
        (by simp [updateSlot, h1_17]) (by simp [updateSlot, h1_18])
        (by simp [updateSlot, h1_20]) (by simp [updateSlot, h1_21])
        (by simp [updateSlot, h1_53])
        (by simp [updateSlot, h2_1]) (by simp [updateSlot, h2_5])
        (by simp [updateSlot, h2_6]) (by simp [updateSlot, h2_13])
        (by simp [updateSlot, h2_15]) (by simp [updateSlot, h2_16])
        (by simp [updateSlot, h2_17]) (by simp [updateSlot, h2_18])
        (by simp [updateSlot, h2_20]) (by simp [updateSlot, h2_21])
        (by simp [updateSlot, h2_71]) (by simp [updateSlot, h2_72])
      rcases hrec with ⟨hsafeRec, hmemEqRec, qh', qt', hinvRec, hprogRec, h1_21r, h2_21r⟩
      refine ⟨⟨hbodySafe, by dsimp only; rw [hstep1]; exact hsafeRec⟩, ?_, qh', qt', ?_, by omega, ?_, ?_⟩
      · simp only [evalSWForIter]; rw [hstep1, hstep2]; exact hmemEqRec
      · simp only [evalSWForIter]; rw [hstep1]; exact hinvRec
      · simp only [evalSWForIter]; rw [hstep1]; exact h1_21r
      · simp only [evalSWForIter]; rw [hstep2]; exact h2_21r

/-- **Theorem 2 (`bfs_checkfree_safe_and_equiv_checked`)**:
Under `CsrValid mem0 graphBase nn ne` (established by `op = 0`) and `DisjointGraphWork graphBase workBase`:
1. **`op = 1` (`bfs_checkfree`) is 100% memory-safe (`SWStmtSafe`)** despite ZERO per-edge or per-vertex
   bounds checks inside its traversal loops!
2. **Exact equivalence with `op = 2` (`bfs_checked`)**: `op = 1` and `op = 2` return the IDENTICAL
   64-bit return value AND produce byte-for-byte IDENTICAL final memory (`finalMem1 = finalMem2`)!
3. **BFS correctness invariants (when `src.toNat < nn`)**:
   - `1 ≤ retVal.toNat ≤ nn` (reachable count),
   - `dist[src] = 0`,
   - shortest-path triangle inequality on ALL reached vertices:
     `∀ u < nn, dist[u] ≠ 0xFFFFFFFF → ∀ e ∈ [rowOff[u], rowOff[u+1]), dist[colIdx[e]] ≠ 0xFFFFFFFF ∧ dist[colIdx[e]] ≤ dist[u] + 1`,
   - `%graph` is byte-for-byte untouched.
4. **Fail-closed invalid `src` (`src.toNat ≥ nn`)**: returns `-22` (`0xffffffffffffffea#64`) with ZERO mutation! -/
theorem bfs_checkfree_safe_and_equiv_checked
    (readable writable : List MemRange)
    (graphBase workBase src : BitVec 64) (mem0 : Mem)
    (nn ne : Nat)
    (hcsr : CsrValid mem0 graphBase nn ne)
    (hdisj : DisjointGraphWork graphBase workBase)
    (hgraph : spanInRanges graphBase 20496#64 readable)
    (hworkR : spanInRanges workBase 8192#64 readable)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    let r1 := evalStoreWorldProg csrBfsProg [] graphBase workBase 1#64 src mem0
    let r2 := evalStoreWorldProg csrBfsProg [] graphBase workBase 2#64 src mem0
    SWStmtSafe [] readable writable csrBfsProg.body
      (initSlotEnv graphBase workBase 1#64 src) { mem := mem0 } ∧
    r1.1 = r2.1 ∧
    r1.2 = r2.2 ∧
    GraphPreserved mem0 r1.2 graphBase ∧
    (src.toNat < nn →
      1 ≤ r1.1.toNat ∧ r1.1.toNat ≤ nn ∧
      distAt r1.2 workBase src.toNat = 0 ∧
      (∀ u, u < nn → distAt r1.2 workBase u ≠ UNVISITED_U32 →
        ∀ e, rowOffAt mem0 graphBase u ≤ e → e < rowOffAt mem0 graphBase (u + 1) →
          let v := colIdxAt mem0 graphBase e
          distAt r1.2 workBase v ≠ UNVISITED_U32 ∧
          distAt r1.2 workBase v ≤ distAt r1.2 workBase u + 1)) ∧
    (nn ≤ src.toNat → r1.1 = 0xffffffffffffffea#64 ∧ r1.2 = mem0) := by
  have hnn1 : 1 ≤ nn := hcsr.1
  have hnn1024 : nn ≤ 1024 := hcsr.2.1
  have hne4096 : ne ≤ 4096 := hcsr.2.2.1
  have hnnEq : u32At mem0 graphBase 0 = nn := hcsr.2.2.2.1
  have hneEq : u32At mem0 graphBase 4 = ne := hcsr.2.2.2.2.1
  have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h2ne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have heq11 : evalScalarBinOp .eq 1#64 1#64 = 1#64 := rfl
  have heq21 : evalScalarBinOp .eq 2#64 1#64 = 0#64 := rfl
  have heq22 : evalScalarBinOp .eq 2#64 2#64 = 1#64 := rfl
  have hnn_ge1 : evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn) = 1#64 := by
    change evalScalarBinOp .ule (BitVec.ofNat 64 1) (BitVec.ofNat 64 nn) = 1#64
    rw [evalScalar_ule_ofNat 1 nn (by omega) (by omega)]; simp [hnn1]
  have hnn_le : evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64 = 1#64 := by
    change evalScalarBinOp .ule (BitVec.ofNat 64 nn) (BitVec.ofNat 64 1024) = 1#64
    rw [evalScalar_ule_ofNat nn 1024 (by omega) (by omega)]; simp [hnn1024]
  have hne_le : evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64 = 1#64 := by
    change evalScalarBinOp .ule (BitVec.ofNat 64 ne) (BitVec.ofNat 64 4096) = 1#64
    rw [evalScalar_ule_ofNat ne 4096 (by omega) (by omega)]; simp [hne4096]
  have hband11 : evalScalarBinOp .band 1#64 1#64 = 1#64 := rfl
  have hband10 : evalScalarBinOp .band 1#64 0#64 = 0#64 := rfl
  have hsrc_cmp : evalScalarBinOp .ult src (BitVec.ofNat 64 nn) =
      if src.toNat < nn then 1#64 else 0#64 :=
    evalScalar_ult_bv_nat src nn (by omega)
  dsimp only [evalStoreWorldProg]
  rw [eval_prologue_step, eval_prologue_step, safe_prologue_iff]
  simp only [dispatchStmt, evalStoreWorldStmt, SWStmtSafe, prologueEnv, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    beq_false_of_ne h1ne0, beq_false_of_ne h2ne0, heq11, heq21, heq22,
    bne_self_eq_false, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true]
  have hsafe_nn : inAnyRangeSpanB (graphBase + 0#64) 4 readable = true :=
    inAnyRange_sub_u32 (off := 0) hgraph (by omega) (by omega)
  simp only [op1Body, op2Body, evalStoreWorldStmt, SWStmtSafe, updateSlot, prologueEnv,
    LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    readLoadWidth_u32_eq, hnnEq, hneEq, hnn_ge1, hnn_le, hne_le, hband11, hsrc_cmp,
    hsafe_nn, and_self, true_and]
  by_cases hsrc : src.toNat < nn
  · simp only [hsrc, ↓reduceIte, hband11, bne_iff_ne, ne_eq, h1ne0, not_false_eq_true]
    have hnnToNat : (BitVec.ofNat 64 nn).toNat = nn := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show nn < 2 ^ 64 by omega)]
    -- Apply init loop lockstep
    let e1Init0 : SlotEnv :=
      updateSlot
        (updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot (prologueEnv graphBase workBase 1#64 src) 52 1#64)
                      19 0xffffffffffffffea#64)
                    53 (BitVec.ofNat 64 nn))
                  54 1#64)
                55 1#64)
              56 1#64)
            57 1#64)
          58 1#64)
        59 0#64
    let e2Init0 : SlotEnv :=
      updateSlot
        (updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot
                          (updateSlot
                            (updateSlot (prologueEnv graphBase workBase 2#64 src) 52 0#64)
                            70 1#64)
                          19 0xffffffffffffffea#64)
                        71 (BitVec.ofNat 64 nn))
                      72 (BitVec.ofNat 64 ne))
                    73 1#64)
                  74 1#64)
                75 1#64)
              76 1#64)
            77 1#64)
          78 1#64)
        79 1#64
    have hinit := bfs_init_loop_lockstep readable writable graphBase workBase mem0 nn hnn1024 hdisj hworkW
      0 nn e1Init0 (updateSlot e2Init0 80 0#64) mem0 (by omega)
      (fun _ _ => rfl) (fun i hi => by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rcases hinit with ⟨hsafeInit, hmemInitEq, hgpInit, hdistInit,
      hi1_1, hi1_3, hi1_4, hi1_5, hi1_6, hi1_13, hi1_15, hi1_16, hi1_17, hi1_18, hi1_53,
      hi2_1, hi2_3, hi2_4, hi2_5, hi2_6, hi2_13, hi2_15, hi2_16, hi2_17, hi2_18, hi2_71, hi2_72⟩
    let r1Init := evalSWForIter
      (fun i e w0 =>
        let x := evalStoreWorldStmt [] op1InitLoopBody e w0
        (updateSlot x.1 59 (i + 1#64), x.2))
      0 nn e1Init0 { mem := mem0 }
    let r2Init := evalSWForIter
      (fun i e w0 =>
        let x := evalStoreWorldStmt [] op2InitLoopBody e w0
        (updateSlot x.1 80 (i + 1#64), x.2))
      0 nn (updateSlot e2Init0 80 0#64) { mem := mem0 }
    have hshl_src : evalScalarBinOp .shl src 2#64 = BitVec.ofNat 64 (4 * src.toNat) :=
      evalScalar_shl2_bv src (by omega)
    have hsrcQAddr : workBase + 4096#64 + 0#64 = workBase + BitVec.ofNat 64 4096 := by simp
    let mS1 := writeU32 r1Init.2.mem (workBase + BitVec.ofNat 64 (4 * src.toNat)) (BitVec.extractLsb' 0 32 0#64)
    let mS2 := writeU32 mS1 (workBase + BitVec.ofNat 64 4096) (BitVec.extractLsb' 0 32 src)
    -- Establish BfsInv after source initialization (`qh = 0, qt = 1, dist[src] = 0, queue[0] = src`)
    have hbfs0 : BfsInv mem0 mS2 graphBase workBase nn ne src.toNat 0 1 := by
      have hdist_src : distAt mS2 workBase src.toNat = 0 := by
        unfold distAt
        rw [u32At_writeU32_other mS1 workBase 4096 (4 * src.toNat) _ (by omega) (by omega) (Or.inl (by omega))]
        have h := u32At_writeU32_same r1Init.2.mem workBase (4 * src.toNat) 0#64 (by decide)
        change u32At (writeU32 r1Init.2.mem (workBase + BitVec.ofNat 64 (4 * src.toNat)) (BitVec.extractLsb' 0 32 0#64)) workBase (4 * src.toNat) = 0
        rw [h]; rfl
      have hdist_other : ∀ v, v < nn → v ≠ src.toNat → distAt mS2 workBase v = UNVISITED_U32 := by
        intro v hv hne
        unfold distAt
        rw [u32At_writeU32_other mS1 workBase 4096 (4 * v) _ (by omega) (by omega) (Or.inl (by omega))]
        rw [u32At_writeU32_other r1Init.2.mem workBase (4 * src.toNat) (4 * v) _ (by omega) (by omega) (by omega)]
        exact hdistInit v (by omega)
      have hq0 : queueAt mS2 workBase 0 = src.toNat := by
        unfold queueAt
        exact u32At_writeU32_same mS1 workBase 4096 src (by omega)
      refine {
        graphPres := graphPreserved_writeWork hdisj
          (graphPreserved_writeWork hdisj hgpInit (by omega) _) (by omega) _
        qhLeQt := by omega
        qtLeNn := hnn1
        srcDist := hdist_src
        queueInDom := fun i hi => by
          have hi0 : i = 0 := by omega
          rw [hi0, hq0]
          exact hsrc
        queueDistLeIdx := fun i hi => by
          have hi0 : i = 0 := by omega
          rw [hi0, hq0, hdist_src]
          omega
        queueInj := fun i j hi hj hij => by omega
        visitedInQueue := fun v hv hdv => by
          by_cases hvs : v = src.toNat
          · exact ⟨0, by omega, by rw [hq0, hvs]⟩
          · exact absurd (hdist_other v hv hvs) hdv
        queueMono := fun i j hij hj => by
          have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          rw [hi0, hj0]
          exact Nat.le_refl _
        frontierBound := fun _ j hj => by
          have hj0 : j = 0 := by omega
          rw [hj0, hq0, hdist_src]
          omega
        expandedTri := fun i hi => by omega
      }
    -- Apply outer loop lockstep
    let e1Out0 : SlotEnv :=
      updateSlot (updateSlot (updateSlot (updateSlot r1Init.1 23 (BitVec.ofNat 64 (4 * src.toNat))) 20 0#64) 21 1#64) 60 0#64
    let e2Out0 : SlotEnv :=
      updateSlot (updateSlot (updateSlot (updateSlot r2Init.1 23 (BitVec.ofNat 64 (4 * src.toNat))) 20 0#64) 21 1#64) 81 0#64
    have houter := bfs_outer_loop_lockstep readable writable graphBase workBase mem0 nn ne src.toNat
      hcsr hsrc hdisj hgraph hworkR hworkW 0 nn 0 1 e1Out0 e2Out0 mS2 (by omega) hbfs0 (Or.inr (by omega))
      (by simpa [e1Out0, updateSlot, r1Init] using hi1_1) (by simpa [e1Out0, updateSlot, r1Init] using hi1_5)
      (by simpa [e1Out0, updateSlot, r1Init] using hi1_6) (by simpa [e1Out0, updateSlot, r1Init] using hi1_13)
      (by simpa [e1Out0, updateSlot, r1Init] using hi1_15) (by simpa [e1Out0, updateSlot, r1Init] using hi1_16)
      (by simpa [e1Out0, updateSlot, r1Init] using hi1_17) (by simpa [e1Out0, updateSlot, r1Init] using hi1_18)
      (by simp [e1Out0, updateSlot]) (by simp [e1Out0, updateSlot])
      (by simpa [e1Out0, updateSlot, r1Init] using hi1_53)
      (by simpa [e2Out0, updateSlot, r2Init] using hi2_1) (by simpa [e2Out0, updateSlot, r2Init] using hi2_5)
      (by simpa [e2Out0, updateSlot, r2Init] using hi2_6) (by simpa [e2Out0, updateSlot, r2Init] using hi2_13)
      (by simpa [e2Out0, updateSlot, r2Init] using hi2_15) (by simpa [e2Out0, updateSlot, r2Init] using hi2_16)
      (by simpa [e2Out0, updateSlot, r2Init] using hi2_17) (by simpa [e2Out0, updateSlot, r2Init] using hi2_18)
      (by simp [e2Out0, updateSlot]) (by simp [e2Out0, updateSlot])
      (by simpa [e2Out0, updateSlot, r2Init] using hi2_71)
      (by simpa [e2Out0, e2Init0, updateSlot, r2Init] using hi2_72)
    rcases houter with ⟨hsafeOut, hmemOutEq, qhF, qtF, hbfsF, hprogF, h1_21F, h2_21F⟩
    have hqhEqQt : qhF = qtF := by have := hbfsF.qhLeQt; have := hbfsF.qtLeNn; omega
    have hqtPos : 1 ≤ qtF := by
      have hsd := hbfsF.srcDist
      rcases hbfsF.visitedInQueue src.toNat hsrc (by rw [hsd]; unfold UNVISITED_U32; omega) with ⟨i, hi, _⟩
      omega
    -- Connect op1RunBody & op2RunBody to r1Init/r2Init + outer loop
    have hrun1 :
        evalStoreWorldStmt [] op1RunBody
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot (prologueEnv graphBase workBase 1#64 src) 52 1#64)
                        19 0xffffffffffffffea#64)
                      53 (BitVec.ofNat 64 nn))
                    54 1#64)
                  55 1#64)
                56 1#64)
              57 1#64)
            58 1#64)
          { mem := mem0 } =
        (let rO := evalSWForIter
            (fun i e w0 =>
              let x := evalStoreWorldStmt [] op1OuterLoopBody e w0
              (updateSlot x.1 60 (i + 1#64), x.2))
            0 nn e1Out0 { mem := mS2 }
         (updateSlot rO.1 19 (rO.1 21), rO.2)) := by
      simp only [op1RunBody, evalStoreWorldStmt, updateSlot, writeStoreWidth,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hnnToNat]
      change (let rI := r1Init
              let eS := updateSlot rI.1 23 (evalScalarBinOp .shl (rI.1 3) (rI.1 6))
              let wS1 : World := { mem := writeU32 rI.2.mem (eS 1 + eS 23) (BitVec.extractLsb' 0 32 (eS 4)) }
              let wS2 : World := { mem := writeU32 wS1.mem (eS 18 + eS 4) (BitVec.extractLsb' 0 32 (eS 3)) }
              let eO0 := updateSlot (updateSlot eS 20 (eS 4)) 21 (eS 5)
              let rO := evalSWForIter
                  (fun i e w0 =>
                    let x := evalStoreWorldStmt [] op1OuterLoopBody e w0
                    (updateSlot x.1 60 (i + 1#64), x.2))
                  0 (eO0 53).toNat (updateSlot eO0 60 0#64) wS2
              (updateSlot rO.1 19 (rO.1 21), rO.2)) = _
      have he3 : r1Init.1 3 = src := hi1_3
      have he6 : r1Init.1 6 = 2#64 := hi1_6
      have he1 : r1Init.1 1 = workBase := hi1_1
      have he4 : r1Init.1 4 = 0#64 := hi1_4
      have he5 : r1Init.1 5 = 1#64 := hi1_5
      have he18 : r1Init.1 18 = workBase + 4096#64 := hi1_18
      have he53 : r1Init.1 53 = BitVec.ofNat 64 nn := hi1_53
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        he3, he6, hshl_src, he1, he4, he5, he18, hsrcQAddr, he53, hnnToNat]
      rfl
    have hrun2 :
        evalStoreWorldStmt [] op2RunBody e2Init0 { mem := mem0 } =
        (let rO := evalSWForIter
            (fun i e w0 =>
              let x := evalStoreWorldStmt [] op2OuterLoopBody e w0
              (updateSlot x.1 81 (i + 1#64), x.2))
            0 nn e2Out0 { mem := mS2 }
         (updateSlot rO.1 19 (rO.1 21), rO.2)) := by
      simp only [op2RunBody, evalStoreWorldStmt, updateSlot, writeStoreWidth, e2Init0,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hnnToNat]
      change (let rI := r2Init
              let eS := updateSlot rI.1 23 (evalScalarBinOp .shl (rI.1 3) (rI.1 6))
              let wS1 : World := { mem := writeU32 rI.2.mem (eS 1 + eS 23) (BitVec.extractLsb' 0 32 (eS 4)) }
              let wS2 : World := { mem := writeU32 wS1.mem (eS 18 + eS 4) (BitVec.extractLsb' 0 32 (eS 3)) }
              let eO0 := updateSlot (updateSlot eS 20 (eS 4)) 21 (eS 5)
              let rO := evalSWForIter
                  (fun i e w0 =>
                    let x := evalStoreWorldStmt [] op2OuterLoopBody e w0
                    (updateSlot x.1 81 (i + 1#64), x.2))
                  0 (eO0 71).toNat (updateSlot eO0 81 0#64) wS2
              (updateSlot rO.1 19 (rO.1 21), rO.2)) = _
      have he3 : r2Init.1 3 = src := hi2_3
      have he6 : r2Init.1 6 = 2#64 := hi2_6
      have he1 : r2Init.1 1 = workBase := hi2_1
      have he4 : r2Init.1 4 = 0#64 := hi2_4
      have he5 : r2Init.1 5 = 1#64 := hi2_5
      have he18 : r2Init.1 18 = workBase + 4096#64 := hi2_18
      have he71 : r2Init.1 71 = BitVec.ofNat 64 nn := hi2_71
      have hmEq : r2Init.2.mem = r1Init.2.mem := hmemInitEq.symm
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        he3, he6, hshl_src, he1, he4, he5, he18, hsrcQAddr, he71, hnnToNat, hmEq]
      rfl
    have hrun1Safe :
        SWStmtSafe [] readable writable op1RunBody
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot (prologueEnv graphBase workBase 1#64 src) 52 1#64)
                        19 0xffffffffffffffea#64)
                      53 (BitVec.ofNat 64 nn))
                    54 1#64)
                  55 1#64)
                56 1#64)
              57 1#64)
            58 1#64)
          { mem := mem0 } := by
      simp only [op1RunBody, SWStmtSafe, evalStoreWorldStmt, updateSlot, writeStoreWidth,
        StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        hnnToNat, and_self, true_and, and_true]
      refine ⟨⟨⟨by omega, hsafeInit⟩, ?_⟩, ?_⟩
      · have he1 : r1Init.1 1 = workBase := hi1_1
        have he3 : r1Init.1 3 = src := hi1_3
        have he4 : r1Init.1 4 = 0#64 := hi1_4
        have he6 : r1Init.1 6 = 2#64 := hi1_6
        have he18 : r1Init.1 18 = workBase + 4096#64 := hi1_18
        change inAnyRangeSpanB (r1Init.1 1 + evalScalarBinOp .shl (r1Init.1 3) (r1Init.1 6)) 4 writable = true ∧
          inAnyRangeSpanB (r1Init.1 18 + r1Init.1 4) 4 writable = true
        rw [he1, he3, he4, he6, he18, hshl_src, hsrcQAddr]
        exact ⟨inAnyRange_sub_u32 hworkW (by omega) (by omega),
               inAnyRange_sub_u32 (off := 4096) hworkW (by omega) (by omega)⟩
      · have he1 : r1Init.1 1 = workBase := hi1_1
        have he3 : r1Init.1 3 = src := hi1_3
        have he4 : r1Init.1 4 = 0#64 := hi1_4
        have he5 : r1Init.1 5 = 1#64 := hi1_5
        have he6 : r1Init.1 6 = 2#64 := hi1_6
        have he18 : r1Init.1 18 = workBase + 4096#64 := hi1_18
        have he53 : r1Init.1 53 = BitVec.ofNat 64 nn := hi1_53
        change (r1Init.1 53).toNat < 2 ^ 62 ∧
          SWForIterSafe _ _ 0 (r1Init.1 53).toNat
            (updateSlot (updateSlot (updateSlot (updateSlot r1Init.1 23 (evalScalarBinOp .shl (r1Init.1 3) (r1Init.1 6))) 20 (r1Init.1 4)) 21 (r1Init.1 5)) 60 0#64)
            { mem := writeU32 (writeU32 r1Init.2.mem (r1Init.1 1 + evalScalarBinOp .shl (r1Init.1 3) (r1Init.1 6)) (BitVec.extractLsb' 0 32 (r1Init.1 4))) (r1Init.1 18 + r1Init.1 4) (BitVec.extractLsb' 0 32 (r1Init.1 3)) }
        rw [he1, he3, he4, he5, he6, he18, he53, hshl_src, hsrcQAddr, hnnToNat]
        exact ⟨by omega, hsafeOut⟩
    change SWStmtSafe [] readable writable op1RunBody _ { mem := mem0 } ∧ _
    rw [hrun1, hrun2]
    have hqtToNat : (BitVec.ofNat 64 qtF).toNat = qtF := by
      have := hbfsF.qtLeNn
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show qtF < 2 ^ 64 by omega)]
    refine ⟨hrun1Safe, ?_, hmemOutEq, hbfsF.graphPres, ?_, fun hge => by omega⟩
    · simp only [csrBfsProg, updateSlot, beq_self_eq_true, ↓reduceIte, h1_21F, h2_21F]
    · intro _
      simp only [csrBfsProg, updateSlot, beq_self_eq_true, ↓reduceIte, h1_21F, hqtToNat]
      refine ⟨hqtPos, hbfsF.qtLeNn, hbfsF.srcDist, ?_⟩
      intro u hu hdu e he1 he2
      rcases hbfsF.visitedInQueue u hu hdu with ⟨i, hi, hqi⟩
      have hiQh : i < qhF := by omega
      have htri := hbfsF.expandedTri i hiQh
      dsimp only at htri
      rw [hqi] at htri
      exact htri e he1 he2
  · -- `src.toNat ≥ nn`: BOTH `op = 1` and `op = 2` fail closed with `-22` and ZERO mutation!
    simp only [hsrc, ↓reduceIte, hband10, bne_self_eq_false, csrBfsProg,
      updateSlot, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true,
      and_self, true_and]
    exact ⟨fun _ _ => rfl, False.elim, fun _ => trivial⟩

/-- Unconditional memory safety of `op = 2` (`bfs_checked`) — holds WITHOUT `CsrValid` and
WITHOUT `DisjointGraphWork` because every load and store is guarded by defensive bounds checks! -/
private theorem op2_init_loop_safe
    (readable writable : List MemRange) (workBase : BitVec 64)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      base + k ≤ 1024 →
      e 1 = workBase → e 6 = 2#64 → e 80 = BitVec.ofNat 64 base →
      let step2 := fun (i : BitVec 64) (e0 : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op2InitLoopBody e0 w0
        (updateSlot e' 80 (i + 1#64), w')
      let safe2 := fun (_ : BitVec 64) (e0 : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op2InitLoopBody e0 w0
      SWForIterSafe step2 safe2 base k e w ∧
      let r := evalSWForIter step2 base k e w
      r.1 1 = workBase ∧ r.1 3 = e 3 ∧ r.1 4 = e 4 ∧ r.1 5 = e 5 ∧ r.1 6 = 2#64 ∧
      r.1 13 = e 13 ∧ r.1 15 = e 15 ∧ r.1 16 = e 16 ∧ r.1 17 = e 17 ∧ r.1 18 = e 18 ∧
      r.1 71 = e 71 ∧ r.1 72 = e 72 := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e w _ h1 h6 _
    exact ⟨trivial, h1, rfl, rfl, rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro e w hbk h1 h6 h80
    have hshl : evalScalarBinOp .shl (e 80) (e 6) = BitVec.ofNat 64 (4 * base) := by
      rw [h80, h6]; exact evalScalar_shl2_ofNat base (by omega)
    have hsafeW : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * base)) 4 writable = true :=
      inAnyRange_sub_u32 hworkW (by omega) (by omega)
    have hbodySafe : SWStmtSafe [] readable writable op2InitLoopBody e w := by
      simp only [SWStmtSafe, op2InitLoopBody, evalStoreWorldStmt, updateSlot,
        StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        hshl, h1, hsafeW, and_self]
    let x := evalStoreWorldStmt [] op2InitLoopBody e w
    have hpres : ∀ s, s ≠ 23 → s ≠ 80 →
        (updateSlot x.1 80 (BitVec.ofNat 64 base + 1#64)) s = e s := by
      intro s h23 h80'
      simp only [x, op2InitLoopBody, evalStoreWorldStmt, updateSlot,
        beq_false_of_ne h23, beq_false_of_ne h80', Bool.false_eq_true, ↓reduceIte]
    have hrec := ih (base + 1) (updateSlot x.1 80 (BitVec.ofNat 64 base + 1#64)) x.2 (by omega)
      (by rw [hpres 1 (by omega) (by omega), h1])
      (by rw [hpres 6 (by omega) (by omega), h6])
      (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
    rcases hrec with ⟨hsafeRec, hr1, hr3, hr4, hr5, hr6, hr13, hr15, hr16, hr17, hr18, hr71, hr72⟩
    rw [hpres 3 (by omega) (by omega)] at hr3
    rw [hpres 4 (by omega) (by omega)] at hr4
    rw [hpres 5 (by omega) (by omega)] at hr5
    rw [hpres 13 (by omega) (by omega)] at hr13
    rw [hpres 15 (by omega) (by omega)] at hr15
    rw [hpres 16 (by omega) (by omega)] at hr16
    rw [hpres 17 (by omega) (by omega)] at hr17
    rw [hpres 18 (by omega) (by omega)] at hr18
    rw [hpres 71 (by omega) (by omega)] at hr71
    rw [hpres 72 (by omega) (by omega)] at hr72
    exact ⟨⟨hbodySafe, hsafeRec⟩, hr1, hr3, hr4, hr5, hr6, hr13, hr15, hr16, hr17, hr18, hr71, hr72⟩

private theorem op2_inner_loop_safe
    (readable writable : List MemRange) (graphBase workBase : BitVec 64)
    (nn ne : Nat) (hnn : nn ≤ 1024) (hne : ne ≤ 4096)
    (hgraph : spanInRanges graphBase 20496#64 readable)
    (hworkR : spanInRanges workBase 8192#64 readable)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      e 1 = workBase → e 5 = 1#64 → e 6 = 2#64 →
      e 15 = graphBase + 8#64 → e 16 = graphBase + 12#64 → e 17 = graphBase + 4112#64 →
      e 18 = workBase + 4096#64 → e 71 = BitVec.ofNat 64 nn → e 72 = BitVec.ofNat 64 ne →
      let step2 := fun (i : BitVec 64) (e0 : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op2InnerLoopBody e0 w0
        (updateSlot e' 94 (i + 1#64), w')
      let safe2 := fun (_ : BitVec 64) (e0 : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op2InnerLoopBody e0 w0
      SWForIterSafe step2 safe2 base k e w ∧
      let r := evalSWForIter step2 base k e w
      r.1 1 = workBase ∧ r.1 5 = 1#64 ∧ r.1 6 = 2#64 ∧
      r.1 15 = graphBase + 8#64 ∧ r.1 16 = graphBase + 12#64 ∧ r.1 17 = graphBase + 4112#64 ∧
      r.1 18 = workBase + 4096#64 ∧ r.1 71 = BitVec.ofNat 64 nn ∧ r.1 72 = BitVec.ofNat 64 ne := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro e w h1 h5 h6 h15 h16 h17 h18 h71 h72
    exact ⟨trivial, h1, h5, h6, h15, h16, h17, h18, h71, h72⟩
  | succ k ih =>
    intro e w h1 h5 h6 h15 h16 h17 h18 h71 h72
    have hbodySafe : SWStmtSafe [] readable writable op2InnerLoopBody e w := by
      simp only [SWStmtSafe, op2InnerLoopBody, evalStoreWorldStmt, updateSlot,
        LoadWidth.byteWidth, StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, h1, h6, h17, h18, h71, h72, true_and]
      let eVal := evalScalarBinOp .add (e 88) (e 94)
      by_cases heOk : eVal.toNat < ne
      · have hcmp1 : (evalScalarBinOp .ult (evalScalarBinOp .add (e 88) (e 94)) (BitVec.ofNat 64 ne) != 0#64) = true := by
          rw [evalScalar_ult_bv_nat eVal ne (by omega)]; simp [heOk]
        simp only [hcmp1, ↓reduceIte]
        have hshlE : evalScalarBinOp .shl eVal 2#64 = BitVec.ofNat 64 (4 * eVal.toNat) :=
          evalScalar_shl2_bv eVal (by omega)
        have hcolAddr : graphBase + 4112#64 + BitVec.ofNat 64 (4 * eVal.toNat) =
            graphBase + BitVec.ofNat 64 (4112 + 4 * eVal.toNat) :=
          bv64_add_ofNat_assoc graphBase 4112 (4 * eVal.toNat)
        have hsafeCol : inAnyRangeSpanB (graphBase + BitVec.ofNat 64 (4112 + 4 * eVal.toNat)) 4 readable = true :=
          inAnyRange_sub_u32 hgraph (by omega) (by omega)
        change inAnyRangeSpanB (graphBase + 4112#64 + evalScalarBinOp .shl eVal 2#64) 4 readable = true ∧ _
        rw [hshlE, hcolAddr]
        refine ⟨hsafeCol, ?_⟩
        let vVal := readLoadWidth w.mem (graphBase + BitVec.ofNat 64 (4112 + 4 * eVal.toNat)) .u32
        by_cases hvOk : vVal.toNat < nn
        · have hcmp2 : (evalScalarBinOp .ult (readLoadWidth w.mem (graphBase + BitVec.ofNat 64 (4112 + 4 * eVal.toNat)) .u32) (BitVec.ofNat 64 nn) != 0#64) = true := by
            rw [evalScalar_ult_bv_nat vVal nn (by omega)]; simp [hvOk]
          simp only [hcmp2, ↓reduceIte]
          have hshlV : evalScalarBinOp .shl vVal 2#64 = BitVec.ofNat 64 (4 * vVal.toNat) :=
            evalScalar_shl2_bv vVal (by omega)
          have hsafeDistR : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * vVal.toNat)) 4 readable = true :=
            inAnyRange_sub_u32 hworkR (by omega) (by omega)
          have hsafeDistW : inAnyRangeSpanB (workBase + BitVec.ofNat 64 (4 * vVal.toNat)) 4 writable = true :=
            inAnyRange_sub_u32 hworkW (by omega) (by omega)
          change inAnyRangeSpanB (workBase + evalScalarBinOp .shl vVal 2#64) 4 readable = true ∧ _
          rw [hshlV]
          refine ⟨hsafeDistR, ?_⟩
          split
          · refine ⟨hsafeDistW, ?_⟩
            by_cases hqtOk : (e 21).toNat < nn
            · have hcmp3 : (evalScalarBinOp .ult (e 21) (BitVec.ofNat 64 nn) != 0#64) = true := by
                rw [evalScalar_ult_bv_nat (e 21) nn (by omega)]; simp [hqtOk]
              simp only [hcmp3, ↓reduceIte]
              have hshlQt : evalScalarBinOp .shl (e 21) 2#64 = BitVec.ofNat 64 (4 * (e 21).toNat) :=
                evalScalar_shl2_bv (e 21) (by omega)
              have hqAddr : workBase + 4096#64 + BitVec.ofNat 64 (4 * (e 21).toNat) =
                  workBase + BitVec.ofNat 64 (4096 + 4 * (e 21).toNat) :=
                bv64_add_ofNat_assoc workBase 4096 (4 * (e 21).toNat)
              rw [hshlQt, hqAddr]
              exact ⟨inAnyRange_sub_u32 hworkW (by omega) (by omega), trivial⟩
            · have hcmp3 : (evalScalarBinOp .ult (e 21) (BitVec.ofNat 64 nn) != 0#64) = false := by
                rw [evalScalar_ult_bv_nat (e 21) nn (by omega)]; simp [hqtOk]
              simp only [hcmp3, Bool.false_eq_true, ↓reduceIte]
          · trivial
        · have hcmp2 : (evalScalarBinOp .ult (readLoadWidth w.mem (graphBase + BitVec.ofNat 64 (4112 + 4 * eVal.toNat)) .u32) (BitVec.ofNat 64 nn) != 0#64) = false := by
            rw [evalScalar_ult_bv_nat vVal nn (by omega)]; simp [hvOk]
          simp only [hcmp2, Bool.false_eq_true, ↓reduceIte]
      · have hcmp1 : (evalScalarBinOp .ult (evalScalarBinOp .add (e 88) (e 94)) (BitVec.ofNat 64 ne) != 0#64) = false := by
          rw [evalScalar_ult_bv_nat eVal ne (by omega)]; simp [heOk]
        simp only [hcmp1, Bool.false_eq_true, ↓reduceIte]
    have hpres : ∀ s, swSlotNotWritten s op2InnerLoopBody = true → s ≠ 94 →
        (updateSlot (evalStoreWorldStmt [] op2InnerLoopBody e w).1 94 (BitVec.ofNat 64 base + 1#64)) s = e s := by
      intro s hnw hne94
      simp only [updateSlot, beq_false_of_ne hne94, Bool.false_eq_true, ↓reduceIte]
      exact evalStoreWorldStmt_preserves_unwritten [] op2InnerLoopBody s hnw e w
    let x := evalStoreWorldStmt [] op2InnerLoopBody e w
    have hrec := ih (base + 1) (updateSlot x.1 94 (BitVec.ofNat 64 base + 1#64)) x.2
      (by rw [hpres 1 rfl (by omega), h1]) (by rw [hpres 5 rfl (by omega), h5])
      (by rw [hpres 6 rfl (by omega), h6]) (by rw [hpres 15 rfl (by omega), h15])
      (by rw [hpres 16 rfl (by omega), h16]) (by rw [hpres 17 rfl (by omega), h17])
      (by rw [hpres 18 rfl (by omega), h18]) (by rw [hpres 71 rfl (by omega), h71])
      (by rw [hpres 72 rfl (by omega), h72])
    exact ⟨⟨hbodySafe, hrec.1⟩, hrec.2⟩

private theorem op2_outer_loop_safe
    (readable writable : List MemRange) (graphBase workBase : BitVec 64)
    (nn ne : Nat) (hnn : nn ≤ 1024) (hne : ne ≤ 4096)
    (hgraph : spanInRanges graphBase 20496#64 readable)
    (hworkR : spanInRanges workBase 8192#64 readable)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    ∀ (base k : Nat) (e : SlotEnv) (w : World),
      e 1 = workBase → e 5 = 1#64 → e 6 = 2#64 →
      e 15 = graphBase + 8#64 → e 16 = graphBase + 12#64 → e 17 = graphBase + 4112#64 →
      e 18 = workBase + 4096#64 → e 71 = BitVec.ofNat 64 nn → e 72 = BitVec.ofNat 64 ne →
      let step2 := fun (i : BitVec 64) (e0 : SlotEnv) (w0 : World) =>
        let (e', w') := evalStoreWorldStmt [] op2OuterLoopBody e0 w0
        (updateSlot e' 81 (i + 1#64), w')
      let safe2 := fun (_ : BitVec 64) (e0 : SlotEnv) (w0 : World) =>
        SWStmtSafe [] readable writable op2OuterLoopBody e0 w0
      SWForIterSafe step2 safe2 base k e w := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; trivial
  | succ k ih =>
    intro e w h1 h5 h6 h15 h16 h17 h18 h71 h72
    have hbodySafe : SWStmtSafe [] readable writable op2OuterLoopBody e w := by
      simp only [SWStmtSafe, op2OuterLoopBody, evalStoreWorldStmt, updateSlot,
        LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        h1, h5, h6, h15, h16, h18, h71, h72, and_self, true_and]
      by_cases hqhIn : (e 20).toNat < nn
      · split
        · have hshlQ : evalScalarBinOp .shl (e 20) 2#64 = BitVec.ofNat 64 (4 * (e 20).toNat) :=
            evalScalar_shl2_bv (e 20) (by omega)
          have hqAddr : workBase + 4096#64 + BitVec.ofNat 64 (4 * (e 20).toNat) =
              workBase + BitVec.ofNat 64 (4096 + 4 * (e 20).toNat) :=
            bv64_add_ofNat_assoc workBase 4096 (4 * (e 20).toNat)
          rw [hshlQ, hqAddr]
          refine ⟨inAnyRange_sub_u32 hworkR (by omega) (by omega), ?_⟩
          let uVal := readLoadWidth w.mem (workBase + BitVec.ofNat 64 (4096 + 4 * (e 20).toNat)) .u32
          by_cases huIn : uVal.toNat < nn
          · have hcmpU : (evalScalarBinOp .ult (readLoadWidth w.mem (workBase + BitVec.ofNat 64 (4096 + 4 * (e 20).toNat)) .u32) (BitVec.ofNat 64 nn) != 0#64) = true := by
              rw [evalScalar_ult_bv_nat uVal nn (by omega)]; simp [huIn]
            simp only [hcmpU, ↓reduceIte]
            have hshlU : evalScalarBinOp .shl uVal 2#64 = BitVec.ofNat 64 (4 * uVal.toNat) :=
              evalScalar_shl2_bv uVal (by omega)
            have hr1Addr : graphBase + 8#64 + BitVec.ofNat 64 (4 * uVal.toNat) =
                graphBase + BitVec.ofNat 64 (8 + 4 * uVal.toNat) :=
              bv64_add_ofNat_assoc graphBase 8 (4 * uVal.toNat)
            have hr2Addr : graphBase + 12#64 + BitVec.ofNat 64 (4 * uVal.toNat) =
                graphBase + BitVec.ofNat 64 (8 + 4 * (uVal.toNat + 1)) := by
              have h := bv64_add_ofNat_assoc graphBase 12 (4 * uVal.toNat)
              rw [show 12 + 4 * uVal.toNat = 8 + 4 * (uVal.toNat + 1) by omega] at h; exact h
            change ((inAnyRangeSpanB (workBase + evalScalarBinOp .shl uVal 2#64) 4 readable = true ∧ _) ∧ _)
            rw [hshlU, hr1Addr, hr2Addr]
            refine ⟨⟨inAnyRange_sub_u32 hworkR (by omega) (by omega),
                     inAnyRange_sub_u32 hgraph (by omega) (by omega)⟩,
                    ⟨inAnyRange_sub_u32 hgraph (by omega) (by omega), trivial⟩, ?_⟩
            let rsVal := readLoadWidth w.mem (graphBase + BitVec.ofNat 64 (8 + 4 * uVal.toNat)) .u32
            let reVal := readLoadWidth w.mem (graphBase + BitVec.ofNat 64 (8 + 4 * (uVal.toNat + 1))) .u32
            by_cases hrOk : rsVal.toNat ≤ reVal.toNat ∧ reVal.toNat ≤ ne
            · have hcmpM : evalScalarBinOp .ule rsVal reVal = 1#64 := by
                rw [evalScalar_ule_bv_bv rsVal reVal]; simp [hrOk.1]
              have hcmpB : evalScalarBinOp .ule reVal (BitVec.ofNat 64 ne) = 1#64 := by
                rw [evalScalar_ule_bv_nat reVal ne (by omega)]; simp [hrOk.2]
              have hband : (evalScalarBinOp .band (evalScalarBinOp .ule rsVal reVal) (evalScalarBinOp .ule reVal (BitVec.ofNat 64 ne)) != 0#64) = true := by
                rw [hcmpM, hcmpB]; rfl
              change if (evalScalarBinOp .band (evalScalarBinOp .ule rsVal reVal) (evalScalarBinOp .ule reVal (BitVec.ofNat 64 ne)) != 0#64) = true then _ else _
              simp only [hband, ↓reduceIte]
              have hdegLt : (evalScalarBinOp .sub reVal rsVal).toNat < 2 ^ 62 := by
                simp only [evalScalarBinOp, BitVec.toNat_sub]
                have := rsVal.isLt; have := reVal.isLt; omega
              refine ⟨hdegLt, ?_⟩
              exact (op2_inner_loop_safe readable writable graphBase workBase nn ne hnn hne
                hgraph hworkR hworkW 0 (evalScalarBinOp .sub reVal rsVal).toNat _ w
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h1])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h5])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h6])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h15])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h16])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h17])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h18])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h71])
                (by simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h72])).1
            · have hband0 : (evalScalarBinOp .band (evalScalarBinOp .ule rsVal reVal) (evalScalarBinOp .ule reVal (BitVec.ofNat 64 ne)) != 0#64) = false := by
                rw [evalScalar_ule_bv_bv rsVal reVal, evalScalar_ule_bv_nat reVal ne (by omega)]
                by_cases ha : rsVal.toNat ≤ reVal.toNat
                · have hb : ¬ reVal.toNat ≤ ne := fun h => hrOk ⟨ha, h⟩
                  simp [ha, hb, evalScalarBinOp]
                · simp [ha, evalScalarBinOp]
              change if (evalScalarBinOp .band (evalScalarBinOp .ule rsVal reVal) (evalScalarBinOp .ule reVal (BitVec.ofNat 64 ne)) != 0#64) = true then _ else _
              simp only [hband0, Bool.false_eq_true, ↓reduceIte]
          · have hcmpU : (evalScalarBinOp .ult (readLoadWidth w.mem (workBase + BitVec.ofNat 64 (4096 + 4 * (e 20).toNat)) .u32) (BitVec.ofNat 64 nn) != 0#64) = false := by
              rw [evalScalar_ult_bv_nat uVal nn (by omega)]; simp [huIn]
            simp only [hcmpU, Bool.false_eq_true, ↓reduceIte]
        · trivial
      · have hcmpQ : evalScalarBinOp .ult (e 20) (BitVec.ofNat 64 nn) = 0#64 := by
          rw [evalScalar_ult_bv_nat (e 20) nn (by omega)]; simp [hqhIn]
        have hband0 : (evalScalarBinOp .band (evalScalarBinOp .ult (e 20) (e 21)) (evalScalarBinOp .ult (e 20) (BitVec.ofNat 64 nn)) != 0#64) = false := by
          rw [hcmpQ]; simp [evalScalarBinOp]
        simp only [hband0, Bool.false_eq_true, ↓reduceIte]
    have hpres : ∀ s, swSlotNotWritten s op2OuterLoopBody = true → s ≠ 81 →
        (updateSlot (evalStoreWorldStmt [] op2OuterLoopBody e w).1 81 (BitVec.ofNat 64 base + 1#64)) s = e s := by
      intro s hnw hne81
      simp only [updateSlot, beq_false_of_ne hne81, Bool.false_eq_true, ↓reduceIte]
      exact evalStoreWorldStmt_preserves_unwritten [] op2OuterLoopBody s hnw e w
    let x := evalStoreWorldStmt [] op2OuterLoopBody e w
    exact ⟨hbodySafe, ih (base + 1) (updateSlot x.1 81 (BitVec.ofNat 64 base + 1#64)) x.2
      (by rw [hpres 1 rfl (by omega), h1]) (by rw [hpres 5 rfl (by omega), h5])
      (by rw [hpres 6 rfl (by omega), h6]) (by rw [hpres 15 rfl (by omega), h15])
      (by rw [hpres 16 rfl (by omega), h16]) (by rw [hpres 17 rfl (by omega), h17])
      (by rw [hpres 18 rfl (by omega), h18]) (by rw [hpres 71 rfl (by omega), h71])
      (by rw [hpres 72 rfl (by omega), h72])⟩

private theorem op2_always_safe
    (readable writable : List MemRange)
    (graphBase workBase src : BitVec 64) (mem : Mem)
    (hgraph : spanInRanges graphBase 20496#64 readable)
    (hworkR : spanInRanges workBase 8192#64 readable)
    (hworkW : spanInRanges workBase 8192#64 writable) :
    SWStmtSafe [] readable writable csrBfsProg.body
      (initSlotEnv graphBase workBase 2#64 src) { mem := mem } := by
  rw [safe_prologue_iff]
  have h2ne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  simp only [dispatchStmt, SWStmtSafe, evalStoreWorldStmt, prologueEnv, updateSlot,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    beq_false_of_ne h2ne0, bne_self_eq_false, bne_iff_ne, ne_eq]
  have h2ne1_eval : evalScalarBinOp .eq 2#64 1#64 = 0#64 := rfl
  have h2eq2_eval : evalScalarBinOp .eq 2#64 2#64 = 1#64 := rfl
  have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  simp only [h2ne1_eval, h2eq2_eval, h1ne0, not_false_eq_true, ↓reduceIte]
  let nn := u32At mem graphBase 0
  let ne := u32At mem graphBase 4
  have hnnLt : nn < 2 ^ 32 := u32At_lt_2p32 mem graphBase 0
  have hneLt : ne < 2 ^ 32 := u32At_lt_2p32 mem graphBase 4
  simp only [op2Body, SWStmtSafe, evalStoreWorldStmt, updateSlot, prologueEnv,
    LoadWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    readLoadWidth_u32_eq, and_self, true_and, and_true]
  refine ⟨⟨inAnyRange_sub_u32 (off := 0) hgraph (by omega) (by omega),
           inAnyRange_sub_u32 (off := 4) hgraph (by omega) (by omega)⟩, ?_⟩
  by_cases hok : 1 ≤ nn ∧ nn ≤ 1024 ∧ ne ≤ 4096 ∧ src.toNat < nn
  · rcases hok with ⟨hnn1, hnn1024, hne4096, hsrc⟩
    split
    · have hnnToNat : (BitVec.ofNat 64 nn).toNat = nn := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show nn < 2 ^ 64 by omega)]
      simp only [op2RunBody, SWStmtSafe, evalStoreWorldStmt, updateSlot,
        StoreWidth.byteWidth, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        and_self, true_and, and_true]
      let eInit :=
        updateSlot
          (updateSlot
            (updateSlot
              (updateSlot
                (updateSlot
                  (updateSlot
                    (updateSlot
                      (updateSlot
                        (updateSlot
                          (updateSlot
                            (updateSlot
                              (updateSlot
                                (updateSlot (prologueEnv graphBase workBase 2#64 src) 52 0#64)
                                70 1#64)
                              19 0xffffffffffffffea#64)
                            71 (BitVec.ofNat 64 nn))
                          72 (BitVec.ofNat 64 ne))
                        73 (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn)))
                      74 (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64))
                    75 (evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64))
                  76 (evalScalarBinOp .ult src (BitVec.ofNat 64 nn)))
                77 (evalScalarBinOp .band (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn)) (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64)))
              78 (evalScalarBinOp .band (evalScalarBinOp .band (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn)) (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64)) (evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64)))
            79 (evalScalarBinOp .band (evalScalarBinOp .band (evalScalarBinOp .band (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn)) (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64)) (evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64)) (evalScalarBinOp .ult src (BitVec.ofNat 64 nn))))
          80 0#64
      have hinit := op2_init_loop_safe readable writable workBase hworkW 0 nn eInit { mem := mem }
        (by omega) rfl rfl rfl
      rcases hinit with ⟨hsafeInit, hr1, hr3, hr4, hr5, hr6, _, hr15, hr16, hr17, hr18, hr71, hr72⟩
      have hshlSrc : evalScalarBinOp .shl src 2#64 = BitVec.ofNat 64 (4 * src.toNat) :=
        evalScalar_shl2_bv src (by omega)
      have hq0Addr : workBase + 4096#64 + 0#64 = workBase + BitVec.ofNat 64 4096 := by simp
      have hr3' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 3 = src := hr3
      have hr4' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 4 = 0#64 := hr4
      have hr5' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 5 = 1#64 := hr5
      have hr15' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 15 = graphBase + 8#64 := hr15
      have hr16' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 16 = graphBase + 12#64 := hr16
      have hr17' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 17 = graphBase + 4112#64 := hr17
      have hr18' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 18 = workBase + 4096#64 := hr18
      have hr71' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 71 = BitVec.ofNat 64 nn := hr71
      have hr72' : (evalSWForIter _ 0 nn eInit { mem := mem }).1 72 = BitVec.ofNat 64 ne := hr72
      change (((BitVec.ofNat 64 nn).toNat < 2 ^ 62 ∧
               SWForIterSafe _ _ 0 (BitVec.ofNat 64 nn).toNat eInit { mem := mem }) ∧ _) ∧ _
      rw [hnnToNat]
      refine ⟨⟨⟨by omega, hsafeInit⟩, ?_⟩, ?_⟩
      · rw [hr1, hr3', hr4', hr6, hr18', hshlSrc, hq0Addr]
        exact ⟨inAnyRange_sub_u32 hworkW (by omega) (by omega),
               inAnyRange_sub_u32 (off := 4096) hworkW (by omega) (by omega)⟩
      · rw [hr71', hnnToNat]
        refine ⟨by omega, ?_⟩
        exact op2_outer_loop_safe readable writable graphBase workBase nn ne hnn1024 hne4096
          hgraph hworkR hworkW 0 nn _ _
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr1)
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr5')
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr6)
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr15')
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr16')
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr17')
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr18')
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr71')
          (by simpa only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using hr72')
    · trivial
  · have hcond0 :
        evalScalarBinOp .band
          (evalScalarBinOp .band
            (evalScalarBinOp .band
              (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 nn))
              (evalScalarBinOp .ule (BitVec.ofNat 64 nn) 1024#64))
            (evalScalarBinOp .ule (BitVec.ofNat 64 ne) 4096#64))
          (evalScalarBinOp .ult src (BitVec.ofNat 64 nn)) = 0#64 := by
      have h1' := evalScalar_ule_ofNat 1 nn (by omega) (by omega)
      have h2' := evalScalar_ule_ofNat nn 1024 (by omega) (by omega)
      have h3' := evalScalar_ule_ofNat ne 4096 (by omega) (by omega)
      have h4' := evalScalar_ult_bv_nat src nn (by omega)
      change evalScalarBinOp .band
        (evalScalarBinOp .band
          (evalScalarBinOp .band
            (evalScalarBinOp .ule (BitVec.ofNat 64 1) (BitVec.ofNat 64 nn))
            (evalScalarBinOp .ule (BitVec.ofNat 64 nn) (BitVec.ofNat 64 1024)))
          (evalScalarBinOp .ule (BitVec.ofNat 64 ne) (BitVec.ofNat 64 4096)))
        (evalScalarBinOp .ult src (BitVec.ofNat 64 nn)) = 0#64
      rw [h1', h2', h3', h4']
      by_cases c1 : 1 ≤ nn
      · by_cases c2 : nn ≤ 1024
        · by_cases c3 : ne ≤ 4096
          · have c4 : ¬ src.toNat < nn := fun h => hok ⟨c1, c2, c3, h⟩
            simp [c1, c2, c3, c4, evalScalarBinOp]
          · simp [c1, c2, c3, evalScalarBinOp]
        · simp [c1, c2, evalScalarBinOp]
      · simp [c1, evalScalarBinOp]
    have hcond0' :
        (evalScalarBinOp .band
          (evalScalarBinOp .band
            (evalScalarBinOp .band
              (evalScalarBinOp .ule 1#64 (BitVec.ofNat 64 (u32At mem graphBase 0)))
              (evalScalarBinOp .ule (BitVec.ofNat 64 (u32At mem graphBase 0)) 1024#64))
            (evalScalarBinOp .ule (BitVec.ofNat 64 (u32At mem graphBase 4)) 4096#64))
          (evalScalarBinOp .ult src (BitVec.ofNat 64 (u32At mem graphBase 0))) = 0#64) := hcond0
    simp only [hcond0', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-! ============================================================================
    SECTION 5: Fail-Closed Invalid Op (`-44`), Full Machine-Byte RegAlloc PCC
               Soundness (`csr_bfs_regalloc_pcc_sound`) & Composed Validate ->
               CheckFree Hardware Pipeline (`csr_validate_then_checkfree_bfs_e2e`)
    ============================================================================ -/

/-- Extract the three buffer-span witnesses (`%graph` 20,496 B readable, `%work` 8,192 B
readable & writable) from `SWEntryPreSat csrBfsEntryPre init writable`. -/
private theorem csrBfs_entryPre_spans
    {init : MemAbiInitState} {writable : List MemRange}
    (hpre : SWEntryPreSat csrBfsEntryPre init writable) :
    spanInRanges init.rdi 20496#64 init.readable ∧
    spanInRanges init.rsi 8192#64 init.readable ∧
    spanInRanges init.rsi 8192#64 writable := by
  rcases hpre with ⟨hrc, hwc, _, _, _⟩
  have hg := (hrc (0, 20496) (by simp [csrBfsEntryPre])).2
  have hw := hwc (1, 8192) (by simp [csrBfsEntryPre])
  exact ⟨hg, hw.2.1, hw.2.2⟩

/-- **Fail-closed invalid `op` theorem**: for ANY `op ∉ {0#64, 1#64, 2#64}`, execution
is unconditionally memory-safe (performs zero memory accesses), returns `-44`
(`0xffffffffffffffd4#64`), and leaves memory byte-for-byte unchanged (`finalMem = mem`). -/
theorem csr_bfs_invalid_op_fail_closed
    (readable writable : List MemRange)
    (graphBase workBase op src : BitVec 64) (mem : Mem)
    (h0 : op ≠ 0#64) (h1 : op ≠ 1#64) (h2 : op ≠ 2#64) :
    SWStmtSafe [] readable writable csrBfsProg.body
      (initSlotEnv graphBase workBase op src) { mem := mem } ∧
    (evalStoreWorldProg csrBfsProg [] graphBase workBase op src mem).1 = 0xffffffffffffffd4#64 ∧
    (evalStoreWorldProg csrBfsProg [] graphBase workBase op src mem).2 = mem := by
  have heq0 : (op == 0#64) = false := beq_false_of_ne h0
  have heq1 : evalScalarBinOp .eq op 1#64 = 0#64 := by
    simp only [evalScalarBinOp, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
  have heq2 : evalScalarBinOp .eq op 2#64 = 0#64 := by
    simp only [evalScalarBinOp, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
  dsimp only [evalStoreWorldProg]
  rw [eval_prologue_step, safe_prologue_iff]
  simp only [dispatchStmt, SWStmtSafe, evalStoreWorldStmt, prologueEnv, updateSlot,
    csrBfsProg, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    heq0, heq1, heq2, bne_self_eq_false, and_self]

/-- Combined `SWStmtSafe` dispatcher across ALL operations (`op = 0`, `op = 1` under `CsrValid`,
`op = 2` unconditionally, and invalid `op ∉ {0, 1, 2}`). -/
private theorem csr_bfs_entry_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat csrBfsEntryPre init writable)
    (hcheckfree : init.rdx = 1#64 →
      ∃ nn ne, CsrValid init.mem0 init.rdi nn ne ∧ DisjointGraphWork init.rdi init.rsi) :
    SWStmtSafe [] init.readable writable csrBfsProg.body
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } := by
  obtain ⟨hgraph, hworkR, hworkW⟩ := csrBfs_entryPre_spans hpre
  by_cases h0 : init.rdx = 0#64
  · rw [h0]
    exact (op0_complete_spec init.readable writable init.rdi init.rsi init.rcx init.mem0).1 hgraph
  · by_cases h1 : init.rdx = 1#64
    · rcases hcheckfree h1 with ⟨nn, ne, hcsr, hdisj⟩
      rw [h1]
      exact (bfs_checkfree_safe_and_equiv_checked init.readable writable
        init.rdi init.rsi init.rcx init.mem0 nn ne hcsr hdisj hgraph hworkR hworkW).1
    · by_cases h2 : init.rdx = 2#64
      · rw [h2]
        exact op2_always_safe init.readable writable init.rdi init.rsi init.rcx init.mem0
          hgraph hworkR hworkW
      · exact (csr_bfs_invalid_op_fail_closed init.readable writable
          init.rdi init.rsi init.rdx init.rcx init.mem0 h0 h1 h2).1

/-- **Theorem 3 (`csr_bfs_regalloc_pcc_sound`) — Full Machine-Byte Hardware Soundness**:
Executing the exact compiled x86-64 machine bytes (`csrBfsChunks.flatten`, 2,790 B,
336 B static stack, 0 callees) from ANY aligned System V state `(init, writable, stackLimit ≥ 336)`
over **arbitrary `(stackMem0 : Mem)`** and **universal `(havoc : RAHavoc)`** (provided that
`op = 1` checkfree calls satisfy `CsrValid ∧ DisjointGraphWork`):
- halts within `raCallerStepBound`,
- returns to `init.retAddr` with `rsp = init.rsp0 + 8` and `peakStack ≤ 336`,
- computes the exact `evalStoreWorldProg` return value (`rax`) and final heap memory,
- preserves frame memory outside `writable`, and
- preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) identically! -/
theorem csr_bfs_regalloc_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 336 ≤ stackLimit)
    (hdisjStack : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat csrBfsEntryPre init writable)
    (hcheckfree : init.rdx = 1#64 →
      ∃ nn ne, CsrValid init.mem0 init.rdi nn ne ∧ DisjointGraphWork init.rdi init.rsi) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked csrBfsChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound csrBfsProg csrBfsPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost csrBfsProg csrBfsPlan [] init writable stackLimit post :=
  validateRALinked_sound csrBfsProg csrBfsPlan [] csrBfsChunks csrBfs_validate_ralinked
    init writable stackLimit stackMem0 havoc
    ⟨halign, by dsimp only [List.map]; rw [csrBfs_static_stack_bound]; exact hstack, hdisjStack,
     csr_bfs_entry_safe init writable hpre hcheckfree, fun _ h => nomatch h⟩

/-- **Theorem 4 (`csr_validate_then_checkfree_bfs_e2e`) — Composed Validate-Once -> CheckFree BFS
Hardware Pipeline**:
If running the exact x86-64 binary `csrBfsChunks.flatten` with `op = 0` (`validate_csr`) on
`initVal` succeeds (`postVal.regs .rax = 0#64`), then:
1. `CsrValid` holds on the CSR graph buffer and `op = 0` caused zero heap mutation;
2. Running the SAME x86-64 binary with `op = 1` (`bfs_checkfree`, ZERO inner-loop bounds checks!)
   from ANY `initCf` sharing `(graphBase, workBase, mem0)` (with `DisjointGraphWork`) over
   arbitrary `stackMem0` and universal `havoc`:
   - halts cleanly with `peakStack ≤ 336` and preserves all 6 callee-saved GPRs,
   - produces the EXACT SAME `rax` and heap memory as `op = 2` (`bfs_checked`) machine execution,
   - preserves `%graph` byte-for-byte,
   - if `src.toNat < nn`: returns `1 ≤ rax.toNat ≤ nn`, sets `dist[src] = 0`, and satisfies
     the shortest-path triangle inequality on EVERY reached vertex!
   - if `nn ≤ src.toNat`: returns `-22` (`0xffffffffffffffea#64`) with zero mutation! -/
theorem csr_validate_then_checkfree_bfs_e2e
    (initVal initCf initChk : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMemVal stackMemCf stackMemChk : Mem)
    (havocVal havocCf havocChk : RAHavoc)
    -- Validation call (`op = 0`) preconditions & observed `rax = 0`
    (hValOp : initVal.rdx = 0#64)
    (hValAlign : initVal.rsp0.toNat % 16 = 8)
    (hStack : 336 ≤ stackLimit)
    (hValDisj : StackMemDisjoint initVal.rsp0 stackLimit initVal.readable writable)
    (hValPre : SWEntryPreSat csrBfsEntryPre initVal writable)
    -- Checkfree (`op = 1`) and Checked (`op = 2`) call setup on the same validated graph
    (hCfOp : initCf.rdx = 1#64)
    (hChkOp : initChk.rdx = 2#64)
    (hCfGraph : initCf.rdi = initVal.rdi)
    (hChkGraph : initChk.rdi = initVal.rdi)
    (hChkWork : initChk.rsi = initCf.rsi)
    (hCfSrc : initChk.rcx = initCf.rcx)
    (hCfMem : initCf.mem0 = initVal.mem0)
    (hChkMem : initChk.mem0 = initVal.mem0)
    (hDisjGW : DisjointGraphWork initVal.rdi initCf.rsi)
    (hCfAlign : initCf.rsp0.toNat % 16 = 8)
    (hChkAlign : initChk.rsp0.toNat % 16 = 8)
    (hCfDisj : StackMemDisjoint initCf.rsp0 stackLimit initCf.readable writable)
    (hChkDisj : StackMemDisjoint initChk.rsp0 stackLimit initChk.readable writable)
    (hCfPre : SWEntryPreSat csrBfsEntryPre initCf writable)
    (hChkPre : SWEntryPreSat csrBfsEntryPre initChk writable)
    -- Observed `validate_csr` (`op = 0`) passed (`rax = 0#64`)
    (hValPass : (evalStoreWorldProg csrBfsProg [] initVal.rdi initVal.rsi 0#64 initVal.rcx initVal.mem0).1 = 0#64) :
    let nn := u32At initVal.mem0 initVal.rdi 0
    let ne := u32At initVal.mem0 initVal.rdi 4
    CsrValid initVal.mem0 initVal.rdi nn ne ∧
    (∃ stepsVal postVal,
      ExecRALinked csrBfsChunks.flatten [] initVal.readable writable havocVal stepsVal
        (mkInitialRAState initVal stackLimit stackMemVal) postVal ∧
      postVal.regs .rax = 0#64 ∧
      (∀ a, unifiedToHeapMem initVal.rsp0 stackLimit initVal.mem0 postVal.mem a = initVal.mem0 a)) ∧
    (∃ stepsCf postCf stepsChk postChk,
      ExecRALinked csrBfsChunks.flatten [] initCf.readable writable havocCf stepsCf
        (mkInitialRAState initCf stackLimit stackMemCf) postCf ∧
      ExecRALinked csrBfsChunks.flatten [] initChk.readable writable havocChk stepsChk
        (mkInitialRAState initChk stackLimit stackMemChk) postChk ∧
      LinkedPost csrBfsProg csrBfsPlan [] initCf writable stackLimit postCf ∧
      LinkedPost csrBfsProg csrBfsPlan [] initChk writable stackLimit postChk ∧
      postCf.regs .rax = postChk.regs .rax ∧
      (∀ a, unifiedToHeapMem initCf.rsp0 stackLimit initCf.mem0 postCf.mem a =
            unifiedToHeapMem initChk.rsp0 stackLimit initChk.mem0 postChk.mem a) ∧
      GraphPreserved initVal.mem0 (unifiedToHeapMem initCf.rsp0 stackLimit initCf.mem0 postCf.mem) initVal.rdi ∧
      (initCf.rcx.toNat < nn →
        let heapCf := unifiedToHeapMem initCf.rsp0 stackLimit initCf.mem0 postCf.mem
        1 ≤ (postCf.regs .rax).toNat ∧ (postCf.regs .rax).toNat ≤ nn ∧
        distAt heapCf initCf.rsi initCf.rcx.toNat = 0 ∧
        (∀ u, u < nn → distAt heapCf initCf.rsi u ≠ UNVISITED_U32 →
          ∀ e, rowOffAt initVal.mem0 initVal.rdi u ≤ e → e < rowOffAt initVal.mem0 initVal.rdi (u + 1) →
            let v := colIdxAt initVal.mem0 initVal.rdi e
            distAt heapCf initCf.rsi v ≠ UNVISITED_U32 ∧
            distAt heapCf initCf.rsi v ≤ distAt heapCf initCf.rsi u + 1)) ∧
      (nn ≤ initCf.rcx.toNat →
        postCf.regs .rax = 0xffffffffffffffea#64 ∧
        ∀ a, unifiedToHeapMem initCf.rsp0 stackLimit initCf.mem0 postCf.mem a = initVal.mem0 a)) := by
  -- Step 1: Extract CsrValid from op = 0 validation passing
  obtain ⟨hCfGraphSp, hCfWorkR, hCfWorkW⟩ := csrBfs_entryPre_spans hCfPre
  have hOp0 := validate_csr_establishes_CsrValid initVal.rdi initVal.rsi initVal.rcx initVal.mem0
  have hCsr : CsrValid initVal.mem0 initVal.rdi
      (u32At initVal.mem0 initVal.rdi 0) (u32At initVal.mem0 initVal.rdi 4) :=
    hOp0.2.1.mp hValPass
  -- Step 2: Execute op = 0 hardware binary
  have hRunVal := csr_bfs_regalloc_pcc_sound initVal writable stackLimit stackMemVal havocVal
    hValAlign hStack hValDisj hValPre (fun h => by rw [hValOp] at h; cases h)
  rcases hRunVal with ⟨stepsVal, postVal, hExecVal, _, hPostVal⟩
  -- Step 3: Execute op = 1 (checkfree) hardware binary using proved CsrValid!
  have hRunCf := csr_bfs_regalloc_pcc_sound initCf writable stackLimit stackMemCf havocCf
    hCfAlign hStack hCfDisj hCfPre
    (fun _ => ⟨u32At initVal.mem0 initVal.rdi 0, u32At initVal.mem0 initVal.rdi 4,
               by rw [hCfMem, hCfGraph]; exact hCsr, by rw [hCfGraph]; exact hDisjGW⟩)
  rcases hRunCf with ⟨stepsCf, postCf, hExecCf, _, hPostCf⟩
  -- Step 4: Execute op = 2 (checked) hardware binary unconditionally!
  have hRunChk := csr_bfs_regalloc_pcc_sound initChk writable stackLimit stackMemChk havocChk
    hChkAlign hStack hChkDisj hChkPre (fun h => by rw [hChkOp] at h; cases h)
  rcases hRunChk with ⟨stepsChk, postChk, hExecChk, _, hPostChk⟩
  -- Step 5: Connect op = 1 and op = 2 specs via Theorem 2 (`bfs_checkfree_safe_and_equiv_checked`)
  have hBfs := bfs_checkfree_safe_and_equiv_checked initCf.readable writable
    initVal.rdi initCf.rsi initCf.rcx initVal.mem0
    (u32At initVal.mem0 initVal.rdi 0) (u32At initVal.mem0 initVal.rdi 4)
    hCsr hDisjGW (by rw [← hCfGraph]; exact hCfGraphSp) hCfWorkR hCfWorkW
  rcases hBfs with ⟨_, hRetEq, hMemEq, hGraphPres, hReach, hBadSrc⟩
  -- Extract fields from LinkedPost
  have hValRax : postVal.regs .rax = 0#64 := by
    have h := hPostVal.2.2.2.1
    dsimp only [List.map] at h
    rw [hValOp] at h; rw [h, hValPass]
  have hValHeap : ∀ a, unifiedToHeapMem initVal.rsp0 stackLimit initVal.mem0 postVal.mem a = initVal.mem0 a := by
    intro a
    have h := hPostVal.2.2.2.2.2.1 a
    dsimp only [List.map] at h
    rw [hValOp] at h; rw [h, hOp0.1]
  have hCfRax : postCf.regs .rax =
      (evalStoreWorldProg csrBfsProg [] initVal.rdi initCf.rsi 1#64 initCf.rcx initVal.mem0).1 := by
    have h := hPostCf.2.2.2.1
    dsimp only [List.map] at h
    rw [hCfGraph, hCfOp, hCfMem] at h; exact h
  have hChkRax : postChk.regs .rax =
      (evalStoreWorldProg csrBfsProg [] initVal.rdi initCf.rsi 2#64 initCf.rcx initVal.mem0).1 := by
    have h := hPostChk.2.2.2.1
    dsimp only [List.map] at h
    rw [hChkGraph, hChkWork, hChkOp, hCfSrc, hChkMem] at h; exact h
  have hCfHeapFn : unifiedToHeapMem initCf.rsp0 stackLimit initCf.mem0 postCf.mem =
      (evalStoreWorldProg csrBfsProg [] initVal.rdi initCf.rsi 1#64 initCf.rcx initVal.mem0).2 := by
    funext a
    have h := hPostCf.2.2.2.2.2.1 a
    dsimp only [List.map] at h
    rw [h, hCfGraph, hCfOp, hCfMem]
  have hChkHeapFn : unifiedToHeapMem initChk.rsp0 stackLimit initChk.mem0 postChk.mem =
      (evalStoreWorldProg csrBfsProg [] initVal.rdi initCf.rsi 2#64 initCf.rcx initVal.mem0).2 := by
    funext a
    have h := hPostChk.2.2.2.2.2.1 a
    dsimp only [List.map] at h
    rw [h, hChkGraph, hChkWork, hChkOp, hCfSrc, hChkMem]
  refine ⟨hCsr, ⟨stepsVal, postVal, hExecVal, hValRax, hValHeap⟩,
    stepsCf, postCf, stepsChk, postChk, hExecCf, hExecChk, hPostCf, hPostChk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCfRax, hChkRax, hRetEq]
  · intro a; rw [congrFun hCfHeapFn a, congrFun hChkHeapFn a, hMemEq]
  · rw [hCfHeapFn]; exact hGraphPres
  · intro hsrc
    rw [hCfRax, hCfHeapFn]
    exact hReach hsrc
  · intro hge
    have hb := hBadSrc hge
    refine ⟨by rw [hCfRax, hb.1], fun a => by rw [congrFun hCfHeapFn a, hb.2]⟩

/-! ============================================================================
    SECTION 6: Constructive Non-Vacuity (`NobleNonVacuous`), Hostile CSR
               Negative Controls & 1-Bit Machine-Byte Tamper Fail-Closed Controls
    ============================================================================ -/

/-- Local pure-kernel non-vacuity predicate (zero `Lean.Meta` import). -/
def NobleNonVacuous {α : Sort u} (P : α → Prop) : Prop :=
  ∃ x : α, P x

/-- Helper to write a 32-bit unsigned integer at `base + off` in `Mem`. -/
private def putU32 (m : Mem) (base : BitVec 64) (off : Nat) (val : Nat) : Mem :=
  writeU32 m (base + BitVec.ofNat 64 off) (BitVec.ofNat 32 val)

private theorem u32At_putU32_same (m : Mem) (base : BitVec 64) (off val : Nat)
    (hval : val < 2 ^ 32) :
    u32At (putU32 m base off val) base off = val := by
  unfold putU32 u32At
  rw [readU32_writeU32_same]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval]

private theorem u32At_putU32_other (m : Mem) (base : BitVec 64) (off1 off2 val : Nat)
    (h1 : off1 + 4 ≤ 20496) (h2 : off2 + 4 ≤ 20496) (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    u32At (putU32 m base off1 val) base off2 = u32At m base off2 := by
  unfold putU32 u32At
  rw [writeU32_readU32_disjoint]
  intro j k hj hk
  rw [bv64_add_ofNat_assoc base off2 j, bv64_add_ofNat_assoc base off1 k]
  exact bv64_add_ne_of_off_ne base (by omega) (by omega) (by omega)

/-- Concrete non-overlapping addresses for constructive witnesses. -/
private def witnessGraphAddr : BitVec 64 := 0x100000#64
private def witnessWorkAddr  : BitVec 64 := 0x200000#64
private def witnessRsp0      : BitVec 64 := 0x400008#64
private def witnessRetAddr   : BitVec 64 := 0x500000#64

private def witnessReadable : List MemRange :=
  [⟨witnessGraphAddr, 20496#64⟩, ⟨witnessWorkAddr, 8192#64⟩]

private def witnessWritable : List MemRange :=
  [⟨witnessWorkAddr, 8192#64⟩]

private def zeroMem : Mem := fun _ => (0 : UInt8)

/-- Concrete valid 3-node, 3-edge CSR graph (`0 -> 1`, `0 -> 2`, `1 -> 2`):
`num_nodes = 3`, `num_edges = 3`, `row_offsets = [0, 2, 3, 3]`, `col_idx = [1, 2, 2]`. -/
private def valid3NodeGraphMem : Mem :=
  let m := zeroMem
  let m := putU32 m witnessGraphAddr 0 3      -- num_nodes = 3
  let m := putU32 m witnessGraphAddr 4 3      -- num_edges = 3
  let m := putU32 m witnessGraphAddr 8 0      -- row_offsets[0] = 0
  let m := putU32 m witnessGraphAddr 12 2     -- row_offsets[1] = 2
  let m := putU32 m witnessGraphAddr 16 3     -- row_offsets[2] = 3
  let m := putU32 m witnessGraphAddr 20 3     -- row_offsets[3] = 3
  let m := putU32 m witnessGraphAddr 4112 1   -- col_idx[0] = 1
  let m := putU32 m witnessGraphAddr 4116 2   -- col_idx[1] = 2
  let m := putU32 m witnessGraphAddr 4120 2   -- col_idx[2] = 2
  m

private theorem valid3Node_csrValid : CsrValid valid3NodeGraphMem witnessGraphAddr 3 3 := by
  have hnn : u32At valid3NodeGraphMem witnessGraphAddr 0 = 3 := by
    unfold valid3NodeGraphMem
    repeat rw [u32At_putU32_other _ _ _ _ _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hne : u32At valid3NodeGraphMem witnessGraphAddr 4 = 3 := by
    unfold valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4116 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4112 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 20 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 12 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 8 4 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hr0 : rowOffAt valid3NodeGraphMem witnessGraphAddr 0 = 0 := by
    unfold rowOffAt valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 8 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4116 8 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4112 8 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 20 8 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 8 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 12 8 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hr1 : rowOffAt valid3NodeGraphMem witnessGraphAddr 1 = 2 := by
    unfold rowOffAt valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 12 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4116 12 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4112 12 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 20 12 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 12 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hr2 : rowOffAt valid3NodeGraphMem witnessGraphAddr 2 = 3 := by
    unfold rowOffAt valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 16 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4116 16 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4112 16 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 20 16 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hr3 : rowOffAt valid3NodeGraphMem witnessGraphAddr 3 = 3 := by
    unfold rowOffAt valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 20 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4116 20 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4112 20 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hc0 : colIdxAt valid3NodeGraphMem witnessGraphAddr 0 = 1 := by
    unfold colIdxAt valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 4112 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4116 4112 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hc1 : colIdxAt valid3NodeGraphMem witnessGraphAddr 1 = 2 := by
    unfold colIdxAt valid3NodeGraphMem
    rw [u32At_putU32_other _ _ 4120 4116 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hc2 : colIdxAt valid3NodeGraphMem witnessGraphAddr 2 = 2 := by
    unfold colIdxAt valid3NodeGraphMem
    exact u32At_putU32_same _ _ _ _ (by omega)
  refine ⟨by omega, by omega, by omega, hnn, hne, hr0, hr3, ?_, ?_⟩
  · intro u hu
    match u with
    | 0 => rw [hr0, hr1]; omega
    | 1 => rw [hr1, hr2]; omega
    | 2 => rw [hr2, hr3]; omega
    | _ + 3 => omega
  · intro e he
    match e with
    | 0 => rw [hc0]; omega
    | 1 => rw [hc1]; omega
    | 2 => rw [hc2]; omega
    | _ + 3 => omega

private def mkWitnessInit (op src : BitVec 64) (mem : Mem) : MemAbiInitState where
  rdi := witnessGraphAddr
  rsi := witnessWorkAddr
  rdx := op
  rcx := src
  rax0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  r12_0 := 0#64
  r13_0 := 0#64
  r14_0 := 0#64
  r15_0 := 0#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := witnessRsp0
  retAddr := witnessRetAddr
  mem0 := mem
  readable := witnessReadable

private theorem witness_stackDisjoint (op src : BitVec 64) (mem : Mem) :
    StackMemDisjoint (mkWitnessInit op src mem).rsp0 512
      (mkWitnessInit op src mem).readable witnessWritable := by
  dsimp only [StackMemDisjoint, mkWitnessInit, witnessReadable, witnessWritable,
              witnessRsp0, witnessGraphAddr, witnessWorkAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl
    exact ⟨by decide, by decide⟩

private theorem witness_entryPreSat (op src : BitVec 64) (mem : Mem) :
    SWEntryPreSat csrBfsEntryPre (mkWitnessInit op src mem) witnessWritable := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkWitnessInit, witnessReadable, witnessWritable,
              witnessGraphAddr, witnessWorkAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [csrBfsEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl
    simp only [argAt4]
    exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp
    simp only [csrBfsEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl
    simp only [argAt4]
    exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [csrBfsEntryPre] at hp
  · intro p hp; simp [csrBfsEntryPre] at hp
  · intro p hp; simp [csrBfsEntryPre] at hp

private theorem witness_disjointGraphWork :
    DisjointGraphWork witnessGraphAddr witnessWorkAddr := by
  intro gOff wOff hg hw heq
  have ht := congrArg BitVec.toNat heq
  dsimp only [witnessGraphAddr, witnessWorkAddr] at ht
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show gOff < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show wOff < 2 ^ 64 by omega)] at ht
  omega

/-- **Constructive Non-Vacuity Witness (`csr_bfs_regalloc_pcc_nonvacuous`)**:
Proves ALL preconditions of `csr_bfs_regalloc_pcc_sound` are jointly inhabited on the strictest
mode (`op = 1#64` `bfs_checkfree`, where `CsrValid ∧ DisjointGraphWork` MUST also hold!),
with concrete 3-node / 3-edge CSR graph (`0 -> 1, 0 -> 2, 1 -> 2`), `src = 0`, `stackLimit = 512`. -/
theorem csr_bfs_regalloc_pcc_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rdx = 1#64 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      336 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat csrBfsEntryPre p.1 p.2.1 ∧
      (p.1.rdx = 1#64 → ∃ nn ne, CsrValid p.1.mem0 p.1.rdi nn ne ∧ DisjointGraphWork p.1.rdi p.1.rsi)) :=
  ⟨(mkWitnessInit 1#64 0#64 valid3NodeGraphMem, witnessWritable, 512),
   ⟨rfl, by decide, by decide,
    witness_stackDisjoint 1#64 0#64 valid3NodeGraphMem,
    witness_entryPreSat 1#64 0#64 valid3NodeGraphMem,
    fun _ => ⟨3, 3, valid3Node_csrValid, witness_disjointGraphWork⟩⟩⟩

/-- **Hostile CSR Negative Control #1 (`csr_bfs_hostile_oob_edge_rejected`)**:
A 2-node, 1-edge hostile CSR graph with `col_idx[0] = 2 ≥ num_nodes` (out-of-bounds vertex index!)
is REJECTED fail-closed by `op = 0` (`validate_csr`) with return value `-22` and ZERO mutation! -/
private def hostileOobEdgeMem : Mem :=
  let m := zeroMem
  let m := putU32 m witnessGraphAddr 0 2      -- num_nodes = 2
  let m := putU32 m witnessGraphAddr 4 1      -- num_edges = 1
  let m := putU32 m witnessGraphAddr 8 0      -- row_offsets[0] = 0
  let m := putU32 m witnessGraphAddr 12 1     -- row_offsets[1] = 1
  let m := putU32 m witnessGraphAddr 16 1     -- row_offsets[2] = 1
  let m := putU32 m witnessGraphAddr 4112 2   -- HOSTILE: col_idx[0] = 2 >= 2!
  m

theorem csr_bfs_hostile_oob_edge_rejected :
    (evalStoreWorldProg csrBfsProg [] witnessGraphAddr witnessWorkAddr 0#64 0#64 hostileOobEdgeMem).1
      = 0xffffffffffffffea#64 ∧
    (evalStoreWorldProg csrBfsProg [] witnessGraphAddr witnessWorkAddr 0#64 0#64 hostileOobEdgeMem).2
      = hostileOobEdgeMem := by
  have hOp0 := validate_csr_establishes_CsrValid witnessGraphAddr witnessWorkAddr 0#64 hostileOobEdgeMem
  have hnn : u32At hostileOobEdgeMem witnessGraphAddr 0 = 2 := by
    unfold hostileOobEdgeMem
    rw [u32At_putU32_other _ _ 4112 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 12 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 8 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4 0 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hne : u32At hostileOobEdgeMem witnessGraphAddr 4 = 1 := by
    unfold hostileOobEdgeMem
    rw [u32At_putU32_other _ _ 4112 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 12 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 8 4 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hc0 : colIdxAt hostileOobEdgeMem witnessGraphAddr 0 = 2 := by
    unfold colIdxAt hostileOobEdgeMem
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hNotValid : ¬ CsrValid hostileOobEdgeMem witnessGraphAddr
      (u32At hostileOobEdgeMem witnessGraphAddr 0) (u32At hostileOobEdgeMem witnessGraphAddr 4) := by
    intro hv
    rw [hnn, hne] at hv
    have hlt := hv.2.2.2.2.2.2.2.2 0 (by omega)
    rw [hc0] at hlt
    omega
  exact ⟨hOp0.2.2 hNotValid, hOp0.1⟩

/-- **Hostile CSR Negative Control #2 (`csr_bfs_hostile_nonmonotone_rejected`)**:
A 2-node, 1-edge hostile CSR graph with non-monotone `row_offsets = [0, 2, 1]`
is REJECTED fail-closed by `op = 0` (`validate_csr`) with return value `-22` and ZERO mutation! -/
private def hostileNonMonoMem : Mem :=
  let m := zeroMem
  let m := putU32 m witnessGraphAddr 0 2      -- num_nodes = 2
  let m := putU32 m witnessGraphAddr 4 1      -- num_edges = 1
  let m := putU32 m witnessGraphAddr 8 0      -- row_offsets[0] = 0
  let m := putU32 m witnessGraphAddr 12 2     -- HOSTILE: row_offsets[1] = 2 > row_offsets[2] = 1!
  let m := putU32 m witnessGraphAddr 16 1     -- row_offsets[2] = 1
  let m := putU32 m witnessGraphAddr 4112 0   -- col_idx[0] = 0
  m

theorem csr_bfs_hostile_nonmonotone_rejected :
    (evalStoreWorldProg csrBfsProg [] witnessGraphAddr witnessWorkAddr 0#64 0#64 hostileNonMonoMem).1
      = 0xffffffffffffffea#64 ∧
    (evalStoreWorldProg csrBfsProg [] witnessGraphAddr witnessWorkAddr 0#64 0#64 hostileNonMonoMem).2
      = hostileNonMonoMem := by
  have hOp0 := validate_csr_establishes_CsrValid witnessGraphAddr witnessWorkAddr 0#64 hostileNonMonoMem
  have hnn : u32At hostileNonMonoMem witnessGraphAddr 0 = 2 := by
    unfold hostileNonMonoMem
    rw [u32At_putU32_other _ _ 4112 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 12 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 8 0 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 4 0 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hne : u32At hostileNonMonoMem witnessGraphAddr 4 = 1 := by
    unfold hostileNonMonoMem
    rw [u32At_putU32_other _ _ 4112 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 12 4 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 8 4 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hr1 : rowOffAt hostileNonMonoMem witnessGraphAddr 1 = 2 := by
    unfold rowOffAt hostileNonMonoMem
    rw [u32At_putU32_other _ _ 4112 12 _ (by omega) (by omega) (by omega)]
    rw [u32At_putU32_other _ _ 16 12 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hr2 : rowOffAt hostileNonMonoMem witnessGraphAddr 2 = 1 := by
    unfold rowOffAt hostileNonMonoMem
    rw [u32At_putU32_other _ _ 4112 16 _ (by omega) (by omega) (by omega)]
    exact u32At_putU32_same _ _ _ _ (by omega)
  have hNotValid : ¬ CsrValid hostileNonMonoMem witnessGraphAddr
      (u32At hostileNonMonoMem witnessGraphAddr 0) (u32At hostileNonMonoMem witnessGraphAddr 4) := by
    intro hv
    rw [hnn, hne] at hv
    have hmono := (hv.2.2.2.2.2.2.2.1 1 (by omega)).1
    rw [hr1, hr2] at hmono
    omega
  exact ⟨hOp0.2.2 hNotValid, hOp0.1⟩

/-- Helper that flips 1 bit (`bxor 0x01`) in byte 0 of chunk `idx`. -/
private def flipFirstByteAt (idx : Nat) : List (List UInt8) → List (List UInt8)
  | [] => []
  | c :: cs =>
    match idx with
    | 0 =>
      match c with
      | [] => [] :: cs
      | b :: bs => ((b ^^^ 1) :: bs) :: cs
    | n + 1 => c :: flipFirstByteAt n cs

/-- **1-Bit Machine-Byte Tamper Fail-Closed Control #1 (prologue byte 0 flipped)**:
Flipping 1 bit in byte 0 of the compiled x86-64 image causes `validateRALinked` to reject! -/
theorem csr_bfs_1bit_tamper_fail_closed :
    validateRALinked csrBfsProg csrBfsPlan [] (flipFirstByteAt 0 csrBfsChunks) = false := rfl

/-- **1-Bit Machine-Byte Tamper Fail-Closed Control #2 (inner-loop chunk 40 byte 0 flipped)**:
Flipping 1 bit inside the checkfree BFS inner loop causes `validateRALinked` to reject! -/
theorem csr_bfs_inner_loop_1bit_tamper_fail_closed :
    validateRALinked csrBfsProg csrBfsPlan [] (flipFirstByteAt 40 csrBfsChunks) = false := rfl

end NobleCheckFreeCsrBfsE2E



