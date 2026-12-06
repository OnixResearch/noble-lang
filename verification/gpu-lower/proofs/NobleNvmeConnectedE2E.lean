/-
  NobleNvmeConnectedE2E.lean
  ==========================
  Astra 6.2 Wave 1 Track 2 (`nx-nvme-frozen-spec`):
  First complete, honest, true end-to-end connected semantic chain for
  `kernels/os/os_nvme_queue.nssa` (`os_nvme_queue_exec`, `3,433 B` at
  `R5_NVME_QUEUE_VADDR = 0x0020d000` in the final R5-HW PVH ELF64 image).

  What this module proves (and does NOT claim):
  1. **Exact Consumer AST & Final-Image Bytes:**
     `osNvmeQueueSwProg` (106 slots, 848 B frame, 856 B static stack),
     `osNvmeQueueEntryPre`, and `osNvmeQueueChunks` (`3,433 B` in 108 32-byte chunks
     extracted from `0x0020d000` of the final R5-HW PVH ELF) are definitionally equal
     (`rfl`) to the consumer-generated declarations (`swParsedProg`, `swParsedEntryPre`,
     `swLinkedImageChunks`) produced by `noble-pcc verify-store-world-pcc --vaddr 0x0020d000`.
  2. **Four Frozen Exact Source Theorems Directly on `X86_64StoreWorldSem.evalStoreWorldProg`:**
     - `nvme_submit_full_exact`: valid `op = 1`, `qsize = 16`, wrapping `submitted - completed ≥ 16`
       → returns `-97` and leaves memory bit-for-bit unchanged (`m`).
     - `nvme_submit_accept_exact`: valid `op = 1`, `qsize = 16`, wrapping `submitted - completed < 16`
       → returns `0` and produces `expectedAcceptMem m n io` (exact 64-byte SQE at
       `n + 64 + 64 * (tail &&& 15)`, `CID = submitted &&& 0xffff` in CDW0 and `io + 40`,
       `(tail + 1) &&& 15` at `n + 8` and `io + 48`, `submitted + 1` mod `2^64` at `n + 40`,
       and exact byte-for-byte equality everywhere else).
     - `nvme_poll_error_cqe_exact`: `op = 2`, `qsize = 16`, matching CQE phase bit,
       `status &&& 0xfffe ≠ 0` → returns `-96` and produces `expectedErrorCqeMem m n io`
       (advances masked `cq_head`, XORs `cq_phase` on `15 → 0` wrap, increments `completed`
       mod `2^64`, writes `cid / new_head / new_phase` to `io + 32 / +40 / +48`, and exact
       byte-for-byte equality everywhere else).
     - `nvme_poll_stale_cqe_exact`: `op = 2`, `qsize = 16`, phase mismatch → returns `1`
       and leaves memory bit-for-bit unchanged (`m`, including `%io`).
  3. **Constructive Non-Vacuity Witnesses (Kill Criterion):**
     `nvme_witness_full_submit`, `nvme_witness_accept_wraparound` (`tail = 15 → 0`),
     `nvme_witness_error_cqe_wraparound` (`head = 15 → 0` flipping phase `1 → 0`), and
     `nvme_witness_stale_cqe` constructively prove that all 4 branch preconditions AND the
     full ABI/stack/entry-precondition hypotheses are simultaneously satisfiable.
  4. **Connected End-to-End Release Theorem (`nvme_final_pvh_bytes_e2e_composed`):**
     Composes all 4 frozen source theorems directly with `X86_64StoreWorldSem.validateStoreWorldLinked_sound`
     and `checkStoreWorldSafe_sound` on the exact `3,433` machine-code bytes from `0x0020d000`,
     preserving ABI alignment, static stack bound (`856 B`), `StackMemDisjoint`, `SWEntryPreSat`,
     arbitrary `stackMem0`, and universal `havoc`, concluding existence of a halted
     `ExecStoreWorldLinked` execution with exact case-specific `post.rax` and pointwise `post.mem`.

  **Honest Scope & Residual Assumptions (Explicit Disclosure):**
  This proves forward refinement in the modeled `ExecStoreWorldLinked` x86-64 semantics for
  the `3,433` final-image bytes at `0x0020d000` (writing `new_cq_head` to `io + 40` and
  `new_sq_tail` to `io + 48`). It does NOT formalize physical NVMe PCIe/controller hardware,
  DMA reordering, liveness, or the surrounding MMIO doorbell trampoline in `pure_noble_os.rs`.

  **Verification Discipline:**
  - Pure Lean 4.35 (`["Classical.choice", "Quot.sound", "propext"]` ONLY; `0 sorryAx`,
    `0 native_decide`, `0 bv_decide`, `0 admit`, `0 warnings`).
  - Passes `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack) AND
    `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NobleNvmeConnectedE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Independently Specified Frozen NVMe Predicates & Post-States
    ============================================================================ -/

/-- Nonwrapping, disjoint 4,096-byte NVMe queue `[n, n + 4096)` and 64-byte I/O buffer
`[io, io + 64)` in unsigned 64-bit address space. -/
def NvmeIoLayout (n io : BitVec 64) : Prop :=
  n.toNat + 4096 ≤ 2 ^ 64 ∧
  io.toNat + 64 ≤ 2 ^ 64 ∧
  (n.toNat + 4096 ≤ io.toNat ∨ io.toNat + 64 ≤ n.toNat)

/-- Queue size header word `%nvme[0..8)` equals `16`. -/
def Qsize16 (m : Mem) (n : BitVec 64) : Prop :=
  readU64 m n = 16#64

/-- Independent unsigned NVMe 1.4 submit command validity checks (`os_nvme_queue.nssa:90–163`):
`opcode ≤ 2`, `nsid = 1`, `prp1` 4 KiB-aligned, `1 ≤ nlb ≤ 8`, `slba ≤ max_lba`, and
`nlb ≤ max_lba - slba`. -/
def ValidSubmit (m : Mem) (n io : BitVec 64) : Prop :=
  let opcode  := readU64 m io
  let nsid    := readU64 m (io + 8#64)
  let slba    := readU64 m (io + 16#64)
  let nlb     := readU64 m (io + 24#64)
  let prp1    := readU64 m (io + 32#64)
  let max_lba := readU64 m (n + 32#64)
  opcode.toNat ≤ 2 ∧
  nsid = 1#64 ∧
  (prp1 &&& 4095#64) = 0#64 ∧
  1 ≤ nlb.toNat ∧
  nlb.toNat ≤ 8 ∧
  slba.toNat ≤ max_lba.toNat ∧
  nlb.toNat ≤ max_lba.toNat - slba.toNat

/-- Unsigned wrapping 64-bit difference `submitted - completed ≥ 16`. -/
def FullByWrappingDifference (m : Mem) (n : BitVec 64) : Prop :=
  16 ≤ (readU64 m (n + 40#64) - readU64 m (n + 48#64)).toNat

/-- Phase bit of the CQE at `cq_head &&& 15` matches header `cq_phase`. -/
def PhaseMatches (m : Mem) (n : BitVec 64) : Prop :=
  let cq_head  := readU64 m (n + 16#64)
  let cq_phase := readU64 m (n + 24#64)
  let cqeBase  := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let status   := BitVec.zeroExtend 64 (readU16 m (cqeBase + 14#64))
  (status &&& 1#64) = cq_phase

/-- Status Field (`status &&& 0xFFFE`, bits 15..1) of the CQE at `cq_head &&& 15` is nonzero. -/
def ErrorStatusNonzero (m : Mem) (n : BitVec 64) : Prop :=
  let cq_head := readU64 m (n + 16#64)
  let cqeBase := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let status  := BitVec.zeroExtend 64 (readU16 m (cqeBase + 14#64))
  (status &&& 0xFFFE#64) ≠ 0#64

/-- Exact expected post-state memory for an accepted `OP_SUBMIT` (`op = 1`):
writes the 64-byte NVMe 1.4 SQE at `n + 64 + 64 * (sq_tail &&& 15)`, updates
`sq_tail` at `n + 8` to `(sq_tail + 1) &&& 15`, increments `submitted` at `n + 40`
mod `2^64`, writes `cid = submitted &&& 0xFFFF` to `io + 40` and `new_tail` to `io + 48`,
and preserves every other byte bit-for-bit. -/
def expectedAcceptMem (m : Mem) (n io : BitVec 64) : Mem :=
  let opcode  := readU64 m io
  let nsid    := readU64 m (io + 8#64)
  let slba    := readU64 m (io + 16#64)
  let nlb     := readU64 m (io + 24#64)
  let prp1    := readU64 m (io + 32#64)
  let sq_tail := readU64 m (n + 8#64)
  let sub0    := readU64 m (n + 40#64)
  let sqeBase := n + 64#64 + 64#64 * (sq_tail &&& 15#64)
  let cid     := sub0 &&& 0xFFFF#64
  let cdw0    := (cid <<< 16) ||| opcode
  let cdw12   := nlb - 1#64
  let newTail := (sq_tail + 1#64) &&& 15#64
  let sub1    := sub0 + 1#64
  let m1  := writeU32 m   sqeBase              (BitVec.extractLsb' 0 32 cdw0)
  let m2  := writeU32 m1  (sqeBase + 4#64)     (BitVec.extractLsb' 0 32 nsid)
  let m3  := writeU64 m2  (sqeBase + 8#64)     0#64
  let m4  := writeU64 m3  (sqeBase + 16#64)    0#64
  let m5  := writeU64 m4  (sqeBase + 24#64)    prp1
  let m6  := writeU64 m5  (sqeBase + 32#64)    0#64
  let m7  := writeU64 m6  (sqeBase + 40#64)    slba
  let m8  := writeU32 m7  (sqeBase + 48#64)    (BitVec.extractLsb' 0 32 cdw12)
  let m9  := writeU32 m8  (sqeBase + 52#64)    0#32
  let m10 := writeU64 m9  (sqeBase + 56#64)    0#64
  let m11 := writeU64 m10 (n + 8#64)           newTail
  let m12 := writeU64 m11 (n + 40#64)          sub1
  let m13 := writeU64 m12 (io + 40#64)         cid
  writeU64 m13 (io + 48#64) newTail

/-- Exact expected post-state memory for polling a phase-valid error CQE (`op = 2`,
`status &&& 0xFFFE ≠ 0`): advances masked `cq_head` at `n + 16`, XORs `cq_phase` at `n + 24`
on wraparound (`new_head = 0`), increments `completed` at `n + 48` mod `2^64`, writes
`cid / new_head / new_phase` to `io + 32 / +40 / +48`, and preserves every other byte
bit-for-bit. -/
def expectedErrorCqeMem (m : Mem) (n io : BitVec 64) : Mem :=
  let cq_head   := readU64 m (n + 16#64)
  let cq_phase  := readU64 m (n + 24#64)
  let cqeBase   := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let c_cid     := BitVec.zeroExtend 64 (readU16 m (cqeBase + 12#64))
  let new_head  := (cq_head + 1#64) &&& 15#64
  let wrapped   := if new_head == 0#64 then 1#64 else 0#64
  let new_phase := cq_phase ^^^ wrapped
  let cmp0      := readU64 m (n + 48#64)
  let cmp1      := cmp0 + 1#64
  let m1 := writeU64 m  (n + 16#64)  new_head
  let m2 := writeU64 m1 (n + 24#64)  new_phase
  let m3 := writeU64 m2 (n + 48#64)  cmp1
  let m4 := writeU64 m3 (io + 32#64) c_cid
  let m5 := writeU64 m4 (io + 40#64) new_head
  writeU64 m5 (io + 48#64) new_phase

/-! ============================================================================
    SECTION 2: Consumer-Generated `StoreWorldProg`, `StoreWorldEntryPre` & Exact
               Final R5-HW PVH ELF Machine-Code Bytes (`0x0020d000`, `3,433 B`)
    ============================================================================ -/

/-- Exact consumer-parsed `StoreWorldProg` AST of `kernels/os/os_nvme_queue.nssa`
(`106` slots, `848 B` frame, `856 B` static stack, `retSlot := 50`).
Definitionally equal (`rfl`) to `swParsedProg` emitted by `noble-pcc verify-store-world-pcc`. -/
def osNvmeQueueSwProg : StoreWorldProg where
  numSlots := 106
  frameBytes := 848
  retSlot := 50
  body :=
    .pair
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 4 (0x0000000000000000#64))
              (.pair
                (.setConst 5 (0x0000000000000001#64))
                (.setConst 6 (0x0000000000000002#64))))
            (.pair
              (.setConst 7 (0x0000000000000004#64))
              (.pair
                (.setConst 8 (0x0000000000000006#64))
                (.setConst 9 (0x0000000000000008#64)))))
          (.pair
            (.pair
              (.setConst 10 (0x000000000000000f#64))
              (.pair
                (.setConst 11 (0x0000000000000010#64))
                (.setConst 12 (0x0000000000000018#64))))
            (.pair
              (.setConst 13 (0x0000000000000020#64))
              (.pair
                (.setConst 14 (0x0000000000000028#64))
                (.setConst 15 (0x0000000000000030#64))))))
        (.pair
          (.pair
            (.pair
              (.setConst 16 (0x0000000000000fff#64))
              (.pair
                (.setConst 17 (0x000000000000ffff#64))
                (.setConst 18 (0x000000000000fffe#64))))
            (.pair
              (.setConst 19 (0x00000000000003c0#64))
              (.pair
                (.setConst 20 (0x00000000000000f0#64))
                (.setConst 21 (0xffffffffffffffa1#64)))))
          (.pair
            (.pair
              (.setConst 22 (0xffffffffffffffa0#64))
              (.pair
                (.setConst 23 (0xffffffffffffff9f#64))
                (.setConst 24 (0x0000000000000040#64))))
            (.pair
              (.binOp .add 25 0 24)
              (.pair
                (.setConst 26 (0x0000000000000044#64))
                (.binOp .add 27 0 26))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 28 (0x0000000000000048#64))
              (.pair
                (.binOp .add 29 0 28)
                (.setConst 30 (0x0000000000000050#64))))
            (.pair
              (.binOp .add 31 0 30)
              (.pair
                (.setConst 32 (0x0000000000000058#64))
                (.binOp .add 33 0 32))))
          (.pair
            (.pair
              (.setConst 34 (0x0000000000000060#64))
              (.pair
                (.binOp .add 35 0 34)
                (.setConst 36 (0x0000000000000068#64))))
            (.pair
              (.binOp .add 37 0 36)
              (.pair
                (.setConst 38 (0x0000000000000070#64))
                (.binOp .add 39 0 38)))))
        (.pair
          (.pair
            (.pair
              (.setConst 40 (0x0000000000000074#64))
              (.pair
                (.binOp .add 41 0 40)
                (.setConst 42 (0x0000000000000078#64))))
            (.pair
              (.binOp .add 43 0 42)
              (.pair
                (.setConst 44 (0x000000000000044c#64))
                (.binOp .add 45 0 44))))
          (.pair
            (.pair
              (.setConst 46 (0x000000000000044e#64))
              (.pair
                (.binOp .add 47 0 46)
                (.load .ram .u64 48 0 4)))
            (.pair
              (.binOp .eq 49 48 11)
              (.pair
                (.copy 50 21)
                (.ifNz 49
                  (.pair
                    (.binOp .eq 51 2 5)
                    (.ifNz 51
                      (.pair
                        (.pair
                          (.pair
                            (.pair
                              (.load .ram .u64 52 1 4)
                              (.load .ram .u64 53 1 9))
                            (.pair
                              (.load .ram .u64 54 1 11)
                              (.pair
                                (.load .ram .u64 55 1 12)
                                (.load .ram .u64 56 1 13))))
                          (.pair
                            (.pair
                              (.load .ram .u64 57 0 13)
                              (.pair
                                (.binOp .ule 58 52 6)
                                (.binOp .eq 59 53 5)))
                            (.pair
                              (.binOp .band 60 56 16)
                              (.pair
                                (.binOp .eq 61 60 4)
                                (.binOp .ule 62 5 55)))))
                        (.pair
                          (.pair
                            (.pair
                              (.binOp .ule 63 55 9)
                              (.binOp .ule 64 54 57))
                            (.pair
                              (.binOp .sub 65 57 54)
                              (.pair
                                (.binOp .ule 66 55 65)
                                (.binOp .band 67 58 59))))
                          (.pair
                            (.pair
                              (.binOp .band 68 67 61)
                              (.pair
                                (.binOp .band 69 68 62)
                                (.binOp .band 70 69 63)))
                            (.pair
                              (.binOp .band 71 70 64)
                              (.pair
                                (.binOp .band 72 71 66)
                                (.ifNz 72
                                  (.pair
                                    (.pair
                                      (.load .ram .u64 73 0 14)
                                      (.load .ram .u64 74 0 15))
                                    (.pair
                                      (.binOp .sub 75 73 74)
                                      (.pair
                                        (.binOp .ult 76 75 11)
                                        (.ifNz 76
                                          (.pair
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.load .ram .u64 77 0 9)
                                                  (.pair
                                                    (.binOp .band 78 77 10)
                                                    (.binOp .shl 79 78 8)))
                                                (.pair
                                                  (.binOp .band 80 79 19)
                                                  (.pair
                                                    (.binOp .band 81 73 17)
                                                    (.binOp .shl 82 81 11))))
                                              (.pair
                                                (.pair
                                                  (.binOp .bor 83 82 52)
                                                  (.pair
                                                    (.binOp .sub 84 55 5)
                                                    (.store .ram .u32 25 80 83)))
                                                (.pair
                                                  (.pair
                                                    (.store .ram .u32 27 80 53)
                                                    (.store .ram .u64 29 80 4))
                                                  (.pair
                                                    (.store .ram .u64 31 80 4)
                                                    (.store .ram .u64 33 80 56)))))
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.store .ram .u64 35 80 4)
                                                  (.pair
                                                    (.store .ram .u64 37 80 54)
                                                    (.store .ram .u32 39 80 84)))
                                                (.pair
                                                  (.store .ram .u32 41 80 4)
                                                  (.pair
                                                    (.store .ram .u64 43 80 4)
                                                    (.binOp .add 85 77 5))))
                                              (.pair
                                                (.pair
                                                  (.binOp .band 86 85 10)
                                                  (.pair
                                                    (.store .ram .u64 0 9 86)
                                                    (.binOp .add 87 73 5)))
                                                (.pair
                                                  (.pair
                                                    (.store .ram .u64 0 14 87)
                                                    (.store .ram .u64 1 14 81))
                                                  (.pair
                                                    (.store .ram .u64 1 15 86)
                                                    (.copy 50 4))))))
                                          (.copy 50 23)))))
                                  (.copy 50 21)))))))
                      (.pair
                        (.binOp .eq 88 2 6)
                        (.ifNz 88
                          (.pair
                            (.pair
                              (.pair
                                (.load .ram .u64 89 0 11)
                                (.load .ram .u64 90 0 12))
                              (.pair
                                (.binOp .band 91 89 10)
                                (.pair
                                  (.binOp .shl 92 91 7)
                                  (.binOp .band 93 92 20))))
                            (.pair
                              (.pair
                                (.load .ram .u16 94 45 93)
                                (.load .ram .u16 95 47 93))
                              (.pair
                                (.binOp .band 96 95 5)
                                (.pair
                                  (.binOp .eq 97 96 90)
                                  (.ifNz 97
                                    (.pair
                                      (.pair
                                        (.pair
                                          (.binOp .add 98 89 5)
                                          (.pair
                                            (.binOp .band 99 98 10)
                                            (.binOp .eq 100 99 4)))
                                        (.pair
                                          (.pair
                                            (.binOp .bxor 101 90 100)
                                            (.store .ram .u64 0 11 99))
                                          (.pair
                                            (.store .ram .u64 0 12 101)
                                            (.load .ram .u64 102 0 15))))
                                      (.pair
                                        (.pair
                                          (.pair
                                            (.binOp .add 103 102 5)
                                            (.store .ram .u64 0 15 103))
                                          (.pair
                                            (.store .ram .u64 1 13 94)
                                            (.store .ram .u64 1 14 99)))
                                        (.pair
                                          (.pair
                                            (.store .ram .u64 1 15 101)
                                            (.binOp .band 104 95 18))
                                          (.pair
                                            (.binOp .eq 105 104 4)
                                            (.ifNz 105
                                              (.copy 50 4)
                                              (.copy 50 22))))))
                                    (.copy 50 5))))))
                          (.nop)))))
                  (.nop)))))))

/-- Exact consumer-parsed `StoreWorldEntryPre` of `kernels/os/os_nvme_queue.nssa`:
`@pre writable_const 0 4096` and `@pre writable_const 1 64`.
Definitionally equal (`rfl`) to `swParsedEntryPre` emitted by `noble-pcc verify-store-world-pcc`. -/
def osNvmeQueueEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 4096), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact `3,433` x86-64 machine-code bytes extracted from `R5_NVME_QUEUE_VADDR = 0x0020d000`
of the final R5-HW PVH ELF64 image (`108` chunks of `≤ 32 B`, matching `STORE_WORLD_LEAN_CHUNK_BYTES`).
Definitionally equal (`rfl`) to `swLinkedImageChunks` emitted by `noble-pcc verify-store-world-pcc`. -/
def osNvmeQueueChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x50, 0x03, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xff, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xfe, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc0, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa1, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x9f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x44],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xf8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0xb8],
  [0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x74, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x4c, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48],
  [0xb8, 0x4e, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x01, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4d, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf2, 0x05, 0x00, 0x00, 0x48, 0x8b],
  [0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48],
  [0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x5e, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xc3],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89],
  [0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0xbc, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x48, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00],
  [0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0xe9, 0x23, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf0],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xca, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x03],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x90, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00],
  [0x48, 0x81, 0xc4, 0x50, 0x03, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 3: Pure Kernel BitVec 64, Memory Disjointness & Frame Lemmas
    ============================================================================ -/

private theorem bv64_sq_off_eq (x : BitVec 64) :
    (((x &&& 15#64) <<< 6) &&& 0x3C0#64) = 64#64 * (x &&& 15#64) := by
  have hle : (x &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  match hk : (x &&& 15#64).toNat with
  | 0  => rw [show (x &&& 15#64) = 0#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 1  => rw [show (x &&& 15#64) = 1#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 2  => rw [show (x &&& 15#64) = 2#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 3  => rw [show (x &&& 15#64) = 3#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 4  => rw [show (x &&& 15#64) = 4#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 5  => rw [show (x &&& 15#64) = 5#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 6  => rw [show (x &&& 15#64) = 6#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 7  => rw [show (x &&& 15#64) = 7#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 8  => rw [show (x &&& 15#64) = 8#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 9  => rw [show (x &&& 15#64) = 9#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 10 => rw [show (x &&& 15#64) = 10#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 11 => rw [show (x &&& 15#64) = 11#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 12 => rw [show (x &&& 15#64) = 12#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 13 => rw [show (x &&& 15#64) = 13#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 14 => rw [show (x &&& 15#64) = 14#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 15 => rw [show (x &&& 15#64) = 15#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | _ + 16 => omega

private theorem bv64_cq_off_eq (x : BitVec 64) :
    (((x &&& 15#64) <<< 4) &&& 0xF0#64) = 16#64 * (x &&& 15#64) := by
  have hle : (x &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  match hk : (x &&& 15#64).toNat with
  | 0  => rw [show (x &&& 15#64) = 0#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 1  => rw [show (x &&& 15#64) = 1#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 2  => rw [show (x &&& 15#64) = 2#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 3  => rw [show (x &&& 15#64) = 3#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 4  => rw [show (x &&& 15#64) = 4#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 5  => rw [show (x &&& 15#64) = 5#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 6  => rw [show (x &&& 15#64) = 6#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 7  => rw [show (x &&& 15#64) = 7#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 8  => rw [show (x &&& 15#64) = 8#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 9  => rw [show (x &&& 15#64) = 9#64  from BitVec.eq_of_toNat_eq hk]; rfl
  | 10 => rw [show (x &&& 15#64) = 10#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 11 => rw [show (x &&& 15#64) = 11#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 12 => rw [show (x &&& 15#64) = 12#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 13 => rw [show (x &&& 15#64) = 13#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 14 => rw [show (x &&& 15#64) = 14#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | 15 => rw [show (x &&& 15#64) = 15#64 from BitVec.eq_of_toNat_eq hk]; rfl
  | _ + 16 => omega

private theorem bv64_addr_shift (n base delta sum off : BitVec 64) (hsum : base + delta = sum := by decide) :
    (n + sum) + off = (n + base + off) + delta := by
  subst hsum
  rw [← BitVec.add_assoc n base delta, BitVec.add_assoc (n + base) delta off,
      BitVec.add_comm delta off, ← BitVec.add_assoc (n + base) off delta]

private theorem readU64_writeU64_add_disjoint (m : Mem) (base : BitVec 64) (off1 off2 : Nat)
    (v : BitVec 64) (h1 : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (hbound : off1 < 4096 ∧ off2 < 4096) :
    readU64 (writeU64 m (base + BitVec.ofNat 64 off1) v) (base + BitVec.ofNat 64 off2) =
    readU64 m (base + BitVec.ofNat 64 off2) := by
  have hcond := NobleMemSem.readU64_writeU64Cond_disjoint true m
    (base + BitVec.ofNat 64 off1) (base + BitVec.ofNat 64 off2) v
  apply hcond
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb := base.isLt
  omega

private theorem writeU64_apply_outside (m : Mem) (p addr v : BitVec 64)
    (hout : ¬ inRange addr (p, 8#64)) :
    writeU64 m p v addr = m addr := by
  have hfr : memFramePreserved m (writeU64 m p v) [(p, 8#64)] :=
    writeStoreWidth_preserves_frame m p .u64 v [(p, 8#64)] (by
      simp [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self])
  exact hfr addr (fun r hr => by simp at hr; subst hr; exact hout)

private theorem writeU32_apply_outside (m : Mem) (p addr : BitVec 64) (v : BitVec 32)
    (hout : ¬ inRange addr (p, 4#64)) :
    writeU32 m p v addr = m addr := by
  have hfr : memFramePreserved m (writeU32 m p v) [(p, 4#64)] := by
    have h := writeStoreWidth_preserves_frame m p .u32 (BitVec.zeroExtend 64 v) [(p, 4#64)] (by
      simp [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self])
    have hext : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 v) = v := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 64 by omega]
    simpa [writeStoreWidth, hext] using h
  exact hfr addr (fun r hr => by simp at hr; subst hr; exact hout)

private theorem inRange_subspan {addr p : BitVec 64} {delta len fullLen : Nat}
    (hsub : delta + len ≤ fullLen) (hfull : fullLen < 2 ^ 64)
    (hin : inRange addr (p + BitVec.ofNat 64 delta, BitVec.ofNat 64 len)) :
    inRange addr (p, BitVec.ofNat 64 fullLen) := by
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat] at hin ⊢
  have ha := addr.isLt
  have hp := p.isLt
  omega

/-- Every byte outside the 5 written spans (`[sqeBase, sqeBase+64)`, `[n+8, n+16)`,
`[n+40, n+48)`, `[io+40, io+48)`, `[io+48, io+56)`) is bit-for-bit unchanged by
`expectedAcceptMem`. -/
theorem expectedAcceptMem_outside (m : Mem) (n io addr : BitVec 64)
    (hsqe : ¬ inRange addr (n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64), 64#64))
    (htail : ¬ inRange addr (n + 8#64, 8#64))
    (hsub : ¬ inRange addr (n + 40#64, 8#64))
    (hio40 : ¬ inRange addr (io + 40#64, 8#64))
    (hio48 : ¬ inRange addr (io + 48#64, 8#64)) :
    expectedAcceptMem m n io addr = m addr := by
  unfold expectedAcceptMem
  let sqeBase := n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64)
  have hs0 : ¬ inRange addr (sqeBase, 4#64) := by
    intro h
    have h' : inRange addr (sqeBase + BitVec.ofNat 64 0, BitVec.ofNat 64 4) := by
      simpa only [BitVec.add_zero] using h
    exact hsqe (inRange_subspan (p := sqeBase) (delta := 0) (len := 4) (fullLen := 64) (by omega) (by omega) h')
  have hs4 : ¬ inRange addr (sqeBase + 4#64, 4#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 4) (len := 4) (fullLen := 64) (by omega) (by omega) h)
  have hs8 : ¬ inRange addr (sqeBase + 8#64, 8#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 8) (len := 8) (fullLen := 64) (by omega) (by omega) h)
  have hs16 : ¬ inRange addr (sqeBase + 16#64, 8#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 16) (len := 8) (fullLen := 64) (by omega) (by omega) h)
  have hs24 : ¬ inRange addr (sqeBase + 24#64, 8#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 24) (len := 8) (fullLen := 64) (by omega) (by omega) h)
  have hs32 : ¬ inRange addr (sqeBase + 32#64, 8#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 32) (len := 8) (fullLen := 64) (by omega) (by omega) h)
  have hs40 : ¬ inRange addr (sqeBase + 40#64, 8#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 40) (len := 8) (fullLen := 64) (by omega) (by omega) h)
  have hs48 : ¬ inRange addr (sqeBase + 48#64, 4#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 48) (len := 4) (fullLen := 64) (by omega) (by omega) h)
  have hs52 : ¬ inRange addr (sqeBase + 52#64, 4#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 52) (len := 4) (fullLen := 64) (by omega) (by omega) h)
  have hs56 : ¬ inRange addr (sqeBase + 56#64, 8#64) := fun h =>
    hsqe (inRange_subspan (p := sqeBase) (delta := 56) (len := 8) (fullLen := 64) (by omega) (by omega) h)
  rw [writeU64_apply_outside _ _ _ _ hio48]
  rw [writeU64_apply_outside _ _ _ _ hio40]
  rw [writeU64_apply_outside _ _ _ _ hsub]
  rw [writeU64_apply_outside _ _ _ _ htail]
  rw [writeU64_apply_outside _ _ _ _ hs56]
  rw [writeU32_apply_outside _ _ _ _ hs52]
  rw [writeU32_apply_outside _ _ _ _ hs48]
  rw [writeU64_apply_outside _ _ _ _ hs40]
  rw [writeU64_apply_outside _ _ _ _ hs32]
  rw [writeU64_apply_outside _ _ _ _ hs24]
  rw [writeU64_apply_outside _ _ _ _ hs16]
  rw [writeU64_apply_outside _ _ _ _ hs8]
  rw [writeU32_apply_outside _ _ _ _ hs4]
  rw [writeU32_apply_outside _ _ _ _ hs0]

/-- Every byte outside the 6 written spans (`[n+16, n+24)`, `[n+24, n+32)`, `[n+48, n+56)`,
`[io+32, io+40)`, `[io+40, io+48)`, `[io+48, io+56)`) is bit-for-bit unchanged by
`expectedErrorCqeMem`. -/
theorem expectedErrorCqeMem_outside (m : Mem) (n io addr : BitVec 64)
    (hhead : ¬ inRange addr (n + 16#64, 8#64))
    (hphase : ¬ inRange addr (n + 24#64, 8#64))
    (hcmp : ¬ inRange addr (n + 48#64, 8#64))
    (hio32 : ¬ inRange addr (io + 32#64, 8#64))
    (hio40 : ¬ inRange addr (io + 40#64, 8#64))
    (hio48 : ¬ inRange addr (io + 48#64, 8#64)) :
    expectedErrorCqeMem m n io addr = m addr := by
  unfold expectedErrorCqeMem
  rw [writeU64_apply_outside _ _ _ _ hio48]
  rw [writeU64_apply_outside _ _ _ _ hio40]
  rw [writeU64_apply_outside _ _ _ _ hio32]
  rw [writeU64_apply_outside _ _ _ _ hcmp]
  rw [writeU64_apply_outside _ _ _ _ hphase]
  rw [writeU64_apply_outside _ _ _ _ hhead]

private theorem readU64_writeU64_outside (m : Mem) (p q v : BitVec 64)
    (hdisj : ∀ k : Nat, k < 8 → ¬ inRange (q + BitVec.ofNat 64 k) (p, 8#64)) :
    readU64 (writeU64 m p v) q = readU64 m q := by
  have h0 : writeU64 m p v q = m q :=
    writeU64_apply_outside m p q v (by simpa [BitVec.add_zero] using hdisj 0 (by omega))
  have h1 := writeU64_apply_outside m p (q + 1#64) v (hdisj 1 (by omega))
  have h2 := writeU64_apply_outside m p (q + 2#64) v (hdisj 2 (by omega))
  have h3 := writeU64_apply_outside m p (q + 3#64) v (hdisj 3 (by omega))
  have h4 := writeU64_apply_outside m p (q + 4#64) v (hdisj 4 (by omega))
  have h5 := writeU64_apply_outside m p (q + 5#64) v (hdisj 5 (by omega))
  have h6 := writeU64_apply_outside m p (q + 6#64) v (hdisj 6 (by omega))
  have h7 := writeU64_apply_outside m p (q + 7#64) v (hdisj 7 (by omega))
  unfold readU64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readU32_writeU64_outside (m : Mem) (p q v : BitVec 64)
    (hdisj : ∀ k : Nat, k < 4 → ¬ inRange (q + BitVec.ofNat 64 k) (p, 8#64)) :
    readU32 (writeU64 m p v) q = readU32 m q := by
  have h0 : writeU64 m p v q = m q :=
    writeU64_apply_outside m p q v (by simpa [BitVec.add_zero] using hdisj 0 (by omega))
  have h1 := writeU64_apply_outside m p (q + 1#64) v (hdisj 1 (by omega))
  have h2 := writeU64_apply_outside m p (q + 2#64) v (hdisj 2 (by omega))
  have h3 := writeU64_apply_outside m p (q + 3#64) v (hdisj 3 (by omega))
  unfold readU32
  rw [h0, h1, h2, h3]

private theorem readU32_writeU32_outside (m : Mem) (p q : BitVec 64) (v : BitVec 32)
    (hdisj : ∀ k : Nat, k < 4 → ¬ inRange (q + BitVec.ofNat 64 k) (p, 4#64)) :
    readU32 (writeU32 m p v) q = readU32 m q := by
  have h0 : writeU32 m p v q = m q :=
    writeU32_apply_outside m p q v (by simpa [BitVec.add_zero] using hdisj 0 (by omega))
  have h1 := writeU32_apply_outside m p (q + 1#64) v (hdisj 1 (by omega))
  have h2 := writeU32_apply_outside m p (q + 2#64) v (hdisj 2 (by omega))
  have h3 := writeU32_apply_outside m p (q + 3#64) v (hdisj 3 (by omega))
  unfold readU32
  rw [h0, h1, h2, h3]

private theorem readU64_writeU32_outside (m : Mem) (p q : BitVec 64) (v : BitVec 32)
    (hdisj : ∀ k : Nat, k < 8 → ¬ inRange (q + BitVec.ofNat 64 k) (p, 4#64)) :
    readU64 (writeU32 m p v) q = readU64 m q := by
  have h0 : writeU32 m p v q = m q :=
    writeU32_apply_outside m p q v (by simpa [BitVec.add_zero] using hdisj 0 (by omega))
  have h1 := writeU32_apply_outside m p (q + 1#64) v (hdisj 1 (by omega))
  have h2 := writeU32_apply_outside m p (q + 2#64) v (hdisj 2 (by omega))
  have h3 := writeU32_apply_outside m p (q + 3#64) v (hdisj 3 (by omega))
  have h4 := writeU32_apply_outside m p (q + 4#64) v (hdisj 4 (by omega))
  have h5 := writeU32_apply_outside m p (q + 5#64) v (hdisj 5 (by omega))
  have h6 := writeU32_apply_outside m p (q + 6#64) v (hdisj 6 (by omega))
  have h7 := writeU32_apply_outside m p (q + 7#64) v (hdisj 7 (by omega))
  unfold readU64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem not_inRange_same_base {b : BitVec 64} {offQ lenQ offP lenP k : Nat}
    (_hb : b.toNat + 4096 ≤ 2 ^ 64)
    (hq : offQ + lenQ ≤ 4096) (hp : offP + lenP ≤ 4096)
    (hdisj : offQ + lenQ ≤ offP ∨ offP + lenP ≤ offQ)
    (hk : k < lenQ) :
    ¬ inRange (b + BitVec.ofNat 64 offQ + BitVec.ofNat 64 k)
              (b + BitVec.ofNat 64 offP, BitVec.ofNat 64 lenP) := by
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem not_inRange_nvme_vs_io {n io : BitVec 64} {offN lenN offI lenI k : Nat}
    (hl : NvmeIoLayout n io)
    (hn : offN + lenN ≤ 4096) (hi : offI + lenI ≤ 64) (hk : k < lenN) :
    ¬ inRange (n + BitVec.ofNat 64 offN + BitVec.ofNat 64 k)
              (io + BitVec.ofNat 64 offI, BitVec.ofNat 64 lenI) := by
  rcases hl with ⟨hnb, hib, hsep⟩
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Exact readout of all 6 written header/IO words after `expectedErrorCqeMem` under
`NvmeIoLayout n io`. -/
theorem expectedErrorCqeMem_fields (m : Mem) (n io : BitVec 64) (hl : NvmeIoLayout n io) :
    let m'        := expectedErrorCqeMem m n io
    let cq_head   := readU64 m (n + 16#64)
    let cq_phase  := readU64 m (n + 24#64)
    let cqeBase   := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
    let c_cid     := BitVec.zeroExtend 64 (readU16 m (cqeBase + 12#64))
    let new_head  := (cq_head + 1#64) &&& 15#64
    let new_phase := cq_phase ^^^ (if new_head == 0#64 then 1#64 else 0#64)
    readU64 m' (n + 16#64)  = new_head ∧
    readU64 m' (n + 24#64)  = new_phase ∧
    readU64 m' (n + 48#64)  = readU64 m (n + 48#64) + 1#64 ∧
    readU64 m' (io + 32#64) = c_cid ∧
    readU64 m' (io + 40#64) = new_head ∧
    readU64 m' (io + 48#64) = new_phase := by
  have hnb : n.toNat + 4096 ≤ 2 ^ 64 := hl.1
  have hib : io.toNat + 4096 ≤ 2 ^ 64 ∨ io.toNat + 64 ≤ 2 ^ 64 := Or.inr hl.2.1
  have _ := hib
  unfold expectedErrorCqeMem
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_add_disjoint _ n 48 16 _ (by omega) (by omega)]
    rw [readU64_writeU64_add_disjoint _ n 24 16 _ (by omega) (by omega)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_add_disjoint _ n 48 24 _ (by omega) (by omega)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_add_disjoint _ io 48 32 _ (by omega) (by omega)]
    rw [readU64_writeU64_add_disjoint _ io 40 32 _ (by omega) (by omega)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_add_disjoint _ io 48 40 _ (by omega) (by omega)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · exact NobleMemSem.readU64_writeU64_same _ _ _

private theorem expectedAcceptMem_fields_aux (m : Mem) (n io : BitVec 64)
    (hl : NvmeIoLayout n io)
    (sOff : Nat) (hsLo : 64 ≤ sOff) (hsHi : sOff + 64 ≤ 1088)
    (cdw0 nsid prp1 slba cdw12 newTail sub1 cid : BitVec 64) :
    let m1  := writeU32 m   (n + BitVec.ofNat 64 sOff)         (BitVec.extractLsb' 0 32 cdw0)
    let m2  := writeU32 m1  (n + BitVec.ofNat 64 (sOff + 4))   (BitVec.extractLsb' 0 32 nsid)
    let m3  := writeU64 m2  (n + BitVec.ofNat 64 (sOff + 8))   0#64
    let m4  := writeU64 m3  (n + BitVec.ofNat 64 (sOff + 16))  0#64
    let m5  := writeU64 m4  (n + BitVec.ofNat 64 (sOff + 24))  prp1
    let m6  := writeU64 m5  (n + BitVec.ofNat 64 (sOff + 32))  0#64
    let m7  := writeU64 m6  (n + BitVec.ofNat 64 (sOff + 40))  slba
    let m8  := writeU32 m7  (n + BitVec.ofNat 64 (sOff + 48))  (BitVec.extractLsb' 0 32 cdw12)
    let m9  := writeU32 m8  (n + BitVec.ofNat 64 (sOff + 52))  0#32
    let m10 := writeU64 m9  (n + BitVec.ofNat 64 (sOff + 56))  0#64
    let m11 := writeU64 m10 (n + 8#64)                         newTail
    let m12 := writeU64 m11 (n + 40#64)                        sub1
    let m13 := writeU64 m12 (io + 40#64)                       cid
    let m'  := writeU64 m13 (io + 48#64)                       newTail
    readU32 m' (n + BitVec.ofNat 64 sOff)        = BitVec.extractLsb' 0 32 cdw0 ∧
    readU32 m' (n + BitVec.ofNat 64 (sOff + 4))  = BitVec.extractLsb' 0 32 nsid ∧
    readU64 m' (n + BitVec.ofNat 64 (sOff + 8))  = 0#64 ∧
    readU64 m' (n + BitVec.ofNat 64 (sOff + 16)) = 0#64 ∧
    readU64 m' (n + BitVec.ofNat 64 (sOff + 24)) = prp1 ∧
    readU64 m' (n + BitVec.ofNat 64 (sOff + 32)) = 0#64 ∧
    readU64 m' (n + BitVec.ofNat 64 (sOff + 40)) = slba ∧
    readU32 m' (n + BitVec.ofNat 64 (sOff + 48)) = BitVec.extractLsb' 0 32 cdw12 ∧
    readU32 m' (n + BitVec.ofNat 64 (sOff + 52)) = 0#32 ∧
    readU64 m' (n + BitVec.ofNat 64 (sOff + 56)) = 0#64 ∧
    readU64 m' (n + 8#64)                        = newTail ∧
    readU64 m' (n + 40#64)                       = sub1 ∧
    readU64 m' (io + 40#64)                      = cid ∧
    readU64 m' (io + 48#64)                      = newTail := by
  dsimp only
  have hnb := hl.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. sqeBase + 0 (u32)
  · rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU32_writeU32_same _ _ _
  -- 2. sqeBase + 4 (u32)
  · rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU32_writeU32_same _ _ _
  -- 3. sqeBase + 8 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 4. sqeBase + 16 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 5. sqeBase + 24 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 6. sqeBase + 32 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 7. sqeBase + 40 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 8. sqeBase + 48 (u32)
  · rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU32_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU32_writeU32_same _ _ _
  -- 9. sqeBase + 52 (u32)
  · rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU32_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU32_writeU32_same _ _ _
  -- 10. sqeBase + 56 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_same_base hnb (by omega) (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 11. n + 8 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_add_disjoint _ n 40 8 _ (by omega) (by omega)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 12. n + 40 (u64)
  · rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    rw [readU64_writeU64_outside _ _ _ _ (fun k hk => not_inRange_nvme_vs_io hl (by omega) (by omega) hk)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 13. io + 40 (u64)
  · rw [readU64_writeU64_add_disjoint _ io 48 40 _ (by omega) (by omega)]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  -- 14. io + 48 (u64)
  · exact NobleMemSem.readU64_writeU64_same _ _ _

/-- Exact readout of all 14 written words (64-byte SQE + header `sq_tail`/`submitted` +
`io+40`/`io+48`) after `expectedAcceptMem` under `NvmeIoLayout n io`. -/
theorem expectedAcceptMem_fields (m : Mem) (n io : BitVec 64) (hl : NvmeIoLayout n io) :
    let m'      := expectedAcceptMem m n io
    let opcode  := readU64 m io
    let nsid    := readU64 m (io + 8#64)
    let slba    := readU64 m (io + 16#64)
    let nlb     := readU64 m (io + 24#64)
    let prp1    := readU64 m (io + 32#64)
    let sq_tail := readU64 m (n + 8#64)
    let sub0    := readU64 m (n + 40#64)
    let sqeBase := n + 64#64 + 64#64 * (sq_tail &&& 15#64)
    let cid     := sub0 &&& 0xFFFF#64
    let cdw0    := (cid <<< 16) ||| opcode
    let newTail := (sq_tail + 1#64) &&& 15#64
    readU32 m' sqeBase            = BitVec.extractLsb' 0 32 cdw0 ∧
    readU32 m' (sqeBase + 4#64)   = BitVec.extractLsb' 0 32 nsid ∧
    readU64 m' (sqeBase + 8#64)   = 0#64 ∧
    readU64 m' (sqeBase + 16#64)  = 0#64 ∧
    readU64 m' (sqeBase + 24#64)  = prp1 ∧
    readU64 m' (sqeBase + 32#64)  = 0#64 ∧
    readU64 m' (sqeBase + 40#64)  = slba ∧
    readU32 m' (sqeBase + 48#64)  = BitVec.extractLsb' 0 32 (nlb - 1#64) ∧
    readU32 m' (sqeBase + 52#64)  = 0#32 ∧
    readU64 m' (sqeBase + 56#64)  = 0#64 ∧
    readU64 m' (n + 8#64)         = newTail ∧
    readU64 m' (n + 40#64)        = sub0 + 1#64 ∧
    readU64 m' (io + 40#64)       = cid ∧
    readU64 m' (io + 48#64)       = newTail := by
  have hslot_le : (readU64 m (n + 8#64) &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  let sOff : Nat := 64 + 64 * (readU64 m (n + 8#64) &&& 15#64).toNat
  have hsLo : 64 ≤ sOff := by omega
  have hsHi : sOff + 64 ≤ 1088 := by omega
  have hsqeBase_eq : n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64) = n + BitVec.ofNat 64 sOff := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hnb := hl.1
    omega
  have hshift : ∀ d : Nat, d < 64 → n + BitVec.ofNat 64 sOff + BitVec.ofNat 64 d = n + BitVec.ofNat 64 (sOff + d) := by
    intro d hd
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hnb := hl.1
    omega
  unfold expectedAcceptMem
  dsimp only
  rw [hsqeBase_eq, hshift 4 (by omega), hshift 8 (by omega), hshift 16 (by omega),
      hshift 24 (by omega), hshift 32 (by omega), hshift 40 (by omega),
      hshift 48 (by omega), hshift 52 (by omega), hshift 56 (by omega)]
  exact expectedAcceptMem_fields_aux m n io hl sOff hsLo hsHi
    (((readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16) ||| readU64 m io)
    (readU64 m (io + 8#64))
    (readU64 m (io + 32#64))
    (readU64 m (io + 16#64))
    (readU64 m (io + 24#64) - 1#64)
    ((readU64 m (n + 8#64) + 1#64) &&& 15#64)
    (readU64 m (n + 40#64) + 1#64)
    (readU64 m (n + 40#64) &&& 0xFFFF#64)

/-! ============================================================================
    SECTION 4: O(N) Opaque-Environment Linear Stepper for `evalStoreWorldProg`
    ============================================================================ -/

private def flattenSWGo : StoreWorldStmt → List StoreWorldStmt → List StoreWorldStmt
  | .pair a b, acc => flattenSWGo a (flattenSWGo b acc)
  | s, acc => s :: acc

private def flattenSW (s : StoreWorldStmt) : List StoreWorldStmt :=
  flattenSWGo s []

private def evalSWList (lt : List LinkEntry) : List StoreWorldStmt → SlotEnv → World → SlotEnv × World
  | [], env, w => (env, w)
  | s :: ss, env, w =>
    let r := evalStoreWorldStmt lt s env w
    evalSWList lt ss r.1 r.2

private def evalSWRet (lt : List LinkEntry) (retSlot : Nat) (ss : List StoreWorldStmt)
    (env : SlotEnv) (w : World) : BitVec 64 × Mem :=
  let r := evalSWList lt ss env w
  (r.1 retSlot, r.2.mem)

private theorem evalSWList_flattenSWGo (lt : List LinkEntry) (s : StoreWorldStmt)
    (acc : List StoreWorldStmt) (env : SlotEnv) (w : World) :
    evalSWList lt (flattenSWGo s acc) env w =
    let r := evalStoreWorldStmt lt s env w
    evalSWList lt acc r.1 r.2 := by
  induction s generalizing acc env w with
  | pair a b iha ihb =>
    simp only [flattenSWGo, evalStoreWorldStmt]
    rw [iha, ihb]
  | _ => rfl

private theorem evalStoreWorldProg_eq_evalSWRet (prog : StoreWorldProg) (lt : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalStoreWorldProg prog lt a0 a1 a2 a3 mem =
    evalSWRet lt prog.retSlot (flattenSW prog.body) (initSlotEnv a0 a1 a2 a3) { mem := mem } := by
  unfold evalStoreWorldProg evalSWRet flattenSW
  rw [evalSWList_flattenSWGo]
  rfl

/-- Agreement between a runtime `SlotEnv` and a closed-form target environment on all slots `< bound`. -/
private def EnvAgreeBelow (bound : Nat) (target env : SlotEnv) : Prop :=
  ∀ k : Nat, k < bound → env k = target k

private theorem agree_step_setConst (next : Nat) {lt retSlot bound imm ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hn : next = bound + 1)
    (ht : target bound = imm)
    (h : ∀ env' : SlotEnv, EnvAgreeBelow next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.setConst bound imm :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env bound imm)
  intro k hk
  by_cases heq : k = bound
  · subst heq; simp [updateSlot, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem agree_step_binOp (next : Nat) {lt retSlot op bound l r ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hn : next = bound + 1)
    (hl : l < bound) (hr : r < bound)
    (ht : target bound = evalScalarBinOp op (target l) (target r))
    (h : ∀ env' : SlotEnv, EnvAgreeBelow next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.binOp op bound l r :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env bound (evalScalarBinOp op (env l) (env r)))
  intro k hk
  by_cases heq : k = bound
  · subst heq; simp [updateSlot, ha l hl, ha r hr, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem agree_step_load_u64 (next : Nat) {lt retSlot rc bound b i ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hn : next = bound + 1)
    (hb : b < bound) (hi : i < bound)
    (ht : target bound = readU64 w.mem (target b + target i))
    (h : ∀ env' : SlotEnv, EnvAgreeBelow next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u64 bound b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env bound (readU64 w.mem (env b + env i)))
  intro k hk
  by_cases heq : k = bound
  · subst heq; simp [updateSlot, ha b hb, ha i hi, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem agree_step_copy (next src : Nat) {lt retSlot bound ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hn : next = bound + 1)
    (hs : src < bound)
    (ht : target bound = target src)
    (h : ∀ env' : SlotEnv, EnvAgreeBelow next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.copy bound src :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env bound (env src))
  intro k hk
  by_cases heq : k = bound
  · subst heq; simp [updateSlot, ha src hs, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem agree_step_store_u32 {lt retSlot rc bound b i v ss target env w mNext rhs}
    (ha : EnvAgreeBelow bound target env)
    (hb : b < bound) (hi : i < bound) (hv : v < bound)
    (hm : writeU32 w.mem (target b + target i) (BitVec.extractLsb' 0 32 (target v)) = mNext)
    (h : evalSWRet lt retSlot ss env { mem := mNext } = rhs) :
    evalSWRet lt retSlot (.store rc .u32 b i v :: ss) env w = rhs := by
  unfold evalSWRet evalSWList evalStoreWorldStmt
  simp only [writeStoreWidth, ha b hb, ha i hi, ha v hv, hm]
  exact h

private theorem agree_step_store_u64 {lt retSlot rc bound b i v ss target env w mNext rhs}
    (ha : EnvAgreeBelow bound target env)
    (hb : b < bound) (hi : i < bound) (hv : v < bound)
    (hm : writeU64 w.mem (target b + target i) (target v) = mNext)
    (h : evalSWRet lt retSlot ss env { mem := mNext } = rhs) :
    evalSWRet lt retSlot (.store rc .u64 b i v :: ss) env w = rhs := by
  unfold evalSWRet evalSWList evalStoreWorldStmt
  simp only [writeStoreWidth, ha b hb, ha i hi, ha v hv, hm]
  exact h

private theorem agree_step_ifNz_true {lt retSlot bound c t e ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hc : c < bound)
    (htrue : (target c != 0#64) = true)
    (h : evalSWRet lt retSlot (flattenSWGo t ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, htrue, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem agree_step_ifNz_false {lt retSlot bound c t e ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hc : c < bound)
    (hfalse : (target c != 0#64) = false)
    (h : evalSWRet lt retSlot (flattenSWGo e ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, hfalse, Bool.false_eq_true, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem agree_copy_ret_done {lt bound src target env w}
    (ha : EnvAgreeBelow bound target env) (hs : src < bound) :
    evalSWRet lt 50 [.copy 50 src] env w = (target src, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, ha src hs]

/-- Split-range agreement for the `POLL_NVME_CQ` branch (`k < 52` plus `88 ≤ k < hi`). -/
private def EnvAgreePoll (hi : Nat) (target env : SlotEnv) : Prop :=
  ∀ k : Nat, (k < 52 ∨ (88 ≤ k ∧ k < hi)) → env k = target k

private theorem poll_step_binOp (next : Nat) {lt retSlot op hi l r ss target env w rhs}
    (ha : EnvAgreePoll hi target env) (hn : next = hi + 1)
    (hhi : 88 ≤ hi)
    (hl : l < 52 ∨ (88 ≤ l ∧ l < hi))
    (hr : r < 52 ∨ (88 ≤ r ∧ r < hi))
    (ht : target hi = evalScalarBinOp op (target l) (target r))
    (h : ∀ env' : SlotEnv, EnvAgreePoll next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.binOp op hi l r :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (evalScalarBinOp op (env l) (env r)))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha l hl, ha r hr, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem poll_step_load_u64 (next : Nat) {lt retSlot rc hi b i ss target env w rhs}
    (ha : EnvAgreePoll hi target env) (hn : next = hi + 1)
    (hhi : 88 ≤ hi)
    (hb : b < 52 ∨ (88 ≤ b ∧ b < hi))
    (hi' : i < 52 ∨ (88 ≤ i ∧ i < hi))
    (ht : target hi = readU64 w.mem (target b + target i))
    (h : ∀ env' : SlotEnv, EnvAgreePoll next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u64 hi b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (readU64 w.mem (env b + env i)))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha b hb, ha i hi', ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem poll_step_load_u16 (next : Nat) {lt retSlot rc hi b i ss target env w rhs}
    (ha : EnvAgreePoll hi target env) (hn : next = hi + 1)
    (hhi : 88 ≤ hi)
    (hb : b < 52 ∨ (88 ≤ b ∧ b < hi))
    (hi' : i < 52 ∨ (88 ≤ i ∧ i < hi))
    (ht : target hi = BitVec.zeroExtend 64 (readU16 w.mem (target b + target i)))
    (h : ∀ env' : SlotEnv, EnvAgreePoll next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u16 hi b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (BitVec.zeroExtend 64 (readU16 w.mem (env b + env i))))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha b hb, ha i hi', ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem poll_step_store_u64 {lt retSlot rc hi b i v ss target env w mNext rhs}
    (ha : EnvAgreePoll hi target env)
    (hb : b < 52 ∨ (88 ≤ b ∧ b < hi))
    (hi' : i < 52 ∨ (88 ≤ i ∧ i < hi))
    (hv : v < 52 ∨ (88 ≤ v ∧ v < hi))
    (hm : writeU64 w.mem (target b + target i) (target v) = mNext)
    (h : evalSWRet lt retSlot ss env { mem := mNext } = rhs) :
    evalSWRet lt retSlot (.store rc .u64 b i v :: ss) env w = rhs := by
  unfold evalSWRet evalSWList evalStoreWorldStmt
  simp only [writeStoreWidth, ha b hb, ha i hi', ha v hv, hm]
  exact h

private theorem poll_step_ifNz_true {lt retSlot hi c t e ss target env w rhs}
    (ha : EnvAgreePoll hi target env)
    (hc : c < 52 ∨ (88 ≤ c ∧ c < hi))
    (htrue : (target c != 0#64) = true)
    (h : evalSWRet lt retSlot (flattenSWGo t ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, htrue, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem poll_step_ifNz_false {lt retSlot hi c t e ss target env w rhs}
    (ha : EnvAgreePoll hi target env)
    (hc : c < 52 ∨ (88 ≤ c ∧ c < hi))
    (hfalse : (target c != 0#64) = false)
    (h : evalSWRet lt retSlot (flattenSWGo e ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, hfalse, Bool.false_eq_true, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem poll_copy_ret_done {lt hi src target env w}
    (ha : EnvAgreePoll hi target env)
    (hs : src < 52 ∨ (88 ≤ src ∧ src < hi)) :
    evalSWRet lt 50 [.copy 50 src] env w = (target src, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, ha src hs]

private theorem envAgreeBelow_to_poll {target env} (ha : EnvAgreeBelow 52 target env) :
    EnvAgreePoll 88 target env := fun k hk => by
  rcases hk with hk1 | ⟨hk2, hk3⟩
  · exact ha k hk1
  · omega

-- Goal-first stepping macros: unify conclusion against goal BEFORE discharging `ht`/`hm`,
-- so `b, i, l, r, op, w` are concrete literals and zero `readU64` unfolding ever happens.
local macro "sw_const " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_setConst $n $h; { rfl }; { rfl }; intro _ $h))
local macro "sw_binop " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_binOp $n $h; { rfl }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sw_binop_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_binOp $n $h; { rfl }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "sw_load64 " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sw_load64_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "sw_copy " n:num s:num h:ident : tactic =>
  `(tactic| (apply agree_step_copy $n $s $h; { rfl }; { decide }; { rfl }; intro _ $h))
local macro "sw_store32 " h:ident : tactic =>
  `(tactic| (apply agree_step_store_u32 $h; { decide }; { decide }; { decide }; { rfl }))
local macro "sw_store32_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_store_u32 $h; { decide }; { decide }; { decide }; { exact (by $t) }))
local macro "sw_store64 " h:ident : tactic =>
  `(tactic| (apply agree_step_store_u64 $h; { decide }; { decide }; { decide }; { rfl }))
local macro "sw_store64_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_store_u64 $h; { decide }; { decide }; { decide }; { exact (by $t) }))
local macro "sw_if_t " h:ident : tactic =>
  `(tactic| (apply agree_step_ifNz_true $h; { decide }; { rfl }))
local macro "sw_if_t_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_ifNz_true $h; { decide }; { exact (by $t) }))
local macro "sw_if_f " h:ident : tactic =>
  `(tactic| (apply agree_step_ifNz_false $h; { decide }; { rfl }))
local macro "sw_if_f_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_ifNz_false $h; { decide }; { exact (by $t) }))

local macro "pl_binop " n:num h:ident : tactic =>
  `(tactic| (apply poll_step_binOp $n $h; { rfl }; { decide }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "pl_binop_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply poll_step_binOp $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "pl_load64 " n:num h:ident : tactic =>
  `(tactic| (apply poll_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "pl_load64_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply poll_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "pl_load16_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply poll_step_load_u16 $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "pl_store64 " h:ident : tactic =>
  `(tactic| (apply poll_step_store_u64 $h; { decide }; { decide }; { decide }; { rfl }))
local macro "pl_if_t " h:ident : tactic =>
  `(tactic| (apply poll_step_ifNz_true $h; { decide }; { rfl }))
local macro "pl_if_t_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply poll_step_ifNz_true $h; { decide }; { exact (by $t) }))
local macro "pl_if_f_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply poll_step_ifNz_false $h; { decide }; { exact (by $t) }))

/-! ============================================================================
    SECTION 5: Closed-Form Slot Valuation & Modular Prefix/Branch Reductions
    ============================================================================ -/

/-- Closed-form slot valuation covering the shared prefix (`0..50`), the `OP_SUBMIT`
branch (`51..87`), and the `OP_POLL_CQ` branch (`88..105`). -/
private def nvmeSlotVal (n io op arg : BitVec 64) (m : Mem) : Nat → BitVec 64
  | 0  => n
  | 1  => io
  | 2  => op
  | 3  => arg
  | 4  => 0#64
  | 5  => 1#64
  | 6  => 2#64
  | 7  => 4#64
  | 8  => 6#64
  | 9  => 8#64
  | 10 => 15#64
  | 11 => 16#64
  | 12 => 24#64
  | 13 => 32#64
  | 14 => 40#64
  | 15 => 48#64
  | 16 => 4095#64
  | 17 => 0xFFFF#64
  | 18 => 0xFFFE#64
  | 19 => 0x3C0#64
  | 20 => 0xF0#64
  | 21 => 0xffffffffffffffa1#64
  | 22 => 0xffffffffffffffa0#64
  | 23 => 0xffffffffffffff9f#64
  | 24 => 64#64
  | 25 => n + 64#64
  | 26 => 68#64
  | 27 => n + 68#64
  | 28 => 72#64
  | 29 => n + 72#64
  | 30 => 80#64
  | 31 => n + 80#64
  | 32 => 88#64
  | 33 => n + 88#64
  | 34 => 96#64
  | 35 => n + 96#64
  | 36 => 104#64
  | 37 => n + 104#64
  | 38 => 112#64
  | 39 => n + 112#64
  | 40 => 116#64
  | 41 => n + 116#64
  | 42 => 120#64
  | 43 => n + 120#64
  | 44 => 1100#64
  | 45 => n + 1100#64
  | 46 => 1102#64
  | 47 => n + 1102#64
  | 48 => 16#64
  | 49 => 1#64
  | 50 => 0xffffffffffffffa1#64
  -- OP_SUBMIT slots (51..87)
  | 51 => if op == 1#64 then 1#64 else 0#64
  | 52 => readU64 m io
  | 53 => readU64 m (io + 8#64)
  | 54 => readU64 m (io + 16#64)
  | 55 => readU64 m (io + 24#64)
  | 56 => readU64 m (io + 32#64)
  | 57 => readU64 m (n + 32#64)
  | 58 => 1#64
  | 59 => 1#64
  | 60 => 0#64
  | 61 => 1#64
  | 62 => 1#64
  | 63 => 1#64
  | 64 => 1#64
  | 65 => readU64 m (n + 32#64) - readU64 m (io + 16#64)
  | 66 => 1#64
  | 67 => 1#64
  | 68 => 1#64
  | 69 => 1#64
  | 70 => 1#64
  | 71 => 1#64
  | 72 => 1#64
  | 73 => readU64 m (n + 40#64)
  | 74 => readU64 m (n + 48#64)
  | 75 => readU64 m (n + 40#64) - readU64 m (n + 48#64)
  | 76 => if BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 then 1#64 else 0#64
  | 77 => readU64 m (n + 8#64)
  | 78 => readU64 m (n + 8#64) &&& 15#64
  | 79 => (readU64 m (n + 8#64) &&& 15#64) <<< 6
  | 80 => 64#64 * (readU64 m (n + 8#64) &&& 15#64)
  | 81 => readU64 m (n + 40#64) &&& 0xFFFF#64
  | 82 => (readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16
  | 83 => ((readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16) ||| readU64 m io
  | 84 => readU64 m (io + 24#64) - 1#64
  | 85 => readU64 m (n + 8#64) + 1#64
  | 86 => (readU64 m (n + 8#64) + 1#64) &&& 15#64
  | 87 => readU64 m (n + 40#64) + 1#64
  -- OP_POLL_CQ slots (88..105)
  | 88 => if op == 2#64 then 1#64 else 0#64
  | 89 => readU64 m (n + 16#64)
  | 90 => readU64 m (n + 24#64)
  | 91 => readU64 m (n + 16#64) &&& 15#64
  | 92 => (readU64 m (n + 16#64) &&& 15#64) <<< 4
  | 93 => 16#64 * (readU64 m (n + 16#64) &&& 15#64)
  | 94 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 12#64))
  | 95 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64))
  | 96 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) &&& 1#64
  | 97 => if (BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) &&& 1#64) ==
             readU64 m (n + 24#64) then 1#64 else 0#64
  | 98 => readU64 m (n + 16#64) + 1#64
  | 99 => (readU64 m (n + 16#64) + 1#64) &&& 15#64
  | 100 => if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64
  | 101 => readU64 m (n + 24#64) ^^^ (if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64)
  | 102 => readU64 m (n + 48#64)
  | 103 => readU64 m (n + 48#64) + 1#64
  | 104 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) &&& 0xFFFE#64
  | 105 => if (BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) &&& 0xFFFE#64) == 0#64 then 1#64 else 0#64
  | _  => 0#64

/-- Shallow 1-level AST projections (avoids Lean 4 deep nested-match splitter blowup). -/
private def swSnd : StoreWorldStmt → StoreWorldStmt
  | .pair _ b => b
  | _ => .nop

private def swThen : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ t _ => t
  | _ => .nop

private def swElse : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ _ e => e
  | _ => .nop

/-- Shared dispatch body after `if %q_ok` (`qsize == 16`). -/
private def nvmeDispatchBody : StoreWorldStmt :=
  swThen (swSnd (swSnd (swSnd (swSnd (swSnd (swSnd osNvmeQueueSwProg.body))))))

/-- Shared prefix lemma: evaluates slots `4..50` and enters `if %q_ok` once `Qsize16 m n` holds.
Factored once so all 4 branch proofs stay shallow and well within the 8 MiB `nanoda_bin` stack. -/
private theorem eval_nvme_prefix (n io op arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : Qsize16 m n)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 51 (nvmeSlotVal n io op arg m) env →
      evalSWRet [] 50 (flattenSW nvmeDispatchBody) env { mem := m } = rhs) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io op arg m = rhs := by
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [osNvmeQueueSwProg, flattenSW, flattenSWGo]
  have ha : EnvAgreeBelow 4 (nvmeSlotVal n io op arg m) (initSlotEnv n io op arg) := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => omega
  sw_const 5 ha; sw_const 6 ha; sw_const 7 ha; sw_const 8 ha; sw_const 9 ha
  sw_const 10 ha; sw_const 11 ha; sw_const 12 ha; sw_const 13 ha; sw_const 14 ha
  sw_const 15 ha; sw_const 16 ha; sw_const 17 ha; sw_const 18 ha; sw_const 19 ha
  sw_const 20 ha; sw_const 21 ha; sw_const 22 ha; sw_const 23 ha; sw_const 24 ha
  sw_const 25 ha
  sw_binop 26 ha; sw_const 27 ha; sw_binop 28 ha; sw_const 29 ha
  sw_binop 30 ha; sw_const 31 ha; sw_binop 32 ha; sw_const 33 ha
  sw_binop 34 ha; sw_const 35 ha; sw_binop 36 ha; sw_const 37 ha
  sw_binop 38 ha; sw_const 39 ha; sw_binop 40 ha; sw_const 41 ha
  sw_binop 42 ha; sw_const 43 ha; sw_binop 44 ha; sw_const 45 ha
  sw_binop 46 ha; sw_const 47 ha; sw_binop 48 ha
  sw_load64_by 49 ha => simp only [nvmeSlotVal, BitVec.add_zero]; exact hq.symm
  sw_binop 50 ha
  sw_copy 51 21 ha
  sw_if_t ha
  exact hcont _ ha

/-- Shared `OP_SUBMIT` validity + inflight-check lemma (`slots 51..76`), arriving directly at
`if %has_space { accept } else { %rc = -97 }`. -/
private def nvmeSubmitCreditIf : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swThen (swSnd (swSnd (swSnd (swSnd (swSnd (swThen (swSnd nvmeDispatchBody))))))))))

private theorem eval_nvme_submit_to_credit_if (n io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : Qsize16 m n)
    (hv : ValidSubmit m n io)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 77 (nvmeSlotVal n io 1#64 arg m) env →
      evalSWRet [] 50 [nvmeSubmitCreditIf] env { mem := m } = rhs) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io 1#64 arg m = rhs := by
  rcases hv with ⟨hop, hnsid, hprp, hnlb1, hnlb8, hslba, hrem⟩
  apply eval_nvme_prefix n io 1#64 arg m rhs hq
  intro _ ha
  dsimp only [nvmeDispatchBody, swSnd, swThen, swElse, osNvmeQueueSwProg, flattenSW, flattenSWGo]
  sw_binop 52 ha
  sw_if_t ha
  dsimp only [flattenSWGo]
  sw_load64_by 53 ha => simp only [nvmeSlotVal, BitVec.add_zero]
  sw_load64 54 ha
  sw_load64 55 ha
  sw_load64 56 ha
  sw_load64 57 ha
  sw_load64 58 ha
  sw_binop_by 59 ha =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    have hule : BitVec.ule (readU64 m io) 2#64 = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      exact hop
    rw [hule]; rfl
  sw_binop_by 60 ha => simp only [nvmeSlotVal, evalScalarBinOp, hnsid, beq_self_eq_true, ↓reduceIte]
  sw_binop_by 61 ha => simp only [nvmeSlotVal, evalScalarBinOp, hprp]
  sw_binop 62 ha
  sw_binop_by 63 ha =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    have hule : BitVec.ule 1#64 (readU64 m (io + 24#64)) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      exact hnlb1
    rw [hule]; rfl
  sw_binop_by 64 ha =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    have hule : BitVec.ule (readU64 m (io + 24#64)) 8#64 = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      exact hnlb8
    rw [hule]; rfl
  sw_binop_by 65 ha =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    have hule : BitVec.ule (readU64 m (io + 16#64)) (readU64 m (n + 32#64)) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      exact hslba
    rw [hule]; rfl
  sw_binop 66 ha
  sw_binop_by 67 ha =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    have hule : BitVec.ule (readU64 m (io + 24#64)) (readU64 m (n + 32#64) - readU64 m (io + 16#64)) = true := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub]
      have hm := (readU64 m (n + 32#64)).isLt
      have hs := (readU64 m (io + 16#64)).isLt
      have hsub : (2 ^ 64 - (readU64 m (io + 16#64)).toNat + (readU64 m (n + 32#64)).toNat) % 2 ^ 64 =
          (readU64 m (n + 32#64)).toNat - (readU64 m (io + 16#64)).toNat := by omega
      rw [hsub]
      exact hrem
    rw [hule]; rfl
  sw_binop_by 68 ha => simp only [nvmeSlotVal, evalScalarBinOp]; decide
  sw_binop_by 69 ha => simp only [nvmeSlotVal, evalScalarBinOp]; decide
  sw_binop_by 70 ha => simp only [nvmeSlotVal, evalScalarBinOp]; decide
  sw_binop_by 71 ha => simp only [nvmeSlotVal, evalScalarBinOp]; decide
  sw_binop_by 72 ha => simp only [nvmeSlotVal, evalScalarBinOp]; decide
  sw_binop_by 73 ha => simp only [nvmeSlotVal, evalScalarBinOp]; decide
  sw_if_t ha
  dsimp only [flattenSWGo]
  sw_load64 74 ha
  sw_load64 75 ha
  sw_binop 76 ha
  sw_binop 77 ha
  exact hcont _ ha

/-- Shared `OP_POLL_CQ` setup lemma (`slots 51, 88..97`), arriving directly at
`if %phase_ok { consume_cqe } else { %rc = 1 }`. -/
private def nvmePollPhaseIf : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swSnd (swThen (swSnd (swElse (swSnd nvmeDispatchBody)))))))

private theorem eval_nvme_poll_to_phase_if (n io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : Qsize16 m n)
    (hcont : ∀ env : SlotEnv, EnvAgreePoll 98 (nvmeSlotVal n io 2#64 arg m) env →
      evalSWRet [] 50 [nvmePollPhaseIf] env { mem := m } = rhs) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io 2#64 arg m = rhs := by
  apply eval_nvme_prefix n io 2#64 arg m rhs hq
  intro _ ha
  dsimp only [nvmeDispatchBody, swSnd, swThen, swElse, osNvmeQueueSwProg, flattenSW, flattenSWGo]
  sw_binop 52 ha
  sw_if_f ha
  dsimp only [flattenSWGo]
  have hp := envAgreeBelow_to_poll ha
  pl_binop 89 hp
  pl_if_t hp
  dsimp only [flattenSWGo]
  pl_load64 90 hp
  pl_load64 91 hp
  pl_binop 92 hp
  pl_binop 93 hp
  pl_binop_by 94 hp =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    exact (bv64_cq_off_eq (readU64 m (n + 16#64))).symm
  pl_load16_by 95 hp =>
    simp only [nvmeSlotVal]
    rw [bv64_addr_shift n 1088#64 12#64 1100#64 (16#64 * (readU64 m (n + 16#64) &&& 15#64))]
  pl_load16_by 96 hp =>
    simp only [nvmeSlotVal]
    rw [bv64_addr_shift n 1088#64 14#64 1102#64 (16#64 * (readU64 m (n + 16#64) &&& 15#64))]
  pl_binop 97 hp
  pl_binop 98 hp
  exact hcont _ hp

/-! ============================================================================
    SECTION 6: The 4 Frozen Exact Source Theorems Directly on `evalStoreWorldProg`
    ============================================================================ -/

/-- **Source Theorem 1 (`nvme_submit_full_exact`)**:
Under `NvmeIoLayout`, `Qsize16`, `ValidSubmit`, and `FullByWrappingDifference`
(`submitted - completed ≥ 16` mod `2^64`), `evalStoreWorldProg osNvmeQueueSwProg` on
`op = 1` returns `-97` (`ERR_NVME_SQ_FULL`) and leaves memory `m` bit-for-bit unchanged. -/
theorem nvme_submit_full_exact (n io arg : BitVec 64) (m : Mem)
    (hlayout : NvmeIoLayout n io)
    (hq : Qsize16 m n)
    (hv : ValidSubmit m n io)
    (hf : FullByWrappingDifference m n) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io 1#64 arg m =
      (BitVec.ofInt 64 (-97), m) := by
  let _ := hlayout
  apply eval_nvme_submit_to_credit_if n io arg m (BitVec.ofInt 64 (-97), m) hq hv
  intro _ ha
  dsimp only [nvmeSubmitCreditIf, nvmeDispatchBody, swSnd, swThen, swElse, osNvmeQueueSwProg]
  have hfalse : (nvmeSlotVal n io 1#64 arg m 76 != 0#64) = false := by
    unfold FullByWrappingDifference at hf
    simp only [nvmeSlotVal]
    have hult : BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]
      have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      omega
    rw [hult]; rfl
  sw_if_f_by ha => exact hfalse
  dsimp only [flattenSWGo]
  exact agree_copy_ret_done ha (by decide)

/-- **Source Theorem 2 (`nvme_submit_accept_exact`)**:
Under `NvmeIoLayout`, `Qsize16`, `ValidSubmit`, and `¬ FullByWrappingDifference`
(`submitted - completed < 16` mod `2^64`), `evalStoreWorldProg osNvmeQueueSwProg` on
`op = 1` returns `0` and produces the exact post-memory `expectedAcceptMem m n io`
(64-byte SQE at `n + 64 + 64 * (tail &&& 15)`, `cid = submitted &&& 0xffff` in CDW0
and `io + 40`, `(tail + 1) &&& 15` at `n + 8` and `io + 48`, `submitted + 1` mod `2^64`
at `n + 40`, and equality everywhere else). -/
theorem nvme_submit_accept_exact (n io arg : BitVec 64) (m : Mem)
    (hlayout : NvmeIoLayout n io)
    (hq : Qsize16 m n)
    (hv : ValidSubmit m n io)
    (hnotfull : ¬ FullByWrappingDifference m n) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io 1#64 arg m =
      (0#64, expectedAcceptMem m n io) := by
  let _ := hlayout
  apply eval_nvme_submit_to_credit_if n io arg m (0#64, expectedAcceptMem m n io) hq hv
  intro _ ha
  dsimp only [nvmeSubmitCreditIf, nvmeDispatchBody, swSnd, swThen, swElse, osNvmeQueueSwProg]
  have htrue : (nvmeSlotVal n io 1#64 arg m 76 != 0#64) = true := by
    unfold FullByWrappingDifference at hnotfull
    simp only [nvmeSlotVal]
    have hult : BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]
      have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      omega
    rw [hult]; rfl
  sw_if_t_by ha => exact htrue
  dsimp only [flattenSWGo]
  -- Slots 77..84
  sw_load64 78 ha
  sw_binop 79 ha
  sw_binop 80 ha
  sw_binop_by 81 ha =>
    simp only [nvmeSlotVal, evalScalarBinOp]
    exact (bv64_sq_off_eq (readU64 m (n + 8#64))).symm
  sw_binop 82 ha
  sw_binop 83 ha
  sw_binop 84 ha
  sw_binop 85 ha
  -- 10 SQE stores + 4 header/IO stores matching `expectedAcceptMem` step-for-step
  unfold expectedAcceptMem
  let sqOff := 64#64 * (readU64 m (n + 8#64) &&& 15#64)
  sw_store32 ha
  sw_store32_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 4#64 68#64 sqOff]
  sw_store64_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 8#64 72#64 sqOff]
  sw_store64_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 16#64 80#64 sqOff]
  sw_store64_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 24#64 88#64 sqOff]
  sw_store64_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 32#64 96#64 sqOff]
  sw_store64_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 40#64 104#64 sqOff]
  sw_store32_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 48#64 112#64 sqOff]
  sw_store32_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 52#64 116#64 sqOff]
  sw_store64_by ha => simp only [nvmeSlotVal]; rw [bv64_addr_shift n 64#64 56#64 120#64 sqOff]
  -- Slots 85, 86, store sq_tail, slot 87, store submitted, store io+40, store io+48, ret 0
  sw_binop 86 ha
  sw_binop 87 ha
  sw_store64 ha
  sw_binop 88 ha
  sw_store64 ha
  sw_store64 ha
  sw_store64 ha
  exact agree_copy_ret_done ha (by decide)

/-- **Source Theorem 3 (`nvme_poll_error_cqe_exact`)**:
Under `NvmeIoLayout`, `Qsize16`, `PhaseMatches`, and `ErrorStatusNonzero`
(`status &&& 0xfffe ≠ 0`), `evalStoreWorldProg osNvmeQueueSwProg` on `op = 2` returns
`-96` (`ERR_NVME_IO_STATUS`) and produces the exact post-memory `expectedErrorCqeMem m n io`
(advances masked `cq_head`, XORs `cq_phase` on `15 → 0` wrap, increments `completed`
mod `2^64`, writes `cid / new_head / new_phase` to `io + 32 / +40 / +48`, and equality
everywhere else). -/
theorem nvme_poll_error_cqe_exact (n io arg : BitVec 64) (m : Mem)
    (hlayout : NvmeIoLayout n io)
    (hq : Qsize16 m n)
    (hph : PhaseMatches m n)
    (herr : ErrorStatusNonzero m n) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io 2#64 arg m =
      (BitVec.ofInt 64 (-96), expectedErrorCqeMem m n io) := by
  let _ := hlayout
  apply eval_nvme_poll_to_phase_if n io arg m (BitVec.ofInt 64 (-96), expectedErrorCqeMem m n io) hq
  intro _ hp
  dsimp only [nvmePollPhaseIf, nvmeDispatchBody, swSnd, swThen, swElse, osNvmeQueueSwProg]
  have hphTrue : (nvmeSlotVal n io 2#64 arg m 97 != 0#64) = true := by
    unfold PhaseMatches at hph
    simp only [nvmeSlotVal, hph, beq_self_eq_true, ↓reduceIte]
    rfl
  pl_if_t_by hp => exact hphTrue
  dsimp only [flattenSWGo]
  -- Slots 98..101 + stores to cq_head (`n+16`) and cq_phase (`n+24`)
  pl_binop 99 hp
  pl_binop 100 hp
  pl_binop 101 hp
  pl_binop 102 hp
  unfold expectedErrorCqeMem
  pl_store64 hp
  pl_store64 hp
  -- Slot 102: load `completed` at `n + 48`, unaffected by writes at `n + 16` and `n + 24`!
  pl_load64_by 103 hp =>
    simp only [nvmeSlotVal]
    rw [readU64_writeU64_add_disjoint _ n 24 48 _ (by omega) (by omega)]
    rw [readU64_writeU64_add_disjoint _ n 16 48 _ (by omega) (by omega)]
  -- Slot 103 + stores to `n + 48`, `io + 32`, `io + 40`, `io + 48`
  pl_binop 104 hp
  pl_store64 hp
  pl_store64 hp
  pl_store64 hp
  pl_store64 hp
  -- Slots 104..105: `sf = c_stat &&& 0xFFFE ≠ 0` -> `sf_ok = 0` -> returns `-96`
  pl_binop 105 hp
  pl_binop 106 hp
  have hsfFalse : (nvmeSlotVal n io 2#64 arg m 105 != 0#64) = false := by
    unfold ErrorStatusNonzero at herr
    simp only [nvmeSlotVal, beq_false_of_ne herr, Bool.false_eq_true, ↓reduceIte]
    rfl
  pl_if_f_by hp => exact hsfFalse
  dsimp only [flattenSWGo]
  exact poll_copy_ret_done hp (by decide)

/-- **Source Theorem 4 (`nvme_poll_stale_cqe_exact`)**:
Under `NvmeIoLayout`, `Qsize16`, and `¬ PhaseMatches`, `evalStoreWorldProg osNvmeQueueSwProg`
on `op = 2` returns `1` (`NVME_NO_CQE`) and leaves memory `m` bit-for-bit unchanged
(including `%io`). -/
theorem nvme_poll_stale_cqe_exact (n io arg : BitVec 64) (m : Mem)
    (hlayout : NvmeIoLayout n io)
    (hq : Qsize16 m n)
    (hstale : ¬ PhaseMatches m n) :
    evalStoreWorldProg osNvmeQueueSwProg [] n io 2#64 arg m =
      (1#64, m) := by
  let _ := hlayout
  apply eval_nvme_poll_to_phase_if n io arg m (1#64, m) hq
  intro _ hp
  dsimp only [nvmePollPhaseIf, nvmeDispatchBody, swSnd, swThen, swElse, osNvmeQueueSwProg]
  have hphFalse : (nvmeSlotVal n io 2#64 arg m 97 != 0#64) = false := by
    unfold PhaseMatches at hstale
    simp only [nvmeSlotVal, beq_false_of_ne hstale, Bool.false_eq_true, ↓reduceIte]
    rfl
  pl_if_f_by hp => exact hphFalse
  dsimp only [flattenSWGo]
  exact poll_copy_ret_done hp (by decide)

/-! ============================================================================
    SECTION 7: Reflective Byte Validation & Connected End-to-End Release Theorem
               on the Exact `3,433` Final R5-HW PVH ELF Bytes (`0x0020d000`)
    ============================================================================ -/

/-- Reflective validation of the exact `3,433` machine-code bytes from `0x0020d000`
against `osNvmeQueueSwProg` by pure kernel reduction (`rfl`). -/
theorem osNvmeQueue_validate_linked :
    validateStoreWorldLinked osNvmeQueueSwProg [] osNvmeQueueChunks osNvmeQueueChunks = true := rfl

/-- Reflective safety & definite-assignment validation of `osNvmeQueueSwProg` under
`osNvmeQueueEntryPre` by pure kernel reduction (`rfl`). -/
theorem osNvmeQueue_check_safe :
    checkStoreWorldSafe osNvmeQueueSwProg [] osNvmeQueueEntryPre = true := rfl

/-- Exact static stack bound (`856 B = 8 + 848`) of `osNvmeQueueSwProg` by `rfl`. -/
theorem osNvmeQueue_static_stack_bound :
    swStaticStackBound osNvmeQueueSwProg [] = 856 := rfl

/-- Constructive non-vacuity of `osNvmeQueueEntryPre` (`checkSWEntryPreSat_sound`). -/
theorem osNvmeQueue_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      SWEntryPreSat osNvmeQueueEntryPre init writable :=
  checkSWEntryPreSat_sound osNvmeQueueEntryPre rfl

/-- Exact `sw_store_world_pcc_sound` theorem shape directly on `osNvmeQueueSwProg` and
the `3,433` machine-code bytes extracted from `0x0020d000` of the final R5-HW PVH ELF. -/
theorem osNvmeQueue_byte_refinement_sound
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 856 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osNvmeQueueEntryPre init writable) :
    let spec := evalStoreWorldProg osNvmeQueueSwProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked osNvmeQueueChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound osNvmeQueueSwProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  have hstack' : swStaticStackBound osNvmeQueueSwProg ([].map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    exact hstack
  have hsafe := checkStoreWorldSafe_sound osNvmeQueueSwProg [] osNvmeQueueEntryPre
    osNvmeQueue_check_safe init writable hpre
  have hres := validateStoreWorldLinked_sound osNvmeQueueSwProg []
    osNvmeQueueChunks osNvmeQueueChunks
    osNvmeQueue_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [osNvmeQueue_static_stack_bound] at hres
  exact hres

/-- Case selector for the 4 frozen end-to-end NVMe queue behaviors on the final
R5-HW PVH ELF bytes (`0x0020d000`, `3,433 B`). -/
inductive NvmeFrozenCase where
  | submitFull
  | submitAccept
  | pollErrorCqe
  | pollStaleCqe
  deriving DecidableEq, Repr

/-- Independently specified case preconditions on `init : MemAbiInitState`. -/
def NvmeCasePrecond (c : NvmeFrozenCase) (init : MemAbiInitState) : Prop :=
  NvmeIoLayout init.rdi init.rsi ∧
  Qsize16 init.mem0 init.rdi ∧
  match c with
  | .submitFull =>
      init.rdx = 1#64 ∧ ValidSubmit init.mem0 init.rdi init.rsi ∧
      FullByWrappingDifference init.mem0 init.rdi
  | .submitAccept =>
      init.rdx = 1#64 ∧ ValidSubmit init.mem0 init.rdi init.rsi ∧
      ¬ FullByWrappingDifference init.mem0 init.rdi
  | .pollErrorCqe =>
      init.rdx = 2#64 ∧ PhaseMatches init.mem0 init.rdi ∧
      ErrorStatusNonzero init.mem0 init.rdi
  | .pollStaleCqe =>
      init.rdx = 2#64 ∧ ¬ PhaseMatches init.mem0 init.rdi

/-- Exact expected hardware return register `post.rax` for each frozen case. -/
def nvmeExpectedRax : NvmeFrozenCase → BitVec 64
  | .submitFull   => BitVec.ofInt 64 (-97)
  | .submitAccept => 0#64
  | .pollErrorCqe => BitVec.ofInt 64 (-96)
  | .pollStaleCqe => 1#64

/-- Exact expected hardware post-memory `post.mem` for each frozen case. -/
def nvmeExpectedMem (c : NvmeFrozenCase) (m : Mem) (n io : BitVec 64) : Mem :=
  match c with
  | .submitFull   => m
  | .submitAccept => expectedAcceptMem m n io
  | .pollErrorCqe => expectedErrorCqeMem m n io
  | .pollStaleCqe => m

/-- **CONNECTED END-TO-END RELEASE THEOREM (`nvme_final_pvh_bytes_e2e_composed`)**:
Composes ALL 4 frozen source theorems (`nvme_submit_full_exact`, `nvme_submit_accept_exact`,
`nvme_poll_error_cqe_exact`, `nvme_poll_stale_cqe_exact`) directly with
`X86_64StoreWorldSem.validateStoreWorldLinked_sound` on the exact `3,433` machine-code bytes
extracted from `0x0020d000` of the final R5-HW PVH ELF image.

Preserves ABI alignment (`rsp0 % 16 = 8`), static stack bound (`856 B`), `StackMemDisjoint`,
`SWEntryPreSat`, arbitrary `stackMem0`, and universal caller-saved `havoc`, concluding
existence of a halted `ExecStoreWorldLinked` execution with exact case-specific `post.rax`
(`-97`, `0`, `-96`, `1`), pointwise `post.mem`, `memFramePreserved`, callee-saved registers,
return address, and `maxStackUsed ≤ 856`. -/
theorem nvme_final_pvh_bytes_e2e_composed
    (c : NvmeFrozenCase)
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 856 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osNvmeQueueEntryPre init writable)
    (hcase : NvmeCasePrecond c init) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked osNvmeQueueChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound osNvmeQueueSwProg [] init ∧
        post.halted = true ∧
        post.rax = nvmeExpectedRax c ∧
        (∀ addr : BitVec 64, post.mem addr = nvmeExpectedMem c init.mem0 init.rdi init.rsi addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro havoc
  have hbyte := osNvmeQueue_byte_refinement_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hbyte with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  rcases hcase with ⟨hlayout, hq, hbranch⟩
  have hspec :
      evalStoreWorldProg osNvmeQueueSwProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 =
      (nvmeExpectedRax c, nvmeExpectedMem c init.mem0 init.rdi init.rsi) := by
    cases c with
    | submitFull =>
      rcases hbranch with ⟨hop, hv, hf⟩
      rw [hop]
      exact nvme_submit_full_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hv hf
    | submitAccept =>
      rcases hbranch with ⟨hop, hv, hnf⟩
      rw [hop]
      exact nvme_submit_accept_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hv hnf
    | pollErrorCqe =>
      rcases hbranch with ⟨hop, hph, herr⟩
      rw [hop]
      exact nvme_poll_error_cqe_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hph herr
    | pollStaleCqe =>
      rcases hbranch with ⟨hop, hstale⟩
      rw [hop]
      exact nvme_poll_stale_cqe_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hstale
  have hrax' : post.rax = nvmeExpectedRax c := by
    rw [hrax, hspec]
  have hmemPt' : ∀ addr : BitVec 64, post.mem addr = nvmeExpectedMem c init.mem0 init.rdi init.rsi addr := by
    intro addr
    rw [hmemPt addr, hspec]
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax', hmemPt', hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-! ============================================================================
    SECTION 8: Constructive Non-Vacuity Witnesses (All 4 Branches + Wraparound)
    ============================================================================ -/

def witnessNvmeBase : BitVec 64 := 0x100000#64
def witnessIoBase : BitVec 64 := 0x200000#64
def witnessRsp0 : BitVec 64 := 0x300008#64
def witnessStackLimit : Nat := 1024
def witnessRanges : List MemRange := [(witnessNvmeBase, 4096#64), (witnessIoBase, 64#64)]
def witnessZeroMem : Mem := fun _ => 0

def mkWitnessInit (op : BitVec 64) (m : Mem) : MemAbiInitState where
  rdi := witnessNvmeBase
  rsi := witnessIoBase
  rdx := op
  rcx := 0#64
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
  rsp0 := witnessRsp0
  retAddr := 0x400000#64
  zf0 := none
  sf0 := none
  of0 := none
  cf0 := none
  mem0 := m
  readable := witnessRanges

private theorem witness_layout_ok : NvmeIoLayout witnessNvmeBase witnessIoBase := by
  unfold NvmeIoLayout witnessNvmeBase witnessIoBase
  decide

private theorem witness_abi_ok (op : BitVec 64) (m : Mem) :
    (mkWitnessInit op m).rsp0.toNat % 16 = 8 ∧
    856 ≤ witnessStackLimit ∧
    StackMemDisjoint (mkWitnessInit op m).rsp0 witnessStackLimit
      (mkWitnessInit op m).readable witnessRanges ∧
    SWEntryPreSat osNvmeQueueEntryPre (mkWitnessInit op m) witnessRanges := by
  refine ⟨by dsimp only [mkWitnessInit, witnessRsp0]; decide,
          by dsimp only [witnessStackLimit]; decide, ?_, ?_⟩
  · unfold StackMemDisjoint stackRange
    dsimp only [mkWitnessInit, witnessRanges, witnessRsp0, witnessStackLimit, witnessNvmeBase, witnessIoBase]
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · unfold SWEntryPreSat SWEntryPreSatRaw
    dsimp only [osNvmeQueueEntryPre, mkWitnessInit, witnessRanges, witnessNvmeBase, witnessIoBase]
    refine ⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change 4096 < 2 ^ 62 ∧
        spanInRanges witnessNvmeBase 4096#64 witnessRanges ∧
        spanInRanges witnessNvmeBase 4096#64 witnessRanges
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · change 64 < 2 ^ 62 ∧
        spanInRanges witnessIoBase 64#64 witnessRanges ∧
        spanInRanges witnessIoBase 64#64 witnessRanges
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩

/-- Compact flat little-endian memory builder for fast O(1) witness evaluation (zero
nested `writeU8` lambda blowup in Lean kernel and `nanoda_bin` 8 MiB stack). -/
def memOfWords (words : List (BitVec 64 × BitVec 64)) : Mem :=
  fun addr =>
    match words.find? (fun p => BitVec.ult (addr - p.1) 8#64) with
    | some (base, v) => UInt8.ofBitVec (BitVec.extractLsb' (8 * (addr - base).toNat) 8 v)
    | none => 0

/-- Concrete memory for Case 1 (full submit via true 64-bit wrapping `submitted - completed = 16`). -/
def witnessMemFullSubmit : Mem :=
  memOfWords [
    (witnessNvmeBase,          16#64),
    (witnessNvmeBase + 32#64,  2048#64),
    (witnessNvmeBase + 40#64,  5#64),
    (witnessNvmeBase + 48#64,  0xFFFFFFFFFFFFFFF5#64),
    (witnessIoBase,            2#64),
    (witnessIoBase + 8#64,     1#64),
    (witnessIoBase + 16#64,    100#64),
    (witnessIoBase + 24#64,    4#64),
    (witnessIoBase + 32#64,    0x400000#64)
  ]

/-- Concrete memory for Case 2 (accepted submit with SQ tail wraparound `15 → 0` and CID masking). -/
def witnessMemAcceptWrap : Mem :=
  memOfWords [
    (witnessNvmeBase,          16#64),
    (witnessNvmeBase + 8#64,   15#64),
    (witnessNvmeBase + 32#64,  2048#64),
    (witnessNvmeBase + 40#64,  0x10005#64),
    (witnessNvmeBase + 48#64,  0x10000#64),
    (witnessIoBase,            1#64),
    (witnessIoBase + 8#64,     1#64),
    (witnessIoBase + 16#64,    2040#64),
    (witnessIoBase + 24#64,    8#64),
    (witnessIoBase + 32#64,    0x500000#64)
  ]

/-- Concrete memory for Case 3 (phase-valid error CQE at `cq_head = 15` flipping phase `1 → 0`
and wrapping `completed` mod `2^64`).
At `cqe15 + 8 = witnessNvmeBase + 1336`: bytes `+4..+6` (`cqe15 + 12`) hold `CID = 0x0042`,
bytes `+6..+8` (`cqe15 + 14`) hold `STATUS = 0x0503` (phase bit `1`, error SF `0x0502 ≠ 0`). -/
def witnessMemErrorCqeWrap : Mem :=
  memOfWords [
    (witnessNvmeBase,          16#64),
    (witnessNvmeBase + 16#64,  15#64),
    (witnessNvmeBase + 24#64,  1#64),
    (witnessNvmeBase + 48#64,  0xFFFFFFFFFFFFFFFF#64),
    (witnessNvmeBase + 1336#64, 0x0503004200000000#64)
  ]

/-- Concrete memory for Case 4 (stale-phase CQE at `cq_head = 7`, phase bit `0 ≠ 1`). -/
def witnessMemStaleCqe : Mem :=
  memOfWords [
    (witnessNvmeBase,          16#64),
    (witnessNvmeBase + 16#64,  7#64),
    (witnessNvmeBase + 24#64,  1#64)
  ]

/-- Constructive non-vacuity witness 1: full submit (`submitted = 5, completed = 2^64 - 11`,
wrapping difference `16`) satisfies ALL source AND release-theorem hypotheses simultaneously. -/
theorem nvme_witness_full_submit :
    let init := mkWitnessInit 1#64 witnessMemFullSubmit
    init.rsp0.toNat % 16 = 8 ∧
    856 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osNvmeQueueEntryPre init witnessRanges ∧
    NvmeCasePrecond .submitFull init := by
  rcases witness_abi_ok 1#64 witnessMemFullSubmit with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, ?_, rfl, ?_, ?_⟩
  · unfold Qsize16; decide
  · unfold ValidSubmit
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · unfold FullByWrappingDifference; decide

/-- Constructive non-vacuity witness 2: accepted submit with SQ tail wraparound `15 → 0`
and CID masking (`0x10005 &&& 0xFFFF = 5`) satisfies ALL source AND release-theorem hypotheses,
and its post-memory `expectedAcceptMem` wraps `sq_tail` to `0`, advances `submitted` to `0x10006`,
and writes `cid = 5` / `new_tail = 0` to `io + 40` / `io + 48`. -/
theorem nvme_witness_accept_wraparound :
    let init := mkWitnessInit 1#64 witnessMemAcceptWrap
    let mPost := expectedAcceptMem witnessMemAcceptWrap witnessNvmeBase witnessIoBase
    init.rsp0.toNat % 16 = 8 ∧
    856 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osNvmeQueueEntryPre init witnessRanges ∧
    NvmeCasePrecond .submitAccept init ∧
    readU64 witnessMemAcceptWrap (witnessNvmeBase + 8#64) = 15#64 ∧
    readU64 mPost (witnessNvmeBase + 8#64) = 0#64 ∧
    readU64 mPost (witnessNvmeBase + 40#64) = 0x10006#64 ∧
    readU64 mPost (witnessIoBase + 40#64) = 5#64 ∧
    readU64 mPost (witnessIoBase + 48#64) = 0#64 := by
  rcases witness_abi_ok 1#64 witnessMemAcceptWrap with ⟨h1, h2, h3, h4⟩
  rcases expectedAcceptMem_fields witnessMemAcceptWrap witnessNvmeBase witnessIoBase witness_layout_ok with
    ⟨_, _, _, _, _, _, _, _, _, _, htail, hsub, hcid, hiotail⟩
  refine ⟨h1, h2, h3, h4, ⟨witness_layout_ok, ?_, rfl, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_⟩
  · unfold Qsize16; decide
  · unfold ValidSubmit
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · unfold FullByWrappingDifference; decide
  · rw [htail]; decide
  · rw [hsub]; decide
  · rw [hcid]; decide
  · rw [hiotail]; decide

/-- Constructive non-vacuity witness 3: phase-valid error CQE at `cq_head = 15` wrapping
`15 → 0` and flipping `cq_phase` `1 → 0` satisfies ALL source AND release-theorem hypotheses. -/
theorem nvme_witness_error_cqe_wraparound :
    let init := mkWitnessInit 2#64 witnessMemErrorCqeWrap
    init.rsp0.toNat % 16 = 8 ∧
    856 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osNvmeQueueEntryPre init witnessRanges ∧
    NvmeCasePrecond .pollErrorCqe init ∧
    readU64 witnessMemErrorCqeWrap (witnessNvmeBase + 16#64) = 15#64 ∧
    readU64 witnessMemErrorCqeWrap (witnessNvmeBase + 24#64) = 1#64 ∧
    readU64 (expectedErrorCqeMem witnessMemErrorCqeWrap witnessNvmeBase witnessIoBase) (witnessNvmeBase + 16#64) = 0#64 ∧
    readU64 (expectedErrorCqeMem witnessMemErrorCqeWrap witnessNvmeBase witnessIoBase) (witnessNvmeBase + 24#64) = 0#64 := by
  rcases witness_abi_ok 2#64 witnessMemErrorCqeWrap with ⟨h1, h2, h3, h4⟩
  have hfields := expectedErrorCqeMem_fields witnessMemErrorCqeWrap witnessNvmeBase witnessIoBase witness_layout_ok
  refine ⟨h1, h2, h3, h4, ⟨witness_layout_ok, ?_, rfl, ?_, ?_⟩, by decide, by decide, ?_, ?_⟩
  · unfold Qsize16; decide
  · unfold PhaseMatches; decide
  · unfold ErrorStatusNonzero; decide
  · rw [hfields.1]; decide
  · rw [hfields.2.1]; decide

/-- Constructive non-vacuity witness 4: stale-phase CQE (`phase bit 0 ≠ cq_phase 1`)
satisfies ALL source AND release-theorem hypotheses simultaneously. -/
theorem nvme_witness_stale_cqe :
    let init := mkWitnessInit 2#64 witnessMemStaleCqe
    init.rsp0.toNat % 16 = 8 ∧
    856 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osNvmeQueueEntryPre init witnessRanges ∧
    NvmeCasePrecond .pollStaleCqe init := by
  rcases witness_abi_ok 2#64 witnessMemStaleCqe with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, ?_, rfl, ?_⟩
  · unfold Qsize16; decide
  · unfold PhaseMatches; decide

end NobleNvmeConnectedE2E
