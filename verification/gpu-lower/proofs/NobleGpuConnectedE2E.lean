/-
  NobleGpuConnectedE2E.lean
  =========================
  Wave 1 Track (`r5-gpu-lean`):
  Complete, honest, true end-to-end connected semantic chain for
  `kernels/os/os_gpu_compositor.nssa` (`os_gpu_compositor_exec`, `4,070 B` at
  `R5_GPU_VADDR = 0x0020e000` in the final R5-HW PVH ELF64 image).

  What this module proves (and does NOT claim):
  1. **Exact Consumer AST & Final-Image Bytes:**
     `osGpuCompositorSwProg` (108 slots, 864 B frame, 872 B static stack, `retSlot := 53`),
     `osGpuCompositorEntryPre`, and `osGpuCompositorChunks` (`4,070 B` in 128 chunks of `≤ 32 B`
     extracted from `0x0020e000` of the final R5-HW PVH ELF) are definitionally equal
     (`rfl`) to the consumer-generated declarations (`swParsedProg`, `swParsedEntryPre`,
     `swLinkedImageChunks`) produced by `noble-pcc verify-store-world-pcc --vaddr 0x0020e000`.
  2. **Six Frozen Exact Source Theorems Directly on `X86_64StoreWorldSem.evalStoreWorldProg`:**
     - `gpu_create_oob_exact`: `op = 1`, invalid slot `≥ 8` or invalid 16×16 rectangle
       → returns `-90` (`ERR_FB_OOB`) and leaves memory bit-for-bit unchanged (`m`).
     - `gpu_create_denied_exact`: `op = 1`, valid slot & rect, occupied slot owned by another SIP
       → returns `-30` (`ERR_CAP_DENIED`) and leaves memory bit-for-bit unchanged (`m`).
     - `gpu_create_accept_exact`: `op = 1`, valid slot & rect, free slot or same owner
       → returns `0` and produces `expectedCreateMem m d io` (header `16×16`, `surface_count`
       incremented iff previously free, 64-byte surface slot written with masked `u32` RGBA,
       exact byte-for-byte equality everywhere else).
     - `gpu_composite_denied_exact`: `op = 2`, invalid slot or inactive surface or `s_own ≠ arg`
       → returns `-30` (`ERR_CAP_DENIED`) and leaves memory bit-for-bit unchanged (`m`).
     - `gpu_composite_accept_exact`: `op = 2`, valid active surface owned by `arg` (`caller_sip`)
       → returns `sw * sh` (exact pixel count) and produces `expectedCompositeMem m d io`
       (updated masked `u32` RGBA in surface slot, `frame_seq + 1` mod `2^64`, and exact
       nested-loop pixel writes into the 16×16 RGBA32 framebuffer tile `[d+1088..d+2112)`,
       exact byte-for-byte equality everywhere else).
     - `gpu_invalid_op_exact`: `op ∉ {1, 2, 3, 4}`
       → returns `-2` (`ERR_INVALID_OP`) and leaves memory bit-for-bit unchanged (`m`).
  3. **Exact Framebuffer Pixel & Frame-Preservation Theorems:**
     `expectedCompositeMem_outside` and `expectedCompositeMem_pixel_written` prove that
     `expectedCompositeMem` writes the exact masked `u32` RGBA color to every pixel
     `(col, row) ∈ [sx, sx+sw) × [sy, sy+sh)` inside `[d+1088..d+2112)` and preserves every
     byte outside the surface color word, `frame_seq`, and framebuffer tile bit-for-bit.
  4. **Constructive Non-Vacuity Witnesses (All 6 Cases):**
     `gpu_witness_create_oob`, `gpu_witness_create_denied`, `gpu_witness_create_accept`,
     `gpu_witness_composite_denied`, `gpu_witness_composite_accept`, and `gpu_witness_invalid_op`
     constructively prove simultaneous satisfiability of all branch preconditions and full
     ABI/stack/entry-precondition hypotheses.
  5. **Connected End-to-End Release Theorem (`os_gpu_compositor_connected_e2e_certified`):**
     Composes all 6 frozen source theorems directly with
     `X86_64StoreWorldSem.validateStoreWorldLinked_sound` and `checkStoreWorldSafe_sound`
     on the exact `4,070` machine-code bytes from `0x0020e000`, preserving ABI alignment,
     static stack bound (`872 B`), `StackMemDisjoint`, `SWEntryPreSat`, arbitrary `stackMem0`,
     and universal `havoc`, concluding existence of a halted `ExecStoreWorldLinked` execution
     with exact case-specific `post.rax` and pointwise `post.mem`.

  **Honest Scope & Residual Assumptions (Explicit Disclosure):**
  This proves forward refinement in the modeled `ExecStoreWorldLinked` x86-64 semantics for
  the `4,070` final-image bytes at `0x0020e000`. It does NOT formalize physical display/GPU
  hardware scanout, multi-core concurrency, or the surrounding host/PVH trampoline.

  **Verification Discipline:**
  - Pure Lean 4.35 (`["Classical.choice", "Quot.sound", "propext"]` ONLY; `0 sorryAx`,
    `0 native_decide`, `0 bv_decide`, `0 admit`, `0 warnings`).
  - Passes `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack), `con-ron --verified --jobs=1`,
    AND `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem

namespace NobleGpuConnectedE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Independently Specified Frozen GPU Compositor Predicates & Post-States
    ============================================================================ -/

/-- Nonwrapping, disjoint 4,096-byte display state `[d, d + 4096)` and 64-byte I/O mailbox
`[io, io + 64)` in unsigned 64-bit address space. -/
def GpuIoLayout (d io : BitVec 64) : Prop :=
  d.toNat + 4096 ≤ 2 ^ 64 ∧
  io.toNat + 64 ≤ 2 ^ 64 ∧
  (d.toNat + 4096 ≤ io.toNat ∨ io.toNat + 64 ≤ d.toNat)

/-- Mathematical 16×16 framebuffer rectangle validity:
`x < 16`, `y < 16`, `1 ≤ w`, `x + w ≤ 16`, `1 ≤ h`, `y + h ≤ 16`. -/
def ValidGpuRect (x y w h : BitVec 64) : Prop :=
  x.toNat < 16 ∧
  y.toNat < 16 ∧
  1 ≤ w.toNat ∧
  x.toNat + w.toNat ≤ 16 ∧
  1 ≤ h.toNat ∧
  y.toNat + h.toNat ≤ 16

/-- Surface slot index `a0 = readU64 m io < 8`. -/
def ValidGpuSlot (m : Mem) (io : BitVec 64) : Prop :=
  (readU64 m io).toNat < 8

/-- Masked 64-byte surface slot offset `(slot <<< 6) &&& 0x1C0` (equals `64 * slot` when `slot < 8`). -/
def gpuSlotOff (slot : BitVec 64) : BitVec 64 :=
  (slot <<< 6) &&& 0x1C0#64

/-- Surface descriptor base address `d + 64 + gpuSlotOff (readU64 m io)`. -/
def gpuSurfBase (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  d + 64#64 + gpuSlotOff (readU64 m io)

/-- Surface descriptor fields preloaded from `%disp + 64 + slotOff`. -/
def gpuSurfActive (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  readU64 m (gpuSurfBase m d io)

def gpuSurfOwner (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  readU64 m (d + 64#64 + (gpuSlotOff (readU64 m io) + 8#64))

def gpuSurfX (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  readU64 m (d + 64#64 + (gpuSlotOff (readU64 m io) + 16#64))

def gpuSurfY (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  readU64 m (d + 64#64 + (gpuSlotOff (readU64 m io) + 24#64))

def gpuSurfW (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 (readU8Bv m (d + 64#64 + (gpuSlotOff (readU64 m io) + 32#64)))

def gpuSurfH (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 (readU8Bv m (d + 64#64 + (gpuSlotOff (readU64 m io) + 40#64)))

/-- Exact expected post-state memory for an accepted `CREATE_SURFACE` (`op = 1`):
sets `fb_width = 16`, `fb_height = 16`, increments `surface_count` at `d + 16` iff the
slot was previously free (`active = 0`), writes the 64-byte surface descriptor at
`d + 64 + gpuSlotOff a0` with masked 32-bit RGBA, and preserves every other byte bit-for-bit. -/
def expectedCreateMem (m : Mem) (d io : BitVec 64) : Mem :=
  let a0     := readU64 m io
  let a1     := readU64 m (io + 8#64)
  let a2     := readU64 m (io + 16#64)
  let a3     := readU64 m (io + 24#64)
  let a4     := readU64 m (io + 32#64)
  let a5     := readU64 m (io + 40#64)
  let a6     := readU64 m (io + 48#64)
  let a7     := readU64 m (io + 56#64)
  let o0     := gpuSlotOff a0
  let pSurf  := d + 64#64
  let sAct   := readU64 m (pSurf + o0)
  let wasFree : BitVec 64 := if sAct == 0#64 then 1#64 else 0#64
  let sc1    := readU64 m (d + 16#64) + wasFree
  let rgba32 := a6 &&& 0xFFFFFFFF#64
  let m1  := writeU64 m   d                16#64
  let m2  := writeU64 m1  (d + 8#64)       16#64
  let m3  := writeU64 m2  (d + 16#64)      sc1
  let m4  := writeU64 m3  (pSurf + o0)           1#64
  let m5  := writeU64 m4  (pSurf + (o0 + 8#64))  a1
  let m6  := writeU64 m5  (pSurf + (o0 + 16#64)) a2
  let m7  := writeU64 m6  (pSurf + (o0 + 24#64)) a3
  let m8  := writeU64 m7  (pSurf + (o0 + 32#64)) a4
  let m9  := writeU64 m8  (pSurf + (o0 + 40#64)) a5
  let m10 := writeU64 m9  (pSurf + (o0 + 48#64)) rgba32
  writeU64 m10 (pSurf + (o0 + 56#64)) a7

/-- Pure executable inner-loop pixel row fill into the 16×16 RGBA32 framebuffer tile `[fbBase..+1024)`. -/
def fillRowPixels (fbBase sx rowBase : BitVec 64) (rgba32 : BitVec 32) (baseCol : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | k + 1, m =>
    let col    := sx + BitVec.ofNat 64 baseCol
    let pixOff := ((rowBase + col) <<< 2) &&& 0x3FC#64
    let m1     := writeU32 m (fbBase + pixOff) rgba32
    fillRowPixels fbBase sx rowBase rgba32 (baseCol + 1) k m1

/-- Pure executable outer-loop pixel rectangle fill into the 16×16 RGBA32 framebuffer tile `[fbBase..+1024)`. -/
def fillRectPixels (fbBase sx sy : BitVec 64) (sw : Nat) (rgba32 : BitVec 32) (baseRow : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | k + 1, m =>
    let rowBase := (sy + BitVec.ofNat 64 baseRow) <<< 4
    let m1      := fillRowPixels fbBase sx rowBase rgba32 0 sw m
    fillRectPixels fbBase sx sy sw rgba32 (baseRow + 1) k m1

/-- Exact expected post-state memory for an accepted `UPDATE_AND_COMPOSITE` (`op = 2`):
updates surface `rgba_color` to `a1 &&& 0xFFFFFFFF`, increments `frame_seq` at `d + 40`
mod `2^64`, fills the `sw × sh` pixel rectangle at `(sx, sy)` in `[d+1088..d+2112)` with
`u32` `new_rgba`, and preserves every other byte bit-for-bit. -/
def expectedCompositeMem (m : Mem) (d io : BitVec 64) : Mem :=
  let a0      := readU64 m io
  let a1      := readU64 m (io + 8#64)
  let o0      := gpuSlotOff a0
  let pSurf   := d + 64#64
  let sx      := readU64 m (pSurf + (o0 + 16#64))
  let sy      := readU64 m (pSurf + (o0 + 24#64))
  let sw      := (BitVec.zeroExtend 64 (readU8Bv m (pSurf + (o0 + 32#64)))).toNat
  let sh      := (BitVec.zeroExtend 64 (readU8Bv m (pSurf + (o0 + 40#64)))).toNat
  let newRgba := a1 &&& 0xFFFFFFFF#64
  let m1      := writeU64 m  (pSurf + (o0 + 48#64)) newRgba
  let m2      := writeU64 m1 (d + 40#64) (readU64 m (d + 40#64) + 1#64)
  fillRectPixels (d + 1088#64) sx sy sw (BitVec.extractLsb' 0 32 newRgba) 0 sh m2

/-! ============================================================================
    SECTION 2: Consumer-Generated `StoreWorldProg`, `StoreWorldEntryPre` & Exact
               Final R5-HW PVH ELF Machine-Code Bytes (`0x0020e000`, `4,070 B`)
    ============================================================================ -/

/-- Exact consumer-parsed `StoreWorldProg` AST of `kernels/os/os_gpu_compositor.nssa`
(`108` slots, `864 B` frame, `872 B` static stack, `retSlot := 53`).
Definitionally equal (`rfl`) to `swParsedProg` emitted by `noble-pcc verify-store-world-pcc`. -/
def osGpuCompositorSwProg : StoreWorldProg where
  numSlots := 108
  frameBytes := 864
  retSlot := 53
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
              (.setConst 7 (0x0000000000000008#64))
              (.pair
                (.setConst 8 (0x0000000000000010#64))
                (.setConst 9 (0x0000000000000018#64)))))
          (.pair
            (.pair
              (.setConst 10 (0x0000000000000020#64))
              (.pair
                (.setConst 11 (0x0000000000000028#64))
                (.setConst 12 (0x0000000000000030#64))))
            (.pair
              (.pair
                (.setConst 13 (0x0000000000000038#64))
                (.setConst 14 (0x00000000000001c0#64)))
              (.pair
                (.setConst 15 (0x00000000000003fc#64))
                (.setConst 16 (0x00000000ffffffff#64))))))
        (.pair
          (.pair
            (.pair
              (.setConst 17 (0xffffffffffffffe2#64))
              (.pair
                (.setConst 18 (0xffffffffffffffa6#64))
                (.setConst 19 (0x0000000000000040#64))))
            (.pair
              (.binOp .add 20 0 19)
              (.pair
                (.setConst 21 (0x0000000000000240#64))
                (.binOp .add 22 0 21))))
          (.pair
            (.pair
              (.setConst 23 (0x0000000000000440#64))
              (.pair
                (.binOp .add 24 0 23)
                (.load .ram .u64 25 1 4)))
            (.pair
              (.pair
                (.load .ram .u64 26 1 7)
                (.load .ram .u64 27 1 8))
              (.pair
                (.load .ram .u64 28 1 9)
                (.load .ram .u64 29 1 10))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.load .ram .u64 30 1 11)
              (.pair
                (.load .ram .u64 31 1 12)
                (.load .ram .u64 32 1 13)))
            (.pair
              (.binOp .ult 33 25 7)
              (.pair
                (.setConst 34 (0x0000000000000006#64))
                (.binOp .shl 35 25 34))))
          (.pair
            (.pair
              (.binOp .band 36 35 14)
              (.pair
                (.binOp .add 37 36 7)
                (.binOp .add 38 36 8)))
            (.pair
              (.pair
                (.binOp .add 39 36 9)
                (.binOp .add 40 36 10))
              (.pair
                (.binOp .add 41 36 11)
                (.binOp .add 42 36 12)))))
        (.pair
          (.pair
            (.pair
              (.binOp .add 43 36 13)
              (.pair
                (.load .ram .u64 44 20 36)
                (.load .ram .u64 45 20 37)))
            (.pair
              (.load .ram .u64 46 20 38)
              (.pair
                (.load .ram .u64 47 20 39)
                (.load .ram .u8 48 20 40))))
          (.pair
            (.pair
              (.load .ram .u8 49 20 41)
              (.pair
                (.binOp .eq 50 44 5)
                (.binOp .band 51 33 50)))
            (.pair
              (.pair
                (.binOp .eq 52 45 26)
                (.setConst 53 (0xfffffffffffffffe#64)))
              (.pair
                (.binOp .eq 54 2 5)
                (.ifNz 54
                  (.pair
                    (.pair
                      (.pair
                        (.binOp .sub 55 29 5)
                        (.pair
                          (.binOp .sub 56 30 5)
                          (.binOp .add 57 27 55)))
                      (.pair
                        (.binOp .add 58 28 56)
                        (.pair
                          (.binOp .bor 59 27 28)
                          (.binOp .bor 60 59 55))))
                    (.pair
                      (.pair
                        (.binOp .bor 61 60 56)
                        (.pair
                          (.binOp .bor 62 61 57)
                          (.binOp .bor 63 62 58)))
                      (.pair
                        (.binOp .ult 64 63 8)
                        (.pair
                          (.binOp .band 65 33 64)
                          (.ifNz 65
                            (.pair
                              (.binOp .eq 66 44 4)
                              (.pair
                                (.binOp .bor 67 66 52)
                                (.ifNz 67
                                  (.pair
                                    (.pair
                                      (.pair
                                        (.store .ram .u64 0 4 8)
                                        (.pair
                                          (.store .ram .u64 0 7 8)
                                          (.load .ram .u64 68 0 8)))
                                      (.pair
                                        (.pair
                                          (.binOp .add 69 68 66)
                                          (.store .ram .u64 0 8 69))
                                        (.pair
                                          (.binOp .band 70 31 16)
                                          (.store .ram .u64 20 36 5))))
                                    (.pair
                                      (.pair
                                        (.pair
                                          (.store .ram .u64 20 37 26)
                                          (.store .ram .u64 20 38 27))
                                        (.pair
                                          (.store .ram .u64 20 39 28)
                                          (.store .ram .u64 20 40 29)))
                                      (.pair
                                        (.pair
                                          (.store .ram .u64 20 41 30)
                                          (.store .ram .u64 20 42 70))
                                        (.pair
                                          (.store .ram .u64 20 43 32)
                                          (.copy 53 4)))))
                                  (.copy 53 17))))
                            (.copy 53 18))))))
                  (.pair
                    (.binOp .eq 71 2 6)
                    (.ifNz 71
                      (.pair
                        (.binOp .eq 72 45 3)
                        (.pair
                          (.binOp .band 73 51 72)
                          (.ifNz 73
                            (.pair
                              (.pair
                                (.binOp .band 74 26 16)
                                (.pair
                                  (.store .ram .u64 20 42 74)
                                  (.load .ram .u64 75 0 11)))
                              (.pair
                                (.pair
                                  (.binOp .add 76 75 5)
                                  (.store .ram .u64 0 11 76))
                                (.pair
                                  (.forLoop 49 77
                                    (.pair
                                      (.pair
                                        (.binOp .add 78 47 77)
                                        (.setConst 79 (0x0000000000000004#64)))
                                      (.pair
                                        (.binOp .shl 80 78 79)
                                        (.forLoop 48 81
                                          (.pair
                                            (.pair
                                              (.binOp .add 82 46 81)
                                              (.binOp .add 83 80 82))
                                            (.pair
                                              (.binOp .shl 84 83 6)
                                              (.pair
                                                (.binOp .band 85 84 15)
                                                (.store .ram .u32 24 85 74))))))))
                                  (.binOp .mul 53 48 49))))
                            (.copy 53 17))))
                      (.pair
                        (.setConst 86 (0x0000000000000003#64))
                        (.pair
                          (.binOp .eq 87 2 86)
                          (.ifNz 87
                            (.pair
                              (.binOp .band 88 27 7)
                              (.ifNz 88
                                (.pair
                                  (.pair
                                    (.pair
                                      (.binOp .sub 89 29 5)
                                      (.setConst 90 (0x0000000000001000#64)))
                                    (.pair
                                      (.binOp .ult 91 89 90)
                                      (.binOp .sub 92 31 5)))
                                  (.pair
                                    (.pair
                                      (.setConst 93 (0x00000000000186a0#64))
                                      (.binOp .ult 94 92 93))
                                    (.pair
                                      (.binOp .band 95 33 91)
                                      (.pair
                                        (.binOp .band 96 95 94)
                                        (.ifNz 96
                                          (.pair
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.binOp .mul 97 30 29)
                                                  (.binOp .bxor 98 97 28))
                                                (.pair
                                                  (.store .ram .u64 22 36 6)
                                                  (.store .ram .u64 22 37 26)))
                                              (.pair
                                                (.pair
                                                  (.store .ram .u64 22 38 27)
                                                  (.store .ram .u64 22 39 28))
                                                (.pair
                                                  (.store .ram .u64 22 40 29)
                                                  (.store .ram .u64 22 41 30))))
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.store .ram .u64 22 42 98)
                                                  (.store .ram .u64 22 43 31))
                                                (.pair
                                                  (.load .ram .u64 99 0 9)
                                                  (.binOp .add 100 99 5)))
                                              (.pair
                                                (.pair
                                                  (.store .ram .u64 0 9 100)
                                                  (.load .ram .u64 101 0 10))
                                                (.pair
                                                  (.binOp .add 102 101 5)
                                                  (.pair
                                                    (.store .ram .u64 0 10 102)
                                                    (.copy 53 4))))))
                                          (.copy 53 18))))))
                                (.copy 53 17)))
                            (.pair
                              (.setConst 103 (0x0000000000000004#64))
                              (.pair
                                (.binOp .eq 104 2 103)
                                (.ifNz 104
                                  (.pair
                                    (.binOp .band 105 51 52)
                                    (.ifNz 105
                                      (.pair
                                        (.pair
                                          (.pair
                                            (.load .ram .u64 106 20 42)
                                            (.load .ram .u64 107 20 43))
                                          (.pair
                                            (.store .ram .u64 1 8 46)
                                            (.pair
                                              (.store .ram .u64 1 9 47)
                                              (.store .ram .u64 1 10 48))))
                                        (.pair
                                          (.pair
                                            (.store .ram .u64 1 11 49)
                                            (.store .ram .u64 1 12 106))
                                          (.pair
                                            (.store .ram .u64 1 13 107)
                                            (.pair
                                              (.store .ram .u64 20 37 27)
                                              (.copy 53 4)))))
                                      (.copy 53 17)))
                                  (.nop)))))))))))))))

/-- Exact consumer-parsed `StoreWorldEntryPre` of `kernels/os/os_gpu_compositor.nssa`:
`@pre writable_const 0 4096` and `@pre writable_const 1 64`.
Definitionally equal (`rfl`) to `swParsedEntryPre` emitted by `noble-pcc verify-store-world-pcc`. -/
def osGpuCompositorEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 4096), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact `4,070` x86-64 machine-code bytes extracted from `R5_GPU_VADDR = 0x0020e000`
of the final R5-HW PVH ELF64 image (`128` chunks of `≤ 32 B`, matching `STORE_WORLD_LEAN_CHUNK_BYTES`).
Definitionally equal (`rfl`) to `swLinkedImageChunks` emitted by `noble-pcc verify-store-world-pcc`. -/
def osGpuCompositorChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x60, 0x03, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc0, 0x01],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xfc, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa6, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0],
  [0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84],
  [0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48],
  [0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00],
  [0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58],
  [0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x40, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00],
  [0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x54, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xc0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48],
  [0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xfe, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9b, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00],
  [0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00],
  [0x00, 0xe9, 0x6f, 0x07, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x53, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x85],
  [0xc0, 0x0f, 0x84, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x22, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x68, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9f, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50],
  [0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0xe9, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b],
  [0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0xe9, 0xc5, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0xe9, 0x04, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0d, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xcc, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0x86, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd2, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04],
  [0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc],
  [0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0xa8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x97, 0x01, 0x00, 0x00, 0x48, 0xb8],
  [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x03, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x52],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x11, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48],
  [0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4],
  [0x60, 0x03, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 3: BitVec Rect Equivalence, Memory Disjointness & Pixel-Write Lemmas
    ============================================================================ -/

private theorem bv64_or_lt16_of_lt16 {a b : BitVec 64} (ha : a.toNat < 16) (hb : b.toNat < 16) :
    (a ||| b).toNat < 16 := by
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow (n := 4) ha hb

private theorem bv64_lt16_of_or_lt16 {a b : BitVec 64} (h : (a ||| b).toNat < 16) :
    a.toNat < 16 ∧ b.toNat < 16 := by
  rw [BitVec.toNat_or] at h
  have hsh : (a.toNat ||| b.toNat) >>> 4 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
  have hdist : (a.toNat >>> 4) ||| (b.toNat >>> 4) = 0 := by
    rw [← Nat.shiftRight_or_distrib]; exact hsh
  have ⟨ha0, hb0⟩ := Nat.or_eq_zero_iff.mp hdist
  rw [Nat.shiftRight_eq_div_pow] at ha0 hb0
  exact ⟨by omega, by omega⟩

/-- Exact equivalence between mathematical 16×16 rectangle bounds `ValidGpuRect x y w h`
and the branchless bitwise-OR check `(x | y | (w-1) | (h-1) | (x+w-1) | (y+h-1)) < 16`
used by `kernels/os/os_gpu_compositor.nssa`. -/
theorem validGpuRect_iff_bitwise (x y w h : BitVec 64) :
    ValidGpuRect x y w h ↔
      (((((x ||| y) ||| (w - 1#64)) ||| (h - 1#64)) ||| (x + (w - 1#64))) ||| (y + (h - 1#64))).toNat < 16 := by
  constructor
  · rintro ⟨hx, hy, hw1, hxw, hh1, hyh⟩
    have hwm1 : (w - 1#64).toNat < 16 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      have hw := w.isLt
      omega
    have hhm1 : (h - 1#64).toNat < 16 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      have hh := h.isLt
      omega
    have hxend : (x + (w - 1#64)).toNat < 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      have hw := w.isLt
      omega
    have hyend : (y + (h - 1#64)).toNat < 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      have hh := h.isLt
      omega
    exact bv64_or_lt16_of_lt16
      (bv64_or_lt16_of_lt16
        (bv64_or_lt16_of_lt16
          (bv64_or_lt16_of_lt16 (bv64_or_lt16_of_lt16 hx hy) hwm1)
          hhm1)
        hxend)
      hyend
  · intro hlt
    have ⟨h4, hyend⟩ := bv64_lt16_of_or_lt16 hlt
    have ⟨h3, hxend⟩ := bv64_lt16_of_or_lt16 h4
    have ⟨h2, hhm1⟩ := bv64_lt16_of_or_lt16 h3
    have ⟨h1, hwm1⟩ := bv64_lt16_of_or_lt16 h2
    have ⟨hx, hy⟩ := bv64_lt16_of_or_lt16 h1
    rw [BitVec.toNat_sub] at hwm1 hhm1; simp only [BitVec.toNat_ofNat] at hwm1 hhm1
    rw [BitVec.toNat_add, BitVec.toNat_sub] at hxend hyend; simp only [BitVec.toNat_ofNat] at hxend hyend
    have hw := w.isLt
    have hh := h.isLt
    refine ⟨hx, hy, by omega, by omega, by omega, by omega⟩

private theorem gpuSlotOff_le_448 (slot : BitVec 64) : (gpuSlotOff slot).toNat ≤ 448 := by
  unfold gpuSlotOff
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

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

private theorem readU64_writeU64_surf_vs_hdr (m : Mem) (d slot : BitVec 64) (v : BitVec 64) :
    readU64 (writeU64 m (d + 64#64 + (gpuSlotOff slot + 48#64)) v) (d + 40#64) =
    readU64 m (d + 40#64) := by
  have hle : (gpuSlotOff slot).toNat ≤ 448 := gpuSlotOff_le_448 slot
  have haddr : d + 64#64 + (gpuSlotOff slot + 48#64) = d + BitVec.ofNat 64 (112 + (gpuSlotOff slot).toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hd := d.isLt
    omega
  rw [haddr]
  exact readU64_writeU64_add_disjoint m d (112 + (gpuSlotOff slot).toNat) 40 v (by omega) (by omega)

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

private theorem fb_pixOff_le_1020 (x : BitVec 64) : (x &&& 0x3FC#64).toNat ≤ 1020 := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

/-- Every byte outside `[fbBase, fbBase + 1024)` is bit-for-bit unchanged by `fillRowPixels`. -/
theorem fillRowPixels_outside (fbBase sx rowBase : BitVec 64) (rgba32 : BitVec 32)
    (baseCol k : Nat) (m : Mem) (addr : BitVec 64)
    (hout : ¬ inRange addr (fbBase, 1024#64)) :
    fillRowPixels fbBase sx rowBase rgba32 baseCol k m addr = m addr := by
  induction k generalizing baseCol m with
  | zero => rfl
  | succ k ih =>
    unfold fillRowPixels
    rw [ih (baseCol + 1)]
    apply writeU32_apply_outside
    intro hin
    let pixOff := ((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2) &&& 0x3FC#64
    have hle : pixOff.toNat ≤ 1020 := fb_pixOff_le_1020 _
    have hin' : inRange addr (fbBase + BitVec.ofNat 64 pixOff.toNat, BitVec.ofNat 64 4) := by
      have hpix : BitVec.ofNat 64 pixOff.toNat = pixOff := BitVec.eq_of_toNat_eq (by simp)
      rw [hpix]; exact hin
    exact hout (inRange_subspan (p := fbBase) (delta := pixOff.toNat) (len := 4) (fullLen := 1024)
      (by omega) (by omega) hin')

/-- Every byte outside `[fbBase, fbBase + 1024)` is bit-for-bit unchanged by `fillRectPixels`. -/
theorem fillRectPixels_outside (fbBase sx sy : BitVec 64) (sw : Nat) (rgba32 : BitVec 32)
    (baseRow k : Nat) (m : Mem) (addr : BitVec 64)
    (hout : ¬ inRange addr (fbBase, 1024#64)) :
    fillRectPixels fbBase sx sy sw rgba32 baseRow k m addr = m addr := by
  induction k generalizing baseRow m with
  | zero => rfl
  | succ k ih =>
    unfold fillRectPixels
    rw [ih (baseRow + 1)]
    exact fillRowPixels_outside fbBase sx _ rgba32 0 sw m addr hout

/-- Every byte outside the surface color word `[pSurf + o0 + 48, +8)`, `frame_seq`
`[d + 40, +8)`, and framebuffer tile `[d + 1088, +1024)` is bit-for-bit unchanged by
`expectedCompositeMem`. -/
theorem expectedCompositeMem_outside (m : Mem) (d io addr : BitVec 64)
    (hrgba : ¬ inRange addr (d + 64#64 + (gpuSlotOff (readU64 m io) + 48#64), 8#64))
    (hfseq : ¬ inRange addr (d + 40#64, 8#64))
    (hfb : ¬ inRange addr (d + 1088#64, 1024#64)) :
    expectedCompositeMem m d io addr = m addr := by
  unfold expectedCompositeMem
  rw [fillRectPixels_outside _ _ _ _ _ _ _ _ _ hfb]
  rw [writeU64_apply_outside _ _ _ _ hfseq]
  rw [writeU64_apply_outside _ _ _ _ hrgba]

private theorem readU32_writeU32_fb_disjoint (m : Mem) (fbBase : BitVec 64) (off1 off2 : Nat)
    (v : BitVec 32) (h1 : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) (hb : off1 < 1024 ∧ off2 < 1024) :
    readU32 (writeU32 m (fbBase + BitVec.ofNat 64 off1) v) (fbBase + BitVec.ofNat 64 off2) =
    readU32 m (fbBase + BitVec.ofNat 64 off2) := by
  have hout : ∀ k : Nat, k < 4 →
      ¬ inRange (fbBase + BitVec.ofNat 64 off2 + BitVec.ofNat 64 k)
                (fbBase + BitVec.ofNat 64 off1, 4#64) := by
    intro k hk
    simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfb := fbBase.isLt
    omega
  have h0 : writeU32 m (fbBase + BitVec.ofNat 64 off1) v (fbBase + BitVec.ofNat 64 off2) =
      m (fbBase + BitVec.ofNat 64 off2) :=
    writeU32_apply_outside _ _ _ _ (by simpa [BitVec.add_zero] using hout 0 (by omega))
  have h1' := writeU32_apply_outside m (fbBase + BitVec.ofNat 64 off1) (fbBase + BitVec.ofNat 64 off2 + 1#64) v (hout 1 (by omega))
  have h2' := writeU32_apply_outside m (fbBase + BitVec.ofNat 64 off1) (fbBase + BitVec.ofNat 64 off2 + 2#64) v (hout 2 (by omega))
  have h3' := writeU32_apply_outside m (fbBase + BitVec.ofNat 64 off1) (fbBase + BitVec.ofNat 64 off2 + 3#64) v (hout 3 (by omega))
  unfold readU32
  rw [h0, h1', h2', h3']

private theorem fb_pixOff_valid (row col : Nat) (hrow : row < 16) (hcol : col < 16) :
    ((((BitVec.ofNat 64 row <<< 4) + BitVec.ofNat 64 col) <<< 2) &&& 0x3FC#64) =
      BitVec.ofNat 64 ((row * 16 + col) * 4) := by
  have hidx : ((BitVec.ofNat 64 row <<< 4) + BitVec.ofNat 64 col).toNat = row * 16 + col := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  have hsh : (((BitVec.ofNat 64 row <<< 4) + BitVec.ofNat 64 col) <<< 2).toNat = (row * 16 + col) * 4 := by
    rw [BitVec.toNat_shiftLeft, hidx]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hsh]
  have hlt : (row * 16 + col) * 4 < 1024 := by omega
  have hdiv : ((row * 16 + col) * 4) &&& 0x3FC = (row * 16 + col) * 4 := by
    have h4 : (row * 16 + col) * 4 = (row * 16 + col) <<< 2 := by
      rw [Nat.shiftLeft_eq]
    rw [h4]
    have hlt256 : row * 16 + col < 256 := by omega
    have hmod : (row * 16 + col) &&& 255 = row * 16 + col := by
      rw [Nat.and_two_pow_sub_one_eq_mod (n := 8)]; exact Nat.mod_eq_of_lt hlt256
    have hmask : (0x3FC : Nat) = 255 <<< 2 := by decide
    rw [hmask, ← Nat.shiftLeft_and_distrib, hmod]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hdiv

private theorem fillRowPixels_preserves_other (fbBase sx : BitVec 64) (row baseCol k targetRow targetCol : Nat)
    (rgba32 : BitVec 32) (m : Mem)
    (hrow : row < 16) (htrow : targetRow < 16) (htcol : targetCol < 16)
    (hsx : sx.toNat + baseCol + k ≤ 16)
    (hdiff : targetRow ≠ row ∨ targetCol < sx.toNat + baseCol ∨ sx.toNat + baseCol + k ≤ targetCol) :
    readU32 (fillRowPixels fbBase sx (BitVec.ofNat 64 row <<< 4) rgba32 baseCol k m)
      (fbBase + BitVec.ofNat 64 ((targetRow * 16 + targetCol) * 4)) =
    readU32 m (fbBase + BitVec.ofNat 64 ((targetRow * 16 + targetCol) * 4)) := by
  induction k generalizing baseCol m with
  | zero => rfl
  | succ k ih =>
    unfold fillRowPixels
    have hcolEq : sx + BitVec.ofNat 64 baseCol = BitVec.ofNat 64 (sx.toNat + baseCol) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ih (baseCol + 1) _ (by omega) (by omega), hcolEq]
    rw [fb_pixOff_valid row (sx.toNat + baseCol) hrow (by omega)]
    apply readU32_writeU32_fb_disjoint
    · rcases hdiff with hr | hc1 | hc2 <;> omega
    · omega

private theorem fillRowPixels_sets_pixel (fbBase sx : BitVec 64) (row baseCol k targetCol : Nat)
    (rgba32 : BitVec 32) (m : Mem)
    (hrow : row < 16) (hsx : sx.toNat + baseCol + k ≤ 16)
    (hlo : sx.toNat + baseCol ≤ targetCol) (hhi : targetCol < sx.toNat + baseCol + k) :
    readU32 (fillRowPixels fbBase sx (BitVec.ofNat 64 row <<< 4) rgba32 baseCol k m)
      (fbBase + BitVec.ofNat 64 ((row * 16 + targetCol) * 4)) = rgba32 := by
  induction k generalizing baseCol m with
  | zero => omega
  | succ k ih =>
    unfold fillRowPixels
    by_cases heq : targetCol = sx.toNat + baseCol
    · rw [fillRowPixels_preserves_other fbBase sx row (baseCol + 1) k row targetCol rgba32 _
        hrow hrow (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
      have hcolEq : sx + BitVec.ofNat 64 baseCol = BitVec.ofNat 64 targetCol := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hcolEq, fb_pixOff_valid row targetCol hrow (by omega)]
      exact NobleMemSem.readU32_writeU32_same m _ rgba32
    · exact ih (baseCol + 1) _ (by omega) (by omega) (by omega)

private theorem fillRectPixels_preserves_other_row (fbBase sx sy : BitVec 64)
    (sw baseRow k targetRow targetCol : Nat) (rgba32 : BitVec 32) (m : Mem)
    (hsx : sx.toNat + sw ≤ 16) (hsy : sy.toNat + baseRow + k ≤ 16)
    (htrow : targetRow < 16) (htcol : targetCol < 16)
    (hdiff : targetRow < sy.toNat + baseRow ∨ sy.toNat + baseRow + k ≤ targetRow) :
    readU32 (fillRectPixels fbBase sx sy sw rgba32 baseRow k m)
      (fbBase + BitVec.ofNat 64 ((targetRow * 16 + targetCol) * 4)) =
    readU32 m (fbBase + BitVec.ofNat 64 ((targetRow * 16 + targetCol) * 4)) := by
  induction k generalizing baseRow m with
  | zero => rfl
  | succ k ih =>
    unfold fillRectPixels
    have hrowEq : sy + BitVec.ofNat 64 baseRow = BitVec.ofNat 64 (sy.toNat + baseRow) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ih (baseRow + 1) _ (by omega) (by omega), hrowEq]
    exact fillRowPixels_preserves_other fbBase sx (sy.toNat + baseRow) 0 sw targetRow targetCol
      rgba32 m (by omega) htrow htcol (by omega) (Or.inl (by omega))

/-- Exact pixel-write theorem: under `ValidGpuRect sx sy sw sh`, every pixel `(col, row)`
inside `[sx, sx+sw) × [sy, sy+sh)` reads back the exact masked `u32` RGBA color after
`expectedCompositeMem`. -/
theorem expectedCompositeMem_pixel_written (m : Mem) (d io : BitVec 64)
    (hrect : ValidGpuRect (gpuSurfX m d io) (gpuSurfY m d io) (gpuSurfW m d io) (gpuSurfH m d io))
    (row col : Nat)
    (hrowLo : (gpuSurfY m d io).toNat ≤ row)
    (hrowHi : row < (gpuSurfY m d io).toNat + (gpuSurfH m d io).toNat)
    (hcolLo : (gpuSurfX m d io).toNat ≤ col)
    (hcolHi : col < (gpuSurfX m d io).toNat + (gpuSurfW m d io).toNat) :
    readU32 (expectedCompositeMem m d io) (d + 1088#64 + BitVec.ofNat 64 ((row * 16 + col) * 4)) =
      BitVec.extractLsb' 0 32 (readU64 m (io + 8#64) &&& 0xFFFFFFFF#64) := by
  rcases hrect with ⟨hx, hy, hw1, hxw, hh1, hyh⟩
  unfold expectedCompositeMem
  dsimp only
  have hgo : ∀ (baseRow k : Nat) (m0 : Mem),
      (gpuSurfY m d io).toNat + baseRow + k ≤ 16 →
      (gpuSurfY m d io).toNat + baseRow ≤ row →
      row < (gpuSurfY m d io).toNat + baseRow + k →
      readU32 (fillRectPixels (d + 1088#64) (gpuSurfX m d io) (gpuSurfY m d io)
        (gpuSurfW m d io).toNat (BitVec.extractLsb' 0 32 (readU64 m (io + 8#64) &&& 0xFFFFFFFF#64))
        baseRow k m0) (d + 1088#64 + BitVec.ofNat 64 ((row * 16 + col) * 4)) =
      BitVec.extractLsb' 0 32 (readU64 m (io + 8#64) &&& 0xFFFFFFFF#64) := by
    intro baseRow k
    induction k generalizing baseRow with
    | zero => intro _ _ _ hhi; omega
    | succ k ih =>
      intro m0 hsy hlo hhi
      unfold fillRectPixels
      by_cases heq : row = (gpuSurfY m d io).toNat + baseRow
      · rw [fillRectPixels_preserves_other_row _ _ _ _ (baseRow + 1) k row col _ _
          (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
        have hrowEq : gpuSurfY m d io + BitVec.ofNat 64 baseRow = BitVec.ofNat 64 row := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hrowEq]
        exact fillRowPixels_sets_pixel _ _ row 0 (gpuSurfW m d io).toNat col _ m0
          (by omega) (by omega) (by omega) (by omega)
      · exact ih (baseRow + 1) _ (by omega) (by omega) (by omega)
  exact hgo 0 (gpuSurfH m d io).toNat _ (by omega) (by omega) (by omega)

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

private theorem agree_step_load_u8 (next : Nat) {lt retSlot rc bound b i ss target env w rhs}
    (ha : EnvAgreeBelow bound target env) (hn : next = bound + 1)
    (hb : b < bound) (hi : i < bound)
    (ht : target bound = BitVec.zeroExtend 64 (readU8Bv w.mem (target b + target i)))
    (h : ∀ env' : SlotEnv, EnvAgreeBelow next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u8 bound b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env bound (BitVec.zeroExtend 64 (readU8Bv w.mem (env b + env i))))
  intro k hk
  by_cases heq : k = bound
  · subst heq; simp [updateSlot, ha b hb, ha i hi, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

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
    evalSWRet lt 53 [.copy 53 src] env w = (target src, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, ha src hs]

/-- Split-range agreement for the `UPDATE_AND_COMPOSITE` (`op = 2`) branch (`k < 55` or `71 ≤ k < hi`). -/
private def EnvAgreeOp2 (hi : Nat) (target env : SlotEnv) : Prop :=
  ∀ k : Nat, (k < 55 ∨ (71 ≤ k ∧ k < hi)) → env k = target k

private theorem op2_step_binOp (next : Nat) {lt retSlot op hi l r ss target env w rhs}
    (ha : EnvAgreeOp2 hi target env) (hn : next = hi + 1)
    (hhi : 71 ≤ hi)
    (hl : l < 55 ∨ (71 ≤ l ∧ l < hi))
    (hr : r < 55 ∨ (71 ≤ r ∧ r < hi))
    (ht : target hi = evalScalarBinOp op (target l) (target r))
    (h : ∀ env' : SlotEnv, EnvAgreeOp2 next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.binOp op hi l r :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (evalScalarBinOp op (env l) (env r)))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha l hl, ha r hr, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem op2_step_load_u64 (next : Nat) {lt retSlot rc hi b i ss target env w rhs}
    (ha : EnvAgreeOp2 hi target env) (hn : next = hi + 1)
    (hhi : 71 ≤ hi)
    (hb : b < 55 ∨ (71 ≤ b ∧ b < hi))
    (hi' : i < 55 ∨ (71 ≤ i ∧ i < hi))
    (ht : target hi = readU64 w.mem (target b + target i))
    (h : ∀ env' : SlotEnv, EnvAgreeOp2 next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u64 hi b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (readU64 w.mem (env b + env i)))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha b hb, ha i hi', ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem op2_step_store_u64 {lt retSlot rc hi b i v ss target env w mNext rhs}
    (ha : EnvAgreeOp2 hi target env)
    (hb : b < 55 ∨ (71 ≤ b ∧ b < hi))
    (hi' : i < 55 ∨ (71 ≤ i ∧ i < hi))
    (hv : v < 55 ∨ (71 ≤ v ∧ v < hi))
    (hm : writeU64 w.mem (target b + target i) (target v) = mNext)
    (h : evalSWRet lt retSlot ss env { mem := mNext } = rhs) :
    evalSWRet lt retSlot (.store rc .u64 b i v :: ss) env w = rhs := by
  unfold evalSWRet evalSWList evalStoreWorldStmt
  simp only [writeStoreWidth, ha b hb, ha i hi', ha v hv, hm]
  exact h

private theorem op2_step_ifNz_true {lt retSlot hi c t e ss target env w rhs}
    (ha : EnvAgreeOp2 hi target env)
    (hc : c < 55 ∨ (71 ≤ c ∧ c < hi))
    (htrue : (target c != 0#64) = true)
    (h : evalSWRet lt retSlot (flattenSWGo t ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, htrue, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem op2_step_ifNz_false {lt retSlot hi c t e ss target env w rhs}
    (ha : EnvAgreeOp2 hi target env)
    (hc : c < 55 ∨ (71 ≤ c ∧ c < hi))
    (hfalse : (target c != 0#64) = false)
    (h : evalSWRet lt retSlot (flattenSWGo e ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, hfalse, Bool.false_eq_true, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem op2_copy_ret_done {lt hi src target env w}
    (ha : EnvAgreeOp2 hi target env)
    (hs : src < 55 ∨ (71 ≤ src ∧ src < hi)) :
    evalSWRet lt 53 [.copy 53 src] env w = (target src, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, ha src hs]

private theorem envAgreeBelow_to_op2 {target env} (ha : EnvAgreeBelow 55 target env) :
    EnvAgreeOp2 71 target env := fun k hk => by
  rcases hk with hk1 | ⟨hk2, hk3⟩
  · exact ha k hk1
  · omega

-- Goal-first stepping macros (matching NobleNvmeConnectedE2E)
local macro "sw_const " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_setConst $n $h; { rfl }; { rfl }; intro _ $h))
local macro "sw_binop " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_binOp $n $h; { rfl }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sw_load64 " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sw_load64_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "sw_load8 " n:num h:ident : tactic =>
  `(tactic| (apply agree_step_load_u8 $n $h; { rfl }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sw_store64 " h:ident : tactic =>
  `(tactic| (apply agree_step_store_u64 $h; { decide }; { decide }; { decide }; { rfl }))
local macro "sw_if_t " h:ident : tactic =>
  `(tactic| (apply agree_step_ifNz_true $h; { decide }; { rfl }))
local macro "sw_if_t_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_ifNz_true $h; { decide }; { exact (by $t) }))
local macro "sw_if_f " h:ident : tactic =>
  `(tactic| (apply agree_step_ifNz_false $h; { decide }; { rfl }))
local macro "sw_if_f_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply agree_step_ifNz_false $h; { decide }; { exact (by $t) }))

local macro "op2_binop " n:num h:ident : tactic =>
  `(tactic| (apply op2_step_binOp $n $h; { rfl }; { decide }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "op2_load64_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply op2_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "op2_store64 " h:ident : tactic =>
  `(tactic| (apply op2_step_store_u64 $h; { decide }; { decide }; { decide }; { rfl }))
local macro "op2_if_t_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply op2_step_ifNz_true $h; { decide }; { exact (by $t) }))
local macro "op2_if_f_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply op2_step_ifNz_false $h; { decide }; { exact (by $t) }))

/-! ============================================================================
    SECTION 5: Closed-Form Slot Valuation & Shared Prefix / Loop Lemmas
    ============================================================================ -/

/-- Closed-form slot valuation for `osGpuCompositorSwProg` across the shared prefix
(slots `0..54`), `CREATE_SURFACE` (`55..70`), and `UPDATE_AND_COMPOSITE` (`71..76`). -/
private def gpuSlotVal (d io op arg : BitVec 64) (m : Mem) : Nat → BitVec 64
  | 0  => d
  | 1  => io
  | 2  => op
  | 3  => arg
  | 4  => 0#64
  | 5  => 1#64
  | 6  => 2#64
  | 7  => 8#64
  | 8  => 16#64
  | 9  => 24#64
  | 10 => 32#64
  | 11 => 40#64
  | 12 => 48#64
  | 13 => 56#64
  | 14 => 0x1C0#64
  | 15 => 0x3FC#64
  | 16 => 0xFFFFFFFF#64
  | 17 => 0xFFFFFFFFFFFFFFE2#64  -- -30
  | 18 => 0xFFFFFFFFFFFFFFA6#64  -- -90
  | 19 => 64#64
  | 20 => d + 64#64
  | 21 => 576#64
  | 22 => d + 576#64
  | 23 => 1088#64
  | 24 => d + 1088#64
  | 25 => readU64 m (io + 0#64)
  | 26 => readU64 m (io + 8#64)
  | 27 => readU64 m (io + 16#64)
  | 28 => readU64 m (io + 24#64)
  | 29 => readU64 m (io + 32#64)
  | 30 => readU64 m (io + 40#64)
  | 31 => readU64 m (io + 48#64)
  | 32 => readU64 m (io + 56#64)
  | 33 => if BitVec.ult (readU64 m (io + 0#64)) 8#64 then 1#64 else 0#64
  | 34 => 6#64
  | 35 => readU64 m (io + 0#64) <<< 6
  | 36 => (readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64
  | 37 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 8#64
  | 38 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 16#64
  | 39 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 24#64
  | 40 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 32#64
  | 41 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 40#64
  | 42 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 48#64
  | 43 => ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 56#64
  | 44 => readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64))
  | 45 => readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 8#64))
  | 46 => readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 16#64))
  | 47 => readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 24#64))
  | 48 => BitVec.zeroExtend 64 (readU8Bv m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 32#64)))
  | 49 => BitVec.zeroExtend 64 (readU8Bv m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 40#64)))
  | 50 => if readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64)) == 1#64 then 1#64 else 0#64
  | 51 => (if BitVec.ult (readU64 m (io + 0#64)) 8#64 then 1#64 else 0#64) &&&
          (if readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64)) == 1#64 then 1#64 else 0#64)
  | 52 => if readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 8#64)) == readU64 m (io + 8#64) then 1#64 else 0#64
  | 53 => 0xFFFFFFFFFFFFFFFE#64  -- -2
  | 54 => if op == 1#64 then 1#64 else 0#64
  -- Op 1 (CREATE_SURFACE): slots 55..70
  | 55 => readU64 m (io + 32#64) - 1#64
  | 56 => readU64 m (io + 40#64) - 1#64
  | 57 => readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64)
  | 58 => readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64)
  | 59 => readU64 m (io + 16#64) ||| readU64 m (io + 24#64)
  | 60 => (readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) ||| (readU64 m (io + 32#64) - 1#64)
  | 61 => ((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) ||| (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)
  | 62 => (((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) ||| (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))
  | 63 => ((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) ||| (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
          (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))
  | 64 => if BitVec.ult (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) ||| (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
          (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))) 16#64 then 1#64 else 0#64
  | 65 => (if BitVec.ult (readU64 m (io + 0#64)) 8#64 then 1#64 else 0#64) &&&
          (if BitVec.ult (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) ||| (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
          (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))) 16#64 then 1#64 else 0#64)
  | 66 => if readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64)) == 0#64 then 1#64 else 0#64
  | 67 => (if readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64)) == 0#64 then 1#64 else 0#64) |||
          (if readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 8#64)) == readU64 m (io + 8#64) then 1#64 else 0#64)
  | 68 => readU64 m (d + 16#64)
  | 69 => readU64 m (d + 16#64) +
          (if readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64)) == 0#64 then 1#64 else 0#64)
  | 70 => readU64 m (io + 48#64) &&& 0xFFFFFFFF#64
  -- Op 2 (UPDATE_AND_COMPOSITE): slots 71..76
  | 71 => if op == 2#64 then 1#64 else 0#64
  | 72 => if readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 8#64)) == arg then 1#64 else 0#64
  | 73 => ((if BitVec.ult (readU64 m (io + 0#64)) 8#64 then 1#64 else 0#64) &&&
           (if readU64 m ((d + 64#64) + ((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64)) == 1#64 then 1#64 else 0#64)) &&&
          (if readU64 m ((d + 64#64) + (((readU64 m (io + 0#64) <<< 6) &&& 0x1C0#64) + 8#64)) == arg then 1#64 else 0#64)
  | 74 => readU64 m (io + 8#64) &&& 0xFFFFFFFF#64
  | 75 => readU64 m (d + 40#64)
  | 76 => readU64 m (d + 40#64) + 1#64
  | _  => 0#64

private def swSnd : StoreWorldStmt → StoreWorldStmt
  | .pair _ b => b
  | s => s

private def swThen : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ t _ => t
  | s => s

private def swElse : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ _ e => e
  | s => s

private def gpuOp1If : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swSnd (swSnd (swSnd osGpuCompositorSwProg.body)))))

private theorem eval_gpu_prefix (d io op arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 55 (gpuSlotVal d io op arg m) env →
      evalSWRet [] 53 [gpuOp1If] env { mem := m } = rhs) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io op arg m = rhs := by
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [osGpuCompositorSwProg, flattenSW, flattenSWGo]
  have h0 : EnvAgreeBelow 4 (gpuSlotVal d io op arg m) (initSlotEnv d io op arg) := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => omega
  -- Constants 4..19
  sw_const 5 h0;  sw_const 6 h0;  sw_const 7 h0;  sw_const 8 h0
  sw_const 9 h0;  sw_const 10 h0; sw_const 11 h0; sw_const 12 h0
  sw_const 13 h0; sw_const 14 h0; sw_const 15 h0; sw_const 16 h0
  sw_const 17 h0; sw_const 18 h0; sw_const 19 h0; sw_const 20 h0
  -- Base pointers 20..24
  sw_binop 21 h0; sw_const 22 h0; sw_binop 23 h0; sw_const 24 h0; sw_binop 25 h0
  -- Loads a0..a7 (slots 25..32)
  sw_load64 26 h0; sw_load64 27 h0; sw_load64 28 h0; sw_load64 29 h0
  sw_load64 30 h0; sw_load64 31 h0; sw_load64 32 h0; sw_load64 33 h0
  -- Slot index & offsets (slots 33..43)
  sw_binop 34 h0; sw_const 35 h0; sw_binop 36 h0; sw_binop 37 h0
  sw_binop 38 h0; sw_binop 39 h0; sw_binop 40 h0; sw_binop 41 h0
  sw_binop 42 h0; sw_binop 43 h0; sw_binop 44 h0
  -- Preload surface metadata (slots 44..49)
  sw_load64 45 h0; sw_load64 46 h0; sw_load64 47 h0; sw_load64 48 h0
  sw_load8 49 h0;  sw_load8 50 h0
  -- Precomputed flags + ret = -2 + is_op1 (slots 50..54)
  sw_binop 51 h0; sw_binop 52 h0; sw_binop 53 h0; sw_const 54 h0; sw_binop 55 h0
  exact hcont _ h0

/-- Exact inner-loop semantics for `for %c in 0..%sw` (slots `81..85`):
updates memory via `fillRowPixels` and preserves all slots `< 81`. -/
private def gpuInnerLoopBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 82 46 81) (.binOp .add 83 80 82))
    (.pair (.binOp .shl 84 83 6)
      (.pair (.binOp .band 85 84 15) (.store .ram .u32 24 85 74)))

private theorem eval_gpu_inner_step (fbBase sx rowBase newRgba : BitVec 64)
    (baseCol : Nat) (env : SlotEnv) (m : Mem)
    (h6  : env 6  = 2#64)
    (h15 : env 15 = 0x3FC#64)
    (h24 : env 24 = fbBase)
    (h46 : env 46 = sx)
    (h74 : env 74 = newRgba)
    (h80 : env 80 = rowBase)
    (h81 : env 81 = BitVec.ofNat 64 baseCol) :
    evalStoreWorldStmt [] gpuInnerLoopBody env { mem := m } =
      (updateSlot (updateSlot (updateSlot (updateSlot env 82 (sx + BitVec.ofNat 64 baseCol))
        83 (rowBase + (sx + BitVec.ofNat 64 baseCol)))
        84 ((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2))
        85 (((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2) &&& 0x3FC#64),
       { mem := writeU32 m (fbBase + (((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2) &&& 0x3FC#64))
          (BitVec.extractLsb' 0 32 newRgba) }) := by
  dsimp only [gpuInnerLoopBody, evalStoreWorldStmt, evalScalarBinOp, writeStoreWidth]
  simp only [updateSlot, beq_self_eq_true, ↓reduceIte,
    show (80 == 82) = false by decide, show (6 == 83) = false by decide,
    show (6 == 82) = false by decide, show (15 == 84) = false by decide,
    show (15 == 83) = false by decide, show (15 == 82) = false by decide,
    show (24 == 85) = false by decide, show (24 == 84) = false by decide,
    show (24 == 83) = false by decide, show (24 == 82) = false by decide,
    show (74 == 85) = false by decide, show (74 == 84) = false by decide,
    show (74 == 83) = false by decide, show (74 == 82) = false by decide,
    h6, h15, h24, h46, h74, h80, h81]
  rfl

private theorem eval_gpu_inner_loop_iter (fbBase sx rowBase newRgba : BitVec 64)
    (baseCol k : Nat) (env : SlotEnv) (m : Mem)
    (h6  : env 6  = 2#64)
    (h15 : env 15 = 0x3FC#64)
    (h24 : env 24 = fbBase)
    (h46 : env 46 = sx)
    (h74 : env 74 = newRgba)
    (h80 : env 80 = rowBase)
    (h81 : env 81 = BitVec.ofNat 64 baseCol) :
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt [] gpuInnerLoopBody e w0
      (updateSlot e1 81 (i + 1#64), w1)
    let res := evalSWForIter stepFn baseCol k env { mem := m }
    (∀ s : Nat, s < 81 → res.1 s = env s) ∧
    res.2.mem = fillRowPixels fbBase sx rowBase (BitVec.extractLsb' 0 32 newRgba) baseCol k m := by
  induction k generalizing baseCol env m with
  | zero =>
    exact ⟨fun _ _ => rfl, rfl⟩
  | succ k ih =>
    unfold evalSWForIter
    dsimp only
    rw [eval_gpu_inner_step fbBase sx rowBase newRgba baseCol env m h6 h15 h24 h46 h74 h80 h81]
    have hbv : BitVec.ofNat 64 baseCol + 1#64 = BitVec.ofNat 64 (baseCol + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hrec := ih (baseCol + 1)
      (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot env 82 (sx + BitVec.ofNat 64 baseCol))
        83 (rowBase + (sx + BitVec.ofNat 64 baseCol)))
        84 ((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2))
        85 (((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2) &&& 0x3FC#64))
        81 (BitVec.ofNat 64 baseCol + 1#64))
      (writeU32 m (fbBase + (((rowBase + (sx + BitVec.ofNat 64 baseCol)) <<< 2) &&& 0x3FC#64))
        (BitVec.extractLsb' 0 32 newRgba))
      (by simp [updateSlot, h6])
      (by simp [updateSlot, h15])
      (by simp [updateSlot, h24])
      (by simp [updateSlot, h46])
      (by simp [updateSlot, h74])
      (by simp [updateSlot, h80])
      (by simp [updateSlot, hbv])
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [hrec.1 s hs]
      simp only [updateSlot, beq_false_of_ne (show s ≠ 81 by omega),
        beq_false_of_ne (show s ≠ 85 by omega), beq_false_of_ne (show s ≠ 84 by omega),
        beq_false_of_ne (show s ≠ 83 by omega), beq_false_of_ne (show s ≠ 82 by omega),
        Bool.false_eq_true, ↓reduceIte]
    · exact hrec.2

private def gpuOuterLoopBody : StoreWorldStmt :=
  .pair
    (.pair (.binOp .add 78 47 77) (.setConst 79 (0x0000000000000004#64)))
    (.pair (.binOp .shl 80 78 79) (.forLoop 48 81 gpuInnerLoopBody))

private theorem eval_gpu_outer_step (sy sw : BitVec 64)
    (baseRow : Nat) (env : SlotEnv) (m : Mem)
    (h47 : env 47 = sy)
    (h48 : env 48 = sw)
    (h77 : env 77 = BitVec.ofNat 64 baseRow) :
    let envInner0 :=
      updateSlot (updateSlot (updateSlot (updateSlot env 78 (sy + BitVec.ofNat 64 baseRow))
        79 4#64) 80 ((sy + BitVec.ofNat 64 baseRow) <<< 4)) 81 0#64
    evalStoreWorldStmt [] gpuOuterLoopBody env { mem := m } =
      evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt [] gpuInnerLoopBody e w0
        (updateSlot e1 81 (i + 1#64), w1)) 0 sw.toNat envInner0 { mem := m } := by
  dsimp only [gpuOuterLoopBody, evalStoreWorldStmt, evalScalarBinOp]
  simp only [updateSlot, beq_self_eq_true, ↓reduceIte,
    show (78 == 79) = false by decide, show (48 == 80) = false by decide,
    show (48 == 79) = false by decide, show (48 == 78) = false by decide,
    h47, h48, h77]
  rfl

/-- Exact outer-loop semantics for `for %r in 0..%sh` (slots `77..85`):
updates memory via `fillRectPixels` and preserves all slots `< 77`. -/
private theorem eval_gpu_outer_loop_iter (fbBase sx sy sw newRgba : BitVec 64)
    (baseRow k : Nat) (env : SlotEnv) (m : Mem)
    (h6  : env 6  = 2#64)
    (h15 : env 15 = 0x3FC#64)
    (h24 : env 24 = fbBase)
    (h46 : env 46 = sx)
    (h47 : env 47 = sy)
    (h48 : env 48 = sw)
    (h74 : env 74 = newRgba)
    (h77 : env 77 = BitVec.ofNat 64 baseRow) :
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt [] gpuOuterLoopBody e w0
      (updateSlot e1 77 (i + 1#64), w1)
    let res := evalSWForIter stepFn baseRow k env { mem := m }
    (∀ s : Nat, s < 77 → res.1 s = env s) ∧
    res.2.mem = fillRectPixels fbBase sx sy sw.toNat (BitVec.extractLsb' 0 32 newRgba) baseRow k m := by
  induction k generalizing baseRow env m with
  | zero =>
    exact ⟨fun _ _ => rfl, rfl⟩
  | succ k ih =>
    unfold evalSWForIter
    dsimp only
    rw [eval_gpu_outer_step sy sw baseRow env m h47 h48 h77]
    let envInner0 :=
      updateSlot (updateSlot (updateSlot (updateSlot env 78 (sy + BitVec.ofNat 64 baseRow))
        79 4#64) 80 ((sy + BitVec.ofNat 64 baseRow) <<< 4)) 81 0#64
    have hinner := eval_gpu_inner_loop_iter fbBase sx ((sy + BitVec.ofNat 64 baseRow) <<< 4)
      newRgba 0 sw.toNat envInner0 m
      (by simp [envInner0, updateSlot, h6])
      (by simp [envInner0, updateSlot, h15])
      (by simp [envInner0, updateSlot, h24])
      (by simp [envInner0, updateSlot, h46])
      (by simp [envInner0, updateSlot, h74])
      (by simp [envInner0, updateSlot])
      (by simp [envInner0, updateSlot])
    have hbv : BitVec.ofNat 64 baseRow + 1#64 = BitVec.ofNat 64 (baseRow + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hrec := ih (baseRow + 1)
      (updateSlot (evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt [] gpuInnerLoopBody e w0
        (updateSlot e1 81 (i + 1#64), w1)) 0 sw.toNat envInner0 { mem := m }).1
        77 (BitVec.ofNat 64 baseRow + 1#64))
      (fillRowPixels fbBase sx ((sy + BitVec.ofNat 64 baseRow) <<< 4)
        (BitVec.extractLsb' 0 32 newRgba) 0 sw.toNat m)
      (by simp only [updateSlot, show (6 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 6 (by omega)]; simp [envInner0, updateSlot, h6])
      (by simp only [updateSlot, show (15 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 15 (by omega)]; simp [envInner0, updateSlot, h15])
      (by simp only [updateSlot, show (24 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 24 (by omega)]; simp [envInner0, updateSlot, h24])
      (by simp only [updateSlot, show (46 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 46 (by omega)]; simp [envInner0, updateSlot, h46])
      (by simp only [updateSlot, show (47 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 47 (by omega)]; simp [envInner0, updateSlot, h47])
      (by simp only [updateSlot, show (48 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 48 (by omega)]; simp [envInner0, updateSlot, h48])
      (by simp only [updateSlot, show (74 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte]; rw [hinner.1 74 (by omega)]; simp [envInner0, updateSlot, h74])
      (by simp [updateSlot, hbv])
    have hmemEq : (evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt [] gpuInnerLoopBody e w0
        (updateSlot e1 81 (i + 1#64), w1)) 0 sw.toNat envInner0 { mem := m }).2 =
      { mem := fillRowPixels fbBase sx ((sy + BitVec.ofNat 64 baseRow) <<< 4)
          (BitVec.extractLsb' 0 32 newRgba) 0 sw.toNat m } := by
      cases hst : (evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt [] gpuInnerLoopBody e w0
        (updateSlot e1 81 (i + 1#64), w1)) 0 sw.toNat envInner0 { mem := m }).2
      have hm := hinner.2
      rw [hst] at hm
      exact congrArg World.mk hm
    rw [hmemEq]
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [hrec.1 s hs]
      simp only [updateSlot, beq_false_of_ne (show s ≠ 77 by omega), Bool.false_eq_true, ↓reduceIte]
      rw [hinner.1 s (by omega)]
      simp only [envInner0, updateSlot, beq_false_of_ne (show s ≠ 81 by omega),
        beq_false_of_ne (show s ≠ 80 by omega), beq_false_of_ne (show s ≠ 79 by omega),
        beq_false_of_ne (show s ≠ 78 by omega), Bool.false_eq_true, ↓reduceIte]
    · exact hrec.2

/-! ============================================================================
    SECTION 6: Six Frozen Exact Source Theorems Directly on `evalStoreWorldProg`
    ============================================================================ -/

private def gpuOp1CheckBody : StoreWorldStmt :=
  swThen gpuOp1If

private theorem eval_gpu_op1_to_ok_if (d io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 66 (gpuSlotVal d io 1#64 arg m) env →
      evalSWRet [] 53 [swSnd (swSnd (swSnd (swSnd gpuOp1CheckBody)))] env { mem := m } = rhs) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 1#64 arg m = rhs := by
  apply eval_gpu_prefix d io 1#64 arg m rhs
  intro _ h
  dsimp only [gpuOp1If, swSnd, osGpuCompositorSwProg]
  sw_if_t h
  dsimp only [flattenSWGo]
  sw_binop 56 h; sw_binop 57 h; sw_binop 58 h; sw_binop 59 h
  sw_binop 60 h; sw_binop 61 h; sw_binop 62 h; sw_binop 63 h
  sw_binop 64 h; sw_binop 65 h; sw_binop 66 h
  exact hcont _ h

/-- **Source Theorem 1 (`gpu_create_oob_exact`)**:
On `op = 1` (`CREATE_SURFACE`), whenever `¬ (ValidGpuSlot m io ∧ ValidGpuRect x y w h)`,
`evalStoreWorldProg osGpuCompositorSwProg` returns `-90` (`ERR_FB_OOB`) and leaves
memory `m` bit-for-bit unchanged. -/
theorem gpu_create_oob_exact (d io arg : BitVec 64) (m : Mem)
    (hoob : ¬ (ValidGpuSlot m io ∧
               ValidGpuRect (readU64 m (io + 16#64)) (readU64 m (io + 24#64))
                            (readU64 m (io + 32#64)) (readU64 m (io + 40#64)))) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 1#64 arg m =
      (BitVec.ofInt 64 (-90), m) := by
  apply eval_gpu_op1_to_ok_if d io arg m (BitVec.ofInt 64 (-90), m)
  intro _ h
  dsimp only [gpuOp1CheckBody, gpuOp1If, swSnd, swThen, osGpuCompositorSwProg]
  have hfalse : (gpuSlotVal d io 1#64 arg m 65 != 0#64) = false := by
    simp only [gpuSlotVal, BitVec.add_zero]
    by_cases hslot : (readU64 m io).toNat < 8
    · have hnr : ¬ ValidGpuRect (readU64 m (io + 16#64)) (readU64 m (io + 24#64))
          (readU64 m (io + 32#64)) (readU64 m (io + 40#64)) := fun hr => hoob ⟨hslot, hr⟩
      have hnbw : ¬ (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) |||
          (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
          (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))).toNat < 16 :=
        fun hbw => hnr ((validGpuRect_iff_bitwise _ _ _ _).mpr hbw)
      have hultF : BitVec.ult (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) |||
          (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
          (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))) 16#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; exact hnbw
      simp only [hultF, Bool.false_eq_true, ↓reduceIte]
      cases BitVec.ult (readU64 m io) 8#64 <;> rfl
    · have hultF : BitVec.ult (readU64 m io) 8#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; exact hslot
      simp only [hultF, Bool.false_eq_true, ↓reduceIte]
      cases BitVec.ult (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) |||
          (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
          (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
          (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))) 16#64 <;> rfl
  sw_if_f_by h => exact hfalse
  dsimp only [flattenSWGo]
  exact agree_copy_ret_done h (by decide)

/-- **Source Theorem 2 (`gpu_create_denied_exact`)**:
On `op = 1` (`CREATE_SURFACE`), when slot & rect are valid but the slot is already active
(`s_active ≠ 0`) and owned by a different SIP (`s_owner ≠ a1`), returns `-30` (`ERR_CAP_DENIED`)
and leaves memory `m` bit-for-bit unchanged. -/
theorem gpu_create_denied_exact (d io arg : BitVec 64) (m : Mem)
    (hslot : ValidGpuSlot m io)
    (hrect : ValidGpuRect (readU64 m (io + 16#64)) (readU64 m (io + 24#64))
                          (readU64 m (io + 32#64)) (readU64 m (io + 40#64)))
    (hocc : gpuSurfActive m d io ≠ 0#64)
    (hdiffOwn : gpuSurfOwner m d io ≠ readU64 m (io + 8#64)) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 1#64 arg m =
      (BitVec.ofInt 64 (-30), m) := by
  apply eval_gpu_op1_to_ok_if d io arg m (BitVec.ofInt 64 (-30), m)
  intro _ h
  dsimp only [gpuOp1CheckBody, gpuOp1If, swSnd, swThen, osGpuCompositorSwProg]
  have hok1 : (gpuSlotVal d io 1#64 arg m 65 != 0#64) = true := by
    have hbw := (validGpuRect_iff_bitwise _ _ _ _).mp hrect
    have h1 : BitVec.ult (readU64 m io) 8#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hslot
    have h2 : BitVec.ult (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) |||
        (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
        (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
        (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))) 16#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hbw
    simp only [gpuSlotVal, BitVec.add_zero, h1, h2, ↓reduceIte]; rfl
  sw_if_t_by h => exact hok1
  dsimp only [flattenSWGo]
  sw_binop 67 h; sw_binop 68 h
  have hcanF : (gpuSlotVal d io 1#64 arg m 67 != 0#64) = false := by
    unfold gpuSurfActive gpuSurfBase gpuSlotOff at hocc
    unfold gpuSurfOwner gpuSlotOff at hdiffOwn
    simp only [gpuSlotVal, BitVec.add_zero, beq_false_of_ne hocc, beq_false_of_ne hdiffOwn,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  sw_if_f_by h => exact hcanF
  dsimp only [flattenSWGo]
  exact agree_copy_ret_done h (by decide)

/-- **Source Theorem 3 (`gpu_create_accept_exact`)**:
On `op = 1` (`CREATE_SURFACE`), when slot & rect are valid and the slot is either free
(`s_active = 0`) or already owned by the requester (`s_owner = a1`), returns `0` and
produces `expectedCreateMem m d io` bit-for-bit. -/
theorem gpu_create_accept_exact (d io arg : BitVec 64) (m : Mem)
    (hslot : ValidGpuSlot m io)
    (hrect : ValidGpuRect (readU64 m (io + 16#64)) (readU64 m (io + 24#64))
                          (readU64 m (io + 32#64)) (readU64 m (io + 40#64)))
    (hcan : gpuSurfActive m d io = 0#64 ∨ gpuSurfOwner m d io = readU64 m (io + 8#64)) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 1#64 arg m =
      (0#64, expectedCreateMem m d io) := by
  apply eval_gpu_op1_to_ok_if d io arg m (0#64, expectedCreateMem m d io)
  intro _ h
  dsimp only [gpuOp1CheckBody, gpuOp1If, swSnd, swThen, osGpuCompositorSwProg]
  have hok1 : (gpuSlotVal d io 1#64 arg m 65 != 0#64) = true := by
    have hbw := (validGpuRect_iff_bitwise _ _ _ _).mp hrect
    have h1 : BitVec.ult (readU64 m io) 8#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hslot
    have h2 : BitVec.ult (((((readU64 m (io + 16#64) ||| readU64 m (io + 24#64)) |||
        (readU64 m (io + 32#64) - 1#64)) ||| (readU64 m (io + 40#64) - 1#64)) |||
        (readU64 m (io + 16#64) + (readU64 m (io + 32#64) - 1#64))) |||
        (readU64 m (io + 24#64) + (readU64 m (io + 40#64) - 1#64))) 16#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hbw
    simp only [gpuSlotVal, BitVec.add_zero, h1, h2, ↓reduceIte]; rfl
  sw_if_t_by h => exact hok1
  dsimp only [flattenSWGo]
  sw_binop 67 h; sw_binop 68 h
  have hcanT : (gpuSlotVal d io 1#64 arg m 67 != 0#64) = true := by
    unfold gpuSurfActive gpuSurfOwner gpuSurfBase gpuSlotOff at hcan
    rcases hcan with hfree | hsame
    · simp only [gpuSlotVal, BitVec.add_zero, hfree, beq_self_eq_true, ↓reduceIte]
      cases (readU64 m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 8#64)) == readU64 m (io + 8#64)) <;> rfl
    · simp only [gpuSlotVal, BitVec.add_zero, hsame, beq_self_eq_true, ↓reduceIte]
      cases (readU64 m (d + 64#64 + (readU64 m io <<< 6 &&& 0x1C0#64)) == 0#64) <;> rfl
  sw_if_t_by h => exact hcanT
  dsimp only [flattenSWGo]
  unfold expectedCreateMem gpuSlotOff
  sw_store64 h
  sw_store64 h
  -- Load surface_count at d + 16, unaffected by writes at d + 0 and d + 8
  sw_load64_by 69 h =>
    simp only [gpuSlotVal]
    have hd0 : d + 0#64 = d + BitVec.ofNat 64 0 := rfl
    rw [hd0]
    rw [readU64_writeU64_add_disjoint _ d 8 16 _ (by omega) (by omega)]
    rw [readU64_writeU64_add_disjoint _ d 0 16 _ (by omega) (by omega)]
  sw_binop 70 h
  sw_store64 h
  sw_binop 71 h
  sw_store64 h; sw_store64 h; sw_store64 h; sw_store64 h
  sw_store64 h; sw_store64 h; sw_store64 h; sw_store64 h
  rw [agree_copy_ret_done h (by decide)]
  simp only [gpuSlotVal, BitVec.add_zero]

private def gpuOp2If : StoreWorldStmt :=
  swSnd (swElse gpuOp1If)

private theorem eval_gpu_op2_to_cap_if (d io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hcont : ∀ env : SlotEnv, EnvAgreeOp2 74 (gpuSlotVal d io 2#64 arg m) env →
      evalSWRet [] 53 [swSnd (swSnd (swThen gpuOp2If))] env { mem := m } = rhs) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 2#64 arg m = rhs := by
  apply eval_gpu_prefix d io 2#64 arg m rhs
  intro _ h
  dsimp only [gpuOp1If, swSnd, osGpuCompositorSwProg]
  sw_if_f h
  dsimp only [flattenSWGo]
  have hp := envAgreeBelow_to_op2 h
  op2_binop 72 hp
  op2_if_t_by hp => rfl
  dsimp only [flattenSWGo]
  op2_binop 73 hp
  op2_binop 74 hp
  exact hcont _ hp

/-- **Source Theorem 4 (`gpu_composite_denied_exact`)**:
On `op = 2` (`UPDATE_AND_COMPOSITE`), whenever `¬ (ValidGpuSlot m io ∧ gpuSurfActive m d io = 1 ∧ gpuSurfOwner m d io = arg)`,
returns `-30` (`ERR_CAP_DENIED`) and leaves memory `m` bit-for-bit unchanged. -/
theorem gpu_composite_denied_exact (d io arg : BitVec 64) (m : Mem)
    (hdeny : ¬ (ValidGpuSlot m io ∧ gpuSurfActive m d io = 1#64 ∧ gpuSurfOwner m d io = arg)) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 2#64 arg m =
      (BitVec.ofInt 64 (-30), m) := by
  apply eval_gpu_op2_to_cap_if d io arg m (BitVec.ofInt 64 (-30), m)
  intro _ hp
  dsimp only [gpuOp2If, gpuOp1If, swSnd, swThen, swElse, osGpuCompositorSwProg]
  have hcapF : (gpuSlotVal d io 2#64 arg m 73 != 0#64) = false := by
    unfold ValidGpuSlot gpuSurfActive gpuSurfOwner gpuSurfBase gpuSlotOff at hdeny
    simp only [gpuSlotVal, BitVec.add_zero]
    by_cases hs : (readU64 m io).toNat < 8
    · by_cases ha : readU64 m (d + 64#64 + (readU64 m io <<< 6 &&& 0x1C0#64)) = 1#64
      · have ho : readU64 m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 8#64)) ≠ arg :=
          fun h => hdeny ⟨hs, ha, h⟩
        simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
        cases BitVec.ult (readU64 m io) 8#64 <;>
          cases (readU64 m (d + 64#64 + (readU64 m io <<< 6 &&& 0x1C0#64)) == 1#64) <;> rfl
      · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
        cases BitVec.ult (readU64 m io) 8#64 <;>
          cases (readU64 m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 8#64)) == arg) <;> rfl
    · have hultF : BitVec.ult (readU64 m io) 8#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; exact hs
      simp only [hultF, Bool.false_eq_true, ↓reduceIte]
      cases (readU64 m (d + 64#64 + (readU64 m io <<< 6 &&& 0x1C0#64)) == 1#64) <;>
        cases (readU64 m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 8#64)) == arg) <;> rfl
  op2_if_f_by hp => exact hcapF
  dsimp only [flattenSWGo]
  exact op2_copy_ret_done hp (by decide)

private theorem op2_forLoop_mul_done (fbBase sx sy sw sh newRgba : BitVec 64)
    (env : SlotEnv) (m : Mem)
    (h6  : env 6  = 2#64)
    (h15 : env 15 = 0x3FC#64)
    (h24 : env 24 = fbBase)
    (h46 : env 46 = sx)
    (h47 : env 47 = sy)
    (h48 : env 48 = sw)
    (h49 : env 49 = sh)
    (h74 : env 74 = newRgba) :
    evalSWRet [] 53 [.forLoop 49 77 gpuOuterLoopBody, .binOp .mul 53 48 49] env { mem := m } =
      (sw * sh, fillRectPixels fbBase sx sy sw.toNat (BitVec.extractLsb' 0 32 newRgba) 0 sh.toNat m) := by
  dsimp only [evalSWRet, evalSWList]
  have hfl : evalStoreWorldStmt [] (.forLoop 49 77 gpuOuterLoopBody) env { mem := m } =
      evalSWForIter (fun i e w0 =>
        let (e1, w1) := evalStoreWorldStmt [] gpuOuterLoopBody e w0
        (updateSlot e1 77 (i + 1#64), w1)) 0 sh.toNat (updateSlot env 77 0#64) { mem := m } := by
    dsimp only [evalStoreWorldStmt]
    rw [h49]
  rw [hfl]
  have hloop := eval_gpu_outer_loop_iter fbBase sx sy sw newRgba 0 sh.toNat (updateSlot env 77 0#64) m
    (by simp only [updateSlot, show (6 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h6])
    (by simp only [updateSlot, show (15 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h15])
    (by simp only [updateSlot, show (24 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h24])
    (by simp only [updateSlot, show (46 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h46])
    (by simp only [updateSlot, show (47 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h47])
    (by simp only [updateSlot, show (48 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h48])
    (by simp only [updateSlot, show (74 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h74])
    (by simp only [updateSlot, beq_self_eq_true, ↓reduceIte])
  dsimp only [evalStoreWorldStmt, evalScalarBinOp]
  simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
  have h48' : (evalSWForIter (fun i e w0 =>
      let (e1, w1) := evalStoreWorldStmt [] gpuOuterLoopBody e w0
      (updateSlot e1 77 (i + 1#64), w1)) 0 sh.toNat (updateSlot env 77 0#64) { mem := m }).1 48 = sw := by
    rw [hloop.1 48 (by omega)]
    simp only [updateSlot, show (48 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h48]
  have h49' : (evalSWForIter (fun i e w0 =>
      let (e1, w1) := evalStoreWorldStmt [] gpuOuterLoopBody e w0
      (updateSlot e1 77 (i + 1#64), w1)) 0 sh.toNat (updateSlot env 77 0#64) { mem := m }).1 49 = sh := by
    rw [hloop.1 49 (by omega)]
    simp only [updateSlot, show (49 == 77) = false by decide, Bool.false_eq_true, ↓reduceIte, h49]
  exact Prod.ext (by rw [h48', h49']) hloop.2

/-- **Source Theorem 5 (`gpu_composite_accept_exact`)**:
On `op = 2` (`UPDATE_AND_COMPOSITE`), when slot is valid, surface is active (`s_active = 1`),
and `caller_sip` (`arg`) matches `s_owner`, returns `sw * sh` (exact pixel count) and
produces `expectedCompositeMem m d io` bit-for-bit. -/
theorem gpu_composite_accept_exact (d io arg : BitVec 64) (m : Mem)
    (hslot : ValidGpuSlot m io)
    (hact : gpuSurfActive m d io = 1#64)
    (hown : gpuSurfOwner m d io = arg) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io 2#64 arg m =
      (gpuSurfW m d io * gpuSurfH m d io, expectedCompositeMem m d io) := by
  apply eval_gpu_op2_to_cap_if d io arg m
    (gpuSurfW m d io * gpuSurfH m d io, expectedCompositeMem m d io)
  intro _ hp
  dsimp only [gpuOp2If, gpuOp1If, swSnd, swThen, swElse, osGpuCompositorSwProg]
  have hcapT : (gpuSlotVal d io 2#64 arg m 73 != 0#64) = true := by
    unfold ValidGpuSlot at hslot
    unfold gpuSurfActive gpuSurfBase gpuSlotOff at hact
    unfold gpuSurfOwner gpuSlotOff at hown
    have h1 : BitVec.ult (readU64 m io) 8#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hslot
    simp only [gpuSlotVal, BitVec.add_zero, h1, hact, hown, beq_self_eq_true, ↓reduceIte]
    rfl
  op2_if_t_by hp => exact hcapT
  dsimp only [flattenSWGo]
  op2_binop 75 hp
  op2_store64 hp
  -- Load frame_seq at d + 40, unaffected by surface rgba write at d + 64 + (o0 + 48)
  op2_load64_by 76 hp =>
    simp only [gpuSlotVal, BitVec.add_zero]
    have hdisj := readU64_writeU64_surf_vs_hdr m d (readU64 m io) (readU64 m (io + 8#64) &&& 0xFFFFFFFF#64)
    unfold gpuSlotOff at hdisj
    exact hdisj.symm
  op2_binop 77 hp
  op2_store64 hp
  -- Now at: [.forLoop 49 77 gpuOuterLoopBody, .binOp .mul 53 48 49]
  unfold expectedCompositeMem gpuSurfW gpuSurfH gpuSlotOff
  change evalSWRet [] 53 [.forLoop 49 77 gpuOuterLoopBody, .binOp .mul 53 48 49] _ { mem := _ } = _
  rw [op2_forLoop_mul_done (d + 1088#64)
    (readU64 m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 16#64)))
    (readU64 m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 24#64)))
    (BitVec.zeroExtend 64 (readU8Bv m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 32#64))))
    (BitVec.zeroExtend 64 (readU8Bv m (d + 64#64 + ((readU64 m io <<< 6 &&& 0x1C0#64) + 40#64))))
    (readU64 m (io + 8#64) &&& 0xFFFFFFFF#64) _ _
    (by rw [hp 6 (by decide)]; rfl)
    (by rw [hp 15 (by decide)]; rfl)
    (by rw [hp 24 (by decide)]; rfl)
    (by rw [hp 46 (by decide)]; simp only [gpuSlotVal, BitVec.add_zero])
    (by rw [hp 47 (by decide)]; simp only [gpuSlotVal, BitVec.add_zero])
    (by rw [hp 48 (by decide)]; simp only [gpuSlotVal, BitVec.add_zero])
    (by rw [hp 49 (by decide)]; simp only [gpuSlotVal, BitVec.add_zero])
    (by rw [hp 74 (by decide)]; rfl)]
  simp only [gpuSlotVal, BitVec.add_zero]

private theorem eval_invalid_op_tail {op : BitVec 64} {env : SlotEnv} {w : World}
    {t2 t3 t4 : StoreWorldStmt}
    (h2v : env 2 = op) (h6v : env 6 = 2#64) (h53v : env 53 = BitVec.ofInt 64 (-2))
    (h2 : op ≠ 2#64) (h3 : op ≠ 3#64) (h4 : op ≠ 4#64) :
    evalSWRet [] 53
      [.binOp .eq 71 2 6,
       .ifNz 71 t2
         (.pair (.setConst 86 3#64)
           (.pair (.binOp .eq 87 2 86)
             (.ifNz 87 t3
               (.pair (.setConst 103 4#64)
                 (.pair (.binOp .eq 104 2 103)
                   (.ifNz 104 t4 .nop))))))] env w = (BitVec.ofInt 64 (-2), w.mem) := by
  dsimp only [evalSWRet, evalSWList]
  have s1 : evalStoreWorldStmt [] (.binOp .eq 71 2 6) env w = (updateSlot env 71 0#64, w) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, h2v, h6v, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
  rw [s1]
  have s2 : evalStoreWorldStmt [] (.ifNz 71 t2 (.pair (.setConst 86 3#64) (.pair (.binOp .eq 87 2 86)
      (.ifNz 87 t3 (.pair (.setConst 103 4#64) (.pair (.binOp .eq 104 2 103) (.ifNz 104 t4 .nop)))))))
      (updateSlot env 71 0#64) w =
      evalStoreWorldStmt [] (.pair (.setConst 86 3#64) (.pair (.binOp .eq 87 2 86)
        (.ifNz 87 t3 (.pair (.setConst 103 4#64) (.pair (.binOp .eq 104 2 103) (.ifNz 104 t4 .nop))))))
        (updateSlot env 71 0#64) w := by
    simp only [evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte]; rfl
  rw [s2]
  have s3 : evalStoreWorldStmt [] (.pair (.setConst 86 3#64) (.pair (.binOp .eq 87 2 86)
      (.ifNz 87 t3 (.pair (.setConst 103 4#64) (.pair (.binOp .eq 104 2 103) (.ifNz 104 t4 .nop))))))
      (updateSlot env 71 0#64) w =
      evalStoreWorldStmt [] (.pair (.setConst 103 4#64) (.pair (.binOp .eq 104 2 103) (.ifNz 104 t4 .nop)))
        (updateSlot (updateSlot (updateSlot env 71 0#64) 86 3#64) 87 0#64) w := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
      show (2 == 86) = false by decide, show (2 == 71) = false by decide, h2v,
      beq_false_of_ne h3, Bool.false_eq_true]; rfl
  rw [s3]
  have s4 : evalStoreWorldStmt [] (.pair (.setConst 103 4#64) (.pair (.binOp .eq 104 2 103) (.ifNz 104 t4 .nop)))
      (updateSlot (updateSlot (updateSlot env 71 0#64) 86 3#64) 87 0#64) w =
      (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot env 71 0#64) 86 3#64) 87 0#64) 103 4#64) 104 0#64, w) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte,
      show (2 == 103) = false by decide, show (2 == 87) = false by decide,
      show (2 == 86) = false by decide, show (2 == 71) = false by decide, h2v,
      beq_false_of_ne h4, Bool.false_eq_true]; rfl
  rw [s4]
  simp only [updateSlot, show (53 == 104) = false by decide, show (53 == 103) = false by decide,
    show (53 == 87) = false by decide, show (53 == 86) = false by decide,
    show (53 == 71) = false by decide, Bool.false_eq_true, ↓reduceIte, h53v]

/-- **Source Theorem 6 (`gpu_invalid_op_exact`)**:
Whenever `op ∉ {1, 2, 3, 4}`, `evalStoreWorldProg osGpuCompositorSwProg` returns `-2`
(`ERR_INVALID_OP`) and leaves memory `m` bit-for-bit unchanged. -/
theorem gpu_invalid_op_exact (d io op arg : BitVec 64) (m : Mem)
    (h1 : op ≠ 1#64) (h2 : op ≠ 2#64) (h3 : op ≠ 3#64) (h4 : op ≠ 4#64) :
    evalStoreWorldProg osGpuCompositorSwProg [] d io op arg m =
      (BitVec.ofInt 64 (-2), m) := by
  apply eval_gpu_prefix d io op arg m (BitVec.ofInt 64 (-2), m)
  intro env h
  dsimp only [gpuOp1If, swSnd, osGpuCompositorSwProg]
  have hop1F : (gpuSlotVal d io op arg m 54 != 0#64) = false := by
    simp only [gpuSlotVal, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]; rfl
  sw_if_f_by h => exact hop1F
  dsimp only [flattenSWGo]
  exact eval_invalid_op_tail (h 2 (by decide)) (h 6 (by decide)) (h 53 (by decide)) h2 h3 h4

/-! ============================================================================
    SECTION 7: Reflective Byte Validation & Connected End-to-End Release Theorem
               on the Exact `4,070` Final R5-HW PVH ELF Bytes (`0x0020e000`)
    ============================================================================ -/

/-- Reflective validation of the exact `4,070` machine-code bytes from `0x0020e000`
against `osGpuCompositorSwProg` by pure kernel reduction (`rfl`). -/
theorem osGpuCompositor_validate_linked :
    validateStoreWorldLinked osGpuCompositorSwProg [] osGpuCompositorChunks osGpuCompositorChunks = true := rfl

/-- Reflective safety & definite-assignment validation of `osGpuCompositorSwProg` under
`osGpuCompositorEntryPre` by pure kernel reduction (`rfl`). -/
theorem osGpuCompositor_check_safe :
    checkStoreWorldSafe osGpuCompositorSwProg [] osGpuCompositorEntryPre = true := rfl

/-- Exact static stack bound (`872 B = 8 + 864`) of `osGpuCompositorSwProg` by `rfl`. -/
theorem osGpuCompositor_static_stack_bound :
    swStaticStackBound osGpuCompositorSwProg [] = 872 := rfl

/-- Constructive non-vacuity of `osGpuCompositorEntryPre` (`checkSWEntryPreSat_sound`). -/
theorem osGpuCompositor_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      SWEntryPreSat osGpuCompositorEntryPre init writable :=
  checkSWEntryPreSat_sound osGpuCompositorEntryPre rfl

/-- Exact `sw_store_world_pcc_sound` theorem shape directly on `osGpuCompositorSwProg` and
the `4,070` machine-code bytes extracted from `0x0020e000` of the final R5-HW PVH ELF. -/
theorem osGpuCompositor_byte_refinement_sound
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 872 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osGpuCompositorEntryPre init writable) :
    let spec := evalStoreWorldProg osGpuCompositorSwProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked osGpuCompositorChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound osGpuCompositorSwProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 872 := by
  have hstack' : swStaticStackBound osGpuCompositorSwProg ([].map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    exact hstack
  have hsafe := checkStoreWorldSafe_sound osGpuCompositorSwProg [] osGpuCompositorEntryPre
    osGpuCompositor_check_safe init writable hpre
  have hres := validateStoreWorldLinked_sound osGpuCompositorSwProg []
    osGpuCompositorChunks osGpuCompositorChunks
    osGpuCompositor_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [osGpuCompositor_static_stack_bound] at hres
  exact hres

/-- Case selector for the 6 frozen end-to-end GPU compositor behaviors on the final
R5-HW PVH ELF bytes (`0x0020e000`, `4,070 B`). -/
inductive GpuFrozenCase where
  | createOob
  | createDenied
  | createAccept
  | compositeDenied
  | compositeAccept
  | invalidOp
  deriving DecidableEq, Repr

/-- Independently specified case preconditions on `init : MemAbiInitState`. -/
def GpuCasePrecond (c : GpuFrozenCase) (init : MemAbiInitState) : Prop :=
  GpuIoLayout init.rdi init.rsi ∧
  match c with
  | .createOob =>
      init.rdx = 1#64 ∧
      ¬ (ValidGpuSlot init.mem0 init.rsi ∧
         ValidGpuRect (readU64 init.mem0 (init.rsi + 16#64)) (readU64 init.mem0 (init.rsi + 24#64))
                      (readU64 init.mem0 (init.rsi + 32#64)) (readU64 init.mem0 (init.rsi + 40#64)))
  | .createDenied =>
      init.rdx = 1#64 ∧
      ValidGpuSlot init.mem0 init.rsi ∧
      ValidGpuRect (readU64 init.mem0 (init.rsi + 16#64)) (readU64 init.mem0 (init.rsi + 24#64))
                   (readU64 init.mem0 (init.rsi + 32#64)) (readU64 init.mem0 (init.rsi + 40#64)) ∧
      gpuSurfActive init.mem0 init.rdi init.rsi ≠ 0#64 ∧
      gpuSurfOwner init.mem0 init.rdi init.rsi ≠ readU64 init.mem0 (init.rsi + 8#64)
  | .createAccept =>
      init.rdx = 1#64 ∧
      ValidGpuSlot init.mem0 init.rsi ∧
      ValidGpuRect (readU64 init.mem0 (init.rsi + 16#64)) (readU64 init.mem0 (init.rsi + 24#64))
                   (readU64 init.mem0 (init.rsi + 32#64)) (readU64 init.mem0 (init.rsi + 40#64)) ∧
      (gpuSurfActive init.mem0 init.rdi init.rsi = 0#64 ∨
       gpuSurfOwner init.mem0 init.rdi init.rsi = readU64 init.mem0 (init.rsi + 8#64))
  | .compositeDenied =>
      init.rdx = 2#64 ∧
      ¬ (ValidGpuSlot init.mem0 init.rsi ∧
         gpuSurfActive init.mem0 init.rdi init.rsi = 1#64 ∧
         gpuSurfOwner init.mem0 init.rdi init.rsi = init.rcx)
  | .compositeAccept =>
      init.rdx = 2#64 ∧
      ValidGpuSlot init.mem0 init.rsi ∧
      gpuSurfActive init.mem0 init.rdi init.rsi = 1#64 ∧
      gpuSurfOwner init.mem0 init.rdi init.rsi = init.rcx
  | .invalidOp =>
      init.rdx ≠ 1#64 ∧ init.rdx ≠ 2#64 ∧ init.rdx ≠ 3#64 ∧ init.rdx ≠ 4#64

/-- Exact expected hardware return register `post.rax` for each frozen GPU case. -/
def gpuExpectedRax (c : GpuFrozenCase) (m : Mem) (d io : BitVec 64) : BitVec 64 :=
  match c with
  | .createOob       => BitVec.ofInt 64 (-90)
  | .createDenied    => BitVec.ofInt 64 (-30)
  | .createAccept    => 0#64
  | .compositeDenied => BitVec.ofInt 64 (-30)
  | .compositeAccept => gpuSurfW m d io * gpuSurfH m d io
  | .invalidOp       => BitVec.ofInt 64 (-2)

/-- Exact expected hardware post-memory `post.mem` for each frozen GPU case. -/
def gpuExpectedMem (c : GpuFrozenCase) (m : Mem) (d io : BitVec 64) : Mem :=
  match c with
  | .createOob       => m
  | .createDenied    => m
  | .createAccept    => expectedCreateMem m d io
  | .compositeDenied => m
  | .compositeAccept => expectedCompositeMem m d io
  | .invalidOp       => m

/-- **CONNECTED END-TO-END RELEASE THEOREM (`os_gpu_compositor_connected_e2e_certified`)**:
Composes ALL 6 frozen source theorems (`gpu_create_oob_exact`, `gpu_create_denied_exact`,
`gpu_create_accept_exact`, `gpu_composite_denied_exact`, `gpu_composite_accept_exact`,
`gpu_invalid_op_exact`) directly with `X86_64StoreWorldSem.validateStoreWorldLinked_sound`
on the exact `4,070` machine-code bytes extracted from `0x0020e000` of the final R5-HW PVH ELF.

Preserves ABI alignment (`rsp0 % 16 = 8`), static stack bound (`872 B`), `StackMemDisjoint`,
`SWEntryPreSat`, arbitrary `stackMem0`, and universal caller-saved `havoc`, concluding
existence of a halted `ExecStoreWorldLinked` execution with exact case-specific `post.rax`,
pointwise `post.mem`, `memFramePreserved`, callee-saved registers, return address, and
`maxStackUsed ≤ 872`. -/
theorem os_gpu_compositor_connected_e2e_certified
    (c : GpuFrozenCase)
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 872 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osGpuCompositorEntryPre init writable)
    (hcase : GpuCasePrecond c init) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked osGpuCompositorChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound osGpuCompositorSwProg [] init ∧
        post.halted = true ∧
        post.rax = gpuExpectedRax c init.mem0 init.rdi init.rsi ∧
        (∀ addr : BitVec 64, post.mem addr = gpuExpectedMem c init.mem0 init.rdi init.rsi addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 872 := by
  intro havoc
  have hbyte := osGpuCompositor_byte_refinement_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hbyte with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  rcases hcase with ⟨_hlayout, hbranch⟩
  have hspec :
      evalStoreWorldProg osGpuCompositorSwProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 =
      (gpuExpectedRax c init.mem0 init.rdi init.rsi, gpuExpectedMem c init.mem0 init.rdi init.rsi) := by
    cases c with
    | createOob =>
      rcases hbranch with ⟨hop, hoob⟩
      rw [hop]
      exact gpu_create_oob_exact init.rdi init.rsi init.rcx init.mem0 hoob
    | createDenied =>
      rcases hbranch with ⟨hop, hslot, hrect, hocc, hdiff⟩
      rw [hop]
      exact gpu_create_denied_exact init.rdi init.rsi init.rcx init.mem0 hslot hrect hocc hdiff
    | createAccept =>
      rcases hbranch with ⟨hop, hslot, hrect, hcan⟩
      rw [hop]
      exact gpu_create_accept_exact init.rdi init.rsi init.rcx init.mem0 hslot hrect hcan
    | compositeDenied =>
      rcases hbranch with ⟨hop, hdeny⟩
      rw [hop]
      exact gpu_composite_denied_exact init.rdi init.rsi init.rcx init.mem0 hdeny
    | compositeAccept =>
      rcases hbranch with ⟨hop, hslot, hact, hown⟩
      rw [hop]
      exact gpu_composite_accept_exact init.rdi init.rsi init.rcx init.mem0 hslot hact hown
    | invalidOp =>
      rcases hbranch with ⟨h1, h2, h3, h4⟩
      exact gpu_invalid_op_exact init.rdi init.rsi init.rdx init.rcx init.mem0 h1 h2 h3 h4
  have hrax' : post.rax = gpuExpectedRax c init.mem0 init.rdi init.rsi := by
    rw [hrax, hspec]
  have hmemPt' : ∀ addr : BitVec 64, post.mem addr = gpuExpectedMem c init.mem0 init.rdi init.rsi addr := by
    intro addr
    rw [hmemPt addr, hspec]
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax', hmemPt', hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-! ============================================================================
    SECTION 8: Constructive Non-Vacuity Witnesses (All 6 Cases)
    ============================================================================ -/

def witnessDispBase : BitVec 64 := 0x100000#64
def witnessIoBase : BitVec 64 := 0x200000#64
def witnessRsp0 : BitVec 64 := 0x300008#64
def witnessStackLimit : Nat := 1024
def witnessRanges : List MemRange := [(witnessDispBase, 4096#64), (witnessIoBase, 64#64)]

def mkWitnessInit (op arg : BitVec 64) (m : Mem) : MemAbiInitState where
  rdi := witnessDispBase
  rsi := witnessIoBase
  rdx := op
  rcx := arg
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

private theorem witness_layout_ok : GpuIoLayout witnessDispBase witnessIoBase := by
  unfold GpuIoLayout witnessDispBase witnessIoBase
  decide

private theorem witness_abi_ok (op arg : BitVec 64) (m : Mem) :
    (mkWitnessInit op arg m).rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint (mkWitnessInit op arg m).rsp0 witnessStackLimit
      (mkWitnessInit op arg m).readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre (mkWitnessInit op arg m) witnessRanges := by
  refine ⟨by dsimp only [mkWitnessInit, witnessRsp0]; decide,
          by dsimp only [witnessStackLimit]; decide, ?_, ?_⟩
  · unfold StackMemDisjoint stackRange
    dsimp only [mkWitnessInit, witnessRanges, witnessRsp0, witnessStackLimit, witnessDispBase, witnessIoBase]
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · unfold SWEntryPreSat SWEntryPreSatRaw
    dsimp only [osGpuCompositorEntryPre, mkWitnessInit, witnessRanges, witnessDispBase, witnessIoBase]
    refine ⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change 4096 < 2 ^ 62 ∧
        spanInRanges witnessDispBase 4096#64 witnessRanges ∧
        spanInRanges witnessDispBase 4096#64 witnessRanges
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · change 64 < 2 ^ 62 ∧
        spanInRanges witnessIoBase 64#64 witnessRanges ∧
        spanInRanges witnessIoBase 64#64 witnessRanges
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩

/-- Compact flat little-endian memory builder for fast O(1) witness evaluation. -/
def memOfWords (words : List (BitVec 64 × BitVec 64)) : Mem :=
  fun addr =>
    match words.find? (fun p => BitVec.ult (addr - p.1) 8#64) with
    | some (base, v) => UInt8.ofBitVec (BitVec.extractLsb' (8 * (addr - base).toNat) 8 v)
    | none => 0

def witnessMemCreateOob : Mem :=
  memOfWords [
    (witnessIoBase,         3#64),
    (witnessIoBase + 16#64, 14#64),
    (witnessIoBase + 24#64, 2#64),
    (witnessIoBase + 32#64, 3#64),  -- 14 + 3 = 17 > 16
    (witnessIoBase + 40#64, 2#64)
  ]

def witnessMemCreateDenied : Mem :=
  memOfWords [
    (witnessDispBase + 192#64, 1#64),   -- slot 2 active
    (witnessDispBase + 200#64, 101#64), -- slot 2 owner = 101
    (witnessIoBase,            2#64),
    (witnessIoBase + 8#64,     202#64), -- requester = 202 ≠ 101
    (witnessIoBase + 16#64,    4#64),
    (witnessIoBase + 24#64,    4#64),
    (witnessIoBase + 32#64,    4#64),
    (witnessIoBase + 40#64,    4#64)
  ]

def witnessMemCreateAccept : Mem :=
  memOfWords [
    (witnessDispBase + 16#64,  0xFFFFFFFFFFFFFFFF#64),
    (witnessIoBase,            5#64),
    (witnessIoBase + 8#64,     77#64),
    (witnessIoBase + 16#64,    12#64),
    (witnessIoBase + 24#64,    13#64),
    (witnessIoBase + 32#64,    4#64),
    (witnessIoBase + 40#64,    3#64),
    (witnessIoBase + 48#64,    0x123456789ABCDEF0#64),
    (witnessIoBase + 56#64,    9#64)
  ]

def witnessMemCompositeDenied : Mem :=
  memOfWords [
    (witnessDispBase + 128#64, 1#64),  -- slot 1 active
    (witnessDispBase + 136#64, 77#64), -- slot 1 owner = 77
    (witnessIoBase,            1#64),
    (witnessIoBase + 8#64,     0xAABBCCDD#64)
  ]

def witnessMemCompositeAccept : Mem :=
  memOfWords [
    (witnessDispBase + 40#64,  0xFFFFFFFFFFFFFFFF#64), -- frame_seq wraps to 0
    (witnessDispBase + 320#64, 1#64),  -- slot 4 active (64 + 4*64 = 320)
    (witnessDispBase + 328#64, 77#64), -- slot 4 owner = 77
    (witnessDispBase + 336#64, 10#64), -- sx = 10
    (witnessDispBase + 344#64, 5#64),  -- sy = 5
    (witnessDispBase + 352#64, 2#64),  -- sw = 2
    (witnessDispBase + 360#64, 3#64),  -- sh = 3
    (witnessIoBase,            4#64),
    (witnessIoBase + 8#64,     0xDEAD000011223344#64)
  ]

def witnessMemInvalidOp : Mem :=
  memOfWords [(witnessIoBase, 0#64)]

/-- Constructive non-vacuity witness 1: `createOob` (`x=14, w=3`). -/
theorem gpu_witness_create_oob :
    let init := mkWitnessInit 1#64 0#64 witnessMemCreateOob
    init.rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre init witnessRanges ∧
    GpuCasePrecond .createOob init := by
  rcases witness_abi_ok 1#64 0#64 witnessMemCreateOob with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, rfl, ?_⟩
  unfold ValidGpuSlot ValidGpuRect
  decide

/-- Constructive non-vacuity witness 2: `createDenied` (cross-SIP overwrite). -/
theorem gpu_witness_create_denied :
    let init := mkWitnessInit 1#64 0#64 witnessMemCreateDenied
    init.rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre init witnessRanges ∧
    GpuCasePrecond .createDenied init := by
  rcases witness_abi_ok 1#64 0#64 witnessMemCreateDenied with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, rfl, ?_, ?_, ?_, ?_⟩
  · unfold ValidGpuSlot; decide
  · unfold ValidGpuRect; decide
  · unfold gpuSurfActive gpuSurfBase gpuSlotOff; decide
  · unfold gpuSurfOwner gpuSlotOff; decide

/-- Constructive non-vacuity witness 3: `createAccept` (fresh slot 5, `surface_count` wraps to `0`). -/
theorem gpu_witness_create_accept :
    let init := mkWitnessInit 1#64 0#64 witnessMemCreateAccept
    init.rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre init witnessRanges ∧
    GpuCasePrecond .createAccept init := by
  rcases witness_abi_ok 1#64 0#64 witnessMemCreateAccept with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, rfl, ?_, ?_, Or.inl ?_⟩
  · unfold ValidGpuSlot; decide
  · unfold ValidGpuRect; decide
  · unfold gpuSurfActive gpuSurfBase gpuSlotOff; decide

/-- Constructive non-vacuity witness 4: `compositeDenied` (`caller_sip = 999 ≠ 77`). -/
theorem gpu_witness_composite_denied :
    let init := mkWitnessInit 2#64 999#64 witnessMemCompositeDenied
    init.rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre init witnessRanges ∧
    GpuCasePrecond .compositeDenied init := by
  rcases witness_abi_ok 2#64 999#64 witnessMemCompositeDenied with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, rfl, ?_⟩
  unfold ValidGpuSlot gpuSurfActive gpuSurfOwner gpuSurfBase gpuSlotOff
  decide

/-- Constructive non-vacuity witness 5: `compositeAccept` (2×3 rect at `(10, 5)`,
`rax = 6`, exact pixel `(10, 5)` and `(11, 7)` written with `0x11223344`). -/
theorem gpu_witness_composite_accept :
    let init := mkWitnessInit 2#64 77#64 witnessMemCompositeAccept
    let mPost := expectedCompositeMem witnessMemCompositeAccept witnessDispBase witnessIoBase
    init.rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre init witnessRanges ∧
    GpuCasePrecond .compositeAccept init ∧
    gpuExpectedRax .compositeAccept witnessMemCompositeAccept witnessDispBase witnessIoBase = 6#64 ∧
    readU32 mPost (witnessDispBase + 1088#64 + BitVec.ofNat 64 ((5 * 16 + 10) * 4)) = 0x11223344#32 ∧
    readU32 mPost (witnessDispBase + 1088#64 + BitVec.ofNat 64 ((7 * 16 + 11) * 4)) = 0x11223344#32 := by
  rcases witness_abi_ok 2#64 77#64 witnessMemCompositeAccept with ⟨h1, h2, h3, h4⟩
  have hrect : ValidGpuRect (gpuSurfX witnessMemCompositeAccept witnessDispBase witnessIoBase)
      (gpuSurfY witnessMemCompositeAccept witnessDispBase witnessIoBase)
      (gpuSurfW witnessMemCompositeAccept witnessDispBase witnessIoBase)
      (gpuSurfH witnessMemCompositeAccept witnessDispBase witnessIoBase) := by
    unfold ValidGpuRect gpuSurfX gpuSurfY gpuSurfW gpuSurfH gpuSlotOff; decide
  have hp1 := expectedCompositeMem_pixel_written witnessMemCompositeAccept witnessDispBase witnessIoBase
    hrect 5 10 (by unfold gpuSurfY gpuSlotOff; decide) (by unfold gpuSurfY gpuSurfH gpuSlotOff; decide)
    (by unfold gpuSurfX gpuSlotOff; decide) (by unfold gpuSurfX gpuSurfW gpuSlotOff; decide)
  have hp2 := expectedCompositeMem_pixel_written witnessMemCompositeAccept witnessDispBase witnessIoBase
    hrect 7 11 (by unfold gpuSurfY gpuSlotOff; decide) (by unfold gpuSurfY gpuSurfH gpuSlotOff; decide)
    (by unfold gpuSurfX gpuSlotOff; decide) (by unfold gpuSurfX gpuSurfW gpuSlotOff; decide)
  refine ⟨h1, h2, h3, h4, ⟨witness_layout_ok, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold ValidGpuSlot; decide
  · unfold gpuSurfActive gpuSurfBase gpuSlotOff; decide
  · unfold gpuSurfOwner gpuSlotOff; decide
  · unfold gpuExpectedRax gpuSurfW gpuSurfH gpuSlotOff; decide
  · rw [hp1]; decide
  · rw [hp2]; decide

/-- Constructive non-vacuity witness 6: `invalidOp` (`op = 99`). -/
theorem gpu_witness_invalid_op :
    let init := mkWitnessInit 99#64 0#64 witnessMemInvalidOp
    init.rsp0.toNat % 16 = 8 ∧
    872 ≤ witnessStackLimit ∧
    StackMemDisjoint init.rsp0 witnessStackLimit init.readable witnessRanges ∧
    SWEntryPreSat osGpuCompositorEntryPre init witnessRanges ∧
    GpuCasePrecond .invalidOp init := by
  rcases witness_abi_ok 99#64 0#64 witnessMemInvalidOp with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, witness_layout_ok, ?_, ?_, ?_, ?_⟩ <;> decide

end NobleGpuConnectedE2E
