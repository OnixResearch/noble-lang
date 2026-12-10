/-
  NoblePackedRelPtrE2E.lean
  =========================
  Wave 15 Goose-Inspired Track #2:
  Variable-Size Inline Packed Records (`Shape..`), Narrow 4-Byte Position-Independent
  Relative Links (`T&<u32>?`), In-Place Destination Construction, & Zero-Copy Verified
  `from_bytes` — End-to-End Hardware Machine-Byte Proof (`packed_relptr_arena_exec`).

  Artifacts Certified (5,054 B Register-Allocated x86-64 Machine Binary):
    - Kernel source: `kernels/data/packed_relptr_arena.nssa`
      (SSA BLAKE3 `55e9dadf00ae84d6e549793f542b6578ba24c73a03f792b1acc3459380ef66de`,
       197 slots, 320 B spill frame, 368 B static stack, 5 saved callee-saved GPRs).
    - Compiled by `noble-lower compile-store-world-regalloc --canonical-linked-pcc`
      (-38.84% code size vs 8,264 B stack baseline, -79.80% spill frame vs 1,584 B).

  Flagship Exported Theorems (Pure Lean 4.35, Triple-Kernel Verified):
    1. `packedRelPtr_validated`, `packedRelPtr_safe`, `packedRelPtr_static_stack`
    2. `barrettDiv12_exact`, `barrettDiv12_divides_iff`, `single_bit_flip_not_div12`
    3. `relptr_no_cycles`, `verify_from_bytes_acyclic_and_safe`
    4. `relptr_base_relocation_invariant`
    5. `packed_records_density_and_eval_sound`
    6. `evalStoreWorldProg_packedRelPtr_reloc`
    7. `packed_relptr_regalloc_pcc_sound`
    8. `packed_relptr_hardware_relocation_invariance`
    9. `packed_relptr_regalloc_pcc_nonvacuous`
   10. `neg_packed_relptr_1bit_code_tamper_rejected`

  Verification Discipline:
    - Imports `X86_64StoreWorldSem` and `X86_64RegAllocLinkedSem` strictly read-only.
    - Pure Lean 4.35 kernel proofs; exported axioms strictly subset of
      `["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
      `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import X86_64RegAllocLinkedSem

namespace NoblePackedRelPtrE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem
open X86_64RegAllocSem (Gpr)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Verbatim StoreWorldProg, StoreWorldEntryPre, RALinkedPlan &
               5,054-Byte Register-Allocated x86-64 Machine Binary
    ============================================================================ -/

def packedRelPtrProg : StoreWorldProg where
  numSlots := 197
  frameBytes := 1584
  retSlot := 33
  body :=
    .pair
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 4 (0x0000000000000000#64))
              (.setConst 5 (0x0000000000000001#64)))
            (.pair
              (.setConst 6 (0x0000000000000002#64))
              (.setConst 7 (0x0000000000000003#64))))
          (.pair
            (.pair
              (.setConst 8 (0x0000000000000004#64))
              (.setConst 9 (0x0000000000000005#64)))
            (.pair
              (.setConst 10 (0x0000000000000008#64))
              (.setConst 11 (0x0000000000000009#64)))))
        (.pair
          (.pair
            (.pair
              (.setConst 12 (0x000000000000000c#64))
              (.setConst 13 (0x0000000000000010#64)))
            (.pair
              (.setConst 14 (0x0000000000000011#64))
              (.setConst 15 (0x0000000000000013#64))))
          (.pair
            (.pair
              (.setConst 16 (0x0000000000000100#64))
              (.setConst 17 (0x0000000000000c00#64)))
            (.pair
              (.setConst 18 (0x0000000000000c04#64))
              (.setConst 19 (0x0000000000000c20#64))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 20 (0x0000000000000c28#64))
              (.setConst 21 (0x0000000000000c30#64)))
            (.pair
              (.setConst 22 (0x0000000000000fef#64))
              (.setConst 23 (0x0000000000000ff7#64))))
          (.pair
            (.pair
              (.setConst 24 (0x0000000000000fff#64))
              (.setConst 25 (0x0000000000001000#64)))
            (.pair
              (.setConst 26 (0x000000004e52454c#64))
              (.setConst 27 (0x000000000000aaab#64)))))
        (.pair
          (.pair
            (.pair
              (.setConst 28 (0x00000000ffffffff#64))
              (.setConst 29 (0xffffffffffffffff#64)))
            (.pair
              (.setConst 30 (0xfffffffffffffff5#64))
              (.setConst 31 (0xffffffffffffffea#64))))
          (.pair
            (.pair
              (.setConst 32 (0xffffffffffffffd4#64))
              (.copy 33 32))
            (.pair
              (.binOp .eq 34 2 8)
              (.ifNz 34
                (.pair
                  (.pair
                    (.load .ram .u64 35 0 19)
                    (.load .ram .u64 36 0 20))
                  (.pair
                    (.load .ram .u64 37 0 21)
                    (.pair
                      (.binOp .eq 38 35 4)
                      (.ifNz 38
                        (.pair
                          (.binOp .ule 39 3 24)
                          (.ifNz 39
                            (.pair
                              (.store .ram .u8 1 3 4)
                              (.binOp .add 33 3 5))
                            (.copy 33 30)))
                        (.pair
                          (.binOp .eq 40 35 5)
                          (.ifNz 40
                            (.pair
                              (.binOp .ule 41 3 23)
                              (.ifNz 41
                                (.pair
                                  (.pair
                                    (.binOp .add 42 5 3)
                                    (.store .ram .u8 1 3 5))
                                  (.pair
                                    (.store .ram .u64 1 42 36)
                                    (.binOp .add 33 3 11)))
                                (.copy 33 30)))
                            (.pair
                              (.binOp .eq 43 35 6)
                              (.ifNz 43
                                (.pair
                                  (.binOp .ule 44 3 22)
                                  (.ifNz 44
                                    (.pair
                                      (.pair
                                        (.binOp .add 45 5 3)
                                        (.pair
                                          (.binOp .add 46 11 3)
                                          (.store .ram .u8 1 3 6)))
                                      (.pair
                                        (.store .ram .u64 1 45 36)
                                        (.pair
                                          (.store .ram .u64 1 46 37)
                                          (.binOp .add 33 3 14))))
                                    (.copy 33 30)))
                                (.copy 33 31)))))))))
                (.pair
                  (.binOp .eq 47 2 9)
                  (.ifNz 47
                    (.pair
                      (.copy 33 31)
                      (.pair
                        (.binOp .ule 48 3 25)
                        (.ifNz 48
                          (.pair
                            (.pair
                              (.copy 49 4)
                              (.copy 50 4))
                            (.pair
                              (.copy 51 4)
                              (.pair
                                (.forLoop 3 52
                                  (.pair
                                    (.binOp .ult 53 49 3)
                                    (.ifNz 53
                                      (.pair
                                        (.binOp .ule 54 49 24)
                                        (.ifNz 54
                                          (.pair
                                            (.load .ram .u8 55 1 49)
                                            (.pair
                                              (.binOp .eq 56 55 4)
                                              (.ifNz 56
                                                (.pair
                                                  (.binOp .add 50 50 5)
                                                  (.binOp .add 49 49 5))
                                                (.pair
                                                  (.binOp .eq 57 55 5)
                                                  (.ifNz 57
                                                    (.pair
                                                      (.binOp .add 58 49 11)
                                                      (.pair
                                                        (.binOp .ule 59 58 3)
                                                        (.ifNz 59
                                                          (.pair
                                                            (.binOp .ule 60 49 23)
                                                            (.ifNz 60
                                                              (.pair
                                                                (.pair
                                                                  (.binOp .add 61 49 5)
                                                                  (.load .ram .u64 62 1 61))
                                                                (.pair
                                                                  (.binOp .mul 63 62 62)
                                                                  (.pair
                                                                    (.binOp .add 50 50 63)
                                                                    (.copy 49 58))))
                                                              (.pair
                                                                (.copy 51 5)
                                                                (.copy 49 3))))
                                                          (.pair
                                                            (.copy 51 5)
                                                            (.copy 49 3)))))
                                                    (.pair
                                                      (.binOp .eq 64 55 6)
                                                      (.ifNz 64
                                                        (.pair
                                                          (.binOp .add 65 49 14)
                                                          (.pair
                                                            (.binOp .ule 66 65 3)
                                                            (.ifNz 66
                                                              (.pair
                                                                (.binOp .ule 67 49 22)
                                                                (.ifNz 67
                                                                  (.pair
                                                                    (.pair
                                                                      (.binOp .add 68 49 5)
                                                                      (.pair
                                                                        (.binOp .add 69 49 11)
                                                                        (.load .ram .u64 70 1 68)))
                                                                    (.pair
                                                                      (.pair
                                                                        (.load .ram .u64 71 1 69)
                                                                        (.binOp .mul 72 70 71))
                                                                      (.pair
                                                                        (.binOp .add 50 50 72)
                                                                        (.copy 49 65))))
                                                                  (.pair
                                                                    (.copy 51 5)
                                                                    (.copy 49 3))))
                                                              (.pair
                                                                (.copy 51 5)
                                                                (.copy 49 3)))))
                                                        (.pair
                                                          (.copy 51 5)
                                                          (.copy 49 3)))))))))
                                          (.pair
                                            (.copy 51 5)
                                            (.copy 49 3))))
                                      (.nop))))
                                (.ifNz 51
                                  (.copy 33 31)
                                  (.copy 33 50)))))
                          (.nop))))
                    (.pair
                      (.pair
                        (.binOp .ult 73 4 2)
                        (.binOp .ule 74 2 7))
                      (.pair
                        (.binOp .band 75 73 74)
                        (.ifNz 75
                          (.pair
                            (.pair
                              (.pair
                                (.copy 33 31)
                                (.pair
                                  (.load .ram .u32 76 0 4)
                                  (.load .ram .u32 77 0 8)))
                              (.pair
                                (.pair
                                  (.load .ram .u32 78 0 10)
                                  (.load .ram .u32 79 0 12))
                                (.pair
                                  (.binOp .eq 80 76 26)
                                  (.binOp .eq 81 79 4))))
                            (.pair
                              (.pair
                                (.binOp .ule 82 78 16)
                                (.pair
                                  (.binOp .ule 83 77 78)
                                  (.binOp .ule 84 77 16)))
                              (.pair
                                (.pair
                                  (.binOp .band 85 80 81)
                                  (.binOp .band 86 82 83))
                                (.pair
                                  (.binOp .band 87 85 86)
                                  (.ifNz 87
                                    (.ifNz 84
                                      (.pair
                                        (.pair
                                          (.binOp .mul 88 77 12)
                                          (.binOp .add 89 13 88))
                                        (.pair
                                          (.binOp .eq 90 2 6)
                                          (.ifNz 90
                                            (.pair
                                              (.pair
                                                (.binOp .band 91 3 28)
                                                (.pair
                                                  (.copy 92 13)
                                                  (.copy 93 4)))
                                              (.pair
                                                (.copy 94 29)
                                                (.pair
                                                  (.forLoop 77 95
                                                    (.ifNz 93
                                                      (.nop)
                                                      (.pair
                                                        (.binOp .ule 96 92 18)
                                                        (.ifNz 96
                                                          (.pair
                                                            (.load .ram .u32 97 0 92)
                                                            (.pair
                                                              (.binOp .eq 98 91 97)
                                                              (.ifNz 98
                                                                (.pair
                                                                  (.pair
                                                                    (.binOp .sub 99 92 13)
                                                                    (.binOp .mul 100 99 27))
                                                                  (.pair
                                                                    (.binOp .shr 94 100 15)
                                                                    (.copy 93 5)))
                                                                (.pair
                                                                  (.binOp .ult 101 91 97)
                                                                  (.ifNz 101
                                                                    (.pair
                                                                      (.pair
                                                                        (.pair
                                                                          (.binOp .add 102 92 8)
                                                                          (.load .ram .u32 103 0 102))
                                                                        (.pair
                                                                          (.binOp .ne 104 103 4)
                                                                          (.binOp .ult 105 103 17)))
                                                                      (.pair
                                                                        (.pair
                                                                          (.binOp .add 106 92 103)
                                                                          (.binOp .ult 107 106 89))
                                                                        (.pair
                                                                          (.binOp .band 108 104 105)
                                                                          (.pair
                                                                            (.binOp .band 109 108 107)
                                                                            (.ifNz 109
                                                                              (.copy 92 106)
                                                                              (.copy 93 5))))))
                                                                    (.pair
                                                                      (.pair
                                                                        (.pair
                                                                          (.binOp .add 110 92 10)
                                                                          (.load .ram .u32 111 0 110))
                                                                        (.pair
                                                                          (.binOp .ne 112 111 4)
                                                                          (.binOp .ult 113 111 17)))
                                                                      (.pair
                                                                        (.pair
                                                                          (.binOp .add 114 92 111)
                                                                          (.binOp .ult 115 114 89))
                                                                        (.pair
                                                                          (.binOp .band 116 112 113)
                                                                          (.pair
                                                                            (.binOp .band 117 116 115)
                                                                            (.ifNz 117
                                                                              (.copy 92 114)
                                                                              (.copy 93 5)))))))))))
                                                          (.copy 93 5)))))
                                                  (.copy 33 94))))
                                            (.pair
                                              (.binOp .eq 118 2 5)
                                              (.ifNz 118
                                                (.pair
                                                  (.binOp .band 119 3 28)
                                                  (.pair
                                                    (.binOp .eq 120 77 4)
                                                    (.ifNz 120
                                                      (.pair
                                                        (.binOp .ult 121 4 78)
                                                        (.ifNz 121
                                                          (.pair
                                                            (.pair
                                                              (.binOp .add 122 13 8)
                                                              (.pair
                                                                (.binOp .add 123 13 10)
                                                                (.store .ram .u32 0 13 119)))
                                                            (.pair
                                                              (.pair
                                                                (.store .ram .u32 0 122 4)
                                                                (.store .ram .u32 0 123 4))
                                                              (.pair
                                                                (.store .ram .u32 0 8 5)
                                                                (.copy 33 4))))
                                                          (.copy 33 30)))
                                                      (.pair
                                                        (.pair
                                                          (.pair
                                                            (.copy 124 13)
                                                            (.copy 125 13))
                                                          (.pair
                                                            (.copy 126 4)
                                                            (.pair
                                                              (.copy 127 4)
                                                              (.copy 128 4))))
                                                        (.pair
                                                          (.pair
                                                            (.copy 129 4)
                                                            (.forLoop 77 130
                                                              (.ifNz 127
                                                                (.nop)
                                                                (.pair
                                                                  (.binOp .ule 131 124 18)
                                                                  (.ifNz 131
                                                                    (.pair
                                                                      (.load .ram .u32 132 0 124)
                                                                      (.pair
                                                                        (.binOp .eq 133 119 132)
                                                                        (.ifNz 133
                                                                          (.pair
                                                                            (.copy 128 5)
                                                                            (.copy 127 5))
                                                                          (.pair
                                                                            (.binOp .ult 134 119 132)
                                                                            (.ifNz 134
                                                                              (.pair
                                                                                (.pair
                                                                                  (.binOp .add 135 124 8)
                                                                                  (.load .ram .u32 136 0 135))
                                                                                (.pair
                                                                                  (.binOp .eq 137 136 4)
                                                                                  (.ifNz 137
                                                                                    (.pair
                                                                                      (.copy 125 124)
                                                                                      (.pair
                                                                                        (.copy 126 5)
                                                                                        (.copy 127 5)))
                                                                                    (.pair
                                                                                      (.pair
                                                                                        (.binOp .ult 138 136 17)
                                                                                        (.binOp .add 139 124 136))
                                                                                      (.pair
                                                                                        (.binOp .ult 140 139 89)
                                                                                        (.pair
                                                                                          (.binOp .band 141 138 140)
                                                                                          (.ifNz 141
                                                                                            (.copy 124 139)
                                                                                            (.pair
                                                                                              (.copy 129 5)
                                                                                              (.copy 127 5)))))))))
                                                                              (.pair
                                                                                (.pair
                                                                                  (.binOp .add 142 124 10)
                                                                                  (.load .ram .u32 143 0 142))
                                                                                (.pair
                                                                                  (.binOp .eq 144 143 4)
                                                                                  (.ifNz 144
                                                                                    (.pair
                                                                                      (.copy 125 124)
                                                                                      (.pair
                                                                                        (.copy 126 6)
                                                                                        (.copy 127 5)))
                                                                                    (.pair
                                                                                      (.pair
                                                                                        (.binOp .ult 145 143 17)
                                                                                        (.binOp .add 146 124 143))
                                                                                      (.pair
                                                                                        (.binOp .ult 147 146 89)
                                                                                        (.pair
                                                                                          (.binOp .band 148 145 147)
                                                                                          (.ifNz 148
                                                                                            (.copy 124 146)
                                                                                            (.pair
                                                                                              (.copy 129 5)
                                                                                              (.copy 127 5))))))))))))))
                                                                    (.pair
                                                                      (.copy 129 5)
                                                                      (.copy 127 5)))))))
                                                          (.pair
                                                            (.binOp .eq 149 129 4)
                                                            (.pair
                                                              (.binOp .band 150 149 127)
                                                              (.ifNz 150
                                                                (.ifNz 128
                                                                  (.copy 33 4)
                                                                  (.pair
                                                                    (.binOp .ult 151 77 78)
                                                                    (.ifNz 151
                                                                      (.pair
                                                                        (.binOp .ule 152 89 18)
                                                                        (.ifNz 152
                                                                          (.pair
                                                                            (.binOp .ule 153 125 18)
                                                                            (.ifNz 153
                                                                              (.pair
                                                                                (.binOp .ult 154 125 89)
                                                                                (.ifNz 154
                                                                                  (.pair
                                                                                    (.pair
                                                                                      (.pair
                                                                                        (.binOp .sub 155 89 125)
                                                                                        (.binOp .add 156 89 8))
                                                                                      (.pair
                                                                                        (.binOp .add 157 89 10)
                                                                                        (.pair
                                                                                          (.store .ram .u32 0 89 119)
                                                                                          (.store .ram .u32 0 156 4))))
                                                                                    (.pair
                                                                                      (.pair
                                                                                        (.store .ram .u32 0 157 4)
                                                                                        (.pair
                                                                                          (.binOp .eq 158 126 5)
                                                                                          (.ifNz 158
                                                                                            (.pair
                                                                                              (.binOp .add 159 125 8)
                                                                                              (.store .ram .u32 0 159 155))
                                                                                            (.pair
                                                                                              (.binOp .add 160 125 10)
                                                                                              (.store .ram .u32 0 160 155)))))
                                                                                      (.pair
                                                                                        (.binOp .add 161 77 5)
                                                                                        (.pair
                                                                                          (.store .ram .u32 0 8 161)
                                                                                          (.copy 33 4)))))
                                                                                  (.nop)))
                                                                              (.nop)))
                                                                          (.nop)))
                                                                      (.copy 33 30))))
                                                                (.nop)))))))))
                                                (.pair
                                                  (.copy 162 5)
                                                  (.pair
                                                    (.forLoop 77 163
                                                      (.pair
                                                        (.pair
                                                          (.pair
                                                            (.binOp .mul 164 163 12)
                                                            (.binOp .add 165 13 164))
                                                          (.pair
                                                            (.binOp .add 166 165 8)
                                                            (.pair
                                                              (.binOp .add 167 165 10)
                                                              (.load .ram .u32 168 0 165))))
                                                        (.pair
                                                          (.pair
                                                            (.load .ram .u32 169 0 166)
                                                            (.pair
                                                              (.load .ram .u32 170 0 167)
                                                              (.binOp .ne 171 169 4)))
                                                          (.pair
                                                            (.ifNz 171
                                                              (.pair
                                                                (.pair
                                                                  (.pair
                                                                    (.binOp .ult 172 169 17)
                                                                    (.binOp .mul 173 169 27))
                                                                  (.pair
                                                                    (.binOp .shr 174 173 15)
                                                                    (.pair
                                                                      (.binOp .mul 175 174 12)
                                                                      (.binOp .eq 176 175 169))))
                                                                (.pair
                                                                  (.pair
                                                                    (.binOp .add 177 165 169)
                                                                    (.pair
                                                                      (.binOp .ult 178 177 89)
                                                                      (.binOp .ule 179 177 18)))
                                                                  (.pair
                                                                    (.binOp .band 180 172 176)
                                                                    (.pair
                                                                      (.binOp .band 181 180 178)
                                                                      (.ifNz 181
                                                                        (.ifNz 179
                                                                          (.pair
                                                                            (.load .ram .u32 182 0 177)
                                                                            (.pair
                                                                              (.binOp .ult 183 182 168)
                                                                              (.ifNz 183
                                                                                (.nop)
                                                                                (.copy 162 4))))
                                                                          (.copy 162 4))
                                                                        (.copy 162 4))))))
                                                              (.nop))
                                                            (.pair
                                                              (.binOp .ne 184 170 4)
                                                              (.ifNz 184
                                                                (.pair
                                                                  (.pair
                                                                    (.pair
                                                                      (.binOp .ult 185 170 17)
                                                                      (.binOp .mul 186 170 27))
                                                                    (.pair
                                                                      (.binOp .shr 187 186 15)
                                                                      (.pair
                                                                        (.binOp .mul 188 187 12)
                                                                        (.binOp .eq 189 188 170))))
                                                                  (.pair
                                                                    (.pair
                                                                      (.binOp .add 190 165 170)
                                                                      (.pair
                                                                        (.binOp .ult 191 190 89)
                                                                        (.binOp .ule 192 190 18)))
                                                                    (.pair
                                                                      (.binOp .band 193 185 189)
                                                                      (.pair
                                                                        (.binOp .band 194 193 191)
                                                                        (.ifNz 194
                                                                          (.ifNz 192
                                                                            (.pair
                                                                              (.load .ram .u32 195 0 190)
                                                                              (.pair
                                                                                (.binOp .ult 196 168 195)
                                                                                (.ifNz 196
                                                                                  (.nop)
                                                                                  (.copy 162 4))))
                                                                            (.copy 162 4))
                                                                          (.copy 162 4))))))
                                                                (.nop)))))))
                                                    (.ifNz 162
                                                      (.copy 33 77)
                                                      (.copy 33 31)))))))))
                                      (.nop))
                                    (.nop))))))
                          (.nop)))))))))))

def packedRelPtrEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 4096), (1, 4096)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

def packedRelPtrPlan : RALinkedPlan where
  numSlots := 197
  argCount := 4
  slotLocs := [
    RALinkedSlotLoc.reg .r9, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 280, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.const (0x0000000000000000#64), RALinkedSlotLoc.const (0x0000000000000001#64),
    RALinkedSlotLoc.const (0x0000000000000002#64), RALinkedSlotLoc.const (0x0000000000000003#64), RALinkedSlotLoc.const (0x0000000000000004#64), RALinkedSlotLoc.const (0x0000000000000005#64), RALinkedSlotLoc.const (0x0000000000000008#64), RALinkedSlotLoc.const (0x0000000000000009#64),
    RALinkedSlotLoc.const (0x000000000000000c#64), RALinkedSlotLoc.const (0x0000000000000010#64), RALinkedSlotLoc.const (0x0000000000000011#64), RALinkedSlotLoc.const (0x0000000000000013#64), RALinkedSlotLoc.const (0x0000000000000100#64), RALinkedSlotLoc.const (0x0000000000000c00#64),
    RALinkedSlotLoc.const (0x0000000000000c04#64), RALinkedSlotLoc.const (0x0000000000000c20#64), RALinkedSlotLoc.const (0x0000000000000c28#64), RALinkedSlotLoc.const (0x0000000000000c30#64), RALinkedSlotLoc.const (0x0000000000000fef#64), RALinkedSlotLoc.const (0x0000000000000ff7#64),
    RALinkedSlotLoc.const (0x0000000000000fff#64), RALinkedSlotLoc.const (0x0000000000001000#64), RALinkedSlotLoc.const (0x000000004e52454c#64), RALinkedSlotLoc.const (0x000000000000aaab#64), RALinkedSlotLoc.const (0x00000000ffffffff#64), RALinkedSlotLoc.const (0xffffffffffffffff#64),
    RALinkedSlotLoc.const (0xfffffffffffffff5#64), RALinkedSlotLoc.const (0xffffffffffffffea#64), RALinkedSlotLoc.const (0xffffffffffffffd4#64), RALinkedSlotLoc.spill 168, RALinkedSlotLoc.spill 288, RALinkedSlotLoc.spill 288,
    RALinkedSlotLoc.spill 296, RALinkedSlotLoc.spill 304, RALinkedSlotLoc.spill 312, RALinkedSlotLoc.spill 312, RALinkedSlotLoc.spill 312, RALinkedSlotLoc.spill 312,
    RALinkedSlotLoc.spill 312, RALinkedSlotLoc.spill 312, RALinkedSlotLoc.spill 288, RALinkedSlotLoc.spill 288, RALinkedSlotLoc.spill 312, RALinkedSlotLoc.spill 288,
    RALinkedSlotLoc.spill 288, RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r13, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.spill 64,
    RALinkedSlotLoc.spill 64, RALinkedSlotLoc.spill 64, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 128,
    RALinkedSlotLoc.spill 128, RALinkedSlotLoc.spill 184, RALinkedSlotLoc.spill 128, RALinkedSlotLoc.spill 184, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 64,
    RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 128, RALinkedSlotLoc.spill 184, RALinkedSlotLoc.spill 120,
    RALinkedSlotLoc.spill 128, RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r13, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r13,
    RALinkedSlotLoc.spill 48, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.spill 64,
    RALinkedSlotLoc.spill 120, RALinkedSlotLoc.spill 128, RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .r8,
    RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 264, RALinkedSlotLoc.spill 72,
    RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 192, RALinkedSlotLoc.spill 136,
    RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 192, RALinkedSlotLoc.spill 200, RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 80,
    RALinkedSlotLoc.spill 208, RALinkedSlotLoc.spill 192, RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 192, RALinkedSlotLoc.spill 200,
    RALinkedSlotLoc.spill 136, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 208, RALinkedSlotLoc.spill 192, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.reg .rbx,
    RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.spill 160,
    RALinkedSlotLoc.spill 176, RALinkedSlotLoc.reg .r12, RALinkedSlotLoc.spill 272, RALinkedSlotLoc.spill 112, RALinkedSlotLoc.spill 88, RALinkedSlotLoc.spill 96,
    RALinkedSlotLoc.spill 96, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 96, RALinkedSlotLoc.spill 144,
    RALinkedSlotLoc.spill 216, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 96, RALinkedSlotLoc.spill 224, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 96,
    RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 216, RALinkedSlotLoc.spill 144, RALinkedSlotLoc.spill 96, RALinkedSlotLoc.spill 224, RALinkedSlotLoc.reg .r10,
    RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10,
    RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .r12, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .r10,
    RALinkedSlotLoc.reg .r15, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 8, RALinkedSlotLoc.spill 24, RALinkedSlotLoc.spill 104,
    RALinkedSlotLoc.spill 152, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 24, RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 232, RALinkedSlotLoc.spill 104,
    RALinkedSlotLoc.spill 240, RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 240, RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 248,
    RALinkedSlotLoc.spill 256, RALinkedSlotLoc.spill 232, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 104,
    RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 232, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 232, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 8,
    RALinkedSlotLoc.spill 24, RALinkedSlotLoc.spill 240, RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 8, RALinkedSlotLoc.spill 16
  ]
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 320

def packedRelPtrImageChunks : List (List UInt8) := [
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x40, 0x01, 0x00, 0x00, 0x49, 0x89, 0xf9, 0x48, 0x89, 0x75, 0xd0, 0x48, 0x89, 0x95, 0xe8, 0xfe, 0xff, 0xff, 0x49, 0x89, 0xca, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe8, 0xfe, 0xff, 0xff, 0xb9, 0x04, 0x00],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x74, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x0c, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0xb9, 0x28, 0x0c, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x08, 0x48, 0x89, 0x85, 0xd8, 0xfe, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0xb9, 0x30, 0x0c, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0xd0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x62, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0xb9, 0xff, 0x0f, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x24, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd0, 0x4c, 0x89, 0xd1, 0x31, 0xd2, 0x40, 0x88, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0xb9, 0x01, 0x00, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x11, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0xab, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xc8, 0xfe],
  [0xff, 0xff, 0x48, 0x8b, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x8d, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0xb9, 0xf7, 0x0f, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4f, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c],
  [0x89, 0xd1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xd0, 0x4c, 0x89, 0xd1, 0xba, 0x01, 0x00, 0x00, 0x00, 0x40, 0x88, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x8d, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x95, 0xd8, 0xfe, 0xff, 0xff, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0xb9, 0x09, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85],
  [0x58, 0xff, 0xff, 0xff, 0xe9, 0x11, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0xf2, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xc8, 0xfe],
  [0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xb5, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0xb9, 0xef, 0x0f, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x77, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x85, 0xe0, 0xfe, 0xff, 0xff, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xd0, 0x4c, 0x89, 0xd1, 0xba, 0x02, 0x00, 0x00, 0x00, 0x40, 0x88, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x8d, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x95, 0xd8, 0xfe, 0xff, 0xff, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45],
  [0xd0, 0x48, 0x8b, 0x8d, 0xc8, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x95, 0xd0, 0xfe, 0xff, 0xff, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0xb9, 0x11, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x11, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x11, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0xcf, 0x10, 0x00, 0x00, 0x48, 0x8b, 0x85, 0xe8, 0xfe, 0xff, 0xff, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x27, 0x03],
  [0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd0, 0xb9, 0x00, 0x10, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe0, 0xfe, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xe9, 0x02, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x45, 0x31],
  [0xed, 0x45, 0x31, 0xf6, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9c, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x6c, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0x0f],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x3c, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd0, 0x4c, 0x89, 0xc1, 0x40, 0x0f, 0xb6, 0x04, 0x08, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x88, 0x48],
  [0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x21, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0xe9, 0xe6, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xbf, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x09, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0x88, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x80, 0x48, 0x8b, 0x45, 0x80, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x81, 0x00, 0x00, 0x00],
  [0x4c, 0x89, 0xc0, 0xb9, 0xf7, 0x0f, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x80, 0x48, 0x8b, 0x45, 0x80, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x51, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x8d, 0x48, 0xff, 0xff, 0xff, 0x48],
  [0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0x80, 0x48, 0x8b, 0x45, 0x80, 0x48, 0x8b, 0x4d, 0x80, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x8d, 0x48, 0xff, 0xff, 0xff, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x8b, 0x45, 0x88, 0xe9, 0x09, 0x00, 0x00, 0x00, 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x09, 0x00, 0x00],
  [0x00, 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x04, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd8, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x11, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45],
  [0xc0, 0x48, 0x8b, 0x45, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9a, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0xef, 0x0f, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x6a, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x88, 0x4c, 0x89, 0xc0, 0xb9, 0x09, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x80, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0x88, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0x80, 0x48, 0x8b, 0x04],
  [0x08, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x85, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0x88, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x80, 0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x4d, 0x80, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x8b, 0x45, 0xc0, 0xe9, 0x09, 0x00, 0x00, 0x00, 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x09, 0x00, 0x00, 0x00, 0x41, 0xbe, 0x01, 0x00],
  [0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x09, 0x00, 0x00, 0x00, 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x09, 0x00, 0x00, 0x00, 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0xe9, 0x54, 0xfd, 0xff, 0xff, 0x4d, 0x85, 0xf6, 0x0f, 0x84, 0x16, 0x00, 0x00, 0x00, 0x48],
  [0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x7c, 0x0d, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x8b, 0x8d, 0xe8, 0xfe, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b],
  [0x85, 0xe8, 0xfe, 0xff, 0xff, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xe9, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc6, 0x4d, 0x85, 0xf6, 0x0f, 0x84, 0x3a, 0x0d, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x31],
  [0xc9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xc8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd0, 0x4c, 0x89, 0xc8, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc0, 0xb9, 0x4c, 0x45, 0x52, 0x4e, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0x4c, 0x89, 0xf0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xd0, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x45, 0xc0, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x88, 0x48, 0x8b, 0x45, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0x80, 0x4c, 0x89, 0xf0, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0x80, 0x4c, 0x89, 0xc1, 0x48, 0x21, 0xc8, 0x49],
  [0x89, 0xc6, 0x4d, 0x85, 0xf6, 0x0f, 0x84, 0x55, 0x0c, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x88, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x43, 0x0c, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xf1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x85, 0xe8, 0xfe, 0xff, 0xff, 0xb9, 0x02, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc6, 0x4d, 0x85, 0xf6, 0x0f, 0x84, 0xf2, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc6, 0xbb, 0x10, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89],
  [0x85, 0xf8, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xe9, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x05, 0x00, 0x00, 0x00, 0xe9, 0x78, 0x02, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x45, 0xb0, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4d, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0x48, 0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xb0, 0x4c, 0x89, 0xf0, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x4d, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0xb9, 0xab, 0xaa, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0xb9, 0x13, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x85, 0xf8],
  [0xfe, 0xff, 0xff, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe0, 0xe9, 0xc6, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xf0, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd2, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x8d, 0x78, 0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45, 0xb0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x38, 0xff, 0xff],
  [0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x9d, 0x78, 0xff, 0xff, 0xff, 0xe9, 0x09, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x45, 0xe0, 0xe9, 0xcd, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x8d, 0x78, 0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45, 0xb0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85],
  [0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x38, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x38, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xb0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x40, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0c, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x9d, 0x78, 0xff, 0xff, 0xff, 0xe9, 0x09, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe0, 0xe9, 0x09, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0xe9, 0x56, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xf8, 0xfe, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58],
  [0xff, 0xff, 0xff, 0xe9, 0x0e, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x85, 0xe8, 0xfe, 0xff, 0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0x73, 0x05, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xe8, 0x31],
  [0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x97, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x66, 0x00, 0x00, 0x00, 0xb8, 0x10, 0x00, 0x00, 0x00, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89],
  [0xc2, 0xb8, 0x10, 0x00, 0x00, 0x00, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0xda, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x31, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf1, 0x31, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xc8, 0xb9, 0x04, 0x00, 0x00, 0x00],
  [0xba, 0x01, 0x00, 0x00, 0x00, 0x40, 0x89, 0x14, 0x08, 0x31, 0xc0, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x11, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0xaa, 0x04, 0x00, 0x00, 0x41, 0xbb, 0x10, 0x00, 0x00, 0x00, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0x31],
  [0xc0, 0x48, 0x89, 0x85, 0x50, 0xff, 0xff, 0xff, 0x45, 0x31, 0xe4, 0x31, 0xc0, 0x48, 0x89, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xa8, 0x48, 0x8b, 0x45, 0xa8, 0x4c, 0x89, 0xe9, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xa4, 0x02, 0x00, 0x00, 0x4d, 0x85, 0xe4, 0x0f, 0x84, 0x05, 0x00, 0x00, 0x00, 0xe9, 0x86, 0x02, 0x00, 0x00, 0x4c, 0x89],
  [0xd8, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xa0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x55, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x17, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0xf0, 0xfe, 0xff, 0xff, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0xe9, 0x04, 0x02, 0x00, 0x00, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x70],
  [0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf1, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x8d, 0x70, 0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xa0, 0x31, 0xc9, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x21, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x50, 0xff, 0xff, 0xff, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0xe9, 0x81, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x45, 0xa0, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x28, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xa0, 0x48],
  [0x8b, 0x85, 0x28, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x20, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x9d, 0x70, 0xff, 0xff, 0xff, 0xe9, 0x0f, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x90, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0xe9],
  [0xec, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x8d, 0x70, 0xff, 0xff, 0xff, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xa0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b],
  [0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x21, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0x48, 0x89, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0x85, 0x50, 0xff, 0xff, 0xff, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0xe9, 0x81, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa0, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x85, 0x28, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x70, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x85, 0x28, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x85, 0x20, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x9d, 0x70, 0xff, 0xff, 0xff, 0xe9, 0x0f, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x90, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0xe9, 0x0f, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x90, 0x41, 0xbc],
  [0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xa8, 0xe9, 0x4c, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x45, 0x90, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xe1, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc3, 0x4d, 0x85, 0xdb, 0x0f, 0x84, 0x9c, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x85, 0xf0, 0xfe],
  [0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x0e, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x79, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x4c, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x2a, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x04, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8],
  [0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0xe0, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0x48, 0x8b, 0x8d, 0x60, 0xff, 0xff, 0xff, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x4c, 0x89],
  [0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x89, 0xda, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd9, 0x31, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xe1, 0x31, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x85, 0x50, 0xff, 0xff, 0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc3, 0x4d, 0x85, 0xdb, 0x0f, 0x84],
  [0x24, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xd2, 0x40, 0x89, 0x14, 0x08, 0xe9, 0x1f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x60, 0xff, 0xff, 0xff, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd9],
  [0x4c, 0x89, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x31, 0xc0, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x11, 0x00, 0x00],
  [0x00, 0x48, 0xb8, 0xf5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x7a, 0x03, 0x00, 0x00, 0x41, 0xbf, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xd8, 0x4c, 0x89, 0xe9, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x35, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd8, 0xb9, 0x0c, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xf0, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x98, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x4d, 0xf8],
  [0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x85, 0x68, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x4d, 0xe8, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x4d, 0x98, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xf0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98],
  [0x48, 0x85, 0xc0, 0x0f, 0x84, 0x43, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0xab, 0xaa, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x13, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48],
  [0x89, 0x85, 0x10, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x10, 0xff, 0xff, 0xff, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x10, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45],
  [0x98, 0x48, 0x8b, 0x45, 0x98, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x08, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0x10, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x00, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x59, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x08, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x41, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0x48, 0x8b],
  [0x4d, 0x98, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x8d, 0x68, 0xff, 0xff, 0xff, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x05, 0x00, 0x00, 0x00, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0xe9],
  [0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe8, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x31, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x45, 0x98, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0xab, 0xaa, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x13, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x18, 0xff, 0xff, 0xff, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b],
  [0x4d, 0xe8, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x85, 0x18, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xe8, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0x98, 0x48, 0x8b, 0x8d, 0x18, 0xff, 0xff, 0xff, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x85, 0x10, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x10, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x56, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x45, 0xe8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x41, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0x48, 0x8b, 0x4d, 0xf0, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x85, 0x68, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x05, 0x00, 0x00, 0x00],
  [0xe9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0xe9, 0xbb, 0xfc, 0xff, 0xff, 0x4d, 0x85, 0xff, 0x0f, 0x84, 0x0f, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff],
  [0xe9, 0x11, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0x58, 0xff, 0xff, 0xff, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x85, 0x58, 0xff, 0xff, 0xff, 0x48, 0x81, 0xc4, 0x40, 0x01, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]


/-! ============================================================================
    SECTION 2: Immediate Reflective Validation, Safety & Static Stack Bounds
    ============================================================================ -/

theorem packedRelPtr_validated :
    validateRALinked packedRelPtrProg packedRelPtrPlan [] packedRelPtrImageChunks = true := rfl

theorem packedRelPtr_safe :
    checkStoreWorldSafe packedRelPtrProg [] packedRelPtrEntryPre = true := rfl

theorem packedRelPtr_static_stack :
    raStaticStackBound packedRelPtrPlan packedRelPtrProg [] = 368 := rfl

theorem packedRelPtr_chunks_len :
    packedRelPtrImageChunks.flatten.length = 5054 := rfl

theorem packedRelPtr_entryPre_sat_check :
    checkSWEntryPreSat packedRelPtrEntryPre = true := rfl

/-! ============================================================================
    SECTION 3: Exact Barrett Divisibility-by-12 & 100% Single-Bit Link Flip
               Rejection Mathematics (`T&<u32>?`)
    ============================================================================ -/

/-- Exact Barrett quotient by 12 (`(x * 0xAAAB) >>> 19`) used in `verify_from_bytes` (`op = 3`)
and `bst_lookup` (`op = 2`). -/
def barrettDiv12 (x : Nat) : Nat :=
  (x * 0xAAAB) >>> 19

/-- Exactness of `barrettDiv12` on all 12-byte-aligned offsets for up to 256 nodes. -/
theorem barrettDiv12_exact (k : Nat) (hk : k < 256) :
    barrettDiv12 (12 * k) = k := by
  unfold barrettDiv12
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- For any offset `rel < 3072`, the branchless Barrett check `barrettDiv12 rel * 12 = rel`
is sound and complete for exact 12-byte alignment (`rel % 12 = 0`). -/
theorem barrettDiv12_divides_iff (rel : Nat) (hrel : rel < 3072) :
    barrettDiv12 rel * 12 = rel ↔ rel % 12 = 0 := by
  constructor
  · intro h
    omega
  · intro hmod
    have hk : rel / 12 < 256 := by omega
    have hmul : 12 * (rel / 12) = rel := by omega
    rw [← hmul, barrettDiv12_exact (rel / 12) hk]
    omega

/-- No power of 2 is divisible by 3. -/
theorem pow2_mod3_ne_zero (k : Nat) : (2 ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem nat_xor_mod_two (a b : Nat) :
    (a ^^^ b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
  have ht := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at ht
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;>
    simp [ha, hb, hab] at ht ⊢

private theorem nat_xor_pow2_cases (n k : Nat) :
    (n ^^^ (2 ^ k) = n + 2 ^ k) ∨ (2 ^ k ≤ n ∧ n ^^^ (2 ^ k) = n - 2 ^ k) := by
  induction k generalizing n with
  | zero =>
    have h1 : (2 : Nat) ^ 0 = 1 := rfl
    rw [h1]
    have hdiv : (n ^^^ 1) / 2 = n / 2 := by
      rw [Nat.xor_div_two]
      have h1d : (1 : Nat) / 2 = 0 := rfl
      rw [h1d, Nat.xor_zero]
    have hmod := nat_xor_mod_two n 1
    have h1m : (1 : Nat) % 2 = 1 := rfl
    rw [h1m] at hmod
    have hdm1 := Nat.div_add_mod (n ^^^ 1) 2
    have hdm2 := Nat.div_add_mod n 2
    have hparity : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hparity with h0 | h1p
    · left
      rw [h0] at hmod
      simp only [show ¬((0 : Nat) = 1) by decide, ↓reduceIte] at hmod
      rw [hdiv, hmod] at hdm1; omega
    · right
      rw [h1p] at hmod
      simp only [↓reduceIte] at hmod
      rw [hdiv, hmod] at hdm1; omega
  | succ k ih =>
    have hpow : (2 : Nat) ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (n ^^^ (2 ^ (k + 1))) / 2 = (n / 2) ^^^ (2 ^ k) := by
      rw [Nat.xor_div_two, hpow, Nat.mul_div_right _ (by decide)]
    have hmod : (n ^^^ (2 ^ (k + 1))) % 2 = n % 2 := by
      rw [nat_xor_mod_two, hpow, Nat.mul_mod_right]
      have hp : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hp with h0 | h1
      · simp [h0]
      · simp [h1]
    have hdm1 := Nat.div_add_mod (n ^^^ (2 ^ (k + 1))) 2
    have hdm2 := Nat.div_add_mod n 2
    rcases ih (n / 2) with hadd | ⟨hle, hsub⟩
    · left
      omega
    · right
      omega

/-- **Single-Bit Relative-Pointer Tamper Theorem (`single_bit_flip_not_div12`)**:
Because `12 = 4 * 3` and `gcd(2^bit, 3) = 1`, flipping ANY single bit `bit < 32` of ANY
valid 12-byte-aligned relative offset `rel` (whether null `0` or non-null `12 * d`)
ALWAYS produces an unaligned offset (`% 12 ≠ 0`), which `verify_from_bytes` (`op = 3`)
is mathematically guaranteed to reject with `-22`! -/
theorem single_bit_flip_not_div12 (rel : BitVec 32) (bit : Nat) (hbit : bit < 32)
    (hdiv : rel.toNat % 12 = 0) :
    (rel ^^^ (1#32 <<< bit)).toNat % 12 ≠ 0 := by
  have hpow_lt : 2 ^ bit < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hbit
  have hshift : (1#32 <<< bit).toNat = 2 ^ bit := by
    rw [BitVec.toNat_shiftLeft]
    have h1 : (1#32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow_lt]
  rw [BitVec.toNat_xor, hshift]
  have hp3 : (2 ^ bit) % 3 ≠ 0 := pow2_mod3_ne_zero bit
  rcases nat_xor_pow2_cases rel.toNat bit with hadd | ⟨hle, hsub⟩
  · rw [hadd]; omega
  · rw [hsub]; omega

/-! ============================================================================
    SECTION 4: Zero-Copy Fail-Closed `from_bytes`, Structural Acyclicity &
               Base-Address Relocation Invariance
    ============================================================================ -/

def REL_PTR_MAGIC : Nat := 0x4E52454C

/-- Byte-level header check matching `packed_relptr_arena.nssa` (`[0..16)`). -/
def relPtrHeaderOk (mem : Mem) (base : BitVec 64) : Option Nat :=
  let magic := (readU32 mem base).toNat
  let cnt   := (readU32 mem (base + 4#64)).toNat
  let cap   := (readU32 mem (base + 8#64)).toNat
  let res   := (readU32 mem (base + 12#64)).toNat
  if magic == REL_PTR_MAGIC && res == 0 && cap ≤ 256 && cnt ≤ cap then
    some cnt
  else
    none

/-- Byte-level link validator for a single `left_rel` (`isLeft = true`) or `right_rel`
(`isLeft = false`) field at node index `i` (`node_off = 16 + 12 * i`). -/
def relPtrLinkOk (mem : Mem) (base : BitVec 64) (cnt i : Nat) (isLeft : Bool) : Bool :=
  let noff := 16 + 12 * i
  let endOff := 16 + 12 * cnt
  let nKey := (readU32 mem (base + BitVec.ofNat 64 noff)).toNat
  let fOff := if isLeft then noff + 4 else noff + 8
  let rel  := (readU32 mem (base + BitVec.ofNat 64 fOff)).toNat
  if rel == 0 then
    true
  else if rel < 3072 && barrettDiv12 rel * 12 == rel && noff + rel < endOff then
    let cKey := (readU32 mem (base + BitVec.ofNat 64 (noff + rel))).toNat
    if isLeft then cKey < nKey else nKey < cKey
  else
    false

/-- Decidable full-image structural & BST validator mirroring `op = 3` (`verify_from_bytes`). -/
def verifyFromBytesSpec (mem : Mem) (base : BitVec 64) : Option Nat :=
  match relPtrHeaderOk mem base with
  | none => none
  | some cnt =>
    let allOk := (List.range cnt).all fun i =>
      relPtrLinkOk mem base cnt i true && relPtrLinkOk mem base cnt i false
    if allOk then some cnt else none

/-- Bounded BST search loop mirroring `op = 2` (`bst_lookup`). -/
def bstLookupLoop (mem : Mem) (base : BitVec 64) (endOff : Nat) (key : Nat)
    (curOff : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if curOff ≤ 3076 then
      let nKey := (readU32 mem (base + BitVec.ofNat 64 curOff)).toNat
      if key == nKey then
        some (barrettDiv12 (curOff - 16))
      else
        let relOff := if key < nKey then curOff + 4 else curOff + 8
        let rel := (readU32 mem (base + BitVec.ofNat 64 relOff)).toNat
        if rel != 0 && rel < 3072 && curOff + rel < endOff then
          bstLookupLoop mem base endOff key (curOff + rel) fuel
        else
          none
    else
      none

/-- Decidable relative-pointer BST lookup mirroring `op = 2` (`bst_lookup`). -/
def bstLookupSpec (mem : Mem) (base : BitVec 64) (key : Nat) : Option Nat :=
  match relPtrHeaderOk mem base with
  | none => none
  | some cnt => bstLookupLoop mem base (16 + 12 * cnt) (key &&& 0xFFFFFFFF) 16 cnt

/-- Directed child edge in a 12-byte relative-link BST image (`i -> j`). -/
def RelPtrEdge (mem : Mem) (base : BitVec 64) (cnt i j : Nat) : Prop :=
  i < cnt ∧ j < cnt ∧
  (let noff := 16 + 12 * i
   let lr := (readU32 mem (base + BitVec.ofNat 64 (noff + 4))).toNat
   let rr := (readU32 mem (base + BitVec.ofNat 64 (noff + 8))).toNat
   (lr ≠ 0 ∧ 16 + 12 * j = noff + lr) ∨
   (rr ≠ 0 ∧ 16 + 12 * j = noff + rr))

/-- Non-empty directed path of length `≥ 1` along relative-pointer edges. -/
inductive RelPtrPath (mem : Mem) (base : BitVec 64) (cnt : Nat) : Nat → Nat → Prop where
  | single {i j : Nat} : RelPtrEdge mem base cnt i j → RelPtrPath mem base cnt i j
  | step   {i j k : Nat} : RelPtrEdge mem base cnt i j → RelPtrPath mem base cnt j k →
      RelPtrPath mem base cnt i k

private theorem relPtrEdge_strictly_increasing {mem : Mem} {base : BitVec 64} {cnt i j : Nat}
    (he : RelPtrEdge mem base cnt i j) : i < j := by
  rcases he with ⟨_, _, hlink⟩
  dsimp only at hlink
  rcases hlink with ⟨hlr, heq⟩ | ⟨hrr, heq⟩ <;> omega

/-- Every non-empty path in a forward relative-link pool strictly increases node index. -/
theorem relptr_path_strictly_increasing {mem : Mem} {base : BitVec 64} {cnt i j : Nat}
    (hp : RelPtrPath mem base cnt i j) : i < j := by
  induction hp with
  | single he => exact relPtrEdge_strictly_increasing he
  | step he _ ih => exact Nat.lt_trans (relPtrEdge_strictly_increasing he) ih

/-- **Structural Acyclicity (`relptr_no_cycles`)**:
No cycle of any length `k ≥ 1` can exist in a forward relative-link arena. -/
theorem relptr_no_cycles (mem : Mem) (base : BitVec 64) (cnt i : Nat) :
    ¬ RelPtrPath mem base cnt i i := by
  intro hp
  have hlt := relptr_path_strictly_increasing hp
  omega

/-- **Fail-Closed `from_bytes` Soundness, Acyclicity, Bounds, & BST Ordering
(`verify_from_bytes_acyclic_and_safe`)**:
Every image accepted by `verifyFromBytesSpec mem base = some cnt` satisfies:
  1. Valid header (`magic = 0x4E52454C`, `cnt ≤ cap ≤ 256`, `reserved = 0`),
  2. Strict structural acyclicity (`∀ i, ¬ RelPtrPath mem base cnt i i`),
  3. For EVERY node `i < cnt`, both `left_rel` and `right_rel` are either `0` or strictly
     forward, 12-byte aligned, strictly inside `[16 .. 16 + 12 * cnt)`, and strictly
     respecting BST ordering (`left.key < node.key`, `node.key < right.key`), AND
  4. Flipping ANY 1 bit (`bit < 32`) of ANY node's `left_rel` or `right_rel` breaks
     12-byte alignment (`% 12 ≠ 0`), causing fail-closed rejection! -/
theorem verify_from_bytes_acyclic_and_safe
    (mem : Mem) (base : BitVec 64) (cnt : Nat)
    (hver : verifyFromBytesSpec mem base = some cnt) :
    (readU32 mem base).toNat = REL_PTR_MAGIC ∧
    (readU32 mem (base + 12#64)).toNat = 0 ∧
    cnt ≤ (readU32 mem (base + 8#64)).toNat ∧
    (readU32 mem (base + 8#64)).toNat ≤ 256 ∧
    (∀ i, ¬ RelPtrPath mem base cnt i i) ∧
    (∀ i < cnt,
      let noff := 16 + 12 * i
      let nKey := (readU32 mem (base + BitVec.ofNat 64 noff)).toNat
      let lr := readU32 mem (base + BitVec.ofNat 64 (noff + 4))
      let rr := readU32 mem (base + BitVec.ofNat 64 (noff + 8))
      (lr.toNat = 0 ∨
        (lr.toNat % 12 = 0 ∧ noff + lr.toNat < 16 + 12 * cnt ∧
         (readU32 mem (base + BitVec.ofNat 64 (noff + lr.toNat))).toNat < nKey)) ∧
      (rr.toNat = 0 ∨
        (rr.toNat % 12 = 0 ∧ noff + rr.toNat < 16 + 12 * cnt ∧
         nKey < (readU32 mem (base + BitVec.ofNat 64 (noff + rr.toNat))).toNat)) ∧
      (∀ bit < 32, (lr ^^^ (1#32 <<< bit)).toNat % 12 ≠ 0 ∧
                   (rr ^^^ (1#32 <<< bit)).toNat % 12 ≠ 0)) := by
  unfold verifyFromBytesSpec at hver
  cases hhdr : relPtrHeaderOk mem base with
  | none => rw [hhdr] at hver; cases hver
  | some c =>
    rw [hhdr] at hver
    dsimp only at hver
    split at hver
    · rename_i hall
      injection hver with hce
      subst hce
      unfold relPtrHeaderOk at hhdr
      dsimp only at hhdr
      split at hhdr
      · rename_i hcond
        injection hhdr with hcnt_eq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hmag, hres⟩, hcap⟩, hle⟩
        rw [hcnt_eq] at hle
        refine ⟨hmag, hres, hle, hcap, fun i => relptr_no_cycles mem base c i, ?_⟩
        intro i hi
        rw [List.all_eq_true] at hall
        have hi_mem : i ∈ List.range c := List.mem_range.mpr hi
        have hnode := hall i hi_mem
        simp only [Bool.and_eq_true] at hnode
        rcases hnode with ⟨hlok, hrok⟩
        have hleft :
            let noff := 16 + 12 * i
            let nKey := (readU32 mem (base + BitVec.ofNat 64 noff)).toNat
            let lr := readU32 mem (base + BitVec.ofNat 64 (noff + 4))
            lr.toNat = 0 ∨
              (lr.toNat % 12 = 0 ∧ noff + lr.toNat < 16 + 12 * c ∧
               (readU32 mem (base + BitVec.ofNat 64 (noff + lr.toNat))).toNat < nKey) := by
          unfold relPtrLinkOk at hlok
          dsimp only at hlok
          by_cases hz : ((readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat == 0) = true
          · exact Or.inl (beq_iff_eq.mp hz)
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hlok
            by_cases hcheck : ((readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat < 3072 &&
                barrettDiv12 (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat * 12 ==
                (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat &&
                16 + 12 * i + (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat < 16 + 12 * c) = true
            · simp only [hcheck, ↓reduceIte, decide_eq_true_eq] at hlok
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
              rcases hcheck with ⟨⟨hlt, hbar⟩, hinb⟩
              exact Or.inr ⟨(barrettDiv12_divides_iff _ hlt).mp hbar, hinb, hlok⟩
            · simp only [hcheck, Bool.false_eq_true, ↓reduceIte] at hlok
        have hright :
            let noff := 16 + 12 * i
            let nKey := (readU32 mem (base + BitVec.ofNat 64 noff)).toNat
            let rr := readU32 mem (base + BitVec.ofNat 64 (noff + 8))
            rr.toNat = 0 ∨
              (rr.toNat % 12 = 0 ∧ noff + rr.toNat < 16 + 12 * c ∧
               nKey < (readU32 mem (base + BitVec.ofNat 64 (noff + rr.toNat))).toNat) := by
          unfold relPtrLinkOk at hrok
          dsimp only at hrok
          by_cases hz : ((readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat == 0) = true
          · exact Or.inl (beq_iff_eq.mp hz)
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hrok
            by_cases hcheck : ((readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat < 3072 &&
                barrettDiv12 (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat * 12 ==
                (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat &&
                16 + 12 * i + (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat < 16 + 12 * c) = true
            · simp only [hcheck, ↓reduceIte, decide_eq_true_eq] at hrok
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
              rcases hcheck with ⟨⟨hlt, hbar⟩, hinb⟩
              exact Or.inr ⟨(barrettDiv12_divides_iff _ hlt).mp hbar, hinb, hrok⟩
            · simp only [hcheck, Bool.false_eq_true, ↓reduceIte] at hrok
        refine ⟨hleft, hright, ?_⟩
        intro bit hbit
        have hldiv : (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat % 12 = 0 := by
          rcases hleft with hz | ⟨hd, _, _⟩
          · omega
          · exact hd
        have hrdiv : (readU32 mem (base + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat % 12 = 0 := by
          rcases hright with hz | ⟨hd, _, _⟩
          · omega
          · exact hd
        exact ⟨single_bit_flip_not_div12 _ bit hbit hldiv,
               single_bit_flip_not_div12 _ bit hbit hrdiv⟩
      · cases hhdr
    · cases hver

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem readU32_reloc_eq {mem1 mem2 : Mem} {base1 base2 : BitVec 64} {bound off : Nat}
    (hslice : ∀ k < bound, mem2 (base2 + BitVec.ofNat 64 k) = mem1 (base1 + BitVec.ofNat 64 k))
    (hoff : off + 4 ≤ bound) :
    readU32 mem2 (base2 + BitVec.ofNat 64 off) = readU32 mem1 (base1 + BitVec.ofNat 64 off) := by
  unfold readU32
  have h0 : mem2 (base2 + BitVec.ofNat 64 off) = mem1 (base1 + BitVec.ofNat 64 off) :=
    hslice off (by omega)
  have h1 : mem2 (base2 + BitVec.ofNat 64 off + 1#64) = mem1 (base1 + BitVec.ofNat 64 off + 1#64) := by
    have ha : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    rw [ha, bv64_add_ofNat_add, bv64_add_ofNat_add]
    exact hslice (off + 1) (by omega)
  have h2 : mem2 (base2 + BitVec.ofNat 64 off + 2#64) = mem1 (base1 + BitVec.ofNat 64 off + 2#64) := by
    have ha : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    rw [ha, bv64_add_ofNat_add, bv64_add_ofNat_add]
    exact hslice (off + 2) (by omega)
  have h3 : mem2 (base2 + BitVec.ofNat 64 off + 3#64) = mem1 (base1 + BitVec.ofNat 64 off + 3#64) := by
    have ha : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    rw [ha, bv64_add_ofNat_add, bv64_add_ofNat_add]
    exact hslice (off + 3) (by omega)
  rw [h0, h1, h2, h3]

private theorem relPtrHeaderOk_reloc {mem1 mem2 : Mem} {base1 base2 : BitVec 64} {bound : Nat}
    (h16 : 16 ≤ bound)
    (hslice : ∀ k < bound, mem2 (base2 + BitVec.ofNat 64 k) = mem1 (base1 + BitVec.ofNat 64 k)) :
    relPtrHeaderOk mem2 base2 = relPtrHeaderOk mem1 base1 := by
  unfold relPtrHeaderOk
  have h0 : readU32 mem2 base2 = readU32 mem1 base1 := by
    have hz1 : base2 = base2 + BitVec.ofNat 64 0 := by simp
    have hz2 : base1 = base1 + BitVec.ofNat 64 0 := by simp
    rw [hz1, hz2]; exact readU32_reloc_eq hslice (by omega)
  have h4 := readU32_reloc_eq hslice (off := 4) (by omega)
  have h8 := readU32_reloc_eq hslice (off := 8) (by omega)
  have h12 := readU32_reloc_eq hslice (off := 12) (by omega)
  have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e12 : (12#64 : BitVec 64) = BitVec.ofNat 64 12 := rfl
  rw [e4, e8, e12, h0, h4, h8, h12]

private theorem relPtrLinkOk_reloc {mem1 mem2 : Mem} {base1 base2 : BitVec 64}
    {cnt i : Nat} (isLeft : Bool) (hi : i < cnt)
    (hslice : ∀ k < 16 + 12 * cnt, mem2 (base2 + BitVec.ofNat 64 k) = mem1 (base1 + BitVec.ofNat 64 k)) :
    relPtrLinkOk mem2 base2 cnt i isLeft = relPtrLinkOk mem1 base1 cnt i isLeft := by
  unfold relPtrLinkOk
  dsimp only
  have hn := readU32_reloc_eq hslice (off := 16 + 12 * i) (by omega)
  have hf : readU32 mem2 (base2 + BitVec.ofNat 64 (if isLeft then 16 + 12 * i + 4 else 16 + 12 * i + 8)) =
            readU32 mem1 (base1 + BitVec.ofNat 64 (if isLeft then 16 + 12 * i + 4 else 16 + 12 * i + 8)) := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact readU32_reloc_eq hslice (by omega)
    · simp only [↓reduceIte]; exact readU32_reloc_eq hslice (by omega)
  rw [hn, hf]
  let rel := (readU32 mem1 (base1 + BitVec.ofNat 64 (if isLeft then 16 + 12 * i + 4 else 16 + 12 * i + 8))).toNat
  change (if (rel == 0) = true then true else if (rel < 3072 && barrettDiv12 rel * 12 == rel && 16 + 12 * i + rel < 16 + 12 * cnt) = true then (if isLeft = true then decide ((readU32 mem2 (base2 + BitVec.ofNat 64 (16 + 12 * i + rel))).toNat < (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i))).toNat) else decide ((readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i))).toNat < (readU32 mem2 (base2 + BitVec.ofNat 64 (16 + 12 * i + rel))).toNat)) else false) =
         (if (rel == 0) = true then true else if (rel < 3072 && barrettDiv12 rel * 12 == rel && 16 + 12 * i + rel < 16 + 12 * cnt) = true then (if isLeft = true then decide ((readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i + rel))).toNat < (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i))).toNat) else decide ((readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i))).toNat < (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i + rel))).toNat)) else false)
  by_cases hz : (rel == 0) = true
  · simp only [hz, ↓reduceIte]
  · simp only [hz]
    by_cases hcheck : (rel < 3072 && barrettDiv12 rel * 12 == rel && 16 + 12 * i + rel < 16 + 12 * cnt) = true
    · simp only [hcheck, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
      rcases hcheck with ⟨⟨hlt, hbar⟩, hinb⟩
      have hdiv := (barrettDiv12_divides_iff rel hlt).mp hbar
      have hc := readU32_reloc_eq hslice (off := 16 + 12 * i + rel) (by omega)
      rw [hc]
    · simp only [hcheck]; rfl

/-! ============================================================================
    SECTION 4B: Exact `[0 .. 16 + 12 * cnt)` Byte-Slice Position-Independence
                for Verified Relative-Link BST Images
    ============================================================================ -/

private theorem bstLookupLoop_reloc_verified {mem1 mem2 : Mem} {base1 base2 : BitVec 64}
    {cnt key : Nat}
    (hver : verifyFromBytesSpec mem1 base1 = some cnt)
    (hslice : ∀ k < 16 + 12 * cnt, mem2 (base2 + BitVec.ofNat 64 k) = mem1 (base1 + BitVec.ofNat 64 k)) :
    ∀ fuel i, i < cnt →
      bstLookupLoop mem2 base2 (16 + 12 * cnt) key (16 + 12 * i) fuel =
      bstLookupLoop mem1 base1 (16 + 12 * cnt) key (16 + 12 * i) fuel := by
  have ⟨_, _, hle, hcap, _, hnodes⟩ := verify_from_bytes_acyclic_and_safe mem1 base1 cnt hver
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro i hi
    unfold bstLookupLoop
    have hcur_le : 16 + 12 * i ≤ 3076 := by omega
    simp only [hcur_le, ↓reduceIte]
    have hnk := readU32_reloc_eq hslice (off := 16 + 12 * i) (by omega)
    rw [hnk]
    let nKey := (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i))).toNat
    by_cases heq : (key == nKey) = true
    · simp only [nKey] at heq; simp only [heq, ↓reduceIte]
    · simp only [nKey] at heq; simp only [heq, ↓reduceIte]
      have hrel : readU32 mem2 (base2 + BitVec.ofNat 64 (if key < nKey then 16 + 12 * i + 4 else 16 + 12 * i + 8)) =
                  readU32 mem1 (base1 + BitVec.ofNat 64 (if key < nKey then 16 + 12 * i + 4 else 16 + 12 * i + 8)) := by
        by_cases hlt : key < nKey
        · simp only [hlt, ↓reduceIte]; exact readU32_reloc_eq hslice (by omega)
        · simp only [hlt, ↓reduceIte]; exact readU32_reloc_eq hslice (by omega)
      simp only [nKey] at hrel
      rw [hrel]
      let rel := (readU32 mem1 (base1 + BitVec.ofNat 64 (if key < nKey then 16 + 12 * i + 4 else 16 + 12 * i + 8))).toNat
      by_cases hgo : (rel != 0 && rel < 3072 && 16 + 12 * i + rel < 16 + 12 * cnt) = true
      · simp only [rel, nKey] at hgo
        simp only [hgo, ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hgo
        have ⟨hl, hr, _⟩ := hnodes i hi
        by_cases hlt : key < (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i))).toNat
        · simp only [hlt, ↓reduceIte] at hgo ⊢
          rcases hl with hz | ⟨hd, hinb, _⟩
          · exact False.elim (hgo.1.1 hz)
          · have hnext : 16 + 12 * i + (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat =
                         16 + 12 * (i + (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i + 4))).toNat / 12) := by omega
            rw [hnext]
            exact ih _ (by omega)
        · simp only [hlt, ↓reduceIte] at hgo ⊢
          rcases hr with hz | ⟨hd, hinb, _⟩
          · exact False.elim (hgo.1.1 hz)
          · have hnext : 16 + 12 * i + (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat =
                         16 + 12 * (i + (readU32 mem1 (base1 + BitVec.ofNat 64 (16 + 12 * i + 8))).toNat / 12) := by omega
            rw [hnext]
            exact ih _ (by omega)
      · simp only [rel, nKey] at hgo
        simp only [hgo]; rfl

/-- **Position-Independence Theorem (`relptr_base_relocation_invariant`)**:
Copying ONLY the exact byte slice `[0 .. 16 + 12 * cnt)` of a verified 12-byte
relative-link BST image from ANY base address `base1` to ANY arbitrary base address
`base2` (with arbitrary garbage outside `[0 .. 16 + 12 * cnt)`) yields BIT-IDENTICAL
`verify_from_bytes` (`op = 3`) AND `bst_lookup` (`op = 2`) results for ALL keys! -/
theorem relptr_base_relocation_invariant
    (mem1 mem2 : Mem) (base1 base2 : BitVec 64) (cnt : Nat)
    (hver : verifyFromBytesSpec mem1 base1 = some cnt)
    (hslice : ∀ k < 16 + 12 * cnt, mem2 (base2 + BitVec.ofNat 64 k) = mem1 (base1 + BitVec.ofNat 64 k)) :
    verifyFromBytesSpec mem2 base2 = some cnt ∧
    (∀ key : Nat, bstLookupSpec mem2 base2 key = bstLookupSpec mem1 base1 key) := by
  have hhdr_eq : relPtrHeaderOk mem2 base2 = relPtrHeaderOk mem1 base1 :=
    relPtrHeaderOk_reloc (by omega) hslice
  have hhdr1 : relPtrHeaderOk mem1 base1 = some cnt := by
    unfold verifyFromBytesSpec at hver
    cases h : relPtrHeaderOk mem1 base1 with
    | none => rw [h] at hver; cases hver
    | some c =>
      rw [h] at hver; dsimp only at hver
      split at hver
      · injection hver with hce; subst hce; rfl
      · cases hver
  constructor
  · unfold verifyFromBytesSpec at hver ⊢
    rw [hhdr_eq, hhdr1]
    rw [hhdr1] at hver
    dsimp only at hver ⊢
    split at hver
    · rename_i hall1
      have hall2 : ((List.range cnt).all fun i =>
          relPtrLinkOk mem2 base2 cnt i true && relPtrLinkOk mem2 base2 cnt i false) = true := by
        rw [List.all_eq_true] at hall1 ⊢
        intro i hi
        have hlt : i < cnt := List.mem_range.mp hi
        rw [relPtrLinkOk_reloc true hlt hslice, relPtrLinkOk_reloc false hlt hslice]
        exact hall1 i hi
      rw [hall2]; rfl
    · cases hver
  · intro key
    unfold bstLookupSpec
    rw [hhdr_eq, hhdr1]
    cases cnt with
    | zero => rfl
    | succ c' =>
      have h16 : (16 : Nat) = 16 + 12 * 0 := rfl
      rw [h16]
      exact bstLookupLoop_reloc_verified hver hslice (c' + 1) 0 (Nat.zero_lt_succ c')

/-! ============================================================================
    SECTION 5: Variable-Size Inline Packed Records (`Shape..`):
               Compactness vs 24-Byte Padded Structs & Fail-Closed Stream Eval
    ============================================================================ -/

inductive PackedShape where
  | dot
  | circle (r : BitVec 64)
  | rect (w h : BitVec 64)
  deriving Repr, DecidableEq

def PackedShape.byteWidth : PackedShape → Nat
  | .dot => 1
  | .circle _ => 9
  | .rect _ _ => 17

def PackedShape.score : PackedShape → BitVec 64
  | .dot => 1#64
  | .circle r => r * r
  | .rect w h => w * h

def encodeU64LE (x : BitVec 64) : List UInt8 :=
  [ UInt8.ofNat (x.toNat % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 8) % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 16) % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 24) % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 32) % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 40) % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 48) % 256),
    UInt8.ofNat ((x.toNat / 2 ^ 56) % 256) ]

def decodeU64LEBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat +
     b1.toNat * 2 ^ 8 +
     b2.toNat * 2 ^ 16 +
     b3.toNat * 2 ^ 24 +
     b4.toNat * 2 ^ 32 +
     b5.toNat * 2 ^ 40 +
     b6.toNat * 2 ^ 48 +
     b7.toNat * 2 ^ 56)

theorem decodeU64LE_encodeU64LE (x : BitVec 64) :
    decodeU64LEBytes
      (UInt8.ofNat (x.toNat % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 8) % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 16) % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 24) % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 32) % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 40) % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 48) % 256))
      (UInt8.ofNat ((x.toNat / 2 ^ 56) % 256)) = x := by
  unfold decodeU64LEBytes
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hbyte : ∀ n : Nat, (UInt8.ofNat (n % 256)).toNat = n % 256 := fun n => by
    rw [UInt8.toNat_ofNat', Nat.mod_mod]
  rw [BitVec.toNat_ofNat, hbyte, hbyte, hbyte, hbyte, hbyte, hbyte, hbyte, hbyte]
  have hsum :
      x.toNat % 256 +
      x.toNat / 2 ^ 8 % 256 * 2 ^ 8 +
      x.toNat / 2 ^ 16 % 256 * 2 ^ 16 +
      x.toNat / 2 ^ 24 % 256 * 2 ^ 24 +
      x.toNat / 2 ^ 32 % 256 * 2 ^ 32 +
      x.toNat / 2 ^ 40 % 256 * 2 ^ 40 +
      x.toNat / 2 ^ 48 % 256 * 2 ^ 48 +
      x.toNat / 2 ^ 56 % 256 * 2 ^ 56 = x.toNat := by omega
  rw [hsum, Nat.mod_eq_of_lt hlt]

def PackedShape.encode : PackedShape → List UInt8
  | .dot => [0]
  | .circle r => 1 :: encodeU64LE r
  | .rect w h => 2 :: (encodeU64LE w ++ encodeU64LE h)

def encodePackedStream : List PackedShape → List UInt8
  | [] => []
  | s :: rest => s.encode ++ encodePackedStream rest

def sumPackedScores (xs : List PackedShape) (acc : BitVec 64 := 0#64) : BitVec 64 :=
  match xs with
  | [] => acc
  | s :: rest => sumPackedScores rest (acc + s.score)

/-- Fail-closed sequential variable-size stream decoder mirroring `op = 5` (`packed_sum_eval`). -/
def evalPackedStreamAux : Nat → List UInt8 → BitVec 64 → Option (BitVec 64)
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | fuel + 1, tag :: rest, acc =>
    if tag == 0 then
      evalPackedStreamAux fuel rest (acc + 1#64)
    else if tag == 1 then
      match rest with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
        let r := decodeU64LEBytes b0 b1 b2 b3 b4 b5 b6 b7
        evalPackedStreamAux fuel tail (acc + r * r)
      | _ => none
    else if tag == 2 then
      match rest with
      | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 ::
        h0 :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 :: tail =>
        let w := decodeU64LEBytes w0 w1 w2 w3 w4 w5 w6 w7
        let h := decodeU64LEBytes h0 h1 h2 h3 h4 h5 h6 h7
        evalPackedStreamAux fuel tail (acc + w * h)
      | _ => none
    else
      none

def evalPackedStream (bs : List UInt8) : Option (BitVec 64) :=
  evalPackedStreamAux bs.length bs 0#64

theorem packedShape_encode_length (s : PackedShape) :
    s.encode.length = s.byteWidth := by
  cases s <;> rfl

theorem packedShape_width_lt_padded24 (s : PackedShape) :
    s.byteWidth ≤ 17 ∧ s.byteWidth < 24 := by
  cases s <;> (simp only [PackedShape.byteWidth]; decide)

theorem encodePackedStream_length_bound (xs : List PackedShape) :
    (encodePackedStream xs).length ≤ 17 * xs.length ∧
    (xs ≠ [] → (encodePackedStream xs).length < 24 * xs.length) := by
  induction xs with
  | nil =>
    constructor
    · decide
    · intro h; exact False.elim (h rfl)
  | cons s rest ih =>
    simp only [encodePackedStream, List.length_append, List.length_cons, packedShape_encode_length]
    have ⟨hw17, hw24⟩ := packedShape_width_lt_padded24 s
    constructor
    · omega
    · intro _
      omega

private theorem evalPackedStreamAux_roundtrip (xs : List PackedShape) :
    ∀ fuel acc, (encodePackedStream xs).length ≤ fuel →
      evalPackedStreamAux fuel (encodePackedStream xs) acc = some (sumPackedScores xs acc) := by
  induction xs with
  | nil =>
    intro fuel acc _
    cases fuel <;> rfl
  | cons s rest ih =>
    intro fuel acc hfuel
    cases s with
    | dot =>
      cases fuel with
      | zero => simp [encodePackedStream, PackedShape.encode] at hfuel
      | succ f =>
        simp only [encodePackedStream, PackedShape.encode, List.cons_append, List.nil_append,
          List.length_cons] at hfuel ⊢
        simp only [evalPackedStreamAux, beq_self_eq_true, ↓reduceIte, sumPackedScores,
          PackedShape.score]
        exact ih f (acc + 1#64) (by omega)
    | circle r =>
      cases fuel with
      | zero => simp [encodePackedStream, PackedShape.encode, encodeU64LE] at hfuel
      | succ f =>
        simp only [encodePackedStream, PackedShape.encode, encodeU64LE, List.cons_append,
          List.nil_append, List.length_cons] at hfuel ⊢
        simp only [evalPackedStreamAux, show ((1 : UInt8) == 0) = false by decide,
          beq_self_eq_true, ↓reduceIte, decodeU64LE_encodeU64LE, sumPackedScores,
          PackedShape.score]
        exact ih f (acc + r * r) (by omega)
    | rect w h =>
      cases fuel with
      | zero => simp [encodePackedStream, PackedShape.encode, encodeU64LE] at hfuel
      | succ f =>
        simp only [encodePackedStream, PackedShape.encode, encodeU64LE, List.cons_append,
          List.nil_append, List.length_cons] at hfuel ⊢
        simp only [evalPackedStreamAux, show ((2 : UInt8) == 0) = false by decide,
          show ((2 : UInt8) == 1) = false by decide,
          beq_self_eq_true, ↓reduceIte, decodeU64LE_encodeU64LE, sumPackedScores,
          PackedShape.score]
        exact ih f (acc + w * h) (by omega)

/-- **Variable-Size Packed Compactness, Exact Roundtrip & Fail-Closed Rejection
(`packed_records_density_and_eval_sound`)**:
Proves exact variant byte widths (`1 / 9 / 17 B` vs `24 B` padded), strict memory savings
for every non-empty stream, exact roundtrip score evaluation over arbitrary `List PackedShape`,
and fail-closed rejection (`none`, i.e., `-22`) on truncated `Circle`/`Rect` or invalid tag `≥ 3`! -/
theorem packed_records_density_and_eval_sound :
    (∀ s : PackedShape, s.encode.length = s.byteWidth ∧ s.byteWidth ≤ 17 ∧ s.byteWidth < 24) ∧
    (∀ xs : List PackedShape,
      (encodePackedStream xs).length ≤ 17 * xs.length ∧
      (xs ≠ [] → (encodePackedStream xs).length < 24 * xs.length) ∧
      evalPackedStream (encodePackedStream xs) = some (sumPackedScores xs)) ∧
    (∀ bs : List UInt8, bs.length < 8 → evalPackedStream (1 :: bs) = none) ∧
    (∀ bs : List UInt8, bs.length < 16 → evalPackedStream (2 :: bs) = none) ∧
    (∀ (tag : UInt8) (rest : List UInt8), tag.toNat ≥ 3 → evalPackedStream (tag :: rest) = none) := by
  refine ⟨fun s => ⟨packedShape_encode_length s, packedShape_width_lt_padded24 s⟩, ?_, ?_, ?_, ?_⟩
  · intro xs
    have ⟨h17, h24⟩ := encodePackedStream_length_bound xs
    exact ⟨h17, h24, evalPackedStreamAux_roundtrip xs (encodePackedStream xs).length 0#64 (Nat.le_refl _)⟩
  · intro bs hlt
    unfold evalPackedStream
    simp only [List.length_cons, evalPackedStreamAux, show ((1 : UInt8) == 0) = false by decide,
      beq_self_eq_true, ↓reduceIte]
    match bs, hlt with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _
    | [_, _, _, _], _ | [_, _, _, _, _], _ | [_, _, _, _, _, _], _
    | [_, _, _, _, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp at h; omega
  · intro bs hlt
    unfold evalPackedStream
    simp only [List.length_cons, evalPackedStreamAux, show ((2 : UInt8) == 0) = false by decide,
      show ((2 : UInt8) == 1) = false by decide, beq_self_eq_true, ↓reduceIte]
    match bs, hlt with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _
    | [_, _, _, _], _ | [_, _, _, _, _], _ | [_, _, _, _, _, _], _
    | [_, _, _, _, _, _, _], _ | [_, _, _, _, _, _, _, _], _
    | [_, _, _, _, _, _, _, _, _], _ | [_, _, _, _, _, _, _, _, _, _], _
    | [_, _, _, _, _, _, _, _, _, _, _], _ | [_, _, _, _, _, _, _, _, _, _, _, _], _
    | [_, _, _, _, _, _, _, _, _, _, _, _, _], _ | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp at h; omega
  · intro tag rest hge
    unfold evalPackedStream
    simp only [List.length_cons, evalPackedStreamAux]
    have h0 : (tag == 0) = false := by
      cases h : (tag == 0) with
      | false => rfl
      | true =>
        have ht : tag = 0 := eq_of_beq h
        subst ht; simp at hge
    have h1 : (tag == 1) = false := by
      cases h : (tag == 1) with
      | false => rfl
      | true =>
        have ht : tag = 1 := eq_of_beq h
        subst ht; simp at hge
    have h2 : (tag == 2) = false := by
      cases h : (tag == 2) with
      | false => rfl
      | true =>
        have ht : tag = 2 := eq_of_beq h
        subst ht; simp at hge
    rw [h0, h1, h2]
    rfl

/-! ============================================================================
    SECTION 6: Direct-on-AST Base-Relocation Theorem (`swPtrBaseOnly`) &
               Flagship Hardware Machine-Byte PCC Soundness
    ============================================================================ -/

/-- Decidable syntactic check proving that pointer arguments `0` (`%arena`) and `1` (`%io`)
are NEVER overwritten AND NEVER read except as the base register of a `.ram` `.load`/`.store`
(and no calls occur) — structurally guaranteeing 100% position-independence of the entire
`StoreWorldProg`! -/
def swPtrBaseOnly : StoreWorldStmt → Bool
  | .nop => true
  | .setConst dst _ => dst ≥ 2
  | .copy dst src => dst ≥ 2 && src ≥ 2
  | .binOp _ dst lhs rhs => dst ≥ 2 && lhs ≥ 2 && rhs ≥ 2
  | .load rc _ dst base idx => rc == .ram && dst ≥ 2 && (base == 0 || base == 1) && idx ≥ 2
  | .loadBE rc _ dst base idx => rc == .ram && dst ≥ 2 && (base == 0 || base == 1) && idx ≥ 2
  | .store rc _ base idx val => rc == .ram && (base == 0 || base == 1) && idx ≥ 2 && val ≥ 2
  | .storeBE rc _ base idx val => rc == .ram && (base == 0 || base == 1) && idx ≥ 2 && val ≥ 2
  | .call _ _ _ _ | .callSW _ _ _ _ => false
  | .ifNz cond t e => cond ≥ 2 && swPtrBaseOnly t && swPtrBaseOnly e
  | .forLoop cnt it body => cnt ≥ 2 && it ≥ 2 && swPtrBaseOnly body
  | .pair s1 s2 => swPtrBaseOnly s1 && swPtrBaseOnly s2

theorem packedRelPtr_ptr_base_only :
    swPtrBaseOnly packedRelPtrProg.body = true := rfl

/-- Two memories are `RelocDualMemEq a1 b1 a2 b2 m1 m2` when the 4096-byte `%arena`
slice at `a1`/`a2` and 4096-byte `%io` slice at `b1`/`b2` hold identical byte contents. -/
def RelocDualMemEq (a1 b1 a2 b2 : BitVec 64) (m1 m2 : Mem) : Prop :=
  (∀ off : Nat, off < 4096 → m2 (a2 + BitVec.ofNat 64 off) = m1 (a1 + BitVec.ofNat 64 off)) ∧
  (∀ off : Nat, off < 4096 → m2 (b2 + BitVec.ofNat 64 off) = m1 (b1 + BitVec.ofNat 64 off))

/-- Disjointness + non-wrap precondition for a 4096-byte `%arena` and 4096-byte `%io` pair. -/
def DualBufDisjoint (a b : BitVec 64) : Prop :=
  a.toNat + 4096 < 2 ^ 64 ∧
  b.toNat + 4096 < 2 ^ 64 ∧
  (a.toNat + 4096 ≤ b.toNat ∨ b.toNat + 4096 ≤ a.toNat)

private theorem dualBuf_addr_ne_cross {a b : BitVec 64} {off1 off2 : Nat}
    (hd : DualBufDisjoint a b) (h1 : off1 < 4096) (h2 : off2 < 4096) :
    a + BitVec.ofNat 64 off1 ≠ b + BitVec.ofNat 64 off2 := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
  rcases hd with ⟨ha, hb, hdisj⟩
  have h1' : off1 % 2 ^ 64 = off1 := Nat.mod_eq_of_lt (by omega)
  have h2' : off2 % 2 ^ 64 = off2 := Nat.mod_eq_of_lt (by omega)
  rw [h1', h2', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
  omega

private theorem dualBuf_addr_inj {a : BitVec 64} {off1 off2 : Nat}
    (ha : a.toNat + 4096 < 2 ^ 64) (h1 : off1 < 4096) (h2 : off2 < 4096) :
    (a + BitVec.ofNat 64 off1 = a + BitVec.ofNat 64 off2) ↔ off1 = off2 := by
  constructor
  · intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
    have h1' : off1 % 2 ^ 64 = off1 := Nat.mod_eq_of_lt (by omega)
    have h2' : off2 % 2 ^ 64 = off2 := Nat.mod_eq_of_lt (by omega)
    rw [h1', h2', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    omega
  · intro h; subst h; rfl

private theorem dualBuf_writeU8_reloc_arena {a1 b1 a2 b2 : BitVec 64} {m1 m2 : Mem}
    {off : Nat} {v : BitVec 8}
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hoff : off < 4096)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    RelocDualMemEq a1 b1 a2 b2
      (writeU8Bv m1 (a1 + BitVec.ofNat 64 off) v)
      (writeU8Bv m2 (a2 + BitVec.ofNat 64 off) v) := by
  rcases hrel with ⟨ha, hb⟩
  constructor
  · intro k hk
    unfold writeU8Bv writeU8
    by_cases hko : k = off
    · subst hko; simp
    · have hne1 : a1 + BitVec.ofNat 64 k ≠ a1 + BitVec.ofNat 64 off := by
        intro h; exact hko ((dualBuf_addr_inj hd1.1 hk hoff).mp h)
      have hne2 : a2 + BitVec.ofNat 64 k ≠ a2 + BitVec.ofNat 64 off := by
        intro h; exact hko ((dualBuf_addr_inj hd2.1 hk hoff).mp h)
      simp [hne1, hne2, ha k hk]
  · intro k hk
    unfold writeU8Bv writeU8
    have hne1 : b1 + BitVec.ofNat 64 k ≠ a1 + BitVec.ofNat 64 off :=
      Ne.symm (dualBuf_addr_ne_cross hd1 hoff hk)
    have hne2 : b2 + BitVec.ofNat 64 k ≠ a2 + BitVec.ofNat 64 off :=
      Ne.symm (dualBuf_addr_ne_cross hd2 hoff hk)
    simp [hne1, hne2, hb k hk]

private theorem dualBuf_writeU8_reloc_io {a1 b1 a2 b2 : BitVec 64} {m1 m2 : Mem}
    {off : Nat} {v : BitVec 8}
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hoff : off < 4096)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    RelocDualMemEq a1 b1 a2 b2
      (writeU8Bv m1 (b1 + BitVec.ofNat 64 off) v)
      (writeU8Bv m2 (b2 + BitVec.ofNat 64 off) v) := by
  have hd1' : DualBufDisjoint b1 a1 := ⟨hd1.2.1, hd1.1, Or.symm hd1.2.2⟩
  have hd2' : DualBufDisjoint b2 a2 := ⟨hd2.2.1, hd2.1, Or.symm hd2.2.2⟩
  have hrel' : RelocDualMemEq b1 a1 b2 a2 m1 m2 := ⟨hrel.2, hrel.1⟩
  have hres := dualBuf_writeU8_reloc_arena (v := v) hd1' hd2' hoff hrel'
  exact ⟨hres.2, hres.1⟩

private theorem readLoadWidth_reloc {m1 m2 : Mem} {p1 p2 idx : BitVec 64} {lw : LoadWidth}
    (hslice : ∀ k < 4096, m2 (p2 + BitVec.ofNat 64 k) = m1 (p1 + BitVec.ofNat 64 k))
    (hbound : idx.toNat + lw.byteWidth ≤ 4096) :
    readLoadWidth m2 (p2 + idx) lw = readLoadWidth m1 (p1 + idx) lw := by
  have hidx : idx = BitVec.ofNat 64 idx.toNat := by simp
  rw [hidx]
  have hbyte : ∀ j < lw.byteWidth,
      m2 (p2 + BitVec.ofNat 64 idx.toNat + BitVec.ofNat 64 j) =
      m1 (p1 + BitVec.ofNat 64 idx.toNat + BitVec.ofNat 64 j) := by
    intro j hj
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
    exact hslice (idx.toNat + j) (by omega)
  cases lw with
  | u8 =>
    simp only [readLoadWidth, readU8Bv]
    have h0 := hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)
    rw [h0]
  | u16 =>
    simp only [readLoadWidth, readU16]
    have h0 := hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)
    have h1 := hbyte 1 (by decide)
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    rw [e1, h0, h1]
  | u32 =>
    simp only [readLoadWidth]
    exact congrArg (BitVec.zeroExtend 64) (readU32_reloc_eq hslice (by simp [LoadWidth.byteWidth] at hbound; omega))
  | u64 =>
    simp only [readLoadWidth, readU64]
    have h0 := hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)
    have h1 := hbyte 1 (by decide); have h2 := hbyte 2 (by decide)
    have h3 := hbyte 3 (by decide); have h4 := hbyte 4 (by decide)
    have h5 := hbyte 5 (by decide); have h6 := hbyte 6 (by decide)
    have h7 := hbyte 7 (by decide)
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
    have e5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
    have e6 : (6#64 : BitVec 64) = BitVec.ofNat 64 6 := rfl
    have e7 : (7#64 : BitVec 64) = BitVec.ofNat 64 7 := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readLoadWidthBE_reloc {m1 m2 : Mem} {p1 p2 idx : BitVec 64} {lw : LoadWidth}
    (hslice : ∀ k < 4096, m2 (p2 + BitVec.ofNat 64 k) = m1 (p1 + BitVec.ofNat 64 k))
    (hbound : idx.toNat + lw.byteWidth ≤ 4096) :
    readLoadWidthBE m2 (p2 + idx) lw = readLoadWidthBE m1 (p1 + idx) lw := by
  have hidx : idx = BitVec.ofNat 64 idx.toNat := by simp
  rw [hidx]
  have hbyte : ∀ j < lw.byteWidth,
      m2 (p2 + BitVec.ofNat 64 idx.toNat + BitVec.ofNat 64 j) =
      m1 (p1 + BitVec.ofNat 64 idx.toNat + BitVec.ofNat 64 j) := by
    intro j hj
    rw [bv64_add_ofNat_add, bv64_add_ofNat_add]
    exact hslice (idx.toNat + j) (by omega)
  cases lw with
  | u8 =>
    simp only [readLoadWidthBE, readU8Bv]
    rw [hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)]
  | u16 =>
    simp only [readLoadWidthBE, readU16BE]
    have h0 := hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)
    have h1 := hbyte 1 (by decide)
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    rw [e1, h0, h1]
  | u32 =>
    simp only [readLoadWidthBE, readU32BE]
    have h0 := hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)
    have h1 := hbyte 1 (by decide); have h2 := hbyte 2 (by decide); have h3 := hbyte 3 (by decide)
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    rw [e1, e2, e3, h0, h1, h2, h3]
  | u64 =>
    simp only [readLoadWidthBE, readU64BE]
    have h0 := hslice idx.toNat (by simp [LoadWidth.byteWidth] at hbound; omega)
    have h1 := hbyte 1 (by decide); have h2 := hbyte 2 (by decide)
    have h3 := hbyte 3 (by decide); have h4 := hbyte 4 (by decide)
    have h5 := hbyte 5 (by decide); have h6 := hbyte 6 (by decide)
    have h7 := hbyte 7 (by decide)
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
    have e5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
    have e6 : (6#64 : BitVec 64) = BitVec.ofNat 64 6 := rfl
    have e7 : (7#64 : BitVec 64) = BitVec.ofNat 64 7 := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem writeStoreWidth_reloc_arena {a1 b1 a2 b2 idx v : BitVec 64} {m1 m2 : Mem}
    {sw : StoreWidth}
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hbound : idx.toNat + sw.byteWidth ≤ 4096)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    RelocDualMemEq a1 b1 a2 b2
      (writeStoreWidth m1 (a1 + idx) sw v)
      (writeStoreWidth m2 (a2 + idx) sw v) := by
  have hidx : idx = BitVec.ofNat 64 idx.toNat := by simp
  rw [hidx]
  cases sw with
  | u8 =>
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by simp [StoreWidth.byteWidth] at hbound; omega) hrel
  | u16 =>
    simp only [writeStoreWidth, writeU16]
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    rw [e1, bv64_add_ofNat_add, bv64_add_ofNat_add]
    have hb2 : idx.toNat + 2 ≤ 4096 := by simp [StoreWidth.byteWidth] at hbound; omega
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by omega) hrel
  | u32 =>
    simp only [writeStoreWidth, writeU32]
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    rw [e1, e2, e3]; simp only [bv64_add_ofNat_add]
    have hb4 : idx.toNat + 4 ≤ 4096 := by simp [StoreWidth.byteWidth] at hbound; omega
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by omega) hrel
  | u64 =>
    simp only [writeStoreWidth, writeU64]
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
    have e5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
    have e6 : (6#64 : BitVec 64) = BitVec.ofNat 64 6 := rfl
    have e7 : (7#64 : BitVec 64) = BitVec.ofNat 64 7 := rfl
    rw [e1, e2, e3, e4, e5, e6, e7]; simp only [bv64_add_ofNat_add]
    have hb8 : idx.toNat + 8 ≤ 4096 := by simp [StoreWidth.byteWidth] at hbound; omega
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by omega) hrel

private theorem writeStoreWidthBE_reloc_arena {a1 b1 a2 b2 idx v : BitVec 64} {m1 m2 : Mem}
    {sw : StoreWidth}
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hbound : idx.toNat + sw.byteWidth ≤ 4096)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    RelocDualMemEq a1 b1 a2 b2
      (writeStoreWidthBE m1 (a1 + idx) sw v)
      (writeStoreWidthBE m2 (a2 + idx) sw v) := by
  have hidx : idx = BitVec.ofNat 64 idx.toNat := by simp
  rw [hidx]
  cases sw with
  | u8 =>
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by simp [StoreWidth.byteWidth] at hbound; omega) hrel
  | u16 =>
    simp only [writeStoreWidthBE, writeU16BE]
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    rw [e1, bv64_add_ofNat_add, bv64_add_ofNat_add]
    have hb2 : idx.toNat + 2 ≤ 4096 := by simp [StoreWidth.byteWidth] at hbound; omega
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by omega) hrel
  | u32 =>
    simp only [writeStoreWidthBE, writeU32BE]
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    rw [e1, e2, e3]; simp only [bv64_add_ofNat_add]
    have hb4 : idx.toNat + 4 ≤ 4096 := by simp [StoreWidth.byteWidth] at hbound; omega
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by omega) hrel
  | u64 =>
    simp only [writeStoreWidthBE, writeU64BE]
    have e1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have e2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have e3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
    have e5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
    have e6 : (6#64 : BitVec 64) = BitVec.ofNat 64 6 := rfl
    have e7 : (7#64 : BitVec 64) = BitVec.ofNat 64 7 := rfl
    rw [e1, e2, e3, e4, e5, e6, e7]; simp only [bv64_add_ofNat_add]
    have hb8 : idx.toNat + 8 ≤ 4096 := by simp [StoreWidth.byteWidth] at hbound; omega
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    apply dualBuf_writeU8_reloc_arena hd1 hd2 (by omega)
    exact dualBuf_writeU8_reloc_arena hd1 hd2 (by omega) hrel

private theorem writeStoreWidth_reloc_io {a1 b1 a2 b2 idx v : BitVec 64} {m1 m2 : Mem}
    {sw : StoreWidth}
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hbound : idx.toNat + sw.byteWidth ≤ 4096)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    RelocDualMemEq a1 b1 a2 b2
      (writeStoreWidth m1 (b1 + idx) sw v)
      (writeStoreWidth m2 (b2 + idx) sw v) := by
  have hd1' : DualBufDisjoint b1 a1 := ⟨hd1.2.1, hd1.1, Or.symm hd1.2.2⟩
  have hd2' : DualBufDisjoint b2 a2 := ⟨hd2.2.1, hd2.1, Or.symm hd2.2.2⟩
  have hres := writeStoreWidth_reloc_arena (v := v) hd1' hd2' hbound ⟨hrel.2, hrel.1⟩
  exact ⟨hres.2, hres.1⟩

private theorem writeStoreWidthBE_reloc_io {a1 b1 a2 b2 idx v : BitVec 64} {m1 m2 : Mem}
    {sw : StoreWidth}
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hbound : idx.toNat + sw.byteWidth ≤ 4096)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    RelocDualMemEq a1 b1 a2 b2
      (writeStoreWidthBE m1 (b1 + idx) sw v)
      (writeStoreWidthBE m2 (b2 + idx) sw v) := by
  have hd1' : DualBufDisjoint b1 a1 := ⟨hd1.2.1, hd1.1, Or.symm hd1.2.2⟩
  have hd2' : DualBufDisjoint b2 a2 := ⟨hd2.2.1, hd2.1, Or.symm hd2.2.2⟩
  have hres := writeStoreWidthBE_reloc_arena (v := v) hd1' hd2' hbound ⟨hrel.2, hrel.1⟩
  exact ⟨hres.2, hres.1⟩

/-- Canonical dual-buffer memory copy placing `m0`'s `[a0, a0+4096)` at `a` and `[b0, b0+4096)` at `b`. -/
def mkDualMem (a0 b0 a b : BitVec 64) (m0 : Mem) : Mem :=
  fun addr =>
    if a.toNat ≤ addr.toNat ∧ addr.toNat < a.toNat + 4096 then
      m0 (a0 + BitVec.ofNat 64 (addr.toNat - a.toNat))
    else if b.toNat ≤ addr.toNat ∧ addr.toNat < b.toNat + 4096 then
      m0 (b0 + BitVec.ofNat 64 (addr.toNat - b.toNat))
    else
      0

private theorem mkDualMem_reloc {a0 b0 a b : BitVec 64} {m0 : Mem}
    (hd : DualBufDisjoint a b) :
    RelocDualMemEq a0 b0 a b m0 (mkDualMem a0 b0 a b m0) := by
  rcases hd with ⟨ha, hb, hdisj⟩
  constructor
  · intro off hoff
    unfold mkDualMem
    have hadd : (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have ho : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
      rw [ho, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    have hc : a.toNat ≤ a.toNat + off ∧ a.toNat + off < a.toNat + 4096 := by omega
    rw [if_pos hc]
    have hsub : a.toNat + off - a.toNat = off := by omega
    rw [hsub]
  · intro off hoff
    unfold mkDualMem
    have hadd : (b + BitVec.ofNat 64 off).toNat = b.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have ho : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
      rw [ho, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    have hna : ¬ (a.toNat ≤ b.toNat + off ∧ b.toNat + off < a.toNat + 4096) := by omega
    have hcb : b.toNat ≤ b.toNat + off ∧ b.toNat + off < b.toNat + 4096 := by omega
    rw [if_neg hna, if_pos hcb]
    have hsub : b.toNat + off - b.toNat = off := by omega
    rw [hsub]

private theorem inRangeSpanB_of_fixed_4096 {p q : BitVec 64} {w : Nat}
    (hp : p.toNat + 4096 < 2 ^ 64) (hw : 1 ≤ w) (hw8 : w ≤ 8)
    (hin : inRangeSpanB q w (p, 4096#64) = true) :
    p.toNat ≤ q.toNat ∧ q.toNat + w ≤ p.toNat + 4096 := by
  unfold inRangeSpanB at hin
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hin
  rcases hin with ⟨hwle, hdiff⟩
  have hsub : (q - p).toNat = if p.toNat ≤ q.toNat then q.toNat - p.toNat else q.toNat + 2 ^ 64 - p.toNat := by
    rw [BitVec.toNat_sub]
    have hq : q.toNat < 2 ^ 64 := q.isLt
    have hp' : p.toNat < 2 ^ 64 := p.isLt
    by_cases hle : p.toNat ≤ q.toNat
    · rw [if_pos hle]
      have : 2 ^ 64 - p.toNat + q.toNat = 2 ^ 64 + (q.toNat - p.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hle]
      have : 2 ^ 64 - p.toNat + q.toNat = q.toNat + 2 ^ 64 - p.toNat := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  have h4096sub : (4096#64 - BitVec.ofNat 64 w).toNat = 4096 - w := by
    rw [BitVec.toNat_sub, h4096, BitVec.toNat_ofNat]
    have hwm : w % 2 ^ 64 = w := Nat.mod_eq_of_lt (by omega)
    rw [hwm]
    have : 2 ^ 64 - w + 4096 = 2 ^ 64 + (4096 - w) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub, h4096sub] at hdiff
  by_cases hle : p.toNat ≤ q.toNat
  · rw [if_pos hle] at hdiff
    omega
  · rw [if_neg hle] at hdiff
    omega

private theorem two_copy_offset_bound_base0 {idx : BitVec 64} {w : Nat}
    (hw : 1 ≤ w) (hw8 : w ≤ 8)
    (h1 : inAnyRangeSpanB (0x00010000#64 + idx) w [(0x00010000#64, 4096#64), (0x10000000#64, 4096#64)] = true)
    (h2 : inAnyRangeSpanB (0x00010000#64 + idx) w [(0x00010000#64, 4096#64), (0x20000000#64, 4096#64)] = true) :
    idx.toNat + w ≤ 4096 := by
  simp only [inAnyRangeSpanB, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h1 h2
  have hinA : inRangeSpanB (0x00010000#64 + idx) w (0x00010000#64, 4096#64) = true := by
    rcases h1 with hA | hB1
    · exact hA
    · rcases h2 with hA | hB2
      · exact hA
      · have hb1 := inRangeSpanB_of_fixed_4096 (by decide) hw hw8 hB1
        have hb2 := inRangeSpanB_of_fixed_4096 (by decide) hw hw8 hB2
        have e1 : (0x10000000#64 : BitVec 64).toNat = 0x10000000 := rfl
        have e2 : (0x20000000#64 : BitVec 64).toNat = 0x20000000 := rfl
        rw [e1] at hb1; rw [e2] at hb2; omega
  have hba := inRangeSpanB_of_fixed_4096 (by decide) hw hw8 hinA
  have ea : (0x00010000#64 : BitVec 64).toNat = 0x00010000 := rfl
  rw [ea] at hba
  have hadd : (0x00010000#64 + idx).toNat = (0x00010000 + idx.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, ea]
  rw [hadd] at hba
  have hi : idx.toNat < 2 ^ 64 := idx.isLt
  by_cases hwrap : 0x00010000 + idx.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hwrap] at hba; omega
  · have hmod : (0x00010000 + idx.toNat) % 2 ^ 64 = 0x00010000 + idx.toNat - 2 ^ 64 := by
      have hsplit : 0x00010000 + idx.toNat = 2 ^ 64 + (0x00010000 + idx.toNat - 2 ^ 64) := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hba; omega

private theorem two_copy_offset_bound_base1 {idx : BitVec 64} {w : Nat}
    (hw : 1 ≤ w) (hw8 : w ≤ 8)
    (h1 : inAnyRangeSpanB (0x10000000#64 + idx) w [(0x00010000#64, 4096#64), (0x10000000#64, 4096#64)] = true)
    (h2 : inAnyRangeSpanB (0x10000000#64 + idx) w [(0x30000000#64, 4096#64), (0x10000000#64, 4096#64)] = true) :
    idx.toNat + w ≤ 4096 := by
  simp only [inAnyRangeSpanB, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h1 h2
  have hinB : inRangeSpanB (0x10000000#64 + idx) w (0x10000000#64, 4096#64) = true := by
    rcases h1 with hA1 | hB
    · rcases h2 with hA2 | hB
      · have ha1 := inRangeSpanB_of_fixed_4096 (by decide) hw hw8 hA1
        have ha2 := inRangeSpanB_of_fixed_4096 (by decide) hw hw8 hA2
        have e1 : (0x00010000#64 : BitVec 64).toNat = 0x00010000 := rfl
        have e2 : (0x30000000#64 : BitVec 64).toNat = 0x30000000 := rfl
        rw [e1] at ha1; rw [e2] at ha2; omega
      · exact hB
    · exact hB
  have hbb := inRangeSpanB_of_fixed_4096 (by decide) hw hw8 hinB
  have eb : (0x10000000#64 : BitVec 64).toNat = 0x10000000 := rfl
  rw [eb] at hbb
  have hadd : (0x10000000#64 + idx).toNat = (0x10000000 + idx.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, eb]
  rw [hadd] at hbb
  have hi : idx.toNat < 2 ^ 64 := idx.isLt
  by_cases hwrap : 0x10000000 + idx.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hwrap] at hbb; omega
  · have hmod : (0x10000000 + idx.toNat) % 2 ^ 64 = 0x10000000 + idx.toNat - 2 ^ 64 := by
      have hsplit : 0x10000000 + idx.toNat = 2 ^ 64 + (0x10000000 + idx.toNat - 2 ^ 64) := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hbb; omega

/-- Override pointer slots `0` (`%arena`) and `1` (`%io`) while keeping all scalar slots `≥ 2`. -/
def envWithBases (env : SlotEnv) (a b : BitVec 64) : SlotEnv :=
  fun s => if s == 0 then a else if s == 1 then b else env s

private theorem updateSlot_envWithBases {env : SlotEnv} {a b v : BitVec 64} {dst : Nat}
    (hdst : dst ≥ 2) :
    updateSlot (envWithBases env a b) dst v = envWithBases (updateSlot env dst v) a b := by
  funext s
  unfold updateSlot envWithBases
  by_cases hs0 : s = 0
  · subst hs0; simp [show ¬(0 = dst) by omega]
  · by_cases hs1 : s = 1
    · subst hs1; simp [show ¬(1 = dst) by omega]
    · simp [hs0, hs1]

private theorem envWithBases_ge2 {env : SlotEnv} {a b : BitVec 64} {s : Nat} (hs : s ≥ 2) :
    envWithBases env a b s = env s := by
  unfold envWithBases
  simp [show s ≠ 0 by omega, show s ≠ 1 by omega]

private theorem relocDualMemEq_trans {a0 b0 a1 b1 a2 b2 : BitVec 64} {m0 m1 m2 : Mem}
    (h1 : RelocDualMemEq a0 b0 a1 b1 m0 m1) (h2 : RelocDualMemEq a0 b0 a2 b2 m0 m2) :
    RelocDualMemEq a1 b1 a2 b2 m1 m2 :=
  ⟨fun off hoff => by rw [h2.1 off hoff, h1.1 off hoff],
   fun off hoff => by rw [h2.2 off hoff, h1.2 off hoff]⟩

private theorem loadWidth_byteWidth_bounds (lw : LoadWidth) :
    1 ≤ lw.byteWidth ∧ lw.byteWidth ≤ 8 := by
  cases lw <;> decide

private theorem storeWidth_byteWidth_bounds (sw : StoreWidth) :
    1 ≤ sw.byteWidth ∧ sw.byteWidth ≤ 8 := by
  cases sw <;> decide

private theorem dualBufDisjoint_c1 : DualBufDisjoint 0x00010000#64 0x10000000#64 := by
  refine ⟨by decide, by decide, Or.inl (by decide)⟩

private theorem dualBufDisjoint_c2 : DualBufDisjoint 0x00010000#64 0x20000000#64 := by
  refine ⟨by decide, by decide, Or.inl (by decide)⟩

private theorem dualBufDisjoint_c3 : DualBufDisjoint 0x30000000#64 0x10000000#64 := by
  refine ⟨by decide, by decide, Or.inr (by decide)⟩

private abbrev A1_CANON : BitVec 64 := 0x00010000#64
private abbrev B1_CANON : BitVec 64 := 0x10000000#64
private abbrev B2_CANON : BitVec 64 := 0x20000000#64
private abbrev A3_CANON : BitVec 64 := 0x30000000#64

private theorem envWithBases_idem (e : SlotEnv) (a0 b0 p q : BitVec 64) :
    envWithBases e p q = envWithBases (envWithBases e a0 b0) p q := by
  funext s
  unfold envWithBases
  by_cases hs0 : (s == 0) = true
  · simp [hs0]
  · simp only [hs0, ↓reduceIte]
    by_cases hs1 : (s == 1) = true
    · simp [hs1]
    · simp [hs0, hs1]

private theorem evalStoreWorldStmt_reloc_5copy
    (stmt : StoreWorldStmt) (honly : swPtrBaseOnly stmt = true) :
    ∀ (a0 b0 a b : BitVec 64) (env0 : SlotEnv) (m0 mC1 mC2 mC3 m : Mem),
      DualBufDisjoint a0 b0 → DualBufDisjoint a b →
      RelocDualMemEq a0 b0 A1_CANON B1_CANON m0 mC1 →
      RelocDualMemEq a0 b0 A1_CANON B2_CANON m0 mC2 →
      RelocDualMemEq a0 b0 A3_CANON B1_CANON m0 mC3 →
      RelocDualMemEq a0 b0 a b m0 m →
      SWStmtSafe [] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)]
        stmt (envWithBases env0 A1_CANON B1_CANON) { mem := mC1 } →
      SWStmtSafe [] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)]
        stmt (envWithBases env0 A1_CANON B2_CANON) { mem := mC2 } →
      SWStmtSafe [] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)]
        stmt (envWithBases env0 A3_CANON B1_CANON) { mem := mC3 } →
      let r0  := evalStoreWorldStmt [] stmt (envWithBases env0 a0 b0) { mem := m0 }
      let rC1 := evalStoreWorldStmt [] stmt (envWithBases env0 A1_CANON B1_CANON) { mem := mC1 }
      let rC2 := evalStoreWorldStmt [] stmt (envWithBases env0 A1_CANON B2_CANON) { mem := mC2 }
      let rC3 := evalStoreWorldStmt [] stmt (envWithBases env0 A3_CANON B1_CANON) { mem := mC3 }
      let r   := evalStoreWorldStmt [] stmt (envWithBases env0 a b) { mem := m }
      rC1.1 = envWithBases r0.1 A1_CANON B1_CANON ∧
      rC2.1 = envWithBases r0.1 A1_CANON B2_CANON ∧
      rC3.1 = envWithBases r0.1 A3_CANON B1_CANON ∧
      r.1   = envWithBases r0.1 a b ∧
      RelocDualMemEq a0 b0 A1_CANON B1_CANON r0.2.mem rC1.2.mem ∧
      RelocDualMemEq a0 b0 A1_CANON B2_CANON r0.2.mem rC2.2.mem ∧
      RelocDualMemEq a0 b0 A3_CANON B1_CANON r0.2.mem rC3.2.mem ∧
      RelocDualMemEq a0 b0 a b r0.2.mem r.2.mem := by
  induction stmt with
  | nop =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m _ _ hC1 hC2 hC3 hR _ _ _
    exact ⟨envWithBases_idem env0 a0 b0 A1_CANON B1_CANON,
           envWithBases_idem env0 a0 b0 A1_CANON B2_CANON,
           envWithBases_idem env0 a0 b0 A3_CANON B1_CANON,
           envWithBases_idem env0 a0 b0 a b, hC1, hC2, hC3, hR⟩
  | setConst dst imm =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m _ _ hC1 hC2 hC3 hR _ _ _
    simp only [swPtrBaseOnly, decide_eq_true_eq] at honly
    simp only [evalStoreWorldStmt, updateSlot_envWithBases honly]
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b, hC1, hC2, hC3, hR⟩
  | copy dst src =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m _ _ hC1 hC2 hC3 hR _ _ _
    simp only [swPtrBaseOnly, Bool.and_eq_true, decide_eq_true_eq] at honly
    rcases honly with ⟨hdst, hsrc⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hsrc, updateSlot_envWithBases hdst]
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b, hC1, hC2, hC3, hR⟩
  | binOp op dst lhs rhs =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m _ _ hC1 hC2 hC3 hR _ _ _
    simp only [swPtrBaseOnly, Bool.and_eq_true, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨hdst, hlhs⟩, hrhs⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hlhs, envWithBases_ge2 hrhs, updateSlot_envWithBases hdst]
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b, hC1, hC2, hC3, hR⟩
  | load rc lw dst base idx =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m _ _ hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨⟨_, hdst⟩, hbase⟩, hidx⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hidx]
    have ⟨hw1, hw8⟩ := loadWidth_byteWidth_bounds lw
    have hbound : (env0 idx).toNat + lw.byteWidth ≤ 4096 := by
      rcases hbase with rfl | rfl
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs2
        simp only [envWithBases, beq_self_eq_true, ↓reduceIte] at hs1 hs2
        exact two_copy_offset_bound_base0 hw1 hw8 hs1.2 hs2.2
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs3
        simp only [envWithBases, show ((1 : Nat) == 0) = false by decide,
          beq_self_eq_true, ↓reduceIte] at hs1 hs3
        exact two_copy_offset_bound_base1 hw1 hw8 hs1.2 hs3.2
    have hvalEq : ∀ (p q : BitVec 64) (m' : Mem), RelocDualMemEq a0 b0 p q m0 m' →
        readLoadWidth m' (envWithBases env0 p q base + env0 idx) lw =
        readLoadWidth m0 (envWithBases env0 a0 b0 base + env0 idx) lw := by
      intro p q m' hr
      rcases hbase with rfl | rfl
      · simp only [envWithBases, beq_self_eq_true, ↓reduceIte]
        exact readLoadWidth_reloc hr.1 hbound
      · simp only [envWithBases, show ((1 : Nat) == 0) = false by decide, beq_self_eq_true, ↓reduceIte]
        exact readLoadWidth_reloc hr.2 hbound
    rw [hvalEq _ _ _ hC1, hvalEq _ _ _ hC2, hvalEq _ _ _ hC3, hvalEq _ _ _ hR]
    simp only [updateSlot_envWithBases hdst]
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b, hC1, hC2, hC3, hR⟩
  | loadBE rc lw dst base idx =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m _ _ hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨⟨_, hdst⟩, hbase⟩, hidx⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hidx]
    have ⟨hw1, hw8⟩ := loadWidth_byteWidth_bounds lw
    have hbound : (env0 idx).toNat + lw.byteWidth ≤ 4096 := by
      rcases hbase with rfl | rfl
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs2
        simp only [envWithBases, beq_self_eq_true, ↓reduceIte] at hs1 hs2
        exact two_copy_offset_bound_base0 hw1 hw8 hs1.2 hs2.2
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs3
        simp only [envWithBases, show ((1 : Nat) == 0) = false by decide,
          beq_self_eq_true, ↓reduceIte] at hs1 hs3
        exact two_copy_offset_bound_base1 hw1 hw8 hs1.2 hs3.2
    have hvalEq : ∀ (p q : BitVec 64) (m' : Mem), RelocDualMemEq a0 b0 p q m0 m' →
        readLoadWidthBE m' (envWithBases env0 p q base + env0 idx) lw =
        readLoadWidthBE m0 (envWithBases env0 a0 b0 base + env0 idx) lw := by
      intro p q m' hr
      rcases hbase with rfl | rfl
      · simp only [envWithBases, beq_self_eq_true, ↓reduceIte]
        exact readLoadWidthBE_reloc hr.1 hbound
      · simp only [envWithBases, show ((1 : Nat) == 0) = false by decide, beq_self_eq_true, ↓reduceIte]
        exact readLoadWidthBE_reloc hr.2 hbound
    rw [hvalEq _ _ _ hC1, hvalEq _ _ _ hC2, hvalEq _ _ _ hC3, hvalEq _ _ _ hR]
    simp only [updateSlot_envWithBases hdst]
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b, hC1, hC2, hC3, hR⟩
  | store rc sw base idx val =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨⟨_, hbase⟩, hidx⟩, hval⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hidx, envWithBases_ge2 hval]
    have ⟨hw1, hw8⟩ := storeWidth_byteWidth_bounds sw
    have hbound : (env0 idx).toNat + sw.byteWidth ≤ 4096 := by
      rcases hbase with rfl | rfl
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs2
        simp only [envWithBases, beq_self_eq_true, ↓reduceIte] at hs1 hs2
        exact two_copy_offset_bound_base0 hw1 hw8 hs1.2 hs2.2
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs3
        simp only [envWithBases, show ((1 : Nat) == 0) = false by decide,
          beq_self_eq_true, ↓reduceIte] at hs1 hs3
        exact two_copy_offset_bound_base1 hw1 hw8 hs1.2 hs3.2
    have hmem : ∀ (p q : BitVec 64) (m' : Mem), DualBufDisjoint p q → RelocDualMemEq a0 b0 p q m0 m' →
        RelocDualMemEq a0 b0 p q
          (writeStoreWidth m0 (envWithBases env0 a0 b0 base + env0 idx) sw (env0 val))
          (writeStoreWidth m' (envWithBases env0 p q base + env0 idx) sw (env0 val)) := by
      intro p q m' hdp hr
      rcases hbase with rfl | rfl
      · simp only [envWithBases, beq_self_eq_true, ↓reduceIte]
        exact writeStoreWidth_reloc_arena hd0 hdp hbound hr
      · simp only [envWithBases, show ((1 : Nat) == 0) = false by decide, beq_self_eq_true, ↓reduceIte]
        exact writeStoreWidth_reloc_io hd0 hdp hbound hr
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b,
           hmem _ _ _ dualBufDisjoint_c1 hC1, hmem _ _ _ dualBufDisjoint_c2 hC2,
           hmem _ _ _ dualBufDisjoint_c3 hC3, hmem _ _ _ hd hR⟩
  | storeBE rc sw base idx val =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨⟨_, hbase⟩, hidx⟩, hval⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hidx, envWithBases_ge2 hval]
    have ⟨hw1, hw8⟩ := storeWidth_byteWidth_bounds sw
    have hbound : (env0 idx).toNat + sw.byteWidth ≤ 4096 := by
      rcases hbase with rfl | rfl
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs2
        simp only [envWithBases, beq_self_eq_true, ↓reduceIte] at hs1 hs2
        exact two_copy_offset_bound_base0 hw1 hw8 hs1.2 hs2.2
      · simp only [SWStmtSafe, envWithBases_ge2 hidx] at hs1 hs3
        simp only [envWithBases, show ((1 : Nat) == 0) = false by decide,
          beq_self_eq_true, ↓reduceIte] at hs1 hs3
        exact two_copy_offset_bound_base1 hw1 hw8 hs1.2 hs3.2
    have hmem : ∀ (p q : BitVec 64) (m' : Mem), DualBufDisjoint p q → RelocDualMemEq a0 b0 p q m0 m' →
        RelocDualMemEq a0 b0 p q
          (writeStoreWidthBE m0 (envWithBases env0 a0 b0 base + env0 idx) sw (env0 val))
          (writeStoreWidthBE m' (envWithBases env0 p q base + env0 idx) sw (env0 val)) := by
      intro p q m' hdp hr
      rcases hbase with rfl | rfl
      · simp only [envWithBases, beq_self_eq_true, ↓reduceIte]
        exact writeStoreWidthBE_reloc_arena hd0 hdp hbound hr
      · simp only [envWithBases, show ((1 : Nat) == 0) = false by decide, beq_self_eq_true, ↓reduceIte]
        exact writeStoreWidthBE_reloc_io hd0 hdp hbound hr
    exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
           envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
           envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
           envWithBases_idem _ a0 b0 a b,
           hmem _ _ _ dualBufDisjoint_c1 hC1, hmem _ _ _ dualBufDisjoint_c2 hC2,
           hmem _ _ _ dualBufDisjoint_c3 hC3, hmem _ _ _ hd hR⟩
  | call _ _ _ _ => simp [swPtrBaseOnly] at honly
  | callSW _ _ _ _ => simp [swPtrBaseOnly] at honly
  | ifNz cond t e iht ihe =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨hcond, ht⟩, he⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hcond]
    simp only [SWStmtSafe, envWithBases_ge2 hcond] at hs1 hs2 hs3
    by_cases hnz : (env0 cond != 0#64) = true
    · simp only [hnz, ↓reduceIte] at hs1 hs2 hs3 ⊢
      exact iht ht a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
    · simp only [hnz, ↓reduceIte] at hs1 hs2 hs3 ⊢
      exact ihe he a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
  | pair s1 s2 ih1 ih2 =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true] at honly
    rcases honly with ⟨h1, h2⟩
    simp only [SWStmtSafe] at hs1 hs2 hs3
    have hr1 := ih1 h1 a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1.1 hs2.1 hs3.1
    rcases hr1 with ⟨heC1, heC2, heC3, heR, hmC1, hmC2, hmC3, hmR⟩
    let r1_0 := evalStoreWorldStmt [] s1 (envWithBases env0 a0 b0) { mem := m0 }
    have hs1_2 : SWStmtSafe [] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)]
        s2 (envWithBases r1_0.1 A1_CANON B1_CANON)
        { mem := (evalStoreWorldStmt [] s1 (envWithBases env0 A1_CANON B1_CANON) { mem := mC1 }).2.mem } := by
      rw [← heC1]; exact hs1.2
    have hs2_2 : SWStmtSafe [] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)]
        s2 (envWithBases r1_0.1 A1_CANON B2_CANON)
        { mem := (evalStoreWorldStmt [] s1 (envWithBases env0 A1_CANON B2_CANON) { mem := mC2 }).2.mem } := by
      rw [← heC2]; exact hs2.2
    have hs3_2 : SWStmtSafe [] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)]
        s2 (envWithBases r1_0.1 A3_CANON B1_CANON)
        { mem := (evalStoreWorldStmt [] s1 (envWithBases env0 A3_CANON B1_CANON) { mem := mC3 }).2.mem } := by
      rw [← heC3]; exact hs3.2
    have hr2 := ih2 h2 a0 b0 a b r1_0.1 r1_0.2.mem
      (evalStoreWorldStmt [] s1 (envWithBases env0 A1_CANON B1_CANON) { mem := mC1 }).2.mem
      (evalStoreWorldStmt [] s1 (envWithBases env0 A1_CANON B2_CANON) { mem := mC2 }).2.mem
      (evalStoreWorldStmt [] s1 (envWithBases env0 A3_CANON B1_CANON) { mem := mC3 }).2.mem
      (evalStoreWorldStmt [] s1 (envWithBases env0 a b) { mem := m }).2.mem
      hd0 hd hmC1 hmC2 hmC3 hmR hs1_2 hs2_2 hs3_2
    have he0_eq : envWithBases r1_0.1 a0 b0 = r1_0.1 := by
      have h00 := ih1 h1 a0 b0 a0 b0 env0 m0 mC1 mC2 mC3 m0 hd0 hd0 hC1 hC2 hC3
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hs1.1 hs2.1 hs3.1
      exact h00.2.2.2.1.symm
    simp only [evalStoreWorldStmt]
    rw [heC1, heC2, heC3, heR]
    have he0_r : evalStoreWorldStmt [] s2 r1_0.1 r1_0.2 =
                 evalStoreWorldStmt [] s2 (envWithBases r1_0.1 a0 b0) { mem := r1_0.2.mem } := by
      rw [he0_eq]
    rw [he0_r]
    exact hr2
  | forLoop cnt it body ihb =>
    intro a0 b0 a b env0 m0 mC1 mC2 mC3 m hd0 hd hC1 hC2 hC3 hR hs1 hs2 hs3
    simp only [swPtrBaseOnly, Bool.and_eq_true, decide_eq_true_eq] at honly
    rcases honly with ⟨⟨hcnt, hit⟩, hbody⟩
    simp only [evalStoreWorldStmt, envWithBases_ge2 hcnt]
    simp only [SWStmtSafe, envWithBases_ge2 hcnt] at hs1 hs2 hs3
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt [] body e w0
      (updateSlot e1 it (i + 1#64), w1)
    have hloop : ∀ (k base : Nat) (e : SlotEnv) (m0' m1' m2' m3' m' : Mem),
        RelocDualMemEq a0 b0 A1_CANON B1_CANON m0' m1' →
        RelocDualMemEq a0 b0 A1_CANON B2_CANON m0' m2' →
        RelocDualMemEq a0 b0 A3_CANON B1_CANON m0' m3' →
        RelocDualMemEq a0 b0 a b m0' m' →
        SWForIterSafe stepFn (fun _ e w0 => SWStmtSafe [] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)]
          [(A1_CANON, 4096#64), (B1_CANON, 4096#64)] body e w0) base k (envWithBases e A1_CANON B1_CANON) { mem := m1' } →
        SWForIterSafe stepFn (fun _ e w0 => SWStmtSafe [] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)]
          [(A1_CANON, 4096#64), (B2_CANON, 4096#64)] body e w0) base k (envWithBases e A1_CANON B2_CANON) { mem := m2' } →
        SWForIterSafe stepFn (fun _ e w0 => SWStmtSafe [] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)]
          [(A3_CANON, 4096#64), (B1_CANON, 4096#64)] body e w0) base k (envWithBases e A3_CANON B1_CANON) { mem := m3' } →
        let l0 := evalSWForIter stepFn base k (envWithBases e a0 b0) { mem := m0' }
        let l1 := evalSWForIter stepFn base k (envWithBases e A1_CANON B1_CANON) { mem := m1' }
        let l2 := evalSWForIter stepFn base k (envWithBases e A1_CANON B2_CANON) { mem := m2' }
        let l3 := evalSWForIter stepFn base k (envWithBases e A3_CANON B1_CANON) { mem := m3' }
        let l  := evalSWForIter stepFn base k (envWithBases e a b) { mem := m' }
        l1.1 = envWithBases l0.1 A1_CANON B1_CANON ∧
        l2.1 = envWithBases l0.1 A1_CANON B2_CANON ∧
        l3.1 = envWithBases l0.1 A3_CANON B1_CANON ∧
        l.1  = envWithBases l0.1 a b ∧
        RelocDualMemEq a0 b0 A1_CANON B1_CANON l0.2.mem l1.2.mem ∧
        RelocDualMemEq a0 b0 A1_CANON B2_CANON l0.2.mem l2.2.mem ∧
        RelocDualMemEq a0 b0 A3_CANON B1_CANON l0.2.mem l3.2.mem ∧
        RelocDualMemEq a0 b0 a b l0.2.mem l.2.mem := by
      intro k
      induction k with
      | zero =>
        intro _ e m0' m1' m2' m3' m' h1 h2 h3 h4 _ _ _
        simp only [evalSWForIter]
        exact ⟨envWithBases_idem _ a0 b0 A1_CANON B1_CANON,
               envWithBases_idem _ a0 b0 A1_CANON B2_CANON,
               envWithBases_idem _ a0 b0 A3_CANON B1_CANON,
               envWithBases_idem _ a0 b0 a b, h1, h2, h3, h4⟩
      | succ k ihk =>
        intro base e m0' m1' m2' m3' m' h1 h2 h3 h4 sf1 sf2 sf3
        simp only [SWForIterSafe] at sf1 sf2 sf3
        have hb := ihb hbody a0 b0 a b e m0' m1' m2' m3' m' hd0 hd h1 h2 h3 h4 sf1.1 sf2.1 sf3.1
        rcases hb with ⟨be1, be2, be3, beR, bm1, bm2, bm3, bmR⟩
        let b0_res := evalStoreWorldStmt [] body (envWithBases e a0 b0) { mem := m0' }
        let eNext := updateSlot b0_res.1 it (BitVec.ofNat 64 base + 1#64)
        have hstep0 : stepFn (BitVec.ofNat 64 base) (envWithBases e a0 b0) { mem := m0' } =
            (envWithBases eNext a0 b0, b0_res.2) := by
          have hb00 := ihb hbody a0 b0 a0 b0 e m0' m1' m2' m3' m0' hd0 hd0 h1 h2 h3
            ⟨fun _ _ => rfl, fun _ _ => rfl⟩ sf1.1 sf2.1 sf3.1
          have hb0eq : envWithBases b0_res.1 a0 b0 = b0_res.1 := hb00.2.2.2.1.symm
          dsimp only [stepFn, eNext]
          rw [← updateSlot_envWithBases hit, hb0eq]
        have hstep1 : stepFn (BitVec.ofNat 64 base) (envWithBases e A1_CANON B1_CANON) { mem := m1' } =
            (envWithBases eNext A1_CANON B1_CANON, (evalStoreWorldStmt [] body (envWithBases e A1_CANON B1_CANON) { mem := m1' }).2) := by
          dsimp only [stepFn, eNext]; rw [be1, updateSlot_envWithBases hit]
        have hstep2 : stepFn (BitVec.ofNat 64 base) (envWithBases e A1_CANON B2_CANON) { mem := m2' } =
            (envWithBases eNext A1_CANON B2_CANON, (evalStoreWorldStmt [] body (envWithBases e A1_CANON B2_CANON) { mem := m2' }).2) := by
          dsimp only [stepFn, eNext]; rw [be2, updateSlot_envWithBases hit]
        have hstep3 : stepFn (BitVec.ofNat 64 base) (envWithBases e A3_CANON B1_CANON) { mem := m3' } =
            (envWithBases eNext A3_CANON B1_CANON, (evalStoreWorldStmt [] body (envWithBases e A3_CANON B1_CANON) { mem := m3' }).2) := by
          dsimp only [stepFn, eNext]; rw [be3, updateSlot_envWithBases hit]
        have hstepR : stepFn (BitVec.ofNat 64 base) (envWithBases e a b) { mem := m' } =
            (envWithBases eNext a b, (evalStoreWorldStmt [] body (envWithBases e a b) { mem := m' }).2) := by
          dsimp only [stepFn, eNext]; rw [beR, updateSlot_envWithBases hit]
        have sf1' := sf1.2; rw [hstep1] at sf1'
        have sf2' := sf2.2; rw [hstep2] at sf2'
        have sf3' := sf3.2; rw [hstep3] at sf3'
        simp only [evalSWForIter]
        rw [hstep0, hstep1, hstep2, hstep3, hstepR]
        exact ihk (base + 1) eNext b0_res.2.mem
          (evalStoreWorldStmt [] body (envWithBases e A1_CANON B1_CANON) { mem := m1' }).2.mem
          (evalStoreWorldStmt [] body (envWithBases e A1_CANON B2_CANON) { mem := m2' }).2.mem
          (evalStoreWorldStmt [] body (envWithBases e A3_CANON B1_CANON) { mem := m3' }).2.mem
          (evalStoreWorldStmt [] body (envWithBases e a b) { mem := m' }).2.mem
          bm1 bm2 bm3 bmR sf1' sf2' sf3'
    have hinit_upd : ∀ p q, updateSlot (envWithBases env0 p q) it 0#64 =
        envWithBases (updateSlot env0 it 0#64) p q := fun p q => updateSlot_envWithBases hit
    rw [hinit_upd a0 b0, hinit_upd A1_CANON B1_CANON, hinit_upd A1_CANON B2_CANON,
        hinit_upd A3_CANON B1_CANON, hinit_upd a b]
    have sf1' := hs1.2; rw [hinit_upd A1_CANON B1_CANON] at sf1'
    have sf2' := hs2.2; rw [hinit_upd A1_CANON B2_CANON] at sf2'
    have sf3' := hs3.2; rw [hinit_upd A3_CANON B1_CANON] at sf3'
    exact hloop (env0 cnt).toNat 0 (updateSlot env0 it 0#64) m0 mC1 mC2 mC3 m
      hC1 hC2 hC3 hR sf1' sf2' sf3'

private theorem swEntryPreSat_dual_4096 (a b op arg : BitVec 64) (m : Mem)
    (hd : DualBufDisjoint a b) :
    let init : MemAbiInitState :=
      { rdi := a, rsi := b, rdx := op, rcx := arg, mem0 := m,
        readable := [(a, 4096#64), (b, 4096#64)],
        rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
        rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
        rsp0 := 0x0000000000001008#64, retAddr := 0#64,
        zf0 := none, cf0 := none, sf0 := none, of0 := none }
    SWEntryPreSat packedRelPtrEntryPre init [(a, 4096#64), (b, 4096#64)] := by
  rcases hd with ⟨ha, hb, _⟩
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  have h4095 : (4096#64 - 1#64 : BitVec 64).toNat = 4095 := rfl
  have hnwA : noWrapB (a, 4096#64) = true := by
    simp only [noWrapB, Bool.or_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, h4095]
    right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hnwB : noWrapB (b, 4096#64) = true := by
    simp only [noWrapB, Bool.or_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, h4095]
    right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hcoverA : inAnyRangeSpanB a 4096 [(a, 4096#64), (b, 4096#64)] = true := by
    simp only [inAnyRangeSpanB, Bool.or_eq_true]
    left
    unfold inRangeSpanB
    simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.sub_self, h4096]
    exact ⟨Nat.le_refl _, by decide⟩
  have hcoverB : inAnyRangeSpanB b 4096 [(a, 4096#64), (b, 4096#64)] = true := by
    simp only [inAnyRangeSpanB, Bool.or_eq_true]
    right; left
    unfold inRangeSpanB
    simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.sub_self, h4096]
    exact ⟨Nat.le_refl _, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; cases hp
  · intro p hp
    simp only [packedRelPtrEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by decide, ⟨hnwA, Or.inr hcoverA⟩, ⟨hnwA, Or.inr hcoverA⟩⟩
    · refine ⟨by decide, ⟨hnwB, Or.inr hcoverB⟩, ⟨hnwB, Or.inr hcoverB⟩⟩
  · intro s hs; cases hs
  · intro t ht; cases ht
  · intro b' hb'; cases hb'

private theorem initSlotEnv_eq_envWithBases (a0 b0 a b op arg : BitVec 64) :
    initSlotEnv a b op arg = envWithBases (initSlotEnv a0 b0 op arg) a b := by
  funext s
  unfold initSlotEnv envWithBases
  match s with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

/-- **Direct-on-AST Relocation Invariance (`evalStoreWorldProg_packedRelPtr_reloc`)**:
Running the EXACT parsed `packedRelPtrProg` AST on ANY two disjoint 4096-byte `(arena, io)`
pairs `(a1, b1)` and `(a2, b2)` with identical byte contents yields IDENTICAL 64-bit return
value AND IDENTICAL relative bytes in both `%arena[0..4096)` and `%io[0..4096)`! -/
theorem evalStoreWorldProg_packedRelPtr_reloc
    (a1 b1 a2 b2 op arg : BitVec 64) (m1 m2 : Mem)
    (hd1 : DualBufDisjoint a1 b1) (hd2 : DualBufDisjoint a2 b2)
    (hrel : RelocDualMemEq a1 b1 a2 b2 m1 m2) :
    let spec1 := evalStoreWorldProg packedRelPtrProg [] a1 b1 op arg m1
    let spec2 := evalStoreWorldProg packedRelPtrProg [] a2 b2 op arg m2
    spec2.1 = spec1.1 ∧ RelocDualMemEq a1 b1 a2 b2 spec1.2 spec2.2 := by
  let mC1 := mkDualMem a1 b1 A1_CANON B1_CANON m1
  let mC2 := mkDualMem a1 b1 A1_CANON B2_CANON m1
  let mC3 := mkDualMem a1 b1 A3_CANON B1_CANON m1
  have hsC1 : SWStmtSafe [] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)] [(A1_CANON, 4096#64), (B1_CANON, 4096#64)]
      packedRelPtrProg.body (envWithBases (initSlotEnv a1 b1 op arg) A1_CANON B1_CANON) { mem := mC1 } := by
    rw [← initSlotEnv_eq_envWithBases]
    exact (checkStoreWorldSafeWithCallees_sound packedRelPtrProg [] packedRelPtrEntryPre []
      packedRelPtr_safe (SWPreMapSound.nil []) _ _
      (swEntryPreSat_dual_4096 A1_CANON B1_CANON op arg mC1 dualBufDisjoint_c1)).2
  have hsC2 : SWStmtSafe [] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)] [(A1_CANON, 4096#64), (B2_CANON, 4096#64)]
      packedRelPtrProg.body (envWithBases (initSlotEnv a1 b1 op arg) A1_CANON B2_CANON) { mem := mC2 } := by
    rw [← initSlotEnv_eq_envWithBases]
    exact (checkStoreWorldSafeWithCallees_sound packedRelPtrProg [] packedRelPtrEntryPre []
      packedRelPtr_safe (SWPreMapSound.nil []) _ _
      (swEntryPreSat_dual_4096 A1_CANON B2_CANON op arg mC2 dualBufDisjoint_c2)).2
  have hsC3 : SWStmtSafe [] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)] [(A3_CANON, 4096#64), (B1_CANON, 4096#64)]
      packedRelPtrProg.body (envWithBases (initSlotEnv a1 b1 op arg) A3_CANON B1_CANON) { mem := mC3 } := by
    rw [← initSlotEnv_eq_envWithBases]
    exact (checkStoreWorldSafeWithCallees_sound packedRelPtrProg [] packedRelPtrEntryPre []
      packedRelPtr_safe (SWPreMapSound.nil []) _ _
      (swEntryPreSat_dual_4096 A3_CANON B1_CANON op arg mC3 dualBufDisjoint_c3)).2
  have h5 := evalStoreWorldStmt_reloc_5copy packedRelPtrProg.body packedRelPtr_ptr_base_only
    a1 b1 a2 b2 (initSlotEnv a1 b1 op arg) m1 mC1 mC2 mC3 m2
    hd1 hd2 (mkDualMem_reloc dualBufDisjoint_c1) (mkDualMem_reloc dualBufDisjoint_c2)
    (mkDualMem_reloc dualBufDisjoint_c3) hrel hsC1 hsC2 hsC3
  rcases h5 with ⟨_, _, _, heR, _, _, _, hmR⟩
  have hinit1 : envWithBases (initSlotEnv a1 b1 op arg) a1 b1 = initSlotEnv a1 b1 op arg :=
    (initSlotEnv_eq_envWithBases a1 b1 a1 b1 op arg).symm
  have hinit2 : envWithBases (initSlotEnv a1 b1 op arg) a2 b2 = initSlotEnv a2 b2 op arg :=
    (initSlotEnv_eq_envWithBases a1 b1 a2 b2 op arg).symm
  rw [hinit1, hinit2] at heR hmR
  unfold evalStoreWorldProg
  dsimp only
  constructor
  · rw [heR]
    exact envWithBases_ge2 (by decide : packedRelPtrProg.retSlot ≥ 2)
  · exact hmR

/-- **Flagship Theorem (`packed_relptr_regalloc_pcc_sound`)**:
Full hardware x86-64 machine-byte soundness for the verbatim 5,054-byte register-allocated
`packed_relptr_arena_exec` binary (`197` slots, `320 B` spill frame, `368 B` static stack,
`5` saved callee-saved GPRs `rbx/r12..r15`, `0` callees), proved via
`X86_64RegAllocLinkedSem.validateRALinked_sound` over arbitrary initial stack memory
`(stackMem0 : Mem)` and universal adversarial caller-saved havoc `(havoc : RAHavoc)`. -/
theorem packed_relptr_regalloc_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 368 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat packedRelPtrEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked packedRelPtrImageChunks.flatten [] init.readable writable havoc
        steps (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound packedRelPtrProg packedRelPtrPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost packedRelPtrProg packedRelPtrPlan [] init writable stackLimit post := by
  have hsafe := checkStoreWorldSafeWithCallees_sound packedRelPtrProg []
    packedRelPtrEntryPre [] packedRelPtr_safe (SWPreMapSound.nil []) init writable hpre
  exact validateRALinked_sound packedRelPtrProg packedRelPtrPlan []
    packedRelPtrImageChunks packedRelPtr_validated init writable stackLimit stackMem0 havoc
    ⟨halign, hstack, hdisj, hsafe.2, fun _ hlc => by cases hlc⟩

/-- **Hardware Machine-Byte Position-Independence (`packed_relptr_hardware_relocation_invariance`)**:
Running the verbatim 5,054-byte x86-64 binary (`ExecRALinked`) on ANY two arbitrary
relocated virtual base address pairs `(init1.rdi, init1.rsi)` and `(init2.rdi, init2.rsi)`
carrying identical 4096-byte `%arena` and `%io` contents (with arbitrary stack memories
`stackMem1, stackMem2` and universal havoc `havoc1, havoc2`) produces IDENTICAL x86-64
return register `post2.regs .rax = post1.regs .rax` AND IDENTICAL relative output bytes
in BOTH `%arena[0..4096)` AND `%io[0..4096)`! -/
theorem packed_relptr_hardware_relocation_invariance
    (init1 init2 : MemAbiInitState) (writable1 writable2 : List MemRange)
    (stackLimit1 stackLimit2 : Nat) (stackMem1 stackMem2 : Mem) (havoc1 havoc2 : RAHavoc)
    (hop : init2.rdx = init1.rdx) (harg : init2.rcx = init1.rcx)
    (halign1 : init1.rsp0.toNat % 16 = 8) (halign2 : init2.rsp0.toNat % 16 = 8)
    (hstack1 : 368 ≤ stackLimit1) (hstack2 : 368 ≤ stackLimit2)
    (hdisj1 : StackMemDisjoint init1.rsp0 stackLimit1 init1.readable writable1)
    (hdisj2 : StackMemDisjoint init2.rsp0 stackLimit2 init2.readable writable2)
    (hpre1 : SWEntryPreSat packedRelPtrEntryPre init1 writable1)
    (hpre2 : SWEntryPreSat packedRelPtrEntryPre init2 writable2)
    (hd1 : DualBufDisjoint init1.rdi init1.rsi)
    (hd2 : DualBufDisjoint init2.rdi init2.rsi)
    (hrel : RelocDualMemEq init1.rdi init1.rsi init2.rdi init2.rsi init1.mem0 init2.mem0) :
    ∃ (steps1 steps2 : Nat) (post1 post2 : RALinkedState),
      ExecRALinked packedRelPtrImageChunks.flatten [] init1.readable writable1 havoc1
        steps1 (mkInitialRAState init1 stackLimit1 stackMem1) post1 ∧
      ExecRALinked packedRelPtrImageChunks.flatten [] init2.readable writable2 havoc2
        steps2 (mkInitialRAState init2 stackLimit2 stackMem2) post2 ∧
      post2.regs .rax = post1.regs .rax ∧
      RelocDualMemEq init1.rdi init1.rsi init2.rdi init2.rsi
        (unifiedToHeapMem init1.rsp0 stackLimit1 init1.mem0 post1.mem)
        (unifiedToHeapMem init2.rsp0 stackLimit2 init2.mem0 post2.mem) := by
  obtain ⟨steps1, post1, hex1, _, hpost1⟩ :=
    packed_relptr_regalloc_pcc_sound init1 writable1 stackLimit1 stackMem1 havoc1
      halign1 hstack1 hdisj1 hpre1
  obtain ⟨steps2, post2, hex2, _, hpost2⟩ :=
    packed_relptr_regalloc_pcc_sound init2 writable2 stackLimit2 stackMem2 havoc2
      halign2 hstack2 hdisj2 hpre2
  have hrelSpec := evalStoreWorldProg_packedRelPtr_reloc
    init1.rdi init1.rsi init2.rdi init2.rsi init1.rdx init1.rcx init1.mem0 init2.mem0
    hd1 hd2 hrel
  rcases hpost1 with ⟨_, _, _, hrax1, _, hheap1, _⟩
  rcases hpost2 with ⟨_, _, _, hrax2, _, hheap2, _⟩
  simp only [List.map_nil] at hrax1 hrax2 hheap1 hheap2
  rw [hop, harg] at hrax2 hheap2
  refine ⟨steps1, steps2, post1, post2, hex1, hex2, ?_, ?_⟩
  · rw [hrax2, hrax1, hrelSpec.1]
  · constructor
    · intro off hoff
      rw [hheap2, hheap1]
      exact hrelSpec.2.1 off hoff
    · intro off hoff
      rw [hheap2, hheap1]
      exact hrelSpec.2.2 off hoff

/-- **Constructive Non-Vacuity Theorem (`packed_relptr_regalloc_pcc_nonvacuous`)**:
Constructively witnesses a concrete aligned, stack-disjoint, non-wrapping initial state
satisfying EVERY hypothesis of `packed_relptr_regalloc_pcc_sound` and producing a live
halted x86-64 execution for arbitrary `(stackMem0 : Mem)` and `(havoc : RAHavoc)`! -/
theorem packed_relptr_regalloc_pcc_nonvacuous
    (stackMem0 : Mem) (havoc : RAHavoc) :
    ∃ (init : MemAbiInitState) (writable : List MemRange)
      (steps : Nat) (post : RALinkedState),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 4096 init.readable writable ∧
      SWEntryPreSat packedRelPtrEntryPre init writable ∧
      ExecRALinked packedRelPtrImageChunks.flatten [] init.readable writable havoc
        steps (mkInitialRAState init 4096 stackMem0) post ∧
      LinkedPost packedRelPtrProg packedRelPtrPlan [] init writable 4096 post := by
  obtain ⟨init, writable, halign, hdisj, hpre⟩ :=
    checkSWEntryPreSat_sound_full packedRelPtrEntryPre 4096 (by decide) packedRelPtr_entryPre_sat_check
  obtain ⟨steps, post, hexec, _, hpost⟩ :=
    packed_relptr_regalloc_pcc_sound init writable 4096 stackMem0 havoc
      halign (by decide) hdisj hpre
  exact ⟨init, writable, steps, post, halign, hdisj, hpre, hexec, hpost⟩

/-- **1-Bit Machine-Byte Tamper Negative Control (`neg_packed_relptr_1bit_code_tamper_rejected`)**:
Flipping 1 bit (`0x53 -> 0x52`) in byte 0 of the verbatim 5,054-byte x86-64 machine binary
causes `validateRALinked` to reject fail-closed (`= false`) by `rfl`! -/
def packedRelPtrTamperedChunks : List (List UInt8) :=
  match packedRelPtrImageChunks with
  | (b0 :: bs) :: rest => ((b0 ^^^ 0x01) :: bs) :: rest
  | other => other

theorem neg_packed_relptr_1bit_code_tamper_rejected :
    validateRALinked packedRelPtrProg packedRelPtrPlan [] packedRelPtrTamperedChunks = false := rfl

end NoblePackedRelPtrE2E
