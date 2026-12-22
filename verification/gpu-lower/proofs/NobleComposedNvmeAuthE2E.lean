/-
# Closed End-to-End Composed Authorized NVMe Root Proof (`NobleComposedNvmeAuthE2E`)

Step 2 Astra Pre-Push Blocker #1 (Lean side) — Pure Lean 4.35 **CLOSED** E2E compositional
trace & functional proof for the ACTUAL shipping `CanonicalLinkedPcc` linked x86-64 machine
image of `kernels/os/os_step_root_nvme_auth_v2.nssa` (`os_step_root_nvme_auth_exec`,
14,243 B = 2,966 B root caller + 4 concrete certified children + 25 B `0xCC` alignment padding).

ZERO abstract `ComposedChildren` parameter, ZERO caller-supplied CHECK-preservation
proposition, and ZERO byte-ignoring mock executor:
- Embeds all 4 concrete child `StoreWorldProg` ASTs (`childProg_0..3`) and exact placed byte
  slices (`off=2976` 569 B, `off=3552` 3,088 B, `off=6640` 4,072 B, `off=10720` 3,523 B),
  certified via real `X86_64StoreWorldSem` (`validateStoreWorldLinked`, `store_world_to_callee_contract`,
  `execSWLinkedCalleeInclusiveFn`, `peakStackSWLinkedCalleeInclusiveFn`, stack bounds `136/728/952/904`,
  root static peak stack `1,112 <= 1,536`).
- Derives `os_cap_arena` (`op = 2` CHECK) memory preservation and revocation / stale-epoch /
  wrong-scheme / OOB-slot / FLUSH-with-READ-only-cap denial directly from concrete
  `evalStoreWorldProg childProg_1 []`.
- Derives all 6 frozen `os_nvme_queue_v2` return codes (`-95`, `-97`, `0`, `1`, `-96`, `0`)
  and SQE/CQE state updates directly from concrete `evalStoreWorldProg childProg_3 []`.
- Exports the CLOSED top-level release theorem `composed_nvme_auth_e2e_closed_certified` and
  real-machine non-vacuity witnesses (`ExecRALinkedWithEvents` + `ExecRALinked` on
  `osStepRootNvmeAuthV2LinkedBytes` + `realComposedCallees`).

Imports `NobleRegAllocTraceSem` strictly read-only (ZERO edits to existing `.lean` files).
Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
(0 `sorryAx`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`), verified under ALL THREE
pinned Lean 4.35 kernels (`nanoda_bin` strict 8 MiB stack, `con-ron --verified --jobs=1`,
and `leanchecker-paranoid --fresh`).
-/
import NobleRegAllocTraceSem

namespace NobleComposedNvmeAuthE2E

open NobleMemSem (Mem MemRange memFramePreserved inAnyRangeSpanB inRange inRangeB
  inRangeSpanB readU8Bv readU16 readU32 readU64 writeU8Bv writeU16 writeU32 writeU64)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem (ScalarBinOp LoadWidth evalScalarBinOp evalArgAt readLoadWidth
  CalleeContract LinkEntry CalleeFramePreserving StackMemDisjoint stackRange
  spanInRanges spanInRanges_subspan argAt4
  linkTableWellFormed hasBytesAt SlotEnv updateSlot initSlotEnv)
open X86_64StoreWorldSem (StoreWidth MemRegionClass StoreWorldStmt StoreWorldProg World
  StoreWorldEntryPre SWEntryPreSat SWEntryPreSatRaw SWPreMapSound
  checkStoreWorldSafeWithCallees checkStoreWorldSafeWithCallees_sound
  evalStoreWorldStmt evalStoreWorldProg writeStoreWidth)
open X86_64RegAllocSem (Gpr RegFile updateReg readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq writeMem64Le_outside readMem64Le_writeMem64Le_disjoint
  readMem64Le_congr rangesDisjoint)
open X86_64RegAllocLinkedSem
open NobleAuthorityInterfaceSem (RegionId AuthorityId SinkId AuthRequest AuthPermit
  ProtectedEvent spanOverlapsRangeAux spanOverlapsRangeB
  protectedReadEvents protectedWriteEvents ProtectedEventConfig
  evalStoreWorldStmtWithEvents evalWithEvents evalWithEvents_erases_to_evalStoreWorldProg
  SinkPolicyRule AuthorityPolicy consumeOnePermit stepEventTraceAuth
  checkEventTraceAuthFrom checkEventTraceAuthorized EventTraceAuthorized
  checkEventTraceAuthFrom_append eventTraceAuthorized_prefix
  CalleeEventsArityOk)
open NobleRegAllocTraceSem

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000


open X86_64StoreWorldSem (validateStoreWorldLinked swArityOkB checkSWEntryPreSat
  swStaticStackBound store_world_to_callee_contract store_world_to_callee_resource_sound
  storeWorldToCalleeContract StoreWorldCallee
  execSWLinkedCalleeInclusiveFn peakStackSWLinkedCalleeInclusiveFn
  runSWLinkedConcreteDetInclusiveState stepSWLinkedConcreteDetInclusiveWithHavoc
  writeStoreWidth_preserves_frame)
open X86_64CallLinkSem (LinkedCallee CallerSavedHavoc CallLinkState hasBytesAt_append hasBytesAt_nil)
open NobleAuthorityInterfaceSem (runSWLinkedConcreteDetInclusiveState_fuel_det)

/-! ============================================================================
    SECTION 1: Embedded ACTUAL `os_step_root_nvme_auth_v2.nssa` AST,
               `CanonicalLinkedPcc` Plan, 4 Child Byte Slices, and
               14,243 B Linked x86-64 Machine Image
    ============================================================================ -/

def hashBootInit : String :=
  "b5dfa1b9aec3695efa2fe4786dca79f7faa5b693584b175351a27d6b51cd8b0c"
def hashCapArena : String :=
  "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93"
def hashGpuAuth : String :=
  "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce"
def hashNvmeQueueV2 : String :=
  "9e58b74d8cf7f87a5086d048ad1252c5d7ab582bb74cbcffe60fd85705c334cb"

def osStepRootNvmeAuthEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 16384), (1, 128)]
  hasWorldToken := true

def childPre_0 : StoreWorldEntryPre where
  writableConst := [(0, 4096), (1, 128)]
  hasWorldToken := true

def childPre_1 : StoreWorldEntryPre where
  writableConst := [(0, 2048), (1, 64)]
  hasWorldToken := true

def childPre_2 : StoreWorldEntryPre where
  writableConst := [(0, 4096), (1, 64)]
  hasWorldToken := true

def childPre_3 : StoreWorldEntryPre where
  writableConst := [(0, 4096), (1, 128)]
  hasWorldToken := true

def osStepRootNvmeAuthSWPreMap : List (Nat × StoreWorldEntryPre) :=
  [(0, childPre_0), (1, childPre_1), (2, childPre_2), (3, childPre_3)]

def osStepRootNvmeAuthProg : StoreWorldProg where
  numSlots := 121
  frameBytes := 976
  retSlot := 42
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
              (.pair
                (.setConst 7 (0x0000000000000003#64))
                (.setConst 8 (0x0000000000000004#64)))))
          (.pair
            (.pair
              (.setConst 9 (0x0000000000000005#64))
              (.pair
                (.setConst 10 (0x0000000000000008#64))
                (.setConst 11 (0x0000000000000010#64))))
            (.pair
              (.setConst 12 (0x0000000000000018#64))
              (.pair
                (.setConst 13 (0x000000000000001f#64))
                (.setConst 14 (0x0000000000000020#64))))))
        (.pair
          (.pair
            (.pair
              (.setConst 15 (0x0000000000000028#64))
              (.setConst 16 (0x0000000000000030#64)))
            (.pair
              (.setConst 17 (0x0000000000000038#64))
              (.pair
                (.setConst 18 (0x0000000000000040#64))
                (.setConst 19 (0x0000000000000048#64)))))
          (.pair
            (.pair
              (.setConst 20 (0x0000000000000050#64))
              (.pair
                (.setConst 21 (0x0000000000000060#64))
                (.setConst 22 (0x0000000000000068#64))))
            (.pair
              (.setConst 23 (0x0000000000000070#64))
              (.pair
                (.setConst 24 (0x0000000000000078#64))
                (.setConst 25 (0x000000004b45524e#64)))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 26 (0xfffffffffffffffe#64))
              (.setConst 27 (0xffffffffffffffe2#64)))
            (.pair
              (.setConst 28 (0x0000000000000000#64))
              (.pair
                (.binOp .add 29 0 28)
                (.setConst 30 (0x0000000000000800#64)))))
          (.pair
            (.pair
              (.binOp .add 31 0 30)
              (.pair
                (.setConst 32 (0x0000000000000840#64))
                (.binOp .add 33 0 32)))
            (.pair
              (.setConst 34 (0x00000000000008c0#64))
              (.pair
                (.binOp .add 35 0 34)
                (.setConst 36 (0x0000000000001000#64))))))
        (.pair
          (.pair
            (.pair
              (.binOp .add 37 0 36)
              (.pair
                (.setConst 38 (0x0000000000002000#64))
                (.binOp .add 39 0 38)))
            (.pair
              (.load .ram .u64 40 1 12)
              (.pair
                (.load .ram .u64 41 35 4)
                (.copy 42 26))))
          (.pair
            (.pair
              (.binOp .eq 43 2 4)
              (.pair
                (.ifNz 43
                  (.pair
                    (.binOp .eq 44 41 4)
                    (.ifNz 44
                      (.pair
                        (.callSW 45 0 "b5dfa1b9aec3695efa2fe4786dca79f7faa5b693584b175351a27d6b51cd8b0c" [39, 1, 11, 3])
                        (.pair
                          (.binOp .eq 46 45 4)
                          (.ifNz 46
                            (.pair
                              (.pair
                                (.store .ram .u64 31 4 5)
                                (.store .ram .u64 31 10 13))
                              (.pair
                                (.callSW 47 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 5, 4])
                                (.pair
                                  (.binOp .eq 48 47 4)
                                  (.ifNz 48
                                    (.pair
                                      (.pair
                                        (.pair
                                          (.load .ram .u64 49 31 14)
                                          (.pair
                                            (.load .ram .u64 50 31 15)
                                            (.store .ram .u64 35 15 49)))
                                        (.pair
                                          (.store .ram .u64 35 16 50)
                                          (.pair
                                            (.store .ram .u64 1 21 49)
                                            (.store .ram .u64 1 22 50))))
                                      (.pair
                                        (.pair
                                          (.store .ram .u64 33 4 49)
                                          (.pair
                                            (.store .ram .u64 33 10 5)
                                            (.store .ram .u64 33 11 5)))
                                        (.pair
                                          (.pair
                                            (.store .ram .u64 33 12 13)
                                            (.callSW 51 2 "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce" [37, 33, 4, 25]))
                                          (.pair
                                            (.binOp .eq 52 51 4)
                                            (.ifNz 52
                                              (.pair
                                                (.pair
                                                  (.store .ram .u64 31 4 9)
                                                  (.store .ram .u64 31 10 7))
                                                (.pair
                                                  (.callSW 53 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 5, 4])
                                                  (.pair
                                                    (.binOp .eq 54 53 4)
                                                    (.ifNz 54
                                                      (.pair
                                                        (.pair
                                                          (.pair
                                                            (.load .ram .u64 55 31 14)
                                                            (.load .ram .u64 56 31 15))
                                                          (.pair
                                                            (.store .ram .u64 35 17 55)
                                                            (.binOp .shl 57 55 14)))
                                                        (.pair
                                                          (.pair
                                                            (.binOp .bor 58 57 56)
                                                            (.store .ram .u64 1 23 58))
                                                          (.pair
                                                            (.store .ram .u64 35 4 5)
                                                            (.copy 42 4))))
                                                      (.copy 42 53)))))
                                              (.copy 42 51))))))
                                    (.copy 42 47)))))
                            (.copy 42 45))))
                      (.copy 42 27)))
                  (.pair
                    (.binOp .eq 59 2 5)
                    (.ifNz 59
                      (.ifNz 41
                        (.pair
                          (.pair
                            (.load .ram .u64 60 1 4)
                            (.pair
                              (.load .ram .u64 61 1 10)
                              (.load .ram .u64 62 1 11)))
                          (.pair
                            (.pair
                              (.load .ram .u64 63 1 14)
                              (.load .ram .u64 64 1 15))
                            (.pair
                              (.binOp .eq 65 40 5)
                              (.ifNz 65
                                (.pair
                                  (.pair
                                    (.store .ram .u64 31 4 63)
                                    (.store .ram .u64 31 10 64))
                                  (.pair
                                    (.callSW 66 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 5, 4])
                                    (.pair
                                      (.binOp .eq 67 66 4)
                                      (.ifNz 67
                                        (.pair
                                          (.pair
                                            (.pair
                                              (.load .ram .u64 68 31 14)
                                              (.load .ram .u64 69 31 15))
                                            (.pair
                                              (.store .ram .u64 1 21 68)
                                              (.store .ram .u64 1 22 69)))
                                          (.pair
                                            (.pair
                                              (.binOp .eq 70 63 5)
                                              (.binOp .ult 71 68 11))
                                            (.pair
                                              (.binOp .band 72 70 71)
                                              (.ifNz 72
                                                (.pair
                                                  (.pair
                                                    (.pair
                                                      (.copy 73 5)
                                                      (.ifNz 3
                                                        (.copy 73 3)
                                                        (.nop)))
                                                    (.pair
                                                      (.store .ram .u64 33 4 68)
                                                      (.store .ram .u64 33 10 5)))
                                                  (.pair
                                                    (.pair
                                                      (.store .ram .u64 33 11 73)
                                                      (.store .ram .u64 33 12 64))
                                                    (.pair
                                                      (.callSW 74 2 "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce" [37, 33, 4, 25])
                                                      (.copy 42 74))))
                                                (.copy 42 4)))))
                                        (.copy 42 66)))))
                                (.pair
                                  (.binOp .eq 75 40 6)
                                  (.ifNz 75
                                    (.pair
                                      (.pair
                                        (.store .ram .u64 31 4 60)
                                        (.pair
                                          (.store .ram .u64 31 10 61)
                                          (.store .ram .u64 31 11 63)))
                                      (.pair
                                        (.store .ram .u64 31 12 64)
                                        (.pair
                                          (.callSW 76 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 6, 4])
                                          (.copy 42 76))))
                                    (.pair
                                      (.binOp .eq 77 40 7)
                                      (.ifNz 77
                                        (.pair
                                          (.pair
                                            (.store .ram .u64 31 4 60)
                                            (.pair
                                              (.store .ram .u64 31 10 61)
                                              (.store .ram .u64 31 11 62)))
                                          (.pair
                                            (.pair
                                              (.callSW 78 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 7, 4])
                                              (.binOp .eq 79 78 4))
                                            (.pair
                                              (.ifNz 79
                                                (.pair
                                                  (.load .ram .u64 80 31 14)
                                                  (.store .ram .u64 1 21 80))
                                                (.nop))
                                              (.copy 42 78))))
                                        (.pair
                                          (.binOp .eq 81 40 8)
                                          (.ifNz 81
                                            (.pair
                                              (.pair
                                                (.store .ram .u64 31 4 60)
                                                (.pair
                                                  (.store .ram .u64 31 10 61)
                                                  (.callSW 82 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 8, 4])))
                                              (.pair
                                                (.pair
                                                  (.binOp .eq 83 82 4)
                                                  (.binOp .ult 84 60 11))
                                                (.pair
                                                  (.binOp .band 85 83 84)
                                                  (.ifNz 85
                                                    (.pair
                                                      (.pair
                                                        (.store .ram .u64 33 4 60)
                                                        (.pair
                                                          (.store .ram .u64 33 10 4)
                                                          (.store .ram .u64 33 11 4)))
                                                      (.pair
                                                        (.store .ram .u64 33 12 4)
                                                        (.pair
                                                          (.callSW 86 2 "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce" [37, 33, 4, 25])
                                                          (.copy 42 86))))
                                                    (.copy 42 82)))))
                                            (.copy 42 26)))))))))))
                        (.copy 42 27))
                      (.pair
                        (.binOp .eq 87 2 6)
                        (.ifNz 87
                          (.ifNz 41
                            (.pair
                              (.binOp .sub 88 40 5)
                              (.pair
                                (.binOp .ult 89 88 9)
                                (.ifNz 89
                                  (.pair
                                    (.pair
                                      (.pair
                                        (.load .ram .u64 90 1 4)
                                        (.load .ram .u64 91 1 10))
                                      (.pair
                                        (.binOp .shl 92 5 88)
                                        (.pair
                                          (.store .ram .u64 31 4 90)
                                          (.store .ram .u64 31 10 91))))
                                    (.pair
                                      (.pair
                                        (.store .ram .u64 31 11 5)
                                        (.store .ram .u64 31 12 92))
                                      (.pair
                                        (.callSW 93 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 31, 6, 4])
                                        (.pair
                                          (.binOp .eq 94 93 4)
                                          (.ifNz 94
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.pair
                                                    (.load .ram .u64 95 1 14)
                                                    (.load .ram .u64 96 1 15))
                                                  (.pair
                                                    (.load .ram .u64 97 1 16)
                                                    (.pair
                                                      (.load .ram .u64 98 1 17)
                                                      (.load .ram .u64 99 1 18))))
                                                (.pair
                                                  (.pair
                                                    (.load .ram .u64 100 1 19)
                                                    (.load .ram .u64 101 1 20))
                                                  (.pair
                                                    (.store .ram .u64 33 4 95)
                                                    (.pair
                                                      (.store .ram .u64 33 10 96)
                                                      (.store .ram .u64 33 11 97)))))
                                              (.pair
                                                (.pair
                                                  (.pair
                                                    (.store .ram .u64 33 12 98)
                                                    (.store .ram .u64 33 14 99))
                                                  (.pair
                                                    (.store .ram .u64 33 15 100)
                                                    (.pair
                                                      (.store .ram .u64 33 16 101)
                                                      (.callSW 102 2 "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce" [37, 33, 40, 90]))))
                                                (.pair
                                                  (.pair
                                                    (.store .ram .u64 1 21 102)
                                                    (.pair
                                                      (.binOp .eq 103 40 9)
                                                      (.binOp .sle 104 4 102)))
                                                  (.pair
                                                    (.binOp .band 105 103 104)
                                                    (.pair
                                                      (.ifNz 105
                                                        (.store .ram .u64 35 12 102)
                                                        (.nop))
                                                      (.copy 42 102))))))
                                            (.copy 42 27))))))
                                  (.copy 42 26))))
                            (.copy 42 27))
                          (.pair
                            (.binOp .eq 106 2 7)
                            (.ifNz 106
                              (.ifNz 41
                                (.pair
                                  (.pair
                                    (.binOp .eq 107 40 5)
                                    (.binOp .eq 108 40 6))
                                  (.pair
                                    (.binOp .bor 109 107 108)
                                    (.ifNz 109
                                      (.pair
                                        (.pair
                                          (.pair
                                            (.load .ram .u64 110 1 14)
                                            (.pair
                                              (.copy 111 5)
                                              (.binOp .eq 112 110 4)))
                                          (.pair
                                            (.binOp .eq 113 110 5)
                                            (.pair
                                              (.binOp .bor 114 112 113)
                                              (.binOp .band 115 107 114))))
                                        (.pair
                                          (.pair
                                            (.ifNz 115
                                              (.copy 111 6)
                                              (.nop))
                                            (.pair
                                              (.store .ram .u64 1 11 9)
                                              (.store .ram .u64 1 12 111)))
                                          (.pair
                                            (.callSW 116 1 "cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93" [29, 1, 6, 4])
                                            (.pair
                                              (.binOp .eq 117 116 4)
                                              (.ifNz 117
                                                (.pair
                                                  (.callSW 118 3 "9e58b74d8cf7f87a5086d048ad1252c5d7ab582bb74cbcffe60fd85705c334cb" [39, 1, 40, 116])
                                                  (.copy 42 118))
                                                (.copy 42 27))))))
                                      (.copy 42 26))))
                                (.copy 42 27))
                              (.copy 42 26))))))))
                (.load .ram .u64 119 35 10)))
            (.pair
              (.binOp .add 120 119 5)
              (.pair
                (.store .ram .u64 35 10 120)
                (.store .ram .u64 1 24 42))))))

def osStepRootNvmeAuthPlan : RALinkedPlan where
  numSlots := 121
  argCount := 4
  slotLocs := (([RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r12, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.const (0x0000000000000000#64), RALinkedSlotLoc.const (0x0000000000000001#64), RALinkedSlotLoc.const (0x0000000000000002#64), RALinkedSlotLoc.const (0x0000000000000003#64), RALinkedSlotLoc.const (0x0000000000000004#64), RALinkedSlotLoc.const (0x0000000000000005#64), RALinkedSlotLoc.const (0x0000000000000008#64), RALinkedSlotLoc.const (0x0000000000000010#64), RALinkedSlotLoc.const (0x0000000000000018#64), RALinkedSlotLoc.const (0x000000000000001f#64), RALinkedSlotLoc.const (0x0000000000000020#64), RALinkedSlotLoc.const (0x0000000000000028#64), RALinkedSlotLoc.const (0x0000000000000030#64), RALinkedSlotLoc.const (0x0000000000000038#64), RALinkedSlotLoc.const (0x0000000000000040#64), RALinkedSlotLoc.const (0x0000000000000048#64), RALinkedSlotLoc.const (0x0000000000000050#64), RALinkedSlotLoc.const (0x0000000000000060#64), RALinkedSlotLoc.const (0x0000000000000068#64), RALinkedSlotLoc.const (0x0000000000000070#64), RALinkedSlotLoc.const (0x0000000000000078#64), RALinkedSlotLoc.const (0x000000004b45524e#64), RALinkedSlotLoc.const (0xfffffffffffffffe#64), RALinkedSlotLoc.const (0xffffffffffffffe2#64), RALinkedSlotLoc.const (0x0000000000000000#64), RALinkedSlotLoc.reg .r15] ++ [RALinkedSlotLoc.const (0x0000000000000800#64), RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.const (0x0000000000000840#64), RALinkedSlotLoc.reg .r13, RALinkedSlotLoc.const (0x00000000000008c0#64), RALinkedSlotLoc.spill 8, RALinkedSlotLoc.const (0x0000000000001000#64), RALinkedSlotLoc.spill 24, RALinkedSlotLoc.const (0x0000000000002000#64), RALinkedSlotLoc.spill 64, RALinkedSlotLoc.reg .r14, RALinkedSlotLoc.reg .r9, RALinkedSlotLoc.reg .r8, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 72, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.reg .r10]) ++ ([RALinkedSlotLoc.spill 16, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 88, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 72, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 96, RALinkedSlotLoc.spill 104, RALinkedSlotLoc.spill 80, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.spill 16] ++ [RALinkedSlotLoc.spill 16, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.spill 32, RALinkedSlotLoc.spill 40, RALinkedSlotLoc.spill 48, RALinkedSlotLoc.spill 56, RALinkedSlotLoc.spill 72, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.reg .r13, RALinkedSlotLoc.spill 16, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r9, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r11, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.reg .r13, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .rbx, RALinkedSlotLoc.reg .r9, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r10, RALinkedSlotLoc.reg .r9, RALinkedSlotLoc.reg .r10]))
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 104

-- CALLEE 0: name=os_nvme_boot_init_exec hash=b5dfa1b9aec3695efa2fe4786dca79f7faa5b693584b175351a27d6b51cd8b0c off=2976 len=569 stack=136
def childBytesChunks_0 : List (List UInt8) := [
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x38, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]


-- CALLEE 1: name=os_cap_arena_exec hash=cccf176762bbf6bfdd41a313df7375b2d99a43c38aa4fb440b4de5455315ad93 off=3552 len=3088 stack=728
private def childBytesChunks_1_p0 : List (List UInt8) := [
  [0x53, 0x48, 0x81, 0xec, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x1f, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24],
  [0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xe6, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98],
  [0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x09, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xa5, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00],
  [0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xab],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x05, 0x00, 0x00],
  [0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0xff],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0xe9, 0x3c, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x7d, 0x01, 0x00]
]
private def childBytesChunks_1_p1 : List (List UInt8) := [
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68],
  [0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x02, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x65, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x6a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48],
  [0x85, 0xc0, 0x0f, 0x84, 0xe6, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x90, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x51, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x1e, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xd0, 0x02, 0x00, 0x00, 0x5b, 0xc3]
]
def childBytesChunks_1 : List (List UInt8) :=
  (childBytesChunks_1_p0 ++ childBytesChunks_1_p1)


-- CALLEE 2: name=os_gpu_compositor_auth_exec hash=33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce off=6640 len=4072 stack=952
private def childBytesChunks_2_p0 : List (List UInt8) := [
  [0x53, 0x48, 0x81, 0xec, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xe0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xfc, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x4e, 0x52, 0x45, 0x4b, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0xe0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa6, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x04],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84],
  [0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48],
  [0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xaa, 0x0a],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x47, 0x0a, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x90, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48],
  [0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84],
  [0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8],
  [0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x96, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4e, 0x08, 0x00, 0x00, 0x48],
  [0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00],
  [0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68]
]

private def childBytesChunks_2_p1 : List (List UInt8) := [
  [0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x02, 0x00, 0x00],
  [0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x22, 0x04, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9d, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x55, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f],
  [0x84, 0x25, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0xd2, 0x02, 0x00, 0x00, 0x48],
  [0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x4c, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x41, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x31],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0xdd, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02],
  [0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x83, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9f, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02],
  [0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0xe9, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84],
  [0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0xe9, 0xd7, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0xdb, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xba, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00]
]

private def childBytesChunks_2_p2 : List (List UInt8) := [
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x8f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38],
  [0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xac, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48],
  [0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0xe9, 0x0b, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xc8, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x43, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00],
  [0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04],
  [0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84],
  [0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01],
  [0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48],
  [0x81, 0xc4, 0xb0, 0x03, 0x00, 0x00, 0x5b, 0xc3]
]

def childBytesChunks_2 : List (List UInt8) :=
  (childBytesChunks_2_p0 ++ (childBytesChunks_2_p1 ++ childBytesChunks_2_p2))


-- CALLEE 3: name=os_nvme_queue_v2_exec hash=9e58b74d8cf7f87a5086d048ad1252c5d7ab582bb74cbcffe60fd85705c334cb off=10720 len=3523 stack=904
private def childBytesChunks_3_p0 : List (List UInt8) := [
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x03, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x0f, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0xfe, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc0, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0xf0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x9f, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x00, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0xb8],
  [0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x74, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48],
  [0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x01, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x4c, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x4e, 0x04, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f],
  [0x84, 0x4d, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf2, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84]
]

private def childBytesChunks_3_p1 : List (List UInt8) := [
  [0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x02, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x5e, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48],
  [0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xc3, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24],
  [0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x23, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xca, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24]
]

private def childBytesChunks_3_p2 : List (List UInt8) := [
  [0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x18, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x03, 0x00],
  [0x00, 0x5b, 0xc3]
]

def childBytesChunks_3 : List (List UInt8) :=
  (childBytesChunks_3_p0 ++ (childBytesChunks_3_p1 ++ childBytesChunks_3_p2))


private def osStepRootNvmeAuthImageChunks_p0 : List (List UInt8) := [
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x68, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf4, 0x49, 0x89, 0xd3, 0x48, 0x89, 0x4d, 0xc8, 0x4c, 0x89],
  [0xc0, 0x31, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xc0, 0xb9, 0x00, 0x08, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xc0, 0xb9, 0x40, 0x08, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xc0, 0xb9, 0xc0, 0x08, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf8, 0x4c, 0x89, 0xc0, 0xb9, 0x00, 0x10, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48],
  [0x89, 0x45, 0xe8, 0x4c, 0x89, 0xc0, 0xb9, 0x00, 0x20, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xc0, 0x4c, 0x89, 0xe0, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89],
  [0xc6, 0x48, 0x8b, 0x45, 0xf8, 0x31, 0xc9, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x49, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xd8, 0x31, 0xc9, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x6f, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xc8, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
  [0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x46, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x7d, 0xc0, 0x4c, 0x89, 0xe6, 0xba, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xc8, 0xe8, 0xbf, 0x0a, 0x00],
  [0x00, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x09, 0x02, 0x00, 0x00],
  [0x48, 0x89, 0xd8, 0x31, 0xc9, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0xba, 0x1f, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x4c],
  [0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0xaf, 0x0c, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xe0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x48],
  [0x89, 0xd8, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x48],
  [0x8b, 0x45, 0xf8, 0xb9, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe0, 0xb9, 0x60, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c],
  [0x89, 0xe0, 0xb9, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0x31, 0xc9, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x08],
  [0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8],
  [0xb9, 0x18, 0x00, 0x00, 0x00, 0xba, 0x1f, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x7d, 0xe8, 0x4c, 0x89, 0xee, 0x31, 0xd2, 0xb9, 0x4e, 0x52, 0x45, 0x4b, 0xe8, 0xef, 0x17, 0x00],
  [0x00, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd5],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0xba, 0x05, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0xba, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x14, 0x08, 0x4c, 0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0x8c, 0x0b, 0x00, 0x00, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xd8, 0x31, 0xc9, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x77, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x89, 0xd8, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x38, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x55, 0xd0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xd0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0x8b, 0x4d],
  [0xb8, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xd0, 0x4c, 0x89, 0xe0, 0xb9, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xf8, 0x31, 0xc9, 0xba, 0x01],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x45, 0x31, 0xc0, 0xe9, 0x04, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x45, 0xd8, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x04, 0x00, 0x00, 0x00],
  [0x4c, 0x8b, 0x45, 0xe0, 0xe9, 0x04, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x45, 0xf0, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x26, 0x08, 0x00],
  [0x00, 0x4c, 0x89, 0xd8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x27, 0x04, 0x00, 0x00, 0x4d, 0x85],
  [0xc9, 0x0f, 0x84, 0x0f, 0x04, 0x00, 0x00, 0x4c, 0x89, 0xe0, 0x31, 0xc9, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xe0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08],
  [0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xa8, 0x4c, 0x89, 0xe0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48],
  [0x89, 0x45, 0xe0, 0x4c, 0x89, 0xe0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x4c, 0x89, 0xf0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x6d, 0x01, 0x00, 0x00, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xe0, 0x48, 0x89],
  [0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8],
  [0xfc, 0x09, 0x00, 0x00, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48],
  [0x85, 0xc0, 0x0f, 0x84, 0x11, 0x01, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x89, 0xd8, 0xb9, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xb0, 0x4c, 0x89, 0xe0, 0xb9, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd0, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe0, 0xb9, 0x68, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x55, 0xb0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x45, 0xe0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b],
  [0x45, 0xd0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xa0, 0x48, 0x8b, 0x45, 0xb0, 0x48, 0x8b, 0x4d, 0xa0, 0x48, 0x21, 0xc8, 0x48],
  [0x89, 0x45, 0x98, 0x48, 0x8b, 0x45, 0x98, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x81, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xb0, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x85, 0xc0],
  [0x0f, 0x84, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x89, 0x45, 0xb0, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xd0, 0x48, 0x89, 0x14, 0x08],
  [0x4c, 0x89, 0xe8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xb0, 0x48, 0x89, 0x14],
  [0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x7d, 0xe8, 0x4c, 0x89, 0xee, 0x31, 0xd2, 0xb9, 0x4e, 0x52, 0x45, 0x4b, 0xe8],
  [0xec, 0x14, 0x00, 0x00, 0x48, 0x89, 0x45, 0xd0, 0x4c, 0x8b, 0x45, 0xd0, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0xe9, 0x04, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x45, 0xb8, 0xe9, 0x2f, 0x02],
  [0x00, 0x00, 0x4c, 0x89, 0xf0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x5b, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xf0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08],
  [0x48, 0x89, 0xd8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xe0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48, 0x89, 0x14, 0x08],
  [0x4c, 0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x02, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0x4e, 0x08, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe0, 0x4c, 0x8b, 0x45, 0xe0, 0xe9, 0xb2, 0x01, 0x00, 0x00, 0x4c],
  [0x89, 0xf0, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x90, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xf0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8],
  [0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xa8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x03, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0xe1, 0x07, 0x00, 0x00, 0x48],
  [0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xe0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x25],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x4c, 0x89, 0xe0, 0xb9, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48]
]
private def osStepRootNvmeAuthImageChunks_p1 : List (List UInt8) := [
  [0x89, 0x14, 0x08, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x45, 0xe0, 0xe9, 0x00, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xf0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xd4, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xf0, 0x48, 0x89, 0x14, 0x08],
  [0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x04, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0x3f, 0x07, 0x00],
  [0x00, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xd0, 0x48],
  [0x85, 0xc0, 0x0f, 0x84, 0x57, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xf0, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x48],
  [0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x48],
  [0x8b, 0x7d, 0xe8, 0x4c, 0x89, 0xee, 0x31, 0xd2, 0xb9, 0x4e, 0x52, 0x45, 0x4b, 0xe8, 0xbe, 0x12, 0x00, 0x00, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x8b, 0x45, 0xf0, 0xe9, 0x03, 0x00, 0x00, 0x00, 0x4d],
  [0x89, 0xd0, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0xe9, 0xe2, 0x03, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x59, 0x02],
  [0x00, 0x00, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x41, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xf0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0xb9, 0x05, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x02, 0x02, 0x00, 0x00, 0x4c, 0x89, 0xe0, 0x31, 0xc9],
  [0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xe0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xe0, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd1],
  [0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x89, 0xd8, 0x31, 0xc9, 0x48, 0x8b, 0x55, 0xf0, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xe0],
  [0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x48, 0x89, 0xd8, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55],
  [0xd8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xff, 0x48, 0x89, 0xde, 0xba, 0x02, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0xa9, 0x05, 0x00, 0x00, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x48],
  [0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0x5a, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08],
  [0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0xb9, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89],
  [0x45, 0xe0, 0x4c, 0x89, 0xe0, 0xb9, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x4c, 0x89, 0xe0, 0xb9, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89],
  [0x45, 0xd0, 0x4c, 0x89, 0xe0, 0xb9, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xc8, 0x4c, 0x89, 0xe0, 0xb9, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x48, 0x89],
  [0x45, 0xb8, 0x4c, 0x89, 0xe8, 0x31, 0xc9, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0xda, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8],
  [0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xe0, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8],
  [0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xd0, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xc8, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe8],
  [0xb9, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0xb8, 0x48, 0x89, 0x14, 0x08, 0x48, 0x8b, 0x7d, 0xe8, 0x4c, 0x89, 0xee, 0x4c, 0x89, 0xf2, 0x48, 0x8b, 0x4d, 0xf0, 0xe8, 0xb0, 0x10, 0x00, 0x00],
  [0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe0, 0xb9, 0x60, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xf0, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xc3, 0x31, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x9e, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc5, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xe9, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14],
  [0x08, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd0, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xfe],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x6c, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xd8, 0xb9, 0x03],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x45, 0x01, 0x00, 0x00, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x2d, 0x01, 0x00],
  [0x00, 0x4c, 0x89, 0xf0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xf0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc3, 0x4d, 0x85, 0xdb, 0x0f, 0x84, 0xe1, 0x00, 0x00, 0x00, 0x4c, 0x89],
  [0xe0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x41, 0xbb, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xd0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc5, 0x48, 0x89, 0xd8, 0x4c, 0x89, 0xe9, 0x48, 0x09],
  [0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xd1, 0x48, 0x21, 0xc8, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0x0b, 0x00, 0x00, 0x00, 0x41, 0xbb, 0x02, 0x00, 0x00, 0x00, 0xe9],
  [0x00, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0xba, 0x05, 0x00, 0x00, 0x00, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe0, 0xb9, 0x18, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xda],
  [0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xff, 0x4c, 0x89, 0xe6, 0xba, 0x02, 0x00, 0x00, 0x00, 0x31, 0xc9, 0xe8, 0x0a, 0x03, 0x00, 0x00, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x31, 0xc9, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x84, 0x1d, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x7d, 0xc0, 0x4c, 0x89, 0xe6, 0x4c, 0x89, 0xf2, 0x4c, 0x89, 0xc9],
  [0xe8, 0xdb, 0x1e, 0x00, 0x00, 0x49, 0x89, 0xc2, 0x4d, 0x89, 0xd0, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49],
  [0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb8, 0xfe],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xd2, 0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xe0, 0xb9, 0x78, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc2],
  [0x48, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xc0, 0x48, 0x83, 0xc4, 0x68, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc],
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24]
]
private def osStepRootNvmeAuthImageChunks_p2 : List (List UInt8) := [
  [0x38, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0x5b, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc],
  [0x53, 0x48, 0x81, 0xec, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x1f, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24],
  [0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xe6, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98],
  [0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x09, 0x03, 0x00, 0x00, 0x48]
]
private def osStepRootNvmeAuthImageChunks_p3 : List (List UInt8) := [
  [0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xa5, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00],
  [0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xab],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x05, 0x00, 0x00],
  [0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0xff],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0xe9, 0x3c, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x7d, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68],
  [0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x02, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x65, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x21],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x6a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48],
  [0x85, 0xc0, 0x0f, 0x84, 0xe6, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00],
  [0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x90, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x51, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x1e, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48]
]
private def osStepRootNvmeAuthImageChunks_p4 : List (List UInt8) := [
  [0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02],
  [0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xd0, 0x02, 0x00, 0x00, 0x5b, 0xc3, 0x53, 0x48, 0x81, 0xec, 0xb0, 0x03, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0xc0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xfc, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x4e, 0x52, 0x45, 0x4b, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe1, 0xff],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0xa6, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48],
  [0xb8, 0x40, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x00, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84],
  [0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xfe],
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xaa, 0x0a, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x47, 0x0a, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50],
  [0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x01, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x96, 0x08, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4e, 0x08, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00]
]
private def osStepRootNvmeAuthImageChunks_p5 : List (List UInt8) := [
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00],
  [0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x10, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48],
  [0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x22, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x02],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x9d, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x55, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x4b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x25, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0xd2, 0x02, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4c, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x41, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x31, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9],
  [0xdd, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x9f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0xff, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0xe9, 0x48, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00]
]
private def osStepRootNvmeAuthImageChunks_p6 : List (List UInt8) := [
  [0xe9, 0xd7, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00],
  [0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0xdb, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xba, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01],
  [0x00, 0x00, 0xe9, 0x8f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b],
  [0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xac, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20],
  [0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48],
  [0x89, 0x04, 0x0f, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01],
  [0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0xe9, 0x0b, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60],
  [0x03, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x43, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x03],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x88, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48],
  [0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xb0, 0x03, 0x00, 0x00, 0x5b, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc],
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x03, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89],
  [0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0x0f, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0xfe, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xc0, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0xf0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89],
  [0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xa0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x9f, 0xff, 0xff, 0xff, 0xff, 0xff]
]
private def osStepRootNvmeAuthImageChunks_p7 : List (List UInt8) := [
  [0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x00, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0xb8],
  [0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00],
  [0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x74, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24],
  [0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48],
  [0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x01, 0x00],
  [0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x4c, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x4e, 0x04, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f],
  [0x84, 0x4d, 0x09, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf2, 0x05, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f],
  [0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84],
  [0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24],
  [0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x02, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x5e, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x02, 0x00, 0x00, 0x48],
  [0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xc3, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x40, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84]
]
private def osStepRootNvmeAuthImageChunks_p8 : List (List UInt8) := [
  [0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xb8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00],
  [0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0xbc, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24],
  [0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x60, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x02, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8],
  [0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x02, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84],
  [0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24],
  [0x70, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0xd8, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84],
  [0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x23, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x18],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xb7, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x30, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xca, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01],
  [0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0x84, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x03, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x03, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x60, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x18, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x03, 0x00, 0x00],
  [0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x03, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68],
  [0x03, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x70, 0x03, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x03, 0x00],
  [0x00, 0x5b, 0xc3]
]
def osStepRootNvmeAuthImageChunks : List (List UInt8) :=
  (((osStepRootNvmeAuthImageChunks_p0 ++ osStepRootNvmeAuthImageChunks_p1) ++ (osStepRootNvmeAuthImageChunks_p2 ++ osStepRootNvmeAuthImageChunks_p3)) ++ ((osStepRootNvmeAuthImageChunks_p4 ++ osStepRootNvmeAuthImageChunks_p5) ++ (osStepRootNvmeAuthImageChunks_p6 ++ (osStepRootNvmeAuthImageChunks_p7 ++ osStepRootNvmeAuthImageChunks_p8))))



def childProg_0 : StoreWorldProg where
  numSlots := 16
  frameBytes := 128
  retSlot := 4
  body :=
    .pair
      (.pair
        (.pair
          (.pair
            (.setConst 4 (0x0000000000000000#64))
            (.setConst 5 (0x0000000000000001#64)))
          (.pair
            (.setConst 6 (0x0000000000000008#64))
            (.pair
              (.setConst 7 (0x0000000000000010#64))
              (.setConst 8 (0x0000000000000018#64)))))
        (.pair
          (.pair
            (.setConst 9 (0x0000000000000020#64))
            (.pair
              (.setConst 10 (0x0000000000000028#64))
              (.setConst 11 (0x0000000000000030#64))))
          (.pair
            (.setConst 12 (0x0000000000000038#64))
            (.pair
              (.setConst 13 (0x0000000000000800#64))
              (.copy 14 7)))))
      (.pair
        (.pair
          (.pair
            (.ifNz 2
              (.copy 14 2)
              (.nop))
            (.copy 15 13))
          (.pair
            (.ifNz 3
              (.copy 15 3)
              (.nop))
            (.pair
              (.store .ram .u64 0 4 14)
              (.store .ram .u64 0 6 4))))
        (.pair
          (.pair
            (.store .ram .u64 0 7 4)
            (.pair
              (.store .ram .u64 0 8 5)
              (.store .ram .u64 0 9 15)))
          (.pair
            (.store .ram .u64 0 10 4)
            (.pair
              (.store .ram .u64 0 11 4)
              (.store .ram .u64 0 12 4)))))

def childProg_1 : StoreWorldProg where
  numSlots := 89
  frameBytes := 720
  retSlot := 45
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
              (.pair
                (.setConst 7 (0x0000000000000003#64))
                (.setConst 8 (0x0000000000000004#64)))))
          (.pair
            (.pair
              (.setConst 9 (0x0000000000000005#64))
              (.pair
                (.setConst 10 (0x0000000000000008#64))
                (.setConst 11 (0x0000000000000009#64))))
            (.pair
              (.setConst 12 (0x0000000000000010#64))
              (.pair
                (.setConst 13 (0x0000000000000018#64))
                (.setConst 14 (0x000000000000001f#64))))))
        (.pair
          (.pair
            (.pair
              (.setConst 15 (0x0000000000000020#64))
              (.setConst 16 (0x0000000000000028#64)))
            (.pair
              (.setConst 17 (0x00000000000003e0#64))
              (.pair
                (.setConst 18 (0xffffffffffffffe0#64))
                (.setConst 19 (0xffffffffffffffff#64)))))
          (.pair
            (.pair
              (.setConst 20 (0xffffffffffffffff#64))
              (.pair
                (.setConst 21 (0xffffffffffffffe2#64))
                (.setConst 22 (0x0000000000000040#64))))
            (.pair
              (.binOp .add 23 0 22)
              (.pair
                (.setConst 24 (0x0000000000000048#64))
                (.binOp .add 25 0 24))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 26 (0x0000000000000050#64))
              (.binOp .add 27 0 26))
            (.pair
              (.setConst 28 (0x0000000000000058#64))
              (.pair
                (.binOp .add 29 0 28)
                (.load .ram .u64 30 1 4))))
          (.pair
            (.pair
              (.load .ram .u64 31 1 10)
              (.pair
                (.load .ram .u64 32 1 12)
                (.load .ram .u64 33 1 13)))
            (.pair
              (.binOp .ult 34 30 15)
              (.pair
                (.binOp .shl 35 30 9)
                (.binOp .band 36 35 17)))))
        (.pair
          (.pair
            (.pair
              (.load .ram .u64 37 23 36)
              (.load .ram .u64 38 25 36))
            (.pair
              (.load .ram .u64 39 27 36)
              (.pair
                (.load .ram .u64 40 29 36)
                (.binOp .eq 41 37 5))))
          (.pair
            (.pair
              (.binOp .eq 42 40 31)
              (.pair
                (.binOp .band 43 34 41)
                (.binOp .band 44 43 42)))
            (.pair
              (.setConst 45 (0xfffffffffffffffe#64))
              (.pair
                (.binOp .eq 46 2 5)
                (.ifNz 46
                  (.pair
                    (.pair
                      (.binOp .ult 47 30 11)
                      (.pair
                        (.binOp .band 48 31 18)
                        (.binOp .eq 49 48 4)))
                    (.pair
                      (.pair
                        (.binOp .ne 50 31 4)
                        (.binOp .band 51 49 50))
                      (.pair
                        (.binOp .band 52 47 51)
                        (.ifNz 52
                          (.pair
                            (.load .ram .u64 53 0 4)
                            (.pair
                              (.binOp .ult 54 53 19)
                              (.ifNz 54
                                (.pair
                                  (.pair
                                    (.setConst 55 (0x0000000000000020#64))
                                    (.forLoop 15 56
                                      (.pair
                                        (.pair
                                          (.binOp .sub 57 14 56)
                                          (.binOp .shl 58 57 9))
                                        (.pair
                                          (.binOp .band 59 58 17)
                                          (.pair
                                            (.load .ram .u64 60 23 59)
                                            (.ifNz 60
                                              (.nop)
                                              (.copy 55 57)))))))
                                  (.pair
                                    (.binOp .ult 61 55 15)
                                    (.ifNz 61
                                      (.pair
                                        (.pair
                                          (.pair
                                            (.binOp .shl 62 55 9)
                                            (.pair
                                              (.binOp .band 63 62 17)
                                              (.binOp .add 64 53 5)))
                                          (.pair
                                            (.pair
                                              (.store .ram .u64 0 4 64)
                                              (.store .ram .u64 23 63 5))
                                            (.pair
                                              (.store .ram .u64 25 63 30)
                                              (.store .ram .u64 27 63 31))))
                                        (.pair
                                          (.pair
                                            (.store .ram .u64 29 63 64)
                                            (.pair
                                              (.load .ram .u64 65 0 10)
                                              (.binOp .add 66 65 5)))
                                          (.pair
                                            (.pair
                                              (.store .ram .u64 0 10 66)
                                              (.store .ram .u64 1 15 55))
                                            (.pair
                                              (.store .ram .u64 1 16 64)
                                              (.copy 45 4)))))
                                      (.copy 45 20))))
                                (.copy 45 20))))
                          (.copy 45 21)))))
                  (.pair
                    (.binOp .eq 67 2 6)
                    (.ifNz 67
                      (.pair
                        (.pair
                          (.pair
                            (.binOp .eq 68 38 32)
                            (.binOp .band 69 33 18))
                          (.pair
                            (.binOp .eq 70 69 4)
                            (.pair
                              (.binOp .ne 71 33 4)
                              (.binOp .band 72 39 33))))
                        (.pair
                          (.pair
                            (.binOp .eq 73 72 33)
                            (.pair
                              (.binOp .band 74 44 68)
                              (.binOp .band 75 74 73)))
                          (.pair
                            (.binOp .band 76 75 71)
                            (.pair
                              (.binOp .band 77 76 70)
                              (.ifNz 77
                                (.copy 45 4)
                                (.copy 45 21))))))
                      (.pair
                        (.binOp .eq 78 2 7)
                        (.ifNz 78
                          (.pair
                            (.pair
                              (.binOp .band 79 32 18)
                              (.binOp .eq 80 79 4))
                            (.pair
                              (.binOp .band 81 44 80)
                              (.ifNz 81
                                (.pair
                                  (.pair
                                    (.binOp .band 82 39 32)
                                    (.store .ram .u64 27 36 82))
                                  (.pair
                                    (.store .ram .u64 1 15 82)
                                    (.copy 45 4)))
                                (.copy 45 21))))
                          (.pair
                            (.binOp .eq 83 2 8)
                            (.ifNz 83
                              (.pair
                                (.pair
                                  (.load .ram .u64 84 0 10)
                                  (.binOp .ult 85 4 84))
                                (.pair
                                  (.binOp .band 86 44 85)
                                  (.ifNz 86
                                    (.pair
                                      (.pair
                                        (.store .ram .u64 23 36 4)
                                        (.pair
                                          (.binOp .add 87 40 5)
                                          (.store .ram .u64 29 36 87)))
                                      (.pair
                                        (.binOp .sub 88 84 5)
                                        (.pair
                                          (.store .ram .u64 0 10 88)
                                          (.copy 45 4))))
                                    (.copy 45 21))))
                              (.nop)))))))))))))

def childProg_2 : StoreWorldProg where
  numSlots := 117
  frameBytes := 944
  retSlot := 38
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
              (.setConst 7 (0x0000000000000004#64))))
          (.pair
            (.pair
              (.setConst 8 (0x0000000000000005#64))
              (.setConst 9 (0x0000000000000008#64)))
            (.pair
              (.setConst 10 (0x0000000000000010#64))
              (.pair
                (.setConst 11 (0x0000000000000018#64))
                (.setConst 12 (0x0000000000000020#64))))))
        (.pair
          (.pair
            (.pair
              (.setConst 13 (0x0000000000000028#64))
              (.setConst 14 (0x0000000000000030#64)))
            (.pair
              (.setConst 15 (0x0000000000000038#64))
              (.setConst 16 (0x00000000000001e0#64))))
          (.pair
            (.pair
              (.setConst 17 (0x00000000000001c0#64))
              (.setConst 18 (0x00000000000003fc#64)))
            (.pair
              (.setConst 19 (0x00000000ffffffff#64))
              (.pair
                (.setConst 20 (0x000000004b45524e#64))
                (.setConst 21 (0xffffffffffffffe2#64)))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 22 (0xffffffffffffffe1#64))
              (.setConst 23 (0xffffffffffffffe0#64)))
            (.pair
              (.setConst 24 (0xffffffffffffffa6#64))
              (.setConst 25 (0x0000000000000040#64))))
          (.pair
            (.pair
              (.binOp .add 26 0 25)
              (.setConst 27 (0x0000000000000240#64)))
            (.pair
              (.binOp .add 28 0 27)
              (.pair
                (.setConst 29 (0x0000000000000440#64))
                (.binOp .add 30 0 29)))))
        (.pair
          (.pair
            (.pair
              (.load .ram .u64 31 1 4)
              (.load .ram .u64 32 1 9))
            (.pair
              (.load .ram .u64 33 1 10)
              (.pair
                (.load .ram .u64 34 1 11)
                (.load .ram .u64 35 1 12))))
          (.pair
            (.pair
              (.load .ram .u64 36 1 13)
              (.load .ram .u64 37 1 14))
            (.pair
              (.setConst 38 (0xfffffffffffffffe#64))
              (.pair
                (.setConst 39 (0x0000000000000000#64))
                (.ifNz 2
                  (.pair
                    (.binOp .sub 40 2 5)
                    (.pair
                      (.binOp .ult 41 40 8)
                      (.ifNz 41
                        (.pair
                          (.pair
                            (.pair
                              (.binOp .ult 42 3 10)
                              (.pair
                                (.binOp .shl 43 3 8)
                                (.binOp .band 44 43 16)))
                            (.pair
                              (.pair
                                (.binOp .add 45 44 9)
                                (.binOp .add 46 44 10))
                              (.pair
                                (.load .ram .u64 47 26 44)
                                (.load .ram .u64 48 26 45))))
                          (.pair
                            (.pair
                              (.pair
                                (.load .ram .u64 49 26 46)
                                (.binOp .eq 50 47 5))
                              (.pair
                                (.binOp .band 51 42 50)
                                (.binOp .sub 52 4 51)))
                            (.pair
                              (.pair
                                (.binOp .shl 53 5 40)
                                (.binOp .band 54 49 53))
                              (.pair
                                (.binOp .band 55 54 52)
                                (.ifNz 55
                                  (.pair
                                    (.binOp .ult 56 31 9)
                                    (.ifNz 56
                                      (.pair
                                        (.pair
                                          (.pair
                                            (.pair
                                              (.setConst 57 (0x0000000000000006#64))
                                              (.pair
                                                (.binOp .shl 58 31 57)
                                                (.binOp .band 59 58 17)))
                                            (.pair
                                              (.binOp .add 60 59 9)
                                              (.pair
                                                (.binOp .add 61 59 10)
                                                (.binOp .add 62 59 11))))
                                          (.pair
                                            (.pair
                                              (.binOp .add 63 59 12)
                                              (.pair
                                                (.binOp .add 64 59 13)
                                                (.binOp .add 65 59 14)))
                                            (.pair
                                              (.binOp .add 66 59 15)
                                              (.pair
                                                (.load .ram .u64 67 28 59)
                                                (.load .ram .u64 68 28 60)))))
                                        (.pair
                                          (.pair
                                            (.pair
                                              (.load .ram .u64 69 28 61)
                                              (.pair
                                                (.binOp .sub 70 35 5)
                                                (.binOp .sub 71 36 5)))
                                            (.pair
                                              (.binOp .add 72 33 70)
                                              (.pair
                                                (.binOp .add 73 34 71)
                                                (.binOp .bor 74 33 34))))
                                          (.pair
                                            (.pair
                                              (.binOp .bor 75 74 70)
                                              (.pair
                                                (.binOp .bor 76 75 71)
                                                (.binOp .bor 77 76 72)))
                                            (.pair
                                              (.pair
                                                (.binOp .bor 78 77 73)
                                                (.binOp .ult 79 78 10))
                                              (.pair
                                                (.ifNz 40
                                                  (.pair
                                                    (.pair
                                                      (.binOp .eq 80 67 5)
                                                      (.binOp .eq 81 69 32))
                                                    (.pair
                                                      (.binOp .band 82 80 81)
                                                      (.ifNz 82
                                                        (.pair
                                                          (.binOp .eq 83 68 48)
                                                          (.ifNz 83
                                                            (.pair
                                                              (.binOp .eq 84 2 6)
                                                              (.ifNz 84
                                                                (.ifNz 79
                                                                  (.pair
                                                                    (.copy 39 5)
                                                                    (.copy 38 4))
                                                                  (.copy 38 24))
                                                                (.pair
                                                                  (.setConst 85 (0x0000000000000003#64))
                                                                  (.pair
                                                                    (.binOp .eq 86 2 85)
                                                                    (.ifNz 86
                                                                      (.pair
                                                                        (.binOp .band 87 33 19)
                                                                        (.pair
                                                                          (.store .ram .u64 28 66 87)
                                                                          (.copy 38 4)))
                                                                      (.pair
                                                                        (.binOp .eq 88 2 7)
                                                                        (.ifNz 88
                                                                          (.pair
                                                                            (.store .ram .u64 28 59 4)
                                                                            (.copy 38 4))
                                                                          (.pair
                                                                            (.pair
                                                                              (.load .ram .u64 89 28 62)
                                                                              (.pair
                                                                                (.load .ram .u64 90 28 63)
                                                                                (.load .ram .u8 91 28 64)))
                                                                            (.pair
                                                                              (.pair
                                                                                (.load .ram .u8 92 28 65)
                                                                                (.load .ram .u64 93 28 66))
                                                                              (.pair
                                                                                (.forLoop 92 94
                                                                                  (.pair
                                                                                    (.binOp .add 95 90 94)
                                                                                    (.pair
                                                                                      (.binOp .shl 96 95 7)
                                                                                      (.forLoop 91 97
                                                                                        (.pair
                                                                                          (.pair
                                                                                            (.binOp .add 98 89 97)
                                                                                            (.binOp .add 99 96 98))
                                                                                          (.pair
                                                                                            (.binOp .shl 100 99 6)
                                                                                            (.pair
                                                                                              (.binOp .band 101 100 18)
                                                                                              (.store .ram .u32 30 101 93))))))))
                                                                                (.binOp .mul 38 91 92)))))))))))
                                                            (.copy 38 21)))
                                                        (.copy 38 23))))
                                                  (.ifNz 79
                                                    (.ifNz 67
                                                      (.copy 38 22)
                                                      (.pair
                                                        (.pair
                                                          (.binOp .add 102 69 5)
                                                          (.pair
                                                            (.store .ram .u64 28 59 5)
                                                            (.store .ram .u64 28 60 48)))
                                                        (.pair
                                                          (.store .ram .u64 28 61 102)
                                                          (.pair
                                                            (.copy 39 5)
                                                            (.copy 38 102)))))
                                                    (.copy 38 24)))
                                                (.ifNz 39
                                                  (.pair
                                                    (.pair
                                                      (.binOp .band 103 37 19)
                                                      (.pair
                                                        (.store .ram .u64 28 62 33)
                                                        (.store .ram .u64 28 63 34)))
                                                    (.pair
                                                      (.store .ram .u64 28 64 35)
                                                      (.pair
                                                        (.store .ram .u64 28 65 36)
                                                        (.store .ram .u64 28 66 103))))
                                                  (.copy 104 4)))))))
                                      (.copy 38 24)))
                                  (.copy 38 21))))))
                        (.copy 105 4))))
                  (.pair
                    (.binOp .eq 106 3 20)
                    (.ifNz 106
                      (.pair
                        (.pair
                          (.binOp .ult 107 31 10)
                          (.binOp .ult 108 32 6))
                        (.pair
                          (.binOp .band 109 107 108)
                          (.ifNz 109
                            (.pair
                              (.pair
                                (.pair
                                  (.binOp .shl 110 31 8)
                                  (.pair
                                    (.binOp .band 111 110 16)
                                    (.binOp .add 112 111 9)))
                                (.pair
                                  (.binOp .add 113 111 10)
                                  (.pair
                                    (.binOp .add 114 111 11)
                                    (.load .ram .u64 115 26 114))))
                              (.pair
                                (.pair
                                  (.binOp .add 116 115 5)
                                  (.pair
                                    (.store .ram .u64 26 111 32)
                                    (.store .ram .u64 26 112 33)))
                                (.pair
                                  (.store .ram .u64 26 113 34)
                                  (.pair
                                    (.store .ram .u64 26 114 116)
                                    (.copy 38 4)))))
                            (.copy 38 24))))
                      (.copy 38 21)))))))))

def childProg_3 : StoreWorldProg where
  numSlots := 111
  frameBytes := 896
  retSlot := 55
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
              (.pair
                (.setConst 13 (0x0000000000000020#64))
                (.setConst 14 (0x0000000000000028#64)))
              (.pair
                (.setConst 15 (0x0000000000000030#64))
                (.setConst 16 (0x0000000000000038#64))))))
        (.pair
          (.pair
            (.pair
              (.setConst 17 (0x0000000000000040#64))
              (.pair
                (.setConst 18 (0x0000000000000060#64))
                (.setConst 19 (0x0000000000000068#64))))
            (.pair
              (.setConst 20 (0x0000000000000070#64))
              (.pair
                (.setConst 21 (0x0000000000000fff#64))
                (.setConst 22 (0x000000000000ffff#64)))))
          (.pair
            (.pair
              (.setConst 23 (0x000000000000fffe#64))
              (.pair
                (.setConst 24 (0x00000000000003c0#64))
                (.setConst 25 (0x00000000000000f0#64))))
            (.pair
              (.pair
                (.setConst 26 (0xffffffffffffffa1#64))
                (.setConst 27 (0xffffffffffffffa0#64)))
              (.pair
                (.setConst 28 (0xffffffffffffff9f#64))
                (.setConst 29 (0x0000000000000040#64)))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.binOp .add 30 0 29)
              (.pair
                (.setConst 31 (0x0000000000000044#64))
                (.binOp .add 32 0 31)))
            (.pair
              (.setConst 33 (0x0000000000000048#64))
              (.pair
                (.binOp .add 34 0 33)
                (.setConst 35 (0x0000000000000050#64)))))
          (.pair
            (.pair
              (.binOp .add 36 0 35)
              (.pair
                (.setConst 37 (0x0000000000000058#64))
                (.binOp .add 38 0 37)))
            (.pair
              (.pair
                (.setConst 39 (0x0000000000000060#64))
                (.binOp .add 40 0 39))
              (.pair
                (.setConst 41 (0x0000000000000068#64))
                (.binOp .add 42 0 41)))))
        (.pair
          (.pair
            (.pair
              (.setConst 43 (0x0000000000000070#64))
              (.pair
                (.binOp .add 44 0 43)
                (.setConst 45 (0x0000000000000074#64))))
            (.pair
              (.pair
                (.binOp .add 46 0 45)
                (.setConst 47 (0x0000000000000078#64)))
              (.pair
                (.binOp .add 48 0 47)
                (.setConst 49 (0x000000000000044c#64)))))
          (.pair
            (.pair
              (.binOp .add 50 0 49)
              (.pair
                (.setConst 51 (0x000000000000044e#64))
                (.binOp .add 52 0 51)))
            (.pair
              (.pair
                (.load .ram .u64 53 0 4)
                (.binOp .eq 54 53 11))
              (.pair
                (.copy 55 26)
                (.ifNz 54
                  (.pair
                    (.binOp .eq 56 2 5)
                    (.ifNz 56
                      (.pair
                        (.pair
                          (.pair
                            (.pair
                              (.load .ram .u64 57 1 13)
                              (.load .ram .u64 58 1 14))
                            (.pair
                              (.load .ram .u64 59 1 15)
                              (.pair
                                (.load .ram .u64 60 1 16)
                                (.load .ram .u64 61 1 17))))
                          (.pair
                            (.pair
                              (.load .ram .u64 62 0 13)
                              (.pair
                                (.binOp .ule 63 57 6)
                                (.binOp .eq 64 58 5)))
                            (.pair
                              (.binOp .band 65 61 21)
                              (.pair
                                (.binOp .eq 66 65 4)
                                (.binOp .ule 67 5 60)))))
                        (.pair
                          (.pair
                            (.pair
                              (.binOp .ule 68 60 9)
                              (.binOp .ule 69 59 62))
                            (.pair
                              (.binOp .sub 70 62 59)
                              (.pair
                                (.binOp .ule 71 60 70)
                                (.binOp .band 72 63 64))))
                          (.pair
                            (.pair
                              (.binOp .band 73 72 66)
                              (.pair
                                (.binOp .band 74 73 67)
                                (.binOp .band 75 74 68)))
                            (.pair
                              (.binOp .band 76 75 69)
                              (.pair
                                (.binOp .band 77 76 71)
                                (.ifNz 77
                                  (.pair
                                    (.pair
                                      (.load .ram .u64 78 0 14)
                                      (.load .ram .u64 79 0 15))
                                    (.pair
                                      (.binOp .sub 80 78 79)
                                      (.pair
                                        (.binOp .ult 81 80 11)
                                        (.ifNz 81
                                          (.pair
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.load .ram .u64 82 0 9)
                                                  (.pair
                                                    (.binOp .band 83 82 10)
                                                    (.binOp .shl 84 83 8)))
                                                (.pair
                                                  (.binOp .band 85 84 24)
                                                  (.pair
                                                    (.binOp .band 86 78 22)
                                                    (.binOp .shl 87 86 11))))
                                              (.pair
                                                (.pair
                                                  (.binOp .bor 88 87 57)
                                                  (.pair
                                                    (.binOp .sub 89 60 5)
                                                    (.store .ram .u32 30 85 88)))
                                                (.pair
                                                  (.pair
                                                    (.store .ram .u32 32 85 58)
                                                    (.store .ram .u64 34 85 4))
                                                  (.pair
                                                    (.store .ram .u64 36 85 4)
                                                    (.store .ram .u64 38 85 61)))))
                                            (.pair
                                              (.pair
                                                (.pair
                                                  (.store .ram .u64 40 85 4)
                                                  (.pair
                                                    (.store .ram .u64 42 85 59)
                                                    (.store .ram .u32 44 85 89)))
                                                (.pair
                                                  (.store .ram .u32 46 85 4)
                                                  (.pair
                                                    (.store .ram .u64 48 85 4)
                                                    (.binOp .add 90 82 5))))
                                              (.pair
                                                (.pair
                                                  (.binOp .band 91 90 10)
                                                  (.pair
                                                    (.store .ram .u64 0 9 91)
                                                    (.binOp .add 92 78 5)))
                                                (.pair
                                                  (.pair
                                                    (.store .ram .u64 0 14 92)
                                                    (.store .ram .u64 1 19 86))
                                                  (.pair
                                                    (.store .ram .u64 1 20 91)
                                                    (.copy 55 4))))))
                                          (.copy 55 28)))))
                                  (.copy 55 26)))))))
                      (.pair
                        (.binOp .eq 93 2 6)
                        (.ifNz 93
                          (.pair
                            (.pair
                              (.pair
                                (.load .ram .u64 94 0 11)
                                (.load .ram .u64 95 0 12))
                              (.pair
                                (.binOp .band 96 94 10)
                                (.pair
                                  (.binOp .shl 97 96 7)
                                  (.binOp .band 98 97 25))))
                            (.pair
                              (.pair
                                (.load .ram .u16 99 50 98)
                                (.load .ram .u16 100 52 98))
                              (.pair
                                (.binOp .band 101 100 5)
                                (.pair
                                  (.binOp .eq 102 101 95)
                                  (.ifNz 102
                                    (.pair
                                      (.pair
                                        (.pair
                                          (.binOp .add 103 94 5)
                                          (.pair
                                            (.binOp .band 104 103 10)
                                            (.binOp .eq 105 104 4)))
                                        (.pair
                                          (.pair
                                            (.binOp .bxor 106 95 105)
                                            (.store .ram .u64 0 11 104))
                                          (.pair
                                            (.store .ram .u64 0 12 106)
                                            (.load .ram .u64 107 0 15))))
                                      (.pair
                                        (.pair
                                          (.pair
                                            (.binOp .add 108 107 5)
                                            (.store .ram .u64 0 15 108))
                                          (.pair
                                            (.store .ram .u64 1 18 99)
                                            (.store .ram .u64 1 19 104)))
                                        (.pair
                                          (.pair
                                            (.store .ram .u64 1 20 106)
                                            (.binOp .band 109 100 23))
                                          (.pair
                                            (.binOp .eq 110 109 4)
                                            (.ifNz 110
                                              (.copy 55 4)
                                              (.copy 55 27))))))
                                    (.copy 55 5))))))
                          (.nop)))))
                  (.nop)))))))


/-- Exact flattened 14,243 B shipping linked x86-64 machine image. -/
def osStepRootNvmeAuthV2LinkedBytes : List UInt8 :=
  osStepRootNvmeAuthImageChunks.flatten

/-! ============================================================================
    SECTION 2: Concrete Certification of ALL 4 Children (`X86_64StoreWorldSem`),
               Exact 14,243 B Image Layout, and Real `realComposedCallees`
    ============================================================================ -/

theorem child0_arity_ok : swArityOkB 4 childProg_0 childPre_0 = true := rfl
theorem child1_arity_ok : swArityOkB 4 childProg_1 childPre_1 = true := rfl
theorem child2_arity_ok : swArityOkB 4 childProg_2 childPre_2 = true := rfl
theorem child3_arity_ok : swArityOkB 4 childProg_3 childPre_3 = true := rfl

theorem child0_validated :
    validateStoreWorldLinked childProg_0 [] childBytesChunks_0 childBytesChunks_0 = true := rfl
theorem child1_validated :
    validateStoreWorldLinked childProg_1 [] childBytesChunks_1 childBytesChunks_1 = true := rfl
theorem child2_validated :
    validateStoreWorldLinked childProg_2 [] childBytesChunks_2 childBytesChunks_2 = true := rfl
theorem child3_validated :
    validateStoreWorldLinked childProg_3 [] childBytesChunks_3 childBytesChunks_3 = true := rfl

theorem child0_safe :
    checkStoreWorldSafeWithCallees childProg_0 [] childPre_0 [] = true := rfl
theorem child1_safe :
    checkStoreWorldSafeWithCallees childProg_1 [] childPre_1 [] = true := rfl
theorem child2_safe :
    checkStoreWorldSafeWithCallees childProg_2 [] childPre_2 [] = true := rfl
theorem child3_safe :
    checkStoreWorldSafeWithCallees childProg_3 [] childPre_3 [] = true := rfl

theorem child0_nonvac : checkSWEntryPreSat childPre_0 = true := rfl
theorem child1_nonvac : checkSWEntryPreSat childPre_1 = true := rfl
theorem child2_nonvac : checkSWEntryPreSat childPre_2 = true := rfl
theorem child3_nonvac : checkSWEntryPreSat childPre_3 = true := rfl

theorem child0_stack_eq : swStaticStackBound childProg_0 [] = 136 := rfl
theorem child1_stack_eq : swStaticStackBound childProg_1 [] = 728 := rfl
theorem child2_stack_eq : swStaticStackBound childProg_2 [] = 952 := rfl
theorem child3_stack_eq : swStaticStackBound childProg_3 [] = 904 := rfl

private theorem child0_stack_lt : swStaticStackBound childProg_0 (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20 := by
  simp only [List.map_nil, child0_stack_eq]; decide
private theorem child1_stack_lt : swStaticStackBound childProg_1 (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20 := by
  simp only [List.map_nil, child1_stack_eq]; decide
private theorem child2_stack_lt : swStaticStackBound childProg_2 (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20 := by
  simp only [List.map_nil, child2_stack_eq]; decide
private theorem child3_stack_lt : swStaticStackBound childProg_3 (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20 := by
  simp only [List.map_nil, child3_stack_eq]; decide

noncomputable def realBootInitSWCallee : StoreWorldCallee :=
  store_world_to_callee_contract hashBootInit 4 2976 childProg_0 []
    childBytesChunks_0 childBytesChunks_0 childPre_0 []
    child0_arity_ok child0_validated child0_safe (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h) child0_nonvac child0_stack_lt

noncomputable def realCapArenaSWCallee : StoreWorldCallee :=
  store_world_to_callee_contract hashCapArena 4 3552 childProg_1 []
    childBytesChunks_1 childBytesChunks_1 childPre_1 []
    child1_arity_ok child1_validated child1_safe (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h) child1_nonvac child1_stack_lt

noncomputable def realGpuAuthSWCallee : StoreWorldCallee :=
  store_world_to_callee_contract hashGpuAuth 4 6640 childProg_2 []
    childBytesChunks_2 childBytesChunks_2 childPre_2 []
    child2_arity_ok child2_validated child2_safe (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h) child2_nonvac child2_stack_lt

noncomputable def realNvmeQueueSWCallee : StoreWorldCallee :=
  store_world_to_callee_contract hashNvmeQueueV2 4 10720 childProg_3 []
    childBytesChunks_3 childBytesChunks_3 childPre_3 []
    child3_arity_ok child3_validated child3_safe (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h) child3_nonvac child3_stack_lt

noncomputable def realBootInitCallee : RALinkedCallee :=
  RALinkedCallee.ofLinkedCallee realBootInitSWCallee.linked
noncomputable def realCapArenaCallee : RALinkedCallee :=
  RALinkedCallee.ofLinkedCallee realCapArenaSWCallee.linked
noncomputable def realGpuAuthCallee : RALinkedCallee :=
  RALinkedCallee.ofLinkedCallee realGpuAuthSWCallee.linked
noncomputable def realNvmeQueueCallee : RALinkedCallee :=
  RALinkedCallee.ofLinkedCallee realNvmeQueueSWCallee.linked

noncomputable def realComposedCallees : List RALinkedCallee := [
  realBootInitCallee,
  realCapArenaCallee,
  realGpuAuthCallee,
  realNvmeQueueCallee
]

private theorem leafSW_satisfies_interface
    (fnHash : String) (targetOff : Nat)
    (prog : StoreWorldProg) (chunks : List (List UInt8)) (pre : StoreWorldEntryPre)
    (harity : swArityOkB 4 prog pre = true)
    (hval : validateStoreWorldLinked prog [] chunks chunks = true)
    (hsafe : checkStoreWorldSafeWithCallees prog [] pre [] = true)
    (hnonvac : checkSWEntryPreSat pre = true)
    (hstackBound : swStaticStackBound prog (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let swc := store_world_to_callee_contract fnHash 4 targetOff prog []
      chunks chunks pre [] harity hval hsafe (SWPreMapSound.nil [])
      (fun _ h => by cases h) (fun _ h => by cases h) hnonvac hstackBound
    CalleeInterfaceHolds (RALinkedCallee.ofLinkedCallee swc.linked) := by
  dsimp only
  apply storeWorldCallee_satisfies_interface
  · intro init writable f1 f2 p1 p2 h1 h2
    simp only [store_world_to_callee_contract, execSWLinkedCalleeInclusiveFn] at h1 h2
    cases hr1 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with
    | none => rw [hr1] at h1; cases h1
    | some s1 =>
      rw [hr1] at h1; injection h1 with hp1; subst hp1
      cases hr2 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with
      | none => rw [hr2] at h2; cases h2
      | some s2 =>
        rw [hr2] at h2; injection h2 with hp2; subst hp2
        rw [runSWLinkedConcreteDetInclusiveState_fuel_det _ _ _ _ f1 f2 _ s1 s2 hr1 hr2]
  · intro init writable f1 f2 pk1 pk2 h1 h2
    simp only [store_world_to_callee_contract, peakStackSWLinkedCalleeInclusiveFn] at h1 h2
    cases hr1 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with
    | none => rw [hr1] at h1; cases h1
    | some s1 =>
      rw [hr1] at h1; injection h1 with hp1; subst hp1
      cases hr2 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with
      | none => rw [hr2] at h2; cases h2
      | some s2 =>
        rw [hr2] at h2; injection h2 with hp2; subst hp2
        rw [runSWLinkedConcreteDetInclusiveState_fuel_det _ _ _ _ f1 f2 _ s1 s2 hr1 hr2]
  · intro a0 a1 a2 a3 m1 m2 readable writable hag hpre
    let initTmp : MemAbiInitState :=
      { rdi := a0, rsi := a1, rdx := a2, rcx := a3,
        rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
        rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
        rsp0 := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none,
        mem0 := m1, readable := readable, retAddr := 0#64 }
    have hsafeStmt := checkStoreWorldSafeWithCallees_sound prog [] pre []
      hsafe (SWPreMapSound.nil []) initTmp writable hpre
    obtain ⟨_, henvEq, hmemEq⟩ := evalStoreWorldStmt_local_rw [] readable writable
      (fun _ h => by cases h) prog.body (initSlotEnv a0 a1 a2 a3) m1 m2 hag hsafeStmt.2
    refine ⟨hpre, ?_, ?_⟩
    · simp only [store_world_to_callee_contract, storeWorldToCalleeContract, evalStoreWorldProg, List.map_nil]
      rw [henvEq]
    · intro a ⟨r, hr, hin⟩
      simp only [store_world_to_callee_contract, storeWorldToCalleeContract, evalStoreWorldProg, List.map_nil]
      exact hmemEq a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩

theorem realBootInit_iface : CalleeInterfaceHolds realBootInitCallee :=
  leafSW_satisfies_interface hashBootInit 2976 childProg_0 childBytesChunks_0 childPre_0
    child0_arity_ok child0_validated child0_safe child0_nonvac child0_stack_lt

theorem realCapArena_iface : CalleeInterfaceHolds realCapArenaCallee :=
  leafSW_satisfies_interface hashCapArena 3552 childProg_1 childBytesChunks_1 childPre_1
    child1_arity_ok child1_validated child1_safe child1_nonvac child1_stack_lt

theorem realGpuAuth_iface : CalleeInterfaceHolds realGpuAuthCallee :=
  leafSW_satisfies_interface hashGpuAuth 6640 childProg_2 childBytesChunks_2 childPre_2
    child2_arity_ok child2_validated child2_safe child2_nonvac child2_stack_lt

theorem realNvmeQueue_iface : CalleeInterfaceHolds realNvmeQueueCallee :=
  leafSW_satisfies_interface hashNvmeQueueV2 10720 childProg_3 childBytesChunks_3 childPre_3
    child3_arity_ok child3_validated child3_safe child3_nonvac child3_stack_lt

/-! ### Exact 14,243 B Linked Image Byte-Placement Proof (Purely Structural Chunk Stream Verifier) -/

private def skipFromList : Nat → List UInt8 → Option (List UInt8)
  | 0, xs => some xs
  | _ + 1, [] => none
  | k + 1, _ :: xs => skipFromList k xs

private theorem skipFromList_sound :
    ∀ (n : Nat) (xs tail : List UInt8),
      skipFromList n xs = some tail →
      ∃ skipped : List UInt8, skipped.length = n ∧ xs = skipped ++ tail := by
  intro n
  induction n with
  | zero =>
    intro xs tail h
    simp only [skipFromList, Option.some.injEq] at h
    exact ⟨[], rfl, by simp [h]⟩
  | succ k ih =>
    intro xs tail h
    cases xs with
    | nil => simp [skipFromList] at h
    | cons y ys =>
      simp only [skipFromList] at h
      obtain ⟨sk, hlen, heq⟩ := ih ys tail h
      exact ⟨y :: sk, by simp [hlen], by rw [heq]; rfl⟩

private def skipNChunks : Nat → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | 0, rest => some ([], rest)
  | _, [] => none
  | n, ch :: rs =>
    if ch.length ≤ n then skipNChunks (n - ch.length) rs
    else match skipFromList n ch with
      | none => none
      | some tail => some (tail, rs)

private theorem skipNChunks_sound :
    ∀ (rest : List (List UInt8)) (n : Nat) (cur' : List UInt8) (rest' : List (List UInt8)),
      skipNChunks n rest = some (cur', rest') →
      ∃ skipped : List UInt8, skipped.length = n ∧ rest.flatten = skipped ++ (cur' ++ rest'.flatten) := by
  intro rest
  induction rest with
  | nil =>
    intro n cur' rest' h
    cases n with
    | zero =>
      simp only [skipNChunks, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl⟩
    | succ _ => simp [skipNChunks] at h
  | cons ch rs ih =>
    intro n cur' rest' h
    cases n with
    | zero =>
      simp only [skipNChunks, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl⟩
    | succ k =>
      simp only [skipNChunks] at h
      split at h
      · rename_i hle
        obtain ⟨sk, hlen, heq⟩ := ih (k + 1 - ch.length) cur' rest' h
        refine ⟨ch ++ sk, by simp [hlen]; omega, ?_⟩
        rw [List.flatten_cons, heq, List.append_assoc]
      · cases hs : skipFromList (k + 1) ch with
        | none => rw [hs] at h; cases h
        | some tail =>
          rw [hs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨sk, hlen, heq⟩ := skipFromList_sound (k + 1) ch tail hs
          refine ⟨sk, hlen, ?_⟩
          rw [List.flatten_cons, heq, List.append_assoc]

private theorem popFromRest_eq_flatten :
    ∀ (rest : List (List UInt8)) (b : UInt8) (bs : List UInt8) (rs : List (List UInt8)),
      X86_64CallLinkSem.popFromRest rest = .some b bs rs →
      rest.flatten = b :: (bs ++ rs.flatten) := by
  intro rest
  induction rest with
  | nil => intro _ _ _ h; cases h
  | cons ch tail ih =>
    intro b bs rs h
    cases ch with
    | nil =>
      simp only [X86_64CallLinkSem.popFromRest] at h
      simpa [List.flatten_cons] using ih b bs rs h
    | cons x xs =>
      simp only [X86_64CallLinkSem.popFromRest, X86_64CallLinkSem.PopRes.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [List.flatten_cons]

private def matchExactBytes : List UInt8 → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | [], cur, rest => some (cur, rest)
  | e :: es, b :: bs, rest => if b == e then matchExactBytes es bs rest else none
  | e :: es, [], rest =>
    match X86_64CallLinkSem.popFromRest rest with
    | .none => none
    | .some b bs rs => if b == e then matchExactBytes es bs rs else none

private theorem matchExactBytes_sound :
    ∀ (pat cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      matchExactBytes pat cur rest = some (cur', rest') →
      cur ++ rest.flatten = pat ++ (cur' ++ rest'.flatten) := by
  intro pat
  induction pat with
  | nil =>
    intro cur rest cur' rest' h
    simp only [matchExactBytes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | cons e es ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [matchExactBytes] at h
      split at h
      · rename_i heq
        have hbe : b = e := eq_of_beq heq; subst hbe
        simpa [List.cons_append] using congrArg (b :: ·) (ih bs rest cur' rest' h)
      · cases h
    | nil =>
      simp only [matchExactBytes] at h
      cases hp : X86_64CallLinkSem.popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        split at h
        · rename_i heq
          have hbe : b = e := eq_of_beq heq; subst hbe
          have hflat := popFromRest_eq_flatten rest b bs rs hp
          have hrest := ih bs rs cur' rest' h
          simpa [List.nil_append, List.cons_append, hflat] using congrArg (b :: ·) hrest
        · cases h

private def matchExactChunks : List (List UInt8) → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | [], cur, rest => some (cur, rest)
  | c :: cs, cur, rest =>
    match matchExactBytes c cur rest with
    | none => none
    | some (cur1, rest1) => matchExactChunks cs cur1 rest1

private theorem matchExactChunks_sound :
    ∀ (pats : List (List UInt8)) (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      matchExactChunks pats cur rest = some (cur', rest') →
      cur ++ rest.flatten = pats.flatten ++ (cur' ++ rest'.flatten) := by
  intro pats
  induction pats with
  | nil =>
    intro cur rest cur' rest' h
    simp only [matchExactChunks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | cons c cs ih =>
    intro cur rest cur' rest' h
    simp only [matchExactChunks] at h
    cases hm : matchExactBytes c cur rest with
    | none => rw [hm] at h; cases h
    | some p =>
      rcases p with ⟨cur1, rest1⟩
      rw [hm] at h
      have h1 := matchExactBytes_sound c cur rest cur1 rest1 hm
      have h2 := ih cur1 rest1 cur' rest' h
      rw [h1, h2, List.flatten_cons, List.append_assoc]

private def matchCCBytes : Nat → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | 0, cur, rest => some (cur, rest)
  | n + 1, cur, rest => matchExactBytes [0xcc] cur rest |>.bind fun (c1, r1) => matchCCBytes n c1 r1

private theorem matchCCBytes_sound :
    ∀ (n : Nat) (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      matchCCBytes n cur rest = some (cur', rest') →
      cur ++ rest.flatten = List.replicate n (0xcc : UInt8) ++ (cur' ++ rest'.flatten) := by
  intro n
  induction n with
  | zero =>
    intro cur rest cur' rest' h
    simp only [matchCCBytes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | succ k ih =>
    intro cur rest cur' rest' h
    simp only [matchCCBytes, Option.bind] at h
    cases hm : matchExactBytes [0xcc] cur rest with
    | none => rw [hm] at h; cases h
    | some p =>
      rcases p with ⟨c1, r1⟩
      rw [hm] at h
      have h1 := matchExactBytes_sound [0xcc] cur rest c1 r1 hm
      have h2 := ih c1 r1 cur' rest' h
      rw [h1, h2, List.replicate_succ, List.singleton_append, List.cons_append]

private def checkImageEnd : List UInt8 → List (List UInt8) → Bool
  | [], [] => true
  | [], [] :: rs => checkImageEnd [] rs
  | _, _ => false

private theorem checkImageEnd_sound :
    ∀ (cur : List UInt8) (rest : List (List UInt8)),
      checkImageEnd cur rest = true → cur ++ rest.flatten = [] := by
  intro cur rest
  induction rest generalizing cur with
  | nil =>
    cases cur with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons ch rs ih =>
    cases cur with
    | cons _ _ => intro h; cases h
    | nil =>
      cases ch with
      | cons _ _ => intro h; cases h
      | nil => intro h; simpa [List.flatten_cons] using ih [] h

private def checkShippingLayout (img : List (List UInt8)) : Bool :=
  match skipNChunks 2966 img with
  | none => false
  | some (c0, r0) =>
    match matchCCBytes 10 c0 r0 with
    | none => false
    | some (c1, r1) =>
      match matchExactChunks childBytesChunks_0 c1 r1 with
      | none => false
      | some (c2, r2) =>
        match matchCCBytes 7 c2 r2 with
        | none => false
        | some (c3, r3) =>
          match matchExactChunks childBytesChunks_1 c3 r3 with
          | none => false
          | some (c4, r4) =>
            match matchCCBytes 0 c4 r4 with
            | none => false
            | some (c5, r5) =>
              match matchExactChunks childBytesChunks_2 c5 r5 with
              | none => false
              | some (c6, r6) =>
                match matchCCBytes 8 c6 r6 with
                | none => false
                | some (c7, r7) =>
                  match matchExactChunks childBytesChunks_3 c7 r7 with
                  | none => false
                  | some (c8, r8) => checkImageEnd c8 r8

private theorem checkShippingLayout_true :
    checkShippingLayout osStepRootNvmeAuthImageChunks = true := rfl

private theorem chunksLen_eq_flatten_length (xs : List (List UInt8)) :
    xs.foldl (fun acc c => acc + c.length) 0 = xs.flatten.length := by
  have haux : ∀ (acc : Nat) (ys : List (List UInt8)),
      ys.foldl (fun a c => a + c.length) acc = acc + ys.flatten.length := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.flatten_cons, List.length_append]
      rw [ih (acc + y.length)]; omega
  simpa using haux 0 xs

private theorem child0_bytes_len : childBytesChunks_0.flatten.length = 569 := by
  rw [← chunksLen_eq_flatten_length]; rfl
private theorem child1_bytes_len : childBytesChunks_1.flatten.length = 3088 := by
  rw [← chunksLen_eq_flatten_length]; rfl
private theorem child2_bytes_len : childBytesChunks_2.flatten.length = 4072 := by
  rw [← chunksLen_eq_flatten_length]; rfl
private theorem child3_bytes_len : childBytesChunks_3.flatten.length = 3523 := by
  rw [← chunksLen_eq_flatten_length]; rfl

private theorem hasBytesAt_of_prefix_mid {code : List UInt8} (pre mid suf : List UInt8) {off : Nat}
    (hcode : code = pre ++ (mid ++ suf)) (hoff : pre.length = off) :
    hasBytesAt code off mid := by
  unfold hasBytesAt
  rw [hcode, ← hoff]
  have hd1 : (pre ++ (mid ++ suf)).drop pre.length = mid ++ suf := List.drop_left
  have hd2 : (pre ++ (mid ++ suf)).drop (pre.length + mid.length) = suf := by
    rw [← List.drop_drop, hd1, List.drop_left]
  rw [hd1, hd2]

theorem osStepRootNvmeAuthV2_image_layout :
    osStepRootNvmeAuthV2LinkedBytes.length = 14243 ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 2966 (List.replicate 10 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 2976 childBytesChunks_0.flatten ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 3552 childBytesChunks_1.flatten ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 6640 (List.replicate 0 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 6640 childBytesChunks_2.flatten ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 10712 (List.replicate 8 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 10720 childBytesChunks_3.flatten := by
  have hchk := checkShippingLayout_true
  unfold checkShippingLayout at hchk
  cases h0 : skipNChunks 2966 osStepRootNvmeAuthImageChunks with
  | none => rw [h0] at hchk; cases hchk
  | some p0 =>
    rcases p0 with ⟨c0, r0⟩; rw [h0] at hchk; dsimp only at hchk
    cases h1 : matchCCBytes 10 c0 r0 with
    | none => rw [h1] at hchk; cases hchk
    | some p1 =>
      rcases p1 with ⟨c1, r1⟩; rw [h1] at hchk; dsimp only at hchk
      cases h2 : matchExactChunks childBytesChunks_0 c1 r1 with
      | none => rw [h2] at hchk; cases hchk
      | some p2 =>
        rcases p2 with ⟨c2, r2⟩; rw [h2] at hchk; dsimp only at hchk
        cases h3 : matchCCBytes 7 c2 r2 with
        | none => rw [h3] at hchk; cases hchk
        | some p3 =>
          rcases p3 with ⟨c3, r3⟩; rw [h3] at hchk; dsimp only at hchk
          cases h4 : matchExactChunks childBytesChunks_1 c3 r3 with
          | none => rw [h4] at hchk; cases hchk
          | some p4 =>
            rcases p4 with ⟨c4, r4⟩; rw [h4] at hchk; dsimp only at hchk
            cases h5 : matchCCBytes 0 c4 r4 with
            | none => rw [h5] at hchk; cases hchk
            | some p5 =>
              rcases p5 with ⟨c5, r5⟩; rw [h5] at hchk; dsimp only at hchk
              cases h6 : matchExactChunks childBytesChunks_2 c5 r5 with
              | none => rw [h6] at hchk; cases hchk
              | some p6 =>
                rcases p6 with ⟨c6, r6⟩; rw [h6] at hchk; dsimp only at hchk
                cases h7 : matchCCBytes 8 c6 r6 with
                | none => rw [h7] at hchk; cases hchk
                | some p7 =>
                  rcases p7 with ⟨c7, r7⟩; rw [h7] at hchk; dsimp only at hchk
                  cases h8 : matchExactChunks childBytesChunks_3 c7 r7 with
                  | none => rw [h8] at hchk; cases hchk
                  | some p8 =>
                    rcases p8 with ⟨c8, r8⟩; rw [h8] at hchk; dsimp only at hchk
                    obtain ⟨caller, hcallerLen, heq0⟩ := skipNChunks_sound osStepRootNvmeAuthImageChunks 2966 c0 r0 h0
                    have heq1 := matchCCBytes_sound 10 c0 r0 c1 r1 h1
                    have heq2 := matchExactChunks_sound childBytesChunks_0 c1 r1 c2 r2 h2
                    have heq3 := matchCCBytes_sound 7 c2 r2 c3 r3 h3
                    have heq4 := matchExactChunks_sound childBytesChunks_1 c3 r3 c4 r4 h4
                    have heq5 := matchCCBytes_sound 0 c4 r4 c5 r5 h5
                    have heq6 := matchExactChunks_sound childBytesChunks_2 c5 r5 c6 r6 h6
                    have heq7 := matchCCBytes_sound 8 c6 r6 c7 r7 h7
                    have heq8 := matchExactChunks_sound childBytesChunks_3 c7 r7 c8 r8 h8
                    have heq9 := checkImageEnd_sound c8 r8 hchk
                    let p10 := List.replicate 10 (0xcc : UInt8)
                    let p7  := List.replicate 7 (0xcc : UInt8)
                    let p9  := List.replicate 0 (0xcc : UInt8)
                    let p8b := List.replicate 8 (0xcc : UInt8)
                    let b0  := childBytesChunks_0.flatten
                    let b1  := childBytesChunks_1.flatten
                    let b2  := childBytesChunks_2.flatten
                    let b3  := childBytesChunks_3.flatten
                    have himg : osStepRootNvmeAuthV2LinkedBytes =
                        caller ++ (p10 ++ (b0 ++ (p7 ++ (b1 ++ (p9 ++ (b2 ++ (p8b ++ (b3 ++ [])))))))) := by
                      unfold osStepRootNvmeAuthV2LinkedBytes
                      simpa [p10, p7, p9, p8b, b0, b1, b2, b3, heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8, heq9] using heq0
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [himg]
                      simp only [List.length_append, List.length_replicate, List.length_nil,
                        p10, p7, p9, p8b, b0, b1, b2, b3,
                        hcallerLen, child0_bytes_len, child1_bytes_len, child2_bytes_len, child3_bytes_len]
                    · exact hasBytesAt_of_prefix_mid caller p10 (b0 ++ (p7 ++ (b1 ++ (p9 ++ (b2 ++ (p8b ++ (b3 ++ [])))))))
                        himg hcallerLen
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10) b0 (p7 ++ (b1 ++ (p9 ++ (b2 ++ (p8b ++ (b3 ++ []))))))
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, hcallerLen])
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10 ++ b0) p7 (b1 ++ (p9 ++ (b2 ++ (p8b ++ (b3 ++ [])))))
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, b0, hcallerLen, child0_bytes_len])
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10 ++ b0 ++ p7) b1 (p9 ++ (b2 ++ (p8b ++ (b3 ++ []))))
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, p7, b0, hcallerLen, child0_bytes_len])
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10 ++ b0 ++ p7 ++ b1) p9 (b2 ++ (p8b ++ (b3 ++ [])))
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, p7, b0, b1, hcallerLen, child0_bytes_len, child1_bytes_len])
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10 ++ b0 ++ p7 ++ b1 ++ p9) b2 (p8b ++ (b3 ++ []))
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, p7, p9, b0, b1, hcallerLen, child0_bytes_len, child1_bytes_len])
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10 ++ b0 ++ p7 ++ b1 ++ p9 ++ b2) p8b (b3 ++ [])
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, p7, p9, b0, b1, b2, hcallerLen, child0_bytes_len, child1_bytes_len, child2_bytes_len])
                    · exact hasBytesAt_of_prefix_mid (caller ++ p10 ++ b0 ++ p7 ++ b1 ++ p9 ++ b2 ++ p8b) b3 []
                        (by rw [himg]; simp only [List.append_assoc])
                        (by simp only [List.length_append, List.length_replicate, p10, p7, p9, p8b, b0, b1, b2, hcallerLen, child0_bytes_len, child1_bytes_len, child2_bytes_len])

/-! ============================================================================
    SECTION 3: Direct Concrete `evalStoreWorldProg` Semantics of
               `childProg_1` (`os_cap_arena` CHECK) and
               `childProg_3` (`os_nvme_queue_v2` SUBMIT & POLL)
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

private def EnvAgreeSplit (lo base hi : Nat) (target env : SlotEnv) : Prop :=
  ∀ k : Nat, (k < lo ∨ (base ≤ k ∧ k < hi)) → env k = target k

private theorem envAgreeBelow_to_split {lo base target env} (ha : EnvAgreeBelow lo target env) :
    EnvAgreeSplit lo base base target env := fun k hk => by
  rcases hk with h1 | ⟨h2, h3⟩
  · exact ha k h1
  · omega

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

private theorem agree_copy_ret_done {lt retSlot bound src target env w}
    (ha : EnvAgreeBelow bound target env) (hs : src < bound) :
    evalSWRet lt retSlot [.copy retSlot src] env w = (target src, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, ha src hs]

private theorem agree_nop_ret_done {lt retSlot bound target env w}
    (ha : EnvAgreeBelow bound target env) (hr : retSlot < bound) :
    evalSWRet lt retSlot [.nop] env w = (target retSlot, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, ha retSlot hr]

private theorem split_step_binOp (next : Nat) {lt retSlot op lo base hi l r ss target env w rhs}
    (ha : EnvAgreeSplit lo base hi target env) (hn : next = hi + 1)
    (hhi : base ≤ hi)
    (hl : l < lo ∨ (base ≤ l ∧ l < hi))
    (hr : r < lo ∨ (base ≤ r ∧ r < hi))
    (ht : target hi = evalScalarBinOp op (target l) (target r))
    (h : ∀ env' : SlotEnv, EnvAgreeSplit lo base next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.binOp op hi l r :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (evalScalarBinOp op (env l) (env r)))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha l hl, ha r hr, ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem split_step_load_u64 (next : Nat) {lt retSlot rc lo base hi b i ss target env w rhs}
    (ha : EnvAgreeSplit lo base hi target env) (hn : next = hi + 1)
    (hhi : base ≤ hi)
    (hb : b < lo ∨ (base ≤ b ∧ b < hi))
    (hi' : i < lo ∨ (base ≤ i ∧ i < hi))
    (ht : target hi = readU64 w.mem (target b + target i))
    (h : ∀ env' : SlotEnv, EnvAgreeSplit lo base next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u64 hi b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (readU64 w.mem (env b + env i)))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha b hb, ha i hi', ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem split_step_load_u16 (next : Nat) {lt retSlot rc lo base hi b i ss target env w rhs}
    (ha : EnvAgreeSplit lo base hi target env) (hn : next = hi + 1)
    (hhi : base ≤ hi)
    (hb : b < lo ∨ (base ≤ b ∧ b < hi))
    (hi' : i < lo ∨ (base ≤ i ∧ i < hi))
    (ht : target hi = BitVec.zeroExtend 64 (readU16 w.mem (target b + target i)))
    (h : ∀ env' : SlotEnv, EnvAgreeSplit lo base next target env' →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u16 hi b i :: ss) env w = rhs := by
  subst hn
  apply h (updateSlot env hi (BitVec.zeroExtend 64 (readU16 w.mem (env b + env i))))
  intro k hk
  by_cases heq : k = hi
  · subst heq; simp [updateSlot, ha b hb, ha i hi', ht]
  · simp [updateSlot, beq_false_of_ne heq, ha k (by omega)]

private theorem split_step_store_u64 {lt retSlot rc lo base hi b i v ss target env w mNext rhs}
    (ha : EnvAgreeSplit lo base hi target env)
    (hb : b < lo ∨ (base ≤ b ∧ b < hi))
    (hi' : i < lo ∨ (base ≤ i ∧ i < hi))
    (hv : v < lo ∨ (base ≤ v ∧ v < hi))
    (hm : writeU64 w.mem (target b + target i) (target v) = mNext)
    (h : evalSWRet lt retSlot ss env { mem := mNext } = rhs) :
    evalSWRet lt retSlot (.store rc .u64 b i v :: ss) env w = rhs := by
  unfold evalSWRet evalSWList evalStoreWorldStmt
  simp only [writeStoreWidth, ha b hb, ha i hi', ha v hv, hm]
  exact h

private theorem split_step_ifNz_true {lt retSlot lo base hi c t e ss target env w rhs}
    (ha : EnvAgreeSplit lo base hi target env)
    (hc : c < lo ∨ (base ≤ c ∧ c < hi))
    (htrue : (target c != 0#64) = true)
    (h : evalSWRet lt retSlot (flattenSWGo t ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, htrue, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem split_step_ifNz_false {lt retSlot lo base hi c t e ss target env w rhs}
    (ha : EnvAgreeSplit lo base hi target env)
    (hc : c < lo ∨ (base ≤ c ∧ c < hi))
    (hfalse : (target c != 0#64) = false)
    (h : evalSWRet lt retSlot (flattenSWGo e ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet at h ⊢
  simp only [evalSWList, evalStoreWorldStmt, ha c hc, hfalse, Bool.false_eq_true, ↓reduceIte]
  rwa [evalSWList_flattenSWGo] at h

private theorem split_copy_ret_done {lt retSlot lo base hi src target env w}
    (ha : EnvAgreeSplit lo base hi target env)
    (hs : src < lo ∨ (base ≤ src ∧ src < hi)) :
    evalSWRet lt retSlot [.copy retSlot src] env w = (target src, w.mem) := by
  simp only [evalSWRet, evalSWList, evalStoreWorldStmt, updateSlot, beq_self_eq_true, ↓reduceIte, ha src hs]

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

local macro "sp_binop " n:num h:ident : tactic =>
  `(tactic| (apply split_step_binOp $n $h; { rfl }; { decide }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sp_binop_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply split_step_binOp $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "sp_load64 " n:num h:ident : tactic =>
  `(tactic| (apply split_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { decide }; { rfl }; intro _ $h))
local macro "sp_load64_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply split_step_load_u64 $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "sp_load16_by " n:num h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply split_step_load_u16 $n $h; { rfl }; { decide }; { decide }; { decide }; { exact (by $t) }; intro _ $h))
local macro "sp_store64 " h:ident : tactic =>
  `(tactic| (apply split_step_store_u64 $h; { decide }; { decide }; { decide }; { rfl }))
local macro "sp_if_t " h:ident : tactic =>
  `(tactic| (apply split_step_ifNz_true $h; { decide }; { rfl }))
local macro "sp_if_t_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply split_step_ifNz_true $h; { decide }; { exact (by $t) }))
local macro "sp_if_f_by " h:ident " => " t:tacticSeq : tactic =>
  `(tactic| (apply split_step_ifNz_false $h; { decide }; { exact (by $t) }))

private theorem bv01_and_eq (b1 b2 : Bool) :
    ((if b1 then 1#64 else 0#64) &&& (if b2 then 1#64 else 0#64)) =
      if (b1 && b2) then 1#64 else 0#64 := by
  cases b1 <;> cases b2 <;> decide

private theorem bv01_bne_zero (b : Bool) :
    ((if b then 1#64 else 0#64) != 0#64) = b := by
  cases b <;> decide

private theorem bv64_sq_off_eq (x : BitVec 64) :
    (((x &&& 15#64) <<< 6) &&& 0x3C0#64) = 64#64 * (x &&& 15#64) := by
  have hle : (x &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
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
    rw [BitVec.toNat_and]; exact Nat.and_le_right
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
  apply NobleMemSem.readU64_writeU64Cond_disjoint true m
    (base + BitVec.ofNat 64 off1) (base + BitVec.ofNat 64 off2) v
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb := base.isLt
  omega

/-! ### Part 3A: Concrete `childProg_1` (`os_cap_arena_exec`) `OP_CAP_CHECK (op = 2)` -/

/-- Exact masked capability slot byte offset `(slotIdx <<< 5) &&& 0x3E0` inside `os_cap_arena`. -/
def capSlotOff (slotIdx : BitVec 64) : BitVec 64 :=
  (slotIdx <<< 5) &&& 0x3E0#64

/-- Exact concrete `os_cap_arena_exec` `OP_CAP_CHECK` (`op = 2`) authorization predicate. -/
def CapCheckAuthorized (m : Mem) (arena io : BitVec 64) : Prop :=
  let slotIdx   := readU64 m (io + 0#64)
  let reqEpoch  := readU64 m (io + 8#64)
  let reqScheme := readU64 m (io + 16#64)
  let reqRights := readU64 m (io + 24#64)
  let off       := capSlotOff slotIdx
  let inUse     := readU64 m (arena + 64#64 + off)
  let scheme    := readU64 m (arena + 72#64 + off)
  let rights    := readU64 m (arena + 80#64 + off)
  let epoch     := readU64 m (arena + 88#64 + off)
  slotIdx.toNat < 32 ∧
  inUse = 1#64 ∧
  epoch = reqEpoch ∧
  scheme = reqScheme ∧
  (rights &&& reqRights) = reqRights ∧
  reqRights ≠ 0#64 ∧
  (reqRights &&& 0xffffffffffffffe0#64) = 0#64

private def capCheckSlotVal (arena io arg : BitVec 64) (m : Mem) : Nat → BitVec 64
  | 0  => arena
  | 1  => io
  | 2  => 2#64
  | 3  => arg
  | 4  => 0#64
  | 5  => 1#64
  | 6  => 2#64
  | 7  => 3#64
  | 8  => 4#64
  | 9  => 5#64
  | 10 => 8#64
  | 11 => 9#64
  | 12 => 16#64
  | 13 => 24#64
  | 14 => 31#64
  | 15 => 32#64
  | 16 => 40#64
  | 17 => 0x3e0#64
  | 18 => 0xffffffffffffffe0#64
  | 19 => 0xffffffffffffffff#64
  | 20 => 0xffffffffffffffff#64
  | 21 => 0xffffffffffffffe2#64
  | 22 => 64#64
  | 23 => arena + 64#64
  | 24 => 72#64
  | 25 => arena + 72#64
  | 26 => 80#64
  | 27 => arena + 80#64
  | 28 => 88#64
  | 29 => arena + 88#64
  | 30 => readU64 m (io + 0#64)
  | 31 => readU64 m (io + 8#64)
  | 32 => readU64 m (io + 16#64)
  | 33 => readU64 m (io + 24#64)
  | 34 => if BitVec.ult (readU64 m (io + 0#64)) 32#64 then 1#64 else 0#64
  | 35 => readU64 m (io + 0#64) <<< 5
  | 36 => capSlotOff (readU64 m (io + 0#64))
  | 37 => readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64)))
  | 38 => readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64)))
  | 39 => readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64)))
  | 40 => readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64)))
  | 41 => if readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64 then 1#64 else 0#64
  | 42 => if readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64) then 1#64 else 0#64
  | 43 => if (BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
              (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) then 1#64 else 0#64
  | 44 => if ((BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
               (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) &&
              (readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64))) then 1#64 else 0#64
  | 45 => 0xfffffffffffffffe#64
  | 46 => 0#64
  | 67 => 1#64
  | 68 => if readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 16#64) then 1#64 else 0#64
  | 69 => readU64 m (io + 24#64) &&& 0xffffffffffffffe0#64
  | 70 => if (readU64 m (io + 24#64) &&& 0xffffffffffffffe0#64) == 0#64 then 1#64 else 0#64
  | 71 => if readU64 m (io + 24#64) != 0#64 then 1#64 else 0#64
  | 72 => readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64))) &&& readU64 m (io + 24#64)
  | 73 => if (readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64))) &&& readU64 m (io + 24#64)) == readU64 m (io + 24#64) then 1#64 else 0#64
  | 74 => if (((BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
                (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) &&
               (readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64))) &&
              (readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 16#64))) then 1#64 else 0#64
  | 75 => if ((((BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
                 (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) &&
                (readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64))) &&
               (readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 16#64))) &&
              ((readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64))) &&& readU64 m (io + 24#64)) == readU64 m (io + 24#64))) then 1#64 else 0#64
  | 76 => if (((((BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
                  (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) &&
                 (readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64))) &&
                (readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 16#64))) &&
               ((readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64))) &&& readU64 m (io + 24#64)) == readU64 m (io + 24#64))) &&
              (readU64 m (io + 24#64) != 0#64)) then 1#64 else 0#64
  | 77 => if ((((((BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
                   (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) &&
                  (readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64))) &&
                 (readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 16#64))) &&
                ((readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64))) &&& readU64 m (io + 24#64)) == readU64 m (io + 24#64))) &&
               (readU64 m (io + 24#64) != 0#64)) &&
              ((readU64 m (io + 24#64) &&& 0xffffffffffffffe0#64) == 0#64)) then 1#64 else 0#64
  | _  => 0#64

private def capCheckCondB (m : Mem) (arena io : BitVec 64) : Bool :=
  (((((BitVec.ult (readU64 m (io + 0#64)) 32#64 &&
       (readU64 m (arena + 64#64 + capSlotOff (readU64 m (io + 0#64))) == 1#64)) &&
      (readU64 m (arena + 88#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 8#64))) &&
     (readU64 m (arena + 72#64 + capSlotOff (readU64 m (io + 0#64))) == readU64 m (io + 16#64))) &&
    ((readU64 m (arena + 80#64 + capSlotOff (readU64 m (io + 0#64))) &&& readU64 m (io + 24#64)) == readU64 m (io + 24#64))) &&
   (readU64 m (io + 24#64) != 0#64)) &&
  ((readU64 m (io + 24#64) &&& 0xffffffffffffffe0#64) == 0#64)

private theorem capCheckCondB_iff (m : Mem) (arena io : BitVec 64) :
    capCheckCondB m arena io = true ↔ CapCheckAuthorized m arena io := by
  unfold capCheckCondB CapCheckAuthorized
  simp only [Bool.and_eq_true, BitVec.ult, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  rw [h32]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- **Concrete `os_cap_arena` (`childProg_1`) `OP_CAP_CHECK` (`op = 2`) Exact Theorem**:
Directly proves from `evalStoreWorldProg childProg_1 []` (ZERO caller-supplied axioms!):
1. Exact memory preservation (`postMem = mem` bit-for-bit everywhere, preserving `[8192..12288)` and `io[32..128)`),
2. Returns `0#64` iff `CapCheckAuthorized mem arena io`, and `-30#64` (`0xffffffffffffffe2#64`) otherwise! -/
theorem child1_check_eval_eq (arena io arg : BitVec 64) (mem : Mem) :
    evalStoreWorldProg childProg_1 [] arena io 2#64 arg mem =
      (if capCheckCondB mem arena io then 0#64 else 0xffffffffffffffe2#64, mem) := by
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [childProg_1, flattenSW, flattenSWGo]
  have ha : EnvAgreeBelow 4 (capCheckSlotVal arena io arg mem) (initSlotEnv arena io 2#64 arg) := by
    intro k hk; match k with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  sw_const 5 ha; sw_const 6 ha; sw_const 7 ha; sw_const 8 ha; sw_const 9 ha
  sw_const 10 ha; sw_const 11 ha; sw_const 12 ha; sw_const 13 ha; sw_const 14 ha
  sw_const 15 ha; sw_const 16 ha; sw_const 17 ha; sw_const 18 ha; sw_const 19 ha
  sw_const 20 ha; sw_const 21 ha; sw_const 22 ha; sw_const 23 ha
  sw_binop 24 ha; sw_const 25 ha; sw_binop 26 ha; sw_const 27 ha
  sw_binop 28 ha; sw_const 29 ha; sw_binop 30 ha
  sw_load64 31 ha; sw_load64 32 ha; sw_load64 33 ha; sw_load64 34 ha
  sw_binop 35 ha
  sw_binop 36 ha
  sw_binop 37 ha
  sw_load64 38 ha; sw_load64 39 ha; sw_load64 40 ha; sw_load64 41 ha
  sw_binop 42 ha; sw_binop 43 ha
  sw_binop_by 44 ha => exact (bv01_and_eq _ _).symm
  sw_binop_by 45 ha => exact (bv01_and_eq _ _).symm
  sw_const 46 ha
  sw_binop 47 ha
  sw_if_f ha
  dsimp only [flattenSWGo]
  have hs := envAgreeBelow_to_split (base := 67) ha
  sp_binop 68 hs
  sp_if_t hs
  dsimp only [flattenSWGo]
  sp_binop 69 hs
  sp_binop 70 hs
  sp_binop 71 hs
  sp_binop 72 hs
  sp_binop 73 hs
  sp_binop 74 hs
  sp_binop_by 75 hs => exact (bv01_and_eq _ _).symm
  sp_binop_by 76 hs => exact (bv01_and_eq _ _).symm
  sp_binop_by 77 hs => exact (bv01_and_eq _ _).symm
  sp_binop_by 78 hs => exact (bv01_and_eq _ _).symm
  cases hcond : capCheckCondB mem arena io with
  | true =>
    simp only [↓reduceIte]
    sp_if_t_by hs =>
      change ((if capCheckCondB mem arena io then 1#64 else 0#64) != 0#64) = true
      rw [hcond]; decide
    dsimp only [flattenSWGo]
    exact split_copy_ret_done hs (by decide)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    sp_if_f_by hs =>
      change ((if capCheckCondB mem arena io then 1#64 else 0#64) != 0#64) = false
      rw [hcond]; decide
    dsimp only [flattenSWGo]
    exact split_copy_ret_done hs (by decide)

theorem child1_check_mem_eq (arena io arg : BitVec 64) (mem : Mem) :
    (evalStoreWorldProg childProg_1 [] arena io 2#64 arg mem).2 = mem := by
  rw [child1_check_eval_eq]

theorem child1_check_ret_eq_zero_iff (arena io arg : BitVec 64) (mem : Mem) :
    (evalStoreWorldProg childProg_1 [] arena io 2#64 arg mem).1 = 0#64 ↔
    CapCheckAuthorized mem arena io := by
  rw [child1_check_eval_eq, ← capCheckCondB_iff]
  cases capCheckCondB mem arena io <;> simp

theorem child1_check_ret_denied (arena io arg : BitVec 64) (mem : Mem)
    (hden : ¬ CapCheckAuthorized mem arena io) :
    (evalStoreWorldProg childProg_1 [] arena io 2#64 arg mem).1 = 0xffffffffffffffe2#64 := by
  have hf : capCheckCondB mem arena io = false :=
    Bool.eq_false_iff.mpr (fun ht => hden ((capCheckCondB_iff mem arena io).mp ht))
  rw [child1_check_eval_eq, hf]; rfl

/-! ### Part 3B: Concrete `childProg_3` (`os_nvme_queue_v2_exec`) Frozen Queue Semantics (ALL 6 Cases) -/

def NvmeV2IoLayout (n io : BitVec 64) : Prop :=
  n.toNat + 4096 ≤ 2 ^ 64 ∧
  io.toNat + 128 ≤ 2 ^ 64 ∧
  (n.toNat + 4096 ≤ io.toNat ∨ io.toNat + 128 ≤ n.toNat)

def NvmeV2Qsize16 (m : Mem) (n : BitVec 64) : Prop :=
  readU64 m n = 16#64

def NvmeV2ValidSubmit (m : Mem) (n io : BitVec 64) : Prop :=
  let opcode  := readU64 m (io + 32#64)
  let nsid    := readU64 m (io + 40#64)
  let slba    := readU64 m (io + 48#64)
  let nlb     := readU64 m (io + 56#64)
  let prp1    := readU64 m (io + 64#64)
  let max_lba := readU64 m (n + 32#64)
  opcode.toNat ≤ 2 ∧
  nsid = 1#64 ∧
  (prp1 &&& 4095#64) = 0#64 ∧
  1 ≤ nlb.toNat ∧
  nlb.toNat ≤ 8 ∧
  slba.toNat ≤ max_lba.toNat ∧
  nlb.toNat ≤ max_lba.toNat - slba.toNat

def NvmeV2Full (m : Mem) (n : BitVec 64) : Prop :=
  16 ≤ (readU64 m (n + 40#64) - readU64 m (n + 48#64)).toNat

def NvmeV2PhaseMatches (m : Mem) (n : BitVec 64) : Prop :=
  let cq_head  := readU64 m (n + 16#64)
  let cq_phase := readU64 m (n + 24#64)
  let cqeBase  := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let status   := BitVec.zeroExtend 64 (readU16 m (cqeBase + 14#64))
  (status &&& 1#64) = cq_phase

def NvmeV2ErrorStatus (m : Mem) (n : BitVec 64) : Prop :=
  let cq_head := readU64 m (n + 16#64)
  let cqeBase := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let status  := BitVec.zeroExtend 64 (readU16 m (cqeBase + 14#64))
  (status &&& 0xFFFE#64) ≠ 0#64

def nvmeV2ExpectedSubmitAcceptMem (m : Mem) (n io : BitVec 64) : Mem :=
  let opcode  := readU64 m (io + 32#64)
  let nsid    := readU64 m (io + 40#64)
  let slba    := readU64 m (io + 48#64)
  let nlb     := readU64 m (io + 56#64)
  let prp1    := readU64 m (io + 64#64)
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
  let m13 := writeU64 m12 (io + 104#64)        cid
  writeU64 m13 (io + 112#64) newTail

def nvmeV2ExpectedPollConsumeMem (m : Mem) (n io : BitVec 64) : Mem :=
  let cq_head   := readU64 m (n + 16#64)
  let cq_phase  := readU64 m (n + 24#64)
  let cqeBase   := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let c_cid     := BitVec.zeroExtend 64 (readU16 m (cqeBase + 12#64))
  let new_head  := (cq_head + 1#64) &&& 15#64
  let wrapped   := if new_head == 0#64 then 1#64 else 0#64
  let new_phase := cq_phase ^^^ wrapped
  let cmp0      := readU64 m (n + 48#64)
  let cmp1      := cmp0 + 1#64
  let m1 := writeU64 m  (n + 16#64)   new_head
  let m2 := writeU64 m1 (n + 24#64)   new_phase
  let m3 := writeU64 m2 (n + 48#64)   cmp1
  let m4 := writeU64 m3 (io + 96#64)  c_cid
  let m5 := writeU64 m4 (io + 104#64) new_head
  writeU64 m5 (io + 112#64) new_phase

def nvmeV2ValidSubmitB (m : Mem) (n io : BitVec 64) : Bool :=
  let opcode  := readU64 m (io + 32#64)
  let nsid    := readU64 m (io + 40#64)
  let slba    := readU64 m (io + 48#64)
  let nlb     := readU64 m (io + 56#64)
  let prp1    := readU64 m (io + 64#64)
  let max_lba := readU64 m (n + 32#64)
  (((((BitVec.ule opcode 2#64 && (nsid == 1#64)) &&
      ((prp1 &&& 4095#64) == 0#64)) &&
     BitVec.ule 1#64 nlb) &&
    BitVec.ule nlb 8#64) &&
   BitVec.ule slba max_lba) &&
  BitVec.ule nlb (max_lba - slba)

theorem nvmeV2ValidSubmitB_iff (m : Mem) (n io : BitVec 64) :
    nvmeV2ValidSubmitB m n io = true ↔ NvmeV2ValidSubmit m n io := by
  unfold nvmeV2ValidSubmitB NvmeV2ValidSubmit
  simp only [Bool.and_eq_true, BitVec.ule, beq_iff_eq, decide_eq_true_eq]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [h1, h2, h8]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hop, hns⟩, hprp⟩, hge1⟩, hle8⟩, hslba⟩, hrem⟩
    refine ⟨hop, hns, hprp, hge1, hle8, hslba, ?_⟩
    have hm := (readU64 m (n + 32#64)).isLt
    have hs := (readU64 m (io + 48#64)).isLt
    rw [BitVec.toNat_sub] at hrem
    have hsub : (2 ^ 64 - (readU64 m (io + 48#64)).toNat + (readU64 m (n + 32#64)).toNat) % 2 ^ 64 =
        (readU64 m (n + 32#64)).toNat - (readU64 m (io + 48#64)).toNat := by omega
    rw [hsub] at hrem; exact hrem
  · rintro ⟨hop, hns, hprp, hge1, hle8, hslba, hrem⟩
    refine ⟨⟨⟨⟨⟨⟨hop, hns⟩, hprp⟩, hge1⟩, hle8⟩, hslba⟩, ?_⟩
    have hm := (readU64 m (n + 32#64)).isLt
    have hs := (readU64 m (io + 48#64)).isLt
    rw [BitVec.toNat_sub]
    have hsub : (2 ^ 64 - (readU64 m (io + 48#64)).toNat + (readU64 m (n + 32#64)).toNat) % 2 ^ 64 =
        (readU64 m (n + 32#64)).toNat - (readU64 m (io + 48#64)).toNat := by omega
    rw [hsub]; exact hrem

def nvmeV2PhaseMatchesB (m : Mem) (n : BitVec 64) : Bool :=
  let cq_head  := readU64 m (n + 16#64)
  let cq_phase := readU64 m (n + 24#64)
  let cqeBase  := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let status   := BitVec.zeroExtend 64 (readU16 m (cqeBase + 14#64))
  (status &&& 1#64) == cq_phase

def nvmeV2SfZeroB (m : Mem) (n : BitVec 64) : Bool :=
  let cq_head := readU64 m (n + 16#64)
  let cqeBase := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
  let status  := BitVec.zeroExtend 64 (readU16 m (cqeBase + 14#64))
  (status &&& 0xFFFE#64) == 0#64

/-- Complete frozen NVMe queue v2 return-code specification for `subOp ∈ {1, 2}`:
- `-95` (`0xffffffffffffffa1`) if `qsize ≠ 16` or (`subOp = 1` and bad command)
- `-97` (`0xffffffffffffff9f`) if `subOp = 1`, valid cmd, wrapping `submitted - completed ≥ 16`
- `0`   if `subOp = 1`, valid cmd, wrapping `submitted - completed < 16`
- `1`   if `subOp = 2`, `qsize = 16`, stale CQE phase
- `-96` (`0xffffffffffffffa0`) if `subOp = 2`, `qsize = 16`, phase match, `SF ≠ 0`
- `0`   if `subOp = 2`, `qsize = 16`, phase match, `SF = 0`. -/
def nvmeV2FrozenSpecRet (m : Mem) (n io subOp : BitVec 64) : BitVec 64 :=
  if readU64 m n == 16#64 then
    if subOp == 1#64 then
      if nvmeV2ValidSubmitB m n io then
        if BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 then
          0#64
        else
          0xffffffffffffff9f#64
      else
        0xffffffffffffffa1#64
    else if subOp == 2#64 then
      if nvmeV2PhaseMatchesB m n then
        if nvmeV2SfZeroB m n then 0#64 else 0xffffffffffffffa0#64
      else
        1#64
    else
      0xffffffffffffffa1#64
  else
    0xffffffffffffffa1#64

/-- Complete frozen NVMe queue v2 post-memory specification for `subOp ∈ {1, 2}`. -/
def nvmeV2FrozenSpecMem (m : Mem) (n io subOp : BitVec 64) : Mem :=
  if readU64 m n == 16#64 then
    if subOp == 1#64 then
      if nvmeV2ValidSubmitB m n io then
        if BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 then
          nvmeV2ExpectedSubmitAcceptMem m n io
        else m
      else m
    else if subOp == 2#64 then
      if nvmeV2PhaseMatchesB m n then
        nvmeV2ExpectedPollConsumeMem m n io
      else m
    else m
  else m

private def nvmeV2SlotVal (n io op arg : BitVec 64) (m : Mem) : Nat → BitVec 64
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
  | 16 => 56#64
  | 17 => 64#64
  | 18 => 96#64
  | 19 => 104#64
  | 20 => 112#64
  | 21 => 4095#64
  | 22 => 0xFFFF#64
  | 23 => 0xFFFE#64
  | 24 => 0x3C0#64
  | 25 => 0xF0#64
  | 26 => 0xffffffffffffffa1#64
  | 27 => 0xffffffffffffffa0#64
  | 28 => 0xffffffffffffff9f#64
  | 29 => 64#64
  | 30 => n + 64#64
  | 31 => 68#64
  | 32 => n + 68#64
  | 33 => 72#64
  | 34 => n + 72#64
  | 35 => 80#64
  | 36 => n + 80#64
  | 37 => 88#64
  | 38 => n + 88#64
  | 39 => 96#64
  | 40 => n + 96#64
  | 41 => 104#64
  | 42 => n + 104#64
  | 43 => 112#64
  | 44 => n + 112#64
  | 45 => 116#64
  | 46 => n + 116#64
  | 47 => 120#64
  | 48 => n + 120#64
  | 49 => 1100#64
  | 50 => n + 1100#64
  | 51 => 1102#64
  | 52 => n + 1102#64
  | 53 => readU64 m n
  | 54 => if readU64 m n == 16#64 then 1#64 else 0#64
  | 55 => 0xffffffffffffffa1#64
  -- SUBMIT slots (56..92)
  | 56 => if op == 1#64 then 1#64 else 0#64
  | 57 => readU64 m (io + 32#64)
  | 58 => readU64 m (io + 40#64)
  | 59 => readU64 m (io + 48#64)
  | 60 => readU64 m (io + 56#64)
  | 61 => readU64 m (io + 64#64)
  | 62 => readU64 m (n + 32#64)
  | 63 => if BitVec.ule (readU64 m (io + 32#64)) 2#64 then 1#64 else 0#64
  | 64 => if readU64 m (io + 40#64) == 1#64 then 1#64 else 0#64
  | 65 => readU64 m (io + 64#64) &&& 4095#64
  | 66 => if (readU64 m (io + 64#64) &&& 4095#64) == 0#64 then 1#64 else 0#64
  | 67 => if BitVec.ule 1#64 (readU64 m (io + 56#64)) then 1#64 else 0#64
  | 68 => if BitVec.ule (readU64 m (io + 56#64)) 8#64 then 1#64 else 0#64
  | 69 => if BitVec.ule (readU64 m (io + 48#64)) (readU64 m (n + 32#64)) then 1#64 else 0#64
  | 70 => readU64 m (n + 32#64) - readU64 m (io + 48#64)
  | 71 => if BitVec.ule (readU64 m (io + 56#64)) (readU64 m (n + 32#64) - readU64 m (io + 48#64)) then 1#64 else 0#64
  | 72 => if (BitVec.ule (readU64 m (io + 32#64)) 2#64 && (readU64 m (io + 40#64) == 1#64)) then 1#64 else 0#64
  | 73 => if ((BitVec.ule (readU64 m (io + 32#64)) 2#64 && (readU64 m (io + 40#64) == 1#64)) &&
              ((readU64 m (io + 64#64) &&& 4095#64) == 0#64)) then 1#64 else 0#64
  | 74 => if (((BitVec.ule (readU64 m (io + 32#64)) 2#64 && (readU64 m (io + 40#64) == 1#64)) &&
               ((readU64 m (io + 64#64) &&& 4095#64) == 0#64)) &&
              BitVec.ule 1#64 (readU64 m (io + 56#64))) then 1#64 else 0#64
  | 75 => if ((((BitVec.ule (readU64 m (io + 32#64)) 2#64 && (readU64 m (io + 40#64) == 1#64)) &&
                ((readU64 m (io + 64#64) &&& 4095#64) == 0#64)) &&
               BitVec.ule 1#64 (readU64 m (io + 56#64))) &&
              BitVec.ule (readU64 m (io + 56#64)) 8#64) then 1#64 else 0#64
  | 76 => if (((((BitVec.ule (readU64 m (io + 32#64)) 2#64 && (readU64 m (io + 40#64) == 1#64)) &&
                 ((readU64 m (io + 64#64) &&& 4095#64) == 0#64)) &&
                BitVec.ule 1#64 (readU64 m (io + 56#64))) &&
               BitVec.ule (readU64 m (io + 56#64)) 8#64) &&
              BitVec.ule (readU64 m (io + 48#64)) (readU64 m (n + 32#64))) then 1#64 else 0#64
  | 77 => if nvmeV2ValidSubmitB m n io then 1#64 else 0#64
  | 78 => readU64 m (n + 40#64)
  | 79 => readU64 m (n + 48#64)
  | 80 => readU64 m (n + 40#64) - readU64 m (n + 48#64)
  | 81 => if BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 then 1#64 else 0#64
  | 82 => readU64 m (n + 8#64)
  | 83 => readU64 m (n + 8#64) &&& 15#64
  | 84 => (readU64 m (n + 8#64) &&& 15#64) <<< 6
  | 85 => 64#64 * (readU64 m (n + 8#64) &&& 15#64)
  | 86 => readU64 m (n + 40#64) &&& 0xFFFF#64
  | 87 => (readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16
  | 88 => ((readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16) ||| readU64 m (io + 32#64)
  | 89 => readU64 m (io + 56#64) - 1#64
  | 90 => readU64 m (n + 8#64) + 1#64
  | 91 => (readU64 m (n + 8#64) + 1#64) &&& 15#64
  | 92 => readU64 m (n + 40#64) + 1#64
  -- POLL slots (93..110)
  | 93 => if op == 2#64 then 1#64 else 0#64
  | 94 => readU64 m (n + 16#64)
  | 95 => readU64 m (n + 24#64)
  | 96 => readU64 m (n + 16#64) &&& 15#64
  | 97 => (readU64 m (n + 16#64) &&& 15#64) <<< 4
  | 98 => 16#64 * (readU64 m (n + 16#64) &&& 15#64)
  | 99 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 12#64))
  | 100 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64))
  | 101 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) &&& 1#64
  | 102 => if nvmeV2PhaseMatchesB m n then 1#64 else 0#64
  | 103 => readU64 m (n + 16#64) + 1#64
  | 104 => (readU64 m (n + 16#64) + 1#64) &&& 15#64
  | 105 => if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64
  | 106 => readU64 m (n + 24#64) ^^^ (if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64)
  | 107 => readU64 m (n + 48#64)
  | 108 => readU64 m (n + 48#64) + 1#64
  | 109 => BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) &&& 0xFFFE#64
  | 110 => if nvmeV2SfZeroB m n then 1#64 else 0#64
  | _ => 0#64

private def swSnd : StoreWorldStmt → StoreWorldStmt
  | .pair _ b => b
  | _ => .nop

private def swThen : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ t _ => t
  | _ => .nop

private def swElse : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ _ e => e
  | _ => .nop

private def c3If54 : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swSnd (swSnd (swSnd childProg_3.body)))))

private def c3DispatchBody : StoreWorldStmt :=
  swThen c3If54

private theorem eval_c3_prefix (n io op arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 56 (nvmeV2SlotVal n io op arg m) env →
      evalSWRet [] 55 [c3If54] env { mem := m } = rhs) :
    evalStoreWorldProg childProg_3 [] n io op arg m = rhs := by
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [childProg_3, flattenSW, flattenSWGo]
  have ha : EnvAgreeBelow 4 (nvmeV2SlotVal n io op arg m) (initSlotEnv n io op arg) := by
    intro k hk; match k with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  sw_const 5 ha; sw_const 6 ha; sw_const 7 ha; sw_const 8 ha; sw_const 9 ha
  sw_const 10 ha; sw_const 11 ha; sw_const 12 ha; sw_const 13 ha; sw_const 14 ha
  sw_const 15 ha; sw_const 16 ha; sw_const 17 ha; sw_const 18 ha; sw_const 19 ha
  sw_const 20 ha; sw_const 21 ha; sw_const 22 ha; sw_const 23 ha; sw_const 24 ha
  sw_const 25 ha; sw_const 26 ha; sw_const 27 ha; sw_const 28 ha; sw_const 29 ha
  sw_const 30 ha; sw_binop 31 ha; sw_const 32 ha; sw_binop 33 ha
  sw_const 34 ha; sw_binop 35 ha; sw_const 36 ha; sw_binop 37 ha
  sw_const 38 ha; sw_binop 39 ha; sw_const 40 ha; sw_binop 41 ha
  sw_const 42 ha; sw_binop 43 ha; sw_const 44 ha; sw_binop 45 ha
  sw_const 46 ha; sw_binop 47 ha; sw_const 48 ha; sw_binop 49 ha
  sw_const 50 ha; sw_binop 51 ha; sw_const 52 ha; sw_binop 53 ha
  sw_load64_by 54 ha => simp only [nvmeV2SlotVal, BitVec.add_zero]
  sw_binop 55 ha
  sw_copy 56 26 ha
  exact hcont _ ha

theorem child3_bad_qsize_exact (n io op arg : BitVec 64) (m : Mem)
    (hq : ¬ NvmeV2Qsize16 m n) :
    evalStoreWorldProg childProg_3 [] n io op arg m = (0xffffffffffffffa1#64, m) := by
  apply eval_c3_prefix n io op arg m (0xffffffffffffffa1#64, m)
  intro _ ha
  dsimp only [c3If54, swSnd, childProg_3]
  have hfalse : (nvmeV2SlotVal n io op arg m 54 != 0#64) = false := by
    simp only [nvmeV2SlotVal, beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]; decide
  sw_if_f_by ha => exact hfalse
  dsimp only [flattenSWGo]
  exact agree_nop_ret_done ha (by decide)

private def c3SubmitIf77 : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swSnd (swSnd (swThen (swSnd c3DispatchBody))))))

private theorem eval_c3_submit_to_if77 (n io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : NvmeV2Qsize16 m n)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 78 (nvmeV2SlotVal n io 1#64 arg m) env →
      evalSWRet [] 55 [c3SubmitIf77] env { mem := m } = rhs) :
    evalStoreWorldProg childProg_3 [] n io 1#64 arg m = rhs := by
  apply eval_c3_prefix n io 1#64 arg m rhs
  intro _ ha
  dsimp only [c3If54, swSnd, childProg_3]
  have hqTrue : (nvmeV2SlotVal n io 1#64 arg m 54 != 0#64) = true := by
    unfold NvmeV2Qsize16 at hq
    simp only [nvmeV2SlotVal, hq, beq_self_eq_true, ↓reduceIte]; decide
  sw_if_t_by ha => exact hqTrue
  dsimp only [flattenSWGo]
  sw_binop 57 ha
  sw_if_t ha
  dsimp only [flattenSWGo]
  sw_load64 58 ha; sw_load64 59 ha; sw_load64 60 ha; sw_load64 61 ha; sw_load64 62 ha
  sw_load64 63 ha
  sw_binop 64 ha; sw_binop 65 ha; sw_binop 66 ha; sw_binop 67 ha
  sw_binop 68 ha; sw_binop 69 ha; sw_binop 70 ha; sw_binop 71 ha; sw_binop 72 ha
  sw_binop_by 73 ha => exact (bv01_and_eq _ _).symm
  sw_binop_by 74 ha => exact (bv01_and_eq _ _).symm
  sw_binop_by 75 ha => exact (bv01_and_eq _ _).symm
  sw_binop_by 76 ha => exact (bv01_and_eq _ _).symm
  sw_binop_by 77 ha => exact (bv01_and_eq _ _).symm
  sw_binop_by 78 ha => exact (bv01_and_eq _ _).symm
  exact hcont _ ha

theorem child3_submit_bad_cmd_exact (n io arg : BitVec 64) (m : Mem)
    (hq : NvmeV2Qsize16 m n) (hbad : ¬ NvmeV2ValidSubmit m n io) :
    evalStoreWorldProg childProg_3 [] n io 1#64 arg m = (0xffffffffffffffa1#64, m) := by
  apply eval_c3_submit_to_if77 n io arg m (0xffffffffffffffa1#64, m) hq
  intro _ ha
  dsimp only [c3SubmitIf77, c3DispatchBody, c3If54, swSnd, swThen, childProg_3]
  have hf : nvmeV2ValidSubmitB m n io = false :=
    Bool.eq_false_iff.mpr (fun ht => hbad ((nvmeV2ValidSubmitB_iff m n io).mp ht))
  sw_if_f_by ha => simp only [nvmeV2SlotVal, hf, Bool.false_eq_true, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  exact agree_copy_ret_done ha (by decide)

private def c3SubmitIf81 : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swThen c3SubmitIf77)))

private theorem eval_c3_submit_to_if81 (n io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : NvmeV2Qsize16 m n) (hv : NvmeV2ValidSubmit m n io)
    (hcont : ∀ env : SlotEnv, EnvAgreeBelow 82 (nvmeV2SlotVal n io 1#64 arg m) env →
      evalSWRet [] 55 [c3SubmitIf81] env { mem := m } = rhs) :
    evalStoreWorldProg childProg_3 [] n io 1#64 arg m = rhs := by
  apply eval_c3_submit_to_if77 n io arg m rhs hq
  intro _ ha
  dsimp only [c3SubmitIf77, c3DispatchBody, c3If54, swSnd, swThen, childProg_3]
  have ht : nvmeV2ValidSubmitB m n io = true := (nvmeV2ValidSubmitB_iff m n io).mpr hv
  sw_if_t_by ha => simp only [nvmeV2SlotVal, ht, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  sw_load64 79 ha; sw_load64 80 ha; sw_binop 81 ha; sw_binop 82 ha
  exact hcont _ ha

theorem child3_submit_full_exact (n io arg : BitVec 64) (m : Mem)
    (hq : NvmeV2Qsize16 m n) (hv : NvmeV2ValidSubmit m n io) (hfull : NvmeV2Full m n) :
    evalStoreWorldProg childProg_3 [] n io 1#64 arg m = (0xffffffffffffff9f#64, m) := by
  apply eval_c3_submit_to_if81 n io arg m (0xffffffffffffff9f#64, m) hq hv
  intro _ ha
  dsimp only [c3SubmitIf81, c3SubmitIf77, c3DispatchBody, c3If54, swSnd, swThen, childProg_3]
  have hult : BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 = false := by
    unfold NvmeV2Full at hfull
    simp only [BitVec.ult, decide_eq_false_iff_not]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    omega
  sw_if_f_by ha => simp only [nvmeV2SlotVal, hult, Bool.false_eq_true, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  exact agree_copy_ret_done ha (by decide)

theorem child3_submit_accept_exact (n io arg : BitVec 64) (m : Mem)
    (hq : NvmeV2Qsize16 m n) (hv : NvmeV2ValidSubmit m n io) (hnotfull : ¬ NvmeV2Full m n) :
    evalStoreWorldProg childProg_3 [] n io 1#64 arg m =
      (0#64, nvmeV2ExpectedSubmitAcceptMem m n io) := by
  apply eval_c3_submit_to_if81 n io arg m (0#64, nvmeV2ExpectedSubmitAcceptMem m n io) hq hv
  intro _ ha
  dsimp only [c3SubmitIf81, c3SubmitIf77, c3DispatchBody, c3If54, swSnd, swThen, childProg_3]
  have hult : BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 = true := by
    unfold NvmeV2Full at hnotfull
    simp only [BitVec.ult, decide_eq_true_eq]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    omega
  sw_if_t_by ha => simp only [nvmeV2SlotVal, hult, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  sw_load64 83 ha
  sw_binop 84 ha
  sw_binop 85 ha
  sw_binop_by 86 ha =>
    simp only [nvmeV2SlotVal, evalScalarBinOp]
    exact (bv64_sq_off_eq (readU64 m (n + 8#64))).symm
  sw_binop 87 ha
  sw_binop 88 ha
  sw_binop 89 ha
  sw_binop 90 ha
  sw_store32 ha
  sw_store32_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 4#64 68#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store64_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 8#64 72#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store64_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 16#64 80#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store64_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 24#64 88#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store64_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 32#64 96#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store64_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 40#64 104#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store32_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 48#64 112#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store32_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 52#64 116#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_store64_by ha =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 64#64 56#64 120#64 (64#64 * (readU64 m (n + 8#64) &&& 15#64))]
  sw_binop 91 ha
  sw_binop 92 ha
  sw_store64 ha
  sw_binop 93 ha
  sw_store64 ha
  sw_store64 ha
  sw_store64 ha
  exact agree_copy_ret_done ha (by decide)

private def c3PollIf102 : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swSnd (swThen (swSnd (swElse (swSnd c3DispatchBody)))))))

private theorem eval_c3_poll_to_if102 (n io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : NvmeV2Qsize16 m n)
    (hcont : ∀ env : SlotEnv, EnvAgreeSplit 57 93 103 (nvmeV2SlotVal n io 2#64 arg m) env →
      evalSWRet [] 55 [c3PollIf102] env { mem := m } = rhs) :
    evalStoreWorldProg childProg_3 [] n io 2#64 arg m = rhs := by
  apply eval_c3_prefix n io 2#64 arg m rhs
  intro _ ha
  dsimp only [c3If54, swSnd, childProg_3]
  have hqTrue : (nvmeV2SlotVal n io 2#64 arg m 54 != 0#64) = true := by
    unfold NvmeV2Qsize16 at hq
    simp only [nvmeV2SlotVal, hq, beq_self_eq_true, ↓reduceIte]; decide
  sw_if_t_by ha => exact hqTrue
  dsimp only [flattenSWGo]
  sw_binop 57 ha
  sw_if_f ha
  dsimp only [flattenSWGo]
  have hp := envAgreeBelow_to_split (base := 93) ha
  sp_binop 94 hp
  sp_if_t hp
  dsimp only [flattenSWGo]
  sp_load64 95 hp
  sp_load64 96 hp
  sp_binop 97 hp
  sp_binop 98 hp
  sp_binop_by 99 hp =>
    simp only [nvmeV2SlotVal, evalScalarBinOp]
    exact (bv64_cq_off_eq (readU64 m (n + 16#64))).symm
  sp_load16_by 100 hp =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 1088#64 12#64 1100#64 (16#64 * (readU64 m (n + 16#64) &&& 15#64))]
  sp_load16_by 101 hp =>
    simp only [nvmeV2SlotVal]
    rw [bv64_addr_shift n 1088#64 14#64 1102#64 (16#64 * (readU64 m (n + 16#64) &&& 15#64))]
  sp_binop 102 hp
  sp_binop 103 hp
  exact hcont _ hp

theorem child3_poll_stale_cqe_exact (n io arg : BitVec 64) (m : Mem)
    (hq : NvmeV2Qsize16 m n) (hstale : ¬ NvmeV2PhaseMatches m n) :
    evalStoreWorldProg childProg_3 [] n io 2#64 arg m = (1#64, m) := by
  apply eval_c3_poll_to_if102 n io arg m (1#64, m) hq
  intro _ hp
  dsimp only [c3PollIf102, c3DispatchBody, c3If54, swSnd, swThen, swElse, childProg_3]
  have hf : nvmeV2PhaseMatchesB m n = false := by
    unfold nvmeV2PhaseMatchesB
    exact beq_false_of_ne hstale
  sp_if_f_by hp => simp only [nvmeV2SlotVal, hf, Bool.false_eq_true, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  exact split_copy_ret_done hp (by decide)

private def c3PollIf110 : StoreWorldStmt :=
  swSnd (swSnd (swSnd (swSnd (swThen c3PollIf102))))

private theorem eval_c3_poll_consume_to_if110 (n io arg : BitVec 64) (m : Mem) (rhs : BitVec 64 × Mem)
    (hq : NvmeV2Qsize16 m n) (hpm : NvmeV2PhaseMatches m n)
    (hcont : ∀ env : SlotEnv, EnvAgreeSplit 57 93 111 (nvmeV2SlotVal n io 2#64 arg m) env →
      evalSWRet [] 55 [c3PollIf110] env { mem := nvmeV2ExpectedPollConsumeMem m n io } = rhs) :
    evalStoreWorldProg childProg_3 [] n io 2#64 arg m = rhs := by
  apply eval_c3_poll_to_if102 n io arg m rhs hq
  intro _ hp
  dsimp only [c3PollIf102, c3DispatchBody, c3If54, swSnd, swThen, swElse, childProg_3]
  have ht : nvmeV2PhaseMatchesB m n = true := by
    unfold nvmeV2PhaseMatchesB
    exact beq_iff_eq.mpr hpm
  sp_if_t_by hp => simp only [nvmeV2SlotVal, ht, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  sp_binop 104 hp
  sp_binop 105 hp
  sp_binop 106 hp
  sp_binop 107 hp
  sp_store64 hp
  sp_store64 hp
  sp_load64_by 108 hp =>
    simp only [nvmeV2SlotVal]
    rw [readU64_writeU64_add_disjoint _ n 24 48 _ (by omega) (by omega)]
    rw [readU64_writeU64_add_disjoint _ n 16 48 _ (by omega) (by omega)]
  sp_binop 109 hp
  sp_store64 hp
  sp_store64 hp
  sp_store64 hp
  sp_store64 hp
  sp_binop 110 hp
  sp_binop 111 hp
  exact hcont _ hp

theorem child3_poll_error_cqe_exact (n io arg : BitVec 64) (m : Mem)
    (hq : NvmeV2Qsize16 m n) (hpm : NvmeV2PhaseMatches m n) (herr : NvmeV2ErrorStatus m n) :
    evalStoreWorldProg childProg_3 [] n io 2#64 arg m =
      (0xffffffffffffffa0#64, nvmeV2ExpectedPollConsumeMem m n io) := by
  apply eval_c3_poll_consume_to_if110 n io arg m (0xffffffffffffffa0#64, nvmeV2ExpectedPollConsumeMem m n io) hq hpm
  intro _ hp
  dsimp only [c3PollIf110, c3PollIf102, c3DispatchBody, c3If54, swSnd, swThen, swElse, childProg_3]
  have hf : nvmeV2SfZeroB m n = false := by
    unfold nvmeV2SfZeroB; exact beq_false_of_ne herr
  sp_if_f_by hp => simp only [nvmeV2SlotVal, hf, Bool.false_eq_true, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  exact split_copy_ret_done hp (by decide)

theorem child3_poll_ok_cqe_exact (n io arg : BitVec 64) (m : Mem)
    (hq : NvmeV2Qsize16 m n) (hpm : NvmeV2PhaseMatches m n) (hok : ¬ NvmeV2ErrorStatus m n) :
    evalStoreWorldProg childProg_3 [] n io 2#64 arg m =
      (0#64, nvmeV2ExpectedPollConsumeMem m n io) := by
  apply eval_c3_poll_consume_to_if110 n io arg m (0#64, nvmeV2ExpectedPollConsumeMem m n io) hq hpm
  intro _ hp
  dsimp only [c3PollIf110, c3PollIf102, c3DispatchBody, c3If54, swSnd, swThen, swElse, childProg_3]
  have ht : nvmeV2SfZeroB m n = true := by
    unfold nvmeV2SfZeroB; exact beq_iff_eq.mpr (Classical.byContradiction hok)
  sp_if_t_by hp => simp only [nvmeV2SlotVal, ht, ↓reduceIte]; decide
  dsimp only [flattenSWGo]
  exact split_copy_ret_done hp (by decide)

/-- Unified frozen-spec equivalence for concrete `childProg_3` (`os_nvme_queue_v2_exec`) covering
ALL 6 frozen queue cases (`submit_bad_cmd`, `submit_full`, `submit_accept`, `poll_stale_cqe`,
`poll_error_cqe`, `poll_ok_cqe`, plus `bad_qsize`) unconditionally! -/
theorem child3_matches_frozen_spec (m : Mem) (n io subOp permit : BitVec 64)
    (hsub : subOp = 1#64 ∨ subOp = 2#64) :
    evalStoreWorldProg childProg_3 [] n io subOp permit m =
      (nvmeV2FrozenSpecRet m n io subOp, nvmeV2FrozenSpecMem m n io subOp) := by
  by_cases hq : NvmeV2Qsize16 m n
  · have hqB : (readU64 m n == 16#64) = true := beq_iff_eq.mpr hq
    rcases hsub with rfl | rfl
    · by_cases hv : NvmeV2ValidSubmit m n io
      · have hvB : nvmeV2ValidSubmitB m n io = true := (nvmeV2ValidSubmitB_iff m n io).mpr hv
        by_cases hfull : NvmeV2Full m n
        · have hult : BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 = false := by
            unfold NvmeV2Full at hfull; simp only [BitVec.ult, decide_eq_false_iff_not]
            have h16 : (16#64 : BitVec 64).toNat = 16 := rfl; omega
          rw [child3_submit_full_exact n io permit m hq hv hfull]
          simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, hvB, hult, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        · have hult : BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64 = true := by
            unfold NvmeV2Full at hfull; simp only [BitVec.ult, decide_eq_true_eq]
            have h16 : (16#64 : BitVec 64).toNat = 16 := rfl; omega
          rw [child3_submit_accept_exact n io permit m hq hv hfull]
          simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, hvB, hult, beq_self_eq_true, ↓reduceIte]
      · have hvB : nvmeV2ValidSubmitB m n io = false :=
          Bool.eq_false_iff.mpr (fun ht => hv ((nvmeV2ValidSubmitB_iff m n io).mp ht))
        rw [child3_submit_bad_cmd_exact n io permit m hq hv]
        simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, hvB, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · by_cases hpm : NvmeV2PhaseMatches m n
      · have hpmB : nvmeV2PhaseMatchesB m n = true := beq_iff_eq.mpr hpm
        by_cases herr : NvmeV2ErrorStatus m n
        · have hsfB : nvmeV2SfZeroB m n = false := beq_false_of_ne herr
          rw [child3_poll_error_cqe_exact n io permit m hq hpm herr]
          simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, hpmB, hsfB,
            show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        · have hsfB : nvmeV2SfZeroB m n = true := beq_iff_eq.mpr (Classical.byContradiction herr)
          rw [child3_poll_ok_cqe_exact n io permit m hq hpm herr]
          simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, hpmB, hsfB,
            show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      · have hpmB : nvmeV2PhaseMatchesB m n = false := beq_false_of_ne hpm
        rw [child3_poll_stale_cqe_exact n io permit m hq hpm]
        simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, hpmB,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · have hqB : (readU64 m n == 16#64) = false := beq_false_of_ne hq
    rw [child3_bad_qsize_exact n io subOp permit m hq]
    simp only [nvmeV2FrozenSpecRet, nvmeV2FrozenSpecMem, hqB, Bool.false_eq_true, ↓reduceIte]


/-! ### Part 3C: Root Validation, Static Stack `1,112`, Safety & `EntryOK` on Concrete `realComposedCallees` -/

private theorem realBootInit_stack_eq : realBootInitCallee.contract.calleeStackBytes = 136 := by
  simp only [realBootInitCallee, realBootInitSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child0_stack_eq
private theorem realCapArena_stack_eq : realCapArenaCallee.contract.calleeStackBytes = 728 := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child1_stack_eq
private theorem realGpuAuth_stack_eq  : realGpuAuthCallee.contract.calleeStackBytes  = 952 := by
  simp only [realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child2_stack_eq
private theorem realNvmeQueue_stack_eq : realNvmeQueueCallee.contract.calleeStackBytes = 904 := by
  simp only [realNvmeQueueCallee, realNvmeQueueSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child3_stack_eq

private theorem realCapArena_specRet_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realCapArenaCallee.contract.specRet a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).1 := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem realCapArena_specMem_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realCapArenaCallee.contract.specMem a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).2 := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem realNvmeQueue_specRet_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realNvmeQueueCallee.contract.specRet a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_3 [] a0 a1 a2 a3 m).1 := by
  simp only [realNvmeQueueCallee, realNvmeQueueSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem realNvmeQueue_specMem_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realNvmeQueueCallee.contract.specMem a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_3 [] a0 a1 a2 a3 m).2 := by
  simp only [realNvmeQueueCallee, realNvmeQueueSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem realLinkTable_get1 :
    (realComposedCallees.map RALinkedCallee.toLinkEntry)[1]? =
    some realCapArenaCallee.toLinkEntry := rfl

private theorem realLinkTable_get3 :
    (realComposedCallees.map RALinkedCallee.toLinkEntry)[3]? =
    some realNvmeQueueCallee.toLinkEntry := rfl

private theorem realCapArena_linkEntry_specRet (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realCapArenaCallee.toLinkEntry.contract.specRet a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).1 :=
  realCapArena_specRet_eq a0 a1 a2 a3 m

private theorem realCapArena_linkEntry_specMem (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realCapArenaCallee.toLinkEntry.contract.specMem a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).2 :=
  realCapArena_specMem_eq a0 a1 a2 a3 m

private theorem realNvmeQueue_linkEntry_specRet (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realNvmeQueueCallee.toLinkEntry.contract.specRet a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_3 [] a0 a1 a2 a3 m).1 :=
  realNvmeQueue_specRet_eq a0 a1 a2 a3 m

private theorem realNvmeQueue_linkEntry_specMem (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realNvmeQueueCallee.toLinkEntry.contract.specMem a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_3 [] a0 a1 a2 a3 m).2 :=
  realNvmeQueue_specMem_eq a0 a1 a2 a3 m

/-- Closed metadata-only table used strictly to run the reflective `rfl` validators once on a
computable term, then transferred to the REAL `realComposedCallees` via exact metadata congruence. -/
private def mkMetaCallee (targetOff stackBytes : Nat) (fnHash : String)
    (bytesChunks : List (List UInt8)) : RALinkedCallee where
  targetOff := targetOff
  contract := {
    fnHash := fnHash
    arity := 4
    precond := fun _ _ _ _ _ _ _ => True
    specRet := fun _ _ _ _ _ => 0#64
    specMem := fun _ _ _ _ m => m
    calleeStackBytes := stackBytes
    calleeFuel := fun _ => 0
    entryPre := none
    readOnly := false
  }
  calleeBytes := bytesChunks.flatten
  execFn := fun _ _ _ _ => none
  peakStackFn := fun _ _ _ _ => none

private def metaCallees : List RALinkedCallee := [
  mkMetaCallee 2976  136 hashBootInit    childBytesChunks_0,
  mkMetaCallee 3552  728 hashCapArena    childBytesChunks_1,
  mkMetaCallee 6640  952 hashGpuAuth     childBytesChunks_2,
  mkMetaCallee 10720 904 hashNvmeQueueV2 childBytesChunks_3
]

private theorem osStepRootNvmeAuth_validated_meta :
    validateRALinked osStepRootNvmeAuthProg osStepRootNvmeAuthPlan metaCallees
      osStepRootNvmeAuthImageChunks = true := rfl

private theorem osStepRootNvmeAuth_safe_meta :
    checkStoreWorldSafeWithCallees osStepRootNvmeAuthProg
      (metaCallees.map RALinkedCallee.toLinkEntry)
      osStepRootNvmeAuthEntryPre osStepRootNvmeAuthSWPreMap = true := rfl

private theorem osStepRootNvmeAuth_static_stack_meta :
    raStaticStackBound osStepRootNvmeAuthPlan osStepRootNvmeAuthProg
      (metaCallees.map RALinkedCallee.toLinkEntry) = 1112 := rfl

private def LinkEntryMetaEq (e1 e2 : LinkEntry) : Prop :=
  e1.targetOff = e2.targetOff ∧
  e1.contract.fnHash = e2.contract.fnHash ∧
  e1.contract.arity = e2.contract.arity ∧
  e1.contract.calleeStackBytes = e2.contract.calleeStackBytes ∧
  e1.contract.entryPre = e2.contract.entryPre

private def LinkTableMetaEq (lt1 lt2 : List LinkEntry) : Prop :=
  ∀ i : Nat,
    match lt1[i]?, lt2[i]? with
    | some e1, some e2 => LinkEntryMetaEq e1 e2
    | none, none => True
    | _, _ => False

private theorem linkTargetsDistinctAux_congr :
    ∀ (l1 l2 : List LinkEntry) (seen : List Nat),
      (l1.map (fun e => (e.targetOff, e.contract.arity)) =
       l2.map (fun e => (e.targetOff, e.contract.arity))) →
      X86_64CallLinkSem.linkTargetsDistinctAux l1 seen =
      X86_64CallLinkSem.linkTargetsDistinctAux l2 seen
  | [], [], _, _ => rfl
  | a :: as, b :: bs, seen, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht, ha⟩, hrest⟩
    simp only [X86_64CallLinkSem.linkTargetsDistinctAux, ht, ha]
    rw [linkTargetsDistinctAux_congr as bs (b.targetOff :: seen) hrest]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h

private theorem validatePlacedCallees_congr :
    ∀ (l1 l2 : List RALinkedCallee) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      (l1.map (fun lc => (lc.targetOff, lc.calleeBytes)) =
       l2.map (fun lc => (lc.targetOff, lc.calleeBytes))) →
      validatePlacedCallees l1 cur rest pc = validatePlacedCallees l2 cur rest pc
  | [], [], _, _, _, _ => rfl
  | a :: as, b :: bs, cur, rest, pc, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht, hb⟩, hrest⟩
    simp only [validatePlacedCallees, ht, hb]
    split
    · cases X86_64CallLinkSem.consumePadBytesAt (b.targetOff - pc) cur rest pc with
      | err => rfl
      | ok c1 r1 pc1 =>
        dsimp only
        cases X86_64CallLinkSem.consumeBytesFastPc b.calleeBytes c1 r1 pc1 with
        | err => rfl
        | ok c2 r2 pc2 =>
          dsimp only
          exact validatePlacedCallees_congr as bs c2 r2 pc2 hrest
    · rfl
  | _ :: _, [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, h => by simp at h

private theorem validateRALinkedStmt_congr_meta (plan : RALinkedPlan)
    {lt1 lt2 : List LinkEntry} (hmeta : LinkTableMetaEq lt1 lt2) :
    ∀ (stmt : StoreWorldStmt) (cur : List UInt8) (rest : List (List UInt8))
      (pc : Nat) (valid : List Nat),
      validateRALinkedStmt plan lt1 stmt cur rest pc valid =
      validateRALinkedStmt plan lt2 stmt cur rest pc valid := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro _ _ _ _; rfl
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro cur rest pc valid
    have hm := hmeta cIdx
    simp only [validateRALinkedStmt]
    cases h1 : lt1[cIdx]? with
    | none =>
      cases h2 : lt2[cIdx]? with
      | none => rfl
      | some e2 => rw [h1, h2] at hm; exact False.elim hm
    | some e1 =>
      cases h2 : lt2[cIdx]? with
      | none => rw [h1, h2] at hm; exact False.elim hm
      | some e2 =>
        rw [h1, h2] at hm
        rcases hm with ⟨ht, hh, ha, _, _⟩
        cases plan.loc? dst with
        | none => rfl
        | some locD => dsimp only; rw [ht, hh, ha]
  | ifNz cond t e iht ihe =>
    intro cur rest pc valid
    simp only [validateRALinkedStmt]
    split
    · cases plan.loc? cond with
      | none => rfl
      | some locC =>
        dsimp only
        cases consumeLinkedInsts (raTestInsts locC) cur rest pc with
        | err => rfl
        | ok c1 r1 pc1 =>
          dsimp only
          cases X86_64CallLinkSem.consumeBytesAt [0x0f, 0x84] c1 r1 pc1 with
          | err => rfl
          | ok c2 r2 pc2 =>
            dsimp only
            cases readRel32At c2 r2 pc2 with
            | err => rfl
            | ok c3 r3 pc3 relElse =>
              dsimp only
              rw [iht c3 r3 pc3 valid]
              cases validateRALinkedStmt plan lt2 t c3 r3 pc3 valid with
              | err => rfl
              | ok c4 r4 pc4 vt =>
                dsimp only
                cases X86_64CallLinkSem.consumeBytesAt [0xe9] c4 r4 pc4 with
                | err => rfl
                | ok c5 r5 pc5 =>
                  dsimp only
                  cases readRel32At c5 r5 pc5 with
                  | err => rfl
                  | ok c6 r6 pc6 relJoin =>
                    dsimp only
                    split
                    · rw [ihe c6 r6 pc6 valid]
                    · rfl
    · rfl
  | forLoop countSlot iterSlot body ihb =>
    intro cur rest pc valid
    simp only [validateRALinkedStmt]
    split
    · cases plan.loc? countSlot with
      | none => rfl
      | some locCnt =>
        cases plan.loc? iterSlot with
        | none => rfl
        | some locIter =>
          cases locIter with
          | const _ => rfl
          | reg rIter =>
            dsimp only
            cases consumeLinkedInsts [.base (.xorSelf32 rIter)] cur rest pc with
            | err => rfl
            | ok c1 r1 pc1 =>
              dsimp only
              split
              · cases consumeLinkedInsts (loadLocToRegInsts .rax (.reg rIter) ++ loadLocToRegInsts .rcx locCnt ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pc1 with
                | err => rfl
                | ok c2 r2 pc2 =>
                  dsimp only
                  cases X86_64CallLinkSem.consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rfl
                  | ok c3 r3 pc3 =>
                    dsimp only
                    cases readRel32At c3 r3 pc3 with
                    | err => rfl
                    | ok c4 r4 pc4 relExit =>
                      dsimp only
                      rw [ihb c4 r4 pc4 _]
              · rfl
          | spill dIter =>
            dsimp only
            cases consumeLinkedInsts [.base (.xorSelf32 .rax), storeSpillInst dIter .rax] cur rest pc with
            | err => rfl
            | ok c1 r1 pc1 =>
              dsimp only
              split
              · cases consumeLinkedInsts (loadLocToRegInsts .rax (.spill dIter) ++ loadLocToRegInsts .rcx locCnt ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pc1 with
                | err => rfl
                | ok c2 r2 pc2 =>
                  dsimp only
                  cases X86_64CallLinkSem.consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rfl
                  | ok c3 r3 pc3 =>
                    dsimp only
                    cases readRel32At c3 r3 pc3 with
                    | err => rfl
                    | ok c4 r4 pc4 relExit =>
                      dsimp only
                      rw [ihb c4 r4 pc4 _]
              · rfl
    · rfl
  | pair s1 s2 ih1 ih2 =>
    intro cur rest pc valid
    simp only [validateRALinkedStmt]
    rw [ih1 cur rest pc valid]
    cases validateRALinkedStmt plan lt2 s1 cur rest pc valid with
    | err => rfl
    | ok c1 r1 pc1 v1 =>
      dsimp only
      exact ih2 c1 r1 pc1 v1

private theorem checkSWStmtSafe_congr_meta (numSlots : Nat) (pre : StoreWorldEntryPre)
    (swPreMap : List (Nat × StoreWorldEntryPre))
    {lt1 lt2 : List LinkEntry} (hmeta : LinkTableMetaEq lt1 lt2) :
    ∀ (stmt : StoreWorldStmt) (st : X86_64StoreWorldSem.SWAbsState),
      X86_64StoreWorldSem.checkSWStmtSafe numSlots lt1 pre stmt st swPreMap =
      X86_64StoreWorldSem.checkSWStmtSafe numSlots lt2 pre stmt st swPreMap := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro _; rfl
  | call dst cIdx cHash args =>
    intro st
    have hm := hmeta cIdx
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · cases h1 : lt1[cIdx]? with
      | none =>
        cases h2 : lt2[cIdx]? with
        | none => rfl
        | some e2 => rw [h1, h2] at hm; exact False.elim hm
      | some e1 =>
        cases h2 : lt2[cIdx]? with
        | none => rw [h1, h2] at hm; exact False.elim hm
        | some e2 =>
          rw [h1, h2] at hm
          rcases hm with ⟨_, _, ha, _, hep⟩
          dsimp only; rw [hep, ha]
    · rfl
  | callSW dst cIdx cHash args =>
    intro st
    have hm := hmeta cIdx
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · cases h1 : lt1[cIdx]? with
      | none =>
        cases h2 : lt2[cIdx]? with
        | none => rfl
        | some e2 => rw [h1, h2] at hm; exact False.elim hm
      | some e1 =>
        cases h2 : lt2[cIdx]? with
        | none => rw [h1, h2] at hm; exact False.elim hm
        | some e2 =>
          rw [h1, h2] at hm
          rcases hm with ⟨_, _, ha, _, _⟩
          cases swPreMap.lookup cIdx with
          | none => rfl
          | some cpre => dsimp only; rw [ha]
    · rfl
  | ifNz cond t e iht ihe =>
    intro st
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · rw [iht, ihe]
    · rfl
  | forLoop countSlot iterSlot body ihb =>
    intro st
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · cases X86_64StoreWorldSem.getSWUpperBound st countSlot with
      | none => rfl
      | some cntHi =>
        dsimp only
        split
        · rfl
        · rw [ihb]
    · rfl
  | pair s1 s2 ih1 ih2 =>
    intro st
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    rw [ih1]
    cases X86_64StoreWorldSem.checkSWStmtSafe numSlots lt2 pre s1 st swPreMap with
    | none => rfl
    | some st1 =>
      dsimp only
      exact ih2 st1

private theorem raMaxCalleeCallStack_congr_meta
    {lt1 lt2 : List LinkEntry} (hmeta : LinkTableMetaEq lt1 lt2) :
    ∀ (stmt : StoreWorldStmt),
      raMaxCalleeCallStack lt1 stmt = raMaxCalleeCallStack lt2 stmt := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _ => rfl
  | call _ cIdx _ _ | callSW _ cIdx _ _ =>
    have hm := hmeta cIdx
    simp only [raMaxCalleeCallStack]
    cases h1 : lt1[cIdx]? with
    | none =>
      cases h2 : lt2[cIdx]? with
      | none => rfl
      | some e2 => rw [h1, h2] at hm; exact False.elim hm
    | some e1 =>
      cases h2 : lt2[cIdx]? with
      | none => rw [h1, h2] at hm; exact False.elim hm
      | some e2 =>
        rw [h1, h2] at hm
        rcases hm with ⟨_, _, _, hs, _⟩
        dsimp only; rw [hs]
  | ifNz _ _ _ iht ihe => simp only [raMaxCalleeCallStack, iht, ihe]
  | forLoop _ _ _ ihb => simp only [raMaxCalleeCallStack, ihb]
  | pair _ _ ih1 ih2 => simp only [raMaxCalleeCallStack, ih1, ih2]

private theorem validateRALinked_congr_meta
    (prog : StoreWorldProg) (plan : RALinkedPlan)
    {cs1 cs2 : List RALinkedCallee} (imageChunks : List (List UInt8))
    (hmeta : LinkTableMetaEq (cs1.map RALinkedCallee.toLinkEntry) (cs2.map RALinkedCallee.toLinkEntry))
    (htgtAr : (cs1.map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)) =
              (cs2.map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)))
    (hbytes : cs1.map (fun lc => (lc.targetOff, lc.calleeBytes)) =
              cs2.map (fun lc => (lc.targetOff, lc.calleeBytes))) :
    validateRALinked prog plan cs1 imageChunks = validateRALinked prog plan cs2 imageChunks := by
  unfold validateRALinked
  dsimp only
  have hltWf : linkTableWellFormed (cs1.map RALinkedCallee.toLinkEntry) =
      linkTableWellFormed (cs2.map RALinkedCallee.toLinkEntry) :=
    linkTargetsDistinctAux_congr _ _ [] htgtAr
  rw [hltWf]
  split
  · cases consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with
    | err => rfl
    | ok c1 r1 pc1 =>
      dsimp only
      cases validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] with
      | err => rfl
      | ok c2 r2 pc2 valid0 =>
        dsimp only
        rw [validateRALinkedStmt_congr_meta plan hmeta prog.body c2 r2 pc2 valid0]
        cases validateRALinkedStmt plan (cs2.map RALinkedCallee.toLinkEntry) prog.body c2 r2 pc2 valid0 with
        | err => rfl
        | ok c3 r3 pc3 validEnd =>
          dsimp only
          split
          · cases plan.loc? prog.retSlot with
            | none => rfl
            | some retLoc =>
              dsimp only
              cases consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3 r3 pc3 with
              | err => rfl
              | ok c4 r4 pc4 =>
                dsimp only
                exact validatePlacedCallees_congr cs1 cs2 c4 r4 pc4 hbytes
          · rfl
  · rfl

private theorem realComposedCallees_metaEq :
    LinkTableMetaEq
      (realComposedCallees.map RALinkedCallee.toLinkEntry)
      (metaCallees.map RALinkedCallee.toLinkEntry) := by
  intro i
  rcases i with _ | _ | _ | _ | k
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkMetaCallee, realBootInitCallee, realBootInitSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract]
    · simp only [mkMetaCallee, realBootInitCallee, realBootInitSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · simp only [mkMetaCallee, realBootInitCallee, realBootInitSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · exact realBootInit_stack_eq
    · simp only [mkMetaCallee, realBootInitCallee, realBootInitSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkMetaCallee, realCapArenaCallee, realCapArenaSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract]
    · simp only [mkMetaCallee, realCapArenaCallee, realCapArenaSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · simp only [mkMetaCallee, realCapArenaCallee, realCapArenaSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · exact realCapArena_stack_eq
    · simp only [mkMetaCallee, realCapArenaCallee, realCapArenaSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkMetaCallee, realGpuAuthCallee, realGpuAuthSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract]
    · simp only [mkMetaCallee, realGpuAuthCallee, realGpuAuthSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · simp only [mkMetaCallee, realGpuAuthCallee, realGpuAuthSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · exact realGpuAuth_stack_eq
    · simp only [mkMetaCallee, realGpuAuthCallee, realGpuAuthSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkMetaCallee, realNvmeQueueCallee, realNvmeQueueSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract]
    · simp only [mkMetaCallee, realNvmeQueueCallee, realNvmeQueueSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · simp only [mkMetaCallee, realNvmeQueueCallee, realNvmeQueueSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
    · exact realNvmeQueue_stack_eq
    · simp only [mkMetaCallee, realNvmeQueueCallee, realNvmeQueueSWCallee,
        RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
        storeWorldToCalleeContract]
  · trivial

private theorem realComposedCallees_tgtAr_eq :
    (realComposedCallees.map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)) =
    (metaCallees.map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)) := by
  simp only [realComposedCallees, metaCallees, mkMetaCallee,
    realBootInitCallee, realCapArenaCallee, realGpuAuthCallee, realNvmeQueueCallee,
    realBootInitSWCallee, realCapArenaSWCallee, realGpuAuthSWCallee, realNvmeQueueSWCallee,
    RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract,
    List.map_cons, List.map_nil]

private theorem realComposedCallees_bytes_eq :
    realComposedCallees.map (fun lc => (lc.targetOff, lc.calleeBytes)) =
    metaCallees.map (fun lc => (lc.targetOff, lc.calleeBytes)) := by
  simp only [realComposedCallees, metaCallees, mkMetaCallee,
    realBootInitCallee, realCapArenaCallee, realGpuAuthCallee, realNvmeQueueCallee,
    realBootInitSWCallee, realCapArenaSWCallee, realGpuAuthSWCallee, realNvmeQueueSWCallee,
    RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
    List.map_cons, List.map_nil]

/-- Reflective validation of the ACTUAL 14,243 B shipping linked image against the 4 REAL
certified children (`realComposedCallees`). -/
theorem osStepRootNvmeAuth_validated :
    validateRALinked osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees
      osStepRootNvmeAuthImageChunks = true := by
  rw [validateRALinked_congr_meta osStepRootNvmeAuthProg osStepRootNvmeAuthPlan
        osStepRootNvmeAuthImageChunks realComposedCallees_metaEq
        realComposedCallees_tgtAr_eq realComposedCallees_bytes_eq]
  exact osStepRootNvmeAuth_validated_meta

/-- Reflective StoreWorld memory-extent safety check on `realComposedCallees`. -/
theorem osStepRootNvmeAuth_safe :
    checkStoreWorldSafeWithCallees osStepRootNvmeAuthProg
      (realComposedCallees.map RALinkedCallee.toLinkEntry)
      osStepRootNvmeAuthEntryPre osStepRootNvmeAuthSWPreMap = true := by
  unfold checkStoreWorldSafeWithCallees
  rw [checkSWStmtSafe_congr_meta _ _ _ realComposedCallees_metaEq]
  exact osStepRootNvmeAuth_safe_meta

/-- Exact static peak stack bound on the 4 real children (`136`, `728`, `952`, `904`):
root total = `1,112 B <= 1,536 B`. -/
theorem osStepRootNvmeAuth_static_stack :
    raStaticStackBound osStepRootNvmeAuthPlan osStepRootNvmeAuthProg
      (realComposedCallees.map RALinkedCallee.toLinkEntry) = 1112 := by
  unfold raStaticStackBound
  rw [raMaxCalleeCallStack_congr_meta realComposedCallees_metaEq]
  exact osStepRootNvmeAuth_static_stack_meta

private theorem realBootInit_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realBootInitCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_0 a0 a1 a2 a3 r w := by
  simp only [realBootInitCallee, realBootInitSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem realCapArena_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realCapArenaCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_1 a0 a1 a2 a3 r w := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem realGpuAuth_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realGpuAuthCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_2 a0 a1 a2 a3 r w := by
  simp only [realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem realNvmeQueue_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realNvmeQueueCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_3 a0 a1 a2 a3 r w := by
  simp only [realNvmeQueueCallee, realNvmeQueueSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

theorem osStepRootNvmeAuth_swPreMap_sound :
    SWPreMapSound (realComposedCallees.map RALinkedCallee.toLinkEntry) osStepRootNvmeAuthSWPreMap := by
  unfold osStepRootNvmeAuthSWPreMap
  refine SWPreMapSound.cons (idx := 0) (cpre := childPre_0) (e := realBootInitCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, realBootInit_precond_eq]; exact h) ?_
  refine SWPreMapSound.cons (idx := 1) (cpre := childPre_1) (e := realCapArenaCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, realCapArena_precond_eq]; exact h) ?_
  refine SWPreMapSound.cons (idx := 2) (cpre := childPre_2) (e := realGpuAuthCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, realGpuAuth_precond_eq]; exact h) ?_
  refine SWPreMapSound.cons (idx := 3) (cpre := childPre_3) (e := realNvmeQueueCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, realNvmeQueue_precond_eq]; exact h) ?_
  exact SWPreMapSound.nil _

theorem osStepRootNvmeAuth_callees_iface :
    ∀ lc ∈ realComposedCallees, CalleeInterfaceHolds lc := by
  intro lc hlc
  simp only [realComposedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl | rfl | rfl
  · exact realBootInit_iface
  · exact realCapArena_iface
  · exact realGpuAuth_iface
  · exact realNvmeQueue_iface

theorem osStepRootNvmeAuth_entryOK
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable) :
    EntryOK osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit := by
  have hsafeStmt := checkStoreWorldSafeWithCallees_sound osStepRootNvmeAuthProg
    (realComposedCallees.map RALinkedCallee.toLinkEntry)
    osStepRootNvmeAuthEntryPre osStepRootNvmeAuthSWPreMap
    osStepRootNvmeAuth_safe osStepRootNvmeAuth_swPreMap_sound init writable hpre
  exact ⟨halign, by rw [osStepRootNvmeAuth_static_stack]; exact hstack,
    hdisj, hsafeStmt.2, osStepRootNvmeAuth_callees_iface⟩

/-! ============================================================================
    SECTION 4: Concrete `realNvmeAuthCfg`, `nvmeAuthPolicy`, `RootWorldIoDisjoint`,
               Derived CHECK Denial Corollaries, NVMe Field Readbacks, and `RAConfigOK`
    ============================================================================ -/

def nvmeStateRegionId    : RegionId    := 30
def nvmeBootInitRegionId : RegionId    := 31
def capArenaRegionId     : RegionId    := 10
def capAuthId            : AuthorityId := 1
def gpuSinkId            : SinkId      := 2
def nvmeSinkId           : SinkId      := 3

def schemeBlk     : BitVec 64 := 5#64
def blkRightRead  : BitVec 64 := 1#64
def blkRightWrite : BitVec 64 := 2#64

/-- Protected NVMe sub-arena `[world + 8192, world + 12288)` inside `%world`. -/
def nvmeStateRange (world : BitVec 64) : MemRange :=
  (world + 8192#64, 4096#64)

/-- Non-trivial event emitted by `os_nvme_boot_init_exec` during one-shot `event == 0` boot. -/
def bootInitProtected (nvmeBase maxLba : BitVec 64) : ProtectedEvent :=
  .writeProtected nvmeBootInitRegionId nvmeBase maxLba

/-- Frozen Step 2 dossier right requirement: `SUBMIT` with `FLUSH (opcode = 0)` or
`WRITE (opcode = 1)` requires `BLK_RIGHT_WRITE (0x02)`; `READ (opcode = 2)` and `POLL`
require `BLK_RIGHT_READ (0x01)`. -/
def requiredNvmeRight (subOp opcode : BitVec 64) : BitVec 64 :=
  if subOp == 1#64 && (opcode == 0#64 || opcode == 1#64) then blkRightWrite else blkRightRead

def mkNvmeAuthRequest (world capSlot capGen rights : BitVec 64) : AuthRequest where
  principal  := capSlot
  objectId   := world + 8192#64
  generation := capGen
  rights     := rights

def mkNvmeAuthPermit (world capSlot capGen rights : BitVec 64) : AuthPermit where
  authorityId := capAuthId
  principal   := capSlot
  objectId    := world + 8192#64
  generation  := capGen
  rights      := rights

/-- Exact memory state presented to `os_cap_arena_exec` `CHECK` on `event == 3`:
root writes `SCHEME_BLK (5)` at `[io + 16]` and `requiredNvmeRight subOp opcode` at `[io + 24]`. -/
def memPreCheckEvent3 (mem : Mem) (io : BitVec 64) : Mem :=
  let subOp  := readU64 mem (io + 24#64)
  let opcode := readU64 mem (io + 32#64)
  let reqR   := requiredNvmeRight subOp opcode
  writeU64 (writeU64 mem (io + 16#64) schemeBlk) (io + 24#64) reqR

/-- Concrete NON-TRIVIAL `ProtectedEventConfig` wired directly to concrete `childProg_1`
(`os_cap_arena_exec`) with ZERO abstract `ComposedChildren` parameter! -/
def realNvmeAuthCfg (world : BitVec 64) : ProtectedEventConfig where
  protectedRegions := [(nvmeStateRegionId, nvmeStateRange world)]
  calleeEvents := fun idx a0 a1 a2 a3 m =>
    if idx == 0 then
      [bootInitProtected a0 a3]
    else if idx == 1 then
      if a2 == 2#64 then
        let capSlot := readU64 m (a1 + 0#64)
        let capGen  := readU64 m (a1 + 8#64)
        let scheme  := readU64 m (a1 + 16#64)
        let rights  := readU64 m (a1 + 24#64)
        let objId   := if scheme == schemeBlk then a0 + 8192#64 else scheme
        let req : AuthRequest := {
          principal := capSlot, objectId := objId, generation := capGen, rights := rights
        }
        let rc := (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).1
        let permitOpt : Option AuthPermit :=
          if rc == 0#64 then
            some { authorityId := capAuthId, principal := capSlot, objectId := objId,
                   generation := capGen, rights := rights }
          else none
        [.invokeAuthority capAuthId req permitOpt]
      else
        [.writeProtected capArenaRegionId a0 a2]
    else if idx == 2 then
      [.commitProtectedSink gpuSinkId a0 none]
    else if idx == 3 then
      let capSlot := readU64 m (a1 + 0#64)
      let capGen  := readU64 m (a1 + 8#64)
      let rights  := readU64 m (a1 + 24#64)
      let permitOpt : Option AuthPermit :=
        if a3 == 0#64 then
          some { authorityId := capAuthId, principal := capSlot, objectId := a0,
                 generation := capGen, rights := rights }
        else none
      [.commitProtectedSink nvmeSinkId a0 permitOpt]
    else []

private theorem realNvmeAuthCfg_protectedRegions (world : BitVec 64) :
    (realNvmeAuthCfg world).protectedRegions = [(nvmeStateRegionId, nvmeStateRange world)] := rfl

private theorem realNvmeAuthCfg_calleeEvents_0 (world a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    (realNvmeAuthCfg world).calleeEvents 0 a0 a1 a2 a3 m = [bootInitProtected a0 a3] := rfl

private theorem realNvmeAuthCfg_calleeEvents_1_check (world a0 a1 a3 : BitVec 64) (m : Mem) :
    (realNvmeAuthCfg world).calleeEvents 1 a0 a1 2#64 a3 m =
    let capSlot := readU64 m (a1 + 0#64)
    let capGen  := readU64 m (a1 + 8#64)
    let scheme  := readU64 m (a1 + 16#64)
    let rights  := readU64 m (a1 + 24#64)
    let objId   := if scheme == schemeBlk then a0 + 8192#64 else scheme
    let req : AuthRequest := {
      principal := capSlot, objectId := objId, generation := capGen, rights := rights
    }
    let rc := (evalStoreWorldProg childProg_1 [] a0 a1 2#64 a3 m).1
    let permitOpt : Option AuthPermit :=
      if rc == 0#64 then
        some { authorityId := capAuthId, principal := capSlot, objectId := objId,
               generation := capGen, rights := rights }
      else none
    [.invokeAuthority capAuthId req permitOpt] := rfl

private theorem realNvmeAuthCfg_calleeEvents_1_other (world a0 a1 a2 a3 : BitVec 64) (m : Mem)
    (hne : (a2 == 2#64) = false) :
    (realNvmeAuthCfg world).calleeEvents 1 a0 a1 a2 a3 m =
    [.writeProtected capArenaRegionId a0 a2] := by
  change (if a2 == 2#64 then _ else [ProtectedEvent.writeProtected capArenaRegionId a0 a2]) = _
  rw [hne]; rfl

private theorem realNvmeAuthCfg_calleeEvents_2 (world a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    (realNvmeAuthCfg world).calleeEvents 2 a0 a1 a2 a3 m =
    [.commitProtectedSink gpuSinkId a0 none] := rfl

private theorem realNvmeAuthCfg_calleeEvents_3 (world a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    (realNvmeAuthCfg world).calleeEvents 3 a0 a1 a2 a3 m =
    let capSlot := readU64 m (a1 + 0#64)
    let capGen  := readU64 m (a1 + 8#64)
    let rights  := readU64 m (a1 + 24#64)
    let permitOpt : Option AuthPermit :=
      if a3 == 0#64 then
        some { authorityId := capAuthId, principal := capSlot, objectId := a0,
               generation := capGen, rights := rights }
      else none
    [.commitProtectedSink nvmeSinkId a0 permitOpt] := rfl

/-- Consumer-owned authority policy for NVMe dispatch (`event == 3`). -/
def nvmeAuthPolicy (world capGen requiredRight : BitVec 64) (checkOk : Bool) : AuthorityPolicy where
  allowedReadRegions  := []
  allowedWriteRegions := []
  allowedAuthorities  := [capAuthId]
  sinkRules           := [{ sinkId := nvmeSinkId, requiredAuthority := capAuthId, requiredRightsMask := requiredRight }]
  liveGeneration      := fun obj => if obj == world + 8192#64 then some capGen else none
  authorityApproves   := fun aid _ => aid == capAuthId && checkOk

/-- Full non-wrapping disjointness of `%world` (`[world, world + 16384)`) and `%io`
(`[io, io + 128)`), matching frozen contract `disjoint_buffers: [["world", "io"]]`. -/
def RootWorldIoDisjoint (world io : BitVec 64) : Prop :=
  world.toNat + 16384 < 2 ^ 64 ∧
  io.toNat + 128 < 2 ^ 64 ∧
  (io.toNat + 128 ≤ world.toNat ∨ world.toNat + 16384 ≤ io.toNat)

/-- Weak sub-arena disjointness derived from `RootWorldIoDisjoint`. -/
def RootArenaDisjoint (world io : BitVec 64) : Prop :=
  world.toNat + 16384 < 2 ^ 64 ∧
  io.toNat + 128 < 2 ^ 64 ∧
  (io.toNat + 128 ≤ world.toNat + 8192 ∨ world.toNat + 12288 ≤ io.toNat)

theorem RootWorldIoDisjoint.toArenaDisjoint {world io : BitVec 64}
    (h : RootWorldIoDisjoint world io) : RootArenaDisjoint world io := by
  obtain ⟨hw, hio, hsep⟩ := h
  refine ⟨hw, hio, ?_⟩
  rcases hsep with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem RootWorldIoDisjoint.toNvmeV2IoLayout {world io : BitVec 64}
    (h : RootWorldIoDisjoint world io) : NvmeV2IoLayout (world + 8192#64) io := by
  obtain ⟨hw, hio, hsep⟩ := h
  have hn : (world + 8192#64).toNat = world.toNat + 8192 := by
    rw [BitVec.toNat_add, show (8192#64 : BitVec 64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rcases hsep with h1 | h2
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- Exact concrete event-3 authorization predicate directly on root-entry memory `(mem, world, io)`
(reading cap slot from `os_cap_arena` `[world + 64..1088)` and mailbox `[io + 0/8/24/32)`). -/
def Event3CapAuthorized (m : Mem) (world io : BitVec 64) : Prop :=
  let slotIdx   := readU64 m (io + 0#64)
  let reqEpoch  := readU64 m (io + 8#64)
  let subOp     := readU64 m (io + 24#64)
  let opcode    := readU64 m (io + 32#64)
  let reqRights := requiredNvmeRight subOp opcode
  let off       := capSlotOff slotIdx
  let inUse     := readU64 m (world + 64#64 + off)
  let scheme    := readU64 m (world + 72#64 + off)
  let rights    := readU64 m (world + 80#64 + off)
  let epoch     := readU64 m (world + 88#64 + off)
  slotIdx.toNat < 32 ∧
  inUse = 1#64 ∧
  epoch = reqEpoch ∧
  scheme = schemeBlk ∧
  (rights &&& reqRights) = reqRights

/-- Explicit strict-precedence predicate: every observed `commitProtectedSink(NVME, p)` at index `j`
carries `some p` AND has a strictly earlier index `i < j` with a matching
`invokeAuthority(CHECK, req, some p)`. -/
def SinkPrecededByMatchingCheck (evs : List ProtectedEvent) : Prop :=
  ∀ (j : Nat) (obj : BitVec 64) (pOpt : Option AuthPermit),
    evs[j]? = some (.commitProtectedSink nvmeSinkId obj pOpt) →
    ∃ (p : AuthPermit) (i : Nat) (req : AuthRequest),
      pOpt = some p ∧ i < j ∧
      evs[i]? = some (.invokeAuthority capAuthId req (some p)) ∧
      p.authorityId = capAuthId ∧
      p.principal = req.principal ∧
      p.objectId = obj ∧
      p.objectId = req.objectId ∧
      p.generation = req.generation ∧
      p.rights = req.rights

private theorem consumeOnePermit_mem {p : AuthPermit} {ps ps' : List AuthPermit}
    (h : consumeOnePermit p ps = some ps') :
    p ∈ ps ∧ ∀ q ∈ ps', q ∈ ps := by
  induction ps generalizing ps' with
  | nil => simp [consumeOnePermit] at h
  | cons x xs ih =>
    unfold consumeOnePermit at h
    by_cases hx : (x == p) = true
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hxp : x = p := eq_of_beq hx
      subst hxp
      exact ⟨List.mem_cons_self .., fun q hq => List.mem_cons_of_mem _ hq⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : consumeOnePermit p xs with
      | none => rw [hc] at h; cases h
      | some rest =>
        rw [hc] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hmem, hsub⟩ := ih hc
        refine ⟨List.mem_cons_of_mem _ hmem, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub q hq')

private theorem checkEventTraceAuthFrom_sink_preceded
    (world capGen requiredRight : BitVec 64) (checkOk : Bool) :
    ∀ (hist evs : List ProtectedEvent) (permits : List AuthPermit),
      (∀ p ∈ permits, ∃ (i : Nat) (req : AuthRequest),
        i < hist.length ∧
        hist[i]? = some (.invokeAuthority capAuthId req (some p)) ∧
        p.authorityId = capAuthId ∧
        p.principal = req.principal ∧
        p.objectId = req.objectId ∧
        p.generation = req.generation ∧
        p.rights = req.rights) →
      (checkEventTraceAuthFrom (nvmeAuthPolicy world capGen requiredRight checkOk) permits evs).isSome = true →
      ∀ (k : Nat) (obj : BitVec 64) (pOpt : Option AuthPermit),
        evs[k]? = some (.commitProtectedSink nvmeSinkId obj pOpt) →
        ∃ (p : AuthPermit) (i : Nat) (req : AuthRequest),
          pOpt = some p ∧ i < hist.length + k ∧
          (hist ++ evs)[i]? = some (.invokeAuthority capAuthId req (some p)) ∧
          p.authorityId = capAuthId ∧
          p.principal = req.principal ∧
          p.objectId = obj ∧
          p.objectId = req.objectId ∧
          p.generation = req.generation ∧
          p.rights = req.rights := by
  intro hist evs
  induction evs generalizing hist with
  | nil => intro _ _ _ k _ _ hk; simp at hk
  | cons ev rest ih =>
    intro permits hinv hok k obj pOpt hk
    simp only [checkEventTraceAuthFrom] at hok
    cases hst : stepEventTraceAuth (nvmeAuthPolicy world capGen requiredRight checkOk) permits ev with
    | none => rw [hst] at hok; simp at hok
    | some permits' =>
      rw [hst] at hok
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp only [stepEventTraceAuth, nvmeAuthPolicy, List.find?, beq_self_eq_true] at hst
        cases pOpt with
        | none => simp at hst
        | some p =>
          dsimp only at hst
          cases hcond : (p.authorityId == capAuthId && p.objectId == obj &&
              (if (obj == world + 8192#64) = true then some capGen else none) == some p.generation &&
              (p.rights &&& requiredRight) == requiredRight) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
          | true =>
            simp only [hcond, ↓reduceIte] at hst
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨hmemP, _⟩ := consumeOnePermit_mem hst
            obtain ⟨i, req, hiLt, hiGet, hAid, hPrin, hObjEq, hGen, hRights⟩ := hinv p hmemP
            have hGetApp : (hist ++ (.commitProtectedSink nvmeSinkId obj (some p) :: rest))[i]? =
                some (.invokeAuthority capAuthId req (some p)) := by
              rw [List.getElem?_append_left hiLt]; exact hiGet
            exact ⟨p, i, req, rfl, by omega, hGetApp, hAid, hPrin, hcond.1.1.2, hObjEq, hGen, hRights⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        have hinv' : ∀ p ∈ permits', ∃ (i : Nat) (req : AuthRequest),
            i < (hist ++ [ev]).length ∧
            (hist ++ [ev])[i]? = some (.invokeAuthority capAuthId req (some p)) ∧
            p.authorityId = capAuthId ∧
            p.principal = req.principal ∧
            p.objectId = req.objectId ∧
            p.generation = req.generation ∧
            p.rights = req.rights := by
          intro p hp
          cases ev with
          | readProtected _ _ => simp [stepEventTraceAuth, nvmeAuthPolicy] at hst
          | writeProtected _ _ _ => simp [stepEventTraceAuth, nvmeAuthPolicy] at hst
          | invokeAuthority aid req pOpt' =>
            simp only [stepEventTraceAuth, nvmeAuthPolicy] at hst
            cases haid : ([capAuthId].contains aid) with
            | false => simp only [haid, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
            | true =>
              simp only [haid, ↓reduceIte] at hst
              have haidEq : aid = capAuthId := by
                simp only [List.contains_iff_mem, List.mem_singleton] at haid; exact haid
              subst haidEq
              cases pOpt' with
              | none =>
                simp only [Option.some.injEq] at hst; subst hst
                obtain ⟨i, req0, hiLt, hiGet, h1, h2, h3, h4, h5⟩ := hinv p hp
                exact ⟨i, req0, by simp; omega, by rw [List.getElem?_append_left hiLt]; exact hiGet,
                  h1, h2, h3, h4, h5⟩
              | some pNew =>
                dsimp only at hst
                cases hmatch : (pNew.authorityId == capAuthId && pNew.principal == req.principal &&
                    pNew.objectId == req.objectId && pNew.generation == req.generation &&
                    pNew.rights == req.rights &&
                    (if (req.objectId == world + 8192#64) = true then some capGen else none) == some req.generation &&
                    (capAuthId == capAuthId && checkOk)) with
                | false => simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
                | true =>
                  simp only [hmatch, ↓reduceIte, Option.some.injEq] at hst; subst hst
                  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                  rcases List.mem_cons.mp hp with rfl | hpOld
                  · refine ⟨hist.length, req, by simp, ?_,
                      hmatch.1.1.1.1.1.1, hmatch.1.1.1.1.1.2, hmatch.1.1.1.1.2,
                      hmatch.1.1.1.2, hmatch.1.1.2⟩
                    rw [List.getElem?_append_right (Nat.le_refl _)]
                    simp
                  · obtain ⟨i, req0, hiLt, hiGet, h1, h2, h3, h4, h5⟩ := hinv p hpOld
                    exact ⟨i, req0, by simp; omega, by rw [List.getElem?_append_left hiLt]; exact hiGet,
                      h1, h2, h3, h4, h5⟩
          | commitProtectedSink sid obj' pOpt' =>
            simp only [stepEventTraceAuth, nvmeAuthPolicy, List.find?] at hst
            by_cases hsid : (nvmeSinkId == sid) = true
            · simp only [hsid] at hst
              cases pOpt' with
              | none => simp at hst
              | some pCons =>
                dsimp only at hst
                cases hcond : (pCons.authorityId == capAuthId && pCons.objectId == obj' &&
                    (if (obj' == world + 8192#64) = true then some capGen else none) == some pCons.generation &&
                    (pCons.rights &&& requiredRight) == requiredRight) with
                | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
                | true =>
                  simp only [hcond, ↓reduceIte] at hst
                  obtain ⟨_, hsub⟩ := consumeOnePermit_mem hst
                  obtain ⟨i, req0, hiLt, hiGet, h1, h2, h3, h4, h5⟩ := hinv p (hsub p hp)
                  exact ⟨i, req0, by simp; omega, by rw [List.getElem?_append_left hiLt]; exact hiGet,
                    h1, h2, h3, h4, h5⟩
            · simp only [hsid] at hst; cases hst
        obtain ⟨p, i, req, hpOpt, hiLt, hiGet, h1, h2, h3, h4, h5, h6⟩ :=
          ih (hist ++ [ev]) permits' hinv' hok k' obj pOpt hk
        have heqList : hist ++ (ev :: rest) = (hist ++ [ev]) ++ rest := by simp
        have hlen : (hist ++ [ev]).length + k' = hist.length + (k' + 1) := by simp; omega
        rw [heqList]
        exact ⟨p, i, req, hpOpt, by omega, hiGet, h1, h2, h3, h4, h5, h6⟩

theorem eventTraceAuthorized_implies_sinkPrecededByMatchingCheck
    (world capGen requiredRight : BitVec 64) (checkOk : Bool) (evs : List ProtectedEvent)
    (hauth : EventTraceAuthorized (nvmeAuthPolicy world capGen requiredRight checkOk) evs) :
    SinkPrecededByMatchingCheck evs := by
  intro j obj pOpt hj
  have h := checkEventTraceAuthFrom_sink_preceded world capGen requiredRight checkOk [] evs []
    (fun _ hp => by cases hp) hauth j obj pOpt hj
  simpa using h

/-! ### Memory Disjointness, `memPreCheckEvent3`, Concrete CHECK Corollaries & NVMe Field Readbacks -/

private theorem rangesDisjoint_nat {a1 a2 : BitVec 64} {w1 w2 : Nat}
    (h1 : a1.toNat + w1 < 2 ^ 64) (h2 : a2.toNat + w2 < 2 ^ 64)
    (hsep : a1.toNat + w1 ≤ a2.toNat ∨ a2.toNat + w2 ≤ a1.toNat) :
    rangesDisjoint a1 w1 a2 w2 := by
  intro ka kb hka hkb heq
  have hn := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
  rcases hsep with h | h <;> omega

private theorem readU64_writeU64_of_nat_disj (m : Mem) {a1 a2 v : BitVec 64}
    (h1 : a1.toNat + 8 < 2 ^ 64) (h2 : a2.toNat + 8 < 2 ^ 64)
    (hsep : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    readU64 (writeU64 m a2 v) a1 = readU64 m a1 := by
  rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64]
  exact readMem64Le_writeMem64Le_disjoint m a1 a2 v (rangesDisjoint_nat h1 h2 hsep)

private theorem writeU8Bv_outside_nat {m : Mem} {addr a : BitVec 64} {v : BitVec 8}
    (hne : a ≠ addr) : writeU8Bv m addr v a = m a := by
  simp [writeU8Bv, NobleMemSem.writeU8, beq_false_of_ne hne]

private theorem writeU64_outside_nat {m : Mem} {addr a v : BitVec 64}
    (haddr : addr.toNat + 8 < 2 ^ 64)
    (hout : a.toNat < addr.toNat ∨ addr.toNat + 8 ≤ a.toNat) :
    writeU64 m addr v a = m a := by
  rw [← writeMem64Le_eq_writeU64]
  apply writeMem64Le_outside
  intro k hk heq
  have hn := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
  rcases hout with h | h <;> omega

private theorem writeU32_outside_nat {m : Mem} {addr a : BitVec 64} {v : BitVec 32}
    (haddr : addr.toNat + 4 < 2 ^ 64)
    (hout : a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) :
    writeU32 m addr v a = m a := by
  have hne : ∀ k : Nat, k < 4 → a ≠ addr + BitVec.ofNat 64 k := by
    intro k hk heq
    have hn := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    rcases hout with h | h <;> omega
  have h0 : a ≠ addr := by simpa using hne 0 (by decide)
  simp only [writeU32, writeU8Bv, NobleMemSem.writeU8,
    beq_false_of_ne h0, beq_false_of_ne (hne 1 (by decide)),
    beq_false_of_ne (hne 2 (by decide)), beq_false_of_ne (hne 3 (by decide)),
    Bool.cond_false]

private theorem writeU8Bv_congr_at {m1 m2 : Mem} {addr a : BitVec 64} {v : BitVec 8}
    (h : m1 a = m2 a) : writeU8Bv m1 addr v a = writeU8Bv m2 addr v a := by
  unfold writeU8Bv NobleMemSem.writeU8
  cases (a == addr) with
  | true => rfl
  | false => exact h

private theorem writeU32_congr_at {m1 m2 : Mem} {addr a : BitVec 64} {v : BitVec 32}
    (h : m1 a = m2 a) : writeU32 m1 addr v a = writeU32 m2 addr v a := by
  unfold writeU32
  exact writeU8Bv_congr_at (writeU8Bv_congr_at (writeU8Bv_congr_at (writeU8Bv_congr_at h)))

private theorem writeU64_congr_at {m1 m2 : Mem} {addr a v : BitVec 64}
    (h : m1 a = m2 a) : writeU64 m1 addr v a = writeU64 m2 addr v a := by
  unfold writeU64
  exact writeU8Bv_congr_at (writeU8Bv_congr_at (writeU8Bv_congr_at (writeU8Bv_congr_at
    (writeU8Bv_congr_at (writeU8Bv_congr_at (writeU8Bv_congr_at (writeU8Bv_congr_at h)))))))

private theorem readU64_congr_bytes {m1 m2 : Mem} {addr : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m1 (addr + BitVec.ofNat 64 k) = m2 (addr + BitVec.ofNat 64 k)) :
    readU64 m1 addr = readU64 m2 addr := by
  rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
  exact readMem64Le_congr h

private theorem readU16_congr_bytes {m1 m2 : Mem} {addr : BitVec 64}
    (h0 : m1 addr = m2 addr) (h1 : m1 (addr + 1#64) = m2 (addr + 1#64)) :
    readU16 m1 addr = readU16 m2 addr := by
  unfold readU16
  rw [h0, h1]

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by
  bv_omega

private theorem bv64_add_ne_of_lt (addr : BitVec 64) {i j : Nat} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
  intro h
  have hsub : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    have := congrArg (fun x => x - addr) h
    simpa [bv64_add_sub_cancel_left] using this
  have hn := congrArg BitVec.toNat hsub
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
  exact hne hn

private theorem readU32_writeU32_eq (m : Mem) (addr : BitVec 64) (v : BitVec 32) :
    readU32 (writeU32 m addr v) addr = v := by
  have h1 : addr ≠ addr + 1#64 := by simp
  have h2 : addr ≠ addr + 2#64 := by simp
  have h3 : addr ≠ addr + 3#64 := by simp
  have h12 : addr + 1#64 ≠ addr + 2#64 := bv64_add_ne_of_lt addr (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have h13 : addr + 1#64 ≠ addr + 3#64 := bv64_add_ne_of_lt addr (i := 1) (j := 3) (by decide) (by decide) (by decide)
  have h23 : addr + 2#64 ≠ addr + 3#64 := bv64_add_ne_of_lt addr (i := 2) (j := 3) (by decide) (by decide) (by decide)
  unfold readU32 writeU32 writeU8Bv NobleMemSem.writeU8
  simp only [beq_self_eq_true, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h23, Bool.cond_true, Bool.cond_false]
  change (BitVec.zeroExtend 32 (v.extractLsb' 0 8)) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 8 8)) <<< 8) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 16 8)) <<< 16) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 24 8)) <<< 24) = v
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_extractLsb']
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
          h2, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega,
          show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega, h2,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega,
          show 24 + (i - 24) = i by omega, h2]

private theorem readU32_writeU64_of_nat_disj (m : Mem) {a1 a2 v : BitVec 64}
    (h1 : a1.toNat + 4 < 2 ^ 64) (h2 : a2.toNat + 8 < 2 ^ 64)
    (hsep : a1.toNat + 4 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    readU32 (writeU64 m a2 v) a1 = readU32 m a1 := by
  have hb : ∀ k : Nat, k < 4 → writeU64 m a2 v (a1 + BitVec.ofNat 64 k) = m (a1 + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeU64_outside_nat h2
    have hnat : (a1 + BitVec.ofNat 64 k).toNat = a1.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hnat]; rcases hsep with h | h <;> omega
  unfold readU32
  have hb0 : writeU64 m a2 v a1 = m a1 := by simpa using hb 0 (by decide)
  rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

private theorem readU32_writeU32_of_nat_disj (m : Mem) {a1 a2 : BitVec 64} {v : BitVec 32}
    (h1 : a1.toNat + 4 < 2 ^ 64) (h2 : a2.toNat + 4 < 2 ^ 64)
    (hsep : a1.toNat + 4 ≤ a2.toNat ∨ a2.toNat + 4 ≤ a1.toNat) :
    readU32 (writeU32 m a2 v) a1 = readU32 m a1 := by
  have hb : ∀ k : Nat, k < 4 → writeU32 m a2 v (a1 + BitVec.ofNat 64 k) = m (a1 + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeU32_outside_nat h2
    have hnat : (a1 + BitVec.ofNat 64 k).toNat = a1.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hnat]; rcases hsep with h | h <;> omega
  unfold readU32
  have hb0 : writeU32 m a2 v a1 = m a1 := by simpa using hb 0 (by decide)
  rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

private theorem readU64_writeU32_of_nat_disj (m : Mem) {a1 a2 : BitVec 64} {v : BitVec 32}
    (h1 : a1.toNat + 8 < 2 ^ 64) (h2 : a2.toNat + 4 < 2 ^ 64)
    (hsep : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 4 ≤ a1.toNat) :
    readU64 (writeU32 m a2 v) a1 = readU64 m a1 := by
  apply readU64_congr_bytes
  intro k hk
  apply writeU32_outside_nat h2
  have hnat : (a1 + BitVec.ofNat 64 k).toNat = a1.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnat]; rcases hsep with h | h <;> omega

private theorem readU64_writeU64_eq (m : Mem) (addr v : BitVec 64) :
    readU64 (writeU64 m addr v) addr = v := by
  rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64]
  exact readMem64Le_writeMem64Le_eq m addr v

private theorem capSlotOff_le (slotIdx : BitVec 64) : (capSlotOff slotIdx).toNat ≤ 992 := by
  unfold capSlotOff
  rw [BitVec.toNat_and]
  have h := Nat.and_le_right (n := (slotIdx <<< 5).toNat) (m := (0x3E0#64 : BitVec 64).toNat)
  have h992 : (0x3E0#64 : BitVec 64).toNat = 992 := rfl
  omega

private theorem memPreCheckEvent3_eq_outside (mem : Mem) {io a : BitVec 64}
    (hio : io.toNat + 128 < 2 ^ 64)
    (hout : a.toNat < io.toNat + 16 ∨ io.toNat + 32 ≤ a.toNat) :
    memPreCheckEvent3 mem io a = mem a := by
  unfold memPreCheckEvent3
  have h24 : (io + 24#64).toNat = io.toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h16 : (io + 16#64).toNat = io.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [writeU64_outside_nat (by omega) (by rcases hout with h | h <;> omega),
      writeU64_outside_nat (by omega) (by rcases hout with h | h <;> omega)]

private theorem memPreCheckEvent3_eq_world (mem : Mem) {world io a : BitVec 64}
    (hdisj : RootWorldIoDisjoint world io)
    (hin : world.toNat ≤ a.toNat ∧ a.toNat < world.toNat + 16384) :
    memPreCheckEvent3 mem io a = mem a :=
  memPreCheckEvent3_eq_outside mem hdisj.2.1 (by rcases hdisj.2.2 with h1 | h2 <;> omega)

private theorem readU64_memPreCheck_world (mem : Mem) {world io : BitVec 64} {off : Nat}
    (hdisj : RootWorldIoDisjoint world io) (hoff : off + 8 ≤ 16384) :
    readU64 (memPreCheckEvent3 mem io) (world + BitVec.ofNat 64 off) =
    readU64 mem (world + BitVec.ofNat 64 off) := by
  have hw := hdisj.1
  apply readU64_congr_bytes
  intro k hk
  apply memPreCheckEvent3_eq_world mem hdisj
  have h1 : (world + BitVec.ofNat 64 off).toNat = world.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (world + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = world.toNat + off + k := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readU64_memPreCheck_io_upper (mem : Mem) {io : BitVec 64} {off : Nat}
    (hio : io.toNat + 128 < 2 ^ 64) (hge : 32 ≤ off) (hle : off + 8 ≤ 128) :
    readU64 (memPreCheckEvent3 mem io) (io + BitVec.ofNat 64 off) =
    readU64 mem (io + BitVec.ofNat 64 off) := by
  apply readU64_congr_bytes
  intro k hk
  apply memPreCheckEvent3_eq_outside mem hio
  have h1 : (io + BitVec.ofNat 64 off).toNat = io.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (io + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = io.toNat + off + k := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  right; omega

private theorem readU64_memPreCheck_capField (mem : Mem) {world io : BitVec 64}
    (hdisj : RootWorldIoDisjoint world io) (base : Nat) (hbase : base + 1000 ≤ 16384)
    (slotIdx : BitVec 64) :
    readU64 (memPreCheckEvent3 mem io) (world + BitVec.ofNat 64 base + capSlotOff slotIdx) =
    readU64 mem (world + BitVec.ofNat 64 base + capSlotOff slotIdx) := by
  have hw := hdisj.1
  have hoff := capSlotOff_le slotIdx
  have h1 : (world + BitVec.ofNat 64 base).toNat = world.toNat + base := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (world + BitVec.ofNat 64 base + capSlotOff slotIdx).toNat =
      world.toNat + base + (capSlotOff slotIdx).toNat := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  apply readU64_congr_bytes
  intro k hk
  apply memPreCheckEvent3_eq_world mem hdisj
  have h3 : (world + BitVec.ofNat 64 base + capSlotOff slotIdx + BitVec.ofNat 64 k).toNat =
      world.toNat + base + (capSlotOff slotIdx).toNat + k := by
    rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem rangesDisjoint_io_slots {io : BitVec 64} {off1 off2 : Nat}
    (hio : io.toNat + 128 < 2 ^ 64)
    (h1 : off1 + 8 ≤ 128) (h2 : off2 + 8 ≤ 128)
    (hsep : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    rangesDisjoint (io + BitVec.ofNat 64 off1) 8 (io + BitVec.ofNat 64 off2) 8 := by
  have ha : (io + BitVec.ofNat 64 off1).toNat = io.toNat + off1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb : (io + BitVec.ofNat 64 off2).toNat = io.toNat + off2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact rangesDisjoint_nat (by omega) (by omega) (by rcases hsep with h | h <;> omega)

private theorem readU64_memPreCheck_slots {mem : Mem} {io : BitVec 64}
    (hio : io.toNat + 128 < 2 ^ 64) :
    let m' := memPreCheckEvent3 mem io
    readU64 m' (io + 0#64) = readU64 mem (io + 0#64) ∧
    readU64 m' (io + 8#64) = readU64 mem (io + 8#64) ∧
    readU64 m' (io + 16#64) = schemeBlk ∧
    readU64 m' (io + 24#64) = requiredNvmeRight (readU64 mem (io + 24#64)) (readU64 mem (io + 32#64)) := by
  dsimp only [memPreCheckEvent3]
  have d0_24 := rangesDisjoint_io_slots hio (off1 := 0) (off2 := 24) (by omega) (by omega) (by omega)
  have d0_16 := rangesDisjoint_io_slots hio (off1 := 0) (off2 := 16) (by omega) (by omega) (by omega)
  have d8_24 := rangesDisjoint_io_slots hio (off1 := 8) (off2 := 24) (by omega) (by omega) (by omega)
  have d8_16 := rangesDisjoint_io_slots hio (off1 := 8) (off2 := 16) (by omega) (by omega) (by omega)
  have d16_24 := rangesDisjoint_io_slots hio (off1 := 16) (off2 := 24) (by omega) (by omega) (by omega)
  simp only [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ d0_24,
        readMem64Le_writeMem64Le_disjoint _ _ _ _ d0_16]
  · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ d8_24,
        readMem64Le_writeMem64Le_disjoint _ _ _ _ d8_16]
  · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ d16_24,
        readMem64Le_writeMem64Le_eq]
  · rw [readMem64Le_writeMem64Le_eq]

/-- **Derived CHECK Preservation Theorem** (ZERO caller-supplied hypothesis!):
`evalStoreWorldProg childProg_1 []` (`op = 2` `OP_CAP_CHECK`) preserves the entire NVMe sub-arena
`[world + 8192, world + 12288)` AND `io[32..128)` (in fact, all memory byte-for-byte). -/
theorem child1_check_preserves_nvme_and_io_upper (world io arg : BitVec 64) (mem : Mem) :
    let mPost := (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 arg mem).2
    (∀ a, inRange a (nvmeStateRange world) → mPost a = mem a) ∧
    (∀ a, inRange a (io + 32#64, 96#64) → mPost a = mem a) := by
  dsimp only
  rw [child1_check_mem_eq]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem requiredNvmeRight_valid (subOp opcode : BitVec 64) :
    requiredNvmeRight subOp opcode ≠ 0#64 ∧
    (requiredNvmeRight subOp opcode &&& 0xffffffffffffffe0#64) = 0#64 := by
  unfold requiredNvmeRight blkRightWrite blkRightRead
  split <;> decide

/-- Exact equivalence between concrete `os_cap_arena` (`childProg_1`) returning `0#64` on
`memPreCheckEvent3 mem io` and `Event3CapAuthorized mem world io`. -/
theorem child1_check_event3_zero_iff (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 = 0#64 ↔
    Event3CapAuthorized mem world io := by
  rw [child1_check_ret_eq_zero_iff]
  unfold CapCheckAuthorized Event3CapAuthorized
  have hs := readU64_memPreCheck_slots (mem := mem) hdisj.2.1
  have hrv := requiredNvmeRight_valid (readU64 mem (io + 24#64)) (readU64 mem (io + 32#64))
  dsimp only at hs ⊢
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, BitVec.add_zero world,
      readU64_memPreCheck_capField mem hdisj 64 (by omega),
      readU64_memPreCheck_capField mem hdisj 72 (by omega),
      readU64_memPreCheck_capField mem hdisj 80 (by omega),
      readU64_memPreCheck_capField mem hdisj 88 (by omega)]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, _, _⟩ => ⟨h1, h2, h3, h4, h5⟩,
         fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, hrv.1, hrv.2⟩⟩

theorem child1_check_event3_denied_eq (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io)
    (hden : ¬ Event3CapAuthorized mem world io) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 =
      0xffffffffffffffe2#64 := by
  apply child1_check_ret_denied
  intro hauth
  exact hden ((child1_check_event3_zero_iff mem world io hdisj).mp
    ((child1_check_ret_eq_zero_iff (world + 0#64) io 0#64 (memPreCheckEvent3 mem io)).mpr hauth))

/-- Explicit concrete denial corollary 1: revoked capability (`in_use ≠ 1`) returns `-30`. -/
theorem child1_check_revoked_denied (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io)
    (hrev : readU64 mem (world + 64#64 + capSlotOff (readU64 mem (io + 0#64))) ≠ 1#64) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 =
      0xffffffffffffffe2#64 :=
  child1_check_event3_denied_eq mem world io hdisj (fun h => hrev h.2.1)

/-- Explicit concrete denial corollary 2: stale epoch (`slot.epoch ≠ reqEpoch`) returns `-30`. -/
theorem child1_check_stale_epoch_denied (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io)
    (hstale : readU64 mem (world + 88#64 + capSlotOff (readU64 mem (io + 0#64))) ≠ readU64 mem (io + 8#64)) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 =
      0xffffffffffffffe2#64 :=
  child1_check_event3_denied_eq mem world io hdisj (fun h => hstale h.2.2.1)

/-- Explicit concrete denial corollary 3: wrong scheme (`slot.scheme ≠ SCHEME_BLK`) returns `-30`. -/
theorem child1_check_wrong_scheme_denied (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io)
    (hsch : readU64 mem (world + 72#64 + capSlotOff (readU64 mem (io + 0#64))) ≠ schemeBlk) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 =
      0xffffffffffffffe2#64 :=
  child1_check_event3_denied_eq mem world io hdisj (fun h => hsch h.2.2.2.1)

/-- Explicit concrete denial corollary 4: out-of-bounds slot (`slotIdx ≥ 32`) returns `-30`. -/
theorem child1_check_oob_slot_denied (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io)
    (hoob : 32 ≤ (readU64 mem (io + 0#64)).toNat) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 =
      0xffffffffffffffe2#64 :=
  child1_check_event3_denied_eq mem world io hdisj (fun h => by have := h.1; omega)

/-- Explicit concrete denial corollary 5: `FLUSH (opcode = 0)` on `SUBMIT (sub_op = 1)` with a
READ-only capability (`rights = blkRightRead = 1`) returns `-30`! -/
theorem child1_check_flush_readonly_denied (mem : Mem) (world io : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io)
    (hsub : readU64 mem (io + 24#64) = 1#64)
    (hop  : readU64 mem (io + 32#64) = 0#64)
    (hro  : readU64 mem (world + 80#64 + capSlotOff (readU64 mem (io + 0#64))) = blkRightRead) :
    (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 =
      0xffffffffffffffe2#64 := by
  apply child1_check_event3_denied_eq mem world io hdisj
  intro hauth
  have hr := hauth.2.2.2.2
  rw [hsub, hop, hro] at hr
  have : (blkRightRead &&& requiredNvmeRight 1#64 0#64) ≠ requiredNvmeRight 1#64 0#64 := by decide
  exact this hr

/-- Congruence of `nvmeV2FrozenSpecRet` and `nvmeV2FrozenSpecMem` between `memPreCheckEvent3 mem io`
and root-entry `mem` under `RootWorldIoDisjoint world io`. -/
theorem nvmeV2FrozenSpec_memPreCheck_eq (mem : Mem) {world io : BitVec 64} (subOp : BitVec 64)
    (hdisj : RootWorldIoDisjoint world io) :
    let n    := world + 8192#64
    let mPre := memPreCheckEvent3 mem io
    nvmeV2FrozenSpecRet mPre n io subOp = nvmeV2FrozenSpecRet mem n io subOp ∧
    (∀ a, inRange a (nvmeStateRange world) →
      nvmeV2FrozenSpecMem mPre n io subOp a = nvmeV2FrozenSpecMem mem n io subOp a) ∧
    (∀ a, inRange a (io + 96#64, 24#64) →
      nvmeV2FrozenSpecMem mPre n io subOp a = nvmeV2FrozenSpecMem mem n io subOp a) := by
  dsimp only
  have hw := hdisj.1
  have hio := hdisj.2.1
  have hnNat : (world + 8192#64).toNat = world.toNat + 8192 := by
    rw [BitVec.toNat_add, show (8192#64 : BitVec 64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hnvmeRead : ∀ off : Nat, off + 8 ≤ 4096 →
      readU64 (memPreCheckEvent3 mem io) (world + 8192#64 + BitVec.ofNat 64 off) =
      readU64 mem (world + 8192#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    have heq : world + 8192#64 + BitVec.ofNat 64 off = world + BitVec.ofNat 64 (8192 + off) := by
      rw [BitVec.add_assoc, show (8192#64 : BitVec 64) + BitVec.ofNat 64 off = BitVec.ofNat 64 (8192 + off) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]
    rw [heq]; exact readU64_memPreCheck_world mem hdisj (by omega)
  have hq0 : readU64 (memPreCheckEvent3 mem io) (world + 8192#64) = readU64 mem (world + 8192#64) := by
    simpa using hnvmeRead 0 (by omega)
  have hn8  := hnvmeRead 8  (by omega)
  have hn16 := hnvmeRead 16 (by omega)
  have hn24 := hnvmeRead 24 (by omega)
  have hn32 := hnvmeRead 32 (by omega)
  have hn40 := hnvmeRead 40 (by omega)
  have hn48 := hnvmeRead 48 (by omega)
  have hio32 := readU64_memPreCheck_io_upper mem hio (off := 32) (by omega) (by omega)
  have hio40 := readU64_memPreCheck_io_upper mem hio (off := 40) (by omega) (by omega)
  have hio48 := readU64_memPreCheck_io_upper mem hio (off := 48) (by omega) (by omega)
  have hio56 := readU64_memPreCheck_io_upper mem hio (off := 56) (by omega) (by omega)
  have hio64 := readU64_memPreCheck_io_upper mem hio (off := 64) (by omega) (by omega)
  have hcqe16 : ∀ (delta : Nat), delta + 2 ≤ 16 →
      readU16 (memPreCheckEvent3 mem io)
        (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64) + BitVec.ofNat 64 delta) =
      readU16 mem
        (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64) + BitVec.ofNat 64 delta) := by
    intro delta hdelta
    have hidx : (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat ≤ 15 := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have h1088 : (world + 8192#64 + 1088#64).toNat = world.toNat + 9280 := by
      rw [BitVec.toNat_add, hnNat, show (1088#64 : BitVec 64).toNat = 1088 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmul : (16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64)).toNat =
        16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat := by
      rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hcqe : (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64)).toNat =
        world.toNat + 9280 + 16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat := by
      rw [BitVec.toNat_add, h1088, hmul, Nat.mod_eq_of_lt (by omega)]
    have hbase : (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64) + BitVec.ofNat 64 delta).toNat =
        world.toNat + 9280 + 16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat + delta := by
      rw [BitVec.toNat_add, hcqe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbase1 : (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64) + BitVec.ofNat 64 delta + 1#64).toNat =
        world.toNat + 9280 + 16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat + delta + 1 := by
      rw [BitVec.toNat_add, hbase, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    apply readU16_congr_bytes
    · exact memPreCheckEvent3_eq_world mem hdisj (by omega)
    · exact memPreCheckEvent3_eq_world mem hdisj (by omega)
  have hvalidEq : nvmeV2ValidSubmitB (memPreCheckEvent3 mem io) (world + 8192#64) io =
      nvmeV2ValidSubmitB mem (world + 8192#64) io := by
    unfold nvmeV2ValidSubmitB; rw [hio32, hio40, hio48, hio56, hio64, hn32]
  have hphaseEq : nvmeV2PhaseMatchesB (memPreCheckEvent3 mem io) (world + 8192#64) =
      nvmeV2PhaseMatchesB mem (world + 8192#64) := by
    unfold nvmeV2PhaseMatchesB; dsimp only; rw [hn16, hn24, hcqe16 14 (by omega)]
  have hsfEq : nvmeV2SfZeroB (memPreCheckEvent3 mem io) (world + 8192#64) =
      nvmeV2SfZeroB mem (world + 8192#64) := by
    unfold nvmeV2SfZeroB; dsimp only; rw [hn16, hcqe16 14 (by omega)]
  have hpoint : ∀ a : BitVec 64, memPreCheckEvent3 mem io a = mem a →
      nvmeV2FrozenSpecMem (memPreCheckEvent3 mem io) (world + 8192#64) io subOp a =
      nvmeV2FrozenSpecMem mem (world + 8192#64) io subOp a := by
    intro a ha
    unfold nvmeV2FrozenSpecMem
    rw [hq0, hvalidEq, hn40, hn48, hphaseEq]
    split
    · split
      · split
        · split
          · unfold nvmeV2ExpectedSubmitAcceptMem
            rw [hio32, hio40, hio48, hio56, hio64, hn8, hn40]
            exact writeU64_congr_at (writeU64_congr_at (writeU64_congr_at (writeU64_congr_at
              (writeU64_congr_at (writeU32_congr_at (writeU32_congr_at (writeU64_congr_at
                (writeU64_congr_at (writeU64_congr_at (writeU64_congr_at (writeU64_congr_at
                  (writeU32_congr_at (writeU32_congr_at ha)))))))))))))
          · exact ha
        · exact ha
      · split
        · split
          · unfold nvmeV2ExpectedPollConsumeMem
            rw [hn16, hn24, hn48, hcqe16 12 (by omega)]
            exact writeU64_congr_at (writeU64_congr_at (writeU64_congr_at
              (writeU64_congr_at (writeU64_congr_at (writeU64_congr_at ha)))))
          · exact ha
        · exact ha
    · exact ha
  refine ⟨?_, ?_, ?_⟩
  · unfold nvmeV2FrozenSpecRet; rw [hq0, hvalidEq, hn40, hn48, hphaseEq, hsfEq]
  · intro a ha
    apply hpoint a
    apply memPreCheckEvent3_eq_world mem hdisj
    unfold inRange inRangeB nvmeStateRange at ha
    simp only [BitVec.ult, decide_eq_true_eq] at ha
    have h4k : (4096#64 : BitVec 64).toNat = 4096 := rfl
    rw [BitVec.toNat_sub, hnNat, h4k] at ha
    have haLt := a.isLt
    by_cases hge : world.toNat + 8192 ≤ a.toNat
    · have hmod : (2 ^ 64 - (world.toNat + 8192) + a.toNat) % 2 ^ 64 = a.toNat - (world.toNat + 8192) := by
        have : 2 ^ 64 - (world.toNat + 8192) + a.toNat = 2 ^ 64 + (a.toNat - (world.toNat + 8192)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at ha; omega
    · have hmod : (2 ^ 64 - (world.toNat + 8192) + a.toNat) % 2 ^ 64 = 2 ^ 64 - (world.toNat + 8192) + a.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at ha; omega
  · intro a ha
    apply hpoint a
    apply memPreCheckEvent3_eq_outside mem hio
    unfold inRange inRangeB at ha
    simp only [BitVec.ult, decide_eq_true_eq] at ha
    have h96 : (io + 96#64).toNat = io.toNat + 96 := by
      rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [BitVec.toNat_sub, h96, h24] at ha
    have haLt := a.isLt
    by_cases hge : io.toNat + 96 ≤ a.toNat
    · right; omega
    · have hmod : (2 ^ 64 - (io.toNat + 96) + a.toNat) % 2 ^ 64 = 2 ^ 64 - (io.toNat + 96) + a.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at ha; omega

/-- Concrete field readbacks for `nvmeV2ExpectedSubmitAcceptMem` (`io[104] = cid`,
`io[112] = new_tail`, `n[8] = new_tail`, `n[40] = sub0 + 1`, plus key SQE words). -/
theorem nvmeV2ExpectedSubmitAcceptMem_fields (m : Mem) {n io : BitVec 64}
    (hlay : NvmeV2IoLayout n io) (hnowrapN : n.toNat + 4096 < 2 ^ 64) (hnowrapIo : io.toNat + 128 < 2 ^ 64) :
    let m'      := nvmeV2ExpectedSubmitAcceptMem m n io
    let sq_tail := readU64 m (n + 8#64)
    let sub0    := readU64 m (n + 40#64)
    let cid     := sub0 &&& 0xFFFF#64
    let newTail := (sq_tail + 1#64) &&& 15#64
    let sqeBase := n + 64#64 + 64#64 * (sq_tail &&& 15#64)
    readU64 m' (io + 112#64) = newTail ∧
    readU64 m' (io + 104#64) = cid ∧
    readU64 m' (n + 40#64)   = sub0 + 1#64 ∧
    readU64 m' (n + 8#64)    = newTail ∧
    readU32 m' sqeBase       = BitVec.extractLsb' 0 32 (((cid <<< 16) ||| readU64 m (io + 32#64))) ∧
    readU64 m' (sqeBase + 24#64) = readU64 m (io + 64#64) ∧
    readU64 m' (sqeBase + 40#64) = readU64 m (io + 48#64) := by
  dsimp only [nvmeV2ExpectedSubmitAcceptMem]
  have hidx : (readU64 m (n + 8#64) &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hn64 : (n + 64#64).toNat = n.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmul : (64#64 * (readU64 m (n + 8#64) &&& 15#64)).toNat =
      64 * (readU64 m (n + 8#64) &&& 15#64).toNat := by
    rw [BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hsqe : (n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64)).toNat =
      n.toNat + 64 + 64 * (readU64 m (n + 8#64) &&& 15#64).toNat := by
    rw [BitVec.toNat_add, hn64, hmul, Nat.mod_eq_of_lt (by omega)]
  have hsqeOff : ∀ d : Nat, d ≤ 64 →
      (n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64) + BitVec.ofNat 64 d).toNat =
      n.toNat + 64 + 64 * (readU64 m (n + 8#64) &&& 15#64).toNat + d := by
    intro d hd
    rw [BitVec.toNat_add, hsqe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnOff : ∀ d : Nat, d ≤ 64 → (n + BitVec.ofNat 64 d).toNat = n.toNat + d := by
    intro d hd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hioOff : ∀ d : Nat, d ≤ 120 → (io + BitVec.ofNat 64 d).toNat = io.toNat + d := by
    intro d hd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsep := hlay.2.2
  refine ⟨readU64_writeU64_eq _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hioOff 104 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hioOff 104 (by omega), hioOff 112 (by omega)]; left; omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hnOff 40 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hnOff 40 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 40 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hnOff 40 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hnOff 8 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hnOff 8 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 8 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hnOff 8 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 8 (by omega)]; omega) (by rw [hnOff 40 (by omega)]; omega)
          (by rw [hnOff 8 (by omega), hnOff 40 (by omega)]; left; omega),
        readU64_writeU64_eq]
  · rw [readU32_writeU64_of_nat_disj _ (by omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hnOff 40 (by omega)]; omega)
          (by rw [hnOff 40 (by omega)]; right; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hnOff 8 (by omega)]; omega)
          (by rw [hnOff 8 (by omega)]; right; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hsqeOff 56 (by omega)]; omega)
          (by rw [hsqeOff 56 (by omega)]; left; omega),
        readU32_writeU32_of_nat_disj _ (by omega) (by rw [hsqeOff 52 (by omega)]; omega)
          (by rw [hsqeOff 52 (by omega)]; left; omega),
        readU32_writeU32_of_nat_disj _ (by omega) (by rw [hsqeOff 48 (by omega)]; omega)
          (by rw [hsqeOff 48 (by omega)]; left; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hsqeOff 40 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega)]; left; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hsqeOff 32 (by omega)]; omega)
          (by rw [hsqeOff 32 (by omega)]; left; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hsqeOff 24 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega)]; left; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hsqeOff 16 (by omega)]; omega)
          (by rw [hsqeOff 16 (by omega)]; left; omega),
        readU32_writeU64_of_nat_disj _ (by omega) (by rw [hsqeOff 8 (by omega)]; omega)
          (by rw [hsqeOff 8 (by omega)]; left; omega),
        readU32_writeU32_of_nat_disj _ (by omega) (by rw [hsqeOff 4 (by omega)]; omega)
          (by rw [hsqeOff 4 (by omega)]; left; omega),
        readU32_writeU32_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hnOff 40 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hnOff 40 (by omega)]; right; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hnOff 8 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hnOff 8 (by omega)]; right; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hsqeOff 56 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hsqeOff 56 (by omega)]; left; omega),
        readU64_writeU32_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hsqeOff 52 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hsqeOff 52 (by omega)]; left; omega),
        readU64_writeU32_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hsqeOff 48 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hsqeOff 48 (by omega)]; left; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hsqeOff 40 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hsqeOff 40 (by omega)]; left; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 24 (by omega)]; omega) (by rw [hsqeOff 32 (by omega)]; omega)
          (by rw [hsqeOff 24 (by omega), hsqeOff 32 (by omega)]; left; omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hnOff 40 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hnOff 40 (by omega)]; right; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hnOff 8 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hnOff 8 (by omega)]; right; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hsqeOff 56 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hsqeOff 56 (by omega)]; left; omega),
        readU64_writeU32_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hsqeOff 52 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hsqeOff 52 (by omega)]; left; omega),
        readU64_writeU32_of_nat_disj _ (by rw [hsqeOff 40 (by omega)]; omega) (by rw [hsqeOff 48 (by omega)]; omega)
          (by rw [hsqeOff 40 (by omega), hsqeOff 48 (by omega)]; left; omega),
        readU64_writeU64_eq]

/-- Concrete field readbacks for `nvmeV2ExpectedPollConsumeMem` (`io[96] = c_cid`,
`io[104] = new_head`, `io[112] = new_phase`, `n[16] = new_head`, `n[24] = new_phase`, `n[48] = cmp0 + 1`). -/
theorem nvmeV2ExpectedPollConsumeMem_fields (m : Mem) {n io : BitVec 64}
    (hlay : NvmeV2IoLayout n io) (hnowrapN : n.toNat + 4096 < 2 ^ 64) (hnowrapIo : io.toNat + 128 < 2 ^ 64) :
    let m'        := nvmeV2ExpectedPollConsumeMem m n io
    let cq_head   := readU64 m (n + 16#64)
    let cq_phase  := readU64 m (n + 24#64)
    let cqeBase   := n + 1088#64 + 16#64 * (cq_head &&& 15#64)
    let c_cid     := BitVec.zeroExtend 64 (readU16 m (cqeBase + 12#64))
    let new_head  := (cq_head + 1#64) &&& 15#64
    let new_phase := cq_phase ^^^ (if new_head == 0#64 then 1#64 else 0#64)
    readU64 m' (io + 112#64) = new_phase ∧
    readU64 m' (io + 104#64) = new_head ∧
    readU64 m' (io + 96#64)  = c_cid ∧
    readU64 m' (n + 48#64)   = readU64 m (n + 48#64) + 1#64 ∧
    readU64 m' (n + 24#64)   = new_phase ∧
    readU64 m' (n + 16#64)   = new_head := by
  dsimp only [nvmeV2ExpectedPollConsumeMem]
  have hnOff : ∀ d : Nat, d ≤ 64 → (n + BitVec.ofNat 64 d).toNat = n.toNat + d := by
    intro d hd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hioOff : ∀ d : Nat, d ≤ 120 → (io + BitVec.ofNat 64 d).toNat = io.toNat + d := by
    intro d hd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsep := hlay.2.2
  refine ⟨readU64_writeU64_eq _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hioOff 104 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hioOff 104 (by omega), hioOff 112 (by omega)]; left; omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hioOff 96 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hioOff 96 (by omega), hioOff 112 (by omega)]; left; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hioOff 96 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hioOff 96 (by omega), hioOff 104 (by omega)]; left; omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hnOff 48 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hnOff 48 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 48 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hnOff 48 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 48 (by omega)]; omega) (by rw [hioOff 96 (by omega)]; omega)
          (by rw [hnOff 48 (by omega), hioOff 96 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hnOff 24 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hnOff 24 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 24 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hnOff 24 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 24 (by omega)]; omega) (by rw [hioOff 96 (by omega)]; omega)
          (by rw [hnOff 24 (by omega), hioOff 96 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 24 (by omega)]; omega) (by rw [hnOff 48 (by omega)]; omega)
          (by rw [hnOff 24 (by omega), hnOff 48 (by omega)]; left; omega),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by rw [hnOff 16 (by omega)]; omega) (by rw [hioOff 112 (by omega)]; omega)
          (by rw [hnOff 16 (by omega), hioOff 112 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 16 (by omega)]; omega) (by rw [hioOff 104 (by omega)]; omega)
          (by rw [hnOff 16 (by omega), hioOff 104 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 16 (by omega)]; omega) (by rw [hioOff 96 (by omega)]; omega)
          (by rw [hnOff 16 (by omega), hioOff 96 (by omega)]; rcases hsep with h | h <;> omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 16 (by omega)]; omega) (by rw [hnOff 48 (by omega)]; omega)
          (by rw [hnOff 16 (by omega), hnOff 48 (by omega)]; left; omega),
        readU64_writeU64_of_nat_disj _ (by rw [hnOff 16 (by omega)]; omega) (by rw [hnOff 24 (by omega)]; omega)
          (by rw [hnOff 16 (by omega), hnOff 24 (by omega)]; left; omega),
        readU64_writeU64_eq]

/-! ### `RAConfigOK` for Concrete `realNvmeAuthCfg` & `realComposedCallees` -/

private theorem inAnyRangeSpanB_1_implies_exists_inRange {addr : BitVec 64} {ranges : List MemRange}
    (h : inAnyRangeSpanB addr 1 ranges = true) :
    ∃ r ∈ ranges, inRange addr r := by
  induction ranges with
  | nil => simp [inAnyRangeSpanB] at h
  | cons r rs ih =>
    simp only [inAnyRangeSpanB, Bool.or_eq_true] at h
    rcases h with hr | hrs
    · refine ⟨r, List.mem_cons_self .., ?_⟩
      unfold inRange inRangeB
      unfold inRangeSpanB at hr
      simp only [Bool.and_eq_true, BitVec.ule, BitVec.ult, decide_eq_true_eq] at hr ⊢
      have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
      rw [h1] at hr
      have hsub : (r.2 - BitVec.ofNat 64 1).toNat = r.2.toNat - 1 := by
        rw [BitVec.toNat_sub, h1]; have := r.2.isLt; omega
      rw [hsub] at hr
      omega
    · rcases ih hrs with ⟨r', hr', hin⟩
      exact ⟨r', List.mem_cons_of_mem _ hr', hin⟩

private theorem readU64_congr_of_spanInRanges {a1 : BitVec 64} {len : Nat}
    {readable writable : List MemRange} {m1 m2 : Mem} {off : Nat}
    (hspan : spanInRanges a1 (BitVec.ofNat 64 len) readable)
    (hlenLt : len < 2 ^ 64) (hoff : off + 8 ≤ len)
    (hmem : ∀ a, (∃ r ∈ readable ++ writable, inRange a r) → m1 a = m2 a) :
    readU64 m1 (a1 + BitVec.ofNat 64 off) = readU64 m2 (a1 + BitVec.ofNat 64 off) := by
  rw [← readMem64Le_eq_readU64 m1, ← readMem64Le_eq_readU64 m2]
  apply readMem64Le_congr
  intro k hk
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  have hsub := spanInRanges_subspan hspan (off := off + k) (w := 1) (by omega) (by decide) (by decide)
  obtain ⟨r, hr, hin⟩ := inAnyRangeSpanB_1_implies_exists_inRange hsub
  have haddr : a1 + BitVec.ofNat 64 off + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (off + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr]
  exact hmem _ ⟨r, List.mem_append_left writable hr, hin⟩

private theorem nvmeStateRange_subset_writable {world : BitVec 64} {writable : List MemRange}
    (_hwrap : world.toNat + 16384 < 2 ^ 64)
    (hspan : spanInRanges world 16384#64 writable) :
    ∀ a : BitVec 64, inRangeB a (nvmeStateRange world) = true →
      ∃ r ∈ writable, inRange a r := by
  intro a ha
  unfold nvmeStateRange inRangeB at ha
  simp only [BitVec.ult, decide_eq_true_eq] at ha
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  rw [h4096] at ha
  let d := (a - (world + 8192#64)).toNat
  have hdLt : d < 4096 := ha
  have h16384 : (16384#64 : BitVec 64).toNat = 16384 := rfl
  have hsub := spanInRanges_subspan hspan (off := 8192 + d) (w := 1)
    (by rw [h16384]; omega) (by decide) (by decide)
  obtain ⟨r, hr, hin⟩ := inAnyRangeSpanB_1_implies_exists_inRange hsub
  have haEq : world + BitVec.ofNat 64 (8192 + d) = a := by
    have hsum : BitVec.ofNat 64 (8192 + d) = 8192#64 + (a - (world + 8192#64)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8k : (8192 : Nat) % 2 ^ 64 = 8192 := rfl
      rw [h8k]
    rw [hsum, ← BitVec.add_assoc, BitVec.add_comm (world + 8192#64), BitVec.sub_add_cancel]
  rw [← haEq]
  exact ⟨r, hr, hin⟩

private theorem ioSubRange_subset_writable {io : BitVec 64} {writable : List MemRange}
    {off len : Nat} (hoff : off + len ≤ 128)
    (hspan : spanInRanges io 128#64 writable) :
    ∀ a : BitVec 64, inRange a (io + BitVec.ofNat 64 off, BitVec.ofNat 64 len) →
      ∃ r ∈ writable, inRange a r := by
  intro a ha
  unfold inRange inRangeB at ha
  simp only [BitVec.ult, decide_eq_true_eq] at ha
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hlenNat] at ha
  let d := (a - (io + BitVec.ofNat 64 off)).toNat
  have hdLt : d < len := ha
  have h128 : (128#64 : BitVec 64).toNat = 128 := rfl
  have hsub := spanInRanges_subspan hspan (off := off + d) (w := 1)
    (by rw [h128]; omega) (by decide) (by decide)
  obtain ⟨r, hr, hin⟩ := inAnyRangeSpanB_1_implies_exists_inRange hsub
  have haEq : io + BitVec.ofNat 64 (off + d) = a := by
    have hsum : BitVec.ofNat 64 (off + d) = BitVec.ofNat 64 off + (a - (io + BitVec.ofNat 64 off)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsum, ← BitVec.add_assoc, BitVec.add_comm (io + BitVec.ofNat 64 off), BitVec.sub_add_cancel]
  rw [← haEq]
  exact ⟨r, hr, hin⟩

/-- Proof that `realNvmeAuthCfg` satisfies full `RAConfigOK` (`arityOk`, `memLocal`, `stackDisj`)
for `realComposedCallees` directly from concrete `realCapArena_iface` and `childPre_1 / childPre_3`! -/
theorem realNvmeAuthCfg_ok
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldWrap : init.rdi.toNat + 16384 < 2 ^ 64) :
    RAConfigOK (realNvmeAuthCfg init.rdi) realComposedCallees init writable stackLimit where
  arityOk := by
    intro idx e hget a0 a1 a2 a3 b0 b1 b2 b3 mem h0 h1 h2 h3
    have harity : e.contract.arity = 4 := by
      rcases idx with _ | _ | _ | _ | k
      · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        subst hget
        simp only [realBootInitCallee, realBootInitSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [realNvmeQueueCallee, realNvmeQueueSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_nil] at hget
        cases hget
    rw [harity] at h0 h1 h2 h3
    rw [h0 (by decide), h1 (by decide), h2 (by decide), h3 (by decide)]
  memLocal := by
    intro idx e hget a0 a1 a2 a3 m1 m2 hmem hpreE
    rcases idx with _ | _ | _ | _ | k
    · rfl
    · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      unfold realNvmeAuthCfg
      simp only [show (0 + 1 == 0) = false by decide, show (0 + 1 == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hop : (a2 == 2#64) = true
      · simp only [hop, ↓reduceIte]
        have hpreRaw : SWEntryPreSatRaw childPre_1 a0 a1 a2 a3 init.readable writable := by
          rw [RALinkedCallee.toLinkEntry, realCapArena_precond_eq] at hpreE; exact hpreE
        have hioSpan : spanInRanges a1 64#64 init.readable := by
          have h := hpreRaw.2.1 (1, 64) (by simp [childPre_1])
          simpa [argAt4] using h.2.1
        have h0 := readU64_congr_of_spanInRanges (len := 64) (off := 0) hioSpan (by decide) (by omega) hmem
        have h8 := readU64_congr_of_spanInRanges (len := 64) (off := 8) hioSpan (by decide) (by omega) hmem
        have h16 := readU64_congr_of_spanInRanges (len := 64) (off := 16) hioSpan (by decide) (by omega) hmem
        have h24 := readU64_congr_of_spanInRanges (len := 64) (off := 24) hioSpan (by decide) (by omega) hmem
        have hrc := (realCapArena_iface.2.2 a0 a1 a2 a3 m1 m2 init.readable writable hmem hpreE).2.1
        rw [realCapArena_specRet_eq, realCapArena_specRet_eq] at hrc
        rw [h0, h8, h16, h24, hrc]
      · simp only [hop, Bool.false_eq_true, ↓reduceIte]
    · rfl
    · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      unfold realNvmeAuthCfg
      simp only [show (0 + 1 + 1 + 1 == 0) = false by decide, show (0 + 1 + 1 + 1 == 1) = false by decide,
        show (0 + 1 + 1 + 1 == 2) = false by decide, show (0 + 1 + 1 + 1 == 3) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      have hpreRaw : SWEntryPreSatRaw childPre_3 a0 a1 a2 a3 init.readable writable := by
        rw [RALinkedCallee.toLinkEntry, realNvmeQueue_precond_eq] at hpreE; exact hpreE
      have hioSpan : spanInRanges a1 128#64 init.readable := by
        have h := hpreRaw.2.1 (1, 128) (by simp [childPre_3])
        simpa [argAt4] using h.2.1
      have h0 := readU64_congr_of_spanInRanges (len := 128) (off := 0) hioSpan (by decide) (by omega) hmem
      have h8 := readU64_congr_of_spanInRanges (len := 128) (off := 8) hioSpan (by decide) (by omega) hmem
      have h24 := readU64_congr_of_spanInRanges (len := 128) (off := 24) hioSpan (by decide) (by omega) hmem
      rw [h0, h8, h24]
    · simp only [realComposedCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
        List.getElem?_nil] at hget
      cases hget
  stackDisj := by
    apply protectedRegionsDisjointFromStack_of_subranges_writable hdisj
    intro p hp a ha
    simp only [realNvmeAuthCfg, List.mem_singleton] at hp
    subst hp
    have hworldW : spanInRanges init.rdi 16384#64 writable := by
      have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
      simpa [argAt4] using h.2.2
    exact nvmeStateRange_subset_writable hworldWrap hworldW a ha

/-! ============================================================================
    SECTION 5: Exact `evalWithEvents` Semantics on `event == 3`
               (Wired Directly to Concrete `realComposedCallees`, `childProg_1`, `childProg_3`)
    ============================================================================ -/

private theorem spanOverlapsRangeAux_false_of_all_outside
    {addr : BitVec 64} {rng : MemRange} :
    ∀ (off rem : Nat),
      (∀ k : Nat, off ≤ k → k < off + rem → inRangeB (addr + BitVec.ofNat 64 k) rng = false) →
      spanOverlapsRangeAux addr rng off rem = false
  | _, 0, _ => rfl
  | off, rem + 1, h => by
    simp only [spanOverlapsRangeAux, h off (Nat.le_refl _) (by omega), Bool.false_or]
    exact spanOverlapsRangeAux_false_of_all_outside (off + 1) rem (fun k hk1 hk2 => h k (by omega) (by omega))

private theorem inRangeB_nvme_false_of_nat {world a : BitVec 64}
    (hworld : world.toNat + 16384 < 2 ^ 64)
    (hout : a.toNat < world.toNat + 8192 ∨ world.toNat + 12288 ≤ a.toNat) :
    inRangeB a (nvmeStateRange world) = false := by
  unfold nvmeStateRange inRangeB
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
  have ha := a.isLt
  have h8k : (8192#64 : BitVec 64).toNat = 8192 := rfl
  have h4k : (4096#64 : BitVec 64).toNat = 4096 := rfl
  have hbase : (world + 8192#64).toNat = world.toNat + 8192 := by
    rw [BitVec.toNat_add, h8k, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, hbase, h4k]
  rcases hout with hlt | hge
  · have hmod : (2 ^ 64 - (world.toNat + 8192) + a.toNat) % 2 ^ 64 =
        2 ^ 64 - (world.toNat + 8192) + a.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  · have hmod : (2 ^ 64 - (world.toNat + 8192) + a.toNat) % 2 ^ 64 =
        a.toNat - (world.toNat + 8192) := by
      have : 2 ^ 64 - (world.toNat + 8192) + a.toNat = 2 ^ 64 + (a.toNat - (world.toNat + 8192)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

private theorem spanOverlaps_nvme_false_io {world io : BitVec 64} {off : Nat}
    (hdisj : RootArenaDisjoint world io) (hoff : off + 8 ≤ 128) :
    spanOverlapsRangeB (io + BitVec.ofNat 64 off) 8 (nvmeStateRange world) = false := by
  have hio := hdisj.2.1
  unfold spanOverlapsRangeB
  apply spanOverlapsRangeAux_false_of_all_outside
  intro k _ hk
  apply inRangeB_nvme_false_of_nat hdisj.1
  have hnat : (io + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = io.toNat + off + k := by
    have h1 : (io + BitVec.ofNat 64 off).toNat = io.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnat]
  rcases hdisj.2.2 with hle | hge <;> omega

private theorem spanOverlaps_nvme_false_rootHdr {world : BitVec 64} {off : Nat}
    (hworld : world.toNat + 16384 < 2 ^ 64) (hoff : off + 8 ≤ 64) :
    spanOverlapsRangeB ((world + 0x8c0#64) + BitVec.ofNat 64 off) 8 (nvmeStateRange world) = false := by
  unfold spanOverlapsRangeB
  apply spanOverlapsRangeAux_false_of_all_outside
  intro k _ hk
  apply inRangeB_nvme_false_of_nat hworld
  have h0x : (0x8c0#64 : BitVec 64).toNat = 2240 := rfl
  have h1 : (world + 0x8c0#64).toNat = world.toNat + 2240 := by
    rw [BitVec.toNat_add, h0x, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((world + 0x8c0#64) + BitVec.ofNat 64 off).toNat = world.toNat + 2240 + off := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h3 : ((world + 0x8c0#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = world.toNat + 2240 + off + k := by
    rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h3]; left; omega

private theorem protectedRead_nvme_io_nil {world io : BitVec 64} {off : Nat}
    (hdisj : RootArenaDisjoint world io) (hoff : off + 8 ≤ 128) :
    protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + BitVec.ofNat 64 off) 8 = [] := by
  simp [protectedReadEvents, spanOverlaps_nvme_false_io hdisj hoff]

private theorem protectedWrite_nvme_io_nil {world io val : BitVec 64} {off : Nat}
    (hdisj : RootArenaDisjoint world io) (hoff : off + 8 ≤ 128) :
    protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + BitVec.ofNat 64 off) 8 val = [] := by
  simp [protectedWriteEvents, spanOverlaps_nvme_false_io hdisj hoff]

private theorem protectedRead_nvme_rootHdr_nil {world : BitVec 64} {off : Nat}
    (hworld : world.toNat + 16384 < 2 ^ 64) (hoff : off + 8 ≤ 64) :
    protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + BitVec.ofNat 64 off) 8 = [] := by
  simp [protectedReadEvents, spanOverlaps_nvme_false_rootHdr hworld hoff]

private theorem protectedWrite_nvme_rootHdr_nil {world val : BitVec 64} {off : Nat}
    (hworld : world.toNat + 16384 < 2 ^ 64) (hoff : off + 8 ≤ 64) :
    protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + BitVec.ofNat 64 off) 8 val = [] := by
  simp [protectedWriteEvents, spanOverlaps_nvme_false_rootHdr hworld hoff]

private theorem writeU64_outside_of_span_false {m : Mem} {addr val a : BitVec 64} {rng : MemRange}
    (hfalse : spanOverlapsRangeB addr 8 rng = false)
    (hin : inRange a rng) :
    writeU64 m addr val a = m a := by
  rw [← writeMem64Le_eq_writeU64]
  apply writeMem64Le_outside
  intro k hk heq
  subst heq
  have haux : ∀ off rem, off ≤ k → k < off + rem →
      spanOverlapsRangeAux addr rng off rem = false →
      inRangeB (addr + BitVec.ofNat 64 k) rng = false := by
    intro off rem
    induction rem generalizing off with
    | zero => intro _ hlt; omega
    | succ rem ih =>
      intro hle hlt hf
      simp only [spanOverlapsRangeAux, Bool.or_eq_false_iff] at hf
      by_cases he : k = off
      · subst he; exact hf.1
      · exact ih (off + 1) (by omega) (by omega) hf.2
  have hb := haux 0 8 (by omega) hk hfalse
  unfold inRange at hin
  rw [hb] at hin; exact Bool.noConfusion hin

private theorem requiredNvmeRight_bit_eq (subOp opcode : BitVec 64) :
    (if ((evalScalarBinOp .band (evalScalarBinOp .eq subOp 1#64)
            (evalScalarBinOp .bor (evalScalarBinOp .eq opcode 0#64) (evalScalarBinOp .eq opcode 1#64))) != 0#64) = true
     then 2#64 else 1#64) = requiredNvmeRight subOp opcode := by
  unfold evalScalarBinOp requiredNvmeRight blkRightWrite blkRightRead
  by_cases hsub : (subOp == 1#64) = true
  · by_cases hop0 : (opcode == 0#64) = true
    · have h0 : opcode = 0#64 := eq_of_beq hop0; subst h0; simp [hsub]
    · by_cases hop1 : (opcode == 1#64) = true
      · have h1 : opcode = 1#64 := eq_of_beq hop1; subst h1; simp [hsub]
      · simp [hsub, hop0, hop1]
  · simp [hsub]

private theorem evalSW_nop (cfg lt env w) :
    evalStoreWorldStmtWithEvents cfg lt .nop env w = (env, w, []) := rfl
private theorem evalSW_setConst (cfg lt dst imm env w) :
    evalStoreWorldStmtWithEvents cfg lt (.setConst dst imm) env w = (updateSlot env dst imm, w, []) := rfl
private theorem evalSW_copy (cfg lt dst src env w) :
    evalStoreWorldStmtWithEvents cfg lt (.copy dst src) env w = (updateSlot env dst (env src), w, []) := rfl
private theorem evalSW_binOp (cfg lt op dst lhs rhs env w) :
    evalStoreWorldStmtWithEvents cfg lt (.binOp op dst lhs rhs) env w =
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, []) := rfl
private theorem evalSW_load (cfg lt rc lw dst base idx env w) :
    evalStoreWorldStmtWithEvents cfg lt (.load rc lw dst base idx) env w =
    (updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w,
     protectedReadEvents cfg.protectedRegions (env base + env idx) lw.byteWidth) := rfl
private theorem evalSW_store (cfg lt rc sw base idx val env w) :
    evalStoreWorldStmtWithEvents cfg lt (.store rc sw base idx val) env w =
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) },
     protectedWriteEvents cfg.protectedRegions (env base + env idx) sw.byteWidth (env val)) := rfl
private theorem evalSW_callSW (cfg lt dst idx h args env w) :
    evalStoreWorldStmtWithEvents cfg lt (.callSW dst idx h args) env w =
    match lt[idx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 w.mem),
       { mem := e.contract.specMem a0 a1 a2 a3 w.mem },
       cfg.calleeEvents idx a0 a1 a2 a3 w.mem)
    | none => (env, w, []) := rfl
private theorem evalSW_pair (cfg lt s1 s2 env w) :
    evalStoreWorldStmtWithEvents cfg lt (.pair s1 s2) env w =
    match evalStoreWorldStmtWithEvents cfg lt s1 env w with
    | (env1, w1, ev1) =>
      match evalStoreWorldStmtWithEvents cfg lt s2 env1 w1 with
      | (env2, w2, ev2) => (env2, w2, ev1 ++ ev2) := rfl
private theorem evalSW_ifNz_false (cfg lt cond t e env w) (h : (env cond != 0#64) = false) :
    evalStoreWorldStmtWithEvents cfg lt (.ifNz cond t e) env w =
    evalStoreWorldStmtWithEvents cfg lt e env w := by
  simp only [evalStoreWorldStmtWithEvents, h, Bool.false_eq_true, ↓reduceIte]
private theorem evalSW_ifNz_true (cfg lt cond t e env w) (h : (env cond != 0#64) = true) :
    evalStoreWorldStmtWithEvents cfg lt (.ifNz cond t e) env w =
    evalStoreWorldStmtWithEvents cfg lt t env w := by
  simp only [evalStoreWorldStmtWithEvents, h, ↓reduceIte]

private def stmtLeft : StoreWorldStmt → StoreWorldStmt
  | .pair s1 _ => s1
  | s => s
private def stmtRight : StoreWorldStmt → StoreWorldStmt
  | .pair _ s2 => s2
  | s => s
private def stmtIfThen : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ t _ => t
  | s => s
private def stmtIfElse : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ _ e => e
  | s => s

private def sPreamble1 : StoreWorldStmt := stmtLeft osStepRootNvmeAuthProg.body
private def sPreamble2 : StoreWorldStmt := stmtLeft (stmtRight osStepRootNvmeAuthProg.body)
private def sPreamble3 : StoreWorldStmt := stmtLeft (stmtRight (stmtRight osStepRootNvmeAuthProg.body))
private def sRestBody  : StoreWorldStmt := stmtRight (stmtRight (stmtRight osStepRootNvmeAuthProg.body))
private def sEv0If     : StoreWorldStmt := stmtLeft (stmtRight (stmtLeft sRestBody))
private def sEv0Branch : StoreWorldStmt := stmtIfThen sEv0If
private def sAfter0    : StoreWorldStmt := stmtIfElse sEv0If
private def sEv1Branch : StoreWorldStmt := stmtIfThen (stmtRight sAfter0)
private def sAfter1    : StoreWorldStmt := stmtIfElse (stmtRight sAfter0)
private def sEv2Branch : StoreWorldStmt := stmtIfThen (stmtRight sAfter1)
private def sAfter2    : StoreWorldStmt := stmtIfElse (stmtRight sAfter1)
private def sEv3Branch : StoreWorldStmt := stmtIfThen (stmtRight sAfter2)
private def sEpiTail   : StoreWorldStmt := stmtRight sRestBody

private theorem osStepRootNvmeAuthBody_decomp :
    osStepRootNvmeAuthProg.body =
    .pair sPreamble1 (.pair sPreamble2 (.pair sPreamble3 sRestBody)) := rfl

private theorem sRestBody_eq :
    sRestBody =
    .pair
      (.pair
        (.binOp .eq 43 2 4)
        (.pair
          (.ifNz 43 sEv0Branch
            (.pair (.binOp .eq 59 2 5)
              (.ifNz 59 sEv1Branch
                (.pair (.binOp .eq 87 2 6)
                  (.ifNz 87 sEv2Branch
                    (.pair (.binOp .eq 106 2 7)
                      (.ifNz 106 sEv3Branch (.copy 42 26))))))))
          (.load .ram .u64 119 35 10)))
      sEpiTail := rfl

private theorem sEpiTail_eq :
    sEpiTail =
    .pair (.binOp .add 120 119 5)
      (.pair (.store .ram .u64 35 10 120)
             (.store .ram .u64 1 24 42)) := rfl

private theorem eval_preamble_event3 (world io arg3 : BitVec 64) (mem : Mem)
    (hdisj : RootArenaDisjoint world io) :
    let cfg := realNvmeAuthCfg world
    let lt  := realComposedCallees.map RALinkedCallee.toLinkEntry
    let r1  := evalStoreWorldStmtWithEvents cfg lt sPreamble1 (initSlotEnv world io 3#64 arg3) { mem := mem }
    let r2  := evalStoreWorldStmtWithEvents cfg lt sPreamble2 r1.1 r1.2.1
    let r3  := evalStoreWorldStmtWithEvents cfg lt sPreamble3 r2.1 r2.2.1
    r1.2.2 = [] ∧ r2.2.2 = [] ∧ r3.2.2 = [] ∧ r3.2.1 = { mem := mem } ∧
    r3.1 1 = io ∧ r3.1 2 = 3#64 ∧
    r3.1 4 = 0#64 ∧ r3.1 5 = 1#64 ∧ r3.1 6 = 2#64 ∧ r3.1 7 = 3#64 ∧ r3.1 9 = 5#64 ∧
    r3.1 10 = 8#64 ∧ r3.1 11 = 16#64 ∧ r3.1 12 = 24#64 ∧ r3.1 14 = 32#64 ∧ r3.1 24 = 120#64 ∧
    r3.1 26 = 0xfffffffffffffffe#64 ∧ r3.1 27 = 0xffffffffffffffe2#64 ∧
    r3.1 29 = world + 0#64 ∧ r3.1 35 = world + 0x8c0#64 ∧ r3.1 39 = world + 0x2000#64 ∧
    r3.1 40 = readU64 mem (io + 24#64) ∧
    r3.1 41 = readU64 mem (world + 0x8c0#64 + 0#64) ∧
    r3.1 42 = 0xfffffffffffffffe#64 := by
  have hio24R := protectedRead_nvme_io_nil hdisj (off := 24) (by omega)
  have hhdr0R := protectedRead_nvme_rootHdr_nil hdisj.1 (off := 0) (by omega)
  dsimp only
  refine ⟨rfl, rfl, ?_, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  change [] ++ ([] ++ []) ++ (protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 0x18#64) 8 ++
    (protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + 0#64) 8 ++ [])) = []
  rw [hio24R, hhdr0R]; rfl

private theorem eval_sEv3Branch_cases_generic
    (cfg : ProtectedEventConfig) (lt : List LinkEntry)
    (capRet : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64)
    (capMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Mem)
    (nvmeRet : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64)
    (nvmeMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Mem)
    (e1 e3 : LinkEntry)
    (world io : BitVec 64) (mem : Mem) (env : SlotEnv)
    (hprot : cfg.protectedRegions = [(nvmeStateRegionId, nvmeStateRange world)])
    (hev1 : ∀ a0 a1 a3 m, cfg.calleeEvents 1 a0 a1 2#64 a3 m =
      let capSlot := readU64 m (a1 + 0#64)
      let capGen  := readU64 m (a1 + 8#64)
      let scheme  := readU64 m (a1 + 16#64)
      let rights  := readU64 m (a1 + 24#64)
      let objId   := if scheme == schemeBlk then a0 + 8192#64 else scheme
      let req : AuthRequest := {
        principal := capSlot, objectId := objId, generation := capGen, rights := rights
      }
      let rc := capRet a0 a1 2#64 a3 m
      let permitOpt : Option AuthPermit :=
        if rc == 0#64 then
          some { authorityId := capAuthId, principal := capSlot, objectId := objId,
                 generation := capGen, rights := rights }
        else none
      [.invokeAuthority capAuthId req permitOpt])
    (hev3 : ∀ a0 a1 a2 a3 m, cfg.calleeEvents 3 a0 a1 a2 a3 m =
      let capSlot := readU64 m (a1 + 0#64)
      let capGen  := readU64 m (a1 + 8#64)
      let rights  := readU64 m (a1 + 24#64)
      let permitOpt : Option AuthPermit :=
        if a3 == 0#64 then
          some { authorityId := capAuthId, principal := capSlot, objectId := a0,
                 generation := capGen, rights := rights }
        else none
      [.commitProtectedSink nvmeSinkId a0 permitOpt])
    (hlt1 : lt[1]? = some e1) (hlt3 : lt[3]? = some e3)
    (he1Ret : ∀ a0 a1 a2 a3 m, e1.contract.specRet a0 a1 a2 a3 m = capRet a0 a1 a2 a3 m)
    (he1Mem : ∀ a0 a1 a2 a3 m, e1.contract.specMem a0 a1 a2 a3 m = capMem a0 a1 a2 a3 m)
    (hcapCheckMem : ∀ a0 a1 a3 m, capMem a0 a1 2#64 a3 m = m)
    (he3Ret : ∀ a0 a1 a2 a3 m, e3.contract.specRet a0 a1 a2 a3 m = nvmeRet a0 a1 a2 a3 m)
    (he3Mem : ∀ a0 a1 a2 a3 m, e3.contract.specMem a0 a1 a2 a3 m = nvmeMem a0 a1 a2 a3 m)
    (hdisj : RootArenaDisjoint world io)
    (h1 : env 1 = io) (h4 : env 4 = 0#64) (h5 : env 5 = 1#64) (h6 : env 6 = 2#64)
    (h9 : env 9 = 5#64) (h10 : env 10 = 8#64) (h11 : env 11 = 16#64) (h12 : env 12 = 24#64)
    (h14 : env 14 = 32#64) (h24 : env 24 = 120#64)
    (h26 : env 26 = 0xfffffffffffffffe#64) (h27 : env 27 = 0xffffffffffffffe2#64)
    (h29 : env 29 = world + 0#64) (h35 : env 35 = world + 0x8c0#64) (h39 : env 39 = world + 0x2000#64)
    (h40 : env 40 = readU64 mem (io + 24#64)) (h41 : env 41 = readU64 mem (world + 0x8c0#64 + 0#64)) :
    let r      := evalStoreWorldStmtWithEvents cfg lt sEv3Branch env { mem := mem }
    let booted := readU64 mem (world + 0x8c0#64 + 0#64)
    let subOp  := readU64 mem (io + 24#64)
    let opcode := readU64 mem (io + 32#64)
    let capSlot := readU64 mem (io + 0#64)
    let capGen  := readU64 mem (io + 8#64)
    let reqR   := requiredNvmeRight subOp opcode
    let mPre   := memPreCheckEvent3 mem io
    let rc     := capRet (world + 0#64) io 2#64 0#64 mPre
    let req    := mkNvmeAuthRequest world capSlot capGen reqR
    let permit := mkNvmeAuthPermit world capSlot capGen reqR
    (r.1 1 = io ∧ r.1 5 = 1#64 ∧ r.1 10 = 8#64 ∧ r.1 24 = 120#64 ∧ r.1 35 = world + 0x8c0#64) ∧
    (booted = 0#64 → r.1 42 = 0xffffffffffffffe2#64 ∧ r.2.1.mem = mem ∧ r.2.2 = []) ∧
    (booted ≠ 0#64 → subOp ≠ 1#64 → subOp ≠ 2#64 →
      r.1 42 = 0xfffffffffffffffe#64 ∧ r.2.1.mem = mem ∧ r.2.2 = []) ∧
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc ≠ 0#64 →
      r.1 42 = 0xffffffffffffffe2#64 ∧ r.2.1.mem = mPre ∧ r.2.2 = [.invokeAuthority capAuthId req none]) ∧
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc = 0#64 →
      r.1 42 = nvmeRet (world + 8192#64) io subOp 0#64 mPre ∧
      r.2.1.mem = nvmeMem (world + 8192#64) io subOp 0#64 mPre ∧
      r.2.2 = [.invokeAuthority capAuthId req (some permit),
               .commitProtectedSink nvmeSinkId (world + 8192#64) (some permit)]) := by
  have hio32R := protectedRead_nvme_io_nil hdisj (off := 32) (by omega)
  have hio16W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 0x10#64) 8 v = [] :=
    fun v => protectedWrite_nvme_io_nil hdisj (off := 16) (by omega)
  have hio24W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 0x18#64) 8 v = [] :=
    fun v => protectedWrite_nvme_io_nil hdisj (off := 24) (by omega)
  have hpreSlots := readU64_memPreCheck_slots (mem := mem) hdisj.2.1
  have hreqEq := requiredNvmeRight_bit_eq (readU64 mem (io + 24#64)) (readU64 mem (io + 32#64))
  unfold evalScalarBinOp at hreqEq
  have hiteReq :
      (if ((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
           ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
            (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64)) != 0#64) = true
       then 2#64 else 1#64) =
      requiredNvmeRight (readU64 mem (io + 24#64)) (readU64 mem (io + 32#64)) := hreqEq
  have hmemPreEq :
      writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64)
        (if ((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
             ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
              (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64)) != 0#64) = true
         then 2#64 else 1#64) = memPreCheckEvent3 mem io := by
    rw [hiteReq]; rfl
  have hpres : ∀ s, s = 1 ∨ s = 5 ∨ s = 10 ∨ s = 24 ∨ s = 35 →
      (evalStoreWorldStmtWithEvents cfg lt sEv3Branch env { mem := mem }).1 s = env s := by
    intro s hs
    have hnw : X86_64StoreWorldSem.swSlotNotWritten s sEv3Branch = true := by
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hst : ∀ (stmt : StoreWorldStmt) (e : SlotEnv) (w : World),
        X86_64StoreWorldSem.swSlotNotWritten s stmt = true →
        (evalStoreWorldStmtWithEvents cfg lt stmt e w).1 s = e s := by
      intro stmt
      induction stmt with
      | nop | store _ _ _ _ _ | storeBE _ _ _ _ _ => intro _ _ _; rfl
      | setConst dst _ | copy dst _ | binOp _ dst _ _ | load _ _ dst _ _ | loadBE _ _ dst _ _ =>
        intro e w hne
        simp only [X86_64StoreWorldSem.swSlotNotWritten, bne_iff_ne, ne_eq] at hne
        simp [evalStoreWorldStmtWithEvents, updateSlot, beq_false_of_ne (Ne.symm hne)]
      | call dst idx _ _ | callSW dst idx _ _ =>
        intro e w hne
        simp only [X86_64StoreWorldSem.swSlotNotWritten, bne_iff_ne, ne_eq] at hne
        simp only [evalStoreWorldStmtWithEvents]
        cases lt[idx]? with
        | none => rfl
        | some _ => simp [updateSlot, beq_false_of_ne (Ne.symm hne)]
      | ifNz cond t e' iht ihe =>
        intro e w hne
        simp only [X86_64StoreWorldSem.swSlotNotWritten, Bool.and_eq_true] at hne
        simp only [evalStoreWorldStmtWithEvents]
        split
        · exact iht e w hne.1
        · exact ihe e w hne.2
      | forLoop cnt it b ihb =>
        intro e w hne
        simp only [X86_64StoreWorldSem.swSlotNotWritten, Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
        simp only [evalStoreWorldStmtWithEvents]
        have hiter : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
            (NobleAuthorityInterfaceSem.evalSWForIterWithEvents
              (fun i e1 w1 =>
                let r := evalStoreWorldStmtWithEvents cfg lt b e1 w1
                (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2))
              base k e0 w0).1 s = e0 s := by
          intro base k
          induction k generalizing base with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro e0 w0
            simp only [NobleAuthorityInterfaceSem.evalSWForIterWithEvents]
            rw [ihk (base + 1), updateSlot, beq_false_of_ne (Ne.symm hne.1)]
            exact ihb e0 w0 hne.2
        rw [hiter, updateSlot, beq_false_of_ne (Ne.symm hne.1)]
        rfl
      | pair s1 s2 ih1 ih2 =>
        intro e w hne
        simp only [X86_64StoreWorldSem.swSlotNotWritten, Bool.and_eq_true] at hne
        simp only [evalStoreWorldStmtWithEvents]
        rw [ih2 _ _ hne.2, ih1 _ _ hne.1]
    exact hst sEv3Branch env { mem := mem } hnw
  dsimp only
  refine ⟨⟨by rw [hpres 1 (Or.inl rfl), h1],
           by rw [hpres 5 (Or.inr (Or.inl rfl)), h5],
           by rw [hpres 10 (Or.inr (Or.inr (Or.inl rfl))), h10],
           by rw [hpres 24 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h24],
           by rw [hpres 35 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h35]⟩,
          ?_, ?_, ?_, ?_⟩
  · -- (1) Unbooted
    intro hboot0
    unfold sEv3Branch sAfter2 sAfter1 sAfter0 sEv0If sRestBody
    simp only [stmtLeft, stmtRight, stmtIfThen, stmtIfElse, osStepRootNvmeAuthProg]
    rw [evalSW_ifNz_false (h := by rw [h41, hboot0]; decide)]
    simp only [evalSW_copy, updateSlot, beq_self_eq_true, ↓reduceIte, h27]
    exact ⟨trivial, trivial, trivial⟩
  · -- (2) Booted, invalid sub_op
    intro hbootNz hne1 hne2
    have hbootB : (env 41 != 0#64) = true := by rw [h41]; exact bne_iff_ne.mpr hbootNz
    have hsub1 : (readU64 mem (io + 24#64) == 1#64) = false := beq_false_of_ne hne1
    have hsub2 : (readU64 mem (io + 24#64) == 2#64) = false := beq_false_of_ne hne2
    unfold sEv3Branch sAfter2 sAfter1 sAfter0 sEv0If sRestBody
    simp only [stmtLeft, stmtRight, stmtIfThen, stmtIfElse, osStepRootNvmeAuthProg]
    rw [evalSW_ifNz_true (h := hbootB)]
    simp only [evalSW_pair, evalSW_binOp, evalSW_copy, evalSW_ifNz_false,
      updateSlot, evalScalarBinOp, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      h40, h5, h6, h26, hsub1, hsub2,
      show (0#64 ||| 0#64) = 0#64 by decide, show (0#64 != 0#64) = false by decide,
      List.append_nil]
    exact ⟨trivial, trivial, trivial⟩
  · -- (3) Booted, valid sub_op, DENIED CHECK
    intro hbootNz hsubValid hrcNz
    have hbootB : (env 41 != 0#64) = true := by rw [h41]; exact bne_iff_ne.mpr hbootNz
    have hvalidB : ((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) |||
                    (if readU64 mem (io + 24#64) == 2#64 then 1#64 else 0#64) != 0#64) = true := by
      rcases hsubValid with hsub1 | hsub2
      · rw [hsub1]; decide
      · rw [hsub2]; decide
    have hrcB : (capRet (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io) == 0#64) = false :=
      beq_false_of_ne hrcNz
    unfold sEv3Branch sAfter2 sAfter1 sAfter0 sEv0If sRestBody
    simp only [stmtLeft, stmtRight, stmtIfThen, stmtIfElse, osStepRootNvmeAuthProg]
    rw [evalSW_ifNz_true (h := hbootB)]
    by_cases hc115 : (((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
                       ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
                        (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64))) != 0#64) = true
    · have hmEq : writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64) 2#64 = memPreCheckEvent3 mem io := by
        rw [← hmemPreEq]; simp only [hc115, ↓reduceIte]
      simp only [evalSW_pair, evalSW_copy, evalSW_load, evalSW_binOp, evalSW_store,
        evalSW_callSW, evalSW_ifNz_true, evalSW_ifNz_false,
        updateSlot, evalArgAt, readLoadWidth, writeStoreWidth, LoadWidth.byteWidth, StoreWidth.byteWidth,
        evalScalarBinOp, hprot, hev1, hlt1, he1Ret, he1Mem, hcapCheckMem,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        h1, h4, h5, h6, h9, h11, h12, h14, h27, h29, h40,
        hvalidB, hc115, hmEq, hrcB,
        hio32R, hio16W, hio24W,
        show (0#64 != 0#64) = false by decide,
        List.nil_append, List.append_nil]
      refine ⟨trivial, trivial, ?_⟩
      rw [hpreSlots.1, hpreSlots.2.1, hpreSlots.2.2.1, hpreSlots.2.2.2]
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.add_zero, mkNvmeAuthRequest]
    · have hc115F : (((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
                        ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
                         (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64))) != 0#64) = false :=
        Bool.eq_false_iff.mpr hc115
      have hmEq : writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64) 1#64 = memPreCheckEvent3 mem io := by
        rw [← hmemPreEq]; simp only [hc115F, Bool.false_eq_true, ↓reduceIte]
      simp only [evalSW_pair, evalSW_nop, evalSW_copy, evalSW_load, evalSW_binOp, evalSW_store,
        evalSW_callSW, evalSW_ifNz_true, evalSW_ifNz_false,
        updateSlot, evalArgAt, readLoadWidth, writeStoreWidth, LoadWidth.byteWidth, StoreWidth.byteWidth,
        evalScalarBinOp, hprot, hev1, hlt1, he1Ret, he1Mem, hcapCheckMem,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        h1, h4, h5, h6, h9, h11, h12, h14, h27, h29, h40,
        hvalidB, hc115F, hmEq, hrcB,
        hio32R, hio16W, hio24W,
        show (0#64 != 0#64) = false by decide,
        List.nil_append, List.append_nil]
      refine ⟨trivial, trivial, ?_⟩
      rw [hpreSlots.1, hpreSlots.2.1, hpreSlots.2.2.1, hpreSlots.2.2.2]
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.add_zero, mkNvmeAuthRequest]
  · -- (4) Booted, valid sub_op, AUTHORIZED CHECK == 0
    intro hbootNz hsubValid hrcZero
    have hbootB : (env 41 != 0#64) = true := by rw [h41]; exact bne_iff_ne.mpr hbootNz
    have hvalidB : ((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) |||
                    (if readU64 mem (io + 24#64) == 2#64 then 1#64 else 0#64) != 0#64) = true := by
      rcases hsubValid with hsub1 | hsub2
      · rw [hsub1]; decide
      · rw [hsub2]; decide
    unfold sEv3Branch sAfter2 sAfter1 sAfter0 sEv0If sRestBody
    simp only [stmtLeft, stmtRight, stmtIfThen, stmtIfElse, osStepRootNvmeAuthProg]
    rw [evalSW_ifNz_true (h := hbootB)]
    by_cases hc115 : (((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
                       ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
                        (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64))) != 0#64) = true
    · have hmEq : writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64) 2#64 = memPreCheckEvent3 mem io := by
        rw [← hmemPreEq]; simp only [hc115, ↓reduceIte]
      simp only [evalSW_pair, evalSW_copy, evalSW_load, evalSW_binOp, evalSW_store,
        evalSW_callSW, evalSW_ifNz_true,
        updateSlot, evalArgAt, readLoadWidth, writeStoreWidth, LoadWidth.byteWidth, StoreWidth.byteWidth,
        evalScalarBinOp, hprot, hev1, hev3, hlt1, hlt3, he1Ret, he1Mem, hcapCheckMem, he3Ret, he3Mem,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        h1, h4, h5, h6, h9, h11, h12, h14, h29, h39, h40,
        hvalidB, hc115, hmEq, hrcZero,
        hio32R, hio16W, hio24W,
        show (1#64 != 0#64) = true by decide,
        List.nil_append, List.append_nil, List.cons_append]
      refine ⟨trivial, trivial, ?_⟩
      rw [hpreSlots.1, hpreSlots.2.1, hpreSlots.2.2.1, hpreSlots.2.2.2]
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.add_zero, mkNvmeAuthRequest, mkNvmeAuthPermit]
    · have hc115F : (((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
                        ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
                         (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64))) != 0#64) = false :=
        Bool.eq_false_iff.mpr hc115
      have hmEq : writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64) 1#64 = memPreCheckEvent3 mem io := by
        rw [← hmemPreEq]; simp only [hc115F, Bool.false_eq_true, ↓reduceIte]
      simp only [evalSW_pair, evalSW_nop, evalSW_copy, evalSW_load, evalSW_binOp, evalSW_store,
        evalSW_callSW, evalSW_ifNz_true, evalSW_ifNz_false,
        updateSlot, evalArgAt, readLoadWidth, writeStoreWidth, LoadWidth.byteWidth, StoreWidth.byteWidth,
        evalScalarBinOp, hprot, hev1, hev3, hlt1, hlt3, he1Ret, he1Mem, hcapCheckMem, he3Ret, he3Mem,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        h1, h4, h5, h6, h9, h11, h12, h14, h29, h39, h40,
        hvalidB, hc115F, hmEq, hrcZero,
        hio32R, hio16W, hio24W,
        show (1#64 != 0#64) = true by decide,
        List.nil_append, List.append_nil, List.cons_append]
      refine ⟨trivial, trivial, ?_⟩
      rw [hpreSlots.1, hpreSlots.2.1, hpreSlots.2.2.1, hpreSlots.2.2.2]
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.add_zero, mkNvmeAuthRequest, mkNvmeAuthPermit]

private theorem eval_sEv3Branch_cases (world io : BitVec 64) (mem : Mem)
    (env : SlotEnv) (hdisj : RootArenaDisjoint world io)
    (h1 : env 1 = io) (h4 : env 4 = 0#64) (h5 : env 5 = 1#64) (h6 : env 6 = 2#64)
    (h9 : env 9 = 5#64) (h10 : env 10 = 8#64) (h11 : env 11 = 16#64) (h12 : env 12 = 24#64)
    (h14 : env 14 = 32#64) (h24 : env 24 = 120#64)
    (h26 : env 26 = 0xfffffffffffffffe#64) (h27 : env 27 = 0xffffffffffffffe2#64)
    (h29 : env 29 = world + 0#64) (h35 : env 35 = world + 0x8c0#64) (h39 : env 39 = world + 0x2000#64)
    (h40 : env 40 = readU64 mem (io + 24#64)) (h41 : env 41 = readU64 mem (world + 0x8c0#64 + 0#64)) :
    let cfg    := realNvmeAuthCfg world
    let lt     := realComposedCallees.map RALinkedCallee.toLinkEntry
    let r      := evalStoreWorldStmtWithEvents cfg lt sEv3Branch env { mem := mem }
    let booted := readU64 mem (world + 0x8c0#64 + 0#64)
    let subOp  := readU64 mem (io + 24#64)
    let opcode := readU64 mem (io + 32#64)
    let capSlot := readU64 mem (io + 0#64)
    let capGen  := readU64 mem (io + 8#64)
    let reqR   := requiredNvmeRight subOp opcode
    let mPre   := memPreCheckEvent3 mem io
    let rc     := (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 mPre).1
    let req    := mkNvmeAuthRequest world capSlot capGen reqR
    let permit := mkNvmeAuthPermit world capSlot capGen reqR
    (r.1 1 = io ∧ r.1 5 = 1#64 ∧ r.1 10 = 8#64 ∧ r.1 24 = 120#64 ∧ r.1 35 = world + 0x8c0#64) ∧
    (booted = 0#64 → r.1 42 = 0xffffffffffffffe2#64 ∧ r.2.1.mem = mem ∧ r.2.2 = []) ∧
    (booted ≠ 0#64 → subOp ≠ 1#64 → subOp ≠ 2#64 →
      r.1 42 = 0xfffffffffffffffe#64 ∧ r.2.1.mem = mem ∧ r.2.2 = []) ∧
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc ≠ 0#64 →
      r.1 42 = 0xffffffffffffffe2#64 ∧ r.2.1.mem = mPre ∧ r.2.2 = [.invokeAuthority capAuthId req none]) ∧
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc = 0#64 →
      r.1 42 = (evalStoreWorldProg childProg_3 [] (world + 8192#64) io subOp 0#64 mPre).1 ∧
      r.2.1.mem = (evalStoreWorldProg childProg_3 [] (world + 8192#64) io subOp 0#64 mPre).2 ∧
      r.2.2 = [.invokeAuthority capAuthId req (some permit),
               .commitProtectedSink nvmeSinkId (world + 8192#64) (some permit)]) :=
  eval_sEv3Branch_cases_generic
    (realNvmeAuthCfg world) (realComposedCallees.map RALinkedCallee.toLinkEntry)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).1)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).2)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg childProg_3 [] a0 a1 a2 a3 m).1)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg childProg_3 [] a0 a1 a2 a3 m).2)
    realCapArenaCallee.toLinkEntry realNvmeQueueCallee.toLinkEntry
    world io mem env
    (realNvmeAuthCfg_protectedRegions world)
    (realNvmeAuthCfg_calleeEvents_1_check world)
    (realNvmeAuthCfg_calleeEvents_3 world)
    realLinkTable_get1 realLinkTable_get3
    realCapArena_linkEntry_specRet realCapArena_linkEntry_specMem
    child1_check_mem_eq
    realNvmeQueue_linkEntry_specRet realNvmeQueue_linkEntry_specMem
    hdisj h1 h4 h5 h6 h9 h10 h11 h12 h14 h24 h26 h27 h29 h35 h39 h40 h41

private theorem updateSlot_four_ne (e : SlotEnv) (s : Nat)
    (h43 : s ≠ 43) (h59 : s ≠ 59) (h87 : s ≠ 87) (h106 : s ≠ 106) :
    updateSlot (updateSlot (updateSlot (updateSlot e 43 0#64) 59 0#64) 87 0#64) 106 1#64 s = e s := by
  simp only [updateSlot, beq_false_of_ne h43, beq_false_of_ne h59, beq_false_of_ne h87,
    beq_false_of_ne h106, Bool.false_eq_true, ↓reduceIte]

private theorem eval_restBody_event3 (world io : BitVec 64) (mem : Mem)
    (env3 : SlotEnv) (hdisj : RootArenaDisjoint world io)
    (hp2 : env3 2 = 3#64) (hp4 : env3 4 = 0#64) (hp5 : env3 5 = 1#64)
    (hp6 : env3 6 = 2#64) (hp7 : env3 7 = 3#64)
    (rEv3 : SlotEnv × World × List ProtectedEvent)
    (hrEv3 : evalStoreWorldStmtWithEvents (realNvmeAuthCfg world)
      (realComposedCallees.map RALinkedCallee.toLinkEntry) sEv3Branch
      (updateSlot (updateSlot (updateSlot (updateSlot env3 43 0#64) 59 0#64) 87 0#64) 106 1#64)
      { mem := mem } = rEv3)
    (hpres : rEv3.1 1 = io ∧ rEv3.1 5 = 1#64 ∧ rEv3.1 10 = 8#64 ∧
             rEv3.1 24 = 120#64 ∧ rEv3.1 35 = world + 0x8c0#64) :
    let cfg   := realNvmeAuthCfg world
    let lt    := realComposedCallees.map RALinkedCallee.toLinkEntry
    let rRest := evalStoreWorldStmtWithEvents cfg lt sRestBody env3 { mem := mem }
    rRest.1 42 = rEv3.1 42 ∧
    rRest.2.1.mem = writeU64 (writeU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64)
      (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64) + 1#64)) (io + 120#64) (rEv3.1 42) ∧
    rRest.2.2 = rEv3.2.2 := by
  have hio120W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 120#64) 8 v = [] :=
    fun v => protectedWrite_nvme_io_nil hdisj (off := 120) (by omega)
  have hhdr8R := protectedRead_nvme_rootHdr_nil hdisj.1 (off := 8) (by omega)
  have hhdr8W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + 8#64) 8 v = [] :=
    fun v => protectedWrite_nvme_rootHdr_nil hdisj.1 (off := 8) (by omega)
  let cfg := realNvmeAuthCfg world
  let lt := realComposedCallees.map RALinkedCallee.toLinkEntry
  have hDispIf :
      evalStoreWorldStmtWithEvents cfg lt
        (.ifNz 43 sEv0Branch
          (.pair (.binOp .eq 59 2 5)
            (.ifNz 59 sEv1Branch
              (.pair (.binOp .eq 87 2 6)
                (.ifNz 87 sEv2Branch
                  (.pair (.binOp .eq 106 2 7)
                    (.ifNz 106 sEv3Branch (.copy 42 26))))))))
        (updateSlot env3 43 0#64) { mem := mem } = rEv3 := by
    rw [evalSW_ifNz_false (h := by simp [updateSlot])]
    rw [evalSW_pair, evalSW_binOp]; dsimp only
    have heq59 : evalScalarBinOp .eq (updateSlot env3 43 0#64 2) (updateSlot env3 43 0#64 5) = 0#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp5]; decide
    rw [heq59, evalSW_ifNz_false (h := by simp [updateSlot])]
    rw [evalSW_pair, evalSW_binOp]; dsimp only
    have heq87 : evalScalarBinOp .eq (updateSlot (updateSlot env3 43 0#64) 59 0#64 2)
        (updateSlot (updateSlot env3 43 0#64) 59 0#64 6) = 0#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp6]; decide
    rw [heq87, evalSW_ifNz_false (h := by simp [updateSlot])]
    rw [evalSW_pair, evalSW_binOp]; dsimp only
    have heq106 : evalScalarBinOp .eq (updateSlot (updateSlot (updateSlot env3 43 0#64) 59 0#64) 87 0#64 2)
        (updateSlot (updateSlot (updateSlot env3 43 0#64) 59 0#64) 87 0#64 7) = 1#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp7]; decide
    rw [heq106, evalSW_ifNz_true (h := by simp [updateSlot])]
    rw [hrEv3]
    simp only [List.nil_append]
  have hMain :
      evalStoreWorldStmtWithEvents cfg lt
        (.pair (.binOp .eq 43 2 4)
          (.pair (.ifNz 43 sEv0Branch
            (.pair (.binOp .eq 59 2 5)
              (.ifNz 59 sEv1Branch
                (.pair (.binOp .eq 87 2 6)
                  (.ifNz 87 sEv2Branch
                    (.pair (.binOp .eq 106 2 7)
                      (.ifNz 106 sEv3Branch (.copy 42 26))))))))
            (.load .ram .u64 119 35 10)))
        env3 { mem := mem } =
      (updateSlot rEv3.1 119 (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64)),
       rEv3.2.1, rEv3.2.2) := by
    rcases hpres with ⟨_, _, he10, _, he35⟩
    rw [evalSW_pair, evalSW_binOp]; dsimp only
    have heq43 : evalScalarBinOp .eq (env3 2) (env3 4) = 0#64 := by rw [hp2, hp4]; decide
    rw [heq43, evalSW_pair, hDispIf]
    simp only [evalSW_load, readLoadWidth, LoadWidth.byteWidth, he35, he10,
      cfg, realNvmeAuthCfg_protectedRegions, hhdr8R, List.nil_append, List.append_nil]
  have hWholeRest :
      evalStoreWorldStmtWithEvents cfg lt sRestBody env3 { mem := mem } =
      (updateSlot (updateSlot rEv3.1 119 (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64))) 120
         (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64) + 1#64),
       { mem := writeU64 (writeU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64)
           (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64) + 1#64)) (io + 120#64) (rEv3.1 42) },
       rEv3.2.2) := by
    rcases hpres with ⟨he1, he5, he10, he24, he35⟩
    rw [sRestBody_eq, evalSW_pair, hMain, sEpiTail_eq]
    simp only [evalSW_pair, evalSW_binOp, evalSW_store,
      writeStoreWidth, StoreWidth.byteWidth, evalScalarBinOp,
      updateSlot, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      he1, he5, he10, he24, he35,
      cfg, realNvmeAuthCfg_protectedRegions, hhdr8W, hio120W, List.append_nil]
  dsimp only
  change (evalStoreWorldStmtWithEvents cfg lt sRestBody env3 { mem := mem }).1 42 = _ ∧ _
  rw [hWholeRest]
  simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial⟩

private theorem evalWithEvents_from_decomp
    (cfg : ProtectedEventConfig) (lt : List LinkEntry)
    (world io arg3 : BitVec 64) (mem : Mem)
    (env1 env2 env3 : SlotEnv) (w1 w2 : World) (rRest : SlotEnv × World × List ProtectedEvent)
    (h1 : evalStoreWorldStmtWithEvents cfg lt sPreamble1 (initSlotEnv world io 3#64 arg3) { mem := mem } = (env1, w1, []))
    (h2 : evalStoreWorldStmtWithEvents cfg lt sPreamble2 env1 w1 = (env2, w2, []))
    (h3 : evalStoreWorldStmtWithEvents cfg lt sPreamble3 env2 w2 = (env3, { mem := mem }, []))
    (h4 : evalStoreWorldStmtWithEvents cfg lt sRestBody env3 { mem := mem } = rRest) :
    (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).1 = rRest.1 42 ∧
    (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).2.1 = rRest.2.1.mem ∧
    (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).2.2 = rRest.2.2 := by
  have heq : evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem =
      (rRest.1 42, rRest.2.1.mem, rRest.2.2) := by
    unfold evalWithEvents
    change (let r := evalStoreWorldStmtWithEvents cfg lt osStepRootNvmeAuthProg.body
              (initSlotEnv world io 3#64 arg3) { mem := mem }
            (r.1 42, r.2.1.mem, r.2.2)) = _
    rw [osStepRootNvmeAuthBody_decomp]
    simp only [evalSW_pair, h1, h2, h3, h4, List.nil_append]
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-- Core symbolic reduction of `osStepRootNvmeAuthProg` on `event == 3#64` against the CONCRETE
4 certified children (`realComposedCallees` / `childProg_1` / `childProg_3`), producing exact
return values, exact post-memory on `nvmeStateRange world`, `io[96..120)`, `io[120]`, and exact
protected event traces for ALL 4 sub-cases! -/
theorem evalWithEvents_event3 (world io arg3 : BitVec 64) (mem : Mem)
    (hworldIo : RootWorldIoDisjoint world io) :
    let linkTable := realComposedCallees.map RALinkedCallee.toLinkEntry
    let r         := evalWithEvents (realNvmeAuthCfg world) osStepRootNvmeAuthProg linkTable world io 3#64 arg3 mem
    let booted    := readU64 mem (world + 0x8c0#64 + 0#64)
    let subOp     := readU64 mem (io + 24#64)
    let opcode    := readU64 mem (io + 32#64)
    let capSlot   := readU64 mem (io + 0#64)
    let capGen    := readU64 mem (io + 8#64)
    let reqR      := requiredNvmeRight subOp opcode
    let mPre      := memPreCheckEvent3 mem io
    let rc        := (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 mPre).1
    let req       := mkNvmeAuthRequest world capSlot capGen reqR
    let permit    := mkNvmeAuthPermit world capSlot capGen reqR
    -- (1) Unbooted (`booted == 0`)
    (booted = 0#64 →
      r.1 = 0xffffffffffffffe2#64 ∧
      r.2.2 = [] ∧
      ∀ a, inRange a (nvmeStateRange world) → r.2.1 a = mem a) ∧
    -- (2) Booted, invalid `sub_op` (`sub_op ≠ 1 ∧ sub_op ≠ 2`)
    (booted ≠ 0#64 → subOp ≠ 1#64 → subOp ≠ 2#64 →
      r.1 = 0xfffffffffffffffe#64 ∧
      r.2.2 = [] ∧
      ∀ a, inRange a (nvmeStateRange world) → r.2.1 a = mem a) ∧
    -- (3) Booted, valid `sub_op`, DENIED / REVOKED / INSUFFICIENT-RIGHT `CHECK` (`rc ≠ 0`)
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc ≠ 0#64 →
      r.1 = 0xffffffffffffffe2#64 ∧
      r.2.2 = [.invokeAuthority capAuthId req none] ∧
      ∀ a, inRange a (nvmeStateRange world) → r.2.1 a = mem a) ∧
    -- (4) Booted, valid `sub_op`, AUTHORIZED `CHECK == 0`
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc = 0#64 →
      r.1 = (evalStoreWorldProg childProg_3 [] (world + 8192#64) io subOp 0#64 mPre).1 ∧
      r.1 = nvmeV2FrozenSpecRet mem (world + 8192#64) io subOp ∧
      r.2.2 = [.invokeAuthority capAuthId req (some permit),
               .commitProtectedSink nvmeSinkId (world + 8192#64) (some permit)] ∧
      (∀ a, inRange a (nvmeStateRange world) →
        r.2.1 a = nvmeV2FrozenSpecMem mem (world + 8192#64) io subOp a) ∧
      (∀ a, inRange a (io + 96#64, 24#64) →
        r.2.1 a = nvmeV2FrozenSpecMem mem (world + 8192#64) io subOp a) ∧
      readU64 r.2.1 (io + 120#64) = r.1) := by
  have hdisj := hworldIo.toArenaDisjoint
  have hS_io16 := spanOverlaps_nvme_false_io hdisj (off := 16) (by omega)
  have hS_io24 := spanOverlaps_nvme_false_io hdisj (off := 24) (by omega)
  have hS_io120 := spanOverlaps_nvme_false_io hdisj (off := 120) (by omega)
  have hS_hdr8 := spanOverlaps_nvme_false_rootHdr hdisj.1 (off := 8) (by omega)
  obtain ⟨hpEv1, hpEv2, hpEv3, hpW3,
    hp1, hp2, hp4, hp5, hp6, hp7, hp9, hp10, hp11, hp12, hp14, hp24,
    hp26, hp27, hp29, hp35, hp39, hp40, hp41, _⟩ :=
    eval_preamble_event3 world io arg3 mem hdisj
  let cfg := realNvmeAuthCfg world
  let lt := realComposedCallees.map RALinkedCallee.toLinkEntry
  let r1 := evalStoreWorldStmtWithEvents cfg lt sPreamble1 (initSlotEnv world io 3#64 arg3) { mem := mem }
  let r2 := evalStoreWorldStmtWithEvents cfg lt sPreamble2 r1.1 r1.2.1
  let r3 := evalStoreWorldStmtWithEvents cfg lt sPreamble3 r2.1 r2.2.1
  let envDisp := updateSlot (updateSlot (updateSlot (updateSlot r3.1 43 0#64) 59 0#64) 87 0#64) 106 1#64
  let rEv3 := evalStoreWorldStmtWithEvents cfg lt sEv3Branch envDisp { mem := mem }
  let rRest := evalStoreWorldStmtWithEvents cfg lt sRestBody r3.1 { mem := mem }
  have hEv3 := eval_sEv3Branch_cases world io mem envDisp hdisj
    ((updateSlot_four_ne r3.1 1 (by decide) (by decide) (by decide) (by decide)).trans hp1)
    ((updateSlot_four_ne r3.1 4 (by decide) (by decide) (by decide) (by decide)).trans hp4)
    ((updateSlot_four_ne r3.1 5 (by decide) (by decide) (by decide) (by decide)).trans hp5)
    ((updateSlot_four_ne r3.1 6 (by decide) (by decide) (by decide) (by decide)).trans hp6)
    ((updateSlot_four_ne r3.1 9 (by decide) (by decide) (by decide) (by decide)).trans hp9)
    ((updateSlot_four_ne r3.1 10 (by decide) (by decide) (by decide) (by decide)).trans hp10)
    ((updateSlot_four_ne r3.1 11 (by decide) (by decide) (by decide) (by decide)).trans hp11)
    ((updateSlot_four_ne r3.1 12 (by decide) (by decide) (by decide) (by decide)).trans hp12)
    ((updateSlot_four_ne r3.1 14 (by decide) (by decide) (by decide) (by decide)).trans hp14)
    ((updateSlot_four_ne r3.1 24 (by decide) (by decide) (by decide) (by decide)).trans hp24)
    ((updateSlot_four_ne r3.1 26 (by decide) (by decide) (by decide) (by decide)).trans hp26)
    ((updateSlot_four_ne r3.1 27 (by decide) (by decide) (by decide) (by decide)).trans hp27)
    ((updateSlot_four_ne r3.1 29 (by decide) (by decide) (by decide) (by decide)).trans hp29)
    ((updateSlot_four_ne r3.1 35 (by decide) (by decide) (by decide) (by decide)).trans hp35)
    ((updateSlot_four_ne r3.1 39 (by decide) (by decide) (by decide) (by decide)).trans hp39)
    ((updateSlot_four_ne r3.1 40 (by decide) (by decide) (by decide) (by decide)).trans hp40)
    ((updateSlot_four_ne r3.1 41 (by decide) (by decide) (by decide) (by decide)).trans hp41)
  have hRest := eval_restBody_event3 world io mem r3.1 hdisj hp2 hp4 hp5 hp6 hp7 rEv3 rfl hEv3.1
  have hfrom := evalWithEvents_from_decomp cfg lt world io arg3 mem
    r1.1 r2.1 r3.1 r1.2.1 r2.2.1 rRest
    (Prod.ext rfl (Prod.ext rfl hpEv1))
    (Prod.ext rfl (Prod.ext rfl hpEv2))
    (Prod.ext rfl (Prod.ext hpW3 hpEv3))
    rfl
  rcases hfrom with ⟨hf1, hf2, hf3⟩
  rcases hRest with ⟨hRest1, hRest2, hRest3⟩
  rcases hEv3 with ⟨_, hU, hI, hD, hA⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb0
    obtain ⟨h42, hm, hev⟩ := hU hb0
    refine ⟨hf1.trans (hRest1.trans h42), hf3.trans (hRest3.trans hev), fun a ha => ?_⟩
    rw [hf2, hRest2, hm, writeU64_outside_of_span_false hS_io120 ha, writeU64_outside_of_span_false hS_hdr8 ha]
  · intro hbNz hne1 hne2
    obtain ⟨h42, hm, hev⟩ := hI hbNz hne1 hne2
    refine ⟨hf1.trans (hRest1.trans h42), hf3.trans (hRest3.trans hev), fun a ha => ?_⟩
    rw [hf2, hRest2, hm, writeU64_outside_of_span_false hS_io120 ha, writeU64_outside_of_span_false hS_hdr8 ha]
  · intro hbNz hsub hrcNz
    obtain ⟨h42, hm, hev⟩ := hD hbNz hsub hrcNz
    refine ⟨hf1.trans (hRest1.trans h42), hf3.trans (hRest3.trans hev), fun a ha => ?_⟩
    rw [hf2, hRest2, hm, writeU64_outside_of_span_false hS_io120 ha, writeU64_outside_of_span_false hS_hdr8 ha]
    change writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64) _ a = mem a
    rw [writeU64_outside_of_span_false hS_io24 ha, writeU64_outside_of_span_false hS_io16 ha]
  · intro hbNz hsub hrc0
    obtain ⟨h42, hm3, hev⟩ := hA hbNz hsub hrc0
    have hfrozen := child3_matches_frozen_spec (memPreCheckEvent3 mem io) (world + 8192#64) io
      (readU64 mem (io + 24#64)) 0#64 hsub
    have hpreEq := nvmeV2FrozenSpec_memPreCheck_eq mem (readU64 mem (io + 24#64)) hworldIo
    dsimp only at hpreEq
    have hretC3 : (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).1 =
        (evalStoreWorldProg childProg_3 [] (world + 8192#64) io (readU64 mem (io + 24#64)) 0#64
          (memPreCheckEvent3 mem io)).1 :=
      hf1.trans (hRest1.trans h42)
    have hretFroz : (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).1 =
        nvmeV2FrozenSpecRet mem (world + 8192#64) io (readU64 mem (io + 24#64)) := by
      rw [hretC3, congrArg Prod.fst hfrozen, hpreEq.1]
    have hw := hworldIo.1
    have hio := hworldIo.2.1
    have hfrozenSnd : (evalStoreWorldProg childProg_3 [] (world + 8192#64) io (readU64 mem (io + 24#64)) 0#64
        (memPreCheckEvent3 mem io)).2 =
        nvmeV2FrozenSpecMem (memPreCheckEvent3 mem io) (world + 8192#64) io (readU64 mem (io + 24#64)) :=
      congrArg Prod.snd hfrozen
    have hio120Nat : (io + 120#64).toNat = io.toNat + 120 := by
      rw [BitVec.toNat_add, show (120#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hhdr8Nat : ((world + 0x8c0#64) + 8#64).toNat = world.toNat + 2248 := by
      have h0x : (world + 0x8c0#64).toNat = world.toNat + 2240 := by
        rw [BitVec.toNat_add, show (0x8c0#64 : BitVec 64).toNat = 2240 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, h0x, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hretC3, hretFroz, hf3.trans (hRest3.trans hev), ?_, ?_, ?_⟩
    · intro a ha
      rw [hf2, hRest2, hm3, writeU64_outside_of_span_false hS_io120 ha,
          writeU64_outside_of_span_false hS_hdr8 ha,
          congrFun hfrozenSnd a, hpreEq.2.1 a ha]
    · intro a ha
      have haBounds : io.toNat + 96 ≤ a.toNat ∧ a.toNat < io.toNat + 120 := by
        unfold inRange inRangeB at ha
        simp only [BitVec.ult, decide_eq_true_eq] at ha
        have h96 : (io + 96#64).toNat = io.toNat + 96 := by
          rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]
        have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
        rw [BitVec.toNat_sub, h96, h24] at ha
        have haLt := a.isLt
        by_cases hge : io.toNat + 96 ≤ a.toNat
        · have hmod : (2 ^ 64 - (io.toNat + 96) + a.toNat) % 2 ^ 64 = a.toNat - (io.toNat + 96) := by
            have : 2 ^ 64 - (io.toNat + 96) + a.toNat = 2 ^ 64 + (a.toNat - (io.toNat + 96)) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at ha; omega
        · have hmod : (2 ^ 64 - (io.toNat + 96) + a.toNat) % 2 ^ 64 = 2 ^ 64 - (io.toNat + 96) + a.toNat :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod] at ha; omega
      rw [hf2, hRest2, hm3,
          writeU64_outside_nat (by omega) (Or.inl (by omega)),
          writeU64_outside_nat (by omega) (by rcases hworldIo.2.2 with h1 | h2 <;> omega),
          congrFun hfrozenSnd a, hpreEq.2.2 a ha]
    · rw [hf2, hRest2, readU64_writeU64_eq, hf1, hRest1]

/-! ============================================================================
    SECTION 6: Prefix-Level Machine Memory & Call-Count Invariants,
               Master E2E Theorems, and CLOSED Top-Level Release Theorem
               `composed_nvme_auth_e2e_closed_certified`
    ============================================================================ -/

def isCallEvent : ProtectedEvent → Bool
  | .invokeAuthority _ _ _     => true
  | .commitProtectedSink _ _ _ => true
  | .writeProtected rid _ _    => rid != nvmeStateRegionId
  | .readProtected _ _         => false

def isNvmeSinkEvent : ProtectedEvent → Bool
  | .commitProtectedSink sid _ _ => sid == nvmeSinkId
  | _                            => false

def isNonCheckOrDirectNvmeWrite : ProtectedEvent → Bool
  | .invokeAuthority aid _ _   => aid != capAuthId
  | .readProtected _ _         => false
  | .writeProtected _ _ _      => true
  | .commitProtectedSink _ _ _ => true

private theorem protectedReadEvents_countP_isCallEvent (world addr : BitVec 64) (w : Nat) :
    (protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] addr w).countP isCallEvent = 0 := by
  unfold protectedReadEvents
  by_cases h : spanOverlapsRangeB addr w (nvmeStateRange world) = true <;> simp [h, isCallEvent]

private theorem protectedWriteEvents_countP_isCallEvent (world addr val : BitVec 64) (w : Nat) :
    (protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] addr w val).countP isCallEvent = 0 := by
  unfold protectedWriteEvents
  by_cases h : spanOverlapsRangeB addr w (nvmeStateRange world) = true <;> simp [h, isCallEvent]

private theorem raNonCallStepEvents_countP_isCallEvent (world : BitVec 64)
    (inst : LinkedX86Inst) (st : RALinkedState) :
    (raNonCallStepEvents (realNvmeAuthCfg world) inst st).countP isCallEvent = 0 := by
  cases inst with
  | callRel32 _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _ => rfl
  | loadMemSub w _ base idx => exact protectedReadEvents_countP_isCallEvent world _ _
  | storeMemSub w base idx src => exact protectedWriteEvents_countP_isCallEvent world _ _ _
  | loadSpillNeg128 _ => exact protectedReadEvents_countP_isCallEvent world _ _
  | storeSpillNeg128 _ => exact protectedWriteEvents_countP_isCallEvent world _ _ _
  | loadSpill32 _ _ => exact protectedReadEvents_countP_isCallEvent world _ _
  | storeSpill32 _ _ => exact protectedWriteEvents_countP_isCallEvent world _ _ _
  | base b =>
    cases b with
    | loadMemIdx _ _ _ | loadSpill _ _ | popReg _ | ret =>
      exact protectedReadEvents_countP_isCallEvent world _ _
    | storeMemIdx _ _ _ | storeSpill _ _ | pushReg _ =>
      exact protectedWriteEvents_countP_isCallEvent world _ _ _
    | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _ | xorSelf32 _
    | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
    | shiftCl _ _ | shiftImm8 _ _ _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _
    | testSelf _ | incReg _ | setccAl _ | movzxAl _ | jccRel32 _ _ | jmpRel32 _ => rfl

private theorem stepRANonCall_preserves_callCount {readable writable : List MemRange}
    {inst : LinkedX86Inst} {st st' : RALinkedState} {nextPc : Nat}
    (h : stepRANonCall readable writable inst st nextPc = some st') :
    st'.callCount = st.callCount := by
  cases inst with
  | callRel32 _ => simp [stepRANonCall] at h
  | loadMemSub _ _ _ _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
  | loadSpillNeg128 _ | storeSpillNeg128 _ | loadSpill32 _ _ | storeSpill32 _ _ =>
    simp only [stepRANonCall] at h
    repeat (first | split at h | injection h with h; subst h; rfl | cases h)
  | base b =>
    cases b <;> simp only [stepRANonCall] at h <;>
      repeat (first | split at h | injection h with h; subst h; rfl | cases h)

theorem execRALinkedWithEvents_callCount_eq (world : BitVec 64)
    {image : List UInt8} {readable writable : List MemRange} {havoc : RAHavoc}
    {steps : Nat} {machEvs : List ProtectedEvent} {s0 st : RALinkedState}
    (hex : ExecRALinkedWithEvents (realNvmeAuthCfg world) image realComposedCallees
      readable writable havoc steps machEvs s0 st) :
    st.callCount = s0.callCount + machEvs.countP isCallEvent := by
  induction hex with
  | refl s => simp
  | @step n ev1 ev2 sa sb sc hs _ ih =>
    rw [ih, List.countP_append]
    cases hs with
    | nonCall _ _ inst nextPc _ _ hstep =>
      rw [stepRANonCall_preserves_callCount hstep,
          raNonCallStepEvents_countP_isCallEvent world inst sa]
      omega
    | callRel32 _ _ nextPc _ calleeIdx lc _ _ _ _ _ _ _ hgetLc _ _ _ _ _ =>
      have hcnt1 : ((realNvmeAuthCfg world).calleeEvents calleeIdx
          (sa.regs .rdi) (sa.regs .rsi) (sa.regs .rdx) (sa.regs .rcx)
          (writeMem64Le sa.mem (sa.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc))).countP isCallEvent = 1 := by
        rcases calleeIdx with _ | _ | _ | _ | k
        · rw [realNvmeAuthCfg_calleeEvents_0]
          simp [bootInitProtected, isCallEvent, nvmeBootInitRegionId, nvmeStateRegionId]
        · by_cases hop : (sa.regs .rdx == 2#64) = true
          · have hopEq : sa.regs .rdx = 2#64 := eq_of_beq hop
            rw [hopEq, realNvmeAuthCfg_calleeEvents_1_check]
            simp [isCallEvent]
          · have hne : (sa.regs .rdx == 2#64) = false := Bool.eq_false_iff.mpr hop
            rw [realNvmeAuthCfg_calleeEvents_1_other _ _ _ _ _ _ hne]
            simp [isCallEvent, capArenaRegionId, nvmeStateRegionId]
        · rw [realNvmeAuthCfg_calleeEvents_2]; simp [isCallEvent]
        · rw [realNvmeAuthCfg_calleeEvents_3]; simp [isCallEvent]
        · simp [realComposedCallees] at hgetLc
      dsimp only [raCallStepEvents]
      rw [realNvmeAuthCfg_protectedRegions, List.countP_append, protectedWriteEvents_countP_isCallEvent, hcnt1]
      omega

private theorem writeStoreWidth_outside_of_span_false {m : Mem} {addr val a : BitVec 64}
    {sw : StoreWidth} {rng : MemRange}
    (hfalse : spanOverlapsRangeB addr sw.byteWidth rng = false)
    (hin : inRange a rng) :
    writeStoreWidth m addr sw val a = m a := by
  have hneq : ∀ k : Nat, k < sw.byteWidth → a ≠ addr + BitVec.ofNat 64 k := by
    intro k hk heq
    subst heq
    have haux : ∀ off rem, off ≤ k → k < off + rem →
        spanOverlapsRangeAux addr rng off rem = false →
        inRangeB (addr + BitVec.ofNat 64 k) rng = false := by
      intro off rem
      induction rem generalizing off with
      | zero => intro _ hlt; omega
      | succ rem ih =>
        intro hle hlt hf
        simp only [spanOverlapsRangeAux, Bool.or_eq_false_iff] at hf
        by_cases he : k = off
        · subst he; exact hf.1
        · exact ih (off + 1) (by omega) (by omega) hf.2
    have hb := haux 0 sw.byteWidth (by omega) (by omega) hfalse
    unfold inRange at hin
    rw [hb] at hin; exact Bool.noConfusion hin
  have hneq0 : a ≠ addr := by simpa using hneq 0 (by cases sw <;> decide)
  cases sw with
  | u8 => simp [writeStoreWidth, writeU8Bv, NobleMemSem.writeU8, beq_false_of_ne hneq0]
  | u16 =>
    simp [writeStoreWidth, writeU16, writeU8Bv, NobleMemSem.writeU8,
      beq_false_of_ne hneq0, beq_false_of_ne (hneq 1 (by decide))]
  | u32 =>
    simp [writeStoreWidth, writeU32, writeU8Bv, NobleMemSem.writeU8,
      beq_false_of_ne hneq0, beq_false_of_ne (hneq 1 (by decide)),
      beq_false_of_ne (hneq 2 (by decide)), beq_false_of_ne (hneq 3 (by decide))]
  | u64 => exact writeU64_outside_of_span_false hfalse hin

private theorem no_direct_nvme_write_implies_span_false {world addr val : BitVec 64} {w : Nat}
    (h : ∀ ev ∈ protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] addr w val,
      isNonCheckOrDirectNvmeWrite ev = false) :
    spanOverlapsRangeB addr w (nvmeStateRange world) = false := by
  cases hb : spanOverlapsRangeB addr w (nvmeStateRange world) with
  | false => rfl
  | true =>
    have hmem : ProtectedEvent.writeProtected nvmeStateRegionId addr val ∈
        protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] addr w val := by
      simp [protectedWriteEvents, hb]
    have hf := h _ hmem
    simp [isNonCheckOrDirectNvmeWrite] at hf

private theorem stepRANonCall_preserves_nvme_of_no_mut (world : BitVec 64)
    {readable writable : List MemRange} {inst : LinkedX86Inst}
    {st st' : RALinkedState} {nextPc : Nat}
    (hstep : stepRANonCall readable writable inst st nextPc = some st')
    (hnoMut : ∀ ev ∈ raNonCallStepEvents (realNvmeAuthCfg world) inst st,
      isNonCheckOrDirectNvmeWrite ev = false) :
    ∀ a, inRange a (nvmeStateRange world) → st'.mem a = st.mem a := by
  intro a ha
  cases inst with
  | callRel32 _ => simp [stepRANonCall] at hstep
  | storeMemSub sw base idx src =>
    have hsf := no_direct_nvme_write_implies_span_false hnoMut
    simp only [stepRANonCall] at hstep
    split at hstep
    · injection hstep with hstep; subst hstep
      exact writeStoreWidth_outside_of_span_false hsf ha
    · cases hstep
  | storeSpillNeg128 src =>
    have hsf := no_direct_nvme_write_implies_span_false hnoMut
    simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
    rw [writeMem64Le_eq_writeU64]; exact writeU64_outside_of_span_false hsf ha
  | storeSpill32 d src =>
    have hsf := no_direct_nvme_write_implies_span_false hnoMut
    simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
    rw [writeMem64Le_eq_writeU64]; exact writeU64_outside_of_span_false hsf ha
  | loadMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
  | loadSpillNeg128 _ | loadSpill32 _ _ =>
    simp only [stepRANonCall] at hstep
    repeat (first | split at hstep | injection hstep with hstep; subst hstep; rfl | cases hstep)
  | base b =>
    cases b with
    | storeMemIdx base idx src =>
      have hsf := no_direct_nvme_write_implies_span_false hnoMut
      simp only [stepRANonCall] at hstep
      split at hstep
      · injection hstep with hstep; subst hstep
        rw [writeMem64Le_eq_writeU64]; exact writeU64_outside_of_span_false hsf ha
      · cases hstep
    | storeSpill d src =>
      have hsf := no_direct_nvme_write_implies_span_false hnoMut
      simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
      rw [writeMem64Le_eq_writeU64]; exact writeU64_outside_of_span_false hsf ha
    | pushReg r =>
      have hsf := no_direct_nvme_write_implies_span_false hnoMut
      simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
      rw [writeMem64Le_eq_writeU64]; exact writeU64_outside_of_span_false hsf ha
    | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _ | xorSelf32 _
    | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
    | shiftCl _ _ | shiftImm8 _ _ _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _
    | testSelf _ | incReg _ | setccAl _ | movzxAl _ | jccRel32 _ _ | jmpRel32 _
    | loadMemIdx _ _ _ | loadSpill _ _ | popReg _ | ret =>
      simp only [stepRANonCall] at hstep
      repeat (first | split at hstep | injection hstep with hstep; subst hstep; rfl | cases hstep)

private theorem sub8_mod16_eq_8 (rsp : BitVec 64) (h : rsp.toNat % 16 = 0) :
    (rsp - 8#64).toNat % 16 = 8 := by
  have hr := rsp.isLt
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [BitVec.toNat_sub, h8]
  omega

private theorem capCheck_callee1_mem_eq
    (cInit : MemAbiInitState) (writable : List MemRange)
    (halign : cInit.rsp0.toNat % 16 = 8)
    (hdisj : StackMemDisjoint cInit.rsp0 realCapArenaCallee.contract.calleeStackBytes cInit.readable writable)
    (hpre : realCapArenaCallee.contract.precond cInit.rdi cInit.rsi cInit.rdx cInit.rcx cInit.mem0 cInit.readable writable)
    (fuel : Nat) (cPost : MemAbiPostState)
    (hcallExec : realCapArenaCallee.execFn realCapArenaCallee.calleeBytes writable fuel cInit = some cPost)
    (hopEq : cInit.rdx = 2#64) (a : BitVec 64) :
    cPost.mem a = cInit.mem0 a := by
  obtain ⟨f', _, post', _, _, hex', _, _, hmemPost', _, _, _, _, _, _, _, _, hdetExec, _⟩ :=
    realCapArena_iface.1 cInit writable halign hdisj hpre
  have hcPostEq : cPost = post' := hdetExec fuel f' cPost post' hcallExec hex'
  rw [hcPostEq, hmemPost' a, realCapArena_specMem_eq, hopEq, child1_check_mem_eq]

/-- Prefix-level NVMe sub-arena preservation for EVERY execution (halted OR partial, including
0-step `refl` and right-after-`CHECK` prefixes) whose event trace contains no mutating / non-`CHECK`
event — proved DIRECTLY from concrete `child1_check_mem_eq` (ZERO caller-supplied hypothesis!). -/
theorem execRALinkedWithEvents_preserves_nvme_of_no_mut_events (world : BitVec 64)
    {image : List UInt8} {readable writable : List MemRange} {havoc : RAHavoc}
    {steps : Nat} {machEvs : List ProtectedEvent} {s0 st : RALinkedState}
    (hnvmeW : ∀ a, inRange a (nvmeStateRange world) → ∃ r ∈ writable, inRange a r)
    (hex : ExecRALinkedWithEvents (realNvmeAuthCfg world) image realComposedCallees
      readable writable havoc steps machEvs s0 st)
    (hnoMut : ∀ ev ∈ machEvs, isNonCheckOrDirectNvmeWrite ev = false) :
    ∀ a, inRange a (nvmeStateRange world) → st.mem a = s0.mem a := by
  induction hex with
  | refl _ => intro _ _; rfl
  | @step n ev1 ev2 s1 s2 s3 hs _ ih =>
    have hno1 : ∀ ev ∈ ev1, isNonCheckOrDirectNvmeWrite ev = false :=
      fun ev hev => hnoMut ev (List.mem_append_left ev2 hev)
    have hno2 : ∀ ev ∈ ev2, isNonCheckOrDirectNvmeWrite ev = false :=
      fun ev hev => hnoMut ev (List.mem_append_right ev1 hev)
    intro a ha
    rw [ih hno2 a ha]
    cases hs with
    | nonCall _ _ inst nextPc _ _ hstep =>
      exact stepRANonCall_preserves_nvme_of_no_mut world hstep hno1 a ha
    | callRel32 _ rel32 nextPc targetOff calleeIdx lc fuel childPeak cPost
        _ _ halign _ hgetLc _ _ hchildDisj hchildPre hcallExec =>
      have hnoPush : ∀ ev ∈ protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)]
          (s1.regs .rsp - 8#64) 8 (BitVec.ofNat 64 nextPc),
          isNonCheckOrDirectNvmeWrite ev = false :=
        fun ev hev => hno1 ev (List.mem_append_left _ hev)
      have hnoCallee : ∀ ev ∈ (realNvmeAuthCfg world).calleeEvents calleeIdx
          (s1.regs .rdi) (s1.regs .rsi) (s1.regs .rdx) (s1.regs .rcx)
          (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)),
          isNonCheckOrDirectNvmeWrite ev = false :=
        fun ev hev => hno1 ev (List.mem_append_right _ hev)
      have hsfPush := no_direct_nvme_write_implies_span_false hnoPush
      have hpushEq : writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc) a = s1.mem a := by
        rw [writeMem64Le_eq_writeU64]; exact writeU64_outside_of_span_false hsfPush ha
      rcases calleeIdx with _ | _ | _ | _ | k
      · have hc := hnoCallee (bootInitProtected (s1.regs .rdi) (s1.regs .rcx)) (by
          rw [realNvmeAuthCfg_calleeEvents_0]; exact List.mem_singleton_self _)
        simp [bootInitProtected, isNonCheckOrDirectNvmeWrite] at hc
      · simp only [realComposedCallees, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hgetLc
        subst hgetLc
        by_cases hop : (s1.regs .rdx == 2#64) = true
        · have hopEq : s1.regs .rdx = 2#64 := eq_of_beq hop
          have hnotChildStack : inStackRegionB (s1.regs .rsp - 8#64) realCapArenaCallee.contract.calleeStackBytes a = false := by
            cases hb : inStackRegionB (s1.regs .rsp - 8#64) realCapArenaCallee.contract.calleeStackBytes a with
            | false => rfl
            | true =>
              have hinS : inStackRegion (s1.regs .rsp - 8#64) realCapArenaCallee.contract.calleeStackBytes a :=
                (inStackRegionB_iff (s1.regs .rsp - 8#64) realCapArenaCallee.contract.calleeStackBytes hchildDisj.1 a).mp hb
              obtain ⟨r, hr, hinR⟩ := hnvmeW a ha
              exact absurd hinR (stackRegion_not_in_writable hchildDisj hinS r hr)
          simp only [hnotChildStack, Bool.false_eq_true, ↓reduceIte]
          have hcMem := capCheck_callee1_mem_eq _ writable (sub8_mod16_eq_8 (s1.regs .rsp) halign)
            hchildDisj hchildPre fuel cPost hcallExec.1 hopEq a
          exact hcMem.trans hpushEq
        · have hne : (s1.regs .rdx == 2#64) = false := Bool.eq_false_iff.mpr hop
          have hc := hnoCallee (.writeProtected capArenaRegionId (s1.regs .rdi) (s1.regs .rdx)) (by
            rw [realNvmeAuthCfg_calleeEvents_1_other _ _ _ _ _ _ hne]; exact List.mem_singleton_self _)
          simp [isNonCheckOrDirectNvmeWrite] at hc
      · have hc := hnoCallee (.commitProtectedSink gpuSinkId (s1.regs .rdi) none) (by
          rw [realNvmeAuthCfg_calleeEvents_2]; exact List.mem_singleton_self _)
        simp [isNonCheckOrDirectNvmeWrite] at hc
      · have hc := hnoCallee (.commitProtectedSink nvmeSinkId (s1.regs .rdi)
            (if s1.regs .rcx == 0#64 then
              some { authorityId := capAuthId,
                     principal := readU64 (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) (s1.regs .rsi + 0#64),
                     objectId := s1.regs .rdi,
                     generation := readU64 (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) (s1.regs .rsi + 8#64),
                     rights := readU64 (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) (s1.regs .rsi + 24#64) }
             else none)) (by
          rw [realNvmeAuthCfg_calleeEvents_3]; exact List.mem_singleton_self _)
        simp [isNonCheckOrDirectNvmeWrite] at hc
      · simp [realComposedCallees] at hgetLc

private theorem initialState_nvme_eq_initMem {init : MemAbiInitState} {writable : List MemRange}
    {stackLimit : Nat} {stackMem0 : Mem}
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldWrap : init.rdi.toNat + 16384 < 2 ^ 64)
    {a : BitVec 64} (ha : inRange a (nvmeStateRange init.rdi)) :
    (mkInitialRAState init stackLimit stackMem0).mem a = init.mem0 a := by
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  obtain ⟨r, hr, hinR⟩ := nvmeStateRange_subset_writable hworldWrap hworldW a ha
  have hnotS : inStackRegionB init.rsp0 stackLimit a = false := by
    cases hb : inStackRegionB init.rsp0 stackLimit a with
    | false => rfl
    | true =>
      have hinS := (inStackRegionB_iff init.rsp0 stackLimit hdisj.1 a).mp hb
      exact absurd hinR (stackRegion_not_in_writable hdisj hinS r hr)
  simp [mkInitialRAState, mkUnifiedMem, hnotS]

private theorem linkedPost_mem_eq_spec_of_writable
    {init : MemAbiInitState} {writable : List MemRange} {stackLimit : Nat} {st : RALinkedState}
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hlp : LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st)
    {a : BitVec 64} (haw : ∃ r ∈ writable, inRange a r) :
    st.mem a = (evalStoreWorldProg osStepRootNvmeAuthProg
      (realComposedCallees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).2 a := by
  obtain ⟨r, hr, hinR⟩ := haw
  have hnotS : ¬ inStackRegion init.rsp0 stackLimit a :=
    fun hinS => stackRegion_not_in_writable hdisj hinS r hr hinR
  exact hlp.2.2.2.2.1 a hnotS

private theorem srcTrace_event3_authorized (world io arg3 : BitVec 64) (mem : Mem)
    (hworldIo : RootWorldIoDisjoint world io) :
    let linkTable := realComposedCallees.map RALinkedCallee.toLinkEntry
    let srcEvs    := (evalWithEvents (realNvmeAuthCfg world) osStepRootNvmeAuthProg linkTable world io 3#64 arg3 mem).2.2
    let subOp     := readU64 mem (io + 24#64)
    let opcode    := readU64 mem (io + 32#64)
    let capGen    := readU64 mem (io + 8#64)
    let reqR      := requiredNvmeRight subOp opcode
    let checkOk   := ((evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 == 0#64)
    EventTraceAuthorized (nvmeAuthPolicy world capGen reqR checkOk) srcEvs := by
  dsimp only
  obtain ⟨hUnb, hInv, hDen, hAuth⟩ := evalWithEvents_event3 world io arg3 mem hworldIo
  by_cases hboot : readU64 mem (world + 0x8c0#64 + 0#64) = 0#64
  · rw [(hUnb hboot).2.1]
    simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom]
  · by_cases hsub : readU64 mem (io + 24#64) = 1#64 ∨ readU64 mem (io + 24#64) = 2#64
    · by_cases hrc : (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 = 0#64
      · rw [(hAuth hboot hsub hrc).2.2.1]
        have hokT : ((evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 == 0#64) = true :=
          beq_iff_eq.mpr hrc
        rw [hokT]
        simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
          stepEventTraceAuth, nvmeAuthPolicy, consumeOnePermit, mkNvmeAuthRequest, mkNvmeAuthPermit]
      · rw [(hDen hboot hsub hrc).2.1]
        simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
          stepEventTraceAuth, nvmeAuthPolicy]
    · have hne1 : readU64 mem (io + 24#64) ≠ 1#64 := fun h => hsub (Or.inl h)
      have hne2 : readU64 mem (io + 24#64) ≠ 2#64 := fun h => hsub (Or.inr h)
      rw [(hInv hboot hne1 hne2).2.1]
      simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom]

/-- **Master E2E Theorem 1 (CLOSED)** — ALL `event == 3` executions (halted AND partial, including
0-step `refl` and right-after-`CHECK` prefixes, PLUS lifted unlogged `ExecRALinked`) on the ACTUAL
14,243 B shipping image + 4 REAL certified children! -/
theorem osStepRootNvmeAuth_event3_all_execs_authorized
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let cfg     := realNvmeAuthCfg init.rdi
    let subOp   := readU64 init.mem0 (init.rsi + 24#64)
    let opcode  := readU64 init.mem0 (init.rsi + 32#64)
    let capGen  := readU64 init.mem0 (init.rsi + 8#64)
    let reqR    := requiredNvmeRight subOp opcode
    let checkOk := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64)
    let policy  := nvmeAuthPolicy init.rdi capGen reqR checkOk
    let s0      := mkInitialRAState init stackLimit stackMem0
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps machEvs s0 st →
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) ∧
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps machEvs s0 st ∧
        EventTraceAuthorized policy machEvs ∧
        SinkPrecededByMatchingCheck machEvs) := by
  dsimp only [osStepRootNvmeAuthV2LinkedBytes]
  have hentry := osStepRootNvmeAuth_entryOK init writable stackLimit halign hstack hdisj hpre
  have hcfg := realNvmeAuthCfg_ok init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := srcTrace_event3_authorized init.rdi init.rsi init.rcx init.mem0 hworldIo
  rw [← hevent] at hsrcAuth
  obtain ⟨_, hAllLogged, hAllUnlogged⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64))
      osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees osStepRootNvmeAuthImageChunks
      osStepRootNvmeAuth_validated init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  refine ⟨fun steps machEvs st hex => ?_, fun steps st hex => ?_⟩
  · obtain ⟨_, hauth, _⟩ := hAllLogged steps machEvs st hex
    exact ⟨hauth, eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ machEvs hauth⟩
  · obtain ⟨machEvs, hexL, _, hauth, _⟩ := hAllUnlogged steps st hex
    exact ⟨machEvs, hexL, hauth, eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ machEvs hauth⟩

/-- **Master E2E Theorem 2 (CLOSED)** — Unbooted (`event == 3`, `root_meta[0..8) == 0`). -/
theorem osStepRootNvmeAuth_event3_unbooted_e2e
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (hunbooted : readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) = 0#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let cfg := realNvmeAuthCfg init.rdi
    let s0  := mkInitialRAState init stackLimit stackMem0
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps [] s0 post ∧
      post.halted = true ∧
      post.callCount = 0 ∧
      post.regs .rax = 0xffffffffffffffe2#64 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps machEvs s0 st →
      machEvs = [] ∧
      st.callCount = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true →
        st.regs .rax = 0xffffffffffffffe2#64 ∧
        LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st)) := by
  dsimp only [osStepRootNvmeAuthV2LinkedBytes]
  have hentry := osStepRootNvmeAuth_entryOK init writable stackLimit halign hstack hdisj hpre
  have hcfg := realNvmeAuthCfg_ok init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := srcTrace_event3_authorized init.rdi init.rsi init.rcx init.mem0 hworldIo
  have heval := (evalWithEvents_event3 init.rdi init.rsi init.rcx init.mem0 hworldIo).1 hunbooted
  rw [← hevent] at hsrcAuth
  obtain ⟨⟨nH, postH, hexH, _, hpostH, _⟩, hAllLogged, _⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64))
      osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees osStepRootNvmeAuthImageChunks
      osStepRootNvmeAuth_validated init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hnvmeW : ∀ a, inRange a (nvmeStateRange init.rdi) → ∃ r ∈ writable, inRange a r :=
    nvmeStateRange_subset_writable hworldIo.1 hworldW
  have herase := evalWithEvents_erases_to_evalStoreWorldProg (realNvmeAuthCfg init.rdi)
    osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
    init.rdi init.rsi 3#64 init.rcx init.mem0
  have hretSpec : (evalStoreWorldProg osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 = 0xffffffffffffffe2#64 := by
    rw [hevent, ← congrArg Prod.fst herase]; exact heval.1
  have hAll : ∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg init.rdi) osStepRootNvmeAuthImageChunks.flatten realComposedCallees
        init.readable writable havoc steps machEvs (mkInitialRAState init stackLimit stackMem0) st →
      machEvs = [] ∧
      st.callCount = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true →
        st.regs .rax = 0xffffffffffffffe2#64 ∧
        LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st) := by
    intro steps machEvs st hex
    obtain ⟨⟨rest, hpref⟩, _, hhaltFn⟩ := hAllLogged steps machEvs st hex
    rw [hevent, heval.2.1] at hpref
    have hnil : machEvs = [] := (List.append_eq_nil_iff.mp hpref).1
    have hcc : st.callCount = 0 := by
      have hc := execRALinkedWithEvents_callCount_eq init.rdi hex
      simp [mkInitialRAState, hnil] at hc; exact hc
    have hmemInv : ∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a := by
      intro a ha
      rw [execRALinkedWithEvents_preserves_nvme_of_no_mut_events init.rdi hnvmeW hex
            (fun ev hev => by rw [hnil] at hev; cases hev) a ha]
      exact initialState_nvme_eq_initMem hdisj hpre hworldIo.1 ha
    refine ⟨hnil, hcc, hmemInv, fun hh => ?_⟩
    have hlp := (hhaltFn hh).2.2
    exact ⟨by rw [hlp.2.2.2.1, hretSpec], hlp⟩
  rw [hevent, heval.2.1] at hexH
  obtain ⟨_, hccH, hmemH, hhH⟩ := hAll nH [] postH hexH
  exact ⟨⟨nH, postH, hexH, hpostH.1, hccH, (hhH hpostH.1).1, hmemH⟩, hAll⟩

/-- **Master E2E Theorem 3 (CLOSED)** — Denied / Revoked / Stale-Epoch / Wrong-Scheme /
Insufficient-Right (including FLUSH with READ-only cap!) derived DIRECTLY from concrete `childProg_1`! -/
theorem osStepRootNvmeAuth_event3_denied_e2e
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (hbooted : readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64)
    (hsubOp : readU64 init.mem0 (init.rsi + 24#64) = 1#64 ∨ readU64 init.mem0 (init.rsi + 24#64) = 2#64)
    (hdenied : ¬ Event3CapAuthorized init.mem0 init.rdi init.rsi)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let cfg     := realNvmeAuthCfg init.rdi
    let capSlot := readU64 init.mem0 (init.rsi + 0#64)
    let capGen  := readU64 init.mem0 (init.rsi + 8#64)
    let reqR    := requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64))
    let req     := mkNvmeAuthRequest init.rdi capSlot capGen reqR
    let denyEv  : List ProtectedEvent := [.invokeAuthority capAuthId req none]
    let s0      := mkInitialRAState init stackLimit stackMem0
    (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 =
      0xffffffffffffffe2#64 ∧
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps denyEv s0 post ∧
      post.halted = true ∧
      post.callCount = 1 ∧
      post.regs .rax = 0xffffffffffffffe2#64 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps machEvs s0 st →
      (machEvs = [] ∨ machEvs = denyEv) ∧
      machEvs.countP isNvmeSinkEvent = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true →
        machEvs = denyEv ∧
        st.callCount = 1 ∧
        st.regs .rax = 0xffffffffffffffe2#64 ∧
        LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st)) := by
  dsimp only [osStepRootNvmeAuthV2LinkedBytes]
  have hrcEq := child1_check_event3_denied_eq init.mem0 init.rdi init.rsi hworldIo hdenied
  have hrcNz : (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 ≠ 0#64 := by
    rw [hrcEq]; decide
  have hentry := osStepRootNvmeAuth_entryOK init writable stackLimit halign hstack hdisj hpre
  have hcfg := realNvmeAuthCfg_ok init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := srcTrace_event3_authorized init.rdi init.rsi init.rcx init.mem0 hworldIo
  have heval := (evalWithEvents_event3 init.rdi init.rsi init.rcx init.mem0 hworldIo).2.2.1 hbooted hsubOp hrcNz
  rw [← hevent] at hsrcAuth
  obtain ⟨⟨nH, postH, hexH, _, hpostH, _⟩, hAllLogged, _⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64))
      osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees osStepRootNvmeAuthImageChunks
      osStepRootNvmeAuth_validated init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hnvmeW : ∀ a, inRange a (nvmeStateRange init.rdi) → ∃ r ∈ writable, inRange a r :=
    nvmeStateRange_subset_writable hworldIo.1 hworldW
  have herase := evalWithEvents_erases_to_evalStoreWorldProg (realNvmeAuthCfg init.rdi)
    osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
    init.rdi init.rsi 3#64 init.rcx init.mem0
  have hretSpec : (evalStoreWorldProg osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 = 0xffffffffffffffe2#64 := by
    rw [hevent, ← congrArg Prod.fst herase]; exact heval.1
  let denyEv : List ProtectedEvent :=
    [.invokeAuthority capAuthId
      (mkNvmeAuthRequest init.rdi (readU64 init.mem0 (init.rsi + 0#64)) (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64))))
      none]
  have hAll : ∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg init.rdi) osStepRootNvmeAuthImageChunks.flatten realComposedCallees
        init.readable writable havoc steps machEvs (mkInitialRAState init stackLimit stackMem0) st →
      (machEvs = [] ∨ machEvs = denyEv) ∧
      machEvs.countP isNvmeSinkEvent = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true →
        machEvs = denyEv ∧
        st.callCount = 1 ∧
        st.regs .rax = 0xffffffffffffffe2#64 ∧
        LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st) := by
    intro steps machEvs st hex
    obtain ⟨⟨rest, hpref⟩, _, hhaltFn⟩ := hAllLogged steps machEvs st hex
    rw [hevent, heval.2.1] at hpref
    have hcases : machEvs = [] ∨ machEvs = denyEv := by
      cases machEvs with
      | nil => exact Or.inl rfl
      | cons e es =>
        simp only [List.cons_append, List.cons.injEq] at hpref
        rcases hpref with ⟨rfl, hrest⟩
        have hes : es = [] := (List.append_eq_nil_iff.mp hrest).1
        subst hes; exact Or.inr rfl
    have hnoMut : ∀ ev ∈ machEvs, isNonCheckOrDirectNvmeWrite ev = false := by
      intro ev hev
      rcases hcases with rfl | rfl
      · cases hev
      · simp only [denyEv, List.mem_singleton] at hev; subst hev; simp [isNonCheckOrDirectNvmeWrite]
    have hzeroSink : machEvs.countP isNvmeSinkEvent = 0 := by
      rcases hcases with rfl | rfl
      · rfl
      · simp [denyEv, isNvmeSinkEvent]
    have hmemInv : ∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a := by
      intro a ha
      rw [execRALinkedWithEvents_preserves_nvme_of_no_mut_events init.rdi hnvmeW hex hnoMut a ha]
      exact initialState_nvme_eq_initMem hdisj hpre hworldIo.1 ha
    have hccEq := execRALinkedWithEvents_callCount_eq init.rdi hex
    refine ⟨hcases, hzeroSink, hmemInv, fun hh => ?_⟩
    obtain ⟨hEq, _, hlp⟩ := hhaltFn hh
    rw [hevent, heval.2.1] at hEq
    have hcc1 : st.callCount = 1 := by
      rw [hEq] at hccEq; simp [mkInitialRAState, isCallEvent] at hccEq; exact hccEq
    exact ⟨hEq, hcc1, by rw [hlp.2.2.2.1, hretSpec], hlp⟩
  rw [hevent, heval.2.1] at hexH
  obtain ⟨_, _, hmemH, hhH⟩ := hAll nH denyEv postH hexH
  obtain ⟨_, hccH, hraxH, _⟩ := hhH hpostH.1
  exact ⟨hrcEq, ⟨nH, postH, hexH, hpostH.1, hccH, hraxH, hmemH⟩, hAll⟩

/-- **Master E2E Theorem 4 (CLOSED)** — Completed (Halted) Authorized Path (`event == 3`,
`Event3CapAuthorized` ↔ concrete `childProg_1` CHECK == 0):
invokes concrete `childProg_3` (`os_nvme_queue_v2`), returns exact concrete `evalStoreWorldProg`
AND exact frozen NVMe queue return code & state update on `nvmeStateRange init.rdi`, `io[96..120)`,
and `io[120]`, with `invokeAuthority(CHECK, some p)` strictly preceding `commitProtectedSink(NVME, some p)`! -/
theorem osStepRootNvmeAuth_event3_authorized_e2e
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (hbooted : readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64)
    (hsubOp : readU64 init.mem0 (init.rsi + 24#64) = 1#64 ∨ readU64 init.mem0 (init.rsi + 24#64) = 2#64)
    (hallowed : Event3CapAuthorized init.mem0 init.rdi init.rsi)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let cfg     := realNvmeAuthCfg init.rdi
    let subOp   := readU64 init.mem0 (init.rsi + 24#64)
    let opcode  := readU64 init.mem0 (init.rsi + 32#64)
    let capSlot := readU64 init.mem0 (init.rsi + 0#64)
    let capGen  := readU64 init.mem0 (init.rsi + 8#64)
    let reqR    := requiredNvmeRight subOp opcode
    let mPre    := memPreCheckEvent3 init.mem0 init.rsi
    let req     := mkNvmeAuthRequest init.rdi capSlot capGen reqR
    let permit  := mkNvmeAuthPermit init.rdi capSlot capGen reqR
    let authEvs : List ProtectedEvent :=
      [.invokeAuthority capAuthId req (some permit),
       .commitProtectedSink nvmeSinkId (init.rdi + 8192#64) (some permit)]
    let policy  := nvmeAuthPolicy init.rdi capGen reqR true
    let s0      := mkInitialRAState init stackLimit stackMem0
    (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps authEvs s0 post ∧
      post.halted = true ∧
      post.callCount = 2 ∧
      post.regs .rax = (evalStoreWorldProg childProg_3 [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
      post.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) →
        post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
      (∀ a, inRange a (init.rsi + 96#64, 24#64) →
        post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
      readU64 post.mem (init.rsi + 120#64) = post.regs .rax ∧
      EventTraceAuthorized policy authEvs ∧
      SinkPrecededByMatchingCheck authEvs) ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps machEvs s0 st →
      (∃ rest, machEvs ++ rest = authEvs) ∧
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs ∧
      (st.halted = true →
        machEvs = authEvs ∧
        st.callCount = 2 ∧
        st.regs .rax = (evalStoreWorldProg childProg_3 [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        st.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 st.mem (init.rsi + 120#64) = st.regs .rax ∧
        LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st)) := by
  dsimp only [osStepRootNvmeAuthV2LinkedBytes]
  have hrcZero : (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 = 0#64 :=
    (child1_check_event3_zero_iff init.mem0 init.rdi init.rsi hworldIo).mpr hallowed
  have hentry := osStepRootNvmeAuth_entryOK init writable stackLimit halign hstack hdisj hpre
  have hcfg := realNvmeAuthCfg_ok init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := srcTrace_event3_authorized init.rdi init.rsi init.rcx init.mem0 hworldIo
  have heval := (evalWithEvents_event3 init.rdi init.rsi init.rcx init.mem0 hworldIo).2.2.2 hbooted hsubOp hrcZero
  have hokT : ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64) = true :=
    beq_iff_eq.mpr hrcZero
  rw [← hevent, hokT] at hsrcAuth
  obtain ⟨⟨nH, postH, hexH, _, hpostH, hauthSrc⟩, hAllLogged, _⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        true)
      osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees osStepRootNvmeAuthImageChunks
      osStepRootNvmeAuth_validated init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  have herase := evalWithEvents_erases_to_evalStoreWorldProg (realNvmeAuthCfg init.rdi)
    osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
    init.rdi init.rsi 3#64 init.rcx init.mem0
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hioW : spanInRanges init.rsi 128#64 writable := by
    have h := hpre.2.1 (1, 128) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hnvmeW := nvmeStateRange_subset_writable hworldIo.1 hworldW
  have hio96W := ioSubRange_subset_writable (off := 96) (len := 24) (by omega) hioW
  have hio120W := ioSubRange_subset_writable (off := 120) (len := 8) (by omega) hioW
  have hretSpec1 : (evalStoreWorldProg osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 =
      (evalStoreWorldProg childProg_3 [] (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) 0#64
        (memPreCheckEvent3 init.mem0 init.rsi)).1 := by
    rw [hevent, ← congrArg Prod.fst herase]; exact heval.1
  have hretSpec2 : (evalStoreWorldProg osStepRootNvmeAuthProg (realComposedCallees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 =
      nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) := by
    rw [hevent, ← congrArg Prod.fst herase]; exact heval.2.1
  have hmemFromLP : ∀ st : RALinkedState,
      LinkedPost osStepRootNvmeAuthProg osStepRootNvmeAuthPlan realComposedCallees init writable stackLimit st →
      (∀ a, inRange a (nvmeStateRange init.rdi) →
        st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) a) ∧
      (∀ a, inRange a (init.rsi + 96#64, 24#64) →
        st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) a) ∧
      readU64 st.mem (init.rsi + 120#64) = st.regs .rax := by
    intro st hlp
    refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
    · rw [linkedPost_mem_eq_spec_of_writable hdisj hlp (hnvmeW a ha), hevent, ← congrArg Prod.snd herase]
      exact heval.2.2.2.1 a ha
    · rw [linkedPost_mem_eq_spec_of_writable hdisj hlp (hio96W a ha), hevent, ← congrArg Prod.snd herase]
      exact heval.2.2.2.2.1 a ha
    · have h120Bytes : ∀ k : Nat, k < 8 →
          st.mem (init.rsi + 120#64 + BitVec.ofNat 64 k) =
          (evalWithEvents (realNvmeAuthCfg init.rdi) osStepRootNvmeAuthProg
            (realComposedCallees.map RALinkedCallee.toLinkEntry)
            init.rdi init.rsi 3#64 init.rcx init.mem0).2.1 (init.rsi + 120#64 + BitVec.ofNat 64 k) := by
        intro k hk
        have hin120 : inRange (init.rsi + 120#64 + BitVec.ofNat 64 k) (init.rsi + 120#64, 8#64) := by
          unfold inRange inRangeB
          rw [bv64_add_sub_cancel_left]
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
          omega
        rw [linkedPost_mem_eq_spec_of_writable hdisj hlp (hio120W _ hin120), hevent, ← congrArg Prod.snd herase]
      rw [readU64_congr_bytes h120Bytes, heval.2.2.2.2.2, hlp.2.2.2.1, hevent, ← congrArg Prod.fst herase]
  rw [hevent, heval.2.2.1] at hexH hauthSrc
  have hccH : postH.callCount = 2 := by
    have hc := execRALinkedWithEvents_callCount_eq init.rdi hexH
    simp [mkInitialRAState] at hc; exact hc
  have hmH := hmemFromLP postH hpostH
  refine ⟨hrcZero,
    ⟨nH, postH, hexH, hpostH.1, hccH,
     by rw [hpostH.2.2.2.1, hretSpec1], by rw [hpostH.2.2.2.1, hretSpec2],
     hmH.1, hmH.2.1, hmH.2.2, hauthSrc,
     eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ _ hauthSrc⟩, ?_⟩
  intro steps machEvs st hex
  obtain ⟨hpref, hauth, hhaltFn⟩ := hAllLogged steps machEvs st hex
  rw [hevent, heval.2.2.1] at hpref
  refine ⟨hpref, hauth, eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ machEvs hauth, fun hh => ?_⟩
  obtain ⟨hEq, _, hlp⟩ := hhaltFn hh
  rw [hevent, heval.2.2.1] at hEq
  have hcc := execRALinkedWithEvents_callCount_eq init.rdi hex
  rw [hEq] at hcc; simp [mkInitialRAState] at hcc
  have hmS := hmemFromLP st hlp
  exact ⟨hEq, hcc, by rw [hlp.2.2.2.1, hretSpec1], by rw [hlp.2.2.2.1, hretSpec2],
    hmS.1, hmS.2.1, hmS.2.2, hlp⟩

/-- **CLOSED Top-Level Release Theorem (`composed_nvme_auth_e2e_closed_certified`)**:
Takes ZERO abstract `ComposedChildren` parameter and ZERO caller-supplied CHECK-preservation
proposition — instantiating ALL 4 real shipping children (`childProg_0..3`, `childBytesChunks_0..3`)
via real `X86_64StoreWorldSem` execution (`execSWLinkedCalleeInclusiveFn`, `peakStackSWLinkedCalleeInclusiveFn`)
and quantifying ONLY over arbitrary `(init, writable, stackLimit, stackMem0, havoc)` + concrete
ABI/disjointness/entry preconditions!

Flat, deterministic right-nested `And` structure designed for exact `ExportDag` AST binding in
`crates/noble-pcc/src/release/check.rs` (explicit `event = 3`, distinct mailbox offsets `24`, `32`,
`0`, `8`, zero occurrence-only fallback). -/
theorem composed_nvme_auth_e2e_closed_certified
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let cfg     := realNvmeAuthCfg init.rdi
    let subOp   := readU64 init.mem0 (init.rsi + 24#64)
    let opcode  := readU64 init.mem0 (init.rsi + 32#64)
    let capSlot := readU64 init.mem0 (init.rsi + 0#64)
    let capGen  := readU64 init.mem0 (init.rsi + 8#64)
    let reqR    := requiredNvmeRight subOp opcode
    let mPre    := memPreCheckEvent3 init.mem0 init.rsi
    let checkOk := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 == 0#64)
    let policy  := nvmeAuthPolicy init.rdi capGen reqR checkOk
    let s0      := mkInitialRAState init stackLimit stackMem0
    -- (1) Exact 14,243 B shipping linked image layout + 4 certified child placements + 0xCC padding + static stack 1,112
    osStepRootNvmeAuthV2LinkedBytes.length = 14243 ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 2966 (List.replicate 10 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 2976 childBytesChunks_0.flatten ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 3552 childBytesChunks_1.flatten ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 6640 (List.replicate 0 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 6640 childBytesChunks_2.flatten ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 10712 (List.replicate 8 (0xcc : UInt8)) ∧
    hasBytesAt osStepRootNvmeAuthV2LinkedBytes 10720 childBytesChunks_3.flatten ∧
    raStaticStackBound osStepRootNvmeAuthPlan osStepRootNvmeAuthProg
      (realComposedCallees.map RALinkedCallee.toLinkEntry) = 1112 ∧
    -- (2a) ALL logged executions (halted AND partial, incl. 0-step `refl` and mid-CHECK prefixes) authorized
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps machEvs s0 st →
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) ∧
    -- (2b) ALL unlogged `ExecRALinked` executions lift into authorized logged traces
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps machEvs s0 st ∧
        EventTraceAuthorized policy machEvs ∧
        SinkPrecededByMatchingCheck machEvs) ∧
    -- (3) Unbooted (`root_meta[0..8) == 0`): 0 child calls, NVMe unchanged on ALL prefixes, halted returns -30
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) = 0#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xffffffffffffffe2#64))) ∧
    -- (4) Denied / revoked / stale / wrong-scheme / insufficient-right (incl. FLUSH w/ READ-only cap):
    --     0 NVMe sink calls & NVMe unchanged on ALL prefixes; halted returns -30
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      ¬ Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0xffffffffffffffe2#64 ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] s0 post ∧
        post.halted = true ∧
        post.callCount = 1 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps machEvs s0 st →
        machEvs.countP isNvmeSinkEvent = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true →
          machEvs = [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] ∧
          st.callCount = 1 ∧
          st.regs .rax = 0xffffffffffffffe2#64))) ∧
    -- (5) Authorized (`Event3CapAuthorized` ↔ concrete `os_cap_arena` CHECK == 0):
    --     invokes concrete `os_nvme_queue_v2`, returns exact `evalStoreWorldProg` & frozen queue return code
    --     & state update, with `invokeAuthority(CHECK, some p)` strictly preceding `commitProtectedSink(NVME, some p)`
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]
          s0 post ∧
        post.halted = true ∧
        post.callCount = 2 ∧
        post.regs .rax = (evalStoreWorldProg childProg_3 [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        post.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 post.mem (init.rsi + 120#64) = post.regs .rax) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg osStepRootNvmeAuthV2LinkedBytes realComposedCallees
          init.readable writable havoc steps machEvs s0 st →
        st.halted = true →
        machEvs =
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧
        st.callCount = 2 ∧
        st.regs .rax = (evalStoreWorldProg childProg_3 [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        st.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 st.mem (init.rsi + 120#64) = st.regs .rax)) := by
  dsimp only
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8⟩ := osStepRootNvmeAuthV2_image_layout
  have hAll := osStepRootNvmeAuth_event3_all_execs_authorized
    init writable stackLimit stackMem0 havoc hevent halign hstack hdisj hpre hworldIo
  refine ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, osStepRootNvmeAuth_static_stack,
    hAll.1, hAll.2, ?_, ?_, ?_⟩
  · intro hunbooted
    obtain ⟨hEx, hUnbAll⟩ := osStepRootNvmeAuth_event3_unbooted_e2e
      init writable stackLimit stackMem0 havoc hevent hunbooted halign hstack hdisj hpre hworldIo
    exact ⟨hEx, fun steps machEvs st hex =>
      let ⟨h1, h2, h3, h4⟩ := hUnbAll steps machEvs st hex
      ⟨h1, h2, h3, fun hh => (h4 hh).1⟩⟩
  · intro hbooted hsubOp hdenied
    obtain ⟨hrc, hEx, hDenAll⟩ := osStepRootNvmeAuth_event3_denied_e2e
      init writable stackLimit stackMem0 havoc hevent hbooted hsubOp hdenied halign hstack hdisj hpre hworldIo
    exact ⟨hrc, hEx, fun steps machEvs st hex =>
      let ⟨_, hSink, hMem, hHalt⟩ := hDenAll steps machEvs st hex
      ⟨hSink, hMem, fun hh => let ⟨e1, e2, e3, _⟩ := hHalt hh; ⟨e1, e2, e3⟩⟩⟩
  · intro hbooted hsubOp hallowed
    obtain ⟨hrc, ⟨steps, post, hex, hh, hcc, hr1, hr2, hm1, hm2, h120, _, _⟩, hAuthAll⟩ :=
      osStepRootNvmeAuth_event3_authorized_e2e
        init writable stackLimit stackMem0 havoc hevent hbooted hsubOp hallowed halign hstack hdisj hpre hworldIo
    refine ⟨hrc, ⟨steps, post, hex, hh, hcc, hr1, hr2, hm1, hm2, h120⟩, fun steps' machEvs st hex' hh' => ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := (hAuthAll steps' machEvs st hex').2.2.2 hh'
    exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

/-! ============================================================================
    SECTION 7: Real-Machine Non-Vacuity Witnesses (ZERO Mock Executor!)
               Running REAL `ExecRALinkedWithEvents` + REAL `ExecRALinked` +
               REAL `osStepRootNvmeAuthV2LinkedBytes` + REAL `realComposedCallees`
               + Fail-Closed Negative Controls
    ============================================================================ -/

section RealMachineNonVacuityWitnesses

def witnessWorldAddr  : BitVec 64 := 0x0022_0000#64
def witnessIoAddr     : BitVec 64 := 0x0023_0000#64
def witnessNvmeAddr   : BitVec 64 := witnessWorldAddr + 8192#64
def witnessRsp0       : BitVec 64 := 0x0021_EFF8#64
def witnessStackLimit : Nat       := 1536
def witnessRanges     : List MemRange :=
  [(witnessWorldAddr, 16384#64), (witnessIoAddr, 128#64)]

private def writeCapBlock (m : Mem) (booted inUse rights : BitVec 64) : Mem :=
  let m1 := writeU64 m  (witnessWorldAddr + 0x8c0#64) booted
  let m2 := writeU64 m1 (witnessWorldAddr + 64#64) inUse
  let m3 := writeU64 m2 (witnessWorldAddr + 72#64) schemeBlk
  let m4 := writeU64 m3 (witnessWorldAddr + 80#64) rights
  writeU64 m4 (witnessWorldAddr + 88#64) 1#64

private def writeNvmeHdrBlock (m : Mem) (sqTail cqHead cqPhase submitted completed : BitVec 64) : Mem :=
  let m1 := writeU64 m  (witnessNvmeAddr + 0#64)  16#64
  let m2 := writeU64 m1 (witnessNvmeAddr + 8#64)  sqTail
  let m3 := writeU64 m2 (witnessNvmeAddr + 16#64) cqHead
  let m4 := writeU64 m3 (witnessNvmeAddr + 24#64) cqPhase
  let m5 := writeU64 m4 (witnessNvmeAddr + 32#64) 1024#64
  let m6 := writeU64 m5 (witnessNvmeAddr + 40#64) submitted
  writeU64 m6 (witnessNvmeAddr + 48#64) completed

private def writeCqeBlock (m : Mem) (cqHead cqeCid cqeStatus : BitVec 64) : Mem :=
  let cqeBase := witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64)
  let m1 := writeU16 m  (cqeBase + 12#64) (BitVec.extractLsb' 0 16 cqeCid)
  writeU16 m1 (cqeBase + 14#64) (BitVec.extractLsb' 0 16 cqeStatus)

private def writeIoBlock (m : Mem) (capGen subOp opcode : BitVec 64) : Mem :=
  let m1 := writeU64 m  (witnessIoAddr + 0#64)  0#64
  let m2 := writeU64 m1 (witnessIoAddr + 8#64)  capGen
  let m3 := writeU64 m2 (witnessIoAddr + 24#64) subOp
  let m4 := writeU64 m3 (witnessIoAddr + 32#64) opcode
  let m5 := writeU64 m4 (witnessIoAddr + 40#64) 1#64
  let m6 := writeU64 m5 (witnessIoAddr + 48#64) 0#64
  let m7 := writeU64 m6 (witnessIoAddr + 56#64) 1#64
  writeU64 m7 (witnessIoAddr + 64#64) 0x4000#64

/-- Concrete initial heap memory builder matching the REAL `os_cap_arena` slot-0 layout
(`[world + 64] = in_use`, `[world + 72] = scheme`, `[world + 80] = rights`, `[world + 88] = epoch`),
REAL `root_meta` (`[world + 0x8c0] = booted`), REAL `os_nvme_queue_v2` header & CQE, and REAL `%io`! -/
def mkRealWitnessMem
    (booted inUse rights capGen subOp opcode
     sqTail cqHead cqPhase submitted completed
     cqeCid cqeStatus : BitVec 64) : Mem :=
  let m0 : Mem := fun _ => 0
  let m1 := writeCapBlock m0 booted inUse rights
  let m2 := writeNvmeHdrBlock m1 sqTail cqHead cqPhase submitted completed
  let m3 := writeCqeBlock m2 cqHead cqeCid cqeStatus
  writeIoBlock m3 capGen subOp opcode

def mkRealWitnessInit (mem : Mem) : MemAbiInitState where
  rdi := witnessWorldAddr
  rsi := witnessIoAddr
  rdx := 3#64
  rcx := 0#64
  rax0 := 0#64
  rbx0 := 0x1111#64
  rbp0 := 0x2222#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  r12_0 := 0x3333#64
  r13_0 := 0x4444#64
  r14_0 := 0x5555#64
  r15_0 := 0x6666#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := witnessRsp0
  retAddr := 0x0020_00F0#64
  mem0 := mem
  readable := witnessRanges

private theorem witness_world_io_disjoint : RootWorldIoDisjoint witnessWorldAddr witnessIoAddr := by
  unfold RootWorldIoDisjoint witnessWorldAddr witnessIoAddr; decide

private theorem witness_stack_disjoint :
    StackMemDisjoint witnessRsp0 witnessStackLimit witnessRanges witnessRanges := by
  unfold StackMemDisjoint stackRange witnessRsp0 witnessStackLimit witnessRanges
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem witness_entry_pre (mem : Mem) :
    SWEntryPreSat osStepRootNvmeAuthEntryPre (mkRealWitnessInit mem) witnessRanges := by
  unfold SWEntryPreSat SWEntryPreSatRaw osStepRootNvmeAuthEntryPre mkRealWitnessInit witnessRanges
  dsimp only
  refine ⟨(fun _ h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩

private theorem witness_readU64_eq_of_inRange
    {m1 m2 : Mem} {base : BitVec 64} {len off : Nat}
    (hlen : len < 2 ^ 64) (hoff : off + 8 ≤ len)
    (h : ∀ a, inRange a (base, BitVec.ofNat 64 len) → m1 a = m2 a) :
    readU64 m1 (base + BitVec.ofNat 64 off) = readU64 m2 (base + BitVec.ofNat 64 off) := by
  apply readU64_congr_bytes
  intro k hk
  apply h
  unfold inRange inRangeB
  dsimp only
  rw [BitVec.add_assoc, bv64_add_sub_cancel_left]
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem writeU16_outside_nat {m : Mem} {addr a : BitVec 64} {v : BitVec 16}
    (haddr : addr.toNat + 2 < 2 ^ 64)
    (hout : a.toNat < addr.toNat ∨ addr.toNat + 2 ≤ a.toNat) :
    writeU16 m addr v a = m a := by
  have hne0 : a ≠ addr := by intro h; subst h; omega
  have hne1 : a ≠ addr + 1#64 := by
    intro h; have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at hn
    omega
  simp only [writeU16, writeU8Bv, NobleMemSem.writeU8,
    beq_false_of_ne hne0, beq_false_of_ne hne1, Bool.cond_false]

private theorem readU16_writeU16_eq (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    readU16 (writeU16 m addr v) addr = v := by
  have hne1 : addr ≠ addr + 1#64 := by simp
  unfold readU16 writeU16 writeU8Bv NobleMemSem.writeU8
  simp only [beq_self_eq_true, beq_false_of_ne hne1, Bool.cond_true, Bool.cond_false]
  change (BitVec.zeroExtend 16 (v.extractLsb' 0 8)) |||
    ((BitVec.zeroExtend 16 (v.extractLsb' 8 8)) <<< 8) = v
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_extractLsb']
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) := by omega
  rcases hsplit with h | ⟨h1, h2⟩
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, h2]

private theorem readU16_writeU16_of_nat_disj (m : Mem) {a1 a2 : BitVec 64} {v : BitVec 16}
    (h1 : a1.toNat + 2 < 2 ^ 64) (h2 : a2.toNat + 2 < 2 ^ 64)
    (hsep : a1.toNat + 2 ≤ a2.toNat ∨ a2.toNat + 2 ≤ a1.toNat) :
    readU16 (writeU16 m a2 v) a1 = readU16 m a1 := by
  have h1' : (a1 + 1#64).toNat = a1.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  apply readU16_congr_bytes
  · exact writeU16_outside_nat h2 (by rcases hsep with h | h <;> omega)
  · exact writeU16_outside_nat h2 (by rw [h1']; rcases hsep with h | h <;> omega)

private theorem writeIoBlock_below (m : Mem) (capGen subOp opcode a : BitVec 64)
    (hlt : a.toNat < witnessIoAddr.toNat) :
    writeIoBlock m capGen subOp opcode a = m a := by
  have hio : witnessIoAddr.toNat = 0x0023_0000 := rfl
  unfold writeIoBlock
  rw [writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0040; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0038; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0030; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0028; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0020; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0018; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0008; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0023_0000; omega))]

private theorem writeCqeBlock_below (m : Mem) (cqHead cqeCid cqeStatus a : BitVec 64)
    (hlt : a.toNat < (witnessNvmeAddr + 1088#64).toNat) :
    writeCqeBlock m cqHead cqeCid cqeStatus a = m a := by
  unfold writeCqeBlock
  have hidx : (cqHead &&& 15#64).toNat ≤ 15 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hbase : (witnessNvmeAddr + 1088#64).toNat = 0x0022_2440 := rfl
  have hmul : (16#64 * (cqHead &&& 15#64)).toNat = 16 * (cqHead &&& 15#64).toNat := by
    rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcqe : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64)).toNat =
      0x0022_2440 + 16 * (cqHead &&& 15#64).toNat := by
    rw [BitVec.toNat_add, hbase, hmul, Nat.mod_eq_of_lt (by omega)]
  have h12 : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 12#64).toNat =
      0x0022_2440 + 16 * (cqHead &&& 15#64).toNat + 12 := by
    rw [BitVec.toNat_add, hcqe, show (12#64 : BitVec 64).toNat = 12 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h14 : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 14#64).toNat =
      0x0022_2440 + 16 * (cqHead &&& 15#64).toNat + 14 := by
    rw [BitVec.toNat_add, hcqe, show (14#64 : BitVec 64).toNat = 14 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [writeU16_outside_nat (by omega) (Or.inl (by omega)),
      writeU16_outside_nat (by omega) (Or.inl (by omega))]

private theorem writeNvmeHdrBlock_below (m : Mem) (sqTail cqHead cqPhase submitted completed a : BitVec 64)
    (hlt : a.toNat < witnessNvmeAddr.toNat) :
    writeNvmeHdrBlock m sqTail cqHead cqPhase submitted completed a = m a := by
  have hn : witnessNvmeAddr.toNat = 0x0022_2000 := rfl
  unfold writeNvmeHdrBlock
  rw [writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2030; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2028; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2020; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2018; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2010; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2008; omega)),
      writeU64_outside_nat (by decide) (Or.inl (by change a.toNat < 0x0022_2000; omega))]

private theorem readU64_writeIoBlock_below (m : Mem) (capGen subOp opcode a : BitVec 64)
    (hlt : a.toNat + 8 ≤ witnessIoAddr.toNat) :
    readU64 (writeIoBlock m capGen subOp opcode) a = readU64 m a := by
  apply readU64_congr_bytes; intro k hk
  apply writeIoBlock_below
  have hnat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    have hio : witnessIoAddr.toNat = 0x0023_0000 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readU64_writeCqeBlock_below (m : Mem) (cqHead cqeCid cqeStatus a : BitVec 64)
    (hlt : a.toNat + 8 ≤ (witnessNvmeAddr + 1088#64).toNat) :
    readU64 (writeCqeBlock m cqHead cqeCid cqeStatus) a = readU64 m a := by
  apply readU64_congr_bytes; intro k hk
  apply writeCqeBlock_below
  have hnat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    have hc : (witnessNvmeAddr + 1088#64).toNat = 0x0022_2440 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readU64_writeNvmeHdrBlock_below (m : Mem) (sqTail cqHead cqPhase submitted completed a : BitVec 64)
    (hlt : a.toNat + 8 ≤ witnessNvmeAddr.toNat) :
    readU64 (writeNvmeHdrBlock m sqTail cqHead cqPhase submitted completed) a = readU64 m a := by
  apply readU64_congr_bytes; intro k hk
  apply writeNvmeHdrBlock_below
  have hnat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    have hn : witnessNvmeAddr.toNat = 0x0022_2000 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readU16_writeIoBlock_below (m : Mem) (capGen subOp opcode a : BitVec 64)
    (hlt : a.toNat + 2 ≤ witnessIoAddr.toNat) :
    readU16 (writeIoBlock m capGen subOp opcode) a = readU16 m a := by
  have hio : witnessIoAddr.toNat = 0x0023_0000 := rfl
  have h1 : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  apply readU16_congr_bytes
  · exact writeIoBlock_below _ _ _ _ _ (by omega)
  · exact writeIoBlock_below _ _ _ _ _ (by omega)

private theorem writeCapBlock_reads (m : Mem) (booted inUse rights : BitVec 64) :
    let m' := writeCapBlock m booted inUse rights
    readU64 m' (witnessWorldAddr + 0x8c0#64 + 0#64) = booted ∧
    readU64 m' (witnessWorldAddr + 64#64) = inUse ∧
    readU64 m' (witnessWorldAddr + 72#64) = schemeBlk ∧
    readU64 m' (witnessWorldAddr + 80#64) = rights ∧
    readU64 m' (witnessWorldAddr + 88#64) = 1#64 := by
  dsimp only [writeCapBlock]
  rw [BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, readU64_writeU64_eq _ _ _⟩
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]

private theorem writeNvmeHdrBlock_reads (m : Mem) (sqTail cqHead cqPhase submitted completed : BitVec 64) :
    let m' := writeNvmeHdrBlock m sqTail cqHead cqPhase submitted completed
    readU64 m' witnessNvmeAddr = 16#64 ∧
    readU64 m' (witnessNvmeAddr + 8#64) = sqTail ∧
    readU64 m' (witnessNvmeAddr + 16#64) = cqHead ∧
    readU64 m' (witnessNvmeAddr + 24#64) = cqPhase ∧
    readU64 m' (witnessNvmeAddr + 32#64) = 1024#64 ∧
    readU64 m' (witnessNvmeAddr + 40#64) = submitted ∧
    readU64 m' (witnessNvmeAddr + 48#64) = completed := by
  dsimp only [writeNvmeHdrBlock]
  rw [BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, readU64_writeU64_eq _ _ _⟩
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]

private theorem writeCqeBlock_reads (m : Mem) (cqHead cqeCid cqeStatus : BitVec 64) :
    let m'      := writeCqeBlock m cqHead cqeCid cqeStatus
    let cqeBase := witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64)
    readU16 m' (cqeBase + 12#64) = BitVec.extractLsb' 0 16 cqeCid ∧
    readU16 m' (cqeBase + 14#64) = BitVec.extractLsb' 0 16 cqeStatus := by
  dsimp only [writeCqeBlock]
  have hidx : (cqHead &&& 15#64).toNat ≤ 15 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hbase : (witnessNvmeAddr + 1088#64).toNat = 0x0022_2440 := rfl
  have hmul : (16#64 * (cqHead &&& 15#64)).toNat = 16 * (cqHead &&& 15#64).toNat := by
    rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcqe : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64)).toNat =
      0x0022_2440 + 16 * (cqHead &&& 15#64).toNat := by
    rw [BitVec.toNat_add, hbase, hmul, Nat.mod_eq_of_lt (by omega)]
  have h12 : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 12#64).toNat =
      0x0022_2440 + 16 * (cqHead &&& 15#64).toNat + 12 := by
    rw [BitVec.toNat_add, hcqe, show (12#64 : BitVec 64).toNat = 12 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h14 : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 14#64).toNat =
      0x0022_2440 + 16 * (cqHead &&& 15#64).toNat + 14 := by
    rw [BitVec.toNat_add, hcqe, show (14#64 : BitVec 64).toNat = 14 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, readU16_writeU16_eq _ _ _⟩
  rw [readU16_writeU16_of_nat_disj _ (by omega) (by omega) (Or.inl (by omega)), readU16_writeU16_eq]

private theorem writeIoBlock_reads (m : Mem) (capGen subOp opcode : BitVec 64) :
    let m' := writeIoBlock m capGen subOp opcode
    readU64 m' (witnessIoAddr + 0#64)  = 0#64 ∧
    readU64 m' (witnessIoAddr + 8#64)  = capGen ∧
    readU64 m' (witnessIoAddr + 24#64) = subOp ∧
    readU64 m' (witnessIoAddr + 32#64) = opcode ∧
    readU64 m' (witnessIoAddr + 40#64) = 1#64 ∧
    readU64 m' (witnessIoAddr + 48#64) = 0#64 ∧
    readU64 m' (witnessIoAddr + 56#64) = 1#64 ∧
    readU64 m' (witnessIoAddr + 64#64) = 0x4000#64 := by
  dsimp only [writeIoBlock]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, readU64_writeU64_eq _ _ _⟩
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]
  · rw [readU64_writeU64_of_nat_disj _ (by decide) (by decide) (by decide),
        readU64_writeU64_eq]

private structure RealWitnessReads
    (m : Mem) (booted inUse rights capGen subOp opcode
     sqTail cqHead cqPhase submitted completed cqeCid cqeStatus : BitVec 64) : Prop where
  bootedEq    : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) = booted
  inUseEq     : readU64 m (witnessWorldAddr + 64#64) = inUse
  schemeEq    : readU64 m (witnessWorldAddr + 72#64) = schemeBlk
  rightsEq    : readU64 m (witnessWorldAddr + 80#64) = rights
  epochEq     : readU64 m (witnessWorldAddr + 88#64) = 1#64
  qsizeEq     : readU64 m witnessNvmeAddr = 16#64
  sqTailEq    : readU64 m (witnessNvmeAddr + 8#64) = sqTail
  cqHeadEq    : readU64 m (witnessNvmeAddr + 16#64) = cqHead
  cqPhaseEq   : readU64 m (witnessNvmeAddr + 24#64) = cqPhase
  maxLbaEq    : readU64 m (witnessNvmeAddr + 32#64) = 1024#64
  submittedEq : readU64 m (witnessNvmeAddr + 40#64) = submitted
  completedEq : readU64 m (witnessNvmeAddr + 48#64) = completed
  cqeCidEq    : readU16 m (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 12#64) =
                  BitVec.extractLsb' 0 16 cqeCid
  cqeStatusEq : readU16 m (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 14#64) =
                  BitVec.extractLsb' 0 16 cqeStatus
  capSlotEq   : readU64 m (witnessIoAddr + 0#64)  = 0#64
  capGenEq    : readU64 m (witnessIoAddr + 8#64)  = capGen
  subOpEq     : readU64 m (witnessIoAddr + 24#64) = subOp
  opcodeEq    : readU64 m (witnessIoAddr + 32#64) = opcode
  nsidEq      : readU64 m (witnessIoAddr + 40#64) = 1#64
  slbaEq      : readU64 m (witnessIoAddr + 48#64) = 0#64
  nlbEq       : readU64 m (witnessIoAddr + 56#64) = 1#64
  prp1Eq      : readU64 m (witnessIoAddr + 64#64) = 0x4000#64

private theorem realWitnessMem_reads
    (booted inUse rights capGen subOp opcode
     sqTail cqHead cqPhase submitted completed cqeCid cqeStatus : BitVec 64) :
    RealWitnessReads
      (mkRealWitnessMem booted inUse rights capGen subOp opcode
        sqTail cqHead cqPhase submitted completed cqeCid cqeStatus)
      booted inUse rights capGen subOp opcode
      sqTail cqHead cqPhase submitted completed cqeCid cqeStatus := by
  have hCap := writeCapBlock_reads (fun _ => 0) booted inUse rights
  have hNvme := writeNvmeHdrBlock_reads (writeCapBlock (fun _ => 0) booted inUse rights)
    sqTail cqHead cqPhase submitted completed
  have hCqe := writeCqeBlock_reads
    (writeNvmeHdrBlock (writeCapBlock (fun _ => 0) booted inUse rights) sqTail cqHead cqPhase submitted completed)
    cqHead cqeCid cqeStatus
  have hIo := writeIoBlock_reads
    (writeCqeBlock
      (writeNvmeHdrBlock (writeCapBlock (fun _ => 0) booted inUse rights) sqTail cqHead cqPhase submitted completed)
      cqHead cqeCid cqeStatus)
    capGen subOp opcode
  have hidx : (cqHead &&& 15#64).toNat ≤ 15 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hcqeLt : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 12#64).toNat + 2 ≤ witnessIoAddr.toNat ∧
                (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 14#64).toNat + 2 ≤ witnessIoAddr.toNat := by
    have hbase : (witnessNvmeAddr + 1088#64).toNat = 0x0022_2440 := rfl
    have hio   : witnessIoAddr.toNat = 0x0023_0000 := rfl
    have hmul : (16#64 * (cqHead &&& 15#64)).toNat = 16 * (cqHead &&& 15#64).toNat := by
      rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hcqe : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64)).toNat =
        0x0022_2440 + 16 * (cqHead &&& 15#64).toNat := by
      rw [BitVec.toNat_add, hbase, hmul, Nat.mod_eq_of_lt (by omega)]
    have h12 : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 12#64).toNat =
        0x0022_2440 + 16 * (cqHead &&& 15#64).toNat + 12 := by
      rw [BitVec.toNat_add, hcqe, show (12#64 : BitVec 64).toNat = 12 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h14 : (witnessNvmeAddr + 1088#64 + 16#64 * (cqHead &&& 15#64) + 14#64).toNat =
        0x0022_2440 + 16 * (cqHead &&& 15#64).toNat + 14 := by
      rw [BitVec.toNat_add, hcqe, show (14#64 : BitVec 64).toNat = 14 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine
    { bootedEq    := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide), readU64_writeNvmeHdrBlock_below _ _ _ _ _ _ _ (by decide)]; exact hCap.1
      inUseEq     := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide), readU64_writeNvmeHdrBlock_below _ _ _ _ _ _ _ (by decide)]; exact hCap.2.1
      schemeEq    := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide), readU64_writeNvmeHdrBlock_below _ _ _ _ _ _ _ (by decide)]; exact hCap.2.2.1
      rightsEq    := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide), readU64_writeNvmeHdrBlock_below _ _ _ _ _ _ _ (by decide)]; exact hCap.2.2.2.1
      epochEq     := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide), readU64_writeNvmeHdrBlock_below _ _ _ _ _ _ _ (by decide)]; exact hCap.2.2.2.2
      qsizeEq     := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.1
      sqTailEq    := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.2.1
      cqHeadEq    := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.2.2.1
      cqPhaseEq   := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.2.2.2.1
      maxLbaEq    := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.2.2.2.2.1
      submittedEq := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.2.2.2.2.2.1
      completedEq := by unfold mkRealWitnessMem; rw [readU64_writeIoBlock_below _ _ _ _ _ (by decide), readU64_writeCqeBlock_below _ _ _ _ _ (by decide)]; exact hNvme.2.2.2.2.2.2
      cqeCidEq    := by unfold mkRealWitnessMem; rw [readU16_writeIoBlock_below _ _ _ _ _ hcqeLt.1]; exact hCqe.1
      cqeStatusEq := by unfold mkRealWitnessMem; rw [readU16_writeIoBlock_below _ _ _ _ _ hcqeLt.2]; exact hCqe.2
      capSlotEq   := hIo.1
      capGenEq    := hIo.2.1
      subOpEq     := hIo.2.2.1
      opcodeEq    := hIo.2.2.2.1
      nsidEq      := hIo.2.2.2.2.1
      slbaEq      := hIo.2.2.2.2.2.1
      nlbEq       := hIo.2.2.2.2.2.2.1
      prp1Eq      := hIo.2.2.2.2.2.2.2 }

/-- **Real-Machine Non-Vacuity Witness 1 — Unbooted (`booted = 0`)**:
Runs REAL `osStepRootNvmeAuthV2LinkedBytes` + REAL `realComposedCallees` (ZERO mock executor!),
arbitrary `stackMem0 : Mem`, universal `havoc : RAHavoc`! -/
theorem witness_unbooted (stackMem0 : Mem) (havoc : RAHavoc) :
    let m    := mkRealWitnessMem 0#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
    let init := mkRealWitnessInit m
    let s0   := mkInitialRAState init witnessStackLimit stackMem0
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps [] s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 0 ∧
      post.regs .rax = 0xffffffffffffffe2#64 ∧
      (∀ a, inRange a (nvmeStateRange witnessWorldAddr) → post.mem a = init.mem0 a) := by
  dsimp only
  have hr := realWitnessMem_reads 0#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hcert := composed_nvme_auth_e2e_closed_certified
    (mkRealWitnessInit (mkRealWitnessMem 0#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64))
    witnessRanges witnessStackLimit stackMem0 havoc rfl (by decide) (by decide)
    witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  obtain ⟨steps, post, hex, hh, hcc, hrax, hmem⟩ := (hcert.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.bootedEq).1
  exact ⟨steps, post, hex, execRALinkedWithEvents_erase hex, hh, hcc, hrax, hmem⟩

/-- **Real-Machine Non-Vacuity Witness 2 — Denied Revoked Cap (`in_use = 0`, WRITE)**:
Runs REAL `osStepRootNvmeAuthV2LinkedBytes` + REAL `realComposedCallees` (ZERO mock executor!)! -/
theorem witness_denied_revoked (stackMem0 : Mem) (havoc : RAHavoc) :
    let m    := mkRealWitnessMem 1#64 0#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
    let init := mkRealWitnessInit m
    let s0   := mkInitialRAState init witnessStackLimit stackMem0
    let req  := mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps [.invokeAuthority capAuthId req none] s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 1 ∧
      post.regs .rax = 0xffffffffffffffe2#64 ∧
      (∀ a, inRange a (nvmeStateRange witnessWorldAddr) → post.mem a = init.mem0 a) := by
  dsimp only
  let m := mkRealWitnessMem 1#64 0#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hr := realWitnessMem_reads 1#64 0#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hcert := composed_nvme_auth_e2e_closed_certified
    (mkRealWitnessInit m) witnessRanges witnessStackLimit stackMem0 havoc rfl (by decide) (by decide)
    witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  have hboot : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) ≠ 0#64 := by rw [hr.bootedEq]; decide
  have hden  : ¬ Event3CapAuthorized m witnessWorldAddr witnessIoAddr := by
    intro h; have huse := h.2.1
    rw [hr.capSlotEq, show capSlotOff 0#64 = 0#64 by decide, BitVec.add_zero, hr.inUseEq] at huse
    exact absurd huse (by decide)
  obtain ⟨_, ⟨steps, post, hex, hh, hcc, hrax, hmem⟩, _⟩ :=
    hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hboot (Or.inl hr.subOpEq) hden
  have hevEq :
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))
        none] =
      [ProtectedEvent.invokeAuthority capAuthId (mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite) none] := by
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 1#64 1#64 = blkRightWrite by decide]
  exact ⟨steps, post, hevEq ▸ hex, execRALinkedWithEvents_erase hex, hh, hcc, hrax, hmem⟩

/-- **Real-Machine Non-Vacuity Witness 3 — Denied FLUSH (`opcode = 0`) with READ-Only Cap (`rights = 1`)**:
Runs REAL `osStepRootNvmeAuthV2LinkedBytes` + REAL `realComposedCallees` (ZERO mock executor!)! -/
theorem witness_authorized_flush_denied_readonly (stackMem0 : Mem) (havoc : RAHavoc) :
    let m    := mkRealWitnessMem 1#64 1#64 blkRightRead 1#64 1#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
    let init := mkRealWitnessInit m
    let s0   := mkInitialRAState init witnessStackLimit stackMem0
    let req  := mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps [.invokeAuthority capAuthId req none] s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 1 ∧
      post.regs .rax = 0xffffffffffffffe2#64 ∧
      (∀ a, inRange a (nvmeStateRange witnessWorldAddr) → post.mem a = init.mem0 a) := by
  dsimp only
  let m := mkRealWitnessMem 1#64 1#64 blkRightRead 1#64 1#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hr := realWitnessMem_reads 1#64 1#64 blkRightRead 1#64 1#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hcert := composed_nvme_auth_e2e_closed_certified
    (mkRealWitnessInit m) witnessRanges witnessStackLimit stackMem0 havoc rfl (by decide) (by decide)
    witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  have hboot : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) ≠ 0#64 := by rw [hr.bootedEq]; decide
  have hden  : ¬ Event3CapAuthorized m witnessWorldAddr witnessIoAddr := by
    intro h; have hrg := h.2.2.2.2
    rw [hr.capSlotEq, show capSlotOff 0#64 = 0#64 by decide, BitVec.add_zero,
        hr.rightsEq, hr.subOpEq, hr.opcodeEq] at hrg
    exact absurd hrg (by decide)
  obtain ⟨_, ⟨steps, post, hex, hh, hcc, hrax, hmem⟩, _⟩ :=
    hcert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hboot (Or.inl hr.subOpEq) hden
  have hevEq :
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))
        none] =
      [ProtectedEvent.invokeAuthority capAuthId (mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite) none] := by
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 1#64 0#64 = blkRightWrite by decide]
  exact ⟨steps, post, hevEq ▸ hex, execRALinkedWithEvents_erase hex, hh, hcc, hrax, hmem⟩

/-- **Real-Machine Non-Vacuity Witness 4 — Authorized WRITE SUBMIT (`rc = 0`, `sq_tail = 1`,
`submitted = 1`, `io[104] = cid = 0`, `io[112] = new_tail = 1`, `io[120] = 0`)**:
Runs REAL `osStepRootNvmeAuthV2LinkedBytes` + REAL `realComposedCallees` (ZERO mock executor!)! -/
theorem witness_authorized_write (stackMem0 : Mem) (havoc : RAHavoc) :
    let m       := mkRealWitnessMem 1#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
    let init    := mkRealWitnessInit m
    let s0      := mkInitialRAState init witnessStackLimit stackMem0
    let req     := mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite
    let permit  := mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightWrite
    let authEvs := [.invokeAuthority capAuthId req (some permit),
                    .commitProtectedSink nvmeSinkId witnessNvmeAddr (some permit)]
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps authEvs s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 2 ∧
      post.regs .rax = 0#64 ∧
      readU64 post.mem (witnessIoAddr + 104#64) = 0#64 ∧
      readU64 post.mem (witnessIoAddr + 112#64) = 1#64 ∧
      readU64 post.mem (witnessNvmeAddr + 8#64) = 1#64 ∧
      readU64 post.mem (witnessNvmeAddr + 40#64) = 1#64 ∧
      readU64 post.mem (witnessIoAddr + 120#64) = 0#64 ∧
      EventTraceAuthorized (nvmeAuthPolicy witnessWorldAddr 1#64 blkRightWrite true) authEvs ∧
      SinkPrecededByMatchingCheck authEvs := by
  dsimp only
  let m := mkRealWitnessMem 1#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hr := realWitnessMem_reads 1#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 0#64 0#64 0#64 0#64
  have hboot : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) ≠ 0#64 := by rw [hr.bootedEq]; decide
  have hok   : Event3CapAuthorized m witnessWorldAddr witnessIoAddr := by
    unfold Event3CapAuthorized; dsimp only
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq,
      show capSlotOff 0#64 = 0#64 by decide]
    simp only [BitVec.add_zero]
    rw [hr.inUseEq, hr.schemeEq, hr.rightsEq, hr.epochEq]
    exact ⟨by decide, rfl, rfl, rfl, by decide⟩
  obtain ⟨_, ⟨steps, post, hex, hh, hcc, _, hraxFroz, hmemN, hmemIo, h120, hauthEv, hprec⟩, _⟩ :=
    osStepRootNvmeAuth_event3_authorized_e2e
      (mkRealWitnessInit m) witnessRanges witnessStackLimit stackMem0 havoc rfl hboot (Or.inl hr.subOpEq) hok
      (by decide) (by decide) witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  dsimp only [mkRealWitnessInit] at hraxFroz hmemN hmemIo h120
  have hvalidB : nvmeV2ValidSubmitB m (witnessWorldAddr + 8192#64) witnessIoAddr = true := by
    unfold nvmeV2ValidSubmitB; dsimp only
    rw [hr.opcodeEq, hr.nsidEq, hr.slbaEq, hr.nlbEq, hr.prp1Eq, show readU64 m (witnessWorldAddr + 8192#64 + 32#64) = 1024#64 from hr.maxLbaEq]
    decide
  have hultB : BitVec.ult (readU64 m (witnessWorldAddr + 8192#64 + 40#64) - readU64 m (witnessWorldAddr + 8192#64 + 48#64)) 16#64 = true := by
    rw [show readU64 m (witnessWorldAddr + 8192#64 + 40#64) = 0#64 from hr.submittedEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 48#64) = 0#64 from hr.completedEq]; decide
  have hqEq : readU64 m (witnessWorldAddr + 8192#64) = 16#64 := hr.qsizeEq
  have hrax0 : post.regs .rax = 0#64 := by
    rw [hraxFroz, hr.subOpEq]; unfold nvmeV2FrozenSpecRet
    rw [hqEq, hvalidB, hultB]; decide
  have hspecMem : nvmeV2FrozenSpecMem m (witnessWorldAddr + 8192#64) witnessIoAddr 1#64 =
      nvmeV2ExpectedSubmitAcceptMem m (witnessWorldAddr + 8192#64) witnessIoAddr := by
    unfold nvmeV2FrozenSpecMem
    rw [hqEq, hvalidB, hultB]; rfl
  have hf := nvmeV2ExpectedSubmitAcceptMem_fields m witness_world_io_disjoint.toNvmeV2IoLayout (by decide) (by decide)
  dsimp only at hf
  have hio104 : readU64 post.mem (witnessIoAddr + 104#64) = 0#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 8)
      (by decide) (by omega) hmemIo
    rw [show (witnessIoAddr + 96#64) + 8#64 = witnessIoAddr + 104#64 by decide] at h
    rw [h, hr.subOpEq, hspecMem, hf.2.1, show readU64 m (witnessWorldAddr + 8192#64 + 40#64) = 0#64 from hr.submittedEq]; decide
  have hio112 : readU64 post.mem (witnessIoAddr + 112#64) = 1#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 16)
      (by decide) (by omega) hmemIo
    rw [show (witnessIoAddr + 96#64) + 16#64 = witnessIoAddr + 112#64 by decide] at h
    rw [h, hr.subOpEq, hspecMem, hf.1, show readU64 m (witnessWorldAddr + 8192#64 + 8#64) = 0#64 from hr.sqTailEq]; decide
  have hn8 : readU64 post.mem (witnessNvmeAddr + 8#64) = 1#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessWorldAddr + 8192#64) (len := 4096) (off := 8)
      (by decide) (by omega) hmemN
    change readU64 post.mem (witnessWorldAddr + 8192#64 + 8#64) = 1#64
    rw [h, hr.subOpEq, hspecMem, hf.2.2.2.1, show readU64 m (witnessWorldAddr + 8192#64 + 8#64) = 0#64 from hr.sqTailEq]; decide
  have hn40 : readU64 post.mem (witnessNvmeAddr + 40#64) = 1#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessWorldAddr + 8192#64) (len := 4096) (off := 40)
      (by decide) (by omega) hmemN
    change readU64 post.mem (witnessWorldAddr + 8192#64 + 40#64) = 1#64
    rw [h, hr.subOpEq, hspecMem, hf.2.2.1, show readU64 m (witnessWorldAddr + 8192#64 + 40#64) = 0#64 from hr.submittedEq]; decide
  have hevEq :
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))),
       ProtectedEvent.commitProtectedSink nvmeSinkId (witnessWorldAddr + 8192#64)
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64)))))] =
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite)
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightWrite)),
       ProtectedEvent.commitProtectedSink nvmeSinkId witnessNvmeAddr
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightWrite))] := by
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 1#64 1#64 = blkRightWrite by decide]
    rfl
  have hpolEq :
      nvmeAuthPolicy witnessWorldAddr (readU64 m (witnessIoAddr + 8#64))
        (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))) true =
      nvmeAuthPolicy witnessWorldAddr 1#64 blkRightWrite true := by
    rw [hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 1#64 1#64 = blkRightWrite by decide]
  exact ⟨steps, post, hevEq ▸ hex, execRALinkedWithEvents_erase hex, hh, hcc, hrax0,
    hio104, hio112, hn8, hn40, hrax0 ▸ h120, hpolEq ▸ hevEq ▸ hauthEv, hevEq ▸ hprec⟩

/-- **Real-Machine Non-Vacuity Witness 5 — Authorized POLL OK (`rc = 0`, `c_cid = 7`,
`cq_head = 1`, `io[96] = 7`, `io[104] = 1`, `io[112] = 1`, `io[120] = 0`)**:
Runs REAL `osStepRootNvmeAuthV2LinkedBytes` + REAL `realComposedCallees` (ZERO mock executor!)! -/
theorem witness_authorized_poll_ok (stackMem0 : Mem) (havoc : RAHavoc) :
    let m       := mkRealWitnessMem 1#64 1#64 blkRightRead 1#64 2#64 0#64 0#64 0#64 1#64 1#64 0#64 7#64 1#64
    let init    := mkRealWitnessInit m
    let s0      := mkInitialRAState init witnessStackLimit stackMem0
    let req     := mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightRead
    let permit  := mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightRead
    let authEvs := [.invokeAuthority capAuthId req (some permit),
                    .commitProtectedSink nvmeSinkId witnessNvmeAddr (some permit)]
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps authEvs s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 2 ∧
      post.regs .rax = 0#64 ∧
      readU64 post.mem (witnessIoAddr + 96#64) = 7#64 ∧
      readU64 post.mem (witnessIoAddr + 104#64) = 1#64 ∧
      readU64 post.mem (witnessIoAddr + 112#64) = 1#64 ∧
      readU64 post.mem (witnessNvmeAddr + 16#64) = 1#64 ∧
      readU64 post.mem (witnessIoAddr + 120#64) = 0#64 ∧
      EventTraceAuthorized (nvmeAuthPolicy witnessWorldAddr 1#64 blkRightRead true) authEvs ∧
      SinkPrecededByMatchingCheck authEvs := by
  dsimp only
  let m := mkRealWitnessMem 1#64 1#64 blkRightRead 1#64 2#64 0#64 0#64 0#64 1#64 1#64 0#64 7#64 1#64
  have hr := realWitnessMem_reads 1#64 1#64 blkRightRead 1#64 2#64 0#64 0#64 0#64 1#64 1#64 0#64 7#64 1#64
  have hboot : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) ≠ 0#64 := by rw [hr.bootedEq]; decide
  have hok   : Event3CapAuthorized m witnessWorldAddr witnessIoAddr := by
    unfold Event3CapAuthorized; dsimp only
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq,
      show capSlotOff 0#64 = 0#64 by decide]
    simp only [BitVec.add_zero]
    rw [hr.inUseEq, hr.schemeEq, hr.rightsEq, hr.epochEq]
    exact ⟨by decide, rfl, rfl, rfl, by decide⟩
  obtain ⟨_, ⟨steps, post, hex, hh, hcc, _, hraxFroz, hmemN, hmemIo, h120, hauthEv, hprec⟩, _⟩ :=
    osStepRootNvmeAuth_event3_authorized_e2e
      (mkRealWitnessInit m) witnessRanges witnessStackLimit stackMem0 havoc rfl hboot (Or.inr hr.subOpEq) hok
      (by decide) (by decide) witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  dsimp only [mkRealWitnessInit] at hraxFroz hmemN hmemIo h120
  have hpmB : nvmeV2PhaseMatchesB m (witnessWorldAddr + 8192#64) = true := by
    unfold nvmeV2PhaseMatchesB; dsimp only
    rw [show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 0#64 from hr.cqHeadEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 24#64) = 1#64 from hr.cqPhaseEq,
        show readU16 m (witnessWorldAddr + 8192#64 + 1088#64 + 16#64 * (0#64 &&& 15#64) + 14#64) = BitVec.extractLsb' 0 16 1#64 from hr.cqeStatusEq]; decide
  have hsfB : nvmeV2SfZeroB m (witnessWorldAddr + 8192#64) = true := by
    unfold nvmeV2SfZeroB; dsimp only
    rw [show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 0#64 from hr.cqHeadEq,
        show readU16 m (witnessWorldAddr + 8192#64 + 1088#64 + 16#64 * (0#64 &&& 15#64) + 14#64) = BitVec.extractLsb' 0 16 1#64 from hr.cqeStatusEq]; decide
  have hqEq : readU64 m (witnessWorldAddr + 8192#64) = 16#64 := hr.qsizeEq
  have hrax0 : post.regs .rax = 0#64 := by
    rw [hraxFroz, hr.subOpEq]; unfold nvmeV2FrozenSpecRet
    rw [hqEq, hpmB, hsfB]; decide
  have hspecMem : nvmeV2FrozenSpecMem m (witnessWorldAddr + 8192#64) witnessIoAddr 2#64 =
      nvmeV2ExpectedPollConsumeMem m (witnessWorldAddr + 8192#64) witnessIoAddr := by
    unfold nvmeV2FrozenSpecMem
    rw [hqEq, hpmB]; rfl
  have hf := nvmeV2ExpectedPollConsumeMem_fields m witness_world_io_disjoint.toNvmeV2IoLayout (by decide) (by decide)
  dsimp only at hf
  have hio96 : readU64 post.mem (witnessIoAddr + 96#64) = 7#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 0)
      (by decide) (by omega) hmemIo
    rw [BitVec.add_zero] at h
    rw [h, hr.subOpEq, hspecMem, hf.2.2.1,
        show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 0#64 from hr.cqHeadEq,
        show readU16 m (witnessWorldAddr + 8192#64 + 1088#64 + 16#64 * (0#64 &&& 15#64) + 12#64) = BitVec.extractLsb' 0 16 7#64 from hr.cqeCidEq]; decide
  have hio104 : readU64 post.mem (witnessIoAddr + 104#64) = 1#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 8)
      (by decide) (by omega) hmemIo
    rw [show (witnessIoAddr + 96#64) + 8#64 = witnessIoAddr + 104#64 by decide] at h
    rw [h, hr.subOpEq, hspecMem, hf.2.1, show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 0#64 from hr.cqHeadEq]; decide
  have hio112 : readU64 post.mem (witnessIoAddr + 112#64) = 1#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 16)
      (by decide) (by omega) hmemIo
    rw [show (witnessIoAddr + 96#64) + 16#64 = witnessIoAddr + 112#64 by decide] at h
    rw [h, hr.subOpEq, hspecMem, hf.1,
        show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 0#64 from hr.cqHeadEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 24#64) = 1#64 from hr.cqPhaseEq]; decide
  have hn16 : readU64 post.mem (witnessNvmeAddr + 16#64) = 1#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessWorldAddr + 8192#64) (len := 4096) (off := 16)
      (by decide) (by omega) hmemN
    change readU64 post.mem (witnessWorldAddr + 8192#64 + 16#64) = 1#64
    rw [h, hr.subOpEq, hspecMem, hf.2.2.2.2.2, show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 0#64 from hr.cqHeadEq]; decide
  have hevEq :
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))),
       ProtectedEvent.commitProtectedSink nvmeSinkId (witnessWorldAddr + 8192#64)
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64)))))] =
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightRead)
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightRead)),
       ProtectedEvent.commitProtectedSink nvmeSinkId witnessNvmeAddr
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightRead))] := by
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 2#64 0#64 = blkRightRead by decide]
    rfl
  have hpolEq :
      nvmeAuthPolicy witnessWorldAddr (readU64 m (witnessIoAddr + 8#64))
        (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))) true =
      nvmeAuthPolicy witnessWorldAddr 1#64 blkRightRead true := by
    rw [hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 2#64 0#64 = blkRightRead by decide]
  exact ⟨steps, post, hevEq ▸ hex, execRALinkedWithEvents_erase hex, hh, hcc, hrax0,
    hio96, hio104, hio112, hn16, hrax0 ▸ h120, hpolEq ▸ hevEq ▸ hauthEv, hevEq ▸ hprec⟩

/-- **Real-Machine Non-Vacuity Witness 6 — Authorized SUBMIT Queue Full under Wrapping `u64_sub`
(`submitted = 15`, `completed = 2^64 - 1` → wrapping `u64_sub = 16 >= 16` → `rax = -97`)**! -/
theorem witness_authorized_submit_full_wrap (stackMem0 : Mem) (havoc : RAHavoc) :
    let m       := mkRealWitnessMem 1#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 15#64 0xffffffffffffffff#64 0#64 0#64
    let init    := mkRealWitnessInit m
    let s0      := mkInitialRAState init witnessStackLimit stackMem0
    let req     := mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite
    let permit  := mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightWrite
    let authEvs := [.invokeAuthority capAuthId req (some permit),
                    .commitProtectedSink nvmeSinkId witnessNvmeAddr (some permit)]
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps authEvs s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 2 ∧
      post.regs .rax = 0xffffffffffffff9f#64 ∧
      (∀ a, inRange a (nvmeStateRange witnessWorldAddr) → post.mem a = m a) := by
  dsimp only
  let m := mkRealWitnessMem 1#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 15#64 0xffffffffffffffff#64 0#64 0#64
  have hr := realWitnessMem_reads 1#64 1#64 3#64 1#64 1#64 1#64 0#64 0#64 1#64 15#64 0xffffffffffffffff#64 0#64 0#64
  have hboot : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) ≠ 0#64 := by rw [hr.bootedEq]; decide
  have hok   : Event3CapAuthorized m witnessWorldAddr witnessIoAddr := by
    unfold Event3CapAuthorized; dsimp only
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq,
      show capSlotOff 0#64 = 0#64 by decide]
    simp only [BitVec.add_zero]
    rw [hr.inUseEq, hr.schemeEq, hr.rightsEq, hr.epochEq]
    exact ⟨by decide, rfl, rfl, rfl, by decide⟩
  obtain ⟨_, ⟨steps, post, hex, hh, hcc, _, hraxFroz, hmemN, _, _, _, _⟩, _⟩ :=
    osStepRootNvmeAuth_event3_authorized_e2e
      (mkRealWitnessInit m) witnessRanges witnessStackLimit stackMem0 havoc rfl hboot (Or.inl hr.subOpEq) hok
      (by decide) (by decide) witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  dsimp only [mkRealWitnessInit] at hraxFroz hmemN
  have hvalidB : nvmeV2ValidSubmitB m (witnessWorldAddr + 8192#64) witnessIoAddr = true := by
    unfold nvmeV2ValidSubmitB; dsimp only
    rw [hr.opcodeEq, hr.nsidEq, hr.slbaEq, hr.nlbEq, hr.prp1Eq, show readU64 m (witnessWorldAddr + 8192#64 + 32#64) = 1024#64 from hr.maxLbaEq]
    decide
  have hultB : BitVec.ult (readU64 m (witnessWorldAddr + 8192#64 + 40#64) - readU64 m (witnessWorldAddr + 8192#64 + 48#64)) 16#64 = false := by
    rw [show readU64 m (witnessWorldAddr + 8192#64 + 40#64) = 15#64 from hr.submittedEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 48#64) = 0xffffffffffffffff#64 from hr.completedEq]; decide
  have hqEq : readU64 m (witnessWorldAddr + 8192#64) = 16#64 := hr.qsizeEq
  have hraxFull : post.regs .rax = 0xffffffffffffff9f#64 := by
    rw [hraxFroz, hr.subOpEq]; unfold nvmeV2FrozenSpecRet
    rw [hqEq, hvalidB, hultB]; decide
  have hmemUnch : ∀ a, inRange a (nvmeStateRange witnessWorldAddr) → post.mem a = m a := by
    intro a ha
    rw [hmemN a ha, hr.subOpEq]
    have hspec : nvmeV2FrozenSpecMem m (witnessWorldAddr + 8192#64) witnessIoAddr 1#64 = m := by
      unfold nvmeV2FrozenSpecMem
      rw [hqEq, hvalidB, hultB]; rfl
    rw [hspec]
  have hevEq :
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))),
       ProtectedEvent.commitProtectedSink nvmeSinkId (witnessWorldAddr + 8192#64)
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64)))))] =
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightWrite)
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightWrite)),
       ProtectedEvent.commitProtectedSink nvmeSinkId witnessNvmeAddr
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightWrite))] := by
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 1#64 1#64 = blkRightWrite by decide]
    rfl
  exact ⟨steps, post, hevEq ▸ hex, execRALinkedWithEvents_erase hex, hh, hcc, hraxFull, hmemUnch⟩

/-- **Real-Machine Non-Vacuity Witness 7 — Authorized POLL Error CQE with Head Wrap & Phase Flip
(`cq_head = 15 → 0`, `cq_phase = 1 → 0`, `status = 0x0003` → `rax = -96`, `io[104] = 0`, `io[112] = 0`)**! -/
theorem witness_authorized_poll_error_cqe_wrap (stackMem0 : Mem) (havoc : RAHavoc) :
    let m       := mkRealWitnessMem 1#64 1#64 blkRightRead 1#64 2#64 0#64 0#64 15#64 1#64 16#64 15#64 42#64 3#64
    let init    := mkRealWitnessInit m
    let s0      := mkInitialRAState init witnessStackLimit stackMem0
    let req     := mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightRead
    let permit  := mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightRead
    let authEvs := [.invokeAuthority capAuthId req (some permit),
                    .commitProtectedSink nvmeSinkId witnessNvmeAddr (some permit)]
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg witnessWorldAddr)
        osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps authEvs s0 post ∧
      ExecRALinked osStepRootNvmeAuthV2LinkedBytes realComposedCallees
        witnessRanges witnessRanges havoc steps s0 post ∧
      post.halted = true ∧
      post.callCount = 2 ∧
      post.regs .rax = 0xffffffffffffffa0#64 ∧
      readU64 post.mem (witnessIoAddr + 96#64) = 42#64 ∧
      readU64 post.mem (witnessIoAddr + 104#64) = 0#64 ∧
      readU64 post.mem (witnessIoAddr + 112#64) = 0#64 ∧
      readU64 post.mem (witnessNvmeAddr + 16#64) = 0#64 ∧
      readU64 post.mem (witnessNvmeAddr + 24#64) = 0#64 := by
  dsimp only
  let m := mkRealWitnessMem 1#64 1#64 blkRightRead 1#64 2#64 0#64 0#64 15#64 1#64 16#64 15#64 42#64 3#64
  have hr := realWitnessMem_reads 1#64 1#64 blkRightRead 1#64 2#64 0#64 0#64 15#64 1#64 16#64 15#64 42#64 3#64
  have hboot : readU64 m (witnessWorldAddr + 0x8c0#64 + 0#64) ≠ 0#64 := by rw [hr.bootedEq]; decide
  have hok   : Event3CapAuthorized m witnessWorldAddr witnessIoAddr := by
    unfold Event3CapAuthorized; dsimp only
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq,
      show capSlotOff 0#64 = 0#64 by decide]
    simp only [BitVec.add_zero]
    rw [hr.inUseEq, hr.schemeEq, hr.rightsEq, hr.epochEq]
    exact ⟨by decide, rfl, rfl, rfl, by decide⟩
  obtain ⟨_, ⟨steps, post, hex, hh, hcc, _, hraxFroz, hmemN, hmemIo, _, _, _⟩, _⟩ :=
    osStepRootNvmeAuth_event3_authorized_e2e
      (mkRealWitnessInit m) witnessRanges witnessStackLimit stackMem0 havoc rfl hboot (Or.inr hr.subOpEq) hok
      (by decide) (by decide) witness_stack_disjoint (witness_entry_pre _) witness_world_io_disjoint
  dsimp only [mkRealWitnessInit] at hraxFroz hmemN hmemIo
  have hpmB : nvmeV2PhaseMatchesB m (witnessWorldAddr + 8192#64) = true := by
    unfold nvmeV2PhaseMatchesB; dsimp only
    rw [show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 24#64) = 1#64 from hr.cqPhaseEq,
        show readU16 m (witnessWorldAddr + 8192#64 + 1088#64 + 16#64 * (15#64 &&& 15#64) + 14#64) = BitVec.extractLsb' 0 16 3#64 from hr.cqeStatusEq]; decide
  have hsfB : nvmeV2SfZeroB m (witnessWorldAddr + 8192#64) = false := by
    unfold nvmeV2SfZeroB; dsimp only
    rw [show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq,
        show readU16 m (witnessWorldAddr + 8192#64 + 1088#64 + 16#64 * (15#64 &&& 15#64) + 14#64) = BitVec.extractLsb' 0 16 3#64 from hr.cqeStatusEq]; decide
  have hqEq : readU64 m (witnessWorldAddr + 8192#64) = 16#64 := hr.qsizeEq
  have hraxErr : post.regs .rax = 0xffffffffffffffa0#64 := by
    rw [hraxFroz, hr.subOpEq]; unfold nvmeV2FrozenSpecRet
    rw [hqEq, hpmB, hsfB]; decide
  have hspecMem : nvmeV2FrozenSpecMem m (witnessWorldAddr + 8192#64) witnessIoAddr 2#64 =
      nvmeV2ExpectedPollConsumeMem m (witnessWorldAddr + 8192#64) witnessIoAddr := by
    unfold nvmeV2FrozenSpecMem
    rw [hqEq, hpmB]; rfl
  have hf := nvmeV2ExpectedPollConsumeMem_fields m witness_world_io_disjoint.toNvmeV2IoLayout (by decide) (by decide)
  dsimp only at hf
  have hio96 : readU64 post.mem (witnessIoAddr + 96#64) = 42#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 0)
      (by decide) (by omega) hmemIo
    rw [BitVec.add_zero] at h
    rw [h, hr.subOpEq, hspecMem, hf.2.2.1,
        show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq,
        show readU16 m (witnessWorldAddr + 8192#64 + 1088#64 + 16#64 * (15#64 &&& 15#64) + 12#64) = BitVec.extractLsb' 0 16 42#64 from hr.cqeCidEq]; decide
  have hio104 : readU64 post.mem (witnessIoAddr + 104#64) = 0#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 8)
      (by decide) (by omega) hmemIo
    rw [show (witnessIoAddr + 96#64) + 8#64 = witnessIoAddr + 104#64 by decide] at h
    rw [h, hr.subOpEq, hspecMem, hf.2.1, show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq]; decide
  have hio112 : readU64 post.mem (witnessIoAddr + 112#64) = 0#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessIoAddr + 96#64) (len := 24) (off := 16)
      (by decide) (by omega) hmemIo
    rw [show (witnessIoAddr + 96#64) + 16#64 = witnessIoAddr + 112#64 by decide] at h
    rw [h, hr.subOpEq, hspecMem, hf.1,
        show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 24#64) = 1#64 from hr.cqPhaseEq]; decide
  have hn16 : readU64 post.mem (witnessNvmeAddr + 16#64) = 0#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessWorldAddr + 8192#64) (len := 4096) (off := 16)
      (by decide) (by omega) hmemN
    change readU64 post.mem (witnessWorldAddr + 8192#64 + 16#64) = 0#64
    rw [h, hr.subOpEq, hspecMem, hf.2.2.2.2.2, show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq]; decide
  have hn24 : readU64 post.mem (witnessNvmeAddr + 24#64) = 0#64 := by
    have h := witness_readU64_eq_of_inRange (base := witnessWorldAddr + 8192#64) (len := 4096) (off := 24)
      (by decide) (by omega) hmemN
    change readU64 post.mem (witnessWorldAddr + 8192#64 + 24#64) = 0#64
    rw [h, hr.subOpEq, hspecMem, hf.2.2.2.2.1,
        show readU64 m (witnessWorldAddr + 8192#64 + 16#64) = 15#64 from hr.cqHeadEq,
        show readU64 m (witnessWorldAddr + 8192#64 + 24#64) = 1#64 from hr.cqPhaseEq]; decide
  have hevEq :
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64))))),
       ProtectedEvent.commitProtectedSink nvmeSinkId (witnessWorldAddr + 8192#64)
        (some (mkNvmeAuthPermit witnessWorldAddr (readU64 m (witnessIoAddr + 0#64))
          (readU64 m (witnessIoAddr + 8#64))
          (requiredNvmeRight (readU64 m (witnessIoAddr + 24#64)) (readU64 m (witnessIoAddr + 32#64)))))] =
      [ProtectedEvent.invokeAuthority capAuthId
        (mkNvmeAuthRequest witnessWorldAddr 0#64 1#64 blkRightRead)
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightRead)),
       ProtectedEvent.commitProtectedSink nvmeSinkId witnessNvmeAddr
        (some (mkNvmeAuthPermit witnessWorldAddr 0#64 1#64 blkRightRead))] := by
    rw [hr.capSlotEq, hr.capGenEq, hr.subOpEq, hr.opcodeEq, show requiredNvmeRight 2#64 0#64 = blkRightRead by decide]
    rfl
  exact ⟨steps, post, hevEq ▸ hex, execRALinkedWithEvents_erase hex, hh, hcc, hraxErr,
    hio96, hio104, hio112, hn16, hn24⟩

/-! ### Fail-Closed Negative Controls -/

theorem neg_forged_nvme_sink_without_check_rejected (world capSlot capGen : BitVec 64) :
    let forged := mkNvmeAuthPermit world capSlot capGen blkRightWrite
    checkEventTraceAuthorized (nvmeAuthPolicy world capGen blkRightWrite true)
      [.commitProtectedSink nvmeSinkId (world + 8192#64) (some forged)] = false := by
  simp [checkEventTraceAuthorized, checkEventTraceAuthFrom, stepEventTraceAuth,
    nvmeAuthPolicy, consumeOnePermit, mkNvmeAuthPermit]

theorem neg_readonly_permit_on_write_flush_sink_rejected (world capSlot capGen : BitVec 64) :
    let reqR := mkNvmeAuthRequest world capSlot capGen blkRightRead
    let permR := mkNvmeAuthPermit world capSlot capGen blkRightRead
    checkEventTraceAuthorized (nvmeAuthPolicy world capGen blkRightWrite true)
      [.invokeAuthority capAuthId reqR (some permR),
       .commitProtectedSink nvmeSinkId (world + 8192#64) (some permR)] = false := by
  simp [checkEventTraceAuthorized, checkEventTraceAuthFrom, stepEventTraceAuth,
    nvmeAuthPolicy, mkNvmeAuthRequest, mkNvmeAuthPermit,
    blkRightRead, blkRightWrite]

theorem neg_denied_check_cannot_mint_permit_rejected (world capSlot capGen : BitVec 64) :
    let req := mkNvmeAuthRequest world capSlot capGen blkRightWrite
    let perm := mkNvmeAuthPermit world capSlot capGen blkRightWrite
    checkEventTraceAuthorized (nvmeAuthPolicy world capGen blkRightWrite false)
      [.invokeAuthority capAuthId req (some perm)] = false := by
  simp [checkEventTraceAuthorized, checkEventTraceAuthFrom, stepEventTraceAuth,
    nvmeAuthPolicy, mkNvmeAuthRequest, mkNvmeAuthPermit]

end RealMachineNonVacuityWitnesses

end NobleComposedNvmeAuthE2E

/-! ============================================================================
    SECTION 8: Axiom Footprint Audit (Must be ⊆ [propext, Classical.choice, Quot.sound])
    ============================================================================ -/
#print axioms NobleComposedNvmeAuthE2E.child0_validated
#print axioms NobleComposedNvmeAuthE2E.child1_validated
#print axioms NobleComposedNvmeAuthE2E.child2_validated
#print axioms NobleComposedNvmeAuthE2E.child3_validated
#print axioms NobleComposedNvmeAuthE2E.child0_stack_eq
#print axioms NobleComposedNvmeAuthE2E.child1_stack_eq
#print axioms NobleComposedNvmeAuthE2E.child2_stack_eq
#print axioms NobleComposedNvmeAuthE2E.child3_stack_eq
#print axioms NobleComposedNvmeAuthE2E.realBootInit_iface
#print axioms NobleComposedNvmeAuthE2E.realCapArena_iface
#print axioms NobleComposedNvmeAuthE2E.realGpuAuth_iface
#print axioms NobleComposedNvmeAuthE2E.realNvmeQueue_iface
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuthV2_image_layout
#print axioms NobleComposedNvmeAuthE2E.child1_check_eval_eq
#print axioms NobleComposedNvmeAuthE2E.child1_check_mem_eq
#print axioms NobleComposedNvmeAuthE2E.child1_check_preserves_nvme_and_io_upper
#print axioms NobleComposedNvmeAuthE2E.child1_check_event3_zero_iff
#print axioms NobleComposedNvmeAuthE2E.child1_check_revoked_denied
#print axioms NobleComposedNvmeAuthE2E.child1_check_stale_epoch_denied
#print axioms NobleComposedNvmeAuthE2E.child1_check_wrong_scheme_denied
#print axioms NobleComposedNvmeAuthE2E.child1_check_oob_slot_denied
#print axioms NobleComposedNvmeAuthE2E.child1_check_flush_readonly_denied
#print axioms NobleComposedNvmeAuthE2E.child3_matches_frozen_spec
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_validated
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_safe
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_static_stack
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_event3_all_execs_authorized
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_event3_unbooted_e2e
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_event3_denied_e2e
#print axioms NobleComposedNvmeAuthE2E.osStepRootNvmeAuth_event3_authorized_e2e
#print axioms NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified
#print axioms NobleComposedNvmeAuthE2E.witness_unbooted
#print axioms NobleComposedNvmeAuthE2E.witness_denied_revoked
#print axioms NobleComposedNvmeAuthE2E.witness_authorized_flush_denied_readonly
#print axioms NobleComposedNvmeAuthE2E.witness_authorized_write
#print axioms NobleComposedNvmeAuthE2E.witness_authorized_poll_ok
#print axioms NobleComposedNvmeAuthE2E.witness_authorized_submit_full_wrap
#print axioms NobleComposedNvmeAuthE2E.witness_authorized_poll_error_cqe_wrap
#print axioms NobleComposedNvmeAuthE2E.neg_forged_nvme_sink_without_check_rejected
#print axioms NobleComposedNvmeAuthE2E.neg_readonly_permit_on_write_flush_sink_rejected
#print axioms NobleComposedNvmeAuthE2E.neg_denied_check_cannot_mint_permit_rejected
