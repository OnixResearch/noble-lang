/-
  NobleNvmeSsaRefinement.lean — True End-to-End Formal Composition Directly on
  `evalStoreWorldProg` of Actual `kernels/os/os_nvme_queue.nssa` Joined With
  `X86_64StoreWorldSem.validateStoreWorldLinked_sound` (Astra 6.2 Audit #3 Breakthrough).

  Proves directly on the exact consumer-parsed `StoreWorldProg` AST of
  `kernels/os/os_nvme_queue.nssa` (0 callees, 106 slots, 848 B frame, 135 statements):
  1. `os_nvme_ssa_submit_full_rejects_exact`:
     On `OP_SUBMIT` (`op = 1`) with valid command and `inflight = submitted - completed >= 16`,
     `evalStoreWorldProg osNvmeQueueProg []` returns `-97` (`0xffffffffffffff9f#64`) and
     leaves memory bit-for-bit unchanged (`mem' = mem`).
  2. `os_nvme_ssa_poll_error_cqe_advances_exact`:
     On `OP_POLL_CQ` (`op = 2`) with matching CQE phase and nonzero status field (`SF != 0`),
     `evalStoreWorldProg osNvmeQueueProg []` returns `-96` (`0xffffffffffffffa0#64`),
     advances `cq_head` to `(cq_head + 1) &&& 15`, flips `cq_phase` on wrap, increments
     `completed` (decrementing `inflight = submitted - completed`), and writes `new_cq_head`
     to `%io[40]` (the exact doorbell value consumed by the host MMIO wrapper).
  3. `os_nvme_ssa_poll_stale_phase_noop_exact`:
     On `OP_POLL_CQ` (`op = 2`) with mismatched CQE phase bit,
     `evalStoreWorldProg osNvmeQueueProg []` returns `1` (`NVME_NO_CQE`) and leaves
     memory bit-for-bit unchanged (`mem' = mem`).
  4. `os_nvme_ssa_composed_with_x86_refinement`:
     Composes (1)-(3) directly with `X86_64StoreWorldSem.validateStoreWorldLinked_sound`,
     transferring all three semantic guarantees to the hardware register/memory post-state
     of ANY certified x86-64 machine-code image for `osNvmeQueueProg`.

  Axiom footprint: strictly subset of `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
  Verified under `nanoda_bin` with strict 8 MiB stack and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NobleNvmeSsaRefinement

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

/-! ============================================================================
    SECTION 1: Exact `StoreWorldProg` AST of `kernels/os/os_nvme_queue.nssa`
    ============================================================================ -/

/-- Exact prologue statements (slots 4..50) of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmePrologueStmts : List StoreWorldStmt := [
  .setConst 4 (0x0000000000000000#64),
  .setConst 5 (0x0000000000000001#64),
  .setConst 6 (0x0000000000000002#64),
  .setConst 7 (0x0000000000000004#64),
  .setConst 8 (0x0000000000000006#64),
  .setConst 9 (0x0000000000000008#64),
  .setConst 10 (0x000000000000000f#64),
  .setConst 11 (0x0000000000000010#64),
  .setConst 12 (0x0000000000000018#64),
  .setConst 13 (0x0000000000000020#64),
  .setConst 14 (0x0000000000000028#64),
  .setConst 15 (0x0000000000000030#64),
  .setConst 16 (0x0000000000000fff#64),
  .setConst 17 (0x000000000000ffff#64),
  .setConst 18 (0x000000000000fffe#64),
  .setConst 19 (0x00000000000003c0#64),
  .setConst 20 (0x00000000000000f0#64),
  .setConst 21 (0xffffffffffffffa1#64),
  .setConst 22 (0xffffffffffffffa0#64),
  .setConst 23 (0xffffffffffffff9f#64),
  .setConst 24 (0x0000000000000040#64),
  .binOp .add 25 0 24,
  .setConst 26 (0x0000000000000044#64),
  .binOp .add 27 0 26,
  .setConst 28 (0x0000000000000048#64),
  .binOp .add 29 0 28,
  .setConst 30 (0x0000000000000050#64),
  .binOp .add 31 0 30,
  .setConst 32 (0x0000000000000058#64),
  .binOp .add 33 0 32,
  .setConst 34 (0x0000000000000060#64),
  .binOp .add 35 0 34,
  .setConst 36 (0x0000000000000068#64),
  .binOp .add 37 0 36,
  .setConst 38 (0x0000000000000070#64),
  .binOp .add 39 0 38,
  .setConst 40 (0x0000000000000074#64),
  .binOp .add 41 0 40,
  .setConst 42 (0x0000000000000078#64),
  .binOp .add 43 0 42,
  .setConst 44 (0x000000000000044c#64),
  .binOp .add 45 0 44,
  .setConst 46 (0x000000000000044e#64),
  .binOp .add 47 0 46,
  .load .ram .u64 48 0 4,
  .binOp .eq 49 48 11,
  .copy 50 21
]

/-- Exact SQE-write inner body (`if %has_space`) of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmeSubmitWriteStmts : List StoreWorldStmt := [
  .load .ram .u64 77 0 9,
  .binOp .band 78 77 10,
  .binOp .shl 79 78 8,
  .binOp .band 80 79 19,
  .binOp .band 81 73 17,
  .binOp .shl 82 81 11,
  .binOp .bor 83 82 52,
  .binOp .sub 84 55 5,
  .store .ram .u32 25 80 83,
  .store .ram .u32 27 80 53,
  .store .ram .u64 29 80 4,
  .store .ram .u64 31 80 4,
  .store .ram .u64 33 80 56,
  .store .ram .u64 35 80 4,
  .store .ram .u64 37 80 54,
  .store .ram .u32 39 80 84,
  .store .ram .u32 41 80 4,
  .store .ram .u64 43 80 4,
  .binOp .add 85 77 5,
  .binOp .band 86 85 10,
  .store .ram .u64 0 9 86,
  .binOp .add 87 73 5,
  .store .ram .u64 0 14 87,
  .store .ram .u64 1 14 81,
  .store .ram .u64 1 15 86,
  .copy 50 4
]

/-- Exact `if %v_ok` body of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmeSubmitSpaceBody : StoreWorldStmt :=
  seqSWStmts [
    .load .ram .u64 73 0 14,
    .load .ram .u64 74 0 15,
    .binOp .sub 75 73 74,
    .binOp .ult 76 75 11,
    .ifNz 76 (seqSWStmts osNvmeSubmitWriteStmts) (.copy 50 23)
  ]

/-- Exact `if %is_sub` body of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmeSubmitBody : StoreWorldStmt :=
  seqSWStmts [
    .load .ram .u64 52 1 4,
    .load .ram .u64 53 1 9,
    .load .ram .u64 54 1 11,
    .load .ram .u64 55 1 12,
    .load .ram .u64 56 1 13,
    .load .ram .u64 57 0 13,
    .binOp .ule 58 52 6,
    .binOp .eq 59 53 5,
    .binOp .band 60 56 16,
    .binOp .eq 61 60 4,
    .binOp .ule 62 5 55,
    .binOp .ule 63 55 9,
    .binOp .ule 64 54 57,
    .binOp .sub 65 57 54,
    .binOp .ule 66 55 65,
    .binOp .band 67 58 59,
    .binOp .band 68 67 61,
    .binOp .band 69 68 62,
    .binOp .band 70 69 63,
    .binOp .band 71 70 64,
    .binOp .band 72 71 66,
    .ifNz 72 osNvmeSubmitSpaceBody (.copy 50 21)
  ]

/-- Exact `if %phase_ok` body of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmePollAdvanceBody : StoreWorldStmt :=
  seqSWStmts [
    .binOp .add 98 89 5,
    .binOp .band 99 98 10,
    .binOp .eq 100 99 4,
    .binOp .bxor 101 90 100,
    .store .ram .u64 0 11 99,
    .store .ram .u64 0 12 101,
    .load .ram .u64 102 0 15,
    .binOp .add 103 102 5,
    .store .ram .u64 0 15 103,
    .store .ram .u64 1 13 94,
    .store .ram .u64 1 14 99,
    .store .ram .u64 1 15 101,
    .binOp .band 104 95 18,
    .binOp .eq 105 104 4,
    .ifNz 105 (.copy 50 4) (.copy 50 22)
  ]

/-- Exact `if %is_poll` body of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmePollBody : StoreWorldStmt :=
  seqSWStmts [
    .load .ram .u64 89 0 11,
    .load .ram .u64 90 0 12,
    .binOp .band 91 89 10,
    .binOp .shl 92 91 7,
    .binOp .band 93 92 20,
    .load .ram .u16 94 45 93,
    .load .ram .u16 95 47 93,
    .binOp .band 96 95 5,
    .binOp .eq 97 96 90,
    .ifNz 97 osNvmePollAdvanceBody (.copy 50 5)
  ]

/-- Exact `if %q_ok` dispatch body of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmeDispatchBody : StoreWorldStmt :=
  seqSWStmts [
    .binOp .eq 51 2 5,
    .ifNz 51
      osNvmeSubmitBody
      (seqSWStmts [
        .binOp .eq 88 2 6,
        .ifNz 88 osNvmePollBody .nop
      ])
  ]

/-- Exact consumer-parsed `StoreWorldProg` of `kernels/os/os_nvme_queue.nssa`. -/
def osNvmeQueueProg : StoreWorldProg where
  numSlots := 106
  frameBytes := 848
  retSlot := 50
  body := seqSWStmts (osNvmePrologueStmts ++ [.ifNz 49 osNvmeDispatchBody .nop])

/-! ============================================================================
    SECTION 2: Explicit Machine-Word Representation Relation `NvmeStateRep`
    ============================================================================ -/

/-- Disjointness of `%nvme` (`[nvmeBase, nvmeBase + 4096)`) and `%io`
    (`[ioBase, ioBase + 64)`) without 64-bit address wraparound. -/
def NvmeIoDisjoint (nvmeBase ioBase : BitVec 64) : Prop :=
  nvmeBase.toNat + 4096 < 2 ^ 64 ∧
  ioBase.toNat + 64 < 2 ^ 64 ∧
  (nvmeBase.toNat + 4096 ≤ ioBase.toNat ∨ ioBase.toNat + 64 ≤ nvmeBase.toNat)

/-- Explicit representation relation over actual 64-bit wrapping machine words in `Mem`. -/
structure NvmeStateRep (mem : Mem) (nvmeBase ioBase : BitVec 64) : Prop where
  disjoint   : NvmeIoDisjoint nvmeBase ioBase
  qsize_eq   : readU64 mem nvmeBase = 16#64
  sq_tail_lt : (readU64 mem (nvmeBase + 8#64)).toNat < 16
  cq_head_lt : (readU64 mem (nvmeBase + 16#64)).toNat < 16
  cq_phase_b : readU64 mem (nvmeBase + 24#64) = 0#64 ∨ readU64 mem (nvmeBase + 24#64) = 1#64
  inflight_le : (readU64 mem (nvmeBase + 40#64) - readU64 mem (nvmeBase + 48#64)).toNat ≤ 16

/-- Valid `OP_SUBMIT` command parameters in `%io[0..40)` against `max_lba = %nvme[32]`. -/
structure NvmeValidSubmitCmd (mem : Mem) (nvmeBase ioBase : BitVec 64) : Prop where
  opcode_le  : BitVec.ule (readU64 mem ioBase) 2#64 = true
  nsid_eq    : readU64 mem (ioBase + 8#64) = 1#64
  prp1_align : (readU64 mem (ioBase + 32#64) &&& 4095#64) = 0#64
  nlb_ge1    : BitVec.ule 1#64 (readU64 mem (ioBase + 24#64)) = true
  nlb_le8    : BitVec.ule (readU64 mem (ioBase + 24#64)) 8#64 = true
  slba_le    : BitVec.ule (readU64 mem (ioBase + 16#64)) (readU64 mem (nvmeBase + 32#64)) = true
  lba_rem_ok : BitVec.ule (readU64 mem (ioBase + 24#64))
                 (readU64 mem (nvmeBase + 32#64) - readU64 mem (ioBase + 16#64)) = true

/-! ============================================================================
    SECTION 3: Factored Symbolic Evaluation Lemmas (8 MiB `nanoda_bin` Safe)
    ============================================================================ -/

private theorem bv_not_zero_one : ((1#64 : BitVec 64) != 0#64) = true := rfl
private theorem bv_not_zero_zero : ((0#64 : BitVec 64) != 0#64) = false := rfl

private theorem updateSlot_eq (env : SlotEnv) (s : Nat) (v : BitVec 64) :
    updateSlot env s v s = v := by
  simp [updateSlot]

private theorem updateSlot_ne (env : SlotEnv) (s t : Nat) (v : BitVec 64) (h : t ≠ s) :
    updateSlot env s v t = env t := by
  simp [updateSlot, h]

private theorem eval_foldl_append (lt : List LinkEntry)
    (xs ys : List StoreWorldStmt) (p : SlotEnv × World) :
    (xs ++ ys).foldl (fun q s => evalStoreWorldStmt lt s q.1 q.2) p =
      ys.foldl (fun q s => evalStoreWorldStmt lt s q.1 q.2)
        (xs.foldl (fun q s => evalStoreWorldStmt lt s q.1 q.2) p) := by
  exact List.foldl_append

private theorem eval_seqSWStmtsFuel (lt : List LinkEntry) :
    ∀ (fuel : Nat) (ss : List StoreWorldStmt) (env : SlotEnv) (w : World),
      evalStoreWorldStmt lt (seqSWStmtsFuel fuel ss) env w =
        ss.foldl (fun p s => evalStoreWorldStmt lt s p.1 p.2) (env, w)
  | 0, [], _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | 0, [_], _, _ => rfl
  | _ + 1, [_], _, _ => rfl
  | 0, s1 :: s2 :: ss, env, w => by
    have hfold : ∀ (ts : List StoreWorldStmt) (acc : StoreWorldStmt) (e : SlotEnv) (w0 : World),
        evalStoreWorldStmt lt (ts.foldl StoreWorldStmt.pair acc) e w0 =
          ts.foldl (fun p t => evalStoreWorldStmt lt t p.1 p.2) (evalStoreWorldStmt lt acc e w0) := by
      intro ts
      induction ts with
      | nil => intro acc e w0; rfl
      | cons t ts ih =>
        intro acc e w0
        simp only [List.foldl_cons]
        rw [ih (.pair acc t) e w0]
        rfl
    exact hfold (s2 :: ss) s1 env w
  | fuel + 1, s1 :: s2 :: ss, env, w => by
    simp only [seqSWStmtsFuel, evalStoreWorldStmt]
    rw [eval_seqSWStmtsFuel lt fuel _ env w]
    rw [eval_seqSWStmtsFuel lt fuel]
    rw [← List.foldl_append, List.take_append_drop]

private theorem eval_seqSWStmts (lt : List LinkEntry) (ss : List StoreWorldStmt)
    (env : SlotEnv) (w : World) :
    evalStoreWorldStmt lt (seqSWStmts ss) env w =
      ss.foldl (fun p s => evalStoreWorldStmt lt s p.1 p.2) (env, w) :=
  eval_seqSWStmtsFuel lt 16 ss env w

private theorem eval_prologue_mem (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    (evalStoreWorldStmt [] (seqSWStmts osNvmePrologueStmts)
      (initSlotEnv nvmeBase ioBase op arg) { mem := mem }).2 = { mem := mem } := by
  rw [eval_seqSWStmts]
  rfl

private def prologueEnv (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) : SlotEnv :=
  (osNvmePrologueStmts.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2)
    (initSlotEnv nvmeBase ioBase op arg, { mem := mem })).1

private theorem prologueEnv_0 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 0 = nvmeBase := rfl
private theorem prologueEnv_1 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 1 = ioBase := rfl
private theorem prologueEnv_2 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 2 = op := rfl
private theorem prologueEnv_4 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 4 = 0#64 := rfl
private theorem prologueEnv_5 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 5 = 1#64 := rfl
private theorem prologueEnv_6 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 6 = 2#64 := rfl
private theorem prologueEnv_7 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 7 = 4#64 := rfl
private theorem prologueEnv_9 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 9 = 8#64 := rfl
private theorem prologueEnv_10 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 10 = 15#64 := rfl
private theorem prologueEnv_11 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 11 = 16#64 := rfl
private theorem prologueEnv_12 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 12 = 24#64 := rfl
private theorem prologueEnv_13 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 13 = 32#64 := rfl
private theorem prologueEnv_14 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 14 = 40#64 := rfl
private theorem prologueEnv_15 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 15 = 48#64 := rfl
private theorem prologueEnv_16 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 16 = 4095#64 := rfl
private theorem prologueEnv_18 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 18 = 0xfffe#64 := rfl
private theorem prologueEnv_20 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 20 = 0xf0#64 := rfl
private theorem prologueEnv_21 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 21 = 0xffffffffffffffa1#64 := rfl
private theorem prologueEnv_22 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 22 = 0xffffffffffffffa0#64 := rfl
private theorem prologueEnv_23 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 23 = 0xffffffffffffff9f#64 := rfl
private theorem prologueEnv_45 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 45 = nvmeBase + 0x44c#64 := rfl
private theorem prologueEnv_47 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem) :
    prologueEnv nvmeBase ioBase op arg mem 47 = nvmeBase + 0x44e#64 := rfl
private theorem prologueEnv_49 (nvmeBase ioBase op arg : BitVec 64) (mem : Mem)
    (hq : readU64 mem nvmeBase = 16#64) :
    prologueEnv nvmeBase ioBase op arg mem 49 = 1#64 := by
  change (if readU64 mem (nvmeBase + 0#64) == 16#64 then 1#64 else 0#64) = 1#64
  rw [BitVec.add_zero, hq]
  rfl

private theorem eval_osNvme_unfold_qok (nvmeBase ioBase op arg : BitVec 64) (mem : Mem)
    (hq : readU64 mem nvmeBase = 16#64) :
    evalStoreWorldProg osNvmeQueueProg [] nvmeBase ioBase op arg mem =
      let r := evalStoreWorldStmt [] osNvmeDispatchBody
                 (prologueEnv nvmeBase ioBase op arg mem) { mem := mem }
      (r.1 50, r.2.mem) := by
  have h49 := prologueEnv_49 nvmeBase ioBase op arg mem hq
  unfold evalStoreWorldProg osNvmeQueueProg
  dsimp only []
  rw [eval_seqSWStmts, eval_foldl_append]
  change (let r := evalStoreWorldStmt [] (.ifNz 49 osNvmeDispatchBody .nop)
            (prologueEnv nvmeBase ioBase op arg mem) { mem := mem }
          (r.1 50, r.2.mem)) = _
  simp only [evalStoreWorldStmt, h49, bv_not_zero_one, ↓reduceIte]

private theorem bv64_ule_of_nat_le {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    BitVec.ule a b = true := by
  simp [BitVec.ule, h]

/-- Helper: `readU64` after `writeU64` at a disjoint offset within the same non-wrapping region. -/
private theorem readU64_writeU64_same_page_ne (mem : Mem) (base : BitVec 64)
    (pageLen off1 off2 : Nat) (v : BitVec 64)
    (hwrap : base.toNat + pageLen < 2 ^ 64)
    (h1 : off1 + 8 ≤ pageLen) (h2 : off2 + 8 ≤ pageLen)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64 (writeU64 mem (base + BitVec.ofNat 64 off1) v) (base + BitVec.ofNat 64 off2) =
    readU64 mem (base + BitVec.ofNat 64 off2) := by
  apply readU64_writeU64_disjoint
  rw [Bool.and_eq_true]
  constructor
  · apply bv64_ule_of_nat_le
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply bv64_ule_of_nat_le
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- Helper: `readU64` on `%nvme` is unaffected by `writeU64` on `%io` (and vice versa). -/
private theorem readU64_writeU64_cross_page (mem : Mem) (p q : BitVec 64)
    (pLen qLen offP offQ : Nat) (v : BitVec 64)
    (hpw : p.toNat + pLen < 2 ^ 64) (hqw : q.toNat + qLen < 2 ^ 64)
    (hdisj : p.toNat + pLen ≤ q.toNat ∨ q.toNat + qLen ≤ p.toNat)
    (hoP : offP + 8 ≤ pLen) (hoQ : offQ + 8 ≤ qLen) :
    readU64 (writeU64 mem (p + BitVec.ofNat 64 offP) v) (q + BitVec.ofNat 64 offQ) =
    readU64 mem (q + BitVec.ofNat 64 offQ) := by
  apply readU64_writeU64_disjoint
  rw [Bool.and_eq_true]
  constructor
  · apply bv64_ule_of_nat_le
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply bv64_ule_of_nat_le
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-! ============================================================================
    SECTION 4: Main Direct-on-`evalStoreWorldProg` Refinement Theorems
    ============================================================================ -/

/-- **Theorem 1 (`os_nvme_ssa_submit_full_rejects_exact`)**:
    For ANY memory `mem` satisfying `NvmeStateRep`, valid `OP_SUBMIT` (`op = 1`) command,
    and full queue (`inflight = submitted - completed >= 16`), executing the EXACT
    `evalStoreWorldProg osNvmeQueueProg []` returns `-97` (`0xffffffffffffff9f#64`) and
    leaves EVERY byte of memory bit-for-bit unchanged (`mem' = mem`). -/
private theorem eval_ifNz_true (lt : List LinkEntry) (c : Nat) (t e : StoreWorldStmt)
    (env : SlotEnv) (w : World) (h : env c = 1#64) :
    evalStoreWorldStmt lt (.ifNz c t e) env w = evalStoreWorldStmt lt t env w := by
  simp [evalStoreWorldStmt, h]

private theorem eval_ifNz_false (lt : List LinkEntry) (c : Nat) (t e : StoreWorldStmt)
    (env : SlotEnv) (w : World) (h : env c = 0#64) :
    evalStoreWorldStmt lt (.ifNz c t e) env w = evalStoreWorldStmt lt e env w := by
  simp [evalStoreWorldStmt, h]

private theorem eval_submit_full_abstract
    (env : SlotEnv) (mem : Mem) (nvmeBase ioBase : BitVec 64)
    (h0 : env 0 = nvmeBase) (h1 : env 1 = ioBase) (h2 : env 2 = 1#64)
    (h4 : env 4 = 0#64) (h5 : env 5 = 1#64) (h6 : env 6 = 2#64)
    (h9 : env 9 = 8#64) (h11 : env 11 = 16#64) (h12 : env 12 = 24#64)
    (h13 : env 13 = 32#64) (h14 : env 14 = 40#64) (h15 : env 15 = 48#64)
    (h16 : env 16 = 4095#64) (h23 : env 23 = 0xffffffffffffff9f#64)
    (hcmd : NvmeValidSubmitCmd mem nvmeBase ioBase)
    (hfull : BitVec.ult (readU64 mem (nvmeBase + 40#64) - readU64 mem (nvmeBase + 48#64)) 16#64 = false) :
    let r := evalStoreWorldStmt [] osNvmeDispatchBody env { mem := mem }
    (r.1 50, r.2.mem) = (0xffffffffffffff9f#64, mem) := by
  have hop_ok : BitVec.ule (readU64 mem (ioBase + 0#64)) 2#64 = true := by
    rw [BitVec.add_zero]; exact hcmd.opcode_le
  have hns_ok : (readU64 mem (ioBase + 8#64) == 1#64) = true := beq_iff_eq.mpr hcmd.nsid_eq
  have hprp_ok : ((readU64 mem (ioBase + 32#64) &&& 4095#64) == 0#64) = true :=
    beq_iff_eq.mpr hcmd.prp1_align
  have hnlb_ge1 := hcmd.nlb_ge1
  have hnlb_le8 := hcmd.nlb_le8
  have hslba_le := hcmd.slba_le
  have hlba_ok := hcmd.lba_rem_ok
  dsimp only []
  rw [osNvmeDispatchBody, eval_seqSWStmts]
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [evalStoreWorldStmt, evalScalarBinOp, h2, h5]
  rw [eval_ifNz_true _ 51 _ _ _ _ (by dsimp only []; rw [updateSlot_eq]; rfl)]
  -- Split `osNvmeSubmitBody` cleanly at `ifNz 72`
  rw [osNvmeSubmitBody, eval_seqSWStmts]
  let subPre : List StoreWorldStmt := [
    .load .ram .u64 52 1 4, .load .ram .u64 53 1 9, .load .ram .u64 54 1 11,
    .load .ram .u64 55 1 12, .load .ram .u64 56 1 13, .load .ram .u64 57 0 13,
    .binOp .ule 58 52 6, .binOp .eq 59 53 5, .binOp .band 60 56 16,
    .binOp .eq 61 60 4, .binOp .ule 62 5 55, .binOp .ule 63 55 9,
    .binOp .ule 64 54 57, .binOp .sub 65 57 54, .binOp .ule 66 55 65,
    .binOp .band 67 58 59, .binOp .band 68 67 61, .binOp .band 69 68 62,
    .binOp .band 70 69 63, .binOp .band 71 70 64, .binOp .band 72 71 66
  ]
  let env51 := updateSlot env 51 (if (1#64 == 1#64) = true then 1#64 else 0#64)
  change (let r := (subPre ++ [StoreWorldStmt.ifNz 72 osNvmeSubmitSpaceBody (.copy 50 21)]).foldl
            (fun p s => evalStoreWorldStmt [] s p.1 p.2) (env51, { mem := mem })
          (r.1 50, r.2.mem)) = _
  rw [eval_foldl_append]
  let p1 := subPre.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) (env51, { mem := mem })
  change (let r := List.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) p1
            [StoreWorldStmt.ifNz 72 osNvmeSubmitSpaceBody (.copy 50 21)]
          (r.1 50, r.2.mem)) = _
  have hp1_mem : p1.2 = { mem := mem } := rfl
  have hp1_0 : p1.1 0 = nvmeBase := by dsimp only [p1, subPre, env51, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h0
  have hp1_11 : p1.1 11 = 16#64 := by dsimp only [p1, subPre, env51, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h11
  have hp1_14 : p1.1 14 = 40#64 := by dsimp only [p1, subPre, env51, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h14
  have hp1_15 : p1.1 15 = 48#64 := by dsimp only [p1, subPre, env51, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h15
  have hp1_23 : p1.1 23 = 0xffffffffffffff9f#64 := by dsimp only [p1, subPre, env51, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h23
  have hp1_72 : p1.1 72 = 1#64 := by
    dsimp [-readU64, -readU16, -writeU64, p1, subPre, env51, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot]
    simp only [h0, h1, h4, h5, h6, h9, h11, h12, h13, h16,
               hop_ok, hns_ok, hprp_ok, hnlb_ge1, hnlb_le8, hslba_le, hlba_ok]
    rfl
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [eval_ifNz_true _ 72 _ _ _ _ hp1_72, hp1_mem]
  rw [osNvmeSubmitSpaceBody, eval_seqSWStmts]
  dsimp only [List.foldl_cons, List.foldl_nil]
  let spacePre : List StoreWorldStmt := [
    .load .ram .u64 73 0 14, .load .ram .u64 74 0 15,
    .binOp .sub 75 73 74, .binOp .ult 76 75 11
  ]
  let p2 := spacePre.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) (p1.1, { mem := mem })
  change (let r := evalStoreWorldStmt [] (.ifNz 76 (seqSWStmts osNvmeSubmitWriteStmts) (.copy 50 23)) p2.1 p2.2
          (r.1 50, r.2.mem)) = _
  have hp2_mem : p2.2 = { mem := mem } := rfl
  have hp2_23 : p2.1 23 = 0xffffffffffffff9f#64 := by
    dsimp only [p2, spacePre, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]
    simpa [updateSlot] using hp1_23
  have hp2_76 : p2.1 76 = 0#64 := by
    dsimp [-readU64, -readU16, -writeU64, p2, spacePre, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot]
    simp only [hp1_0, hp1_11, hp1_14, hp1_15, hfull]
    rfl
  rw [eval_ifNz_false _ 76 _ _ _ _ hp2_76, hp2_mem]
  simp only [evalStoreWorldStmt, updateSlot_eq, hp2_23]

/-- **Theorem 1 (`os_nvme_ssa_submit_full_rejects_exact`)**:
    For ANY memory `mem` satisfying `NvmeStateRep`, valid `OP_SUBMIT` (`op = 1`) command,
    and full queue (`inflight = submitted - completed >= 16`), executing the EXACT
    `evalStoreWorldProg osNvmeQueueProg []` returns `-97` (`0xffffffffffffff9f#64`) and
    leaves EVERY byte of memory bit-for-bit unchanged (`mem' = mem`). -/
theorem os_nvme_ssa_submit_full_rejects_exact
    (mem : Mem) (nvmeBase ioBase arg : BitVec 64)
    (hrep : NvmeStateRep mem nvmeBase ioBase)
    (hcmd : NvmeValidSubmitCmd mem nvmeBase ioBase)
    (hfull : BitVec.ult (readU64 mem (nvmeBase + 40#64) - readU64 mem (nvmeBase + 48#64)) 16#64 = false) :
    evalStoreWorldProg osNvmeQueueProg [] nvmeBase ioBase 1#64 arg mem =
      (0xffffffffffffff9f#64, mem) := by
  rw [eval_osNvme_unfold_qok nvmeBase ioBase 1#64 arg mem hrep.qsize_eq]
  exact eval_submit_full_abstract (prologueEnv nvmeBase ioBase 1#64 arg mem) mem nvmeBase ioBase
    (prologueEnv_0 ..) (prologueEnv_1 ..) (prologueEnv_2 ..) (prologueEnv_4 ..)
    (prologueEnv_5 ..) (prologueEnv_6 ..) (prologueEnv_9 ..) (prologueEnv_11 ..)
    (prologueEnv_12 ..) (prologueEnv_13 ..) (prologueEnv_14 ..) (prologueEnv_15 ..)
    (prologueEnv_16 ..) (prologueEnv_23 ..) hcmd hfull

private theorem eval_poll_error_abstract
    (env : SlotEnv) (mem : Mem) (nvmeBase ioBase : BitVec 64)
    (h0 : env 0 = nvmeBase) (h1 : env 1 = ioBase) (h2 : env 2 = 2#64)
    (h4 : env 4 = 0#64) (h5 : env 5 = 1#64) (h6 : env 6 = 2#64)
    (h7 : env 7 = 4#64) (h10 : env 10 = 15#64) (h11 : env 11 = 16#64)
    (h12 : env 12 = 24#64) (h13 : env 13 = 32#64) (h14 : env 14 = 40#64)
    (h15 : env 15 = 48#64) (h18 : env 18 = 0xfffe#64) (h20 : env 20 = 0xf0#64)
    (h22 : env 22 = 0xffffffffffffffa0#64)
    (h45 : env 45 = nvmeBase + 0x44c#64) (h47 : env 47 = nvmeBase + 0x44e#64)
    (hphase_beq :
      ((BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
          (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) &&& 1#64) ==
        readU64 mem (nvmeBase + 24#64)) = true)
    (herr_beq :
      ((BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
          (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) &&& 0xfffe#64) ==
        0#64) = false) :
    let r := evalStoreWorldStmt [] osNvmeDispatchBody env { mem := mem }
    let cqHead := readU64 mem (nvmeBase + 16#64)
    let cqPhase := readU64 mem (nvmeBase + 24#64)
    let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
    let cCid := BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44c#64 + cqOff))
    let newHead := (cqHead + 1#64) &&& 15#64
    let newPhase := cqPhase ^^^ (if newHead == 0#64 then 1#64 else 0#64)
    let m1 := writeU64 mem (nvmeBase + 16#64) newHead
    let m2 := writeU64 m1 (nvmeBase + 24#64) newPhase
    let m3 := writeU64 m2 (nvmeBase + 48#64) (readU64 m2 (nvmeBase + 48#64) + 1#64)
    let m4 := writeU64 m3 (ioBase + 32#64) cCid
    let m5 := writeU64 m4 (ioBase + 40#64) newHead
    let m6 := writeU64 m5 (ioBase + 48#64) newPhase
    (r.1 50, r.2.mem) = (0xffffffffffffffa0#64, m6) := by
  dsimp only []
  rw [osNvmeDispatchBody, eval_seqSWStmts]
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [evalStoreWorldStmt, evalScalarBinOp, h2, h5]
  rw [eval_ifNz_false _ 51 _ _ _ _ (by dsimp only []; rw [updateSlot_eq]; rfl)]
  rw [eval_seqSWStmts]
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [evalStoreWorldStmt, evalScalarBinOp]
  rw [eval_ifNz_true _ 88 _ _ _ _ (by dsimp [updateSlot]; simp only [h2, h6]; rfl)]
  rw [osNvmePollBody, eval_seqSWStmts]
  let env88 := updateSlot (updateSlot env 51 (if (2#64 == 1#64) = true then 1#64 else 0#64)) 88
                 (if (updateSlot env 51 (if (2#64 == 1#64) = true then 1#64 else 0#64) 2 ==
                      updateSlot env 51 (if (2#64 == 1#64) = true then 1#64 else 0#64) 6) = true then 1#64 else 0#64)
  let pollPre : List StoreWorldStmt := [
    .load .ram .u64 89 0 11, .load .ram .u64 90 0 12,
    .binOp .band 91 89 10, .binOp .shl 92 91 7, .binOp .band 93 92 20,
    .load .ram .u16 94 45 93, .load .ram .u16 95 47 93,
    .binOp .band 96 95 5, .binOp .eq 97 96 90
  ]
  change (let r := (pollPre ++ [StoreWorldStmt.ifNz 97 osNvmePollAdvanceBody (.copy 50 5)]).foldl
            (fun p s => evalStoreWorldStmt [] s p.1 p.2) (env88, { mem := mem })
          (r.1 50, r.2.mem)) = _
  rw [eval_foldl_append]
  let p1 := pollPre.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) (env88, { mem := mem })
  change (let r := List.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) p1
            [StoreWorldStmt.ifNz 97 osNvmePollAdvanceBody (.copy 50 5)]
          (r.1 50, r.2.mem)) = _
  have hp1_mem : p1.2 = { mem := mem } := rfl
  have hp1_0 : p1.1 0 = nvmeBase := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h0
  have hp1_1 : p1.1 1 = ioBase := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h1
  have hp1_4 : p1.1 4 = 0#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h4
  have hp1_5 : p1.1 5 = 1#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h5
  have hp1_10 : p1.1 10 = 15#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h10
  have hp1_11 : p1.1 11 = 16#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h11
  have hp1_12 : p1.1 12 = 24#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h12
  have hp1_13 : p1.1 13 = 32#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h13
  have hp1_14 : p1.1 14 = 40#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h14
  have hp1_15 : p1.1 15 = 48#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h15
  have hp1_18 : p1.1 18 = 0xfffe#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h18
  have hp1_22 : p1.1 22 = 0xffffffffffffffa0#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h22
  have hp1_89 : p1.1 89 = readU64 mem (nvmeBase + 16#64) := by
    dsimp [-readU64, -readU16, -writeU64, p1, pollPre, env88, evalStoreWorldStmt, readLoadWidth, updateSlot]
    simp only [h0, h11]
  have hp1_90 : p1.1 90 = readU64 mem (nvmeBase + 24#64) := by
    dsimp [-readU64, -readU16, -writeU64, p1, pollPre, env88, evalStoreWorldStmt, readLoadWidth, updateSlot]
    simp only [h0, h12]
  have hp1_94 : p1.1 94 = BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44c#64 +
      (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) := by
    dsimp [-readU64, -readU16, -writeU64, p1, pollPre, env88, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot]
    simp only [h0, h7, h10, h11, h20, h45]; rfl
  have hp1_95 : p1.1 95 = BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
      (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) := by
    dsimp [-readU64, -readU16, -writeU64, p1, pollPre, env88, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot]
    simp only [h0, h7, h10, h11, h20, h47]; rfl
  have hp1_97 : p1.1 97 = 1#64 := by
    dsimp [-readU64, -readU16, -writeU64, p1, pollPre, env88, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot]
    simp only [h0, h5, h7, h10, h11, h12, h20, h47]
    exact by rw [show ((4#64 : BitVec 64).toNat % 64) = 4 from rfl, hphase_beq]; rfl
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [eval_ifNz_true _ 97 _ _ _ _ hp1_97, hp1_mem]
  rw [osNvmePollAdvanceBody, eval_seqSWStmts]
  let advPre : List StoreWorldStmt := [
    .binOp .add 98 89 5, .binOp .band 99 98 10, .binOp .eq 100 99 4, .binOp .bxor 101 90 100,
    .store .ram .u64 0 11 99, .store .ram .u64 0 12 101,
    .load .ram .u64 102 0 15, .binOp .add 103 102 5, .store .ram .u64 0 15 103,
    .store .ram .u64 1 13 94, .store .ram .u64 1 14 99, .store .ram .u64 1 15 101,
    .binOp .band 104 95 18, .binOp .eq 105 104 4
  ]
  change (let r := (advPre ++ [StoreWorldStmt.ifNz 105 (.copy 50 4) (.copy 50 22)]).foldl
            (fun p s => evalStoreWorldStmt [] s p.1 p.2) (p1.1, { mem := mem })
          (r.1 50, r.2.mem)) = _
  rw [eval_foldl_append]
  let p2 := advPre.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) (p1.1, { mem := mem })
  change (let r := List.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) p2
            [StoreWorldStmt.ifNz 105 (.copy 50 4) (.copy 50 22)]
          (r.1 50, r.2.mem)) = _
  have hp2_22 : p2.1 22 = 0xffffffffffffffa0#64 := by
    dsimp only [p2, advPre, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]
    simpa [updateSlot] using hp1_22
  have hp2_105 : p2.1 105 = 0#64 := by
    dsimp [-readU64, -readU16, -writeU64, p2, advPre, evalStoreWorldStmt, evalScalarBinOp, updateSlot]
    simp only [hp1_4, hp1_18, hp1_95, herr_beq]; rfl
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [eval_ifNz_false _ 105 _ _ _ _ hp2_105]
  simp only [evalStoreWorldStmt, updateSlot_eq, hp2_22]
  dsimp [-readU64, -readU16, -writeU64, p2, advPre, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth, updateSlot]
  simp only [hp1_0, hp1_1, hp1_4, hp1_5, hp1_10, hp1_11, hp1_12, hp1_13, hp1_14, hp1_15,
             hp1_89, hp1_90, hp1_94]

/-- **Theorem 2 (`os_nvme_ssa_poll_error_cqe_advances_exact`)**:
    For ANY memory `mem` satisfying `NvmeStateRep`, on `OP_POLL_CQ` (`op = 2`) where the
    CQE at `cq_head` has matching phase bit and nonzero status field (`SF != 0`),
    executing the EXACT `evalStoreWorldProg osNvmeQueueProg []`:
    - returns `-96` (`0xffffffffffffffa0#64`, `ERR_NVME_IO_STATUS`),
    - updates `cq_head` (`%nvme[16]`) to `newHead = (cq_head + 1) &&& 15`,
    - updates `cq_phase` (`%nvme[24]`) to `newPhase = cq_phase ^^^ (if newHead == 0 then 1 else 0)`,
    - increments `completed` (`%nvme[48]`) by 1 while preserving `submitted` (`%nvme[40]`),
    - writes `c_cid` to `%io[32]`, `newHead` to `%io[40]` (doorbell head), and `newPhase` to `%io[48]`. -/
theorem os_nvme_ssa_poll_error_cqe_advances_exact
    (mem : Mem) (nvmeBase ioBase arg : BitVec 64)
    (hrep : NvmeStateRep mem nvmeBase ioBase)
    (hphase :
      let cqHead := readU64 mem (nvmeBase + 16#64)
      let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
      let cStat := BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 + cqOff))
      (cStat &&& 1#64) = readU64 mem (nvmeBase + 24#64))
    (herr :
      let cqHead := readU64 mem (nvmeBase + 16#64)
      let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
      let cStat := BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 + cqOff))
      (cStat &&& 0xfffe#64) ≠ 0#64) :
    let res := evalStoreWorldProg osNvmeQueueProg [] nvmeBase ioBase 2#64 arg mem
    let cqHead := readU64 mem (nvmeBase + 16#64)
    let cqPhase := readU64 mem (nvmeBase + 24#64)
    let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
    let cCid := BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44c#64 + cqOff))
    let newHead := (cqHead + 1#64) &&& 15#64
    let newPhase := cqPhase ^^^ (if newHead == 0#64 then 1#64 else 0#64)
    res.1 = 0xffffffffffffffa0#64 ∧
    readU64 res.2 (nvmeBase + 16#64) = newHead ∧
    readU64 res.2 (nvmeBase + 24#64) = newPhase ∧
    readU64 res.2 (nvmeBase + 40#64) = readU64 mem (nvmeBase + 40#64) ∧
    readU64 res.2 (nvmeBase + 48#64) = readU64 mem (nvmeBase + 48#64) + 1#64 ∧
    readU64 res.2 (ioBase + 32#64) = cCid ∧
    readU64 res.2 (ioBase + 40#64) = newHead ∧
    readU64 res.2 (ioBase + 48#64) = newPhase := by
  dsimp only []
  rw [eval_osNvme_unfold_qok nvmeBase ioBase 2#64 arg mem hrep.qsize_eq]
  have hphase_beq :
      ((BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
          (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) &&& 1#64) ==
        readU64 mem (nvmeBase + 24#64)) = true :=
    beq_iff_eq.mpr hphase
  have herr_beq :
      ((BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
          (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) &&& 0xfffe#64) ==
        0#64) = false :=
    beq_false_of_ne herr
  have hres := eval_poll_error_abstract (prologueEnv nvmeBase ioBase 2#64 arg mem) mem nvmeBase ioBase
    (prologueEnv_0 ..) (prologueEnv_1 ..) (prologueEnv_2 ..) (prologueEnv_4 ..)
    (prologueEnv_5 ..) (prologueEnv_6 ..) (prologueEnv_7 ..) (prologueEnv_10 ..)
    (prologueEnv_11 ..) (prologueEnv_12 ..) (prologueEnv_13 ..) (prologueEnv_14 ..)
    (prologueEnv_15 ..) (prologueEnv_18 ..) (prologueEnv_20 ..) (prologueEnv_22 ..)
    (prologueEnv_45 ..) (prologueEnv_47 ..) hphase_beq herr_beq
  rw [hres]
  rcases hrep.disjoint with ⟨hnw, hiw, hdisj⟩
  have hcmp0 :
      readU64 (writeU64 (writeU64 mem (nvmeBase + 16#64)
        ((readU64 mem (nvmeBase + 16#64) + 1#64) &&& 15#64)) (nvmeBase + 24#64)
        (readU64 mem (nvmeBase + 24#64) ^^^
          if (((readU64 mem (nvmeBase + 16#64) + 1#64) &&& 15#64) == 0#64) = true then 1#64 else 0#64))
        (nvmeBase + 48#64) = readU64 mem (nvmeBase + 48#64) := by
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 24 48 _ hnw (by omega) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 16 48 _ hnw (by omega) (by omega) (by omega)]
  rw [hcmp0]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- %nvme[16] = newHead
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 48 16 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 40 16 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 32 16 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 48 16 _ hnw (by omega) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 24 16 _ hnw (by omega) (by omega) (by omega)]
    exact X86_64MemSem.readU64_writeU64_same _ _ _
  · -- %nvme[24] = newPhase
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 48 24 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 40 24 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 32 24 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 48 24 _ hnw (by omega) (by omega) (by omega)]
    exact X86_64MemSem.readU64_writeU64_same _ _ _
  · -- %nvme[40] = submitted (unchanged)
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 48 40 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 40 40 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 32 40 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 48 40 _ hnw (by omega) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 24 40 _ hnw (by omega) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ nvmeBase 4096 16 40 _ hnw (by omega) (by omega) (by omega)]
  · -- %nvme[48] = completed + 1
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 48 48 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 40 48 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    rw [readU64_writeU64_cross_page _ ioBase nvmeBase 64 4096 32 48 _ hiw hnw (Or.symm hdisj) (by omega) (by omega)]
    exact X86_64MemSem.readU64_writeU64_same _ _ _
  · -- %io[32] = c_cid
    rw [readU64_writeU64_same_page_ne _ ioBase 64 48 32 _ hiw (by omega) (by omega) (by omega)]
    rw [readU64_writeU64_same_page_ne _ ioBase 64 40 32 _ hiw (by omega) (by omega) (by omega)]
    exact X86_64MemSem.readU64_writeU64_same _ _ _
  · -- %io[40] = newHead (exact doorbell head)
    rw [readU64_writeU64_same_page_ne _ ioBase 64 48 40 _ hiw (by omega) (by omega) (by omega)]
    exact X86_64MemSem.readU64_writeU64_same _ _ _
  · -- %io[48] = newPhase
    exact X86_64MemSem.readU64_writeU64_same _ _ _

private theorem eval_poll_stale_abstract
    (env : SlotEnv) (mem : Mem) (nvmeBase : BitVec 64)
    (h0 : env 0 = nvmeBase) (h2 : env 2 = 2#64)
    (h5 : env 5 = 1#64) (h6 : env 6 = 2#64) (h7 : env 7 = 4#64)
    (h10 : env 10 = 15#64) (h11 : env 11 = 16#64) (h12 : env 12 = 24#64)
    (h20 : env 20 = 0xf0#64)
    (_h45 : env 45 = nvmeBase + 0x44c#64) (h47 : env 47 = nvmeBase + 0x44e#64)
    (hphase_false :
      ((BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
          (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) &&& 1#64) ==
        readU64 mem (nvmeBase + 24#64)) = false) :
    let r := evalStoreWorldStmt [] osNvmeDispatchBody env { mem := mem }
    (r.1 50, r.2.mem) = (1#64, mem) := by
  dsimp only []
  rw [osNvmeDispatchBody, eval_seqSWStmts]
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [evalStoreWorldStmt, evalScalarBinOp, h2, h5]
  rw [eval_ifNz_false _ 51 _ _ _ _ (by dsimp only []; rw [updateSlot_eq]; rfl)]
  rw [eval_seqSWStmts]
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [evalStoreWorldStmt, evalScalarBinOp]
  rw [eval_ifNz_true _ 88 _ _ _ _ (by dsimp [updateSlot]; simp only [h2, h6]; rfl)]
  rw [osNvmePollBody, eval_seqSWStmts]
  let env88 := updateSlot (updateSlot env 51 (if (2#64 == 1#64) = true then 1#64 else 0#64)) 88
                 (if (updateSlot env 51 (if (2#64 == 1#64) = true then 1#64 else 0#64) 2 ==
                      updateSlot env 51 (if (2#64 == 1#64) = true then 1#64 else 0#64) 6) = true then 1#64 else 0#64)
  let pollPre : List StoreWorldStmt := [
    .load .ram .u64 89 0 11, .load .ram .u64 90 0 12,
    .binOp .band 91 89 10, .binOp .shl 92 91 7, .binOp .band 93 92 20,
    .load .ram .u16 94 45 93, .load .ram .u16 95 47 93,
    .binOp .band 96 95 5, .binOp .eq 97 96 90
  ]
  change (let r := (pollPre ++ [StoreWorldStmt.ifNz 97 osNvmePollAdvanceBody (.copy 50 5)]).foldl
            (fun p s => evalStoreWorldStmt [] s p.1 p.2) (env88, { mem := mem })
          (r.1 50, r.2.mem)) = _
  rw [eval_foldl_append]
  let p1 := pollPre.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) (env88, { mem := mem })
  change (let r := List.foldl (fun p s => evalStoreWorldStmt [] s p.1 p.2) p1
            [StoreWorldStmt.ifNz 97 osNvmePollAdvanceBody (.copy 50 5)]
          (r.1 50, r.2.mem)) = _
  have hp1_mem : p1.2 = { mem := mem } := rfl
  have hp1_5 : p1.1 5 = 1#64 := by dsimp only [p1, pollPre, env88, List.foldl_cons, List.foldl_nil, evalStoreWorldStmt]; simpa [updateSlot] using h5
  have hp1_97 : p1.1 97 = 0#64 := by
    dsimp [-readU64, -readU16, -writeU64, p1, pollPre, env88, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, updateSlot]
    simp only [h0, h5, h7, h10, h11, h12, h20, h47]
    exact by rw [show ((4#64 : BitVec 64).toNat % 64) = 4 from rfl, hphase_false]; rfl
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [eval_ifNz_false _ 97 _ _ _ _ hp1_97, hp1_mem]
  simp only [evalStoreWorldStmt, updateSlot_eq, hp1_5]

/-- **Theorem 3 (`os_nvme_ssa_poll_stale_phase_noop_exact`)**:
    For ANY memory `mem` satisfying `NvmeStateRep`, on `OP_POLL_CQ` (`op = 2`) where the
    CQE phase bit differs from `cq_phase`, executing the EXACT
    `evalStoreWorldProg osNvmeQueueProg []` returns `1` (`NVME_NO_CQE`) and leaves EVERY
    byte of memory bit-for-bit unchanged (`mem' = mem`). -/
theorem os_nvme_ssa_poll_stale_phase_noop_exact
    (mem : Mem) (nvmeBase ioBase arg : BitVec 64)
    (hrep : NvmeStateRep mem nvmeBase ioBase)
    (hstale :
      let cqHead := readU64 mem (nvmeBase + 16#64)
      let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
      let cStat := BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 + cqOff))
      (cStat &&& 1#64) ≠ readU64 mem (nvmeBase + 24#64)) :
    evalStoreWorldProg osNvmeQueueProg [] nvmeBase ioBase 2#64 arg mem =
      (1#64, mem) := by
  rw [eval_osNvme_unfold_qok nvmeBase ioBase 2#64 arg mem hrep.qsize_eq]
  have hphase_false :
      ((BitVec.zeroExtend 64 (readU16 mem (nvmeBase + 0x44e#64 +
          (((readU64 mem (nvmeBase + 16#64) &&& 15#64) <<< 4) &&& 0xf0#64))) &&& 1#64) ==
        readU64 mem (nvmeBase + 24#64)) = false :=
    beq_false_of_ne hstale
  exact eval_poll_stale_abstract (prologueEnv nvmeBase ioBase 2#64 arg mem) mem nvmeBase
    (prologueEnv_0 ..) (prologueEnv_2 ..) (prologueEnv_5 ..) (prologueEnv_6 ..)
    (prologueEnv_7 ..) (prologueEnv_10 ..) (prologueEnv_11 ..) (prologueEnv_12 ..)
    (prologueEnv_20 ..) (prologueEnv_45 ..) (prologueEnv_47 ..) hphase_false

/-! ============================================================================
    SECTION 5: End-to-End Composition With `X86_64StoreWorldSem` Machine Bytes
    ============================================================================ -/

/-- Helper: `readU64` is extensional in memory. -/
private theorem readU64_congr {m1 m2 : Mem} (h : ∀ a, m1 a = m2 a) (addr : BitVec 64) :
    readU64 m1 addr = readU64 m2 addr := by
  simp [readU64, h]

/-- **Theorem 4 (`os_nvme_ssa_composed_with_x86_refinement`)**:
    Composes Theorems 1-3 directly with `X86_64StoreWorldSem.validateStoreWorldLinked_sound`
    for `osNvmeQueueProg` (`callees = []`). ANY x86-64 machine-code image certified by
    `validateStoreWorldLinked osNvmeQueueProg [] callerChunks linkedImageChunks = true`
    inherits the exact full-queue `-97` zero-overwrite, error-CQE `-96` non-stranding +
    `%io[40]` doorbell-head, and stale-phase `1` no-op guarantees at the hardware
    register/memory (`CallLinkState`) level! -/
theorem os_nvme_ssa_composed_with_x86_refinement
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked osNvmeQueueProg [] callerChunks linkedImageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound osNvmeQueueProg [] ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe osNvmeQueueProg []
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable)
    (hrep : NvmeStateRep init.mem0 init.rdi init.rsi) :
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked linkedImageChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      -- (A) Full-queue submit -> -97 and zero memory mutation
      ((init.rdx = 1#64 →
        NvmeValidSubmitCmd init.mem0 init.rdi init.rsi →
        BitVec.ult (readU64 init.mem0 (init.rdi + 40#64) - readU64 init.mem0 (init.rdi + 48#64)) 16#64 = false →
        post.rax = 0xffffffffffffff9f#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr))) ∧
      -- (B) Error CQE poll -> -96, cq_head/cq_phase/completed updated, %io[40] = newHead
      ((init.rdx = 2#64 →
        let cqHead := readU64 init.mem0 (init.rdi + 16#64)
        let cqPhase := readU64 init.mem0 (init.rdi + 24#64)
        let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
        let cStat := BitVec.zeroExtend 64 (readU16 init.mem0 (init.rdi + 0x44e#64 + cqOff))
        let newHead := (cqHead + 1#64) &&& 15#64
        let newPhase := cqPhase ^^^ (if newHead == 0#64 then 1#64 else 0#64)
        (cStat &&& 1#64) = cqPhase →
        (cStat &&& 0xfffe#64) ≠ 0#64 →
        post.rax = 0xffffffffffffffa0#64 ∧
        readU64 post.mem (init.rdi + 16#64) = newHead ∧
        readU64 post.mem (init.rdi + 24#64) = newPhase ∧
        readU64 post.mem (init.rdi + 48#64) = readU64 init.mem0 (init.rdi + 48#64) + 1#64 ∧
        readU64 post.mem (init.rsi + 40#64) = newHead)) ∧
      -- (C) Stale-phase poll -> 1 (NVME_NO_CQE) and zero memory mutation
      ((init.rdx = 2#64 →
        let cqHead := readU64 init.mem0 (init.rdi + 16#64)
        let cqOff := ((cqHead &&& 15#64) <<< 4#64) &&& 0xf0#64
        let cStat := BitVec.zeroExtend 64 (readU16 init.mem0 (init.rdi + 0x44e#64 + cqOff))
        (cStat &&& 1#64) ≠ readU64 init.mem0 (init.rdi + 24#64) →
        post.rax = 1#64 ∧
        (∀ addr : BitVec 64, post.mem addr = init.mem0 addr))) := by
  intro havoc
  have hsound := validateStoreWorldLinked_sound osNvmeQueueProg [] callerChunks linkedImageChunks
    hval (by intro lc hlc; cases hlc) init writable stackLimit stackMem0
    halign hstack hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, _, hhalted, hrax, hmem, _⟩
  simp only [List.map_nil] at hrax hmem
  refine ⟨steps, post, hexec, hhalted, ?_, ?_, ?_⟩
  · intro hrdx hcmd hfull
    have hspec := os_nvme_ssa_submit_full_rejects_exact init.mem0 init.rdi init.rsi init.rcx hrep hcmd hfull
    rw [hrdx] at hrax hmem
    rw [hspec] at hrax hmem
    exact ⟨hrax, hmem⟩
  · intro hrdx
    dsimp only []
    intro hphase herr
    have hspec := os_nvme_ssa_poll_error_cqe_advances_exact init.mem0 init.rdi init.rsi init.rcx hrep hphase herr
    rw [hrdx] at hrax hmem
    rcases hspec with ⟨hrc, hhead, hph, _, hcmp, _, hio40, _⟩
    refine ⟨by rw [hrax, hrc], ?_, ?_, ?_, ?_⟩
    · rw [readU64_congr hmem, hhead]
    · rw [readU64_congr hmem, hph]
    · rw [readU64_congr hmem, hcmp]
    · rw [readU64_congr hmem, hio40]
  · intro hrdx
    dsimp only []
    intro hstale
    have hspec := os_nvme_ssa_poll_stale_phase_noop_exact init.mem0 init.rdi init.rsi init.rcx hrep hstale
    rw [hrdx] at hrax hmem
    rw [hspec] at hrax hmem
    exact ⟨hrax, hmem⟩

end NobleNvmeSsaRefinement
